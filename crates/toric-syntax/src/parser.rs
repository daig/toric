use crate::SyntaxError;
use toric_ir::Span;

pub(crate) type Result<T> = std::result::Result<T, SyntaxError>;

#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub span: Span,
    pub kind: Kind,
}
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    Atom(String),
    Block(usize),
    If(Box<Node>, usize, usize),
    Match(String, Vec<String>, Box<Node>, usize),
    Unary(String, Box<Node>),
    Binary(String, Box<Node>, Box<Node>),
    Call(Box<Node>, Vec<Node>),
    Index(Box<Node>, Vec<Node>),
    Field(Box<Node>, String),
    List(Vec<Node>),
    Tuple(Vec<Node>),
    Set(Vec<String>, Box<Node>, Box<Node>),
    FacetSum(String, String, Box<Node>, Box<Node>),
    Comprehension(String, String, Vec<String>, Box<Node>, Box<Node>),
}
impl Node {
    pub fn error(&self, message: impl Into<String>) -> SyntaxError {
        SyntaxError {
            span: self.span,
            message: message.into(),
        }
    }
    pub fn atom(&self) -> Option<&str> {
        if let Kind::Atom(s) = &self.kind {
            Some(s)
        } else {
            None
        }
    }
    pub fn list(&self) -> Result<&[Node]> {
        if let Kind::List(v) = &self.kind {
            Ok(v)
        } else {
            Err(self.error("expected vector"))
        }
    }
}
#[derive(Clone)]
struct Token {
    text: String,
    span: Span,
}
pub(crate) struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

fn number_end(bytes: &[u8], mut i: usize) -> usize {
    i += 1;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
    }
    if matches!(bytes.get(i), Some(b'e' | b'E')) {
        i += 1;
        if matches!(bytes.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
    }
    if bytes.get(i) == Some(&b'i') {
        i += 1;
    }
    i
}

fn string_end(source: &str) -> Option<usize> {
    let mut escaped = false;
    for (i, c) in source.char_indices().skip(1) {
        match c {
            '\n' | '\r' => break,
            '"' if !escaped => return Some(i + 1),
            _ => escaped = !escaped && c == '\\',
        }
    }
    None
}

impl Parser {
    pub fn spans(&mut self) -> Vec<(Span, bool)> {
        (0..self.tokens.len())
            .map(|i| {
                let set = self.tokens[i].text == "{" && {
                    self.pos = i + 1;
                    self.starts_set()
                };
                (self.tokens[i].span, set)
            })
            .collect()
    }
    pub fn string_literal(&mut self) -> Result<String> {
        if !self.peek().starts_with('"') {
            return Err(self.error("expected string literal"));
        }
        let raw = self.take()?;
        let mut result = String::new();
        let mut chars = raw[1..raw.len() - 1].chars();
        while let Some(c) = chars.next() {
            if c != '\\' {
                result.push(c);
                continue;
            }
            result.push(match chars.next().unwrap() {
                't' => '\t',
                'r' => '\r',
                'n' => '\n',
                other @ ('"' | '\\') => other,
                other => {
                    result.push('\\');
                    result.push(other);
                    continue;
                }
            });
        }
        Ok(result)
    }

    pub fn new(source: &str) -> (Self, Vec<SyntaxError>) {
        Self::with_offset(source, 0)
    }
    pub fn with_offset(source: &str, base_offset: usize) -> (Self, Vec<SyntaxError>) {
        let span = |a, b| Span::new(base_offset + a, base_offset + b);
        let mut errors = Vec::new();
        let bytes = source.as_bytes();
        let mut i = 0;
        let mut tokens = Vec::new();
        while i < bytes.len() {
            let start = i;
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if source[i..].starts_with("//") {
                i = source[i..].find('\n').map_or(bytes.len(), |n| i + n);
                continue;
            }
            if source[i..].starts_with("/*") {
                let Some(n) = source[i + 2..].find("*/") else {
                    errors.push(SyntaxError {
                        span: span(start, bytes.len()),
                        message: "unterminated block comment".into(),
                    });
                    i = bytes.len();
                    break;
                };
                i += n + 4;
                continue;
            }
            if b == b'"' {
                let Some(len) = string_end(&source[i..]) else {
                    i += source[i..].find(['\r', '\n']).unwrap_or(bytes.len() - i);
                    errors.push(SyntaxError {
                        span: span(start, i),
                        message: "unterminated string literal".into(),
                    });
                    continue;
                };
                i += len;
            } else if b.is_ascii_alphabetic() || b == b'_' {
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else if b.is_ascii_digit() {
                i = number_end(bytes, i);
            } else if let Some(op) = ["::", "..=", "..", "=>", "->", "<=", ">=", "==", "!="]
                .iter()
                .find(|op| source[i..].starts_with(**op))
            {
                i += op.len();
            } else if b"{}[](),;:.@\\&|+-*/%<>!=^#".contains(&b) {
                i += 1;
            } else {
                i += source[i..].chars().next().unwrap().len_utf8();
                errors.push(SyntaxError {
                    span: span(start, i),
                    message: "unexpected character".into(),
                });
                continue;
            }
            tokens.push(Token {
                text: source[start..i].into(),
                span: span(start, i),
            });
        }
        tokens.push(Token {
            text: String::new(),
            span: span(i, i),
        });
        (Self { tokens, pos: 0 }, errors)
    }

    pub fn pos(&self) -> usize {
        self.pos
    }

    // Replay the failed unit because parsing may already have consumed its
    // opening delimiters, its terminator, or even the next keyword.
    pub fn synchronize(&mut self, start: usize, top_level: bool) {
        // A keyword already parsed after an attribute belongs to this
        // declaration. Only the last token taken could start the next one.
        let resume_from = (start + 1).max(self.pos.saturating_sub(1));
        self.pos = start;
        let (mut braces, mut parens, mut brackets) = (0_usize, 0_usize, 0_usize);
        while !self.peek().is_empty() {
            let flat = braces == 0 && parens == 0 && brackets == 0;
            match self.peek() {
                ";" if flat => {
                    self.pos += 1;
                    break;
                }
                "space" | "lattice" | "coset" | "type" | "poly" | "dom" | "aff" | "fn" | "test"
                | "import" | "static_assert" | "#"
                    if top_level && flat && self.pos >= resume_from =>
                {
                    break;
                }
                "{" => braces += 1,
                "}" if !top_level && braces == 0 => break,
                "}" => {
                    braces = braces.saturating_sub(1);
                    if top_level && braces == 0 && parens == 0 && brackets == 0 {
                        self.pos += 1;
                        self.eat(";");
                        break;
                    }
                }
                "(" => parens += 1,
                ")" => parens = parens.saturating_sub(1),
                "[" => brackets += 1,
                "]" => brackets = brackets.saturating_sub(1),
                _ => {}
            }
            self.pos += 1;
        }
    }
    // Only a tail expression inherits the block's expected type. Semicolons
    // inside nested blocks belong to their own statement lists.
    pub fn is_statement(&self) -> bool {
        let mut depth = 0;
        for token in &self.tokens[self.pos..] {
            match token.text.as_str() {
                "{" => depth += 1,
                "}" if depth == 0 => return false,
                "}" => depth -= 1,
                ";" if depth == 0 => return true,
                _ => {}
            }
        }
        false
    }
    pub fn parenthesized_domain(&self) -> bool {
        let mut depth = 0;
        for (i, token) in self.tokens[self.pos..].iter().enumerate() {
            match token.text.as_str() {
                "(" => depth += 1,
                ")" => {
                    depth -= 1;
                    if depth == 0 {
                        return self
                            .tokens
                            .get(self.pos + i + 1)
                            .is_some_and(|t| t.text == "=>");
                    }
                }
                _ => {}
            }
        }
        false
    }
    pub fn peek(&self) -> &str {
        &self.tokens[self.pos].text
    }
    pub fn span(&self) -> Span {
        self.tokens[self.pos].span
    }
    pub fn since(&self, start: usize) -> Span {
        Span::new(start, self.tokens[self.pos.saturating_sub(1)].span.end)
    }
    pub fn error(&self, message: impl Into<String>) -> SyntaxError {
        SyntaxError {
            span: self.span(),
            message: message.into(),
        }
    }
    pub fn eat(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    pub fn expect(&mut self, s: &str) -> Result<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(self.error(format!("expected `{s}`, found `{}`", self.peek())))
        }
    }
    pub fn take(&mut self) -> Result<String> {
        if self.peek().is_empty() {
            return Err(self.error("unexpected end of source"));
        }
        let s = self.peek().to_owned();
        self.pos += 1;
        Ok(s)
    }
    pub fn name(&mut self) -> Result<String> {
        if !self
            .peek()
            .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        {
            return Err(self.error("expected identifier"));
        }
        self.take()
    }
    pub fn names(&mut self) -> Result<Vec<String>> {
        self.expect("[")?;
        let mut v = vec![self.name()?];
        while self.eat(",") {
            v.push(self.name()?);
        }
        self.expect("]")?;
        Ok(v)
    }
    pub fn list(&mut self, end: &str) -> Result<Vec<Node>> {
        let mut v = Vec::new();
        while !self.eat(end) {
            if self.peek() == "level"
                && self.tokens.get(self.pos + 1).is_some_and(|t| t.text == "=")
            {
                self.pos += 2;
            }
            v.push(self.expr(0)?);
            if !self.eat(",") {
                self.expect(end)?;
                break;
            }
        }
        Ok(v)
    }
    // Block statements include type annotations and recursive tables. Keep their
    // token position so Lower can parse them in the enclosing lexical scope.
    fn braced_body(&mut self) -> Result<usize> {
        self.expect("{")?;
        let start = self.pos;
        let mut depth = 1;
        while depth > 0 {
            match self.peek() {
                "{" => depth += 1,
                "}" => depth -= 1,
                "" => return Err(self.error("expected closing brace")),
                _ => {}
            }
            self.pos += 1;
        }
        Ok(start)
    }
    pub fn reserved_names(&self) -> std::collections::BTreeSet<String> {
        self.tokens
            .iter()
            .filter(|t| t.text.starts_with("__"))
            .map(|t| t.text.clone())
            .collect()
    }
    // A runtime call can refer to a function declared later in this file,
    // even when a morphism with the same name is already in scope.
    pub fn function_names(&self) -> std::collections::BTreeSet<String> {
        self.tokens
            .windows(2)
            .filter(|pair| pair[0].text == "fn")
            .map(|pair| pair[1].text.clone())
            .collect()
    }
    pub fn seek(&mut self, pos: usize) -> usize {
        std::mem::replace(&mut self.pos, pos)
    }
    fn starts_set(&mut self) -> bool {
        let saved = self.pos;
        let set = self.peek() == "[" && self.names().is_ok() && matches!(self.peek(), ":" | "in");
        self.pos = saved;
        set
    }
    pub fn pattern(&mut self) -> Result<(String, Vec<String>, Node)> {
        let destructure = self.peek() == "[";
        let names = if destructure { self.names()? } else { vec![] };
        let var = if destructure {
            format!("__idx_{}", self.span().start)
        } else {
            self.name()?
        };
        self.expect("in")?;
        Ok((var, names, self.expr(0)?))
    }
    pub fn type_arg(&mut self) -> Result<Node> {
        self.expression(0, true)
    }
    pub fn expr(&mut self, min: u8) -> Result<Node> {
        self.expression(min, false)
    }
    fn expression(&mut self, min: u8, type_arg: bool) -> Result<Node> {
        let start = self.span().start;
        let mut token = self.take()?;
        if token == "poly" && self.peek() == "{" {
            token = self.take()?;
        }
        let kind = match token.as_str() {
            "facet_sum" => {
                self.expect("(")?;
                let facet = self.name()?;
                self.expect(",")?;
                if self.peek() == facet {
                    return Err(self.error("duplicate facet_sum binding name"));
                }
                let normal = self.name()?;
                self.expect(")")?;
                self.expect("in")?;
                let poly = self.expr(0)?;
                self.expect("=>")?;
                Kind::FacetSum(facet, normal, Box::new(poly), Box::new(self.expr(0)?))
            }
            "for" | "sum" | "closed_sum" | "coset_sum" => {
                let (var, names, domain) = self.pattern()?;
                self.expect("=>")?;
                let body = self.expr(0)?;
                Kind::Comprehension(token, var, names, Box::new(domain), Box::new(body))
            }
            "-" => Kind::Unary(token, Box::new(self.expr(11)?)),
            "not" | "!" => Kind::Unary(token, Box::new(self.expr(3)?)),
            "(" => {
                let mut v = self.list(")")?;
                if v.len() == 1 {
                    return self.postfix_and_binary(v.remove(0), min, type_arg);
                }
                Kind::Tuple(v)
            }
            "[" => Kind::List(self.list("]")?),
            "if" => {
                let cond = self.expr(0)?;
                let yes = self.braced_body()?;
                self.expect("else")?;
                Kind::If(Box::new(cond), yes, self.braced_body()?)
            }
            "match" => {
                let (var, names, dom) = self.pattern()?;
                Kind::Match(var, names, Box::new(dom), self.braced_body()?)
            }
            "{" if !self.starts_set() => {
                self.pos -= 1;
                Kind::Block(self.braced_body()?)
            }
            "{" => {
                let names = self.names()?;
                if !self.eat(":") {
                    self.expect("in")?;
                }
                let space = self.expr(4)?;
                self.expect("|")?;
                let pred = self.expr(0)?;
                self.expect("}")?;
                Kind::Set(names, Box::new(space), Box::new(pred))
            }
            _ if token.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') => {
                self.atom_kind(token)?
            }
            _ if token.starts_with('"') => {
                return Err(SyntaxError {
                    span: self.since(start),
                    message: "unexpected string literal".into(),
                });
            }
            _ => {
                return Err(SyntaxError {
                    span: self.since(start),
                    message: format!("unexpected token `{token}`"),
                });
            }
        };
        let node = Node {
            kind,
            span: self.since(start),
        };
        self.postfix_and_binary(node, min, type_arg)
    }
    fn atom_kind(&mut self, mut name: String) -> Result<Kind> {
        if matches!(name.as_str(), "assert" | "assert_eq" | "assert_near")
            && self.peek() == "!"
            && self.tokens.get(self.pos + 1).is_some_and(|t| t.text == "(")
        {
            self.pos += 1;
            name.push('!');
        }
        if matches!(name.as_str(), "R" | "Z") && self.eat("^") {
            name.push('^');
            name.push_str(&self.take()?);
        }
        if name == "Space" && self.eat("<") {
            name.push('<');
            name.push_str(&self.take()?);
            self.expect(">")?;
            name.push('>');
        }
        while self.eat("::") {
            name.push_str("::");
            name.push_str(&self.name()?);
        }
        Ok(Kind::Atom(name))
    }
    fn postfix_and_binary(&mut self, mut node: Node, min: u8, type_arg: bool) -> Result<Node> {
        let start = node.span.start;
        loop {
            let kind = if self.eat("(") {
                Kind::Call(Box::new(node), self.list(")")?)
            } else if self.eat("[") {
                Kind::Index(Box::new(node), self.list("]")?)
            } else if self.eat(".") {
                Kind::Field(Box::new(node), self.take()?)
            } else {
                let prec = match self.peek() {
                    ">" if type_arg => break,
                    "or" => 1,
                    "and" => 2,
                    "|" => 3,
                    "&" | "\\" => 4,
                    "==" | "!=" | "<" | ">" | "<=" | ">=" => 5,
                    "@" => 6,
                    "in" => 7,
                    ".." | "..=" => 8,
                    "+" | "-" => 9,
                    "*" | "/" | "%" => 10,
                    "^" => 12,
                    _ => break,
                };
                if prec < min {
                    break;
                }
                let op = self.take()?;
                Kind::Binary(
                    op,
                    Box::new(node),
                    Box::new(self.expression(prec + 1, type_arg)?),
                )
            };
            node = Node {
                span: self.since(start),
                kind,
            };
        }
        Ok(node)
    }
}

#[cfg(test)]
mod tests {
    use super::Parser;
    use crate::{Span, format_source, lower};
    use toric_ir::Program;

    fn normalized(source: &str) -> (Program, Vec<String>) {
        let (mut parser, errors) = Parser::new(source);
        // Both spans and generated destructuring names use byte offsets.
        // Compare the full IR using token positions instead.
        for (i, token) in parser.tokens.iter_mut().enumerate() {
            token.span = Span::new(i, i + 1);
        }
        let mut program = Program::new();
        let mut imports = Vec::new();
        let errors = lower::parse(parser, errors, &mut program, |_, path, _| {
            imports.push(path);
            Ok(())
        });
        assert!(errors.is_empty(), "{errors:?}");
        (program, imports)
    }

    #[test]
    fn formatting_preserves_morphism_ir_and_imports() {
        let source = r#"import"support.toric";dom Grid[N:Int]=[0..N]^2@Z^2;
        #[explain]aff swap[N:Int]:Grid->Grid=ambient[x,y]->[y,x];
        aff reflect[N:Int]:Grid->Grid=match[i,j]in Grid{|Grid=>[N-1-i,j],};
        fn step[N:Int](p:Index < Grid[N] >)->Index<Grid>{
            aff f=swap.then(reflect);f(p)
        }
        fn read[N:Int](t:Grid=>Int,p:Index<Grid>)->Int{t[swap(reflect(step(p)))]}"#;
        let formatted = format_source(source).unwrap();
        assert_eq!(normalized(source), normalized(&formatted));
    }

    #[test]
    fn formatting_preserves_example_ir() {
        for entry in std::fs::read_dir("../../examples").unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|ext| ext == "toric") {
                let source = std::fs::read_to_string(path).unwrap();
                let formatted = format_source(&source).unwrap();
                assert_eq!(normalized(&source), normalized(&formatted));
            }
        }
    }
}
