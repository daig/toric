use crate::{SyntaxError, parse_program_allowing_imports, parser::Parser};

/// Format one source file without following imports.
pub fn format_source(source: &str) -> Result<String, Vec<SyntaxError>> {
    parse_program_allowing_imports(source)?;
    let (mut parser, _) = Parser::new(source);
    let mut printer = Printer::default();
    let mut end = 0;
    // The gaps between tokens contain only comments and whitespace. The EOF
    // token lets us process trailing comments the same way as all other gaps.
    for (span, is_set) in parser.spans() {
        printer.gap(&source[end..span.start]);
        if span.start != span.end {
            printer.token(&source[span.start..span.end], is_set);
        }
        end = span.end;
    }
    printer.output.push('\n');
    Ok(printer.output)
}

#[derive(Default, PartialEq, Eq, Clone, Copy)]
enum Role {
    #[default]
    Start,
    Word,
    Operand,
    Prefix,
    Macro,
    Open,
    Operator,
    Attribute,
}

fn role(text: &str, previous: &str, role: Role) -> Role {
    use Role::{Macro, Open, Operand, Operator, Prefix, Word};
    match text {
        "!" if matches!(
            previous,
            "assert" | "assert_eq" | "assert_near" | "static_assert"
        ) =>
        {
            Macro
        }
        "!" => Prefix,
        "-" if role != Operand => Prefix,
        "(" | "[" | "." | "::" | "^" | ".." | "..=" | "#" => Open,
        ")" | "]" | "}" => Operand,
        "if" | "else" | "for" | "sum" | "closed_sum" | "coset_sum" | "facet_sum" | "match"
        | "let" | "rec" | "where" | "and" | "or" | "not" | "in" | "ambient" => Word,
        _ if text.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '"') => {
            Operand
        }
        _ => Operator,
    }
}

#[derive(Default)]
struct Printer<'a> {
    output: String,
    previous: &'a str,
    role: Role,
    depth: usize,
    braces: Vec<bool>,
    brackets: usize,
    attribute: Option<usize>,
    generics: Vec<(usize, usize)>,
    // Delay line breaks until any trailing comments have been printed.
    line_break: bool,
    blank: bool,
    comment: bool,
}

impl<'a> Printer<'a> {
    fn write(&mut self, text: &str, space: bool) {
        if !self.output.is_empty() {
            if self.line_break || self.blank {
                self.output.push('\n');
                if self.blank {
                    self.output.push('\n');
                }
                self.output.push_str(&"    ".repeat(self.depth));
            } else if space {
                self.output.push(' ');
            }
        }
        self.output.push_str(text);
        self.line_break = false;
        self.blank = false;
    }

    fn gap(&mut self, mut gap: &str) {
        while !gap.is_empty() {
            let rest = gap.trim_start();
            let lines = gap[..gap.len() - rest.len()].matches('\n').count();
            self.blank |= lines > 1;
            if rest.is_empty() {
                self.line_break |= self.comment && lines > 0;
                break;
            }
            let line = rest.starts_with("//");
            let end = if line {
                rest.find('\n').unwrap_or(rest.len())
            } else {
                rest[2..].find("*/").unwrap() + 4
            };
            let pending = self.line_break;
            self.line_break = lines > 0;
            self.write(rest[..end].trim_end(), true);
            self.comment = true;
            self.line_break = line || pending;
            gap = &rest[end..];
        }
    }

    fn classify(&mut self, text: &str) -> Role {
        match text {
            "<" if matches!(self.previous, "Space" | "Bandlimited" | "Index") => {
                self.generics.push((self.braces.len(), self.brackets));
                Role::Open
            }
            ">" if self.generics.last() == Some(&(self.braces.len(), self.brackets)) => {
                self.generics.pop();
                Role::Operand
            }
            "[" => {
                if self.previous == "#" {
                    self.attribute = Some(self.brackets);
                }
                self.brackets += 1;
                Role::Open
            }
            "]" => {
                self.brackets -= 1;
                if self.attribute == Some(self.brackets) {
                    self.attribute = None;
                    Role::Attribute
                } else {
                    Role::Operand
                }
            }
            _ => role(text, self.previous, self.role),
        }
    }

    fn token(&mut self, text: &'a str, is_set: bool) {
        let current = self.classify(text);
        let closing_set = text == "}" && self.braces.pop().unwrap_or(false);
        if text == "}" && !closing_set {
            self.depth -= 1;
            self.line_break = self.previous != "{" || self.comment;
        }
        if text == "|" && self.previous == "," && self.braces.last() != Some(&true) {
            self.line_break = true;
        }
        if self.depth == 0
            && self.braces.is_empty()
            && matches!(
                text,
                "fn" | "test"
                    | "space"
                    | "type"
                    | "poly"
                    | "lattice"
                    | "coset"
                    | "dom"
                    | "aff"
                    | "static_assert"
                    | "import"
                    | "#"
            )
            && (matches!(self.previous, "}" | ";")
                || matches!(self.role, Role::Start | Role::Attribute))
        {
            self.line_break = true;
        }
        let tight = (text == "}" && !closing_set)
            || matches!(
                text,
                ")" | "]" | ";" | "," | ":" | "." | "::" | "^" | ".." | "..="
            )
            || matches!(self.role, Role::Open | Role::Prefix | Role::Macro)
            || current == Role::Macro
            || (matches!(text, "(" | "[") && self.role == Role::Operand)
            || (text == "<" && current == Role::Open)
            || (text == ">" && current == Role::Operand);
        self.write(text, self.comment || !tight);
        self.comment = false;
        if text == "{" {
            self.braces.push(is_set);
            if !is_set {
                self.depth += 1;
            }
        }
        self.line_break = (text == "{" && !is_set) || text == ";";
        self.previous = text;
        self.role = current;
    }
}
