use crate::ast::{
    BinOp, Diagnostic, EffectDecl, EffectKind, Expr, FlowDecl, InvariantDecl, MigrateDecl,
    MigrateRule, Module, OutcomeArm, OutcomePattern, Param, ReturnValue, Span, StateDecl,
    StateField, Stmt, TypeDecl, TypeExpr, UnaryOp,
};
use crate::lexer::{Token, TokenKind, tokenize};

pub fn parse_module(src: &str) -> Result<Module, Diagnostic> {
    let tokens = tokenize(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_module()
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    fn peek_next_kind(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos + 1).map(|t| &t.kind)
    }

    fn bump(&mut self) -> Token {
        let tok = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Span, Diagnostic> {
        let tok = self.peek().clone();
        if &tok.kind == expected {
            self.bump();
            Ok(tok.span)
        } else {
            Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("expected {label}, found {:?}", tok.kind),
            ))
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, Span), Diagnostic> {
        let tok = self.peek().clone();
        let name = match tok.kind {
            TokenKind::Ident(ref s) => Some(s.clone()),
            // Allow contextual keywords as ordinary names (e.g., `flow migrate(...)`)
            TokenKind::Migrate => Some("migrate".to_string()),
            TokenKind::Version => Some("version".to_string()),
            TokenKind::Apply => Some("apply".to_string()),
            TokenKind::On => Some("on".to_string()),
            TokenKind::ReadOnly => Some("readonly".to_string()),
            TokenKind::Mutating => Some("mutating".to_string()),
            TokenKind::State => Some("state".to_string()),
            TokenKind::Effects => Some("effects".to_string()),
            TokenKind::Flow => Some("flow".to_string()),
            _ => None,
        };
        if let Some(s) = name {
            self.bump();
            Ok((s, tok.span))
        } else {
            Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("expected {label}, found {:?}", tok.kind),
            ))
        }
    }

    fn expect_int(&mut self, label: &str) -> Result<(u64, Span), Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.bump();
                Ok((v, tok.span))
            }
            _ => Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("expected {label}, found {:?}", tok.kind),
            )),
        }
    }

    fn expect_str(&mut self, label: &str) -> Result<(String, Span), Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Str(s) => {
                self.bump();
                Ok((s, tok.span))
            }
            _ => Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("expected {label}, found {:?}", tok.kind),
            )),
        }
    }

    fn expect_label(&mut self) -> Result<(String, Span), Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Label(s) => {
                self.bump();
                Ok((s, tok.span))
            }
            _ => Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("expected '@label', found {:?}", tok.kind),
            )),
        }
    }

    fn parse_module(&mut self) -> Result<Module, Diagnostic> {
        self.expect(&TokenKind::Module, "'module'")?;
        let (name, _) = self.expect_ident("module name")?;
        self.expect(&TokenKind::Version, "'version'")?;
        let (version, _) = self.expect_int("module version")?;

        let mut types = Vec::new();
        let mut state: Option<StateDecl> = None;
        let mut effects = Vec::new();
        let mut invariants = Vec::new();
        let mut flows = Vec::new();
        let mut migrations = Vec::new();

        while !matches!(self.peek_kind(), TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Type => types.push(self.parse_type_decl()?),
                TokenKind::State => {
                    let s = self.parse_state_decl()?;
                    if state.is_some() {
                        return Err(Diagnostic::new(
                            Some(s.span),
                            "E_PARSE_DUP_STATE",
                            "only one 'state' block is allowed per module",
                        ));
                    }
                    state = Some(s);
                }
                TokenKind::Effects => effects.extend(self.parse_effects_block()?),
                TokenKind::Invariant => invariants.push(self.parse_invariant_decl()?),
                TokenKind::Flow => flows.push(self.parse_flow_decl()?),
                TokenKind::Migrate => migrations.push(self.parse_migrate_decl()?),
                _ => {
                    let tok = self.peek();
                    return Err(Diagnostic::new(
                        Some(tok.span),
                        "E_PARSE",
                        format!(
                            "unexpected top-level token {:?} (expected type, state, effects, invariant, flow, or migrate)",
                            tok.kind
                        ),
                    ));
                }
            }
        }

        let state = state.ok_or_else(|| {
            Diagnostic::new(
                None,
                "E_PARSE_NO_STATE",
                "module must declare a 'state { ... }' block",
            )
        })?;

        Ok(Module {
            name,
            version,
            types,
            state,
            effects,
            invariants,
            flows,
            migrations,
        })
    }

    fn parse_type_decl(&mut self) -> Result<TypeDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Type, "'type'")?;
        let (name, _) = self.expect_ident("type name")?;
        self.expect(&TokenKind::Eq, "'='")?;
        self.expect(&TokenKind::Enum, "'enum'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            let (v, _) = self.expect_ident("enum variant")?;
            variants.push(v);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(TypeDecl {
            name,
            variants,
            span,
        })
    }

    fn parse_type_expr(&mut self) -> Result<TypeExpr, Diagnostic> {
        if matches!(self.peek_kind(), TokenKind::LParen) {
            self.bump();
            self.expect(&TokenKind::RParen, "')'")?;
            return Ok(TypeExpr::Unit);
        }
        let (name, span) = self.expect_ident("type name")?;
        match name.as_str() {
            "bool" => Ok(TypeExpr::Bool),
            "u64" => Ok(TypeExpr::U64),
            "string" => Ok(TypeExpr::String),
            "set" => {
                self.expect(&TokenKind::LAngle, "'<'")?;
                let inner = self.parse_type_expr()?;
                self.expect(&TokenKind::RAngle, "'>'")?;
                Ok(TypeExpr::Set(Box::new(inner)))
            }
            "option" => {
                self.expect(&TokenKind::LAngle, "'<'")?;
                let inner = self.parse_type_expr()?;
                self.expect(&TokenKind::RAngle, "'>'")?;
                Ok(TypeExpr::Option(Box::new(inner)))
            }
            _ => {
                let _ = span;
                Ok(TypeExpr::Named(name))
            }
        }
    }

    fn parse_state_decl(&mut self) -> Result<StateDecl, Diagnostic> {
        let span = self.expect(&TokenKind::State, "'state'")?;
        let (name, _) = self.expect_ident("state struct name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            let field_span = self.peek().span;
            let mut monotonic = false;
            let mut ghost = false;
            loop {
                match self.peek_kind() {
                    TokenKind::Monotonic => {
                        self.bump();
                        monotonic = true;
                    }
                    TokenKind::Ghost => {
                        self.bump();
                        ghost = true;
                    }
                    _ => break,
                }
            }
            let (fname, _) = self.expect_ident("state field name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            self.expect(&TokenKind::Eq, "'='")?;
            let init = self.parse_expr()?;
            fields.push(StateField {
                name: fname,
                ty,
                init,
                monotonic,
                ghost,
                span: field_span,
            });
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(StateDecl { name, fields, span })
    }

    fn parse_effects_block(&mut self) -> Result<Vec<EffectDecl>, Diagnostic> {
        self.expect(&TokenKind::Effects, "'effects'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut decls = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            let span = self.peek().span;
            let kind = match self.peek_kind() {
                TokenKind::ReadOnly => {
                    self.bump();
                    EffectKind::ReadOnly
                }
                TokenKind::Mutating => {
                    self.bump();
                    EffectKind::Mutating
                }
                _ => {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_PARSE",
                        "expected 'readonly' or 'mutating' effect qualifier",
                    ));
                }
            };
            let (name, _) = self.expect_ident("effect name")?;
            let params = self.parse_param_list()?;
            self.expect(&TokenKind::Arrow, "'->'")?;
            let ret = self.parse_type_expr()?;
            let apply = if matches!(self.peek_kind(), TokenKind::Apply) {
                self.bump();
                self.parse_block()?
            } else {
                Vec::new()
            };
            self.expect(&TokenKind::Semi, "';'")?;
            decls.push(EffectDecl {
                kind,
                name,
                params,
                ret,
                apply,
                span,
            });
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(decls)
    }

    fn parse_param_list(&mut self) -> Result<Vec<Param>, Diagnostic> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            let span = self.peek().span;
            let (name, _) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type_expr()?;
            params.push(Param { name, ty, span });
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Ok(params)
    }

    fn parse_invariant_decl(&mut self) -> Result<InvariantDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Invariant, "'invariant'")?;
        let (id, _) = self.expect_ident("invariant ID")?;
        let (description, _) = self.expect_str("plain-language business description")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let expr = self.parse_expr()?;
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(InvariantDecl {
            id,
            description,
            expr,
            span,
        })
    }

    fn parse_flow_decl(&mut self) -> Result<FlowDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Flow, "'flow'")?;
        let (name, _) = self.expect_ident("flow name")?;
        let params = self.parse_param_list()?;
        let requires = if matches!(self.peek_kind(), TokenKind::Requires) {
            self.bump();
            Some(self.parse_expr()?)
        } else {
            None
        };
        let body = self.parse_block()?;
        Ok(FlowDecl {
            name,
            params,
            requires,
            body,
            span,
        })
    }

    fn parse_migrate_decl(&mut self) -> Result<MigrateDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Migrate, "'migrate'")?;
        let (from_s, from_span) = self.expect_ident("source version (e.g. v1)")?;
        let from_version = parse_v_tag(&from_s, from_span)?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        let (to_s, to_span) = self.expect_ident("target version (e.g. v2)")?;
        let to_version = parse_v_tag(&to_s, to_span)?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut rules = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            let (from_label, rspan) = self.expect_label()?;
            self.expect(&TokenKind::FatArrow, "'=>'")?;
            let (to_label, _) = self.expect_label()?;
            rules.push(MigrateRule {
                from_label,
                to_label,
                span: rspan,
            });
            if matches!(self.peek_kind(), TokenKind::Comma | TokenKind::Semi) {
                self.bump();
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(MigrateDecl {
            from_version,
            to_version,
            rules,
            span,
        })
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, Diagnostic> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, Diagnostic> {
        match self.peek_kind() {
            TokenKind::Let => {
                let span = self.bump().span;
                let (name, _) = self.expect_ident("variable name")?;
                self.expect(&TokenKind::Eq, "'='")?;
                let expr = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "';'")?;
                Ok(Stmt::Let { name, expr, span })
            }
            TokenKind::If => {
                let span = self.bump().span;
                let cond = self.parse_expr()?;
                let then_body = self.parse_block()?;
                let else_body = if matches!(self.peek_kind(), TokenKind::Else) {
                    self.bump();
                    self.parse_block()?
                } else {
                    Vec::new()
                };
                Ok(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                })
            }
            TokenKind::Label(_) => {
                let (label, span) = self.expect_label()?;
                let bind = if matches!(self.peek_kind(), TokenKind::Let) {
                    self.bump();
                    let (bname, _) = self.expect_ident("binding name")?;
                    self.expect(&TokenKind::Eq, "'='")?;
                    Some(bname)
                } else {
                    None
                };
                self.expect(&TokenKind::Perform, "'perform'")?;
                let (effect, _) = self.expect_ident("effect name")?;
                let args = self.parse_arg_list()?;
                let mut handlers = Vec::new();
                if matches!(self.peek_kind(), TokenKind::On) {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                        let arm_span = self.peek().span;
                        let pattern = self.parse_outcome_pattern()?;
                        self.expect(&TokenKind::FatArrow, "'=>'")?;
                        let body = self.parse_block()?;
                        handlers.push(OutcomeArm {
                            pattern,
                            body,
                            span: arm_span,
                        });
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        }
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                self.expect(&TokenKind::Semi, "';'")?;
                Ok(Stmt::Perform {
                    label,
                    bind,
                    effect,
                    args,
                    handlers,
                    span,
                })
            }
            TokenKind::Return => {
                let span = self.bump().span;
                let value = match self.peek_kind() {
                    TokenKind::Ok => {
                        self.bump();
                        if matches!(self.peek_kind(), TokenKind::LParen) {
                            self.bump();
                            if matches!(self.peek_kind(), TokenKind::RParen) {
                                self.bump();
                                ReturnValue::OkUnit
                            } else {
                                let e = self.parse_expr()?;
                                self.expect(&TokenKind::RParen, "')'")?;
                                ReturnValue::OkExpr(e)
                            }
                        } else {
                            ReturnValue::OkUnit
                        }
                    }
                    TokenKind::Err => {
                        self.bump();
                        self.expect(&TokenKind::LParen, "'('")?;
                        let (msg, _) = self.expect_str("error reason string")?;
                        self.expect(&TokenKind::RParen, "')'")?;
                        ReturnValue::ErrMsg(msg)
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            Some(self.peek().span),
                            "E_PARSE",
                            "expected 'Ok' or 'Err(...)' after 'return'",
                        ));
                    }
                };
                self.expect(&TokenKind::Semi, "';'")?;
                Ok(Stmt::Return { value, span })
            }
            TokenKind::Ident(_) => {
                let (field, span) = self.expect_ident("state field")?;
                match self.peek_kind() {
                    TokenKind::Eq => {
                        self.bump();
                        let expr = self.parse_expr()?;
                        self.expect(&TokenKind::Semi, "';'")?;
                        Ok(Stmt::Assign { field, expr, span })
                    }
                    TokenKind::Dot => {
                        self.bump();
                        let (method, mspan) = self.expect_ident("set mutation method")?;
                        self.expect(&TokenKind::LParen, "'('")?;
                        let expr = self.parse_expr()?;
                        self.expect(&TokenKind::RParen, "')'")?;
                        self.expect(&TokenKind::Semi, "';'")?;
                        match method.as_str() {
                            "insert" => Ok(Stmt::SetInsert { field, expr, span }),
                            "remove" => Ok(Stmt::SetRemove { field, expr, span }),
                            _ => Err(Diagnostic::new(
                                Some(mspan),
                                "E_PARSE",
                                format!("unsupported mutation method '.{method}()' (expected insert or remove)"),
                            )),
                        }
                    }
                    _ => Err(Diagnostic::new(
                        Some(self.peek().span),
                        "E_PARSE",
                        "expected '=' or '.insert(...)' / '.remove(...)' after state field",
                    )),
                }
            }
            _ => Err(Diagnostic::new(
                Some(self.peek().span),
                "E_PARSE",
                format!("unexpected statement token {:?}", self.peek_kind()),
            )),
        }
    }

    fn parse_outcome_pattern(&mut self) -> Result<OutcomePattern, Diagnostic> {
        let span = self.peek().span;
        match self.peek_kind() {
            TokenKind::Underscore => {
                self.bump();
                Ok(OutcomePattern::Wildcard)
            }
            TokenKind::Rejected => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Pipe) {
                    self.bump();
                    self.expect(&TokenKind::Ambiguous, "'Ambiguous'")?;
                    Ok(OutcomePattern::Both)
                } else {
                    Ok(OutcomePattern::Rejected)
                }
            }
            TokenKind::Ambiguous => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Pipe) {
                    self.bump();
                    self.expect(&TokenKind::Rejected, "'Rejected'")?;
                    Ok(OutcomePattern::Both)
                } else {
                    Ok(OutcomePattern::Ambiguous)
                }
            }
            _ => Err(Diagnostic::new(
                Some(span),
                "E_PARSE",
                "expected 'Rejected', 'Ambiguous', 'Rejected | Ambiguous', or '_'",
            )),
        }
    }

    fn parse_arg_list(&mut self) -> Result<Vec<Expr>, Diagnostic> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut args = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            args.push(self.parse_expr()?);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Ok(args)
    }

    fn parse_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_or()?;
        while matches!(self.peek_kind(), TokenKind::FatArrow) {
            self.bump();
            let rhs = self.parse_or()?;
            lhs = Expr::Binary {
                op: BinOp::Implies,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek_kind(), TokenKind::OrOr) {
            self.bump();
            let rhs = self.parse_and()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.peek_kind(), TokenKind::AndAnd) {
            self.bump();
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                left: Box::new(lhs),
                right: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let lhs = self.parse_add()?;
        let op = match self.peek_kind() {
            TokenKind::EqEq => Some(BinOp::Eq),
            TokenKind::BangEq => Some(BinOp::Ne),
            TokenKind::LAngle => Some(BinOp::Lt),
            TokenKind::Le => Some(BinOp::Le),
            TokenKind::RAngle => Some(BinOp::Gt),
            TokenKind::Ge => Some(BinOp::Ge),
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs = self.parse_add()?;
            Ok(Expr::Binary {
                op,
                left: Box::new(lhs),
                right: Box::new(rhs),
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_unary()?;
                lhs = Expr::Binary {
                    op,
                    left: Box::new(lhs),
                    right: Box::new(rhs),
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        if matches!(self.peek_kind(), TokenKind::Bang) {
            self.bump();
            let e = self.parse_unary()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Not,
                expr: Box::new(e),
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_primary()?;
        while matches!(self.peek_kind(), TokenKind::Dot) {
            self.bump();
            let (method, _) = self.expect_ident("method name")?;
            let args = self.parse_arg_list()?;
            expr = Expr::MethodCall {
                receiver: Box::new(expr),
                method,
                args,
            };
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::True => {
                self.bump();
                Ok(Expr::Bool(true))
            }
            TokenKind::False => {
                self.bump();
                Ok(Expr::Bool(false))
            }
            TokenKind::Int(v) => {
                self.bump();
                Ok(Expr::U64(v))
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Expr::Str(s))
            }
            TokenKind::None => {
                self.bump();
                Ok(Expr::None)
            }
            TokenKind::Some => {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "')'")?;
                Ok(Expr::Some(Box::new(inner)))
            }
            TokenKind::LParen => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::RParen) {
                    self.bump();
                    Ok(Expr::Unit)
                } else {
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    Ok(e)
                }
            }
            TokenKind::LBrace => {
                self.bump();
                let mut elems = Vec::new();
                while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                    elems.push(self.parse_expr()?);
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RBrace, "'}'")?;
                Ok(Expr::SetLit(elems))
            }
            TokenKind::Ident(name) => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::ColonColon)
                    && matches!(self.peek_next_kind(), Some(TokenKind::Ident(_)))
                {
                    self.bump();
                    let (variant, _) = self.expect_ident("enum variant")?;
                    Ok(Expr::EnumVariant {
                        enum_name: name,
                        variant,
                    })
                } else {
                    Ok(Expr::Ident(name))
                }
            }
            _ => Err(Diagnostic::new(
                Some(tok.span),
                "E_PARSE",
                format!("unexpected expression token {:?}", tok.kind),
            )),
        }
    }
}

fn parse_v_tag(s: &str, span: Span) -> Result<u64, Diagnostic> {
    let rest = s.strip_prefix('v').ok_or_else(|| {
        Diagnostic::new(
            Some(span),
            "E_PARSE_VERSION",
            format!("expected version tag like 'v1', found '{s}'"),
        )
    })?;
    rest.parse::<u64>().map_err(|_| {
        Diagnostic::new(
            Some(span),
            "E_PARSE_VERSION",
            format!("invalid version tag '{s}'"),
        )
    })
}
