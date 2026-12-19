use crate::ast::{
    BinOp, ClusterDecl, ClusterInvariantDecl, ClusterInvariantKind, ClusterLivenessDecl,
    ClusterQuantifier, ClusterRouteDecl, Diagnostic, EffectDecl, EffectKind, Expr, FairnessMode,
    FlowDecl, FnDecl, ImportDecl, InterruptDecl, InvariantDecl, LivenessDecl, MigrateDecl,
    MigrateRule, Module, OpaqueDecl, OutcomeArm, OutcomePattern, Param, QuantifierDomain,
    QuantifierKind, QuorumArm, QuorumBranch, QuorumOutcomePattern, ReturnValue, RouteDelivery,
    Span, StateDecl, StateField, Stmt, StructDecl, TypeDecl, TypeExpr, UnaryOp,
};
use crate::lexer::{Token, TokenKind, tokenize};

pub fn parse_module(src: &str) -> Result<Module, Diagnostic> {
    parse_module_with_options(src, true)
}

/// Parse an `.ilvm` module or shared library module (when `require_state` is `false`, a missing
/// `state { ... }` block synthesizes an empty placeholder state so imported library files can
/// declare only shared `type`, `struct`, `opaque`, `fn`, and `effects`).
pub fn parse_module_with_options(src: &str, require_state: bool) -> Result<Module, Diagnostic> {
    let tokens = tokenize(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_module(require_state)
}

/// Parse a standalone ILVM boolean/value expression (used for CLI `--joint-invariant` and composition specs).
pub fn parse_standalone_expr(src: &str) -> Result<Expr, Diagnostic> {
    let tokens = tokenize(src)?;
    let mut parser = Parser { tokens, pos: 0 };
    let expr = parser.parse_expr()?;
    if !matches!(parser.peek_kind(), TokenKind::Eof) {
        let tok = parser.peek();
        return Err(Diagnostic::new(
            Some(tok.span),
            "E_PARSE",
            format!("unexpected trailing token {:?} in expression", tok.kind),
        ));
    }
    Ok(expr)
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

    fn peek_at_kind(&self, offset: usize) -> Option<&TokenKind> {
        self.tokens.get(self.pos + offset).map(|t| &t.kind)
    }

    fn is_ident_like(kind: &TokenKind) -> bool {
        matches!(
            kind,
            TokenKind::Ident(_)
                | TokenKind::Migrate
                | TokenKind::Version
                | TokenKind::Apply
                | TokenKind::On
                | TokenKind::ReadOnly
                | TokenKind::Mutating
                | TokenKind::State
                | TokenKind::Effects
                | TokenKind::Flow
                | TokenKind::Eventually
        )
    }

    fn looks_like_struct_lit_brace(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::LBrace)
            && self.peek_at_kind(1).is_some_and(Self::is_ident_like)
            && matches!(self.peek_at_kind(2), Some(TokenKind::Colon))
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
            TokenKind::Eventually => Some("eventually".to_string()),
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

    fn parse_module(&mut self, require_state: bool) -> Result<Module, Diagnostic> {
        let mod_span = self.expect(&TokenKind::Module, "'module'")?;
        let (name, _) = self.expect_ident("module name")?;
        self.expect(&TokenKind::Version, "'version'")?;
        let (version, _) = self.expect_int("module version")?;

        let mut imports = Vec::new();
        let mut types = Vec::new();
        let mut structs = Vec::new();
        let mut opaques = Vec::new();
        let mut functions = Vec::new();
        let mut state: Option<StateDecl> = None;
        let mut effects = Vec::new();
        let mut invariants = Vec::new();
        let mut liveness = Vec::new();
        let mut flows = Vec::new();
        let mut interrupts = Vec::new();
        let mut migrations = Vec::new();
        let mut cluster: Option<ClusterDecl> = None;

        while !matches!(self.peek_kind(), TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Ident(s) if s == "import" => {
                    let span = self.bump().span;
                    let (path, _) = self.expect_str("import file path string")?;
                    if matches!(self.peek_kind(), TokenKind::Semi) {
                        self.bump();
                    }
                    imports.push(ImportDecl { path, span });
                }
                TokenKind::Type => match self.parse_type_or_struct_decl()? {
                    ParsedType::Enum(td) => types.push(td),
                    ParsedType::Struct(sd) => structs.push(sd),
                    ParsedType::Opaque(od) => opaques.push(od),
                },
                TokenKind::Ident(s)
                    if s == "opaque"
                        && matches!(self.peek_next_kind(), Some(TokenKind::Type)) =>
                {
                    let span = self.bump().span; // contextual 'opaque'
                    self.expect(&TokenKind::Type, "'type'")?;
                    let (name, _) = self.expect_ident("opaque type name")?;
                    if matches!(self.peek_kind(), TokenKind::Semi) {
                        self.bump();
                    }
                    opaques.push(OpaqueDecl { name, span });
                }
                TokenKind::Ident(s) if s == "fn" => functions.push(self.parse_fn_decl()?),
                TokenKind::Ident(s) if s == "cluster" => {
                    let c = self.parse_cluster_decl()?;
                    if cluster.is_some() {
                        return Err(Diagnostic::new(
                            Some(c.span),
                            "E_PARSE_DUP_CLUSTER",
                            "only one 'cluster' block is allowed per module",
                        ));
                    }
                    cluster = Some(c);
                }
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
                TokenKind::Eventually => liveness.push(self.parse_liveness_decl()?),
                TokenKind::Flow => flows.push(self.parse_flow_decl()?),
                TokenKind::On => interrupts.push(self.parse_interrupt_decl()?),
                TokenKind::Migrate => migrations.push(self.parse_migrate_decl()?),
                _ => {
                    let tok = self.peek();
                    return Err(Diagnostic::new(
                        Some(tok.span),
                        "E_PARSE",
                        format!(
                            "unexpected top-level token {:?} (expected import, type, fn, state, effects, invariant, eventually, flow, on, migrate, or cluster)",
                            tok.kind
                        ),
                    ));
                }
            }
        }

        let state = match state {
            Some(s) => s,
            None if !require_state => StateDecl {
                name: format!("{name}LibState"),
                fields: Vec::new(),
                span: mod_span,
            },
            None => {
                return Err(Diagnostic::new(
                    Some(mod_span),
                    "E_PARSE_NO_STATE",
                    "module must declare a 'state { ... }' block",
                ));
            }
        };

        Ok(Module {
            name,
            version,
            imports,
            types,
            structs,
            opaques,
            functions,
            state,
            effects,
            invariants,
            liveness,
            flows,
            interrupts,
            migrations,
            cluster,
        })
    }

    fn parse_type_or_struct_decl(&mut self) -> Result<ParsedType, Diagnostic> {
        let span = self.expect(&TokenKind::Type, "'type'")?;
        let (name, _) = self.expect_ident("type name")?;
        self.expect(&TokenKind::Eq, "'='")?;
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "opaque") {
            self.bump();
            if matches!(self.peek_kind(), TokenKind::Semi) {
                self.bump();
            }
            return Ok(ParsedType::Opaque(OpaqueDecl { name, span }));
        }
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "struct") {
            self.bump();
            self.expect(&TokenKind::LBrace, "'{'")?;
            let mut fields = Vec::new();
            while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                let fspan = self.peek().span;
                let (fname, _) = self.expect_ident("struct field name")?;
                self.expect(&TokenKind::Colon, "':'")?;
                let fty = self.parse_type_expr()?;
                fields.push(Param {
                    name: fname,
                    ty: fty,
                    span: fspan,
                });
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "'}'")?;
            return Ok(ParsedType::Struct(StructDecl { name, fields, span }));
        }
        self.expect(&TokenKind::Enum, "'enum' or 'struct'")?;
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
        Ok(ParsedType::Enum(TypeDecl {
            name,
            variants,
            span,
        }))
    }

    fn parse_fn_decl(&mut self) -> Result<FnDecl, Diagnostic> {
        let span = self.bump().span; // contextual 'fn'
        let (name, _) = self.expect_ident("function name")?;
        let params = self.parse_param_list()?;
        self.expect(&TokenKind::Arrow, "'->'")?;
        let ret = self.parse_type_expr()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let body = self.parse_expr()?;
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(FnDecl {
            name,
            params,
            ret,
            body,
            span,
        })
    }

    fn parse_interrupt_decl(&mut self) -> Result<InterruptDecl, Diagnostic> {
        let span = self.expect(&TokenKind::On, "'on'")?;
        let (name, _) = self.expect_ident("interrupt signal name")?;
        let (while_kw, wspan) = self.expect_ident("'while'")?;
        if while_kw != "while" {
            return Err(Diagnostic::new(
                Some(wspan),
                "E_PARSE",
                format!("expected 'while' in 'on <signal> while @<checkpoint>', found '{while_kw}'"),
            ));
        }
        let (checkpoint, _) = self.expect_label()?;
        let body = self.parse_block()?;
        Ok(InterruptDecl {
            name,
            checkpoint,
            body,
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
            "map" => {
                self.expect(&TokenKind::LAngle, "'<'")?;
                let k = self.parse_type_expr()?;
                self.expect(&TokenKind::Comma, "','")?;
                let v = self.parse_type_expr()?;
                self.expect(&TokenKind::RAngle, "'>'")?;
                Ok(TypeExpr::Map(Box::new(k), Box::new(v)))
            }
            "option" => {
                self.expect(&TokenKind::LAngle, "'<'")?;
                let inner = self.parse_type_expr()?;
                self.expect(&TokenKind::RAngle, "'>'")?;
                Ok(TypeExpr::Option(Box::new(inner)))
            }
            "secret" => {
                self.expect(&TokenKind::LAngle, "'<'")?;
                let inner = self.parse_type_expr()?;
                self.expect(&TokenKind::RAngle, "'>'")?;
                Ok(TypeExpr::Secret(Box::new(inner)))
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
            let mut lease = false;
            let mut hidden = false;
            let mut guarded_by: Option<String> = None;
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
                    TokenKind::Ident(s)
                        if s == "lease" && !matches!(self.peek_next_kind(), Some(TokenKind::Colon)) =>
                    {
                        self.bump();
                        lease = true;
                    }
                    TokenKind::Ident(s)
                        if s == "hidden" && !matches!(self.peek_next_kind(), Some(TokenKind::Colon)) =>
                    {
                        self.bump();
                        hidden = true;
                    }
                    TokenKind::Ident(s)
                        if s == "guarded_by"
                            && matches!(self.peek_next_kind(), Some(TokenKind::LParen)) =>
                    {
                        self.bump();
                        self.expect(&TokenKind::LParen, "'('")?;
                        let (lock_name, _) = self.expect_ident("guarding lock field name")?;
                        self.expect(&TokenKind::RParen, "')'")?;
                        guarded_by = Some(lock_name);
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
                lease,
                guarded_by,
                hidden,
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
            let stale_allowed = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "stale_allowed")
                && !matches!(self.peek_next_kind(), Some(TokenKind::LParen))
            {
                self.bump();
                true
            } else {
                false
            };
            let idempotent_key = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "idempotent")
                && matches!(self.peek_next_kind(), Some(TokenKind::LParen))
                && !matches!(self.peek_at_kind(3), Some(TokenKind::Colon))
            {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                let (kname, _) = self.expect_ident("idempotency key parameter name")?;
                self.expect(&TokenKind::RParen, "')'")?;
                Some(kname)
            } else {
                None
            };
            let (name, _) = self.expect_ident("effect name")?;
            let params = self.parse_param_list()?;
            self.expect(&TokenKind::Arrow, "'->'")?;
            let ret = self.parse_type_expr()?;
            let mut rejects = None;
            let mut requires_cap = None;
            let mut reveals = Vec::new();
            loop {
                if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "rejects") {
                    self.bump();
                    rejects = Some(self.parse_type_expr()?);
                } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "requires_cap") {
                    self.bump();
                    self.expect(&TokenKind::LParen, "'('")?;
                    let (cap, _) = self.expect_ident("capability name")?;
                    self.expect(&TokenKind::RParen, "')'")?;
                    requires_cap = Some(cap);
                } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "reveals") {
                    self.bump();
                    self.expect(&TokenKind::LParen, "'('")?;
                    while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                        let (rf, _) = self.expect_ident("revealed hidden field name")?;
                        reveals.push(rf);
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')'")?;
                } else {
                    break;
                }
            }
            let apply = if matches!(self.peek_kind(), TokenKind::Apply) {
                self.bump();
                self.parse_block()?
            } else {
                Vec::new()
            };
            self.expect(&TokenKind::Semi, "';'")?;
            decls.push(EffectDecl {
                kind,
                stale_allowed,
                idempotent_key,
                name,
                params,
                ret,
                rejects,
                requires_cap,
                reveals,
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

    fn parse_liveness_decl(&mut self) -> Result<LivenessDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Eventually, "'eventually'")?;
        let mut fairness = None;
        if let TokenKind::Ident(ref s) = self.peek_kind().clone()
            && matches!(s.as_str(), "unfair" | "weak_fair" | "strong_fair")
            && matches!(self.peek_next_kind(), Some(TokenKind::Ident(_)))
        {
            fairness = FairnessMode::parse(s);
            self.bump();
        }
        let (id, _) = self.expect_ident("liveness property ID")?;
        let (description, _) = self.expect_str("plain-language business description")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let first = self.parse_expr()?;
        let (trigger, goal) = if matches!(self.peek_kind(), TokenKind::TildeArrow) {
            self.bump();
            let goal = self.parse_expr()?;
            (Some(first), goal)
        } else {
            (None, first)
        };
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(LivenessDecl {
            id,
            description,
            fairness,
            trigger,
            goal,
            span,
        })
    }

    fn parse_cluster_decl(&mut self) -> Result<ClusterDecl, Diagnostic> {
        let span = self.bump().span; // contextual 'cluster'
        let (n, nspan) = self.expect_int("cluster node count (>= 2)")?;
        if n < 2 {
            return Err(Diagnostic::new(
                Some(nspan),
                "E_CLUSTER_NODES",
                format!("cluster node count must be >= 2, found {n}"),
            ));
        }
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut routes = Vec::new();
        let mut durable_fields = Vec::new();
        let mut invariants = Vec::new();
        let mut liveness = Vec::new();

        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            match self.peek_kind().clone() {
                TokenKind::Ident(ref kw) if kw == "route" => {
                    let rspan = self.bump().span;
                    let mut delivery = RouteDelivery::Broadcast;
                    if let TokenKind::Ident(ref mode) = self.peek_kind().clone()
                        && (mode == "broadcast" || mode == "unicast" || mode == "reply")
                        && !matches!(self.peek_next_kind(), Some(TokenKind::Arrow))
                    {
                        delivery = match mode.as_str() {
                            "unicast" => RouteDelivery::Unicast,
                            "reply" => RouteDelivery::Reply,
                            _ => RouteDelivery::Broadcast,
                        };
                        self.bump();
                    }
                    let (effect, _) = self.expect_ident("sender effect name")?;
                    self.expect(&TokenKind::Arrow, "'->'")?;
                    let (target_flow, _) = self.expect_ident("receiver flow name")?;
                    self.expect(&TokenKind::Semi, "';'")?;
                    routes.push(ClusterRouteDecl {
                        effect,
                        delivery,
                        target_flow,
                        span: rspan,
                    });
                }
                TokenKind::Ident(ref kw) if kw == "durable" => {
                    self.bump();
                    while !matches!(self.peek_kind(), TokenKind::Semi | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident("durable field name")?;
                        durable_fields.push(fname);
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::Semi, "';'")?;
                }
                TokenKind::Ident(ref kw)
                    if matches!(
                        kw.as_str(),
                        "at_most_one" | "agreement" | "quorum_support" | "all_nodes"
                    ) =>
                {
                    let kind_kw = kw.clone();
                    let ispan = self.bump().span;
                    let min_nodes = if kind_kw == "quorum_support" {
                        self.expect(&TokenKind::LParen, "'('")?;
                        let (k, _) = self.expect_int("quorum support node count")?;
                        self.expect(&TokenKind::RParen, "')'")?;
                        k as usize
                    } else {
                        0
                    };
                    let (id, _) = self.expect_ident("cluster invariant ID")?;
                    let (description, _) = self.expect_str("cluster invariant description")?;
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    let kind = match kind_kw.as_str() {
                        "at_most_one" => ClusterInvariantKind::AtMostOne {
                            pred: self.parse_expr()?,
                        },
                        "all_nodes" => ClusterInvariantKind::AllNodes {
                            pred: self.parse_expr()?,
                        },
                        "agreement" => {
                            let full = self.parse_expr()?;
                            let (guard, value) = match full {
                                Expr::Binary {
                                    op: BinOp::Implies,
                                    left,
                                    right,
                                } => (*left, *right),
                                other => {
                                    self.expect(&TokenKind::FatArrow, "'=>'")?;
                                    (other, self.parse_expr()?)
                                }
                            };
                            ClusterInvariantKind::Agreement { guard, value }
                        }
                        "quorum_support" => {
                            let full = self.parse_expr()?;
                            let (guard, witness) = match full {
                                Expr::Binary {
                                    op: BinOp::Implies,
                                    left,
                                    right,
                                } => (*left, *right),
                                other => {
                                    self.expect(&TokenKind::FatArrow, "'=>'")?;
                                    (other, self.parse_expr()?)
                                }
                            };
                            ClusterInvariantKind::QuorumSupport {
                                guard,
                                witness,
                                min_nodes,
                            }
                        }
                        _ => unreachable!(),
                    };
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    invariants.push(ClusterInvariantDecl {
                        id,
                        description,
                        kind,
                        span: ispan,
                    });
                }
                TokenKind::Eventually => {
                    let lspan = self.bump().span;
                    let mut fairness = None;
                    if let TokenKind::Ident(ref s) = self.peek_kind().clone()
                        && matches!(s.as_str(), "unfair" | "weak_fair" | "strong_fair")
                        && matches!(self.peek_next_kind(), Some(TokenKind::Ident(_)))
                    {
                        fairness = FairnessMode::parse(s);
                        self.bump();
                    }
                    let (id, _) = self.expect_ident("cluster liveness ID")?;
                    let (description, _) = self.expect_str("cluster liveness description")?;
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    let first = self.parse_cluster_quantified_pred()?;
                    let (trigger, (goal_quantifier, goal)) =
                        if matches!(self.peek_kind(), TokenKind::TildeArrow) {
                            self.bump();
                            let goal = self.parse_cluster_quantified_pred()?;
                            (Some(first), goal)
                        } else {
                            (None, first)
                        };
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    liveness.push(ClusterLivenessDecl {
                        id,
                        description,
                        fairness,
                        trigger,
                        goal_quantifier,
                        goal,
                        span: lspan,
                    });
                }
                other => {
                    let tok = self.peek();
                    return Err(Diagnostic::new(
                        Some(tok.span),
                        "E_PARSE",
                        format!(
                            "unexpected token {:?} inside cluster block (expected route, durable, at_most_one, agreement, quorum_support, all_nodes, or eventually)",
                            other
                        ),
                    ));
                }
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ClusterDecl {
            node_count: n as usize,
            routes,
            durable_fields,
            invariants,
            liveness,
            span,
        })
    }

    fn parse_cluster_quantified_pred(&mut self) -> Result<(ClusterQuantifier, Expr), Diagnostic> {
        if let TokenKind::Ident(ref q) = self.peek_kind().clone()
            && (q == "any" || q == "all")
            && matches!(self.peek_next_kind(), Some(TokenKind::LParen))
        {
            let quant = if q == "any" {
                ClusterQuantifier::AnyNode
            } else {
                ClusterQuantifier::AllNodes
            };
            self.bump();
            self.expect(&TokenKind::LParen, "'('")?;
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::RParen, "')'")?;
            return Ok((quant, expr));
        }
        Ok((ClusterQuantifier::AnyNode, self.parse_expr()?))
    }

    fn parse_flow_decl(&mut self) -> Result<FlowDecl, Diagnostic> {
        let span = self.expect(&TokenKind::Flow, "'flow'")?;
        let (name, _) = self.expect_ident("flow name")?;
        let params = self.parse_param_list()?;
        let mut required_caps = Vec::new();
        let mut reveals = Vec::new();
        loop {
            if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "requires_cap") {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                    let (cap, _) = self.expect_ident("capability name")?;
                    required_caps.push(cap);
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
            } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "reveals") {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                    let (rf, _) = self.expect_ident("revealed hidden field name")?;
                    reveals.push(rf);
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
            } else {
                break;
            }
        }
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
            required_caps,
            reveals,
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
                if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "quorum") {
                    return self.parse_quorum_stmt(label, span);
                }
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
            TokenKind::Ident(kw)
                if kw == "for" && self.peek_next_kind().is_some_and(Self::is_ident_like) =>
            {
                let span = self.bump().span;
                let (var, _) = self.expect_ident("loop variable")?;
                let domain = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "in") {
                    self.bump();
                    let dom_expr = self.parse_postfix()?;
                    QuantifierDomain::Expr(Box::new(dom_expr))
                } else {
                    self.expect(&TokenKind::Colon, "'in' or ':'")?;
                    let (ename, _) = self.expect_ident("finite enum type name")?;
                    QuantifierDomain::EnumType(ename)
                };
                let body = self.parse_block()?;
                Ok(Stmt::For {
                    var,
                    domain,
                    body,
                    span,
                })
            }
            TokenKind::Ident(_)
            | TokenKind::Migrate
            | TokenKind::Version
            | TokenKind::Apply
            | TokenKind::On
            | TokenKind::ReadOnly
            | TokenKind::Mutating
            | TokenKind::State
            | TokenKind::Effects
            | TokenKind::Flow
            | TokenKind::Eventually => {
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
                        let (method, mspan) = self.expect_ident("collection mutation method")?;
                        self.expect(&TokenKind::LParen, "'('")?;
                        let first_expr = self.parse_expr()?;
                        let second_expr = if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                            Some(self.parse_expr()?)
                        } else {
                            None
                        };
                        self.expect(&TokenKind::RParen, "')'")?;
                        self.expect(&TokenKind::Semi, "';'")?;
                        match (method.as_str(), second_expr) {
                            ("insert", None) => Ok(Stmt::SetInsert {
                                field,
                                expr: first_expr,
                                span,
                            }),
                            ("insert", Some(val)) => Ok(Stmt::MapInsert {
                                field,
                                key: first_expr,
                                value: val,
                                span,
                            }),
                            ("remove", None) => Ok(Stmt::SetRemove {
                                field,
                                expr: first_expr,
                                span,
                            }),
                            _ => Err(Diagnostic::new(
                                Some(mspan),
                                "E_PARSE",
                                format!("unsupported mutation method '.{method}(...)' (expected insert(x), insert(k, v), or remove(x))"),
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
                if matches!(self.peek_kind(), TokenKind::LParen) {
                    self.bump();
                    let bind = if matches!(self.peek_kind(), TokenKind::Underscore) {
                        self.bump();
                        None
                    } else {
                        let (bname, _) = self.expect_ident("rejected error code binding")?;
                        Some(bname)
                    };
                    self.expect(&TokenKind::RParen, "')'")?;
                    if let Some(bname) = bind {
                        Ok(OutcomePattern::RejectedBind(bname))
                    } else {
                        Ok(OutcomePattern::Rejected)
                    }
                } else if matches!(self.peek_kind(), TokenKind::Pipe) {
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

    fn parse_quorum_stmt(&mut self, label: String, span: Span) -> Result<Stmt, Diagnostic> {
        self.bump(); // consume contextual 'quorum'
        self.expect(&TokenKind::LParen, "'('")?;
        let (required_u64, _) = self.expect_int("quorum threshold k")?;
        let (of_kw, of_span) = self.expect_ident("'of'")?;
        if of_kw != "of" {
            return Err(Diagnostic::new(
                Some(of_span),
                "E_PARSE",
                format!("expected 'of' in quorum(k of n), found '{of_kw}'"),
            ));
        }
        let (total_u64, _) = self.expect_int("quorum total n")?;
        self.expect(&TokenKind::RParen, "')'")?;
        self.expect(&TokenKind::LBrace, "'{'")?;

        let mut branches = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            let bspan = self.expect(&TokenKind::Perform, "'perform'")?;
            let (effect, _) = self.expect_ident("effect name")?;
            let args = self.parse_arg_list()?;
            self.expect(&TokenKind::Semi, "';'")?;
            branches.push(QuorumBranch {
                effect,
                args,
                span: bspan,
            });
        }
        self.expect(&TokenKind::RBrace, "'}'")?;

        let mut handlers = Vec::new();
        if matches!(self.peek_kind(), TokenKind::On) {
            self.bump();
            self.expect(&TokenKind::LBrace, "'{'")?;
            while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                let arm_span = self.peek().span;
                let pattern = self.parse_quorum_outcome_pattern()?;
                self.expect(&TokenKind::FatArrow, "'=>'")?;
                let body = self.parse_block()?;
                handlers.push(QuorumArm {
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

        Ok(Stmt::Quorum {
            label,
            required: required_u64 as usize,
            total: total_u64 as usize,
            branches,
            handlers,
            span,
        })
    }

    fn parse_quorum_outcome_pattern(&mut self) -> Result<QuorumOutcomePattern, Diagnostic> {
        let span = self.peek().span;
        match self.peek_kind() {
            TokenKind::Underscore => {
                self.bump();
                Ok(QuorumOutcomePattern::Wildcard)
            }
            TokenKind::Ident(s) if s == "QuorumMet" => {
                self.bump();
                Ok(QuorumOutcomePattern::QuorumMet)
            }
            TokenKind::Ident(s) if s == "QuorumFailed" => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Pipe) {
                    self.bump();
                    self.expect(&TokenKind::Ambiguous, "'Ambiguous'")?;
                    Ok(QuorumOutcomePattern::FailedOrAmbiguous)
                } else {
                    Ok(QuorumOutcomePattern::QuorumFailed)
                }
            }
            TokenKind::Ambiguous => {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Pipe) {
                    self.bump();
                    let (kw, kspan) = self.expect_ident("'QuorumFailed'")?;
                    if kw != "QuorumFailed" {
                        return Err(Diagnostic::new(
                            Some(kspan),
                            "E_PARSE",
                            format!("expected 'QuorumFailed' after 'Ambiguous |', found '{kw}'"),
                        ));
                    }
                    Ok(QuorumOutcomePattern::FailedOrAmbiguous)
                } else {
                    Ok(QuorumOutcomePattern::Ambiguous)
                }
            }
            _ => Err(Diagnostic::new(
                Some(span),
                "E_PARSE",
                "expected 'QuorumMet', 'QuorumFailed', 'Ambiguous', 'QuorumFailed | Ambiguous', or '_'",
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
            let (member, _) = self.expect_ident("field or method name")?;
            if matches!(self.peek_kind(), TokenKind::LParen) {
                let args = self.parse_arg_list()?;
                expr = Expr::MethodCall {
                    receiver: Box::new(expr),
                    method: member,
                    args,
                };
            } else {
                expr = Expr::FieldAccess {
                    receiver: Box::new(expr),
                    field: member,
                };
            }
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
            TokenKind::If => {
                self.bump();
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let then_expr = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "'}'")?;
                self.expect(&TokenKind::Else, "'else'")?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let else_expr = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "'}'")?;
                Ok(Expr::IfExpr {
                    cond: Box::new(cond),
                    then_expr: Box::new(then_expr),
                    else_expr: Box::new(else_expr),
                })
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
                if matches!(self.peek_kind(), TokenKind::RBrace) {
                    self.bump();
                    return Ok(Expr::SetLit(Vec::new()));
                }
                let first = self.parse_expr()?;
                if matches!(self.peek_kind(), TokenKind::Colon) {
                    self.bump();
                    let first_val = self.parse_expr()?;
                    let mut entries = vec![(first, first_val)];
                    while matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                        if matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                            break;
                        }
                        let k = self.parse_expr()?;
                        self.expect(&TokenKind::Colon, "':'")?;
                        let v = self.parse_expr()?;
                        entries.push((k, v));
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    Ok(Expr::MapLit(entries))
                } else {
                    let mut elems = vec![first];
                    while matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                        if matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                            break;
                        }
                        elems.push(self.parse_expr()?);
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    Ok(Expr::SetLit(elems))
                }
            }
            TokenKind::Ident(ref kw)
                if (kw == "forall" || kw == "exists")
                    && self.peek_next_kind().is_some_and(Self::is_ident_like) =>
            {
                let qkind = if kw == "forall" {
                    QuantifierKind::ForAll
                } else {
                    QuantifierKind::Exists
                };
                self.bump();
                let (var, _) = self.expect_ident("quantifier variable")?;
                let domain = if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "in") {
                    self.bump();
                    let dom_expr = self.parse_postfix()?;
                    QuantifierDomain::Expr(Box::new(dom_expr))
                } else {
                    self.expect(&TokenKind::Colon, "'in' or ':'")?;
                    let (ename, _) = self.expect_ident("finite enum type name")?;
                    QuantifierDomain::EnumType(ename)
                };
                self.expect(&TokenKind::Colon, "':' before quantifier body")?;
                let body = self.parse_expr()?;
                Ok(Expr::Quantifier {
                    kind: qkind,
                    var,
                    domain,
                    body: Box::new(body),
                })
            }
            TokenKind::Ident(_)
            | TokenKind::Migrate
            | TokenKind::Version
            | TokenKind::Apply
            | TokenKind::On
            | TokenKind::ReadOnly
            | TokenKind::Mutating
            | TokenKind::State
            | TokenKind::Effects
            | TokenKind::Flow
            | TokenKind::Eventually => {
                let (name, _) = self.expect_ident("identifier")?;
                if matches!(self.peek_kind(), TokenKind::ColonColon)
                    && self.peek_next_kind().is_some_and(Self::is_ident_like)
                {
                    self.bump();
                    let (variant, _) = self.expect_ident("enum variant")?;
                    Ok(Expr::EnumVariant {
                        enum_name: name,
                        variant,
                    })
                } else if matches!(self.peek_kind(), TokenKind::LParen) {
                    let args = self.parse_arg_list()?;
                    if name == "secret" && args.len() == 1 {
                        Ok(Expr::Secret(Box::new(args.into_iter().next().unwrap())))
                    } else if name == "opaque" && args.is_empty() {
                        Ok(Expr::Opaque(None))
                    } else if name == "opaque" && args.len() == 1 {
                        if let Expr::Ident(tname) = args.into_iter().next().unwrap() {
                            Ok(Expr::Opaque(Some(tname)))
                        } else {
                            Err(Diagnostic::new(
                                Some(tok.span),
                                "E_PARSE",
                                "opaque(...) expects either no arguments or an opaque type name",
                            ))
                        }
                    } else {
                        Ok(Expr::FnCall { name, args })
                    }
                } else if self.looks_like_struct_lit_brace() {
                    self.bump(); // '{'
                    let mut fields = Vec::new();
                    while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident("struct field name")?;
                        self.expect(&TokenKind::Colon, "':'")?;
                        let fval = self.parse_expr()?;
                        fields.push((fname, fval));
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    Ok(Expr::StructLit {
                        struct_name: name,
                        fields,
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

enum ParsedType {
    Enum(TypeDecl),
    Struct(StructDecl),
    Opaque(OpaqueDecl),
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
