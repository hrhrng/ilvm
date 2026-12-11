use stateright::{Checker, Model, Property};

// ---------------------------------------------------------------------------
// 1. TCommit (RM = {0, 1, 2})
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum RmState {
    Working,
    Prepared,
    Committed,
    Aborted,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct TCommitState {
    rm: [RmState; 3],
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum TCommitAction {
    Prepare(usize),
    Commit(usize),
    Abort(usize),
}

struct TCommitModel;

impl Model for TCommitModel {
    type State = TCommitState;
    type Action = TCommitAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![TCommitState {
            rm: [RmState::Working; 3],
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        let can_commit = state
            .rm
            .iter()
            .all(|s| matches!(s, RmState::Prepared | RmState::Committed));
        let not_committed = state.rm.iter().all(|s| *s != RmState::Committed);
        for i in 0..3 {
            if state.rm[i] == RmState::Working {
                actions.push(TCommitAction::Prepare(i));
            }
            if can_commit && state.rm[i] == RmState::Prepared {
                actions.push(TCommitAction::Commit(i));
            }
            if not_committed && matches!(state.rm[i], RmState::Working | RmState::Prepared) {
                actions.push(TCommitAction::Abort(i));
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            TCommitAction::Prepare(i) => next.rm[i] = RmState::Prepared,
            TCommitAction::Commit(i) => next.rm[i] = RmState::Committed,
            TCommitAction::Abort(i) => next.rm[i] = RmState::Aborted,
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("tc_consistent", |_, s: &TCommitState| {
            let any_aborted = s.rm.contains(&RmState::Aborted);
            let any_committed = s.rm.contains(&RmState::Committed);
            !(any_aborted && any_committed)
        })]
    }
}

// ---------------------------------------------------------------------------
// 2. TwoPhase (RM = {0, 1, 2})
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum TmState {
    Init,
    Committed,
    Aborted,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct TwoPhaseState {
    rm: [RmState; 3],
    tm_state: TmState,
    tm_prepared: u8,
    msg_prepared: u8,
    msg_commit: bool,
    msg_abort: bool,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum TwoPhaseAction {
    TmRcvPrepared(usize),
    TmCommit,
    TmAbort,
    RmPrepare(usize),
    RmChooseAbort(usize),
    RmRcvCommit(usize),
    RmRcvAbort(usize),
}

struct TwoPhaseModel;

impl Model for TwoPhaseModel {
    type State = TwoPhaseState;
    type Action = TwoPhaseAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![TwoPhaseState {
            rm: [RmState::Working; 3],
            tm_state: TmState::Init,
            tm_prepared: 0,
            msg_prepared: 0,
            msg_commit: false,
            msg_abort: false,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        if state.tm_state == TmState::Init {
            for i in 0..3 {
                if (state.msg_prepared & (1 << i)) != 0 {
                    actions.push(TwoPhaseAction::TmRcvPrepared(i));
                }
            }
            if state.tm_prepared == 0b111 {
                actions.push(TwoPhaseAction::TmCommit);
            }
            actions.push(TwoPhaseAction::TmAbort);
        }
        for i in 0..3 {
            if state.rm[i] == RmState::Working {
                actions.push(TwoPhaseAction::RmPrepare(i));
                actions.push(TwoPhaseAction::RmChooseAbort(i));
            }
            if state.msg_commit {
                actions.push(TwoPhaseAction::RmRcvCommit(i));
            }
            if state.msg_abort {
                actions.push(TwoPhaseAction::RmRcvAbort(i));
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            TwoPhaseAction::TmRcvPrepared(i) => next.tm_prepared |= 1 << i,
            TwoPhaseAction::TmCommit => {
                next.tm_state = TmState::Committed;
                next.msg_commit = true;
            }
            TwoPhaseAction::TmAbort => {
                next.tm_state = TmState::Aborted;
                next.msg_abort = true;
            }
            TwoPhaseAction::RmPrepare(i) => {
                next.rm[i] = RmState::Prepared;
                next.msg_prepared |= 1 << i;
            }
            TwoPhaseAction::RmChooseAbort(i) => next.rm[i] = RmState::Aborted,
            TwoPhaseAction::RmRcvCommit(i) => next.rm[i] = RmState::Committed,
            TwoPhaseAction::RmRcvAbort(i) => next.rm[i] = RmState::Aborted,
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("tc_consistent", |_, s: &TwoPhaseState| {
            !(s.rm.contains(&RmState::Aborted) && s.rm.contains(&RmState::Committed))
        })]
    }
}

// ---------------------------------------------------------------------------
// 3. Lock (2 processes)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum LockPc {
    L0,
    L1,
    Cs,
    L2,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct LockState {
    lock_free: bool,
    pc: [LockPc; 2],
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ProcStep(usize);

struct LockModel;

impl Model for LockModel {
    type State = LockState;
    type Action = ProcStep;

    fn init_states(&self) -> Vec<Self::State> {
        vec![LockState {
            lock_free: true,
            pc: [LockPc::L0; 2],
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        for i in 0..2 {
            match state.pc[i] {
                LockPc::L0 | LockPc::Cs | LockPc::L2 => actions.push(ProcStep(i)),
                LockPc::L1 if state.lock_free => actions.push(ProcStep(i)),
                LockPc::L1 => {}
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        let i = action.0;
        match next.pc[i] {
            LockPc::L0 => next.pc[i] = LockPc::L1,
            LockPc::L1 => {
                next.lock_free = false;
                next.pc[i] = LockPc::Cs;
            }
            LockPc::Cs => next.pc[i] = LockPc::L2,
            LockPc::L2 => {
                next.lock_free = true;
                next.pc[i] = LockPc::L0;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("lock_inv", |_, s: &LockState| {
            let in0 = matches!(s.pc[0], LockPc::Cs | LockPc::L2);
            let in1 = matches!(s.pc[1], LockPc::Cs | LockPc::L2);
            !(in0 && in1) && (!(in0 || in1) || !s.lock_free)
        })]
    }
}

// ---------------------------------------------------------------------------
// 4. Peterson (2 processes)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum PetPc {
    A0,
    A1,
    A2,
    A3,
    Cs,
    A4,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct PetersonState {
    c: [bool; 2],
    turn: usize,
    pc: [PetPc; 2],
}

struct PetersonModel;

impl Model for PetersonModel {
    type State = PetersonState;
    type Action = ProcStep;

    fn init_states(&self) -> Vec<Self::State> {
        vec![PetersonState {
            c: [false; 2],
            turn: 0,
            pc: [PetPc::A0; 2],
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        for i in 0..2 {
            let other = 1 - i;
            match state.pc[i] {
                PetPc::A3 if !state.c[other] || state.turn == i => actions.push(ProcStep(i)),
                PetPc::A3 => {}
                _ => actions.push(ProcStep(i)),
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        let i = action.0;
        match next.pc[i] {
            PetPc::A0 => next.pc[i] = PetPc::A1,
            PetPc::A1 => {
                next.c[i] = true;
                next.pc[i] = PetPc::A2;
            }
            PetPc::A2 => {
                next.turn = 1 - i;
                next.pc[i] = PetPc::A3;
            }
            PetPc::A3 => next.pc[i] = PetPc::Cs,
            PetPc::Cs => next.pc[i] = PetPc::A4,
            PetPc::A4 => {
                next.c[i] = false;
                next.pc[i] = PetPc::A0;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("peterson_inv", |_, s: &PetersonState| {
            let in_cs = |p: PetPc| matches!(p, PetPc::Cs | PetPc::A4);
            let active = |p: PetPc| matches!(p, PetPc::A2 | PetPc::A3 | PetPc::Cs | PetPc::A4);
            (s.c[0] == active(s.pc[0]))
                && (s.c[1] == active(s.pc[1]))
                && (!in_cs(s.pc[0]) || s.turn == 0 || matches!(s.pc[1], PetPc::A0 | PetPc::A1 | PetPc::A2))
                && (!in_cs(s.pc[1]) || s.turn == 1 || matches!(s.pc[0], PetPc::A0 | PetPc::A1 | PetPc::A2))
                && !(in_cs(s.pc[0]) && in_cs(s.pc[1]))
        })]
    }
}

// ---------------------------------------------------------------------------
// 5. CigaretteSmokers
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Offer {
    Empty,
    MatchesPaper,
    MatchesTobacco,
    PaperTobacco,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SmokersState {
    smoke: [bool; 3],
    dealer: Offer,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum SmokersAction {
    StartSmoking,
    StopSmoking(Offer),
}

struct SmokersModel;

impl Model for SmokersModel {
    type State = SmokersState;
    type Action = SmokersAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![SmokersState {
            smoke: [false; 3],
            dealer: Offer::MatchesPaper,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        if state.dealer != Offer::Empty {
            actions.push(SmokersAction::StartSmoking);
        } else {
            actions.push(SmokersAction::StopSmoking(Offer::MatchesPaper));
            actions.push(SmokersAction::StopSmoking(Offer::MatchesTobacco));
            actions.push(SmokersAction::StopSmoking(Offer::PaperTobacco));
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            SmokersAction::StartSmoking => {
                next.smoke = match state.dealer {
                    Offer::PaperTobacco => [true, false, false],
                    Offer::MatchesTobacco => [false, true, false],
                    Offer::MatchesPaper => [false, false, true],
                    Offer::Empty => [false, false, false],
                };
                next.dealer = Offer::Empty;
            }
            SmokersAction::StopSmoking(o) => {
                next.smoke = [false; 3];
                next.dealer = o;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("at_most_one", |_, s: &SmokersState| {
            s.smoke.iter().filter(|b| **b).count() <= 1
        })]
    }
}

// ---------------------------------------------------------------------------
// 6. DieHard
// ---------------------------------------------------------------------------
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct DieHardState {
    big: u64,
    small: u64,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum DieHardAction {
    FillSmall,
    FillBig,
    EmptySmall,
    EmptyBig,
    SmallToBig,
    BigToSmall,
}

struct DieHardModel;

impl Model for DieHardModel {
    type State = DieHardState;
    type Action = DieHardAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![DieHardState { big: 0, small: 0 }]
    }

    fn actions(&self, _state: &Self::State, actions: &mut Vec<Self::Action>) {
        actions.extend([
            DieHardAction::FillSmall,
            DieHardAction::FillBig,
            DieHardAction::EmptySmall,
            DieHardAction::EmptyBig,
            DieHardAction::SmallToBig,
            DieHardAction::BigToSmall,
        ]);
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            DieHardAction::FillSmall => next.small = 3,
            DieHardAction::FillBig => next.big = 5,
            DieHardAction::EmptySmall => next.small = 0,
            DieHardAction::EmptyBig => next.big = 0,
            DieHardAction::SmallToBig => {
                let nb = (state.big + state.small).min(5);
                next.small = state.small - (nb - state.big);
                next.big = nb;
            }
            DieHardAction::BigToSmall => {
                let ns = (state.big + state.small).min(3);
                next.big = state.big - (ns - state.small);
                next.small = ns;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("type_ok", |_, s: &DieHardState| {
            s.small <= 3 && s.big <= 5
        })]
    }
}

// ---------------------------------------------------------------------------
// 7. EWD840 (N = 3)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Color {
    White,
    Black,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Ewd840State {
    active: [bool; 3],
    color: [Color; 3],
    tpos: usize,
    tcolor: Color,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Ewd840Action {
    InitiateProbe,
    PassToken(usize),
    SendMsg(usize, usize),
    Deactivate(usize),
}

struct Ewd840Model;

impl Model for Ewd840Model {
    type State = Ewd840State;
    type Action = Ewd840Action;

    fn init_states(&self) -> Vec<Self::State> {
        vec![Ewd840State {
            active: [true; 3],
            color: [Color::White; 3],
            tpos: 0,
            tcolor: Color::Black,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        if state.tpos == 0 && (state.tcolor == Color::Black || state.color[0] == Color::Black) {
            actions.push(Ewd840Action::InitiateProbe);
        }
        for i in [1usize, 2] {
            if state.tpos == i
                && (!state.active[i] || state.color[i] == Color::Black || state.tcolor == Color::Black)
            {
                actions.push(Ewd840Action::PassToken(i));
            }
        }
        for src in 0..3 {
            if state.active[src] {
                actions.push(Ewd840Action::Deactivate(src));
                for dst in 0..3 {
                    if src != dst {
                        actions.push(Ewd840Action::SendMsg(src, dst));
                    }
                }
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            Ewd840Action::InitiateProbe => {
                next.tpos = 2;
                next.tcolor = Color::White;
                next.color[0] = Color::White;
            }
            Ewd840Action::PassToken(i) => {
                next.tpos = i - 1;
                if state.color[i] == Color::Black {
                    next.tcolor = Color::Black;
                }
                next.color[i] = Color::White;
            }
            Ewd840Action::SendMsg(src, dst) => {
                next.active[dst] = true;
                if dst > src {
                    next.color[src] = Color::Black;
                }
            }
            Ewd840Action::Deactivate(n) => {
                next.active[n] = false;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("termination_detection", |_, s: &Ewd840State| {
            let detected = s.tpos == 0
                && s.tcolor == Color::White
                && s.color[0] == Color::White
                && !s.active[0];
            !detected || s.active.iter().all(|a| !*a)
        })]
    }
}

// ---------------------------------------------------------------------------
// 8. MissionariesAndCannibals (Counterexample synthesis)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Bank {
    East,
    West,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct McState {
    boat: Bank,
    east_m: u64,
    east_c: u64,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct McAction(u64, u64);

struct McModel;

fn bank_safe(m: u64, c: u64) -> bool {
    m == 0 || c <= m
}

impl Model for McModel {
    type State = McState;
    type Action = McAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![McState {
            boat: Bank::East,
            east_m: 3,
            east_c: 3,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        for (m, c) in [(1, 0), (2, 0), (0, 1), (0, 2), (1, 1)] {
            match state.boat {
                Bank::East => {
                    if m <= state.east_m
                        && c <= state.east_c
                        && bank_safe(state.east_m - m, state.east_c - c)
                        && bank_safe(3 - state.east_m + m, 3 - state.east_c + c)
                    {
                        actions.push(McAction(m, c));
                    }
                }
                Bank::West => {
                    if m <= 3 - state.east_m
                        && c <= 3 - state.east_c
                        && bank_safe(state.east_m + m, state.east_c + c)
                        && bank_safe(3 - state.east_m - m, 3 - state.east_c - c)
                    {
                        actions.push(McAction(m, c));
                    }
                }
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match state.boat {
            Bank::East => {
                next.east_m -= action.0;
                next.east_c -= action.1;
                next.boat = Bank::West;
            }
            Bank::West => {
                next.east_m += action.0;
                next.east_c += action.1;
                next.boat = Bank::East;
            }
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![
            Property::always("safe_banks", |_, s: &McState| {
                bank_safe(s.east_m, s.east_c) && bank_safe(3 - s.east_m, 3 - s.east_c)
            }),
            Property::always("solution_not_found", |_, s: &McState| {
                s.east_m + s.east_c > 0
            }),
        ]
    }
}

fn run_model<M: Model + Send + Sync + 'static>(name: &str, model: M)
where
    M::State: Clone + PartialEq + std::hash::Hash + std::fmt::Debug + Sync + Send + 'static,
    M::Action: Clone + PartialEq + std::fmt::Debug + Sync + Send + 'static,
{
    let checker = model.checker().threads(1).spawn_bfs().join();
    let unique = checker.unique_state_count();
    let discoveries = checker.discoveries();
    let violated: Vec<(&'static str, usize)> = discoveries
        .into_iter()
        .map(|(prop, path)| (prop, path.into_actions().len()))
        .collect();
    if violated.is_empty() {
        println!("STATERIGHT_RESULT model={name} verdict=PASS unique_states={unique} cex_steps=0");
    } else {
        let (prop, steps) = violated[0];
        println!(
            "STATERIGHT_RESULT model={name} verdict=VIOLATION unique_states={unique} cex_prop={prop} cex_steps={steps}"
        );
    }
}

// ---------------------------------------------------------------------------
// 9. TwoPhase5RM (RM = {0..4}, scaled state-space throughput stress test)
// ---------------------------------------------------------------------------
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct TwoPhase5State {
    rm: [RmState; 5],
    tm_state: TmState,
    tm_prepared: u8,
    msg_prepared: u8,
    msg_commit: bool,
    msg_abort: bool,
}

struct TwoPhase5Model;

impl Model for TwoPhase5Model {
    type State = TwoPhase5State;
    type Action = TwoPhaseAction;

    fn init_states(&self) -> Vec<Self::State> {
        vec![TwoPhase5State {
            rm: [RmState::Working; 5],
            tm_state: TmState::Init,
            tm_prepared: 0,
            msg_prepared: 0,
            msg_commit: false,
            msg_abort: false,
        }]
    }

    fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {
        if state.tm_state == TmState::Init {
            for i in 0..5 {
                if (state.msg_prepared & (1 << i)) != 0 {
                    actions.push(TwoPhaseAction::TmRcvPrepared(i));
                }
            }
            if state.tm_prepared == 0b11111 {
                actions.push(TwoPhaseAction::TmCommit);
            }
            actions.push(TwoPhaseAction::TmAbort);
        }
        for i in 0..5 {
            if state.rm[i] == RmState::Working {
                actions.push(TwoPhaseAction::RmPrepare(i));
                actions.push(TwoPhaseAction::RmChooseAbort(i));
            }
            if state.msg_commit {
                actions.push(TwoPhaseAction::RmRcvCommit(i));
            }
            if state.msg_abort {
                actions.push(TwoPhaseAction::RmRcvAbort(i));
            }
        }
    }

    fn next_state(&self, state: &Self::State, action: Self::Action) -> Option<Self::State> {
        let mut next = state.clone();
        match action {
            TwoPhaseAction::TmRcvPrepared(i) => next.tm_prepared |= 1 << i,
            TwoPhaseAction::TmCommit => {
                next.tm_state = TmState::Committed;
                next.msg_commit = true;
            }
            TwoPhaseAction::TmAbort => {
                next.tm_state = TmState::Aborted;
                next.msg_abort = true;
            }
            TwoPhaseAction::RmPrepare(i) => {
                next.rm[i] = RmState::Prepared;
                next.msg_prepared |= 1 << i;
            }
            TwoPhaseAction::RmChooseAbort(i) => next.rm[i] = RmState::Aborted,
            TwoPhaseAction::RmRcvCommit(i) => next.rm[i] = RmState::Committed,
            TwoPhaseAction::RmRcvAbort(i) => next.rm[i] = RmState::Aborted,
        }
        Some(next)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![Property::always("tc_consistent", |_, s: &TwoPhase5State| {
            !(s.rm.contains(&RmState::Aborted) && s.rm.contains(&RmState::Committed))
        })]
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let target = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    match target {
        "TCommit" => run_model("TCommit", TCommitModel),
        "TwoPhase" => run_model("TwoPhase", TwoPhaseModel),
        "TwoPhase5RM" => run_model("TwoPhase5RM", TwoPhase5Model),
        "Lock" => run_model("Lock", LockModel),
        "Peterson" => run_model("Peterson", PetersonModel),
        "CigaretteSmokers" => run_model("CigaretteSmokers", SmokersModel),
        "DieHard" => run_model("DieHard", DieHardModel),
        "EWD840" => run_model("EWD840", Ewd840Model),
        "MissionariesAndCannibals" => run_model("MissionariesAndCannibals", McModel),
        "all" => {
            run_model("TCommit", TCommitModel);
            run_model("TwoPhase", TwoPhaseModel);
            run_model("Lock", LockModel);
            run_model("Peterson", PetersonModel);
            run_model("CigaretteSmokers", SmokersModel);
            run_model("DieHard", DieHardModel);
            run_model("EWD840", Ewd840Model);
            run_model("MissionariesAndCannibals", McModel);
        }
        other => {
            eprintln!("unknown model: {other}");
            std::process::exit(2);
        }
    }
}
