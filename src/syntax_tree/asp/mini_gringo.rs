use {
    crate::{
        formatting::asp::mini_gringo::default::Format,
        parsing::asp::mini_gringo::pest::{
            AtomParser, AtomicFormulaParser, BasicSymbolParser, BinaryOperatorParser, BodyParser,
            ComparisonParser, HeadParser, LiteralParser, PredicateParser, ProgramParser,
            RelationParser, RuleParser, SignParser, TermParser, UnaryOperatorParser,
            VariableParser,
        },
        syntax_tree::{Node, impl_node},
    },
    derive_more::derive::IntoIterator,
    indexmap::IndexSet,
};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum BasicSymbol {
    Infimum,
    Numeral(isize),
    Symbol(String),
    Supremum,
}

impl BasicSymbol {
    pub fn function_constants(&self) -> IndexSet<String> {
        match &self {
            BasicSymbol::Infimum => IndexSet::new(),
            BasicSymbol::Numeral(_) => IndexSet::new(),
            BasicSymbol::Symbol(s) => IndexSet::from([s.clone()]),
            BasicSymbol::Supremum => IndexSet::new(),
        }
    }
}

impl_node!(BasicSymbol, Format, BasicSymbolParser);

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Variable(pub String);

impl_node!(Variable, Format, VariableParser);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum UnaryOperator {
    Negative,
    AbsoluteValue,
}

impl_node!(UnaryOperator, Format, UnaryOperatorParser);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum BinaryOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    Interval,
}

impl BinaryOperator {
    pub fn definite(&self) -> bool {
        matches!(
            self,
            BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
        )
    }
}

impl_node!(BinaryOperator, Format, BinaryOperatorParser);

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Term {
    BasicSymbol(BasicSymbol),
    HerbrandFunction {
        symbol: String,
        terms: Vec<Term>,
    },
    Variable(Variable),
    UnaryOperation {
        op: UnaryOperator,
        arg: Box<Term>,
    },
    BinaryOperation {
        op: BinaryOperator,
        lhs: Box<Term>,
        rhs: Box<Term>,
    },
}

impl_node!(Term, Format, TermParser);

impl Term {
    pub fn ground(&self) -> bool {
        self.variables().is_empty()
    }

    pub fn contains_arithmetic(&self) -> bool {
        match &self {
            Term::BasicSymbol(_) | Term::Variable(_) => false,
            Term::HerbrandFunction { terms, .. } => {
                let mut flag = false;
                for term in terms {
                    if term.contains_arithmetic() {
                        flag = true;
                    }
                }
                flag
            }
            Term::UnaryOperation { .. } | Term::BinaryOperation { .. } => true,
        }
    }

    pub fn precomputed(&self) -> bool {
        self.ground() && !self.contains_arithmetic()
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        match &self {
            Term::BasicSymbol(_) => IndexSet::new(),
            Term::HerbrandFunction { terms, .. } => {
                let mut vars = IndexSet::new();
                for term in terms {
                    vars.extend(term.variables());
                }
                vars
            }
            Term::Variable(v) => IndexSet::from([v.clone()]),
            Term::UnaryOperation { arg, .. } => arg.variables(),
            Term::BinaryOperation { lhs, rhs, .. } => {
                let mut vars = lhs.variables();
                vars.extend(rhs.variables());
                vars
            }
        }
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        match &self {
            Term::BasicSymbol(t) => t.function_constants(),
            Term::HerbrandFunction { terms, .. } => {
                let mut functions = IndexSet::new();
                for term in terms {
                    functions.extend(term.function_constants());
                }
                functions
            }
            Term::Variable(_) => IndexSet::new(),
            Term::UnaryOperation { arg, .. } => arg.function_constants(),
            Term::BinaryOperation { lhs, rhs, .. } => {
                let mut functions = lhs.function_constants();
                functions.extend(rhs.function_constants());
                functions
            }
        }
    }

    pub fn numeric(&self) -> bool {
        match &self {
            Term::BasicSymbol(t) => matches!(t, &BasicSymbol::Numeral(_)),
            Term::HerbrandFunction { .. } => false,
            Term::Variable(_) => true,
            Term::UnaryOperation { arg, .. } => (**arg).numeric(),
            Term::BinaryOperation { lhs, rhs, .. } => (**lhs).numeric() && (**rhs).numeric(),
        }
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        match &self {
            Term::BasicSymbol(_) | Term::Variable(_) => IndexSet::new(),
            Term::HerbrandFunction { terms, .. } => {
                let mut functions = IndexSet::new();
                for term in terms {
                    functions.extend(term.indefinite_functions());
                }
                functions
            }
            Term::UnaryOperation { arg, .. } => arg.indefinite_functions(),
            Term::BinaryOperation { op, lhs, rhs } => {
                let mut functions = IndexSet::new();
                if matches!(
                    op,
                    BinaryOperator::Divide | BinaryOperator::Modulo | BinaryOperator::Interval
                ) {
                    functions.insert(*op);
                }
                functions.extend(lhs.indefinite_functions());
                functions.extend(rhs.indefinite_functions());
                functions
            }
        }
    }

    pub(crate) fn destructure_binary_operation(self) -> Option<(BinaryOperator, Term, Term)> {
        match self {
            Term::BinaryOperation { op, lhs, rhs } => Some((op, *lhs, *rhs)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Predicate {
    pub symbol: String,
    pub arity: usize,
}

impl_node!(Predicate, Format, PredicateParser);

impl From<crate::syntax_tree::fol::sigma_0::Predicate> for Predicate {
    fn from(value: crate::syntax_tree::fol::sigma_0::Predicate) -> Self {
        Predicate {
            symbol: value.symbol,
            arity: value.arity,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Atom {
    pub predicate_symbol: String,
    pub terms: Vec<Term>,
}

impl_node!(Atom, Format, AtomParser);

impl Atom {
    pub fn predicate(&self) -> Predicate {
        Predicate {
            symbol: self.predicate_symbol.clone(),
            arity: self.terms.len(),
        }
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        let mut vars = IndexSet::new();
        for term in self.terms.iter() {
            vars.extend(term.variables())
        }
        vars
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        let mut functions = IndexSet::new();
        for term in self.terms.iter() {
            functions.extend(term.function_constants())
        }
        functions
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        let mut functions = IndexSet::new();
        for term in self.terms.iter() {
            functions.extend(term.indefinite_functions())
        }
        functions
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Sign {
    NoSign,
    Negation,
    DoubleNegation,
}

impl_node!(Sign, Format, SignParser);

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Literal {
    pub sign: Sign,
    pub atom: Atom,
}

impl_node!(Literal, Format, LiteralParser);

impl Literal {
    pub fn predicate(&self) -> Predicate {
        self.atom.predicate()
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        self.atom.variables()
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        self.atom.function_constants()
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        self.atom.indefinite_functions()
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum Relation {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl_node!(Relation, Format, RelationParser);

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Comparison {
    pub relation: Relation,
    pub lhs: Term,
    pub rhs: Term,
}

impl_node!(Comparison, Format, ComparisonParser);

impl Comparison {
    pub fn variables(&self) -> IndexSet<Variable> {
        let mut vars = self.lhs.variables();
        vars.extend(self.rhs.variables());
        vars
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        let mut functions = self.lhs.function_constants();
        functions.extend(self.rhs.function_constants());
        functions
    }

    // An equation is a comparison of the form t1 = t2.
    // An equation is numeric if all basic symbols occurring in it are numerals.
    pub fn numeric_equation(&self) -> bool {
        match self.relation {
            Relation::Equal => self.lhs.numeric() && self.rhs.numeric(),
            _ => false,
        }
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        let mut functions = self.lhs.indefinite_functions();
        functions.extend(self.rhs.indefinite_functions());
        functions
    }

    pub(crate) fn indefinite_equality(self) -> bool {
        if matches!(self.relation, Relation::Equal) && matches!(self.lhs, Term::Variable(_)) {
            match self.rhs {
                Term::BinaryOperation { op, .. } => {
                    matches!(
                        op,
                        BinaryOperator::Divide | BinaryOperator::Modulo | BinaryOperator::Interval
                    )
                }
                _ => false,
            }
        } else {
            false
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum AtomicFormula {
    Literal(Literal),
    Comparison(Comparison),
}

impl_node!(AtomicFormula, Format, AtomicFormulaParser);

impl AtomicFormula {
    pub fn variables(&self) -> IndexSet<Variable> {
        match &self {
            AtomicFormula::Literal(l) => l.variables(),
            AtomicFormula::Comparison(c) => c.variables(),
        }
    }

    pub fn predicates(&self) -> IndexSet<Predicate> {
        match &self {
            AtomicFormula::Literal(l) => IndexSet::from([l.predicate()]),
            AtomicFormula::Comparison(_) => IndexSet::new(),
        }
    }

    fn positive_predicates(&self) -> IndexSet<Predicate> {
        match &self {
            AtomicFormula::Literal(Literal {
                sign: Sign::NoSign,
                atom,
            }) => IndexSet::from([atom.predicate()]),
            AtomicFormula::Literal(_) | AtomicFormula::Comparison(_) => IndexSet::new(),
        }
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        match &self {
            AtomicFormula::Literal(l) => l.function_constants(),
            AtomicFormula::Comparison(c) => c.function_constants(),
        }
    }

    pub fn terms(&self) -> IndexSet<Term> {
        match &self {
            AtomicFormula::Literal(l) => l.atom.terms.iter().cloned().collect(),
            AtomicFormula::Comparison(c) => IndexSet::from([c.lhs.clone(), c.rhs.clone()]),
        }
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        match &self {
            AtomicFormula::Literal(l) => l.indefinite_functions(),
            AtomicFormula::Comparison(c) => c.indefinite_functions(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Head {
    Basic(Atom),
    Choice(Atom),
    Falsity,
}

impl_node!(Head, Format, HeadParser);

impl Head {
    pub fn predicate(&self) -> Option<Predicate> {
        match self {
            Head::Basic(a) => Some(a.predicate()),
            Head::Choice(a) => Some(a.predicate()),
            Head::Falsity => None,
        }
    }

    // TODO: Revisit these helper function; make sure they are symmetric with all the others.

    pub fn terms(&self) -> Option<&[Term]> {
        match self {
            Head::Basic(a) => Some(&a.terms),
            Head::Choice(a) => Some(&a.terms),
            Head::Falsity => None,
        }
    }

    pub fn arity(&self) -> usize {
        match self {
            Head::Basic(a) => a.terms.len(),
            Head::Choice(a) => a.terms.len(),
            Head::Falsity => 0,
        }
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        match &self {
            Head::Basic(a) | Head::Choice(a) => a.variables(),
            Head::Falsity => IndexSet::new(),
        }
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        match &self {
            Head::Basic(a) | Head::Choice(a) => a.function_constants(),
            Head::Falsity => IndexSet::new(),
        }
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        match &self {
            Head::Basic(a) | Head::Choice(a) => a.indefinite_functions(),
            Head::Falsity => IndexSet::new(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, IntoIterator)]
pub struct Body {
    #[into_iterator(owned, ref, ref_mut)]
    pub formulas: Vec<AtomicFormula>,
}

impl_node!(Body, Format, BodyParser);

impl Body {
    pub fn predicates(&self) -> IndexSet<Predicate> {
        let mut predicates = IndexSet::new();
        for formula in self.formulas.iter() {
            predicates.extend(formula.predicates())
        }
        predicates
    }

    pub fn positive_predicates(&self) -> IndexSet<Predicate> {
        let mut predicates = IndexSet::new();
        for formula in self.formulas.iter() {
            predicates.extend(formula.positive_predicates())
        }
        predicates
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        let mut vars = IndexSet::new();
        for formula in self.formulas.iter() {
            vars.extend(formula.variables())
        }
        vars
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        let mut functions = IndexSet::new();
        for formula in self.formulas.iter() {
            functions.extend(formula.function_constants())
        }
        functions
    }

    pub fn terms(&self) -> IndexSet<Term> {
        let mut terms = IndexSet::new();
        for formula in self.formulas.iter() {
            terms.extend(formula.terms())
        }
        terms
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        let mut functions = IndexSet::new();
        for formula in self.formulas.iter() {
            functions.extend(formula.indefinite_functions())
        }
        functions
    }
}

impl FromIterator<AtomicFormula> for Body {
    fn from_iter<T: IntoIterator<Item = AtomicFormula>>(iter: T) -> Self {
        Body {
            formulas: iter.into_iter().collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Rule {
    pub head: Head,
    pub body: Body,
}

impl_node!(Rule, Format, RuleParser);

impl Rule {
    pub fn predicates(&self) -> IndexSet<Predicate> {
        let mut predicates = IndexSet::new();
        if let Some(predicate) = self.head.predicate() {
            predicates.insert(predicate);
        }
        predicates.extend(self.body.predicates());
        predicates
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        let mut vars = self.head.variables();
        vars.extend(self.body.variables());
        vars
    }

    pub fn global_variables(&self) -> IndexSet<Variable> {
        self.variables()
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        let mut functions = self.head.function_constants();
        functions.extend(self.body.function_constants());
        functions
    }

    pub fn terms(&self) -> IndexSet<Term> {
        let mut terms = IndexSet::new();
        if let Some(head_terms) = self.head.terms() {
            head_terms.iter().for_each(|term| {
                terms.insert(term.clone());
            });
        }
        terms.extend(self.body.terms());
        terms
    }

    pub fn is_choice_rule(&self) -> bool {
        matches!(self.head, Head::Choice(_))
    }

    fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        let mut functions = self.head.indefinite_functions();
        functions.extend(self.body.indefinite_functions());
        functions
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, IntoIterator)]
pub struct Program {
    #[into_iterator(owned, ref, ref_mut)]
    pub rules: Vec<Rule>,
}

impl_node!(Program, Format, ProgramParser);

impl Program {
    pub fn predicates(&self) -> IndexSet<Predicate> {
        let mut predicates = IndexSet::new();
        for rule in &self.rules {
            predicates.extend(rule.predicates())
        }
        predicates
    }

    pub fn head_predicates(&self) -> IndexSet<Predicate> {
        let mut result = IndexSet::new();
        for rule in &self.rules {
            if let Some(predicate) = rule.head.predicate() {
                result.insert(predicate.clone());
            }
        }
        result
    }

    pub fn variables(&self) -> IndexSet<Variable> {
        let mut vars = IndexSet::new();
        for rule in self.rules.iter() {
            vars.extend(rule.variables())
        }
        vars
    }

    pub fn function_constants(&self) -> IndexSet<String> {
        let mut functions = IndexSet::new();
        for rule in self.rules.iter() {
            functions.extend(rule.function_constants());
        }
        functions
    }

    pub fn max_head_arity(&self) -> usize {
        let mut max_arity = 0;
        for rule in self.rules.iter() {
            let head_arity = rule.head.arity();
            if head_arity > max_arity {
                max_arity = head_arity;
            }
        }
        max_arity
    }

    pub fn indefinite_functions(&self) -> IndexSet<BinaryOperator> {
        let mut functions = IndexSet::new();
        for rule in self.rules.iter() {
            functions.extend(rule.indefinite_functions());
        }
        functions
    }
}

impl FromIterator<Rule> for Program {
    fn from_iter<T: IntoIterator<Item = Rule>>(iter: T) -> Self {
        Program {
            rules: iter.into_iter().collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use {
        super::{
            Atom, AtomicFormula, BasicSymbol, Body, Comparison, Head, Program, Relation, Rule, Term,
        },
        indexmap::IndexSet,
    };

    #[test]
    fn test_program_function_constants() {
        // p :- b != a.
        let program = Program {
            rules: vec![Rule {
                head: Head::Basic(Atom {
                    predicate_symbol: "p".into(),
                    terms: vec![],
                }),
                body: Body {
                    formulas: vec![AtomicFormula::Comparison(Comparison {
                        lhs: Term::BasicSymbol(BasicSymbol::Symbol("a".into())),
                        rhs: Term::BasicSymbol(BasicSymbol::Symbol("b".into())),
                        relation: Relation::NotEqual,
                    })],
                },
            }],
        };
        assert_eq!(
            program.function_constants(),
            IndexSet::from(["a".into(), "b".into()])
        )
    }
}
