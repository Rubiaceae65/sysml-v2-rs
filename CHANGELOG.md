# Changelog

Each crate published from this repository carries its own
version, because what a number moves for is a change in the crate it is
on. So an entry here names the crates it is about and the version each
went to; a crate not named in an entry did not change in it.

Dates are the day the tag was cut. Anything under **Unreleased** is on
`main` and is not on crates.io yet.

## Unreleased

### Fixed: what is written at an end is read

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

Every production that writes an end was drawn, and each text held to what it
says. These lost something without a word, or were refused:

| text | what came |
|---|---|
| `binding c bind a = n ::> b;` | the second end was lost |
| `interface (a, [1..4] b);` | the count of any end but the first was lost |
| `if g then [0..3] b;`, `else [0..3] b;`, `transition t first a then [0..3] b;` | the count was the transition's |
| the same with a name, `then n ::> b` | the end was no end |
| `flow of [2] T from ..`, `of p [2] : T` | the payload was lost, and its count the flow's; or its name and type |
| `accept [2] S` | the count and the type were nobody's |
| `#M perform a [3];`, and so for `event`, `satisfy`, `exhibit` | the count was an index into `a` |
| `connect (a, [1..4] b)`, `connect (a, n ::> b)` | refused, where the first end had neither |
| `connection connect [1] a to b;`, and so for `interface`, `binding`, `allocation` and KerML's `from` and `of` | refused: the word was taken for a name |
| `binding n ::> a = b;`, `binding c of n ::> a = b;`, `succession n ::> a then b;` | the name was the connector's |

The cross feature of a port, `end [0..1] port p : P;`, is a `ReferenceUsage`
(`OwnedCrossFeature`) in an interface too, and was a `PortUsage` there.

**Written back** (`sysmlv2-cli`): the cross feature of an end is written with
all it says, `end x [0..1] ordered : A part a;`; without a count it was
written `member ref x;`, which SysML does not have. A list of ends is written
as one where an end has a name, and what a guarded `then` runs to with its
name and its count.

**Who is told now**: an end that says of itself it is not one thing, `end part
a [0..1] : A;` (`validateFeatureEndMultiplicity`). Write the count before it,
`end [0..1] part a : A;`.

### Known: what the notations give and this does not read

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

**Refused, though a production gives it:**

| text | what is told | write |
|---|---|---|
| `f(P::x = 1)` | expected `)` | `f(x = 1)` |
| `= hastype T`, an operator without its first operand | expected the value | the operand before it |
| `end x [1] first a then b;`, a cross feature before a word that relates | expected `;` or `{` | `end first a then b;`, without the cross feature |

The source of a succession may be counted by two productions, `[2] then b;`
and `then [2] action b;` (`SourceEnd = OwnedMultiplicity?`), and is refused:
the count is the end's own there, which can only be `1..1`.

### A name that is written is read, or told of

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

- `derived perform a;`, `end exhibit s;`, `private require r;` and the like
  look their name up: it was seen only behind a word that came first, and a
  misspelt one passed.
- `transition t first a do notify then b;` records the name of its effect, and
  tells of one that is not there.
- `do assign x := 1` in a transition is an `AssignmentActionUsage`, as SysML
  8.2.2.18.3 has it. It was an action that did nothing, and the value was the
  transition's.
- `@ typed by M;` has its type, `ref v = 1;` in metadata sets `v`, and `end
  timeslice connect a to b;` relates its two.
- A name that nothing was made of is told of, wherever it stands
  (`Unresolved::unread`): what is not known whole is refused, not passed over.

### A body holds what its production gives

`sysmlv2-syntax`

The members of every body were read alike: `enum def E { part def P; }`, a
`transition` in a package, a `filter` or an `accept` in a part, a result in a
requirement and anything at all between the braces of an alias were models.
Each is refused at its first word now, in SysML. What a constraint of the
standard already refuses where it stands is left to it, and the top of a file
is not asked.

### A path may stand behind `->`

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

`xs->ControlFunctions::reduce '+'` was refused. What an invocation
instantiates is `[QualifiedName]` (KerML 8.2.5.8.2), behind an arrow as
before a parenthesis; every step is looked up and told of.
So is a chain, `a->p.f(b)`: it invokes what `p.f(a, b)` does.

### An element is of the metaclass its production makes, and has what is said of it

`sysmlv2-model`, `sysmlv2-semantics`, `sysmlv2-interchange`, `sysmlv2-cli`,
`sysmlv2-diagram`, `sysmlv2-rust`

Every production of both notations was written out by the grammar itself,
and what the model has was held to it. What differed:

- **Kinds.** `type T specializes U` has a `Specialization` (KerML 8.2.4.1.1).
  `entry`, `do` and `exit action a : T`, and the effect of a transition, are
  a `PerformActionUsage` (SysML 8.2.2.18.1, .3); the succession a transition
  owns is a `Succession`; a bare `then b;` behind a state is a
  `TransitionUsage`; the ends of an interface are a `PortUsage` (8.2.2.14);
  `#M x;` is a `Usage` (8.2.2.27); what `{ in x; ... }` declares in SysML is
  a `ReferenceUsage`. A message has two events for its parameters and no
  ends (8.2.2.16). A word before the kind hides it no longer:
  `constant merge m;`, `abstract first a then b;`, `ref bind a = b;`,
  `timeslice fork f;`, `ref loop action a { }`.
- **Memberships.** `EndFeatureMembership` is of the ends a connector writes;
  an `end` a body declares is a `FeatureMembership`. What a relationship
  says of itself it says through an `Annotation` (8.2.2.4.1).
  `Role::End` is new, and a `match` on `Role` needs an arm for it.
- **Words.** What stands behind a `then` is said of the step: `then private
  ref action a;` made the succession private and referential, and `a` a
  part. The visibility of `private exit`, of a result and of an alias is
  kept. The direction of `in for n in xs` is not the `in` of the loop, whose
  name and sequence were lost.
- **Transitions.** `transition a then b;` leaves `a`: a name stands only
  before a `first` (8.2.2.18.3). With a guard and braces it was an `if`.
- **Chains.** `a.f` is a chain wherever an operand may be one: in `unions`,
  `~`, a typing, a specialization written out, and before the arguments of
  a call (KerML 8.2.4.1, 8.2.5.8.2).
- **Names.** An alias has its name as `memberName`, and `Model::name`
  answers it; the conjugate of a port definition declares none.
- **Assignments.** `assign t.a := b;` is no kind of `b`: a name in it was
  looked up among the features of what is assigned before what stands around
  it, so `t` was a feature `t` of the type of `b` where that has one (SysML
  8.2.2.17.5).
- **Names that are gone.** What a feature of a type redefines, by its text or
  by its place, is no member of the type under its old name (KerML
  8.3.3.1.10), and a name in a value may be that of the feature that has the
  value (8.2.3.5.4): in `part room : Room { ref part :>> bar = bar; }` it is
  the room's own.
  A name before `meta` is looked up from the feature that has the value, with
  what that has from its type (8.2.3.5.2): in `@M { who = member meta ..; }`
  it may be a `member` of the metaclass `who` is of. A reference and the model
  said two things of it.
  Two elements of the standard's libraries redefine by a name that is gone,
  `Occurrences::InsideOf::smallerSpace` (`redefines source`) and
  `Occurrences::InsideOf::largerSpace` (`redefines target`): their general
  `SpaceLink` has given both another name. They are read as `BinaryLink`'s;
  in any other text such a name is refused.
- **The text of a comment** is what KerML 8.2.3.3.2, Note 1, leaves of it:
  the white space behind `/*` with its line end, and in every further line the
  white space, one `*` and one space. All else stands, a blank in front of
  `*/` and a second `*` included.
- **Two names that were lost.** `end x part p;` gives the cross feature the
  name `x`, as `end x [1] part p;` did, whatever the end is; and `then ref
  snapshot s : O;`, `then individual s : O;` and `then snapshot part s : O;`
  declare one `s`, as the same words do without the `then`.
- **What a redefinition names** is what a general of the type has, or what
  stands around a general (KerML 8.2.3.5.1), and not what stands beside the
  type: `requirement def R { require constraint :>> o; }` is refused, with the
  name to write, `P::o`. The standard's own libraries name such features and
  are read. Of two generals of which one has redefined the feature of the
  other, the type is given that one's. A value of an enumeration, and any
  variant, has what its definition has; the trigger of a transition is its
  `accepter`.
- **What a usage without a name is called.** By what it refers to only where
  `namingFeature` says so: a performed action, what a requirement assumes,
  requires, frames or verifies, and a variant. `render asTabs;` has no name,
  and hides no `asTabs` further out.
- **A name does not lead past its own declaration.** `in size : size;` names
  the parameter itself (KerML 8.2.3.5.4), and was read as the `size` further
  out. It is refused, with the name to write, `P::size`.
- `Workspace::imported_alias` answers for an alias imported by its short name
  too.
- `Workspace::documentation_of` keeps a `*` that is no margin.
- **A portion has what it is a portion of.** A time slice or a snapshot that
  states no type has the types of what it stands in, through any depth (SysML
  7.9.3): `snapshot s { :>> mass = 1; }` in a `Vehicle` redefines its `mass`,
  as the standard's Annex A.13 writes it. No constraint says so; the words of
  the clause do. One that states a type keeps to it.
- **Two spellings, one thing.** `=>` is read as `crosses` is (SysML 8.2.2.1.2,
  KerML 8.2.2.7): `end part p => a.b;` lost its name and what it crosses. And
  `@n : M` as `metadata n : M` is (SysML 8.2.2.27): it was refused, or, with a
  short name, lost its name and its type.
- **What is not inherited** does not hang on the order of the generals: both
  conditions of `removeRedefinedFeatures` (KerML 8.3.3.1.10) are asked. A
  feature is gone where another inherited one redefines it, and where the type
  has its own for the same redefined feature. A type two generals share answers
  both of them in one lookup; the second was told it had nothing.
- **Terminates in a state.** `then terminate;` in the body of a state runs
  into the terminate, as `then action stop terminate;` did (SysML 7.18.3); it
  was refused.
- **Satisfy.** `assert satisfy requirement q : R by p;` is read, as SysML
  8.2.2.21.2 has it; it was refused at `requirement`, and read without
  `assert`.
- **Order.** What an element owns stands in the order of its production,
  what nobody writes included.

### An `end` goes on to its declaration at the word that says the kind

`sysmlv2-syntax`

`end [1] part :> p;` was one declaration, and the count was the part's. What
stands between the `end` and the word that says the kind is the cross
feature (`EndUsagePrefix = 'end' OwnedCrossFeatureMember?`, SysML 8.2.2.6.2),
whether or not the end behind it has a name. The variable of a `for` is a
declared name whatever follows it (`for n references p [3] in xs`), also
after `action a`; `for` and `while` take `all T` for what they ask; and an
`else` behind the braces of a statement that asks nothing begins the next.

### An import at the top of a file is of that file

`sysmlv2-semantics`

Each file is a root namespace, and what a root namespace imports is
"visible to and within all the top-level elements" of it and of no other
(KerML 7.2.5.4). The files of a workspace stand under one element, and an
`import` at the top of one let every other see what it brought in. A file
that relied on it is told that the name is unresolved now: it writes the
`import` itself.

### What nests in the model counts as nesting

`sysmlv2-syntax`, `sysmlv2-semantics`

The parser reads nothing deeper than 512 levels, so that whoever goes
through a tree has a stack that is enough. Three things nest in the model
and were not counted, being flat as they are written: the values of a list
(`(a, b, c)`, `a#(1, 2)`, `a[1, 2]`), an `else if`, and `then perform`. A
list of some thousands of values overflowed the stack. Each takes its
level now, and past the bound it is told of at its place; a longer list is
written as a list of lists.

`then event then event a;` and `f(1, )` lack what the grammar asks for,
and are refused.

A name found further out no longer goes through every member of each
namespace on the way for its imports, nor a dependency through its whole
statement for each name in it: a package of 43 000 attributes resolves in
0.2 s where it took 2.9 s.

### A text with something missing is read to its end

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

`x meta ::T` and `x as ;` ended the program: a cast took the parameter it
comes to with the type it names, and one without a type had none. Every
expression has it now. And no place in the builder, the resolver or the
constraints relies any more on a tree being complete: what is missing is
handled where it is read, and the reference beside it stays unresolved.

`NodeOrToken` is exported by `sysmlv2-syntax`.

### A statement says all the grammar asks of it

`sysmlv2-syntax`

`connect p to ;`, `accept ;`, `loop { } until ;`, `perform ;`, `satisfy by
p;`, `while n;`, `assign n;`, `dependency p;`, `connect (p, );`,
`attribute x [ ];` and
`dependency p to q, ;` were read without an error, as statements that say
less than was written. Each lacks what its production asks for, and is
told of now at the word that has not gone on: "what `to` introduces is
missing", "expected `{`: a loop goes on to the body it repeats". What the
grammar leaves out by right is read as before: `send ;`, `terminate ;`,
`do then`, `alias for p;`, `for in n { }`, `require #goal;`, `(1, )`.

A package, an import and an alias are a name and a body: `package P [1] {
}` was read, and the count was nowhere in the model. And what a
declaration goes on to is a usage: `for #M part def P { }` took the
definition for the body of the loop, and building it panicked.

An expression may be a body or a choice, `BaseExpression = ... |
BodyExpression`, after every word that introduces one: `while { n > 1 } {
}`, `accept when { ready };`, `send 1 via { p };`, `for i in { xs } { }`
and `accept after if c ? 1 else 2;`. The body was taken for that of the
statement.

### What a model states is read off the model

`sysmlv2-interchange`

`stated` wrote every element as JSON and read it back, and worked out an
identity for each element of the workspace to do so, however few were
asked for. It reads the model now, and gives the same, value for value.

### What a statement counts it counts of what it writes it of

`sysmlv2-syntax`, `sysmlv2-model`, `sysmlv2-semantics`

`action a accept got : K [2];` made the action happen twice and said
nothing of how many `K` it waits for; `ordered` and `nonunique` went the
same way, and so did those of a loop variable and of what a transition
accepts. Each is the payload's or the variable's now (`PayloadFeature`),
and what stands before the `accept` or the `for` stays the action's.
`accept K [3];` waits for three `K`: `K` was taken for a name.
`action x for n : K in ks` types `n`, and no longer `x` as well. And
`return ref r : K;` declares `r`, where it declared something without a
name.

### What a statement declares relates to what it says

`sysmlv2-semantics`

`entry accept placed :>> put : Put;` typed the payload and dropped the
redefinition, whether `put` was there or not; so did a subsetting, on the
payload of any `accept` and on the variable of a `for`, and everything a
transition or an action node writes before its keyword: `transition u :>> t
first a then b;`, `entry action s :>> begins accept E;`, `merge m :> n;`.
Each is a relationship of what it is written on, as a usage's is, and a
name that is nowhere is reported. The names are looked up from what is
declared, so a payload may redefine one its action inherits.

### A reserved word where any declaration has its name is said to be reserved

`sysmlv2-syntax`

`transition join first a accept E then b;` read as a transition without a
name, and nothing was said; so did the name of what an `accept` receives,
of a loop variable, a control node, a package, a dependency, a connector,
a flow, an action node, a literal written without `enum`, whatever stands
after a short name or `#Metadata`, and `def all`. Each is an error at the
word now, as it was for the usages that had one: the word goes in quotes.
A `def` before a typing, a multiplicity or a value (`attribute def : T;`)
is the same. No text of the corpora or the libraries gains an error.

### `a.b.c` keeps every step, in an expression too

`sysmlv2-model`, `sysmlv2-semantics`, `sysmlv2-cli`, `sysmlv2-rust`

A dotted name in an expression was a `FeatureReferenceExpression` that
referred to `c` alone: whose `c` it is was in the model nowhere, and
`one.b.c` and `two.b.c` were the same. It is a `FeatureChainExpression`
(KerML 8.2.5.8.2) that hands over `a` and chains to `b.c`.
`feature_named` answers the last step of either.

### What `satisfy` and `verify` name is in the model

`sysmlv2-model`, `sysmlv2-semantics`, `sysmlv2-cli`

`satisfy r by p;` was a usage with two derived properties set and nothing
they derive from. It has the reference subsetting of `r` and a subject with
a reference to `p` for its value (SysML 8.2.2.21.2), and `verify r;` its
reference subsetting. A satisfaction is no longer called after what it
satisfies (SysML 8.3.20.4).

`by that` is satisfied by the feature `that` is, as `= that` is of it.

### A transition owns what its production writes

What `transition t first off accept g : Go do action a then on;` leaves is a `Membership` of `off`, first of what `t` owns, or a chain
`t` owns as a member (`first box.off`): it was in the model as an end of the succession alone. The succession is a member and
no feature, behind the effect; it was a feature, in front of it. That its first end refers to the source, and
that the second parameter subsets the payload, nobody writes: both are marked `isImplied`. `sysml_model::transition_succession` finds it.

`do action { .. } then b;` and `do action : D { .. } then b;` are read: the braces were taken for the body of the transition.

### What an assignment reaches through is in the model

`assign one.n := 1;` named `n` alone, so it and `assign two.n := 1;` were one model. The first parameter has `one` for its value, as
`AssignmentTargetBinding` has it, and behind it stands what is named of it, a chain where that is longer.

### What an expression names, with the library loaded

- `then done;` in a state machine leads to one `done`. A transition's
  succession related the one of the state machine, and its end referred to
  the one the transition inherits as an action: the end's name was looked up
  a second time, inside the transition.
- `that` and `self` in an argument, or in the value of a feature, are the library's features and not the parameter or the feature the
  name is written in.

- `a.b` names `b` in its membership; with the library loaded it named the function `'.'` that every chain invokes, so what the
  specification asks of the feature a chain ends at was asked of nothing.
- A name in an argument is looked up outside the invocation (KerML 8.2.3.5.1): the `target` of `target.n` was the feature `target`
  of the library's `'.'`.
- A longer chain that is what a calculation comes to (`calc def C { in loan : Loan; loan.life.n }`) is featured where its first step is,
  and not by the calculation as well; `validateFeatureChainExpressionConformance` refused it.
- An argument that names its parameter (`F(q = 1)`, `new D(m = 1)`) says so itself: its redefinition is not marked `isImplied`.
- What is invoked may be a feature that a function types only through what it redefines, or by its metaclass: the result redefines the
  function's, and is typed by nothing.

### A connection usage without a type is one of `Connections::binaryConnections`

As `checkConnectionUsageBinarySpecialization` has it; it was given the ends of `BinaryConnection`, which the library does not type that
feature by.

### Two usages that name the same do not name each other

`sysmlv2-semantics`

Of `perform a; perform a;` in one body the first performed the second and
the second the first, and two satisfactions of one requirement satisfied
each other: an unnamed usage answers to the name it borrows, and was found
by it. What a name is borrowed from is not found by the borrowed name.

### What a transition does is what is written after its `do`

`sysmlv2-model`, `sysmlv2-semantics`

`do beep` was an action that declared the name `effect` and said nothing of
`beep`. It is a `PerformActionUsage` that refers to `beep` and declares no
name. In `accept Go do action : D` the type `D` was given to the payload; it
types the effect.

### A requirement has its `reqId`

`sysmlv2-interchange`

`reqId` redefines `declaredShortName` and was written as `null` for
`requirement <'R-1'> r;`. It is the short name.

### A reference holds what its name leads to

`sysmlv2-semantics`

A name that leads to no feature, `= SomeDefinition`, was resolved and then
dropped. The membership of the expression names the element, and
`validateFeatureReferenceExpressionReferentIsFeature` can say so.

### The text kept of an expression is no element of the standard's

`sysmlv2-model`, `sysmlv2-interchange`

The `TextualRepresentation` the builder keeps beside an expression is told
apart from one the model writes, and `stated` leaves it out.

### What an action node is handed is a parameter of it

`sysmlv2-model`, `sysmlv2-interchange`, `sysmlv2-diagram`

The parameters the notation of an action node gives it -- the condition of
an `if`, what a `send` sends, the body in braces, the empty one of a bare
`loop` -- were owned through a `FeatureMembership`. Each has the role
`Parameter` now and a `ParameterMembership`. What a `for` runs over is the
value of such a parameter (`NodeParameterMember`) and not the parameter.

### A type an expression names types a feature

`sysmlv2-model`, `sysmlv2-semantics`

`x istype T` held a `Membership` that named `T`. The grammar has a
`TypeReference : Feature` typed by it there, a parameter of a test and what
a cast, `x as T`, comes to (KerML 8.2.5.8.1). In `all T` it is a member of
the expression and no parameter: `BaseFunctions::'all'` takes none, and
`validateInvocationExpressionParameterRedefinition` has every parameter
redefine one. The `T` of `filter @T;` redefines the `'type'` it is and not
the `seq` nothing was written for.

### An expression stands where the grammar has one, itself

`sysmlv2-model`, `sysmlv2-semantics`

A transition's guard, the condition of an `if` or a loop, the result of a
calculation and a bracketed filter were each an `Expression` of nothing in
particular around the one written, and the filter was its text alone. The
membership each is owned through owns the expression written. A body in
braces, `{ in x; x > 0 }`, is a `FeatureReferenceExpression` that refers to
the `Expression` it holds (KerML 8.2.5.8.3). A literal has the place in the
text it was written at.

### A number is held as it is written

`sysmlv2-model`, `sysmlv2-interchange`, `sysmlv2-semantics`,
`sysmlv2-diagram`, `sysmlv2-rust`, `sysmlv2-cli`

An integer past an `i64` was no literal but an expression kept as text,
and a real was the nearest `f64`. `Value::Digits` holds the digits of
either where an `i64` or an `f64` is not the number written, and
`sysml_model::decimal` gives the one spelling of a decimal number. JSON
has it as a string, as it has a number that is not finite. `-2` is the
operator applied to `2`, as the grammar has it, and no literal;
`declared_value` still answers `-2`.

### A name in an expression says what it names, feature or not

`sysmlv2-model`, `sysmlv2-semantics`

`P meta T` and `P @@ T` were given a `FeatureReferenceExpression` for `P`
whose membership held nothing where `P` is no feature. It is the
`MetadataReference : MetadataAccessExpression` of the grammar now, and
names `P` whatever it is. `xs->reduce '+'` hands over a
`FunctionReferenceExpression` typed by the function, and `self` refers to
`Base::Anything::self`, `that` to `Base::things::that`.

### What an element owns stands in the order it is written

`sysmlv2-model`, `sysmlv2-semantics`

`ownedRelationship` is ordered, and a typing, a subsetting, an annotation
or a connector's end was put behind the members of the body it is written
before, because it is made once its name has resolved. `part x : T { part
y; }` now owns its `FeatureTyping` before the membership of `y`. The place
of an element nobody named is part of its `path()`, so the `@id` of such an
element can change.

### What a model states, without what follows from it

`sysmlv2-model`, `sysmlv2-interchange`

`ElementKind::stored_features` reads off the table which features a model
has to hold: those that are neither derived, nor the identity, nor
redefined by another the element has, nor the way back along one that is
kept in order. 94 are left of 428. `sysml_interchange::stated` gives a
model as those, the memberships as elements, a value left out where it is
the metamodel's default. It is the JSON writer asked for fewer properties.

### The table of features holds everything the metamodel says of one

`sysmlv2-model`

`FeatureMeta` gains the bounds of a property (`lower`, `upper`), whether
it is `ordered`, `unique` and a derived `union`, the default the
metamodel writes whatever its type (`initial`), every property it
redefines and subsets, by the metaclass that declares it, and the
`opposite` end of its association. `ElementKind::own_ends` lists the
ends the associations own. A test reads the two files again and holds
each word they write of a property to the table.

Twenty-nine redefinitions of SysML name a property of KerML by `href`,
which was not read: `redefines` was `None` for each, as for
`ConnectionUsage::connectionDefinition`.

### The body of a named `if` may carry a declaration

`sysmlv2-syntax`, `sysmlv2-model`

`action q if n > 1 action t { ... }` did not parse, though the same `if`
without a name did, and neither did `if n > 1 action t { ... } else if
...` (SysML 8.2.2.17.7, `ActionBodyParameter : ActionUsage = ( 'action'
UsageDeclaration? )? '{' ActionBodyItem* '}'`).

### A KerML feature that says `composite` is composite

`sysmlv2-model`

`composite feature c;` was built with `isComposite = false` where no type
owns the feature, or where it has a direction. The word says it wherever
the feature stands (KerML 8.2.4.3.1, `isComposite ?= 'composite'`).

### `featuring f by T;` says which feature it is of

`sysmlv2-semantics`

Without a name for the relationship the feature stands right after
`featuring` (KerML 8.2.4.3.7), and `featureOfType` stayed unset; a name
there that resolves to nothing went unreported.

### What inverts a feature may be a chain

`sysmlv2-semantics`

`feature h inverse of f.g;` and `inverse h of f.g;` were read as `g`
alone. Either end may be a chain, which the relationship owns (KerML
8.2.4.3.6), as a disjoining already had it.

### A name with a carriage return has no spelling

`sysmlv2-syntax`, `sysmlv2-cli`

No text of the notation gives such a name: the character is not printable
and Table 4 of KerML 8.2.2.3 has no escape for it. It was written `\r`,
which is an error to read. As itself in quotes it is an error too now, and
writing a model that a document gave such a name leaves the element out and
says so.

### An escape the language does not define is an error

`sysmlv2-syntax`

`"a\.b"` was the text `a.b` without a word. An escape in a name in quotes
or in a string is one of the seven of KerML 8.2.2.3, Table 4, and any
other is an error at its two characters. `\r` is none of them.

### A named `if` is the branch it declares

`sysmlv2-model`

`action q if n > 1 { ... } else { ... }` was read as a plain action:
what it asks was kept nowhere, and the steps of both branches were
members of the one action. It is an `IfActionUsage` handed its
condition and its branches, as the same `if` without a name is
(SysML 8.2.2.17.7, `IfNode : IfActionUsage = ActionNodePrefix 'if'
...`).

### Reading and checking a model does less work for the same answers

`sysmlv2-model`, `sysmlv2-semantics`

Seven changes to what a read and a check do per call. None changes
what is built, resolved or reported: each is held to what it replaces
by a test. Measured on one thread, the standard library read from text
each time: a model of 30 lines beside 1,750 lines of libraries of its
own, parsed, resolved whole and checked, went from 442 ms to 274 ms of
processor time; a model of 1,500 lines beside the same libraries from
1,033 ms to 512 ms.

- `ElementKind::is_a` reads a table the generator writes, a row of
  bits per metaclass, and no longer searches the list of ancestors.
- `ElementKind::feature` reads a table made the first time it is asked,
  per metaclass by name, and no longer walks the metaclass and each
  ancestor comparing names.
- `Model::maybe` reads the property off the element and does not ask
  the metaclass first: `set` is the only writer and refuses a property
  the metaclass does not declare, so one held is one declared.
- The builder looks for a keyword on a declaration among its tokens
  where they are; it gathered them into a list for every question.
- `check_rules` reads the OCL of the constraints once per process, as
  the derivations and operations already were. This one is small: the
  180 constraints parse in half a millisecond.
- `check_rules` closes the set of metaclasses a model builds upwards
  once per check; a `selectByKind` that kept nothing walked every
  metaclass of the model to learn whether any is of the kind wanted.
- `named_globally` takes its candidates from an index of the elements
  by the name they declare, entered as the model grows; each name not
  asked before was a scan of every element.

### A usage typed by something of the wrong kind is reported

`sysmlv2-semantics`

- `check_rules` asks what the abstract syntax holds the types of a usage
  to where it narrows `type` by redefinition and no OCL constraint says
  so: `Usage::definition : Classifier {redefines type}`,
  `OccurrenceUsage::occurrenceDefinition : Class {redefines
  definition}`, and the rows for attributes, enumerations, ports,
  interfaces, allocations, actions, calculations and cases. A part
  typed by an attribute -- what `ref part station : 'thing';` is when
  the namespace it is declared in has an attribute `thing`, since a
  member hides what is further out -- was a model with no violation;
  the pilot implementation refuses it ("An occurrence, item or part
  must be typed by occurrence definitions"). Each row is reported under
  the name of the property, of what the usage is typed by in its own
  declaration.

### A reserved word where a usage is named is an error

`sysmlv2-syntax`

- A usage named after a reserved word -- `ref action join : A;`,
  `attribute to : Integer;`, `in to : T;` -- was read as a usage with no
  name, the word taken as one more keyword of the declaration, and for
  some words as another kind of element (`attribute accept : Integer;`
  as an accept action). Nothing was said; the pilot implementation
  refuses each ("no viable alternative at input"). It is now the error a
  definition named so already had: `` `join` is reserved; write
  `'join'` to use it as a name ``. The keywords the language does write
  there (`state parallel { }`, `action accept : S;`, `action
  terminate;`, `then merge;`, `return part : E;`, `attribute ordered :
  T;`, `succession first [0..1] a then b;`) are read as before.

### What a transition does stands in the place of the library's `effect`

`sysmlv2-semantics`

- A transition's trigger, guard and effect redefine
  `TransitionAction::accepter`, `guard` and `effect`, as
  `checkTransitionUsageTransitionFeatureSpecialization` asks and the
  specification's expansion of a transition writes them. The notation
  writes none of the three, and none was implied: what subsets the
  transition -- `fires(l.life.remind)`, where `remind` does `do notify`
  or `do send x to p` -- inherited the transition's own `effect` and
  the library's beside it, and was reported as two members of one name.
  The pilot implementation accepts the model, and so does this now.

## 2026-11-25

Published: `sysmlv2-syntax` **0.1.4**, `sysmlv2-model` **0.1.3**,
`sysmlv2-semantics` **0.1.3**, `sysmlv2-interchange` **0.2.1**,
`sysmlv2-lsp` **0.2.1**, `sysmlv2-diagram` **0.2.2**,
`sysmlv2-rust` **0.1.2**, `sysmlv2-cli` **0.2.0** (breaking: the keys
of `--format json` and `sysml mcp`, below).

### Lines that can be told apart

`sysmlv2-diagram`

- A line leaves its box straight for twice the length of the marker it
  carries before it turns, and no other line crosses that stretch: a
  line run just under a row of diamonds read as ending in whichever
  diamond it passed.
- Each end of a line has a port of its own on the border the layering
  points it out of, ordered along that border so that what leaves a box
  goes the way its lines are going.
- The level stretches between two rows are a marker's breadth and more
  apart. A drawing with many lines between its rows is taller for it.

### A name declared twice is said where it is repeated

`sysmlv2-semantics`, `sysmlv2-cli`, `sysmlv2-lsp`

- Two declarations of one name in one namespace are reported at the
  second, saying which name it is and where the first is -- in
  `sysml check`'s text and JSON (`detail`, `first`), in `check` over
  MCP, and in the editor, with the first declaration as related
  information. They were one violation of the namespace around them,
  in the specification's general words, and six `part def Vehicle`
  read as one unnamed complaint about the package.
- The editor and the playground show it as an error, as `sysml check`
  counts it. The other constraints stay warnings there: they are asked
  of what this toolchain builds of the abstract syntax, and a repeated
  name is in the text itself.

### One spelling for every key, a name for every element, and the whole model written back

`sysmlv2-cli`, `sysmlv2-semantics`, `sysmlv2-lsp`, `sysmlv2-model`

- **Breaking:** every key `sysml --format json` and `sysml mcp` name
  themselves is `snake_case`, as the arguments already were:
  `parseErrors`, `libraryUnresolved`, `declaredAs`, `didYouMean`,
  `endOffset`, `endLine`, `endColumn`, `shortName` and `newText` are now
  `parse_errors`, `library_unresolved`, `declared_as`, `did_you_mean`,
  `end_offset`, `end_line`, `end_column`, `short_name` and `new_text`.
  The check that `sysml mcp` answered and the one the command line
  printed had spelt the same hint two ways. What the protocols define
  (MCP's `inputSchema`, LSP's `newText`) and the standard JSON's
  metamodel names (`declaredName`, `@id`) are left as they are.
- `import_json` writes back the whole of a model rather than its
  declarations: connections, bindings, flows, messages, interfaces and
  allocations by the ends they connect; successions, with `then b;` and
  `then action b;` where one follows the step before it; decisions'
  `if g then b;` and `else c;`; transitions with their triggers, guards
  and effects; `accept`, `send`, `assign`, `if`, `while`, `loop`, `for`
  and `terminate`; `perform`, `exhibit`, `include`, `satisfy`, `assert`,
  `render` and events; metadata, dependencies, filtered imports,
  exposures, named comments and what they are `about`; KerML's
  connectors, `unions`, `intersects`, `differences`, `disjoint from`,
  `featured by` and `inverse of`; and every expression -- as the text
  the document kept of it, which `sysml export` keeps of each, and
  otherwise from its structure. Exported again, what it writes of each
  official example whose names all resolve is the document it was read
  from in 31 of 32 training directories, 37 of 38 example and validation
  directories, and 8 of 13 KerML ones.
- Each name it writes is the one that finds the element from where it
  stands -- through an import, from the nearest namespace that holds it,
  or from `$::` past a nearer declaration of the same name -- rather than
  its whole qualified name, which does not reach a private member and
  which a package of the model's own can hide.
- `interface a to b;` connects `a` and `b`. It was read as an interface
  named `a` with the one end `b`: SysML writes an interface's declaration
  only in front of `connect`, as KerML writes a connector's only in front
  of `from`.
- The unit in `accept after 5 [s] then off;` is part of the time it
  waits, and no longer the multiplicity of the transition: only a step's
  name takes one in a statement, as `then timeslice t[0..*]` does.
- `import A::**;` is the import of `A` and everything under it, a
  `MembershipImport`, and no longer the `NamespaceImport` that
  `A::*::**` is, which does not bring `A` in.
- Writing `[*]` asked `LiteralInfinity` for a value it has no property
  for, which a debug build stops on.
- An element that declares no name of its own but borrows one, such as
  `part :>> engine;`, is named by that name in `sysml check`, in the
  language server's hover and signature help, and in suggestions,
  rather than as `'?'`.

### Any language, both ways

`sysmlv2-rust` **0.1.2**, `sysmlv2-cli` **0.1.5**

Rust is the language that ships, as it was; every other is now yours to
add. Both halves of the seam live in `sysmlv2-rust`, stated as data in
no language in particular, rather than in crates of their own: the
official support is for Rust, and the way to another language is part
of it.

- `sysml import-code` imports code in any language the way Doxygen
  takes one it has never heard of: through a program that writes what
  the tool already reads. What is already read is a *surface* — the
  records, enumerations, interfaces and functions some code declares,
  as JSON, in no language in particular — and one writer turns any
  surface into a package whose every definition carries a `@code`
  binding. Which names are quoted, how two members that want one name
  are told apart, what is refused for naming a type nothing declares:
  decided once, in `sysml_rust::surface`, and not by each importer
  again.
- The importer is found by name on `PATH`, as `cargo` and `git` find a
  subcommand: `sysml-import-<lang>`, where the language is the inputs'
  extension unless `--lang` names it or `--via` names the command. It
  may write the surface or the SysML itself. Either way the package is
  parsed and resolved against the standard library before it is
  written out, and an importer that got a name wrong is told here
  rather than by the first model that imports what it wrote.
  `--schema` prints what a surface is.
- `import-rust` now reads a crate as a surface and writes it through
  the same writer, so the two subcommands cannot drift; `--surface`
  writes that JSON instead of the SysML, which is the quickest way to
  see what an importer for another language has to say. What the
  fixture crate imports as is unchanged to the byte, except two
  comment lines that no longer say `Rust`.
- The MCP server's `import_code` takes a surface as an object, and its
  input schema is the surface's own, so a client builds the call from
  what a front end's author reads. An agent may write one itself, for
  a language no tool reads yet: it says what it can see of the code,
  and the answer is a checked package rather than a guess.
- `examples/import-python` is such an importer, in two hundred lines
  of Python, with the package it writes checked in beside it and held
  there by a test.
- `sysmlv2-rust` gains `surface`, `plan` and `binding` as public
  modules, `rustdoc_to_surface`, and a `schema` feature that derives
  the JSON schema of a surface and of a plan; nothing it had is
  changed. It depends on `sysmlv2-semantics` now, since a plan is read
  off a resolved workspace.
- The same seam the other way: `sysml codegen --lang <lang>` hands the
  plan — what the model implies for code, in no language in particular,
  as `sysml plan` prints it — to `sysml-gen-<lang>` on `PATH` on
  standard input, and takes what comes back as the code. `--lang rust`
  is the generator built in, and writes what `rustgen` writes. A model
  that does not resolve is refused before any generator runs, as
  `rustgen` refuses it. `--via` names a command instead, and both it
  and `import-code --via` now split the command as a shell would, so a
  path with a space in it can be quoted.
- The plan moved out of the tool into `sysml_rust::plan`, where a
  generator written in Rust reads it back as a `Plan` rather than as
  JSON; `sysml plan --schema` prints its schema for one written in
  anything else.
  The metaclass and shape a definition is planned with are `String`s
  now, not borrowed for the life of the program. Two things are no
  longer planned as records: a metadata definition, which is the
  vocabulary an annotation is written in, and the conjugated port
  implied beside every port definition, which a generator could not
  even name — a class `code` and a class `~Gpio` came out of a model
  that declared neither.
- `examples/generate-python` is a generator for Python, with the module
  it writes for a thermostat model checked in beside it and held there
  by a test; it imports and runs as it is.

### A quantity is a number

`sysmlv2-rust` **0.1.2**, `sysmlv2-cli` **0.1.5**

- A feature typed by a scalar quantity — `ISQ::MassValue`, or a
  model's own `attribute def Payload :> MassValue` — is generated as
  the `f64` of SI coherent units it holds, with the unit on the line
  above it: `` /// `SpeedValue` in `m/s`. `` Before, it had no Rust
  type and was left out, and so was every calculation with one among
  its parameters. Over the corpus's examples and training models, the
  features left out for want of a type go from 198 to 82 and the
  definitions from 53 to 6, among them the four calculations of
  `Dynamics.sysml`; every file generated still compiles.
- A feature that names no type and subsets one that does holds what
  that one holds: `attribute mass :> ISQ::mass;`, which is how the
  corpus writes most of its quantities, is a `MassValue`, as is a
  subset of it, however many subsets away. The multiplicity stays the
  subset's own, so `in m :> ISQ::mass` is one mass and not the `[*]`
  of them `ISQ::mass` allows. The generator and the plan ask this in
  one place, where they used to each follow a redefinition one step
  and stop. The unit is read off the
  dimension the library gives the quantity, not off a list of names.
- A value written with a unit is converted: `2500 [g]` is `2.5`,
  `100 [km/h]` is `27.7777777777778`, `3 [ft]` is `0.9144`, and
  `s [km/h]` over a parameter is `s * 0.2777777777777778`. A unit is
  worth what the library says — `kW` is `kilo` times `W`, which is
  `J/s`, down to `kg*m/s^2` — and its names are the ones resolved where
  it is written. Degree Celsius and Fahrenheit are not converted: the
  library makes them units of temperature *difference*, and `20
  ['°C']` written for a temperature would come out twenty kelvin.
- A model's own quantity definition is `pub type Payload = f64;`
  rather than a struct of the library's machinery for a quantity
  value.
- A declared value the generator cannot write — `= y * 2`, or one of
  those temperatures — still starts the field at its type's default,
  but now says so on the line above the field and among what was left
  open. It used to read as a zero the model chose.
- The plan says a quantity is a `Real`, as its documentation always
  claimed and its code never did — a quantity value specializes
  `NumericalValue`, which is above `Real`, and the walk up its
  supertypes never got there — and gains `unit`, the SI unit that
  number counts.

### Two lines that cross are drawn crossing

`sysmlv2-diagram` **0.2.2**

- Where one line runs across another, the one drawn along the page now
  steps over the one drawn down it: a small arc, a third of the font
  across and as high, standing over the crossing. A crossing drawn flat
  reads as a junction — which is what a port square and an n-ary dot are
  drawn to say — so a drawing claimed a connection the model never had.
  The eight examples in the corpus that have any crossings at all had
  205 of them between them, 155 in the vehicle example alone.
- A line that stops on another still meets it flat: two lines drawn to
  one port touch at the square, and a line turning into a channel
  another runs along meets it at the bend. Neither is a crossing. Two
  crossings too close together for separate arcs are carried by one arc
  wide enough for both, and a crossing with no room for the arc before
  the bend at either end is left flat.
- Every line is now written out after the last of them is worked out,
  because what a line does where it meets another is a property of the
  pair. A line with no bend in it is still a `<line>` where nothing
  crosses it; the routes a layout engine hands back are now spelled with
  `H` and `V` like the renderer's own detours, rather than with `L`.

## 2026-09-17

Nine of the ten went up together: `sysmlv2-syntax` 0.1.3, `sysmlv2-model`
0.1.2, `sysmlv2-semantics` 0.1.2, `sysmlv2-stdlib` 0.1.1,
`sysmlv2-interchange` 0.2.0, `sysmlv2-diagram` 0.2.1, `sysmlv2-rust`
0.1.1, `sysmlv2-lsp` 0.2.0 and `sysmlv2-cli` 0.1.4. `sysmlv2-corpus` is
not published and never was.

### A name is drawn in a face wider than the one it was measured in

`sysmlv2-diagram` **0.2.1**

- A package's name no longer hangs over the end of the tab it is written
  in. A name is set bold, and a bold face is about a tenth wider than the
  regular one at the same size, which boxes have allowed for since they
  were written and packages and swimlanes had not.
  `ArduinoCompatibleHardware` came to 198 px in DejaVu Sans Bold — what a
  Linux box renders `Arial, Helvetica, sans-serif` as — and was given
  190; thirteen of the fifty-seven package names in the corpus were over
  their tabs the same way.
- A frame now leaves room for the corner its tab is cut off at as well,
  so a package holding one small box under a long name is not widened to
  the name and then narrowed again by the cut.

### A language server that runs where there is no machine

`sysmlv2-lsp` **0.2.0**, and `sysmlv2-wasm`, which is new and is not
published: it is the inside of the VSCode extension.

- The server no longer reads its messages from a channel or its files
  from a filesystem, because a browser has neither to offer.
  `Session::handle` takes one message and hands back the messages that
  answer it, and `Files` says where a project's files come from — a
  disk, or the client, which in a browser is the only side of the
  connection that can read a workspace. `run` over stdio is that session
  with a loop around it; the binary and every other editor's client are
  unchanged.
- Two additions to what a client may say, for a client that has to do
  the reading: `initializationOptions.files` is the set of files the
  project starts as, and `sysml/files` is how it changes afterwards —
  each `{ "uri", "text" }`, and a `text` of `null` a file that is gone.
  The set travels in the handshake rather than after it so that the
  first document opened is not diagnosed against a project of nothing.
- `sysmlv2-wasm` compiles all of it to `wasm32-unknown-unknown`: 6.3 MiB,
  1.7 MiB over the wire, holding the parser, the metamodel, name
  resolution, the constraints, the diagrams and the standard library.
  The toolchain is `rustup target add wasm32-unknown-unknown` and
  `cargo build` — what crosses between the two languages is one string
  each way, which is not worth a binding generator pinned to a crate's
  version.
- The VSCode extension (**0.2.0**) ships that module instead of five
  platform binaries, and runs in a browser as well as on a machine. The
  package is 1.8 MB where each platform's was 3.9 MB.
- What the server wrote to standard error it now says in
  `window/logMessage`. Standard error in a worker goes nowhere at all,
  and a library path that would not open was a setting that went wrong
  in silence.
- One crate in the workspace does not take the workspace's
  `unsafe_code = "forbid"`: `sysmlv2-wasm` keeps it at `deny`, with the
  exception on the module holding the four exports, because
  `#[no_mangle]` is itself an unsafe attribute and a `cdylib` has no
  other way to name what it exports. Everything the model is actually
  made of still forbids it.

### A reserved word written as a name

`sysmlv2-syntax` **0.1.3**, `sysmlv2-model` **0.1.2**

- A role keyword is the role of the declaration it leads, and of no
  other. It used to be whichever role keyword turned up anywhere in the
  declaration — and a declaration collects loose keywords, because a
  reserved word written as a name is swept up into it. So
  `part frame : R;` came out as a framed concern, which the standard
  makes a kind of requirement constraint, and
  `validateRequirementConstraintMembershipIsComposite` and
  `validateRequirementConstraintMembershipOwningType` were both violated
  by a file that declares no requirement at all. Nothing in the message
  pointed at the name, which is where the mistake was.
- A definition named after a reserved word is reported, with the
  quoting that fixes it: ``part def frame;`` now says ``` `frame` is
  reserved; write `'frame'` to use it as a name ```. The word used to be
  swept up the same way and the definition came out with no name, in
  silence, because nothing had asked it for one. The word is kept as the
  name it was written as, so an editor can still find and rename it.
- Only where a definition is named. A usage's name is not so certain:
  `return part : Engine;` is a return parameter that is a part, and
  `succession first [0..1] a then [1] b;` opens the succession's own
  clause — in both the keyword is doing its own job in the very position
  a name would take, and the official corpus writes both.

### What a name that resolved to nothing might have meant, in an editor

`sysmlv2-lsp` **0.2.0**

- `textDocument/codeAction` answers with the spellings a dangling name
  might have wanted, as edits. `Workspace::suggestions` has told the two
  mistakes apart since `sysml check` and the MCP server first asked it —
  a name nothing declares was mistyped, a name something declares was
  never in scope here — and the server was the one front end that had
  never asked. Both come back as `quickfix`, and the title says which.
- Asked rather than published. That walk is over every declared name,
  sixty thousand with the standard library loaded, which is nothing on
  the click that wants it and a stutter on every keystroke.

### SysML v2 in a browser tab, with nothing behind it

`web`, which is new, publishes no crate and is not on crates.io: it is a
static site.

- The toolchain as a page, at
  [haradama.github.io/sysml-v2-rs](https://haradama.github.io/sysml-v2-rs/)
  — a model on the left, the diagram of it on the right, redrawn as it is
  typed. The PlantUML web server's arrangement without the server: the
  same `.wasm` the VSCode extension ships runs in the reader's tab, so a
  model is never uploaded and the whole site is five static files and a
  module. The three views the preview has — definitions, internal
  structure, tree — and the diagnostics under the editor, each naming
  where it is written.
- The address bar carries the model, so a link is the whole thing a
  reader needs. It is a fragment, which a browser never sends.
- One **Save** button in place of the two that wrote the drawing out, and
  one dialog behind it — the page's own, in every browser. The box holds
  a name and the menu beside it the extension: `.sysml` is the model as
  it was typed, `.svg` and `.png` the drawing. `showSaveFilePicker` can
  choose the folder as well and was what this used at first, but what it
  does with the name is the browser's, and on at least one platform it
  ignores the type the reader picks and hands back `model.sysml.sysml`
  for a drawing asked for as SVG.
- The panes are divided by a handle: drag it, double-click it for half
  and half, or reach it with the keyboard and use the arrow keys.
- What the page edits, a reader can take back. A textarea keeps its own
  undo history and nothing written into `value` joins it, so applying a
  fix and indenting with `Tab` both go through `execCommand` — deprecated,
  and still the only edit a page can make that `Ctrl`+`Z` knows about.
- The editor numbers its lines, and clicking a problem asks the server
  what the name might have meant — `did you mean \`Garage::Wheel\`?` where
  nothing declares it, `\`Garage::Wheel\`, declared elsewhere` where
  something does and nothing brought it into scope. Clicking the answer
  applies it, and `Escape` puts them away.
- The editor is coloured by the grammar the VSCode extension ships, read
  by the engine VSCode itself tokenises with — so the colouring is the
  same in both and there is one grammar to keep right, held to the
  lexer's own keyword table by the extension's test. It is a `<pre>`
  under a transparent `<textarea>`; the layer is handed the showing only
  once the grammar has arrived, so a grammar that does not load leaves a
  plain editor rather than an empty one.
- The worker that drives the module is the extension's own file, bundled
  from where it lives rather than copied. Two copies of a binary
  interface is one copy that quietly stops matching the `.wasm`.
- `.github/workflows/pages.yml` builds the module, builds the site, types
  into the built page against the module that is about to be published,
  and deploys. `make web-serve` is the same thing at
  `http://localhost:8000`.

### The standard interchange, read as well as written

`sysmlv2-cli` **0.1.4**

- `sysml import <json>` reads a standard interchange document back into a
  model and says what it holds, or draws it with `--diagram`. The reader
  it calls has been round-trip tested over the whole standard library
  since it was written and was reachable from no command at all, so a
  document off a model server — which `sysml api` will fetch for you —
  had nowhere to go.
- A document that names elements it does not carry is refused in words
  rather than by a bare UUID. That is what `sysml export` writes without
  `--include-library`, since every definition implicitly specializes
  something in the library, and it is also the shape a model server
  returns for one page of elements.

### A drawing's skin answers with an error, not with a string

`sysmlv2-diagram` **0.2.0** (breaking), `sysmlv2-lsp`, `sysmlv2-cli`

- `skin::read` answers `Result<Skin, SkinError>` where it answered
  `Result<Skin, String>`. It was the one public function in the
  workspace whose error was a bare `String`, which is nobody's error but
  its own: it cannot go into a `Box<dyn Error>`, and `?` cannot carry it
  into a function that returns one. `SkinError` displays the same
  sentence, so a caller that only printed it needs no change; one that
  matched on the text does.

### What the specification says about each metaclass

`sysmlv2-model`, `sysmlv2-syntax`

- The generator lifts the paragraph the OMG metamodel writes about each
  of the 175 metaclasses and each enumeration and its literals into the
  doc comment on `ElementKind` and on the enumerations. It was there all
  along, in the same comment a constraint's `says` is read from, and
  nothing had read it. `NOTICE` says which parts of the generated file
  are the OMG's and this is now among them.
- `missing_docs` is on in every crate here. It had been off in
  `sysmlv2-model`, whose surface is generated, and in `sysmlv2-syntax`,
  where the argument was that the syntax kinds are their own
  documentation — true of the kinds, and it had been excusing `AstNode`,
  `Parse` and every accessor of the typed tree along with them. The
  exemption is now taken on `SyntaxKind` itself, where it can only cover
  what it was argued for.
- Every crate takes its lints from `[workspace.lints]` rather than
  repeating the same attributes and the same paragraph of reasoning in
  ten `lib.rs` files, where it had gone stale in eight of them. The
  binaries are held to them too, which the per-library attributes never
  reached.

### A document that is never a document

`sysmlv2-interchange` **0.2.0**

- `write_json` writes a model out an element at a time, and `read_json`
  reads one back the same way. Between them, a document of the standard
  library no longer has to exist whole as a `serde_json::Value`:

  | | before | after |
  | --- | --- | --- |
  | `sysml export --include-library` | 6,746 MB | **83 MB** |
  | `sysml import` of what it wrote | 6,938 MB | **862 MB** |

  The model is 47 MB and the document is 754 MB of text. The six
  gigabytes between them were the `Value` — a hundred and twenty times
  the model, built only to be turned into text and dropped. What is left
  on the way in is the text itself, which is what `@id` references are
  resolved against.
- Export is also quicker for it (79 s to 61 s), and the bytes it writes
  are the same bytes. Import is 21% slower (38 s to 46 s): the array is
  read twice, once for the two fields that pass one wants and once for
  each element as pass two reaches it.
- `ImportError::NotJson` says that text is not JSON at all, which is not
  what `NotAnArray` says — JSON this reader can read but did not expect.
  `serde` tells them apart and so does the message.
- `sysml api push` still builds the document whole: it sends a body
  rather than writes a file, so `to_json`/`from_json` stay as they are.
- The four tests that drive a whole document run at once again, as the
  harness would have them: 3.4 GB together, where they used to ask for
  27 and be killed for it.

### Housekeeping

- Three lines nothing executed, which the coverage gate had not been
  able to say so about: the gate runs after the measurement, and the
  measurement was the job being killed. An `assert!` evaluates its
  message only when it fails, so a sum written both as the condition and
  as the message is a line that never runs while the test passes -- it
  is named once now and said once. A `sysml/files` this server cannot
  read, and a buffer that is no file, are both answered in a test.
- The four tests that drive a whole interchange document take it in
  turns and share the one document. A document that carries the library
  is 754 MB, `export` peaks around 6.7 GB writing it and `import` around
  6.9 GB reading it back, and the test harness runs as many at once as
  the machine has cores -- so four asked for 27 GB, which is more than a
  CI runner has. What a runner does about that is kill the process, so
  two jobs came back signalled with no test having failed and nothing
  said about why. One at a time is 6.8 GB and 760 MB on disk.

- `sysml rustgen` writes its `#![allow(...)]` header the way `rustfmt`
  would, so the first thing it generates is no longer the first thing
  that comes back as a diff.
- `tools/render` and `examples/arduino-uno` are held to `cargo fmt` and
  `cargo clippy` in CI. Both sit outside the workspace, so neither gate
  had ever read them, and both were failing `fmt`.
- The `sysml` tool is built for five platforms on each `v*` tag and
  attached to the release with checksums. `cargo install` wants a
  toolchain, and the people this is for are systems engineers.
- `cargo deny check` runs weekly and on any change to what is depended
  on: advisories, yanked crates, and the licence of everything in the
  tree. What it answers changes without anything here changing, which is
  why it has a schedule of its own. `deny.toml` names each licence and
  what is under it — EPL-2.0 scoped to `sysmlv2-stdlib` alone, since
  carrying the OMG library is the reason that crate exists.

## Earlier

The versions on crates.io before this were cut from `main` without a file
like this one. What each number moved for is written beside it in
`Cargo.toml` — the workspace manifest for the dependency floors, each
crate's own for its version — and the commit that moved it says the rest.
