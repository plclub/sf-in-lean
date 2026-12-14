import SFLMeta

import TS.StlcProp
import LF.CustomTactics

open Verso.Genre Manual
open SFLMeta

#doc (Manual) "MoreStlc: More on the Simply Typed Lambda-Calculus" =>
%%%
tag := "MoreStlc"
htmlSplit := .never
file := some "MoreStlc"
%%%

:::dev PotentialImprovement
Not enough quizzes??
:::

# Simple Extensions to STLC

The simply typed lambda-calculus has a rich enough structure to make
its theoretical properties interesting, but it is not much of a
programming language!

In this chapter, we begin to close the gap with real-world languages by
introducing a number of familiar features that have straightforward
treatments at the level of typing.

## Numbers

::::full
As we saw in the `StlcExtended` exercises at the end of the {ref "StlcProp"}[StlcProp]
chapter, adding types, constants, and primitive operations for
natural numbers is easy — basically just a matter of combining
the {ref "Types"}[Types] and {ref "Stlc"}[Stlc] chapters.  Adding more realistic
numeric types like machine integers and floats is also
straightforward, though of course the specifications of the
numeric primitives become more fiddly.
::::

::::terse
Adding types, constants, and primitive operations for
natural numbers is easy (as we saw in the `StlcExtended` exercises).
::::

::::full
When writing a complex expression, it is useful to be able
to give names to some of its subexpressions to avoid repetition
and increase readability.  Most languages provide one or more ways
of doing this.  In OCaml and Haskell, for example, we can write `let x = t₁ in t₂` to mean
 "reduce the expression `t₁` to a value and
bind the name `x` to this value while reducing `t₂`."

Our `let`-binder follows OCaml in choosing a standard
_call-by-value_ evaluation order, where the `let`-bound term must
be fully reduced before reduction of the `let`-body can begin.
The typing rule `let` tells us that the type of a `let` can be
calculated by calculating the type of the `let`-bound term,
extending the context with a binding with this type, and in this
enriched context calculating the type of the body (which is then
the type of the whole `let` expression).

At this point in the book, it's probably easier simply to look at
the rules defining this new feature than to wade through a lot of
English text conveying the same information.  Here they are:
::::

::::terse
A more interesting extension... let-bindings.

When writing a complex expression, it is often useful to give
names to some of its subexpressions: this avoids repetition and
often increases readability.
::::

Syntax:

```bnf
t ::= "..."
    | "let" x "=" t "in" t  ("let-binding") ;
```

Reduction:
```display +centered
              t₁ ⟶ t₁'
------------------------------------  (let₁)
let x = t₁ in t₂ ⟶ let x = t₁' in t₂

           v₁.IsValue
-------------------------------       (letValue)
let x = v₁ in t₂ ⟶ [x := v₁] t₂
```

Typing:

```display +centered
       Γ ⊢ t₁ ⦂ τ₁
  x ↦ τ₁ ; Γ ⊢ t₂ ⦂ τ₂
-------------------------  (let)
Γ ⊢ let x = t₁ in t₂ ⦂ τ₂
```

## Pairs

::::full
Our functional programming examples in Lean have made
frequent use of _pairs_ of values.  The type of such a pair is
called a _product type_.

The formalization of pairs is almost too simple to be worth
discussing.  However, let's look briefly at the various parts of
the definition to emphasize the common pattern.
::::

In Lean, there are two ways of extracting the components of a pair:
_pattern matching_ and the projection operators `fst` and `snd`.
We'll do our pairs the latter way.  For example, here's how we'd
write a function that takes a pair of numbers and returns the pair of
their sum and difference:

```display +centered
λX : Nat × Nat.
   let Sum = fst X + snd X in
   let Diff = fst X - snd X in
   (Sum, Diff)
```

::::full
Adding pairs to the simply typed lambda-calculus, then, involves
adding two new forms of term — pairing, written `(t₁,t₂)`, and
projection, written `fst t` for the first projection from `t` and
`snd t` for the second projection — plus one new type constructor,
`τ₁ × τ₂`, called the _product_ of `τ₁` and `τ₂`.

We present a grammar with these changes to terms `t` and types `τ` below.
Along with these, we also present a change to the definition
of _values_, characterized as a grammar on the metavariable `v`.
Think of this not as a real, separate syntactic category from terms `t`,
but rather as a grammar-based presentation of `IsValue`, which makes
the rules a bit more intuitive. We say more about this below.
::::

Syntax:

```bnf
t ::= "..."
    | "(" t "," t ")"  ("pair")
    | "fst" t          ("first projection")
    | "snd" t          ("second projection") ;

v ::= "..."
    | "(" v "," v ")"  ("pair value") ;

τ ::= "..."
    | τ "×" τ    ("product type") ;
```

::::full
For reduction, we need several new rules specifying how pairs and projection behave.
::::

::::terse
Reduction:
::::

```display +centered
     t₁ ⟶ t₁'
------------------  (pair₁)
(t₁,t₂) ⟶ (t₁',t₂)

     v₁.IsValue
     t₂ ⟶ t₂'
------------------  (pair₂)
(v₁,t₂) ⟶ (v₁,t₂')

      t ⟶ t'
  --------------    (fst₁)
  fst t ⟶ fst t'

    v₁.IsValue
    v₂.IsValue
 ----------------   (fstPair)
 fst (v₁,v₂) ⟶ v₁

      t ⟶ t'
  --------------    (snd₁)
  snd t ⟶ snd t'

    v₁.IsValue
    v₂.IsValue
 ----------------   (sndPair)
 snd (v₁,v₂) ⟶ v₂
```

::::full
Rules `fstPair` and `sndPair` say that, when a fully
reduced pair meets a first or second projection, the result is
the appropriate component.  The congruence rules `fst₁` and
`snd₁` allow reduction to proceed under projections, when the
term being projected from has not yet been fully reduced.
`pair₁` and `pair₂` reduce the parts of pairs: first the
left part, and then — when a value appears on the left — the right
part.  The ordering arising from the use of the metavariables `v`
and `t` in these rules enforces a left-to-right evaluation
strategy for pairs.  We've
also added a clause to the definition of values, above, specifying
that `(v₁,v₂)` is a value.  The fact that the components of a pair
value must themselves be values ensures that a pair passed as an
argument to a function will be fully reduced before the function
body starts executing.

About values `v`: As noted above, `v` is written as its own set of
BNF productions, but the convention is that any occurrence of `v` in
an inference rule stands for a term `t` such that `t.IsValue` holds.
Many presentations, such as those in other textbooks and scientific
papers, rely on this convention alone, leaving the `v.IsValue`
premises out of the rules entirely; we include them anyway, for
clarity. A reader who misunderstands our grammar
convention would be confused about statements such as
`snd (v₁,v₂) ⟶ v₂` (in the conclusion of rule `sndPair`) since the `⟶`
relation applies to terms `t` and not (syntactic) values `v`.
Since readers of this text are learning semantics for the first time,
to avoid this confusion we use the grammar `v` to be suggestive, but specify `v.IsValue`
directly to emphasize that `v` is indeed a term. This approach also makes the
informal rules map more closely to their Lean formalization below.
::::

::::full
The typing rules for pairs and projections are straightforward.
::::

::::terse
Typing:
::::

```display +centered
     Γ ⊢ t₁ ⦂ τ₁
     Γ ⊢ t₂ ⦂ τ₂
----------------------  (pair)
Γ ⊢ (t₁, t₂) ⦂ τ₁ × τ₂

   Γ ⊢ t ⦂ τ₁ × τ₂
   ---------------      (fst)
   Γ ⊢ fst t ⦂ τ₁

   Γ ⊢ t ⦂ τ₁ × τ₂
   ---------------      (snd)
   Γ ⊢ snd t ⦂ τ₂
```

::::full
`pair` says that `(t₁, t₂)` has type `τ₁ × τ₂` if `t₁` has
type `τ₁` and `t₂` has type `τ₂`.  Conversely, `fst` and `snd`
tell us that, if `t` has a product type `τ₁ × τ₂` (i.e., if it
will reduce to a pair), then the types of the projections from
this pair are `τ₁` and `τ₂`.
::::

## Unit

Another handy base type is the singleton type `Unit`.

::::full
It has a single element — the term constant `unit` (with a small `u`) —
and a typing rule making `unit` an element of `Unit`.  We
also add `unit` to the set of possible values — indeed, `unit` is
the _only_ possible result of reducing an expression of type `Unit`.
::::

Syntax:

```bnf
t ::= "..."
    | "unit"  ("unit") ;

v ::= "..."
    | "unit"  ("unit value") ;

τ ::= "..."
    | "Unit"  ("unit type") ;
```

Typing:

```display +centered
---------------  (unit)
Γ ⊢ unit ⦂ Unit
```

::::full
It may seem a little strange to bother defining a type that
has just one element — after all, wouldn't every computation
living in such a type be trivial?

This is a fair question, and indeed in the STLC the `Unit` type is
not especially critical (though we'll see two uses for it below).
Where `Unit` really comes in handy is in richer languages with
_side effects_ — e.g., assignment statements that mutate
variables or pointers, exceptions and other sorts of nonlocal
control structures, etc.  In such languages, it is convenient to
have a type for the (trivial) result of an expression that is
evaluated only for its effect.
::::

::::quiz
Is `unit` the only term of type `Unit`?

    (A) Yes

    (B) No

:::quizSolution
No! For instance `(λX:Unit. X) unit` is also a term of type `Unit`.
:::
::::

## Sums

Many programs need to deal with values that can take two distinct
forms.  For example, we might identify students in a university
database using _either_ their name _or_ their id number. A search
function might return _either_ a matching value _or_ an error code.

These are specific examples of a binary _sum type_ (sometimes called
a _disjoint union_), which describes a set of values drawn from
one of two given types, e.g.:

```display +centered
Nat + Bool
```

::::terse
We create elements of these types by tagging elements of the
component types, telling on which side of the sum we are putting
them. E.g.,

```display +centered
inl 42   ⦂ Nat + Bool
inr true ⦂ Nat + Bool
```
::::

::::full
We create elements of these types by _tagging_ elements of
the component types.  For example, if `n` is a `Nat` then `inl n`
is an element of `Nat + Bool`; similarly, if `b` is a `Bool` then
`inr b` is a `Nat + Bool`.  The names of the tags `inl` and `inr`
arise from thinking of them as functions

```display +centered
inl ⦂ Nat  → Nat + Bool
inr ⦂ Bool → Nat + Bool
```

that "inject" elements of `Nat` or `Bool` into the left and right
components of the sum type `Nat + Bool`.  (But note that we don't
actually treat them as functions in the way we formalize them:
`inl` and `inr` are keywords, and `inl t` and `inr t` are primitive
syntactic forms, not function applications.)
::::

In general, the elements of a type `τ₁ + τ₂` consist of the
elements of `τ₁` tagged with the token `inl`, plus the elements of
`τ₂` tagged with `inr`.

As we've seen in Lean programming, one important use of sums is
signaling errors:

```display +centered
Div ⦂ Nat → Nat → (Nat + Unit)
Div =
  λX:Nat. λY:Nat.
    if iszero Y then
      inr unit
    else
      inl ...
```

::::full
The type `Nat + Unit` above is in fact isomorphic to {lean}`Option Nat` in Lean -
i.e., it's easy to write functions that translate back and forth.

To _use_ elements of sum types, we introduce a `case`
construct (a very simplified form of Lean's `match`) to destruct
them. For example, the following procedure converts a `Nat + Bool` into a `Nat`:
::::

::::terse
Values of sum type are "destructed" by case analysis:
::::

```display +centered
GetNat ⦂ Nat + Bool → Nat
GetNat =
  λX:Nat + Bool.
    case X of
      inl N => N
    | inr B => if B then 1 else 0
```

More formally...

Syntax:

```bnf
t ::= "..."
    | "inl" τ t                                        ("tagging (left)")
    | "inr" τ t                                        ("tagging (right)")
    | "case" t "of" "inl" x "=>" t "|" "inr" x "=>" t   ("case analysis") ;

v ::= "..."
    | "inl" τ v  ("tagged value (left)")
    | "inr" τ v  ("tagged value (right)") ;

τ ::= "..."
    | τ "+" τ  ("sum type") ;
```

Reduction:

```display +centered
                    t₁ ⟶ t₁'
             ----------------------                (inl)
             inl τ₂ t₁ ⟶ inl τ₂ t₁'

                    t₂ ⟶ t₂'
             ----------------------                (inr)
             inr τ₁ t₂ ⟶ inr τ₁ t₂'

                     t ⟶ t'
     ---------------------------------------       (case)
     case t of inl x₁ => t₁ | inr x₂ => t₂ ⟶
     case t' of inl x₁ => t₁ | inr x₂ => t₂

                 v₁.IsValue
-------------------------------------------------  (caseInl)
case (inl τ₂ v₁) of inl x₁ => t₁ | inr x₂ => t₂ ⟶
                  [x₁ := v₁]t₁

                 v₂.IsValue
-------------------------------------------------  (caseInr)
case (inr τ₁ v₂) of inl x₁ => t₁ | inr x₂ => t₂ ⟶
                  [x₂ := v₂]t₂
```

Typing:

```display +centered
                 Γ ⊢ t₁ ⦂ τ₁
           -----------------------              (inl)
           Γ ⊢ inl τ₂ t₁ ⦂ τ₁ + τ₂

                 Γ ⊢ t₂ ⦂ τ₂
           -----------------------              (inr)
           Γ ⊢ inr τ₁ t₂ ⦂ τ₁ + τ₂

               Γ ⊢ t ⦂ τ₁ + τ₂
             x₁ ↦ τ₁; Γ ⊢ t₁ ⦂ τ₃
             x₂ ↦ τ₂; Γ ⊢ t₂ ⦂ τ₃
----------------------------------------------  (case)
Γ ⊢ case t of inl x₁ => t₁ | inr x₂ => t₂ ⦂ τ₃
```

We use the type annotations on `inl` and `inr` to make the typing
relation deterministic (each term has at most one type), as we
did for functions.

::::full
Without this extra information, the typing rule `inl`, for
example, would have to say that, once we have shown that `t₁` is
an element of type `τ₁`, we can derive that `inl t₁` is an element
of `τ₁ + τ₂` for _any_ type `τ₂`.  For example, we could derive both
`inl 5 : Nat + Nat` and `inl 5 : Nat + Bool` (and infinitely many other types).
This peculiarity (technically, a failure of uniqueness of types) would mean
that we cannot build a typechecking algorithm simply by "reading the rules from bottom to
top" as we could for all the other features seen so far.

There are various ways to deal with this difficulty.  One simple
one — which we've adopted here — forces the programmer to
explicitly annotate the "other side" of a sum type when performing
an injection.  This is a bit heavy for programmers (so real
languages adopt other solutions), but it is easy to understand and formalize.
::::

::::dev PotentialImprovement
AAA: The explanation above is not entirely accurate. The
exact same problem appears with functions. Perhaps it would be
better to remove this explanation and just say that we want to make
the typing rules simpler.  BCP: Don't see in what way this is
inaccurate...
::::

::::quiz
What does the following term step to (in one step)?

```display
      let F = λX : Nat + Bool.
         case X of
           inl N => N + 3
         | inr B => 0 in
      F (inl Bool 4)
```

```display
    (A)  (λX : Nat + Bool.
            case X of
              inl N => N + 3
            | inr B => 0
         ) (inl Bool 4)

    (B) 7

    (C)  case inl Bool 4 of
           inl N => N + 3
         | inr B => 0

    (D) F (inl Bool 4)
```

:::quizSolution
(A). A `let` steps by reducing to the expression being bound until it is a value, and
then substituting that value in the body. Here, the bound expression is
already a value — a lambda — so we substitute immmediately:
`let F = v in t ⟶ [F := v]t`, where `v` is the lambda.
:::
::::

::::quiz
What about this one?

```display
  (λX : Nat + Bool.
     case X of
       inl N => N + 3
     | inr B => 0
  ) (inl Bool 4)
```

```display
   (A)  7

   (B)  case inl Bool 4 of
          inl N => N + 3
        | inr B => 0

   (C)  4 + 3
```

:::quizSolution
(B). An application evaluates the function part to a value, first, and then the argument,
second. When both are values, it invokes substitution: `(λX : τ. t) v ⟶ [X := v]t`.
Here, both the function and the argument (`inl Bool 4`) are already values, so we
perform precisely this substitution, giving the `case` term in (B).
:::
::::

::::quiz
What about this one?

```display
       case inl Bool 4 of
           inl N => N + 3
         | inr B => 0

   (A)  4 + 3

   (B)  7

   (C)  0
```

:::quizSolution
(A). The scrutinee is an `inl`-tagged value, so `ST_CaseInl` fires,
substituting `4` for `N` in the left branch and giving `4 + 3`.
:::
::::

## Lists

::::full
The typing features we have seen can be classified into
_base types_ like `Bool`, and _type constructors_ like `→` and
`×` that build new types from old ones.  Another useful type
constructor is `List`.  For every type `τ`, the type `List τ`
describes finite-length lists whose elements are drawn from `τ`.

In principle, we could encode lists using pairs, sums, unit, and
_recursive_ types. But giving semantics to recursive types is
non-trivial. Instead, we'll just discuss the special case of lists
directly.

Below we give the syntax, semantics, and typing rules for lists.
Except for the fact that explicit type annotations are mandatory
on `nil` and cannot appear on `cons`, these lists are essentially
identical to those we built in Lean.  We use `case`, rather than
`head` and `tail` operators, to destruct lists, to avoid dealing
with questions like "what is the `head` of the empty list?"

For example, here is a function that calculates the sum of
the first two elements of a list of numbers:

```display +centered
λ X:List Nat.
case X of
  nil   => 0
  | A :: Xs' => case Xs' of
               nil    => A
               | B :: Xs'' => A + B
```
::::

Syntax:

```bnf
t ::= "..."
    | "nil" τ                                      ("empty list")
    | t "::" t                                     ("cons")
    | "case" t "of" "nil" "=>" t "|" x "::" x "=>" t  ("case analysis") ;

v ::= "..."
    | "nil" τ    ("nil value")
    | v "::" v   ("cons value") ;

τ ::= "..."
    | "List" τ  ("list of τs") ;
```

Reduction:

```display +centered
                    t₁ ⟶ t₁'
              --------------------                 (cons₁)
              t₁ :: t₂ ⟶ t₁' :: t₂

                    v₁.IsValue
                    t₂ ⟶ t₂'
              --------------------                 (cons₂)
              v₁ :: t₂ ⟶ v₁ :: t₂'

                    t₁ ⟶ t₁'
    -----------------------------------------      (listCase₁)
    (case t₁ of nil => t₂ | xh :: xt => t₃) ⟶
    (case t₁' of nil => t₂ | xh :: xt => t₃)

------------------------------------------------   (listCaseNil)
(case nil τ₁ of nil => t₂ | xh :: xt => t₃) ⟶ t₂

                  vh.IsValue
                  vt.IsValue
-------------------------------------------------  (listCaseCons)
(case (vh :: vt) of nil => t₂ | xh :: xt => t₃) ⟶
               [xh:=vh][xt:=vt] t₃
```

 Typing:

```display +centered
              --------------------                (nil)
              Γ ⊢ nil τ₁ ⦂ List τ₁

                  Γ ⊢ t₁ ⦂ τ₁
                Γ ⊢ t₂ ⦂ List τ₁
             ----------------------               (cons)
             Γ ⊢ t₁ :: t₂ ⦂ List τ₁

                Γ ⊢ t₁ ⦂ List τ₁
                  Γ ⊢ t₂ ⦂ τ₂
      (xh ↦ τ₁; xt ↦ List τ₁; Γ) ⊢ t₃ ⦂ τ₂
------------------------------------------------  (listCase)
Γ ⊢ (case t₁ of nil => t₂ | xh :: xt => t₃) ⦂ τ₂
```

## General Recursion

Another facility found in most programming languages (including Lean)
is the ability to define recursive functions.  For example,
we would like to be able to define and use the factorial function
like this:

```display +centered
let Fact = λX:Nat.
             if X=0 then 1 else X * (Fact (pred X)) in
Fact 3
```

Note that the right-hand side of this binder mentions `Fact`, the
variable being bound — something that is not allowed according
to the way we defined `let` above.

::::full
(The body of a `let` is typechecked in the same context as the
`let` itself, which means that the recursive occurrence of `Fact` in the
body will not have a type in the context when it is looked up by the
`var` rule.)
::::

::::full
Changing the `let` rule to handle "recursive definitions"
like this is possible, but it requires some extra effort — e.g.,
passing around an extra "environment" of recursive function
definitions in the definition of the `step` relation.  We're going
to take a simpler path here.
::::

::::terse
Extending our formalization of `let`s to handle "recursive definitions"
would require non-trivial effort.
::::

::::dev PotentialImprovement
The explanations in this section are not clear enough!
::::

Here is another way of presenting recursive functions that is
a bit more verbose but equally powerful and much more straightforward
to formalize: instead of writing recursive definitions, we will define
a _fixed-point operator_ called `fix` that performs the "unfolding"
of the recursive definition in the right-hand side as needed, during
reduction.

For example, instead of
```display +centered
Fact = λX:Nat.
          if X=0 then 1 else X * (Fact (pred X))
```

we will write:

```display +centered
Fact =
    fix
      (λF:Nat → Nat.
         λX:Nat.
            if X=0 then 1 else X * (F (pred X)))
```

::::full
We can derive the latter from the former as follows:

- In the right-hand side of the definition of `Fact`, replace
  recursive references to `Fact` by a fresh variable `F`.

- Add an abstraction binding `F` at the front, with an
  appropriate type annotation.  (Since we are using `F` in place
  of `Fact`, which had type `Nat→Nat`, we should require `F`
  to have the same type.)  The new abstraction has type
  `(Nat→Nat) → (Nat→Nat)`.

- Apply `fix` to this abstraction.  This application has
  type `Nat→Nat`.

- Use all of this as the right-hand side of an ordinary
  `let`-binding for `Fact`.
::::

::::full
For the mathematically inclined,
the intuition here is that the higher-order function `F`
passed to `fix` is a _generator_ for the `Fact` function: if `F`
is applied to a function that "approximates" the desired behavior
of `Fact` up to some number `n` (that is, a function that returns
correct results on inputs less than or equal to `n` but we don't
care what it does on inputs greater than `n`), then `F` returns a
slightly better approximation to `Fact` — a function that returns
correct results for inputs up to `n+1`.  Applying `fix` to this
generator returns its _fixed point_, which is a function that
gives the desired behavior for all inputs `n`.

(The term "fixed point" is used here in exactly the same sense as
in ordinary mathematics, where a fixed point of a function `f` is
an input `x` such that `f(x) = x`.  Here, a fixed point of a
function `F` of type `(Nat→Nat)→(Nat→Nat)` is a function `f` of
type `Nat→Nat` such that `F f` behaves the same as `f`.)
::::

Syntax:
```bnf
t ::= "..."
    | "fix" t   ("fixed-point operator") ;
```

Reduction:
```display +centered
             t₁ ⟶ t₁'
-------------------------                   (fix₁)
         fix t₁ ⟶ fix t₁'

------------------------------------------  (fixAbs)
fix (λxf:τ₁.t₁) ⟶ [xf:=fix (λxf:τ₁.t₁)] t₁
```

Typing:

```display +centered
Γ ⊢ t₁ ⦂ τ₁ → τ₁
----------------  (fix)
Γ ⊢ fix t₁ ⦂ τ₁
```

::::dev PotentialImprovement
CH: Is it worth mentioning that in `fixAbs` we substitute a
non-value for a variable, but that's still okay? It may be good to give an
informal explanation. Formally, one thing that saves the day is that in the
substitution lemma we don't actually require `v` to be a value, which goes
against the informal convention used in this file (e.g., we can't omit the
value requirement in letValue without breaking determinism).
::::

::::dev PotentialImprovement
Robert Rand: This isn't very clear if the students haven't done
the nat exercises in the previous chapter. (Which is particularly likely
if stlc and morestlc are subsequent lectures in the same week.) Also,
removing the explicit annotations on the step relation might make this
more readible. (Also, doesn't fit on a slide.)  BCP 23: Yes, this is a
bit drinking from the firehose / lecturing with a firehose. Not sure
what to replace it with, though. (And breaking it across slides in the
terse version seems worse than scrolling in this — rare —
instance.))
::::

Let's see how `fixAbs` works by reducing `Fact 3 = fix F 3`, where

```display +centered
F = (λF. λX. if X=0 then 1 else X * (F (pred X)))
```

(type annotations are omitted for brevity).

```display +centered
    fix F 3

⟶ fixAbs + app₁

    (λX. if X=0 then 1 else X * (fix F (pred X))) 3

⟶ appAbs

    if 3=0 then 1 else 3 * (fix F (pred 3))

⟶ if0Nonzero

    3 * (fix F (pred 3))

⟶ fixAbs + mult₂ + app₁

    3 * ((λX. if X=0 then 1 else X * (fix F (pred X))) (pred 3))

⟶ predNat + mult₂ + app₂

    3 * ((λX. if X=0 then 1 else X * (fix F (pred X))) 2)

⟶ appAbs + mult₂

    3 * (if 2=0 then 1 else 2 * (fix F (pred 2)))

⟶ if0Nonzero + mult₂

    3 * (2 * (fix F (pred 2)))

⟶ fixAbs + 2 * mult₂ + app₁

    3 * (2 * ((λX. if X=0 then 1 else X * (fix F (pred X))) (pred 2)))

⟶ predNat + 2 * mult₂ + app₂

    3 * (2 * ((λX. if X=0 then 1 else X * (fix F (pred X))) 1))

⟶ appAbs + 2 * mult₂

    3 * (2 * (if 1=0 then 1 else 1 * (fix F (pred 1))))

⟶ if0Nonzero + 2 * mult₂

    3 * (2 * (1 * (fix F (pred 1))))

⟶ fixAbs + 3 * mult₂ + app₁

    3 * (2 * (1 * ((λX. if X=0 then 1 else X * (fix F (pred X))) (pred 1))))

⟶ predNat + 3 * mult₂ + app₂

    3 * (2 * (1 * ((λX. if X=0 then 1 else X * (fix F (pred X))) 0)))

⟶ appAbs + 3 * mult₂

    3 * (2 * (1 * (if 0=0 then 1 else 0 * (fix F (pred 0)))))

⟶ if0Zero + 3 * mult₂

    3 * (2 * (1 * 1))

⟶ multNats + 2 * mult₂

    3 * (2 * 1)

⟶ multNats + mult₂

    3 * 2

⟶ multNats

    6
```

The simply typed lambda-calculus with fixed points is a famous and
extensively studied system. It is often called _PCF_ because it is a
simple language of "partial computable functions".

::::terse
One important point to note is that, unlike
definitions in Lean, there is nothing to prevent functions defined
using `fix` from diverging.
::::

:::dev PotentialImprovement
It might be useful to say more, here, about why it makes
sense to formalize a nonterminating language in a terminating one.
Remind them that we did the same with Imp.
:::

::::quiz
Is this a well-typed Stlc term? What does it evaluate to?
```display
        fix (λF: Nat→Nat. λX:Nat. F X) 0

   (A) no

   (B) yes, diverges

   (C) yes, 42

   (D) yes, 0
```

:::quizSolution
(B). The term is well typed: `λF: Nat→Nat. λX:Nat. F X` has type
`(Nat→Nat) → (Nat→Nat)`, so applying `fix` to it gives a function of type
`Nat→Nat`, which can then be applied to `0`. But evaluating it diverges:
unfolding `fix` just calls `F` again on the same argument `X` forever.
:::
::::

::::quiz
Which of the following are (intuitively) true for Stlc + fixpoints.

(A) deterministic

(B) progress

(C) preservation

(D) normalizing (i.e. every well-typed term reduces to a normal form)

:::quizSolution
(A), (B), and (C) hold — adding `fix` doesn't introduce any choice of which
rule applies, nor does it threaten progress or preservation. But (D) fails:
the term in the previous quiz is well typed and yet never reaches a normal
form, so Stlc with fixpoints is not normalizing.
:::
::::

:::::full

::::exercise (rating := 1) (name := "halve_fix") (optional := true)

Translate this informal recursive definition into one using `fix`:
```display +centered
Halve =
  λX:Nat.
     if X=0 then 0
     else if (pred X)=0 then 0
     else 1 + (Halve (pred (pred X)))
```

:::solution
```display +centered
Halve =
    fix
      (λF:Nat→Nat.
         λX:Nat.
            if X=0 then 0
            else if (pred X)=0 then 0
            else 1 + (F (pred (pred X))))
```
:::
::::

::::exercise (rating := 1) (name := "fact_steps") (optional := true)
Write down the sequence of steps that the term `Fact 1` goes
through to reduce to a normal form (assuming the usual reduction
rules for arithmetic operations).

:::solution
```display +centered
    Fact 1
  = fix (λF:Nat→Nat. λX:Nat. if X=0 then 1 else X * (F (pred X))) 1
⟶ (λX: Nat. if X = 0 then 1 else X * (Fact (pred X))) 1
⟶ if 1 = 0 then 1 else 1 * (Fact (pred 1))
⟶ 1 * (Fact (pred 1))
⟶ 1 * ((λX:Nat. if X=0 then 1 else X * (Fact (pred X))) (pred 1))
⟶ 1 * ((λX:Nat. if X=0 then 1 else X * (Fact (pred X))) 0)
⟶ 1 * (if 0=0 then 1 else 0 * (Fact (pred 0)))
⟶ 1 * 1
⟶ 1
```
Also see the solution to exercise `fact_example` below.
:::
::::

The ability to form the fixed point of a function of type `τ→τ`
for any `τ` has some surprising consequences.  In particular, it
implies that _every_ type is inhabited by some term.  To see this,
observe that, for every type `τ`, we can define the term:

```display +centered
fix (λx:τ. x)
```

By `fix` and `abs`, this term has type `τ`.  By `fixAbs`
it reduces to itself, over and over again.  Thus it is a
_diverging element_ of `τ`.

More usefully, here's an example using `fix` to define a
two-argument recursive function:
```display +centered
Equal =
  fix
    (λEq:Nat→Nat→Bool.
       λM:Nat. λN:Nat.
         if M=0 then iszero N
         else if N=0 then false
         else Eq (pred M) (pred N))
```

And finally, here is an example where `fix` is used to define a
_pair_ of recursive functions (illustrating the fact that the type
`τ₁` in the rule `fix` need not be a function type):

```display +centered
let EvenOdd =
     fix
       (λEo: ((Nat → Nat) × (Nat → Nat)).
          (λN:Nat. if0 N then 1 else (snd Eo (pred N)),
           λN:Nat. if0 N then 0 else (fst Eo (pred N)))) in
let Even = fst EvenOdd in
let Odd  = snd EvenOdd in
(Even 3, Even 4)
```

:::::

# Records

:::dev PotentialImprovement
Needs a bit more text too.  And tersification.
:::

::::full
As a final example of a basic extension of the STLC, let's look
briefly at how to define _records_ and their types.  Intuitively,
records can be obtained from pairs by two straightforward
generalizations: they are n-ary (rather than just binary) and
their fields are accessed by _label_ (rather than position).
::::

::::terse
As a final example, records can be presented as a
generalization of pairs:

- they are n-ary (rather than binary);
- they are accessed by _label_ (rather than position).
::::
:::dev PotentialImprovement
Too terse?
:::

Syntax:

```bnf
t ::= "..."
    | "{" i "=" t "," "..." "," i "=" t "}"  ("record")
    | t "." i                               ("projection") ;

v ::= "..."
    | "{" i "=" v "," "..." "," i "=" v "}"  ("record value") ;

τ ::= "..."
    | "{" i ":" τ "," "..." "," i ":" τ "}"  ("record type") ;
```

::::full
The generalization from products should be pretty obvious.  But
it's worth noticing the ways in which what we've actually written is
even _more_ informal than the informal syntax we've used in previous
sections and chapters: we've used "`...`" in several places to mean "any number of these,"
and we've omitted explicit mention of the usual
side condition that the labels of a record should not contain any repetitions.
::::

::::terse
Note that this is a quite informal definition compared to
previous ones:

- it uses "`...`" in the syntax for records
- it omits a usual side condition that the labels of a record should
  not contain repetitions.
::::

Reduction:

```display +centered
            ti ⟶ ti'
---------------------------------  (rcd)
{i₁=v₁, ..., im=vm, in=ti, ...} ⟶
{i₁=v₁, ..., im=vm, in=ti', ...}

             t ⟶ t'
           ----------              (proj₁)
           t.i ⟶ t'.i

     -----------------------       (projRcd)
     {..., i=vi, ...}.i ⟶ vi
```

::::full
Again, these rules are a bit informal.  For example, the first rule
is intended to be read "if `ti` is the leftmost field that is not a
value and if `ti` steps to `ti'`, then the whole record steps..."
In the last rule, the intention is that there should be only one
field called `i`, and that all the other fields must contain values.
::::

::::terse
- In the first rule, `ti` must be the leftmost field that is not a value;
- In the last rule, there should be only one field called `i`,
  and all the other fields must contain values.
::::

The typing rules are also simple:

```display +centered
     Γ ⊢ t₁ ⦂ τ₁     ...     Γ ⊢ tₙ ⦂ τₙ
---------------------------------------------  (rcd)
Γ ⊢ {i₁=t₁, ..., iₙ=tₙ} ⦂ {i₁:τ₁, ..., iₙ:τₙ}

          Γ ⊢ t ⦂ {..., i:τᵢ, ...}
          ------------------------             (proj)
                Γ ⊢ t.i ⦂ τᵢ
```

::::full
There are several ways to approach formalizing the above definitions.

- We can directly formalize the syntactic forms and inference
  rules, staying as close as possible to the form we've given
  them above.  This is conceptually straightforward, and it's
  probably what we'd want to do if we were building a real
  compiler (in particular, it will allow us to print error
  messages in the form that programmers will find easy to
  understand).  But the formal versions of the rules will not be
  very pretty or easy to work with, because all the `...`s above
  will have to be replaced with explicit quantifications or
  comprehensions.  For this reason, records are not included in
  the extended exercise at the end of this chapter.  (It is
  still useful to discuss them informally here because they will
  help motivate the addition of subtyping to the type system
  when we get to the Sub chapter.)

- Alternatively, we could look for a smoother way of presenting
  records — for example, a binary presentation with one
  constructor for the empty record and another constructor for
  adding a single field to an existing record, instead of a
  single monolithic constructor that builds a whole record at
  once.  This is the right way to go if we are primarily
  interested in studying the metatheory of the calculi with
  records, since it leads to clean and elegant definitions and
  proofs.

- Finally, if we like, we can avoid formalizing records
  altogether, by stipulating that record notations are just
  informal shorthands for more complex expressions involving
  pairs and product types.  We sketch this approach in the next
  section.
::::

::::terse
Formalizing all this would take some work.
::::

::::dev "Daniel Sainati (@dsainati1)" PotentialImprovement
If we make a Records chapter, come back here and add foreward links
::::

::::full
Let's see how records can be encoded using just pairs and
`unit`.  (This clever encoding, as well as the observation that it
also extends to systems with subtyping, is due to Luca Cardelli.)

First, observe that we can encode arbitrary-size _tuples_ using
nested pairs and the `unit` value.  To avoid overloading the pair
notation `(t₁,t₂)`, we'll use curly braces without labels to write
down tuples, so `{}` is the empty tuple, `{5}` is a singleton
tuple, `{5,6}` is a 2-tuple (morally the same as a pair),
`{5,6,7}` is a triple, etc.

```display +centered
{}                 ⟶  unit
{t₁, t₂, ..., tn}  ⟶  (t₁, trest)
                          where {t₂, ..., tn} ⟶ trest
```

Similarly, we can encode tuple types using nested product types:

```display +centered
{}                 ⟶  Unit
{τ₁, τ₂, ..., τₙ}  ⟶  τ₁ × τrest
                          where {τ₂, ..., τₙ} ⟶ τrest
```
The operation of projecting a field from a tuple can be encoded
using a sequence of second projections followed by a first
projection:

```display +centered
t.0        ⟶  fst t
t.(n+1)    ⟶  (snd t).n
```

Next, suppose that there is some total ordering on record labels,
so that we can associate each label with a unique natural number.
This number is called the _position_ of the label.  For example,
we might assign positions like this:

```display +centered
LABEL   POSITION
a       0
b       1
c       2
...     ...
bar     1395
...     ...
foo     4460
...     ...
```

We use these positions to encode record values as tuples (i.e., as
nested pairs) by sorting the fields according to their positions.
For example:

```display +centered
{a=5,b=6}       ⟶   {5,6}
{a=5,c=7}       ⟶   {5,unit,7}
{c=7,a=5}       ⟶   {5,unit,7}
{c=5,b=3}       ⟶   {unit,3,5}
{f=8,c=5,a=7}   ⟶   {7,unit,5,unit,unit,8}
{f=8,c=5}       ⟶   {unit,unit,5,unit,unit,8}
```

Note that each field appears in the position associated with its
label, that the size of the tuple is determined by the label with
the highest position, and that we fill in unused positions with
`unit`.

We do exactly the same thing with record types:

```display +centered
{a:Nat,b:Nat}       ⟶   {Nat,Nat}
{c:Nat,a:Nat}       ⟶   {Nat,Unit,Nat}
{f:Nat,c:Nat}       ⟶   {Unit,Unit,Nat,Unit,Unit,Nat}
```

Finally, record projection is encoded as a tuple projection from
the appropriate position:

```display +centered
t.l ⟶ t.(position of l)
```

It is not hard to check that all the typing rules for the original
"direct" presentation of records are validated by this
encoding.  (The reduction rules are "almost validated" — not
quite, because the encoding reorders fields.)

:::dev PotentialImprovement
This translation is not quite faithful in a certain sense,
because a projection of a nonexistent field will be well typed (at
type Unit), while it would be ill-typed in the language with real
records.  Should this be mentioned?
:::

Of course, this encoding will not be very efficient if we
happen to use a record with label `foo`!  But things are not
actually as bad as they might seem: for example, if we assume that
our compiler can see the whole program at the same time, we can
_choose_ the numbering of labels so that we assign small positions
to the most frequently used labels.  Indeed, there are industrial
compilers that essentially do this!
::::

::::full
Just as products can be generalized to records, sums can be
generalized to n-ary labeled types called _variants_.  Instead of
`τ₁+τ₂`, we can write something like `<l₁:τ₁,l₂:τ₂,...lₙ:τₙ>`
where `l₁`,`l₂`,... are field labels which are used both to build
instances and as case arm labels.

These n-ary variants give us almost enough mechanism to build
arbitrary inductive data types like lists and trees from
scratch — the only thing missing is a way to allow _recursion_ in
type definitions.  We won't cover this here, but detailed
treatments can be found in many textbooks — e.g., Types and
Programming Languages {citep Bib.pierce2002}[].
::::

## Exercise: Formalizing the Extensions

::::full
In this series of exercises, you will formalize some of the
extensions described in this chapter.  We've provided the
necessary additions to the syntax of terms and types, and we've
included a few examples that you can test your definitions with to
make sure they are working as expected.  You'll fill in the rest
of the definitions and extend all the proofs accordingly.

To get you started, we've provided implementations for:
  - numbers
  - sums
  - lists
  - unit

You need to complete the implementations for:
  - pairs
  - let (which involves binding)
  - fix

A good strategy is to work on the extensions one at a time (first
pairs, then let, then fix), in separate passes, rather than trying
to do all three at once in a single pass.  For each definition or
proof, begin by reading carefully through the parts that are
provided for you, referring to the text in the {ref "Stlc"}[Stlc] chapter
for high-level intuitions and the embedded comments for detailed
mechanics.
::::

Syntax:

```lean
namespace StlcExtended

open scoped MyGetElem

inductive Ty : Type where
  | arrow : Ty → Ty → Ty
  | nat  : Ty
  | sum  : Ty → Ty → Ty
  | list : Ty → Ty
  | unit : Ty
  | prod : Ty → Ty → Ty

inductive Tm : Type where
  -- pure STLC
  | var : String → Tm
  | app : Tm → Tm → Tm
  | abs : String → Ty → Tm → Tm
  -- numbers
  | const: Nat → Tm
  | succ : Tm → Tm
  | pred : Tm → Tm
  | mult : Tm → Tm → Tm
  | ite0  : Tm → Tm → Tm → Tm
  -- sums
  | sumInl : Ty → Tm → Tm
  | sumInr : Ty → Tm → Tm
  | sumCase : Tm → String → Tm → String → Tm → Tm
          -- i.e., `case t of inl x₁ => t₁ | inr x₂ => t₂`
  -- lists
  | listNil : Ty → Tm
  | listCons : Tm → Tm → Tm
  | listCase : Tm → Tm → String → String → Tm → Tm
          -- i.e., [case t₁ of | nil => t₂ | x::y => t₃]
  -- unit
  | unit : Tm

  -- You are going to be working on the following extensions:

  -- pairs
  | pair : Tm → Tm → Tm
  | fst : Tm → Tm
  | snd : Tm → Tm
  -- let
  | letIn : String → Tm → Tm → Tm
         -- i.e., [let x = t₁ in t₂]
  -- fix
  | fix  : Tm → Tm
```

Note that, for brevity, we've omitted booleans and instead
provided a single `if0` form combining a zero test and a
conditional.  That is, instead of writing

```display +centered
if x = 0 then ... else ...
```

we'll write this:

```display +centered
if0 x then ... else ...
```

As in {ref "Stlc"}[Stlc], terms, types, contexts, and typing judgments use
`<{ … }>` brackets. Capital Latin identifiers are object-language names;
lowercase and Greek identifiers refer directly to in-scope Lean variables;
arbitrary Lean expressions require `~` antiquotation.

::::details "Notation"
```lean
scoped syntax:50 stlcTy:51 " × " stlcTy:50 : stlcTy
scoped syntax:50 stlcTy:51 " + " stlcTy:50 : stlcTy
scoped syntax:51 " [ " stlcTy:50  " ] " : stlcTy

scoped syntax:max num : stlcTm
scoped syntax:60 stlcTm:60 " * " stlcTm:61 : stlcTm
scoped syntax:50 "if0 " stlcTm:51 " then " stlcTm:50
  " else " stlcTm:50 : stlcTm

scoped syntax:60 " inr " stlcTy:60 ppSpace stlcTm:60 : stlcTm
scoped syntax:60 " inl " stlcTy:60 ppSpace stlcTm:60 : stlcTm
scoped syntax:50 "case " stlcTm:50 " of " "inl" stlcVar
  " => " stlcTm:50 " | " "inr" stlcVar " => " stlcTm:50 : stlcTm

scoped syntax:60 " nil " stlcTy:60 : stlcTm
scoped syntax:60 stlcTm:61 " :: " stlcTm:60 : stlcTm
scoped syntax:50 "case " stlcTm:50 " of " "nil" " => " stlcTm:50 " | "
  stlcVar " :: " stlcVar " => " stlcTm:50 : stlcTm

scoped syntax:max " ( " stlcTm:60 " , " stlcTm:60 " ) " : stlcTm

scoped syntax:50 "let " stlcVar " = " stlcTm:50
  " in " stlcTm:50 : stlcTm

namespace Elab

open StlcCommon
open Lean Meta Elab Term

def language : Language where
  tyType := ``Ty
  tmType := ``Tm
  arrowCtor := ``Ty.arrow
  varCtor := ``Tm.var
  appCtor := ``Tm.app
  absCtor := ``Tm.abs
  -- defined later
  subst := `StlcExtended.subst
  hasType := `StlcExtended.HasType

def extendedTyHandler : TyElabHandler :=
  fun recur k T => do
    match T with
    | `(stlcTy| Nat) =>
        return mkConst ``Ty.nat
    | `(stlcTy| Unit) =>
        return mkConst ``Ty.unit
    | `(stlcTy| $T₁:stlcTy + $T₂:stlcTy) => do
        let T₁ ← recur T₁
        let T₂ ← recur T₂
        return mkApp2 (mkConst ``Ty.sum) T₁ T₂
    | `(stlcTy| [$T:stlcTy]) => do
        let T ← recur T
        return mkApp (mkConst ``Ty.list) T
    | `(stlcTy| $T₁:stlcTy × $T₂:stlcTy) => do
        let T₁ ← recur T₁
        let T₂ ← recur T₂
        return mkApp2 (mkConst ``Ty.prod) T₁ T₂
    | _ => k T

def tyHandlers : TyElabHandler :=
  extendedTyHandler.orElse (commonTyHandler language)

partial def elabTy : TyElab :=
  tyHandlers elabTy <| unsupportedTy language

def extendedTmHandler : TmElabHandler :=
  fun recur k Γ free t => do
    match t with
    | `(stlcTm| $n:num) => do
        return (mkApp (mkConst ``Tm.const) (mkNatLit n.getNat), free )

    | `(stlcTm| Nat) => do
        throwError "`Nat` is not a valid term."

    | `(stlcTm| succ $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.succ) t, free)

    | `(stlcTm| pred $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.pred) t, free)

    | `(stlcTm| $t₁:stlcTm * $t₂:stlcTm) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.mult) t₁ t₂, free)

    | `(stlcTm| if0 $c:stlcTm then $t:stlcTm else $e:stlcTm) => do
        let (c, free) ← recur Γ free c
        let (t, free) ← recur Γ free t
        let (e, free) ← recur Γ free e
        return (mkApp3 (mkConst ``Tm.ite0) c t e, free)

    | `(stlcTm| inl $T:stlcTy $t:stlcTm) => do
        let T ← elabTy T
        let (t, free) ← recur Γ free t
        return (mkApp2 (mkConst ``Tm.sumInl) T t, free)

    | `(stlcTm| inr $T:stlcTy $t:stlcTm) => do
        let T ← elabTy T
        let (t, free) ← recur Γ free t
        return (mkApp2 (mkConst ``Tm.sumInr) T t, free)

    | `(stlcTm|
        case $t:stlcTm of
          inl $x₁:stlcVar => $t₁:stlcTm |
          inr $x₂:stlcVar => $t₂:stlcTm) => do

        let (t, free) ← recur Γ free t

        -- The branches start from the same lexical Γ
        -- Only `free` is threaded from branch 1 into branch 2
        let (x₁, Γ₁) ← elabStlcBinder language Γ x₁
        let (t₁, free) ← recur Γ₁ free t₁

        let (x₂, Γ₂) ← elabStlcBinder language Γ x₂
        let (t₂, free) ← recur Γ₂ free t₂

        return (mkAppN (mkConst ``Tm.sumCase)
          #[t, x₁, t₁, x₂, t₂], free)

    | `(stlcTm| nil $T:stlcTy) => do
        let T ← elabTy T
        return (mkApp (mkConst ``Tm.listNil) T, free)

    | `(stlcTm| $t₁:stlcTm :: $t₂:stlcTm) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.listCons) t₁ t₂,  free)

    | `(stlcTm|
        case $t₁:stlcTm of
          nil => $t₂:stlcTm |
          $x:stlcVar :: $xs:stlcVar => $t₃:stlcTm) => do

        let (t₁, free) ← recur Γ free t₁

        -- nil branch has no binders
        let (t₂, free) ← recur Γ free t₂

        -- cons branch has two binders
        let (x, Γ) ← elabStlcBinder language Γ x
        let (xs, Γ) ← elabStlcBinder language Γ xs

        let (t₃, free) ← recur Γ free t₃

        return (mkAppN (mkConst ``Tm.listCase)
          #[t₁, t₂, x, xs, t₃], free)

    | `(stlcTm| Unit) => do
        throwError "`Unit` is not a valid term."

    | `(stlcTm| unit) => do
        return (mkConst ``Tm.unit, free)

    | `(stlcTm| ($t₁:stlcTm, $t₂:stlcTm)) => do
        let (t₁, free) ← recur Γ free t₁
        let (t₂, free) ← recur Γ free t₂
        return (mkApp2 (mkConst ``Tm.pair) t₁ t₂, free)

    | `(stlcTm| fst $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.fst) t, free)

    | `(stlcTm| snd $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.snd) t, free)

    | `(stlcTm|
        let $x:stlcVar = $t₁:stlcTm
        in $t₂:stlcTm) => do

        -- x is NOT in scope in t₁
        let (t₁, free) ← recur Γ free t₁

        -- but in scope in t₂
        let (x, Γ₂) ← elabStlcBinder language Γ x

        let (t₂, free) ← recur Γ₂ free t₂

        return (mkApp3 (mkConst ``Tm.letIn) x t₁ t₂, free)

    | `(stlcTm| fix $t:stlcTm) => do
        let (t, free) ← recur Γ free t
        return (mkApp (mkConst ``Tm.fix) t, free)

    | _ => k Γ free t

def tmHandlers : TmElabHandler :=
  extendedTmHandler.orElse (commonTmHandler language elabTy)

partial def elabTm : TmElab :=
  tmHandlers elabTm unsupportedTm

def elabCtx : CtxElab := elabCtxCommon language elabTy

@[scoped term_elab StlcCommon.bracket]
def elabBracket : TermElab :=
  fun stx expectedType? => do
    let `(<{ $q:stlcQuoted }>) := stx
      | throwUnsupportedSyntax
    elabQuoted language elabTy elabTm elabCtx q expectedType?

end Elab

open scoped Elab

namespace Delab

open StlcCommon Elab Delab
open Lean PrettyPrinter Delaborator

@[app_unexpander Ty.nat]
private def Ty.unexpandNat : Unexpander
  | stx => do
    let Nat := mkObjectIdentFrom stx "Nat"
    let T ← `(stlcTy| $Nat:ident)
    `(<{ $T:stlcTy }>)

@[app_unexpander Ty.unit]
private def Ty.unexpandUnit : Unexpander
  | stx => do
    let Unit := mkObjectIdentFrom stx "Unit"
    let T ← `(stlcTy| $Unit:ident)
    `(<{ $T:stlcTy }>)

@[app_unexpander Ty.arrow]
private def Ty.unexpandArrow : Unexpander := Delab.unexpandArrow

@[app_unexpander Ty.sum]
private def Ty.unexpandSum : Unexpander
  | `($_ $T₁ $T₂) => do
      let T₁' := getTy T₁
      let T₂' := getTy T₂
      `(<{ $T₁':stlcTy + $T₂':stlcTy }>)
  | _ => throw ()

@[app_unexpander Ty.list]
private def Ty.unexpandList : Unexpander
  | `($_ $T) => do
      let T' := getTy T
      `(<{ [$T':stlcTy] }>)
  | _ => throw ()

@[app_unexpander Ty.prod]
private def Ty.unexpandProd : Unexpander
  | `($_ $T₁ $T₂) => do
      let T₁' := getTy T₁
      let T₂' := getTy T₂
      `(<{ $T₁':stlcTy × $T₂':stlcTy }>)
  | _ => throw ()

private def reservedNames : String → Bool
  | "Nat" | "Unit" | "succ" | "pred"
  | "if0" | "inl" | "inr" | "nil"
  | "unit" | "fst" | "snd" | "let"
  | "fix" | "case" => true
  | _ => false

@[app_unexpander Tm.var]
private def Tm.unexpandVar : Unexpander :=
  Delab.unexpandVar reservedNames ``Tm.var

@[app_delab Tm.var]
private def Tm.delabVar : Delab := Delab.delabVar ``Tm.var

@[app_unexpander Tm.app]
private def Tm.unexpandApp : Unexpander := Delab.unexpandApp

@[app_unexpander Tm.abs]
private def Tm.unexpandAbs : Unexpander := Delab.unexpandAbs

@[app_unexpander Tm.const]
private def Tm.unexpandConst : Unexpander
  | `($_ $n:num) => `(<{ $n:num }>)
  | _ => throw ()

@[app_unexpander Tm.succ]
private def Tm.unexpandSucc : Unexpander
  | stx@`($_ $t) => do
      let succ := mkObjectIdentFrom stx "succ"
      let t' := getTm t
      `(<{ $succ:ident $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.pred]
private def Tm.unexpandPred : Unexpander
  | stx@`($_ $t) => do
      let pred := mkObjectIdentFrom stx "pred"
      let t' := getTm t
      `(<{ $pred:ident $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.mult]
private def Tm.unexpandMult : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ $t₁':stlcTm * $t₂':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.ite0]
private def Tm.unexpandIte0 : Unexpander
  | `($_ $c $t $e) => do
      let c' := getTm c
      let t' := getTm t
      let e' := getTm e
      `(<{ if0 $c':stlcTm then $t':stlcTm else $e':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.sumInl]
private def Tm.unexpandSumInl : Unexpander
  | `($_ $T $t) => do
      let T' := getTy T
      let t' := getTm t
      `(<{ inl $T':stlcTy $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.sumInr]
private def Tm.unexpandSumInr : Unexpander
  | `($_ $T $t) => do
      let T' := getTy T
      let t' := getTm t
      `(<{ inr $T':stlcTy $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.sumCase]
private def Tm.unexpandSumCase : Unexpander
  | `($_ $t $x₁ $t₁ $x₂ $t₂) => do
      let t' := getTm t
      let x₁' := getVar x₁
      let t₁' := getTm t₁
      let x₂' := getVar x₂
      let t₂' := getTm t₂

      `(<{
        case $t':stlcTm of
          inl $x₁':stlcVar => $t₁':stlcTm |
          inr $x₂':stlcVar => $t₂':stlcTm
      }>)
  | _ => throw ()

@[app_unexpander Tm.listNil]
private def Tm.unexpandListNil : Unexpander
  | `($_ $T) => do
      let T' := getTy T
      `(<{ nil $T':stlcTy }>)
  | _ => throw ()

@[app_unexpander Tm.listCons]
private def Tm.unexpandListCons : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ $t₁':stlcTm :: $t₂':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.listCase]
private def Tm.unexpandListCase : Unexpander
  | `($_ $t₁ $t₂ $x $xs $t₃) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      let x' := getVar x
      let xs' := getVar xs
      let t₃' := getTm t₃
      `(<{
        case $t₁':stlcTm of
          nil => $t₂':stlcTm |
          $x':stlcVar :: $xs':stlcVar => $t₃':stlcTm
      }>)
  | _ => throw ()

@[app_unexpander Tm.unit]
private def Tm.unexpandUnit : Unexpander
  | stx => do
      let unit := mkObjectIdentFrom stx "unit"
      let t ← `(stlcTm| $unit:ident)
      `(<{ $t:stlcTm }>)

@[app_unexpander Tm.pair]
private def Tm.unexpandPair : Unexpander
  | `($_ $t₁ $t₂) => do
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{ ($t₁':stlcTm, $t₂':stlcTm) }>)
  | _ => throw ()

@[app_unexpander Tm.fst]
private def Tm.unexpandFst : Unexpander
  | stx@`($_ $t) => do
      let fst := mkObjectIdentFrom stx "fst"
      let t' := getTm t
      `(<{ $fst:ident $t':stlcTm }>)
  | _ => throw ()

@[app_unexpander Tm.snd]
private def Tm.unexpandSnd : Unexpander
  | stx@`($_ $t) => do
      let snd := mkObjectIdentFrom stx "snd"
      let t' := getTm t
      `(<{ $snd:ident $t':stlcTm }>)
  | _ =>
      throw ()

@[app_unexpander Tm.letIn]
private def Tm.unexpandLetIn : Unexpander
  | `($_ $x $t₁ $t₂) => do
      let x' := getVar x
      let t₁' := getTm t₁
      let t₂' := getTm t₂
      `(<{
        let $x':stlcVar =
          $t₁':stlcTm
        in
          $t₂':stlcTm
      }>)
  | _ => throw ()

@[app_unexpander Tm.fix]
private def Tm.unexpandFix : Unexpander
  | stx@`($_ $t) => do
      let fix := mkObjectIdentFrom stx "fix"
      let t' := getTm t
      `(<{ $fix:ident $t':stlcTm }>)
  | _ => throw ()

end Delab
```
::::

Here are a few example terms and types written in this notation:

```lean
/-- info: <{ unit }> : Tm -/
#guard_msgs in
#check <{ unit }>

/-- info: <{ λ X : Nat . X }> : Tm -/
#guard_msgs in
#check <{ λ X : Nat . X }>

/-- info: <{ fix (λ X : Nat → Nat . X) }> : Tm -/
#guard_msgs in
#check <{ fix (λ X : Nat → Nat . X) }>

/-- info: <{ let X = 1 in ( X , unit ) }> : Tm -/
#guard_msgs in
#check <{ let X = 1 in (X, unit) }>

/-- info: <{ ( X , Y ) }> : Tm -/
#guard_msgs in
#check <{ (X , Y) }>

/-- info: <{ fst  ( X , Y ) }> : Tm -/
#guard_msgs in
#check <{ fst (X , Y) }>

/-- info: <{ inr Nat (λ X : Unit . X) }> : Tm -/
#guard_msgs in
#check <{ inr Nat (λ X : Unit . X) }>

/-- info: <{ nil Nat }> : Tm -/
#guard_msgs in
#check <{ nil Nat }>

/-- info: <{ 3 :: nil Nat }> : Tm -/
#guard_msgs in
#check <{ 3 :: nil Nat }>

/-- info: <{ ( [ Nat ] → Nat × Unit) → Nat + Unit }> : Ty -/
#guard_msgs in
#check <{ ([Nat] -> Nat × Unit) -> Nat + Unit }>
```

:::ignore
```lean -show
/-- info: <{ unit }> : Tm -/
#guard_msgs in
#check <{ unit }>

/-- info: <{ Nat }> : Ty -/
#guard_msgs in
#check (Ty.nat : Ty)

/-- info: <{ Unit }> : Ty -/
#guard_msgs in
#check (Ty.unit : Ty)

/-- info: <{ unit }> : Tm -/
#guard_msgs in
#check (Tm.unit : Tm)

/-- info: <{ 0 }> : Tm -/
#guard_msgs in
#check (Tm.const 0 : Tm)

example (x : Tm) : (<{ x }> : Tm) = x := by rfl

/-- info: <{ λ X : Nat . X }> : Tm -/
#guard_msgs in
#check <{ λ X : Nat. X }>

/-- info: <{ if0 X then X else X }> : Tm -/
#guard_msgs in
#check <{ if0 X then X else X }>

/-- info: <{ if0 Y X then X else X }> : Tm -/
#guard_msgs in
#check <{ if0 Y X then X else X }>

/-- info: <{ if0 Y X then X else X }> : Tm -/
#guard_msgs in
#check <{ if0 (Y X) then X else X }>

/-- info: <{ X * Y * Z }> : Tm -/
#guard_msgs in
#check <{ X * Y * Z }>

/-- info: <{ succ (pred X) }> : Tm -/
#guard_msgs in
#check <{ succ (pred X) }>

/-- info: <{ succ X Y }> : Tm -/
#guard_msgs in
#check <{ succ X Y }>

/-- info: <{ inr Nat (λ X : Unit . X) }> : Tm -/
#guard_msgs in
#check <{ inr Nat (λ X : Unit . X) }>

/-- info: <{ nil Nat }> : Tm -/
#guard_msgs in
#check <{ nil Nat }>

/-- info: <{ 3 :: nil Nat }> : Tm -/
#guard_msgs in
#check <{ 3 :: nil Nat }>

/-- info: <{ ( X , Y ) }> : Tm -/
#guard_msgs in
#check <{ (X , Y) }>

/-- info: <{ fst X }> : Tm -/
#guard_msgs in
#check <{ fst X }>

/-- info: <{ fst  ( X , Y ) }> : Tm -/
#guard_msgs in
#check <{ fst (X , Y) }>

/-- info: <{ inl Nat 3 }> : Tm -/
#guard_msgs in
#check <{ inl Nat 3 }>

/-- info: <{ X (succ Y) }> : Tm -/
#guard_msgs in
#check <{ X (succ Y) }>

/-- info: <{ X * Y Z }> : Tm -/
#guard_msgs in
#check <{ X * Y Z }>

/-- info: <{ X * Y (succ Z) }> : Tm -/
#guard_msgs in
#check <{ X * Y (succ Z) }>

/-- info: <{ Z X Y }> : Tm -/
#guard_msgs in
#check <{ Z X Y }>

/-- info: <{ Z X * Y }> : Tm -/
#guard_msgs in
#check <{ Z X * Y }>

/-- info: <{ λ X : Nat . λ Y : Nat . if0 X then 0 else pred (X * Y) }> : Tm -/
#guard_msgs in
#check <{ λ X : Nat . λ Y : Nat . if0 X then 0 else pred (X * Y) }>

/-- info: <{ ( [ Nat ] → Nat × Unit) → Nat + Unit }> : Ty -/
#guard_msgs in
#check <{ ([Nat] -> Nat × Unit) -> Nat + Unit }>

/-- info: <{ let X = 1 in ( X , unit ) }> : Tm -/
#guard_msgs in
#check <{ let X = 1 in (X, unit) }>

/-- info: (Ty.nat.list.arrow (Ty.nat.prod Ty.unit)).arrow (Ty.nat.sum Ty.unit) : Ty -/
#guard_msgs in
set_option pp.notation false in
#check <{ ([Nat] -> Nat × Unit) -> Nat + Unit }>

example :
    (<{ case S of inl X => X | inr Y => Y }> : Tm) =
      Tm.sumCase
        (Tm.var "S")
        "X" (Tm.var "X")
        "Y" (Tm.var "Y") := by rfl

#guard_msgs in
example :
    (<{
      case XS of
        nil => Z |
        X :: XS => X
    }> : Tm) =
      Tm.listCase
        (Tm.var "XS")
        (Tm.var "Z")
        "X"
        "XS"
        (Tm.var "X") := by rfl

example :
    (<{ let X = Y in X }> : Tm) =
      Tm.letIn
        "X"
        (Tm.var "Y")
        (Tm.var "X") := by rfl

```
:::

:::::full
::::exercise (rating := 3) (name := "STLCExtended.subst") (manual := true)

```lean
def subst (x : String) (s : Tm) (t : Tm) : Tm :=
  match t with
  -- pure STLC
  | .var y =>
      if x = y then s else t
  | .abs y τ t₁ =>
      if x = y then t else <{ λ y : τ . [x := s] t₁ }>
  | .app t₁ t₂ =>
      <{ ([x := s] t₁) ([x := s] t₂) }>
  -- numbers
  | .const _ =>
      t
  | .succ t₁ =>
      <{ succ ([x := s] t₁) }>
  | .pred t₁ =>
      <{ pred ([x := s] t₁) }>
  | .mult t₁ t₂ =>
      <{ ([x := s] t₁) * ([x := s] t₂) }>
  | .ite0 t₁ t₂ t₃ =>
      <{
        if0 [x := s] t₁
        then [x := s] t₂
        else [x := s] t₃
      }>
  -- sums
  | .sumInl τ₂ t₁ =>
      <{ inl τ₂ ([x := s] t₁) }>
  | .sumInr τ₂ t₁ =>
      <{ inr τ₂ ([x := s] t₁) }>
  | .sumCase t x₁ t₁ x₂ t₂ =>
      let t₁ := if x = x₁ then t₁ else <{ [x := s] t₁ }>
      let t₂ := if x = x₂ then t₂ else <{ [x := s] t₂ }>
      <{
        case ([x := s] t) of
          inl x₁ => t₁ |
          inr x₂ => t₂
      }>
  -- lists
  | .listNil _ => t
  | .listCons t₁ t₂ => <{ ([x := s] t₁) :: ([x := s] t₂) }>
  | .listCase t₁ t₂ x₁ x₂ t₃ =>
      let t₃ := if x = x₁ || x = x₂ then t₃ else <{ [x := s] t₃ }>
      <{
        case ([x := s] t₁) of
          nil => [x := s] t₂ |
          x₁ :: x₂ => t₃
      }>
  -- unit
  | .unit => <{ unit }>

  -- Complete the following cases.

  -- pairs
  | .pair t₁ t₂ =>
      solution!(<{ (([x := s] t₁), ([x := s] t₂)) }>)
  | .fst t₁ =>
      solution!(<{ fst ([x := s] t₁) }>)
  | .snd t₁ =>
      solution!(<{ snd ([x := s] t₁) }>)
  -- let
  | .letIn y t₁ t₂ => solution!(
      let t₂ := if x = y then t₂ else <{ [x := s] t₂ }>
      <{ let y = [x := s] t₁ in t₂ }>)
  -- fix
  | .fix t₁ => solution!(<{ fix ([x := s] t₁) }>)
```

:::autogradedHole subst
:::

:::details "Notation encoding"
```lean
open Lean PrettyPrinter in
@[app_unexpander subst]
def unexpandSubst : Unexpander := StlcCommon.Delab.unexpandSubst
```
:::

:::dev PotentialImprovement
We need to add a test case somewhere that exercises the
situation `[x:=s] (let x = foo in bar)`

Also, a common failure mode seems to be that the definition
of subst for the let construct used the variable x without binding
it with an universal quantifier. So the let rule was specialized to
the specific variable x rather than quantifying over all
variables. How could we help people avoid this?
:::

:::instructors
BCP23: a common failure mode seems to be that the
definition of subst for the let construct used the variable x without
binding it with an universal quantifier. So the let rule was specialized
to the specific variable x rather than quantifying over all
variables. Hopefully the following unit tests will help!
:::

Make sure the following tests are valid by reflexivity:

```lean
example : <{ [Z := 0] (let W = Z in Z) }> = <{ let W = 0 in 0 }> := by
  solution!
    rfl

example : <{ [Z := 0] (let W = Z in W) }> = <{ let W = 0 in W }> := by
  solution!
    rfl

example : <{ [Z := 0] (let Y = succ 0 in Z) }> =
    <{ let Y = succ 0 in 0 }> := by
  solution!
    rfl
```

:::grade
`GRADE_MANUAL 3: STLCExtended.subst`
:::

::::
:::::

Next we define the values of our language.

```lean
inductive Tm.IsValue : Tm → Prop where
  -- In pure STLC, function abstractions are values:
  | abs (x : String) (τ₂ : Ty) (t₁ : Tm) : IsValue <{λ x : τ₂ . t₁}>
  -- Numbers are values:
  | nat (n : Nat) : IsValue (.const n)
  -- A tagged value is a value:
  | sumInl (v : Tm) (τ₁ : Ty) :
      IsValue v →
      IsValue <{inl τ₁ v}>
  | sumInr  (v : Tm) (τ₁ : Ty) :
      IsValue v →
      IsValue <{inr τ₁ v}>
  -- A list is a value iff its head and tail are values:
  | listNil (τ₁ : Ty) : IsValue <{nil τ₁}>
  | listCons (v₁ v₂ : Tm) :
      IsValue v₁ →
      IsValue v₂ →
      IsValue <{v₁ :: v₂}>
  -- A unit is always a value
  | unit : IsValue <{unit}>
  -- A pair is a value if both components are:
  | pair (v₁ v₂ : Tm) :
      IsValue v₁ →
      IsValue v₂ →
      IsValue <{(v₁, v₂)}>

attribute [ExtStlcEval] Tm.IsValue.abs Tm.IsValue.nat Tm.IsValue.sumInl
    Tm.IsValue.sumInr Tm.IsValue.listNil Tm.IsValue.listCons
    Tm.IsValue.unit Tm.IsValue.pair
```

:::::full
::::exercise (rating := 3) (name := "STLCExtended.step") (manual := true)
```lean
section
set_option hygiene false in
local notation:40 t:41 " ⟶ " t':41 => Step t t'

inductive Step : Tm → Tm → Prop where
  -- pure STLC
  | appAbs (x : String) (τ₂ : Ty) (t₁ v₂ : Tm) :
      v₂.IsValue →
      <{(λ x: τ₂ . t₁) v₂}> ⟶ <{ [x := v₂] t₁ }>
  | app₁ (t₁ t₁' t₂ : Tm) :
      t₁ ⟶ t₁' →
      <{t₁ t₂}> ⟶ <{t₁' t₂}>
  | app₂ (v₁ t₂ t₂' : Tm) :
      v₁.IsValue →
      t₂ ⟶ t₂' →
      <{v₁ t₂}> ⟶ <{v₁  t₂'}>
  -- numbers
  | succ (t₁ t₁' : Tm) :
      t₁ ⟶ t₁' →
      <{succ t₁}> ⟶ <{succ t₁'}>
  | succNat (n : Nat) :
      <{ succ ~(Tm.const n) }> ⟶ Tm.const (n + 1)
  | pred (t₁ t₁' : Tm) (h : t₁ ⟶ t₁') :
      <{ pred t₁ }> ⟶ <{ pred t₁' }>
  | predConst (n : Nat) :
      <{ pred ~(Tm.const n) }> ⟶ Tm.const (n - 1)
  | multConst (n₁ n₂ : Nat) :
      <{ ~(Tm.const n₁) * ~(Tm.const n₂) }> ⟶ Tm.const (n₁ * n₂)
  | mult₁ (t₁ t₁' t₂ : Tm) (h : t₁ ⟶ t₁') :
      <{ t₁ * t₂ }> ⟶ <{ t₁' * t₂ }>
  | mult₂ (v₁ t₂ t₂' : Tm) (hv : v₁.IsValue) (h : t₂ ⟶ t₂') :
      <{ v₁ * t₂ }> ⟶ <{ v₁ * t₂' }>
  | if0Step (t₁ t₁' t₂ t₃ : Tm) (h : t₁ ⟶ t₁') :
      <{ if0 t₁ then t₂ else t₃ }> ⟶ <{ if0 t₁' then t₂ else t₃ }>
  | if0Zero (t₂ t₃ : Tm) :
      <{ if0 0 then t₂ else t₃ }> ⟶ t₂
  | if0Nonzero (n : Nat) (t₂ t₃ : Tm) :
      <{ if0 ~(Tm.const (n + 1)) then t₂ else t₃ }> ⟶ t₃
  -- sums
  | sumInl (t₁ t₁' : Tm) (τ₂ : Ty) :
      t₁ ⟶ t₁' →
      <{inl τ₂ t₁}> ⟶ <{inl τ₂ t₁'}>
  | sumInr (t₂ t₂' : Tm) (τ₁ : Ty) :
      t₂ ⟶ t₂' →
      <{inr τ₁ t₂}> ⟶ <{inr τ₁ t₂'}>
  | sumCase (t t' : Tm) (x₁ : String) (t₁ : Tm) (x₂ : String)
      (t₂ : Tm) :
      t ⟶ t' →
      <{case t of inl x₁ => t₁ | inr x₂ => t₂}> ⟶
      <{case t' of inl x₁ => t₁ | inr x₂ => t₂}>
  | sumCaseInl (v : Tm) (x₁ : String) (t₁ : Tm) (x₂ : String)
      (t₂ : Tm) (τ₂ : Ty) :
      v.IsValue →
      <{case inl τ₂ v of inl x₁ => t₁ | inr x₂ => t₂}> ⟶
      <{ [x₁ := v] t₁ }>
  | sumCaseInr (v : Tm) (x₁ : String) (t₁ : Tm) (x₂ : String)
      (t₂ : Tm) (τ₁ : Ty) :
      v.IsValue →
      <{case inr τ₁ v of inl x₁ => t₁ | inr x₂ => t₂}> ⟶
      <{ [x₂ := v] t₂ }>
  -- lists
  | cons₁ (t₁ t₁' t₂ : Tm) :
      t₁ ⟶ t₁' →
      <{t₁ :: t₂}> ⟶ <{t₁' :: t₂}>
  | cons₂ (v₁ t₂ t₂' : Tm) :
      v₁.IsValue →
      t₂ ⟶ t₂' →
      <{v₁ :: t₂}> ⟶ <{v₁ :: t₂'}>
  | listCase₁ (t₁ t₁' t₂ : Tm) (x₁ x₂ : String) (t₃ : Tm) :
      t₁ ⟶ t₁' →
      <{case t₁ of nil => t₂ | x₁ :: x₂ => t₃}> ⟶
      <{case t₁' of nil => t₂ | x₁ :: x₂ => t₃}>
  | listCaseNil (τ₁ : Ty) (t₂ : Tm) (x₁ x₂ : String) (t₃ : Tm) :
      <{case nil τ₁ of nil => t₂ | x₁ :: x₂ => t₃}> ⟶ t₂
  | listCaseCons (v₁ vl t₂ : Tm) (x₁ x₂ : String) (t₃ : Tm) :
      v₁.IsValue →
      vl.IsValue →
      <{case v₁ :: vl of nil => t₂ | x₁ :: x₂ => t₃}>
         ⟶  <{ [x₂ := vl] ([x₁ := v₁] t₃) }>

  -- Add rules for the following extensions.

  -- pairs
  -- SOLUTION
  | pair₁ (t₁ t₁' t₂ : Tm) :
      t₁ ⟶ t₁' →
      <{ (t₁, t₂) }> ⟶ <{ (t₁' , t₂) }>
  | pair₂ (v₁ t₂ t₂' : Tm) :
      v₁.IsValue →
      t₂ ⟶ t₂' →
      <{ (v₁, t₂) }> ⟶  <{ (v₁, t₂') }>
  | fst₁ (t t' : Tm) :
      t ⟶ t' →
      <{ fst t }> ⟶ <{ fst t' }>
  | fstPair (v₁ v₂ : Tm) :
      v₁.IsValue →
      v₂.IsValue →
      <{ fst (v₁ , v₂) }> ⟶ v₁
  | snd₁ (t t' : Tm) :
      t ⟶ t' →
      <{ snd t }> ⟶ <{ snd t' }>
  | sndPair (v₁ v₂ : Tm) :
      v₁.IsValue →
      v₂.IsValue →
      <{ snd (v₁, v₂) }> ⟶ v₂
  -- END SOLUTION
  -- let
  -- SOLUTION
  | let₁ (x : String) (t₁ t₁' t₂ : Tm) :
      t₁ ⟶ t₁' →
      <{ let x = t₁ in t₂}> ⟶ <{ let x = t₁' in t₂ }>
  | letValue (x : String) (v₁ t₂ : Tm) :
      v₁.IsValue →
      <{ let x = v₁ in t₂ }> ⟶ <{ [x := v₁] t₂ }>
  -- END SOLUTION
  -- fix
  -- SOLUTION
  | fix₁ (t₁ t₁' : Tm) :
      t₁ ⟶ t₁' →
      <{ fix t₁ }> ⟶ <{ fix t₁' }>
  | fixAbs (x : String) (τ₁ : Ty) (t₁ : Tm) :
      <{ fix (λ x : τ₁ . t₁) }> ⟶
      <{ [x := fix (λ x : τ₁ . t₁) ] t₁ }>
  -- END SOLUTION
end

scoped notation:40 t:41 " ⟶ " t':41 => Step t t'
scoped notation:40 t:41 " ⟶* " t':41 => Multi Step t t'

-- Be sure to add your constructors to this list!
attribute [ExtStlcEval] Step.appAbs Step.app₁ Step.app₂
    Step.succ Step.succNat Step.pred Step.predConst
    Step.multConst Step.mult₁ Step.mult₂
    Step.if0Step Step.if0Zero Step.if0Nonzero
    Step.sumInl Step.sumInr Step.sumCase Step.sumCaseInl
    Step.sumCaseInr
    Step.cons₁ Step.cons₂ Step.listCase₁ Step.listCaseNil
    Step.listCaseCons
-- SOLUTION
    Step.pair₁ Step.pair₂ Step.fst₁ Step.fstPair
    Step.snd₁ Step.sndPair Step.let₁ Step.letValue
    Step.fix₁ Step.fixAbs
-- END SOLUTION
```

:::autogradedHole Step
:::

:::grade
`GRADE_MANUAL 3: STLCExtended.step`
:::

::::
:::::

:::::full
::::exercise (rating := 3) (name := "STLCExtended.HasType") (manual := true)

```lean
abbrev Context := PartialMap String Ty
```

```lean
inductive HasType : Context → Tm → Ty → Prop where
  -- pure STLC
  | var (Γ : Context) (x : String) (τ₁ : Ty) (h : Γ[x] = some τ₁) :
      <{ Γ ⊢ ~(Tm.var x) ⦂ τ₁ }>
  | abs (Γ : Context) (x : String) (τ₁ τ₂ : Ty) (t₁ : Tm)
      (h : <{ x ↦ τ₂ ; Γ ⊢ t₁ ⦂ τ₁ }>) :
      <{ Γ ⊢ λ x : τ₂ . t₁ ⦂ τ₂ → τ₁ }>
  | app (Γ : Context) (τ₁ τ₂ : Ty) (t₁ t₂ : Tm)
      (h₁ : <{ Γ ⊢ t₁ ⦂ τ₂ → τ₁ }>) (h₂ : <{ Γ ⊢ t₂ ⦂ τ₂ }>) :
      <{ Γ ⊢ t₁ t₂ ⦂ τ₁ }>
  -- numbers
  | const (Γ : Context) (n : Nat) :
      <{ Γ ⊢ ~(Tm.const n) ⦂ Nat }>
  | succ (Γ : Context) (t₁ : Tm) (h : <{ Γ ⊢ t₁ ⦂ Nat }>) :
      <{ Γ ⊢ succ t₁ ⦂ Nat }>
  | pred (Γ : Context) (t₁ : Tm) (h : <{ Γ ⊢ t₁ ⦂ Nat }>) :
      <{ Γ ⊢ pred t₁ ⦂ Nat }>
  | mult (Γ : Context) (t₁ t₂ : Tm)
      (h₁ : <{ Γ ⊢ t₁ ⦂ Nat }>) (h₂ : <{ Γ ⊢ t₂ ⦂ Nat }>) :
      <{ Γ ⊢ t₁ * t₂ ⦂ Nat }>
  | ite0 (Γ : Context) (t₁ t₂ t₃ : Tm) (τ : Ty)
      (h₁ : <{ Γ ⊢ t₁ ⦂ Nat }>) (h₂ : <{ Γ ⊢ t₂ ⦂ τ }>)
      (h₃ : <{ Γ ⊢ t₃ ⦂ τ }>) :
      <{ Γ ⊢ if0 t₁ then t₂ else t₃ ⦂ τ }>
  -- sums
  | sumInl (Γ : Context) (t₁ : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t₁ ⦂ τ₁ }> →
      <{ Γ ⊢ (inl τ₂ t₁) ⦂ τ₁ + τ₂ }>
  | sumInr (Γ : Context) (t₂ : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t₂ ⦂ τ₂ }> →
      <{ Γ ⊢ (inr τ₁ t₂) ⦂ τ₁ + τ₂ }>
  | sumCase (Γ : Context) (x₁ x₂ : String) (τ₁ τ₂ τ₃ : Ty)
      (t t₁ t₂ : Tm) :
      <{ Γ ⊢ t ⦂ τ₁ + τ₂ }> →
      <{ x₁ ↦ τ₁ ; Γ ⊢ t₁ ⦂ τ₃ }> →
      <{ x₂ ↦ τ₂ ; Γ ⊢ t₂ ⦂ τ₃ }> →
      <{ Γ ⊢ case t of inl x₁ => t₁ | inr x₂ => t₂ ⦂ τ₃ }>
  -- lists
  | listNil (Γ : Context) (τ₁ : Ty) :
      <{ Γ ⊢ nil τ₁ ⦂ [τ₁] }>
  | listCons (Γ : Context) (t₁ t₂ : Tm) (τ₁ : Ty) :
      <{ Γ ⊢ t₁ ⦂ τ₁ }> →
      <{ Γ ⊢ t₂ ⦂ [τ₁] }> →
      <{ Γ ⊢ t₁ :: t₂ ⦂ [τ₁] }>
  | listCase (Γ : Context) (t₁ t₂ t₃ : Tm) (x₁ x₂ : String)
      (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t₁ ⦂ [τ₁] }> →
      <{ Γ ⊢ t₂ ⦂ τ₂ }> →
      <{ x₁ ↦ τ₁ ; x₂ ↦ [τ₁] ; Γ ⊢ t₃ ⦂ τ₂ }> →
      <{ Γ ⊢ case t₁ of nil => t₂ | x₁ :: x₂ => t₃ ⦂ τ₂ }>
  -- unit
  | unit (Γ : Context) :
      <{ Γ ⊢ unit ⦂ Unit }>

  -- Add rules for the following extensions.

  -- pairs
  -- SOLUTION
  | pair (Γ : Context) (t₁ t₂ : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t₁ ⦂ τ₁ }> →
      <{ Γ ⊢ t₂ ⦂ τ₂ }> →
      <{ Γ ⊢ (t₁, t₂) ⦂ τ₁ × τ₂ }>
  | fst (Γ : Context) (t : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t ⦂ τ₁ × τ₂ }> →
      <{ Γ ⊢ fst t ⦂ τ₁ }>
  | snd (Γ : Context) (t : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t ⦂ τ₁ × τ₂ }> →
      <{ Γ ⊢ snd t ⦂ τ₂ }>
  -- END SOLUTION
  -- let
  -- SOLUTION
  | letIn (Γ : Context) (x : String) (t₁ t₂ : Tm) (τ₁ τ₂ : Ty) :
      <{ Γ ⊢ t₁ ⦂ τ₁ }> →
      <{ x ↦ τ₁ ; Γ ⊢ t₂ ⦂ τ₂ }> →
      <{ Γ ⊢ let x = t₁ in t₂ ⦂ τ₂ }>
  -- END SOLUTION
  -- fix
  -- SOLUTION
  | fix (Γ : Context) (t₁ : Tm) (τ₁ : Ty) :
      <{ Γ ⊢ t₁ ⦂ τ₁ → τ₁ }> →
      <{ Γ ⊢ fix t₁ ⦂ τ₁ }>
  -- END SOLUTION

-- Make sure to add your constructors here
attribute [ExtStlcTyping] HasType.var HasType.abs HasType.app
    HasType.const HasType.succ HasType.pred HasType.mult
    HasType.ite0 HasType.sumInl HasType.sumInr HasType.sumCase
    HasType.listNil HasType.listCons HasType.listCase HasType.unit
-- SOLUTION
    HasType.pair HasType.fst HasType.snd HasType.letIn HasType.fix
-- END SOLUTION
```

:::autogradedHole HasType
:::

:::details "Notation encoding"
```lean
open Lean PrettyPrinter in
@[app_unexpander HasType]
def HasType.unexpand : Unexpander := StlcCommon.Delab.unexpandHasType
```
:::

:::grade
`GRADE_MANUAL 3: STLCExtended.HasType`
:::

::::
:::::

:::::full
::::exercise (rating := 5) (name := "STLCExtended.examples") (optional := true)

This section presents formalized versions of the examples from
above (plus several more).

For each example, replace `sorry` once you've implemented enough of
the definitions for the tests to pass. If you've defined
`Step` and `HasType` correctly, these should
all be solvable with `apply_rules using ExtStlcTyping` or
`normalize using ExtStlcEval`. Make sure to give your new
constructors the right attributes so that Lean can find them.
If these don't work, try working the proofs by applying constructors
manually to see where they go wrong.

The examples at the beginning focus on specific features; you can
use these to make sure your definition of a given feature is
reasonable before moving on to extending the proofs later in the
file with the cases relating to this feature.
The later examples require all the features together, so you'll
need to come back to these when you've got all the definitions
filled in.

```lean
namespace Examples
```

```lean
namespace Numbers

def tm_test := <{if0 (pred (succ (pred (2 * 0)))) then 5 else 6}>

theorem typechecks : <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces : tm_test ⟶* (Tm.const 5) := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Numbers
```

```lean
namespace Prod

def tm_test := <{ snd (fst ((5, 6), 7)) }>

theorem typechecks : <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces : tm_test ⟶* Tm.const 6 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Prod
```

```lean
namespace Let

def tm_test := <{ let X = (pred 6) in (succ X) }>

theorem typechecks : <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  tm_test ⟶* Tm.const 6 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Let
```

```lean
namespace Let1

def tm_test :=
  <{ let Z = pred 6 in
     (succ Z) }>

theorem typechecks :
  <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  tm_test ⟶* Tm.const 6 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Let1
```

```lean
namespace Sums1

def tm_test :=
  <{ case (inl Nat 5) of
       inl X => X
     | inr Y => Y }>

theorem typechecks :
  <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  tm_test ⟶* Tm.const 5 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Sums1

namespace Sums2

def tm_test :=
  <{ let ProcessSum =
     (λ X : Nat + Nat .
       case X of
          inl N => N
        | inr N => (if0 N then 1 else 0)) in
     (ProcessSum (inl Nat 5), ProcessSum (inr Nat 5)) }>

theorem typechecks :
  <{ ∅ ⊢ tm_test ⦂ Nat × Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  tm_test ⟶* <{ (5, ~(Tm.const 0)) }> := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Sums2
```

```lean
namespace Lists

def tm_test :=
  <{ let L = (5 :: 6 :: (nil Nat)) in
     case L of
       nil => 0
     | X :: Xs => (X * X) }>

theorem typechecks :
  <{ ∅ ⊢ tm_test ⦂ Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  tm_test ⟶* Tm.const 25 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Lists
```

```lean
namespace Fix1

def fact :=
  <{ fix
      (λ F : Nat → Nat .
        λ A : Nat .
         if0 A then 1 else (A * (F (pred A)))) }>

-- (Warning: you may be able to typecheck `fact` but still have some
-- rules wrong!)

theorem typechecks :
  <{ ∅ ⊢ fact ⦂ Nat → Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  <{ fact 4 }> ⟶* Tm.const 24 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Fix1

namespace Fix2

def map :=
  <{ λ G : Nat → Nat .
       fix
         (λ F : [Nat] → [Nat] .
            λ L : [Nat] .
               case L of
                 nil => nil Nat
               | X :: Xs => ((G X) :: (F Xs))) }>

theorem typechecks :
  <{ ∅ ⊢ map ⦂
     (Nat → Nat) → [Nat] → [Nat] }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  <{ map (λ A : Nat . succ A) (1 :: 2 :: (nil Nat)) }>
  ⟶* <{ 2 :: 3 :: (nil Nat) }> := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Fix2

namespace Fix3

def equal :=
  <{ fix
        (λ Eq : Nat → Nat → Nat .
           λ M : Nat . λ N : Nat .
             if0 M then (if0 N then 1 else 0)
             else (if0 N
                   then 0
                   else (Eq (pred M) (pred N)))) }>

theorem typechecks :
 <{ ∅ ⊢ equal ⦂ Nat → Nat → Nat }> := by
  solution!
    apply_rules using ExtStlcTyping
```

```lean
theorem reduces :
  <{ equal 4 4 }> ⟶* Tm.const 1 := by
  solution!
    normalize using ExtStlcEval
```

```lean
theorem reduces2 :
  <{ equal 4 5 }> ⟶* Tm.const 0 := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Fix3

namespace Fix4

def eotest :=
  <{ let EvenOdd =
           fix
           (λ Eo : (Nat → Nat) × (Nat → Nat) .
              ((λ N : Nat . if0 N then 1 else (snd Eo (pred N))),
               (λ N : Nat . if0 N then 0 else (fst Eo (pred N))))) in
     let Even = fst EvenOdd in
     let Odd  = snd EvenOdd in
     (Even 3, Even 4) }>

theorem typechecks :
  <{ ∅ ⊢ eotest ⦂ Nat × Nat }> := by
  solution!
    apply_rules using ExtStlcTyping

theorem reduces :
  eotest ⟶* <{ (0, 1) }> := by
  solution!
    normalize using ExtStlcEval
```

```lean
end Fix4
end Examples
```
::::
:::::

The proofs of progress and preservation for this enriched system
are essentially the same (though of course longer) as for the pure
STLC.

:::instructors
These need to be graded manually, because if
the relevant definitions aren't implemented above and below, then
the missing cases don't appear in the proofs.
:::

:::::full
::::exercise (rating := 3) (name := "STLCExtended.progress")

Complete the proof of `progress`

Theorem: Suppose `∅ ⊢ t ⦂ τ`.  Then either
  1. `t` is a value, or
  2. `t ⟶ t'` for some `t'`.

Proof: By induction on the given typing derivation.

```lean
theorem canonical_forms_fun (t : Tm) (τ₁ τ₂ : Ty)
    (ht : <{ ∅ ⊢ t ⦂ τ₁ → τ₂ }>) (hv : t.IsValue) :
    ∃ x u, t = <{ λ x : τ₁ . u }> := by
  inversion ht with (inversion hv)
  | abs x t h => exists x, t

theorem canonical_forms_nat (t : Tm)
    (ht : <{ ∅ ⊢ t ⦂ Nat }>) (hv : t.IsValue) :
    ∃ n, t = Tm.const n := by
  inversion ht with (inversion hv)
  | nat n => exists n

theorem canonical_forms_sum {t : Tm} {τ₁ τ₂ : Ty}
    (ht : <{ ∅ ⊢ t ⦂ τ₁ + τ₂ }>) (hv : t.IsValue) :
    ∃ v, v.IsValue ∧ (t = <{inl τ₂ v}> ∨ t = <{inr τ₁ v}>) := by
  inversion ht with (inversion hv)
  | sumInl v ht hv =>
    exists v; constructor; assumption; left; rfl
  | sumInr v ht hv =>
    exists v; constructor; assumption; right; rfl

theorem canonical_forms_list {t : Tm} {τ : Ty}
    (ht : <{ ∅ ⊢ t ⦂ [τ] }>) (hv : t.IsValue) :
    t = <{ nil τ }> ∨
      ∃ v₁ v₂, (v₁.IsValue ∧ v₂.IsValue ∧ t = <{v₁ :: v₂}>) := by
  inversion ht with (inversion hv)
  | listNil _ => left; rfl
  | listCons v₁ v₂ _ _ _ _ => right; exists v₁, v₂

-- Add your own canonical forms lemmas here as needed

-- SOLUTION
theorem canonical_forms_prod {t : Tm} {τ₁ τ₂ : Ty}
    (ht : <{ ∅ ⊢ t ⦂ τ₁ × τ₂ }>) (hv : t.IsValue) :
    ∃ v₁ v₂, v₁.IsValue ∧ v₂.IsValue ∧ t = <{(v₁, v₂)}> := by
  inversion ht with (inversion hv)
  | pair v₁ v₂ _ _ _ _ => exists v₁, v₂

-- END SOLUTION
```

:::dev "Claude" PotentialImprovement
The `done` tactic used just below (in `progress`'s `induction ... with`) isn't
introduced anywhere before this point — it isn't in the `Automation` tactics
table in `STYLE-CODE.md`, and this is its first use in the book. We should add
it to `Automation` and list it in that table, rather than using it here for
the first time with no explanation.
:::

```lean
theorem progress (t : Tm) (τ : Ty) (ht : <{ ∅ ⊢ t ⦂ τ }>) :
    t.IsValue ∨ ∃ t', t ⟶ t' := by

    generalize heq : (∅ : Context) = Γ at ht
    induction ht with (subst_vars; first
      -- discharge cases where `t` is obviously a value
      | try (left; constructor; done)
    )
    | var => contradiction
    | app Γ τ₁ τ₂ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
      right; cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        cases ih₂ (by rfl)
        -- t₂ is a value
        case _ ht₂ =>
          apply canonical_forms_fun at h₁
          let ⟨x, v, hv⟩ := h₁ ht₁
          exists <{ [x := t₂] v }>; simp [hv]
          apply_rules using ExtStlcEval
        -- t₂ is not a value
        case _ ht₂ =>
          obtain ⟨t₂', ht₂⟩ := ht₂
          exists <{t₁ t₂'}>; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{t₁' t₂}>; apply_rules using ExtStlcEval
    | succ Γ t₁ h ih =>
      right; cases ih (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        apply canonical_forms_nat at h
        obtain ⟨n, h⟩ := h ht₁; rw [h]
        exists (Tm.const (n + 1)); apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{succ t₁'}>; apply_rules using ExtStlcEval
    | pred Γ t₁ h ih =>
      right; cases ih (by rfl)
       -- t₁ is a value
      case _ ht₁ =>
        apply canonical_forms_nat at h
        obtain ⟨n, h⟩ := h ht₁; rw [h]
        exists (Tm.const (n - 1)); apply_rules using ExtStlcEval
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{pred t₁'}>; apply_rules using ExtStlcEval
    | mult Γ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
      right; cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        cases ih₂ (by rfl)
        -- t₂ is a value
        case _ ht₂ =>
          apply canonical_forms_nat at h₁
          apply canonical_forms_nat at h₂
          let ⟨n₁, h₁⟩ := h₁ ht₁
          let ⟨n₂, h₂⟩ := h₂ ht₂
          exists (Tm.const (n₁ * n₂)); simp [h₁, h₂]
          apply_rules using ExtStlcEval
        -- t₂ is not a value
        case _ ht₂ =>
          obtain ⟨t₂', ht₂⟩ := ht₂
          exists <{t₁ * t₂'}>; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{t₁' * t₂}>; apply_rules using ExtStlcEval
    | ite0 Γ t₁ t₂ t₃ τ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      right; cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        apply canonical_forms_nat at h₁
        let ⟨n₁, h₁⟩ := h₁ ht₁
        rw [h₁]; cases n₁
        · exists t₂; apply_rules using ExtStlcEval
        · exists t₃; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{if0 t₁' then t₂ else t₃}>
        apply_rules using ExtStlcEval
    | sumInl Γ t₁ τ₁ τ₂ h ih =>
      cases ih (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        left; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        right; exists <{inl τ₂ t₁'}>; apply_rules using ExtStlcEval
    | sumInr Γ t₂ τ₁ τ₂ h ih =>
      cases ih (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        left; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₂', ht₁⟩ := ht₁
        right; exists <{inr τ₁ t₂'}>; apply_rules using ExtStlcEval
    | sumCase Γ x₁ x₂ τ₁ τ₂ τ₃ t t₁ t₂ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      right; cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht =>
        apply canonical_forms_sum at h₁
        obtain ⟨v, hv, hl | hr⟩ := h₁ ht
        · rw [hl]; exists <{ [x₁ := v] t₁ }>
          apply_rules using ExtStlcEval
        · rw [hr]; exists <{ [x₂ := v] t₂ }>
          apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht =>
        obtain ⟨t', ht⟩ := ht
        exists <{case t' of inl x₁ => t₁ | inr x₂ => t₂}>
        apply_rules using ExtStlcEval
    | listCons Γ t₁ t₂ τ₁ h₁ h₂ ih₁ ih₂ =>
      cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        cases ih₂ (by rfl)
        -- t₂ is a value
        case _ ht₂ =>
          left; apply_rules using ExtStlcEval
        -- t₂ is not a value
        case _ ht₂ =>
          obtain ⟨t₂', ht₂⟩ := ht₂
          right; exists <{t₁ :: t₂'}>; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        right; exists <{t₁' :: t₂}>; apply_rules using ExtStlcEval
    | listCase Γ t₁ t₂ t₃ x₁ x₂ τ₁ τ₂ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
        right; cases ih₁ (by rfl)
        -- t₁ is a value
        case _ ht =>
          apply canonical_forms_list at h₁
          obtain hnil | ⟨v₁, v₂, hv₁, hv₂, h⟩ := h₁ ht
          · rw [hnil]; exists t₂; apply_rules using ExtStlcEval
          · rw [h]; exists <{ [x₂ := v₂] [x₁ := v₁] t₃ }>; apply_rules using ExtStlcEval
        -- t₁ is not a value
        case _ ht =>
          obtain ⟨t', ht⟩ := ht
          exists <{case t' of nil => t₂ | x₁ :: x₂ => t₃}>; apply_rules using ExtStlcEval
    -- complete the proof
    -- SOLUTION
    | pair Γ t₁ t₂ τ₁ τ₂ h₁ h₂ ih₁ ih₂ =>
      cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        cases ih₂ (by rfl)
        -- t₂ is a value
        case _ ht₂ =>
          left; apply_rules using ExtStlcEval
        -- t₂ is not a value
        case _ ht₂ =>
          obtain ⟨t₂', ht₂⟩ := ht₂
          right; exists <{(t₁, t₂')}>; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        right; exists <{(t₁', t₂)}>; apply_rules using ExtStlcEval
    | fst Γ t τ₁ τ₂ h ih =>
      right; cases ih (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        apply canonical_forms_prod at h
        obtain ⟨v₁, v₂, hv₁, hv₂, ht⟩ := h ht₁; rw [ht]
        exists v₁; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{fst t₁'}>; apply_rules using ExtStlcEval
    | snd Γ t τ₁ τ₂ h ih =>
      right; cases ih (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        apply canonical_forms_prod at h
        obtain ⟨v₁, v₂, hv₁, hv₂, ht⟩ := h ht₁; rw [ht]
        exists v₂; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{snd t₁'}>; apply_rules using ExtStlcEval
    | letIn Γ x t₁ t₂ τ₁ τ₂ h₁ h₂ ih₁ ih₂ =>
      right; cases ih₁ (by rfl)
      -- t₁ is a value
      case _ ht₁ =>
        exists <{ [x := t₁] t₂ }>; apply_rules using ExtStlcEval
      -- t₁ is not a value
      case _ ht₁ =>
        obtain ⟨t₁', ht₁⟩ := ht₁
        exists <{let x = t₁' in t₂}>; apply_rules using ExtStlcEval
    | fix Γ t₁ τ₁ h ih =>
        right; cases ih (by rfl)
        -- t₁ is a value
        case _ ht₁ =>
          apply canonical_forms_fun at h
          obtain ⟨x, v, ht⟩ := h ht₁; rw [ht]
          exists <{ [x := fix (λ x : τ₁ . v) ] v }>; apply_rules using ExtStlcEval
        -- t₁ is not a value
        case _ ht₁ =>
          obtain ⟨t₁', ht₁⟩ := ht₁
          exists <{fix t₁'}>; apply_rules using ExtStlcEval
    -- END SOLUTION
```

:::autogradedHole progress
:::

:::gradeTheorem "3" progress
:::

::::
:::::

:::::full
Through the power of automation, the weakening proof is exactly the same as for the original STLC.

```lean
theorem weakening {Γ Γ' : Context} {t : Tm} {τ : Ty}
    (hi : Γ ⊆ Γ')
    (ht : <{ Γ ⊢ t ⦂ τ }>) :
    <{ Γ' ⊢ t ⦂ τ }> := by
  induction ht generalizing Γ' with
    (apply_rules [PartialMap.update_subset] using ExtStlcTyping)
```

```lean
theorem weakening_empty {Γ : Context} {t : Tm} {τ : Ty}
    (ht : <{ ∅ ⊢ t ⦂ τ }>) :
    <{ Γ ⊢ t ⦂ τ }> := by
  apply weakening (Γ := ∅)
  · intros x b contra
    contradiction
  · assumption
```
:::::

:::::full
::::exercise (rating := 2) (name := "STLCExtended.substitution_preserves_typing")
Complete the proof of `substitution_preserves_typing`

```lean
theorem substitution_preserves_typing (Γ : Context) (x : String)
    (τ₁ : Ty) (t v : Tm) (τ : Ty)
    (ht : <{ x ↦ τ₁ ; Γ ⊢ t ⦂ τ }>)
    (hv : <{ ∅ ⊢ v ⦂ τ₁ }>) :
    <{ Γ ⊢ [x := v] t ⦂ τ }> := by
  solution!
    induction t generalizing Γ τ with (
        rw [subst];
        try (inversion ht; apply_rules using ExtStlcTyping; done))
    | var y =>
        inversion ht with | _ h =>
        by_cases h₁ : x = y
        · subst h₁; simp at h; subst h;
          apply weakening_empty at hv
          simp; assumption
        · rw [PartialMap.update_neq] at h <;> simp_all
          apply_rules using ExtStlcTyping
    | abs y _ _ ih =>
        inversion ht with | _ h =>
        by_cases h₁ : x = y
        · simp_all [PartialMap.update_shadow]
          apply_rules using ExtStlcTyping
        · rw [PartialMap.update_permute] at h
          · simp_all; apply_rules using ExtStlcTyping
          · lia
    | sumCase _ y₁ _ y₂ _ ih ih₁ ih₂ =>
        inversion ht with | _ h₁ h₂ h₃ =>
        by_cases x = y₁ <;> by_cases x = y₂ <;> constructor <;> first
            | apply ih; assumption
            | simp_all [PartialMap.update_shadow,
                PartialMap.update_permute]
        apply ih₁; rw [PartialMap.update_permute]; assumption; lia
    | listCase _ _ y₁ y₂ _ ih ih₁ ih₂ =>
        inversion ht with | _ h₁ h₂ h₃ =>
        by_cases x = y₁ <;> by_cases x = y₂ <;> constructor <;> first
            | apply ih; assumption
            | simp_all [PartialMap.update_shadow,
                PartialMap.update_permute]
    | letIn y _ _ ih ih₁ =>
        inversion ht with | _ h₁ h₂ =>
        by_cases x = y <;> constructor <;> first
            | apply ih; assumption
            | simp_all [PartialMap.update_shadow,
                PartialMap.update_permute]
```

:::autogradedHole substitution_preserves_typing
:::

:::gradeTheorem "2" substitution_preserves_typing
:::

::::
:::::

:::::full
::::exercise (rating := 3) (name := "STLCExtended.preservation")
Complete the proof of `preservation`:

```lean
theorem preservation (t t' : Tm) (τ : Ty)
    (ht : <{ ∅ ⊢ t ⦂ τ }>)
    (he : t ⟶ t') :
    <{ ∅ ⊢ t' ⦂ τ }> := by

    generalize heq : (∅ : Context) = Γ at ht
    induction ht generalizing t' with (subst_vars; first
      -- discharge the goals where `t` doesn't step
      | inversion he <;> constructor <;> simp_all; done
      | try (inversion he; apply_rules using ExtStlcTyping; done))
    | app Γ τ₁ τ₂ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
      inversion he with (try (constructor <;> apply_rules; done))
      | appAbs _ h =>
          apply substitution_preserves_typing (τ₁:=τ₂)
          · inversion h₁; assumption
          · simp_all
    | ite0 Γ t₁ t₂ t₃ τ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      inversion he <;> first
      | constructor <;> simp_all
      | simp_all
    | sumCase Γ x₁ x₂ τ₁ τ₂ τ₃ t t₁ t₂ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      inversion he with
      | sumCase => constructor <;> apply_rules
      | sumCaseInl =>
        apply substitution_preserves_typing (τ₁:=τ₁)
        assumption
        inversion h₁; trivial
      | sumCaseInr =>
        apply substitution_preserves_typing (τ₁:=τ₂)
        assumption
        inversion h₁; trivial
    | listCase Γ t₁ t₂ t₃ x₁ x₂ τ₁ τ₂ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
      inversion he with
      | listCase₁ => constructor <;> apply_rules
      | listCaseNil => trivial
      | listCaseCons =>
        apply substitution_preserves_typing (τ₁:= <{[ τ₁ ]}>)
        apply substitution_preserves_typing (τ₁:=τ₁)
        assumption
        inversion h₁; trivial
        inversion h₁; trivial
    -- Complete the proof...
    -- SOLUTION
    | fst Γ t τ₁ τ₂ h _ =>
      inversion he; apply_rules using ExtStlcTyping
      inversion h; assumption
    | snd Γ t τ₁ τ₂ h _ =>
      inversion he; apply_rules using ExtStlcTyping
      inversion h; assumption
    | letIn Γ x t₁ t₂ τ₁ τ₂ h₁ h₂ ih₁ ih₂ =>
      inversion he with
      | let₁ =>
        constructor
        · apply ih₁ <;> trivial
        · assumption
      | letValue =>
        apply substitution_preserves_typing (τ₁:=τ₁) <;> trivial
    | fix Γ t₁ τ₁ h ih =>
      inversion he with
      | fix₁ =>
        constructor; apply ih <;> trivial
      | fixAbs =>
        apply substitution_preserves_typing (τ₁:=τ₁)
        · inversion h; trivial
        · constructor; trivial
    -- END SOLUTION
```

:::autogradedHole preservation
:::

:::gradeTheorem "3" preservation
:::

::::
:::::

```lean
end StlcExtended
```
