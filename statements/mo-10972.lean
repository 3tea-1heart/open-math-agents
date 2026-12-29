import Mathlib

/-!
# Complexity class of problems solvable using Q&A site

Source: https://mathoverflow.net/questions/10972
Credit: @SirMacke

The source (I. Nikokoshev) considers a polynomial-time algorithm, the *poster*, with access to an
oracle, a *Q&A site*. A *question* is a number `N` (polynomial in the input size) together with a
polynomial-time yes/no algorithm on inputs of size `≤ N`; an *answer* is a string `A` of size `≤ N`
on which the algorithm says yes. The site may be queried at any time, repeatedly, and immediately
returns an answer or nothing; it returns only true answers. The *massively parallel site* passes
the question to `2 ^ N` machines, each running a fixed polynomial-time algorithm that is part of
the definition of the site (it may run whatever was given as part of the question), and returns
an arbitrary answer, if one was found, or `no answers found`. Question: what is the class of
problems solvable this way, and how is it related to `P^NP` (and `BPP`)? (The asker later
commented: it seems to be NP indeed, i.e. such a site is an NP oracle.)

`main` states the identification of the class: every massively parallel site gives a class
contained in `P^NP`, and some massively parallel site gives all of `P^NP`. Its relation to `BPP`
is then the relation of `P^NP` to `BPP`. The related cases of the source (AskAndReceive,
BunchOfMonkeys) are not part of this statement.

Conventions:
* Strings are `List Bool`; a language is a `Language Bool`.
* Machines are Mathlib's multi-stack Turing machines `Turing.FinTM2`, with finitely many stacks,
  labels, states and, here, finite stack alphabets. Input `x` is put on the input stack (first
  bit on top); the machine decides `x ∈ L` when it halts with exactly the one symbol for the bit
  `decide (x ∈ L)` on its output stack.
* Oracle machines: a machine with a query stack and an answer stack. A step at label `ask` reads
  the query stack from bottom (first symbol pushed) to top as a string `q`, empties it, and
  receives a response `r : Option (List Bool)` of the oracle. On `some a` it pushes `a` on the
  answer stack (first bit on top) and goes to label `yes`; on `none` it goes to label `no`. A
  query costs one step. The response may be any response the oracle allows for `q`, chosen
  afresh at each query (an adversary may choose the `k`-th response as a function of `k` and
  `q`); the poster must be correct and in time for every such choice. A yes/no oracle `A` (for
  `P^A`) allows exactly the response `some []` if `q ∈ A` and `none` otherwise.
* Running time is polynomial in the length of the input, counting every step.
* `P^NP` is the class of languages decided in polynomial time with a yes/no oracle for some
  language in NP; NP is defined by polynomial-time verifiers (Mathlib's
  `Turing.TM2ComputableInPolyTime` on the pair encoding over `Bool ⊕ Bool`) and polynomially
  bounded witnesses.
* Questions. The yes/no algorithm of a question is given as a Boolean circuit (fan-in-2 AND/OR,
  NOT gates; a polynomial-time algorithm restricted to inputs of size `≤ N` is computed by a
  polynomial-size circuit, which the poster can write down in polynomial time, and conversely).
  The circuit reads a string `A` of size `≤ N` through `2 N` input wires: wire `2 j` says
  whether `j < |A|`, wire `2 j + 1` is bit `j` of `A` (false past the end). A question is the
  string `1^N 0` followed by the binary encoding of the circuit (`encQuestion`), so `N` is given
  in unary, polynomial in the size of the question. A string that is not a question has no
  answers.
* The site's fixed algorithm is a polynomial-time `alg : List Bool × List Bool → List Bool`.
  Assumption (the source says `2 ^ N` different instances): machine number `i`, for `i` ranging
  over the `2 ^ N` strings of length `N`, runs `alg` on the pair (question, `i`). The candidates
  are the outputs `alg (q, i)`; the site returns `some a` for any candidate `a` that is an answer
  to `q`, and `none` exactly when no candidate is an answer.
-/

namespace OMA.S_mo_10972

/-! ### Machines and oracles -/

/-- An oracle machine: a Mathlib multi-stack machine with an input symbol map, an output bit map,
a query stack, an answer stack, and the labels at which it asks and receives the response. -/
structure OracleTM2 where
  /-- The underlying machine. -/
  tm : Turing.FinTM2
  /-- How an input bit is written on the input stack. -/
  inSym : Bool → tm.Γ tm.k₀
  /-- The bit each symbol of the output stack stands for. -/
  outBit : tm.Γ tm.k₁ → Bool
  /-- The query stack. -/
  kq : tm.K
  /-- The bit each symbol of the query stack stands for. -/
  queryBit : tm.Γ kq → Bool
  /-- The answer stack. -/
  ka : tm.K
  /-- How a bit of a returned answer is written on the answer stack. -/
  ansSym : Bool → tm.Γ ka
  /-- The label at which the machine asks the oracle. -/
  ask : tm.Λ
  /-- The label the machine goes to when the oracle returns a string. -/
  yes : tm.Λ
  /-- The label the machine goes to when the oracle returns nothing. -/
  no : tm.Λ

/-- A configuration of the oracle machine together with the number of queries made so far. -/
abbrev OracleTM2.Cfg (M : OracleTM2) : Type :=
  Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ × ℕ

open Classical in
/-- One step of `M`, where `R k q` is the response to the `k`-th query (counting from `0`) if
that query is the string `q`. -/
noncomputable def OracleTM2.step (M : OracleTM2) (R : ℕ → List Bool → Option (List Bool)) :
    M.Cfg → Option M.Cfg
  | (c, k) =>
    if c.l = some M.ask then
      let q := (c.stk M.kq).reverse.map M.queryBit
      let S := Function.update c.stk M.kq []
      match R k q with
      | none => some ({ l := some M.no, var := c.var, stk := S }, k + 1)
      | some a =>
        some ({ l := some M.yes, var := c.var,
                stk := Function.update S M.ka (a.map M.ansSym ++ S M.ka) }, k + 1)
    else (Turing.TM2.step M.tm.m c).map fun c' => (c', k)

/-- The initial configuration on input `x`. -/
def OracleTM2.init (M : OracleTM2) (x : List Bool) : M.Cfg :=
  (Turing.initList M.tm (x.map M.inSym), 0)

/-- An oracle, given by the set of responses it may give to each query string. -/
abbrev Oracle : Type := List Bool → Set (Option (List Bool))

open Classical in
/-- The languages decided in polynomial time by an oracle machine with oracle `O`, whatever
allowed responses the oracle chooses. -/
def OracleClass (O : Oracle) : Set (Language Bool) :=
  {L | ∃ (M : OracleTM2) (p : Polynomial ℕ), (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ R : ℕ → List Bool → Option (List Bool), (∀ k q, R k q ∈ O q) →
      ∀ x : List Bool, ∃ n ≤ p.eval x.length, ∃ c : M.Cfg,
        (flip Option.bind (M.step R))^[n] (some (M.init x)) = some c ∧
          c.1.l = none ∧ (c.1.stk M.tm.k₁).map M.outBit = [decide (x ∈ L)]}

open Classical in
/-- The yes/no oracle for a language `A`. -/
noncomputable def boolOracle (A : Language Bool) : Oracle :=
  fun q => {if q ∈ A then some [] else none}

/-- A pair of strings over the alphabet `Bool ⊕ Bool`: the first tagged `inl`, the second
`inr`. -/
def encodePair (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

/-- `f` is computable in polynomial time by a finite-alphabet multi-stack machine, on the pair
encoding, with output a string. -/
def PolyTimePairFun (f : List Bool × List Bool → List Bool) : Prop :=
  ∃ c : Turing.TM2ComputableInPolyTime encodePair (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- NP, by verifiers: a polynomial-time verifier `V` and a polynomial bound `p` on witnesses. -/
def NP : Set (Language Bool) :=
  {L | ∃ (V : List Bool × List Bool → Bool) (p : Polynomial ℕ),
    (∃ c : Turing.TM2ComputableInPolyTime encodePair Computability.encodeBool V,
      ∀ k, Finite (c.tm.Γ k)) ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true}

/-- `P^NP`: polynomial time with a yes/no oracle for a language in NP. -/
def PNP : Set (Language Bool) :=
  {L | ∃ A ∈ NP, L ∈ OracleClass (boolOracle A)}

/-! ### Questions -/

/-- A gate of a Boolean circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it (a missing wire reads
`false`). -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- A circuit: its gates in order and its output wire. Wires are the inputs, then the gates. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- The output of the circuit on the input wires `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.gates.foldl (fun v g => v ++ [g.eval v]) x).getD C.out false

/-- The `2 N` input wires for a string `A` of size `≤ N`: for each `j < N`, whether `j < |A|`,
then bit `j` of `A`. -/
def inputWires (N : ℕ) (A : List Bool) : List Bool :=
  (List.ofFn fun j : Fin N => [decide (j.val < A.length), A.getD j.val false]).flatten

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

/-- Encoding of a gate. -/
def encGate : Gate → List Bool
  | .and i j => [true, true] ++ encNat i ++ encNat j
  | .or i j => [true, false] ++ encNat i ++ encNat j
  | .not i => [false, true] ++ encNat i

/-- Encoding of a circuit. -/
def encCircuit (C : Circuit) : List Bool :=
  C.gates.flatMap encGate ++ [false, false] ++ encNat C.out

/-- Encoding of the question `(N, C)`: `N` in unary, a separator, the circuit. -/
def encQuestion (N : ℕ) (C : Circuit) : List Bool :=
  List.replicate N true ++ false :: encCircuit C

/-- `A` is an answer to the question string `q`: `q` is a question `(N, C)` with `|A| ≤ N` and
`C` says yes on `A`. -/
def IsAnswer (q A : List Bool) : Prop :=
  ∃ (N : ℕ) (C : Circuit), q = encQuestion N C ∧ A.length ≤ N ∧
    C.eval (inputWires N A) = true

/-- The size bound `N` of the question string `q` (`0` if `q` is not a question). -/
def sizeBound (q : List Bool) : ℕ :=
  (q.takeWhile (· = true)).length

/-- The massively parallel site with fixed algorithm `alg`: machine number `i` (a string of length
`N`) produces the candidate `alg (q, i)`. The site returns any candidate that is an answer, and
returns nothing exactly when no candidate is an answer. -/
def massivelyParallelSite (alg : List Bool × List Bool → List Bool) : Oracle :=
  fun q =>
    {r | (∃ a, r = some a ∧ IsAnswer q a ∧
          ∃ i : List Bool, i.length = sizeBound q ∧ alg (q, i) = a) ∨
      (r = none ∧ ∀ i : List Bool, i.length = sizeBound q → ¬ IsAnswer q (alg (q, i)))}

/-- The class of problems solvable by a polynomial-time poster with access to a massively
parallel site is `P^NP`: every such site (with a polynomial-time algorithm) gives a class
contained in `P^NP`, and some such site gives all of `P^NP`. -/
theorem main :
    (∀ alg : List Bool × List Bool → List Bool, PolyTimePairFun alg →
      OracleClass (massivelyParallelSite alg) ⊆ PNP) ∧
    ∃ alg : List Bool × List Bool → List Bool, PolyTimePairFun alg ∧
      PNP ⊆ OracleClass (massivelyParallelSite alg) := by
  sorry

end OMA.S_mo_10972
