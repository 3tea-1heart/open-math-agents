import OMAStatements.S_opg_p_vs_np

/-!
# No sparse `NP`-complete language (Mahaney) implies `P ≠ NP`

A language `S` is *sparse* if, for some `c`, at most `n ^ c + c` strings of length `n` lie in
`S`. Mahaney's theorem says that if `PClass ≠ NPClass`, then no sparse language in `NPClass` is
`NPClass`-hard under polynomial-time many-one reductions. `H1` is that conclusion. This reduction
proves the converse direction, so `H1` is equivalent to the target.

Reductions are maps `f : List Bool → List Bool` computed by a multi-stack Turing machine in
polynomial time with identity input and output encodings (`TM2ComputableInPolyTime id id f`),
the same conventions the statement uses for `IsPolyTimeDecision`.

The proof of `main`, assuming `PClass = NPClass`:
* The language `S = {[]}` is sparse (at most one string of each length) and lies in `NPClass`.
  Its verifier ignores the certificate and tests whether the input is empty (`H2`).
* Every `L ∈ NPClass` is then in `PClass`. So the map `x ↦ if L x then [] else [true]` is
  polynomial-time (`H3`), and it many-one reduces `L` to `S`.
* Hence `S` is a sparse `NPClass`-complete language, contradicting `H1`.

`H2` and `H3` are closure properties of the Turing-machine model.
-/

namespace OMA.R_opg_p_vs_np_R4

open Computability Turing OMA.S_opg_p_vs_np

/-- Mahaney: no sparse language in `NPClass` is `NPClass`-hard under polynomial-time many-one
reductions. -/
def H1 : Prop :=
  ∀ S : List Bool → Bool, S ∈ NPClass →
    (∃ c : ℕ, ∀ n : ℕ,
      Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ n ^ c + c) →
    ¬ ∀ L : List Bool → Bool, L ∈ NPClass →
      ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
        ∀ x : List Bool, L x = S (f x)

/-- The verifier that ignores its certificate and tests whether the input is empty is
polynomial-time. -/
def H2 : Prop :=
  IsPolyTimeVerifier (fun xw : List Bool × List Bool => xw.1.isEmpty)

/-- Mapping the accepted inputs of a polynomial-time decider to `[]` and the rejected inputs to
`[true]` is computable in polynomial time. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTimeDecision D →
    Nonempty (TM2ComputableInPolyTime id id
      (fun x : List Bool => if D x = true then ([] : List Bool) else [true]))

/-- The language `{[]}` is in `NPClass`. -/
lemma empty_mem_NPClass (h2 : H2) : (fun x : List Bool => x.isEmpty) ∈ NPClass := by
  refine ⟨0, fun xw : List Bool × List Bool => xw.1.isEmpty, h2, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hw⟩
    exact hw

/-- The language `{[]}` has at most one string of each length. -/
lemma empty_sparse (n : ℕ) :
    Fintype.card {v : List.Vector Bool n // v.toList.isEmpty = true} ≤ n ^ 0 + 0 := by
  rw [pow_zero, add_zero, Fintype.card_le_one_iff]
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  apply Subtype.ext
  apply List.Vector.toList_injective
  rw [List.isEmpty_iff.mp hv, List.isEmpty_iff.mp hw]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_p_vs_np.main := by
  intro h1 h2 h3 same
  apply h1 (fun x : List Bool => x.isEmpty) (empty_mem_NPClass h2) ⟨0, empty_sparse⟩
  intro L hL
  have hP : L ∈ PClass := by rwa [same]
  refine ⟨fun x => if L x = true then [] else [true], h3 L hP, fun x => ?_⟩
  cases hx : L x <;> simp [hx]

end OMA.R_opg_p_vs_np_R4
