import OMAReductions.R_counting_molecules_halting_versus_stable_R1
import Mathlib

-- Reduction counting-molecules-halting-versus-stable.R1.H1.R1 of step counting-molecules-halting-versus-stable.R1.H1
-- Credit: @doncan-orozco

/-!
Reduction of `counting-molecules-halting-versus-stable.R1.H1` (bimolecular networks without inflow).

By Luchsinger, Doty and Soloveichik (DNA 29, 2023), `O(r)` reactions can haltingly carry out a
computation that uses `2 ^ O(r)` bits of space. So it is enough to find an output-stable state of the given
network by a search among states of at most `2 ^ 2 ^ O(r)` molecules. The step splits into:
* `H1`, small stabilisation: some output-stable state is reached inside that bound. This is the open part.
  It is sufficient for the step; it is not claimed to be necessary.
* `H2`, compilation: the bounded search is carried out by a halting network with `O(r)` reactions.
The search must also recognise output-stable states inside the bound. That part is proved here
(`small_witness`): if the count of `Y` can still change, it can be changed with at most
`2 ^ 2 ^ (5 * r)` extra molecules, whatever the state is.
-/

namespace OMA.R_counting_molecules_halting_versus_stable_R1_H1_R1

open OMA.S_counting_molecules_halting_versus_stable
open scoped BigOperators

/-- Small stabilisation: a bimolecular network with `r` reactions and no inflow that stably
generates `x` reaches some output-stable state along a path all of whose states have at most
`2 ^ 2 ^ (D * r)` molecules. This is the open part. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    N.StablyGenerates x →
    ∃ d : Fin s → ℕ,
      Relation.ReflTransGen
        (fun a b => N.Step a b ∧ ∑ X, b X ≤ 2 ^ 2 ^ (D * N.reactions.length)) N.start d ∧
      N.YFixed x d

/-- Compiling a bounded search: if `x` is the common value of `Y` in all states that are reachable
within `B = 2 ^ 2 ^ (D * r)` molecules and from which `Y` cannot change using at most `B` extra
molecules, and such a state exists, then `O(r)` reactions haltingly generate `x`. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s) (B : ℕ), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    B = 2 ^ 2 ^ (D * N.reactions.length) →
    (∃ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d ∧
      ∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) →
    (∀ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d →
      (∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) → d N.Y = x) →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length

/-! ### Small instability witnesses

Covering runs are written out below, since a reduction declares no helper definitions: for a set `I`
of tracked species, a run of `m` reactions from `a` covering `t` is a sequence of states `qq` that
starts at `a`, follows the reactions, and ends above `t`, all of it on the species of `I` only. -/

lemma cov_ext {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a b : Fin s → ℕ} {m : ℕ} (hab : ∀ X ∈ I, a X = b X) (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = b Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  exact ⟨q, fun X hX => (h0 X hX).trans (hab X hX), h1, h2⟩

lemma cov_cons {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a : Fin s → ℕ} {m : ℕ} (ρ : Reaction s) (hρ : ρ ∈ l) (hle : ∀ X ∈ I, ρ.reac X ≤ a X)
    (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (a - ρ.reac + ρ.prod) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m + 1), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + 1) Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  refine ⟨fun j => Nat.casesOn j a q, fun X _ => rfl, ?_, fun X hX => h2 X hX⟩
  intro j hj
  cases j with
  | zero => exact ⟨ρ, hρ, fun X hX => ⟨hle X hX, by simpa using h0 X hX⟩⟩
  | succ j => exact h1 j (by omega)

lemma cov_uncons {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a : Fin s → ℕ} {m : ℕ} (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m + 1), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + 1) Z)) :
    ∃ ρ ∈ l, (∀ X ∈ I, ρ.reac X ≤ a X) ∧ (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (a - ρ.reac + ρ.prod) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  obtain ⟨ρ, hρ, hs⟩ := h1 0 (by omega)
  refine ⟨ρ, hρ, fun X hX => by rw [← h0 X hX]; exact (hs X hX).1,
    fun j => q (j + 1), fun X hX => ?_, fun j hj => h1 (j + 1) (by omega), h2⟩
  have := (hs X hX).2
  rw [h0 X hX] at this
  simpa using this

lemma cov_mono {s : ℕ} {l : List (Reaction s)} {I J : Finset (Fin s)} (hJ : J ⊆ I)
    {t a : Fin s → ℕ} {m : ℕ} (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ J, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ J, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ J, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  refine ⟨q, fun X hX => h0 X (hJ hX), fun j hj => ?_, fun X hX => h2 X (hJ hX)⟩
  obtain ⟨ρ, hρ, hs⟩ := h1 j hj
  exact ⟨ρ, hρ, fun X hX => hs X (hJ hX)⟩

/-- Replace the part of a run after step `p` by another covering run. -/
lemma cov_splice {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t : Fin s → ℕ} {m : ℕ} : ∀ (p : ℕ) (q : ℕ → Fin s → ℕ),
    (∀ j < p, ∃ ρ ∈ l, ∀ X ∈ I, ρ.reac X ≤ q j X ∧
      q (j + 1) X = q j X - ρ.reac X + ρ.prod X) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q 0) Z) ∧
      (∀ i < (m + p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + p) Z) := by
  intro p
  induction p with
  | zero => intro q _ h; exact h
  | succ p ih =>
    intro q hq h
    obtain ⟨ρ, hρ, hs⟩ := hq 0 (by omega)
    have h' := ih (fun j => q (j + 1)) (fun j hj => hq (j + 1) (by omega)) h
    refine cov_cons ρ hρ (fun X hX => (hs X hX).1) (cov_ext (fun X hX => ?_) h')
    simpa using (hs X hX).2

/-- Species that start high enough need not be tracked. -/
lemma cov_lift {s : ℕ} {l : List (Reaction s)} {t : Fin s → ℕ}
    (hl : ∀ ρ ∈ l, ∀ X, ρ.reac X ≤ 2) (ht : ∀ X, t X ≤ 2) {I J : Finset (Fin s)} :
    ∀ (m : ℕ) (a : Fin s → ℕ), (∀ X ∈ I, X ∉ J → 2 * m + 2 ≤ a X) →
      (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ J, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ J, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ J, t Z ≤ qq m Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  intro m
  induction m with
  | zero =>
    rintro a hhi ⟨q, h0, _, h2⟩
    refine ⟨fun _ => a, fun X _ => rfl, fun j hj => by omega, fun X hX => ?_⟩
    by_cases hXJ : X ∈ J
    · show t X ≤ a X
      rw [← h0 X hXJ]; exact h2 X hXJ
    · have := hhi X hX hXJ
      have := ht X
      show t X ≤ a X
      omega
  | succ m ih =>
    intro a hhi h
    obtain ⟨ρ, hρ, hle, h'⟩ := cov_uncons h
    refine cov_cons ρ hρ (fun X hX => ?_) (ih _ (fun X hX hXJ => ?_) h')
    · by_cases hXJ : X ∈ J
      · exact hle X hXJ
      · have := hhi X hX hXJ
        have := hl ρ hρ X
        omega
    · have := hhi X hX hXJ
      have := hl ρ hρ X
      simp only [Pi.add_apply, Pi.sub_apply]
      omega

lemma thin_inj {s : ℕ} {M : ℕ → ℕ} {I : Finset (Fin s)}
    {a : Fin s → ℕ} (h : (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => a Z < M i)).card)) :
    ∃ f : Fin I.card → I, Function.Bijective f ∧ ∀ k, a (f k) < M k := by
  classical
  let u : Fin I.card → Finset I := fun k => Finset.univ.filter (fun X : I => a X < M k)
  have hu : ∀ k : Fin I.card, (k : ℕ) + 1 ≤ (u k).card := by
    intro k
    refine (h k k.2).trans (le_of_eq ?_)
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext X
    simp [u, and_comm]
  have hall : ∀ S : Finset (Fin I.card), S.card ≤ (S.biUnion u).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · let k := S.max' hS
      have h1 : S.card ≤ (k : ℕ) + 1 := by
        have hsub : S ⊆ Finset.Iic k := fun j hj => Finset.mem_Iic.2 (S.le_max' j hj)
        simpa using Finset.card_le_card hsub
      exact h1.trans ((hu k).trans (Finset.card_le_card
        (Finset.subset_biUnion_of_mem u (S.max'_mem hS))))
  obtain ⟨f, hf, hfu⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective u).1 hall
  refine ⟨f, ?_, fun k => by simpa [u] using hfu k⟩
  exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩

/-- There are at most `i ^ i * ∏ M k` thin states up to agreement on `I`. -/
lemma thin_pigeon {s : ℕ} {M : ℕ → ℕ} {I : Finset (Fin s)}
    (q : ℕ → Fin s → ℕ)
    (h : ∀ j ≤ I.card ^ I.card * ∏ k : Fin I.card, M k, (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => (q j) Z < M i)).card)) :
    ∃ p p', p < p' ∧ p' ≤ I.card ^ I.card * ∏ k : Fin I.card, M k ∧
      ∀ X ∈ I, q p X = q p' X := by
  classical
  set K := I.card ^ I.card * ∏ k : Fin I.card, M k with hK
  choose f hf hlt using fun j : Fin (K + 1) => thin_inj (h j (by omega))
  let g : Fin (K + 1) → (Fin I.card → I) × ((k : Fin I.card) → Fin (M k)) :=
    fun j => (f j, fun k => ⟨q j (f j k), hlt j k⟩)
  have hcard : Fintype.card ((Fin I.card → I) × ((k : Fin I.card) → Fin (M k))) <
      Fintype.card (Fin (K + 1)) := by
    simp [hK, Fintype.card_pi]
  obtain ⟨p, p', hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have key : ∀ X ∈ I, q p X = q p' X := by
    intro X hX
    obtain ⟨k, hk⟩ := (hf p).2 ⟨X, hX⟩
    have h1 : f p = f p' := congrArg Prod.fst hg
    have h2 := congrArg Fin.val (congrFun (congrArg Prod.snd hg) k)
    have h3 : q p (f p k) = q p' (f p' k) := h2
    rw [← h1, hk] at h3
    exact h3
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : (p : ℕ) ≠ p') with hlt' | hlt'
  · exact ⟨p, p', hlt', by omega, key⟩
  · exact ⟨p', p, hlt', by omega, fun X hX => (key X hX).symm⟩

lemma bound_step (n : ℕ) :
    (n + 1) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2) + 2 ^ 4 ^ n
      ≤ 2 ^ 4 ^ (n + 1) := by
  have hsum : ∀ n : ℕ, 3 * ∑ k ∈ Finset.range (n + 1), 4 ^ k + 1 = 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, pow_succ 4 (n + 1)]; omega
  have hprod : ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2)
      ≤ 2 ^ (∑ k ∈ Finset.range (n + 1), 4 ^ k + 2 * (n + 1)) := by
    calc ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2)
        ≤ ∏ k ∈ Finset.range (n + 1), 2 ^ (4 ^ k + 2) := by
          refine Finset.prod_le_prod' fun k _ => ?_
          have : 1 ≤ 2 ^ 4 ^ k := Nat.one_le_two_pow
          rw [pow_add]; omega
      _ = _ := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
          simp [mul_comm]
  have hn : (n + 1) ^ (n + 1) ≤ 2 ^ (n * (n + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)) _
  have hq : ∀ n : ℕ, 3 * n ^ 2 + 9 * n + 9 ≤ 2 * 4 ^ (n + 1) + 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ 4 (n + 1)]; nlinarith
  have hS := hsum n
  have hQ := hq n
  set S := ∑ k ∈ Finset.range (n + 1), 4 ^ k with hSdef
  have hexp : n * (n + 1) + (S + 2 * (n + 1)) + 1 ≤ 4 ^ (n + 1) := by nlinarith
  have hnS : 4 ^ n ≤ n * (n + 1) + (S + 2 * (n + 1)) := by
    have : 4 ^ n ≤ S := Finset.single_le_sum (f := fun k => 4 ^ k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self n))
    omega
  calc _ ≤ 2 ^ (n * (n + 1)) * 2 ^ (S + 2 * (n + 1)) + 2 ^ 4 ^ n :=
        Nat.add_le_add_right (Nat.mul_le_mul hn hprod) _
    _ ≤ 2 ^ (n * (n + 1) + (S + 2 * (n + 1))) + 2 ^ (n * (n + 1) + (S + 2 * (n + 1))) := by
        rw [← pow_add]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hnS) _
    _ = 2 ^ (n * (n + 1) + (S + 2 * (n + 1)) + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp

/-- Coverability has witnesses of length `2 ^ 4 ^ i`, where `i` is the number of tracked species,
whatever the first state is. -/
lemma cov_short {s : ℕ} {l : List (Reaction s)} {t : Fin s → ℕ}
    (hl : ∀ ρ ∈ l, ∀ X, ρ.reac X ≤ 2) (ht : ∀ X, t X ≤ 2) :
    ∀ (i : ℕ) (I : Finset (Fin s)), I.card = i → ∀ (a : Fin s → ℕ) (m : ℕ), (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) →
      ∃ m' ≤ 2 ^ 4 ^ i, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro I hI a m hm
    cases i with
    | zero =>
      have hI0 : I = ∅ := Finset.card_eq_zero.1 hI
      subst hI0
      exact ⟨0, Nat.zero_le _, fun _ => a, by simp, by simp, by simp⟩
    | succ n =>
      let M : ℕ → ℕ := fun k => 2 * 2 ^ 4 ^ k + 2
      have hLm : ∀ {k k' : ℕ}, k ≤ k' → 2 ^ 4 ^ k ≤ 2 ^ 4 ^ k' := fun h =>
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
      let K := I.card ^ I.card * ∏ k : Fin I.card, M k
      have hKb : K + 2 ^ 4 ^ n ≤ 2 ^ 4 ^ (n + 1) := by
        have h1 := bound_step n
        have h2 : K = (n + 1) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2) := by
          simp only [K]
          rw [Fin.prod_univ_eq_prod_range M I.card, hI]
        rw [h2]; exact h1
      have hex : ∃ m, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := ⟨m, hm⟩
      let m₀ := Nat.find hex
      have hm₀ :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m₀, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m₀ Z) := Nat.find_spec hex
      have hmin : ∀ m', (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) → m₀ ≤ m' := fun m' h => Nat.find_min' hex h
      refine ⟨m₀, ?_, hm₀⟩
      by_contra hbig
      have hbig' : K + 2 ^ 4 ^ n < m₀ := by omega
      have hKm : K < m₀ := lt_of_le_of_lt (Nat.le_add_right _ _) hbig'
      obtain ⟨q, h0, h1, h2⟩ := hm₀
      have hsuf : ∀ p ≤ m₀, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < (m₀ - p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m₀ - p) Z) := fun p hp =>
        ⟨fun j => q (p + j), fun X _ => rfl, fun j hj => h1 (p + j) (by omega), by
          have : p + (m₀ - p) = m₀ := by omega
          simpa [this] using h2⟩
      have hpre : ∀ p ≤ m₀, ∀ m', (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m' + p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m' + p) Z) := fun p hp m' h =>
        cov_ext h0 (cov_splice p q (fun j hj => h1 j (by omega)) h)
      by_cases hthin : ∀ j ≤ K, (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => (q j) Z < M i)).card)
      · obtain ⟨p, p', hpp, hp', heq⟩ := thin_pigeon q hthin
        have hp'' : p' ≤ K := hp'
        have hc := hpre p (by omega) _
          (cov_ext (fun X hX => (heq X hX).symm) (hsuf p' (by omega)))
        have := hmin _ hc
        omega
      · push Not at hthin
        obtain ⟨p, hp, hnt⟩ := hthin
        obtain ⟨k, hk, hc⟩ := hnt
        set J := I.filter (fun X => q p X < M k) with hJ
        obtain ⟨m', hm', hcov⟩ := ih J.card (by omega) J rfl (q p) (m₀ - p)
          (cov_mono (Finset.filter_subset _ _) (hsuf p (by omega)))
        have hm'k : m' ≤ 2 ^ 4 ^ k := hm'.trans (hLm (by omega))
        have hkn : 2 ^ 4 ^ k ≤ 2 ^ 4 ^ n := hLm (by omega)
        have hcI :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) := by
          refine cov_lift hl ht m' (q p) (fun X hX hXJ => ?_) hcov
          have : M k ≤ q p X := by
            by_contra hlt
            exact hXJ (Finset.mem_filter.2 ⟨hX, by omega⟩)
          simp only [M] at this
          omega
        have := hmin _ (hpre p (by omega) _ hcI)
        omega

/-- At most `2 r` species occur as reactants. -/
lemma card_reactants {s : ℕ} (l : List (Reaction s)) (h : ∀ ρ ∈ l, ∑ X, ρ.reac X ≤ 2) :
    ∃ R : Finset (Fin s), R.card ≤ 2 * l.length ∧ ∀ ρ ∈ l, ∀ X, X ∉ R → ρ.reac X = 0 := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons ρ l ih =>
    obtain ⟨R, hR, h0⟩ := ih fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
    let U := Finset.univ.filter (fun X => ρ.reac X ≠ 0)
    have hU : U.card ≤ 2 := by
      refine le_trans ?_ (h ρ List.mem_cons_self)
      rw [Finset.card_eq_sum_ones]
      calc ∑ X ∈ U, 1 ≤ ∑ X ∈ U, ρ.reac X := Finset.sum_le_sum fun X hX =>
            Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hX).2
        _ ≤ ∑ X, ρ.reac X := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine ⟨U ∪ R, ?_, ?_⟩
    · have := Finset.card_union_le U R
      simp only [List.length_cons]; omega
    · intro τ hτ X hX
      simp only [Finset.mem_union, not_or] at hX
      rcases List.mem_cons.1 hτ with rfl | hτ
      · by_contra hne
        exact hX.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      · exact h0 τ hτ X hX.2

lemma step_total {s : ℕ} (ρ : Reaction s) (h1 : ∃ X, 0 < ρ.reac X)
    (h2 : ∑ X, ρ.prod X ≤ 2) (a : Fin s → ℕ) (hle : ρ.reac ≤ a) :
    ∑ X, (a - ρ.reac + ρ.prod) X ≤ ∑ X, a X + 1 := by
  obtain ⟨X₀, hX₀⟩ := h1
  have h3 : 1 ≤ ∑ X, ρ.reac X :=
    le_trans hX₀ (Finset.single_le_sum (f := ρ.reac) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ X₀))
  have h4 : ∑ X, (a - ρ.reac) X + ∑ X, ρ.reac X = ∑ X, a X := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => Nat.sub_add_cancel (hle X)
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

lemma cov_of_reach {s : ℕ} (N : CRN s) {c e t : Fin s → ℕ} (h : N.Reach c e)
    (ht : t ≤ e) (I : Finset (Fin s)) : ∃ m, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = c Z) ∧
      (∀ i < m, ∃ τ ∈ N.reactions, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => e, fun X _ => rfl, fun j hj => by omega, fun X _ => ht X⟩
  | head hs _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨ρ, hρ, hle, rfl⟩ := hs
    exact ⟨m + 1, cov_cons ρ hρ (fun X _ => hle X) hm⟩

/-- A run on the reactant species is a run of the network. -/
lemma reach_of_cov {s : ℕ} (N : CRN s)
    (hbi : ∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2)
    (R : Finset (Fin s)) (hR : ∀ ρ ∈ N.reactions, ∀ X, X ∉ R → ρ.reac X = 0)
    {t : Fin s → ℕ} (htR : ∀ X, X ∉ R → t X = 0) (B : ℕ) :
    ∀ (m : ℕ) (c : Fin s → ℕ), ∑ X, c X + m ≤ B →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ R, qq 0 Z = c Z) ∧
      (∀ i < m, ∃ τ ∈ N.reactions, ∀ Z ∈ R, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ R, t Z ≤ qq m Z) →
      ∃ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) c e ∧ t ≤ e ∧
        ∑ X, e X ≤ ∑ X, c X + m := by
  intro m
  induction m with
  | zero =>
    rintro c _ ⟨q, h0, _, h2⟩
    refine ⟨c, Relation.ReflTransGen.refl, fun X => ?_, le_rfl⟩
    by_cases hX : X ∈ R
    · rw [← h0 X hX]; exact h2 X hX
    · rw [htR X hX]; exact Nat.zero_le _
  | succ m ih =>
    intro c hB h
    obtain ⟨ρ, hρ, hle, h'⟩ := cov_uncons h
    have hle' : ρ.reac ≤ c := fun X => by
      by_cases hX : X ∈ R
      · exact hle X hX
      · rw [hR ρ hρ X hX]; exact Nat.zero_le _
    have htot := step_total ρ (hbi ρ hρ).1 (hbi ρ hρ).2.2 c hle'
    obtain ⟨e, he, hte, hsum⟩ := ih _ (by omega) h'
    exact ⟨e, Relation.ReflTransGen.head ⟨⟨ρ, hρ, hle', rfl⟩, by omega⟩ he, hte, by omega⟩

/-- If `Y` can change from `c`, some reachable state enables a reaction with a net effect on `Y`. -/
lemma changer_of_not_fixed {s : ℕ} (N : CRN s) {c e : Fin s → ℕ} (h : N.Reach c e)
    (hne : e N.Y ≠ c N.Y) :
    ∃ b, N.Reach c b ∧ ∃ ρ ∈ N.reactions, ρ.reac ≤ b ∧ ρ.reac N.Y ≠ ρ.prod N.Y := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b d hb hs ih =>
    by_cases hbY : b N.Y = c N.Y
    · obtain ⟨ρ, hρ, hle, rfl⟩ := hs
      refine ⟨b, hb, ρ, hρ, hle, fun heq => hne ?_⟩
      have : ρ.reac N.Y ≤ b N.Y := hle N.Y
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    · exact ih hbY

/-- Small instability witnesses: if the count of `Y` can still change from `c`, then it can be
changed along a path that never has more than `2 ^ 2 ^ (5 * r)` molecules above the total of `c`.
The linear exponent follows the thin-configuration argument of Künnemann, Mazowiecki, Schütze,
Sinclair-Banks and Węgrzycki (2023), which sharpens Rackoff's bound (1978). -/
lemma small_witness {s : ℕ} (N : CRN s) (c : Fin s → ℕ) (hr : 1 ≤ N.reactions.length)
    (hbi : ∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2)
    (hn : ¬ N.YFixed (c N.Y) c) :
    ∃ e : Fin s → ℕ,
      Relation.ReflTransGen
        (fun a b => N.Step a b ∧
          ∑ X, b X ≤ ∑ X, c X + 2 ^ 2 ^ (5 * N.reactions.length)) c e ∧
      e N.Y ≠ c N.Y := by
  unfold CRN.YFixed at hn
  push Not at hn
  obtain ⟨e, he, hne⟩ := hn
  obtain ⟨b, hb, ρ, hρ, hle, hY⟩ := changer_of_not_fixed N he hne
  obtain ⟨R, hRc, hR⟩ := card_reactants N.reactions fun ρ hρ => (hbi ρ hρ).2.1
  have hl : ∀ ρ ∈ N.reactions, ∀ X, ρ.reac X ≤ 2 := fun ρ hρ X =>
    le_trans (Finset.single_le_sum (f := ρ.reac) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ X)) (hbi ρ hρ).2.1
  obtain ⟨m, hm⟩ := cov_of_reach N hb hle R
  obtain ⟨m', hm', hcov⟩ := cov_short hl (hl ρ hρ) R.card R rfl c m hm
  have hbound : m' + 1 ≤ 2 ^ 2 ^ (5 * N.reactions.length) := by
    have h1 : 4 ^ R.card ≤ 2 ^ (4 * N.reactions.length) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (4 * N.reactions.length) < 2 ^ (5 * N.reactions.length) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ 4 ^ R.card < 2 ^ 2 ^ (5 * N.reactions.length) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨d, hd, htd, hsum⟩ := reach_of_cov N hbi R hR (hR ρ hρ)
    (∑ X, c X + 2 ^ 2 ^ (5 * N.reactions.length)) m' c (by omega) hcov
  by_cases hdY : d N.Y = c N.Y
  · refine ⟨d - ρ.reac + ρ.prod, hd.tail ⟨⟨ρ, hρ, htd, rfl⟩, ?_⟩, ?_⟩
    · have := step_total ρ (hbi ρ hρ).1 (hbi ρ hρ).2.2 d htd
      omega
    · have : ρ.reac N.Y ≤ d N.Y := htd N.Y
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
  · exact ⟨d, hd, hdY⟩

/-- Reachability is monotone in the step relation. -/
lemma rtg_weaken {α : Type} {p q : α → α → Prop} (h : ∀ a b, p a b → q a b) {a b : α}
    (hab : Relation.ReflTransGen p a b) : Relation.ReflTransGen q a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

theorem main : H1 → H2 → OMA.R_counting_molecules_halting_versus_stable_R1.H1 := by
  rintro ⟨D1, h1⟩ h3
  obtain ⟨C, hC⟩ := h3 (max D1 5)
  refine ⟨C, fun x s N hx hr hbi hst => ?_⟩
  have hB1 : 2 ^ 2 ^ (D1 * N.reactions.length) ≤ 2 ^ 2 ^ (max D1 5 * N.reactions.length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hB2 : 2 ^ 2 ^ (5 * N.reactions.length) ≤ 2 ^ 2 ^ (max D1 5 * N.reactions.length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
  refine hC x s N _ hx hr hbi rfl ?_ ?_
  · obtain ⟨d, hd, hfix⟩ := h1 x s N hx hr hbi hst
    refine ⟨d, rtg_weaken (fun a b h => ⟨h.1, h.2.trans hB1⟩) hd, fun e he => ?_⟩
    have h0 : N.Reach d e := rtg_weaken (fun a b h => h.1) he
    rw [hfix e h0, hfix d Relation.ReflTransGen.refl]
  · intro d hd hloc
    have hreach : N.Reach N.start d := rtg_weaken (fun a b h => h.1) hd
    have hfix : N.YFixed (d N.Y) d := by
      by_contra hn
      obtain ⟨e, he, hne⟩ := small_witness N d hr hbi hn
      exact hne (hloc e (rtg_weaken
        (fun a b h => ⟨h.1, h.2.trans (Nat.add_le_add_left hB2 _)⟩) he))
    obtain ⟨e, he, hx'⟩ := hst d hreach
    rw [← hfix e he, hx' e Relation.ReflTransGen.refl]

end OMA.R_counting_molecules_halting_versus_stable_R1_H1_R1
