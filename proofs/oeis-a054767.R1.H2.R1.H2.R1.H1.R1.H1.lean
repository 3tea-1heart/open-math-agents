import OMAReductions.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1

-- Credit: @qwe75983 with OpenAI Codex

/-! Count disjoint-support pairs by the exact support of their second entry. -/

open Finset
namespace DisjointBudget

variable {α : Type} [Fintype α] [DecidableEq α] {r s : ℕ}

private lemma counts (u : Sym (Option α) r) :
    u.val.count none + (∑ i, u.val.count (some i)) = r := by
  rw [← Fintype.sum_option (fun i => u.val.count i),
    Multiset.sum_count_eq_card (fun a _ => mem_univ a)]
  exact u.property

private lemma recover (u v : Sym (Option α) r)
    (h : ∀ i, u.val.count (some i) = v.val.count (some i)) : u = v := by
  apply Subtype.ext
  apply Multiset.ext.mpr
  rintro (_|i)
  · have hu := counts u
    simp_rw [h] at hu
    have hv := counts v
    omega
  · exact h i

abbrev Input (α : Type) [Fintype α] [DecidableEq α] (r s : ℕ) :=
  Σ j : Fin (s+1), Σ T : ↥(powersetCard j.val (univ : Finset α)),
    Sym (Option {i : α // i ∉ T.val}) r × Sym (Option ↥T.val) (s-j.val)

abbrev Output (α : Type) [Fintype α] (r s : ℕ) :=
  {z : (α → ℕ) × (α → ℕ) //
    (∑ i, z.1 i) ≤ r ∧ (∑ i, z.2 i) ≤ s ∧ ∀ i, z.1 i = 0 ∨ z.2 i = 0}

private def encode (p : Input α r s) : Output α r s := by
  rcases p with ⟨j,T,u,v⟩
  have no (i : {i : α // i ∉ T.val}) : i.val ∉ T.val := i.property
  have yes (i : {i : α // i ∈ T.val}) : i.val ∈ T.val := i.property
  refine ⟨(fun i => if h : i ∈ T.val then 0 else u.val.count (some ⟨i,h⟩),
    fun i => if h : i ∈ T.val then v.val.count (some ⟨i,h⟩) + 1 else 0), ?_, ?_, ?_⟩
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T.val)]
    simp only [dif_pos (yes _), dif_neg (no _), sum_const_zero, zero_add]
    exact (Nat.le_add_left _ _).trans_eq (counts u)
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ T.val)]
    simp only [dif_pos (yes _), dif_neg (no _), sum_const_zero, add_zero, sum_add_distrib, sum_const, card_univ,
      smul_eq_mul, mul_one, Fintype.card_coe]
    rw [Subsingleton.elim (Subtype.fintype (fun i : α => i ∈ T.val)) (Finset.Subtype.fintype T.val)]
    change (∑ i : ↥T.val, v.val.count (some i)) + T.val.card ≤ s
    have hT := (mem_powersetCard.mp T.property).2
    have h := counts v
    have hj := j.isLt
    omega
  · intro i
    by_cases h : i ∈ T.val <;> simp [h]

private lemma support (p : Input α r s) (i : α) : (encode p).val.2 i ≠ 0 ↔ i ∈ p.2.1.val := by
  rcases p with ⟨j,T,u,v⟩
  by_cases h : i ∈ T.val <;> simp [encode,h]

private lemma inject : Function.Injective (encode (α:=α) (r:=r) (s:=s)) := by
  intro p q he
  have ht : p.2.1.val = q.2.1.val := by
    ext i
    rw [← support, ← support, he]
  rcases p with ⟨j,⟨T,hT⟩,u,v⟩
  rcases q with ⟨l,⟨S,hS⟩,w,z⟩
  change T = S at ht
  subst S
  have hj : j = l := Fin.ext ((mem_powersetCard.mp hT).2.symm.trans (mem_powersetCard.mp hS).2)
  subst l
  have hu : u = w := by
    apply recover
    rintro ⟨i, hi⟩
    simpa [encode,hi] using congrArg (fun t : Output α r s => t.val.1 i) he
  have hv : v = z := by
    apply recover
    rintro ⟨i, hi⟩
    simpa [encode,hi] using congrArg (fun t : Output α r s => t.val.2 i) he
  subst w
  subst z
  rfl

omit [DecidableEq α] in
private lemma finiteOut : Finite (Output α r s) := by
  let f := fun z : Output α r s => (fun i => (⟨z.val.1 i, Nat.lt_succ_of_le
      ((single_le_sum (f:=z.val.1) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans z.property.1)⟩ : Fin (r+1)),
    fun i => (⟨z.val.2 i, Nat.lt_succ_of_le
      ((single_le_sum (f:=z.val.2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans z.property.2.1)⟩ : Fin (s+1)))
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (Prod.ext (funext fun i => congrArg (fun t => (t.1 i).val) h)
    (funext fun i => congrArg (fun t => (t.2 i).val) h))

theorem total (α : Type) [Fintype α] (r s : ℕ) :
    (∑ j ∈ range (s+1), (Fintype.card α).choose j *
       ((Fintype.card α - j + r).choose r * s.choose j)) ≤ Nat.card (Output α r s) := by
  classical
  have : Finite (Output α r s) := finiteOut
  apply le_trans _ (Nat.card_le_card_of_injective encode inject)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.card_sigma]
  symm
  have hj : j.val ≤ s := by omega
  refine (sum_const_nat (m:=(Fintype.card α - j.val + r).choose r * s.choose j.val) ?_).trans ?_
  · intro T _
    have ht := (mem_powersetCard.mp T.property).2
    rw [Fintype.card_prod, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose,
      Fintype.card_option, Fintype.card_option, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, ht]
    rw [show Fintype.card α - j.val + 1 + r - 1 = Fintype.card α - j.val + r by omega,
      show j.val + 1 + (s - j.val) - 1 = s by omega, Nat.choose_symm hj]
  · simp

end DisjointBudget

theorem OMA.solution : OMA.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1.H1 :=
  DisjointBudget.total
