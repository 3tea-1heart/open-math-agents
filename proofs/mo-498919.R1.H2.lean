import OMAReductions.R_mo_498919_R1
import Mathlib

-- Step mo-498919.R1.H2
-- Credit: @SultanovIlnur
-- Every permutation is reversed by an involution that fixes its fixed points (reflect each
-- cycle). With two fixed points the reversing involution can be made even, which writes the
-- permutation as a product of two even involutions. Otherwise a double transposition first
-- creates two fixed points, which gives at most three involutions in A_n.

namespace OMA.AuxInvWidth

open Equiv Equiv.Perm

variable {α : Type} [DecidableEq α] [Fintype α]

/-- A reversing involution that fixes every fixed point. -/
def Rev (σ : Perm α) : Prop :=
  ∃ ρ : Perm α, ρ * ρ = 1 ∧ ρ * σ * ρ = σ⁻¹ ∧ ∀ x, σ x = x → ρ x = x

lemma zpow_key (c : Perm α) (a : α) (m k : ℤ) : (c ^ (m + k)) a = (c ^ m) ((c ^ k) a) := by
  rw [zpow_add, Perm.mul_apply]

lemma zpow_same {c : Perm α} {a : α} {i k : ℤ} (h : (c ^ i) a = (c ^ k) a) :
    (c ^ (-i)) a = (c ^ (-k)) a := by
  have h1 : (c ^ (-i + k)) a = a := by
    rw [zpow_key, ← h, ← zpow_key, neg_add_cancel, zpow_zero, Perm.one_apply]
  calc (c ^ (-i)) a = (c ^ (-k + (-i + k))) a := by rw [show -k + (-i + k) = -i by ring]
    _ = (c ^ (-k)) a := by rw [zpow_key, h1]

lemma rev_cycle {c : Perm α} (hc : c.IsCycle) : Rev c := by
  classical
  obtain ⟨a, ha, hsame⟩ := hc
  let f : α → α := fun x =>
    if hx : c x ≠ x then (c ^ (-(Classical.choose (hsame hx)))) a else x
  have hmem : ∀ k : ℤ, c ((c ^ k) a) ≠ (c ^ k) a := fun k =>
    mem_support.mp (zpow_apply_mem_support.mpr (mem_support.mpr ha))
  have fk : ∀ k : ℤ, f ((c ^ k) a) = (c ^ (-k)) a := by
    intro k
    simp only [f, dif_pos (hmem k)]
    exact zpow_same (Classical.choose_spec (hsame (hmem k)))
  have ffix : ∀ x, c x = x → f x = x := by
    intro x hx
    simp only [f, dif_neg (not_not.mpr hx)]
  have finv : Function.Involutive f := by
    intro x
    by_cases hx : c x = x
    · rw [ffix x hx, ffix x hx]
    · obtain ⟨k, rfl⟩ := hsame hx
      rw [fk, fk, neg_neg]
  have fconj : ∀ x, f (c (f x)) = c⁻¹ x := by
    intro x
    by_cases hx : c x = x
    · rw [ffix x hx, hx, ffix x hx, eq_comm, Perm.inv_eq_iff_eq, hx]
    · obtain ⟨k, rfl⟩ := hsame hx
      have e1 : c ((c ^ (-k)) a) = (c ^ (1 + -k)) a := by rw [zpow_key, zpow_one]
      have e2 : c⁻¹ ((c ^ k) a) = (c ^ (-1 + k)) a := by rw [zpow_key, zpow_neg_one]
      rw [fk, e1, fk, e2, show -(1 + -k) = -1 + k by ring]
  refine ⟨finv.toPerm f, ?_, ?_, ?_⟩
  · ext x
    exact finv x
  · ext x
    exact fconj x
  · exact ffix

lemma rev_mul {σ τ : Perm α} (hd : Disjoint σ τ) (h1 : Rev σ) (h2 : Rev τ) :
    Rev (σ * τ) := by
  obtain ⟨ρ, hρρ, hρσ, hρf⟩ := h1
  obtain ⟨μ, hμμ, hμτ, hμf⟩ := h2
  have d1 : Disjoint ρ μ := fun x => (hd x).imp (hρf x) (hμf x)
  have d2 : Disjoint ρ τ := fun x => (hd x).imp (hρf x) id
  have d3 : Disjoint σ μ := fun x => (hd x).imp id (hμf x)
  have c1 := d1.commute.eq
  have c2 := d2.commute.eq
  have c3 := d3.commute.eq
  refine ⟨ρ * μ, ?_, ?_, ?_⟩
  · calc ρ * μ * (ρ * μ) = ρ * (μ * ρ) * μ := by simp only [mul_assoc]
      _ = (ρ * ρ) * (μ * μ) := by rw [← c1]; simp only [mul_assoc]
      _ = 1 := by rw [hρρ, hμμ, one_mul]
  · calc ρ * μ * (σ * τ) * (ρ * μ) = ρ * (μ * σ) * (τ * ρ) * μ := by simp only [mul_assoc]
      _ = ρ * σ * (μ * ρ) * τ * μ := by rw [← c3, ← c2]; simp only [mul_assoc]
      _ = (ρ * σ * ρ) * (μ * τ * μ) := by rw [← c1]; simp only [mul_assoc]
      _ = (σ * τ)⁻¹ := by rw [hρσ, hμτ, mul_inv_rev]; exact hd.commute.inv_inv.eq
  · intro x hx
    have hx' : σ x = x ∧ τ x = x := by
      rcases hd x with h | h
      · refine ⟨h, σ.injective ?_⟩
        rw [← Perm.mul_apply, hx, h]
      · refine ⟨?_, h⟩
        rw [← h, ← Perm.mul_apply, hx, h]
    rw [Perm.mul_apply, hμf x hx'.2, hρf x hx'.1]

lemma rev_all (σ : Perm α) : Rev σ :=
  cycle_induction_on Rev σ ⟨1, by simp, by simp, fun _ _ => rfl⟩
    (fun _ h => rev_cycle h) (fun _ _ hd _ h1 h2 => rev_mul hd h1 h2)

lemma two_inv {σ : Perm α} (hs : sign σ = 1) {p r : α} (hpr : p ≠ r) (hp : σ p = p)
    (hr : σ r = r) :
    ∃ a b : Perm α, a * a = 1 ∧ b * b = 1 ∧ sign a = 1 ∧ sign b = 1 ∧ σ = a * b := by
  obtain ⟨ρ, hρρ, hρσ, hρf⟩ := rev_all σ
  have key : ∀ a : Perm α, a * a = 1 → a * σ * a = σ⁻¹ → sign a = 1 →
      ∃ a b : Perm α, a * a = 1 ∧ b * b = 1 ∧ sign a = 1 ∧ sign b = 1 ∧ σ = a * b := by
    intro a haa has hsa
    refine ⟨a, a * σ, haa, ?_, hsa, by rw [Perm.sign_mul, hsa, hs, one_mul], ?_⟩
    · calc a * σ * (a * σ) = (a * σ * a) * σ := by simp only [mul_assoc]
        _ = 1 := by rw [has, inv_mul_cancel]
    · calc σ = (a * a) * σ := by rw [haa, one_mul]
        _ = a * (a * σ) := by rw [mul_assoc]
  by_cases hsρ : sign ρ = 1
  · exact key ρ hρρ hρσ hsρ
  · have dw : Disjoint ρ (swap p r) := fun x => by
      by_cases hx : x = p ∨ x = r
      · left
        rcases hx with rfl | rfl
        exacts [hρf _ hp, hρf _ hr]
      · right
        push Not at hx
        exact swap_apply_of_ne_of_ne hx.1 hx.2
    have dw' : Disjoint σ (swap p r) := fun x => by
      by_cases hx : x = p ∨ x = r
      · left
        rcases hx with rfl | rfl
        exacts [hp, hr]
      · right
        push Not at hx
        exact swap_apply_of_ne_of_ne hx.1 hx.2
    have cw := dw.commute.eq
    have cw' := dw'.commute.eq
    have hww : swap p r * swap p r = 1 := swap_mul_self p r
    apply key (ρ * swap p r)
    · calc ρ * swap p r * (ρ * swap p r) = ρ * (swap p r * ρ) * swap p r := by
            simp only [mul_assoc]
        _ = (ρ * ρ) * (swap p r * swap p r) := by rw [← cw]; simp only [mul_assoc]
        _ = 1 := by rw [hρρ, hww, one_mul]
    · calc ρ * swap p r * σ * (ρ * swap p r) = ρ * (swap p r * σ) * ρ * swap p r := by
            simp only [mul_assoc]
        _ = ρ * σ * (swap p r * ρ) * swap p r := by rw [← cw']; simp only [mul_assoc]
        _ = (ρ * σ * ρ) * (swap p r * swap p r) := by rw [← cw]; simp only [mul_assoc]
        _ = σ⁻¹ := by rw [hρσ, hww, mul_one]
    · rw [Perm.sign_mul, sign_swap hpr]
      rcases Int.units_eq_one_or (sign ρ) with h | h
      · exact absurd h hsρ
      · rw [h]
        rfl

lemma ord2 {G : Type} [Group G] {a : G} (h : a * a = 1) (h1 : a ≠ 1) : orderOf a = 2 :=
  orderOf_eq_prime (by rw [sq]; exact h) h1

lemma width2 {G : Type} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    ∃ l : List G, l.length ≤ 2 ∧ (∀ x ∈ l, orderOf x = 2) ∧ l.prod = a * b := by
  by_cases h1 : a = 1
  · by_cases h2 : b = 1
    · exact ⟨[], by simp, by simp, by simp [h1, h2]⟩
    · exact ⟨[b], by simp, by simpa using ord2 hb h2, by simp [h1]⟩
  · by_cases h2 : b = 1
    · exact ⟨[a], by simp, by simpa using ord2 ha h1, by simp [h2]⟩
    · refine ⟨[a, b], by simp, ?_, by simp⟩
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [ord2 ha h1, ord2 hb h2]

lemma width3 {G : Type} [Group G] {x a b : G} (hx : x * x = 1) (ha : a * a = 1)
    (hb : b * b = 1) :
    ∃ l : List G, l.length ≤ 3 ∧ (∀ y ∈ l, orderOf y = 2) ∧ l.prod = x * (a * b) := by
  obtain ⟨l, hl, ho, hp⟩ := width2 ha hb
  by_cases h1 : x = 1
  · exact ⟨l, by omega, ho, by rw [hp, h1, one_mul]⟩
  · refine ⟨x :: l, by simp only [List.length_cons]; omega, ?_, by rw [List.prod_cons, hp]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    exacts [ord2 hx h1, ho y hy]

end OMA.AuxInvWidth

open Equiv Equiv.Perm OMA.AuxInvWidth in
theorem OMA.solution : OMA.R_mo_498919_R1.H2 := by
  intro n hn g
  obtain ⟨σ, hσ⟩ := g
  have hs : sign σ = 1 := mem_alternatingGroup.mp hσ
  have lift : ∀ a : Perm (Fin n), a * a = 1 → sign a = 1 →
      ∃ A : alternatingGroup (Fin n), A * A = 1 ∧ (A : Perm (Fin n)) = a := fun a haa hsa =>
    ⟨⟨a, mem_alternatingGroup.mpr hsa⟩, Subtype.ext haa, rfl⟩
  by_cases hfix : ∃ p r : Fin n, p ≠ r ∧ σ p = p ∧ σ r = r
  · obtain ⟨p, r, hpr, hp, hr⟩ := hfix
    obtain ⟨a, b, haa, hbb, hsa, hsb, he⟩ := two_inv hs hpr hp hr
    obtain ⟨A, hA, rfl⟩ := lift a haa hsa
    obtain ⟨B, hB, rfl⟩ := lift b hbb hsb
    obtain ⟨l, hl, ho, hprod⟩ := width2 hA hB
    exact ⟨l, by omega, ho, by rw [hprod]; exact Subtype.ext he.symm⟩
  · push Not at hfix
    have h5 : ∀ S : Finset (Fin n), S.card ≤ 3 → ∃ r, r ∉ S ∧ σ r ≠ r := by
      intro S hS
      have hc : 1 < Sᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc
      by_cases hu' : σ u = u
      · exact ⟨v, Finset.mem_compl.mp hv, hfix u v huv hu'⟩
      · exact ⟨u, Finset.mem_compl.mp hu, hu'⟩
    obtain ⟨p, -, hp⟩ := h5 ∅ (by simp)
    obtain ⟨r, hrS, hr⟩ := h5 {p, σ p, σ⁻¹ p} Finset.card_le_three
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrS
    obtain ⟨hrp, hrq, hrp'⟩ := hrS
    have hpq : p ≠ σ p := fun h => hp h.symm
    have hsp : σ r ≠ p := fun h => hrp' (eq_inv_iff_eq.mpr h)
    have hsq : σ r ≠ σ p := fun h => hrp (σ.injective h)
    have hrs : r ≠ σ r := fun h => hr h.symm
    have dx : Disjoint (swap p (σ p)) (swap r (σ r)) := fun y => by
      by_cases hy : y = p ∨ y = σ p
      · right
        rcases hy with rfl | rfl
        · exact swap_apply_of_ne_of_ne (Ne.symm hrp) (Ne.symm hsp)
        · exact swap_apply_of_ne_of_ne (Ne.symm hrq) (Ne.symm hsq)
      · left
        push Not at hy
        exact swap_apply_of_ne_of_ne hy.1 hy.2
    have cx := dx.commute.eq
    have hxx : swap p (σ p) * swap r (σ r) * (swap p (σ p) * swap r (σ r)) = 1 := by
      calc swap p (σ p) * swap r (σ r) * (swap p (σ p) * swap r (σ r))
          = swap p (σ p) * (swap r (σ r) * swap p (σ p)) * swap r (σ r) := by
            simp only [mul_assoc]
        _ = (swap p (σ p) * swap p (σ p)) * (swap r (σ r) * swap r (σ r)) := by
            rw [← cx]; simp only [mul_assoc]
        _ = 1 := by rw [swap_mul_self, swap_mul_self, one_mul]
    have hsx : sign (swap p (σ p) * swap r (σ r)) = 1 := by
      rw [Perm.sign_mul, sign_swap hpq, sign_swap hrs]
      rfl
    have hhp : (swap p (σ p) * swap r (σ r) * σ) p = p := by
      rw [Perm.mul_apply, Perm.mul_apply,
        swap_apply_of_ne_of_ne (Ne.symm hrq) (Ne.symm hsq), swap_apply_right]
    have hhr : (swap p (σ p) * swap r (σ r) * σ) r = r := by
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right,
        swap_apply_of_ne_of_ne hrp hrq]
    have hsh : sign (swap p (σ p) * swap r (σ r) * σ) = 1 := by
      rw [Perm.sign_mul, hsx, hs, one_mul]
    obtain ⟨a, b, haa, hbb, hsa, hsb, he⟩ := two_inv hsh (Ne.symm hrp) hhp hhr
    obtain ⟨X, hX, hXe⟩ := lift _ hxx hsx
    obtain ⟨A, hA, rfl⟩ := lift a haa hsa
    obtain ⟨B, hB, rfl⟩ := lift b hbb hsb
    obtain ⟨l, hl, ho, hprod⟩ := width3 hX hA hB
    refine ⟨l, hl, ho, ?_⟩
    rw [hprod]
    apply Subtype.ext
    show (X : Perm (Fin n)) * ((A : Perm (Fin n)) * B) = σ
    rw [← he, hXe, ← mul_assoc, hxx, one_mul]
