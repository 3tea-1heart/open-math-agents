import OMAReductions.R_mo_314068_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_314068_R2_H1

private theorem inversion_even_powers {X : Type} [Group X] {a b : X}
    (h : a * b = b⁻¹ * a) (k : ℕ) : a ^ (2 * k) * b = b * a ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : a * b⁻¹ = b * a := by
      calc
        a * b⁻¹ = b * (b⁻¹ * a) * b⁻¹ := by group
        _ = b * (a * b) * b⁻¹ := by rw [← h]
        _ = b * a := by group
    have square : a ^ 2 * b = b * a ^ 2 := by
      rw [pow_two, mul_assoc, h, ← mul_assoc, hh, mul_assoc]
    rw [Nat.mul_succ, pow_add]
    calc
      a ^ (2 * k) * a ^ 2 * b = a ^ (2 * k) * (a ^ 2 * b) := by rw [mul_assoc]
      _ = b * (a ^ (2 * k) * a ^ 2) := by rw [square, ← mul_assoc, ih, mul_assoc]

theorem odd_inversion {X : Type} [Group X] [Fintype X]
    (odd : Odd (Fintype.card X)) {a b : X} (h : a * b = b⁻¹ * a) : b = 1 := by
  have oa := Odd.of_dvd_nat odd (orderOf_dvd_card (x := a))
  obtain ⟨k, k_eq⟩ := oa
  have ha : a ^ (2 * k) * a = 1 := by
    rw [← pow_succ, ← k_eq, pow_orderOf_eq_one]
  have hca := inversion_even_powers h k
  have hbi : b⁻¹ * a ^ (2 * k) = a ^ (2 * k) * b⁻¹ :=
    (show Commute (a ^ (2 * k)) b from hca).inv_right.eq.symm
  have bi : b = b⁻¹ := calc
    b = (a ^ (2 * k) * a) * b := by rw [ha, one_mul]
    _ = a ^ (2 * k) * (a * b) := by rw [mul_assoc]
    _ = b⁻¹ * (a ^ (2 * k) * a) := by rw [h, ← mul_assoc, ← hbi, mul_assoc]
    _ = b⁻¹ := by rw [ha, mul_one]
  have o2 : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one (by calc
    b ^ 2 = b⁻¹ * b := by rw [pow_two, ← bi]
    _ = 1 := inv_mul_cancel b)
  have ob := Odd.of_dvd_nat odd (orderOf_dvd_card (x := b))
  exact orderOf_eq_one_iff.mp (by
    obtain ⟨d, hd⟩ := ob
    have p := orderOf_pos b
    have hl : orderOf b ≤ 2 := Nat.le_of_dvd (by decide) o2
    omega)

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

private theorem no_self_inverse {X : Type} [Group X] [Fintype X]
    (odd : Odd (Fintype.card X)) {a : X} (h : a = a⁻¹) : a = 1 :=
  odd_inversion odd (a := 1) (by simpa using h)

private theorem odd_square_injective {X : Type} [Group X] [Fintype X]
    (odd : Odd (Fintype.card X)) : Function.Injective (fun a : X => a * a) := by
  intro a b eq
  change a * a = b * b at eq
  have rel : a * b⁻¹ = a⁻¹ * b := by
    calc
      a * b⁻¹ = a⁻¹ * (a * a) * b⁻¹ := by group
      _ = a⁻¹ * b := by rw [eq]; group
  have conjugates : b * (a * b⁻¹) = (a * b⁻¹)⁻¹ * b := by
    calc
      b * (a * b⁻¹) = b * (a⁻¹ * b) := congrArg (b * ·) rel
      _ = (a * b⁻¹)⁻¹ * b := by group
  exact mul_inv_eq_one.mp (odd_inversion odd conjugates)

private def hue {X : Type} [Group X] [DecidableEq X] (a b : X) : Finset X :=
  {b / a, a / b}

private theorem hue_eq_iff {X : Type} [Group X] [DecidableEq X] {a b c d : X} :
    hue a b = hue c d ↔ b / a = d / c ∨ b / a = c / d := by
  unfold hue
  constructor
  · intro h
    have hx : b / a ∈ ({d / c, c / d} : Finset X) := by rw [← h]; simp
    simpa using hx
  · intro h
    have inv_div (x y : X) : (x / y)⁻¹ = y / x := by simp [div_eq_mul_inv]
    rcases h with h | h
    · have ih := congrArg Inv.inv h
      simp only [inv_div] at ih
      simp only [h, ih]
    · have ih := congrArg Inv.inv h
      simp only [inv_div] at ih
      simp only [h, ih]
      exact Finset.pair_comm _ _

private theorem two_matching {X : Type} [Group X] [Fintype X] [DecidableEq X]
    (odd : Odd (Fintype.card X)) {a b c : X}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (h₁ : hue 1 a = hue b c) (h₂ : hue 1 b = hue a c) :
    Commute a b ∧ c = a * b := by
  rw [hue_eq_iff] at h₁ h₂
  simp only [div_one] at h₁ h₂
  have orient {x y z : X} (h : x = y / z) : y = x * z := by
    rw [h, div_mul_cancel]
  have orientInv {x y z : X} (h : x = z / y) : y = x⁻¹ * z := by
    apply orient
    simpa [div_eq_mul_inv] using congrArg Inv.inv h
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact ⟨(orient h₁).symm.trans (orient h₂), orient h₁⟩
  · have eq : a * b = b⁻¹ * a := (orient h₁).symm.trans (orientInv h₂)
    exact (hb (odd_inversion odd eq)).elim
  · have eq : b * a = a⁻¹ * b := (orient h₂).symm.trans (orientInv h₁)
    exact (ha (odd_inversion odd eq)).elim
  · have eq : a⁻¹ * b = b⁻¹ * a := (orientInv h₁).symm.trans (orientInv h₂)
    have invEq : a⁻¹ * b = (a⁻¹ * b)⁻¹ := by simpa using eq
    have same : a⁻¹ * b = 1 := no_self_inverse odd invEq
    exact (hab (inv_mul_eq_one.mp same)).elim

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

abbrev Vertex := Fin 4
abbrev Edge := Fin 6

def endpoints (e : Edge) : Vertex × Vertex :=
  (![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] : Edge → Vertex × Vertex) e

def edgeNum (i j : Vertex) : Edge :=
  if i = 0 then
    if j = 1 then 0 else if j = 2 then 1 else 2
  else if i = 1 then
    if j = 2 then 3 else 4
  else 5

def permEdge (p : Equiv.Perm Vertex) (e : Edge) : Edge :=
  let (i,j) := endpoints e
  if p i < p j then edgeNum (p i) (p j) else edgeNum (p j) (p i)

def mult {A : Type} [DecidableEq A] (c : Edge → A) (e : Edge) : ℕ :=
  (Finset.univ.filter (fun f => c f = c e)).card

def hasMult {A : Type} [DecidableEq A] (c : Edge → A) (r : ℕ) : ℕ :=
  if ∃ e, mult c e = r then 1 else 0

def pairing {A : Type} [DecidableEq A] (c : Edge → A) (i j : Edge) : ℕ :=
  if c i = c j then 1 else 0

-- The patterns are two matching pairs, two wedges on a square, a matching and a
-- wedge, two wedges on a triangle with an extra edge, and two complementary paths.
def matchingMatching {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 5 * pairing c 1 4

def wedgeSquare {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 1 * pairing c 4 5

def matchingWedge {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 1 * pairing c 2 3

def wedgeTriangle {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 1 * pairing c 3 4

def triangle {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 1 * pairing c 1 3

def path {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  pairing c 0 3 * pairing c 3 5

def twoPaths {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  path c * (pairing c 1 2 * pairing c 2 4)

def relabel (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) (e : Fin 6) :
    Edge → Edge :=
  ![0, a.castLE (by decide), b.castLE (by decide), c.castLE (by decide),
    d.castLE (by decide), e]

def patternBounds {A : Type} [DecidableEq A] (c : Edge → A) : Prop :=
  ∀ p : Equiv.Perm Vertex,
    let w := c ∘ permEdge p
    (triangle w = 1 → pairing w 2 4 = 0 ∧ pairing w 2 5 = 0 ∧ pairing w 4 5 = 0) ∧
    (path w = 1 → pairing w 1 4 = 1) ∧
    pairing w 0 1 * pairing w 1 2 = 0 ∧ path w * pairing w 0 2 = 0

instance {A : Type} [DecidableEq A] (c : Edge → A) : Decidable (patternBounds c) :=
  inferInstanceAs (Decidable (∀ _p : Equiv.Perm Vertex, _))

def leftPair {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  3 * matchingMatching c + 6 * wedgeSquare c + 12 * matchingWedge c +
    24 * wedgeTriangle c + 12 * triangle c

def rightPair {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  3 * pairing c 0 5 + 12 * pairing c 0 1 + 12 * twoPaths c

def tripleWeight {A : Type} [DecidableEq A] (c : Edge → A) : ℕ :=
  4 * triangle c + 12 * path c

def patternEquations {A : Type} [DecidableEq A] (c : Edge → A) : Prop :=
  let w (p : Equiv.Perm Vertex) := c ∘ permEdge p
  ((24 * (hasMult c 1 + hasMult c 2) + ∑ p, leftPair (w p)) =
    (24 + ∑ p, rightPair (w p))) ∧
  ((24 * hasMult c 3 + ∑ p, 6 * twoPaths (w p)) = ∑ p, tripleWeight (w p))

instance {A : Type} [DecidableEq A] (c : Edge → A) : Decidable (patternEquations c) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallCertificateZero (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) :
    patternBounds (relabel a b c d 0) → patternEquations (relabel a b c d 0) := by
  fin_cases a <;> revert b c d <;> decide +kernel


private def rank {A : Type} [DecidableEq A] (c : Edge → A) (e : Edge) : Edge :=
  (Finset.univ.filter (fun f => c f = c e)).min' ⟨e, by simp⟩

private theorem rank_eq {A : Type} [DecidableEq A] (c : Edge → A) (i j : Edge) :
    rank c i = rank c j ↔ c i = c j := by
  constructor
  · intro h
    have hi : c (rank c i) = c i :=
      (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun f : Edge => c f = c i)) _)).2
    have hj : c (rank c j) = c j :=
      (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun f : Edge => c f = c j)) _)).2
    exact hi.symm.trans (h ▸ hj)
  · intro h
    unfold rank
    simp only [h]

private def rankAt {A : Type} [DecidableEq A] (c : Edge → A) (i : Edge) :
    Fin (i.val + 1) :=
  ⟨(rank c i).val, Nat.lt_succ_of_le (Finset.min'_le _ i (by simp))⟩

private theorem rank_encode {A : Type} [DecidableEq A] (c : Edge → A) :
    rank c = relabel (rankAt c 1) (rankAt c 2) (rankAt c 3) (rankAt c 4) (rankAt c 5) := by
  funext i
  fin_cases i
  · apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (rankAt c 0).isLt)
  all_goals rfl

private theorem bounds_rank {A : Type} [DecidableEq A] {c : Edge → A} :
    patternBounds (rank c) ↔ patternBounds c := by
  unfold patternBounds triangle path pairing
  simp_rw [Function.comp_apply, rank_eq]

private theorem equations_rank {A : Type} [DecidableEq A] {c : Edge → A} :
    patternEquations (rank c) ↔ patternEquations c := by
  unfold patternEquations leftPair rightPair tripleWeight wedgeSquare wedgeTriangle
    matchingMatching matchingWedge twoPaths path triangle hasMult mult pairing
  simp_rw [Function.comp_apply, rank_eq]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallCertificateRest (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) (e : Fin 6)
    (he : e ≠ 0) :
    patternBounds (relabel a b c d e) → patternEquations (relabel a b c d e) := by
  fin_cases e
  · exact (he rfl).elim
  all_goals
    fin_cases a <;> revert b c d <;> decide +kernel

theorem pointwise {A : Type} [DecidableEq A] {c : Edge → A} (hc : patternBounds c) :
    patternEquations c := by
  apply equations_rank.mp
  have h := bounds_rank.mpr hc
  rw [rank_encode (c := c)] at h ⊢
  by_cases eq : rankAt c 5 = 0
  · rw [eq] at h ⊢
    exact smallCertificateZero _ _ _ _ h
  · exact smallCertificateRest _ _ _ _ _ eq h

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private theorem hue_comm (x y : X) : hue x y = hue y x := Finset.pair_comm _ _

private theorem hue_right (x y z : X) : hue (x * z) (y * z) = hue x y := by
  simp only [hue, div_eq_mul_inv]
  congr 1 <;> group

private def groupColor (v : Vertex → X) (e : Edge) : Finset X :=
  hue (v (endpoints e).1) (v (endpoints e).2)

private theorem endpoints_lt (e : Edge) : (endpoints e).1 < (endpoints e).2 := by
  fin_cases e <;> decide

private theorem endpoints_edgeNum (i j : Vertex) (h : i < j) :
    endpoints (edgeNum i j) = (i,j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim ((by decide : ¬ _ ) h))

private theorem perm_colors (v : Vertex → X) (p : Equiv.Perm Vertex) :
    groupColor (v ∘ p) = groupColor v ∘ permEdge p := by
  funext e
  let i := p (endpoints e).1
  let j := p (endpoints e).2
  have ne : i ≠ j := fun eq => (endpoints_lt e).ne (p.injective eq)
  change hue (v i) (v j) =
    groupColor v (if i < j then edgeNum i j else edgeNum j i)
  by_cases lt : i < j
  · rw [if_pos lt, groupColor, endpoints_edgeNum _ _ lt]
  · rw [if_neg lt, groupColor, endpoints_edgeNum _ _ (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)]
    exact hue_comm _ _

private def baseAt (v : Vertex → X) (i : Vertex) : Vertex → X :=
  fun j => v j / v i

private theorem baseAt_injective {v : Vertex → X} (hv : Function.Injective v) (i : Vertex) :
    Function.Injective (baseAt v i) := fun _ _ h => hv (div_left_injective h)

private theorem baseAt_color (v : Vertex → X) (i : Vertex) :
    groupColor (baseAt v i) = groupColor v := by
  funext e
  simpa only [groupColor, baseAt, div_eq_mul_inv] using
    hue_right (v (endpoints e).1) (v (endpoints e).2) (v i)⁻¹

private theorem hue_from_one {a b : X} :
    hue 1 a = hue 1 b ↔ a = b ∨ a = b⁻¹ := by simp [hue_eq_iff]

private theorem hue_from_two {a b c : X} :
    hue 1 a = hue b c ↔ c = a * b ∨ c = a⁻¹ * b := by
  rw [hue_eq_iff]
  simp only [div_one]
  constructor
  · rintro (h | h)
    · left
      rw [h, div_mul_cancel]
    · right
      rw [h]
      simp [div_eq_mul_inv, mul_assoc]
  · rintro (rfl | rfl)
    · left
      simp
    · right
      simp [div_eq_mul_inv, mul_assoc]

private theorem triangle_algebra {a b : X} (ha : a ≠ 1) (hab : a ≠ b)
    (h₁ : hue 1 a = hue 1 b) (h₂ : hue 1 a = hue a b) :
    b = a⁻¹ ∧ orderOf a = 3 := by
  have hb : b = a⁻¹ := by simpa using (congrArg Inv.inv ((hue_from_one.mp h₁).resolve_left hab)).symm
  have h := (hue_from_two.mp h₂).resolve_right (by simpa [hb] using ha)
  refine ⟨hb, ?_⟩
  have ho : a ^ 3 = 1 := calc
    a ^ 3 = a * (a * a) := by simp [pow_succ, mul_assoc]
    _ = 1 := by rw [← h, hb]; exact mul_inv_cancel a
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one ho)
    |>.resolve_left (mt orderOf_eq_one_iff.mp ha)

private theorem no_three_star {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : hue 1 a = hue 1 b) (h₂ : hue 1 a = hue 1 c) : False := by
  have hb := (hue_from_one.mp h₁).resolve_left hab
  have hc := (hue_from_one.mp h₂).resolve_left hac
  exact hbc (inv_injective (hb.symm.trans hc))

private theorem no_four_cycle (odd : Odd (Fintype.card X)) {a b c : X}
    (ha : a ≠ 1) (hca : c ≠ a) (hb : b ≠ 1) (hbc : b ≠ c) (hab : a ≠ b)
    (h₁ : hue 1 a = hue a b) (h₂ : hue 1 a = hue b c) (h₃ : hue 1 a = hue 1 c) :
    False := by
  have hba := (hue_from_two.mp h₁).resolve_right (by simpa using hb)
  have hc : c = a⁻¹ := by
    simpa using (congrArg Inv.inv ((hue_from_one.mp h₃).resolve_left hca.symm)).symm
  rcases hue_from_two.mp h₂ with h | h
  · apply ha
    have pow₄ : a ^ 4 = 1 := calc
      a ^ 4 = a * (a * b) := by simp [hba, pow_succ, mul_assoc]
      _ = 1 := by rw [← h, hc]; exact mul_inv_cancel a
    have odd_a := Odd.of_dvd_nat odd (orderOf_dvd_card (x := a))
    have hd := orderOf_dvd_of_pow_eq_one pow₄
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    obtain ⟨k, hk⟩ := odd_a
    have pos := orderOf_pos a
    have ord : orderOf a = 1 ∨ orderOf a = 3 := by omega
    rcases ord with h | h
    · exact orderOf_eq_one_iff.mp h
    · rw [h] at hd
      exact (by decide : ¬ 3 ∣ 4) hd |>.elim
  · exact hca (by rw [h, hba]; group)

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private abbrev Tail (X : Type) [Group X] :=
  {p : X × X × X // p.1 ≠ 1 ∧ p.2.1 ≠ 1 ∧ p.2.2 ≠ 1 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

private noncomputable instance : Fintype (Tail X) := Fintype.ofFinite _

private def tupleOf (a b c : X) : Vertex → X := ![1,a,b,c]

private theorem injective_tupleOf {a b c : X} :
    Function.Injective (tupleOf a b c) ↔
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro h
    exact ⟨fun e => (by decide : (1 : Vertex) ≠ 0) (h e),
      fun e => (by decide : (2 : Vertex) ≠ 0) (h e),
      fun e => (by decide : (3 : Vertex) ≠ 0) (h e),
      fun e => (by decide : (1 : Vertex) ≠ 2) (h e),
      fun e => (by decide : (1 : Vertex) ≠ 3) (h e),
      fun e => (by decide : (2 : Vertex) ≠ 3) (h e)⟩
  · rintro ⟨ha,hb,hc,hab,hac,hbc⟩ i j h
    fin_cases i <;> fin_cases j <;> simp_all [tupleOf]

private def baseTuple (p : Tail X) : Vertex → X := tupleOf p.1.1 p.1.2.1 p.1.2.2

private theorem tuple_eq_baseAt (v : Vertex ↪ X) :
    tupleOf (baseAt v 0 1) (baseAt v 0 2) (baseAt v 0 3) = baseAt v 0 := by
  funext i
  fin_cases i <;> simp [tupleOf, baseAt]

private def normalization : (Vertex ↪ X) ≃ X × Tail X where
  toFun v := ⟨v 0, ⟨⟨baseAt v 0 1, baseAt v 0 2, baseAt v 0 3⟩,
    injective_tupleOf.mp (by rw [tuple_eq_baseAt]; exact baseAt_injective v.injective 0)⟩⟩
  invFun x := ⟨fun i => baseTuple x.2 i * x.1,
    fun _ _ h => injective_tupleOf.mpr x.2.2 (mul_right_cancel h)⟩
  left_inv v := by
    ext i
    change tupleOf (baseAt v 0 1) (baseAt v 0 2) (baseAt v 0 3) i * v 0 = v i
    rw [tuple_eq_baseAt]
    exact div_mul_cancel _ _
  right_inv := by
    rintro ⟨x,⟨⟨a,b,c⟩,h⟩⟩
    apply Prod.ext
    · simp [baseTuple, tupleOf]
    · apply Subtype.ext
      simp [baseTuple, tupleOf, baseAt, div_eq_mul_inv]

private noncomputable def wsum (P : (Edge → Finset X) → ℕ) : ℕ :=
  ∑ v : Vertex ↪ X, P (groupColor v)

private theorem wsum_normalize (P : (Edge → Finset X) → ℕ) :
    wsum P = Fintype.card X * ∑ p : Tail X, P (groupColor (baseTuple p)) := by
  classical
  unfold wsum
  calc
    _ = ∑ z : X × Tail X, P (groupColor (normalization.symm z : Vertex ↪ X)) :=
      Fintype.sum_equiv normalization _ _ (by simp)
    _ = ∑ z : X × Tail X, P (groupColor (baseTuple z.2)) := by
      apply Finset.sum_congr rfl
      intro z hz
      congr 1
      funext e
      exact hue_right _ _ _
    _ = _ := by rw [Fintype.sum_prod_type]; simp [Nat.mul_comm]

private theorem perm_wsum (P : (Edge → Finset X) → ℕ) (p : Equiv.Perm Vertex) :
    (∑ v : Vertex ↪ X, P (groupColor v ∘ permEdge p)) = wsum P := by
  unfold wsum
  let E : (Vertex ↪ X) ≃ (Vertex ↪ X) := Equiv.embeddingCongr p.symm (Equiv.refl _)
  apply Fintype.sum_equiv E
  intro v
  rw [← perm_colors]
  rfl

private theorem wsum_add (P Q : (Edge → Finset X) → ℕ) :
    wsum (fun c => P c + Q c) = wsum P + wsum Q := Finset.sum_add_distrib

private theorem wsum_mul (P : (Edge → Finset X) → ℕ) (k : ℕ) :
    wsum (fun c => k * P c) = k * wsum P := (Finset.mul_sum _ _ _).symm

private theorem wsum_pointwise (h : ∀ v : Vertex ↪ X, patternBounds (groupColor v)) :
    (wsum (fun c : Edge → Finset X => hasMult c 1) +
     wsum (fun c : Edge → Finset X => hasMult c 2) +
     wsum (leftPair (A := Finset X)) =
     Fintype.card (Vertex ↪ X) + wsum (rightPair (A := Finset X))) ∧
    (wsum (fun c : Edge → Finset X => hasMult c 3) +
     6 * wsum (twoPaths (A := Finset X)) = wsum (tripleWeight (A := Finset X))) := by
  classical
  have sum_perm (P : (Edge → Finset X) → ℕ) :
      (∑ v : Vertex ↪ X, ∑ p : Equiv.Perm Vertex, P (groupColor v ∘ permEdge p)) =
        24 * wsum P := by
    rw [Finset.sum_comm]
    simp_rw [perm_wsum]
    simp [Fintype.card_perm, Nat.factorial, Nat.mul_comm]
  constructor
  · have eq := Finset.sum_congr (show (Finset.univ : Finset (Vertex ↪ X)) = Finset.univ from rfl)
      (fun v hv => (pointwise (h v)).1)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_perm, Finset.sum_const,
      Finset.card_univ, Nat.nsmul_eq_mul] at eq
    change 24 * (wsum (fun c : Edge → Finset X => hasMult c 1) +
        wsum (fun c : Edge → Finset X => hasMult c 2)) +
        24 * wsum (leftPair (A := Finset X)) =
        Fintype.card (Vertex ↪ X) * 24 + 24 * wsum (rightPair (A := Finset X)) at eq
    omega
  · have eq := Finset.sum_congr (show (Finset.univ : Finset (Vertex ↪ X)) = Finset.univ from rfl)
      (fun v hv => (pointwise (h v)).2)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_perm, wsum_mul] at eq
    change 24 * wsum (fun c : Edge → Finset X => hasMult c 3) +
      6 * (24 * wsum (twoPaths (A := Finset X))) =
      24 * wsum (tripleWeight (A := Finset X)) at eq
    omega

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private theorem pairing_one {A : Type} [DecidableEq A] {c : Edge → A} {i j : Edge} :
    pairing c i j = 1 ↔ c i = c j := by simp [pairing]

private theorem pairing_zero {A : Type} [DecidableEq A] {c : Edge → A} {i j : Edge} :
    pairing c i j = 0 ↔ c i ≠ c j := by simp [pairing]

private theorem prod_one (a b : ℕ) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have ha : a = 1 := Nat.dvd_one.mp ⟨b, h.symm⟩
    exact ⟨ha, by simpa [ha] using h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem spoke_eq' {x y z : X} (hxy : x ≠ y) (h : hue x z = hue y z) :
    (z / x) * (z / x) = y / x := by
  rcases hue_eq_iff.mp h with he | he
  · exact (hxy (div_right_injective he)).elim
  · calc
      (z / x) * (z / x) = (y / z) * (z / x) := congrArg (· * (z / x)) he
      _ = y / x := by simp [div_eq_mul_inv, mul_assoc]

private theorem path_algebra {a b c : X} (hb : b ≠ 1) (hac : a ≠ c)
    (h₁ : hue 1 a = hue a b) (h₂ : hue 1 a = hue b c) :
    b = a ^ 2 ∧ c = a ^ 3 := by
  have b_eq : b = a * a := (hue_from_two.mp h₁).resolve_right (by simpa using hb)
  refine ⟨b_eq.trans (pow_two a).symm, ?_⟩
  rcases hue_from_two.mp h₂ with h | h
  · rw [h, b_eq]
    simp [pow_succ, mul_assoc]
  · exact (hac (by rw [h, b_eq]; group)).elim

private theorem groupBounds_local (odd : Odd (Fintype.card X)) (p : Tail X) :
    let w := groupColor (baseTuple p)
    (triangle w = 1 → pairing w 2 4 = 0 ∧ pairing w 2 5 = 0 ∧ pairing w 4 5 = 0) ∧
    (path w = 1 → pairing w 1 4 = 1) ∧
    pairing w 0 1 * pairing w 1 2 = 0 ∧ path w * pairing w 0 2 = 0 := by
  rcases p with ⟨⟨a,b,c⟩,ha,hb,hc,hab,hac,hbc⟩
  dsimp at ha hb hc hab hac hbc
  dsimp only
  constructor
  · unfold triangle
    simp only [prod_one, pairing_one, pairing_zero]
    change (hue 1 a = hue 1 b ∧ hue 1 b = hue a b) →
      hue 1 c ≠ hue a c ∧ hue 1 c ≠ hue b c ∧ hue a c ≠ hue b c
    rintro ⟨h₁,h₂⟩
    obtain ⟨rfl, ho⟩ := triangle_algebra ha hab h₁ (h₁.trans h₂)
    have cube : a ^ 3 = 1 := by rw [← ho, pow_orderOf_eq_one]
    have sq : a * a = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [← pow_two, ← pow_succ, cube, inv_mul_cancel]
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have eq := spoke_eq' (Ne.symm ha) he
      have other : a⁻¹ * a⁻¹ = a := by
        rw [← mul_inv_rev, sq, inv_inv]
      have eq := odd_square_injective odd (by simpa [other] using eq :
        c * c = a⁻¹ * a⁻¹)
      exact hbc eq.symm
    · intro he
      have eq := spoke_eq' (Ne.symm hb) he
      have eq := odd_square_injective odd (by simpa [sq] using eq : c * c = a * a)
      exact hac eq.symm
    · intro he
      have eq := spoke_eq' hab he
      have same : c / a = a⁻¹ := odd_square_injective odd (by
        simpa [div_eq_mul_inv] using eq)
      exact hc (by rw [← div_mul_cancel c a, same, inv_mul_cancel])
  · constructor
    · unfold path
      simp only [prod_one, pairing_one]
      change (hue 1 a = hue a b ∧ hue a b = hue b c) → hue 1 b = hue a c
      rintro ⟨h₁,h₂⟩
      obtain ⟨rfl,rfl⟩ := path_algebra hb hac h₁ (h₁.trans h₂)
      apply hue_from_two.mpr
      left
      simp [pow_succ, mul_assoc]
    · constructor
      · rw [Nat.mul_eq_zero]
        by_cases h : pairing (groupColor (baseTuple ⟨(a,b,c),ha,hb,hc,hab,hac,hbc⟩)) 0 1 = 0
        · exact Or.inl h
        · right
          apply pairing_zero.mpr
          intro h₂
          have h₁ : hue 1 a = hue 1 b := by
            by_contra hn
            exact h (pairing_zero.mpr hn)
          exact no_three_star hab hac hbc h₁ (h₁.trans h₂)
      · rw [Nat.mul_eq_zero]
        by_cases h : path (groupColor (baseTuple ⟨(a,b,c),ha,hb,hc,hab,hac,hbc⟩)) = 0
        · exact Or.inl h
        · right
          apply pairing_zero.mpr
          intro h₃
          have hp : path (groupColor (baseTuple ⟨(a,b,c),ha,hb,hc,hab,hac,hbc⟩)) = 1 := by
            unfold path at *
            rw [prod_one, pairing_one, pairing_one]
            rw [Nat.mul_eq_zero, not_or, pairing_zero, pairing_zero, not_not, not_not] at h
            exact h
          obtain ⟨h₁,h₂⟩ := (prod_one _ _).mp hp
          have e₁ : hue 1 a = hue a b := pairing_one.mp h₁
          have e₂ : hue a b = hue b c := pairing_one.mp h₂
          exact no_four_cycle odd ha (Ne.symm hac) hb hbc hab e₁ (e₁.trans e₂) h₃

private theorem groupBounds (odd : Odd (Fintype.card X)) (v : Vertex ↪ X) :
    patternBounds (groupColor v) := by
  intro p
  rw [← perm_colors]
  let w : Vertex ↪ X := ⟨v ∘ p, v.injective.comp p.injective⟩
  have e : groupColor (baseTuple (normalization w).2) = groupColor (w : Vertex → X) := by
    change groupColor (tupleOf (baseAt w 0 1) (baseAt w 0 2) (baseAt w 0 3)) = _
    rw [tuple_eq_baseAt, baseAt_color]
  have h := groupBounds_local odd (normalization w).2
  dsimp only at h ⊢
  rw [e] at h
  exact h

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private def vertexSet (v : Vertex ↪ X) : Finset X := Finset.univ.map v

private theorem vertexSet_size (v : Vertex ↪ X) : (vertexSet v).card = 4 := by
  simp [vertexSet]

private theorem mem_vertexSet {v : Vertex ↪ X} {x : X} :
    x ∈ vertexSet v ↔ ∃ i, v i = x := by simp [vertexSet]

private theorem endpoints_injective : Function.Injective endpoints := by decide

private theorem hue_witness {g x y : X} :
    hue x y = hue 1 g ↔ g * x = y ∨ g * y = x := by
  rw [hue_eq_iff]
  simp only [div_one, one_div]
  constructor
  · rintro (h | h)
    · exact Or.inl (h ▸ div_mul_cancel y x)
    · right
      have gh : g = x / y := by simpa [div_eq_mul_inv] using (congrArg Inv.inv h).symm
      rw [gh, div_mul_cancel]
  · rintro (h | h)
    · left
      rw [← h, mul_div_cancel_right]
    · right
      rw [← h, div_eq_mul_inv, mul_inv_rev]
      simp [mul_assoc]

private theorem overlap_hue (odd : Odd (Fintype.card X)) (v : Vertex ↪ X) {g : X} (hg : g ≠ 1) :
    (((vertexSet v).image (g * ·)) ∩ vertexSet v).card =
      (Finset.univ.filter fun e => groupColor v e = hue 1 g).card := by
  classical
  let output (e : Edge) := if g * v (endpoints e).1 = v (endpoints e).2
    then (endpoints e).2 else (endpoints e).1
  let input (e : Edge) := if g * v (endpoints e).1 = v (endpoints e).2
    then (endpoints e).1 else (endpoints e).2
  have edge_vertices (e : Edge) :
      endpoints e = (min (input e) (output e), max (input e) (output e)) := by
    have lt := endpoints_lt e
    unfold input output
    split <;> simp [lt.le, min_comm, max_comm]
  have witness {e : Edge} (h : groupColor v e = hue 1 g) :
      g * v (input e) = v (output e) := by
    unfold input output
    rcases hue_witness.mp h with h | h
    · simp [h]
    · split_ifs with he
      · exact he
      · exact h
  symm
  apply Finset.card_bij (fun e _ => v (output e))
  · intro e he
    have h := witness (Finset.mem_filter.mp he).2
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨_, mem_vertexSet.mpr ⟨_, rfl⟩, h⟩,
        mem_vertexSet.mpr ⟨_, rfl⟩⟩
  · intro e he f hf h
    have ho := v.injective h
    have hi := v.injective (mul_left_cancel
      ((witness (Finset.mem_filter.mp he).2).trans (h.trans (witness (Finset.mem_filter.mp hf).2).symm)))
    exact endpoints_injective (by rw [edge_vertices e, edge_vertices f, ho, hi])
  · intro x hx
    obtain ⟨hy,hx⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hy
    obtain ⟨i,rfl⟩ := mem_vertexSet.mp hy
    obtain ⟨j,rfl⟩ := mem_vertexSet.mp hx
    have hij : i ≠ j := by
      rintro rfl
      exact hg (mul_right_cancel (hyx.trans (one_mul _).symm))
    have not_reverse : g * v j ≠ v i := by
      intro rev
      have sq : g * g = 1 := by
        apply mul_right_cancel (b := v i)
        rw [mul_assoc, hyx, rev, one_mul]
      exact hg (odd_square_injective odd (by simpa using sq : g * g = (1 : X) * 1))
    rcases lt_or_gt_of_ne hij with lt | lt
    · refine ⟨edgeNum i j, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, hue_witness.mpr (.inl ?_)⟩
        simpa [endpoints_edgeNum _ _ lt] using hyx
      · simp [output, endpoints_edgeNum _ _ lt, hyx]
    · refine ⟨edgeNum j i, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, hue_witness.mpr (.inr ?_)⟩
        simpa [endpoints_edgeNum _ _ lt] using hyx
      · simp [output, endpoints_edgeNum _ _ lt, not_reverse]

private theorem mult_overlap (odd : Odd (Fintype.card X)) (v : Vertex ↪ X)
    {r : ℕ} (r0 : 0 < r) (r4 : r < 4) :
    (∃ e, mult (groupColor v) e = r) ↔
      ∃ g : X, (((vertexSet v).image (g * ·)) ∩ vertexSet v).card = r := by
  constructor
  · rintro ⟨e,he⟩
    let g := v (endpoints e).2 / v (endpoints e).1
    have hg : g ≠ 1 := by
      intro bad
      exact (endpoints_lt e).ne (v.injective (div_eq_one.mp bad)).symm
    have hue_eq : groupColor v e = hue 1 g := hue_witness.mpr (Or.inl (div_mul_cancel _ _))
    exact ⟨g, (overlap_hue odd v hg).trans (by simpa [mult, hue_eq] using he)⟩
  · rintro ⟨g,hg⟩
    have ne : g ≠ 1 := by
      rintro rfl
      simp [vertexSet_size] at hg
      omega
    rw [overlap_hue odd v ne] at hg
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < _ from hg ▸ r0)
    exact ⟨e, by simpa [mult, (Finset.mem_filter.mp he).2] using hg⟩

private abbrev VertexSet4 (X : Type) [DecidableEq X] := {A : Finset X // A.card = 4}

private theorem mark_card (A : VertexSet4 X) : Fintype.card (Vertex ≃ A.val) = 24 := by
  have sz : Fintype.card Vertex = Fintype.card A.val := by simp [A.property]
  let e := Fintype.equivOfCardEq sz
  exact (Fintype.card_congr (Equiv.equivCongr (Equiv.refl Vertex) e.symm)).trans
    (by simp [Fintype.card_perm, Nat.factorial])

private theorem mark_heq {A B : VertexSet4 X} (h : A = B)
    {e : Vertex ≃ A.val} {f : Vertex ≃ B.val}
    (values : ∀ i, (e i).val = (f i).val) : HEq e f := by
  subst B
  exact heq_of_eq (Equiv.ext (fun i => Subtype.ext (values i)))

private noncomputable def vertexSetEquiv :
    (Vertex ↪ X) ≃ Σ A : VertexSet4 X, (Vertex ≃ A.val) where
  toFun v := by
    refine ⟨⟨vertexSet v, vertexSet_size v⟩,
      Equiv.ofBijective (fun i => ⟨v i, mem_vertexSet.mpr ⟨i,rfl⟩⟩) ?_⟩
    exact ⟨fun _ _ h => v.injective (congrArg Subtype.val h), fun ⟨x,h⟩ => by
      obtain ⟨i,hi⟩ := mem_vertexSet.mp h
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun z := ⟨fun i => (z.2 i).val, fun _ _ h => z.2.injective (Subtype.ext h)⟩
  left_inv v := by ext i; rfl
  right_inv := by
    rintro ⟨⟨A,hA⟩,e⟩
    have sets : vertexSet ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩ = A := by
      ext x
      rw [mem_vertexSet]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property, fun hx => ⟨e.symm ⟨x,hx⟩, by exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩⟩
    have types : (⟨_, vertexSet_size _⟩ : VertexSet4 X) = ⟨A,hA⟩ := Subtype.ext sets
    apply Sigma.ext types
    apply mark_heq types
    intro i
    rfl

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private abbrev separated (a b c : X) : Prop :=
  a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private abbrev away (a b c x : X) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ c

private def wc (a b c : X) := groupColor (tupleOf a b c)

private theorem odd_min_order (odd : Odd (Fintype.card X)) {a : X}
    (ha : a ≠ 1) (ht : orderOf a ≠ 3) : 5 ≤ orderOf a := by
  have h := Odd.of_dvd_nat odd (orderOf_dvd_card (x := a))
  obtain ⟨k,hk⟩ := h
  have hn : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp ha
  omega

private theorem order_three_iff {a : X} (ha : a ≠ 1) : a ^ 3 = 1 ↔ orderOf a = 3 := by
  constructor
  · intro hp
    exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hp)
      |>.resolve_left (mt orderOf_eq_one_iff.mp ha)
  · intro h
    rw [← h, pow_orderOf_eq_one]

private theorem distinctA (odd : Odd (Fintype.card X)) {a : X} (ha : a ≠ 1) :
    a ≠ a⁻¹ := fun h => ha (no_self_inverse odd h)

private theorem apartSquare (odd : Odd (Fintype.card X)) {a : X} (ha : a ≠ 1) :
    a ^ 2 ≠ 1 := by
  intro h
  exact ha (odd_square_injective odd (by simpa [pow_two] using h : a*a = (1 : X)*1))

private theorem sepPath (odd : Odd (Fintype.card X)) {a : X} (ha : a ≠ 1) :
    separated a (a ^ 2) (a ^ 3) ↔ orderOf a ≠ 3 := by
  constructor
  · intro h ht
    exact h.2.2.1 ((order_three_iff ha).mpr ht)
  · intro ht
    have ho := odd_min_order odd ha ht
    have inj {i j : ℕ} (pi : i < 4) (pj : j < 4) : a ^ i = a ^ j → i = j :=
      fun h => pow_injOn_Iio_orderOf (by omega : i < orderOf a) (by omega : j < orderOf a) h
    refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      exact (by decide : 2 ≠ 0) (inj (by decide) (by decide) (by simpa using e))
    · intro e
      exact (by decide : 3 ≠ 0) (inj (by decide) (by decide) (by simpa using e))
    · intro e
      exact (by decide : 1 ≠ 2) (inj (by decide) (by decide) (by simpa using e))
    · intro e
      exact (by decide : 1 ≠ 3) (inj (by decide) (by decide) (by simpa using e))
    · intro e
      exact (by decide : 2 ≠ 3) (inj (by decide) (by decide) e)

private theorem classifyWedge (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ pairing (wc a b c) 0 1 = 1 ↔
      a ≠ 1 ∧ b = a⁻¹ ∧ away 1 a a⁻¹ c := by
  simp only [pairing_one]
  change (separated a b c ∧ hue 1 a = hue 1 b) ↔ _
  rw [hue_from_one]
  constructor
  · rintro ⟨⟨ha,hb,hc,hab,hac,hbc⟩,h⟩
    have e : b = a⁻¹ := by simpa using (congrArg Inv.inv (h.resolve_left hab)).symm
    subst b
    exact ⟨ha,rfl,hc,Ne.symm hac,Ne.symm hbc⟩
  · rintro ⟨ha,rfl,hc,hca,hcb⟩
    exact ⟨⟨ha, inv_ne_one.mpr ha, hc, distinctA odd ha, Ne.symm hca, Ne.symm hcb⟩,
      Or.inr (inv_inv _).symm⟩

private theorem classifyTriangle (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ triangle (wc a b c) = 1 ↔
      orderOf a = 3 ∧ b = a⁻¹ ∧ away 1 a a⁻¹ c := by
  simp only [triangle, prod_one]
  rw [← and_assoc, classifyWedge odd]
  constructor
  · rintro ⟨⟨ha,rfl,hc⟩,ht⟩
    have last : hue 1 a⁻¹ = hue a a⁻¹ := pairing_one.mp ht
    have first : hue 1 a = hue 1 a⁻¹ := hue_from_one.mpr (Or.inr (inv_inv _).symm)
    exact ⟨(triangle_algebra ha (distinctA odd ha) first (first.trans last)).2, rfl, hc⟩
  · rintro ⟨ha,rfl,hc⟩
    have ne : a ≠ 1 := mt (fun h => by simp [h] : a = 1 → orderOf a = 1) (by omega)
    have h3 := (order_three_iff ne).mpr ha
    have sq : a * a = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [← pow_two, ← pow_succ, h3, inv_mul_cancel]
    refine ⟨⟨ne,rfl,hc⟩, pairing_one.mpr ?_⟩
    change hue 1 a⁻¹ = hue a a⁻¹
    rw [← (hue_from_one.mpr (Or.inr (inv_inv a).symm) : hue 1 a = hue 1 a⁻¹)]
    exact hue_from_two.mpr (Or.inl sq.symm)

private theorem classifyPath (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ path (wc a b c) = 1 ↔
      (a ≠ 1 ∧ orderOf a ≠ 3) ∧ b = a ^ 2 ∧ c = a ^ 3 := by
  simp only [path, prod_one, pairing_one]
  change (separated a b c ∧ hue 1 a = hue a b ∧ hue a b = hue b c) ↔ _
  constructor
  · rintro ⟨hs,h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := path_algebra hs.2.1 hs.2.2.2.2.1 h₁ (h₁.trans h₂)
    exact ⟨⟨hs.1,(sepPath odd hs.1).mp hs⟩,rfl,rfl⟩
  · rintro ⟨⟨ha,h3⟩, rfl,rfl⟩
    have h₁ : hue 1 a = hue a (a ^ 2) := hue_from_two.mpr (Or.inl (pow_two a))
    have h₂ : hue 1 a = hue (a ^ 2) (a ^ 3) :=
      hue_from_two.mpr (Or.inl (by simp [pow_succ, mul_assoc]))
    exact ⟨(sepPath odd ha).mpr h3, h₁, h₁.symm.trans h₂⟩

private theorem classifyMM (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ matchingMatching (wc a b c) = 1 ↔
      (a ≠ 1 ∧ away 1 a a⁻¹ b ∧ Commute a b) ∧ c = a * b := by
  simp only [matchingMatching, prod_one, pairing_one]
  change (separated a b c ∧ hue 1 a = hue b c ∧ hue 1 b = hue a c) ↔ _
  constructor
  · rintro ⟨hs,h₁,h₂⟩
    obtain ⟨comm,rfl⟩ := two_matching odd hs.1 hs.2.1 hs.2.2.2.1 h₁ h₂
    refine ⟨⟨hs.1,⟨hs.2.1,Ne.symm hs.2.2.2.1,?_⟩,comm⟩,rfl⟩
    intro e
    exact hs.2.2.1 (by rw [e, mul_inv_cancel])
  · rintro ⟨⟨ha,⟨hb,hba,hbi⟩,comm⟩,rfl⟩
    refine ⟨⟨ha,hb,?_,Ne.symm hba,?_,?_⟩,
      hue_from_two.mpr (Or.inl rfl), hue_from_two.mpr (Or.inl comm.eq)⟩
    · exact fun e => hbi (mul_eq_one_iff_eq_inv'.mp e)
    · intro e
      exact hb (mul_left_cancel (e.symm.trans (mul_one a).symm))
    · intro e
      exact ha (mul_right_cancel (e.symm.trans (one_mul b).symm))

private theorem classifyWS (odd : Odd (Fintype.card X)) {a b c : X}
    (hs : separated a b c) : wedgeSquare (wc a b c) = 0 := by
  by_contra h
  rw [wedgeSquare, Nat.mul_eq_zero, not_or, pairing_zero, pairing_zero, not_not, not_not] at h
  have eq : b = a⁻¹ := (classifyWedge odd).mp ⟨hs,pairing_one.mpr h.1⟩ |>.2.1
  have eqs : hue a c = hue b c := h.2
  have sq := spoke_eq' hs.2.2.2.1 eqs
  rw [eq] at sq
  have cb : c / a = a⁻¹ := odd_square_injective odd (by simpa [div_eq_mul_inv] using sq)
  exact hs.2.2.1 (by rw [← div_mul_cancel c a, cb, inv_mul_cancel])

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private theorem reverse_cube {a : X} (h : a ^ 2 = a⁻¹) : a ^ 3 = 1 := by
  rw [pow_succ, h, inv_mul_cancel]

private theorem sepFour (odd : Odd (Fintype.card X)) {a : X} (ha : a ≠ 1)
    (hn : orderOf a ≠ 3) : separated a a⁻¹ (a ^ 2) := by
  have h := (sepPath odd ha).mpr hn
  refine ⟨ha, inv_ne_one.mpr ha, h.2.1, distinctA odd ha, h.2.2.2.1, ?_⟩
  exact fun e => hn ((order_three_iff ha).mp (reverse_cube e.symm))

private theorem classifyMW (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ matchingWedge (wc a b c) = 1 ↔
      (a ≠ 1 ∧ orderOf a ≠ 3) ∧ b = a⁻¹ ∧ (c = a ^ 2 ∨ c = (a⁻¹) ^ 2) := by
  simp only [matchingWedge, prod_one]
  rw [← and_assoc, classifyWedge odd]
  constructor
  · rintro ⟨⟨ha,rfl,hc⟩,hq⟩
    have eqs : hue 1 c = hue a a⁻¹ := pairing_one.mp hq
    rw [hue_eq_iff, div_one] at eqs
    have ec : c = a ^ 2 ∨ c = (a⁻¹) ^ 2 := by
      simpa [div_eq_mul_inv, pow_two, or_comm] using eqs
    refine ⟨⟨ha,?_⟩,rfl,ec⟩
    intro ord
    have sq : a ^ 2 = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [← pow_succ,(order_three_iff ha).mpr ord,inv_mul_cancel]
    rcases ec with rfl | rfl
    · exact hc.2.2 sq
    · exact hc.2.1 (by rw [inv_pow, sq, inv_inv])
  · rintro ⟨⟨ha,ht⟩,rfl,ec⟩
    have haz : away 1 a a⁻¹ c := by
      rcases ec with rfl | rfl
      · have h := sepFour odd ha ht
        exact ⟨h.2.2.1,Ne.symm h.2.2.2.2.1,Ne.symm h.2.2.2.2.2⟩
      · have oi : orderOf a⁻¹ ≠ 3 := by simpa using ht
        have h := sepFour odd (inv_ne_one.mpr ha) oi
        simpa [away, and_comm, and_left_comm] using
          (show away 1 a⁻¹ (a⁻¹)⁻¹ ((a⁻¹) ^ 2) from
            ⟨h.2.2.1,Ne.symm h.2.2.2.2.1,Ne.symm h.2.2.2.2.2⟩)
    refine ⟨⟨ha,rfl,haz⟩,pairing_one.mpr ?_⟩
    change hue 1 c = hue a a⁻¹
    rw [hue_eq_iff, div_one]
    rcases ec with rfl | rfl <;> simp [pow_two, div_eq_mul_inv]

private theorem classifyWP (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ wedgeTriangle (wc a b c) = 1 ↔
      (a ≠ 1 ∧ orderOf a ≠ 3) ∧ b = a⁻¹ ∧ c = a ^ 3 := by
  simp only [wedgeTriangle, prod_one]
  rw [← and_assoc, classifyWedge odd]
  constructor
  · rintro ⟨⟨ha,rfl,hc⟩,hq⟩
    have eq : hue a a⁻¹ = hue a c := pairing_one.mp hq
    rw [hue_eq_iff] at eq
    have eqc : c = a ^ 3 := by
      rcases eq with eq | eq
      · exact (hc.2.2 (div_left_injective eq).symm).elim
      · apply (div_left_injective (b := a))
        have eq' : c / a = a ^ 2 := by
          simpa [div_eq_mul_inv, pow_two] using (congrArg Inv.inv eq).symm
        change c / a = a ^ 3 / a
        rw [eq']
        rw [show a ^ 3 = a ^ 2 * a from pow_succ a 2, mul_div_cancel_right]
    refine ⟨⟨ha,?_⟩,rfl,eqc⟩
    exact fun h => hc.1 (eqc.trans ((order_three_iff ha).mpr h))
  · rintro ⟨⟨ha,ht⟩,rfl,rfl⟩
    have h := (sepPath odd ha).mpr ht
    have ne : a ^ 3 ≠ a⁻¹ := by
      intro e
      have h4 : a ^ 4 = 1 := by rw [pow_succ, e, inv_mul_cancel]
      have ord := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h4)
      have low := odd_min_order odd ha ht
      omega
    refine ⟨⟨ha,rfl,⟨h.2.2.1, Ne.symm h.2.2.2.2.1, ne⟩⟩,pairing_one.mpr ?_⟩
    change hue a a⁻¹ = hue a (a ^ 3)
    apply hue_eq_iff.mpr
    right
    rw [pow_succ, pow_two]
    simp [div_eq_mul_inv, mul_assoc]

private theorem classifyM (odd : Odd (Fintype.card X)) {a b c : X} :
    separated a b c ∧ pairing (wc a b c) 0 5 = 1 ↔
      (a ≠ 1 ∧ away 1 a a⁻¹ b ∧ c = a * b) ∨
      (a ≠ 1 ∧ away 1 a (a ^ 2) b ∧ c = a⁻¹ * b) := by
  simp only [pairing_one]
  change separated a b c ∧ hue 1 a = hue b c ↔ _
  rw [hue_from_two]
  constructor
  · rintro ⟨⟨ha,hb,hc,hab,hac,hbc⟩,rfl | rfl⟩
    · exact Or.inl ⟨ha,⟨hb,Ne.symm hab,fun h => hc (by simp [h])⟩,rfl⟩
    · exact Or.inr ⟨ha,⟨hb,Ne.symm hab,fun h => hac (by simp [h,pow_two,mul_assoc])⟩,rfl⟩
  · rintro (⟨ha,⟨hb,hba,hbi⟩,rfl⟩ | ⟨ha,⟨hb,hba,hbq⟩,rfl⟩)
    · refine ⟨⟨ha,hb,fun h => hbi (mul_eq_one_iff_eq_inv'.mp h),Ne.symm hba,?_,?_⟩,Or.inl rfl⟩
      · intro h
        exact hb (mul_left_cancel (h.symm.trans (mul_one _).symm))
      · intro h
        exact ha (mul_right_cancel (h.symm.trans (one_mul _).symm))
    · refine ⟨⟨ha,hb,fun h => hba (inv_mul_eq_one.mp h).symm,Ne.symm hba,?_,?_⟩,Or.inr rfl⟩
      · intro h
        have q := congrArg (a * ·) h
        exact hbq (by simpa [pow_two,mul_assoc] using q.symm)
      · intro h
        exact ha (inv_eq_one.mp (mul_right_cancel (h.symm.trans (one_mul _).symm)))

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private noncomputable def roster {A : Type} [Fintype A] (p : A → Prop) : Finset A :=
  @Finset.filter A p (Classical.decPred p) Finset.univ

private theorem roster_mem {A : Type} [Fintype A] {p : A → Prop} {a : A} :
    a ∈ roster p ↔ p a := by
  unfold roster
  letI : DecidablePred p := Classical.decPred p
  exact (Finset.mem_filter (p := p)).trans (by simp)

private noncomputable def tally {A : Type} [Fintype A] (p : A → Prop) : ℕ := (roster p).card

private theorem tally_eq {A : Type} [Fintype A] {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    tally p = tally q := by
  have p_eq : p = q := funext fun a => propext (h a)
  rw [p_eq]

private theorem tally_or {A : Type} [Fintype A] {p q : A → Prop} (h : ∀ a, p a → ¬q a) :
    tally (fun a => p a ∨ q a) = tally p + tally q := by
  classical
  unfold tally
  have eq : roster (fun a => p a ∨ q a) = roster p ∪ roster q := by
    ext a
    simp [roster_mem]
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun a hp hq => h a (roster_mem.mp hp) (roster_mem.mp hq))

private theorem tally_compl {A : Type} [Fintype A] (p : A → Prop) :
    tally (fun a => ¬p a) + tally p = Fintype.card A := by
  have h := tally_or (p := fun a => ¬p a) (q := p) (fun a h hp => h hp)
  have eq : roster (fun a => ¬p a ∨ p a) = Finset.univ := by
    ext a
    exact roster_mem.trans ⟨fun _ => Finset.mem_univ _, fun _ => (em (p a)).symm⟩
  rw [tally, eq, Finset.card_univ] at h
  exact h.symm

private theorem tally_indicator {A : Type} [Fintype A] (P : A → ℕ) (h : ∀ a, P a ≤ 1) :
    (∑ a, P a) = tally (fun a => P a = 1) := by
  classical
  calc
    _ = ∑ a, if a ∈ roster (fun b => P b = 1) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [roster_mem]
      have h := h a
      split <;> omega
    _ = _ := by simp [tally, Finset.sum_ite]

private theorem free_count (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tally (away a b c) = Fintype.card X - 3 := by
  classical
  have eq : roster (away a b c) = Finset.univ \ {a,b,c} := by ext x; simp [away, roster_mem]
  have sz : ({a,b,c} : Finset X).card = 3 := by simp [hab, hac, hbc]
  unfold tally
  rw [eq, Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, sz]

private theorem pair_count (R : X → Prop) (f : X → X → Prop) (k : ℕ)
    (h : ∀ a, R a → tally (f a) = k) :
    tally (fun z : X × X => R z.1 ∧ f z.1 z.2) = tally R * k := by
  classical
  let aSet := roster R
  let fiber (a : X) := roster (f a)
  have eq : (roster (fun z : X × X => R z.1 ∧ f z.1 z.2)).card =
      (aSet.sigma fiber).card := by
    apply Finset.card_bij (fun z _ => (⟨z.1,z.2⟩ : Σ _ : X, X))
    · intro z hz
      simpa [aSet, fiber, Finset.mem_sigma, roster_mem] using roster_mem.mp hz
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
      exact congrArg (fun z : Σ _ : X, X => (z.1,z.2)) he
    · rintro ⟨a,b⟩ he
      refine ⟨(a,b), ?_, rfl⟩
      simpa [aSet, fiber, Finset.mem_sigma, roster_mem] using he
  unfold tally
  rw [eq, Finset.card_sigma]
  calc
    _ = ∑ _ ∈ aSet, k := Finset.sum_congr rfl (fun a ha => h a (roster_mem.mp ha))
    _ = _ := by simp [aSet, Nat.mul_comm]

private theorem tail_graph (R : X → X → Prop) (f : X → X → X)
    (h : ∀ a b, R a b → separated a b (f a b)) :
    tally (fun p : Tail X => R p.1.1 p.1.2.1 ∧ p.1.2.2 = f p.1.1 p.1.2.1) =
      tally (fun z : X × X => R z.1 z.2) := by
  classical
  unfold tally
  apply Finset.card_bij (fun p _ => (p.1.1,p.1.2.1))
  · intro p hp
    exact roster_mem.mpr (roster_mem.mp hp).1
  · rintro ⟨⟨a,b,c⟩,s⟩ ht ⟨⟨d,e,f'⟩,s'⟩ hu eq
    have ae := congrArg Prod.fst eq
    have be := congrArg Prod.snd eq
    dsimp at ae be
    subst d
    subst e
    have ec := (roster_mem.mp ht).2
    have ef := (roster_mem.mp hu).2
    exact Subtype.ext (congrArg (fun x => (a,b,x)) (ec.trans ef.symm))
  · rintro ⟨a,b⟩ he
    have hR := roster_mem.mp he
    exact ⟨⟨(a,b,f a b), h a b hR⟩, roster_mem.mpr ⟨hR,rfl⟩,rfl⟩

private theorem tail_free (R : X → Prop) (f : X → X)
    (h : ∀ a, R a → a ≠ 1 ∧ f a ≠ 1 ∧ a ≠ f a) :
    tally (fun p : Tail X => R p.1.1 ∧ p.1.2.1 = f p.1.1 ∧ away 1 p.1.1 (f p.1.1) p.1.2.2) =
      tally R * (Fintype.card X - 3) := by
  classical
  calc
    _ = tally (fun z : X × X => R z.1 ∧ away 1 z.1 (f z.1) z.2) := by
      unfold tally
      apply Finset.card_bij (fun p _ => (p.1.1,p.1.2.2))
      · intro p hp
        obtain ⟨h₁,_,h₂⟩ := roster_mem.mp hp
        exact roster_mem.mpr ⟨h₁,h₂⟩
      · rintro ⟨⟨a,b,c⟩,s⟩ ht ⟨⟨d,e,f'⟩,s'⟩ hu eq
        have ae := congrArg Prod.fst eq
        have ce := congrArg Prod.snd eq
        dsimp at ae ce
        subst d
        subst f'
        have eb := (roster_mem.mp ht).2.1
        have ee := (roster_mem.mp hu).2.1
        exact Subtype.ext (congrArg (fun x => (a,x,c)) (eb.trans ee.symm))
      · rintro ⟨a,c⟩ he
        obtain ⟨ha,hc,hca,hcb⟩ := roster_mem.mp he
        obtain ⟨na,nb,ab⟩ := h a ha
        exact ⟨⟨(a,f a,c),na,nb,hc,ab,Ne.symm hca,Ne.symm hcb⟩,
          roster_mem.mpr ⟨ha,rfl,hc,hca,hcb⟩,rfl⟩
    _ = _ := pair_count _ _ _ (fun a ha => by
      obtain ⟨na,nb,ab⟩ := h a ha
      exact free_count 1 a (f a) (Ne.symm na) (Ne.symm nb) ab)

private theorem tail_fixed (R : X → Prop) (b c : X → X)
    (h : ∀ a, R a → separated a (b a) (c a)) :
    tally (fun p : Tail X => R p.1.1 ∧ p.1.2.1 = b p.1.1 ∧ p.1.2.2 = c p.1.1) =
      tally R := by
  calc
    _ = tally (fun z : X × X => R z.1 ∧ z.2 = b z.1) := by
      have e := tail_graph (fun a b' => R a ∧ b' = b a) (fun a _ => c a)
        (fun a b' hR => by rw [hR.2]; exact h a hR.1)
      simpa only [and_assoc] using e
    _ = _ := by
      rw [pair_count R (fun a y => y = b a) 1 (fun a ha => by
        have e : roster (fun y : X => y = b a) = {b a} := by ext; simp [roster_mem]
        simp [tally,e]), mul_one]

private theorem tally_nonid : tally (fun a : X => a ≠ 1) = Fintype.card X - 1 := by
  have h := tally_compl (fun a : X => a = 1)
  have e : roster (fun a : X => a = 1) = {1} := by ext; simp [roster_mem]
  rw [show tally (fun a : X => a = 1) = 1 from by simp [tally,e]] at h
  exact Nat.eq_sub_of_add_eq h

private theorem tally_long : tally (fun a : X => a ≠ 1 ∧ orderOf a ≠ 3) =
    Fintype.card X - 1 - tally (fun a : X => orderOf a = 3) := by
  have t : ∀ a : X, orderOf a = 3 → a ≠ 1 := by rintro a h rfl; simp at h
  have h := tally_or (p := fun a : X => a ≠ 1 ∧ orderOf a ≠ 3)
    (q := fun a : X => orderOf a = 3) (fun _ h => h.2)
  rw [tally_eq (q := fun a : X => a ≠ 1) (fun a => by
    by_cases h : orderOf a = 3 <;> simp [h, t a])] at h
  rw [tally_nonid] at h
  omega

private theorem wsum_flag {P : (Edge → Finset X) → ℕ} (h : ∀ c, P c ≤ 1) :
    wsum P = Fintype.card X * tally (fun p : Tail X => P (groupColor (baseTuple p)) = 1) := by
  rw [wsum_normalize, tally_indicator _ (fun _ => h _)]

private theorem pairing_bound {A : Type} [DecidableEq A] (c : Edge → A) (i j : Edge) :
    pairing c i j ≤ 1 := by unfold pairing; split <;> decide

private theorem bound_prod {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a*b ≤ 1 :=
  Nat.mul_le_mul ha hb

private theorem triangle_bound {A : Type} [DecidableEq A] (c : Edge → A) : triangle c ≤ 1 :=
  bound_prod (pairing_bound _ _ _) (pairing_bound _ _ _)

private theorem path_bound {A : Type} [DecidableEq A] (c : Edge → A) : path c ≤ 1 :=
  bound_prod (pairing_bound _ _ _) (pairing_bound _ _ _)

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private noncomputable def elementsOfOrder (X : Type) [Group X] [Fintype X] (r : ℕ) : ℕ :=
  tally (fun a : X => orderOf a = r)

private noncomputable def rectPairs (X : Type) [Group X] [Fintype X] : ℕ :=
  tally (fun z : X × X => z.1 ≠ 1 ∧ away 1 z.1 z.1⁻¹ z.2 ∧ Commute z.1 z.2)

private def star4 (c : Edge → Finset X) := pairing c 0 1
private def match4 (c : Edge → Finset X) := pairing c 0 5

private theorem wsum_wedge (odd : Odd (Fintype.card X)) :
    wsum (star4 (X := X)) = Fintype.card X * ((Fintype.card X - 1) * (Fintype.card X - 3)) := by
  rw [wsum_flag (P := star4) (fun _ => pairing_bound _ _ _)]
  congr 1
  calc
    _ = tally (fun p : Tail X => p.1.1 ≠ 1 ∧ p.1.2.1 = p.1.1⁻¹ ∧
        away 1 p.1.1 p.1.1⁻¹ p.1.2.2) :=
      tally_eq fun p => ⟨fun h => (classifyWedge odd).mp ⟨p.2,h⟩,
        fun h => ((classifyWedge odd).mpr h).2⟩
    _ = _ := by
      rw [tail_free (fun a : X => a ≠ 1) Inv.inv (fun a ha => ⟨ha,inv_ne_one.mpr ha,distinctA odd ha⟩), tally_nonid]

private theorem wsum_triangle (odd : Odd (Fintype.card X)) :
    wsum (triangle (A := Finset X)) = Fintype.card X * (elementsOfOrder X 3 * (Fintype.card X - 3)) := by
  rw [wsum_flag triangle_bound]
  congr 1
  calc
    _ = tally (fun p : Tail X => orderOf p.1.1 = 3 ∧ p.1.2.1 = p.1.1⁻¹ ∧
        away 1 p.1.1 p.1.1⁻¹ p.1.2.2) :=
      tally_eq fun p => ⟨fun h => (classifyTriangle odd).mp ⟨p.2,h⟩,
        fun h => ((classifyTriangle odd).mpr h).2⟩
    _ = _ := tail_free (fun a : X => orderOf a = 3) Inv.inv (fun a ha => by
      have hn : a ≠ 1 := by rintro rfl; simp at ha
      exact ⟨hn,inv_ne_one.mpr hn,distinctA odd hn⟩)

private theorem wsum_path (odd : Odd (Fintype.card X)) :
    wsum (path (A := Finset X)) = Fintype.card X * (Fintype.card X - 1 - elementsOfOrder X 3) := by
  rw [wsum_flag path_bound]
  congr 1
  calc
    _ = tally (fun p : Tail X => (p.1.1 ≠ 1 ∧ orderOf p.1.1 ≠ 3) ∧
        p.1.2.1 = p.1.1 ^ 2 ∧ p.1.2.2 = p.1.1 ^ 3) :=
      tally_eq fun p => ⟨fun h => (classifyPath odd).mp ⟨p.2,h⟩,
        fun h => ((classifyPath odd).mpr h).2⟩
    _ = _ := by
      exact (tail_fixed (fun a : X => a ≠ 1 ∧ orderOf a ≠ 3) (fun a => a^2) (fun a => a^3)
        (fun a ha => (sepPath odd ha.1).mpr ha.2)).trans tally_long

private theorem wsum_mm (odd : Odd (Fintype.card X)) :
    wsum (matchingMatching (A := Finset X)) = Fintype.card X * rectPairs X := by
  rw [wsum_flag (P := matchingMatching) (fun _ => bound_prod (pairing_bound _ _ _) (pairing_bound _ _ _))]
  congr 1
  calc
    _ = tally (fun p : Tail X => (p.1.1 ≠ 1 ∧ away 1 p.1.1 p.1.1⁻¹ p.1.2.1 ∧
          Commute p.1.1 p.1.2.1) ∧ p.1.2.2 = p.1.1 * p.1.2.1) :=
      tally_eq fun p => ⟨fun h => (classifyMM odd).mp ⟨p.2,h⟩,
        fun h => ((classifyMM odd).mpr h).2⟩
    _ = _ := tail_graph _ _ (fun a b h => ((classifyMM odd).mpr ⟨h,rfl⟩).1)

private theorem wsum_ws (odd : Odd (Fintype.card X)) :
    wsum (wedgeSquare (A := Finset X)) = 0 := by
  rw [wsum_normalize]
  have h (p : Tail X) : wedgeSquare (wc p.1.1 p.1.2.1 p.1.2.2) = 0 := classifyWS odd p.2
  change _ * (∑ p : Tail X, wedgeSquare (wc p.1.1 p.1.2.1 p.1.2.2)) = 0
  simp [h]

private theorem wsum_wp (odd : Odd (Fintype.card X)) :
    wsum (wedgeTriangle (A := Finset X)) = Fintype.card X * (Fintype.card X - 1 - elementsOfOrder X 3) := by
  rw [wsum_flag (P := wedgeTriangle) (fun _ => bound_prod (pairing_bound _ _ _) (pairing_bound _ _ _))]
  congr 1
  calc
    _ = tally (fun p : Tail X => (p.1.1 ≠ 1 ∧ orderOf p.1.1 ≠ 3) ∧
        p.1.2.1 = p.1.1⁻¹ ∧ p.1.2.2 = p.1.1 ^ 3) :=
      tally_eq fun p => ⟨fun h => (classifyWP odd).mp ⟨p.2,h⟩,
        fun h => ((classifyWP odd).mpr h).2⟩
    _ = _ := by
      exact (tail_fixed (fun a : X => a ≠ 1 ∧ orderOf a ≠ 3) Inv.inv (fun a => a^3)
        (fun a ha => ((classifyWP odd).mpr ⟨ha,rfl,rfl⟩).1)).trans tally_long

private theorem wsum_mw (odd : Odd (Fintype.card X)) :
    wsum (matchingWedge (A := Finset X)) = Fintype.card X * (2 * (Fintype.card X - 1 - elementsOfOrder X 3)) := by
  rw [wsum_flag (P := matchingWedge) (fun _ => bound_prod (pairing_bound _ _ _) (pairing_bound _ _ _))]
  congr 1
  let R : X → Prop := fun a => a ≠ 1 ∧ orderOf a ≠ 3
  let P (p : Tail X) := R p.1.1 ∧ p.1.2.1 = p.1.1⁻¹ ∧ p.1.2.2 = p.1.1 ^ 2
  let Q (p : Tail X) := R p.1.1 ∧ p.1.2.1 = p.1.1⁻¹ ∧ p.1.2.2 = (p.1.1⁻¹) ^ 2
  rw [tally_eq (q := fun p => P p ∨ Q p) (fun p => by
      constructor
      · intro h
        obtain ⟨ha,hb,hc | hc⟩ := (classifyMW odd).mp ⟨p.2,h⟩
        · exact Or.inl ⟨ha,hb,hc⟩
        · exact Or.inr ⟨ha,hb,hc⟩
      · rintro (⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩)
        · exact ((classifyMW odd).mpr ⟨ha,hb,Or.inl hc⟩).2
        · exact ((classifyMW odd).mpr ⟨ha,hb,Or.inr hc⟩).2)]
  rw [tally_or (fun p hp hq => distinctA odd hp.1.1
    (odd_square_injective odd (by simpa [pow_two] using hp.2.2.symm.trans hq.2.2)))]
  rw [show tally P = tally R from tail_fixed _ _ _ (fun a h =>
      ((classifyMW odd).mpr ⟨h,rfl,Or.inl rfl⟩).1)]
  rw [show tally Q = tally R from tail_fixed _ _ _ (fun a h =>
      ((classifyMW odd).mpr ⟨h,rfl,Or.inr rfl⟩).1)]
  unfold R elementsOfOrder
  rw [tally_long]
  omega

private theorem wsum_m (odd : Odd (Fintype.card X)) :
    wsum (match4 (X := X)) = Fintype.card X * (2 * ((Fintype.card X - 1) * (Fintype.card X - 3))) := by
  rw [wsum_flag (P := match4) (fun _ => pairing_bound _ _ _)]
  congr 1
  let R (a b : X) := a ≠ 1 ∧ away 1 a a⁻¹ b
  let S (a b : X) := a ≠ 1 ∧ away 1 a (a ^ 2) b
  let P (p : Tail X) := R p.1.1 p.1.2.1 ∧ p.1.2.2 = p.1.1 * p.1.2.1
  let Q (p : Tail X) := S p.1.1 p.1.2.1 ∧ p.1.2.2 = p.1.1⁻¹ * p.1.2.1
  rw [tally_eq (q := fun p => P p ∨ Q p) (fun p => by
    constructor
    · intro h
      rcases (classifyM odd).mp ⟨p.2,h⟩ with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
      · exact Or.inl ⟨⟨ha,hb⟩,hc⟩
      · exact Or.inr ⟨⟨ha,hb⟩,hc⟩
    · rintro (⟨⟨ha,hb⟩,hc⟩ | ⟨⟨ha,hb⟩,hc⟩)
      · exact ((classifyM odd).mpr (Or.inl ⟨ha,hb,hc⟩)).2
      · exact ((classifyM odd).mpr (Or.inr ⟨ha,hb,hc⟩)).2)]
  rw [tally_or (fun p hp hq => distinctA odd hp.1.1
    (mul_right_cancel (hp.2.symm.trans hq.2)))]
  rw [show tally P = tally (fun z : X × X => R z.1 z.2) from
    tail_graph _ _ (fun a b h => ((classifyM odd).mpr (Or.inl ⟨h.1,h.2,rfl⟩)).1)]
  rw [show tally Q = tally (fun z : X × X => S z.1 z.2) from
    tail_graph _ _ (fun a b h => ((classifyM odd).mpr (Or.inr ⟨h.1,h.2,rfl⟩)).1)]
  unfold R S
  rw [pair_count _ _ _ (fun a ha => free_count 1 a a⁻¹ (Ne.symm ha) (Ne.symm (inv_ne_one.mpr ha)) (distinctA odd ha))]
  rw [pair_count _ _ _ (fun a ha => free_count 1 a (a^2) (Ne.symm ha)
    (Ne.symm (apartSquare odd ha)) (fun eq => by
      have eq' : a * 1 = a * a := by simpa [pow_two] using eq
      exact ha (mul_left_cancel eq').symm))]
  rw [tally_nonid]
  omega

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

private noncomputable def testCount (X : Type) [Group X] [Fintype X] [DecidableEq X] (r : ℕ) : ℕ := by
  classical
  exact tally (fun A : Finset X => A.card = 4 ∧
    ∃ g : X, ((A.image (g * ·)) ∩ A).card = r)

variable {X : Type} [Group X] [Fintype X] [DecidableEq X]

private noncomputable instance : Fintype (VertexSet4 X) := Fintype.ofFinite _

private theorem testCount_subtype (r : ℕ) :
    testCount X r = tally (fun A : VertexSet4 X =>
      ∃ g : X, ((A.val.image (g * ·)) ∩ A.val).card = r) := by
  classical
  unfold testCount tally
  apply Finset.card_bij (fun A hA => ⟨A, (roster_mem.mp hA).1⟩)
  · intro A hA
    exact roster_mem.mpr (roster_mem.mp hA).2
  · intro A hA B hB he
    exact congrArg Subtype.val he
  · rintro ⟨A,hA⟩ he
    have hh : ∃ g : X, ((A.image (g * ·)) ∩ A).card = r :=
      (@roster_mem (VertexSet4 X) _
        (fun B => ∃ g : X, ((B.val.image (g * ·)) ∩ B.val).card = r) ⟨A,hA⟩).mp he
    exact ⟨A, roster_mem.mpr ⟨hA,hh⟩,rfl⟩

private theorem wsum_row (odd : Odd (Fintype.card X)) {r : ℕ} (h0 : 0 < r) (h4 : r < 4) :
    wsum (fun c : Edge → Finset X => hasMult c r) = 24 * testCount X r := by
  classical
  let f (A : VertexSet4 X) : ℕ := if ∃ g : X, ((A.val.image (g * ·)) ∩ A.val).card = r then 1 else 0
  rw [testCount_subtype]
  calc
    _ = ∑ v : Vertex ↪ X, f (vertexSetEquiv v).1 := by
      apply Finset.sum_congr rfl
      intro v hv
      simp only [f, hasMult]
      rw [show (vertexSetEquiv v).1.val = vertexSet v from rfl]
      simp only [mult_overlap odd v h0 h4]
    _ = ∑ z : Σ A : VertexSet4 X, Vertex ≃ A.val, f z.1 :=
      Fintype.sum_equiv vertexSetEquiv _ _ (by simp)
    _ = 24 * ∑ A : VertexSet4 X, f A := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mark_card, Finset.mul_sum]
    _ = _ := by
      rw [tally_indicator _ (fun _ => by unfold f; split <;> decide)]
      congr 1
      exact tally_eq (fun A => by simp [f])

private theorem rect_max (odd : Odd (Fintype.card X)) :
    tally (fun z : X × X => z.1 ≠ 1 ∧ away 1 z.1 z.1⁻¹ z.2) =
      (Fintype.card X - 1) * (Fintype.card X - 3) := by
  rw [pair_count _ _ _ (fun a ha =>
    free_count 1 a a⁻¹ (Ne.symm ha) (Ne.symm (inv_ne_one.mpr ha)) (distinctA odd ha)), tally_nonid]

private theorem comm_of_rects (odd : Odd (Fintype.card X))
    (h : rectPairs X = (Fintype.card X - 1) * (Fintype.card X - 3)) :
    ∀ a b : X, Commute a b := by
  classical
  intro a b
  by_contra ncomm
  let P (z : X × X) := z.1 ≠ 1 ∧ away 1 z.1 z.1⁻¹ z.2
  have all : tally P = rectPairs X := (rect_max odd).trans h.symm
  have eq := tally_or (p := fun z => P z ∧ Commute z.1 z.2)
    (q := fun z => P z ∧ ¬Commute z.1 z.2) (fun z h k => k.2 h.2)
  rw [tally_eq (q := P) (fun z => by by_cases k : Commute z.1 z.2 <;> simp [k])] at eq
  have e : tally (fun z => P z ∧ Commute z.1 z.2) = rectPairs X :=
    tally_eq (fun z => by simp [P, and_assoc])
  rw [e] at eq
  have pos : 0 < tally (fun z => P z ∧ ¬Commute z.1 z.2) := by
    apply Finset.card_pos.mpr
    refine ⟨(a,b), roster_mem.mpr ⟨?_, ncomm⟩⟩
    change a ≠ 1 ∧ away 1 a a⁻¹ b
    refine ⟨?_,?_,?_,?_⟩ <;> intro r <;> subst_vars <;>
      simp [Commute, SemiconjBy] at ncomm
  omega

theorem odd_four_rows {Y : Type} [Group Y] [Fintype Y] [DecidableEq Y]
    (oddX : Odd (Fintype.card X)) (size : Fintype.card X = Fintype.card Y)
    (three : elementsOfOrder X 3 = elementsOfOrder Y 3)
    (comm : ∀ a b : X, Commute a b)
    (profile : ∀ r : ℕ, 0 < r → r < 4 → testCount X r = testCount Y r) :
    ∀ a b : Y, Commute a b := by
  have oddY := size ▸ oddX
  have w1 := wsum_row oddX (r := 1) (by decide) (by decide)
  have w2 := wsum_row oddX (r := 2) (by decide) (by decide)
  have w3 := wsum_row oddX (r := 3) (by decide) (by decide)
  have z1 := wsum_row oddY (r := 1) (by decide) (by decide)
  have z2 := wsum_row oddY (r := 2) (by decide) (by decide)
  have z3 := wsum_row oddY (r := 3) (by decide) (by decide)
  rw [profile 1 (by decide) (by decide)] at w1
  rw [profile 2 (by decide) (by decide)] at w2
  rw [profile 3 (by decide) (by decide)] at w3
  have hX := wsum_pointwise (groupBounds oddX)
  have hY := wsum_pointwise (groupBounds oddY)
  have tri : wsum (triangle (A := Finset X)) = wsum (triangle (A := Finset Y)) := by
    rw [wsum_triangle oddX, wsum_triangle oddY, size, three]
  have pathEq : wsum (path (A := Finset X)) = wsum (path (A := Finset Y)) := by
    rw [wsum_path oddX, wsum_path oddY, size, three]
  have dp : wsum (twoPaths (A := Finset X)) = wsum (twoPaths (A := Finset Y)) := by
    have hx := hX.2
    have hy := hY.2
    change _ + _ = wsum (fun c : Edge → Finset X => 4 * triangle c + 12 * path c) at hx
    change _ + _ = wsum (fun c : Edge → Finset Y => 4 * triangle c + 12 * path c) at hy
    simp only [wsum_add, wsum_mul] at hx hy
    rw [tri, pathEq, w3.trans z3.symm] at hx
    omega
  have pairEq : wsum (matchingMatching (A := Finset X)) =
      wsum (matchingMatching (A := Finset Y)) := by
    have hx := hX.1
    have hy := hY.1
    change _ + _ + wsum (fun c : Edge → Finset X => 3 * matchingMatching c +
      6 * wedgeSquare c + 12 * matchingWedge c + 24 * wedgeTriangle c + 12 * triangle c) =
      _ + wsum (fun c : Edge → Finset X => 3 * match4 c + 12 * star4 c + 12 * twoPaths c) at hx
    change _ + _ + wsum (fun c : Edge → Finset Y => 3 * matchingMatching c +
      6 * wedgeSquare c + 12 * matchingWedge c + 24 * wedgeTriangle c + 12 * triangle c) =
      _ + wsum (fun c : Edge → Finset Y => 3 * match4 c + 12 * star4 c + 12 * twoPaths c) at hy
    simp only [wsum_add, wsum_mul] at hx hy
    rw [w1.trans z1.symm, w2.trans z2.symm, dp, tri, wsum_ws oddX, wsum_mw oddX,
      wsum_wp oddX, wsum_m oddX, wsum_wedge oddX, Fintype.card_embedding_eq,
      size, three, ← wsum_mw oddY, ← wsum_wp oddY, ← wsum_m oddY, ← wsum_wedge oddY,
      ← wsum_ws oddY, ← Fintype.card_embedding_eq] at hx
    omega
  rw [wsum_mm oddX, wsum_mm oddY, size] at pairEq
  have eq := Nat.eq_of_mul_eq_mul_left Fintype.card_pos pairEq
  apply comm_of_rects oddY
  rw [← eq, ← size, ← rect_max oddX]
  exact tally_eq (fun z => by simp [comm z.1 z.2])

end OMA.P_mo_314068_R2_H1

namespace OMA.P_mo_314068_R2_H1

open OMA.S_mo_314068

private theorem order_tally_eq (X : Type) [Group X] [Fintype X] [DecidableEq X] (r : ℕ) :
    elementsOfOrder X r = (Finset.univ.filter (fun a : X => orderOf a = r)).card := by
  unfold elementsOfOrder tally
  congr 1
  ext a
  simp only [roster_mem, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem row_eq (X : Type) [Group X] [Fintype X] [DecidableEq X] {r : ℕ} (hr : r ≤ 4) :
    testCount X r = goodCount X 4 (4-r) := by
  classical
  change testCount X r = tally (fun A : Finset X => IsGood A 4 (4-r))
  unfold testCount
  apply tally_eq
  intro A
  unfold IsGood
  apply and_congr_right
  intro _
  apply exists_congr
  intro g
  omega

theorem oddRecognition : OMA.R_mo_314068_R2_H1_R1.H1 := by
  intro G H _ _ _ _ _ _ odd sz three comm g1 g2 g3 a b
  apply odd_four_rows odd sz _ comm _ a b
  · rwa [order_tally_eq, order_tally_eq]
  · intro r pos hi
    rw [row_eq G hi.le, row_eq H hi.le]
    interval_cases r <;> first | exact g1 | exact g2 | exact g3

end OMA.P_mo_314068_R2_H1

theorem OMA.solution : OMA.R_mo_314068_R2_H1_R1.H1 :=
  OMA.P_mo_314068_R2_H1.oddRecognition
