import OMAReductions.R_mo_191526_R3

-- Reduction mo-191526.R3.H1.R3 of step mo-191526.R3.H1
-- Credit: @Aranduil

/-!
# Excluding pyramids and extending a path in a local graph

Source: https://mathoverflow.net/questions/191526 and the reduction by @jangsa
at https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191526.R3.lean.
For the pyramid in a related graph argument see A. A. Makhnev,
https://www.mathnet.ru/eng/fpm635 §3. We give a separate proof here.

Call two blocks adjacent if their intersection is a singleton. The graph
induced by the neighbours of A is 2-regular. A four-cycle there would give
a pyramid. To exclude it, count the external common neighbours of opposite
and consecutive rim pairs separately. Two pointwise integer inequalities
bound the squared norm and both signs of a vector modulo three. Its block
sums are multiples of three, which contradicts the incidence moments.

If the edge AB is not in a four-clique, we have an induced local path C-B-D.
Extend it at both ends. Two common neighbours per edge rule out a short
chord, and the pyramid obstruction rules out a four-cycle. The five
vertices E-C-B-D-G therefore induce a pentagon or a path. The two
remaining hypotheses exclude precisely these six-block configurations.
-/

namespace OMA.R_mo_191526_R3_H1_R3

open Finset OMA.S_mo_191526

/-- The neighbourhood of A has no induced pentagon E-C-B-D-G. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun X => p ∈ X).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun X => p ∈ X ∧ q ∈ X).card = 13) →
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, ∀ E ∈ F, ∀ G ∈ F,
      (A ∩ B).card = 1 → (A ∩ C).card = 1 → (A ∩ D).card = 1 →
      (A ∩ E).card = 1 → (A ∩ G).card = 1 →
      (C ∩ E).card = 1 → (B ∩ C).card = 1 →
      (B ∩ D).card = 1 → (D ∩ G).card = 1 →
      (B ∩ E).card = 4 → (B ∩ G).card = 4 → (C ∩ D).card = 4 →
      (D ∩ E).card = 4 → (C ∩ G).card = 4 → (E ∩ G).card = 1 → False

/-- The neighbourhood of A has no induced five-vertex path E-C-B-D-G. -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun X => p ∈ X).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun X => p ∈ X ∧ q ∈ X).card = 13) →
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, ∀ E ∈ F, ∀ G ∈ F,
      (A ∩ B).card = 1 → (A ∩ C).card = 1 → (A ∩ D).card = 1 →
      (A ∩ E).card = 1 → (A ∩ G).card = 1 →
      (C ∩ E).card = 1 → (B ∩ C).card = 1 →
      (B ∩ D).card = 1 → (D ∩ G).card = 1 →
      (B ∩ E).card = 4 → (B ∩ G).card = 4 → (C ∩ D).card = 4 →
      (D ∩ E).card = 4 → (C ∩ G).card = 4 → (E ∩ G).card = 4 → False

open OMA.R_mo_191526_R3

lemma bit_bound (X : Finset (Fin 49)) (i : Fin 49) : 0 ≤ (if i ∈ X then (1 : ℤ) else 0) ∧ (if i ∈ X then (1 : ℤ) else 0) ≤ 1 := by
  split <;> norm_num

lemma bit_card (X : Finset (Fin 49)) : ∑ i, (if i ∈ X then (1 : ℤ) else 0) = (X.card : ℤ) := by
  simp

lemma bit_dot (X Y : Finset (Fin 49)) :
    ∑ i, (if i ∈ X then (1 : ℤ) else 0) * (if i ∈ Y then (1 : ℤ) else 0) = ((X ∩ Y).card : ℤ) :=
  (card_inter_eq X Y).symm

lemma bit_sq (X : Finset (Fin 49)) : ∑ i, (if i ∈ X then (1 : ℤ) else 0) ^ 2 = (X.card : ℤ) := by
  simp only [sq, bit_dot, inter_self]

lemma bit_on (X Y : Finset (Fin 49)) :
    ∑ i ∈ Y, (if i ∈ X then (1 : ℤ) else 0) = ((X ∩ Y).card : ℤ) := by
  rw [inter_comm, ← filter_mem_eq_inter]
  exact sum_boole _ _

lemma deg_on (P : Finset (Finset (Fin 49))) (X : Finset (Fin 49)) :
    ∑ i ∈ X, ((P.filter fun Y => i ∈ Y).card : ℤ) = ∑ Y ∈ P, ((X ∩ Y).card : ℤ) := by
  have one (i : Fin 49) : ((P.filter fun Y => i ∈ Y).card : ℤ) = ∑ Y ∈ P, (if i ∈ Y then (1 : ℤ) else 0) := by
    rw [sum_boole]
  simp only [one]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  rw [bit_on, inter_comm]

lemma group_moments (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (A B C D E : Finset (Fin 49))
    (P : Finset (Finset (Fin 49))) (sub : P ⊆ F) (x y : ℕ)
    (values : ∀ Y ∈ P, (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = x ∧
        (C ∩ Y).card + (E ∩ Y).card = y) :
    (∀ i, 0 ≤ ((P.filter fun Y => i ∈ Y).card : ℤ) ∧ ((P.filter fun Y => i ∈ Y).card : ℤ) ≤ P.card) ∧
    (∑ i, ((P.filter fun Y => i ∈ Y).card : ℤ)) = P.card * (13 : ℤ) ∧
    (∑ i, (if i ∈ A then (1 : ℤ) else 0) * ((P.filter fun Y => i ∈ Y).card : ℤ)) = P.card * (4 : ℤ) ∧
    (∑ i, ((if i ∈ B then (1 : ℤ) else 0) + (if i ∈ D then (1 : ℤ) else 0)) *
        ((P.filter fun Y => i ∈ Y).card : ℤ)) = (P.card : ℤ) * x ∧
    (∑ i, ((if i ∈ C then (1 : ℤ) else 0) + (if i ∈ E then (1 : ℤ) else 0)) *
        ((P.filter fun Y => i ∈ Y).card : ℤ)) = (P.card : ℤ) * y ∧
    (∑ i, ((P.filter fun Y => i ∈ Y).card : ℤ) ^ 2) ≤ (P.card : ℤ) * (P.card * 4 + 9) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (card_filter_le _ _)⟩
  · have eq := point_dot P (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at eq
    rw [← eq, sum_congr rfl (fun Y hY => congrArg (Nat.cast : ℕ → ℤ) (hf.1 Y (sub hY))),
      sum_const, nsmul_eq_mul]
    rfl
  · rw [← point_dot]
    simp only [bit_on]
    rw [sum_congr rfl (fun Y hY => congrArg (Nat.cast : ℕ → ℤ) (values Y hY).1),
      sum_const, nsmul_eq_mul]
    rfl
  · rw [← point_dot]
    simp only [sum_add_distrib, bit_on]
    rw [← sum_add_distrib, sum_congr rfl (fun Y hY => show
        ((B ∩ Y).card : ℤ) + (D ∩ Y).card = x by have := (values Y hY).2.1; omega),
      sum_const, nsmul_eq_mul]
  · rw [← point_dot]
    simp only [sum_add_distrib, bit_on]
    rw [← sum_add_distrib, sum_congr rfl (fun Y hY => show
        ((C ∩ Y).card : ℤ) + (E ∩ Y).card = y by have := (values Y hY).2.2; omega),
      sum_const, nsmul_eq_mul]
  · calc
      _ = ∑ X ∈ P, ∑ i ∈ X, ((P.filter fun Y => i ∈ Y).card : ℤ) := by
        rw [point_dot]
        simp only [sq]
      _ ≤ ∑ X ∈ P, ((P.card : ℤ) * 4 + 9) := by
        refine sum_le_sum ?_
        intro X hX
        rw [deg_on]
        calc
          _ ≤ ∑ Y ∈ P, (4 + if X = Y then (9 : ℤ) else 0) := by
            refine sum_le_sum ?_
            intro Y hY
            by_cases h : X = Y
            · subst Y
              rw [inter_self, hf.1 X (sub hX), if_pos rfl]
              norm_num
            have := hf.2 X (sub hX) Y (sub hY) h
            rw [if_neg h]
            omega
          _ = _ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul]
            simp [hX]
      _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma group_pair (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (P R : Finset (Finset (Fin 49))) (sp : P ⊆ F) (sr : R ⊆ F)
    (hp : P.card = 6) (hr : R.card = 4)
    (disj : ∀ Y ∈ P, Y ∉ R) :
    ∑ i, ((P.filter fun Y => i ∈ Y).card : ℤ) * ((R.filter fun Y => i ∈ Y).card : ℤ) ≤ 96 := by
  calc
    _ = ∑ X ∈ R, ∑ i ∈ X, ((P.filter fun Y => i ∈ Y).card : ℤ) :=
      (point_dot R (fun i => ((P.filter fun Y => i ∈ Y).card : ℤ))).symm
    _ ≤ ∑ X ∈ R, ∑ _Y ∈ P, (4 : ℤ) := by
      refine sum_le_sum ?_
      intro X hX
      rw [deg_on]
      refine sum_le_sum ?_
      intro Y hY
      have ne : X ≠ Y := by rintro rfl; exact disj X hY hX
      have := hf.2 X (sr hX) Y (sp hY) ne
      omega
    _ = _ := by norm_num [hp,hr]

lemma group_residue (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (P : Finset (Finset (Fin 49))) (sub : P ⊆ F) (X : Finset (Fin 49)) (hx : X ∈ F) :
    3 ∣ (∑ i ∈ X, ((P.filter fun Y => i ∈ Y).card : ℤ)) - P.card := by
  have one : ∑ _Y ∈ P, (1 : ℤ) = P.card := by simp
  rw [deg_on, ← one, ← sum_sub_distrib]
  refine Finset.dvd_sum ?_
  intro Y hY
  by_cases ne : X = Y
  · subst Y
    rw [inter_self, hf.1 X hx]
    decide
  have := hf.2 X hx Y (sub hY) ne
  omega

lemma group_reduce (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (P Q : Finset (Finset (Fin 49))) (ps : P ⊆ F) (qs : Q ⊆ F)
    (pc : P.card = 6) (qc : Q.card = 6)
    (B C D E : Finset (Fin 49)) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) (he : E ∈ F)
    (sp : ∑ i, ((P.filter fun Y => i ∈ Y).card : ℤ) = 78) (sq' : ∑ i, ((Q.filter fun Y => i ∈ Y).card : ℤ) = 78) :
    let w := fun i =>
      (((P.filter fun Y => i ∈ Y).card : ℤ) - ((Q.filter fun Y => i ∈ Y).card : ℤ) -
      ((if i ∈ B then (1 : ℤ) else 0) + (if i ∈ D then (1 : ℤ) else 0)) +
      ((if i ∈ C then (1 : ℤ) else 0) + (if i ∈ E then (1 : ℤ) else 0)) + 1) % 3 - 1
    (∀ i, -1 ≤ w i ∧ w i ≤ 1) ∧ (∀ X ∈ F, 3 ∣ ∑ i ∈ X, w i) ∧
    (3 ∣ ∑ i, w i) ∧ (3 ∣ ∑ i, w i ^ 2) := by
  let v (i : Fin 49) :=
    ((P.filter fun Y => i ∈ Y).card : ℤ) - ((Q.filter fun Y => i ∈ Y).card : ℤ) -
      ((if i ∈ B then (1 : ℤ) else 0) + (if i ∈ D then (1 : ℤ) else 0)) +
      ((if i ∈ C then (1 : ℤ) else 0) + (if i ∈ E then (1 : ℤ) else 0))
  let w (i : Fin 49) := (v i + 1) % 3 - 1
  have diff (i : Fin 49) : 3 ∣ w i - v i := by
    unfold w
    omega
  have diffOn (X : Finset (Fin 49)) : 3 ∣ (∑ i ∈ X, w i) - ∑ i ∈ X, v i := by
    rw [← sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => diff i
  have onX (X : Finset (Fin 49)) (hx : X ∈ F) : 3 ∣ ∑ i ∈ X, w i := by
    have d := diffOn X
    simp only [v, sum_add_distrib, sum_sub_distrib, bit_on] at d
    have e (Y : Finset (Fin 49)) (hy : Y ∈ F) : 3 ∣ ((Y ∩ X).card : ℤ) - 1 := by
      by_cases ne : Y = X
      · subst Y
        rw [inter_self, hf.1 X hx]
        decide
      have := hf.2 Y hy X hx ne
      omega
    have b := e B hb
    have c := e C hc
    have d' := e D hd
    have e' := e E he
    have p := group_residue F hf P ps X hx
    have q := group_residue F hf Q qs X hx
    rw [pc] at p
    rw [qc] at q
    omega
  refine ⟨?_, onX, ?_, ?_⟩
  · intro i
    change -1 ≤ w i ∧ w i ≤ 1
    unfold w
    omega
  · change 3 ∣ ∑ i, w i
    have d := diffOn univ
    simp only [v, sum_add_distrib, sum_sub_distrib, bit_card, sp, sq', hf.1 B hb,
      hf.1 C hc, hf.1 D hd, hf.1 E he] at d
    omega
  · change 3 ∣ ∑ i, w i ^ 2
    have diff2 : 3 ∣ (∑ i, w i ^ 2) - ∑ i, w i * v i := by
      rw [← sum_sub_distrib]
      refine Finset.dvd_sum ?_
      intro i _
      rw [sq, ← mul_sub]
      exact dvd_mul_of_dvd_right (diff i) _
    have onP (K : Finset (Finset (Fin 49))) (sub : K ⊆ F) :
        3 ∣ ∑ i, w i * ((K.filter fun Y => i ∈ Y).card : ℤ) := by
      rw [← point_dot]
      exact Finset.dvd_sum fun X hX => onX X (sub hX)
    have onBit (Y : Finset (Fin 49)) (hy : Y ∈ F) : 3 ∣ ∑ i, w i * (if i ∈ Y then (1 : ℤ) else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
      exact onX Y hy
    refine (dvd_sub_left ?_).mp diff2
    simp only [v, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    exact dvd_add (dvd_sub (dvd_sub (onP P ps) (onP Q qs))
      (dvd_add (onBit B hb) (onBit D hd))) (dvd_add (onBit C hc) (onBit E he))

-- The incidence weights below adapt jangsa's pencil_count from mo-191526.R3.

lemma srg_common (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (hb : F.card = 196) (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B : Finset (Fin 49)) (ha : A ∈ F) (hb' : B ∈ F) (one : (A ∩ B).card = 1) :
    (F.filter fun C => (A ∩ C).card = 1 ∧ (B ∩ C).card = 1).card = 2 := by
  have incid (D : Finset (Fin 49)) (P : Finset (Finset (Fin 49))) :
      (∑ C ∈ P, (D ∩ C).card) = ∑ p ∈ D, (P.filter fun C => p ∈ C).card := by
    calc
      _ = ∑ C ∈ P, ∑ p ∈ D, if p ∈ C then (1 : ℕ) else 0 := by
        simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
  have weights (D : Finset (Fin 49)) (hd : D ∈ F)
      (P : Finset (Finset (Fin 49))) (sub : P ⊆ F) :
      (∑ C ∈ P, (D ∩ C).card) + 3 * (P.filter fun C => (D ∩ C).card = 1).card =
      P.card * 4 + if D ∈ P then 9 else 0 := by
    have e : (∑ C ∈ P, ((D ∩ C).card + 3 * (if (D ∩ C).card = 1 then 1 else 0))) =
        ∑ C ∈ P, (4 + if D = C then 9 else 0) := by
      refine sum_congr rfl fun C hc => ?_
      by_cases h : D = C
      · subst C
        simp [hf.1 D hd]
      · rcases hf.2 D hd C (sub hc) h with eq | eq <;> simp [h, eq]
    simpa only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
      smul_eq_mul, sum_ite_eq] using e
  let N := F.filter fun C => (A ∩ C).card = 1
  have deg : N.card = 39 := by
    have w := weights A ha F (Subset.refl _)
    rw [incid, hb, if_pos ha] at w
    simp only [reg, sum_const, smul_eq_mul, hf.1 A ha] at w
    unfold N
    omega
  have count (p : Fin 49) :
      (N.filter fun C => p ∈ C).card + (if p ∈ A then 10 else 0) = 13 := by
    unfold N
    rw [filter_filter]
    have swap (C : Finset (Fin 49)) : ((A ∩ C).card = 1 ∧ p ∈ C) ↔ (p ∈ C ∧ (A ∩ C).card = 1) := and_comm
    simp_rw [swap]
    by_cases h : p ∈ A
    · rw [pencil_count F reg pairs hf.1 hf.2 A ha p h, if_pos h]
    · let P := F.filter fun C => p ∈ C
      have hp : A ∉ P := fun t => h (mem_filter.mp t).2
      have c (q : Fin 49) (hq : q ∈ A) :
          (P.filter fun C => q ∈ C).card = 13 := by
        unfold P
        rw [filter_filter, pairs p q (fun k => h (k.symm ▸ hq))]
      have w := weights A ha P (filter_subset _ _)
      rw [incid, sum_congr rfl c, sum_const, smul_eq_mul, hf.1 A ha, if_neg hp] at w
      unfold P at w
      rw [reg, filter_filter] at w
      rw [if_neg h]
      omega
  have sumN := sum_congr (s₁ := B) rfl (fun p _ => count p)
  rw [sum_add_distrib, ← incid, sum_const, smul_eq_mul, hf.1 B hb',
    ← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, one, smul_eq_mul] at sumN
  have hBN : B ∈ N := mem_filter.mpr ⟨hb', one⟩
  have w := weights B hb' N (filter_subset _ _)
  rw [deg, if_pos hBN] at w
  unfold N at w sumN
  rw [filter_filter] at w
  omega

-- The incidence weights below adapt jangsa's pencil_count from mo-191526.R3.

lemma srg_common_four (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (hb : F.card = 196) (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B : Finset (Fin 49)) (ha : A ∈ F) (hb' : B ∈ F) (four : (A ∩ B).card = 4) :
    (F.filter fun C => (A ∩ C).card = 1 ∧ (B ∩ C).card = 1).card = 9 := by
  have incid (D : Finset (Fin 49)) (P : Finset (Finset (Fin 49))) :
      (∑ C ∈ P, (D ∩ C).card) = ∑ p ∈ D, (P.filter fun C => p ∈ C).card := by
    calc
      _ = ∑ C ∈ P, ∑ p ∈ D, if p ∈ C then (1 : ℕ) else 0 := by
        simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
  have weights (D : Finset (Fin 49)) (hd : D ∈ F)
      (P : Finset (Finset (Fin 49))) (sub : P ⊆ F) :
      (∑ C ∈ P, (D ∩ C).card) + 3 * (P.filter fun C => (D ∩ C).card = 1).card =
      P.card * 4 + if D ∈ P then 9 else 0 := by
    have e : (∑ C ∈ P, ((D ∩ C).card + 3 * (if (D ∩ C).card = 1 then 1 else 0))) =
        ∑ C ∈ P, (4 + if D = C then 9 else 0) := by
      refine sum_congr rfl fun C hc => ?_
      by_cases h : D = C
      · subst C
        simp [hf.1 D hd]
      · rcases hf.2 D hd C (sub hc) h with eq | eq <;> simp [h, eq]
    simpa only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
      smul_eq_mul, sum_ite_eq] using e
  let N := F.filter fun C => (A ∩ C).card = 1
  have deg : N.card = 39 := by
    have w := weights A ha F (Subset.refl _)
    rw [incid, hb, if_pos ha] at w
    simp only [reg, sum_const, smul_eq_mul, hf.1 A ha] at w
    unfold N
    omega
  have count (p : Fin 49) :
      (N.filter fun C => p ∈ C).card + (if p ∈ A then 10 else 0) = 13 := by
    unfold N
    rw [filter_filter]
    have swap (C : Finset (Fin 49)) : ((A ∩ C).card = 1 ∧ p ∈ C) ↔ (p ∈ C ∧ (A ∩ C).card = 1) := and_comm
    simp_rw [swap]
    by_cases h : p ∈ A
    · rw [pencil_count F reg pairs hf.1 hf.2 A ha p h, if_pos h]
    · let P := F.filter fun C => p ∈ C
      have hp : A ∉ P := fun t => h (mem_filter.mp t).2
      have c (q : Fin 49) (hq : q ∈ A) :
          (P.filter fun C => q ∈ C).card = 13 := by
        unfold P
        rw [filter_filter, pairs p q (fun k => h (k.symm ▸ hq))]
      have w := weights A ha P (filter_subset _ _)
      rw [incid, sum_congr rfl c, sum_const, smul_eq_mul, hf.1 A ha, if_neg hp] at w
      unfold P at w
      rw [reg, filter_filter] at w
      rw [if_neg h]
      omega
  have sumN := sum_congr (s₁ := B) rfl (fun p _ => count p)
  rw [sum_add_distrib, ← incid, sum_const, smul_eq_mul, hf.1 B hb',
    ← sum_filter, filter_mem_eq_inter, inter_comm, sum_const, four, smul_eq_mul] at sumN
  have hBN : B ∉ N := fun h => by
    have he := (mem_filter.mp h).2
    rw [four] at he
    exact (by decide : (4 : ℕ) ≠ 1) he
  have w := weights B hb' N (filter_subset _ _)
  rw [deg, if_neg hBN] at w
  unfold N at w sumN
  rw [filter_filter] at w
  omega

lemma pyramid_pqr (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (size : F.card = 196) (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B C D E : Finset (Fin 49))
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) (he : E ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (ad : (A ∩ D).card = 1)
    (ae : (A ∩ E).card = 1) (bc : (B ∩ C).card = 1) (bd : (B ∩ D).card = 4)
    (be : (B ∩ E).card = 1) (cd : (C ∩ D).card = 1) (ce : (C ∩ E).card = 4)
    (de : (D ∩ E).card = 1)
    (cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C ∨ i ∈ D ∨ i ∈ E) :
    ∃ P Q R : Finset (Finset (Fin 49)),
      P ⊆ F ∧ Q ⊆ F ∧ R ⊆ F ∧ P.card = 6 ∧ Q.card = 6 ∧ R.card = 4 ∧
      (∀ Y ∈ P, (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = 2 ∧
        (C ∩ Y).card + (E ∩ Y).card = 8) ∧
      (∀ Y ∈ Q, (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = 8 ∧
        (C ∩ Y).card + (E ∩ Y).card = 2) ∧
      (∀ Y ∈ R, (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = 5 ∧
        (C ∩ Y).card + (E ∩ Y).card = 5) := by
  have distinct (X Y : Finset (Fin 49)) (hx : X ∈ F) (h : (X ∩ Y).card ≠ 13) :
      X ≠ Y := by
    rintro rfl
    simp [hf.1 X hx] at h
  have ba : (B ∩ A).card = 1 := by rw [inter_comm, ab]
  have ca : (C ∩ A).card = 1 := by rw [inter_comm, ac]
  have da : (D ∩ A).card = 1 := by rw [inter_comm, ad]
  have ea : (E ∩ A).card = 1 := by rw [inter_comm, ae]
  have cb : (C ∩ B).card = 1 := by rw [inter_comm, bc]
  have dc : (D ∩ C).card = 1 := by rw [inter_comm, cd]
  have eb : (E ∩ B).card = 1 := by rw [inter_comm, be]
  have ed : (E ∩ D).card = 1 := by rw [inter_comm, de]
  have coverSum (Y : Finset (Fin 49)) (hy : Y ∈ F) :
      13 ≤ (A ∩ Y).card + (B ∩ Y).card + (C ∩ Y).card + (D ∩ Y).card + (E ∩ Y).card := by
    have le : Y ⊆ A ∩ Y ∪ B ∩ Y ∪ C ∩ Y ∪ D ∩ Y ∪ E ∩ Y := by
      intro i hi
      simp only [mem_union, mem_inter, hi, and_true]
      rcases cover i with h|h|h|h|h <;> simp [h]
    rw [← hf.1 Y hy]
    exact (card_le_card le).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
  let P := (F.filter fun Y => (B ∩ Y).card = 1 ∧ (D ∩ Y).card = 1) \ {A,C,E}
  let Q := (F.filter fun Y => (C ∩ Y).card = 1 ∧ (E ∩ Y).card = 1) \ {A,B,D}
  have subP : P ⊆ F := sdiff_subset.trans (filter_subset _ _)
  have subQ : Q ⊆ F := sdiff_subset.trans (filter_subset _ _)
  have cp : P.card = 6 := by
    have sub : ({A,C,E} : Finset _) ⊆
        F.filter fun Y => (B ∩ Y).card = 1 ∧ (D ∩ Y).card = 1 := by
      simp [insert_subset_iff, ha, hc, he, ba, da, bc, dc, be, de]
    have three : ({A,C,E} : Finset _).card = 3 := by
      simp [distinct A C ha (by rw [ac]; decide), distinct A E ha (by rw [ae]; decide),
        distinct C E hc (by rw [ce]; decide)]
    unfold P
    rw [card_sdiff_of_subset sub, three, srg_common_four F hf size reg pairs B D hb hd bd]
  have cq : Q.card = 6 := by
    have sub : ({A,B,D} : Finset _) ⊆
        F.filter fun Y => (C ∩ Y).card = 1 ∧ (E ∩ Y).card = 1 := by
      simp [insert_subset_iff, ha, hb, hd, ca, ea, cb, eb, cd, ed]
    have three : ({A,B,D} : Finset _).card = 3 := by
      simp [distinct A B ha (by rw [ab]; decide), distinct A D ha (by rw [ad]; decide),
        distinct B D hb (by rw [bd]; decide)]
    unfold Q
    rw [card_sdiff_of_subset sub, three, srg_common_four F hf size reg pairs C E hc he ce]
  have hp (Y : Finset (Fin 49)) (hy : Y ∈ P) :
      (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = 2 ∧
        (C ∩ Y).card + (E ∩ Y).card = 8 := by
    obtain ⟨mem, out⟩ := mem_sdiff.mp hy
    obtain ⟨h,by',dy⟩ := mem_filter.mp mem
    simp only [mem_insert, mem_singleton, not_or] at out
    have ay := hf.2 A ha Y h (Ne.symm out.1)
    have cy := hf.2 C hc Y h (Ne.symm out.2.1)
    have ey := hf.2 E he Y h (Ne.symm out.2.2)
    have cov := coverSum Y h
    omega
  have hq (Y : Finset (Fin 49)) (hy : Y ∈ Q) :
      (A ∩ Y).card = 4 ∧ (B ∩ Y).card + (D ∩ Y).card = 8 ∧
        (C ∩ Y).card + (E ∩ Y).card = 2 := by
    obtain ⟨mem, out⟩ := mem_sdiff.mp hy
    obtain ⟨h,cy,ey⟩ := mem_filter.mp mem
    simp only [mem_insert, mem_singleton, not_or] at out
    have ay := hf.2 A ha Y h (Ne.symm out.1)
    have by' := hf.2 B hb Y h (Ne.symm out.2.1)
    have dy := hf.2 D hd Y h (Ne.symm out.2.2)
    have cov := coverSum Y h
    omega
  have rim (U V X Z : Finset (Fin 49)) (hu : U ∈ F) (hv : V ∈ F)
      (hx : X ∈ F) (hz : Z ∈ F)
      (uv : (U ∩ V).card = 1) (ux : (U ∩ X).card = 4) (vz : (V ∩ Z).card = 4)
      (sum : ∀ Y ∈ F, 13 ≤ (A ∩ Y).card + (U ∩ Y).card + (V ∩ Y).card +
        (X ∩ Y).card + (Z ∩ Y).card) :
      ∃ Y ∈ F, (A ∩ Y).card = 4 ∧ (U ∩ Y).card = 1 ∧ (V ∩ Y).card = 1 ∧
        (X ∩ Y).card = 4 ∧ (Z ∩ Y).card = 4 := by
    let N := F.filter fun Y => (U ∩ Y).card = 1 ∧ (V ∩ Y).card = 1
    have cardN : N.card = 2 := srg_common F hf size reg pairs U V hu hv uv
    obtain ⟨Y,hy,ne⟩ : ∃ Y ∈ N, Y ≠ A := by
      by_contra! h
      have sub : N ⊆ {A} := fun y hy => mem_singleton.mpr (h y hy)
      have := card_le_card sub
      rw [cardN, card_singleton] at this
      omega
    obtain ⟨h,uy,vy⟩ := mem_filter.mp hy
    have ay := hf.2 A ha Y h ne.symm
    have xy := hf.2 X hx Y h (by rintro rfl; omega)
    have zy := hf.2 Z hz Y h (by rintro rfl; omega)
    have cov := sum Y h
    exact ⟨Y,h,by omega,uy,vy,by omega,by omega⟩
  have db : (D ∩ B).card = 4 := by rw [inter_comm, bd]
  have ec : (E ∩ C).card = 4 := by rw [inter_comm, ce]
  obtain ⟨J,hj,aj,bj,cj,dj,ej⟩ := rim B C D E hb hc hd he bc bd ce coverSum
  obtain ⟨K,hk,ak,bk,ek,dk,ck⟩ :=
    rim B E D C hb he hd hc be bd ec (fun Y h => by have := coverSum Y h; omega)
  obtain ⟨L,hl,al,dl,cl,bl,el⟩ :=
    rim D C B E hd hc hb he dc db ce (fun Y h => by have := coverSum Y h; omega)
  obtain ⟨M,hm,am,dm,em,bm,cm⟩ :=
    rim D E B C hd he hb hc de db ec (fun Y h => by have := coverSum Y h; omega)
  have diff (U V X : Finset (Fin 49)) (u : (X ∩ U).card = 1) (v : (X ∩ V).card = 4) :
      U ≠ V := by rintro rfl; omega
  refine ⟨P,Q,{J,K,L,M},subP,subQ,?_,cp,cq,?_,hp,hq,?_⟩
  · simp [insert_subset_iff, hj,hk,hl,hm]
  · simp [diff J K C cj ck, diff J L B bj bl, diff J M B bj bm, diff K L B bk bl,
      diff K M B bk bm, diff L M C cl cm]
  · intro Y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> omega

/-- Transfer a certificate on the small box to the corresponding signed inputs. -/
lemma liftCert (T : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop)
    (test : ∀ a : Fin 2, ∀ b c : Fin 3,
      (1 ≤ a.val + b.val + c.val ∧ a.val + b.val + c.val ≤ 2) →
      ∀ p q : Fin 7, ∀ r : Fin 5, T a.val b.val c.val p.val q.val r.val)
    (a b c p q r : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 2) (hc : 0 ≤ c ∧ c ≤ 2)
    (habc : 1 ≤ a + b + c ∧ a + b + c ≤ 2)
    (hp : 0 ≤ p ∧ p ≤ 6) (hq : 0 ≤ q ∧ q ≤ 6) (hr : 0 ≤ r ∧ r ≤ 4) :
    T a b c p q r := by
  have t := test ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ⟨c.toNat, by omega⟩
      (by dsimp; omega) ⟨p.toNat, by omega⟩ ⟨q.toNat, by omega⟩ ⟨r.toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hc.1,
    Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hq.1, Int.toNat_of_nonneg hr.1] using t

/- The two inequalities are scaled by two to use only integer coefficients.
The terms involving only a,b,c encode the intercept for each of the eight
possible incidence types. The remaining monomials have known global moments.
Swapping the opposite pairs gives the lower bound on the other sign. -/
set_option maxHeartbeats 1600000 in
lemma pyramidLP (a b c p q r : Fin 49 → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 2)
    (habc : ∀ i, 1 ≤ a i + b i + c i ∧ a i + b i + c i ≤ 2)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 6) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 6)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 4)
    (sa : ∑ i, a i = 13) (sb : ∑ i, b i = 26) (sc : ∑ i, c i = 26)
    (sbb : ∑ i, b i ^ 2 = 34) (scc : ∑ i, c i ^ 2 = 34)
    (sab : ∑ i, a i * b i = 2) (sac : ∑ i, a i * c i = 2) (sbc : ∑ i, b i * c i = 4)
    (sp : ∑ i, p i = 78) (sap : ∑ i, a i * p i = 24)
    (sbp : ∑ i, b i * p i = 12) (scp : ∑ i, c i * p i = 48)
    (sq' : ∑ i, q i = 78) (saq : ∑ i, a i * q i = 24)
    (sbq : ∑ i, b i * q i = 48) (scq : ∑ i, c i * q i = 12)
    (sr : ∑ i, r i = 52) (sar : ∑ i, a i * r i = 16)
    (sbr : ∑ i, b i * r i = 20) (scr : ∑ i, c i * r i = 20)
    (spp : ∑ i, p i ^ 2 ≤ 198) (sqq : ∑ i, q i ^ 2 ≤ 198) (srr : ∑ i, r i ^ 2 ≤ 100)
    (spr : ∑ i, p i * r i ≤ 96) (sqr : ∑ i, q i * r i ≤ 96) :
    let w := fun i => (p i - q i - b i + c i + 1) % 3 - 1
    (∑ i, w i ^ 2) ≤ 10 ∧ 2 ≤ (univ.filter fun i => w i = 1).card ∧
      2 ≤ (univ.filter fun i => w i = -1).card := by
  let pyrUpper (a b c p q r : ℤ) :=
      -(84 * a) - 133 * b - 133 * c + 65 * b ^ 2 + 65 * c ^ 2 + 146 * (a * b) +
        146 * (a * c) + 136 * (b * c) +
      50 * p - 24 * (a * p) - 36 * (b * p) - 20 * (c * p) +
      50 * q - 24 * (a * q) - 20 * (b * q) - 36 * (c * q) +
      42 * r - 16 * (a * r) - 20 * (b * r) - 20 * (c * r) -
      4 * p ^ 2 - 4 * q ^ 2 - 2 * r ^ 2 - 4 * (p * r) - 4 * (q * r)

  let pyrLower (a b c p q r : ℤ) :=
      -(84 * a) - 124 * b - 147 * c + 60 * b ^ 2 + 71 * c ^ 2 + 144 * (a * b) +
        158 * (a * c) + 140 * (b * c) +
      54 * p - 28 * (a * p) - 38 * (b * p) - 20 * (c * p) +
      44 * q - 18 * (a * q) - 16 * (b * q) - 34 * (c * q) +
      42 * r - 16 * (a * r) - 20 * (b * r) - 20 * (c * r) -
      4 * p ^ 2 - 4 * q ^ 2 - 2 * r ^ 2 - 4 * (p * r) - 4 * (q * r)

  let pyrResidue (b c p q : ℤ) := (p - q - b + c + 1) % 3 - 1

  have certInt := liftCert (fun a b c p q r =>
    pyrUpper a b c p q r ≤ -2 * pyrResidue b c p q ^ 2 ∧
    pyrLower a b c p q r ≤ 2 * (if pyrResidue b c p q = 1 then 1 else 0)) (by
      dsimp only [pyrUpper, pyrLower, pyrResidue]
      decide +kernel)
  let w := fun i => pyrResidue (b i) (c i) (p i) (q i)
  have cert (i : Fin 49) :=
    certInt (a i) (b i) (c i) (p i) (q i) (r i) (ha i) (hb i) (hc i) (habc i) (hp i) (hq i) (hr i)
  have neg (i : Fin 49) : pyrLower (a i) (c i) (b i) (q i) (p i) (r i) ≤
      2 * (if w i = -1 then 1 else 0) := by
    have swap : pyrResidue (c i) (b i) (q i) (p i) = 1 ↔ w i = -1 := by
      unfold w pyrResidue
      omega
    simp only [← swap]
    exact (certInt (a i) (c i) (b i) (q i) (p i) (r i) (ha i) (hc i) (hb i)
      (by have := habc i; omega) (hq i) (hp i) (hr i)).2
  have bc : ∑ i, c i * b i = 4 := by simpa only [mul_comm] using sbc
  have upper := sum_le_sum (s := univ) (fun i _ => (cert i).1)
  have lower := sum_le_sum (s := univ) (fun i _ => (cert i).2)
  have lower' := sum_le_sum (s := univ) (fun i _ => neg i)
  simp only [pyrUpper, pyrLower, sum_add_distrib, sum_sub_distrib, sum_neg_distrib,
    ← mul_sum, sum_boole, sa, sb, sc, sbb, scc, sab, sac, sbc, bc, sp, sap, sbp, scp,
    sq', saq, sbq, scq, sr, sar, sbr, scr] at upper lower lower'
  change (∑ i, w i ^ 2) ≤ 10 ∧ 2 ≤ (univ.filter fun i => w i = 1).card ∧
      2 ≤ (univ.filter fun i => w i = -1).card
  unfold w at lower' ⊢
  exact ⟨by linarith only [upper, spp, sqq, srr, spr, sqr],
    by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191526.R3.lean (via LTS Wiki)
-- Credit: @jangsa (the point_dot and degree_sums identities, and the calculation through a point)
/-- The three positive entries would all belong to thirteen common blocks.
At each such entry the degree in that subfamily differs from three by ten,
already exceeding the total squared deviation allowed by pair intersections. -/
lemma noSix (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (z : Fin 49 → ℤ) (zs : ∑ i, z i = 0) (z2 : ∑ i, z i ^ 2 = 6)
    (zb : ∀ i, -1 ≤ z i ∧ z i ≤ 1) (zd : ∀ E ∈ F, 3 ∣ ∑ i ∈ E, z i) : False := by
  let P := univ.filter fun i => z i = 1
  have hp : P.card = 3 := by
    have e (i : Fin 49) (_ : i ∈ univ) :
        z i ^ 2 + z i = 2 * (if z i = 1 then 1 else 0) := by
      have cases : z i = -1 ∨ z i = 0 ∨ z i = 1 := by have := zb i; omega
      rcases cases with h|h|h <;> rw [h] <;> decide
    have t := sum_congr rfl e
    rw [sum_add_distrib, z2, zs, ← mul_sum, sum_boole] at t
    unfold P
    omega
  obtain ⟨p,hpP,q,hqP,hpq⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let L := F.filter fun A => P ⊆ A
  have through : (∑ A ∈ F with p ∈ A, ∑ i ∈ A, z i) = 39 := by
    rw [point_dot]
    have term (i : Fin 49) (_ : i ∈ univ) :
        z i * ((((F.filter fun A => p ∈ A).filter fun A => i ∈ A).card) : ℤ) =
        z i * 13 + if p = i then 39 else 0 := by
      by_cases h : p = i
      · subst i
        rw [filter_filter]
        simp only [and_self, reg, if_true, (mem_filter.mp hpP).2]
        norm_num
      rw [filter_filter, pairs p i h, if_neg h, add_zero]
      rfl
    rw [sum_congr rfl term, sum_add_distrib, ← sum_mul, zs]
    simp
  have lower : 39 ≤ (L.card : ℤ) * 3 := by
    rw [← through]
    calc
      _ ≤ ∑ A ∈ F with p ∈ A, if P ⊆ A then (3 : ℤ) else 0 := by
        refine sum_le_sum ?_
        intro A hA
        have upper : (∑ i ∈ A, z i) ≤ ((A ∩ P).card : ℤ) := by
          rw [← filter_mem_eq_inter, ← sum_boole]
          refine sum_le_sum ?_
          intro i _
          simp only [P, mem_filter, mem_univ, true_and]
          have := zb i
          split_ifs <;> omega
        split_ifs with h
        · rw [inter_eq_right.mpr h, hp] at upper
          exact upper
        have lt : (A ∩ P).card < P.card := by
          apply card_lt_card
          exact ⟨inter_subset_right, fun h' => h (h'.trans inter_subset_left)⟩
        have div := zd A (mem_filter.mp hA).1
        omega
      _ = (L.card : ℤ) * 3 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
        have eq : (F.filter fun A => p ∈ A ∧ P ⊆ A) = L := by
          ext A
          simp only [L, mem_filter]
          exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.2 hpP,h.2⟩⟩
        rw [eq]
  have upper : L.card ≤ 13 := by
    rw [← pairs p q hpq]
    apply card_le_card
    intro A h
    obtain ⟨ha, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha, he hpP, he hqP⟩
  have lh : L.card = 13 := by omega
  let d (i : Fin 49) : ℤ := (L.filter fun A => i ∈ A).card
  have same (A) (ha : A ∈ L) (B) (hb : B ∈ L) (ne : A ≠ B) :
      ((A ∩ B).card : ℤ) = 4 := by
    obtain ⟨af, pa⟩ := mem_filter.mp ha
    obtain ⟨bf, pb⟩ := mem_filter.mp hb
    have hl := card_le_card (subset_inter pa pb)
    rcases hf.2 A af B bf ne with bad | good <;> omega
  obtain ⟨ds,d2⟩ := degree_sums L 4 (fun A ha => hf.1 A (mem_filter.mp ha).1)
    same d (fun _ => rfl)
  rw [lh] at ds d2
  have total : ∑ i, (d i - 3)^2 = 220 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ds, d2]
    norm_num
  have large : (P.card : ℤ) * 100 ≤ ∑ i, (d i - 3)^2 := by
    calc
      _ = ∑ _i ∈ P, (100 : ℤ) := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ P, (d i - 3)^2 := by
        refine sum_congr rfl ?_
        intro i hi
        have every : ∀ A ∈ L, i ∈ A := fun _ h => (mem_filter.mp h).2 hi
        unfold d
        rw [filter_true_of_mem every, lh]
        norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ => sq_nonneg _)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191526.R3.lean (via LTS Wiki)
-- Credit: @jangsa (adapted from nonnegative_products and concurrent)
lemma noNine (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (z : Fin 49 → ℤ) (zs : ∑ i, z i = 3) (z2 : ∑ i, z i ^ 2 = 9)
    (div : ∀ A ∈ F, 3 ∣ ∑ i ∈ A, z i)
    (zn : 2 ≤ (univ.filter fun i => z i = -1).card) : False := by
  obtain ⟨p,hp,r,hr,h⟩ := one_lt_card.mp zn
  have zp := (mem_filter.mp hp).2
  have zr := (mem_filter.mp hr).2
  have nonneg : ∀ A ∈ F, 0 ≤ ∑ i ∈ A, z i := by
    let x (A : Finset (Fin 49)) := ∑ i ∈ A, z i
    have div (A) (ha : A ∈ F) : 3 ∣ x A := div A ha
    have first : ∑ A ∈ F, x A = 156 := by
      unfold x
      rw [point_dot]
      simp only [reg, ← sum_mul, zs]
      norm_num
    have second : ∑ A ∈ F, (x A)^2 = 468 := by
      calc
        _ = ∑ A ∈ F, ∑ i, z i * (if i ∈ A then x A else 0) := by
          refine sum_congr rfl fun A _ => ?_
          simp only [mul_ite, mul_zero]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, sq]
        _ = ∑ i, (39 * z i ^ 2 + 39 * z i) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, ← sum_filter]
          change z i * (∑ A ∈ F with i ∈ A, ∑ j ∈ A, z j) = _
          rw [through_point F z reg pairs zs i]
          ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, z2, zs]; norm_num
    have zero : ∑ A ∈ F, ((x A)^2 - 3 * x A) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, first, second]
      norm_num
    have nonneg (A) (ha : A ∈ F) : 0 ≤ (x A)^2 - 3 * x A := by
      rcases show x A ≤ 0 ∨ 3 ≤ x A by have := div A ha; omega with h | h
      · nlinarith
      · nlinarith
    intro A ha
    have h := (sum_eq_zero_iff_of_nonneg nonneg).mp zero A ha
    change 0 ≤ x A
    nlinarith
  have eq := through_point F z reg pairs zs p
  rw [zp] at eq
  norm_num at eq
  have zero := (sum_eq_zero_iff_of_nonneg (fun A ha => nonneg A (mem_filter.mp ha).1)).mp eq
  let L := F.filter fun A => p ∈ A ∧ r ∈ A
  have lh : L.card = 13 := pairs p r h
  let d (i : Fin 49) : ℤ := (L.filter fun A => i ∈ A).card
  have same (A) (ha : A ∈ L) (B) (hb : B ∈ L) (ne : A ≠ B) :
      ((A ∩ B).card : ℤ) = 4 := by
    obtain ⟨af, pa, ra⟩ := mem_filter.mp ha
    obtain ⟨bf, pb, rb⟩ := mem_filter.mp hb
    have sub' : ({p,r} : Finset (Fin 49)) ⊆ A ∩ B := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_inter]
      exact ⟨⟨pa,pb⟩,ra,rb⟩
    have hl := card_le_card sub'
    rw [card_pair h] at hl
    rcases hf.2 A af B bf ne with bad | good
    · omega
    rw [good]
    rfl
  obtain ⟨ds,d2⟩ := degree_sums L 4 (fun A ha => hf.1 A (mem_filter.mp ha).1)
    same d (fun _ => rfl)
  rw [lh] at ds d2
  norm_num at ds d2
  have atpoint (i : Fin 49) (hi : ∀ A ∈ L, i ∈ A) : d i = 13 := by
    unfold d
    rw [filter_true_of_mem hi, lh]
    rfl
  have zd : ∑ i, z i * d i = 0 := by
    unfold d
    rw [← point_dot]
    refine sum_eq_zero fun A ha => zero A ?_
    obtain ⟨af,pa,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨af,pa⟩
  exact clique_contradiction z d p r h zp zr
    (atpoint p fun _ ha => (mem_filter.mp ha).2.1)
    (atpoint r fun _ ha => (mem_filter.mp ha).2.2) zs z2 ds d2 zd

/-- A nonzero signed word of weight at most ten, containing at least
two occurrences of each sign, cannot be orthogonal to the blocks modulo three. -/
lemma noSmall (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (w : Fin 49 → ℤ) (wb : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (wd : ∀ E ∈ F, 3 ∣ ∑ i ∈ E, w i)
    (ws : 3 ∣ ∑ i, w i) (w2 : 3 ∣ ∑ i, w i ^ 2) (wt : ∑ i, w i ^ 2 ≤ 10)
    (wp : 2 ≤ (univ.filter fun i => w i = 1).card)
    (wn : 2 ≤ (univ.filter fun i => w i = -1).card) : False := by
  have plus (i : Fin 49) (_ : i ∈ univ) :
      w i ^ 2 + w i = 2 * (if w i = 1 then 1 else 0) := by
    have val : w i = -1 ∨ w i = 0 ∨ w i = 1 := by have := wb i; omega
    rcases val with h|h|h <;> rw [h] <;> decide
  have minus (i : Fin 49) (_ : i ∈ univ) :
      w i ^ 2 - w i = 2 * (if w i = -1 then 1 else 0) := by
    have val : w i = -1 ∨ w i = 0 ∨ w i = 1 := by have := wb i; omega
    rcases val with h|h|h <;> rw [h] <;> decide
  have p := sum_congr rfl plus
  have n := sum_congr rfl minus
  rw [sum_add_distrib, ← mul_sum, sum_boole] at p
  rw [sum_sub_distrib, ← mul_sum, sum_boole] at n
  by_cases six : ∑ i, w i ^ 2 = 6
  · exact noSix F hf reg pairs w (by omega) six wb wd
  have nine : ∑ i, w i ^ 2 = 9 := by omega
  by_cases h : ∑ i, w i = 3
  · exact noNine F hf reg pairs w h nine wd wn
  have hn : ∑ i, w i = -3 := by omega
  apply noNine F hf reg pairs (fun i => -w i)
  · rw [sum_neg_distrib, hn]
    decide
  · simpa only [neg_sq] using nine
  · intro E he
    rw [sum_neg_distrib]
    exact dvd_neg.mpr (wd E he)
  · simpa using wp

-- The five blocks cover all points with multiplicity one or two.
-- This gives disjoint families P,Q,R and the bounds used in pyramidLP.
set_option maxHeartbeats 800000 in
lemma noPyramid (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (size : F.card = 196) (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B C D E : Finset (Fin 49))
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) (he : E ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (ad : (A ∩ D).card = 1)
    (ae : (A ∩ E).card = 1) (bc : (B ∩ C).card = 1) (bd : (B ∩ D).card = 4)
    (be : (B ∩ E).card = 1) (cd : (C ∩ D).card = 1) (ce : (C ∩ E).card = 4)
    (de : (D ∩ E).card = 1) : False := by
  let a (i : Fin 49) := if i ∈ A then (1 : ℤ) else 0
  let b := fun i => (if i ∈ B then (1 : ℤ) else 0) + (if i ∈ D then (1 : ℤ) else 0)
  let c := fun i => (if i ∈ C then (1 : ℤ) else 0) + (if i ∈ E then (1 : ℤ) else 0)
  have ba (i) : 0 ≤ a i ∧ a i ≤ 1 := bit_bound A i
  have bb (i) : 0 ≤ b i ∧ b i ≤ 2 := by
    have := bit_bound B i
    have := bit_bound D i
    unfold b
    omega
  have cb (i) : 0 ≤ c i ∧ c i ≤ 2 := by
    have := bit_bound C i
    have := bit_bound E i
    unfold c
    omega
  have sa : ∑ i, a i = 13 := by simp [a,hf.1 A ha]
  have sb : ∑ i, b i = 26 := by
    simp only [b,sum_add_distrib,bit_card,hf.1 B hb,hf.1 D hd]
    norm_num
  have sc : ∑ i, c i = 26 := by
    simp only [c,sum_add_distrib,bit_card,hf.1 C hc,hf.1 E he]
    norm_num
  have saa : ∑ i, a i ^ 2 = 13 := by simp [a,hf.1 A ha]
  have sbb : ∑ i, b i ^ 2 = 34 := by
    simp only [b,add_sq,mul_assoc,sum_add_distrib,← mul_sum,bit_sq,bit_dot,hf.1 B hb,hf.1 D hd,bd]
    norm_num
  have scc : ∑ i, c i ^ 2 = 34 := by
    simp only [c,add_sq,mul_assoc,sum_add_distrib,← mul_sum,bit_sq,bit_dot,hf.1 C hc,hf.1 E he,ce]
    norm_num
  have sab : ∑ i, a i * b i = 2 := by
    simp only [a,b,mul_add,sum_add_distrib,bit_dot,ab,ad]
    norm_num
  have sac : ∑ i, a i * c i = 2 := by
    simp only [a,c,mul_add,sum_add_distrib,bit_dot,ac,ae]
    norm_num
  have sbc : ∑ i, b i * c i = 4 := by
    simp only [b,c,mul_add,add_mul,sum_add_distrib,bit_dot,bc,be,inter_comm D C,cd,de]
    norm_num
  let m := fun i => a i + b i + c i
  have sm : ∑ i, m i = 65 := by rw [show m = fun i => a i + b i + c i from rfl,
      sum_add_distrib,sum_add_distrib,sa,sb,sc]; norm_num
  have sm2 : ∑ i, m i ^ 2 = 97 := by
    have eq (i : Fin 49) (_ : i ∈ univ) :
        m i ^ 2 = a i ^ 2 + b i ^ 2 + c i ^ 2 +
          2 * (a i * b i + a i * c i + b i * c i) := by unfold m; ring
    rw [sum_congr rfl eq]
    simp only [sum_add_distrib,← mul_sum,saa,sbb,scc,sab,sac,sbc]
    norm_num
  have zero : ∑ i, (m i ^ 2 - 3 * m i + 2) = 0 := by
    rw [sum_add_distrib,sum_sub_distrib,sm2,← mul_sum,sm]
    norm_num
  have nonneg (i : Fin 49) (_ : i ∈ univ) : 0 ≤ m i ^ 2 - 3 * m i + 2 := by
    rcases show m i ≤ 1 ∨ 2 ≤ m i by omega with hi | hi
    · nlinarith only [hi]
    · nlinarith only [hi]
  have abc (i : Fin 49) : 1 ≤ a i + b i + c i ∧ a i + b i + c i ≤ 2 := by
    have h := (sum_eq_zero_iff_of_nonneg nonneg).mp zero i (mem_univ i)
    change 1 ≤ m i ∧ m i ≤ 2
    have hm : (m i - 1) * (m i - 2) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp hm with hm | hm <;> omega
  have cover (i : Fin 49) : i ∈ A ∨ i ∈ B ∨ i ∈ C ∨ i ∈ D ∨ i ∈ E := by
    by_contra! h
    have := abc i
    simp [a,b,c,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2] at this
  obtain ⟨P,Q,R,ps,qs,rs,pc,qc,rc,pv,qv,rv⟩ :=
    pyramid_pqr F hf size reg pairs A B C D E ha hb hc hd he ab ac ad ae bc bd be cd ce de cover
  have pm := group_moments F hf A B C D E P ps 2 8 pv
  have qm := group_moments F hf A B C D E Q qs 8 2 qv
  have rm := group_moments F hf A B C D E R rs 5 5 rv
  rw [pc] at pm
  rw [qc] at qm
  rw [rc] at rm
  norm_num only [Nat.cast_ofNat] at pm qm rm
  obtain ⟨bp,sp,sap,sbp,scp,spp⟩ := pm
  obtain ⟨bq,sq',saq,sbq,scq,sqq⟩ := qm
  obtain ⟨br,sr,sar,sbr,scr,srr⟩ := rm
  have spr := group_pair F hf P R ps rs pc rc (fun Y hy hr => by
    have := (pv Y hy).2.1
    have := (rv Y hr).2.1
    omega)
  have sqr := group_pair F hf Q R qs rs qc rc (fun Y hy hr => by
    have := (qv Y hy).2.1
    have := (rv Y hr).2.1
    omega)
  obtain ⟨wt,wp,wn⟩ := pyramidLP a b c
    (fun i => ((P.filter fun Y => i ∈ Y).card : ℤ))
    (fun i => ((Q.filter fun Y => i ∈ Y).card : ℤ))
    (fun i => ((R.filter fun Y => i ∈ Y).card : ℤ)) ba bb cb abc bp bq br
    sa sb sc sbb scc sab sac sbc sp sap sbp scp sq' saq sbq scq sr sar sbr scr spp sqq srr spr sqr
  obtain ⟨wb,wd,ws,w2⟩ := group_reduce F hf P Q ps qs pc qc B C D E hb hc hd he sp sq'
  exact noSmall F hf reg pairs _ wb wd ws w2 wt wp wn

lemma as_pair (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (A B : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (ab : (A ∩ B).card = 1) :
    A ≠ B := by
  rintro rfl
  rw [inter_self, hf.1 A ha] at ab
  contradiction

lemma as_four (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (A B C D : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1)
    (ad : (A ∩ D).card = 1) (bd : (B ∩ D).card = 1) (cd : (C ∩ D).card = 1) :
    ({A,B,C,D} : Finset _).card = 4 ∧
    ∀ X ∈ ({A,B,C,D} : Finset _), ∀ Y ∈ ({A,B,C,D} : Finset _),
      X ≠ Y → (X ∩ Y).card = 1 := by
  constructor
  · simp [as_pair F hf A B ha hb ab, as_pair F hf A C ha hc ac, as_pair F hf B C hb hc bc,
      as_pair F hf A D ha hd ad, as_pair F hf B D hb hd bd, as_pair F hf C D hc hd cd]
  · intro X hX Y hY ne
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | (rw [inter_comm]; assumption)

/-- Continue C-B-D past C in the neighbourhood of A.
The new vertex E cannot meet B in one point, since C,D exhaust their common
neighbours with A. It cannot meet D in one point by the pyramid lemma. -/
lemma extend_rim (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (size : F.card = 196) (reg : ∀ p, (F.filter fun X => p ∈ X).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun X => p ∈ X ∧ q ∈ X).card = 13)
    (A B C D : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (ad : (A ∩ D).card = 1)
    (bc : (B ∩ C).card = 1) (bd : (B ∩ D).card = 1) (cd : (C ∩ D).card = 4)
    (common : (F.filter fun X => (A ∩ X).card = 1 ∧ (B ∩ X).card = 1) = {C,D}) :
    ∃ E ∈ F, (A ∩ E).card = 1 ∧ (C ∩ E).card = 1 ∧
        (B ∩ E).card = 4 ∧ (D ∩ E).card = 4 := by
  let S := F.filter fun X => (A ∩ X).card = 1 ∧ (C ∩ X).card = 1
  have two : S.card = 2 := srg_common F hf size reg pairs A C ha hc ac
  have bin : B ∈ S := mem_filter.mpr ⟨hb, ab, by rw [inter_comm, bc]⟩
  have one : (S.erase B).card = 1 := by rw [card_erase_of_mem bin, two]
  obtain ⟨E, eq⟩ := card_eq_one.mp one
  have ein : E ∈ S.erase B := by rw [eq]; exact mem_singleton_self E
  obtain ⟨eb, em⟩ := mem_erase.mp ein
  obtain ⟨he, ae, ce⟩ := mem_filter.mp em
  have ec : E ≠ C := (as_pair F hf C E hc he ce).symm
  have ed : E ≠ D := by rintro rfl; omega
  have be : (B ∩ E).card = 4 := by
    rcases hf.2 B hb E he eb.symm with h | h
    · have h' : E ∈ F.filter fun X => (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 :=
        mem_filter.mpr ⟨he,ae,h⟩
      rw [common, mem_insert, mem_singleton] at h'
      exact (h'.elim ec ed).elim
    exact h
  refine ⟨E,he,ae,ce,be,?_⟩
  rcases hf.2 D hd E he ed.symm with de | de
  · exact (noPyramid F hf size reg pairs A B C E D ha hb hc he hd
      ab ac ae ad bc be bd ce cd (by rw [inter_comm, de])).elim
  exact de

theorem main : H1 → H2 → OMA.R_mo_191526_R3.H1 := by
  intro hcycle hpath F hf size reg pairs A ha B hb ab
  obtain ⟨C,D,ne,eq⟩ := card_eq_two.mp (srg_common F hf size reg pairs A B ha hb ab)
  have both (X : Finset (Fin 49)) (hx : X ∈ ({C,D} : Finset _)) :
      X ∈ F ∧ (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 := by
    rw [← eq] at hx
    exact mem_filter.mp hx
  obtain ⟨hc,ac,bc⟩ := both C (by simp)
  obtain ⟨hd,ad,bd⟩ := both D (by simp)
  rcases hf.2 C hc D hd ne with cd | cd
  · obtain ⟨card,meet⟩ := as_four F hf A B C D ha hb hc hd ab ac bc ad bd cd
    exact ⟨{A,B,C,D}, by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb,hc,hd⟩,
      card, by simp, by simp, meet⟩
  obtain ⟨E,he,ae,ce,be,de⟩ :=
    extend_rim F hf size reg pairs A B C D ha hb hc hd ab ac ad bc bd cd eq
  obtain ⟨G,hg,ag,dg,bg,cg⟩ :=
    extend_rim F hf size reg pairs A B D C ha hb hd hc ab ad ac bd bc
      (by rw [inter_comm, cd]) (by rw [eq, pair_comm])
  have eg : E ≠ G := by rintro rfl; omega
  exfalso
  rcases hf.2 E he G hg eg with close | apart
  · exact hcycle F hf size reg pairs A ha B hb C hc D hd E he G hg
      ab ac ad ae ag ce bc bd dg be bg cd de cg close
  exact hpath F hf size reg pairs A ha B hb C hc D hd E he G hg
    ab ac ad ae ag ce bc bd dg be bg cd de cg apart

end OMA.R_mo_191526_R3_H1_R3
