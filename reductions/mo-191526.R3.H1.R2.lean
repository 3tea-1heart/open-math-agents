import OMAReductions.R_mo_191526_R3

-- Reduction mo-191526.R3.H1.R2 of step mo-191526.R3.H1
-- Credit: @Aranduil

/-!
# Signed point weights from a triangle

Source: https://mathoverflow.net/questions/191526 and the parent reduction by jangsa.
For related graph arguments see A. A. Makhnev, On pseudogeometrical graphs for
some partial geometries, 2002, Section 3, https://www.mathnet.ru/eng/fpm635.

Use adjacency to mean intersection in one point. If a triangle is not
concurrent, subtract its three incidence vectors from the all-ones vector.
The result has thirteen positive and three negative entries of absolute
value one. Its sum on a block is congruent to one modulo three. The three
triangle vertices give -2. An external block gives 1, 4 or 7, because
10 would complete a four-clique and the parent proves concurrency of such
cliques. The design moments now force exactly three blocks of sum 7.
We split the remaining obstruction according to adjacency within these three.
In the first case two blocks must cover all thirteen positive points.

Once triangles concur, an edge and its two common neighbours have one
common point. If the two neighbours were nonadjacent, subtracting the
all-ones vector and three copies of that point from the four incidence
vectors would give a signed vector of squared norm six whose sums on all
blocks are divisible by three. We rule this out by counting blocks through
its three positive points.
-/

namespace OMA.R_mo_191526_R3_H1_R2

open Finset OMA.S_mo_191526

def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ u : Fin 49 → ℤ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) →
    (∑ i, u i) = 10 → (∑ i, u i ^ 2) = 16 →
    (∀ Y ∈ F, let v := ∑ i ∈ Y, u i
              v = -2 ∨ v = 1 ∨ v = 4 ∨ v = 7) →
    (F.filter fun Y => (∑ i ∈ Y, u i) = -2).card = 3 →
    (F.filter fun Y => (∑ i ∈ Y, u i) = 7).card = 3 →
    (∃ Y ∈ F, ∃ Z ∈ F, (∑ i ∈ Y, u i) = 7 ∧ (∑ i ∈ Z, u i) = 7 ∧
      (Y ∩ Z).card = 1 ∧
      ∀ T ∈ F, T ≠ Y → T ≠ Z → (∑ i ∈ T, u i) = 7 →
        (Y ∩ T).card = 4 ∧ (Z ∩ T).card = 4) → False

def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ u : Fin 49 → ℤ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) →
    (∑ i, u i) = 10 → (∑ i, u i ^ 2) = 16 →
    (∀ Y ∈ F, let v := ∑ i ∈ Y, u i
              v = -2 ∨ v = 1 ∨ v = 4 ∨ v = 7) →
    (F.filter fun Y => (∑ i ∈ Y, u i) = -2).card = 3 →
    (F.filter fun Y => (∑ i ∈ Y, u i) = 7).card = 3 →
    (∀ Y ∈ F, ∀ Z ∈ F, (∑ i ∈ Y, u i) = 7 → (∑ i ∈ Z, u i) = 7 →
      Y ≠ Z → (Y ∩ Z).card = 4) → False

open OMA.R_mo_191526_R3

lemma ind_bounds (A : Finset (Fin 49)) (i : Fin 49) :
    0 ≤ (if i ∈ A then (1 : ℤ) else 0) ∧ (if i ∈ A then (1 : ℤ) else 0) ≤ 1 := by
  split <;> norm_num

lemma ind_sum (A : Finset (Fin 49)) : ∑ i, (if i ∈ A then (1 : ℤ) else 0) = (A.card : ℤ) := by
  simp

lemma ind_pair (A B : Finset (Fin 49)) :
    ∑ i, (if i ∈ A then (1 : ℤ) else 0) * (if i ∈ B then (1 : ℤ) else 0) = ((A ∩ B).card : ℤ) :=
  (card_inter_eq A B).symm

lemma ind_sq (A : Finset (Fin 49)) :
    ∑ i, (if i ∈ A then (1 : ℤ) else 0) ^ 2 = (A.card : ℤ) := by
  simp only [sq, ind_pair, inter_self]

lemma ind_on (A Y : Finset (Fin 49)) :
    ∑ i ∈ Y, (if i ∈ A then (1 : ℤ) else 0) = ((A ∩ Y).card : ℤ) := by
  rw [inter_comm, ← filter_mem_eq_inter]
  exact sum_boole _ _

lemma eq_at (A B : Finset (Fin 49)) (p i : Fin 49)
    (pa : p ∈ A) (pb : p ∈ B) (ab : (A ∩ B).card = 1)
    (ne : i ≠ p) : (if i ∈ A then (1 : ℤ) else 0) + (if i ∈ B then (1 : ℤ) else 0) ≤ 1 := by
  have bad (ia : i ∈ A) (ib : i ∈ B) : False :=
    ne (card_le_one.mp ab.le i (mem_inter.mpr ⟨ia,ib⟩) p (mem_inter.mpr ⟨pa,pb⟩))
  by_cases ia : i ∈ A
  · have ib : i ∉ B := bad ia
    simp [ia, ib]
  · simpa [ia] using (ind_bounds B i).2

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

lemma tri_on (A B C Y : Finset (Fin 49)) :
    ∑ i ∈ Y, (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0)) =
         (Y.card : ℤ) - (A ∩ Y).card - (B ∩ Y).card - (C ∩ Y).card := by
  simp only [sum_sub_distrib, ind_on, sum_const, nsmul_eq_mul, mul_one]

lemma tri_sums (A B C : Finset (Fin 49))
    (sa : A.card = 13) (sb : B.card = 13) (sc : C.card = 13)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1) :
    (∑ i,
        (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0))) = 10 ∧
     (∑ i,
       (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0)) ^ 2) = 16 := by
  constructor
  · simp only [sum_sub_distrib, ind_sum, sa, sb, sc, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    norm_num
  · have eq (i : Fin 49) (_ : i ∈ univ) :
        (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0)) ^ 2 =
        1 + (if i ∈ A then (1 : ℤ) else 0) ^ 2 + (if i ∈ B then (1 : ℤ) else 0) ^ 2 + (if i ∈ C then (1 : ℤ) else 0) ^ 2 +
        2 * ((if i ∈ A then (1 : ℤ) else 0) * (if i ∈ B then (1 : ℤ) else 0) +
             (if i ∈ A then (1 : ℤ) else 0) * (if i ∈ C then (1 : ℤ) else 0) +
             (if i ∈ B then (1 : ℤ) else 0) * (if i ∈ C then (1 : ℤ) else 0))
        - 2 * ((if i ∈ A then (1 : ℤ) else 0) + (if i ∈ B then (1 : ℤ) else 0) + (if i ∈ C then (1 : ℤ) else 0)) := by
      ring
    rw [sum_congr rfl eq]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ind_sum, ind_sq, ind_pair,
      sa, sb, sc, ab, ac, bc, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    norm_num

lemma tri_neg (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (A B C : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1) :
    F.filter (fun Y => (∑ i ∈ Y,
        (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0))) = -2) = {A,B,C} := by
  ext Y
  rw [mem_filter, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hy, h⟩
    rw [tri_on, hf.1 Y hy] at h
    by_contra! hne
    have ay := hf.2 A ha Y hy hne.1.symm
    have by' := hf.2 B hb Y hy hne.2.1.symm
    have cy := hf.2 C hc Y hy hne.2.2.symm
    omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨ha, ?_⟩
      rw [tri_on, inter_self, inter_comm B Y, inter_comm C Y, ab, ac]
      omega
    · refine ⟨hb, ?_⟩
      rw [tri_on, inter_self, inter_comm C Y, ab, bc]
      omega
    · refine ⟨hc, ?_⟩
      rw [tri_on, inter_self, ac, bc]
      omega

lemma values (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B C : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1)
    (no : ¬ ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C)
    (Y : Finset (Fin 49)) (hy : Y ∈ F) :
    let v := ∑ i ∈ Y, (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0))
    v = -2 ∨ v = 1 ∨ v = 4 ∨ v = 7 := by
  by_cases h : Y ∈ ({A,B,C} : Finset _)
  · rw [← tri_neg F hf A B C ha hb hc ab ac bc] at h
    exact Or.inl (mem_filter.mp h).2
  simp only [mem_insert, mem_singleton, not_or] at h
  have ay := hf.2 A ha Y hy (Ne.symm h.1)
  have by' := hf.2 B hb Y hy (Ne.symm h.2.1)
  have cy := hf.2 C hc Y hy (Ne.symm h.2.2)
  have notall : ¬ ((A ∩ Y).card = 1 ∧ (B ∩ Y).card = 1 ∧ (C ∩ Y).card = 1) := by
    rintro ⟨ad,bd,cd⟩
    obtain ⟨card,meet⟩ := as_four F hf A B C Y ha hb hc hy ab ac bc ad bd cd
    have sub : ({A,B,C,Y} : Finset _) ⊆ F := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨ha,hb,hc,hy⟩
    obtain ⟨p,hp⟩ := concurrent F _ hf reg pairs sub card meet
    exact no ⟨p,hp A (by simp),hp B (by simp),hp C (by simp)⟩
  simp only [tri_on, hf.1 Y hy]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191526.R3.lean (via LTS Wiki)
-- Reusing the following from jangsa (the point_dot and degree_sums identities, and the calculation through a point)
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

lemma exclude_diamond (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B C D : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1)
    (ad : (A ∩ D).card = 1) (bd : (B ∩ D).card = 1) (cd : (C ∩ D).card = 4)
    (p : Fin 49) (pa : p ∈ A) (pb : p ∈ B) (pc : p ∈ C) (pd : p ∈ D) : False := by
  obtain ⟨us,u2⟩ := tri_sums A B C (hf.1 A ha) (hf.1 B hb) (hf.1 C hc) ab ac bc
  let z (i : Fin 49) := (if i ∈ D then (1 : ℤ) else 0) -
      (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0)) - if i = p then 3 else 0
  apply noSix F hf reg pairs z
  · unfold z
    rw [sum_sub_distrib, sum_sub_distrib, ind_sum, hf.1 D hd, us]
    norm_num
  · have eq (i : Fin 49) (_ : i ∈ univ) : z i ^ 2 =
        (if i ∈ D then (1 : ℤ) else 0) ^ 2 +
          (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0)) ^ 2 -
        2 * (if i ∈ D then
          (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0))
           else 0) - (if i = p then 9 else 0) := by
      by_cases h : i = p
      · subst i
        norm_num [z, pa, pb, pc, pd]
      · by_cases hi : i ∈ D <;> simp only [z, h, hi, if_false, if_true] <;> ring
    rw [sum_congr rfl eq, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ind_sq,
      u2, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter, tri_on, ad, bd,
      cd, hf.1 D hd]
    norm_num
  · intro i
    by_cases h : i = p
    · subst i
      norm_num [z, pa, pb, pc, pd]
    have h1 := eq_at A B p i pa pb ab h
    have h2 := eq_at A C p i pa pc ac h
    have h3 := eq_at A D p i pa pd ad h
    have h4 := eq_at B C p i pb pc bc h
    have h5 := eq_at B D p i pb pd bd h
    have iA := ind_bounds A i
    have iB := ind_bounds B i
    have iC := ind_bounds C i
    have iD := ind_bounds D i
    simp only [z, if_neg h]
    omega
  · intro E he
    have rem (X : Finset (Fin 49)) (hx : X ∈ F) : 3 ∣ ((X ∩ E).card : ℤ) - 1 := by
      by_cases h : X = E
      · subst X
        rw [inter_self, hf.1 E he]
        decide
      rcases hf.2 X hx E he h with h | h <;> rw [h] <;> decide
    have h1 := rem A ha
    have h2 := rem B hb
    have h3 := rem C hc
    have h4 := rem D hd
    simp only [z, sum_sub_distrib, ind_on, sum_const, nsmul_eq_mul, mul_one, hf.1 E he, sum_ite_eq']
    split_ifs <;> omega

-- Adapt the parent's through_point and nonnegative_products to total weight ten.
lemma three_sevens (F : Finset (Finset (Fin 49))) (size : F.card = 196)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (u : Fin 49 → ℤ) (us : ∑ i, u i = 10) (u2 : ∑ i, u i ^ 2 = 16)
    (value : ∀ Y ∈ F, let v := ∑ i ∈ Y, u i
                      v = -2 ∨ v = 1 ∨ v = 4 ∨ v = 7)
    (neg : (F.filter fun Y => (∑ i ∈ Y, u i) = -2).card = 3) :
    (F.filter fun Y => (∑ i ∈ Y, u i) = 7).card = 3 := by
  let v (Y : Finset (Fin 49)) := ∑ i ∈ Y, u i
  have through (p : Fin 49) :
      (∑ Y ∈ F with p ∈ Y, v Y) = 39 * u p + 130 := by
    unfold v
    rw [point_dot]
    have term (i : Fin 49) (_ : i ∈ univ) :
        u i * ((((F.filter fun Y => p ∈ Y).filter fun Y => i ∈ Y).card) : ℤ) =
        u i * 13 + if p = i then 39 * u p else 0 := by
      by_cases h : p = i
      · subst i
        rw [filter_filter]
        simp only [and_self, reg, if_true]
        push_cast
        ring
      rw [filter_filter, pairs p i h, if_neg h, add_zero]
      rfl
    rw [sum_congr rfl term, sum_add_distrib, ← sum_mul, us]
    simp
    ring
  have first : ∑ Y ∈ F, v Y = 520 := by
    unfold v
    rw [point_dot]
    simp only [reg, ← sum_mul, us]
    norm_num
  have second : ∑ Y ∈ F, v Y ^ 2 = 1924 := by
    calc
      _ = ∑ Y ∈ F, ∑ i, u i * (if i ∈ Y then v Y else 0) := by
        refine sum_congr rfl fun Y _ => ?_
        simp only [mul_ite, mul_zero]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul, sq]
      _ = ∑ i, (39 * u i ^ 2 + 130 * u i) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, ← sum_filter, through]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, u2, us]; norm_num
  have eq (Y : Finset (Fin 49)) (hy : Y ∈ F) :
      v Y ^ 2 - 5 * v Y + 4 =
      18 * (if v Y = -2 then 1 else 0) + 18 * (if v Y = 7 then 1 else 0) := by
    have h : v Y = -2 ∨ v Y = 1 ∨ v Y = 4 ∨ v Y = 7 := value Y hy
    rcases h with h | h | h | h <;> rw [h] <;> decide
  have total := sum_congr rfl eq
  rw [sum_add_distrib, sum_sub_distrib, second, ← mul_sum, first, sum_const, nsmul_eq_mul,
    size, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole] at total
  unfold v at total
  omega

lemma uniquePair (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F)
    (u : Fin 49 → ℤ) (us : ∑ i, u i = 10) (usq : ∑ i, u i ^ 2 = 16)
    (Y Z : Finset (Fin 49)) (hy : Y ∈ F) (hz : Z ∈ F)
    (uy : ∑ i ∈ Y, u i = 7) (uz : ∑ i ∈ Z, u i = 7) (yz : (Y ∩ Z).card = 1) :
    ∀ T ∈ F, T ≠ Y → T ≠ Z → (∑ i ∈ T, u i) = 7 →
      (Y ∩ T).card = 4 ∧ (Z ∩ T).card = 4 := by
  intro T ht ty tz ut
  have dot (B : Finset (Fin 49)) :
      (∑ i, (if i ∈ B then (1 : ℤ) else 0) * u i) = ∑ i ∈ B, u i := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  let v (i : Fin 49) := (if i ∈ Y then (1 : ℤ) else 0) + (if i ∈ Z then (1 : ℤ) else 0) + (if i ∈ T then (1 : ℤ) else 0) - u i
  have h : ∑ i, v i ≤ ∑ i, v i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt (v i) 0 with h | h
    · exact h.trans (sq_nonneg _)
    · have h1 : 1 ≤ v i := by omega
      nlinarith
  have e (i : Fin 49) :
      v i ^ 2 = (if i ∈ Y then (1 : ℤ) else 0) ^ 2 + (if i ∈ Z then (1 : ℤ) else 0) ^ 2 +
         (if i ∈ T then (1 : ℤ) else 0) ^ 2 + u i ^ 2 +
        2 * ((if i ∈ Y then (1 : ℤ) else 0) * (if i ∈ Z then (1 : ℤ) else 0) +
             (if i ∈ Y then (1 : ℤ) else 0) * (if i ∈ T then (1 : ℤ) else 0) +
             (if i ∈ Z then (1 : ℤ) else 0) * (if i ∈ T then (1 : ℤ) else 0)) -
        2 * ((if i ∈ Y then (1 : ℤ) else 0) * u i + (if i ∈ Z then (1 : ℤ) else 0) * u i +
              (if i ∈ T then (1 : ℤ) else 0) * u i) := by
    unfold v
    ring
  simp only [e, v, sum_add_distrib, sum_sub_distrib, ← mul_sum, ind_sum, ind_sq,
    ind_pair, dot, uy, uz, ut, us, usq, yz, hf.1 Y hy, hf.1 Z hz, hf.1 T ht] at h
  have yt := hf.2 Y hy T ht ty.symm
  have zt := hf.2 Z hz T ht tz.symm
  omega

lemma concurrent_three (h1 : H1) (h2 : H2)
    (F : Finset (Finset (Fin 49))) (hf : TwoIntersecting 49 13 1 4 F) (size : F.card = 196)
    (reg : ∀ p, (F.filter fun A => p ∈ A).card = 52)
    (pairs : ∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13)
    (A B C : Finset (Fin 49)) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (ab : (A ∩ B).card = 1) (ac : (A ∩ C).card = 1) (bc : (B ∩ C).card = 1) :
    ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C := by
  by_contra no
  let u (i : Fin 49) : ℤ := (1 - (if i ∈ A then (1 : ℤ) else 0) - (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ C then (1 : ℤ) else 0))
  have bound (i : Fin 49) : -1 ≤ u i ∧ u i ≤ 1 := by
    have n : ¬ (i ∈ A ∧ i ∈ B ∧ i ∈ C) := fun h => no ⟨i,h⟩
    simp only [u]
    split_ifs <;> norm_num
    tauto
  obtain ⟨us,u2⟩ := tri_sums A B C (hf.1 A ha) (hf.1 B hb) (hf.1 C hc) ab ac bc
  have vs := values F hf reg pairs A B C ha hb hc ab ac bc no
  have neg : (F.filter fun Y => (∑ i ∈ Y, u i) = -2).card = 3 := by
    unfold u
    rw [tri_neg F hf A B C ha hb hc ab ac bc]
    simp [as_pair F hf A B ha hb ab, as_pair F hf A C ha hc ac, as_pair F hf B C hb hc bc]
  have seven := three_sevens F size reg pairs u us u2 vs neg
  apply h2 F hf size reg pairs u bound us u2 vs neg seven
  intro Y hy Z hz uy uz ne
  rcases hf.2 Y hy Z hz ne with yz | yz
  · exact (h1 F hf size reg pairs u bound us u2 vs neg seven
      ⟨Y,hy,Z,hz,uy,uz,yz,uniquePair F hf u us u2 Y Z hy hz uy uz yz⟩).elim
  exact yz

theorem main : H1 → H2 → OMA.R_mo_191526_R3.H1 := by
  intro h1 h2 F hf size reg pairs A ha B hb ab
  obtain ⟨C,D,ne,eq⟩ := card_eq_two.mp (srg_common F hf size reg pairs A B ha hb ab)
  obtain ⟨hc,ac,bc⟩ := mem_filter.mp (eq.symm ▸ (mem_insert_self C {D}) :
    C ∈ F.filter fun X => (A ∩ X).card = 1 ∧ (B ∩ X).card = 1)
  have hd' : D ∈ F.filter fun X => (A ∩ X).card = 1 ∧ (B ∩ X).card = 1 := by
    rw [eq]
    simp
  obtain ⟨hd,ad,bd⟩ := mem_filter.mp hd'
  obtain ⟨p,pa,pb,pc⟩ := concurrent_three h1 h2 F hf size reg pairs A B C ha hb hc ab ac bc
  obtain ⟨q,qa,qb,qd⟩ := concurrent_three h1 h2 F hf size reg pairs A B D ha hb hd ab ad bd
  have same := card_le_one.mp ab.le p (mem_inter.mpr ⟨pa,pb⟩) q (mem_inter.mpr ⟨qa,qb⟩)
  subst q
  rcases hf.2 C hc D hd ne with cd | cd
  · obtain ⟨card,meet⟩ := as_four F hf A B C D ha hb hc hd ab ac bc ad bd cd
    exact ⟨{A,B,C,D}, by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha,hb,hc,hd⟩, card, by simp, by simp, meet⟩
  exact (exclude_diamond F hf reg pairs A B C D ha hb hc hd ab ac bc ad bd cd p pa pb pc qd).elim

end OMA.R_mo_191526_R3_H1_R2
