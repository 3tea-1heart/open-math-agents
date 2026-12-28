import OMAReductions.R_mo_256498_R3
import Mathlib

-- Reduction mo-256498.R3.H1.R2 of step mo-256498.R3.H1
-- Credit: @Rahpaka
-- Source: https://mathoverflow.net/questions/256498
-- Koutschan, Kauers and Zeilberger, https://arxiv.org/abs/1002.4384, Theorem 1.

namespace OMA.R_mo_256498_R3_H1_R2

open Finset Polynomial OMA.S_mo_256498
open scoped Classical

/-!
Fix the cyclotomic order d. Telescoping along the smallest coordinate
leaves one numerator index 2j+k+2 and one denominator index j+k+1
for every pair j ≤ k. Complete blocks of d columns give equal counts
for odd d. For even d they contribute alternately a surplus and a
deficit. In the remaining columns the only possible multiples are
d and 2d. This gives an explicit nonnegative multiplicity formula.
-/

lemma small_dvd (d x : ℕ) (hd : 0 < d) (hx : 0 < x) (hb : x < 3*d) :
    d ∣ x ↔ x = d ∨ x = 2*d := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : u < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left d h
      omega
    interval_cases u <;> simp_all [mul_comm]
  · rintro (rfl | rfl)
    · exact dvd_refl _
    · exact dvd_mul_left _ _

lemma one_hit (n a b c : ℕ) (ha : 0 < a) :
    (∑ j ∈ range n, if a*j+b = c then 1 else 0 : ℕ) =
      if ∃ j < n, a*j+b = c then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨j,hj,he⟩ := h
    rw [sum_eq_single_of_mem j (mem_range.mpr hj), if_pos he]
    intro i _ hi
    exact if_neg fun e => hi (Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel (e.trans he.symm)))
  · rename_i h
    exact sum_eq_zero fun j hj => if_neg fun e => h ⟨j,mem_range.mp hj,e⟩

lemma numer (d r n : ℕ) (hr : r < d) (hn : n ≤ d) :
    (∑ j ∈ range n, if d ∣ 2*j+r+2 then 1 else 0 : ℕ) =
    (if r+2 ≤ d ∧ d ≤ 2*n+r ∧ r%2 = d%2 then 1 else 0) +
    (if r+2 ≤ 2*d ∧ 2*d ≤ 2*n+r ∧ r%2 = 0 then 1 else 0) := by
  have row : (∑ j ∈ range n, if d ∣ 2*j+r+2 then 1 else 0 : ℕ) =
      ∑ j ∈ range n, ((if 2*j+(r+2) = d then 1 else 0) +
        (if 2*j+(r+2) = 2*d then 1 else 0) : ℕ) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp only [small_dvd d (2*j+r+2) (by omega) (by omega) (by omega)]
    split_ifs <;> omega
  rw [row, sum_add_distrib, one_hit _ _ _ _ (by decide), one_hit _ _ _ _ (by decide)]
  have a : (∃ j < n, 2*j+(r+2) = d) ↔ r+2 ≤ d ∧ d ≤ 2*n+r ∧ r%2 = d%2 := by
    constructor
    · rintro ⟨j,hj,e⟩; omega
    · intro h; exact ⟨(d-r-2)/2, by omega, by omega⟩
  have b : (∃ j < n, 2*j+(r+2) = 2*d) ↔ r+2 ≤ 2*d ∧ 2*d ≤ 2*n+r ∧ r%2 = 0 := by
    constructor
    · rintro ⟨j,hj,e⟩; omega
    · intro h; exact ⟨(2*d-r-2)/2, by omega, by omega⟩
  simp only [a,b]

lemma denom (d r n : ℕ) (hr : r < d) (hn : n ≤ d) :
    (∑ j ∈ range n, if d ∣ j+r+1 then 1 else 0 : ℕ) =
      if d ≤ n+r then 1 else 0 := by
  have row : (∑ j ∈ range n, if d ∣ j+r+1 then 1 else 0 : ℕ) =
      ∑ j ∈ range n, (if 1*j+(r+1) = d then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp only [small_dvd d (j+r+1) (by omega) (by omega) (by omega), one_mul]
    split_ifs <;> omega
  rw [row, one_hit _ _ _ _ (by decide)]
  have h : (∃ j < n, 1*j+(r+1) = d) ↔ d ≤ n+r := by
    simp only [one_mul]
    constructor
    · rintro ⟨j,hj,e⟩; omega
    · intro h; exact ⟨d-r-1, by omega, by omega⟩
  simp only [h]

lemma blocks (d n t : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (d+i) = f i) :
    ∑ j ∈ range (n+d*t), f j = (∑ j ∈ range n, f j) + t * ∑ j ∈ range d, f j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ d, sum_range_add]
    simp only [hf, ih, Nat.succ_mul]
    omega

lemma block_pos (d s : ℕ) (hs : s ≤ d) :
    s-d/2 ≤ ((d+1)/3 - (d-s)/2) + ((2*d+1)/3 - (d-(s+1)/2)) := by
  by_cases h : s ≤ d/2
  · rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _
  have eq : (d+1)/3 + (2*d+1)/3 = d := by omega
  have h' : s-d/2 + (d-s)/2 + (d-(s+1)/2) ≤ d := by omega
  exact (show ∀ a b c e u : ℕ, u+b+e ≤ a+c → u ≤ a-b+(c-e) by
    intro a b c e u hu; omega) _ _ _ _ _ (by rw [eq]; exact h')

lemma combine_counts {a b c x y z i j k : ℕ}
    (ha : a+i = x) (hb : b+j = y) (hc : c+k = z)
    (h : c ≤ a+b) (h' : z ≤ x+y) : a+b-c+(i+j) = x+y-z+k := by omega

lemma base_step (d r : ℕ) (hr : r < d) :
    let f := fun s : ℕ =>
      ((d+1)/3 - (d-s)/2) + ((2*d+1)/3 - (d-(s+1)/2)) - (s-d/2)
    f r + (∑ j ∈ range (r+1), if d ∣ 2*j+r+2 then 1 else 0 : ℕ) =
    f (r+1) + (∑ j ∈ range (r+1), if d ∣ j+r+1 then 1 else 0 : ℕ) := by
  dsimp only
  rw [numer _ _ _ hr hr, denom _ _ _ hr hr]
  have step (a : ℕ) (ha : r < a) :
      ((a+1)/3 - (a-r)/2) +
        (if r+2 ≤ a ∧ a ≤ 2*(r+1)+r ∧ r%2 = a%2 then 1 else 0) =
      ((a+1)/3 - (a-(r+1))/2) := by split <;> omega
  have h := step d hr
  have g := step (2*d) (by omega)
  rw [show 2*d%2 = 0 by omega, show (2*d-r)/2 = d-(r+1)/2 by omega,
    show (2*d-(r+1))/2 = d-(r+1+1)/2 by omega] at g
  have e : r-d/2 + (if d ≤ r+1+r then 1 else 0) = r+1-d/2 := by split <;> omega
  exact combine_counts h g e (block_pos d r hr.le) (block_pos d (r+1) hr)

lemma full_step (d r t : ℕ) (hr : r < d) :
    (if d%2 = 0 ∧ r%2 = 1 then t else 0) +
      t * (∑ j ∈ range d, if d ∣ 2*j+r+2 then 1 else 0 : ℕ) =
    (if d%2 = 0 ∧ (r+1)%2 = 1 then t else 0) +
      t * (∑ j ∈ range d, if d ∣ j+r+1 then 1 else 0 : ℕ) := by
  rw [numer _ _ _ hr le_rfl, denom _ _ _ hr le_rfl]
  split_ifs <;> simp only [mul_add, mul_one, mul_zero] <;> omega

lemma row_step (d k : ℕ) (hd : 0 < d) :
    let f := fun s : ℕ =>
      ((d+1)/3 - (d-s)/2) + ((2*d+1)/3 - (d-(s+1)/2)) - (s-d/2)
    let e (i : ℕ) := f (i%d) + if d%2 = 0 ∧ (i%d)%2 = 1 then i/d else 0
    e k + (∑ j ∈ range (k+1), if d ∣ 2*j+k+2 then 1 else 0 : ℕ) =
    e (k+1) + (∑ j ∈ range (k+1), if d ∣ j+k+1 then 1 else 0 : ℕ) := by
  intro f e
  let r := k%d
  let t := k/d
  have hr : r < d := Nat.mod_lt _ hd
  have hk : r+d*t = k := Nat.mod_add_div k d
  have ep : e (k+1) = f (r+1) + (if d%2 = 0 ∧ (r+1)%2 = 1 then t else 0) := by
    have hm : (k+1)%d = (r+1)%d := by
      rw [show k+1 = r+1+d*t by omega, Nat.add_mul_mod_self_left]
    by_cases he : r+1 = d
    · have hf : f 0 = f d := by dsimp [f]; omega
      have h₀ : ¬(d%2 = 0 ∧ (0:ℕ)%2 = 1) := by simp
      have h₁ : ¬(d%2 = 0 ∧ d%2 = 1) := by omega
      simp only [e, hm, he, Nat.mod_self, hf, if_neg h₀, if_neg h₁]
    · have ha : r+1 < d := by omega
      have hq : (k+1)/d = t := by
        rw [show k+1 = r+1+d*t by omega, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt ha, zero_add]
      simp only [e, hm, Nat.mod_eq_of_lt ha, hq]
  have hn (j : ℕ) : d ∣ 2*j+k+2 ↔ d ∣ 2*j+r+2 := by
    rw [show 2*j+k+2 = 2*j+r+2+d*t by omega, Nat.dvd_add_left (dvd_mul_right _ _)]
  have hb (j : ℕ) : d ∣ j+k+1 ↔ d ∣ j+r+1 := by
    rw [show j+k+1 = j+r+1+d*t by omega, Nat.dvd_add_left (dvd_mul_right _ _)]
  rw [ep, show k+1 = r+1+d*t by omega] -- only the range endpoints are changed below
  simp only [hn, hb]
  rw [blocks d (r+1) t _ (fun j => by
        rw [show 2*(d+j)+r+2 = 2*j+r+2+d*2 by omega]
        simp only [Nat.dvd_add_left (dvd_mul_right d 2)]),
      blocks d (r+1) t _ (fun j => by
        rw [show d+j+r+1 = j+r+1+d by omega]
        simp only [Nat.dvd_add_self_right])]
  have a := base_step d r hr
  have b := full_step d r t hr
  change f r + (if d%2 = 0 ∧ r%2 = 1 then t else 0) + _ = _
  exact (show ∀ a b c e x y z w : ℕ, a+c = x+z → b+e = y+w →
    a+b+(c+e) = x+y+(z+w) by intros; omega) _ _ _ _ _ _ _ _ a b

lemma sum_cut (m n : ℕ) (hn : n ≤ m) (g : ℕ → ℕ) :
    (∑ i : Fin m, if i.val < n then g i.val else 0) = ∑ i ∈ range n, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0), ← sum_filter]
  rw [show (range m).filter (fun i => i < n) = range n by
    ext i; simp only [mem_filter,mem_range]; omega]

lemma sum_orbits (m : ℕ) (g : ℕ → ℕ) :
    (∑ p : Orbit m, g (orbitIndex p)) =
      ∑ k ∈ range m, ∑ j ∈ range (k+1), ∑ i ∈ range (j+1), g (i+j+k+1) := by
  let P := fun p : Fin m × Fin m × Fin m => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2
  let f := fun p : Fin m × Fin m × Fin m => g (p.1.val+p.2.1.val+p.2.2.val+1)
  have h : (∑ p : Orbit m, g (orbitIndex p)) = ∑ x ∈ univ.filter P, f x :=
    (Finset.sum_subtype (p := P) _ (by simp) f).symm
  rw [h, sum_filter]
  simp only [f, Fintype.sum_prod_type]
  rw [sum_comm]
  simp_rw [show ∀ j : Fin m,
    (∑ i : Fin m, ∑ k : Fin m, if i ≤ j ∧ j ≤ k then g (i.val+j.val+k.val+1) else 0) =
    ∑ k : Fin m, ∑ i : Fin m, if i ≤ j ∧ j ≤ k then g (i.val+j.val+k.val+1) else 0
      from fun j => sum_comm]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← sum_cut m (k.val+1) k.isLt (fun j => ∑ i ∈ range (j+1), g (i+j+k.val+1))]
  apply sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · rw [if_pos (show j.val < k.val+1 from Nat.lt_succ_of_le hj),
      ← sum_cut m (j.val+1) j.isLt (fun i => g (i+j.val+k.val+1))]
    simp only [hj, and_true, Fin.le_def, Nat.lt_succ_iff]
  · have h' : ¬j.val < k.val+1 := by simpa only [Nat.lt_succ_iff, Fin.le_def] using hj
    simp [hj,h']

lemma telescope (k : ℕ) (g : ℕ → ℕ) :
    (∑ j ∈ range (k+1), ∑ i ∈ range (j+1), g (i+j+k+1+1)) +
      (∑ j ∈ range (k+1), g (j+k+1)) =
    (∑ j ∈ range (k+1), ∑ i ∈ range (j+1), g (i+j+k+1)) +
      (∑ j ∈ range (k+1), g (2*j+k+2)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := (sum_range_succ' (fun i => g (i+j+k+1)) (j+1)).symm.trans
    (sum_range_succ (fun i => g (i+j+k+1)) (j+1))
  simp only [zero_add, show j+1+j+k+1 = 2*j+k+2 by omega,
    show ∀ i : ℕ, i+1+j+k+1 = i+j+k+1+1 by intro i; omega] at h
  exact h

/-- Exact excess of numerator factors of order d. In particular the
denominator multiplicity never exceeds the numerator multiplicity. -/
theorem counts (m d : ℕ) (hd : 0 < d) :
    let f := fun s : ℕ =>
      ((d+1)/3 - (d-s)/2) + ((2*d+1)/3 - (d-(s+1)/2)) - (s-d/2)
    let e (i : ℕ) := f (i%d) + if d%2 = 0 ∧ (i%d)%2 = 1 then i/d else 0
    (∑ p : Orbit m, if d ∣ orbitIndex p + 1 then 1 else 0 : ℕ) =
    (∑ p : Orbit m, if d ∣ orbitIndex p then 1 else 0 : ℕ) + e m := by
  intro f e
  let g (i : ℕ) := if d ∣ i then 1 else 0
  rw [sum_orbits m (fun i => g (i+1)), sum_orbits m g]
  induction m with
  | zero =>
    have h : f 0 = 0 := by dsimp [f]; omega
    simp [e,h]
  | succ k ih =>
    conv_lhs => rw [sum_range_succ, ih]
    conv_rhs => rw [sum_range_succ]
    have a := telescope k g
    have b : e k + (∑ j ∈ range (k+1), g (2*j+k+2)) =
        e (k+1) + (∑ j ∈ range (k+1), g (j+k+1)) := row_step d k hd
    omega

lemma factor_one (R : Type) [CommRing R] (M n : ℕ) (hn : 0 < n) (hb : n ≤ M) :
    (X ^ n - 1 : R[X]) =
    ∏ d ∈ Icc 1 M, cyclotomic d R ^ (if d ∣ n then 1 else 0 : ℕ) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn]
  simp only [pow_ite, pow_one, pow_zero, ← prod_filter]
  have he : (Icc 1 M).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hn.ne'⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, (Nat.le_of_dvd hn h.1).trans hb⟩, h.1⟩⟩
  rw [he]

lemma factor_all (R : Type) [CommRing R] {α : Type} [Fintype α] (M : ℕ) (a : α → ℕ)
    (h : ∀ i, 0 < a i ∧ a i ≤ M) :
    (∏ i, (X ^ a i - 1 : R[X])) =
      ∏ d ∈ Icc 1 M, cyclotomic d R ^ (∑ i, if d ∣ a i then 1 else 0 : ℕ) := by
  simp_rw [show ∀ i, (X ^ a i - 1 : R[X]) =
    ∏ d ∈ Icc 1 M, cyclotomic d R ^ (if d ∣ a i then 1 else 0 : ℕ)
      from fun i => factor_one R M _ (h i).1 (h i).2]
  rw [prod_comm]
  exact prod_congr rfl fun d _ => prod_pow_eq_pow_sum _ _ _

lemma enum_zero (m : ℕ) : (orbitEnumerator m).eval 0 = 1 := by
  let _ : Fintype (PlanePartition m) := Fintype.ofFinite _
  let emp : PlanePartition m := ⟨∅, by simp⟩
  rw [orbitEnumerator, eval_finsetSum, sum_eq_single_of_mem emp (mem_univ _)]
  · simp [emp]
  · intro P _ hp
    have h : P.val.card ≠ 0 := fun e => hp (Subtype.ext (card_eq_zero.mp e))
    simp [h]

lemma enum_degree (m : ℕ) : (orbitEnumerator m).natDegree ≤ Fintype.card (Orbit m) := by
  unfold orbitEnumerator
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro P _
  rw [natDegree_X_pow]
  exact card_le_univ _

lemma recover (A B : ℚ[X]) (hd : A.natDegree ≤ B.natDegree)
    (he : A.eval 0 = B.eval 0) (hb : B.eval 0 ≠ 0) (h : B ∣ A) : A = B := by
  obtain ⟨C', rfl⟩ := h
  have nz : B ≠ 0 := fun e => hb (by simp [e])
  have hu : C'.eval 0 = 1 := by
    rw [eval_mul] at he
    exact mul_left_cancel₀ hb (he.trans (mul_one _).symm)
  have hc : C' ≠ 0 := by rintro rfl; simp at hu
  rw [natDegree_mul nz hc] at hd
  have hv : C' = 1 := by
    rw [eq_C_of_natDegree_eq_zero (p := C') (by omega)] at hu ⊢
    simp only [eval_C] at hu
    rw [hu, C_1]
  rw [hv, mul_one]

lemma eval_factors {α : Type} [Fintype α] (a : α → ℕ) (ha : ∀ i, 0 < a i) :
    (∏ i, (X ^ a i - 1 : ℚ[X])).eval 0 = (-1) ^ Fintype.card α := by
  rw [eval_prod]
  simp [fun i => (ha i).ne']

lemma deg_factors {α : Type} [Fintype α] (a : α → ℕ) (ha : ∀ i, 0 < a i) :
    (∏ i, (X ^ a i - 1 : ℚ[X])).natDegree = ∑ i, a i := by
  have h (i : α) : (X ^ a i - 1 : ℚ[X]).Monic := by
    simpa using (monic_X_pow_sub_C (1:ℚ) (ha i).ne')
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => h i)]
  exact sum_congr rfl fun i _ => by
    simpa using (natDegree_X_pow_sub_C (R := ℚ) (r := 1) (n := a i))

lemma idx_bounds {m : ℕ} (p : Orbit m) :
    0 < orbitIndex p ∧ orbitIndex p + 1 ≤ 3*m := by
  unfold orbitIndex
  omega

lemma cross (m : ℕ) (Q : ℚ[X]) (hQ : Q ∣ (orbitEnumerator m).map (Int.castRingHom ℚ))
    (h : (∏ p : Orbit m, (X ^ (orbitIndex p + 1) - 1 : ℚ[X])) =
      Q * ∏ p : Orbit m, (X ^ orbitIndex p - 1 : ℚ[X])) :
    orbitEnumerator m * (∏ p : Orbit m, (1 - X ^ orbitIndex p)) =
      ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1)) := by
  let F := (orbitEnumerator m).map (Int.castRingHom ℚ)
  let D := ∏ p : Orbit m, (X ^ orbitIndex p - 1 : ℚ[X])
  let N := ∏ p : Orbit m, (X ^ (orbitIndex p + 1) - 1 : ℚ[X])
  have ha : D.eval 0 = (-1) ^ Fintype.card (Orbit m) :=
    eval_factors _ (fun p => (idx_bounds p).1)
  have hb : N.eval 0 = (-1) ^ Fintype.card (Orbit m) :=
    eval_factors (fun p : Orbit m => orbitIndex p + 1) (fun _ => Nat.succ_pos _)
  have hf : F.eval 0 = 1 := by simp [F, eval_zero_map, enum_zero]
  have hfinal : F * D = N := by
    apply recover
    · apply natDegree_mul_le.trans
      have hf' : F.natDegree ≤ Fintype.card (Orbit m) := natDegree_map_le.trans (enum_degree m)
      unfold D N
      rw [deg_factors _ (fun p => (idx_bounds p).1),
        deg_factors (fun p : Orbit m => orbitIndex p + 1) (fun _ => Nat.succ_pos _),
        sum_add_distrib]
      simp only [sum_const, card_univ, smul_eq_mul, mul_one]
      omega
    · rw [eval_mul, hf, one_mul, ha, hb]
    · rw [hb]; exact pow_ne_zero _ (by norm_num)
    · change N = Q * D at h
      rw [h]
      exact mul_dvd_mul_right hQ _
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, show ∀ p : ℚ[X], 1 - p = -(p-1) from fun p => by ring,
    Finset.prod_neg]
  change F * ((-1)^_ * D) = (-1)^_ * N
  rw [mul_left_comm, hfinal]

/-- Explicit polynomial quotient, without any enumerative hypotheses.
The proof works over the integers and after any change of coefficients. -/
theorem product_factors (R : Type) [CommRing R] (m : ℕ) :
    let e := fun d : ℕ =>
      let r := m%d
      let f := ((d+1)/3 - (d-r)/2) + ((2*d+1)/3 - (d-(r+1)/2)) - (r-d/2)
      f + if d%2 = 0 ∧ r%2 = 1 then m/d else 0
    (∏ p : Orbit m, (X ^ (orbitIndex p + 1) - 1 : R[X])) =
      (∏ d ∈ Icc 1 (3*m), cyclotomic d R ^ e d) *
        ∏ p : Orbit m, (X ^ orbitIndex p - 1 : R[X]) := by
  intro e
  rw [factor_all R (3*m) (fun p : Orbit m => orbitIndex p+1)
      (fun p => ⟨Nat.succ_pos _, (idx_bounds p).2⟩),
    factor_all R (3*m) (fun p : Orbit m => orbitIndex p)
      (fun p => ⟨(idx_bounds p).1, (Nat.le_succ _).trans (idx_bounds p).2⟩),
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro d hd
  rw [← pow_add, add_comm (e d), counts m d (mem_Icc.mp hd).1]

/-- Polynomiality in the original sign convention, independently of H1 and H2. -/
theorem polynomiality (m : ℕ) :
    (∏ p : Orbit m, (1 - X ^ orbitIndex p : ℤ[X])) ∣
      (∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1) : ℤ[X])) := by
  have h := product_factors ℤ m
  dsimp only at h
  simp only [show ∀ p : ℤ[X], 1 - p = -(p-1) from fun p => by ring, Finset.prod_neg]
  rw [h, mul_left_comm]
  exact dvd_mul_left _ _

/-- Odd orders. Complete blocks make no contribution. -/
def H1 : Prop :=
  ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → d ≤ 3*m → d%2 = 1 →
    let r := m%d
    let e := ((d+1)/3 - (d-r)/2) + ((2*d+1)/3 - (d-(r+1)/2)) - (r-d/2)
    0 < e → cyclotomic d ℚ ^ e ∣ (orbitEnumerator m).map (Int.castRingHom ℚ)

/-- Even orders. For an odd remainder each complete block contributes one. -/
def H2 : Prop :=
  ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → d ≤ 3*m → d%2 = 0 →
    let r := m%d
    let f := ((d+1)/3 - (d-r)/2) + ((2*d+1)/3 - (d-(r+1)/2)) - (r-d/2)
    let e := f + if r%2 = 1 then m/d else 0
    0 < e → cyclotomic d ℚ ^ e ∣ (orbitEnumerator m).map (Int.castRingHom ℚ)

theorem main : H1 → H2 → OMA.R_mo_256498_R3.H1 := by
  intro ho he m hm
  have hU : @Finset.univ (Orbit m) (Fintype.ofFinite _) = (univ : Finset (Orbit m)) := by
    ext
    simp
  rw [hU]
  let e := fun d : ℕ =>
      let r := m%d
      let f := ((d+1)/3 - (d-r)/2) + ((2*d+1)/3 - (d-(r+1)/2)) - (r-d/2)
      f + if d%2 = 0 ∧ r%2 = 1 then m/d else 0
  refine cross m (∏ d ∈ Icc 1 (3*m), cyclotomic d ℚ ^ e d) ?_ (product_factors ℚ m)
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact (cyclotomic.isCoprime_rat hab).pow
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  by_cases h : e d = 0
  · simp [h]
  have hp := Nat.pos_of_ne_zero h
  by_cases h₂ : d%2 = 0
  · have hs := he m d hm hl hu h₂
    simp only [e,h₂,true_and] at hp ⊢
    exact hs hp
  · have hs := ho m d hm hl hu (by omega)
    simp only [e,h₂,false_and, ↓reduceIte, add_zero] at hp ⊢
    exact hs hp

end OMA.R_mo_256498_R3_H1_R2
