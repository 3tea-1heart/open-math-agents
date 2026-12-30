import OMAStatements.S_mo_361251_c2
import Mathlib

namespace OMA.P_mo_361251_c2

open Polynomial Finset

/-- the monomial of the Vandermonde determinant attached to a permutation -/
noncomputable def mon (n : ℕ) (s : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  ∏ i, MvPolynomial.X (s i) ^ (i : ℕ)

/-- the sum of the monomials of the permutations of a given sign -/
noncomputable def part (n : ℕ) (u : ℤˣ) : MvPolynomial (Fin n) ℤ :=
  ∑ s : Equiv.Perm (Fin n), if Equiv.Perm.sign s = u then mon n s else 0

lemma rename_part (n : ℕ) (t : Equiv.Perm (Fin n)) (u : ℤˣ) :
    MvPolynomial.rename t (part n u) = part n (Equiv.Perm.sign t * u) := by
  unfold part
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => ?_
  have h : (Equiv.Perm.sign (t * s) = Equiv.Perm.sign t * u) ↔ Equiv.Perm.sign s = u := by
    rw [Equiv.Perm.sign_mul]; exact mul_right_inj _
  simp only [Equiv.coe_mulLeft, h]
  split_ifs
  · simp [mon]
  · simp

lemma sum_symm (n : ℕ) : (part n 1 + part n (-1)).IsSymmetric := by
  intro t
  rw [map_add, rename_part, rename_part]
  rcases Int.units_eq_one_or (Equiv.Perm.sign t) with h | h <;> simp [h, add_comm]

lemma prod_symm (n : ℕ) : (part n 1 * part n (-1)).IsSymmetric := by
  intro t
  rw [map_mul, rename_part, rename_part]
  rcases Int.units_eq_one_or (Equiv.Perm.sign t) with h | h <;> simp [h, mul_comm]

lemma vand (n : ℕ) {K : Type*} [CommRing K] (x : Fin n → K) :
    (Matrix.vandermonde x).det =
      MvPolynomial.aeval x (part n 1) - MvPolynomial.aeval x (part n (-1)) := by
  rw [Matrix.det_apply, ← map_sub, part, part, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
  · simp [h, mon, Matrix.vandermonde]
  · have h2 : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp [h, h2, mon, Matrix.vandermonde]

/-- signed coefficients: the values of the elementary symmetric polynomials at the roots -/
def cf (n : ℕ) (f : ℤ[X]) (i : Fin n) : ℤ := (-1) ^ ((i : ℕ) + 1) * f.coeff (n - (i + 1))

lemma transfer (n : ℕ) (p : MvPolynomial (Fin n) ℤ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin n) ℤ, ∀ (f : ℤ[X]) (x : Fin n → ℂ), f.Monic → f.natDegree = n →
      (f.map (algebraMap ℤ ℂ)).roots = univ.val.map x →
      MvPolynomial.aeval x p = ((MvPolynomial.aeval (cf n f) q : ℤ) : ℂ) := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) ℤ (n := n) (by simp) ⟨p, hp⟩
  refine ⟨q, fun f x hf hn hx => ?_⟩
  have h1 : p = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  have h2 : ∀ i : Fin n, MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℤ (i + 1))
      = algebraMap ℤ ℂ (cf n f i) := by
    intro i
    have hd : (f.map (algebraMap ℤ ℂ)).natDegree = n := by rw [hf.natDegree_map, hn]
    have hm := hf.map (algebraMap ℤ ℂ)
    have hv := Polynomial.coeff_eq_esymm_roots_of_splits
      (IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))) (k := n - (i + 1)) (by omega)
    have hs : n - (n - ((i : ℕ) + 1)) = i + 1 := by omega
    rw [hd, hs, hm.leadingCoeff, hx, Polynomial.coeff_map] at hv
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, cf, map_mul, hv, ← mul_assoc]
    simp [← mul_pow]
  rw [h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [h2]
  change _ = algebraMap ℤ ℂ _
  exact MvPolynomial.aeval_algebraMap_apply _ _ _

lemma cong (n : ℕ) (f g : ℤ[X])
    (h : f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)))
    (q : MvPolynomial (Fin n) ℤ) :
    (MvPolynomial.aeval (cf n f) q : ℤ) ≡ MvPolynomial.aeval (cf n g) q [ZMOD 2] := by
  have key : ∀ f : ℤ[X], ((MvPolynomial.aeval (cf n f) q : ℤ) : ZMod 2) =
      MvPolynomial.aeval (fun i : Fin n => (-1 : ZMod 2) ^ ((i : ℕ) + 1) *
        (f.map (Int.castRingHom (ZMod 2))).coeff (n - (i + 1))) q := by
    intro f
    change algebraMap ℤ (ZMod 2) _ = _
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 2
    ext i
    simp [cf]
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).1 (by rw [key, key, h])

lemma sign_count (n : ℕ) : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

lemma prod_pairs (n : ℕ) (x : Fin n → ℂ) :
    ∏ i, ∏ j ∈ univ.erase i, (x i - x j) =
      (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde x).det ^ 2 := by
  have h1 : ∀ i : Fin n, ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Iio i, (x i - x j)) * ∏ j ∈ Ioi i, (x i - x j) := by
    intro i
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp [lt_or_lt_iff_ne]
    · rw [Finset.disjoint_left]
      intro j; simp only [mem_Iio, mem_Ioi]; exact fun a b => lt_asymm a b
  have h2 : ∏ i, ∏ j ∈ Iio i, (x i - x j) = (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_comm' (by simp)
  have h3 : ∏ i, ∏ j ∈ Ioi i, (x i - x j) =
      (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde, ← sign_count, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, h2, h3]; ring

lemma discr_roots (n : ℕ) (f : ℤ[X]) (x : Fin n → ℂ) (hf : f.Monic) (hn : f.natDegree = n)
    (hx : (f.map (algebraMap ℤ ℂ)).roots = univ.val.map x) :
    (f.discr : ℂ) = (Matrix.vandermonde x).det ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hf hn, ← Polynomial.C_1, Polynomial.discr_C]
    simp
  have hr := Polynomial.resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 (hn ▸ hpos))
  have hm := hf.map (algebraMap ℤ ℂ)
  have hd : (f.map (algebraMap ℤ ℂ)).natDegree = n := by rw [hf.natDegree_map, hn]
  have hs := IsAlgClosed.splits (f.map (algebraMap ℤ ℂ))
  have he := Polynomial.resultant_eq_prod_eval (f.map (algebraMap ℤ ℂ))
    (f.derivative.map (algebraMap ℤ ℂ)) (n - 1)
    ((natDegree_map_le).trans (hn ▸ natDegree_derivative_le f)) hs
  rw [Polynomial.resultant_map_map, hd, hm.leadingCoeff, one_pow, one_mul, hx,
    ← Polynomial.derivative_map] at he
  rw [hn, hf.leadingCoeff, mul_one] at hr
  have hp : ((univ.val.map x).map
      (fun y => (derivative (f.map (algebraMap ℤ ℂ))).eval y)).prod =
      ∏ i, ∏ j ∈ univ.erase i, (x i - x j) := by
    rw [Multiset.map_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem : x i ∈ (f.map (algebraMap ℤ ℂ)).roots := by
      rw [hx]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    have := hs.eval_root_derivative hm hmem
    rw [Function.comp_apply, this, hx, ← Multiset.map_erase_of_mem _ _ (Finset.mem_univ i),
      Multiset.map_map]
    rfl
  rw [hp, prod_pairs, hr, map_mul, map_pow, map_neg, map_one] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) he

lemma exists_roots (n : ℕ) (f : ℤ[X]) (hf : f.Monic) (hn : f.natDegree = n) :
    ∃ x : Fin n → ℂ, (f.map (algebraMap ℤ ℂ)).roots = univ.val.map x := by
  have hc : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = n := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), hf.natDegree_map, hn]
  obtain ⟨l, hl⟩ := Quot.exists_rep (f.map (algebraMap ℤ ℂ)).roots
  have hl' : (f.map (algebraMap ℤ ℂ)).roots = (l : Multiset ℂ) := hl.symm
  rw [hl', Multiset.coe_card] at hc
  subst hc
  exact ⟨l.get, by rw [hl', Fin.univ_val_map, List.ofFn_get]⟩

lemma formula (n : ℕ) : ∃ s t : MvPolynomial (Fin n) ℤ, ∀ f : ℤ[X], f.Monic → f.natDegree = n →
    f.discr = (MvPolynomial.aeval (cf n f) s) ^ 2 - 4 * MvPolynomial.aeval (cf n f) t := by
  obtain ⟨s, hs⟩ := transfer n _ (sum_symm n)
  obtain ⟨t, ht⟩ := transfer n _ (prod_symm n)
  refine ⟨s, t, fun f hf hn => ?_⟩
  obtain ⟨x, hx⟩ := exists_roots n f hf hn
  have h1 := hs f x hf hn hx
  have h2 := ht f x hf hn hx
  have h3 := discr_roots n f x hf hn hx
  rw [vand] at h3
  rw [map_add] at h1
  rw [map_mul] at h2
  have : (f.discr : ℂ) = (((MvPolynomial.aeval (cf n f) s) ^ 2
      - 4 * MvPolynomial.aeval (cf n f) t : ℤ) : ℂ) := by
    rw [h3]; push_cast; rw [← h1, ← h2]; ring
  exact_mod_cast this

lemma sq_mod (a : ℤ) (ha : Odd a) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * m + 1 := by linear_combination 4 * hm
  omega

lemma arith (a b c d : ℤ) (h1 : a ≡ b [ZMOD 2]) (h2 : c ≡ d [ZMOD 2])
    (h : Odd (a ^ 2 - 4 * c)) : a ^ 2 - 4 * c ≡ b ^ 2 - 4 * d [ZMOD 8] := by
  have ha : Odd a := by
    by_contra hc
    rw [Int.not_odd_iff_even] at hc
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨m, hm⟩ := h
    ring_nf at hm; omega
  have hb : Odd b := by
    rw [Int.odd_iff] at *; unfold Int.ModEq at h1; omega
  have h3 := sq_mod a ha
  have h4 := sq_mod b hb
  unfold Int.ModEq at *
  omega

end OMA.P_mo_361251_c2

open OMA.P_mo_361251_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_361251_c2.main := by
  intro n f g hf hg hfn hgn hfg hodd
  obtain ⟨s, t, h⟩ := formula n
  rw [h f hf hfn] at hodd ⊢
  rw [h g hg hgn]
  exact arith _ _ _ _ (cong n f g hfg s) (cong n f g hfg t) hodd
