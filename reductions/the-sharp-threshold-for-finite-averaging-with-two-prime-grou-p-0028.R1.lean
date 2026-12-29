import OMAStatements.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028

namespace OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1

variable {n p q : ℕ}

lemma step_rep {x y : Fin n → ℚ} {s : Finset (Fin n)} {c : ℚ} {v : Fin n → ℤ}
    (hv : ∀ i, x i = c * (v i : ℚ))
    (hy : ∀ i, y i = if i ∈ s then (∑ j ∈ s, x j) / s.card else x i)
    (hs : s.card ≠ 0) :
    ∀ i, y i = (c / s.card) * (↑((if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i) : ℤ) : ℚ) := by
  intro i
  rw [hy i]
  split_ifs with hi
  · simp_rw [hv, Int.cast_sum]
    rw [← Finset.mul_sum]
    ring
  · rw [hv i]
    push_cast
    have hz : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs
    field_simp

lemma lift_sum {s : Finset (Fin n)} {v : Fin n → ℤ} :
    (∑ i, (if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i)) = (s.card : ℤ) * ∑ i, v i := by
  classical
  let w (i : Fin n) : ℤ := if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  change (∑ i, w i) = _
  rw [← Finset.sum_add_sum_compl s w, ← Finset.sum_add_sum_compl s v, mul_add]
  congr 1
  · calc
      ∑ i ∈ s, w i = ∑ _i ∈ s, ∑ j ∈ s, v j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [w, hi]
      _ = _ := by simp
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [w, Finset.mem_compl.mp hi]


lemma sum_centered {x : Fin n → ℚ} (hn : 0 < n) :
    (∑ i, (x i - mean x)) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp <;> ring

lemma primitive_exists {x : Fin n → ℚ} (hx : ¬∀ i j, x i = x j) :
    ∃ v, IsPrimitiveShape x v := by
  classical
  let z i := x i - mean x
  let D := ∏ i, (z i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (z i).pos)
  let u (i : Fin n) : ℤ := (D / (z i).den : ℕ) * (z i).num
  have hu (i : Fin n) : (u i : ℚ) = D * z i := by
    have hd : (z i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (z j).den) (Finset.mem_univ i)
    have he : ((D/(z i).den : ℕ) : ℚ) = D / (z i).den := by
      exact Nat.cast_div hd (by exact_mod_cast (z i).den_ne_zero)
    simp only [u, Int.cast_mul, Int.cast_natCast, he]
    rw [div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
  let g : ℕ := Finset.univ.gcd (fun i => (u i).natAbs)
  have hg : g ≠ 0 := by
    intro hg
    have hz (i : Fin n) : u i = 0 := by
      simpa using (Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ _))
    apply hx
    intro i j
    have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hi : z i = 0 := (mul_eq_zero.mp (by simpa [hz i] using (hu i).symm)).resolve_left hd
    have hj : z j = 0 := (mul_eq_zero.mp (by simpa [hz j] using (hu j).symm)).resolve_left hd
    dsimp [z] at hi hj
    linarith
  have hgd (i : Fin n) : (g : ℤ) ∣ u i := Int.dvd_natAbs.mp
    (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
  choose v hv using hgd
  have hmul : g * (Finset.univ.gcd fun i => (v i).natAbs) = g := by
    conv_rhs =>
      change (Finset.univ.gcd fun i => (u i).natAbs)
      simp only [hv, Int.natAbs_mul, Int.natAbs_natCast, Finset.gcd_mul_left, normalize_eq]
  refine ⟨v, ?_, (g : ℚ) / D, by positivity, ?_⟩
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) (hmul.trans (Nat.mul_one g).symm)
  · intro i
    have h := hu i
    rw [hv, Int.cast_mul, Int.cast_natCast] at h
    change z i = (g : ℚ) / D * (v i : ℚ)
    have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
    linarith

lemma primitive_scaling {w u : Fin n → ℤ} (hprim : Finset.univ.gcd (fun i => (w i).natAbs) = 1)
    (c : ℚ) (hu : ∀ i, (u i : ℚ) = c * (w i : ℚ)) :
    ∃ a : ℤ, ∀ i, u i = a * w i := by
  have hd (i : Fin n) : c.den ∣ (w i).natAbs := by
    have h : (u i : ℤ) * (c.den : ℤ) = c.num * w i := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hu i]
      have hc : c * c.den = c.num := (div_eq_iff (by exact_mod_cast c.den_ne_zero)).mp c.num_div_den
        |>.symm
      calc
        (c * (w i : ℚ)) * c.den = (c * c.den) * (w i : ℚ) := by ring
        _ = _ := by rw [hc]
    have h' : c.den ∣ c.num.natAbs * (w i).natAbs := by
      rw [← Int.natAbs_mul, ← h, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    exact c.reduced.symm.dvd_of_dvd_mul_left h'
  have hd' : c.den ∣ 1 := by
    rw [← hprim]
    exact Finset.dvd_gcd_iff.mpr (fun i _ => hd i)
  have he : c.den = 1 := Nat.dvd_one.mp hd'
  have hac : c = (c.num : ℚ) := by simpa [he] using c.num_div_den.symm
  refine ⟨c.num, fun i => ?_⟩
  have hz : (u i : ℚ) = (c.num : ℚ) * (w i : ℚ) := by rw [hu i, ← hac]
  exact_mod_cast hz

lemma gcd_uniform {v : Fin n → ℤ} {r : ℕ} (hd : r ∣ G v) :
    ∀ i j, (v i : ZMod r) = (v j : ZMod r) := by
  intro i j
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  exact hd.trans (Finset.gcd_dvd (b := (j,i)) (Finset.mem_univ _))

lemma uniform_gcd {v : Fin n → ℤ} {r : ℕ}
    (hd : ∀ i j, (v i : ZMod r) = (v j : ZMod r)) : r ∣ G v := by
  apply Finset.dvd_gcd_iff.mpr
  rintro ⟨i,j⟩ _
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hd j i)

lemma primitive_sum {x : Fin n → ℚ} {v : Fin n → ℤ} (hn : 0 < n)
    (hv : IsPrimitiveShape x v) : ∑ i, v i = 0 := by
  obtain ⟨_,c,hc,he⟩ := hv
  have h := sum_centered (x := x) hn
  simp_rw [he] at h
  rw [← Finset.mul_sum, ← Int.cast_sum] at h
  exact_mod_cast (mul_eq_zero.mp h).resolve_left hc.ne'

lemma prime_div_dimension {x : Fin n → ℚ} {v : Fin n → ℤ} (hn : 0 < n)
    (hv : IsPrimitiveShape x v) {r : ℕ} (hr : r.Prime) (hd : r ∣ G v) : r ∣ n := by
  letI : Fact r.Prime := ⟨hr⟩
  let i₀ : Fin n := ⟨0,hn⟩
  let a : ZMod r := v i₀
  have he (i : Fin n) : (v i : ZMod r) = a := gcd_uniform hd i i₀
  have ha : a ≠ 0 := by
    intro h
    have hk : r ∣ Finset.univ.gcd (fun i => (v i).natAbs) := by
      apply Finset.dvd_gcd_iff.mpr
      intro i _
      apply Int.natCast_dvd_natCast.mp
      exact Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((he i).trans h))
    rw [hv.1] at hk
    exact hr.not_dvd_one hk
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply (fun h : (n : ZMod r) * a = 0 => (mul_eq_zero.mp h).resolve_right ha)
  have hsum : (∑ i, (v i : ZMod r)) = 0 := by
    rw [← Int.cast_sum, primitive_sum hn hv, Int.cast_zero]
  simpa [he, nsmul_eq_mul] using hsum

lemma small_separating_set (v : Fin n → ℤ) (bad : Finset ℕ)
    (h : ∀ r ∈ bad, ∃ i j, (v i : ZMod r) ≠ (v j : ZMod r)) :
    ∃ s : Finset (Fin n), s.card ≤ max 2 bad.card ∧ ∀ r ∈ bad, (∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r) ≠ (v j : ZMod r)) := by
  classical
  let sep (r : ℕ) (s : Finset (Fin n)) := ∃ i ∈ s, ∃ j ∈ s, (v i : ZMod r) ≠ (v j : ZMod r)
  let options : Finset (Finset (Fin n)) := Finset.univ.filter fun s => ∀ r ∈ bad, sep r s
  have h0 : options.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => by simpa [sep] using h r hr⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image options Finset.card h0
  have hsep := (Finset.mem_filter.mp hs).2
  refine ⟨s,?_,hsep⟩
  by_cases hsmall : s.card ≤ 2
  · omega
  have hcritical (i : ↑s) : ∃ r ∈ bad, ¬ sep r (s.erase i) := by
    by_contra! hh
    have hlt := Finset.card_erase_lt_of_mem i.property
    exact hlt.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  choose f hf hfail using hcritical
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra! hne
    have hn : (i : Fin n) ≠ j := fun eq => hne (Subtype.ext eq)
    have hsmall' : ∃ k ∈ s, k ≠ (i : Fin n) ∧ k ≠ (j : Fin n) := by
      by_contra! hh
      have hsub : s ⊆ {(i : Fin n), (j : Fin n)} := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases he : k = (i : Fin n)
        · exact Or.inl he
        · exact Or.inr (hh k hk he)
      have hcard := Finset.card_le_card hsub
      simp [hn] at hcard
      omega
    obtain ⟨k,hk,hki,hkj⟩ := hsmall'
    have hunif (a : Fin n) (ha : a ∈ s) : (v a : ZMod (f i)) = (v k : ZMod (f i)) := by
      by_cases hai : a = (i : Fin n)
      · have hfail' := hfail j
        rw [← hij] at hfail'
        by_contra! hbad
        exact hfail' ⟨a,Finset.mem_erase.mpr ⟨hai.trans_ne hn,ha⟩,
          k,Finset.mem_erase.mpr ⟨hkj,hk⟩,hbad⟩
      · by_contra! hbad
        exact hfail i ⟨a,Finset.mem_erase.mpr ⟨hai,ha⟩,k,Finset.mem_erase.mpr ⟨hki,hk⟩,hbad⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hsep (f i) (hf i)
    exact hab ((hunif a ha).trans (hunif b hb).symm)
  have hb : Fintype.card (↑s) ≤ Fintype.card (↑bad) :=
    Fintype.card_le_of_injective (fun i => (⟨f i,hf i⟩ : ↑bad)) (fun _ _ hh => hf_inj (congrArg Subtype.val hh))
  simp at hb
  omega


lemma twice_le_pow (t : ℕ) : 2*t ≤ 2^t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    by_cases h : t = 0
    · subst t; decide +kernel
    · rw [pow_succ]
      omega

lemma twice_card_le_dim {n : ℕ} (hn : 0 < n) : 2*n.primeFactors.card ≤ n := by
  calc
    _ ≤ 2^n.primeFactors.card := twice_le_pow _
    _ = ∏ _r ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ r ∈ n.primeFactors, r :=
      Finset.prod_le_prod' fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma capacity_ge {p q n : ℕ} (hp : p.Prime) (hpq : p < q) (hm : M p q ≤ n) :
    max 2 (n.primeFactors.filter fun r => r ≠ p ∧ r ≠ q).card ≤ n-p := by
  have hpp := hp.two_le
  have h1 : min (q+2) (2*p+1) ≤ n := (le_max_right _ _).trans hm
  have hp2 : p+2 ≤ n := by omega
  refine max_le (by omega) ?_
  apply (Finset.card_filter_le _ _).trans
  by_cases hn : n ≤ 2*p
  · by_contra! h
    have hmem : n ∈ insert p ((Finset.Icc (p+2) (2*p)).filter fun m => m-p < m.primeFactors.card) :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2,hn⟩,h⟩)
    have hc : C p ≤ n := (le_max_left _ _).trans hm
    have hcut := Finset.le_sup (f := id) hmem
    change n ≤ _ at hcut
    unfold C at hc
    omega
  · have hsize := twice_card_le_dim (n := n) (by omega)
    omega

lemma one_admissible_step {x : Fin n → ℚ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : M p q ≤ n) (ha : Admissible p q x) (hnon : ¬ ∀ i j, x i = x j) :
    ∃ y : Fin n → ℚ, Step p q x y ∧ Admissible p q y ∧ mean y = mean x ∧
      let bad := (n.primeFactors.filter fun r => r ≠ p ∧ r ≠ q)
      let k := if max 2 bad.card ≤ n-q then q else p
      ∃ s : Finset (Fin n), s.card = k ∧ ∃ a, ∀ i ∈ s, y i = a := by
  classical
  let bad := (n.primeFactors.filter fun r => r ≠ p ∧ r ≠ q)
  let k := if max 2 bad.card ≤ n-q then q else p
  have hcap : max 2 bad.card ≤ n-k := by
    by_cases h : max 2 bad.card ≤ n-q
    · simpa [k,bad,h] using h
    · simpa [k,bad,h] using capacity_ge hp hpq hn
  have hsize : k = p ∨ k = q := by unfold k; split <;> simp
  have hk : 0 < k := hsize.elim (fun h => h ▸ hp.pos) (fun h => h ▸ hq.pos)
  have hnpos : 0 < n := by omega
  obtain ⟨v,hv⟩ := primitive_exists hnon
  have hsep (r : ℕ) (hr : r ∈ bad) : ∃ i j, (v i : ZMod r) ≠ (v j : ZMod r) := by
    by_contra! h
    have hr' := Finset.mem_filter.mp hr
    have hd : r ∣ G v := uniform_gcd h
    rcases ha with hc | hc
    · exact hnon hc
    · exact (hc v hv r (Nat.prime_of_mem_primeFactors hr'.1) hd).elim hr'.2.1 hr'.2.2
  obtain ⟨t,ht,htsep⟩ := small_separating_set v bad hsep
  obtain ⟨b,htb,_,hbc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ t) (show t.card ≤ n-k by omega) (by simp)
  let s := bᶜ
  have hs : s.card = k := by simp [s, Finset.card_compl,hbc]; omega
  let y (i : Fin n) := if i ∈ s then (∑ j ∈ s, x j) / s.card else x i
  have hstep : Step p q x y := ⟨s,hs ▸ hsize,fun _ => rfl⟩
  have hvsum := primitive_sum hnpos hv
  obtain ⟨_,c,hc,hrep⟩ := hv
  have hsz : (s.card : ℚ) ≠ 0 := by exact_mod_cast (by omega : s.card ≠ 0)
  let z (i : Fin n) : ℤ := if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i
  have hrepY (i : Fin n) : y i - mean x = (c / s.card) * (z i : ℚ) := by
    apply step_rep (x := fun j => x j - mean x) (y := fun j => y j - mean x)
      hrep _ (by omega) i
    intro j
    dsimp only [y]
    by_cases hj : j ∈ s
    · simp only [if_pos hj,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp
      <;> ring
    · simp [hj]
  have hmean : mean y = mean x := by
    have h0 : (∑ i, (y i - mean x)) = 0 := by
      simp_rw [hrepY]
      rw [← Finset.mul_sum, ← Int.cast_sum]
      change (c / (s.card : ℚ)) * (↑(∑ i, (if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i)) : ℚ) = 0
      rw [lift_sum,hvsum]; simp
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    change (∑ i, y i) / (n : ℚ) = mean x
    apply (div_eq_iff hnq).mpr
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h0
    simpa [mul_comm] using sub_eq_zero.mp h0
  refine ⟨y,hstep,?_,hmean,s,hs,(∑ j ∈ s, x j) / s.card,?_⟩
  · right
    intro w hw r hr hd
    by_contra! hbad
    have hrn := prime_div_dimension hnpos hw hr hd
    have hrmem : r ∈ bad := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,hrn,hnpos.ne'⟩,hbad⟩
    obtain ⟨i,hi,j,hj,hij⟩ := htsep r hrmem
    have h_not_in (ℓ : Fin n) (h : ℓ ∈ b) : ℓ ∉ s := by simpa [s] using h
    obtain ⟨hg,d,hdpos,hwrep⟩ := hw
    have hc' : c / (s.card : ℚ) ≠ 0 := div_ne_zero hc.ne' hsz
    have hsc (i : Fin n) : (z i : ℚ) = (d / (c / s.card)) * (w i : ℚ) := by
      rw [hmean] at hwrep
      have he := (hrepY i).symm.trans (hwrep i)
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hc').mpr
      rw [mul_comm]
      exact he
    obtain ⟨a,he⟩ := primitive_scaling hg (d / (c / s.card)) hsc
    have hwmod : (w i : ZMod r) = (w j : ZMod r) := gcd_uniform hd i j
    have hmod : (z i : ZMod r) = (z j : ZMod r) := by
      rw [he i,he j,Int.cast_mul,Int.cast_mul,hwmod]
    letI : Fact r.Prime := ⟨hr⟩
    have hunit : (k : ZMod r) ≠ 0 := by
      intro ht
      have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp ht
      rcases hsize with h | h
      · rw [h] at hdiv
        exact hbad.1 ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdiv)
      · rw [h] at hdiv
        exact hbad.2 ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdiv)
    simp only [z,if_neg (h_not_in i (htb hi)),if_neg (h_not_in j (htb hj)),Int.cast_mul,Int.cast_natCast,hs] at hmod
    exact hij (mul_left_cancel₀ hunit hmod)
  · intro i hi
    simp [y,hi]

def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
  ¬ GoodFrom p q (M p q-1)

-- In the critical case (29,31,33), the repeated block has size 31.
-- After fixing the mean and a nonzero scale, only one rational parameter remains.
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p < q →
  ∀ n, M p q ≤ n → ∀ x : Fin n → ℚ, Admissible p q x →
  (let bad := (n.primeFactors.filter fun r => r ≠ p ∧ r ≠ q)
   let k := if max 2 bad.card ≤ n-q then q else p
   ∃ s : Finset (Fin n), s.card = k ∧ ∃ a, ∀ i ∈ s, x i = a) → Mixable p q x

theorem main : H1 → H2 → type_of% @OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028.main := by
  intro lower block p q hp hq hpo hqo hpq
  refine ⟨?_,lower p q hp hq hpo hqo hpq⟩
  intro n hn x hx
  by_cases hconst : ∀ i j, x i = x j
  · have hnpos : 0 < n := by
      have h := (le_max_right (C p) _).trans hn
      omega
    have he : x = (fun _ => mean x) := by
      funext i
      have hsum : ∑ j, x j = n * x i := by
        rw [Finset.sum_congr rfl (fun j _ => hconst j i)]
        simp [nsmul_eq_mul]
      unfold mean
      rw [hsum]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
      field_simp
    change Relation.ReflTransGen (Step p q) x (fun _ => mean x)
    rw [← he]
  · obtain ⟨y,hxy,hy,hm,hs⟩ := one_admissible_step hp hq hpq hn hx hconst
    have hr := block p q hp hq hpo hqo hpq n hn y hy hs
    change Relation.ReflTransGen (Step p q) y (fun _ => mean y) at hr
    rw [hm] at hr
    exact (Relation.ReflTransGen.single hxy).trans hr

end OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1
