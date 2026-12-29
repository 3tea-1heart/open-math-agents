import OMAReductions.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028

namespace OMA.P_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1_H1

variable {n p q : ℕ}

def lift (s : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i ∈ s then ∑ j ∈ s, v j else (s.card : ℤ) * v i

lemma step_rep {x y : Fin n → ℚ} {s : Finset (Fin n)} {c : ℚ} {v : Fin n → ℤ}
    (hv : ∀ i, x i = c * (v i : ℚ))
    (hy : ∀ i, y i = if i ∈ s then (∑ j ∈ s, x j) / s.card else x i)
    (hs : s.card ≠ 0) :
    ∀ i, y i = (c / s.card) * (lift s v i : ℚ) := by
  intro i
  rw [hy i]
  unfold lift
  split_ifs with hi
  · simp_rw [hv, Int.cast_sum]
    rw [← Finset.mul_sum]
    ring
  · rw [hv i]
    push_cast
    have hz : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs
    field_simp

lemma lift_sum {s : Finset (Fin n)} {v : Fin n → ℤ} :
    (∑ i, lift s v i) = (s.card : ℤ) * ∑ i, v i := by
  classical
  rw [← Finset.sum_add_sum_compl s (lift s v), ← Finset.sum_add_sum_compl s v, mul_add]
  congr 1
  · calc
      ∑ i ∈ s, lift s v i = ∑ _i ∈ s, ∑ j ∈ s, v j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [lift, hi]
      _ = _ := by simp
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [lift, Finset.mem_compl.mp hi]

def residueLock (r : ℕ) (x : Fin n → ℚ) : Prop :=
  ∃ (c : ℚ) (v : Fin n → ℤ) (a : ZMod r),
    c ≠ 0 ∧ a ≠ 0 ∧ (∀ i, x i = c * (v i : ℚ)) ∧ ∀ i, (v i : ZMod r) = a

lemma lock_step {r : ℕ} [Fact r.Prime] {x y : Fin n → ℚ}
    (hp : (p : ZMod r) ≠ 0) (hq : (q : ZMod r) ≠ 0)
    (hx : residueLock r x) (hstep : Step p q x y) : residueLock r y := by
  rcases hx with ⟨c, v, a, hc, ha, hv, hmod⟩
  rcases hstep with ⟨s, hsize, hy⟩
  have hs : (s.card : ZMod r) ≠ 0 := by
    rcases hsize with h | h
    · simpa [h] using hp
    · simpa [h] using hq
  have hs' : s.card ≠ 0 := by
    intro h
    exact hs (by simp [h])
  refine ⟨c / s.card, lift s v, (s.card : ZMod r) * a, ?_, mul_ne_zero hs ha,
    step_rep hv hy hs', ?_⟩
  · exact div_ne_zero hc (by exact_mod_cast hs')
  · intro i
    by_cases hi : i ∈ s
    · simp [lift, hi, hmod, nsmul_eq_mul]
    · simp [lift, hi, hmod]

def valuationLock (p : ℕ) (x : Fin n → ℚ) : Prop :=
  ∃ (c : ℚ) (v : Fin n → ℤ) (b : Finset (Fin n)) (a : ℤ),
    c ≠ 0 ∧ b.card = p ∧ (a : ZMod p) ≠ 0 ∧
    (∑ i, v i) = 0 ∧ (∀ i, v i ≠ 0) ∧ (∀ i, x i = c * (v i : ℚ)) ∧
    (∀ i ∈ b, v i = a) ∧ ∀ i ∉ b, (v i : ZMod p) = 0

lemma single_complement_lock {x y : Fin n → ℚ} {s : Finset (Fin n)}
    (hcom : sᶜ.card = 1) (hodd : Odd s.card)
    (hy : ∀ i, y i = if i ∈ s then (∑ j ∈ s, x j) / s.card else x i)
    (hzero : (∑ i, x i) = 0) (hx : ∀ i, x i ≠ 0) : residueLock 2 y := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcom
  have hk : (s.card : ℚ) ≠ 0 := by
    have hpos : s.card ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
    exact_mod_cast hpos
  have hsum : ∑ i ∈ s, x i = -x j := by
    have h := Finset.sum_add_sum_compl s x
    rw [hj, Finset.sum_singleton, hzero] at h
    linarith
  have hod : (s.card : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide +kernel
    rw [htwo, zero_mul, zero_add]
  refine ⟨x j / s.card, fun i => if i ∈ s then -1 else (s.card : ℤ), 1,
    div_ne_zero (hx j) hk, by decide, ?_, ?_⟩
  · intro i
    rw [hy, hsum]
    by_cases hi : i ∈ s
    · simp [hi]
      ring
    · have h := Finset.mem_compl.mpr hi
      rw [hj, Finset.mem_singleton] at h
      subst i
      simp [hi, hk]
  · intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · simpa [hi] using hod

lemma valuation_or_parity {x y : Fin n → ℚ} [Fact p.Prime]
    (hn : n ≤ 2*p) {s : Finset (Fin n)}
    (hs : s.card = p) (hx : valuationLock p x)
    (hy : ∀ i, y i = if i ∈ s then (∑ j ∈ s, x j) / s.card else x i) :
    valuationLock p y ∨ residueLock 2 y := by
  classical
  rcases hx with ⟨c,v,b,a,hc,hb,ha,hzero,hnz,hrep,hinside,houtside⟩
  have hp : p.Prime := Fact.out
  have hz : s.card ≠ 0 := by simpa [hs] using hp.ne_zero
  have hsa : a ≠ 0 := by
    intro h
    exact ha (by simp [h])
  by_cases he : s = b
  · left
    have hxy : y = x := by
      funext i
      rw [hy i]
      split_ifs with hi
      · have hall : ∀ j ∈ s, x j = c * (a : ℚ) := by
          intro j hj
          rw [hrep, hinside j (he ▸ hj)]
        rw [Finset.sum_congr rfl hall, hall i hi]
        simp [hz]
      · rfl
    exact hxy.symm ▸ ⟨c,v,b,a,hc,hb,ha,hzero,hnz,hrep,hinside,houtside⟩
  by_cases hi : (s ∩ b).Nonempty
  · left
    let z := ∑ i ∈ s, v i
    have hmod : (z : ZMod p) = ((s ∩ b).card : ZMod p) * (a : ZMod p) := by
      have hsub : s ∩ b ⊆ s := Finset.inter_subset_left
      unfold z
      rw [← Finset.sum_sdiff hsub]
      push_cast
      have hadd : ∑ i ∈ s \ (s ∩ b), (v i : ZMod p) = 0 := by
        apply Finset.sum_eq_zero
        intro i hj
        rw [Finset.mem_sdiff, Finset.mem_inter] at hj
        exact houtside i (fun hib => hj.2 ⟨hj.1,hib⟩)
      rw [hadd, zero_add]
      rw [Finset.sum_congr rfl (fun i hj => congrArg (fun w : ℤ => (w : ZMod p))
        (hinside i (Finset.mem_inter.mp hj).2))]
      simp [nsmul_eq_mul]
    have hlt : (s ∩ b).card < p := by
      apply lt_of_le_of_ne (hs ▸ Finset.card_le_card Finset.inter_subset_left)
      intro he'
      have hh : s ∩ b = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      apply he
      exact Finset.eq_of_subset_of_card_le (by rw [← hh]; exact Finset.inter_subset_right) (by omega)
    have ha' : (z : ZMod p) ≠ 0 := by
      rw [hmod]
      apply mul_ne_zero _ ha
      intro hk
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hk
      exact hlt.not_ge (Nat.le_of_dvd hi.card_pos hd)
    have hz' : z ≠ 0 := by
      intro h
      exact ha' (by simp [h])
    refine ⟨c / s.card, lift s v, s, z, div_ne_zero hc (by exact_mod_cast hz),
      hs, ha', by rw [lift_sum, hzero, mul_zero], ?_, step_rep hrep hy hz, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ s
      · simpa [lift, h, z] using hz'
      · simp [lift, h, hz, hnz i]
    · intro i h
      simp [lift, h, z]
    · intro i h
      simp [lift, h, hs]
  · right
    have hds : Disjoint s b := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      exact hi
    have hun : s ∪ b = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hds, hs,hb,Fintype.card_fin]
      have hle := Finset.card_le_univ (s ∪ b)
      rw [Finset.card_union_of_disjoint hds,hs,hb,Fintype.card_fin] at hle
      omega
    have hcomp : sᶜ = b := by
      ext i
      rw [Finset.mem_compl]
      constructor
      · intro hh
        have h : i ∈ s ∪ b := by simp [hun]
        exact (Finset.mem_union.mp h).resolve_left hh
      · intro hh hhs
        exact (Finset.disjoint_left.mp hds) hhs hh
    have hsum : ∑ i ∈ s, v i = -(s.card : ℤ) * a := by
      have h := Finset.sum_add_sum_compl s v
      rw [hzero, hcomp, Finset.sum_congr rfl hinside] at h
      simp [hs,hb] at h ⊢
      linarith
    have hcc : (s.card : ℚ) ≠ 0 := by exact_mod_cast hz
    refine ⟨c * (a : ℚ), fun i => if i ∈ s then -1 else 1, 1,
      mul_ne_zero hc (by exact_mod_cast hsa), by decide, ?_, ?_⟩
    · intro i
      rw [hy i]
      by_cases hh : i ∈ s
      · have h' : ∑ i ∈ s, x i = c * (∑ i ∈ s, v i : ℤ) := by
          simp_rw [hrep, Int.cast_sum, Finset.mul_sum]
        simp only [hh, if_true, Int.cast_neg, Int.cast_one]
        rw [h', hsum]
        push_cast
        field_simp
      · have hij : i ∈ b := hcomp ▸ Finset.mem_compl.mpr hh
        simp [hh,hrep,hinside i hij]
    · intro i
      by_cases hh : i ∈ s
      · simp [hh]
      · simp [hh]


lemma odd_cast_two (h : Odd p) : (p : ZMod 2) ≠ 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  have htwo : (2 : ZMod 2) = 0 := by decide +kernel
  rw [htwo, zero_mul, zero_add]
  decide +kernel

lemma valuation_not_mixable {x : Fin n → ℚ} [Fact p.Prime]
    (hn : 0 < n) (hle : n ≤ 2*p) (hqle : n ≤ q+1) (hne : Even n)
    (hpodd : Odd p) (hqodd : Odd q) (hx : valuationLock p x) (hm : mean x = 0) :
    ¬ Mixable p q x := by
  intro hmix
  have hparity {y} (hr : Relation.ReflTransGen (Step p q) x y) :
      valuationLock p y ∨ residueLock 2 y := by
    induction hr with
    | refl => exact Or.inl hx
    | tail _ hy ih =>
      rcases ih with hv | hr
      · rcases hy with ⟨s, hs | hs, havg⟩
        · exact valuation_or_parity hle hs hv havg
        · have hcard := Finset.card_le_univ s
          rw [Fintype.card_fin, hs] at hcard
          have hc : sᶜ.card = 1 := by
            rw [Finset.card_compl, Fintype.card_fin, hs]
            obtain ⟨a,ha⟩ := hne
            obtain ⟨b,hb⟩ := hqodd
            omega
          rcases hv with ⟨c,v,b,a,hc',hb,ha,hz,hnz,hrep,hin,hout⟩
          right
          apply single_complement_lock hc (hs ▸ hqodd) havg
          · simp_rw [hrep]
            rw [← Finset.mul_sum, ← Int.cast_sum, hz]
            simp
          · intro i
            rw [hrep]
            exact mul_ne_zero hc' (by exact_mod_cast hnz i)
      · exact Or.inr (lock_step (odd_cast_two hpodd) (odd_cast_two hqodd) hr hy)
  change Relation.ReflTransGen (Step p q) x (fun _ => mean x) at hmix
  have hp' := hparity hmix
  rw [hm] at hp'
  let i : Fin n := ⟨0, hn⟩
  rcases hp' with ⟨c,v,b,a,hc,hb,ha,hz,hnz,hrep,hin,hout⟩ | ⟨c,v,a,hc,ha,hrep,hmod⟩
  · exact mul_ne_zero hc (by exact_mod_cast hnz i) (hrep i).symm
  · have hq : (v i : ℚ) = 0 := (mul_eq_zero.mp (hrep i).symm).resolve_left hc
    have hi : v i = 0 := by exact_mod_cast hq
    exact ha (by simpa [hi] using (hmod i).symm)

lemma admissible_of_unit_entry (v : Fin n → ℤ) (i₀ : Fin n)
    (hunit : v i₀ = 1) (hsum : ∑ i, v i = 0)
    (hsep : ∀ r : ℕ, r.Prime → ∃ i j, ¬ (r : ℤ) ∣ v i - v j) :
    Admissible p q (fun i => (v i : ℚ)) := by
  have hm : mean (fun i => (v i : ℚ)) = 0 := by
    unfold mean
    rw [← Int.cast_sum, hsum]
    simp
  right
  intro w hw r hr hd
  obtain ⟨hg,c,hc,hw⟩ := hw
  have hscale : ∀ i, w i = w i₀ * v i := by
    intro i
    have h := hw i
    have h₀ := hw i₀
    rw [hm, sub_zero] at h h₀
    simp [hunit] at h₀
    exact_mod_cast
      (show (w i : ℚ) = (w i₀ : ℚ) * (v i : ℚ) by
        apply (mul_left_cancel₀ hc.ne' : c * _ = c * _ → _)
        calc
          c * (w i : ℚ) = v i := h.symm
          _ = c * ((w i₀ : ℚ) * (v i : ℚ)) := by rw [← mul_assoc, ← h₀, one_mul])
  obtain ⟨i,j,hij⟩ := hsep r hr
  have hdiv : (r : ℤ) ∣ w i - w j := by
    apply Int.dvd_natAbs.mp
    apply Int.natCast_dvd_natCast.mpr
    exact hd.trans (Finset.gcd_dvd (b := (i,j)) (Finset.mem_univ _))
  rw [hscale i, hscale j, ← mul_sub] at hdiv
  have hpZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hrw := (hpZ.dvd_mul.mp hdiv).resolve_right hij
  have hg' : r ∣ Finset.univ.gcd (fun i => (w i).natAbs) := by
    apply Finset.dvd_gcd_iff.mpr
    intro j _
    rw [hscale]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left hrw _))
  rw [hg] at hg'
  exact (hr.not_dvd_one hg').elim


def minWitness (p t : ℕ) : Fin (p + (1 + (1+t))) → ℤ :=
  Fin.addCases (fun _ => 1) (Fin.addCases (fun _ => -2 * p * (t+1))
    (Fin.addCases (fun _ => p) (fun _ => 2*p)))

lemma minWitness_sum (p t : ℕ) : (∑ i, minWitness p t i) = 0 := by
  simp [minWitness, Fin.sum_univ_add, Finset.sum_const, nsmul_eq_mul]
  ring

lemma minWitness_lock [Fact p.Prime] (t : ℕ) :
    valuationLock p (fun i => (minWitness p t i : ℚ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let b : Finset (Fin (p + (1 + (1+t)))) := Finset.univ.map (Fin.castAddEmb _)
  refine ⟨1, minWitness p t, b, 1, one_ne_zero, by simp [b],
    by simp, minWitness_sum p t, ?_, by simp, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [minWitness]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [minWitness, hp.ne_zero]; positivity
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [minWitness,hp.ne_zero]
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    simp only [Fin.castAddEmb_apply, minWitness, Fin.addCases_left]
  · intro i hi
    revert hi
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i
    · exact (hj (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [minWitness]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;> simp [minWitness]

lemma minWitness_admissible (hp : p.Prime) {t : ℕ} (ht : 0 < t) :
    Admissible p q (fun i => (minWitness p t i : ℚ)) := by
  let i₀ : Fin (p+(1+(1+t))) := Fin.castAdd _ ⟨0,hp.pos⟩
  let j₁ : Fin (p+(1+(1+t))) := Fin.natAdd p (Fin.natAdd 1 (Fin.castAdd t (0 : Fin 1)))
  let j₂ : Fin (p+(1+(1+t))) := Fin.natAdd p (Fin.natAdd 1 (Fin.natAdd 1 ⟨0,ht⟩))
  have h₀ : minWitness p t i₀ = 1 := by simp only [minWitness,i₀, Fin.addCases_left]
  have h₁ : minWitness p t j₁ = p := by simp [minWitness,j₁]
  have h₂ : minWitness p t j₂ = 2*p := by simp only [minWitness,j₂, Fin.addCases_right]
  apply admissible_of_unit_entry _ i₀ h₀ (minWitness_sum p t)
  intro r hr
  by_cases h : (r : ℤ) ∣ (p : ℤ) - 1
  · refine ⟨j₂,i₀,?_⟩
    rw [h₂,h₀]
    intro hd
    have hd₂ : (r : ℤ) ∣ 2 * ((p : ℤ) - 1) := dvd_mul_of_dvd_right h _
    have hd₁ := dvd_sub hd hd₂
    have hz : 2 * (p : ℤ) - 1 - 2 * ((p : ℤ) - 1) = 1 := by ring
    rw [hz] at hd₁
    exact hr.not_dvd_one (Int.natCast_dvd_natCast.mp hd₁)
  · exact ⟨j₁,i₀,by simpa [h₁,h₀] using h⟩

theorem min_threshold_lower (hp : p.Prime) (hpodd : Odd p) (hqodd : Odd q) (hpq : p < q) :
    ¬ GoodFrom p q (min (q+2) (2*p+1)-1) := by
  intro hall
  letI : Fact p.Prime := ⟨hp⟩
  let d := min (q+1) (2*p)
  have hcut : min (q+2) (2*p+1)-1 = d := by dsimp [d]; omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k,hk⟩ := hpodd
    omega
  have hpd : p+3 ≤ d := by
    obtain ⟨a,ha⟩ := hpodd
    obtain ⟨b,hb⟩ := hqodd
    dsimp [d]
    omega
  let t := d-p-2
  have ht : 0 < t := by dsimp [t]; omega
  have heq : p+(1+(1+t)) = d := by dsimp [t]; omega
  have hl : p+(1+(1+t)) ≤ 2*p := by rw [heq]; exact min_le_right _ _
  have hr : p+(1+(1+t)) ≤ q+1 := by rw [heq]; exact min_le_left _ _
  have hev : Even (p+(1+(1+t))) := by
    rw [heq]
    unfold d
    rcases le_total (q+1) (2*p) with ha | ha
    · rw [min_eq_left ha]
      obtain ⟨k,hk⟩ := hqodd
      exact ⟨k+1, by omega⟩
    · rw [min_eq_right ha]
      exact ⟨p,by omega⟩
  have hm : mean (fun i => (minWitness p t i : ℚ)) = 0 := by
    unfold mean
    rw [← Int.cast_sum, minWitness_sum]
    simp
  exact valuation_not_mixable (by omega) hl hr hev hpodd hqodd (minWitness_lock t) hm
    (hall _ (by omega) _ (minWitness_admissible hp ht))


def capDim (t u : ℕ) := 1 + (1 + (t + (t+u)))

def capPlus {t u : ℕ} (j : Fin t) : Fin (capDim t u) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (t+u) j))

def capMinus {t u : ℕ} (j : Fin t) : Fin (capDim t u) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd t (Fin.castAdd u j)))

def capBase (t u : ℕ) : Fin (capDim t u) := Fin.castAdd _ (0 : Fin 1)

def capWitness {t : ℕ} (u : ℕ) (a : Fin t → ℕ) : Fin (capDim t u) → ℤ :=
  Fin.addCases (fun _ => 1) (Fin.addCases (fun _ => 1 - (capDim t u : ℤ))
    (Fin.addCases (fun i => 1+(a i : ℤ)) (Fin.addCases (fun i => 1-(a i : ℤ)) (fun _ => 1))))

lemma capWitness_sum {t u : ℕ} (a : Fin t → ℕ) : (∑ i, capWitness u a i) = 0 := by
  change (∑ i : Fin (1 + (1 + (t + (t+u)))), capWitness u a i) = 0
  simp only [capWitness, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  unfold capDim
  push_cast
  ring

lemma capWitness_base {t u : ℕ} (a : Fin t → ℕ) :
    capWitness u a (capBase t u) = 1 := by
  simp only [capWitness, capBase, Fin.addCases_left]

lemma capWitness_plus {t u : ℕ} (a : Fin t → ℕ) (j : Fin t) :
    capWitness u a (capPlus j) = 1+(a j : ℤ) := by
  simp only [capWitness, capPlus, Fin.addCases_right, Fin.addCases_left]

lemma capWitness_mod {t u : ℕ} (a : Fin t → ℕ) (i : Fin t) (r : ℕ)
    (hn : r ∣ capDim t u) (hdiv : ∀ j, i ≠ j → r ∣ a j)
    (x : Fin (capDim t u)) (hp : x ≠ capPlus i) (hm : x ≠ capMinus i) :
    (capWitness u a x : ZMod r) = 1 := by
  revert hp hm
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · simp only [capWitness, Fin.addCases_left, Int.cast_one, implies_true]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · intro _ _
      simp only [capWitness, Fin.addCases_right, Fin.addCases_left, Int.cast_sub,
        Int.cast_one, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hn, sub_zero]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · intro h _
        have hne : i ≠ l := by
          rintro rfl
          exact h rfl
        simp only [capWitness, Fin.addCases_right, Fin.addCases_left, Int.cast_add,
          Int.cast_one, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (hdiv l hne), add_zero]
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · intro _ h
          have hne : i ≠ m := by
            rintro rfl
            exact h rfl
          simp only [capWitness, Fin.addCases_right, Fin.addCases_left, Int.cast_sub,
            Int.cast_one, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (hdiv m hne), sub_zero]
        · simp only [capWitness, Fin.addCases_right, Int.cast_one, implies_true]

lemma reached_locked {r : ℕ} [Fact r.Prime] {x : Fin n → ℚ}
    (hn : 0 < n) (hp : (p : ZMod r) ≠ 0) (hq : (q : ZMod r) ≠ 0)
    (hx : residueLock r x) : ¬ Relation.ReflTransGen (Step p q) x (fun _ => 0) := by
  intro hm
  have hclosed {y} (hxy : Relation.ReflTransGen (Step p q) x y) : residueLock r y := by
    induction hxy with
    | refl => exact hx
    | tail _ hy hz => exact lock_step hp hq hz hy
  obtain ⟨c, v, a, hc, ha, hv, hmod⟩ := hclosed hm
  let i : Fin n := ⟨0, hn⟩
  have hz : (v i : ℚ) = 0 := (mul_eq_zero.mp (hv i).symm).resolve_left hc
  have hvz : v i = 0 := by exact_mod_cast hz
  exact ha (by simpa [hvz] using (hmod i).symm)

lemma capWitness_pair {t u : ℕ} (s : Finset (Fin (capDim t u))) (hk : sᶜ.card < t) :
    ∃ i : Fin t, capPlus i ∈ s ∧ capMinus i ∈ s := by
  classical
  by_contra! h
  let f (i : Fin t) : Fin (capDim t u) := if capPlus i ∈ s then capMinus i else capPlus i
  have hmap : Set.MapsTo f (Finset.univ : Finset (Fin t)) (↑sᶜ) := by
    intro i _
    rw [Finset.mem_coe, Finset.mem_compl]
    by_cases hi : capPlus i ∈ s
    · simpa [f,hi] using h i hi
    · simp [f,hi]
  have hdx : ∀ i j : Fin t, capPlus (u := u) i ≠ capMinus j := by
    intro i j he
    have hv := congrArg Fin.val he
    simp [capPlus,capMinus] at hv
    omega
  have hfi : Function.Injective f := by
    intro i j he
    by_cases hi : capPlus (u := u) i ∈ s <;> by_cases hj : capPlus (u := u) j ∈ s
    · apply Fin.ext
      have hv := congrArg Fin.val he
      simpa [f,hi,hj,capMinus] using hv
    · exact (hdx j i (by simpa [f,hi,hj] using he.symm)).elim
    · exact (hdx i j (by simpa [f,hi,hj] using he)).elim
    · change (if capPlus i ∈ s then capMinus i else capPlus i) =
        (if capPlus j ∈ s then capMinus j else capPlus j) at he
      rw [if_neg hi, if_neg hj] at he
      apply Fin.ext
      have hv := congrArg Fin.val he
      simp only [capPlus, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
  have hle := Finset.card_le_card_of_injOn f hmap hfi.injOn
  simp at hle
  omega

lemma capWitness_obstruction {t u : ℕ} (a r : Fin t → ℕ)
    (hcap : capDim t u - p < t) (hp : 0 < p) (hpq : p < q)
    (hprime : ∀ i, (r i).Prime) (hn : ∀ i, r i ∣ capDim t u)
    (hp' : ∀ i, ¬r i ∣ p) (hq' : ∀ i, ¬r i ∣ q)
    (hdiv : ∀ i j, i ≠ j → r i ∣ a j) :
    ¬ Mixable p q (fun i => (capWitness u a i : ℚ)) := by
  classical
  let v := capWitness u a
  let x : Fin (capDim t u) → ℚ := fun i => (v i : ℚ)
  have hpos : 0 < capDim t u := by unfold capDim; omega
  have hm : mean x = 0 := by
    dsimp [mean,x,v]
    rw [← Int.cast_sum, capWitness_sum]
    simp
  intro hmix
  change Relation.ReflTransGen (Step p q) x (fun _ => mean x) at hmix
  rw [hm] at hmix
  rcases hmix.cases_head with he | ⟨y, ⟨s,hsize,hy⟩,htail⟩
  · have hh := congrFun he (capBase t u)
    simp [x,v,capWitness_base] at hh
  have hsize' : p ≤ s.card := hsize.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hpq.le)
  have hsmall : sᶜ.card < t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨i,hi,hj⟩ := capWitness_pair s hsmall
  let R := r i
  haveI : Fact R.Prime := ⟨hprime i⟩
  have hpz : (p : ZMod R) ≠ 0 := fun hh => hp' i ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have hqz : (q : ZMod R) ≠ 0 := fun hh => hq' i ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have hs : (s.card : ZMod R) ≠ 0 := by rcases hsize with h | h <;> simp [h,hpz,hqz]
  have hz : s.card ≠ 0 := by omega
  have hout (j : Fin (capDim t u)) (hjs : j ∉ s) : (v j : ZMod R) = 1 :=
    capWitness_mod a i R (hn i) (hdiv i) j
      (fun h => hjs (h ▸ hi)) (fun h => hjs (h ▸ hj))
  have hsmod : (↑(∑ j ∈ s, v j) : ZMod R) = (s.card : ZMod R) := by
    have h := Finset.sum_add_sum_compl s (fun j => (v j : ZMod R))
    have hzero : ∑ j, (v j : ZMod R) = 0 := by
      rw [← Int.cast_sum]
      simp [v,capWitness_sum]
    have hcompl : ∑ j ∈ sᶜ, (v j : ZMod R) = (sᶜ.card : ZMod R) := by
      rw [Finset.sum_congr rfl (fun j hj => hout j (Finset.mem_compl.mp hj))]
      simp
    have ht : ((capDim t u : ℕ) : ZMod R) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hn i)
    have hcards : sᶜ.card + s.card = capDim t u := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ s
      rw [Fintype.card_fin] at this
      omega
    have hcardz : (sᶜ.card : ZMod R) + (s.card : ZMod R) = 0 := by
      rw [← Nat.cast_add, hcards, ht]
    rw [hzero,hcompl] at h
    rw [Int.cast_sum]
    linear_combination h - hcardz
  have hlock : residueLock R y := by
    refine ⟨1 / s.card, lift s v, s.card, by positivity, hs, ?_, ?_⟩
    · exact step_rep (c := 1) (v := v) (by simp [x]) hy hz
    · intro j
      by_cases hh : j ∈ s
      · simpa [lift,hh] using hsmod
      · simp [lift,hh,hout j hh]
  exact reached_locked hpos hpz hqz hlock htail

lemma two_pow_le_dim {n : ℕ} (hn : 0 < n) : 2^n.primeFactors.card ≤ n := by
  calc
    2^n.primeFactors.card = ∏ _r ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ r ∈ n.primeFactors, r := Finset.prod_le_prod' fun r hr =>
      (Nat.prime_of_mem_primeFactors hr).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma twice_add_two_le_pow {t : ℕ} (ht : 3 ≤ t) : 2*t+2 ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 2
    · subst t; decide +kernel
    · have h' := ih (by omega)
      rw [pow_succ]
      omega

lemma capacity_bad_dimension (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {m : ℕ} (hmlo : p+2 ≤ m) (hmhi : m ≤ 2*p) (hcap : m-p < m.primeFactors.card) :
    ¬ GoodFrom p q m := by
  classical
  intro hall
  let t := m.primeFactors.card
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hm : 0 < m := by omega
  have hsize : 2*t+2 ≤ m := (twice_add_two_le_pow ht).trans (two_pow_le_dim hm)
  let u := m-(2*t+2)
  have hd : capDim t u = m := by unfold capDim u; omega
  let e : Fin t ≃ m.primeFactors :=
    (Fintype.equivFinOfCardEq (by simp [t] : Fintype.card (↑m.primeFactors) = t)).symm
  let r (i : Fin t) : ℕ := e i
  have hr (i : Fin t) : r i ∈ m.primeFactors := (e i).property
  have hprime (i : Fin t) : (r i).Prime := Nat.prime_of_mem_primeFactors (hr i)
  have hinj : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  let a (i : Fin t) : ℕ := (m.primeFactors.erase (r i)).prod id
  have hpnd : ¬ p ∣ m := by
    rintro ⟨b,hb⟩
    have hlo : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hhi : b ≤ 2 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left p (show 3 ≤ b by omega)
      omega
    have hb' : b = 2 := by omega
    rw [hb'] at hb
    dsimp [t] at hsize
    omega
  have hqnd : ¬ q ∣ m := by
    rintro ⟨b,hb⟩
    have hlo : 1 ≤ b := by
      by_contra! h
      interval_cases b
      simp_all
    have hhi : b ≤ 1 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left q (show 2 ≤ b by omega)
      omega
    have hb' : b = 1 := by omega
    rw [hb',mul_one] at hb
    have hh : t = 1 := by simp [t,hb,hq.primeFactors]
    omega
  have hadd : ∀ i j, i ≠ j → r i ∣ a j := by
    intro i j hij
    exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨fun h => hij (hinj h), hr i⟩)
  have hsep : ∀ s : ℕ, s.Prime → ∃ i : Fin t, ¬ s ∣ a i := by
    intro s hs
    by_cases hs' : s ∈ m.primeFactors
    · let i : Fin t := e.symm ⟨s,hs'⟩
      have he : r i = s := by simp [r,i]
      refine ⟨i,?_⟩
      intro ha
      obtain ⟨j,hj,hsj⟩ := ((Nat.prime_iff.mp hs).dvd_finsetProd_iff id).mp ha
      have hh := (Nat.prime_dvd_prime_iff_eq hs
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hj))).mp hsj
      exact (Finset.mem_erase.mp hj).1 (hh ▸ he.symm)
    · refine ⟨⟨0,by omega⟩,?_⟩
      intro ha
      obtain ⟨j,hj,hsj⟩ := ((Nat.prime_iff.mp hs).dvd_finsetProd_iff id).mp ha
      have hh := (Nat.prime_dvd_prime_iff_eq hs
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hj))).mp hsj
      exact hs' (hh ▸ Finset.mem_of_mem_erase hj)
  have hadm : Admissible p q (fun i => (capWitness u a i : ℚ)) := by
    apply admissible_of_unit_entry _ (capBase t u) (capWitness_base a) (capWitness_sum a)
    intro s hs
    obtain ⟨i,hi⟩ := hsep s hs
    refine ⟨capPlus i, capBase t u, ?_⟩
    rw [capWitness_plus,capWitness_base,add_sub_cancel_left]
    exact fun h => hi (Int.natCast_dvd_natCast.mp h)
  apply capWitness_obstruction a r (by rw [hd]; exact hcap) hp.pos hpq hprime
    (fun i => hd ▸ Nat.dvd_of_mem_primeFactors (hr i)) ?_ ?_ hadd
    (hall _ hd.ge _ hadm)
  · intro i hi
    exact hpnd (((Nat.prime_dvd_prime_iff_eq (hprime i) hp).mp hi) ▸
      Nat.dvd_of_mem_primeFactors (hr i))
  · intro i hi
    exact hqnd (((Nat.prime_dvd_prime_iff_eq (hprime i) hq).mp hi) ▸
      Nat.dvd_of_mem_primeFactors (hr i))

theorem full_lower (hp : p.Prime) (hq : q.Prime) (hpodd : Odd p) (hqodd : Odd q)
    (hpq : p < q) : ¬ GoodFrom p q (M p q-1) := by
  by_cases h : C p ≤ min (q+2) (2*p+1)
  · rw [M,max_eq_right h]
    exact min_threshold_lower hp hpodd hqodd hpq
  · let f : Finset ℕ := insert p ((Finset.Icc (p+2) (2*p)).filter fun m => m-p < m.primeFactors.card)
    have hf : f.Nonempty := ⟨p, by simp [f]⟩
    obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup f hf id
    have hC : C p = m+1 := by
      have he' : f.sup id = m := he
      unfold C
      change 1 + f.sup id = m+1
      rw [he']; omega
    have hnot : m ≠ p := by
      have hp3 := hp.two_le
      intro hp'
      rw [hC,hp'] at h
      omega
    have hmem : m ∈ (Finset.Icc (p+2) (2*p)).filter fun m => m-p < m.primeFactors.card :=
      (Finset.mem_insert.mp hm).resolve_left hnot
    obtain ⟨hh,hcc⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hh
    have hM : M p q-1 = m := by rw [M,max_eq_left (by omega),hC]; omega
    rw [hM]
    exact capacity_bad_dimension hp hq hpq hlo hhi hcc

end OMA.P_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1_H1

theorem OMA.solution : OMA.R_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1.H1 := by
  intro p q hp hq hpodd hqodd hpq
  exact OMA.P_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028_R1_H1.full_lower hp hq hpodd hqodd hpq
