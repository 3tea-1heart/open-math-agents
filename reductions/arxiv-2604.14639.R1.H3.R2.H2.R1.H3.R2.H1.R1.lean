import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2

-- Reduction arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R2.H1.R1 of step arxiv-2604.14639.R1.H3.R2.H2.R1.H3.R2.H1
-- Credit: @adamtaheri

/-!
# Lifting the weighted row congruence at an odd prime

Source: Byun and Poznanović, arXiv:2604.14639, equation (1.4) and Conjecture 1.1(c).
This concerns the stronger divisibility step of wispiANt, restricted to
prime weights by Air-crypto. It does not assert uniqueness for all weights.
The starting congruence appears also in Schubr, edition 9, Lemma 5.1.
For squared powers compare the lifting in pending PR 332275. The loss
v_p(l) here permits lifting at every exponent, even if p divides l.

At block k, look for rows with the normalized increment zero modulo p^(lk).
For each admissible first digit c there is exactly one such residue below
p^(lk-v_p(l)). Successive representatives agree at the old precision.
The remaining task is to bound the lengths of constant runs. A new value
u first reached at depth k ≤ u must change again by depth u, for u ≥ p.
The two hypotheses distinguish the central digit from the other roots.
For the central digit we prove a second-column congruence, an exact
valuation and a lower bound, with no restriction on the size of l.
The square case is related to Schubr, section 6.1. For p = 3 compare
the valuation in the right-window reduction by pRizz (https://lefttosolve.com/r/26631).
The analogous left and right window work in PR 363378 uses additional
peak constraints. No pending file is imported.

Developed and formalized by Codex (gpt-6) with AI subagents.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2_H1_R1

/-- A falling factorial is polynomial even when the natural argument is below the degree. -/
theorem binom_desc_congr {m x y : ℕ} (h : x ≡ y [MOD m]) (k : ℕ) :
    x.descFactorial k ≡ y.descFactorial k [MOD m] := by
  have step (a b : ℕ) : a.descFactorial (b + 1) + b * a.descFactorial b =
      a * a.descFactorial b := by
    rw [Nat.descFactorial_succ, ← Nat.add_mul]
    rcases le_or_gt b a with hba | hba
    · rw [Nat.sub_add_cancel hba]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hba, Nat.mul_zero, Nat.mul_zero]
  induction k with
  | zero => exact Nat.ModEq.rfl
  | succ k ih =>
    apply (ih.mul_left k).add_right_cancel
    rw [step, step]
    exact h.mul ih

/-- The loss from dividing a falling factorial by its factorial is at most j
    powers of any odd prime in degree j+2. -/
theorem binom_lift {p n x y : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : x ≡ y [MOD p^n]) (j : ℕ) :
    p^j * x.choose (j+2) ≡ p^j * y.choose (j+2) [MOD p^n] := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := ho
    omega
  have hg : Nat.gcd (p^n) (j+2).factorial ∣ p^j := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (Nat.gcd_dvd_left (p^n) (j+2).factorial)
    have hdf := Nat.gcd_dvd_right (p^n) (j+2).factorial
    rw [hk] at hdf ⊢
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (j+2))).mp hdf
    have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p
      (show j+2 ≠ 0 by omega)
    have hb := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 2 ≤ p-1 by omega)) hlt
    exact pow_dvd_pow p (by omega)
  have hc := binom_desc_congr h (j+2)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hc
  apply ((hc.cancel_left_div_gcd (pow_pos hp.pos _)).mul_left' (p^j)).of_dvd
  have hm := Nat.mul_dvd_mul hg (dvd_refl (p^n / Nat.gcd (p^n) (j+2).factorial))
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left (p^n) (j+2).factorial)] at hm

theorem val_lt_exp {p l : ℕ} (hp : p.Prime) (hl : 0 < l) : padicValNat p l < l :=
  lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd hl pow_padicValNat_dvd)

-- The error between the determinant and the linear comparison has both factors.
theorem determinant_modeq {p k n l a b c d : ℕ} (hk : k ≤ n + l)
    (hab : a ≡ b [MOD p^l]) (hbd : b ≡ d [MOD p^n])
    (hs : c + b ≡ a + d [MOD p^k]) :
    c * b ≡ a * d [MOD p^k] := by
  have hprod := mul_dvd_mul hbd.dvd hab.symm.dvd
  have hsum := hs.dvd
  rw [Nat.modEq_iff_dvd]
  push_cast at hprod hsum ⊢
  rw [← pow_add] at hprod
  have herr := (pow_dvd_pow (p : ℤ) hk).trans hprod
  rw [show (a : ℤ) * d - (c : ℤ) * b =
      b * (((a : ℤ) + d) - ((c : ℤ) + b)) + ((d : ℤ) - b) * ((a : ℤ) - b) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hsum _) herr

theorem units_of_root {p l x : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hx : (x+1)^l ≡ x^l [MOD p]) : (¬ p ∣ x) ∧ (¬ p ∣ x+1) := by
  have heq := hx.dvd_iff dvd_rfl
  have hnx : ¬ p ∣ x := by
    intro hd
    have hd' := hp.dvd_of_dvd_pow (heq.mpr (dvd_pow hd hl.ne'))
    have := Nat.dvd_sub hd' hd
    simp [hp.not_dvd_one] at this
  exact ⟨hnx, fun h' => hnx (hp.dvd_of_dvd_pow (heq.mp (dvd_pow h' hl.ne')))⟩

-- The determinant of the two consecutive pairs equals y - x before taking powers.
theorem leading_iff {p l x y k : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hlt : x < y) (hmod : x ≡ y [MOD p]) (hx : (x+1)^l ≡ x^l [MOD p]) :
    ((y+1)^l + x^l ≡ (x+1)^l + y^l [MOD p^k]) ↔
      k ≤ padicValNat p (y-x) + padicValNat p l := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnx, hnx'⟩ := units_of_root hp hl hx
  have hny : ¬ p ∣ y := fun h' => hnx ((hmod.dvd_iff dvd_rfl).mpr h')
  have hny' : ¬ p ∣ y+1 := fun h' => hnx' (((hmod.add_right 1).dvd_iff dvd_rfl).mpr h')
  have shifted (t : ℕ) (hnt : ¬ p ∣ y+t) :
      (x+t)^l ≡ (y+t)^l [MOD p^(padicValNat p (y-x) + padicValNat p l)] := by
    have hlt' := Nat.add_lt_add_right hlt t
    have hpow := Nat.pow_lt_pow_left hlt' hl.ne'
    rw [Nat.modEq_iff_dvd' hpow.le, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hpow),
      padicValNat.pow_sub_pow ho hlt' (hmod.add_right t).dvd' hnt hl.ne',
      Nat.add_sub_add_right]
  have hm : x^l ≡ y^l [MOD p^(padicValNat p (y-x) + padicValNat p l)] :=
    shifted 0 hny
  constructor
  · intro h
    by_contra hk
    have hk' : padicValNat p (y-x) + padicValNat p l + 1 ≤ k := Nat.lt_of_not_ge hk
    have hx1 : (x+1)^l ≡ x^l [MOD p^1] := by simpa only [pow_one] using hx
    have hxyd := determinant_modeq le_rfl hx1 hm (h.of_dvd (pow_dvd_pow p hk'))
    rw [← mul_pow, ← mul_pow] at hxyd
    have hsub : (x+1)*y - (y+1)*x = y-x := by
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm y x, Nat.add_sub_add_left]
    have hab : (y+1)*x < (x+1)*y := by
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm y x]
      exact Nat.add_lt_add_left hlt _
    have hdiv : p ∣ (x+1)*y - (y+1)*x := by rw [hsub]; exact hmod.dvd'
    have hval := padicValNat.pow_sub_pow ho hab hdiv (hp.not_dvd_mul hnx' hny) hl.ne'
    have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
      (Nat.pow_lt_pow_left hab hl.ne'))).mp hxyd.dvd'
    rw [hval, hsub] at hv
    exact Nat.not_succ_le_self _ hv
  · intro hk
    exact ((shifted 1 hny').symm.add hm).of_dvd (pow_dvd_pow p hk)

theorem leading_ne {p l x y : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hlt : x < y) (hmod : x ≡ y [MOD p]) (hx : (x+1)^l ≡ x^l [MOD p^l]) :
    ¬ ((y+1)^l + x^l ≡ (x+1)^l + y^l [MOD p^(padicValNat p (y-x) + padicValNat p l + 1)]) := by
  intro h
  have hx' : (x+1)^l ≡ x^l [MOD p] := hx.of_dvd (dvd_pow dvd_rfl hl.ne')
  exact Nat.not_succ_le_self _ ((leading_iff hp ho hl hlt hmod hx').mp h)

-- Fermat's congruence from the binomial theorem.
theorem row_fermat {p : ℕ} (hp : p.Prime) (z : ℕ) : z^p ≡ z [MOD p] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q+1 := ⟨p-1, by have := hp.pos; omega⟩
  induction z with
  | zero => rw [zero_pow (Nat.succ_ne_zero q)]
  | succ z ih =>
    have hm : q+1 ∣ ∑ i ∈ Finset.range q, z^(i+1) * (q+1).choose (i+1) := by
      apply Finset.dvd_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hd : q+1 ∣ (q+1).choose (i+1) * (i+1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_right _ _
      exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hd).resolve_right
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (Nat.succ_lt_succ hi'))) _
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [one_pow, mul_one, Nat.cast_id, Nat.choose_self, Nat.choose_zero_right, pow_zero]
    simpa only [zero_add, Nat.add_comm 1 z] using (hm.modEq_zero_nat.add_right 1).add ih

theorem root_start {p l x : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hx : (x+1)^l ≡ x^l [MOD p]) : (x+1)^l ≡ x^l [MOD p^(padicValNat p l + 1)] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnx, hnx'⟩ := units_of_root hp hl hx
  have hk : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hfer (z : ℕ) (hz : ¬ p ∣ z) : z^(p-1) ≡ 1 [MOD p] := by
    apply Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hz)
    rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul]
    exact row_fermat hp z
  have hF := (hfer x hnx).trans (hfer (x+1) hnx').symm
  have hlt1 := Nat.pow_lt_pow_left (Nat.lt_succ_self x) hl.ne'
  have hlt2 := Nat.pow_lt_pow_left (Nat.lt_succ_self x) hk.ne'
  have hA := padicValNat.pow_sub_pow ho hlt1 hx.symm.dvd'
    (fun hd => hnx' (hp.dvd_of_dvd_pow hd)) hk.ne'
  have hB := padicValNat.pow_sub_pow ho hlt2 hF.dvd'
    (fun hd => hnx' (hp.dvd_of_dvd_pow hd)) hl.ne'
  have hk0 : padicValNat p (p-1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hk (by omega))
  rw [← pow_mul, ← pow_mul, mul_comm l, hk0, add_zero] at hA
  rw [← pow_mul, ← pow_mul] at hB
  have hmin : 1 ≤ padicValNat p ((x+1)^(p-1)-x^(p-1)) := by
    rw [← padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt2), pow_one]
    exact hF.dvd'
  symm
  rw [Nat.modEq_iff_dvd' hlt1.le, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt1),
    ← hA, hB, add_comm (padicValNat p l)]
  exact Nat.add_le_add_right hmin _

open Finset

/-- Sharp separation within one residue class gives a preimage of zero by counting. -/
theorem lift_by_count {p c A m : ℕ} (hc : c < p) (hm : 0 < m)
    (G : ℕ → ℕ) (hdiv : ∀ x, x ≡ c [MOD p] → A ∣ G x)
    (hsep : ∀ x y, x ≡ c [MOD p] → y ≡ c [MOD p] →
        G x ≡ G y [MOD A*m] → x ≡ y [MOD p*m]) :
    ∃ x, x < p*m ∧ x ≡ c [MOD p] ∧ A*m ∣ G x := by
  let f : Fin m → Fin m := fun i => ⟨G (p*i.val+c) / A % m, Nat.mod_lt _ hm⟩
  have hrow (i : Fin m) : p*i.val+c < p*m := by
    calc
      _ < p*i.val+p := Nat.add_lt_add_left hc _
      _ = p*(i.val+1) := (Nat.mul_succ _ _).symm
      _ ≤ p*m := Nat.mul_le_mul_left _ i.isLt
  have hbase (i : Fin m) : p*i.val+c ≡ c [MOD p] := Nat.ModEq.modulus_mul_add
  have hcancel (i : Fin m) : A * (G (p*i.val+c) / A) = G (p*i.val+c) :=
    Nat.mul_div_cancel' (hdiv _ (hbase i))
  have hinj : Function.Injective f := by
    intro i j hij
    have h : G (p*i.val+c) / A ≡ G (p*j.val+c) / A [MOD m] :=
      congrArg Fin.val hij
    have hg := h.mul_left' A
    rw [hcancel i, hcancel j] at hg
    have he := (hsep _ _ (hbase i) (hbase j) hg).eq_of_lt_of_lt (hrow i) (hrow j)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_right_cancel he))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨0, hm⟩
  refine ⟨_, hrow i, hbase i, ?_⟩
  have h : G (p*i.val+c) / A % m = 0 := congrArg Fin.val hi
  have hd := Nat.mul_dvd_mul_left A (Nat.dvd_of_mod_eq_zero h)
  rwa [hcancel i] at hd

/-- The factor p^j absorbs the denominator loss in column j+2. -/
theorem tail_gain {p l x y n : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : x ≡ y [MOD p^n]) (k : ℕ) :
    p^l * (∑ j ∈ range k, (p^j * x.choose (j+2))^l) ≡
    p^l * (∑ j ∈ range k, (p^j * y.choose (j+2))^l) [MOD p^(l+n)] := by
  rw [pow_add]
  apply Nat.ModEq.mul_left'
  induction k with
  | zero => simp only [sum_range_zero]; exact Nat.ModEq.rfl
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    exact ih.add ((binom_lift hp ho h k).pow l)

/-- In one root class, the determinant fixes the first nonzero digit.
    The terms starting at column two cannot cancel it. -/
theorem root_congr {p l x y a : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hmod : x ≡ y [MOD p]) (hx : (x+1)^l ≡ x^l [MOD p]) (k : ℕ) :
    let F (z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    F (y+1) + F x ≡ F (x+1) + F y [MOD p^a] →
      x ≡ y [MOD p^(a-padicValNat p l)] := by
  intro F he
  have aux (u v : ℕ) (hu : (u+1)^l ≡ u^l [MOD p]) (huv : u ≡ v [MOD p])
      (hlt : u < v) (h : F (v+1) + F u ≡ F (u+1) + F v [MOD p^a]) :
      u ≡ v [MOD p^(a-padicValNat p l)] := by
    let : Fact p.Prime := ⟨hp⟩
    apply (Nat.modEq_iff_dvd' hlt.le).2
    apply (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hlt)).2
    by_contra hbad
    let n := padicValNat p (v-u)
    let t := n + padicValNat p l + 1
    have hxy : u ≡ v [MOD p^n] :=
      (Nat.modEq_iff_dvd' hlt.le).mpr pow_padicValNat_dvd
    have hle : t ≤ l+n := by
      have := val_lt_exp hp hl
      unfold t
      omega
    have ha := ((tail_gain (l:=l) hp ho (hxy.symm.add_right 1) k).add
      (tail_gain hp ho hxy k)).of_dvd (pow_dvd_pow p hle)
    have hm := h.of_dvd (pow_dvd_pow p (show t ≤ a by unfold t n; omega))
    unfold F at hm
    rw [add_add_add_comm ((v+1)^l), add_add_add_comm ((u+1)^l)] at hm
    have hh := (leading_iff (k:=t) hp ho hl hlt huv hu).mp (ha.add_right_cancel hm)
    unfold t n at hh
    omega
  rcases lt_trichotomy x y with h | h | h
  · exact aux x y hx hmod h he
  · exact h ▸ Nat.ModEq.rfl
  · have hy := (((hmod.symm.add_right 1).pow l).trans hx).trans (hmod.pow l)
    exact (aux y x hy hmod.symm h he.symm).symm

theorem digit_root {p l x c : ℕ} (h : x ≡ c [MOD p])
    (hc : (c+1)^l ≡ c^l [MOD p]) : (x+1)^l ≡ x^l [MOD p] :=
  (((h.add_right 1).pow l).trans hc).trans (h.symm.pow l)

/-- Each root of the first digit gives exactly one row in a complete
    period at every block depth k. This includes the case p divides l. -/
theorem unique_row_lift {p l c k : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hc : c < p) (hr : (c+1)^l ≡ c^l [MOD p]) (hk : 0 < k) :
    let F (z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    ∃! x : ℕ, x < p^(l*k-padicValNat p l) ∧ x ≡ c [MOD p] ∧
      F (x+1) ≡ F x [MOD p^(l*k)] := by
  intro F
  let v := padicValNat p l
  let A := p^(v+1)
  let m := p^(l*k-v-1)
  let G (x : ℕ) := F (x+1) - F x
  have hv : v+1 ≤ l := val_lt_exp hp hl
  have hkl : l ≤ l*k := Nat.le_mul_of_pos_right l hk
  have hm : 0 < m := pow_pos hp.pos _
  have he : p*m = p^(l*k-v) := by
    unfold m
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l*k-v)]
  have he' : A*m = p^(l*k) := by
    unfold A m
    rw [← pow_add, show v+1+(l*k-v-1) = l*k by omega]
  have mono (x : ℕ) : F x ≤ F (x+1) := by
    refine Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_left _ ?_)
    have hsum (s : ℕ) :
        (∑ j ∈ range s, (p^j * x.choose (j+2))^l) ≤
        ∑ j ∈ range s, (p^j * (x+1).choose (j+2))^l := by
      induction s with
      | zero => exact le_rfl
      | succ s ih =>
        rw [sum_range_succ, sum_range_succ]
        exact Nat.add_le_add ih (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.choose_le_succ x _)) _)
    exact hsum k
  have hdiv (x : ℕ) (h : x ≡ c [MOD p]) : A ∣ G x := by
    have ht (y : ℕ) : F y ≡ y^l [MOD A] := by
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hv) _
    have hf := ((ht (x+1)).trans (root_start hp ho hl (digit_root h hr))).trans (ht x).symm
    exact hf.symm.dvd'
  have hsep (x y : ℕ) (hx : x ≡ c [MOD p]) (hy : y ≡ c [MOD p])
      (h : G x ≡ G y [MOD A*m]) : x ≡ y [MOD p*m] := by
    rw [he]
    rw [he'] at h
    apply root_congr hp ho hl (hx.trans hy.symm) (digit_root hx hr) k
    have hh := h.symm.add_right (F y + F x)
    unfold G at hh
    rw [← add_assoc, Nat.sub_add_cancel (mono y), add_comm (F y) (F x),
      ← add_assoc (F (x+1) - F x) (F x) (F y),
      Nat.sub_add_cancel (mono x)] at hh
    exact hh
  obtain ⟨x, hlt, hx, hg⟩ := lift_by_count hc hm G hdiv hsep
  refine ⟨x, ⟨he ▸ hlt, hx, ?_⟩, ?_⟩
  · rw [he'] at hg
    exact ((Nat.modEq_iff_dvd' (mono x)).mpr hg).symm
  · rintro y ⟨hylt, hy, hyf⟩
    have hgy : A*m ∣ G y := by rw [he']; exact hyf.symm.dvd'
    change y < p^(l*k-v) at hylt
    rw [← he] at hylt
    exact (hsep y x hy hx (hgy.modEq_zero_nat.trans hg.zero_modEq_nat)).eq_of_lt_of_lt hylt hlt

/-- New columns vanish at every earlier precision. -/
theorem crop_row {p l k r : ℕ} (h : k ≤ r) (x : ℕ) :
    let F (s z : ℕ) := z^l + p^l * (∑ j ∈ range s, (p^j * z.choose (j+2))^l)
    F r x ≡ F k x [MOD p^(l*k)] := by
  intro F
  induction r, h using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ r h ih =>
    apply Nat.ModEq.trans _ ih
    unfold F
    rw [sum_range_succ, mul_add, ← add_assoc]
    apply Nat.add_modEq_left_iff.mpr
    rw [mul_pow, ← pow_mul]
    have hd : p^(l*k) ∣ p^(r*l) := pow_dvd_pow p (by rw [mul_comm l k]; exact Nat.mul_le_mul_right _ h)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

/-- A full test in row r is exactly the r-block condition, after removing
    the constant column and cancelling one power block. -/
-- Adapted from row_two in the upstream reduction by wispiANt.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/82a4b4515096444f17db8b6cd41712f3afab8c39/reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.lean#L58-L72 (via LTS Wiki)
theorem row_normalize {p l r : ℕ} (hp : 0 < p) (hl : 0 < l) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * p^i)^l
    let F (z : ℕ) := z^l + p^l * (∑ j ∈ range r, (p^j * z.choose (j+2))^l)
    ((p : ℤ)^(l*(r+1)) ∣ (D (r+1) : ℤ) - (D r : ℤ)) ↔
      F (r+1) ≡ F r [MOD p^(l*r)] := by
  intro D F
  have expand (z : ℕ) :
      (∑ i ∈ range (r+2), (z.choose i * p^i)^l) = 1 + p^l * F z := by
    unfold F
    rw [sum_range_succ', sum_range_succ', mul_add, ← mul_assoc, mul_sum]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add,
      Nat.choose_one_right, pow_one]
    have e : (∑ j ∈ range r, (z.choose (j+1+1) * p^(j+1+1))^l) =
        ∑ j ∈ range r, p^l*p^l*(p^j * z.choose (j+2))^l := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ, pow_succ]
      ring
    rw [e]
    ring
  have er : D r = 1 + p^l * F r := by
    rw [← expand r, sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r+1),
      zero_mul, zero_pow hl.ne', add_zero]
  have es : D (r+1) = 1 + p^l * F (r+1) := expand _
  rw [← Nat.cast_pow, ← Nat.modEq_iff_dvd, es, er, mul_add, mul_one,
    add_comm (l*r) l, pow_add]
  exact (Nat.ModEq.add_iff_left Nat.ModEq.rfl).trans
    ((Nat.ModEq.mul_left_cancel_iff' (pow_pos hp l).ne').trans Nat.ModEq.comm)


/-- For every first digit, the unique roots at successive depths fit
    together as base-p expansions, including when p divides l. -/
theorem compatible_lifts {p l c : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hc : c < p) (hr : (c+1)^l ≡ c^l [MOD p]) :
    let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    ∃ f : ℕ → ℕ, f 0 = c ∧
      (∀ k, 0 < k → f k < p^(l*k-padicValNat p l) ∧ f k ≡ c [MOD p] ∧
        F k (f k+1) ≡ F k (f k) [MOD p^(l*k)]) ∧
      (∀ k t, 0 < k → k ≤ t → f t % p^(l*k-padicValNat p l) = f k) := by
  classical
  intro F
  have h (k : ℕ) (hk : 0 < k) := (unique_row_lift hp ho hl hc hr hk).exists
  let f (k : ℕ) := if hk : 0 < k then Classical.choose (h k hk) else c
  have hf (k : ℕ) (hk : 0 < k) : f k < p^(l*k-padicValNat p l) ∧ f k ≡ c [MOD p] ∧
      F k (f k+1) ≡ F k (f k) [MOD p^(l*k)] := by
    unfold f
    rw [dif_pos hk]
    exact Classical.choose_spec (h k hk)
  refine ⟨f, by simp [f], hf, ?_⟩
  intro k t hk ht
  obtain ⟨hw, hkc, hkf⟩ := hf k hk
  obtain ⟨_, htc, htf⟩ := hf t (hk.trans_le ht)
  have ht' : F k (f t+1) ≡ F k (f t) [MOD p^(l*k)] :=
    ((crop_row (p:=p) (l:=l) ht (f t+1)).symm.trans
      (htf.of_dvd (pow_dvd_pow p (Nat.mul_le_mul_left l ht)))).trans (crop_row ht (f t))
  have he : F k (f k+1) + F k (f t) ≡ F k (f t+1) + F k (f k) [MOD p^(l*k)] := by
    rw [add_comm (F k (f t+1))]
    exact hkf.add ht'.symm
  have hv := root_congr hp ho hl (htc.trans hkc.symm) (digit_root htc hr) k he
  exact Eq.trans hv (Nat.mod_eq_of_lt hw)

/-- A root that occurs at depth r cannot repeat at a later row in the same
    residue class until at least p^(lr-v_p(l)) further rows have passed. -/
theorem gap_between_rows {p l r s : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hr : 0 < r) (hrs : r < s) (hmod : r ≡ s [MOD p]) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * p^i)^l
    (p : ℤ)^(l*(r+1)) ∣ (D (r+1) : ℤ) - (D r : ℤ) →
    (p : ℤ)^(l*(s+1)) ∣ (D (s+1) : ℤ) - (D s : ℤ) →
    r + p^(l*r-padicValNat p l) ≤ s := by
  intro D h1 h2
  let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
  have hR : F r (r+1) ≡ F r r [MOD p^(l*r)] := (row_normalize hp.pos hl).mp h1
  have hS : F s (s+1) ≡ F s s [MOD p^(l*s)] := (row_normalize hp.pos hl).mp h2
  have hS' : F r (s+1) ≡ F r s [MOD p^(l*r)] :=
    ((crop_row (p:=p) (l:=l) hrs.le (s+1)).symm.trans
      (hS.of_dvd (pow_dvd_pow p (Nat.mul_le_mul_left l hrs.le)))).trans (crop_row hrs.le s)
  have hf (x : ℕ) : F r x ≡ x^l [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow dvd_rfl hl.ne') _)
  have hroot := ((hf (r+1)).symm.trans (hR.of_dvd
    (dvd_pow dvd_rfl (Nat.mul_pos hl hr).ne'))).trans (hf r)
  have he : F r (s+1) + F r r ≡ F r (r+1) + F r s [MOD p^(l*r)] := by
    rw [add_comm (F r (r+1))]
    exact hS'.add hR.symm
  exact (root_congr hp ho hl hmod hroot r he).add_le_of_lt hrs

/-- A value reached by a jump must change again by the depth equal
    to that value. For monotone lifts, this is precisely absence of
    fixed points in the given range. -/
theorem gap_iff_no_fixed {f : Nat → Nat} {p : Nat} (hf : f 0 < p)
    (hmono : ∀ i j, i ≤ j → f i ≤ f j) :
    (∀ k : Nat, 0 < k → f (k-1) < f k → p ≤ f k → k ≤ f k →
      ∃ t, k < t ∧ t ≤ f k ∧ f k < f t) ↔
    ∀ r, p ≤ r → f r ≠ r := by
  constructor
  · intro hg r hr he
    have attain (j : Nat) (hj : f j = r) :
        ∃ k, k ≤ j ∧ 0 < k ∧ f (k-1) < f k ∧ f k = r := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : f j = r
        · obtain ⟨k, hk, hpos, hstep, hval⟩ := ih h
          exact ⟨k, by omega, hpos, hstep, hval⟩
        · have := hmono j (j+1) (by omega)
          exact ⟨j+1, by omega, by omega, by rw [Nat.add_sub_cancel]; omega, hj⟩
    obtain ⟨k, hle, hpos, hstep, hval⟩ := attain r he
    obtain ⟨t, _, ht, hgt⟩ := hg k hpos hstep (by omega) (by omega)
    have := hmono t r (by omega)
    omega
  · intro hn k _ _ hp hk
    have hh := hn (f k) hp
    have hm := hmono k (f k) hk
    have hne : k ≠ f k := by
      intro he
      exact hh (congrArg f he.symm)
    exact ⟨f k, by omega, by omega, by omega⟩

/-- The even powers of u cancel in the difference. -/
theorem cubic_remainder (u : ℤ) (l : ℕ) :
    u^3 ∣ (1+u)^l - (1-u)^l - 2*l*u := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := sq_dvd_add_pow_sub_sub u (1:ℤ) l
    have h2 := sq_dvd_add_pow_sub_sub (-u) (1:ℤ) l
    simp only [one_pow, one_mul, neg_sq, ← sub_eq_add_neg] at h1 h2
    have ht : u^2 ∣ (1+u)^l + (1-u)^l - 2 := by
      convert! dvd_add h1 h2 using 1
      ring
    have hm := mul_dvd_mul (dvd_refl u) ht
    rw [← pow_succ'] at hm
    push_cast
    rw [pow_succ (1+u) l, pow_succ (1-u) l]
    convert! dvd_add ih hm using 1
    ring

theorem centered_power {b u x y : ℤ} {l : ℕ}
    (h1 : b ∣ l*u) (h2 : b ∣ u^2) (hd : u ∣ x-y) :
    b ∣ x^l - y^l := by
  have hs := sq_dvd_add_pow_sub_sub (x-y) y l
  rw [add_sub_cancel] at hs
  have ht := (h2.trans (pow_dvd_pow_of_dvd hd 2)).trans hs
  have hu := h1.trans (mul_dvd_mul (dvd_refl (l:ℤ)) hd)
  convert! dvd_add ht (dvd_mul_of_dvd_right hu (y^(l-1))) using 1
  ring

/-- The arithmetic first-column test at the central residue implies
    b divides l*u and b² divides u³, even when p divides l. -/
theorem center_valuation {p l r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hcen : p ∣ 2*r+1) (hfirst : (r+1)^l ≡ r^l [MOD p^l]) :
    p^l ∣ l*(2*r+1) ∧ p^l ∣ (2*r+1)^2 ∧ p^(2*l) ∣ (2*r+1)^3 := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 := hfirst.of_dvd (dvd_pow dvd_rfl hl.ne')
  have hu := (units_of_root hp hl h0).2
  have hsq : (r+1)^2 - r^2 = 2*r+1 := Nat.sub_eq_of_eq_add (by ring)
  have hlt : r^2 < (r+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hd : p ∣ (r+1)^2-r^2 := by rw [hsq]; exact hcen
  have h2 := hfirst.symm.pow 2
  rw [← pow_mul, ← pow_mul, mul_comm l 2, pow_mul, pow_mul] at h2
  have hv := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt
    (Nat.pow_lt_pow_left hlt hl.ne'))).mp h2.dvd'
  rw [padicValNat.pow_sub_pow ho hlt hd (fun h => hu (hp.dvd_of_dvd_pow h)) hl.ne', hsq] at hv
  have h3 : 3 ≤ p := by
    obtain ⟨t, ht⟩ := ho
    have := hp.two_le
    omega
  have aux (j : ℕ) : 3*j ≤ p^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hb := Nat.mul_le_mul_left (p^j) h3
      by_cases hj : j = 0
      · subst j; simpa using h3
      · omega
  have ht := (aux (padicValNat p l)).trans (Nat.le_of_dvd hl pow_padicValNat_dvd)
  have hw : p^(l-padicValNat p l) ∣ 2*r+1 :=
    (padicValNat_dvd_iff_le (by omega : 2*r+1 ≠ 0)).mpr (by omega)
  have hq (k : ℕ) := pow_dvd_pow_of_dvd hw k
  simp only [← pow_mul] at hq
  refine ⟨?_, (pow_dvd_pow p (show l ≤ (l-padicValNat p l)*2 by omega)).trans (hq 2),
    (pow_dvd_pow p (show 2*l ≤ (l-padicValNat p l)*3 by omega)).trans (hq 3)⟩
  have hm := mul_dvd_mul (pow_padicValNat_dvd (p:=p) (n:=l)) hw
  rw [← pow_add, Nat.add_sub_of_le (val_lt_exp hp hl).le] at hm
  exact hm

/-- Retain the second column, expanding at 2r+1 = 0. The modulus is b²
    even for exponents divisible by the base prime. -/
theorem center_expansion {r l : ℕ} {b : ℤ} (hr : 1 ≤ r) (he : Even l)
    (h1 : b ∣ (l:ℤ)*(2*r+1)) (h2 : b ∣ (2*(r:ℤ)+1)^2)
    (h3 : b^2 ∣ (2*(r:ℤ)+1)^3)
    (h : b^2 ∣ ((r:ℤ)+1)^l + b*((r+1).choose 2:ℤ)^l -
      ((r:ℤ)^l + b*(r.choose 2:ℤ)^l)) :
    b^2 ∣ 2*4^l*l*(2*(r:ℤ)+1) - b*(3^l-1) := by
  let u := 2*(r:ℤ)+1
  have hA : 8*((r+1).choose 2:ℤ) = u^2-1 := by
    have ha := Nat.add_one_mul_choose_eq r 1
    rw [Nat.choose_one_right] at ha
    have hz := congrArg (fun x : ℕ => (x:ℤ)) ha
    push_cast at hz
    unfold u
    linear_combination -4 * hz
  have hB : 8*(r.choose 2:ℤ) = u^2-4*u+3 := by
    have hb := Nat.choose_succ_right_eq r 1
    rw [Nat.choose_one_right] at hb
    have hz := congrArg (fun x : ℕ => (x:ℤ)) hb
    push_cast [Nat.cast_sub hr] at hz
    unfold u
    linear_combination 4 * hz
  have ha := centered_power (x:=8*((r+1).choose 2:ℤ)) (y:=-1) h1 h2
    (show u ∣ 8*((r+1).choose 2:ℤ)-(-1) by rw [hA]; exact ⟨u, by ring⟩)
  have hb := centered_power (x:=8*(r.choose 2:ℤ)) (y:=3) h1 h2
    (show u ∣ 8*(r.choose 2:ℤ)-3 by rw [hB]; exact ⟨u-4, by ring⟩)
  rw [he.neg_pow, one_pow, mul_pow] at ha
  rw [mul_pow] at hb
  have htail := mul_dvd_mul (dvd_refl b) (dvd_sub ha hb)
  rw [← sq] at htail
  have hlead := h3.trans (cubic_remainder u l)
  rw [show 1+u = 2*((r:ℤ)+1) by unfold u; ring,
    show 1-u = -(2*(r:ℤ)) by unfold u; ring, he.neg_pow, mul_pow, mul_pow] at hlead
  have ht := dvd_sub (dvd_mul_of_dvd_right h (8^l)) (dvd_mul_of_dvd_right hlead (4^l))
  convert! dvd_sub ht htail using 1
  simp only [show (8:ℤ)^l = 4^l * 2^l by rw [← mul_pow]; rfl]
  unfold u
  ring


theorem two_columns {p l r : ℕ} (hr : 2 ≤ r) :
    let F (z : ℕ) := z^l + p^l * (∑ j ∈ range r, (p^j * z.choose (j+2))^l)
    F (r+1) ≡ F r [MOD p^(l*r)] →
      (r+1)^l ≡ r^l [MOD p^l] ∧
      ((p:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l + (p:ℤ)^l*((r+1).choose 2:ℤ)^l -
        ((r:ℤ)^l + (p:ℤ)^l*(r.choose 2:ℤ)^l) := by
  intro F h
  let B (x : ℕ) := x^l + p^l * (x.choose 2)^l
  have hB (x : ℕ) : F x ≡ B x [MOD p^(l*2)] := by
    apply (crop_row (p:=p) (l:=l) hr x).trans
    dsimp only [B]
    rw [sum_range_succ (n:=1), sum_range_one, pow_zero, one_mul, pow_one,
      mul_add, ← add_assoc]
    apply Nat.add_modEq_left_iff.mpr
    rw [mul_pow, ← mul_assoc, pow_mul, sq]
    exact dvd_mul_right _ _
  have ht := ((hB (r+1)).symm.trans
    (h.of_dvd (pow_dvd_pow p (Nat.mul_le_mul_left _ hr)))).trans (hB r)
  have hf (x : ℕ) : B x ≡ x^l [MOD p^l] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  refine ⟨((hf (r+1)).symm.trans (ht.of_dvd
    (pow_dvd_pow p (by omega : l ≤ l*2)))).trans (hf r), ?_⟩
  have hd := ht.symm.dvd
  unfold B at hd
  rw [pow_mul] at hd
  push_cast at hd
  exact hd

theorem center_height {p l r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hr : 2 ≤ r) (he : Even l) (hcen : p ∣ 2*r+1) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * p^i)^l
    (p : ℤ)^(l*(r+1)) ∣ (D (r+1) : ℤ) - (D r : ℤ) →
      8*p^(2*l) + p^l*(3^l-1) ≤ 2*4^l*l*(2*r+1) ∧
      2*4^l*l*(2*r+1) ≡ p^l*(3^l-1) [MOD p^(2*l)] := by
  intro D hd
  obtain ⟨hf, hh⟩ := two_columns hr ((row_normalize hp.pos hl).mp hd)
  obtain ⟨h1, h2, h3⟩ := center_valuation hp ho hl hcen hf
  rw [mul_comm 2 l, pow_mul] at h3
  have hc := center_expansion (by omega : 1 ≤ r) he
    (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) hh
  have hbig : (p:ℤ)^l * (3^l-1) < 2 * 4^l * l * (2*(r:ℤ)+1) := by
    calc
      _ < (p:ℤ)^l * (2 * 4^l) := by
        apply mul_lt_mul_of_pos_left _ (pow_pos (by exact_mod_cast hp.pos) _)
        have := pow_lt_pow_left₀ (by decide : (3:ℤ) < 4) (by decide) hl.ne'
        have h4 : (0:ℤ) < 4^l := by positivity
        omega
      _ ≤ _ := by
        rw [mul_comm ((p:ℤ)^l), mul_assoc (2*4^l)]
        have hle := Nat.le_of_dvd (Nat.mul_pos hl (Nat.succ_pos _)) h1
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  let A := 2*4^l*l*(2*r+1)
  let B := p^l*(3^l-1)
  have h3l : 1 ≤ (3:ℕ)^l := Nat.one_le_pow _ _ (by decide)
  have heq : (B:ℤ) = (p:ℤ)^l*(3^l-1) := by
    unfold B
    push_cast [Nat.cast_sub h3l]
    rfl
  have hlt : B < A := by
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [heq]
    unfold A
    push_cast
    exact hbig
  have hmod : B ≡ A [MOD p^(2*l)] := by
    rw [Nat.modEq_iff_dvd, heq, mul_comm 2 l, pow_mul]
    unfold A
    push_cast
    exact hc
  refine ⟨?_, hmod.symm⟩
  have h8 : 8 ∣ A := by
    have ha : 8 ∣ 2 * 4^l := Nat.mul_dvd_mul_left 2 (dvd_pow dvd_rfl hl.ne')
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _
  have hb8 : 8 ∣ B := by
    apply dvd_mul_of_dvd_right
    have ht : 3^l ≡ 1 [MOD 8] := by
      obtain ⟨w, hw⟩ := he
      rw [hw, ← two_mul, pow_mul]
      simpa only [one_pow] using (show 3^2 ≡ 1 [MOD 8] by decide).pow w
    exact ht.symm.dvd'
  have hcop : Nat.Coprime 8 (p^(2*l)) := (Nat.coprime_two_left.mpr ho).pow 3 _
  have hrng := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub h8 hb8) hmod.dvd')
  exact Nat.add_le_of_le_sub hlt.le hrng

/-- At the central digit the exact valuation is forced for every odd
    prime, including primes dividing the exponent. -/
theorem center_exact {p l r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hr : 2 ≤ r) (he : Even l) (hcen : p ∣ 2*r+1) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * p^i)^l
    (p : ℤ)^(l*(r+1)) ∣ (D (r+1) : ℤ) - (D r : ℤ) →
      padicValNat p l + padicValNat p (2*r+1) = l + padicValNat p (3^l-1) := by
  intro D hd
  let : Fact p.Prime := ⟨hp⟩
  have hc := (center_height hp ho hl hr he hcen hd).2
  let A := 2*4^l*l*(2*r+1)
  let B := p^l*(3^l-1)
  have hz : 0 < 3^l-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ) < 3) hl.ne')
  have hlt : 3^l-1 < p^l := by
    have h3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨t, ht⟩ := ho
      omega
    have := Nat.pow_le_pow_left h3 l
    omega
  have hna : A ≠ 0 := by unfold A; positivity
  have hnb : B ≠ 0 := (Nat.mul_pos (pow_pos hp.pos _) hz).ne'
  have hsmall : padicValNat p B < 2*l := by
    by_contra! hn
    have hd' := (padicValNat_dvd_iff_le hnb).mpr hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnb) hd'
    rw [two_mul, pow_add] at hle
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos l))) hle
  have hv : padicValNat p A = padicValNat p B := by
    have hlow := (hc.dvd_iff (pow_dvd_pow p hsmall.le)).mpr pow_padicValNat_dvd
    have hmin := (padicValNat_dvd_iff_le hna).mp hlow
    have hmax : padicValNat p A < padicValNat p B + 1 := by
      by_contra! hn
      have ht := (hc.dvd_iff (pow_dvd_pow p hsmall)).mp ((padicValNat_dvd_iff_le hna).mpr hn)
      exact Nat.not_succ_le_self _ ((padicValNat_dvd_iff_le hnb).mp ht)
    omega
  have htwo : ¬ p ∣ 2 := fun h => ho.not_two_dvd_nat (by
    have ht := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    rw [ht])
  have hfour : ¬ p ∣ 4 := hp.not_dvd_mul htwo htwo
  unfold A B at hv
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) hl.ne',
    padicValNat.mul (by decide : 2 ≠ 0) (by positivity), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd htwo, padicValNat.eq_zero_of_not_dvd hfour,
    padicValNat.mul (pow_pos hp.pos l).ne' hz.ne', padicValNat.pow, padicValNat.self hp.one_lt] at hv
  simpa using hv

/-- The residue halfway between zero and minus one. -/
def H1 : Prop :=
  ∀ p l c : ℕ, 3 ≤ p → p.Prime → Odd p → 0 < l →
    c < p → (c+1)^l ≡ c^l [MOD p] → 2*c+1 = p →
    let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    ∀ f : ℕ → ℕ, f 0 = c →
      (∀ k, 0 < k → f k < p^(l*k-padicValNat p l) ∧ f k ≡ c [MOD p] ∧
        F k (f k+1) ≡ F k (f k) [MOD p^(l*k)]) →
      (∀ k t, 0 < k → k ≤ t → f t % p^(l*k-padicValNat p l) = f k) →
      ∀ k, 0 < k → f (k-1) < f k → p ≤ f k → k ≤ f k →
        (Even l → 8*p^(2*l) + p^l*(3^l-1) ≤ 2*4^l*l*(2*f k+1) ∧
          2*4^l*l*(2*f k+1) ≡ p^l*(3^l-1) [MOD p^(2*l)] ∧
          padicValNat p l + padicValNat p (2*f k+1) = l + padicValNat p (3^l-1)) →
        ∃ t, k < t ∧ t ≤ f k ∧ f k < f t

/-- All other first-digit roots. -/
def H2 : Prop :=
  ∀ p l c : ℕ, 3 ≤ p → p.Prime → Odd p → 0 < l →
    c < p → (c+1)^l ≡ c^l [MOD p] → 2*c+1 ≠ p →
    let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    ∀ f : ℕ → ℕ, f 0 = c →
      (∀ k, 0 < k → f k < p^(l*k-padicValNat p l) ∧ f k ≡ c [MOD p] ∧
        F k (f k+1) ≡ F k (f k) [MOD p^(l*k)]) →
      (∀ k t, 0 < k → k ≤ t → f t % p^(l*k-padicValNat p l) = f k) →
      ∀ k, 0 < k → f (k-1) < f k → p ≤ f k → k ≤ f k →
        ∃ t, k < t ∧ t ≤ f k ∧ f k < f t

/-- The growth test for one first digit is equivalent to excluding the
    full divisibility obstruction on that residue class for all r ≥ p. -/
theorem block_gap_iff {p l c : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (hc : c < p) (hr : (c+1)^l ≡ c^l [MOD p]) :
    let D (z : ℕ) := ∑ i ∈ range (z+1), (z.choose i * p^i)^l
    let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
    ∀ f : ℕ → ℕ, f 0 = c →
      (∀ k, 0 < k → f k < p^(l*k-padicValNat p l) ∧ f k ≡ c [MOD p] ∧
        F k (f k+1) ≡ F k (f k) [MOD p^(l*k)]) →
      (∀ k t, 0 < k → k ≤ t → f t % p^(l*k-padicValNat p l) = f k) →
      ((∀ k, 0 < k → f (k-1) < f k → p ≤ f k → k ≤ f k →
        ∃ t, k < t ∧ t ≤ f k ∧ f k < f t) ↔
      ∀ r, p ≤ r → r ≡ c [MOD p] →
        ¬ (p : ℤ)^(l*(r+1)) ∣ (D (r+1) : ℤ) - (D r : ℤ)) := by
  intro D F f h0 hf hcompat
  have hmono (i j : ℕ) (hij : i ≤ j) : f i ≤ f j := by
    by_cases hi : 0 < i
    · exact (hcompat i j hi hij) ▸ Nat.mod_le (f j) _
    have hi0 : i = 0 := by omega
    rw [hi0]
    by_cases hj : 0 < j
    · have hh : f j % p = c := Eq.trans (hf j hj).2.1 (Nat.mod_eq_of_lt hc)
      rw [h0, ← hh]
      exact Nat.mod_le _ _
    · rw [show j = 0 by omega]
  rw [gap_iff_no_fixed (h0.symm ▸ hc : f 0 < p) hmono]
  constructor
  · intro hn r hpr hrc hd
    have hpos := hp.pos.trans_le hpr
    have ht : r < p^(l*r-padicValNat p l) := by
      have hv := val_lt_exp hp hl
      have he := Nat.mul_le_mul_right r (show padicValNat p l + 1 ≤ l from hv)
      have hw := Nat.le_mul_of_pos_right (padicValNat p l) hpos
      rw [add_mul, one_mul] at he
      exact lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.pow_le_pow_right hp.pos (by omega))
    apply hn r hpr
    exact (unique_row_lift hp ho hl hc hr hpos).unique (hf r hpos)
      ⟨ht, hrc, (row_normalize hp.pos hl).mp hd⟩
  · intro hn r hpr hfix
    have hh := hf r (hp.pos.trans_le hpr)
    rw [hfix] at hh
    exact hn r hpr hh.2.1 ((row_normalize hp.pos hl).mpr hh.2.2)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2.H1 := by
  intro h1 h2 p l r hp3 hp ho hl hr hb hd
  have hpr : p ≤ r := hb.1
  let F (k z : ℕ) := z^l + p^l * (∑ j ∈ range k, (p^j * z.choose (j+2))^l)
  have htest : F r (r+1) ≡ F r r [MOD p^(l*r)] := (row_normalize hp.pos hl).mp hd
  have ht (x : ℕ) : F r x ≡ x^l [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow dvd_rfl hl.ne') _)
  have hroot := ((ht (r+1)).symm.trans (htest.of_dvd
    (dvd_pow dvd_rfl (Nat.mul_pos hl hr).ne'))).trans (ht r)
  let c := r % p
  have hc : c < p := Nat.mod_lt _ hp.pos
  have hcr : c ≡ r [MOD p] := Nat.mod_modEq _ _
  have hcroot := digit_root hcr hroot
  obtain ⟨f, h0, hf, hcompat⟩ := compatible_lifts hp ho hl hc hcroot
  apply (block_gap_iff hp ho hl hc hcroot f h0 hf hcompat).mp _ r hpr hcr.symm hd
  by_cases h : 2*c+1 = p
  · intro k hk hj hpk hkf
    by_cases hfix : f (f k) = f k
    · apply h1 p l c hp3 hp ho hl hc hcroot h f h0 hf hcompat k hk hj hpk hkf
      intro he
      have ht' := hf (f k) (hp.pos.trans_le hpk)
      rw [hfix] at ht'
      have hcen : p ∣ 2*f k+1 := by
        have hm := (ht'.2.1.mul_left 2).add_right 1
        exact (hm.dvd_iff dvd_rfl).mpr (by rw [h])
      have htest' := (row_normalize hp.pos hl).mpr ht'.2.2
      have hc' := center_height hp ho hl (hp.two_le.trans hpk) he hcen htest'
      exact ⟨hc'.1, hc'.2, center_exact hp ho hl (hp.two_le.trans hpk) he hcen htest'⟩
    · have hm : f k ≤ f (f k) :=
        Eq.mp (congrArg (fun a => a ≤ f (f k)) (hcompat k (f k) hk hkf))
          (Nat.mod_le _ _)
      have hne : k ≠ f k := fun hh => hfix (congrArg f hh.symm)
      exact ⟨f k, by omega, le_rfl, by omega⟩
  · exact h2 p l c hp3 hp ho hl hc hcroot h f h0 hf hcompat

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R2_H1_R1
