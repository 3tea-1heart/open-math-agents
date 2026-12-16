import OMAStatements.S_oeis_a400983
import Mathlib.NumberTheory.Padics.PadicVal.Basic

open Function Finset Filter
namespace Gao
section
variable {S : Type} (L R : S → S) (o : S)

inductive Good {S : Type} (L R : S → S) (o : S) : S → Prop where
  | done : Good L R o o
  | left {s} : Good L R o (L s) → Good L R o s
  | right {s} : Good L R o (R s) → Good L R o s

theorem Good.transfer {P : S → Prop} (h0 : P o) (hL : ∀ s, P (L s) → P s) (hR : ∀ s, P (R s) → P s)
    {s : S} (hs : Good L R o s) : P s := by
  induction hs with
  | done => exact h0
  | left _ ih => exact hL _ ih
  | right _ ih => exact hR _ ih

theorem harmonic_zero (reach : ∀ s, Good L R o s) (W h : S → ℝ) (E : Set S)
    (hE : E.Finite) (ho : o ∈ E) (wp : ∀ s, 0 ≤ W s)
    (wf : ∀ b : ℝ, {s | W s ≤ b}.Finite)
    (wd : ∀ s ∉ E, W (L s)+W (R s) ≤ 2*W s)
    (hp : ∀ s, 0 ≤ h s) (hb : ∀ s, h s ≤ 1) (hz : h o = 0)
    (hh : ∀ s, h (L s)+h (R s) = 2*h s) : ∀ s, h s = 0 := by
  obtain ⟨e,he,hemax⟩ := Set.exists_max_image E h hE ⟨o,ho⟩
  have maxE : ∀ ε : ℝ, 0 < ε → ∃ x ∈ E, ∀ s, h s - ε*W s ≤ h x - ε*W x := by
    intro ε hε
    let F : S → ℝ := fun s => h s - ε*W s
    let b := W o + 1/ε
    have hbo : W o ≤ b := by dsimp [b]; linarith [one_div_pos.mpr hε]
    obtain ⟨x,hx,hm⟩ := Set.exists_max_image {s | W s ≤ b} F (wf b) ⟨o,hbo⟩
    have hmax : ∀ y, F y ≤ F x := by
      intro y
      by_cases hy : W y ≤ b
      · exact hm y hy
      · have ho' := hm o hbo
        have hy' := mul_lt_mul_of_pos_left (lt_of_not_ge hy) hε
        have hid : ε*b = ε*W o+1 := by dsimp [b]; field_simp
        rw [hid] at hy'
        dsimp [F] at *
        linarith [hb y]
    let P : S → Prop := fun x => (∀ y, F y ≤ F x) → ∃ z ∈ E, ∀ y, F y ≤ F z
    have hd : ∀ x ∉ E, 2*F x ≤ F (L x)+F (R x) := by
      intro x hx
      have hd := mul_le_mul_of_nonneg_left (wd x hx) hε.le
      dsimp [F]
      linarith [hh x]
    have fL (s : S) (hs : P (L s)) : P s := by
      intro hm
      by_cases he : s ∈ E
      · exact ⟨s,he,hm⟩
      · have hEq : F s ≤ F (L s) := by linarith [hd s he, hm (R s)]
        exact hs (fun y => (hm y).trans hEq)
    have fR (s : S) (hs : P (R s)) : P s := by
      intro hm
      by_cases he : s ∈ E
      · exact ⟨s,he,hm⟩
      · have hEq : F s ≤ F (R s) := by linarith [hd s he, hm (L s)]
        exact hs (fun y => (hm y).trans hEq)
    exact (Good.transfer L R o (P := P) (fun hm => ⟨o,ho,hm⟩) fL fR (reach x)) hmax
  have hmax : ∀ s, h s ≤ h e := by
    intro s
    by_contra! hs
    let δ := (h s - h e)/(W s+1)
    have hd : 0 < δ := div_pos (by linarith) (by linarith [wp s])
    obtain ⟨x,hx,hm⟩ := maxE δ hd
    have hid : δ*(W s+1) = h s-h e := div_mul_cancel₀ _ (by linarith [wp s])
    nlinarith [hm s, hemax x hx, mul_nonneg hd.le (wp x)]
  let P : S → Prop := fun s => h s = h e → h e = 0
  have pL (s : S) (hs : P (L s)) : P s := by
    intro hEq
    apply hs
    linarith [hh s, hmax (L s), hmax (R s)]
  have pR (s : S) (hs : P (R s)) : P s := by
    intro hEq
    apply hs
    linarith [hh s, hmax (L s), hmax (R s)]
  have h0 : h e = 0 := (Good.transfer L R o (P := P) (fun h => h.symm.trans hz) pL pR (reach e)) rfl
  intro s
  linarith [hp s, hmax s]

noncomputable def p [DecidableEq S] : ℕ → S → ℝ
  | 0,s => if s = o then 0 else 1
  | n+1,s => (p n (L s)+p n (R s))/2

theorem p_bounds [DecidableEq S] (n : ℕ) (s : S) : 0 ≤ p L R o n s ∧ p L R o n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [p]; split <;> norm_num
  | succ n ih =>
    have hl := ih (L s)
    have hr := ih (R s)
    simp only [p]
    constructor <;> linarith [hl.1,hl.2,hr.1,hr.2]

theorem p_origin [DecidableEq S] (hL : L o = o) (hR : R o = o) (n : ℕ) : p L R o n o = 0 := by
  induction n with
  | zero => simp [p]
  | succ n ih => simp [p,hL,hR,ih]

theorem p_antitone [DecidableEq S] (hL : L o = o) (hR : R o = o) (s : S) : Antitone (fun n => p L R o n s) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero =>
    by_cases hs : s = o
    · simp [hs,p_origin L R o hL hR]
    · simpa [p,hs] using (p_bounds L R o 1 s).2
  | succ n ih =>
    change (p L R o (n+1) (L s)+p L R o (n+1) (R s))/2 ≤ (p L R o n (L s)+p L R o n (R s))/2
    linarith [ih (L s),ih (R s)]

theorem p_lim [DecidableEq S] (hL : L o = o) (hR : R o = o)
    (reach : ∀ s, Good L R o s) (W : S → ℝ) (E : Set S)
    (hE : E.Finite) (ho : o ∈ E) (wp : ∀ s, 0 ≤ W s)
    (wf : ∀ b : ℝ, {s | W s ≤ b}.Finite)
    (wd : ∀ s ∉ E, W (L s)+W (R s) ≤ 2*W s) (s : S) : Tendsto (fun n => p L R o n s) atTop (nhds 0) := by
  let h : S → ℝ := fun s => ⨅ n, p L R o n s
  have bdd (s : S) : BddBelow (Set.range fun n => p L R o n s) := ⟨0, by rintro _ ⟨n,rfl⟩; exact (p_bounds L R o n s).1⟩
  have lim (s : S) : Tendsto (fun n => p L R o n s) atTop (nhds (h s)) := tendsto_atTop_ciInf (p_antitone L R o hL hR s) (bdd s)
  have hz : h o = 0 := by simp [h,p_origin L R o hL hR]
  have hnon (s : S) : 0 ≤ h s := le_ciInf (fun n => (p_bounds L R o n s).1)
  have hle (s : S) : h s ≤ 1 := (ciInf_le (bdd s) 0).trans (p_bounds L R o 0 s).2
  have hh (s : S) : h (L s)+h (R s) = 2*h s := by
    have h₁ := (lim (L s)).add (lim (R s))
    have h₂ := tendsto_const_nhds (x := (2:ℝ)) |>.mul ((lim s).comp (tendsto_add_atTop_nat 1))
    have he : (fun n => p L R o n (L s)+p L R o n (R s)) = (fun n => 2*p L R o (n+1) s) := by
      funext n
      simp only [p]
      ring
    rw [he] at h₁
    exact tendsto_nhds_unique h₁ h₂
  have H := lim s
  rwa [harmonic_zero L R o reach W h E hE ho wp wf wd hnon hle hz hh s] at H
end

abbrev S := ℕ × ℤ

def a (k : ℕ) : ℤ := 3^k

theorem aodd (k : ℕ) : a k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => simpa [a, pow_succ, Int.mul_emod] using congrArg (fun z : ℤ => z * 3 % 2) ih

def L (s : S) : S := if s.2 % 2 = 0 then (s.1, s.2 / 2) else (s.1+1, (3*s.2+1)/2)
def R (s : S) : S := if s.2 % 2 = 0 then (s.1, (3*s.2+1-a s.1)/2)
  else if s.1 = 0 then (1, (1-3*s.2)/2) else (s.1-1, (s.2-a (s.1-1))/2)

abbrev G := Good L R (0,0)
noncomputable abbrev Pbad := p L R (0,0)

theorem strip (k : ℕ) (c : ℤ) (hn : c ≠ 0)
    (h : ∀ d : ℤ, d % 2 = 1 → d.natAbs ≤ c.natAbs → (0 < c → 0 < d) → G (k,d)) : G (k,c) := by
  induction hm : c.natAbs using Nat.strong_induction_on generalizing c with
  | h m ih =>
    by_cases hc : c % 2 = 0
    · apply Good.left
      change G (L (k,c))
      simp only [L,if_pos hc]
      have hlt : (c/2).natAbs < c.natAbs := by omega
      exact ih _ (by omega) _ (by omega) (fun z hz hz' hp => h z hz (hz'.trans hlt.le) (by intro hpc; exact hp (by omega))) rfl
    · exact h c (by omega) le_rfl id

theorem reach0 (c : ℤ) : G (0,c) := by
  induction hm : c.natAbs using Nat.strong_induction_on generalizing c with
  | h m ih =>
    by_cases h0 : c = 0
    · subst c; exact Good.done
    by_cases hc : c % 2 = 0
    · apply Good.left
      change G (L (0,c))
      simp only [L,if_pos hc]
      exact ih _ (by omega) _ rfl
    by_cases hp : c = 1
    · subst c
      exact Good.left (Good.left (Good.right Good.done))
    by_cases hn : c = -1
    · subst c
      exact Good.right (Good.left (Good.right Good.done))
    apply Good.left
    change G (L (0,c))
    simp only [L,if_neg hc]
    apply strip _ _ (by omega)
    intro d hd hb hp'
    apply Good.right
    change G (R (1,d))
    have hd' : d % 2 ≠ 0 := by omega
    simp only [R, if_neg hd']
    change G (0,(d-1)/2)
    have hdpos : 0 < c → 0 < d := by intro hc; exact hp' (by omega)
    exact ih _ (by omega) _ rfl

theorem reach (s : S) : G s := by
  obtain ⟨k,c⟩ := s
  induction k generalizing c with
  | zero => exact reach0 c
  | succ k ih =>
    have ho (d : ℤ) (hd : d % 2 = 1) : G (k+1,d) := by
      apply Good.right
      change G (R (k+1,d))
      have hd' : d % 2 ≠ 0 := by omega
      simpa only [R, if_neg hd', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using ih ((d-a k)/2)
    by_cases hn : c = 0
    · subst c
      apply Good.right
      change G (k+1,(1-a (k+1))/2)
      have h : (1:ℤ) < a (k+1) := by unfold a; exact one_lt_pow₀ (by decide) (by omega)
      exact strip _ _ (by omega) (fun d hd _ _ => ho d hd)
    · exact strip _ _ hn (fun d hd _ _ => ho d hd)

noncomputable def V (s : S) : ℝ := Real.sqrt (|(s.2 : ℝ)| / (3:ℝ)^s.1)

theorem Vnonneg (s : S) : 0 ≤ V s := Real.sqrt_nonneg _

theorem Vbound {j k : ℕ} {c d : ℤ} {b : ℝ} (hb : 0 ≤ b)
    (h : |(d:ℝ)| / 3^j ≤ b^2 * (|(c:ℝ)| / 3^k) + 1) :
    V (j,d) ≤ b * V (k,c) + 1 := by
  have h1 := Real.sq_sqrt (show 0 ≤ |(d:ℝ)| / 3^j by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ |(c:ℝ)| / 3^k by positivity)
  unfold V
  dsimp only [Prod.fst, Prod.snd]
  have h3 : 0 ≤ b * Real.sqrt (|(c:ℝ)| / 3^k) := by positivity
  by_contra! ht
  have h5 : (b * Real.sqrt (|(c:ℝ)| / 3^k) + 1)^2 < (Real.sqrt (|(d:ℝ)| / 3^j))^2 :=
    pow_lt_pow_left₀ ht (by linarith) (by decide)
  rw [h1, add_sq, mul_pow, h2] at h5
  linarith

theorem abs_half (c : ℤ) (h : c % 2 = 0) : |((c/2 : ℤ):ℝ)| = |(c:ℝ)|/2 := by
  have he : 2*(c/2) = c := by omega
  have hr : (2:ℝ) * ((c/2:ℤ):ℝ) = (c:ℝ) := by exact_mod_cast he
  rw [← hr, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem vL (s : S) : V (L s) ≤ (71/100:ℝ) * V s + 1 := by
  obtain ⟨k,c⟩ := s
  unfold L
  dsimp only [Prod.fst, Prod.snd]
  split_ifs with hc
  · apply Vbound (by norm_num)
    rw [abs_half c hc]
    have h0 : 0 ≤ |(c:ℝ)| / 3^k := by positivity
    linarith [show |(c:ℝ)| / 2 / 3^k = (|(c:ℝ)| / 3^k) / 2 by ring]
  · apply Vbound (by norm_num)
    rw [abs_half _ (by omega)]
    push_cast
    have h0 : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
    have he := abs_add_le ((3:ℝ)*(c:ℝ)) 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_one] at he
    rw [pow_succ]
    apply (div_le_iff₀ (show 0 < (3:ℝ)^k * 3 by positivity)).2
    have hf : ((71/100:ℝ)^2*(|(c:ℝ)|/3^k)+1)*(3^k*3) = (71/100:ℝ)^2 * |(c:ℝ)| * 3+3^k*3 := by field_simp <;> ring
    rw [hf]
    linarith [abs_nonneg (c:ℝ)]

theorem vR (s : S) : V (R s) ≤ (49/40:ℝ) * V s + 1 := by
  obtain ⟨k,c⟩ := s
  have h0 : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
  have hodd := aodd k
  unfold R
  dsimp only [Prod.fst, Prod.snd]
  split_ifs with hc hk
  · apply Vbound (by norm_num)
    rw [abs_half _ (by omega)]
    have hcst : ((a k:ℤ):ℝ) = (3:ℝ)^k := by simp [a]
    push_cast
    rw [hcst, show 3*(c:ℝ)+1-3^k = 3*(c:ℝ)+(1-3^k) by ring]
    have he := abs_add_le ((3:ℝ)*(c:ℝ)) (1-3^k)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_of_nonpos (by linarith : 1-(3:ℝ)^k ≤ 0)] at he
    apply (div_le_iff₀ (show (0:ℝ) < 3^k by positivity)).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity : (3:ℝ)^k ≠ 0)]
    linarith [abs_nonneg (c:ℝ)]
  · subst k
    apply Vbound (by norm_num)
    rw [abs_half _ (by omega)]
    push_cast
    rw [sub_eq_add_neg, add_comm]
    have he := abs_add_le (-(3*(c:ℝ))) 1
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_one] at he
    norm_num at *
    linarith [abs_nonneg (c:ℝ)]
  · have hodd' := aodd (k-1)
    apply Vbound (by norm_num)
    rw [abs_half _ (by omega)]
    have hcst : ((a (k-1):ℤ):ℝ) = (3:ℝ)^(k-1) := by simp [a]
    have hpow : (3:ℝ)^k = (3:ℝ)^(k-1)*3 := by conv_lhs => rw [show k = k-1+1 by omega, pow_succ]
    push_cast
    rw [hcst, hpow]
    have he := abs_sub (c:ℝ) ((3:ℝ)^(k-1))
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^(k-1))] at he
    apply (div_le_iff₀ (show (0:ℝ) < 3^(k-1) by positivity)).2
    have hcancel : (|(c:ℝ)| / ((3:ℝ)^(k-1)*3)) * (3:ℝ)^(k-1) = |(c:ℝ)|/3 := by field_simp
    rw [add_mul, mul_assoc, hcancel]
    linarith [abs_nonneg (c:ℝ), show 0 ≤ (3:ℝ)^(k-1) by positivity]

def t (k : ℕ) : ℕ := padicValNat 2 (a k-1).natAbs

def gap (s : S) : ℕ := if s.2 = 0 then t s.1 else min (t s.1) (padicValNat 2 s.2.natAbs)

theorem dv (c : ℤ) (m : ℕ) : (2:ℤ)^m ∣ c ↔ (2:ℕ)^m ∣ c.natAbs := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z.natAbs, by simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs hz⟩
  · rintro ⟨z,hz⟩
    have hZ : (c.natAbs:ℤ) = (2:ℤ)^m * (z:ℤ) := by exact_mod_cast hz
    by_cases hc : 0 ≤ c
    · exact ⟨z, by simpa [Int.natAbs_of_nonneg hc] using hZ⟩
    · refine ⟨-(z:ℤ),?_⟩
      have hca : (c.natAbs:ℤ) = -c := by omega
      rw [hca] at hZ
      rw [mul_neg, ← hZ,neg_neg]

theorem vdvd (c : ℤ) (m : ℕ) : (2:ℤ)^m ∣ c ↔ c = 0 ∨ m ≤ padicValNat 2 c.natAbs := by
  rw [dv,padicValNat_dvd_iff_of_ne_one (by decide : (2:ℕ) ≠ 1),Int.natAbs_eq_zero]

theorem gapdvd (s : S) (m : ℕ) : m ≤ gap s ↔ m ≤ t s.1 ∧ (2:ℤ)^m ∣ s.2 := by
  by_cases h : s.2 = 0 <;> simp [gap, h, vdvd]

theorem tzero : t 0 = 0 := by decide

theorem gap_zero (c : ℤ) : gap (0,c) = 0 := by simp [gap,tzero]

theorem tne (k : ℕ) (hk : k ≠ 0) : a k - 1 ≠ 0 := by
  unfold a
  have : (1:ℤ) < 3^k := one_lt_pow₀ (by decide) hk
  omega

theorem tdvd (k : ℕ) (hk : k ≠ 0) (m : ℕ) : (2:ℤ)^m ∣ a k-1 ↔ m ≤ t k := by simp [vdvd, t, tne k hk]

theorem gap_le (s : S) : gap s ≤ 2*s.1 := by
  have hg : gap s ≤ t s.1 := ((gapdvd s _).1 le_rfl).1
  by_cases hk : s.1 = 0
  · simpa [hk,tzero] using hg
  have hp : (2:ℕ)^t s.1 ∣ (a s.1-1).natAbs := (dv _ _).1 ((tdvd s.1 hk _).2 le_rfl)
  have ht : (2:ℕ)^t s.1 ≤ (a s.1-1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (tne s.1 hk)) hp
  have hz : 0 ≤ a s.1-1 := sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℤ) ≤ 3))
  have hle : (a s.1-1).natAbs ≤ 4^s.1 := by
    have h' : a s.1-1 ≤ (4:ℤ)^s.1 := by
      have hd : (3:ℤ)^s.1 ≤ (4:ℤ)^s.1 := pow_le_pow_left₀ (by decide) (by decide) _
      unfold a
      omega
    exact_mod_cast (show ((a s.1-1).natAbs:ℤ) ≤ (4:ℤ)^s.1 by rwa [Int.natAbs_of_nonneg hz])
  have h := ht.trans hle
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul] at h
  apply hg.trans
  by_contra! hh
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) hh)

theorem dvd_three (m : ℕ) (c : ℤ) (h : (2:ℤ)^m ∣ 3*c) : (2:ℤ)^m ∣ c := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨z,hz⟩ := h
    have he : c % 2 = 0 := by rw [mul_assoc] at hz; omega
    let d := c/2
    have hd : c = 2*d := by dsimp [d]; omega
    rw [hd]
    apply mul_dvd_mul_left
    apply ih
    use z
    rw [hd, mul_left_comm, mul_assoc] at hz
    omega

theorem gap_even (k : ℕ) (c : ℤ) (hk : k ≠ 0) (hc : c % 2 = 0) :
    gap (L (k,c)) + gap (R (k,c)) + 1 ≤ 2 * gap (k,c) := by
  let m := gap (k,c)
  have hmt : m ≤ t k := ((gapdvd (k,c) m).1 le_rfl).1
  have ho := aodd k
  have hd : 2*(c/2) = c := by omega
  have he : 2*((3*c+1-a k)/2) = 3*c+1-a k := by omega
  simp only [L,R,if_pos hc]
  by_cases h : m < t k
  · have ha := (tdvd k hk (m+1)).2 (by omega)
    have hn : ¬ (2:ℤ)^(m+1) ∣ c := by
      intro hh
      have h' : m+1 ≤ t k := by omega
      have hh' := (gapdvd (k,c) (m+1)).2 ⟨h',hh⟩
      change m+1 ≤ m at hh'
      omega
    have hl : ¬ m ≤ gap (k,c/2) := by
      intro hh
      obtain ⟨z,hz⟩ := ((gapdvd (k,c/2) m).1 hh).2
      apply hn
      use z
      rw [pow_succ',mul_assoc,←hz,hd]
    have hr : ¬ m ≤ gap (k,(3*c+1-a k)/2) := by
      intro hh
      obtain ⟨z,hz⟩ := ((gapdvd (k,(3*c+1-a k)/2) m).1 hh).2
      have hd' : (2:ℤ)^(m+1) ∣ 3*c+1-a k := by
        use z
        rw [pow_succ',mul_assoc,←hz,he]
      apply hn (dvd_three _ _ ?_)
      have hf := dvd_add hd' ha
      rwa [show 3*c+1-a k+(a k-1) = 3*c by ring] at hf
    change _ ≤ 2*m
    omega
  · have hl : gap (k,c/2) ≤ t k := ((gapdvd (k,c/2) _).1 le_rfl).1
    have hr : gap (k,(3*c+1-a k)/2) ≤ t k := ((gapdvd (k,(3*c+1-a k)/2) _).1 le_rfl).1
    change _ ≤ 2*m
    by_contra! hh
    have hl' := ((gapdvd (k,c/2) m).1 (by omega)).2
    have hr' := ((gapdvd (k,(3*c+1-a k)/2) m).1 (by omega)).2
    have hc' : (2:ℤ)^(m+1) ∣ c := by rw [pow_succ', ← hd]; exact mul_dvd_mul_left _ hl'
    have hd' : (2:ℤ)^(m+1) ∣ 3*c+1-a k := by rw [pow_succ', ← he]; exact mul_dvd_mul_left _ hr'
    have h3 : (2:ℤ)^(m+1) ∣ 3*c := dvd_mul_of_dvd_right hc' _
    have hf := dvd_sub h3 hd'
    rw [show 3*c-(3*c+1-a k) = a k-1 by ring] at hf
    have := (tdvd k hk _).1 hf
    omega

noncomputable def r : ℝ := 24/25
noncomputable def q : ℝ := 49/50
noncomputable def W (s : S) : ℝ := s.1 + 10000000*(1-q^s.1) + r^s.1*(V s+4*gap s)

theorem rpos : 0 < r := by norm_num [r]
theorem qpos : 0 < q := by norm_num [q]
theorem rle : r ≤ 1 := by norm_num [r]
theorem qle : q ≤ 1 := by norm_num [q]

theorem Wlow (s : S) : (s.1:ℝ)+r^s.1*V s ≤ W s := by
  unfold W
  have hp := pow_le_one₀ qpos.le qle (n := s.1)
  have hr := mul_nonneg (pow_nonneg rpos.le s.1) (show 0 ≤ (4:ℝ)*gap s by positivity)
  linarith [mul_add (r^s.1) (V s) (4*(gap s:ℝ))]

theorem Wproper (b : ℝ) : {s | W s ≤ b}.Finite := by
  obtain ⟨K,hK⟩ := exists_nat_gt b
  obtain ⟨C,hC⟩ := exists_nat_gt (((K:ℝ)/r^K)^2 * 3^K)
  refine ((Set.finite_Iic K).prod (Set.finite_Icc (-(C:ℤ)) (C:ℤ))).subset ?_
  rintro ⟨k,c⟩ (hc : W (k,c) ≤ b)
  have hv : 0 ≤ V (k,c) := Real.sqrt_nonneg _
  have hkr : 0 ≤ r^k*V (k,c) := mul_nonneg (pow_nonneg rpos.le _) hv
  have h1 := Wlow (k,c)
  change (k:ℝ) + r^k*V (k,c) ≤ _ at h1
  have hk : k ≤ K := by exact_mod_cast (show (k:ℝ) ≤ K by linarith)
  have hrr : r^K ≤ r^k := pow_le_pow_of_le_one rpos.le rle hk
  have hKv : V (k,c) ≤ (K:ℝ)/r^K := (le_div_iff₀ (pow_pos rpos _)).2 (by linarith [mul_le_mul_of_nonneg_right hrr hv])
  have hsq : V (k,c)^2 ≤ ((K:ℝ)/r^K)^2 := pow_le_pow_left₀ hv hKv _
  have hv2 : V (k,c)^2 = |(c:ℝ)| / (3:ℝ)^k := Real.sq_sqrt (by positivity)
  rw [hv2] at hsq
  have hbnd := (div_le_iff₀ (show (0:ℝ) < 3^k by positivity)).1 hsq
  have hpow : (3:ℝ)^k ≤ 3^K := pow_le_pow_right₀ (by norm_num) hk
  have hcR : |(c:ℝ)| ≤ C := (hbnd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans hC.le
  obtain ⟨hc1,hc2⟩ := abs_le.mp hcR
  exact ⟨hk, by exact_mod_cast hc1, by exact_mod_cast hc2⟩

theorem geom (k : ℕ) : ((k:ℝ)+1)*(r/q)^k ≤ 49 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hq : r/q ≤ 1 := by norm_num [r,q]
    have hq0 : 0 ≤ r/q := by norm_num [r,q]
    have hp := pow_le_one₀ hq0 hq (n := k+1)
    rw [pow_succ] at hp
    calc
      _ = (r/q)*(((k:ℝ)+1)*(r/q)^k)+(r/q)^k*(r/q) := by ring
      _ ≤ (r/q)*49+1 := add_le_add (mul_le_mul_of_nonneg_left ih hq0) hp
      _ ≤ 49 := by norm_num [r,q]

set_option maxHeartbeats 600000 in
theorem Wdrift (s : S) (hs : ¬(s.1 = 0 ∧ V s ≤ 10^10)) : W (L s)+W (R s) ≤ 2*W s := by
  obtain ⟨k,c⟩ := s
  have hv : 0 ≤ V (k,c) := Real.sqrt_nonneg _
  have hf := vL (k,c)
  have hg := vR (k,c)
  have hL := gap_le (L (k,c))
  have hR := gap_le (R (k,c))
  have hgs : 0 ≤ (gap (k,c):ℝ) := by positivity
  have hr : 0 ≤ r^k := pow_nonneg rpos.le _
  by_cases hc : c % 2 = 0
  · have h1 : (L (k,c)).1 = k := by simp [L,hc]
    have h2 : (R (k,c)).1 = k := by simp [R,hc]
    simp only [W,h1,h2]
    have hm : V (L (k,c)) + V (R (k,c)) ≤ (387/200:ℝ)*V (k,c)+2 := by linarith
    suffices H : V (L (k,c)) + V (R (k,c)) + 4*(gap (L (k,c)):ℝ) + 4*(gap (R (k,c)):ℝ) ≤ 2*(V (k,c)+4*(gap (k,c):ℝ)) by
      nlinarith only [mul_le_mul_of_nonneg_left H hr]
    by_cases hk : k = 0
    · have hL' : (gap (L (k,c)):ℝ) ≤ 0 := by
        have hd : gap (L (k,c)) ≤ (0:ℕ) := hL.trans (by rw [h1,hk])
        exact_mod_cast hd
      have hR' : (gap (R (k,c)):ℝ) ≤ 0 := by
        have hd : gap (R (k,c)) ≤ (0:ℕ) := hR.trans (by rw [h2,hk])
        exact_mod_cast hd
      have hlarge : (10:ℝ)^10 < V (k,c) := lt_of_not_ge (fun h => hs ⟨hk,h⟩)
      norm_num at hlarge
      linarith
    · have hh : (gap (L (k,c)):ℝ) + gap (R (k,c)) + 1 ≤ 2*(gap (k,c):ℝ) := by exact_mod_cast gap_even k c hk hc
      linarith
  · have h1 : (L (k,c)).1 = k+1 := by simp [L,hc]
    by_cases hk : k = 0
    · subst k
      have h2 : (R (0,c)).1 = 1 := by simp [R,hc]
      have hlarge : (10:ℝ)^10 < V (0,c) := lt_of_not_ge (fun h => hs ⟨rfl,h⟩)
      have hL' : (gap (L (0,c)):ℝ) ≤ 2 := by rw [h1] at hL; exact_mod_cast (by simpa using hL : gap (L (0,c)) ≤ 2)
      have hR' : (gap (R (0,c)):ℝ) ≤ 2 := by rw [h2] at hR; exact_mod_cast (by simpa using hR : gap (R (0,c)) ≤ 2)
      simp only [W,h1,h2,Nat.zero_add,gap_zero]
      norm_num [r,q] at hlarge ⊢
      linarith
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h2 : (R (j+1,c)).1 = j := by simp [R,hc]
      have h3 : (gap (L (j+1,c)):ℝ) ≤ 2*((j:ℝ)+2) := by rw [h1] at hL; push_cast at *; exact_mod_cast hL
      have h4 : (gap (R (j+1,c)):ℝ) ≤ 2*((j:ℝ)+2) := by
        rw [h2] at hR
        have hh : (gap (R (j+1,c)):ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hR
        linarith
      have h5 : r^2*(V (L (j+1,c))+4*(gap (L (j+1,c)):ℝ)) + (V (R (j+1,c))+4*(gap (R (j+1,c)):ℝ))
          ≤ 2*r*(V (j+1,c)+4*(gap (j+1,c):ℝ))+20*((j:ℝ)+2) := by
        norm_num [r]
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg rpos.le j)
      have h7 := mul_le_mul_of_nonneg_left (geom j) (pow_nonneg qpos.le j)
      rw [div_pow, mul_comm (q^j), mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ qpos.ne')] at h7
      have h8 : r^j * (20*((j:ℝ)+2)) ≤ 2000*q^j := by
        have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (pow_nonneg rpos.le j)
        nlinarith [pow_nonneg qpos.le j]
      have h9 := pow_nonneg qpos.le j
      have hd : (10000000:ℝ)*(1-q^(j+2)) + 10000000*(1-q^j) = 2*(10000000*(1-q^(j+1)))-4000*q^j := by
        simp only [pow_succ]; norm_num [q]; ring
      have hLpow : r^(j+1+1) = r^j*r^2 := by simp only [pow_succ]; ring
      simp only [W,h1,h2,Nat.cast_succ,hLpow]
      change ((j:ℝ)+1+1) + 10000000*(1-q^(j+2)) + r^j*r^2*(V (L (j+1,c))+4*↑(gap (L (j+1,c)))) +
        ((j:ℝ)+10000000*(1-q^j)+r^j*(V (R (j+1,c))+4*↑(gap (R (j+1,c))))) ≤
        2*((j:ℝ)+1+10000000*(1-q^(j+1))+r^(j+1)*(V (j+1,c)+4*↑(gap (j+1,c))))
      rw [pow_succ r j]
      linarith only [h6,h8,h9,hd]

noncomputable def E : Set S := {s | s.1 = 0 ∧ V s ≤ 10^10}

theorem coalescence (s : S) : Tendsto (fun n => Pbad n s) atTop (nhds 0) := by
  refine p_lim L R (0,0) (by decide) (by decide) reach W E ?_ ?_ ?_ Wproper Wdrift s
  · refine (Wproper (10^10)).subset ?_
    rintro ⟨k,c⟩ (he : k = 0 ∧ V (k,c) ≤ 10^10)
    obtain ⟨rfl,he⟩ := he
    change W (0,c) ≤ 10^10
    simpa [W,gap_zero] using he
  · change (0:ℕ) = 0 ∧ V (0,0) ≤ 10^10
    simp [V]
  · intro s
    exact (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg rpos.le _) (Vnonneg _))).trans (Wlow s)

def D (s : S) (x : ℤ) : S := if x % 2 = 0 then L s else R s

def X (s : S) (x : ℤ) : ℤ := if x % 2 = 0 then x/2 else if s.1 = 0 ∧ s.2 % 2 ≠ 0 then (x+s.2)/2 else (3*x+1)/2

def A (s : S) (x : ℤ) : ℤ := if x % 2 = 0 ∨ (s.1 = 0 ∧ s.2 % 2 ≠ 0) then 1 else 3

def Y (s : S) (x : ℤ) : ℤ := a s.1*x+s.2

def bad : ℕ → S → ℤ → ℕ
  | 0,s,_ => if s = (0,0) then 0 else 1
  | n+1,s,x => bad n (D s x) (X s x)

theorem bad01 (n : ℕ) (s : S) (x : ℤ) : bad n s x = 0 ∨ bad n s x = 1 := by
  induction n generalizing s x with
  | zero => simp only [bad]; split <;> simp
  | succ n ih => exact ih _ _

theorem ds (s : S) (u d : ℤ) : D s (2*u+d) = D s d := by
  have h : (2*u+d) % 2 = d % 2 := by omega
  simp [D,h]

theorem xs (s : S) (u d : ℤ) : X s (2*u+d) = A s d*u + X s d := by
  have h : (2*u+d) % 2 = d % 2 := by omega
  simp only [X,A,h]
  split_ifs <;> omega

theorem sum_even_odd (f : ℕ → ℕ) (m : ℕ) : ∑ i ∈ range (2*m), f i = ∑ i ∈ range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]; omega

theorem countbad (n : ℕ) (s : S) (m d : ℤ) (hm : m % 2 = 1) :
    ((∑ i ∈ range (2^n), bad n s (m*i+d) : ℕ):ℝ) = (2:ℝ)^n * Pbad n s := by
  induction n generalizing s m d with
  | zero => simp [bad,p]
  | succ n ih =>
    have hs (e : ℤ) : ((∑ i ∈ range (2^n), bad (n+1) s (m*(2*(i:ℤ))+e) : ℕ):ℝ) = (2:ℝ)^n*Pbad n (D s e) := by
      have he (i : ℕ) : bad (n+1) s (m*(2*(i:ℤ))+e) = bad n (D s e) ((A s e*m)*(i:ℤ)+X s e) := by
        rw [show m*(2*(i:ℤ)) = 2*(m*(i:ℤ)) by ring, bad, ds, xs, mul_assoc]
      simp_rw [he]
      refine ih _ _ _ ?_
      unfold A
      split <;> omega
    rw [pow_succ',sum_even_odd,sum_add_distrib,Nat.cast_add]
    push_cast
    simp_rw [show ∀ i : ℤ, m*(2*i+1)+d = m*(2*i)+(m+d) by intro; ring]
    rw [← Nat.cast_sum,← Nat.cast_sum,hs,hs]
    change _ = (2:ℝ)^(n+1)*p L R (0,0) (n+1) s
    rw [p,pow_succ]
    by_cases hd : d%2 = 0
    · have hmd : (m+d)%2 ≠ 0 := by omega
      simp only [Pbad,D,if_pos hd,if_neg hmd]
      ring
    · have hmd : (m+d)%2 = 0 := by omega
      simp only [Pbad,D,if_neg hd,if_pos hmd]
      ring

def F (x : ℤ) : ℤ := if x % 2 = 0 then x/2 else 3*x+1

def T (x : ℤ) : ℤ := if x % 2 = 0 then x/2 else (3*x+1)/2

def len (x : ℤ) : ℕ := if x % 2 = 0 then 1 else 2

theorem Tlen (x : ℤ) : T x = F^[len x] x := by
  by_cases hx : x % 2 = 0
  · simp [T,len,F,hx]
  · have he : (3*x+1) % 2 = 0 := by omega
    simp [T,len,F,hx,he,Function.iterate_succ_apply']

theorem Tmul (x : ℤ) : 2*T x = if x % 2 = 0 then x else 3*x+1 := by
  unfold T
  split <;> omega

theorem len_le (x : ℤ) : len x ≤ 2 := by unfold len; split <;> decide

theorem trans (s : S) (x : ℤ) :
    (X s x = T x ∧ Y (D s x) (X s x) = T (Y s x) ∧ (D s x).1 + len x = s.1 + len (Y s x)) ∨
    (X s x = T (Y s x) ∧ Y (D s x) (X s x) = T x ∧
      s.1 + (D s x).1 + len (Y s x) = len x) := by
  obtain ⟨k,c⟩ := s
  have ho := aodd k
  have hy : (a k*x+c)%2 = (x%2+c%2)%2 := by
    rw [Int.add_emod,Int.mul_emod,ho,one_mul]
    omega
  have htx := Tmul x
  have hty := Tmul (a k*x+c)
  by_cases hx : x % 2 = 0 <;> by_cases hc : c % 2 = 0
  · have hye : (a k*x+c)%2 = 0 := by omega
    have hD : D (k,c) x = (k,c/2) := by simp [D,L,hx,hc]
    have hX : X (k,c) x = T x := by simp [X,T,hx]
    refine Or.inl ⟨hX,?_,by simp [hD,len,Y,hx,hye]⟩
    rw [hD,hX]
    change a k*T x+c/2 = T (a k*x+c)
    rw [if_pos hx] at htx
    rw [if_pos hye] at hty
    have hcc : 2*(c/2) = c := by omega
    have h : 2*(a k*T x+c/2) = 2*T (a k*x+c) := by linear_combination a k*htx+hcc-hty
    omega
  · have hye : ¬(a k*x+c)%2 = 0 := by omega
    have hD : D (k,c) x = (k+1,(3*c+1)/2) := by simp [D,L,hx,hc]
    have hX : X (k,c) x = T x := by simp [X,T,hx]
    refine Or.inl ⟨hX,?_,by simp [hD,len,Y,hx,hye]⟩
    rw [hD,hX]
    change a (k+1)*T x+(3*c+1)/2 = T (a k*x+c)
    rw [if_pos hx] at htx
    rw [if_neg hye] at hty
    have hcc : 2*((3*c+1)/2) = 3*c+1 := by omega
    have hA : a (k+1) = a k*3 := pow_succ _ _
    have h : 2*(a (k+1)*T x+(3*c+1)/2) = 2*T (a k*x+c) := by rw [hA]; linear_combination (a k*3)*htx+hcc-hty
    omega
  · have hye : ¬(a k*x+c)%2 = 0 := by omega
    have hD : D (k,c) x = (k,(3*c+1-a k)/2) := by simp [D,R,hx,hc]
    have hX : X (k,c) x = T x := by simp [X,T,hx,hc]
    refine Or.inl ⟨hX,?_,by simp [hD,len,Y,hx,hye]⟩
    rw [hD,hX]
    change a k*T x+(3*c+1-a k)/2 = T (a k*x+c)
    rw [if_neg hx] at htx
    rw [if_neg hye] at hty
    have hcc : 2*((3*c+1-a k)/2) = 3*c+1-a k := by omega
    have h : 2*(a k*T x+(3*c+1-a k)/2) = 2*T (a k*x+c) := by linear_combination a k*htx+hcc-hty
    omega
  · have hye : (a k*x+c)%2 = 0 := by omega
    by_cases hk : k = 0
    · subst k
      have he : (x+c)%2 = 0 := by omega
      have hD : D (0,c) x = (1,(1-3*c)/2) := by simp [D,R,hx,hc]
      have hX : X (0,c) x = T (Y (0,c) x) := by simp [X,T,Y,a,hx,hc,he]
      refine Or.inr ⟨hX,?_,by simp [hD,len,Y,a,hx,he]⟩
      rw [hD,hX]
      have hty' : 2*T (x+c) = x+c := by simpa only [if_pos he] using Tmul (x+c)
      rw [if_neg hx] at htx
      have hcc : 2*((1-3*c)/2) = 1-3*c := by omega
      have h : 2*(3*T (x+c)+(1-3*c)/2) = 2*T x := by linear_combination 3*hty'+hcc-htx
      simpa [Y,a] using (show 3*T (x+c)+(1-3*c)/2 = T x by omega)
    · have hD : D (k,c) x = (k-1,(c-a (k-1))/2) := by simp [D,R,hx,hc,hk]
      have hX : X (k,c) x = T x := by simp [X,T,hx,hk]
      refine Or.inl ⟨hX,?_,by simp [hD,len,Y,hx,hye]; omega⟩
      rw [hD,hX]
      change a (k-1)*T x+(c-a (k-1))/2 = T (a k*x+c)
      rw [if_neg hx] at htx
      rw [if_pos hye] at hty
      have hcc : 2*((c-a (k-1))/2) = c-a (k-1) := by have := aodd (k-1); omega
      have hA : a k = a (k-1)*3 := by
        simpa [a, Nat.sub_add_cancel (by omega : 1 ≤ k)] using (pow_succ (3:ℤ) (k-1))
      have h : 2*(a (k-1)*T x+(c-a (k-1))/2) = 2*T (a k*x+c) := by
        conv at hty => rhs; rw [hA]
        linear_combination a (k-1)*htx+hcc-hty
      omega

theorem sound (n : ℕ) (s : S) (x : ℤ) (h : bad n s x = 0) :
    ∃ i j : ℕ, i ≤ 2*n ∧ j ≤ 2*n ∧ i = j+s.1 ∧ F^[i] x = F^[j] (Y s x) := by
  induction n generalizing s x with
  | zero =>
    by_cases hs : s = (0,0)
    · subst s; exact ⟨0,0,by simp,by simp,rfl,by simp [Y,a]⟩
    · simp [bad,hs] at h
  | succ n ih =>
    obtain ⟨i,j,hi,hj,hij,he⟩ := ih (D s x) (X s x) h
    have h1 := len_le x
    have h2 := len_le (Y s x)
    rcases trans s x with ⟨hx,hy,hk⟩ | ⟨hx,hy,hk⟩
    · refine ⟨i+len x,j+len (Y s x),by omega,by omega,by omega,?_⟩
      rwa [iterate_add_apply,iterate_add_apply,←Tlen,←Tlen,←hx,←hy]
    · refine ⟨j+len x,i+len (Y s x),by omega,by omega,by omega,?_⟩
      rw [iterate_add_apply,iterate_add_apply,←Tlen,←Tlen,←hx,←hy]
      exact he.symm

open OMA.S_oeis_a400983

theorem F_cast (n : ℕ) : F (n:ℤ) = (collatz n:ℤ) := by
  change _ = ((if n % 2 = 0 then n/2 else 3*n+1 : ℕ):ℤ)
  have hn : ((n:ℤ)%2 = 0) ↔ n%2 = 0 := by exact_mod_cast (Iff.rfl : n%2 = 0 ↔ n%2 = 0)
  unfold F
  rw [if_congr hn rfl rfl]
  split <;> push_cast <;> rfl

theorem iter_cast (k n : ℕ) : F^[k] (n:ℤ) = (collatz^[k] n:ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply,iterate_succ_apply, F_cast,ih]

theorem memgao (n m : ℕ) (hm : 2^(2*n) ≤ m)
    (he : ∃ k ≤ 2*n, F^[k] (m:ℤ) = F^[k] ((m:ℤ)+1)) : m ∈ GaoSet := by
  obtain ⟨k,hk,hEq⟩ := he
  have hp : 1 ≤ m := (show 0 < 2^(2*n) by positivity).trans_le hm
  have he' : collatz^[k] m = collatz^[k] (m+1) := by
    rw [← Int.natCast_one,← Int.natCast_add,iter_cast,iter_cast] at hEq
    exact_mod_cast hEq
  have hkp : 1 ≤ k := by
    by_contra! hc
    have hk0 : k = 0 := by omega
    subst k
    simp at he'
  exact ⟨hp,k,hkp,hk.trans (Nat.le_log_of_pow_le (by decide) hm),he'⟩

set_option maxHeartbeats 600000 in
theorem density (b : ℕ → ℤ → ℕ) (p : ℕ → ℝ)
    (h01 : ∀ n x, b n x = 0 ∨ b n x = 1)
    (hb : ∀ n m : ℕ, 2^(2*n) ≤ m → b n m = 0 → m ∈ GaoSet)
    (hcnt : ∀ n d, ((∑ i ∈ range (2^n), b n ((i:ℤ)+d) : ℕ):ℝ) = (2:ℝ)^n*p n)
    (hp : ∀ n, 0 ≤ p n)
    (hlim : Tendsto p atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ((GaoSet ∩ Set.Icc 1 N).ncard:ℝ)/N) atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨n,hn⟩ := hlim (ε/2) (by linarith)
  have hpn := hn n le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp n)] at hpn
  let P : ℕ := 2^n
  let B : ℕ := 2^(2*n)
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (((B:ℝ)+P)/(ε/2))
  refine ⟨max B K,?_⟩
  intro N hN
  have hBN : B ≤ N := (le_max_left _ _).trans hN
  have hNN : (0:ℝ) < N := by exact_mod_cast (hB.trans_le hBN)
  let Q := (N-B)/P
  let M := Q*P
  have hM : M ≤ N-B := Nat.div_mul_le_self _ _
  have hM' : N-B < M+P := by
    have hu := Nat.mod_add_div (N-B) P
    have ht := Nat.mod_lt (N-B) hP
    rw [mul_comm P] at hu
    change (N-B)%P+M = N-B at hu
    omega
  have hsum (j : ℕ) : ((∑ i ∈ range (j*P), b n ((i:ℤ)+B) : ℕ):ℝ) = (j:ℝ)*P*p n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_add, ih]
      have hc (i : ℕ) : ((j*P+i:ℕ):ℤ)+B = (i:ℤ)+((j*P:ℕ):ℤ)+B := by push_cast; ring
      simp_rw [hc,add_assoc]
      rw [hcnt n (((j*P:ℕ):ℤ)+B)]
      simp [P]
      ring
  let Z : Finset ℕ := (range M).filter (fun i : ℕ => b n ((i:ℤ)+B) = 0)
  have hz : Z.card + ∑ i ∈ range M, b n ((i:ℤ)+B) = M := by
    simp only [Z,card_filter]
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ range M, (1:ℕ) := by
        apply sum_congr rfl
        intro i _
        rcases h01 n ((i:ℤ)+B) with hi | hi <;> simp [hi]
      _ = M := by simp
  have hfin : (GaoSet ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have Hlo : Z.card ≤ (GaoSet ∩ Set.Icc 1 N).ncard := by
    have hinj : Function.Injective (fun i : ℕ => B+i) := fun _ _ h => Nat.add_left_cancel h
    rw [← card_image_of_injective Z hinj,← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ hfin
    intro x hx
    rw [coe_image] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    have hi' : i < M ∧ b n ((i:ℤ)+B) = 0 := by simpa [Z] using hi
    refine ⟨hb n (B+i) (by change B ≤ B+i; omega) ?_, ?_⟩
    · simpa [Nat.cast_add,add_comm] using hi'.2
    · change 1 ≤ B+i ∧ B+i ≤ N
      have hiM := hi'.1
      omega
  have Hhi : (GaoSet ∩ Set.Icc 1 N).ncard ≤ N := by
    have he : (Set.Icc 1 N).ncard = N := by rw [← Finset.coe_Icc, Set.ncard_coe_finset]; simp
    exact (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)).trans_eq he
  let y : ℝ := (GaoSet ∩ Set.Icc 1 N).ncard
  have hy : y ≤ N := by dsimp [y]; exact_mod_cast Hhi
  have hZ : (Z.card:ℝ) ≤ y := by dsimp [y]; exact_mod_cast Hlo
  have hsum' := hsum Q
  have hmcast : (M:ℝ) = (Q:ℝ)*P := by simp [M]
  have hz' : (Z.card:ℝ) + ((∑ i ∈ range M, b n ((i:ℤ)+B) : ℕ):ℝ) = M := by exact_mod_cast hz
  rw [show Q*P = M by rfl,←hmcast] at hsum'
  rw [hsum'] at hz'
  have hMN : (M:ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have hrest : (N:ℝ) ≤ M+B+P := by exact_mod_cast (show N ≤ M+B+P by omega)
  have hsize : (B:ℝ)+P < (N:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by linarith : 0 < ε/2)).1
    exact hK.trans_le (by exact_mod_cast ((le_max_right B K).trans hN))
  have hprod : (M:ℝ)*p n < (N:ℝ)*(ε/2) :=
    (mul_le_mul_of_nonneg_right hMN (hp n)).trans_lt (mul_lt_mul_of_pos_left hpn hNN)
  change dist (y/N) 1 < ε
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hNN).2 (by simpa using hy))),neg_sub]
  have heq : 1-y/(N:ℝ) = ((N:ℝ)-y)/N := by field_simp
  rw [heq,div_lt_iff₀ hNN]
  linarith
end Gao

open Gao in
theorem OMA.solution : type_of% @OMA.S_oeis_a400983.main := by
  apply density (fun n => bad n (0,1)) (fun n => Pbad n (0,1))
  · exact fun n x => bad01 n (0,1) x
  · intro n m hm hb
    apply memgao n m hm
    obtain ⟨i,j,hi,hj,hij,he⟩ := sound n (0,1) m hb
    have h : i = j := by simpa using hij
    subst j
    exact ⟨i,hi,by simpa [Y,a] using he⟩
  · intro n d
    simpa using countbad n (0,1) 1 d (by decide)
  · exact fun n => (p_bounds L R (0,0) n (0,1)).1
  · exact coalescence (0,1)