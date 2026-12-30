import OMAReductions.R_arxiv_2402_15886_R1_H2_R1
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A two-step recurrence on the centered half-integral wall, and a descent
to two fractional regions. The integer parameters a,b,u,v denote
αK,βK,αi,βi. The gap g is N-M+i (before multiplication by K).

References: Berkovich and Dhar, arXiv:2402.15886, in particular (1.2);
zhoubobby's note 652957 on Pascal descent, reciprocity and comparison;
MattGaiser's u2 notes 3197292 and 3197448 on edges and finite folding,
and v1 note 3204245 on the fractional wall.
-/
namespace OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1

open OMA.S_arxiv_2402_15886 Polynomial

/-- The g = 1 wall, normalized by reciprocity. The centered case is removed. -/
def H1 : Prop :=
  ∀ K i N M a b u v : ℕ, 4 ≤ K → 0 < i → i < K → K ≤ N + i → i ≤ M →
    N + i = M + 1 → u * K = a * i → v * K = b * i →
    K ≤ a + b → a + b ≤ K * (K - 1) →
    (K = 4 → i = 2 → K < a + b ∧ a + b < K * (K - 1)) →
    0 < b → 2 * b ≤ K → (2 * b = K → 2 * (a + b) < K * K) →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M a b u v).coeff d

/-- The interior with both parameters strictly fractional and below one. -/
def H2 : Prop :=
  ∀ K i N M a b u v : ℕ, 4 ≤ K → 0 < i → i < K → K ≤ N + i → i ≤ M →
    M + 2 ≤ N + i → 2 * (N + i) ≤ K + 2 * M →
    u * K = a * i → v * K = b * i → K ≤ a + b →
    (K = 4 → i = 2 → K < a + b) →
    0 < a → a < K → 0 < b → b < K →
    ∀ d : ℕ, 0 ≤ (borweinSum K i N M a b u v).coeff d

section Gaussian

private lemma vanish : ∀ L r : ℕ, L < r → gaussian L r = 0
  | 0, _+1, _ => rfl
  | L+1, r+1, h => by
    rw [gaussian, vanish L (r+1) (by omega), vanish L r (by omega), mul_zero, add_zero]

private lemma outside {L : ℕ} {r : ℤ} (h : r < 0 ∨ L < r) : gaussianAt L r = 0 := by
  unfold gaussianAt
  split
  · rfl
  · exact vanish _ _ (by omega)

private lemma pas (L : ℕ) (r : ℤ) :
    gaussianAt (L+1) r = gaussianAt L r +
      X ^ ((L:ℤ)+1-r).toNat * gaussianAt L (r-1) := by
  by_cases h : r ≤ 0
  · rw [outside (r := r-1) (Or.inl (by omega)), mul_zero, add_zero]
    rcases h.eq_or_lt with rfl|h
    · cases L <;> rfl
    · rw [outside (Or.inl h), outside (Or.inl h)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, r = s + (1:ℤ) := ⟨(r-1).toNat, by omega⟩
  subst r
  unfold gaussianAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show ((s:ℤ)+1).toNat = s+1 by omega, show ((s:ℤ)+1-1).toNat = s by omega,
    show ((L:ℤ)+1-((s:ℤ)+1)).toNat = L-s by omega]
  rfl

-- Establish reverse Pascal on the whole integer row by commuting the two steps.
private lemma backwards (L : ℕ) (r : ℤ) :
    gaussianAt (L+1) r = gaussianAt L (r-1) + X ^ r.toNat * gaussianAt L r := by
  induction L generalizing r with
  | zero =>
    by_cases h : r = 0 ∨ r = 1
    · rcases h with rfl|rfl <;> norm_num [gaussianAt, gaussian]
    · rw [outside (L:=1) (r:=r) (by omega), outside (L:=0) (r:=r-1) (by omega),
          outside (L:=0) (r:=r) (by omega), mul_zero, add_zero]
  | succ L ih =>
    have hx : X ^ ((L:ℤ)+2-r).toNat * X ^ (r-1).toNat * gaussianAt L (r-1) =
        X ^ r.toNat * X ^ ((L:ℤ)+1-r).toNat * gaussianAt L (r-1) := by
      by_cases h : r-1 < 0 ∨ L < r-1
      · simp [outside h]
      rw [← pow_add, ← pow_add, show ((L:ℤ)+2-r).toNat + (r-1).toNat =
        r.toNat + ((L:ℤ)+1-r).toNat by omega]
    rw [pas (L+1), Nat.cast_add, Nat.cast_one, show (L:ℤ)+1+1 = L+2 by ring]
    have h := pas L (r-1)
    rw [show (L:ℤ)+1-(r-1) = L+2-r by ring] at h
    linear_combination ih r + X ^ ((L:ℤ)+2-r).toNat * ih (r-1) - h -
      X ^ r.toNat * pas L r + hx

variable (G : ℤ → ℤ → ℤ → ℤ)
  (hg : ∀ L r d, G L r d = if d < 0 then 0 else (gaussianAt L.toNat r).coeff d.toNat)

include hg

private lemma out (L r d : ℤ) (hL : 0 ≤ L) (hr : r < 0 ∨ L < r) : G L r d = 0 := by
  rw [hg, outside (L:=L.toNat) (r:=r) (by omega)]
  simp

private lemma shift (L r d e : ℤ) (hL : 0 ≤ L) (he : 0 ≤ e ∨ r < 0 ∨ L < r) :
    G L r (d-e) = if d < 0 then 0 else
      (X ^ e.toNat * gaussianAt L.toNat r).coeff d.toNat := by
  rw [hg]
  rcases he with he | he
  · rw [coeff_X_pow_mul']
    split_ifs <;> first | omega | (congr 1; omega)
  · rw [outside (L:=L.toNat) (r:=r) (by omega)]
    simp

private lemma left (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) r d + G (L-1) (r-1) (d-(L-r)) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    pas, show ((L-1).toNat:ℤ)+1-r = L-r by omega, coeff_add]
  split <;> simp

private lemma right (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) (r-1) d + G (L-1) r (d-r) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    backwards, coeff_add]
  split <;> simp

private lemma sym (L r d : ℤ) (h : 0 ≤ L) : G L r d = G L (L-r) d := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · simp [h0, hr]
    rw [out G hg L r d h (by omega), out G hg L (L-r) d h (by omega)]
  rw [left G hg L r d (by omega), right G hg L (L-r) d (by omega),
    sym (L-1) r d (by omega), sym (L-1) (r-1) (d-(L-r)) (by omega)]
  ring_nf
termination_by L.toNat
decreasing_by all_goals omega

private lemma rev (L r d : ℤ) (h : 0 ≤ L) : G L r d = G L r (r*(L-r)-d) := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · subst r; subst L
      have h1 : gaussianAt 0 0 = 1 := rfl
      simp only [hg, Int.toNat_zero, h1, coeff_one]
      split_ifs <;> omega
    rw [out G hg L r d h (by omega), out G hg L r _ h (by omega)]
  rw [left G hg L r d (by omega), right G hg L r _ (by omega),
    rev (L-1) r d (by omega), rev (L-1) (r-1) (d-(L-r)) (by omega), add_comm]
  ring_nf
termination_by L.toNat
decreasing_by all_goals omega

private lemma pos (L r d : ℤ) (h : 0 ≤ L) : 0 ≤ G L r d := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · subst r; subst L
      have h1 : gaussianAt 0 0 = 1 := rfl
      simp only [hg, Int.toNat_zero, h1, coeff_one]
      split_ifs <;> omega
    rw [out G hg L r d h (by omega)]
  rw [left G hg L r d (by omega)]
  exact add_nonneg (pos _ _ _ (by omega)) (pos _ _ _ (by omega))
termination_by L.toNat
decreasing_by all_goals omega

-- A direct two-index comparison: the distances m-r stay fixed in both children.
private lemma compareG (L r m d e : ℤ) (hr : r ≤ m) (hm : m+r ≤ L)
    (hl : 0 ≤ L) (he : 0 ≤ e) (ht : e ≤ (m-r)*(L-m-r)) :
    G L r (d-e) ≤ G L m d := by
  by_cases ho : r < 0
  · rw [out G hg L r _ hl (Or.inl ho)]
    exact pos G hg _ _ _ hl
  by_cases heq : m+r = L
  · rw [show e = 0 by rw [show L-m-r = 0 by omega, mul_zero] at ht; omega,
      sub_zero, sym G hg L r d hl, show L-r = m by omega]
  have h : 1 ≤ L := by omega
  by_cases he' : e < m-r
  · rw [sym G hg L m d hl, left G hg L r _ h, left G hg L (L-m) _ h,
      show d-e-(L-r) = d-(L-(L-m))-(e+(L-m-r)) by ring]
    have hh : e ≤ (L-m-r)*(m-r-1) := by
      nlinarith [mul_nonneg (show 0 ≤ L-m-r-1 by omega) (show 0 ≤ m-r-1 by omega)]
    exact add_le_add (compareG _ r (L-m) _ e (by omega) (by omega) (by omega) he
      (by nlinarith only [hh]))
      (compareG _ (r-1) (L-m-1) _ (e+(L-m-r)) (by omega) (by omega) (by omega)
        (by omega) (by nlinarith only [ht]))
  · have he' : 0 ≤ e-(m-r) := by omega
    rw [right G hg L r _ h, right G hg L m _ h,
      show d-e-r = d-m-(e-(m-r)) by ring]
    exact add_le_add (compareG _ (r-1) (m-1) _ e (by omega) (by omega) (by omega)
      he (by nlinarith only [ht, hr]))
      (compareG _ r m _ (e-(m-r)) hr (by omega) (by omega) he' (by nlinarith only [ht]))
termination_by L.toNat
decreasing_by all_goals omega

private lemma two (L r d : ℤ) (h : 2 ≤ L) :
    G L r d = G (L-2) (r-1) d + G (L-2) (r-1) (d-(L-1)) +
      G (L-2) r (d-r) + G (L-2) (r-2) (d-(L-r)) := by
  rw [left G hg L r d (by omega), right G hg (L-1) r d (by omega),
    right G hg (L-1) (r-1) _ (by omega)]
  ring_nf

end Gaussian

section Identities

variable (G : ℤ → ℤ → ℤ → ℤ)
  (hg : ∀ L r d, G L r d = if d < 0 then 0 else (gaussianAt L.toNat r).coeff d.toNat)
  (K B : ℤ)
  (D : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
  (hd : ∀ i N M a b u v d, D i N M a b u v d =
    ∑ j ∈ Finset.Icc (-B) B,
      (G (M+N) (M-K*j) (d-j*((a+b)*j+b-(u+v))) -
       G (M+N) (M-K*j-i) (d-((a+b)*j^2+(b+(u+v))*j+v))))

include hg hd

private lemma decN (i N M a b u v d : ℤ) (h : 1 ≤ M+N) :
    D i N M a b u v d = D i (N-1) M a b u v d +
      D i N (M-1) (a-K) (b+K) (u-i) (v+i) (d-N) := by
  rw [hd, hd, hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [left G hg (M+N) (M-K*j) _ h, left G hg (M+N) (M-K*j-i) _ h]
  ring_nf

private lemma decM (i N M a b u v d : ℤ) (h : 1 ≤ M+N) :
    D i N M a b u v d = D i N (M-1) a b u v d +
      D i (N-1) M (a+K) (b-K) (u+i) (v-i) (d-M) := by
  rw [hd, hd, hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [right G hg (M+N) (M-K*j) _ h, right G hg (M+N) (M-K*j-i) _ h]
  ring_nf

private lemma reflectD (i N M a b u v d : ℤ) (h : 0 ≤ M+N) :
    D i N M a b u v d = D i N M (K*(K-(N-M+i))-a) (K*(N-M+i)-b)
      (i*(K-(N-M+i))-u) (i*(N-M+i)-v) (N*M-d) := by
  rw [hd, hd]
  apply Finset.sum_congr rfl
  intro j _
  rw [rev G hg (M+N) (M-K*j) _ h, rev G hg (M+N) (M-K*j-i) _ h]
  ring_nf

private lemma centered (i N M a b u v d : ℤ) (h : 2 ≤ M+N) (hw : N-M+i = 1) :
    D i N M a b u v d = D i (N-1) (M-1) a b u v d +
      D i (N-1) (M-1) a b u v (d-(M+N-1)) +
      D (i-2) N (M-2) a b (u-(K-1)) (v-1) (d-N) +
      D (i+2) (N-2) M a b (u+(K-1)) (v+1) (d-M) := by
  rw [hd, hd, hd, hd, hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [two G hg (M+N) (M-K*j) _ h, two G hg (M+N) (M-K*j-i) _ h]
  rw [show M = N+i-1 by omega]
  ring_nf

private lemma flip (i N M a b u v d : ℤ) (h : 0 ≤ M+N) (hB : M+N < B)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hk : 1 ≤ K) (hi : 0 ≤ i) (hi' : i ≤ K) :
    D i N M a b u v d = D (K-i) M N b a (b-v) (a-u) d := by
  have hb : B ≤ K*B := by nlinarith
  rw [hd, hd, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_bij' (fun j _ => -j) (fun j _ => -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at *; omega
    · intro j hj; simp only [Finset.mem_Icc] at *; omega
    · intros; ring
    · intros; ring
    · intro j _
      rw [sym G hg (M+N) _ _ h]
      ring_nf
  · have splitB : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B-1)) := by
      ext; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : B ∉ Finset.Icc (-B) (B-1) := by simp
    rw [splitB, Finset.sum_insert hnot, Finset.sum_insert hnot,
      out G hg (M+N) (M-K*B-i) _ h (by omega),
      out G hg (N+M) (N-K*B-(K-i)) _ (by omega) (by omega), zero_add, zero_add]
    refine Finset.sum_bij' (fun j _ => -j-1) (fun j _ => -j-1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at *; omega
    · intro j hj; simp only [Finset.mem_Icc] at *; omega
    · intros; ring
    · intros; ring
    · intro j _
      rw [sym G hg (M+N) _ _ h]
      ring_nf

private lemma cancel (i N M a u d : ℤ) (h : 0 ≤ M+N) (hw : N-M+i = 0) :
    D i N M a 0 u 0 d = 0 := by
  rw [hd, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij' (fun j _ => -j) (fun j _ => -j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at *; omega
  · intro j hj; simp only [Finset.mem_Icc] at *; omega
  · intros; ring
  · intros; ring
  · intro j _
    rw [sym G hg (M+N) _ _ h, show M = N+i by omega]
    ring_nf

omit hg in
private lemma endpoint (N M a b d : ℤ) :
    D 0 N M a b 0 0 d = 0 := by
  rw [hd]
  apply Finset.sum_eq_zero
  intro j _
  ring_nf

private lemma short (i N M a b u v d : ℤ) (hn : 0 ≤ N) (hm : 0 ≤ M)
    (hi : 0 < i) (hi' : i < K) (h : N+i < K) (hm' : M < K)
    (hv : 0 ≤ v) (hv' : v ≤ i*(N-M+i)) :
    0 ≤ D i N M a b u v d := by
  rw [hd]
  apply Finset.sum_nonneg
  intro j _
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · have he : K*j ≤ -K := by nlinarith
    rw [out G hg (M+N) (M-K*j) _ (by omega) (by omega),
        out G hg (M+N) (M-K*j-i) _ (by omega) (by omega), sub_zero]
  · simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add, sub_nonneg]
    by_cases hp : M < i
    · rw [out G hg (M+N) (M-i) _ (by omega) (by omega)]
      exact pos G hg _ _ _ (by omega)
    have hg' : 0 ≤ N-M+i := by nlinarith
    exact compareG G hg (M+N) (M-i) M d v (by omega) (by omega) (by omega)
      hv (by nlinarith only [hv'])
  · have he : K ≤ K*j := by nlinarith
    rw [out G hg (M+N) (M-K*j) _ (by omega) (by omega),
        out G hg (M+N) (M-K*j-i) _ (by omega) (by omega), sub_zero]

omit hg hd in
private lemma energy (a b u v j : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ≤ a) (hb : v ≤ b) :
    0 ≤ j*((a+b)*j+b-(u+v)) ∧ 0 ≤ (a+b)*j^2+(b+(u+v))*j+v := by
  rcases lt_trichotomy j 0 with hj|rfl|hj
  · have hj' : j ≤ -1 := by omega
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos hj.le (by nlinarith)
    · have he : 0 ≤ (j+1)*((a+b)*j+(u+v)) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)
      nlinarith [mul_nonneg (show 0 ≤ -j-1 by omega) (show 0 ≤ a by omega)]
  · simp [hv]
  · constructor
    · exact mul_nonneg hj.le (by nlinarith)
    · exact add_nonneg (add_nonneg (mul_nonneg (by omega) (sq_nonneg _))
        (mul_nonneg (by omega) hj.le)) hv

private lemma bridge (i N M a b u v d : ℤ) (hk : 0 < K) (hi : 0 < i) (hi' : i < K)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hB : M+N < B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : u ≤ a) (hb : v ≤ b) :
    D i N M a b u v d =
      if d < 0 then 0 else (borweinSum K.toNat i.toNat N.toNat M.toNat
        a.toNat b.toNat u.toNat v.toNat).coeff d.toNat := by
  rw [hd]
  let C := N+M+1
  have cut : Finset.Icc (-C) C ⊆ Finset.Icc (-B) B := by
    intro j hj; simp only [Finset.mem_Icc] at *; unfold C at *; omega
  rw [← Finset.sum_subset cut]
  · unfold borweinSum
    simp only [Int.toNat_of_nonneg hk.le, Int.toNat_of_nonneg hi.le,
      Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hu,
      Int.toNat_of_nonneg hv, Int.toNat_of_nonneg (hu.trans ha),
      Int.toNat_of_nonneg (hv.trans hb), finsetSum_coeff]
    split
    · rename_i h
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨hp,hq⟩ := energy a b u v j hu hv ha hb
      rw [hg, hg, if_pos (by omega), if_pos (by omega), sub_zero]
    · rename_i h
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨hp,hq⟩ := energy a b u v j hu hv ha hb
      rw [shift G hg _ _ _ _ (by omega) (Or.inl hp),
          shift G hg _ _ _ _ (by omega) (Or.inl hq), if_neg h, if_neg h,
          show (M+N).toNat = M.toNat+N.toNat by omega, coeff_sub]
  · intro j _ hj
    simp only [Finset.mem_Icc, C] at hj
    have h : M-K*j < 0 ∨ M+N < M-K*j-i := by
      rcases le_or_gt 0 j with hj'|hj'
      · exact Or.inl (by nlinarith [show M < j by omega])
      · right
        have he : K*(j+1) ≤ j+1 := by nlinarith
        rw [mul_add, mul_one] at he
        omega
    rw [out G hg (M+N) (M-K*j) _ (by omega) (by omega),
      out G hg (M+N) (M-K*j-i) _ (by omega) (by omega), sub_zero]

-- Unconditional. No positivity hypothesis on any other D is needed.
private lemma half (a b : ℤ) (hk : 4 ≤ K) (ha : 2*a = K*(K-1)) (hb : 2*b = K)
    (i N M u v d : ℤ) (hi : 0 ≤ i) (hi' : i ≤ K)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hB : M+N < B) (hw : N-M+i = 1)
    (hu : 2*u = i*(K-1)) (hv : 2*v = i) : 0 ≤ D i N M a b u v d := by
  by_cases hz : i = 0
  · subst hz
    rw [show u = 0 by simpa using hu, show v = 0 by omega, endpoint G K B D hd]
  by_cases hz' : i = K
  · rw [flip G hg K B D hd i N M a b u v d (by omega) hB hn hm (by omega) hi hi',
      show K-i = 0 by omega, show b-v = 0 by omega,
      show a-u = 0 by rw [hz'] at hu; omega, endpoint G K B D hd]
  have hh : 2 ≤ i := by omega
  have hh' : i+2 ≤ K := by omega
  by_cases hs : N+i < K
  · exact short G hg K B D hd i N M a b u v d hn hm (by omega) (by omega)
      hs (by omega) (by omega) (by rw [hw, mul_one]; omega)
  rw [centered G hg K B D hd i N M a b u v d (by omega) hw]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact half a b hk ha hb _ _ _ _ _ _ hi hi' (by omega) (by omega) (by omega)
      (by omega) hu hv
  · exact half a b hk ha hb _ _ _ _ _ _ hi hi' (by omega) (by omega) (by omega)
      (by omega) hu hv
  · exact half a b hk ha hb _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by linear_combination hu) (by omega)
  · exact half a b hk ha hb _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by linear_combination hu) (by omega)
termination_by (M+N).toNat
decreasing_by all_goals omega

omit hg hd in
private lemma scales {k i a u : ℤ} (hk : 0 < k) (hi : 0 < i) (hi' : i < k)
    (ha : 0 ≤ a) (hu : u*k = a*i) : 0 ≤ u ∧ u ≤ a := by
  constructor
  · apply nonneg_of_mul_nonneg_left _ hk
    rw [hu]
    exact mul_nonneg ha hi.le
  · apply le_of_mul_le_mul_right _ hk
    rw [hu]
    exact mul_le_mul_of_nonneg_left hi'.le ha

omit hg hd in
private lemma scaleGap {k i b v g : ℤ} (hk : 0 < k) (hi : 0 < i)
    (hv : v*k = b*i) (hb : b ≤ k*g) : v ≤ i*g := by
  apply le_of_mul_le_mul_right _ hk
  rw [hv]
  nlinarith only [mul_le_mul_of_nonneg_right hb hi.le]


-- Descent with an arbitrary parameter condition preserved by the moves.
-- This gives unconditional results when the condition excludes the two
-- residual regions.
variable (R : ℤ → ℤ → Prop) (hk : 4 ≤ K)
    (swapR : ∀ a b, R a b → R b a)
    (stepR : ∀ a b, R a b → R (a-K) (b+K))
    (revR : ∀ a b g, R a b → R (K*K-K*g-a) (K*g-b))
    (res : ∀ i N M a b u v g d : ℤ, 0 < i → i < K → 0 ≤ N → 0 ≤ M → M+N < B →
      N-M+i = g → 0 ≤ a → 0 ≤ b → u*K = a*i → v*K = b*i →
      K ≤ a+b → a+b ≤ K*K-K → (K = 4 → i = 2 → K < a+b ∧ a+b < K*K-K) →
      b ≤ K*g → a ≤ K*K-K*g → R a b →
      K ≤ N+i → i ≤ M →
      (g = 1 ∧ 0 < b ∧ 2*b ≤ K ∧ (2*b = K → 2*(a+b) < K*K) ∨
       2 ≤ g ∧ 2*g ≤ K ∧ 0 < a ∧ a < K ∧ 0 < b ∧ b < K) →
      0 ≤ D i N M a b u v d)

include hk swapR stepR revR res

set_option maxHeartbeats 1600000 in
private lemma descend (i N M a b u v g d : ℤ) (hi : 0 < i) (hi' : i < K)
    (hn : 0 ≤ N) (hm : 0 ≤ M) (hB : M+N < B) (hw : N-M+i = g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : u*K = a*i) (hv : v*K = b*i)
    (hl : K ≤ a+b) (ht : a+b ≤ K*K-K)
    (hf : K = 4 → i = 2 → K < a+b ∧ a+b < K*K-K)
    (hg₁ : b ≤ K*g) (hg₂ : a ≤ K*K-K*g) (hr : R a b) :
    0 ≤ D i N M a b u v d := by
  let rank (N M a b g : ℤ) : ℕ := 4*(N+M).toNat + (if K < 2*g then 2 else 0) +
    (if (g = 1 ∧ K < 2*b) ∨ ((2 ≤ g ∨ 2*b = K) ∧ K*K < 2*(a+b)) then 1 else 0)
  have shorter (N M a b g N' M' a' b' g' : ℤ) (h : 0 ≤ N'+M') (h' : N'+M' < N+M) :
      rank N' M' a' b' g' < rank N M a b g := by
    have lo (N M a b g : ℤ) : 4*(N+M).toNat ≤ rank N M a b g ∧
        rank N M a b g ≤ 4*(N+M).toNat+3 := by unfold rank; split_ifs <;> omega
    have := lo N M a b g
    have := lo N' M' a' b' g'
    omega
  generalize er : rank N M a b g = n
  induction n using Nat.strong_induction_on generalizing i N M a b u v g d with
  | h n ih =>
  subst n
  have descend (i' N' M' a' b' u' v' g' d' : ℤ)
      (less : rank N' M' a' b' g' < rank N M a b g) :=
    fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ =>
      ih _ less i' N' M' a' b' u' v' g' d' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ rfl
  have hp : 0 < K := by omega
  have hgp : 0 ≤ g := by nlinarith only [hb, hg₁, hp]
  have hgk : g ≤ K := by nlinarith only [ha, hg₂, hp]
  -- Normalize the gap by conjugation.
  by_cases hflip : K < 2*g
  · rw [flip G hg K B D hd i N M a b u v d (by omega) hB hn hm hp hi.le hi'.le]
    exact descend (K-i) M N b a (b-v) (a-u) (K-g) d
      (by unfold rank; rw [if_pos hflip, if_neg (show ¬ K < 2*(K-g) by omega), add_comm M N]
          split_ifs <;> omega) (by omega) (by omega)
      hm hn (by omega) (by omega) hb ha (by linear_combination -hv)
      (by linear_combination -hu) (by omega) (by omega)
      (by intro h h'; have := hf h (by omega); omega)
      (by linarith) (by linarith) (swapR _ _ hr)
  by_cases hzero : g = 0
  · have hb0 : b = 0 := by rw [hzero, mul_zero] at hg₁; omega
    have hv0 : v = 0 := by
      apply (mul_left_injective₀ hp.ne')
      change v*K = 0*K
      rw [hv, hb0, zero_mul, zero_mul]
    rw [hb0, hv0, cancel G hg K B D hd _ _ _ _ _ _ (by omega) (by omega)]
  -- At g=1 prefer smaller b, breaking ties by smaller total.
  -- Away from this wall prefer the smaller total.
  by_cases hrfl : (g = 1 ∧ K < 2*b) ∨
      ((2 ≤ g ∨ 2*b = K) ∧ K*K < 2*(a+b))
  · rw [reflectD G hg K B D hd i N M a b u v d (by omega), hw,
      show K*(K-g) = K*K-K*g by ring]
    have h1 : g = 1 → K*g = K := by intro h; rw [h, mul_one]
    have hgk1 : g ≠ 1 ∨ K*g = K := or_iff_not_imp_left.mpr (fun h => h1 (by omega))
    exact descend i N M (K*K-K*g-a) (K*g-b) (i*(K-g)-u) (i*g-v) g (N*M-d)
      (by unfold rank; rw [if_pos hrfl, if_neg (show ¬(g = 1 ∧ K < 2*(K*g-b) ∨
           (2 ≤ g ∨ 2*(K*g-b) = K) ∧ K*K < 2*(K*K-K*g-a+(K*g-b))) by omega)]; omega)
      hi hi' hn hm hB hw (by omega) (by omega)
      (by linear_combination -hu) (by linear_combination -hv)
      (by omega) (by omega) (by intro h h'; have := hf h h'; omega)
      (by omega) (by omega) (revR a b g hr)
  obtain ⟨hu₀,hu₁⟩ := scales hp hi hi' ha hu
  obtain ⟨hv₀,hv₁⟩ := scales hp hi hi' hb hv
  by_cases hshort : N+i < K
  · exact short G hg K B D hd i N M a b u v d hn hm hi hi' hshort (by omega)
      hv₀ (by rw [hw]; exact scaleGap hp hi hv hg₁)
  by_cases hshort' : M < i
  · rw [flip G hg K B D hd i N M a b u v d (by omega) hB hn hm hp hi.le hi'.le]
    exact short G hg K B D hd (K-i) M N b a (b-v) (a-u) d hm hn (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (scaleGap (b:=a) hp (by omega) (by linear_combination -hu) (by rw [show M-N+(K-i) = K-g by omega]; linarith))
  by_cases hL : K ≤ a ∧ b+K ≤ K*g
  · rw [decN G hg K B D hd i N M a b u v d (by omega)]
    exact add_nonneg
      (descend i (N-1) M a b u v (g-1) d (by apply shorter <;> omega) hi hi' (by omega) hm (by omega)
        (by omega) ha hb hu hv hl ht hf (by linarith) (by linarith) hr)
      (descend i N (M-1) (a-K) (b+K) (u-i) (v+i) (g+1) (d-N) (by apply shorter <;> omega) hi hi'
        hn (by omega) (by omega) (by omega) (by omega) (by omega)
        (by linear_combination hu) (by linear_combination hv) (by omega) (by omega)
        (by intro h h'; have := hf h h'; omega) (by linarith) (by linarith) (stepR a b hr))
  by_cases hR : K ≤ b ∧ a+K ≤ K*K-K*g
  · rw [decM G hg K B D hd i N M a b u v d (by omega)]
    exact add_nonneg
      (descend i N (M-1) a b u v (g+1) d (by apply shorter <;> omega) hi hi' hn (by omega) (by omega)
        (by omega) ha hb hu hv hl ht hf (by linarith) (by linarith) hr)
      (descend i (N-1) M (a+K) (b-K) (u+i) (v-i) (g-1) (d-M) (by apply shorter <;> omega) hi hi'
        (by omega) hm (by omega) (by omega) (by omega) (by omega)
        (by linear_combination hu) (by linear_combination hv) (by omega) (by omega)
        (by intro h h'; have := hf h h'; omega) (by linarith) (by linarith)
        (swapR _ _ (stepR _ _ (swapR _ _ hr))))
  by_cases hone : g = 1
  · have hkg : K*g = K := by rw [hone, mul_one]
    by_cases hc : 2*b = K ∧ 2*(a+b) = K*K
    · exact half G hg K B D hd a b hk (by linarith) hc.1 i N M u v d
        hi.le hi'.le hn hm hB (by omega)
        (by apply mul_left_injective₀ hp.ne'
            linear_combination 2 * hu + i * hc.2 - i * hc.1)
        (by apply mul_left_injective₀ hp.ne'
            linear_combination 2 * hv + i * hc.1)
    exact res i N M a b u v g d hi hi' hn hm hB hw ha hb hu hv hl ht hf hg₁ hg₂ hr
      (by omega) (by omega) (Or.inl (by omega))
  have hga : 2*K ≤ K*g := by nlinarith only [show 2 ≤ g by omega, hp]
  have hgb : 2*(K*g) ≤ K*K := by nlinarith only [hflip, hp]
  have hsq : 4*K ≤ K*K := by nlinarith only [hk]
  exact res i N M a b u v g d hi hi' hn hm hB hw ha hb hu hv hl ht hf hg₁ hg₂ hr
    (by omega) (by omega) (Or.inr (by omega))

end Identities

-- Transfer from the signed integral-degree model to the actual Lean statement.
set_option maxHeartbeats 800000 in
private lemma applyDescent (k : ℕ) (hk : 4 ≤ k)
    (R : ℤ → ℤ → Prop)
    (sw : ∀ a b, R a b → R b a)
    (st : ∀ a b, R a b → R (a-k) (b+k))
    (rv : ∀ a b g : ℤ, R a b → R ((k:ℤ)*k-k*g-a) (k*g-b))
    (leaf : ∀ i N M a b u v : ℕ, 0 < i → i < k → k ≤ N+i → i ≤ M →
      u*k = a*i → v*k = b*i → k ≤ a+b → a+b ≤ k*(k-1) →
      (k = 4 → i = 2 → k < a+b ∧ a+b < k*(k-1)) → R a b →
      (N+i = M+1 ∧ 0 < b ∧ 2*b ≤ k ∧ (2*b = k → 2*(a+b) < k*k) ∨
       M+2 ≤ N+i ∧ 2*(N+i) ≤ k+2*M ∧ 0 < a ∧ a < k ∧ 0 < b ∧ b < k) →
      ∀ d, 0 ≤ (borweinSum k i N M a b u v).coeff d)
    (i₀ N₀ M₀ a₀ b₀ u₀ v₀ : ℕ) (hi₀ : 0 < i₀) (hi₁ : i₀ < k)
    (hu₀ : u₀*k = a₀*i₀) (hv₀ : v₀*k = b₀*i₀)
    (hl₀ : k ≤ a₀+b₀) (ht₀ : a₀+b₀ ≤ k*(k-1))
    (hf₀ : k = 4 → i₀ = 2 → k < a₀+b₀ ∧ a₀+b₀ < k*(k-1))
    (hg₁ : (b₀:ℤ) ≤ k*((N₀:ℤ)-M₀+i₀))
    (hg₂ : (k:ℤ)*((N₀:ℤ)-M₀+i₀)+a₀ ≤ (k:ℤ)^2)
    (hr₀ : R a₀ b₀) (d₀ : ℕ) :
    0 ≤ (borweinSum k i₀ N₀ M₀ a₀ b₀ u₀ v₀).coeff d₀ := by
  let G := fun L r d : ℤ => if d < 0 then (0:ℤ) else (gaussianAt L.toNat r).coeff d.toNat
  let B : ℤ := N₀ + (M₀:ℤ) + 1
  let D := fun i N M a b u v d : ℤ =>
    ∑ j ∈ Finset.Icc (-B) B,
      (G (M+N) (M-k*j) (d-j*((a+b)*j+b-(u+v))) -
       G (M+N) (M-k*j-i) (d-((a+b)*j^2+(b+(u+v))*j+v)))
  have hp : 0 < (k:ℤ) := by omega
  have bound : (k:ℤ)*k-k = ((k*(k-1):ℕ):ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have br := bridge G (fun _ _ _ => rfl) k B D (fun _ _ _ _ _ _ _ _ => rfl)
  have heq := br i₀ N₀ M₀ a₀ b₀ u₀ v₀ d₀ hp (by omega) (by omega)
    (by omega) (by omega) (by unfold B; omega) (by omega) (by omega)
    (scales (i:=(i₀:ℤ)) hp (by omega) (by omega) (by omega) (by exact_mod_cast hu₀)).2
    (scales (i:=(i₀:ℤ)) hp (by omega) (by omega) (by omega) (by exact_mod_cast hv₀)).2
  simp only [Int.toNat_natCast,
    if_neg (not_lt_of_ge (Int.natCast_nonneg d₀))] at heq
  rw [← heq]
  refine descend G (fun _ _ _ => rfl) k B D (fun _ _ _ _ _ _ _ _ => rfl)
    R (by omega) sw st rv ?_ i₀ N₀ M₀ a₀ b₀ u₀ v₀ ((N₀:ℤ)-M₀+i₀) d₀
    (by omega) (by omega) (by omega) (by omega) (by unfold B; omega) rfl
    (by omega) (by omega) (by exact_mod_cast hu₀) (by exact_mod_cast hv₀)
    (by omega) (by omega) (by intro h t; have := hf₀ (by omega) (by omega); omega)
    hg₁ (by rw [sq] at hg₂; omega) hr₀
  intro i N M a b u v g d hi hi' hn hm hB hw ha hb hu hv hl ht hf _ _ hr hs hs' hc
  obtain ⟨hu',hua⟩ := scales hp hi hi' ha hu
  obtain ⟨hv',hvb⟩ := scales hp hi hi' hb hv
  rw [br i N M a b u v d hp hi hi' hn hm hB hu' hv' hua hvb]
  split
  · exact le_rfl
  rw [Int.toNat_natCast]
  have hui : u.toNat*k = a.toNat*i.toNat := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg hu', Int.toNat_of_nonneg ha,
      Int.toNat_of_nonneg hi.le] using hu
  have hvi : v.toNat*k = b.toNat*i.toNat := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_mul, Int.toNat_of_nonneg hv', Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hi.le] using hv
  have hkk : ((k*k:ℕ):ℤ) = (k:ℤ)*k := by push_cast; rfl
  exact leaf _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    hui hvi (by omega) (by omega)
    (by intro h t; have := hf (by omega) (by omega); omega)
    (by rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]; exact hr)
    (by omega) _

/-- Two unconditional families, for all rectangle sizes. These include the
integer parameters of Corollary 1.2 in the range of the present reduction,
and α+β=K/2 with 2β integral, at every admissible gap. -/
theorem integral_or_centered (K i N M a b u v : ℕ) (hk : 4 ≤ K) (hi : 0 < i) (hi' : i < K)
    (hu : u*K = a*i) (hv : v*K = b*i) (hl : K ≤ a+b) (ht : a+b ≤ K*(K-1))
    (hf : K = 4 → i = 2 → K < a+b ∧ a+b < K*(K-1))
    (hg₁ : (b:ℤ) ≤ K*((N:ℤ)-M+i)) (hg₂ : (K:ℤ)*((N:ℤ)-M+i)+a ≤ (K:ℤ)^2)
    (h : (K ∣ a ∧ K ∣ b) ∨ (2*(a+b) = K*K ∧ K ∣ 2*b)) (d : ℕ) :
    0 ≤ (borweinSum K i N M a b u v).coeff d := by
  refine applyDescent K hk (fun x y => ((K:ℤ) ∣ x ∧ (K:ℤ) ∣ y) ∨
    (2*(x+y) = (K:ℤ)*K ∧ (K:ℤ) ∣ 2*y)) ?_ ?_ ?_ ?_ i N M a b u v hi hi' hu hv
    hl ht hf hg₁ hg₂ ?_ d
  · rintro x y (⟨hx,hy⟩|⟨he,z,hz⟩)
    · exact Or.inl ⟨hy,hx⟩
    · exact Or.inr ⟨by omega, K-z, by rw [mul_sub]; omega⟩
  · rintro x y (⟨hx,hy⟩|⟨he,z,hz⟩)
    · exact Or.inl ⟨dvd_sub hx (dvd_refl _), dvd_add hy (dvd_refl _)⟩
    · exact Or.inr ⟨by omega, z+2, by linear_combination hz⟩
  · rintro x y g (⟨hx,hy⟩|⟨he,z,hz⟩)
    · exact Or.inl ⟨dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) hx,
        dvd_sub (dvd_mul_right _ _) hy⟩
    · exact Or.inr ⟨by omega, 2*g-z, by linear_combination -hz⟩
  · intro i' N' M' x y u' v' _ _ _ _ _ _ _ _ _ hR hc
    have hy : 0 < (y:ℤ) := by omega
    have hy' : (y:ℤ) < K := by omega
    rcases hR with ⟨_,hdiv⟩|⟨he,hdiv⟩
    · have := Int.le_of_dvd hy hdiv
      omega
    · have := Int.le_of_dvd (by omega : 0 < 2*(y:ℤ)) hdiv
      have hkk : ((K*K:ℕ):ℤ) = (K:ℤ)*K := by push_cast; rfl
      have hsq : 4*(K:ℤ) ≤ (K:ℤ)*K := by nlinarith only [show (4:ℤ) ≤ K by omega]
      omega
  · exact_mod_cast h

theorem main : H1 → H2 → OMA.R_arxiv_2402_15886_R1_H2_R1.H2 := by
  intro wall interior K i N M a b u v hk hi hi' _ _ _ hu hv hl ht hf gap hg₁ hg₂ d
  by_cases h : (K ∣ a ∧ K ∣ b) ∨ (2*(a+b) = K*K ∧ K ∣ 2*b)
  · exact integral_or_centered K i N M a b u v hk hi hi' hu hv hl ht hf hg₁ hg₂ h d
  refine applyDescent K hk (fun _ _ => True) (by simp) (by simp) (by simp) ?_
    i N M a b u v hi hi' hu hv hl ht hf hg₁ hg₂ trivial d
  intro j n m x y p q hj hj' hn hm hp hq low high strict _ hc
  rcases hc with ⟨he,hy,hy',hne⟩ | ⟨he,he',hx,hx',hy,hy'⟩
  · exact wall K j n m x y p q hk hj hj' hn hm he hp hq low high strict hy hy' hne
  · exact interior K j n m x y p q hk hj hj' hn hm he he' hp hq low
      (fun h1 h2 => (strict h1 h2).1) hx hx' hy hy'

end OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1
