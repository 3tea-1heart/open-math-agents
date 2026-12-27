import OMAStatements.S_oeis_a094405

-- Reduction oeis-a094405.R2 of A094405: a(1) = 1; a(n) = (sum of previous terms) mod n.
-- Credit: @dchaplinsky
/-!
For the total S before term n write S=q(n+1)+d, where q is the
quotient by n. The deviation d is the remainder minus q. Its
recurrence is d' = 2d - (n+2)(q'-q). See @ryanoberleitner7-alt,
note 2798991, for this recurrence and the periodicity question.
The proof below rules out any nonconstant periodic increment tail,
including the possibility of two slopes at opposite endpoints.
One-sided Morse–Hedlund turns separate low-complexity tests on
increases and decreases into periodicity of the increments.
-/

namespace OMA.R_oeis_a094405_R2

open Finset
open scoped Classical
open OMA.S_oeis_a094405

theorem slope {q d e : ℕ → ℤ} {P : ℕ} (hP : 0 < P) (N : ℤ)
    (hq : ∀ i, q (i+1) = q i + e i)
    (hd : ∀ i, d (i+1) = 2*d i - (N+i+2)*e i)
    (he : ∀ i, e (i+P) = e i)
    (hr : ∀ i, 0 ≤ d i + q i ∧ d i + q i < N+i) :
    ∃ c : ℤ, (∀ i, q (i+P) = q i + c) ∧
      (∀ i, d (i+P+P) - d (i+P) = d (i+P) - d i) ∧
      (∀ i, 0 ≤ d (i+P)-d i+c ∧ d (i+P)-d i+c ≤ P) := by
  let c := q P - q 0
  have qc (i : ℕ) : q (i+P) = q i + c := by
    induction i with
    | zero => simp [c]
    | succ i ih =>
      rw [show i+1+P = i+P+1 by omega, hq (i+P), hq i, he, ih]
      ring
  let u (i : ℕ) := d (i+P+P) - d (i+P) - (d (i+P) - d i)
  have step (i : ℕ) : u (i+1) = 2*u i := by
    unfold u
    rw [show i+1+P = i+P+1 by omega, show i+P+1+P = i+P+P+1 by omega,
      hd (i+P+P), hd (i+P), hd i, he (i+P), he i]
    push_cast
    ring
  have van (i : ℕ) : d (i+P+P) - d (i+P) = d (i+P) - d i := by
    apply sub_eq_zero.mp
    change u i = 0
    by_contra hn
    have low (k : ℕ) :
        4 + 4*(k:ℤ) ≤ u (i+2+k) ∨ u (i+2+k) ≤ -(4 + 4*(k:ℤ)) := by
      induction k with
      | zero => rw [Nat.add_zero, step (i+1), step i]; omega
      | succ k ih => rw [← Nat.add_assoc, step]; omega
    let k := (N+i+2*P+3).toNat
    let j := i+2+k
    have h : 4 + 4*(k:ℤ) ≤ u j ∨ u j ≤ -(4 + 4*(k:ℤ)) := low k
    unfold u at h
    have h₀ := hr j
    have h₁ := hr (j+P)
    have h₂ := hr (j+P+P)
    rw [qc j] at h₁
    rw [qc (j+P), qc j] at h₂
    omega
  refine ⟨c, qc, van, ?_⟩
  let s (i : ℕ) := d (i+P)-d i+c
  have period (i : ℕ) : s (i+P) = s i := by
    unfold s
    rw [van]
  intro i
  change 0 ≤ s i ∧ s i ≤ P
  have affine (k : ℕ) : s (i+k*P) = s i ∧
      d (i+k*P) + q (i+k*P) = d i + q i + (k:ℤ)*s i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, period, ih.1, qc (i+k*P), Nat.cast_succ,
        add_mul, one_mul]
      have diff : d (i+k*P+P) - d (i+k*P) + c = s i := ih.1
      omega
  let k := (N+i+1).toNat
  have r := hr (i+k*P)
  rw [(affine k).2] at r
  push_cast at r
  have base := hr i
  constructor
  · by_contra! h
    have z := mul_le_mul_of_nonneg_left (show s i ≤ -1 by omega) (Int.natCast_nonneg k)
    rw [mul_neg_one] at z
    omega
  · by_contra! h
    have z := mul_le_mul_of_nonneg_left (show (P:ℤ)+1 ≤ s i by omega) (Int.natCast_nonneg k)
    rw [mul_add, mul_one] at z
    omega

theorem min_return {P : ℕ} (hP : 0 < P) (a : ℕ → ℤ) (ha : ∀ i, a (i+P) = a i)
    (hd : ∀ i, (P:ℤ) ∣ a (i+1) - 2*a i) (hn : ¬ (P:ℤ) ∣ a 0) :
    ∃ r : ℕ, 0 < r ∧ (∀ i, (P:ℤ) ∣ a (i+r)-a i) ∧
      (∀ i, 0 < i → i < r → ¬ (P:ℤ) ∣ a i - a 0) ∧
      ((P:ℤ) ∣ ((2:ℤ)^r-1)*a 0) ∧ ¬ (P:ℤ) ∣ (r:ℤ)*a 0 := by
  have advance (i k : ℕ) : (2:ℤ)^k * a i ≡ a (i+k) [ZMOD (P:ℤ)] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      exact (ih.mul_left 2).trans (Int.modEq_of_dvd (hd (i+k)))
  have init (k : ℕ) : (2:ℤ)^k * a 0 ≡ a k [ZMOD (P:ℤ)] := by
    simpa using advance 0 k
  have propagate (i j : ℕ) (h : a i ≡ a j [ZMOD (P:ℤ)]) (t : ℕ) :
      a (i+t) ≡ a (j+t) [ZMOD (P:ℤ)] :=
    (advance i t).symm.trans ((h.mul_left _).trans (advance j t))
  have existsR : ∃ r : ℕ, 0 < r ∧ a 0 ≡ a r [ZMOD (P:ℤ)] :=
    ⟨P, hP, by simp [show a P = a 0 by simpa using ha 0]⟩
  let r := Nat.find existsR
  obtain ⟨hr, hret⟩ : 0 < r ∧ a 0 ≡ a r [ZMOD (P:ℤ)] := Nat.find_spec existsR
  have per (i : ℕ) : a i ≡ a (i+r) [ZMOD (P:ℤ)] := by
    simpa only [zero_add, Nat.add_comm r] using propagate 0 r hret i
  have first (i : ℕ) (hi : 0 < i) (lt : i < r) : ¬ (P:ℤ) ∣ a i - a 0 :=
    fun d => Nat.find_min existsR lt ⟨hi, Int.modEq_of_dvd d⟩
  refine ⟨r, hr, fun i => (per i).dvd, first, ?_, ?_⟩
  · rw [sub_mul, one_mul]
    exact (hret.trans (init r).symm).dvd
  -- If r annihilates a 0, each residue in the cycle has a coefficient
  -- in Fin r. Minimality forces all these coefficients to be distinct.
  intro ann
  let f (i : Fin r) : Fin r := ⟨2^i.val % r, Nat.mod_lt _ hr⟩
  have repr (i : Fin r) : ((f i).val:ℤ) * a 0 ≡ a i.val [ZMOD (P:ℤ)] := by
    refine Int.ModEq.trans ?_ (init i.val)
    have div : ((f i).val:ℤ) + (r:ℤ) * ((2^i.val / r : ℕ):ℤ) = (2:ℤ)^i.val := by
      have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (2^i.val) r)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
      exact e
    rw [Int.modEq_iff_dvd, ← sub_mul, ← div, add_sub_cancel_left, mul_right_comm]
    exact dvd_mul_of_dvd_left ann _
  have distinct (i j : Fin r) (lt : i < j) (eq : f i = f j) : False := by
    have hi := repr i
    rw [eq] at hi
    have e := propagate i.val j.val (hi.symm.trans (repr j)) (r-i.val)
    rw [Nat.add_sub_of_le i.isLt.le, show j.val+(r-i.val) = j.val-i.val+r by omega] at e
    exact first (j.val-i.val) (by omega) (by omega)
      ((hret.trans e).trans (per _).symm).dvd
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (distinct i j lt e).elim
    · exact eq
    · exact (distinct j i gt e.symm).elim
  -- Coefficient zero would then occur, forcing zero at the return.
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0,hr⟩
  have e := repr i
  rw [hi] at e
  have hz : (P:ℤ) ∣ a i.val := e.dvd_iff.mp (by simp)
  have last := (advance i.val (r-i.val)).dvd_iff.mp (dvd_mul_of_dvd_right hz _)
  rw [Nat.add_sub_of_le i.isLt.le] at last
  exact hn (hret.dvd_iff.mpr last)

/-- A nonzero initial value would force drift larger than the entire
allowed variation of the correction term in two periods. -/
theorem gap_zero {P r : ℕ} (hP : 0 < P) (hr : 0 < r) (V B : ℕ → ℤ)
    (hv : ∀ i, V (i+P) = V i) (hb : ∀ i, 0 ≤ B i ∧ B i ≤ P)
    (hs : ∀ i, V (i+1) = (2:ℤ)^r * V i - (B (i+2)-B (i+1)))
    (hm : (P:ℤ) ∣ ((2:ℤ)^r-1)*V 0) : V 0 = 0 := by
  have upper (W C : ℕ → ℤ)
      (per : ∀ i, W (i+P) = W i) (box : ∀ i, 0 ≤ C i ∧ C i ≤ P)
      (step : ∀ i, W (i+1) = (2:ℤ)^r * W i - (C (i+2)-C (i+1)))
      (div : (P:ℤ) ∣ ((2:ℤ)^r-1)*W 0) : W 0 ≤ 0 := by
    by_contra! pos
    have factor : 0 < (2:ℤ)^r - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) hr.ne')
    have first := Int.le_of_dvd (mul_pos factor pos) div
    have grow (i : ℕ) :
        W 0 ≤ W i ∧ W 0 + C 1 + (i:ℤ)*P ≤ W i + C (i+1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have low := first.trans (mul_le_mul_of_nonneg_left ih.1 factor.le)
        have gain : W i + C (i+1) + P ≤ W (i+1) + C (i+2) := by
          rw [step]
          linarith only [low]
        constructor
        · linarith only [ih.1, gain, (box (i+1)).1, (box (i+2)).2]
        · rw [Nat.cast_succ, add_mul, one_mul]
          linarith only [ih.2, gain]
    have twice := (grow (P+P)).2
    have once : W P = W 0 := by simpa using per 0
    rw [per P, once] at twice
    have big : (P:ℤ) < ((P+P:ℕ):ℤ)*P :=
      lt_mul_of_one_lt_left (by omega) (by omega)
    linarith only [twice, big, (box 1).1, (box (P+P+1)).2]
  refine le_antisymm (upper V B hv hb hs hm) (neg_nonpos.mp ?_)
  refine upper (fun i => -V i) (fun i => (P:ℤ)-B i) ?_ ?_ ?_ ?_
  · intro i
    exact congrArg Neg.neg (hv i)
  · intro i
    have := hb i
    omega
  · intro i
    rw [hs i]
    ring
  · rw [mul_neg]
    exact dvd_neg.mpr hm

private theorem period_mul {P : ℕ} (a : ℕ → ℤ) (hp : ∀ i, a (i+P)=a i)
    (i j : ℕ) : a (i+j*P)=a i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,hp,ih]

/-- At the origin, the slope is at one endpoint of the allowed interval,
or else neither endpoint occurs. The intercept of the progression at
each index removes the possible ambiguity between the two endpoints. -/
theorem intercept {P : ℕ} (hP : 0 < P) (c N : ℤ) (a F : ℕ → ℤ)
    (ha : ∀ i, a (i+P) = a i) (hf : ∀ i, F (i+P) = F i)
    (hd : ∀ i, (P:ℤ) ∣ a (i+1) - 2*a i)
    (he : ∀ i, F (i+1) = 2*F i - a (i+1))
    (hm : ∀ i, (P:ℤ) ∣ F i + (N+i)*a i)
    (hb : ∀ i, 0 ≤ a i+c ∧ a i+c ≤ P)
    (ho : ∀ i, a i+c=0 ∨ a i+c=P → (P:ℤ) ∣ a i-a 0) :
    (P:ℤ) ∣ a 0 := by
  by_contra hn
  obtain ⟨r,hr,ret,first,fac,fail⟩ := min_return hP a ha hd hn
  have shift (i j : ℕ) : (P:ℤ) ∣ a (i+j*r)-a i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← sub_add_sub_cancel _ (a (i+j*r)) (a i)]
      exact dvd_add (ret _) ih
  have same (k j : ℕ) (lo : 0 < j) (hi : j < r) :
      a (k*r+j+r) = a (k*r+j) := by
    have nd : ¬ (P:ℤ) ∣ a (k*r+j)-a 0 := by
      intro bad
      apply first j lo hi
      have h := shift j k
      rw [Nat.add_comm] at h
      simpa only [sub_sub_sub_cancel_left] using dvd_sub bad h
    have inner : 0 < a (k*r+j)+c ∧ a (k*r+j)+c < P := by
      have ne : ¬ (a (k*r+j)+c=0 ∨ a (k*r+j)+c=P) := fun h => nd (ho _ h)
      have := hb (k*r+j)
      omega
    obtain ⟨z,hz⟩ := ret (k*r+j)
    have := hb (k*r+j+r)
    rcases lt_trichotomy z 0 with l|l|l
    · have h := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg P)
      omega
    · rw [l,mul_zero] at hz
      exact sub_eq_zero.mp hz
    · have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ z by omega) (Int.natCast_nonneg P)
      omega
  let V (i : ℕ) := F (i+r)-F i
  have vstep (i : ℕ) : V (i+1)=2*V i-(a (i+1+r)-a (i+1)) := by
    unfold V
    rw [show i+1+r=i+r+1 by omega,he (i+r),he i]
    ring
  have within (k j : ℕ) (hj : j < r) : V (k*r+j) = (2:ℤ)^j * V (k*r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,vstep,Nat.add_assoc (k*r) j 1,same k (j+1) (by omega) hj,ih (by omega),pow_succ]
      ring
  let W (k : ℕ) := V (k*r)
  let B (k : ℕ) := a (k*r)+c
  have repeatW (i : ℕ) : W (i+P) = W i := by
    unfold W V
    rw [Nat.add_mul, Nat.mul_comm P, show i*r+r*P+r=i*r+r+r*P by omega,
      period_mul F hf,period_mul F hf]
  have change (i : ℕ) : W (i+1) = 2^r * W i - (B (i+2)-B (i+1)) := by
    have idx : i*r+(r-1)+1=(i+1)*r := by rw [Nat.succ_mul];omega
    have h := vstep (i*r+(r-1))
    rw [within i (r-1) (by omega),idx,←Nat.succ_mul] at h
    have pow : (2:ℤ)^r = 2^(r-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
    unfold W B
    rw [h,pow]
    ring
  have rem : (P:ℤ) ∣ W 0 + (r:ℤ)*a 0 := by
    unfold W V
    simp only [zero_mul,zero_add]
    have d := dvd_sub (dvd_sub (hm r) (hm 0)) (dvd_mul_of_dvd_right (ret 0) (N+r))
    simp only [zero_add,Nat.cast_zero,add_zero] at d
    rw [show F r - F 0 + (r:ℤ)*a 0 = (F r+(N+r)*a r-(F 0+N*a 0))-(N+r)*(a r-a 0) by ring]
    exact d
  have mult : (P:ℤ) ∣ ((2:ℤ)^r-1)*W 0 := by
    have h := dvd_sub (dvd_mul_of_dvd_right rem ((2:ℤ)^r-1)) (dvd_mul_of_dvd_right fac (r:ℤ))
    rw [show ((2:ℤ)^r-1)*W 0 = (2^r-1)*(W 0+(r:ℤ)*a 0)-(r:ℤ)*((2^r-1)*a 0) by ring]
    exact h
  have h := gap_zero hP hr W B repeatW (fun i => hb _) change mult
  rw [h,zero_add] at rem
  exact fail rem

theorem no_drift {P : ℕ} (hP : 0 < P) (c : ℤ) (a e q : ℕ → ℤ)
    (ha : ∀ i, a (i+P)=a i)
    (hd : ∀ i, a (i+1)=2*a i-(P:ℤ)*e i)
    (hb : ∀ i, 0 ≤ a i+c ∧ a i+c ≤ P)
    (hm : ∀ i, (P:ℤ) ∣ a i)
    (hq : ∀ i, q (i+1) = q i + e i)
    (hc : ∀ i, q (i+P) = q i + c) : c = 0 := by
  have tele (k : ℕ) :
      ∑ i ∈ range k, a i = a k - a 0 + (P:ℤ)*(q k - q 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, hd, hq]
      ring
  have total : ∑ i ∈ range P, a i = (P:ℤ)*c := by
    have h₁ := ha 0
    have h₂ := hc 0
    rw [zero_add] at h₁ h₂
    rw [tele, h₁, h₂]
    ring
  have pos : 0 < (P:ℤ) := by omega
  have lo : -c ≤ c := by
    apply le_of_mul_le_mul_left _ pos
    calc
      (P:ℤ)*(-c) = ∑ _i ∈ range P, -c := by simp
      _ ≤ ∑ i ∈ range P, a i := sum_le_sum (fun i _ => by have := hb i; omega)
      _ = _ := total
  have hi : c ≤ (P:ℤ) - c := by
    apply le_of_mul_le_mul_left _ pos
    calc
      (P:ℤ)*c = ∑ i ∈ range P, a i := total.symm
      _ ≤ ∑ _i ∈ range P, ((P:ℤ)-c) := sum_le_sum (fun i _ => by have := hb i; omega)
      _ = _ := by simp [mul_sub]
  by_contra hn
  have zero (i : ℕ) : a i = 0 := by
    have := hb i
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hm i) (by omega)
  rw [sum_eq_zero (fun i _ => zero i)] at total
  exact mul_ne_zero pos.ne' hn total.symm

/-- Every periodic increment sequence collapses to zero. The stronger
conclusion records the entire constant tail. -/
theorem rigidity {q d e : ℕ → ℤ} {P : ℕ} (hP : 0 < P) (N : ℤ)
    (hq : ∀ i, q (i+1) = q i + e i)
    (hd : ∀ i, d (i+1) = 2*d i - (N+i+2)*e i)
    (he : ∀ i, e (i+P) = e i)
    (hr : ∀ i, 0 ≤ d i + q i ∧ d i + q i < N+i) :
    ∀ i, e i = 0 ∧ q i = q 0 ∧ d i = 0 := by
  obtain ⟨c,hc,per,bd⟩ := slope hP N hq hd he hr
  let a (i : ℕ) := d (i+P)-d i
  have ha (i : ℕ) : a (i+P) = a i := per i
  have hb (i : ℕ) : 0 ≤ a i+c ∧ a i+c ≤ P := bd i
  have dif (i : ℕ) : a (i+1) = 2*a i-(P:ℤ)*e i := by
    unfold a
    rw [show i+1+P=i+P+1 by omega,hd (i+P),hd i,he,Nat.cast_add]
    ring
  have hm (i : ℕ) : (P:ℤ) ∣ a (i+1)-2*a i := by
    rw [dif]
    exact ⟨-e i, by ring⟩
  let F (i : ℕ) := (P:ℤ)*d i - (N+i+2)*a i
  have hf (i : ℕ) : F (i+P) = F i := by
    unfold F
    rw [ha,Nat.cast_add]
    unfold a
    ring
  have stepF (i : ℕ) : F (i+1)=2*F i-a (i+1) := by
    unfold F
    rw [hd,dif,Nat.cast_add,Nat.cast_one]
    ring
  obtain ⟨s,hs⟩ : ∃ s, ∀ i, a i+c=0 ∨ a i+c=P → (P:ℤ) ∣ a i - a s := by
    by_cases h : ∃ i, a i+c=0 ∨ a i+c=P
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,?_⟩
      intro j hj
      rcases hi with h|h <;> rcases hj with e|e
      · exact ⟨0,by omega⟩
      · exact ⟨1,by omega⟩
      · exact ⟨-1,by omega⟩
      · exact ⟨0,by omega⟩
    · exact ⟨0,fun j hj => False.elim (h ⟨j,hj⟩)⟩
  have start : (P:ℤ) ∣ a s := by
    have h := intercept hP c (N+s+2) (fun j => a (s+j)) (fun j => F (s+j))
      (fun i => by rw [← Nat.add_assoc,ha]) (fun i => by rw [← Nat.add_assoc,hf])
      (fun i => by rw [← Nat.add_assoc];exact hm _)
      (fun i => by rw [← Nat.add_assoc];exact stepF _)
      (fun i => by refine ⟨d (s+i),?_⟩;unfold F;rw [Nat.cast_add];ring)
      (fun i => hb _) (fun i => hs _)
    simpa using h
  have all (j : ℕ) : (P:ℤ) ∣ a j := by
    have aux (i : ℕ) (hi : s ≤ i) : (P:ℤ) ∣ a i := by
      induction i, hi using Nat.le_induction with
      | base => exact start
      | succ i _ ih =>
        rw [dif]
        exact dvd_sub (dvd_mul_of_dvd_right ih 2) (dvd_mul_right _ _)
    have h := aux (j+s*P) (by have := Nat.mul_le_mul_left s hP;omega)
    rwa [period_mul a ha] at h
  have cz := no_drift hP c a e q ha dif hb all hq hc
  subst c
  have az (i : ℕ) : a i=0 := by
    have hsum (k : ℕ) : ∑ j ∈ range k, a (i+j) =
        a (i+k)-a i + (P:ℤ)*(q (i+k)-q i) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,ih,← Nat.add_assoc,dif (i+k),hq (i+k)]
        ring
    have ht := hsum P
    rw [ha,hc,add_zero,sub_self,sub_self,mul_zero,add_zero] at ht
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => (show (0:ℤ) ≤ a (i+j) by
      have := hb (i+j); omega))).mp ht 0 (mem_range.mpr hP)
    simpa using h
  have ez (i : ℕ) : e i=0 := by
    have h := dif i
    rw [az,az,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by omega)
  have qc (i : ℕ) : q i = q 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hq,ez,ih,add_zero]
  intro i
  refine ⟨ez i,qc i,?_⟩
  have pow (k : ℕ) : d (i+k) = 2^k*d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,hd,ez,mul_zero,sub_zero,ih,pow_succ]
      ring
  have h := az i
  unfold a at h
  rw [pow,← sub_one_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by decide : (1:ℤ)<2) hP.ne')))

/-- One-sided Morse–Hedlund for Boolean words. -/
theorem low_complexity (b : ℕ → Bool) (k : ℕ)
    (h : (Set.range (fun i : ℕ => fun j : Fin k => b (i+j.val))).ncard ≤ k) :
    ∃ P N : ℕ, 0 < P ∧ ∀ i ≥ N, b (i+P) = b i := by
  induction k with
  | zero =>
    let B (i : ℕ) (j : Fin 0) := b (i+j.val)
    have ne : (Set.range B).ncard ≠ 0 := Set.ncard_ne_zero_of_mem (Set.mem_range_self 0)
    exact (ne (Nat.eq_zero_of_le_zero h)).elim
  | succ k ih =>
    let B (i : ℕ) (j : Fin (k+1)) := b (i+j.val)
    let cut (x : Fin (k+1) → Bool) (j : Fin k) := x j.castSucc
    change (Set.range B).ncard ≤ k+1 at h
    by_cases small : (cut '' Set.range B).ncard ≤ k
    · rw [← Set.range_comp] at small
      exact ih small
    -- Truncation now preserves the number of blocks. Thus a prefix has
    -- a unique extension, even when the prefix is empty.
    have unique : Set.InjOn cut (Set.range B) := by
      refine Set.injOn_of_ncard_image_eq ?_
      exact le_antisymm (Set.ncard_image_le) (h.trans (Nat.lt_of_not_ge small))
    have step (i j : ℕ) (e : B i = B j) : B (i+1) = B (j+1) := by
      apply unique (Set.mem_range_self _) (Set.mem_range_self _)
      funext t
      have et := congrFun e t.succ
      change b (i+(t.val+1)) = b (j+(t.val+1)) at et
      change b (i+1+t.val) = b (j+1+t.val)
      simpa only [Nat.add_assoc, Nat.add_comm 1] using et
    have collide : ∃ i j : ℕ, i < j ∧ B i = B j := by
      by_contra! hn
      apply not_injective_infinite_finite B
      intro i j e
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (hn i j lt e).elim
      · exact eq
      · exact (hn j i gt e.symm).elim
    obtain ⟨i,j,hij,he⟩ := collide
    have repeatB (t : ℕ) : B (i+t) = B (j+t) := by
      induction t with
      | zero => exact he
      | succ t ht => exact step _ _ ht
    refine ⟨j-i, i, by omega, ?_⟩
    intro l hl
    have eq := congrFun (repeatB (l-i)) 0
    change b (i+(l-i)+0) = b (j+(l-i)+0) at eq
    rw [show i+(l-i)+0=l by omega, show j+(l-i)+0=l+(j-i) by omega] at eq
    exact eq.symm

theorem signs (q : ℕ → ℕ) (M : ℕ)
    (h : ∀ i ≥ M, q (i+1) ≤ q i + 1 ∧ q i ≤ q (i+1) + 1)
    (u : ∃ P N : ℕ, 0 < P ∧ ∀ i ≥ N,
      decide (q (i+P) < q (i+P+1)) = decide (q i < q (i+1)))
    (v : ∃ P N : ℕ, 0 < P ∧ ∀ i ≥ N,
      decide (q (i+P+1) < q (i+P)) = decide (q (i+1) < q i)) :
    ∃ P N : ℕ, 0 < P ∧ 2 ≤ N ∧ ∀ i ≥ N,
      (q (i+P+1) : ℤ) - q (i+P) = (q (i+1) : ℤ) - q i := by
  have multiple (f : ℕ → Bool) (P N : ℕ) (per : ∀ i ≥ N, f (i+P) = f i)
      (i : ℕ) (hi : N ≤ i) (k : ℕ) : f (i+k*P) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, per (i+k*P) (by omega), ih]
  obtain ⟨P, A, p, up⟩ := u
  obtain ⟨Q, B, qpos, down⟩ := v
  refine ⟨P*Q, max 2 (max M (max A B)), Nat.mul_pos p qpos, le_max_left _ _, ?_⟩
  intro i hi
  have up' := multiple (fun j => decide (q j < q (j+1))) P A up i (by omega) Q
  have down' := multiple (fun j => decide (q (j+1) < q j)) Q B down i (by omega) P
  rw [Nat.mul_comm Q P] at up'
  have left := h i (by omega)
  have right := h (i+P*Q) (by omega)
  simp only [decide_eq_decide] at up' down'
  omega

/-- Beyond a fixed index the integer quotient changes by at most one per step. -/
theorem quotient_steps (s : ℕ → ℕ) (h : ∀ i ≥ 2, s (i+1) = s i + s i % i) :
    ∃ M : ℕ, ∀ i ≥ M, s (i+1) / (i+1) ≤ s i / i + 1 ∧ s i / i ≤ s (i+1) / (i+1) + 1 := by
  have bound (i : ℕ) (hi : 2 ≤ i) : s i + i ≤ s 2 + i*i := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      rw [h i hi]
      nlinarith only [ih, Nat.mod_lt (s i) (by omega : 0 < i), hi]
  refine ⟨max 2 (s 2), ?_⟩
  intro i hi
  have h2 : 2 ≤ i := by omega
  have hs : s i ≤ i*i := by have := bound i h2; omega
  have low := Nat.div_mul_le_self (s i) i
  have qi : s i / i ≤ i := Nat.le_of_mul_le_mul_right (low.trans hs) (by omega)
  have rem := Nat.mod_lt (s i) (by omega : 0 < i)
  have step := h i h2
  constructor
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).mpr
    nlinarith only [step, rem, Nat.mod_add_div (s i) i, Nat.zero_le (s i / i)]
  · have upper : s i / i * (i+1) < (s (i+1) / (i+1) + 1 + 1) * (i+1) := by
      nlinarith only [low, qi, step, Nat.zero_le (s i % i),
        Nat.mod_add_div (s (i+1)) (i+1), Nat.mod_lt (s (i+1)) (Nat.succ_pos i)]
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right upper)

/-- With constant remainders the sequence is affine. At large indices
the fixed offset is too small to change the quotient from the slope c. -/
theorem const_quotient (s : ℕ → ℕ) (h : ∀ i ≥ 2, s (i+1) = s i + s i % i)
    (c N : ℕ) (hN : 2 ≤ N) (hs : ∀ n ≥ N, s n % n = c) :
    ∃ M : ℕ, ∀ i ≥ M, s i / i = s M / M := by
  have affine (i : ℕ) (hi : N ≤ i) : s i + N*c = s N + i*c := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [h i (hN.trans hi), hs i hi, Nat.succ_mul]
      omega
  let M := N + s N + (N+1)*c + 1
  have value (i : ℕ) (hi : M ≤ i) : s i / i = c := by
    have big₁ : s N < i := by unfold M at hi; omega
    have big₂ : (N+1)*c < i := by unfold M at hi; omega
    have hn : N ≤ i := by unfold M at hi; omega
    have rem := Nat.mod_add_div (s i) i
    rw [hs i hn] at rem
    rcases lt_trichotomy (s i / i) c with lo | eq | gt
    · have hmul := Nat.mul_le_mul_left i (show s i / i + 1 ≤ c from lo)
      nlinarith only [affine i hn, rem, hmul, big₂, Nat.zero_le (s N)]
    · exact eq
    · have hmul := Nat.mul_le_mul_left i (show c + 1 ≤ s i / i from gt)
      nlinarith only [affine i hn, rem, hmul, big₁, Nat.zero_le ((N+1)*c)]
  exact ⟨M, fun i hi => (value i hi).trans (value M le_rfl).symm⟩

/-- If the quotient increments repeat from N, then every remainder from
N onwards already equals the quotient at N. -/
theorem periodic_lock (s : ℕ → ℕ) (h : ∀ i ≥ 2, s (i+1) = s i + s i % i)
    (P N : ℕ) (hP : 0 < P) (hN : 2 ≤ N)
    (he : ∀ i ≥ N, (s (i+P+1) / (i+P+1) : ℕ) - ((s (i+P) / (i+P) : ℕ) : ℤ)
      = (s (i+1) / (i+1) : ℕ) - ((s i / i : ℕ) : ℤ)) :
    ∀ n ≥ N, s n % n = s N / N := by
  let q (j : ℕ) : ℤ := (s (N+j) / (N+j) : ℕ)
  let d (j : ℕ) : ℤ := (s (N+j) % (N+j) : ℕ) - q j
  let e (j : ℕ) := q (j+1) - q j
  have pq (j : ℕ) : q (j+1) = q j + e j := by unfold e;ring
  have pe (j : ℕ) : e (j+P) = e j := by
    unfold e q
    simp only [← Nat.add_assoc]
    exact he (N+j) (by omega)
  have bd (j : ℕ) : 0 ≤ d j + q j ∧ d j + q j < (N:ℤ)+j := by
    unfold d
    rw [sub_add_cancel]
    refine ⟨by positivity,?_⟩
    exact_mod_cast Nat.mod_lt (s (N+j)) (by omega : 0 < N+j)
  have expr (j : ℕ) : (s (N+j) : ℤ) = ((N:ℤ)+j+1)*q j + d j := by
    have hm : (s (N+j) : ℤ) =
        (s (N+j) % (N+j) : ℕ) + ((N:ℤ)+j) * (s (N+j) / (N+j) : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (s (N+j)) (N+j)).symm
    rw [hm]
    unfold d q
    ring
  have pd (j : ℕ) : d (j+1) = 2*d j - ((N:ℤ)+j+2)*e j := by
    have st : (s (N+(j+1)) : ℤ) = (s (N+j) : ℤ) + (d j + q j) := by
      unfold d
      rw [sub_add_cancel,←Nat.add_assoc,h (N+j) (by omega),Nat.cast_add]
    rw [expr (j+1),expr j,Nat.cast_add,Nat.cast_one,pq] at st
    linear_combination st
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨_,eq,zero⟩ := rigidity hP N pq pd pe bd j
  unfold d at zero
  rw [eq,sub_eq_zero] at zero
  change ((s (N+j) % (N+j) : ℕ) : ℤ) = ((s N / N : ℕ) : ℤ) at zero
  exact_mod_cast zero

theorem tail_periodic (b : ℕ → Bool)
    (hyp : ∃ M k : ℕ, (Set.range (fun i : ℕ => fun j : Fin k => b (M+i+j.val))).ncard ≤ k) :
    ∃ P N : ℕ, 0 < P ∧ ∀ i ≥ N, b (i+P) = b i := by
  obtain ⟨M,k,h⟩ := hyp
  have t := low_complexity (fun j => b (M+j)) k (by simpa only [← Nat.add_assoc] using h)
  obtain ⟨P,N,hP,hN⟩ := t
  refine ⟨P,M+N,hP,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ i by omega)
  simpa only [← Nat.add_assoc] using hN j (by omega)

/-- For each seed, a tail of the indicator of increases has at most k
distinct blocks of length k, for some positive k. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let q (n : ℕ) := (step m (n-1)).2 / n
    ∃ M k : ℕ, 2 ≤ M ∧ 0 < k ∧
      (Set.range (fun i : ℕ => fun j : Fin k =>
        decide (q (M+i+j.val) < q (M+i+j.val+1)))).ncard ≤ k

/-- The same independent question for decreases. The tail and block
length may differ from those used for increases. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let q (n : ℕ) := (step m (n-1)).2 / n
    ∃ M k : ℕ, 2 ≤ M ∧ 0 < k ∧
      (Set.range (fun i : ℕ => fun j : Fin k =>
        decide (q (M+i+j.val+1) < q (M+i+j.val)))).ncard ≤ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094405.main := by
  intro up down m hm
  let s (n : ℕ) := (step m (n-1)).2
  let q (n : ℕ) := s n / n
  have recS (n : ℕ) (hn : 2 ≤ n) : s (n+1)=s n+s n%n := by
    obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
    rfl
  obtain ⟨M,hd⟩ := quotient_steps s recS
  obtain ⟨u,k,_,_,hu⟩ := up m hm
  obtain ⟨v,l,_,_,hv⟩ := down m hm
  have p := tail_periodic (fun i => decide (q i < q (i+1))) ⟨u,k,hu⟩
  have r := tail_periodic (fun i => decide (q (i+1) < q i)) ⟨v,l,hv⟩
  obtain ⟨P,N,hP,hN,h⟩ := signs q M hd p r
  refine ⟨q N,N,?_⟩
  intro n hn
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  exact periodic_lock s recS P N hP hN h _ hn

end OMA.R_oeis_a094405_R2
