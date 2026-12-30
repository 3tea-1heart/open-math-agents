import OMAReductions.R_oeis_a335898_R1

-- Reduction oeis-a335898.R1.H2.R1 of step oeis-a335898.R1.H2
-- Credit: @para1lel

-- Source: https://oeis.org/A335898
-- For a first occurrence of a sum, either the high bit comes from a
-- carry, or it is inherited from one summand. The two deletion tests
-- suffice for all nonzero binary suffixes. The first 20 values are
-- certified directly. Independently, every fixed power of a logarithm
-- is an eventual lower bound up to scaling (log_lower, finite_horizon).

namespace OMA.R_oeis_a335898_R1_H2_R1
open OMA.S_oeis_a335898 BookerAlkan

/-- Integer Bernoulli inequality in a form which does not divide by t. -/
lemma pow_error (s t : ℕ) (h : s ≤ t) (k : ℕ) :
    t^(k+1) ≤ t*s^k + k*(t-s)*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prod := Nat.mul_le_mul_left s ih
    have e : t-s+s = t := Nat.sub_add_cancel h
    have b := Nat.mul_le_mul_left (k*(t-s)*t^k) h
    rw [pow_succ] at prod
    rw [pow_succ,pow_succ,pow_succ]
    nlinarith only [prod,b,congrArg (fun z => t^k*t*z) e]

lemma retained (s t k : ℕ) (h : s ≤ t) (pos : 0 < t) (e : 2*k*(t-s) ≤ t) :
    t^k ≤ 2*s^k := by
  have l := pow_error s t h k
  rw [pow_succ] at l
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [l,Nat.mul_le_mul_right (t^k) e]

/-- Quantitative inverse to a small-power upper bound. -/
lemma child_lower (r C B t s i : ℕ) (hr : 1 < r)
    (big : 2^r*C ≤ B) (hb : 1 ≤ B)
    (exp : s*r + 1 ≤ t*(r-1)) (idx : B^t ≤ i+2)
    (ip : 2 ≤ i) (bound : (a i)^r ≤ C*i) : B^s ≤ i / a i := by
  have ai := (basic i).2.1 (by omega)
  rw [Nat.le_div_iff_mul_le ai]
  apply le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (by simp)
  have scale : B^t ≤ 2*i := by omega
  calc
    (B^s*a i)^r = B^(s*r)*(a i)^r := by rw [mul_pow,pow_mul]
    _ ≤ B^(s*r)*(C*i) := Nat.mul_le_mul_left _ bound
    _ ≤ i^r := by
      have l : 2^r * (B^(s*r)*C) ≤ (2*i)^(r-1) := by
        calc
          _ = B^(s*r)*(2^r*C) := by ring
          _ ≤ B^(s*r)*B := Nat.mul_le_mul_left _ big
          _ = B^(s*r+1) := (pow_succ _ _).symm
          _ ≤ B^(t*(r-1)) := Nat.pow_le_pow_right hb exp
          _ = (B^t)^(r-1) := pow_mul _ _ _
          _ ≤ _ := Nat.pow_le_pow_left scale _
      rw [mul_pow] at l
      have z : B^(s*r)*C ≤ i^(r-1) := by
        apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(r-1))
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.sub_le r 1))).trans l
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right i z).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])

/-- The sequence eventually exceeds every fixed power of a logarithm:
at all n ≥ B^t the output is at least t^k. -/
theorem log_lower (k : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ n t : ℕ, 0 < t → B^t ≤ n → t^k ≤ a n := by
  let r := 8*k
  have rbig : 1 < r := by unfold r; omega
  obtain ⟨C,_,bound⟩ := subpower r
  obtain ⟨N,hN⟩ := escapes (r^k)
  let B := 5+N+2^r*C
  have hb : 5 ≤ B := by unfold B; omega
  have bn : N ≤ B := by unfold B; omega
  have scale : 2^r*C ≤ B := by unfold B; omega
  refine ⟨B,by omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht idx
    have bl : B ≤ n :=
      (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < B by omega) ht :
        B ≤ B^t).trans idx
    by_cases tiny : t ≤ r
    · exact (Nat.pow_le_pow_left tiny k).trans (hN n (by omega))
    let j := t / r
    have l : j*r ≤ t := Nat.div_mul_le_self t r
    have u : t < (j+1)*r := by
      unfold j
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (Nat.lt_succ_self _)
    have c : 1 ≤ j := Nat.div_pos (by omega) (by omega)
    have e : 2*k*(j+1) ≤ t := by
      dsimp [r] at l
      nlinarith only [l,Nat.mul_le_mul_left k c]
    have z : j+1 < t := by nlinarith
    let s := t-(j+1)
    have sp : 0 < s := by unfold s; omega
    have ds : t-s = j+1 := by unfold s; omega
    have ex : s*r+1 ≤ t*(r-1) := by
      have eq : s+(j+1) = t := by omega
      rw [Nat.mul_sub_left_distrib,Nat.mul_one]
      have eq' : s*r + (j+1)*r = t*r := by rw [← add_mul,eq]
      omega
    have ch (i : ℕ) (lo : 2 ≤ i) (lt : i < n) (u : n ≤ i+2) :
        s^k ≤ a (i / a i) := by
      apply ih _ ((Nat.div_le_self _ _).trans_lt lt) s sp
      exact child_lower r C B t s i rbig scale (by omega) ex
        (by omega) lo (bound i (by omega))
    have est := retained s t k (by omega) ht (by rwa [ds])
    obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
    have ch₁ := ch (m+1) (by omega) (by omega) (by omega)
    have ch₂ := ch (m+2) (by omega) (by omega) (by omega)
    rw [recurrence]
    omega

/-- For each positive power k a common base works for all search targets.
One may take any positive exponent t for which v < t^k. -/
theorem finite_horizon (k : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ v t : ℕ, v < t^k →
      ((∃ n, 0 < n ∧ a n = v) ↔ ∃ n, 0 < n ∧ n < B^t ∧ a n = v) := by
  obtain ⟨B,hb,lb⟩ := log_lower k hk
  refine ⟨B,hb,?_⟩
  intro v t lt
  have pos : 0 < t := by
    by_contra! e
    rw [show t = 0 by omega,zero_pow (by omega : k ≠ 0)] at lt
    omega
  constructor
  · rintro ⟨n,p,rfl⟩
    exact ⟨n,p,lt_of_not_ge (fun h => lt.not_ge (lb n t pos h)),rfl⟩
  · rintro ⟨n,p,_,e⟩
    exact ⟨n,p,e⟩

/-- A violation of the index estimate at a large residue r would require
an output larger than r^d, for any prescribed fixed d. Even the first-hit
assumption is unnecessary for this exclusion. -/
theorem late_large (d : ℕ) (hd : 0 < d) :
    ∃ R : ℕ, ∀ n r : ℕ, R ≤ r → 2*5^r < 5*n → r^d < a n := by
  obtain ⟨B,hb,lb⟩ := log_lower (2*d) (by omega)
  refine ⟨(B+2)*B+1,?_⟩
  intro n r hr late
  let s := (r-1)/B
  have bp : 0 < B := by omega
  have le : B+2 ≤ s := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have lo : s*B ≤ r-1 := Nat.div_mul_le_self _ _
  have up : r-1 < (s+1)*B :=
    (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _)
  have rs : r < s^2 := by
    nlinarith only [up, show r-1+1=r by omega, Nat.mul_le_mul_left s le,le,hb]
  have sm : B^s ≤ n := by
    by_contra! l
    have power : B ≤ 5^B :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) B)
    have a1 : B^s*5 ≤ 5^r := by
      calc
        _ ≤ (5^B)^s*5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left power s)
        _ = 5^(s*B+1) := by rw [← pow_mul,mul_comm B s,pow_succ]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have g := lb n s (by omega) sm
  rw [pow_mul] at g
  exact (Nat.pow_lt_pow_left rs (by omega : d ≠ 0)).trans_le g

lemma store_digit (w t v i : ℕ) (hw : w < 128^t) (hv : v < 128)
    (hi : i ≤ t) :
    (w + 128^t*v) / 128^i % 128 =
      if i = t then v else w / 128^i % 128 := by
  by_cases e : i = t
  · subst i
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw,
      zero_add,Nat.mod_eq_of_lt hv,if_pos rfl]
  have dvd : 128^i*128 ∣ 128^t := Nat.pow_dvd_pow 128 (show i+1 ≤ t by omega)
  rw [if_neg e,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
    ← Nat.mod_mod_of_dvd (w+128^t*v) dvd, Nat.add_mul_mod_self_left,
    Nat.mod_mod_of_dvd _ dvd]

/-- The low digits are the prefix in chronological order, and the bit mask
records the positive values seen. The parent square bound keeps each
digit below the radix for the entire certificate. -/
lemma replay (N : ℕ) (hn : N ≤ 10000) :
  let run := fun s : ℕ × ℕ × ℕ =>
    let i := s.1 + 1
    let rd := fun k => s.2.1 / 128^k % 128
    let value := rd (i / rd i) + rd ((i+1) / rd (i+1))
    (s.1+1, s.2.1 + 128^(i+2)*value, s.2.2 ||| 2^value)
  let s := (run^[N] (0,128+128^2,2))
  s.1 = N ∧ s.2.1 < 128^(N+3) ∧
    (∀ j ≤ N+2, s.2.1 / 128^j % 128 = a j) ∧
    ∀ m, s.2.2.testBit m = true → ∃ n, 0 < n ∧ n ≤ N+2 ∧ a n = m := by
  intro run
  induction N with
  | zero =>
    refine ⟨rfl,by decide,?_,?_⟩
    · intro j hj
      interval_cases j <;> decide
    · intro m
      change (2:ℕ).testBit m = true → _
      rw [show (2:ℕ) = 2^1 from rfl,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro rfl
      exact ⟨1,by decide,by decide,rfl⟩
  | succ k ih =>
    let s := run^[k] (0,128+128^2,2)
    let w := s.2.1
    obtain ⟨idx,hw,read,bits⟩ := ih (by omega)
    change s.1 = k at idx
    change w < 128^(k+3) at hw
    have small : a (k+3) < 128 := by
      have := (sharp_square (k+3)).1
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have eq : run s = (k+1,w+128^(k+3)*a (k+3),s.2.2 ||| 2^a (k+3)) := by
      dsimp only [run]
      rw [idx,read (k+1) (by omega),read (k+2) le_rfl]
      rw [read _ ((Nat.div_le_self (k+1) _).trans (by omega)),
        read _ (Nat.div_le_self (k+2) _),recurrence,add_comm (a ((k+2) / _))]
    rw [Function.iterate_succ_apply',eq]
    refine ⟨rfl,?_,?_,?_⟩
    · change w + 128^(k+3)*a (k+3) < 128^(k+3+1)
      rw [pow_succ 128 (k+3)]
      have := Nat.mul_le_mul_left (128^(k+3)) (show a (k+3) ≤ 127 by omega)
      omega
    · intro j hj
      change (w+128^(k+3)*a (k+3)) / 128^j % 128 = _
      rw [store_digit _ _ _ _ hw small (by omega)]
      split
      next e => rw [e]
      next e => exact read j (by omega)
    · intro m
      change (s.2.2 ||| 2^a (k+3)).testBit m = true → _
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (h|e)
      · obtain ⟨n,hn,un,a'⟩ := bits _ h
        exact ⟨n,hn,by omega,a'⟩
      exact ⟨k+3,by omega,by omega,e⟩

lemma small_cert (N : ℕ) (hn : N ≤ 10000)
    (ok :
      let run := fun s : ℕ × ℕ × ℕ =>
        let i := s.1 + 1
        let rd := fun k => s.2.1 / 128^k % 128
        let value := rd (i / rd i) + rd ((i+1) / rd (i+1))
        (s.1+1, s.2.1 + 128^(i+2)*value, s.2.2 ||| 2^value)
      let z := (run^[N] (0,128+128^2,2)).2.2
      z % 2^21 = 2^21-2)
    (v : ℕ) (hv : 0 < v) (vb : v ≤ 20) : ∃ n, 0 < n ∧ n ≤ N+2 ∧ a n = v := by
  have bits : ∀ i : Fin 21, 0 < i.val → (2^21-2:ℕ).testBit i.val = true := by decide +kernel
  have hit : (2^21-2:ℕ).testBit v = true := bits ⟨v,by omega⟩ hv
  rw [← ok,Nat.testBit_mod_two_pow,Bool.and_eq_true] at hit
  exact (replay N hn).2.2.2 v hit.2

/-- The two child values individually have fewer bits. Only a carry
in their sum creates the new leading bit. -/
def H1 : Prop := ∀ i k : ℕ,
  let x := a ((i+2) / a (i+2))
  let y := a ((i+1) / a (i+1))
  x < 2^k → y < 2^k → 2^k+20 < x+y →
  (∀ j, 0 < j → j < i+3 → a j ≠ x+y) →
  ∃ m, 0 < m ∧ a m = x+y-2^k

/-- If the leading bit is inherited from one child, it suffices to
translate a sum in which the truncated child is itself known to occur.
The exact boundary max x y = 2^k needs no hypothesis. -/
def H2 : Prop := ∀ i k : ℕ,
  let x := a ((i+2) / a (i+2))
  let y := a ((i+1) / a (i+1))
  2^k < max x y → x+y < 2^(k+1) → 2^k+20 < x+y →
  (∀ j, 0 < j → j < i+3 → a j ≠ x+y) →
  (∃ m, 0 < m ∧ a m = max x y - 2^k) →
  ∃ n, 0 < n ∧ a n = (max x y - 2^k) + min x y

/-- Delete the leading bit at a first occurrence, using induction only
on the numerical value, not the index of the next witness. -/
lemma delete (hc : H1) (hi : H2)
    (v k : ℕ) (lo : 2^k+20 < v) (up : v < 2^(k+1))
    (seen : ∃ n, 0 < n ∧ a n = v)
    (smaller : ∀ u < v, (∃ n, 0 < n ∧ a n = u) →
      2^k < u → ∃ n, 0 < n ∧ a n = u-2^k) :
    ∃ n, 0 < n ∧ a n = v-2^k := by
  classical
  let n := Nat.find seen
  have first (j : ℕ) (hj : 0 < j) (jn : j < n) : a j ≠ v :=
    fun e => Nat.find_min seen jn ⟨hj,e⟩
  have e : a n = v := (Nat.find_spec seen).2
  have bv := (basic n).1
  obtain ⟨i,eq⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
  rw [eq,recurrence] at e
  rw [eq] at first
  let x := a ((i+2) / a (i+2))
  let y := a ((i+1) / a (i+1))
  change x+y = v at e
  have sx : ∃ j, 0 < j ∧ a j = x := ⟨_,child_pos (by omega : 0 < i+2),rfl⟩
  have sy : ∃ j, 0 < j ∧ a j = y := ⟨_,child_pos (by omega : 0 < i+1),rfl⟩
  have xp : 0 < x := (basic _).2.1 (child_pos (by omega : 0 < i+2))
  have yp : 0 < y := (basic _).2.1 (child_pos (by omega : 0 < i+1))
  subst v
  rcases lt_trichotomy (max x y) (2^k) with low|edge|high
  · exact hc i k (lt_of_le_of_lt (le_max_left _ _) low)
      (lt_of_le_of_lt (le_max_right _ _) low) lo first
  · rcases le_total x y with h|h
    · rwa [show x+y-2^k = x by omega]
    · rwa [show x+y-2^k = y by omega]
  have mx : ∃ j, 0 < j ∧ a j = max x y := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have trunc := smaller (max x y) (by omega) mx high
  rw [show x+y-2^k = max x y-2^k + min x y by omega]
  exact hi i k high up lo first trunc

theorem suffix (hc : H1) (hi : H2)
    (base : ∀ v : ℕ, 0 < v → v ≤ 20 → ∃ n, 0 < n ∧ a n = v)
    (v : ℕ) (seen : ∃ n, 0 < n ∧ a n = v) (k : ℕ) (nz : 0 < v % 2^k) :
    ∃ n, 0 < n ∧ a n = v % 2^k := by
  induction v using Nat.strong_induction_on generalizing k with
  | h v ih =>
    by_cases done : v < 2^k
    · rwa [Nat.mod_eq_of_lt done]
    have p : 0 < 2^k := by positivity
    let l := v.log2
    obtain ⟨vl,vu⟩ : 2^l ≤ v ∧ v < 2^(l+1) :=
      (Nat.log2_eq_iff (by omega : v ≠ 0)).mp rfl
    have kl : k ≤ l := by
      by_contra! lt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l+1 ≤ k)
      omega
    have modEq : (v-2^l) % 2^k = v % 2^k := by
      obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 2 kl
      have e : v-2^l + 2^k*d = v := by rw [← hd,Nat.sub_add_cancel vl]
      exact (Nat.add_mul_mod_self_left _ _ _).symm.trans
        (congrArg (fun j => j % 2^k) e)
    have nz' : 0 < (v-2^l) % 2^k := modEq.symm ▸ nz
    have pos := lt_of_lt_of_le nz' (Nat.mod_le _ _)
    have d : ∃ n, 0 < n ∧ a n = v-2^l := by
      by_cases b : v-2^l ≤ 20
      · exact base _ pos b
      apply delete hc hi v l (by omega) vu seen
      intro u uv su big
      have z : u % 2^l = u-2^l := by
        rw [Nat.mod_eq_sub_mod big.le, Nat.mod_eq_of_lt]
        rw [pow_succ] at vu
        omega
      rw [← z]
      exact ih u uv su l (by omega)
    have pl : 0 < 2^l := by positivity
    rw [← modEq]
    exact ih _ (by omega) d k nz'

theorem earlier (n k : ℕ) (v : ℕ) (cong : a n % 2^k = v)
    (first : ∀ m, 0 < m → m < n → a m % 2^k ≠ a n % 2^k)
    (seen : ∃ t, 0 < t ∧ a t = v) :
    5*n ≤ 2*5^v := by
  obtain ⟨t,h,e⟩ := seen
  have lo : n ≤ t := by
    by_contra! l
    have small : v < 2^k := cong ▸ Nat.mod_lt _ (by positivity)
    exact first t h l (by rw [e,Nat.mod_eq_of_lt small,cong])
  have b := index_bound t
  rw [e] at b
  omega

lemma close (hc : H1) (hi : H2)
    (base : ∀ v : ℕ, 0 < v → v ≤ 20 → ∃ n, 0 < n ∧ a n = v) :
    OMA.R_oeis_a335898_R1.H2 := by
  intro k n pn r first
  exact earlier n k _ rfl first (suffix hc hi base _ ⟨n,pn,rfl⟩ k r)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 4800000 in
lemma cert :
  let run := fun s : ℕ × ℕ × ℕ =>
    let i := s.1 + 1
    let rd := fun k => s.2.1 / 128^k % 128
    let value := rd (i / rd i) + rd ((i+1) / rd (i+1))
    (s.1+1, s.2.1 + 128^(i+2)*value, s.2.2 ||| 2^value)
  let z := (run^[4790] (0,128+128^2,2)).2.2
  z % 2^21 = 2^21-2 := by
  decide +kernel

theorem initial (v : ℕ) (hv : 0 < v) (vb : v ≤ 20) :
    ∃ n, 0 < n ∧ n ≤ 4792 ∧ a n = v :=
  small_cert 4790 (by decide) cert v hv vb

theorem main : H1 → H2 → OMA.R_oeis_a335898_R1.H2 := by
  intro hc hi
  apply close hc hi
  intro v hv vb
  obtain ⟨n,p,_,e⟩ := initial v hv vb
  exact ⟨n,p,e⟩

end OMA.R_oeis_a335898_R1_H2_R1
