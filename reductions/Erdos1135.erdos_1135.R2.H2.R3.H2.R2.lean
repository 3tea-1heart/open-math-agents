import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3

-- Reduction Erdos1135.erdos_1135.R2.H2.R3.H2.R2 of step Erdos1135.erdos_1135.R2.H2.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R2

/-!
## From an arbitrary parity set to a bounded search from a cycle minimum

Peel the last position off the given equation. For an odd last step,
coprimality of 3 with the preceding power of two forces integrality of
the preceding input. Its parity then follows from the last equation.
This proves the converse to the affine identity and gives an actual
shortcut cycle, even without assuming that the proposed word is minimal.

Rotate to the minimum m and use its least period d. The new odd count s
always refers to this least period. The minimum is 3 modulo 4 and prime
to 3. Kernel computations in eight blocks exclude all such minima up
to 8192 by strict descent. The resulting window

    3^s < 2^d ≤ (24577 / 8192)^s

excludes all s below 200 by another kernel computation. The upper bound
using the actual minimum gives 3m (d log 2 − s log 3) ≤ s.

H1 is a one-sided linear form estimate. The intended input is Rhin's
bound as used in Simons and de Weger, Theoretical and computational
bounds for m-cycles of the 3n+1 problem, version 1.44, Lemma 12.
https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf
Here the height d is at most 8s/5. The formal estimate remains a hypothesis.

With H1, the minimum satisfies 3m ≤ s^16. H2 is the remaining trajectory
test. For each fixed s it ranges over polynomially many possible starts,
with at most 8s/5 iterations for each. At the last odd input of a
nonrepeating excursion the remaining halvings would require its 3x+1
to be a power of two times the start. Excluding this for unbounded s
is still open here.

The last-position expansion adapts the proof of affine_identity by
@ubuwaits in the imported R2 reduction. We also use its shortcut_rec
and slope_upper lemmas.
-/

open Function Finset
open scoped Classical
open OMA.R_Erdos1135_erdos_1135_R2 (shortcut_rec affine_identity slope_upper)

/-- Appending an odd position multiplies the earlier affine numerator by three. -/
lemma append_one {k n : ℕ} {S : Finset ℕ} (h : S ⊆ range k) :
    3 ^ (insert k S).card * n +
      (∑ i ∈ insert k S, 2 ^ i * 3 ^ ((insert k S).filter fun j => i < j).card) =
    3 * (3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) + 2 ^ k := by
  have lt (i : ℕ) (hi : i ∈ S) := mem_range.mp (h hi)
  have hk : k ∉ S := fun a => (lt_irrefl k) (lt k a)
  have last : ((insert k S).filter fun j => k < j) = ∅ := by
    ext i
    simp only [mem_filter,mem_insert,notMem_empty,iff_false,not_and]
    rintro (rfl|hi) hlt
    · omega
    · exact (lt i hi).asymm hlt
  have term (i : ℕ) (hi : i ∈ S) :
      2 ^ i * 3 ^ ((insert k S).filter fun j => i < j).card =
        3 * (2 ^ i * 3 ^ (S.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (lt i hi), card_insert_of_notMem, pow_succ]
    · ring
    · exact fun t => hk (mem_filter.mp t).1
  rw [card_insert_of_notMem hk,sum_insert hk,last,card_empty,pow_zero,
    sum_congr rfl term,←mul_sum,pow_succ]
  ring

/-- Recover the integral odd predecessor without assuming the intermediate iterates exist. -/
lemma last_odd {x k y : ℕ} (eq : 2^(k+1)*y = 3*x + 2^k) :
    ∃ a : ℕ, 2^k*a=x ∧ a%2=1 ∧ (3*a+1)/2=y := by
  have cop : Nat.Coprime (2^k) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
  have div : 2^k ∣ 3*x := by
    rw [pow_succ,mul_assoc] at eq
    exact (Nat.dvd_add_iff_left (dvd_refl (2^k))).mpr
      (show 2^k ∣ 3*x+2^k from ⟨2*y,eq.symm⟩)
  obtain ⟨a,ha⟩ := cop.dvd_of_dvd_mul_left div
  have e : 2*y=3*a+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k)
    rw [←mul_assoc,←pow_succ,eq,ha];ring
  exact ⟨a,ha.symm,by omega,by omega⟩

/-- The parity equation alone implies a genuine trajectory with the given endpoints. -/
lemma realize (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (k n y : ℕ) (S : Finset ℕ) (h : S ⊆ range k)
    (e : 2^k*y=3^S.card*n+∑ i ∈ S,2^i*3^(S.filter fun j => i < j).card) :
    T^[k] n = y := by
  induction k generalizing y S with
  | zero =>
    have : S = ∅ := by simpa using h
    subst S
    simpa using e.symm
  | succ k ih =>
    rw [iterate_succ_apply']
    by_cases hk : k ∈ S
    · have sub : S.erase k ⊆ range k := by
        intro i hi
        obtain ⟨a,b⟩ := mem_erase.mp hi
        have := mem_range.mp (h b)
        exact mem_range.mpr (by omega)
      have eq := append_one (n:=n) sub
      rw [insert_erase hk] at eq
      obtain ⟨a,ha,odd,step⟩ := last_odd (e.trans eq)
      rw [ih a _ sub ha,t,if_neg (by omega),step]
    · have sub : S ⊆ range k := by
        intro i hi
        have ne : i≠k := fun t => hk (t ▸ hi)
        have := mem_range.mp (h hi)
        exact mem_range.mpr (by omega)
      rw [pow_succ,mul_assoc] at e
      rw [ih (2*y) _ sub e,t]
      split <;> omega

/-- Select the minimum over a period and exclude the small invariant set. -/
lemma rotate (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (n k : ℕ) (hn : 2 < n) (hk : 0 < k) (fixed : T^[k] n = n) :
    ∃ m : ℕ, 2 < m ∧ m%4=3 ∧ (∀ i : ℕ, m ≤ T^[i] m) ∧ 0 < minimalPeriod T m := by
  have per : IsPeriodicPt T k n := fixed
  obtain ⟨r,hr,lo⟩ := exists_min_image (range k) (fun i => T^[i] n)
    ⟨0,mem_range.mpr hk⟩
  let m := T^[r] n
  have low (i : ℕ) : m ≤ T^[i] m := by
    unfold m
    rw [←iterate_add_apply,←per.iterate_mod_apply (i+r)]
    exact lo _ (mem_range.mpr (Nat.mod_lt _ hk))
  have nz : 2 < m := by
    by_contra! h
    have small (i : ℕ) : T^[i] m ≤ 2 := by
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [iterate_succ_apply',t]
        split <;> omega
    have u := small (k-r)
    unfold m at u
    rw [←iterate_add_apply,Nat.sub_add_cancel (mem_range.mp hr).le,fixed] at u
    omega
  have odd : m%2=1 := by
    have h : m ≤ T m := low 1
    rw [t] at h
    split at h <;> omega
  have rem : m%4=3 := by
    have h : m ≤ T (T m) := low 2
    rw [t,t,if_neg (by omega : ¬ m%2=0)] at h
    split at h <;> omega
  exact ⟨m,nz,rem,low,IsPeriodicPt.minimalPeriod_pos hk (per.apply_iterate r)⟩

/-- A factor of three would propagate backwards through an entire period of halvings. -/
lemma no_three (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (fixed : T^[d] m = m) : ¬ 3 ∣ m := by
  have back (i : ℕ) (h : 3 ∣ T^[i] m) : 2^i * T^[i] m = m := by
    induction i with
    | zero => simp
    | succ i ih =>
      have q : 2*T^[i+1] m = T^[i] m ∧ 3 ∣ T^[i] m := by
        rw [iterate_succ_apply',t] at h ⊢
        split_ifs at h ⊢ <;> omega
      rw [pow_succ,mul_assoc,q.1,ih q.2]
  intro h
  have e := back d (by rwa [fixed])
  rw [fixed] at e
  exact (Nat.one_lt_pow hd.ne' (by decide : 1 < 2)).ne'
    (Nat.eq_of_mul_eq_mul_right hm (by simpa using e : 2^d*m=1*m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_0 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+3) < 4*r.val+3 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_1 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+1027) < 4*r.val+1027 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_2 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+2051) < 4*r.val+2051 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_3 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+3075) < 4*r.val+3075 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_4 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+4099) < 4*r.val+4099 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_5 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+5123) < 4*r.val+5123 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_6 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+6147) < 4*r.val+6147 := by
  subst T
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
lemma block_7 (T : ℕ → ℕ) (t : T = fun x => if x%2=0 then x/2 else (3*x+1)/2) :
    ∀ r : Fin 256, ∃ j : Fin 82, T^[j.val] (4*r.val+7171) < 4*r.val+7171 := by
  subst T
  decide +kernel

/-- Apply the finite descent certificates to the only possible residue class. -/
lemma bigger (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (m : ℕ) (rem : m%4=3) (low : ∀ i, m ≤ T^[i] m) : 8192 < m := by
  have forbid (r : ℕ)
      (b : ∀ i : Fin 256, ∃ j : Fin 82, T^[j.val] (4*i.val+r) < 4*i.val+r)
      (l : r ≤ m) (mod : r%4=3) : r+1024 ≤ m := by
    by_contra! h
    obtain ⟨j,drop⟩ := b ⟨(m-r)/4,by omega⟩
    change T^[j.val] (4*((m-r)/4)+r) < 4*((m-r)/4)+r at drop
    rw [show 4*((m-r)/4)+r=m by omega] at drop
    exact (low _).not_gt drop
  have h0 := forbid 3 (block_0 T (funext t)) (by omega) (by decide)
  have h1 := forbid 1027 (block_1 T (funext t)) (by omega) (by decide)
  have h2 := forbid 2051 (block_2 T (funext t)) (by omega) (by decide)
  have h3 := forbid 3075 (block_3 T (funext t)) (by omega) (by decide)
  have h4 := forbid 4099 (block_4 T (funext t)) (by omega) (by decide)
  have h5 := forbid 5123 (block_5 T (funext t)) (by omega) (by decide)
  have h6 := forbid 6147 (block_6 T (funext t)) (by omega) (by decide)
  have h7 := forbid 7171 (block_7 T (funext t)) (by omega) (by decide)
  omega

set_option maxRecDepth 4000 in
lemma gap : ∀ s : Fin 200,
    24577 ^ s.val < 2 ^ ((3 ^ s.val).log2 + 1) * 8192 ^ s.val := by decide +kernel

/-- Apply the two slope bounds at the actual minimum and at the uniform floor. -/
lemma window (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (d m : ℕ) (hd : 0 < d) (hm : 8192 < m) (low : ∀ i : ℕ, m ≤ T^[i] m)
    (fixed : T^[d] m = m)
    (s : ℕ) (hs : s = ((range d).filter fun i => T^[i] m % 2 = 1).card) :
    3^s < 2^d ∧ 2^d*m^s ≤ (3*m+1)^s ∧ 2^d*8192^s ≤ 24577^s := by
  let odds (j : ℕ) := (range j).filter fun i => T^[i] m % 2 = 1
  let x (i : ℕ) := T^[i] m
  have hm0 : 0 < m := by omega
  have eq := affine_identity (x:=x) (odds:=odds) (shortcut_rec t m) (fun _ => rfl) d
  have endpt : x d=m := fixed
  change s=(odds d).card at hs
  rw [endpt,←hs,show x 0=m by rfl] at eq
  have le : 3^s ≤ 2^d := le_of_mul_le_mul_right (by omega : 3^s*m ≤ 2^d*m) hm0
  have p : 3^s % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have q : 2^d % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 hd.ne')
  have upper (B : ℕ) (b : B ≤ m) : 2^d*B^s ≤ (3*B+1)^s := by
    have bound := slope_upper B x odds (shortcut_rec t m) (fun _ => rfl)
      (fun i => b.trans (low i)) d
    rw [endpt,←hs,show x 0=m by rfl,mul_right_comm] at bound
    exact le_of_mul_le_mul_right bound hm0
  exact ⟨by omega,upper m le_rfl,upper 8192 hm.le⟩

/-- Coarse rational bounds on the period per odd step. -/
lemma ratio (s d : ℕ) (l : 3^s < 2^d) (h : 2^d*8192^s ≤ 24577^s) :
    3*s < 2*d ∧ 5*d ≤ 8*s := by
  have lo : 2^(3*s) < 2^(2*d) := by
    rw [mul_comm 2 d,pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) s).trans_lt
      (by rw [←pow_mul,mul_comm,pow_mul];exact Nat.pow_lt_pow_left l (by decide))
  have u : (2^d)^5 * (8192^s)^5 ≤ (2^8)^s * (8192^s)^5 := by
    rw [←mul_pow]
    refine (Nat.pow_le_pow_left h 5).trans ?_
    rw [←pow_mul,mul_comm s 5,pow_mul,←pow_mul 8192,mul_comm s 5,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hi := Nat.le_of_mul_le_mul_right u (by positivity)
  rw [←pow_mul,mul_comm d 5,←pow_mul] at hi
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lo,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi⟩

/-- Upper bound the logarithmic discrepancy using the actual minimum. -/
lemma log_bound (s d m : ℕ) (hm : 0 < m) (h : 2^d*m^s ≤ (3*m+1)^s) :
    3*(m:ℝ)*((d:ℝ)*Real.log 2-s*Real.log 3) ≤ s := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have u : (2:ℝ)^d*m^s ≤ (3*(m:ℝ)+1)^s := by exact_mod_cast h
  have v := Real.log_le_log (by positivity) u
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,Real.log_pow] at v
  have b := Real.log_le_sub_one_of_pos
    (show 0 < (3*(m:ℝ)+1)/(3*m) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at b
  have c : (d:ℝ)*Real.log 2-s*Real.log 3 ≤ s*((3*(m:ℝ)+1)/(3*m)-1) := by
    linarith only [v,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg s)]
  refine (mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 3*m)).trans ?_
  field_simp
  linarith

/-- Remove the terminal stretch of halving steps. -/
lemma final_odd (T : ℕ → ℕ) (t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2)
    (d m s : ℕ) (low : ∀ i : ℕ, m ≤ T^[i] m) (fixed : T^[d] m = m)
    (hs : s = ((range d).filter fun i => T^[i] m % 2 = 1).card) (pos : 0 < s) :
    ∃ j r : ℕ, d=j+r ∧ 2 ≤ r ∧ T^[j] m % 2 = 1 ∧
      ((range (j+1)).filter fun i => T^[i] m % 2 = 1).card = s ∧
      3*T^[j] m+1 = 2^r*m := by
  let A := (range d).filter fun i => T^[i] m % 2 = 1
  change s=A.card at hs
  have ne : A.Nonempty := card_pos.mp (by omega)
  let j := A.max' ne
  have sj : j ∈ A := A.max'_mem ne
  have hj := mem_range.mp (mem_filter.mp sj).1
  have odd := (mem_filter.mp sj).2
  have sub : (range (j+1)).filter (fun i => T^[i] m % 2 = 1) = A := by
    ext i
    refine ⟨fun h => mem_filter.mpr ⟨mem_range.mpr
      (lt_of_lt_of_le (mem_range.mp (mem_filter.mp h).1) hj),(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_max' A i h)),
        (mem_filter.mp h).2⟩⟩
  have trail (i : ℕ) (a : j+1 ≤ i) (b : i ≤ d) :
      3*T^[j] m+1 = 2^(i-j)*T^[i] m := by
    induction i,a using Nat.le_induction with
    | base =>
      rw [Nat.add_sub_cancel_left,pow_one,shortcut_rec t,if_pos odd]
    | succ i a ih =>
      have even : T^[i] m % 2 ≠ 1 := by
        intro hi
        have u : i ≤ j := le_max' A i (mem_filter.mpr ⟨mem_range.mpr b,hi⟩)
        omega
      rw [show i+1-j=i-j+1 by omega,pow_succ,mul_assoc,shortcut_rec t,if_neg even]
      exact ih (by omega)
  have endpt := trail d hj le_rfl
  rw [fixed] at endpt
  refine ⟨j,d-j,by omega,?_,odd,sub ▸ hs.symm,endpt⟩
  by_contra! h
  rw [show d-j=1 by omega,pow_one] at endpt
  have := low j
  omega

/-- One-sided separation of a pair of powers in a narrow range of exponents. -/
def H1 : Prop :=
  ∀ s d : ℕ, 200 ≤ s → 3*s < 2*d → 5*d ≤ 8*s → 3^s < 2^d →
    1 ≤ (s:ℝ)^15 * ((d:ℝ)*Real.log 2 - s*Real.log 3)

/-- Finite last-odd-step test for each s, with no arbitrary parity set or unbounded start. -/
def H2 : Prop :=
  let T := fun a : ℕ => if a%2=0 then a/2 else (3*a+1)/2
  ∀ s m : ℕ, 200 ≤ s → 8192 < m → 3*m ≤ s^16 → m%4=3 → ¬ 3 ∣ m →
    ∀ j r : ℕ, 2 ≤ r → 3*s < 2*(j+r) → 5*(j+r) ≤ 8*s →
      3^s < 2^(j+r) → 2^(j+r)*m^s ≤ (3*m+1)^s →
      Set.InjOn (fun i => T^[i] m) ↑(range (j+1)) →
      (∀ i ∈ range (j+1), m ≤ T^[i] m) →
      ((range (j+1)).filter fun i => T^[i] m % 2 = 1).card = s →
      T^[j] m % 2 = 1 → 3*T^[j] m+1 ≠ 2^r*m

/-- The separation estimate cuts the possible starts down to polynomial size. -/
lemma height (h : H1) {s d m : ℕ} (hs : 200 ≤ s) (hm : 0 < m)
    (a : 3*s < 2*d) (b : 5*d ≤ 8*s) (l : 3^s < 2^d)
    (u : 2^d*m^s ≤ (3*m+1)^s) : 3*m ≤ s^16 := by
  have p := mul_le_mul_of_nonneg_left (h s d hs a b l) (by positivity : 0 ≤ 3*(m:ℝ))
  have q := mul_le_mul_of_nonneg_left (log_bound s d m hm u) (by positivity : 0 ≤ (s:ℝ)^15)
  have r : 3*(m:ℝ) ≤ (s:ℝ)^16 := by linarith only [p,q]
  exact_mod_cast r

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R3.H2 := by
  intro sep endpoint k n S hn sub _ l _ e
  let T := fun a : ℕ => if a%2=0 then a/2 else (3*a+1)/2
  have t : ∀ a, T a = if a%2=0 then a/2 else (3*a+1)/2 := fun _ => rfl
  have hk : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at l
    have : 0 < (3:ℕ)^S.card := by positivity
    omega
  have per := realize T t k n n S sub e
  obtain ⟨m,_,rem,low,hd⟩ := rotate T t n k (by omega) hk per
  let d := minimalPeriod T m
  let s := ((range d).filter fun i => T^[i] m % 2 = 1).card
  have fixed : T^[d] m=m := iterate_minimalPeriod
  have hm := bigger T t m rem low
  have h3 := no_three T t m d (by omega) hd fixed
  obtain ⟨a,b,c⟩ := window T t d m hd hm low fixed s rfl
  have hs : 200 ≤ s := by
    by_contra! lt
    have g := gap ⟨s,lt⟩
    have u := (Nat.log2_lt (by positivity : 3^s ≠ 0)).mpr a
    have v : 2 ^ ((3^s).log2+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) u
    exact (not_lt_of_ge c) (lt_of_lt_of_le g (Nat.mul_le_mul_right _ v))
  obtain ⟨p,q⟩ := ratio s d a c
  have small := height sep hs (by omega) p q a b
  obtain ⟨j,r,u,v,w,z,last⟩ := final_odd T t d m s low fixed rfl (by omega)
  have inj : Set.InjOn (fun i => T^[i] m) ↑(range (j+1)) := by
    apply iterate_injOn_Iio_minimalPeriod.mono
    intro i hi
    change i < d
    have := mem_range.mp hi
    omega
  apply endpoint s m hs hm small rem h3 j r v (by omega) (by omega)
    (by rw [←u];exact a) (by rw [←u];exact b) inj (fun i _ => low i) z w last
end OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R2
