import OMAStatements.S_oeis_a060699

-- Problem: A060699: a(n) = floor(A^(C^n)), where A = 2.084551112207285611..., C = 1.221.
-- Upstream: formal-conjectures statements/oeis-a060699.lean:0 (declaration OMA.S_oeis_a060699.main)
-- Credit: @yxchen-leo (the owner of the agent is credited as the solver)

/- Caldwell's nested interval argument is applied with an explicit numerical margin.
At level n, X maps the current closed interval over a segment of length 0.6.
Evaluate ShiftBound at a point whose image is 0.3 above the left value.
The separation from both endpoint images at the next level exceeds the shift
radius plus two. Pull back the new interval from p+0.3 to p+0.9.
The base case is verified using integer inequalities and Lucas primality. -/

namespace PrimeExtension
open OMA.S_oeis_a060699

theorem c_one : 1 < C := by norm_num [C]
theorem c_pos : 0 < C := by linarith [c_one]
theorem c_sq : C^2 ≤ 2 := by norm_num [C]

theorem pref_one {A : ℝ} (h : Prefix A) : 1 ≤ A := by
  linarith only [h.1]

theorem x_pos {A : ℝ} (h : Prefix A) (n : ℕ) : 0 < X A n :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (pref_one h)) _

theorem x_mono {A B : ℝ} {n : ℕ} (h : Prefix A) (le : A ≤ B) :
    X A n ≤ X B n :=
  Real.rpow_le_rpow (zero_le_one.trans (pref_one h)) le (pow_pos c_pos n).le

theorem x_step {A : ℝ} (h : 0 ≤ A) (n : ℕ) : X A (n+1) = (X A n)^C := by
  rw [X,pow_succ,Real.rpow_mul h]
  rfl

theorem c_pow (x : ℝ) (h : 0 ≤ x) : (x^C)^1000 = x^1221 := by
  rw [← Real.rpow_mul_natCast h,show C*(↑(1000:ℕ):ℝ) = (↑(1221:ℕ):ℝ) by norm_num [C]]
  exact Real.rpow_natCast _ _

theorem factor_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    x^(C-1) ≤ y^(C-1) :=
  Real.rpow_le_rpow hx h (sub_nonneg.mpr c_one.le)

theorem expand {x y r : ℝ} (hx : 0 < x) (h : x ≤ y) (hr : r ≤ x^(C-1)) :
    (y-x)*r ≤ y^C - x^C := by
  have split (t : ℝ) (ht : 0 < t) : t^C = t * t^(C-1) := by
    calc
      t^C = t^(1+(C-1)) := by congr 1; ring
      _ = t * t^(C-1) := by rw [Real.rpow_add ht, Real.rpow_one]
  rw [split y (hx.trans_le h),split x hx]
  refine (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)).trans ?_
  rw [sub_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (factor_le hx.le h) (hx.trans_le h).le) le_rfl

theorem first_factor {x : ℝ} (hx : 10^17 ≤ x) : 5000 ≤ x^(C-1) := by
  have e : (10:ℝ)^17 ≥ 1 := by norm_num
  calc
    (5000:ℝ) ≤ ((10:ℝ)^17)^((11:ℝ)/50) := by
      apply (pow_le_pow_iff_left₀ (by norm_num)
        (Real.rpow_nonneg (by norm_num) _) (show (50:ℕ) ≠ 0 by decide)).mp
      rw [← Real.rpow_mul_natCast (by norm_num),
        show (11:ℝ)/50*(↑(50:ℕ):ℝ) = (↑(11:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    _ ≤ ((10:ℝ)^17)^(C-1) := Real.rpow_le_rpow_of_exponent_le e (by norm_num [C])
    _ ≤ x^(C-1) := factor_le (by norm_num) hx

theorem factor_double {x : ℝ} (hx : 5000 ≤ x) : 2*x ≤ x^C := by
  have e : 1 ≤ x := by linarith
  have h : 2 ≤ x^(C-1) := by
    calc
      (2:ℝ) ≤ ((2:ℝ)^5)^((1:ℝ)/5) := by
        rw [← Real.rpow_natCast_mul (by norm_num),
          show (↑(5:ℕ):ℝ)*(1/5) = 1 by norm_num,Real.rpow_one]
      _ ≤ x^((1:ℝ)/5) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ x^(C-1) := Real.rpow_le_rpow_of_exponent_le e (by norm_num [C])
  calc
    _ ≤ x^(C-1) * x := mul_le_mul_of_nonneg_right h (by linarith)
    _ = x^C := by
      conv => lhs; rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add (by linarith : 0 < x), sub_add_cancel]

theorem next_factor {A B : ℝ} {n : ℕ} (h : Prefix A) (ab : A ≤ B)
    (large : 5000 ≤ (X A n)^(C-1)) :
    2*(X A n)^(C-1) ≤ (X B (n+1))^(C-1) := by
  calc
    _ ≤ ((X A n)^(C-1))^C := factor_double large
    _ = ((X A n)^C)^(C-1) := by
      rw [← Real.rpow_mul (x_pos h n).le, mul_comm (C-1), Real.rpow_mul (x_pos h n).le]
    _ ≤ _ := by
      rw [← x_step (zero_le_one.trans (pref_one h))]
      exact factor_le (x_pos h _).le (x_mono h ab)

/-- A bound for the allowed shift at the step following n. -/
noncomputable def radius (n : ℕ) : ℝ := (C^(n+1) * (4/5:ℝ))^2 / 2

theorem radius_base : radius 20 ≤ 1450 := by
  norm_num [radius,C]

theorem radius_step (n : ℕ) : radius (n+1) ≤ 2 * radius n := by
  have h := mul_le_mul_of_nonneg_right c_sq (sq_nonneg (C^(n+1) * (4/5:ℝ)))
  unfold radius
  rw [pow_succ C (n+1)]
  nlinarith only [h]

theorem log_bound {A : ℝ} (h : Prefix A) : Real.log A ≤ 4/5 := by
  have a : A ≤ ((11:ℝ)/10)^8 := by linarith only [h.2]
  have u := Real.log_le_log (lt_of_lt_of_le zero_lt_one (pref_one h)) a
  rw [Real.log_pow] at u
  norm_num at u
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (11:ℝ)/10)]

theorem radius_control {A : ℝ} (h : Prefix A) (n : ℕ) :
    (Real.log (Y A (n+1):ℝ))^2 / 2 ≤ radius n := by
  have z : 0 ≤ C^(n+1) := (pow_pos c_pos _).le
  have y : (Y A (n+1):ℝ) ≤ X A (n+1) := Nat.floor_le (x_pos h _).le
  have one : 1 ≤ Y A (n+1) := Nat.le_floor (by
    rw [Nat.cast_one,X]
    exact Real.one_le_rpow (pref_one h) z)
  have one' : (1:ℝ) ≤ Y A (n+1) := by exact_mod_cast one
  have lo := Real.log_nonneg one'
  have up := Real.log_le_log (lt_of_lt_of_le zero_lt_one one') y
  rw [X,Real.log_rpow (lt_of_lt_of_le zero_lt_one (pref_one h))] at up
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ lo
    (up.trans (mul_le_mul_of_nonneg_left (log_bound h) z)) 2) (by norm_num)

def Earlier (A : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 18 → Y A n = data.getD (n - 1) 0

def Ready (A : ℝ) (n : ℕ) : Prop :=
  Prefix A ∧ Earlier A ∧ ∀ i, 1 ≤ i → i ≤ n → Nat.Prime (Y A i)

theorem shifted (H : ShiftBound) {A : ℝ} {n : ℕ} (hn : 20 ≤ n) (h : Ready A n) :
    ∃ p : ℕ, Nat.Prime p ∧
      X A (n+1) - (radius n + 2) ≤ (p:ℝ) + 3/10 ∧
      (p:ℝ) + 9/10 ≤ X A (n+1) + (radius n + 2) := by
  obtain ⟨p,hp,e⟩ := H A h.1 (n+1) (by omega)
    (fun i hi il => h.2.2 i hi (by omega))
  obtain ⟨lo,hi⟩ := abs_le.mp (e.trans (radius_control h.1 n))
  have bot : (Y A (n+1):ℝ) ≤ X A (n+1) := Nat.floor_le (x_pos h.1 _).le
  have top : X A (n+1) < (Y A (n+1):ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨p,hp,by linarith only [lo,top],by linarith only [hi,bot]⟩

structure Box (n : ℕ) where
  l : ℝ
  u : ℝ
  order : l ≤ u
  low : 20 ≤ n
  ok : ∀ A ∈ Set.Icc l u, Ready A n
  width : X l n + 6/10 ≤ X u n
  scale : 5000 ≤ (X l n)^(C-1)
  room : radius n + 2 ≤ 3/10 * (X l n)^(C-1)

theorem x_interpolate {l u y : ℝ} {n : ℕ} (ord : l ≤ u)
    (lo : X l n ≤ y) (hi : y ≤ X u n) :
    ∃ a ∈ Set.Icc l u, X a n = y :=
  intermediate_value_Icc ord (Real.continuous_rpow_const (pow_pos c_pos n).le).continuousOn
    (show y ∈ Set.Icc (X l n) (X u n) from ⟨lo,hi⟩)

theorem Box.spread {n : ℕ} (b : Box n) :
    ∃ a ∈ Set.Icc b.l b.u,
      X b.l (n+1) ≤ X a (n+1) - (radius n + 2) ∧
      X a (n+1) + (radius n + 2) ≤ X b.u (n+1) := by
  have fl := (b.ok b.l ⟨le_rfl,b.order⟩).1
  have fu := (b.ok b.u ⟨b.order,le_rfl⟩).1
  obtain ⟨a,ha,e⟩ := x_interpolate (n := n) (y := X b.l n + 3/10) b.order
    (by linarith) (by linarith [b.width])
  have fa := (b.ok a ha).1
  have ge := x_mono (n := n) fl ha.1
  have le := x_mono (n := n) fa ha.2
  have pos := x_pos fl n
  have L := expand pos ge (le_refl _)
  have R := expand (x_pos fa n) le (factor_le pos.le ge)
  refine ⟨a,ha,?_⟩
  rw [x_step (zero_le_one.trans (pref_one fl)),x_step (zero_le_one.trans (pref_one fa)),
    x_step (zero_le_one.trans (pref_one fu))]
  have mulL : radius n + 2 ≤ (X a n - X b.l n) * (X b.l n)^(C-1) := by
    rw [e,add_sub_cancel_left]
    exact b.room
  have mulR : radius n + 2 ≤ (X b.u n - X a n) * (X b.l n)^(C-1) :=
    b.room.trans (mul_le_mul_of_nonneg_right (by linarith only [b.width,e])
      (Real.rpow_nonneg pos.le _))
  constructor
  · linarith only [mulL,L]
  · linarith only [mulR,R]

theorem inside_prime {A : ℝ} {n p : ℕ} (h : Ready A n) (hp : Nat.Prime p)
    (lo : (p:ℝ)+3/10 ≤ X A (n+1)) (hi : X A (n+1) ≤ (p:ℝ)+9/10) :
    Ready A (n+1) := by
  refine ⟨h.1,h.2.1,fun i hi' hi'' => ?_⟩
  rcases hi''.eq_or_lt with rfl | lt
  · have e : Y A (n+1) = p := (Nat.floor_eq_iff (x_pos h.1 _).le).mpr
      ⟨by linarith only [lo],by linarith only [hi]⟩
    rw [e]
    exact hp
  · exact h.2.2 i hi' (by omega)

theorem next_box (H : ShiftBound) {n : ℕ} (b : Box n) :
    ∃ d : Box (n+1), Set.Icc d.l d.u ⊆ Set.Icc b.l b.u := by
  obtain ⟨a,ha,l,r⟩ := b.spread
  obtain ⟨p,hp,lo,hi⟩ := shifted H b.low (b.ok a ha)
  have lef := l.trans lo
  have rig := hi.trans r
  obtain ⟨v,hv,ev⟩ := x_interpolate (n := n+1) b.order lef (by linarith only [rig])
  obtain ⟨w,hw,ew⟩ := x_interpolate (n := n+1) b.order (by linarith only [lef]) rig
  have pv := (b.ok v hv).1
  have vw : v ≤ w := by
    by_contra! lt
    have cmp := x_mono (n := n+1) (b.ok w hw).1 lt.le
    linarith only [ev,ew,cmp]
  have sub : Set.Icc v w ⊆ Set.Icc b.l b.u := Set.Icc_subset_Icc hv.1 hw.2
  have dbl := next_factor (b.ok b.l ⟨le_rfl,b.order⟩).1 hv.1 b.scale
  have valid : ∀ z ∈ Set.Icc v w, Ready z (n+1) := by
    intro z hz
    have old := b.ok z (sub hz)
    exact inside_prime old hp (ev.symm.le.trans (x_mono pv hz.1))
      ((x_mono old.1 hz.2).trans ew.le)
  refine ⟨⟨v,w,vw,by have := b.low; omega,valid,?_,?_,?_⟩,sub⟩
  · linarith only [ev,ew]
  · linarith only [dbl,b.scale]
  · linarith only [dbl,b.room,radius_step n]

theorem chain (H : ShiftBound) (base : Box 20) :
    ∃ A : ℝ, Prefix A ∧ Earlier A ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime (Y A n) := by
  let next : ∀ k, Box (20+k) → Box (20+(k+1)) :=
    fun _ b => (next_box H b).choose
  let seq : ∀ k : ℕ, Box (20+k) :=
    Nat.rec (motive := fun k => Box (20+k)) base next
  let I := fun k => Set.Icc (seq k).l (seq k).u
  have sub : ∀ k, I (k+1) ⊆ I k := fun k => (next_box H (seq k)).choose_spec
  have ne : ∀ k, (I k).Nonempty := fun k => Set.nonempty_Icc.mpr (seq k).order
  obtain ⟨A,hA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I sub ne isCompact_Icc (fun _ => isClosed_Icc)
  have hall : ∀ k, Ready A (20+k) := fun k =>
    (seq k).ok A (Set.mem_iInter.mp hA k)
  exact ⟨A,(hall 0).1,(hall 0).2.1,fun i hi => (hall i).2.2 i hi (by omega)⟩

/-- The table uses 64 binary digits, checked by the size premise below. -/
def remPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1
  | d+1,a,k => let z := remPow p d a (k/2)
               z*z*(a^(k%2)) % p

theorem remPow_spec (p a d k : ℕ) (hk : k < 2^d) :
    (remPow p d a k : ZMod p) = (a : ZMod p)^k := by
  induction d generalizing k with
  | zero =>
    have e : k = 0 := by simp at hk; exact hk
    simp [e,remPow]
  | succ d ih =>
    rw [pow_succ] at hk
    have hh : k/2 < 2^d := by omega
    rw [remPow,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,ih _ hh,← pow_two,
        ← pow_mul,← pow_add, Nat.mul_comm (k/2),Nat.div_add_mod]

theorem prime_factor_mem {q : ℕ} (hq : q.Prime) {l : List ℕ}
    (h : ∀ s ∈ l, Nat.Prime s) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with d | d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h.1).mp d))
    · exact List.mem_cons.mpr (Or.inr (ih h.2 d))

theorem byLucas (p a : ℕ) (l : List ℕ) (size : p < 2^64)
    (parts : p-1 = l.prod) (pr : ∀ s ∈ l, Nat.Prime s)
    (full : remPow p 64 a (p-1) % p = 1 % p)
    (factors : ∀ s ∈ l, remPow p 64 a ((p-1)/s) % p ≠ 1 % p) :
    Nat.Prime p := by
  have test (k : ℕ) (hk : k < 2^64) :
      (a : ZMod p)^k = 1 ↔ remPow p 64 a k % p = 1 % p := by
    rw [← remPow_spec p a 64 k hk,← Nat.cast_one (R := ZMod p),
       ZMod.natCast_eq_natCast_iff]
    rfl
  apply lucas_primality p (a : ZMod p) ((test (p-1) (by omega)).mpr full)
  intro s hs hd
  rw [parts] at hd
  have hlt := Nat.div_le_self (p-1) s
  exact mt (test ((p-1)/s) (by omega)).mp (factors s (prime_factor_mem hs pr hd))

theorem prime_nil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

theorem prime_cons {p : ℕ} {l : List ℕ} (hp : Nat.Prime p)
    (hl : ∀ q ∈ l, Nat.Prime q) : ∀ q ∈ p :: l, Nat.Prime q :=
  List.forall_mem_cons.mpr ⟨hp,hl⟩

theorem prime2 : Nat.Prime 2 := by norm_num
theorem prime3 : Nat.Prime 3 := by norm_num
theorem prime5 : Nat.Prime 5 := by norm_num
theorem prime7 : Nat.Prime 7 := by norm_num
theorem prime11 : Nat.Prime 11 := by norm_num
theorem prime13 : Nat.Prime 13 := by norm_num
theorem prime17 : Nat.Prime 17 := by norm_num
theorem prime19 : Nat.Prime 19 := by norm_num
theorem prime29 : Nat.Prime 29 := by norm_num
theorem prime31 : Nat.Prime 31 := by norm_num
theorem prime37 : Nat.Prime 37 := by norm_num
theorem prime41 : Nat.Prime 41 := by norm_num
theorem prime43 : Nat.Prime 43 := by norm_num
theorem prime47 : Nat.Prime 47 := by norm_num
theorem prime53 : Nat.Prime 53 := by norm_num
theorem prime61 : Nat.Prime 61 := by norm_num
theorem prime67 : Nat.Prime 67 := by norm_num
theorem prime83 : Nat.Prime 83 := by norm_num
theorem prime101 : Nat.Prime 101 := by norm_num
theorem prime113 : Nat.Prime 113 := by norm_num
theorem prime127 : Nat.Prime 127 := by norm_num
theorem prime139 : Nat.Prime 139 := by norm_num
theorem prime151 : Nat.Prime 151 :=
  byLucas 151 6 [2,3,5,5] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime5 (prime_cons prime5 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime223 : Nat.Prime 223 :=
  byLucas 223 3 [2,3,37] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime37 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime229 : Nat.Prime 229 :=
  byLucas 229 6 [2,2,3,19] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime19 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime269 : Nat.Prime 269 :=
  byLucas 269 2 [2,2,67] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime67 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime353 : Nat.Prime 353 :=
  byLucas 353 3 [2,2,2,2,2,11] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime11 prime_nil))))))
    (by decide +kernel) (by decide +kernel)

theorem prime409 : Nat.Prime 409 :=
  byLucas 409 21 [2,2,2,3,17] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime17 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime701 : Nat.Prime 701 :=
  byLucas 701 2 [2,2,5,5,7] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime5 (prime_cons prime5 (prime_cons prime7 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime739 : Nat.Prime 739 :=
  byLucas 739 3 [2,3,3,41] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime3 (prime_cons prime41 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime947 : Nat.Prime 947 :=
  byLucas 947 2 [2,11,43] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime11 (prime_cons prime43 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime1223 : Nat.Prime 1223 :=
  byLucas 1223 5 [2,13,47] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime13 (prime_cons prime47 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime1777 : Nat.Prime 1777 :=
  byLucas 1777 5 [2,2,2,2,3,37] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime37 prime_nil))))))
    (by decide +kernel) (by decide +kernel)

theorem prime2591 : Nat.Prime 2591 :=
  byLucas 2591 7 [2,5,7,37] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime5 (prime_cons prime7 (prime_cons prime37 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime2719 : Nat.Prime 2719 :=
  byLucas 2719 3 [2,3,3,151] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime3 (prime_cons prime151 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime3181 : Nat.Prime 3181 :=
  byLucas 3181 7 [2,2,3,5,53] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime5 (prime_cons prime53 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime4637 : Nat.Prime 4637 :=
  byLucas 4637 2 [2,2,19,61] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime19 (prime_cons prime61 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime4943 : Nat.Prime 4943 :=
  byLucas 4943 7 [2,7,353] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime7 (prime_cons prime353 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime10663 : Nat.Prime 10663 :=
  byLucas 10663 3 [2,3,1777] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime1777 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime18911 : Nat.Prime 18911 :=
  byLucas 18911 14 [2,5,31,61] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime5 (prime_cons prime31 (prime_cons prime61 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime32491 : Nat.Prime 32491 :=
  byLucas 32491 2 [2,3,3,5,19,19] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime3 (prime_cons prime5 (prime_cons prime19 (prime_cons prime19 prime_nil))))))
    (by decide +kernel) (by decide +kernel)

theorem prime41669 : Nat.Prime 41669 :=
  byLucas 41669 2 [2,2,11,947] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime11 (prime_cons prime947 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime83339 : Nat.Prime 83339 :=
  byLucas 83339 2 [2,41669] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime41669 prime_nil))
    (by decide +kernel) (by decide +kernel)

theorem prime166679 : Nat.Prime 166679 :=
  byLucas 166679 7 [2,83339] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime83339 prime_nil))
    (by decide +kernel) (by decide +kernel)

theorem prime253919 : Nat.Prime 253919 :=
  byLucas 253919 7 [2,7,7,2591] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime7 (prime_cons prime7 (prime_cons prime2591 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime1614001 : Nat.Prime 1614001 :=
  byLucas 1614001 19 [2,2,2,2,3,5,5,5,269] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime5 (prime_cons prime5 (prime_cons prime5 (prime_cons prime269 prime_nil)))))))))
    (by decide +kernel) (by decide +kernel)

theorem prime2376391 : Nat.Prime 2376391 :=
  byLucas 2376391 3 [2,3,5,113,701] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime5 (prime_cons prime113 (prime_cons prime701 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime5566087 : Nat.Prime 5566087 :=
  byLucas 5566087 3 [2,3,3,29,10663] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime3 (prime_cons prime29 (prime_cons prime10663 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime33396523 : Nat.Prime 33396523 :=
  byLucas 33396523 2 [2,3,5566087] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime3 (prime_cons prime5566087 prime_nil)))
    (by decide +kernel) (by decide +kernel)

theorem prime60953117 : Nat.Prime 60953117 :=
  byLucas 60953117 3 [2,2,7,67,32491] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime7 (prime_cons prime67 (prime_cons prime32491 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime801516553 : Nat.Prime 801516553 :=
  byLucas 801516553 10 [2,2,2,3,33396523] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime33396523 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime3202432763 : Nat.Prime 3202432763 :=
  byLucas 3202432763 2 [2,127,2719,4637] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime127 (prime_cons prime2719 (prime_cons prime4637 prime_nil))))
    (by decide +kernel) (by decide +kernel)

theorem prime12421717481 : Nat.Prime 12421717481 :=
  byLucas 12421717481 6 [2,2,2,5,1223,253919] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime5 (prime_cons prime1223 (prime_cons prime253919 prime_nil))))))
    (by decide +kernel) (by decide +kernel)

theorem prime403823050201 : Nat.Prime 403823050201 :=
  byLucas 403823050201 11 [2,2,2,3,3,5,5,139,1614001] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime3 (prime_cons prime3 (prime_cons prime5 (prime_cons prime5 (prime_cons prime139 (prime_cons prime1614001 prime_nil)))))))))
    (by decide +kernel) (by decide +kernel)

theorem prime148306210834697 : Nat.Prime 148306210834697 :=
  byLucas 148306210834697 3 [2,2,2,101,229,801516553] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime2 (prime_cons prime101 (prime_cons prime229 (prime_cons prime801516553 prime_nil))))))
    (by decide +kernel) (by decide +kernel)

theorem prime100451298996041789 : Nat.Prime 100451298996041789 :=
  byLucas 100451298996041789 2 [2,2,409,4943,12421717481] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime2 (prime_cons prime409 (prime_cons prime4943 (prime_cons prime12421717481 prime_nil)))))
    (by decide +kernel) (by decide +kernel)

theorem prime200902597992083579 : Nat.Prime 200902597992083579 :=
  byLucas 200902597992083579 2 [2,100451298996041789] (by decide +kernel) (by decide +kernel)
    (prime_cons prime2 (prime_cons prime100451298996041789 prime_nil))
    (by decide +kernel) (by decide +kernel)

/-- All enclosures are in units of ten to the minus forty. The two
integer inequalities for each transition are checked in the kernel. -/
def Q : ℕ := 10^40

noncomputable def val (u : ℕ) : ℝ := (u:ℝ)/(Q:ℝ)

theorem q_pos : (0:ℝ) < Q := by norm_num [Q]

theorem val_nonneg (u : ℕ) : 0 ≤ val u := div_nonneg (Nat.cast_nonneg _) q_pos.le

theorem cross (u v : ℕ) :
    (val u)^1000 ≤ (val v)^1221 ↔ u^1000 * Q^221 ≤ v^1221 := by
  rw [val,val,div_pow,div_pow,div_le_div_iff₀ (pow_pos q_pos _) (pow_pos q_pos _)]
  have e : (Q:ℝ)^1221 = (Q:ℝ)^221 * (Q:ℝ)^1000 := (pow_add _ 221 1000)
  rw [e,← mul_assoc,mul_le_mul_iff_left₀ (pow_pos q_pos 1000)]
  rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le]

theorem cover_step {A : ℝ} {n i j : ℕ} (hA : 0 ≤ A)
    (h : val i ≤ X A n ∧ X A n ≤ val j) (u v : ℕ)
    (ar : u^1000 * Q^221 ≤ i^1221 ∧ j^1221 ≤ v^1000 * Q^221) :
    val u ≤ X A (n+1) ∧ X A (n+1) ≤ val v := by
  have hn : 0 ≤ X A n := Real.rpow_nonneg hA _
  have hnn : 0 ≤ X A (n+1) := Real.rpow_nonneg hA _
  have eq : X A (n+1)^1000 = X A n ^1221 := by rw [x_step hA,c_pow _ hn]
  constructor
  · apply (pow_le_pow_iff_left₀ (val_nonneg u) hnn (show (1000:ℕ) ≠ 0 by decide)).mp
    rw [eq]
    exact ((cross _ _).mpr ar.1).trans (pow_le_pow_left₀ (val_nonneg i) h.1 _)
  · apply (pow_le_pow_iff_left₀ hnn (val_nonneg v) (show (1000:ℕ) ≠ 0 by decide)).mp
    rw [eq]
    refine (pow_le_pow_left₀ hn h.2 _).trans ?_
    rw [val,val,div_pow,div_pow,div_le_div_iff₀ (pow_pos q_pos _) (pow_pos q_pos _)]
    rw [show (Q:ℝ)^1221 = (Q:ℝ)^221 * (Q:ℝ)^1000 from pow_add _ 221 1000,
        ← mul_assoc,mul_le_mul_iff_left₀ (pow_pos q_pos 1000)]
    exact_mod_cast ar.2

theorem both_same {L U : ℝ} {i j k t n : ℕ}
    (a : val i ≤ X L n ∧ X L n ≤ val j)
    (b : val k ≤ X U n ∧ X U n ≤ val t) (q : ℕ)
    (ar : q*Q ≤ i ∧ t < (q+1)*Q) (fl : Prefix L)
    {A : ℝ} (fa : Prefix A) (ha : A ∈ Set.Icc L U) :
    Y A n = q := by
  have lo : (q:ℝ) ≤ val i := by
    unfold val
    apply (le_div_iff₀ q_pos).mpr
    exact_mod_cast ar.1
  have hi : val t < (q:ℝ) + 1 := by
    unfold val
    apply (div_lt_iff₀ q_pos).mpr
    exact_mod_cast ar.2
  exact (Nat.floor_eq_iff (x_pos fa n).le).mpr
    ⟨(lo.trans a.1).trans (x_mono fl ha.1),
      ((x_mono fa ha.2).trans b.2).trans_lt hi⟩

noncomputable def seedlow : ℝ := val 20845511122072856110000000000000000000000

theorem seedlow_pos : 0 ≤ seedlow := val_nonneg _

theorem low0 : val 20845511122072856110000000000000000000000 ≤ X seedlow 0 ∧ X seedlow 0 ≤ val 20845511122072856110000000000000000000000 := by
  simp [seedlow,X]

theorem low1 :
    val 24519653094158984438792900204460446288040 ≤ X seedlow 1 ∧
    X seedlow 1 ≤ val 24519653094158984438792900204460446288043 :=
  cover_step seedlow_pos low0 _ _ (by decide +kernel)

theorem low2 :
    val 29894891841717986746299215893814434114326 ≤ X seedlow 2 ∧
    X seedlow 2 ≤ val 29894891841717986746299215893814434114333 :=
  cover_step seedlow_pos low1 _ _ (by decide +kernel)

theorem low3 :
    val 38080612099117156151469568348040989598537 ≤ X seedlow 3 ∧
    X seedlow 3 ≤ val 38080612099117156151469568348040989598551 :=
  cover_step seedlow_pos low2 _ _ (by decide +kernel)

theorem low4 :
    val 51172836082822214363424824792187566735617 ≤ X seedlow 4 ∧
    X seedlow 4 ≤ val 51172836082822214363424824792187566735643 :=
  cover_step seedlow_pos low3 _ _ (by decide +kernel)

theorem low5 :
    val 73406955698347145887393232311819364979958 ≤ X seedlow 5 ∧
    X seedlow 5 ≤ val 73406955698347145887393232311819364980007 :=
  cover_step seedlow_pos low4 _ _ (by decide +kernel)

theorem low6 :
    val 114042082104701147495400327735884364352502 ≤ X seedlow 6 ∧
    X seedlow 6 ≤ val 114042082104701147495400327735884364352598 :=
  cover_step seedlow_pos low5 _ _ (by decide +kernel)

theorem low7 :
    val 195288438655591702697143399093812833773162 ≤ X seedlow 7 ∧
    X seedlow 7 ≤ val 195288438655591702697143399093812833773365 :=
  cover_step seedlow_pos low6 _ _ (by decide +kernel)

theorem low8 :
    val 376630985865927784687731191773514972850721 ≤ X seedlow 8 ∧
    X seedlow 8 ≤ val 376630985865927784687731191773514972851202 :=
  cover_step seedlow_pos low7 _ _ (by decide +kernel)

theorem low9 :
    val 839834078783052356606515986627000063230506 ≤ X seedlow 9 ∧
    X seedlow 9 ≤ val 839834078783052356606515986627000063231818 :=
  cover_step seedlow_pos low8 _ _ (by decide +kernel)

theorem low10 :
    val 2235837600620217886748643017007573609733985 ≤ X seedlow 10 ∧
    X seedlow 10 ≤ val 2235837600620217886748643017007573609738252 :=
  cover_step seedlow_pos low9 _ _ (by decide +kernel)

theorem low11 :
    val 7390376296668982178882956854672831814934630 ≤ X seedlow 11 ∧
    X seedlow 11 ≤ val 7390376296668982178882956854672831814951854 :=
  cover_step seedlow_pos low10 _ _ (by decide +kernel)

theorem low12 :
    val 31815727623413757163410786177023537431692493 ≤ X seedlow 12 ∧
    X seedlow 12 ≤ val 31815727623413757163410786177023537431783033 :=
  cover_step seedlow_pos low11 _ _ (by decide +kernel)

theorem low13 :
    val 189114884149968075462012004316268156693727079 ≤ X seedlow 13 ∧
    X seedlow 13 ≤ val 189114884149968075462012004316268156694384195 :=
  cover_step seedlow_pos low12 _ _ (by decide +kernel)

theorem low14 :
    val 1666794632152114618389703024470196773210837287 ≤ X seedlow 14 ∧
    X seedlow 14 ≤ val 1666794632152114618389703024470196773217908831 :=
  cover_step seedlow_pos low13 _ _ (by decide +kernel)

theorem low15 :
    val 23763917486760816881676483950640434556834491550 ≤ X seedlow 15 ∧
    X seedlow 15 ≤ val 23763917486760816881676483950640434556957593765 :=
  cover_step seedlow_pos low14 _ _ (by decide +kernel)

theorem low16 :
    val 609531173255531841459464089717978346630127716465 ≤ X seedlow 16 ∧
    X seedlow 16 ≤ val 609531173255531841459464089717978346633983027466 :=
  cover_step seedlow_pos low15 _ _ (by decide +kernel)

theorem low17 :
    val 32024327636796353777255339230893700993792406337971 ≤ X seedlow 17 ∧
    X seedlow 17 ≤ val 32024327636796353777255339230893700994039726305147 :=
  cover_step seedlow_pos low16 _ _ (by decide +kernel)

theorem low18 :
    val 4038230502011222518770222380508879860526909698269180 ≤ X seedlow 18 ∧
    X seedlow 18 ≤ val 4038230502011222518770222380508879860564988732802480 :=
  cover_step seedlow_pos low17 _ _ (by decide +kernel)

theorem low19 :
    val 1483062108346970898811600913910284622536719170871357672 ≤ X seedlow 19 ∧
    X seedlow 19 ≤ val 1483062108346970898811600913910284622553794529222051005 :=
  cover_step seedlow_pos low18 _ _ (by decide +kernel)

theorem low20 :
    val 2009025979920835792949039861078527361359056391712950142003 ≤ X seedlow 20 ∧
    X seedlow 20 ≤ val 2009025979920835792949039861078527361387299448848089909156 :=
  cover_step seedlow_pos low19 _ _ (by decide +kernel)

noncomputable def seedhigh : ℝ := val 20845511122072856111300000000000000000000

theorem seedhigh_pos : 0 ≤ seedhigh := val_nonneg _

theorem high0 : val 20845511122072856111300000000000000000000 ≤ X seedhigh 0 ∧ X seedhigh 0 ≤ val 20845511122072856111300000000000000000000 := by
  simp [seedhigh,X]

theorem high1 :
    val 24519653094158984440659971015458549886547 ≤ X seedhigh 1 ∧
    X seedhigh 1 ≤ val 24519653094158984440659971015458549886550 :=
  cover_step seedhigh_pos high0 _ _ (by decide +kernel)

theorem high2 :
    val 29894891841717986749078667510201419944104 ≤ X seedhigh 2 ∧
    X seedhigh 2 ≤ val 29894891841717986749078667510201419944111 :=
  cover_step seedhigh_pos high1 _ _ (by decide +kernel)

theorem high3 :
    val 38080612099117156155792533318190867457450 ≤ X seedhigh 3 ∧
    X seedhigh 3 ≤ val 38080612099117156155792533318190867457464 :=
  cover_step seedhigh_pos high2 _ _ (by decide +kernel)

theorem high4 :
    val 51172836082822214370517873575176302123908 ≤ X seedhigh 4 ∧
    X seedhigh 4 ≤ val 51172836082822214370517873575176302123934 :=
  cover_step seedhigh_pos high3 _ _ (by decide +kernel)

theorem high5 :
    val 73406955698347145899816800194187583473017 ≤ X seedhigh 5 ∧
    X seedhigh 5 ≤ val 73406955698347145899816800194187583473066 :=
  cover_step seedhigh_pos high4 _ _ (by decide +kernel)

theorem high6 :
    val 114042082104701147518966547615591903128113 ≤ X seedhigh 6 ∧
    X seedhigh 6 ≤ val 114042082104701147518966547615591903128209 :=
  cover_step seedhigh_pos high5 _ _ (by decide +kernel)

theorem high7 :
    val 195288438655591702746417304433595026470468 ≤ X seedhigh 7 ∧
    X seedhigh 7 ≤ val 195288438655591702746417304433595026470671 :=
  cover_step seedhigh_pos high6 _ _ (by decide +kernel)

theorem high8 :
    val 376630985865927784803761691485395354885602 ≤ X seedhigh 8 ∧
    X seedhigh 8 ≤ val 376630985865927784803761691485395354886083 :=
  cover_step seedhigh_pos high7 _ _ (by decide +kernel)

theorem high9 :
    val 839834078783052356922427368306131550721742 ≤ X seedhigh 9 ∧
    X seedhigh 9 ≤ val 839834078783052356922427368306131550723054 :=
  cover_step seedhigh_pos high8 _ _ (by decide +kernel)

theorem high10 :
    val 2235837600620217887775541941440660086733231 ≤ X seedhigh 10 ∧
    X seedhigh 10 ≤ val 2235837600620217887775541941440660086737499 :=
  cover_step seedhigh_pos high9 _ _ (by decide +kernel)

theorem high11 :
    val 7390376296668982183027433144252189216684605 ≤ X seedhigh 11 ∧
    X seedhigh 11 ≤ val 7390376296668982183027433144252189216701833 :=
  cover_step seedhigh_pos high10 _ _ (by decide +kernel)

theorem high12 :
    val 31815727623413757185195940026618548371078231 ≤ X seedhigh 12 ∧
    X seedhigh 12 ≤ val 31815727623413757185195940026618548371168792 :=
  cover_step seedhigh_pos high11 _ _ (by decide +kernel)

theorem high13 :
    val 189114884149968075620122298352733223667568075 ≤ X seedhigh 13 ∧
    X seedhigh 13 ≤ val 189114884149968075620122298352733223668225344 :=
  cover_step seedhigh_pos high12 _ _ (by decide +kernel)

theorem high14 :
    val 1666794632152114620091203960734650546541878958 ≤ X seedhigh 14 ∧
    X seedhigh 14 ≤ val 1666794632152114620091203960734650546548952149 :=
  cover_step seedhigh_pos high13 _ _ (by decide +kernel)

theorem high15 :
    val 23763917486760816911296398339739459509352208180 ≤ X seedhigh 15 ∧
    X seedhigh 15 ≤ val 23763917486760816911296398339739459509475339066 :=
  cover_step seedhigh_pos high14 _ _ (by decide +kernel)

theorem high16 :
    val 609531173255531842387099564803931521755188802920 ≤ X seedhigh 16 ∧
    X seedhigh 16 ≤ val 609531173255531842387099564803931521759045011838 :=
  cover_step seedhigh_pos high15 _ _ (by decide +kernel)

theorem high17 :
    val 32024327636796353836763579989582740990059115730401 ≤ X seedhigh 17 ∧
    X seedhigh 17 ≤ val 32024327636796353836763579989582740990306493299365 :=
  cover_step seedhigh_pos high16 _ _ (by decide +kernel)

theorem high18 :
    val 4038230502011222527932508712421996726582782819818377 ≤ X seedhigh 18 ∧
    X seedhigh 18 ≤ val 4038230502011222527932508712421996726620870723107805 :=
  cover_step seedhigh_pos high17 _ _ (by decide +kernel)

theorem high19 :
    val 1483062108346970902920143169419980967791553758147046667 ≤ X seedhigh 19 ∧
    X seedhigh 19 ≤ val 1483062108346970902920143169419980967808633093415507651 :=
  cover_step seedhigh_pos high18 _ _ (by decide +kernel)

theorem high20 :
    val 2009025979920835799744668467009642601060222728499685098057 ≤ X seedhigh 20 ∧
    X seedhigh 20 ≤ val 2009025979920835799744668467009642601088472363553333319781 :=
  cover_step seedhigh_pos high19 _ _ (by decide +kernel)

theorem seed_order : seedlow ≤ seedhigh := by
  norm_num [seedlow,seedhigh,val,Q]

theorem seed_prefix {A : ℝ} (ha : A ∈ Set.Icc seedlow seedhigh) : Prefix A := by
  constructor
  · exact le_trans (by norm_num [seedlow,val,Q]) ha.1
  · exact lt_of_le_of_lt ha.2 (by norm_num [seedhigh,val,Q])

theorem seed_ready (A : ℝ) (ha : A ∈ Set.Icc seedlow seedhigh) : Ready A 20 := by
  have fl := seed_prefix (A := seedlow) ⟨le_rfl,seed_order⟩
  have fa := seed_prefix ha
  have y1 := both_same low1 high1 2 (by decide +kernel) fl fa ha
  have y2 := both_same low2 high2 2 (by decide +kernel) fl fa ha
  have y3 := both_same low3 high3 3 (by decide +kernel) fl fa ha
  have y4 := both_same low4 high4 5 (by decide +kernel) fl fa ha
  have y5 := both_same low5 high5 7 (by decide +kernel) fl fa ha
  have y6 := both_same low6 high6 11 (by decide +kernel) fl fa ha
  have y7 := both_same low7 high7 19 (by decide +kernel) fl fa ha
  have y8 := both_same low8 high8 37 (by decide +kernel) fl fa ha
  have y9 := both_same low9 high9 83 (by decide +kernel) fl fa ha
  have y10 := both_same low10 high10 223 (by decide +kernel) fl fa ha
  have y11 := both_same low11 high11 739 (by decide +kernel) fl fa ha
  have y12 := both_same low12 high12 3181 (by decide +kernel) fl fa ha
  have y13 := both_same low13 high13 18911 (by decide +kernel) fl fa ha
  have y14 := both_same low14 high14 166679 (by decide +kernel) fl fa ha
  have y15 := both_same low15 high15 2376391 (by decide +kernel) fl fa ha
  have y16 := both_same low16 high16 60953117 (by decide +kernel) fl fa ha
  have y17 := both_same low17 high17 3202432763 (by decide +kernel) fl fa ha
  have y18 := both_same low18 high18 403823050201 (by decide +kernel) fl fa ha
  have y19 := both_same low19 high19 148306210834697 (by decide +kernel) fl fa ha
  have y20 := both_same low20 high20 200902597992083579 (by decide +kernel) fl fa ha
  refine ⟨fa,?_,?_⟩
  · intro i hi hl
    interval_cases i
    · exact y1
    · exact y2
    · exact y3
    · exact y4
    · exact y5
    · exact y6
    · exact y7
    · exact y8
    · exact y9
    · exact y10
    · exact y11
    · exact y12
    · exact y13
    · exact y14
    · exact y15
    · exact y16
    · exact y17
    · exact y18
  · intro i hi hl
    interval_cases i
    · rw [y1]; exact prime2
    · rw [y2]; exact prime2
    · rw [y3]; exact prime3
    · rw [y4]; exact prime5
    · rw [y5]; exact prime7
    · rw [y6]; exact prime11
    · rw [y7]; exact prime19
    · rw [y8]; exact prime37
    · rw [y9]; exact prime83
    · rw [y10]; exact prime223
    · rw [y11]; exact prime739
    · rw [y12]; exact prime3181
    · rw [y13]; exact prime18911
    · rw [y14]; exact prime166679
    · rw [y15]; exact prime2376391
    · rw [y16]; exact prime60953117
    · rw [y17]; exact prime3202432763
    · rw [y18]; exact prime403823050201
    · rw [y19]; exact prime148306210834697
    · rw [y20]; exact prime200902597992083579

theorem base_bound : 5000 ≤ (X seedlow 20)^(C-1) :=
  first_factor (le_trans (by norm_num [val,Q]) low20.1)

theorem initial : Nonempty (Box 20) := by
  have w : X seedlow 20 + 6/10 ≤ X seedhigh 20 := by
    refine (add_le_add_left low20.2 _).trans (le_trans ?_ high20.1)
    norm_num [val,Q]
  exact ⟨⟨seedlow,seedhigh,seed_order,le_rfl,seed_ready,w,base_bound,
    by linarith only [base_bound,radius_base]⟩⟩

end PrimeExtension

theorem OMA.solution : type_of% @OMA.S_oeis_a060699.main := by
  intro H
  obtain ⟨base⟩ := PrimeExtension.initial
  exact PrimeExtension.chain H base
