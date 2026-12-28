import OMAStatements.S_mo_369172

open Finset OMA.S_mo_369172
noncomputable section
namespace Wall

variable {a : ℝ} {n i j : ℕ}

lemma ps (ha : 0 < a) : Summable (fun k : ℕ => ((k : ℝ)+1)^(-(1+a))) := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr
    (show -(1+a) < -1 by linarith))

lemma cp (ha : 0 < a) : 0 < normConst a := by
  unfold normConst
  have h := (ps ha).tsum_pos (fun i => by positivity) 0 (by norm_num)
  positivity

lemma jp (ha : 0 < a) (k : ℕ) : 0 ≤ jump a k := by
  have := cp ha
  unfold jump
  split <;> positivity

lemma js (ha : 0 < a) : HasSum (fun k => jump a (k+1)) (1/2) := by
  have h := (ps ha).hasSum.mul_left (normConst a)
  convert h using 1
  · rfl
  · ext k
    simp [jump]
  · have ht := (ps ha).tsum_pos (fun i => by positivity) 0 (by norm_num)
    unfold normConst
    field_simp


-- 在区间 0,…,n 上，P 是被杀死的转移算子，L = I - P，U 是单侧跳出概率。
def K (a : ℝ) (i j : ℕ) := jump a (Nat.dist i j)
def P (a : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range (n+1), K a i j * f j
def L (a : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) := f i - P a n f i
def U (a : ℝ) (n : ℕ) := 1/2 - ∑ k ∈ range n, jump a (k+1)
def R (n : ℕ) : ℝ := n+1
def S (a : ℝ) (n : ℕ) := R n ^ (a/2)
def J (a : ℝ) (n : ℕ) := jump a (n+1)

lemma rp (n : ℕ) : 0 < R n := by unfold R; positivity
lemma sp (a : ℝ) (n : ℕ) : 0 < S a n := Real.rpow_pos_of_pos (rp n) _
lemma sq (a : ℝ) (n : ℕ) : S a n ^ 2 = R n ^ a := by
  unfold S
  rw [pow_two, ← Real.rpow_add (rp _), add_halves]
lemma Je (a : ℝ) (n : ℕ) : J a n = normConst a / (R n * S a n ^ 2) := by
  rw [J, jump, if_neg (by omega), sq, Real.rpow_neg (by positivity), Nat.cast_add,
    Nat.cast_one, ← div_eq_mul_inv, R, Real.rpow_add (by positivity), Real.rpow_one]
lemma Ja (ha : 0 < a) : Antitone (J a) := by
  intro i j hij
  simp only [J, jump, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith)) (cp ha).le

lemma kp (ha : 0 < a) (i j : ℕ) : 0 ≤ K a i j := jp ha _
lemma kc (a : ℝ) (i j : ℕ) : K a i j = K a j i := by rw [K, K, Nat.dist_comm]
lemma splitP (hi : i ≤ n) (f : ℕ → ℝ) :
    P a n f i = (∑ k ∈ range i, J a k * f (i-1-k)) +
    ∑ k ∈ range (n-i), J a k * f (i+(k+1)) := by
  unfold P
  conv_lhs => arg 1; arg 1; rw [show n+1=i+(n-i+1) by omega]
  rw [sum_range_add, sum_range_succ' (n:=n-i), add_zero (a:=i), show K a i i = 0 by simp [K,jump], zero_mul, add_zero]
  congr 1
  · rw [← sum_range_reflect (fun j => K a i j * f j)]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [K, Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega), show i-(i-1-j)=j+1 by omega]
    rfl
  · refine sum_congr rfl fun j hj => ?_
    rw [K, Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left]
    rfl

lemma row (hi : i ≤ n) :
    (∑ j ∈ range (n+1), K a i j) = 1 - U a i - U a (n-i) := by
  have h := splitP (a:=a) hi (fun _ => 1)
  simp only [P,mul_one,J] at h
  rw [h, U,U]
  ring

lemma ub (ha : 0 < a) (n : ℕ) : R n * J a (2*n) ≤ U a n := by
  have h := (js ha).summable.sum_le_tsum (range (n+(n+1))) (fun i _ => jp ha _)
  rw [(js ha).tsum_eq, sum_range_add] at h
  unfold U
  have h' : (∑ _k ∈ range (n+1), J a (2*n)) ≤ ∑ k ∈ range (n+1), jump a (n+k+1) :=
    sum_le_sum fun k hk => Ja ha (show n+k ≤ 2*n by simp at hk; omega)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h'
  unfold R
  linarith

lemma up (ha : 0 < a) (n : ℕ) : 0 < U a n := by
  refine lt_of_lt_of_le ?_ (ub ha n)
  rw [Je]
  exact mul_pos (rp _) (div_pos (cp ha) (mul_pos (rp _) (pow_pos (sp _ _) _)))

lemma comp (ha : 0 < a) {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, g i < f i → L a n f i ≤ L a n g i) :
    ∀ i ≤ n, f i ≤ g i := by
  obtain ⟨x,hx,hm⟩ := exists_max_image (range (n+1)) (fun i => f i - g i) (by simp)
  simp only [mem_range, Nat.lt_succ_iff] at hx hm
  intro i hi
  by_contra! hh
  have hpos : 0 < f x - g x := lt_of_lt_of_le (sub_pos.mpr hh) (hm i hi)
  have he := h x hx (sub_pos.mp hpos)
  have hu : P a n f x - P a n g x ≤ (1 - U a x - U a (n-x)) * (f x - g x) := by
    rw [P,P, ← sum_sub_distrib, ← row hx, sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hm j (by simpa using hj)) (kp ha _ _)
  unfold L at he
  nlinarith [mul_pos (up ha x) hpos, mul_pos (up ha (n-x)) hpos]


def extend {n : ℕ} (f : Fin (n+1) → ℝ) (i : ℕ) : ℝ :=
  if h : i < n+1 then f ⟨i,h⟩ else 0

-- 由比较原理得单射，再用有限维性求解离散 Dirichlet 方程。
lemma solv (ha : 0 < a) (n : ℕ) (b : ℕ → ℝ) :
    ∃ f : ℕ → ℝ, ∀ i ≤ n, L a n f i = b i := by
  let A : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun := fun f i => L a n (extend f) i
      map_add' := by
        intro f g
        have he : extend (f+g) = fun i => extend f i + extend g i := by
          ext i
          simp [extend]
          split <;> simp
        ext i
        simp only [he,Pi.add_apply,L,P,mul_add,sum_add_distrib]
        ring
      map_smul' := by
        intro c f
        have he : extend (c • f) = fun i => c * extend f i := by
          ext i
          simp only [extend]
          split <;> simp
        ext i
        simp only [he,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,L,P,mul_sub,
          mul_sum, mul_left_comm c] }
  have hi : Function.Injective A := by
    intro f g h
    have he : ∀ i ≤ n, L a n (extend f) i = L a n (extend g) i :=
      fun i hi => congrFun h ⟨i,by omega⟩
    ext i
    have hh := le_antisymm
      (comp ha (fun i hi _ => (he i hi).le) i (by omega))
      (comp ha (fun i hi _ => (he i hi).ge) i (by omega))
    simpa [extend,show i.val ≤ n by omega] using hh
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hi (fun i => b i)
  exact ⟨extend f,fun i hi => congrFun hf ⟨i,by omega⟩⟩

variable (ha : 0 < a)
def V (ha : 0 < a) (n : ℕ) (b : ℕ → ℝ) := (solv ha n b).choose
lemma ve (b : ℕ → ℝ) (hi : i ≤ n) : L a n (V ha n b) i = b i :=
  (solv ha n b).choose_spec i hi

lemma vp {b : ℕ → ℝ} (hb : ∀ i ≤ n, 0 ≤ b i) (hi : i ≤ n) : 0 ≤ V ha n b i := by
  apply comp ha (f:=fun _ => 0) (g:=V ha n b) _ i hi
  intro j hj _
  rw [ve ha _ hj]
  simpa [L,P] using hb j hj

lemma dual (a : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ range (n+1), f i * L a n g i = ∑ i ∈ range (n+1), g i * L a n f i := by
  simp only [L,P,mul_sub,mul_sum,sum_sub_distrib]
  congr 1
  · apply sum_congr rfl; intros; ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [kc a j i]; ring

def delta (j i : ℕ) : ℝ := if i = j then 1 else 0
-- B 是从左端点出发的 Green 函数，T 是平均退出时间。
def B (ha : 0 < a) (n : ℕ) := V ha n (delta 0)
def T (ha : 0 < a) (n : ℕ) := V ha n (fun _ => 1)
lemma bp (n i : ℕ) (hi : i ≤ n) : 0 ≤ B ha n i :=
  vp ha (b:=delta 0) (by intros; unfold delta; split <;> norm_num) hi
lemma tp (n i : ℕ) (hi : i ≤ n) : 0 ≤ T ha n i :=
  vp ha (b:=fun _ => 1) (by intros; norm_num) hi

lemma reprV (b : ℕ → ℝ) (hi : i ≤ n) :
    V ha n b i = ∑ j ∈ range (n+1), V ha n (delta i) j * b j := by
  have he := dual a n (V ha n b) (V ha n (delta i))
  have hh (f g : ℕ → ℝ) : (∑ j ∈ range (n+1), g j * L a n (V ha n f) j)
      = ∑ j ∈ range (n+1), g j * f j :=
    sum_congr rfl fun j hj => by rw [ve ha f (show j ≤ n by simpa using hj)]
  rw [hh,hh] at he
  simpa [delta,hi] using he

lemma vm {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) {m : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    V ha m b i ≤ V ha n b i := by
  apply comp ha (f:=V ha m b) (g:=V ha n b) _ i hi
  intro j hj _
  rw [ve ha _ hj, ← ve ha b (hj.trans hm), L,L]
  apply sub_le_sub_left
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  exact fun k hk _ => mul_nonneg (kp ha _ _) (vp ha (fun i _ => hb i) (by simpa using hk))

lemma bm {m : ℕ} (hm : m ≤ n) (hi : i ≤ m) : B ha m i ≤ B ha n i :=
  vm ha (b:=delta 0) (by intro k; unfold delta; split <;> norm_num) hm hi

lemma bd (n : ℕ) : 1 ≤ B ha n 0 ∧ B ha n 0 ≤ 2 := by
  constructor
  · have h := ve ha (delta 0) (show 0 ≤ n by omega)
    change B ha n 0 - P a n (B ha n) 0 = 1 at h
    have h0 : 0 ≤ P a n (B ha n) 0 :=
      sum_nonneg fun j hj => mul_nonneg (kp ha _ _) (bp ha _ _ (by simpa using hj))
    linarith
  · apply comp ha (n:=n) (f:=B ha n) (g:=fun _ => 2) _ 0 (by omega)
    intro j hj _
    rw [B,ve ha _ hj,L,P,← sum_mul,row hj]
    by_cases h : j = 0
    · subst j
      have he : U a 0 = 1/2 := by simp [U]
      rw [he,show delta 0 0 = 1 by rfl]
      linarith [up ha (n-0)]
    · rw [show delta 0 j = 0 by simp [delta,h]]
      linarith [up ha j,up ha (n-j)]


-- 删去左端点并平移，解的修正项是 B 的常数倍。
lemma shift (b : ℕ → ℝ) (hi : i ≤ n) :
    V ha (n+1) b (i+1) = V ha n (fun j => b (j+1)) i +
      (V ha (n+1) b 0 / B ha (n+1) 0) * B ha (n+1) (i+1) := by
  let f := V ha (n+1) b
  let g := B ha (n+1)
  let c := f 0 / g 0
  let w := fun j => f (j+1) - c*g (j+1)
  have hc : c*g 0 = f 0 := div_mul_cancel₀ _ (show g 0 ≠ 0 by
    have : 1 ≤ g 0 := (bd ha _).1
    linarith)
  have hw (j : ℕ) (hj : j ≤ n) : L a n w j = b (j+1) := by
    have hf : L a (n+1) f (j+1) = b (j+1) := ve ha _ (by omega)
    have hg : L a (n+1) g (j+1) = 0 := by
      rw [show g = V ha (n+1) (delta 0) by rfl,ve ha _ (by omega)]
      simp [delta]
    have hp (v : ℕ → ℝ) : P a (n+1) v (j+1) =
        P a n (fun i => v (i+1)) j + K a (j+1) 0 * v 0 := by
      rw [P,sum_range_succ',P]
      simp only [K,Nat.dist_add_add_right]
    have hw' : P a n w j = P a n (fun i => f (i+1)) j - c*P a n (fun i => g (i+1)) j := by
      simp only [P,w,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm c]
    rw [L,hp] at hf hg
    rw [L,hw']
    dsimp only [w]
    linear_combination hf - c * hg - K a (j+1) 0 * hc
  have eqn (j : ℕ) (hj : j ≤ n) : L a n w j =
      L a n (V ha n (fun k => b (k+1))) j := (hw j hj).trans (ve ha (fun k => b (k+1)) hj).symm
  apply sub_eq_iff_eq_add.mp
  exact le_antisymm (comp ha (fun j hj _ => (eqn j hj).le) i hi)
    (comp ha (fun j hj _ => (eqn j hj).ge) i hi)

-- D 累加 B 在前 m+1 个点的质量。迭代平移公式把占用时间与两个 D 的乘积比较。
def D (ha : 0 < a) (n m : ℕ) := ∑ i ∈ range (m+1), B ha n i
lemma dp {m : ℕ} (hm : m ≤ n) : 0 ≤ D ha n m :=
  sum_nonneg fun i hi => bp ha _ _ (by simp at hi; omega)
lemma de (n : ℕ) : D ha n n = T ha n 0 := by
  rw [T,reprV ha _ (by omega)]
  simp [D,B]

lemma Tupper (hi : i ≤ n) : T ha n i ≤ T ha n 0 * D ha n i := by
  induction i generalizing n with
  | zero =>
    simp only [D,Nat.zero_add,sum_range_one]
    exact le_mul_of_one_le_right (tp ha _ _ (by omega)) (bd ha n).1
  | succ i ih =>
    obtain _|n := n
    · omega
    have hin : i ≤ n := by omega
    have hv : T ha n 0 ≤ T ha (n+1) 0 :=
      vm ha (b:=fun _ => 1) (by intros; norm_num) (by omega) (by omega)
    have hd : D ha n i ≤ D ha (n+1) i :=
      sum_le_sum fun k hk => bm ha (by omega) (by simp at hk; omega)
    change V ha (n+1) _ _ ≤ _
    rw [shift ha _ hin,D,sum_range_succ,mul_add]
    apply add_le_add
    · exact (ih hin).trans (mul_le_mul hv hd (dp ha hin) (tp ha _ _ (by omega)))
    · exact mul_le_mul_of_nonneg_right
        (div_le_self (tp ha (n+1) 0 (by omega)) (bd ha _).1) (bp ha _ _ hi)

lemma Vlower {m l k : ℕ} (hkm : m ≤ k) (hk : k+i ≤ n) (hi : i ≤ l) (hl : l+i ≤ n) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hm : m + i ≤ n)
    (hc : ∀ j ≤ m+i, 1 ≤ b j) :
    D ha k m * D ha l i ≤ 2 * V ha n b i := by
  induction i generalizing n b
  all_goals
   have hd := dp ha hkm
   have h0 : D ha k m ≤ V ha n b 0 := by
    rw [reprV ha _ (by omega)]
    calc
      _ ≤ ∑ k ∈ range (m+1), B ha n k*b k := by
        apply sum_le_sum
        intro t ht
        simp at ht
        exact (bm ha (show k ≤ n by omega) (show t ≤ k by omega)).trans
          (le_mul_of_one_le_right (bp ha n t (by omega)) (hc t (by omega)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun k hk _ => mul_nonneg (bp ha _ _ (by simpa using hk)) (hb k)
   have hq : D ha k m ≤ 2 * (V ha n b 0 / B ha n 0) := by
     rw [← mul_div_assoc,le_div_iff₀ (show 0 < B ha n 0 by linarith [(bd ha n).1])]
     nlinarith [(bd ha n).2]
  · simp only [D,Nat.zero_add,sum_range_one]
    exact (mul_le_mul_of_nonneg_left ((bm ha (show l ≤ n by omega) (Nat.zero_le l)).trans
      (bd ha n).2) hd).trans (by rw [mul_comm]; gcongr)
  · rename_i i ih
    obtain _|n := n
    · omega
    rw [show D ha l (i+1) = ∑ j ∈ range (i+1+1), B ha l j by rfl, sum_range_succ, mul_add, shift ha _ (by omega),mul_add,← mul_assoc 2 _ (B _ _ _)]
    exact add_le_add (ih (by omega) (by omega) (by omega) (fun j => b (j+1)) (fun j => hb _)
      (by omega) (fun j hj => hc _ (by omega)))
      (mul_le_mul hq (bm ha (by omega) hi) (bp ha _ _ hi) (hd.trans hq))


include ha in
lemma sm (hi : i ≤ n) : S a i ≤ S a n :=
  Real.rpow_le_rpow (rp _).le (by unfold R; gcongr) (by linarith)
variable (ha2 : a < 2)
include ha ha2
lemma sc {c : ℝ} (hc : 1 ≤ c) (hi : R i ≤ c * R n) : S a i ≤ c * S a n := by
  have hc0 : 0 < c := by linarith
  unfold S
  refine (Real.rpow_le_rpow (rp _).le hi (show 0 ≤ a/2 by linarith)).trans ?_
  rw [Real.mul_rpow hc0.le (rp _).le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hc (by linarith)) (sp _ _).le

lemma Ulo (hi : i ≤ n) : normConst a / (8 * S a n ^ 2) ≤ U a i := by
  apply le_trans _ (ub ha i)
  rw [Je, ← mul_div_assoc,div_le_div_iff₀ (by have := sp a n; positivity)
    (mul_pos (rp _) (pow_pos (sp _ _) 2))]
  have hr : R (2*i) ≤ 2*R i := by unfold R; push_cast; linarith
  have hs := sc ha ha2 (by norm_num : (1:ℝ) ≤ 2) hr
  have hc := cp ha
  have hp := sp a (2*i)
  have h := rp i
  calc
    _ ≤ normConst a * ((2*R i) * (2*S a n)^2) := by
      gcongr
      exact hs.trans (mul_le_mul_of_nonneg_left (sm ha hi) (by norm_num))
    _ = _ := by ring

def A (a : ℝ) := 1 + 64 / normConst a
-- 用区间前段的占用时间控制 D 的平方。
lemma Du {m : ℕ} (hm : m ≤ n) : D ha n m ≤ A a * S a m := by
  let b : ℕ → ℝ := fun j => if j ≤ 2*m then 1 else 0
  let c := 32 * S a m ^ 2 / normConst a
  have hc := cp ha
  have hs := sp a m
  have hc0 : 0 < c := by unfold c; positivity
  have h : V ha (n+m) b m ≤ c := by
    apply comp ha (n:=n+m) (f:=V ha (n+m) b) (g:=fun _ => c) _ m (by omega)
    intro j hj _
    rw [ve ha _ hj,L,P,← sum_mul,row hj]
    have h1 := mul_pos (up ha (n+m-j)) hc0
    unfold b
    split
    · rename_i h
      have hs' := sc ha ha2 (by norm_num : (1:ℝ) ≤ 2)
        (show R (2*m) ≤ 2*R m by unfold R; push_cast; linarith)
      have h2 : 1 ≤ U a j * c := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (Ulo ha ha2 h) hc0.le)
        have := sp a (2*m)
        unfold c
        field_simp
        nlinarith
      linarith
    · linarith [mul_pos (up ha j) hc0]
  have hd := Vlower ha hm (le_refl (n+m)) hm (le_refl (n+m)) b
    (by intro j; unfold b; split <;> norm_num) (by omega) (by intro j hj; simp [b,show j ≤ 2*m by omega])
  have hA : 64 / normConst a ≤ A a ^ 2 := by
    unfold A
    nlinarith [show 0 < 64 / normConst a by positivity]
  have hA0 : 0 < A a := by unfold A; positivity
  have hsq : D ha n m ^ 2 ≤ (A a * S a m)^2 := by
    rw [pow_two,mul_pow]
    refine hd.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    calc
      _ = (64 / normConst a) * S a m ^ 2 := by unfold c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)


omit ha ha2 in
lemma intsum (p : ℝ) (hp : p < 0) (hp' : p ≠ -1) (x : ℝ) (hx : 0 < x) (m : ℕ) :
    ∑ i ∈ range (m+1), (x+(i:ℝ)) ^ p ≤
      ((x+m)^(p+1) - x^(p+1))/(p+1) + x^p := by
  have h : AntitoneOn (fun t : ℝ => t^p) (Set.Icc x (x+m)) :=
    fun _ hu _ _ huv => Real.rpow_le_rpow_of_nonpos (hx.trans_le hu.1) huv hp.le
  have he := AntitoneOn.sum_le_integral (a:=m) h
  rw [integral_rpow (.inr ⟨hp',by rw [Set.uIcc_of_le (by simp)]; simp [hx.not_ge]⟩)] at he
  rw [sum_range_succ']
  simpa using he

omit ha ha2 in
lemma tail {p : ℝ} (hp : 0 < p) (n m : ℕ) :
    ∑ k ∈ range (m+1), R (n+k)^(-(1+p)) ≤ (1+1/p) * R n^(-p) := by
  have h := intsum (-(1+p)) (by linarith) (by linarith) _ (rp n) m
  rw [show -(1+p)+1 = -p by ring] at h
  have e (i : ℕ) : R (n+i) = R n + i := by unfold R; push_cast; ring
  simp_rw [e]
  apply h.trans
  have ht : R n^(-(1+p)) ≤ R n^(-p) :=
    Real.rpow_le_rpow_of_exponent_le (by unfold R; simp) (by linarith)
  have hx : 0 ≤ (R n + m)^(-p) := by have := rp n; positivity
  rw [div_neg, ← neg_div, neg_sub,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith [div_nonneg hx hp.le, sub_div (R n^(-p)) ((R n + m)^(-p)) p]

omit ha2 in
lemma Uhi (n : ℕ) : U a n ≤ normConst a * (1+1/a) / S a n^2 := by
  have h := (js ha).tendsto_sum_nat.comp (Filter.tendsto_atTop_mono
    (f:=fun m : ℕ => m) (g:=fun m => n+(m+1)) (fun m => by omega) Filter.tendsto_id)
  unfold U
  apply sub_le_iff_le_add.mpr
  refine le_of_tendsto h (Filter.Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply]
  rw [sum_range_add]
  rw [add_comm _ (∑ _ ∈ range n, _)]
  apply add_le_add_right
  have hc := cp ha
  have ht := mul_le_mul_of_nonneg_left (tail ha n m) hc.le
  rw [mul_sum,← mul_assoc,Real.rpow_neg (rp _).le,← div_eq_mul_inv,← sq] at ht
  simpa only [jump,Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,Nat.cast_one,R] using ht

def M (a : ℝ) := 1 + 1 / (1 - a/2)
lemma moment (n : ℕ) : (∑ k ∈ range n, J a k * R k ^ 2) ≤
    normConst a * M a * R n ^ 2 / S a n ^ 2 := by
  have hc := cp ha
  have hr := rp n
  have hh : 0 < 1-a/2 := by linarith
  have h1 := intsum (-a/2) (by linarith) (by linarith) 1 (by norm_num) n
  rw [show -a/2+1=1-a/2 by ring,Real.one_rpow,Real.one_rpow, add_comm 1 (n:ℝ)] at h1
  have hu : 1 ≤ R n ^ (1-a/2) := Real.one_le_rpow (by unfold R; simp) hh.le
  have h2 : (∑ k ∈ range n, R k ^ (-a/2)) ≤ M a * R n ^ (1-a/2) := by
    calc
      _ ≤ ∑ k ∈ range (n+1), (1+(k:ℝ)) ^ (-a/2) := by
        simp_rw [R,add_comm (1:ℝ)]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        apply h1.trans
        change (R n ^ (1-a/2)-1)/(1-a/2)+1 ≤ _
        rw [M,add_mul,one_mul,div_mul_eq_mul_div,one_mul,sub_div]
        linarith [one_div_pos.mpr hh]
  calc
    _ ≤ ∑ k ∈ range n, normConst a * R n ^ (1-a/2) * R k ^ (-a/2) := by
      refine sum_le_sum fun k hk => ?_
      have hk0 := rp k
      rw [J,jump,if_neg (by omega),Nat.cast_add,Nat.cast_one]
      change normConst a * R k ^ (-(1+a)) * R k ^ 2 ≤ _
      rw [show R k ^ 2 = R k ^ (2:ℝ) by norm_cast, mul_assoc,← Real.rpow_add hk0,
        show -(1+a)+2 = (1-a/2)+(-a/2) by ring,Real.rpow_add hk0,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hk0.le (by unfold R; gcongr; simp at hk; omega) hh.le) hc.le)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity :
        0 ≤ normConst a * R n ^ (1-a/2))).trans (le_of_eq ?_)
      rw [sq,show R n ^ 2 = R n ^ (2:ℝ) by norm_cast, mul_div_assoc, ← Real.rpow_sub hr,
        show (2:ℝ)-a = (1-a/2)+(1-a/2) by ring,Real.rpow_add hr]
      ring


omit ha ha2 in
lemma pad (f g : ℕ → ℝ) (m n : ℕ) (hf : ∀ k < m, 0 ≤ f k)
    (he : ∀ k < m, f k = g k) (hg : ∀ k, m ≤ k → g k ≤ 0) :
    ∑ k ∈ range n, g k ≤ ∑ k ∈ range m, f k := by
  by_cases h : n ≤ m
  · exact (sum_le_sum (s:=range n) (f:=g) (g:=f)
      fun k hk => (he k (by simp at hk; omega)).ge).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k hk _ => hf _ (by simpa using hk)))
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [sum_range_add]
    exact add_le_of_le_of_nonpos (sum_le_sum fun k hk => (he k (by simpa using hk)).ge)
      (sum_nonpos fun k _ => hg _ (by omega))

def Q (n : ℕ) (x : ℝ) := R n ^ 2 - (x-n)^2
def E (a : ℝ) := 2 * normConst a * ((1+1/a) + M a)
omit ha2 in
lemma Ap : 0 < A a := by have := cp ha; unfold A; positivity
lemma Ep : 0 < E a := by
  have := cp ha
  have : 0 < 1-a/2 := by linarith
  unfold E M
  positivity
-- 对称跳跃抵消二次函数的一阶项，剩余项由截断二阶矩和尾概率控制。
lemma qbound (hi : i ≤ 2*n) :
    L a (2*n) (fun j => Q n j) i ≤ E a * R n ^ 2 / S a n ^ 2 := by
  have hq (j : ℕ) (hj : j ≤ 2*n) : 0 ≤ Q n j := by
    have h : (j:ℝ) ≤ 2*n := by exact_mod_cast hj
    unfold Q R
    nlinarith [(show (0:ℝ) ≤ j by positivity)]
  have hl := pad (fun k => J a k * Q n (↑(i-1-k : ℕ)))
    (fun k => J a k * Q n (i-R k)) i n
    (fun k _ => mul_nonneg (jp ha _) (hq _ (by omega)))
    (by
      intro k hk
      have h : i-1-k+(k+1)=i := by omega
      have hh : ((i-1-k : ℕ):ℝ)+(k+1)=i := by exact_mod_cast h
      rw [R,show ((i-1-k : ℕ):ℝ)=i-(k+1) by linarith])
    (by
      intro k hk
      apply mul_nonpos_of_nonneg_of_nonpos (jp ha _)
      have h : (i:ℝ) ≤ k := by exact_mod_cast hk
      unfold Q R
      nlinarith [sq_le_sq₀ (show (0:ℝ) ≤ n+1 by positivity) (show (0:ℝ) ≤ n+(k+1)-i by linarith) |>.mpr (by linarith)])
  have hr := pad (fun k => J a k * Q n (↑(i+(k+1) : ℕ)))
    (fun k => J a k * Q n (i+R k)) (2*n-i) n
    (fun k hk => mul_nonneg (jp ha _) (hq _ (by omega)))
    (by intros; simp [R])
    (by
      intro k hk
      apply mul_nonpos_of_nonneg_of_nonpos (jp ha _)
      have h : 2*(n:ℝ) ≤ i+k := by exact_mod_cast (show 2*n ≤ i+k by omega)
      unfold Q R
      nlinarith)
  rw [L,splitP hi]
  refine (sub_le_sub_left (add_le_add hl hr) (Q n i)).trans ?_
  have he : (∑ k ∈ range n, J a k * Q n (i-R k)) +
      (∑ k ∈ range n, J a k * Q n (i+R k)) =
      (1-2*U a n) * Q n i - 2 * ∑ k ∈ range n, J a k * R k ^ 2 := by
    rw [← sum_add_distrib,show 1-2*U a n = 2 * ∑ k ∈ range n, J a k by unfold U J; ring,
      mul_assoc,← mul_sub,sum_mul,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros
    unfold Q
    ring
  rw [he]
  have ht := mul_le_mul_of_nonneg_right (Uhi ha n) (sq_nonneg (R n))
  have hu := mul_le_mul_of_nonneg_left (show Q n i ≤ R n ^ 2 by unfold Q; nlinarith)
    (up ha n).le
  unfold E
  have hm := moment ha ha2 n
  simp only [div_eq_mul_inv] at ht hm ⊢
  linarith

lemma center (n : ℕ) : S a n ^ 2 ≤ E a * T ha (2*n) n := by
  have hd := dual a (2*n) (V ha (2*n) (delta n)) (fun j => Q n j)
  have hr := rp n
  have hs := sp a n
  have h : R n^2 ≤ T ha (2*n) n * (E a * R n^2 / S a n^2) := by
    rw [T,reprV ha _ (by omega), sum_mul]
    have he : (∑ j ∈ range (2*n+1), Q n j * L a (2*n) (V ha (2*n) (delta n)) j) =
        ∑ j ∈ range (2*n+1), Q n j * delta n j :=
      sum_congr rfl fun j hj => by rw [ve ha _ (by simpa using hj)]
    rw [he] at hd
    simp [delta,show n ≤ 2*n by omega,Q] at hd
    conv_lhs => rw [← hd]
    apply sum_le_sum
    intro j hj
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (qbound ha ha2 (by simpa using hj))
      (vp ha (b:=delta n) (by intros; unfold delta; split <;> norm_num) (by simpa using hj))
  field_simp at h
  linarith

def F (a : ℝ) := 2 * (1+E a)
lemma Fp : 0 < F a := by have := Ep ha ha2; unfold F; positivity
-- 中心退出时间的下界与 Tupper 合起来给出 D 的反向估计。
lemma Dl (n : ℕ) : S a n ≤ F a * D ha n n := by
  let i := n/2
  have hi : 2*i ≤ n := by unfold i; omega
  have hh := sc ha ha2 (by norm_num : (1:ℝ) ≤ 2)
    (show R n ≤ 2*R i by
      unfold R
      have : (n:ℝ) ≤ 2*i+1 := by exact_mod_cast (show n ≤ 2*i+1 by unfold i; omega)
      linarith)
  have hv : T ha (2*i) i ≤ T ha n i :=
    vm ha (b:=fun _ => 1) (by intros; norm_num) hi (by omega)
  have hd := dp ha (le_refl n)
  have hE := Ep ha ha2
  have hd' : D ha n i ≤ D ha n n := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun j hj _ => bp ha _ _ (by simpa using hj))
  have ht : T ha (2*i) i ≤ D ha n n ^ 2 := by
    apply hv.trans
    apply (Tupper ha (by omega : i ≤ n)).trans
    rw [pow_two,← de]
    exact mul_le_mul_of_nonneg_left hd' hd
  have he : E a ≤ (1+E a)^2 := by nlinarith
  have h1 := (center ha ha2 i).trans (mul_le_mul he ht (tp ha _ _ (by omega)) (by positivity))
  rw [← mul_pow] at h1
  have h2 := le_of_sq_le_sq h1 (by positivity)
  unfold F
  linarith


def G (ha : 0 < a) (n : ℕ) := V ha (2*n) (delta n)
omit ha2
lemma gp (hi : i ≤ 2*n) : 0 ≤ G ha n i :=
  vp ha (b:=delta n) (by intros; unfold delta; split <;> norm_num) hi
lemma geq (hi : i ≤ 2*n) : L a (2*n) (G ha n) i = delta n i := ve ha _ hi
lemma mass (n : ℕ) : ∑ j ∈ range (2*n+1), G ha n j = T ha (2*n) n := by
  rw [T,reprV ha _ (by omega)]
  simp [G]

def H (a : ℝ) (i j : ℕ) := K a i j + delta i j
lemma hp (i j : ℕ) : 0 ≤ H a i j :=
  add_nonneg (kp ha _ _) (by unfold delta; split <;> norm_num)

lemma hmono {x y : ℕ} (h : Nat.dist i j ≤ Nat.dist x y) : H a x y ≤ H a i j := by
  by_cases he : i = j
  · subst i
    by_cases hxy : y = x
    · subst y; simp [H,K,delta,jump]
    have hh := up ha 1
    simp [U] at hh
    have h0 : 0 < Nat.dist x y := by unfold Nat.dist; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hu := Ja ha (Nat.zero_le k)
    simp only [H,K,delta,if_neg hxy,if_true,add_zero,hk,Nat.dist_self]
    rw [show jump a 0 = 0 by simp [jump]]
    unfold J at hu
    norm_num at hu hh ⊢
    linarith
  · have hi : 0 < Nat.dist i j := by unfold Nat.dist; omega
    have hx := hi.trans_le h
    have he' : y ≠ x := by unfold Nat.dist at hx; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    simp only [H,K,delta,if_neg he',if_neg (Ne.symm he),add_zero,hk,hl]
    exact Ja ha (show k ≤ l by omega)

lemma hsumeq (hi : i ≤ 2*n) :
    ∑ j ∈ range (2*n+1), H a i j * G ha n j = 2*G ha n i - delta n i := by
  have h := geq ha hi
  unfold L P at h
  simp [H,add_mul,sum_add_distrib,delta,hi]
  unfold delta at h
  linarith

-- 以两点的中点为轴配对，利用加上单位算子后核的单调性。
lemma gm (hij : i ≤ j) (hij' : i+j ≤ 2*n) : G ha n i ≤ G ha n j := by
  let s := ((range (2*n+1)) ×ˢ (range (2*n+1))).filter
    (fun p => p.1 ≤ p.2 ∧ p.1+p.2 ≤ 2*n)
  have hs : (i,j) ∈ s := by simp [s]; omega
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image s
    (fun p => G ha n p.1 - G ha n p.2) ⟨_,hs⟩
  by_contra! hh
  have h0 : 0 < G ha n x - G ha n y := (sub_pos.mpr hh).trans_le (hmax (i,j) hs)
  simp only [s,mem_filter,mem_product,mem_range] at hxy
  let d := G ha n x - G ha n y
  let f := fun k => (H a x k - H a y k)*G ha n k
  let b := fun k => (H a x k + H a y k)*(d/2)
  have hpair (k : ℕ) (hk : k ≤ x+y) :
      f k + f (x+y-k) ≤ b k + b (x+y-k) := by
    let l := x+y-k
    have h1 : H a x l = H a y k := by
      have eq : Nat.dist x l = Nat.dist y k := by unfold Nat.dist l; omega
      simp only [H,K,delta,eq,show l=x ↔ k=y by unfold l; omega]
    have h2 : H a y l = H a x k := by
      have eq : Nat.dist y l = Nat.dist x k := by unfold Nat.dist l; omega
      simp only [H,K,delta,eq,show l=y ↔ k=x by unfold l; omega]
    change f k + f l ≤ b k + b l
    dsimp only [f,b]
    rw [h1,h2]
    have hd : 0 < d := h0
    have h3 := mul_nonneg (hp ha x k) hd.le
    have h4 := mul_nonneg (hp ha y k) hd.le
    have hl : l+k=x+y := by unfold l; omega
    rcases le_total k l with h|h
    · have hm : G ha n k - G ha n l ≤ d := hmax (k,l) (by simp [s]; omega)
      have ht := hmono ha (show Nat.dist x k ≤ Nat.dist y k by unfold Nat.dist; omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm)]
    · have hm : G ha n l - G ha n k ≤ d := hmax (l,k) (by simp [s]; omega)
      have ht := hmono ha (show Nat.dist y k ≤ Nat.dist x k by unfold Nat.dist; omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm)]
  have hsum : (∑ k ∈ range (2*n+1), f k) ≤ ∑ k ∈ range (2*n+1), b k := by
    rw [show 2*n+1=x+y+1+(2*n-(x+y)) by omega,sum_range_add,sum_range_add b]
    apply add_le_add
    · have ht := sum_le_sum (s:=range (x+y+1)) fun k hk => hpair k (by simpa using hk)
      rw [sum_add_distrib,sum_add_distrib] at ht
      have hr (g : ℕ → ℝ) : (∑ k ∈ range (x+y+1), g (x+y-k)) =
          ∑ k ∈ range (x+y+1), g k := by simpa using sum_range_reflect g (x+y+1)
      rw [hr,hr] at ht
      linarith
    · refine sum_le_sum fun k hk => ?_
      simp at hk
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono ha
        (show Nat.dist y (x+y+1+k) ≤ Nat.dist x (x+y+1+k) by unfold Nat.dist; omega)))
        (gp ha (by omega))).trans (mul_nonneg (add_nonneg (hp ha _ _) (hp ha _ _)) (div_nonneg h0.le (by norm_num)))
  have hu (t : ℕ) (ht : t ≤ 2*n) : (∑ k ∈ range (2*n+1), H a t k) < 2 := by
    simp only [H,sum_add_distrib,row ht,delta,sum_ite_eq',mem_range,Nat.lt_succ_iff,ht,if_true]
    linarith [up ha t,up ha (2*n-t)]
  have hdel : delta n x ≤ delta n y := by
    unfold delta; split_ifs <;> first | omega | norm_num
  simp only [f,b,sub_mul,sum_sub_distrib, hsumeq ha (show x ≤ 2*n by omega),
    hsumeq ha (show y ≤ 2*n by omega)] at hsum
  rw [← sum_mul, sum_add_distrib] at hsum
  have hlt := mul_lt_mul_of_pos_right (add_lt_add (hu x (by omega)) (hu y (by omega))) h0
  unfold d at hsum
  linarith


omit ha in
lemma Lmul (a c : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    L a n (fun j => c*f j) i = c*L a n f i := by
  simp only [L,P,mul_sub,mul_sum,mul_left_comm c]

omit ha in
lemma cut {m : ℕ} (hm : m ≤ n) (a : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    L a m f i = L a n f i +
      ∑ k ∈ range (n-m), K a i (m+1+k) * f (m+1+k) := by
  have he := sum_range_add (fun j => K a i j * f j) (m+1) (n-m)
  rw [show m+1+(n-m)=n+1 by omega] at he
  rw [L,L,P,P,he]; ring

include ha2
lemma tl (hi : i ≤ n) : S a n * S a i ≤ (2 * F a^2) * T ha (2*n) i := by
  have hv : D ha n n * D ha i i ≤ 2 * T ha (2*n) i :=
    Vlower ha le_rfl (by omega) le_rfl (by omega) (fun _ => 1)
      (fun _ => zero_le_one) (by omega) (by intros; exact le_rfl)
  calc
    _ ≤ F a * D ha n n * (F a * D ha i i) :=
      mul_le_mul (Dl ha ha2 _) (Dl ha ha2 _) (sp _ _).le ((sp _ _).le.trans (Dl ha ha2 _))
    _ = F a^2 * (D ha n n * D ha i i) := by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (F a))]

def W (a : ℝ) := 2 * A a ^ 2
omit ha2 in
lemma wp : 0 < W a := by have := Ap ha; unfold W; positivity
lemma tu (hi : i ≤ 2*n) : T ha (2*n) i ≤ W a * S a n * S a i := by
  apply (Tupper ha hi).trans
  rw [← de]
  have h := sc ha ha2 (by norm_num : (1:ℝ) ≤ 2)
    (show R (2*n) ≤ 2*R n by unfold R; push_cast; linarith)
  have hp := Ap ha
  have he := (Du ha ha2 (le_refl (2*n))).trans (mul_le_mul_of_nonneg_left h hp.le)
  apply (mul_le_mul he (Du ha ha2 hi) (dp ha hi) ((dp ha le_rfl).trans he)).trans
  unfold W
  exact le_of_eq (by ring)

lemma massU (n : ℕ) : T ha (2*n) n ≤ W a * S a n ^ 2 := by
  rw [pow_two,← mul_assoc]
  exact tu ha ha2 (by omega)

omit ha ha2 in
lemma rscale (n : ℕ) : R n ≤ 4 * R (n/4) := by
  have : (n:ℝ) ≤ 4*(↑(n/4 : ℕ):ℝ)+3 := by exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
  unfold R; linarith

lemma sscale (n : ℕ) : S a n ≤ 4 * S a (n/4) := sc ha ha2 (by norm_num) (rscale n)

lemma jbound {l : ℕ} {c : ℝ} (hc : 1 ≤ c) (h : R n ≤ c * R l) :
    J a l * S a n ^ 2 ≤ c ^ 3 * normConst a / R n := by
  have hs := sc ha ha2 hc h
  have hp := sp a n
  have hr := rp n
  have hl := rp l
  have hsl := sp a l
  have hn := cp ha
  have hc0 : 0 < c := by linarith
  rw [Je,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hr]
  calc
    _ ≤ normConst a * (c * S a l)^2 * (c * R l) := by gcongr
    _ = _ := by ring

lemma jlow (n : ℕ) : normConst a / (8 * R n) ≤ J a (2*n) * S a n ^ 2 := by
  have hr : R (2*n) ≤ 2 * R n := by unfold R; push_cast; linarith
  have hs := sc ha ha2 (by norm_num : (1:ℝ) ≤ 2) hr
  have h1 := rp n
  have h2 := rp (2*n)
  have h3 := sp a (2*n)
  have h4 := cp ha
  rw [Je,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ normConst a * ((2*R n)*(2*S a n)^2) := by gcongr
    _ = _ := by ring

omit ha2 in
lemma side (hn : 0 < n) :
    T ha (2*n) n ≤ 2 * ∑ k ∈ range (2*n-2*(n/4)), G ha n (2*(n/4)+1+k) := by
  let l := 2*(n/4)
  have he := sum_range_add (G ha n) (l+1) (2*n-l)
  have hl : 2*l ≤ n := by unfold l; omega
  have hs : l < n := by omega
  rw [show l+1+(2*n-l)=2*n+1 by omega,mass] at he
  rw [he]
  have h : (∑ j ∈ range (l+1), G ha n j) ≤
      ∑ k ∈ range (2*n-l), G ha n (l+1+k) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (f:=fun k => G ha n (l+1+k)) (range_mono (by omega : l+1 ≤ 2*n-l))
      (fun k hk _ => gp ha (by simp at hk; omega)))
    exact sum_le_sum fun j hj => gm ha (by omega) (by simp at hj; omega)
  change _ ≤ 2 * ∑ k ∈ range (2*n-l), G ha n (l+1+k)
  linarith

def Z (a : ℝ) := normConst a / (16 * E a)
lemma zp : 0 < Z a := by have := cp ha; have := Ep ha ha2; unfold Z; positivity
-- 截短区间后，远处活点的贡献为近墙 Green 函数提供下界。
lemma gl (hn : 0 < n) (hi : i ≤ n/4) :
    Z a / R n * T ha (2*(n/4)) i ≤ G ha n i := by
  let l := 2*(n/4)
  apply comp ha (n:=l) (f:=fun i => Z a / R n * T ha l i) (g:=G ha n) _ i
    (by unfold l; omega)
  intro j hj _
  have hlt : l < n := by unfold l; omega
  rw [Lmul,T,ve ha _ hj,mul_one,cut (show l ≤ 2*n by omega),geq ha (by omega),
    show delta n j = 0 by simp [delta,show j ≠ n by omega],zero_add]
  have hc := cp ha
  have hr := rp n
  have he := Ep ha ha2
  have hJ : 0 ≤ J a (2*n) := jp ha _
  calc
    _ = (normConst a / (8*R n))/(2*E a) := by unfold Z; ring
    _ ≤ (J a (2*n) * S a n ^ 2)/(2*E a) :=
      div_le_div_of_nonneg_right (jlow ha ha2 _) (by positivity)
    _ ≤ J a (2*n) * ∑ k ∈ range (2*n-l), G ha n (l+1+k) := by
      rw [div_le_iff₀ (by positivity)]
      have hh : S a n ^ 2 ≤ E a * (2 * ∑ k ∈ range (2*n-l), G ha n (l+1+k)) :=
        (center ha ha2 n).trans (mul_le_mul_of_nonneg_left (side ha hn) he.le)
      linarith [mul_le_mul_of_nonneg_left hh hJ]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      simp at hk
      apply mul_le_mul_of_nonneg_right _ (gp ha (by omega))
      rw [K,Nat.dist_eq_sub_of_le (by omega),show l+1+k-j=(l+k-j)+1 by omega]
      exact Ja ha (by omega : l+k-j ≤ 2*n)


omit ha ha2 in
lemma block {m l : ℕ} (f : ℕ → ℝ) (hf : ∀ i ≤ n, 0 ≤ f i) (h : m+l ≤ n+1) :
    (∑ j ∈ range l, f (m+j)) ≤ ∑ j ∈ range (n+1), f j := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono h)
    (fun j hj _ => hf _ (by simpa using hj))
  rw [sum_range_add] at hh
  exact (le_add_of_nonneg_left (sum_nonneg (fun j hj => hf j (by simp at hj; omega)))).trans hh

def Y (a : ℝ) := (32 * F a ^ 2 + 64 * normConst a) * W a
omit ha2 in
lemma yp : 0 < Y a := by
  have := wp ha
  have := cp ha
  unfold Y; positivity

lemma outer (hi : n/4 ≤ i) (hj : i ≤ 2*(n/4)) :
    G ha n i ≤ Y a / R n * T ha (2*n) i := by
  have hi' : i ≤ n := by omega
  have hm : R (n/4) * G ha n i ≤ T ha (2*n) n := by
    rw [← mass]
    refine le_trans ?_ (block _ (fun j hj => gp ha hj)
      (show i+(n/4+1) ≤ 2*n+1 by omega))
    have hh : (∑ _k ∈ range (n/4+1), G ha n i) ≤ ∑ k ∈ range (n/4+1), G ha n (i+k) :=
      sum_le_sum fun k hk => gm ha (by omega) (by simp at hk; omega)
    simpa [R] using hh
  have hg := gp ha (show i ≤ 2*n by omega)
  have ht := tp ha (2*n) i (by omega)
  have hw := wp ha
  have hr := rp n
  have hc := cp ha
  have hs := sp a n
  have h1 : S a n ≤ 4 * S a i :=
    (sscale ha ha2 _).trans (mul_le_mul_of_nonneg_left (sm ha hi) (by norm_num))
  have h2 : S a n ^ 2 ≤ 8 * F a ^ 2 * T ha (2*n) i := by
    linarith [tl ha ha2 hi',mul_le_mul_of_nonneg_left h1 hs.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  unfold Y
  linarith [mul_le_mul_of_nonneg_right (rscale n) hg, massU ha ha2 n,
    mul_le_mul_of_nonneg_left h2 hw.le,mul_nonneg (mul_nonneg hc.le hw.le) ht]

-- 先控制外层，再在内层用比较原理得到相应的上界。
lemma gu (hi : i ≤ n/4) : G ha n i ≤ Y a / R n * T ha (2*n) i := by
  let l := 2*(n/4)
  have hl : l ≤ 2*n := by unfold l; omega
  have hr := rp n
  have hy := yp ha
  apply comp ha (n:=l) (f:=G ha n) (g:=fun j => Y a / R n * T ha (2*n) j) _ i
    (by unfold l; omega)
  intro j hj h
  have hj' : j < n/4 := lt_of_not_ge (fun h' => (outer ha ha2 h' hj).not_gt h)
  have hjn : j ≤ 2*n := by omega
  rw [Lmul,cut hl a (T ha (2*n)),cut hl a (G ha n),geq ha hjn,
    show delta n j = 0 by simp [delta,show j ≠ n by omega],zero_add,
    show L a (2*n) (T ha (2*n)) j = 1 from ve ha (fun _ => 1) hjn]
  have ht : 0 ≤ ∑ k ∈ range (2*n-l), K a j (l+1+k) * T ha (2*n) (l+1+k) :=
    sum_nonneg fun k hk => mul_nonneg (kp ha _ _) (tp ha _ _ (by simp at hk; omega))
  have hw := wp ha
  have hJ : 0 ≤ J a (n/4) := jp ha _
  calc
    _ ≤ J a (n/4) * ∑ k ∈ range (2*n-l), G ha n (l+1+k) := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (gp ha (by simp at hk; omega))
      have hlj : j ≤ l := hj
      rw [K,Nat.dist_eq_sub_of_le (by omega),show l+1+k-j=(l+k-j)+1 by omega]
      exact Ja ha (show n/4 ≤ l+k-j by unfold l; omega)
    _ ≤ J a (n/4) * ∑ k ∈ range (2*n+1), G ha n k :=
        mul_le_mul_of_nonneg_left (block _ (fun k hk => gp ha hk) (by omega)) hJ
    _ ≤ J a (n/4) * (W a * S a n ^ 2) := by
      rw [mass]
      exact mul_le_mul_of_nonneg_left (massU ha ha2 n) hJ
    _ ≤ Y a / R n := by
      have hh := jbound ha ha2 (by norm_num : (1:ℝ) ≤ 4) (rscale n)
      rw [le_div_iff₀ hr] at hh ⊢
      unfold Y
      linarith [mul_le_mul_of_nonneg_right hh hw.le,mul_nonneg (sq_nonneg (F a)) hw.le]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right ht)

omit ha2
lemma lp (n t i : ℕ) : 0 ≤ live a n t i := by
  induction t generalizing i with
  | zero => rw [live]; split <;> norm_num
  | succ t ih =>
    rw [live]
    split
    · exact sum_nonneg fun j _ => mul_nonneg (ih _) (jp ha _)
    · exact le_rfl

lemma bounded (n t : ℕ) (hi : i ≤ 2*n) :
    (∑ k ∈ range t, live a n k i) ≤ G ha n i := by
  induction t generalizing i with
  | zero => simpa using gp ha hi
  | succ t ih =>
    rw [sum_range_succ']
    have he := geq ha hi
    rw [L] at he
    have hv : live a n 0 i = delta n i := by rw [live]; rfl
    rw [hv,← he,add_sub_left_comm]
    simp only [live,hi,if_true]
    rw [sum_comm]
    have hb : (∑ j ∈ range (2*n+1), ∑ k ∈ range t, live a n k j * jump a (Nat.dist j i))
        ≤ P a (2*n) (G ha n) i := by
      apply sum_le_sum
      intro j hj
      rw [← sum_mul,mul_comm,K,Nat.dist_comm i j]
      exact mul_le_mul_of_nonneg_left (ih (by simpa using hj)) (jp ha _)
    linarith

-- 先控制时间部分和，再用方程的唯一性把无穷和与有限维解等同。
lemma gv (n : ℕ) (hi : i ≤ 2*n) : green a n i = G ha n i := by
  have hs (i : ℕ) (hi : i ≤ 2*n) : Summable (fun t => live a n t i) :=
    summable_of_sum_range_le (fun t => lp ha n t i) (fun t => bounded ha n t hi)
  have he (j : ℕ) (hj : j ≤ 2*n) : L a (2*n) (green a n) j = L a (2*n) (G ha n) j := by
    rw [geq ha hj,L]
    have ht : HasSum (fun t => live a n (t+1) j) (P a (2*n) (green a n) j) := by
      have hx (k : ℕ) (hk : k ∈ range (2*n+1)) :
          HasSum (fun t => live a n t k * jump a (Nat.dist k j))
            (K a j k * green a n k) := by
        rw [K,Nat.dist_comm,mul_comm]
        exact (hs k (by simpa using hk)).hasSum.mul_right _
      simpa only [live,hj,if_true,P] using hasSum_sum hx
    have h := (hs j hj).tsum_eq_zero_add
    rw [ht.tsum_eq,live] at h
    change green a n j = delta n j + P a (2*n) (green a n) j at h
    linarith
  exact le_antisymm (comp ha (fun j hj _ => (he j hj).le) i hi)
    (comp ha (fun j hj _ => (he j hj).ge) i hi)


variable {d : ℕ}
def near (a : ℝ) (n d : ℕ) := S a n / (R n * S a d)
def far (a : ℝ) (n d : ℕ) := S a n ^ 2 / (R d * S a d ^ 2)
omit ha in
lemma pn (a : ℝ) (n d : ℕ) : 0 < near a n d :=
  div_pos (sp _ _) (mul_pos (rp _) (sp _ _))
omit ha in
lemma pf (a : ℝ) (n d : ℕ) : 0 < far a n d :=
  div_pos (pow_pos (sp _ _) _) (mul_pos (rp _) (pow_pos (sp _ _) _))

omit ha in
lemma prof (a : ℝ) (n d : ℕ) : profile a n d =
    if d ≤ n then near a n d else far a n d := by
  unfold profile near far
  rw [sq,sq]
  change (if d ≤ n then R n ^ (a/2-1) * R d ^ (-(a/2)) else
    R n ^ a * R d ^ (-(1+a))) = _
  rw [Real.rpow_sub (rp _),Real.rpow_one, Real.rpow_neg (rp d).le,
    Real.rpow_neg (rp d).le,Real.rpow_add (rp d) 1 a,Real.rpow_one]
  unfold S
  split <;> ring

lemma nf (hd : d ≤ n) : near a n d ≤ far a n d := by
  have hr : R d ≤ R n := by unfold R; gcongr
  have h := rp d
  have h' := rp n
  have hs := sp a d
  have ht := sp a n
  unfold near far
  field_simp
  gcongr
  exact sm ha hd

lemma ex (n d : ℕ) :
    exitMass a n d = ∑ j ∈ range (2*n+1), G ha n j * J a (d+j) := by
  unfold exitMass
  exact sum_congr rfl fun j hj => by rw [gv ha n (by simpa using hj),J,Nat.add_comm j d]

lemma fu (n d : ℕ) : exitMass a n d ≤ T ha (2*n) n * J a d := by
  rw [ex ha,← mass,sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (Ja ha (show d ≤ d+j by omega)) (gp ha (by simpa using hj))

lemma weighted (m d : ℕ) : (∑ j ∈ range (m+1), S a j * J a (d+j)) ≤
    normConst a * (1 + 1/(a/2)) / S a d := by
  have hc := cp ha
  have ht := mul_le_mul_of_nonneg_left (tail (show 0 < a/2 by linarith) d m) hc.le
  rw [mul_sum,← mul_assoc,Real.rpow_neg (rp _).le,← div_eq_mul_inv] at ht
  apply le_trans _ ht
  refine sum_le_sum fun j hj => ?_
  have hs := sp a (d+j)
  have hr := rp (d+j)
  calc
    _ ≤ S a (d+j)*J a (d+j) :=
      mul_le_mul_of_nonneg_right (sm ha (by omega)) (jp ha _)
    _ = _ := by
      rw [Je,Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_one]
      change _ = normConst a * (R (d+j)*S a (d+j))⁻¹
      field_simp

include ha2
def Cfar (a : ℝ) := W a * normConst a
omit ha2 in
lemma cfp : 0 < Cfar a := mul_pos (wp ha) (cp ha)
lemma farUp (n d : ℕ) : exitMass a n d ≤ Cfar a * far a n d := by
  apply (fu ha n d).trans
  apply (mul_le_mul_of_nonneg_right (massU ha ha2 n) (show 0 ≤ J a d from jp ha _)).trans
  rw [Je,Cfar,far]
  exact le_of_eq (by ring)

def cfar (a : ℝ) := normConst a / (9^3 * E a)
lemma cfl : 0 < cfar a := by
  have := cp ha; have := Ep ha ha2
  unfold cfar; positivity

lemma farLo (hd : n/4 ≤ d) : cfar a * far a n d ≤ exitMass a n d := by
  have hr : R (d+2*n) ≤ 9 * R d := by
    have hh : R n ≤ 4 * R d :=
      (rscale n).trans (mul_le_mul_of_nonneg_left (by unfold R; gcongr) (by norm_num))
    unfold R at *
    push_cast
    linarith
  have hs := sc ha ha2 (by norm_num : (1:ℝ) ≤ 9) hr
  have hc := cp ha
  have he := Ep ha ha2
  have h1 := rp d
  have h2 := rp (d+2*n)
  have h3 := sp a d
  have h4 := sp a (d+2*n)
  have h5 := sp a n
  have h6 := tp ha (2*n) n (by omega)
  calc
    _ = (S a n ^ 2 / E a) * (normConst a / ((9*R d)*(9*S a d)^2)) := by
      unfold cfar far; ring
    _ ≤ T ha (2*n) n * J a (d+2*n) := by
      rw [Je]
      exact mul_le_mul ((div_le_iff₀ he).mpr (by linarith [center ha ha2 n]))
        (by gcongr) (by positivity) h6
    _ ≤ _ := by
      rw [ex ha,← mass,sum_mul]
      apply sum_le_sum
      intro j hj
      simp at hj
      exact mul_le_mul_of_nonneg_left (Ja ha (by omega)) (gp ha hj)

def Cnear (a : ℝ) := Y a * W a * (normConst a * (1+1/(a/2))) + 4^3 * Cfar a
omit ha2 in
lemma cnp : 0 < Cnear a := by
  have := cfp ha; have := yp ha; have := wp ha; have := cp ha
  unfold Cnear; positivity

lemma nearUp (hd : d ≤ n) : exitMass a n d ≤ Cnear a * near a n d := by
  let l := n/4
  have hc := cp ha
  have hw := wp ha
  have hy := yp ha
  have hs := sp a n
  have hsd := sp a d
  have hr := rp n
  have hl : l ≤ 2*n := by unfold l; omega
  have hsplit := sum_range_add (fun j => G ha n j * J a (d+j)) (l+1) (2*n-l)
  rw [show l+1+(2*n-l) = 2*n+1 by omega] at hsplit
  rw [ex ha,hsplit,Cnear,add_mul]
  apply add_le_add
  · calc
      _ ≤ (Y a / R n * (W a * S a n)) *
          ∑ j ∈ range (l+1), S a j * J a (d+j) := by
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        simp at hj
        have h := (gu ha ha2 hj).trans (mul_le_mul_of_nonneg_left
          (tu ha ha2 (by omega : j ≤ 2*n)) (by positivity))
        rw [← mul_assoc,← mul_assoc] at h
        exact (mul_le_mul_of_nonneg_right h (show 0 ≤ J a (d+j) from jp ha _)).trans
          (le_of_eq (by ring))
      _ ≤ (Y a / R n * (W a * S a n)) * (normConst a * (1+1/(a/2)) / S a d) :=
        mul_le_mul_of_nonneg_left (weighted ha _ _) (by positivity)
      _ = _ := by unfold near; ring
  · have hp : 0 ≤ J a l := jp ha _
    calc
      _ ≤ J a l * ∑ k ∈ range (2*n-l), G ha n (l+1+k) := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Ja ha (by omega)) (gp ha (by simp at hk; omega))
      _ ≤ J a l * ∑ k ∈ range (2*n+1), G ha n k :=
        mul_le_mul_of_nonneg_left (block _ (fun k hk => gp ha hk) (by omega)) hp
      _ ≤ W a * (J a l * S a n^2) := by
        rw [mass,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (massU ha ha2 n) hp
      _ ≤ W a * (4^3*normConst a / R n) :=
        mul_le_mul_of_nonneg_left (jbound ha ha2 (by norm_num) (rscale n)) hw.le
      _ = 4^3 * Cfar a * (1/R n) := by unfold Cfar; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by have := cfp ha; positivity)
        unfold near
        field_simp
        exact sm ha hd

def cnear (a : ℝ) := Z a * normConst a / (1024 * F a ^ 2)
lemma cnl : 0 < cnear a := by
  have := zp ha ha2
  have := cp ha
  have := Fp ha ha2
  unfold cnear
  positivity

-- 只对从 ⌊d/4⌋ 到 2⌊d/4⌋ 的活点求和。这一段在 d = 0 时仍含端点。
lemma nearLo (hd : d < n/4) : cnear a * near a n d ≤ exitMass a n d := by
  let l := d/4
  have hl : l ≤ n/4 := by unfold l; omega
  have hl' : 2*l ≤ d := by unfold l; omega
  have hr := rp n
  have hr' := rp d
  have hS := sp a n
  have hS' := sp a d
  have hz := zp ha ha2
  have hf := Fp ha ha2
  have hc := cp ha
  have hT : (S a n / 4) * (S a d / 4) / (2 * F a ^ 2) ≤ T ha (2*(n/4)) l := by
    rw [div_le_iff₀ (by positivity),mul_comm (T _ _ _)]
    refine le_trans ?_ (tl ha ha2 hl)
    exact mul_le_mul (by linarith [sscale ha ha2 n])
      (by change S a d / 4 ≤ S a (d/4); linarith [sscale ha ha2 d])
      (by positivity) (sp _ _).le
  have hG := (mul_le_mul_of_nonneg_left hT (show 0 ≤ Z a / R n by positivity)).trans
    (gl ha ha2 (by omega : 0 < n) hl)
  have hJ : normConst a / (8 * R d) / S a d ^ 2 ≤ J a (2*d) :=
    (div_le_iff₀ (by positivity)).mpr (jlow ha ha2 d)
  rw [ex ha]
  calc
    _ = R d / 4 * (Z a / R n * ((S a n / 4) * (S a d / 4) / (2 * F a ^ 2))) *
        (normConst a / (8 * R d) / S a d ^ 2) := by
      unfold cnear near
      field_simp
      ring
    _ ≤ R l * G ha n l * J a (2*d) := by
      have hg := gp ha (show l ≤ 2*n by omega)
      exact mul_le_mul (mul_le_mul (by change R d / 4 ≤ R (d/4); linarith [rscale d])
        hG (by positivity) (rp _).le) hJ (by positivity) (mul_nonneg (rp _).le hg)
    _ = ∑ _k ∈ range (l+1), G ha n l * J a (2*d) := by
      simp [R,mul_assoc]
    _ ≤ ∑ k ∈ range (l+1), G ha n (l+k) * J a (d+(l+k)) := by
      apply sum_le_sum
      intro k hk
      simp at hk
      exact mul_le_mul (gm ha (by omega) (by omega)) (Ja ha (by omega))
        (jp ha _) (gp ha (by omega))
    _ ≤ _ := block (fun j => G ha n j * J a (d+j))
      (fun j hj => mul_nonneg (gp ha hj) (jp ha _)) (by omega)

end Wall

open Wall

theorem OMA.solution : type_of% @OMA.S_mo_369172.main := by
  intro a ha ha2
  refine ⟨min (cnear a) (cfar a), max (Cnear a) (Cfar a),
    lt_min (cnl ha ha2) (cfl ha ha2), (cnp ha).trans_le (le_max_left _ _), ?_⟩
  intro n d
  rw [prof]
  split
  · rename_i hd
    constructor
    · rcases lt_or_ge d (n/4) with h|h
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pn a n d).le).trans
          (nearLo ha ha2 h)
      · exact (mul_le_mul (min_le_right _ _) (nf ha hd) (pn a n d).le (cfl ha ha2).le).trans
          (farLo ha ha2 h)
    · exact (nearUp ha ha2 hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pn a n d).le)
  · rename_i hd
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (pf a n d).le).trans
      (farLo ha ha2 (by omega)), (farUp ha ha2 n d).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pf a n d).le)⟩
