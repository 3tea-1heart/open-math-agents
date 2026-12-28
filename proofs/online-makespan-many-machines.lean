import OMAStatements.S_online_makespan_many_machines
import Mathlib

/-!
# 在线调度的严格下界

采用 Xiao–Tan (arXiv:2611.32565) 的分阶段停止方法和 Correia
(doi:10.5281/zenodo.25273497) 的几何历史上界。这里的关键改动是交替执行
自适应阶段和固定阶段。所有有限装箱数据均由本证明的整数检查器重新验证。

反设任意大分母均有相应算法。Reach 表示在任意大的尺度和分母下可以实现的状态，
它允许使用有理数作业。机器有限，因此在任一给定作业之后至少有一种决策仍可实现。

在自适应阶段，根据所选机器原先的负载，在几何区间中逐步分离两类作业。
阈值为 X，令 δ = X - L。至少 2054 个作业至多为 X - 3δ/4，
它们全落在原本较重的机器上。因此所有机器负载仍至少增加 X。
紧接着的固定阶段能把这些较小作业两两同一个新作业装箱，
并将末批大作业和容量各减 δ。growth 证明了两阶段合起来的进展。
有限末段最终要求 24001 个作业占用不同的机器。

装箱检查器以 48 位为一栏，每栏存一类作业的整数大小或数量。
证书的每个 15 位数表示连续使用同一装法的机器数。findIdx 仅选择候选栏，
正确性来自对扣除数量和总负载的检查，无需假定选择规则最优。
-/
namespace Schedule

def radix : ℕ := 281474976710656
def dig (x j : ℕ) := Nat.mod (Nat.shiftRight x (Nat.mul 48 j)) radix

def findIdx (w u c a : ℕ) : ℕ :=
  let t := Nat.shiftRight (Nat.land (Nat.land (Nat.sub (Nat.mul u (Nat.add 140737488355328 a)) w)
     (Nat.add c (Nat.mul u 140737488355327))) (Nat.mul u 140737488355328)) 47
  Nat.div (Nat.mod (Nat.sub t (Nat.land t (Nat.sub t 1))) 79228162514263774643590529025) 281474976710655

def strictN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | t+1 => f (Nat.succ t)

theorem strictN_eq {α : Type} (n : ℕ) (f : ℕ → α) : strictN n f = f n := by
  cases n <;> rfl

def fill (w u l r : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0, _, c => c
 | k+1, a, c =>
   let j := min l (findIdx w u c a)
   if j = 0 then c else
   let x := dig w j
   let n := min (Nat.div (dig c j) r) (Nat.div a x)
   strictN (Nat.sub c (Nat.mul (Nat.mul n r) (Nat.pow radix j))) fun c' => strictN (Nat.sub a (Nat.mul n x)) fun a' => fill w u l r k a' c'

def checkBins (w u l a : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, _, c => c == 0
 | k+1, m, q, c =>
   if q = 0 then c == 0 else
   let r := Nat.mod q 32768
   if r ≤ m then
     strictN (fill w u l r 16 a c) fun c' =>
     strictN (Nat.div q 32768) fun q' =>
     strictN (Nat.sub m r) fun m' => checkBins w u l a k m' q' c'
   else false


theorem digit_eq (x j : ℕ) : dig x j = x / radix^j % radix := by
  change (x >>> (48*j)) % radix = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem digit_sub (c j r : ℕ) (h : r ≤ dig c j) (i : ℕ) :
    dig c i = dig (c - r*radix^j) i + if i = j then r else 0 := by
  have b : 0 < radix := by decide
  simp only [digit_eq] at *
  have le := h.trans (Nat.mod_le _ _)
  have le' := (Nat.le_div_iff_mul_le (pow_pos b j)).mp le
  let d := c - r * radix^j
  have he : c = d + r * radix^j := (Nat.sub_add_cancel le').symm
  have de : c / radix^j = d / radix^j + r := by
    conv => lhs; rw [he, Nat.add_mul_div_right _ _ (pow_pos b j)]
  have dm : c / radix^j % radix = d / radix^j % radix + r := by
    have h₁ := Nat.mod_add_div (c / radix^j) radix
    have eq : d / radix^j = (c / radix^j % radix - r) + radix * (c / radix^j / radix) := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show c / radix^j % radix - r < radix by
      have := Nat.mod_lt (c / radix^j) b
      omega)]
    omega
  change c / radix^i % radix = d / radix^i % radix + _
  split
  · subst i; exact dm
  rename_i hn
  rw [add_zero]
  rcases lt_or_gt_of_ne hn with hi | hi
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hi)
    have eq : c = d + (r*radix^l) * radix * radix^i := by
      rw [he, hl, pow_add, pow_succ]; ring
    rw [eq, Nat.add_mul_div_right _ _ (pow_pos b i), Nat.add_mul_mod_self_right]
  · have h₁ := Nat.mod_add_div (c / radix^j) radix
    have h₂ := Nat.mod_add_div (d / radix^j) radix
    have h₃ : c / radix^j / radix = d / radix^j / radix := by
      apply Nat.eq_of_mul_eq_mul_left b
      omega
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from hi)
    rw [hl,pow_add,pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      h₃, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_assoc]

def invt (w c : ℕ) : ℕ → Multiset ℕ
 | 0 => 0
 | k+1 => invt w c k + (dig c (k+1)) • {dig w (k+1)}

theorem invt_sub (w c j r : ℕ) (h : r ≤ dig c j) (k : ℕ) (hj : 0 < j) (hk : j ≤ k) :
    invt w c k = invt w (c - r*radix^j) k + r • {dig w j} := by
  have H (l : ℕ) (hl : l < j) : invt w c l = invt w (c - r*radix^j) l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [invt, invt, ih (by omega), digit_sub c j r h, if_neg (ne_of_lt hl), add_zero]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [invt, invt]
    by_cases e : k+1 = j
    · subst j
      rw [H k (by omega), digit_sub c (k+1) r h, if_pos rfl, add_smul, add_assoc]
    · rw [ih (by omega), digit_sub c j r h (k+1), if_neg e, add_zero, add_right_comm]

inductive Bins (a : ℕ) : ℕ → Multiset ℕ → Prop
 | nil (m) : Bins a m 0
 | add {r m : ℕ} {s t : Multiset ℕ} (hs : s.sum ≤ a) (ht : Bins a m t) :
     Bins a (m+r) (t + r • s)


theorem fill_spec (w u l r k a c : ℕ) :
    ∃ s : Multiset ℕ, s.sum ≤ a ∧
      invt w c l = invt w (fill w u l r k a c) l + r • s := by
  induction k generalizing a c with
  | zero => exact ⟨0, by simp, by simp [fill]⟩
  | succ k ih =>
    rw [fill]; dsimp only
    split
    · exact ⟨0, by simp, by simp⟩
    rename_i e
    rw [strictN_eq,strictN_eq]
    let j := min l (findIdx w u c a)
    let x := dig w j
    let n := min (dig c j / r) (a / x)
    have hn : n * r ≤ dig c j :=
      (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
    have ht : n * x ≤ a :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    obtain ⟨s,hs,eq⟩ := ih (a-n*x) (c-n*r*radix^j)
    refine ⟨s + n • {x}, ?_, ?_⟩
    · rw [Multiset.sum_add,Multiset.sum_nsmul,Multiset.sum_singleton,smul_eq_mul]; omega
    · rw [invt_sub w c j (n*r) hn l (Nat.pos_of_ne_zero e) (min_le_left _ _), eq,
        smul_add, smul_smul, Nat.mul_comm r n, add_assoc]
      rfl

theorem check_spec (w u l a k m q c : ℕ) (h : checkBins w u l a k m q c = true) :
    Bins a m (invt w c l) := by
  have nilcase (b : ℕ) : Bins a b (invt w 0 l) := by
    have ee (i : ℕ) : invt w 0 i = 0 := by
      induction i <;> simp_all [invt,digit_eq]
    rw [ee]
    exact .nil _
  induction k generalizing m q c with
  | zero =>
    simp [checkBins] at h
    subst c; exact nilcase _
  | succ k ih =>
    rw [checkBins] at h
    split at h
    · simp at h; subst c; exact nilcase _
    dsimp only at h
    split at h
    · rename_i hr
      rw [strictN_eq,strictN_eq,strictN_eq] at h
      obtain ⟨s,hs,e⟩ := fill_spec w u l (q%32768) 16 a c
      rw [e, ← Nat.sub_add_cancel hr]
      exact Bins.add hs (ih _ _ _ h)
    · contradiction


abbrev M : ℕ := 24000
abbrev B := Multiset ℚ
abbrev V := Fin M → ℚ

def put (v : V) (i : Fin M) (x : ℚ) : V :=
  fun j => v j + if i = j then x else 0

inductive Alloc : B → V → Prop
 | zero : Alloc 0 0
 | add {s : B} {v : V} (p : Alloc s v) (i : Fin M) (x : ℚ) :
    Alloc (s + {x}) (put v i x)

theorem Alloc.pop {s : B} {v : V} {x : ℚ} (p : Alloc (s + {x}) v) :
    ∃ u i, Alloc s u ∧ v = put u i x := by
  generalize he : s + {x} = t at p
  induction p generalizing s with
  | zero =>
    have := congrArg Multiset.card he
    simp at this
  | @add t v h i y ih =>
    by_cases e : x = y
    · subst y
      have e' := add_right_cancel he
      subst s
      exact ⟨v, i, h, rfl⟩
    have hx : x ∈ t := by
      have hh : x ∈ t + ({y} : B) := he ▸ (by simp : x ∈ s + ({x} : B))
      simpa [e] using hh
    obtain ⟨a,ha⟩ := Multiset.exists_cons_of_mem hx
    rw [← Multiset.singleton_add,add_comm] at ha
    obtain ⟨u,j,p,eq⟩ := ih ha.symm
    have hs : s = a + {y} := by
      apply add_right_cancel (b := ({x} : B))
      rw [he,ha,add_right_comm]
    subst v s
    refine ⟨_,j,p.add i y,?_⟩
    funext k; simp only [put,add_right_comm]

def Dom (s t : B) : Prop :=
  ∀ (a : B) (v : V), Alloc (a+t) v → ∃ w, Alloc (a+s) w ∧ w ≤ v

theorem Dom.refl (s : B) : Dom s s := fun _ v p => ⟨v,p,le_rfl⟩

theorem Dom.trans {s t u : B} (h : Dom s t) (g : Dom t u) : Dom s u := by
  intro a v p
  obtain ⟨w,p,e⟩ := g a v p
  obtain ⟨z,q,f⟩ := h a w p
  exact ⟨z,q,f.trans e⟩

theorem Dom.add {s t u v : B} (h : Dom s t) (g : Dom u v) : Dom (s+u) (t+v) := by
  intro a w p
  rw [← add_assoc] at p
  obtain ⟨z,hz,ez⟩ := g _ _ p
  rw [add_right_comm] at hz
  obtain ⟨y,hy,ey⟩ := h _ _ hz
  rw [add_right_comm, add_assoc] at hy
  exact ⟨y,hy,ey.trans ez⟩

theorem Dom.mul {s t : B} (h : Dom s t) (n : ℕ) : Dom (n • s) (n • t) := by
  induction n with
  | zero => simp [Dom.refl]
  | succ n ih => simpa only [succ_nsmul] using ih.add h

theorem Dom.one {s : B} {x : ℚ} (h : s.sum ≤ x) : Dom s {x} := by
  intro a v p
  obtain ⟨u,i,q,rfl⟩ := p.pop
  have go (t : B) : Alloc (a+t) (put u i t.sum) := by
    induction t using Multiset.induction_on with
    | empty =>
      have e : put u i 0 = u := by funext j; simp [put]
      simpa [e] using q
    | cons y t ih =>
      rw [← Multiset.singleton_add, add_comm ({y} : B), ← add_assoc,
        Multiset.sum_add, Multiset.sum_singleton]
      convert ih.add i y using 1
      funext j
      simp [put,add_assoc,ite_add_ite]
  refine ⟨_,go s,fun j => ?_⟩
  simp only [put]; split <;> linarith

theorem Dom.unit {x y : ℚ} (h : x ≤ y) : Dom {x} {y} := Dom.one (by simpa)
theorem Dom.drop {x : ℚ} (h : 0 ≤ x) : Dom 0 {x} := Dom.one (by simpa)

def Fits (s : B) (T : ℚ) := Dom s (M • ({T} : B))


open OMA.S_online_makespan_many_machines

def raw (J : List ℕ) (f : ℕ → Fin M) (i : Fin M) : ℕ :=
  ((List.range J.length).filter fun k => f k = i).foldl (fun s k => s + J.getD k 0) 0

theorem raw_append (J : List ℕ) (x : ℕ) (f g : ℕ → Fin M)
    (e : ∀ k < J.length, g k = f k) (i : Fin M) :
    raw (J ++ [x]) g i = raw J f i + if g J.length = i then x else 0 := by
  have eq (k : ℕ) (h : k < J.length) : (J ++ [x]).getD k 0 = J.getD k 0 := by
    simp [List.getD, List.getElem?_append_left h]
  have H (l : List ℕ) (h : ∀ k ∈ l, k < J.length) (s : ℕ) :
      (l.filter (fun k => g k = i)).foldl (fun a k => a + (J ++ [x]).getD k 0) s =
      (l.filter (fun k => f k = i)).foldl (fun a k => a + J.getD k 0) s := by
    induction l generalizing s with
    | nil => rfl
    | cons k l ih =>
      simp only [List.forall_mem_cons] at h
      simp only [List.filter_cons, e k h.1]
      split <;> simp only [List.foldl_cons,eq k h.1,ih h.2]
  have hx : (J ++ [x]).getD J.length 0 = x := by simp [List.getD]
  unfold raw
  simp only [List.length_append,List.length_singleton,List.range_succ,List.filter_append,
    List.foldl_append,H (List.range J.length) (by simp)]
  by_cases h : g J.length = i <;> simp [h]

def amount (d : ℕ) (x : ℕ) : ℚ := x / (d : ℚ)

theorem online_step (J : List ℕ) (x d : ℕ) (f : List ℕ → ℕ → Fin M) :
    (fun i => amount d (loads M f (J ++ [x]) i)) =
    put (fun i => amount d (loads M f J i)) (f J x) (amount d x) := by
  let g (k : ℕ) := f ((J ++ [x]).take k) ((J ++ [x]).getD k 0)
  have h (k : ℕ) (hk : k < J.length) : g k = f (J.take k) (J.getD k 0) := by
    simp [g,List.take_append_of_le_length hk.le,List.getD,List.getElem?_append_left hk]
  have hg : g J.length = f J x := by simp [g,List.getD]
  funext i
  change amount d (raw _ g i) = _
  rw [raw_append J x _ g h,hg]
  unfold put amount loads raw
  split <;> simp [add_div]

def items (d : ℕ) (J : List ℕ) : B := ↑(J.map (amount d))

theorem offline {d : ℕ} {J : List ℕ} {v : V} (h : Alloc (items d J) v) :
    ∃ f : ℕ → Fin M, ∀ i, amount d (raw J f i) = v i := by
  induction J using List.reverseRecOn generalizing v with
  | nil =>
    change Alloc 0 _ at h
    generalize e : (0 : B) = t at h
    cases h with
    | zero => exact ⟨fun _ => 0, by simp [raw,amount]⟩
    | add => have := congrArg Multiset.card e; simp at this
  | append_singleton J x ih =>
    have e : items d (J ++ [x]) = items d J + {amount d x} := by simp [items,← Multiset.coe_add]
    rw [e] at h
    obtain ⟨u,i,q,rfl⟩ := h.pop
    obtain ⟨f,hf⟩ := ih q
    let g k := if k = J.length then i else f k
    refine ⟨g,fun j => ?_⟩
    rw [raw_append J x f g (by intros k hk; simp [g,ne_of_lt hk]), put, ← hf j]
    have hg : g J.length = i := by simp [g]
    rw [hg]
    split <;> simp [amount,add_div]

theorem allBins (T : ℚ) : Alloc (M • ({T} : B)) (fun _ => T) := by
  have H (s : Finset (Fin M)) :
      Alloc (s.card • ({T} : B)) (fun i => if i ∈ s then T else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.zero_def] using Alloc.zero
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, succ_nsmul]
      convert ih.add i T using 1
      funext j
      by_cases h : i = j
      · subst j; simp [put,hi]
      · simp [put,h,Ne.symm h]
  simpa using H Finset.univ

def Valid (n : ℕ) (f : List ℕ → ℕ → Fin M) :=
  ∀ J T, Opt M J T → ∀ i, 9*n * loads M f J i ≤ (17*n+1)*T

def Reach (s : B) (v : V) :=
  ∀ N : ℕ, ∃ (n d : ℕ) (f : List ℕ → ℕ → Fin M) (J : List ℕ),
    N ≤ n ∧ N.factorial ∣ d ∧ 0 < d ∧ Valid n f ∧ Dom (items d J) s ∧
      (fun i => amount d (loads M f J i)) = v

theorem Reach.mono {s t v} (h : Reach s v) (e : Dom s t) : Reach t v := by
  intro N
  obtain ⟨n,d,f,J,a,b,c,k,u,w⟩ := h N
  exact ⟨n,d,f,J,a,b,c,k,u.trans e,w⟩

theorem Reach.step {s v} (h : Reach s v) (x : ℚ) (hx : 0 ≤ x) :
    ∃ i, Reach (s+{x}) (put v i x) := by
  by_contra! H
  unfold Reach at H
  push Not at H
  choose N e using H
  let L := x.den + ∑ i, N i
  obtain ⟨n,d,f,J,a,b,c,k,u,w⟩ := h L
  have de : x.den ∣ d := (Nat.dvd_factorial x.den_pos (show x.den ≤ L by unfold L; omega)).trans b
  obtain ⟨z,hz⟩ := de
  let y := x.num.toNat*z
  have xy : amount d y = x := by
    unfold amount y
    rw [div_eq_iff (by positivity : (d:ℚ) ≠ 0), hz,Nat.cast_mul,Nat.cast_mul,← mul_assoc,
      Rat.mul_den_eq_num]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)]
  let i := f J y
  have le : N i ≤ L := by
    exact le_trans (Finset.single_le_sum (f := N) (by simp) (Finset.mem_univ i)) (Nat.le_add_left _ _)
  apply e i n d f (J ++ [y]) (le.trans a) ((Nat.factorial_dvd_factorial le).trans b) c k
  · simpa [items,xy,← Multiset.coe_add] using u.add (Dom.refl {x})
  · rw [online_step, w, xy]


theorem Reach.bound {s v T} (h : Reach s v) (p : Fits s T) (ht : 0 ≤ T) (i : Fin M) :
    9 * v i ≤ 17 * T := by
  by_contra! hi
  obtain ⟨N,hN⟩ := exists_nat_gt (T / (9 * v i - 17 * T))
  obtain ⟨n,d,f,J,a,b,c,k,u,w⟩ := h N
  obtain ⟨z,hz,hzt⟩ := u.trans p 0 _ (by rw [zero_add]; exact allBins T)
  rw [zero_add] at hz
  obtain ⟨g,hg⟩ := offline hz
  have op : Opt M J ⌊T * d⌋₊ := by
    refine ⟨g,fun j => ?_⟩
    change raw J g j ≤ _
    apply Nat.le_floor
    have ee := (hg j).le.trans (hzt j)
    exact (div_le_iff₀ (by positivity : (0:ℚ) < d)).mp ee
  have hn := (div_lt_iff₀ (by linarith : 0 < 9 * v i - 17*T)).mp
    (hN.trans_le (Nat.cast_le.mpr a : (N:ℚ) ≤ n))
  have hk : (9:ℚ)*n*loads M f J i ≤ (17*n+1)*↑⌊T*d⌋₊ := by exact_mod_cast k _ _ op i
  have he := congrFun w i
  change amount d (loads M f J i) = v i at he
  have ee := (div_eq_iff (by positivity : (d:ℚ) ≠ 0)).mp he
  rw [ee] at hk
  have hh := hk.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ T*d))
    (by positivity))
  linarith [mul_lt_mul_of_pos_right hn (show (0:ℚ) < d by positivity)]

theorem start (h : ¬ (type_of% @OMA.S_online_makespan_many_machines.main)) : Reach 0 0 := by
  intro N
  have h' : Competitive M (17*(N+1)+1) (9*(N+1)) := by
    by_contra hc
    exact h ⟨M,_,_,by decide, by positivity, by omega,hc⟩
  obtain ⟨f,hf⟩ := h'
  exact ⟨N+1,N.factorial,f,[],by omega,dvd_refl _,Nat.factorial_pos _,hf,Dom.refl _,by
    funext i; simp [loads,amount]⟩


abbrev Row := List (ℕ × ℕ)

def jobs : Row → Multiset ℕ
 | [] => 0
 | (x,n)::t => n • ({x} : Multiset ℕ) + jobs t

def enc (f : ℕ × ℕ → ℕ) : Row → ℕ
 | [] => 0
 | a::s => radix * (f a + enc f s)

def small (s : Row) : Bool := s.all fun a => a.1 < radix && a.2 < radix

theorem dig_cons (f : ℕ × ℕ → ℕ) (a : ℕ × ℕ) (s : Row)
    (hf : f a < radix) (j : ℕ) :
    dig (enc f (a::s)) (j+1) = if j=0 then f a else dig (enc f s) j := by
  rw [digit_eq,enc,pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide : 0 < radix)]
  cases j with
  | zero =>
    cases s <;> simp [enc,Nat.mod_eq_of_lt hf,Nat.add_mul_mod_self_left]
  | succ j =>
    rw [digit_eq,pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    cases s <;> simp [enc,Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt hf,Nat.mul_div_cancel_left _ (by decide : 0 < radix)]

theorem invt_encode (s : Row) (h : small s = true) :
    invt (enc Prod.fst s) (enc Prod.snd s) s.length = jobs s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [small,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have e (k : ℕ) : invt (enc Prod.fst (a::s)) (enc Prod.snd (a::s)) (k+1) =
        a.2 • ({a.1} : Multiset ℕ) + invt (enc Prod.fst s) (enc Prod.snd s) k := by
      induction k with
      | zero => simp [invt,dig_cons Prod.fst a s h.1.1,dig_cons Prod.snd a s h.1.2]
      | succ k hk =>
        rw [invt,hk,dig_cons Prod.snd a s h.1.2,dig_cons Prod.fst a s h.1.1,
          if_neg (Nat.succ_ne_zero _),if_neg (Nat.succ_ne_zero _),add_assoc]
        rfl
    rw [List.length_cons,e,ih h.2]; cases a; rfl


def verifies (s : Row) (a m q : ℕ) : Bool :=
  small s &&
  strictN (enc Prod.fst s) fun w =>
  strictN (enc Prod.snd s) fun c =>
  strictN (enc (fun _ => 1) s) fun u =>
  strictN s.length fun l =>
  strictN a fun b =>
  checkBins w u l b 800 m q c

theorem verifies_ok {s a m q} (h : verifies s a m q = true) : Bins a m (jobs s) := by
  simp only [verifies,strictN_eq,Bool.and_eq_true] at h
  rw [← invt_encode s h.1]
  exact check_spec _ _ _ _ _ _ _ _ h.2


abbrev Entry := ℕ × ℕ × ℕ × ℕ
abbrev Script := List Entry

def after : Row → Script → Row
 | s, [] => s
 | s, (x,n,_,_)::t => after ((x,n)::s) t

def verified (m : ℕ) : Row → Script → Bool
 | _, [] => true
 | s, (x,n,a,q)::t =>
    verifies ((x,n)::s) a m q && verified m ((x,n)::s) t

theorem glue {m : ℕ} {s : Row} {r t : Script} (h : verified m s r = true)
    (e : verified m (after s r) t = true) : verified m s (r ++ t) = true := by
  induction r generalizing s with
  | nil => exact e
  | cons y r ih =>
    rcases y with ⟨x,n,a,q⟩
    rw [verified,Bool.and_eq_true] at h
    rw [List.cons_append, verified, Bool.and_eq_true]
    exact ⟨h.1,ih h.2 e⟩

def pattern (t : Script) : Row := t.map (fun z => (z.1,z.2.1))

def count (s : Row) := (s.map Prod.snd).sum

theorem jobs_append (s t : Row) : jobs (s++t) = jobs s + jobs t := by
  induction s with
  | nil => simp [jobs]
  | cons a s ih => cases a; simp [jobs,ih,add_assoc]

theorem after_jobs (s : Row) (r : Script) :
    jobs (after s r) = jobs s + jobs (pattern r) := by
  induction r generalizing s with
  | nil => simp [after,pattern,jobs]
  | cons e t ih =>
    rcases e with ⟨x,n,a,q⟩
    rw [after,ih]
    simp [jobs,pattern,add_assoc,add_comm]


def above (v : V) (b : ℚ) := (Finset.univ.filter fun i => b ≤ v i).card

theorem above_le (v : V) (b : ℚ) : above v b ≤ M :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem above_all {v : V} {b : ℚ} (h : M ≤ above v b) : ∀ i, b ≤ v i := by
  unfold above at h
  have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun i => b ≤ v i) Finset.univ) (by simpa using h)
  intro i
  have hh := Finset.mem_univ i
  rw [← e] at hh
  exact (Finset.mem_filter.mp hh).2

theorem put_ge (v : V) (i : Fin M) {x : ℚ} (hx : 0 ≤ x) : v ≤ put v i x := by
  intro j; unfold put; split <;> linarith

theorem above_mono {u v : V} {b c : ℚ} (h : u ≤ v) (e : c ≤ b) :
    above u b ≤ above v c := by
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans ((Finset.mem_filter.mp hj).2.trans (h j))⟩

theorem increase {u v : V} {b c : ℚ} (h : u ≤ v) (e : c ≤ b)
    (i : Fin M) (l : u i < b) (r : c ≤ v i) :
    above u b + 1 ≤ above v c := by
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans ((Finset.mem_filter.mp hj).2.trans (h j))⟩
  · intro f
    exact l.not_ge (Finset.mem_filter.mp (f (Finset.mem_filter.mpr ⟨Finset.mem_univ i,r⟩))).2

theorem many {s : B} {v : V} {b x T : ℚ} (n : ℕ) (h : Reach s v)
    (hx : 0 ≤ x) (ht : 0 ≤ T) (p : Fits (s+n • ({x} : B)) T)
    (g : 17*T < 9*(b+x)) (l : ∀ i, b ≤ v i + x) :
    ∃ w, Reach (s+n • ({x} : B)) w ∧ v ≤ w ∧ above v b + n ≤ above w b := by
  induction n generalizing s v with
  | zero => exact ⟨v, by simpa, le_rfl, by simp⟩
  | succ n ih =>
    rw [succ_nsmul,← add_assoc] at p ⊢
    have e : Dom (s+n • ({x} : B)) (s+n • ({x} : B)+{x}) := by
      simpa using (Dom.refl (s+n • ({x} : B))).add (Dom.drop hx)
    obtain ⟨w,hw,le,a⟩ := ih h (e.trans p) l
    obtain ⟨i,hi⟩ := hw.step x hx
    have hv := hi.bound p ht i
    have u := put_ge w i hx
    simp only [put,if_true] at hv
    have z := increase u (le_refl b) i (by linarith) (by simp only [put,if_true]; linarith [le i,l i])
    exact ⟨_,hi, le.trans u, by omega⟩


abbrev cut : ℕ := 34100000000
abbrev D : ℕ := 10000000000

def price (z b : ℚ) (x : ℕ) : ℚ :=
  z * x + if cut ≤ x then b else 0

def bag (s : Row) (z b : ℚ) := (jobs s).map (price z b)

theorem bag_cons (x n : ℕ) (s : Row) (z b : ℚ) :
    bag ((x,n)::s) z b = n • ({price z b x} : B) + bag s z b := by
  simp [bag,jobs,Multiset.map_nsmul]

theorem bag_append (s t : Row) (z b : ℚ) :
    bag (s++t) z b = bag s z b + bag t z b := by simp [bag,jobs_append]

theorem price_sum (z b : ℚ) (hb : 0 ≤ b) (s : Multiset ℕ)
    (hs : b = 0 ∨ s.sum < 2 * cut) :
    (s.map (price z b)).sum ≤ price z b s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [price,cut]
  | cons x t ih =>
    rw [Multiset.sum_cons] at hs
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    apply le_trans (add_le_add_right (ih (by exact hs.imp_right (by omega))) _)
    simp only [price, Nat.cast_add, mul_add]
    by_cases h : b = 0
    · simp [h]
    · have ho := hs.resolve_left h
      split_ifs <;> first | omega | linarith

theorem Bins.dom {a m s} (h : Bins a m s) {z b : ℚ} (hz : 0 ≤ z) (hb : 0 ≤ b)
    (ha : b = 0 ∨ a < 2*cut) :
    Dom (s.map (price z b)) (m • ({z * a + b} : B)) := by
  induction h with
  | nil m =>
    simpa using (Dom.drop (show 0 ≤ z * (a : ℚ) + b by positivity)).mul m
  | @add r m s t he _ ih =>
    rw [Multiset.map_add,Multiset.map_nsmul,add_smul]
    apply ih.add
    apply Dom.mul
    apply Dom.one
    apply le_trans (price_sum z b hb s (ha.imp_right (he.trans_lt ·)))
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he : (s.sum : ℚ) ≤ a) hz
    unfold price
    split <;> linarith


def qualifies (u b : ℕ) (regular : Bool) (e : Entry) : Bool :=
  let x := e.1
  let a := e.2.2.1
  x ≥ u && (17*a < 9*(b+x)) && (!regular || (cut ≤ x && a < 2*cut))

theorem proceed {s : Row} {r : Script} {v : V} {z b u T : ℚ}
    {J : B} (hv : Reach J v) (dom : Dom J (bag s z b)) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hk : verified M s r = true)
    (hp : ∀ e ∈ r,
      let x := price z b e.1
      let a := e.2.2.1
      (b = 0 ∨ a < 2*cut) ∧ 0 ≤ x ∧ u ≤ x ∧ 17 * (z*a+b) < 9*(T+x))
    (hmin : ∀ i, T ≤ v i + u) :
    ∃ w, Reach (J + bag (pattern r) z b) w ∧ v ≤ w ∧
      above v T + count (pattern r) ≤ above w T := by
  induction r generalizing s v J with
  | nil => exact ⟨v,by simpa [bag,pattern,jobs],le_rfl,by simp [pattern,count]⟩
  | cons e t ih =>
    rcases e with ⟨x,n,a,q⟩
    rw [verified,Bool.and_eq_true] at hk
    obtain ⟨ha,hx,hu,ht⟩ := hp _ (List.mem_cons_self ..)
    have p : Fits (J + n • ({price z b x} : B)) (z*a+b) := by
      have H := (verifies_ok hk.1).dom hz hb ha
      change Dom (bag _ z b) _ at H
      rw [bag_cons,add_comm] at H
      exact (dom.add (Dom.refl _)).trans H
    obtain ⟨w,hw,he,hl⟩ := many n hv hx (by positivity) p ht (by
      intro i; exact (hmin i).trans (by gcongr))
    have d : Dom (J + n • ({price z b x} : B)) (bag ((x,n)::s) z b) := by
      rw [bag_cons,add_comm]; exact (Dom.refl _).add dom
    obtain ⟨y,hy,ey,ly⟩ := ih hw d hk.2 (fun f h => hp f (List.mem_cons_of_mem _ h))
      (fun i => (hmin i).trans (by gcongr; exact he i))
    refine ⟨y,?_,he.trans ey,?_⟩
    · change Reach (J + bag ((x,n)::pattern t) z b) _
      rwa [bag_cons,← add_assoc]
    have l : count (pattern ((x,n,a,q)::t)) = n + count (pattern t) := by
      simp [pattern,count]
    rw [l, ← add_assoc]
    exact le_trans (Nat.add_le_add_right hl _) ly


def R : ℕ → ℚ
 | 0 => 4
 | n+1 => R n * R n

theorem R_ge (n : ℕ) : 4 ≤ R n := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [R]; nlinarith

-- 在前 n 次决策中用二分法隔开原先负载较高的机器。
set_option maxHeartbeats 1500000 in
theorem separate {s : B} {v : V} {Y L U K : ℚ} (n : ℕ)
    (h : Reach s v) (hl : ∀ i, Y ≤ v i)
    (_hL : 0 ≤ L) (hk : 0 ≤ K)
    (hp : Fits (s + n • ({U} : B)) K)
    (hs : 17*K < 9*(Y+L+L))
    (G : ℚ) (hg : Y+U ≤ G+L) (gl : G ≤ Y+L)
    (lo hi : ℚ) (hlo : L < lo) (hhi : hi ≤ U)
    (hw : R n * (lo-L) ≤ hi-L) :
    ∃ (a : ℚ) (w : V) (k : ℕ),
       4*(lo-L) ≤ a-L ∧ a ≤ hi ∧ k ≤ n ∧ v ≤ w ∧
       above v (Y+hi) + n ≤ above w (Y+a) ∧
       above v G + n ≤ above w G + k ∧
       Reach (s + k • ({(3*L+a)/4} : B) + (n-k) • ({U} : B)) w := by
  induction n generalizing s v lo hi with
  | zero =>
    rw [R] at hw
    exact ⟨hi,v,0,hw,le_rfl,le_rfl,le_rfl,by simp,by simp,by simpa⟩
  | succ n ih =>
    rw [R,mul_assoc] at hw
    let x := L + R n * (lo-L)
    have xl : 4*(lo-L) ≤ x-L := by
      unfold x; linarith [mul_le_mul_of_nonneg_right (R_ge n) (sub_nonneg.mpr hlo.le)]
    have dx : L < x := by linarith
    have xu : R n * (x-L) ≤ hi-L := by simpa only [x,add_sub_cancel_left] using hw
    have ux : x ≤ hi := by
      linarith [mul_le_mul_of_nonneg_right (R_ge n) (sub_nonneg.mpr dx.le)]
    have hx : 0 ≤ x := by linarith
    obtain ⟨i,hh⟩ := h.step x hx
    let u := put v i x
    have le : v ≤ u := put_ge _ _ hx
    have dn : Dom {x} ({U} : B) := Dom.unit (by linarith)
    have p : Fits (s+{x}+n • ({U} : B)) K := by
      rw [succ_nsmul',← add_assoc] at hp
      exact (((Dom.refl s).add dn).add (Dom.refl _)).trans hp
    have ip : Fits (s+{x}) K :=
      (show Dom (s+{x}) (s+{x}+n • ({U} : B)) by
        simpa using (Dom.refl (s+{x})).add ((Dom.drop (show 0 ≤ U by linarith)).mul n)).trans p
    have hv := hh.bound ip hk i
    have ei : u i = v i + x := by simp [u,put]
    rw [show put v i x i = v i + x by simp [put]] at hv
    have old : v i < Y+L := by linarith
    have low : ∀ j, Y ≤ u j := fun j => (hl j).trans (le j)
    by_cases g : G ≤ v i
    · obtain ⟨a,w,k,ha,hb,hn,lw,ca,cb,r⟩ :=
        ih hh low p x hi dx hhi xu
      change above u _ + n ≤ _ at ca cb
      have d := increase le (le_refl (Y+hi)) i (by linarith) (by linarith)
      have dd := above_mono le (le_refl G)
      refine ⟨a,w,k+1,by linarith,hb,by omega,le.trans lw,by omega,by omega,?_⟩
      rw [succ_nsmul',Nat.succ_sub_succ_eq_sub,← add_assoc]
      exact r.mono ((((Dom.refl s).add (Dom.unit (show x ≤ (3*L+a)/4 by linarith))).add
        (Dom.refl _)).add (Dom.refl _))
    · obtain ⟨a,w,k,ha,hb,hn,lw,ca,cb,r⟩ :=
        ih hh low p lo x hlo (by linarith) (by simp [x])
      change above u _ + n ≤ _ at ca cb
      have d := increase le (le_refl G) i (lt_of_not_ge g) (by linarith [hl i])
      have dd := increase le (show Y+x ≤ Y+hi by linarith) i (by linarith) (by linarith [hl i])

      refine ⟨a,w,k,ha,by linarith,by omega,le.trans lw,?_,by omega,?_⟩
      · omega
      · rw [Nat.succ_sub hn,succ_nsmul',← add_assoc,add_right_comm s]
        exact r.mono ((((Dom.refl s).add dn).add (Dom.refl _)).add (Dom.refl _))


def top : Row := [(15865105572,206),(15498595308,71),(14765457479,19),(14398888564,159),(14032319649,27),(13665750734,198),(13299181819,87),(12932612904,260),(12566043989,355),(12199475074,95),(12097901760,798),(11832906159,134),(11466337244,135),(11099768329,552),(10733199414,300),(10366630499,39),(10325900587,2777)]
def bulk : Row := [(4652523629,206),(4545042613,71),(4330046182,19),(4222547966,159),(4115049751,27),(4007551535,198),(3900053320,87),(3792555104,260),(3685056889,355),(3577558673,95),(3547771778,798),(3470060458,134),(3362562242,135),(3255064027,552),(3147565811,300),(3040067596,39),(3028123340,2777),(2932552180,17788),(1364376431,206),(1332857072,71),(1269808265,19),(1238283861,159),(1206759458,27),(1175235055,198),(1143710652,87),(1112186248,260),(1080661845,355),(1049137441,95),(1040402281,798),(1017613038,134),(986088635,135),(954564231,552),(923039828,300),(891515425,39),(888012710,2777),(859985977,17788),(400110391,206),(390867177,71),(372377791,19),(363133098,159),(353888405,27),(344643712,198),(335399019,87),(326154325,260),(316909632,355),(307664939,95),(305103309,798),(298420246,134),(289175553,135),(279930860,552),(270686167,300),(261441474,39),(260414285,2777),(252195302,17788)]
def bottom : Row := [(117334426,206),(114623806,71),(109201699,19),(106490645,159),(103779591,27),(101068538,198),(98357484,87),(95646430,260),(92935376,355),(90224323,95),(89473112,798),(87513269,134),(84802215,135),(82091162,552),(79380108,300),(76669054,39),(76367826,2777),(73957567,17788)]
def tailR : Row := [(48686484,24000)]
def old := bulk ++ bottom ++ tailR
def rest := top ++ old
def hist := top ++ (10000002933,17788)::old
def smallH := top ++ (10000002933,15734)::old
def front := (34100010000,17788)::hist

-- 每个四元组依次给出作业大小、数量、前缀容量和装箱证书。
def firstQ : ℕ := 448791893105474680532543313630248772242552297506805580293641948409210744220579803429595085789026661981995661355825914072182084302076362263111907059893200320662815817013698563747291402501560276152421650047859737674877238627672277176778078435890405431944480446937155202294382753675853471267930891730866727438742588143956404598637035405874494199699286505369523243603418569621488315328677495005507372346402587187861814300092629041983680117432894920741596683707873215892761981196501898306348728967777745416615871264501950375525944122472703791858416140808382669598918566432755181863122766193066087
def lastQ : ℕ := 729809585554978647485280322018148338628937637985049908273264542249834824326101851261576848995053133281088643816472638395516829151440580651918543921342681120738225859552918229688947465444095130210120672121437532860589767198885172168682823491412544448875535906544854143286135083317494064826078282400854966835000003104961914761688098814657967842954649164153472821673738944970569571569560643883976388257379558206811848283218429464882832533812032125147477576592453557991808893153174026254917310725651569575814296145738061866045124690973455484129966265964527687
def middle : Script := [
  (35211311000,2777,44100085823,2182027556663780207803864365095171778369436819941665698098950238955581551071421622287490512638888384683213722194742622483772734218202344782394515505697264424261239974836904925767059770828279621391210074473063018804880582335135021842643624217404741889481485639978304447201279430591083039985864333558379093667785019304787678034996473501827742387354190325807884384920672348939667462008055079446754980030696352444685314177265250774874797122906939146827389096147526466315653265446718035818891441696576169116964021344165687401153315881379266719),
  (35350200000,39,44173615294,1891452903559555442069780414451653191310447161476205997805416824346526765720161906287894409491676781125455657373825321739370664874100686354222194011280693609895294317034469341368590444840712340495000053780291348711427414395077507887231192185331487853297381728773071239115905291494775525625032862677982830757010112212870348868730026188702068853076612963660918432202680509089191043272506284797782734511630595305122663621206409042195521102976402598314431036205976098455279602367239010212456935154247461114737858363322138651),
  (36600200000,300,44835380000,72187514603064939439899661141234398619269477656869681267424844662180096165004743715189728323073167090886716079304117648763057404236549844960782259710639345626444923413214501665159700487087249305320964390152519083191709845234823283765615822418524654636619185637546449133434717301653439728084997199342565317632516486926274068451850972580027883200618618535784012816151925868229778605640452545784454709901331765447635869346643361954354055916295304856700428563103600145773607920509720547217910374888649542216638186954559806529813867605281499218015),
  (37850200000,552,45497144705,1893646093181363344129245682640785504884538150441106368223766192152883644564981564582670434330175350784735566256287755104329393305306526518774853795343635315733162351948512705874646833512177885444755993625838102181433378513761487411266253708685921555220916940856320086692415445692798372224365903809196353219553264681447815663004920763640511396924394521366143785504715350975020843357696440400905613666878677522445396791026552052426505388897432386077561874190514334804615665204391730146820633673281392402435812987409498318),
  (39100200000,135,46158909411,79451624554240124269849640453245693159091014926529898757398989435678694855233914763242058367353298817867363009149652911426233643866391086610462258275091233560979694989080007363095653140591993028462661098199870281881397785865497401340349916161040625898902962298081858858558054343460153326252184774166085528921927520704093265142662112522331325999577387872592000737564369398674203932347552482728635805269716277914305707190862847123296348738038311861625121358217418396892953529545414219764843644210606310076084638224655482548965299561637418448892810461319),
  (40350200000,134,46820674117,2796855885117099180871565068392594385906683350172456487635048046868256422726440203813160374690481659404607683589162489646973945357889419968268737309999406392803643211962361677664385827971587914172815327016700161437995060230963489004298104879253467382553178851718088614342974797796702588131818949165051534198930279553264354625554143200960077222929757739017750177500361066284015049299711535450326232937787194055616294882515209851012111363593782632986332553679800477529516740949305477879483080410577404549775119741687845381545572695909267287364730988997567132862742662),
  (41253835000,798,47299069117,62013170740538823401200195874111572749764406504932640060099973228710611382832207625086657661900586508754433833394172127537670086508789975693508723998138057469295522906014636481949850196406192880227758557564643488361257568678242843016715769728656193511291554273930143917511066243077204024944025212057665623341382422582902043817562796010990239245216465710236355571102808890924218687629377408183107917510051324885538205692430302549561492506692862781260532610052885946509925822815239462526710850682596845136735836038189738590414),
  (41600200000,95,47482438823,53794413046687951771712252140478434750330477590615527375155103917532341482927672632792397447387554716533863960292665608304377151325824973560848533068933773979186637425612923131767868618242941833340966884208265005902343342484481651847601827666653973439311001423201700322103264719278653761939058756219378373654149614640550499838363578153337809859107254242335372247738872516031579128095005779568548018339013490891599053039865131390255561065778810159022277923750147717640163633847453246311601003025732854743067),
  (42850200000,355,48144203529,82547794324085465438681168034660241954788075209910827409586080102323815720267121810349738470128282667247652706793832317134558963216258536700932088501990514286405025397474838672458153749908896727927806471643918666918279786714621820890139274031726790294953282998227960489853774466020786638681885389358192262820341443998492023959467861232287920814947790962692316417655886551290153077955338882075151885966169840281461518416778005290338668933717384518917610561201310943445787537459316024555413056685069780157038999124406991927148854536484028489928585934234581041255),
  (44100200000,260,48805968235,2346220872780426902793602525893055564535379207454442497609161506435061929189775768633550830829239818855662880893582405205159823798623300285597855491608060432923506446591889778569216846924859497435055377945221389263329407646774369434870178042419004347004621606738417025910736532004583911319926434897711893996114287732117145366812860315269838816074540180987798337748123962373745964318484912324749668814938198071848335398898782696743932998860303438980186064904961072799518713151141627310338713133358906591802082318812327784984296182815018254316798158),
  (45350200000,87,49467732941,126438634426912774867842856053722355923108931913194562266826066528637800877906035058292604939021158750744434251849654966756201106304061032737022249056161706627433478964330249832239356721243936020083711130302700451298779138342541228755675277044142509728184358554064167138041094918658925204133808993739623861576822882604646942125944600264624414637950969624722230725464458136372846024461347948960921108734188240097502339026959107968081065548427576504771649698852873946900054719911560140881862834591631790106992014989193895174512421058949634486135303277711062806250011433712933099600957848813810273975738994044869115931),
  (46600200000,198,50129497647,2375595040164883231071342187019025893282336837878451623687812846267475555230114387637543505420251049592726553667075335851107742179380248825089490721257819522013220896973480261321479741336406041665692028395187611185655346978234192327686133691753976943036586750946720249906232667013631126181891944743244632628039286540926171894987655821428786838924459563492679305865303143106828588177838715240598955327025656381545814802911003231622577239192661694776288354754574148956679460762621862970394776283469321829203910075822900195475821972938499968670367878),
  (47850200000,27,50791262352,924310955716109985235545383593656268851296586281986542304722082074195753915715112956402303198649214988639551885312592863908925982286416528833012099150721084671254253765304140299730970568005522272442743529102800235554731632914747347664032550147214931880954684342614108084423896942485541386627550106452076944708243535667675340642594680278462236936783986362643546232443494981342914952890931652958737350057268249489665099932115217605582590306608941005760199097504837562406191537932073515769346006929379610085224279141804667008524845083),
  (49100200000,159,51453027058,72092001324072811611633196723824974960847322168871107919598553281537042316728215914980259025383257412344436751032183673354869021946702947353278660538138810026049975475645354870660883687946917590499270644607692379146356760753669804927872180578112072402509110548475011511430979336418003205844763388523182971390835251551385241333311577928949405673861866382185956082539499693039290521938383322354848390417235544615571299347655597592418136381314661192652111467553198886947041826404648179019710923369725651966586701717984853401152433264125377511559),
  (50350200000,19,52114791764,77363805995652938878427067384196726344302151284703888513879997359703398909801965535931254637276073439488430737958981190368388706481812591354742655428886640142156239933949679906109393181891680125115673026535569255863455039688302748065048778949283100678362515019162246438487871491107587891316144437152718180483150460854339554859497607914548651625871297043593936929702472446858550290117392869329043023981800385435289098418161206628230107610337581417584765780637200514952288453007201252149224066119212986981470822724180531852058553155375866439723071275027),
  (52850200000,71,53438321176,3362434736994463102966991910479933403095904282702074173919716988883604995230737634108942294052347606274724169800992897866477860098529148600506027841796344310403162342062321159188122408788716533547215564303359256874409153664680113511537145382456098032557247670724217464074570502772244412306123859752575090170631628402756233165812726760742295482411367491508205813615646974621174875447114128200281394111423617633397594085979886385553309413222971074440035518609909838880518757112660802929288471298786398045623453867664666515214789099828972107476624124421903834691690256515324710971646548778778695)]
def finalH := after ((34100010000,16761)::smallH) middle
def fin0 : Script := [
  (33100000000,17733,42527647058,107856939688600350094792033191833315290586002190048573724745728072285281949937663647339354254998473458961094952760603636905771115263764114277338808800912115040500616333938264670938655670966815309991792103520840968822398278511947351120345517450425320656358030974901142502587760409734114678111718922726746407917967110393099906718619113312414542473212901468590132077734119395368813116808701752879794144944766428448890321502517765014456643066346147345399851403346545424964546480460190584747635871402342439525950167104789657305803700065253466794989189196045665142524585350291493322855),
  (34191116421,2741,43105296928,2701219279218219121367438539630625235843111928943946594412738948203166287491629153198194472924845817063574907927842271445305406824660460844496471449754760523508676219706345429017005358991363197245537498493135894018980296085142835307443112835724028630684981194336413915559963302897160724914282939421832421087204432519551604376782328965845968988414043794378124567527037249088179316945378594565851927188879803496007603383835456338535122260767183000370532592930247728143129375653072602343251011974724993464340546950375361564167756888637096195453965423197303163738488991),
  (34731462476,184,43391362487,2342934248710497256516233677346942952946104660560506764686147036578484161401171565027639002115338563217187935342930567691609856509216735412294989965907530632543852064432366262556895964701498029996180199990897536148139091762219984138505249508077802842933312096936066274969146763542948949867371189594955869612195224475974470526796401118313825626857275781005059385390093315763304991683351933994340672272613179832987365059300178588868988086486574822948656746887037550496598643529569373300490126042670812913437848647113019410765103604695644134398001239),
  (35176406788,131,43626921240,83261732063899637080158448711607123101504849405515525545605875275338013419528457180089244352898784880037616719175054331268095411762855239326585814084834406726391190106649555346649772037847380435034151559210911160651601702797245807670254381291994992092865524073693916931968229396827505070776013117369246952915514469031005286309945646347909004295022152269768442917205384528784556448996203970392237158382731073796774346490191472582560694238720466466990909142067848015376882598434947671457797702359050348428251973338498033693889267719966903245931848276376981700739),
  (35897289351,284,44008564950,82429642655732937248418428537942231778634399479087822215785636601096102603863914209647667031096751306621224514925611299834021226743466101003357316202487879067543223746081715628527037506763561216696663135744636015800068834598731288728181883043867174527377271544305029792583254498529392198090770008558533552293245295460684108730117966367062230878894818791544817431008810876690501905703760565687859576501490697221781899488752820299547453307713640957886641875072839014945418344454292323977295923016337914814326449141946430387218070715802635021462690182434583183495),
  (36362924952,167,44255077915,66582073694579656666500663246525836870128762238578827370852773244048542430018549059316574133863780239955520444938036046097378201035250896414516962344941139094995528010360238106460054292135135736797063662157264758570926926283743308855555700523001570925497442695100880477087066033243694393520368495069979310541434795353072323564502221443962000856506969130399337220233766211751969324733932587958587311290344999940142118677317774129210193752352624477424227276175420803403697496902742547978362701686134837462792539731717996171046718537823),
  (36807869264,155,44490636669,76869259460695671662572685899112791432182587685159731552213248400693776923461451130575301579081294952313190494424969748342244692574269407017633110139058067750145740653068943690375104889972890675202568858161295387816288906708944396121857856144655575883780364789604186913308020735161588584216964612768038176314676982428745955605667527855153397560859658112791273497139750872613163748288404512480994818316137445535704972514459261212432236636651397209366586521723741559366863038473182501699809265706845900950618210854707041320128046183688005095191928733851),
  (37549443116,146,44883234590,79491439360443616766075643697791711337764403031151139583619031383741991825339757619362115198116675450196404521278577473186090365961859918216661103466578881345588958170682603045891887387701168867480588471366228834340036682028817560264774549121325404362328433500592956183478916636674896740714960870704204317286486637478524225132520888230564977508635929193115054569467882402415226100814524130166572536843116337046009279665176883471081683715574342977668934263784779329186541164305317601623897847946452608299421015968584319134853446178849797993859965485075),
  (38439331740,86,45354352097,147320105770686055084680331113848028103665420966689634128433367039078828291760751543409759871938543787726593211830570307963615601372187394357929121452430581757006202005321293239396533999973645032541926133495507343591979027938739408662080179940340252837962329493675999636910448067314210621885642724149894527172390491060655794629337437652062121348168532580439739060634388513816321421150781630201577908284614048946890890588408285539120161311377515653312999492883921827454307990420893402195907708249975418845106930820776328672724325105533444049502681934841314716132902545406021293175666340370898621968394649149872799186983),
  (39746672271,725,46046473555,76770928242250690083931739395926724365113387106713025412632732823337716640251946012380010461292112439809833053103251344952049522644349822619205895964734035574145028157851469265515156417416069060472311330588641143966022429494288216119744120285518112552905529549311618101004956673586895386097343914072094215381324659336185930339000005281260163235136789832455385219605160954993828459407395962159175715619846661141144916685196140689145801215826297194076243924374340516774758541708588300727910576213505933970337595688005081299089784856293649393322643652814),
  (40070794216,95,46218067526,76733468730598558329295111926010109296775006165579578527128616764708091279584605325377214409777789379730784546967710191904210060032281958733620767162452253523018120507555405083769896000401172639155232901720596916092008248891249794447113442346055822509602121494870380890148072581958411831112944725515000972713814111751017199041471492712808823675875160552140419119274482389336092490210207477260885777658951867310532859725668357857455981718367501530130058846907434688988068833915473217145685924415203952086136775056690964186403498581024093388157796974687),
  (40515738527,143,46453626278,2699407043792201722468484951337175668025553893614204622143880277429291755809167665142629297771166613172306668595427218301638525272258628944521527657966916377799317429971265238557809236622310085198074499858359116267274025930651759497623619682473285002097376211229149809273127335394663082032791133441407664968528374446701576926831888236840442544817129488371805723279463731001699751633583592651952258922626679027457121135700093038138527721755654300170887729297240871526125395570002643190636522645964456563803385666453813422169212313895375450164909405675839336560328723),
  (40812368068,67,46610665447,2927300542409544345850014508168139116572844494666922065237110866389014775375160812624341222414489509435687679310723727142987985214554096835783508143579243209226308469765005144999988215539650168631176077866423290120331169934537475512593099002439737621508904717308360637645697296774468335471149220191194315717043064033482801809021643626639003184571490156642303107206873893722204701504069612082633480838758986573658300126936833681220908275814271376163453542000403581224493545595494076937976948807183476379622863160299439657238621431157071553243635746284057277387234736256286787),
  (41392337287,205,46917707975,76768587022762347357924899968256761279626661197497160838796596502090695856260890912693715460165971649224253850253334074088620274323255742087837352706166261043960792156505727366777767613880889963637265719606287459268150625023363698406006709080153081410084818966854695176713064192506634743027909875628987736829436412978794930625497414265556630557974214649475116961413294882069196758083096311499417439279742891324006096078365775252701577639291113681840405417071245581119441112852810910668232760918732675838745970673430274959242297610379467262444087312589),
  (41702256692,87,47081782954,82384393080793150674700831847122573960012471624650810039153006498181910796982309695712613052415922741881128141411790169574654004182837245283624727128065491815883364649859038650089897802904556922411127131140564671342306529853544625176269142505624250689753017004206222610056160663141039444330479534255999598340063327183147965867111127026185025906471045985374238968570274152226146853686531551892558078151198245376045179193512785030088081675524440315809480656471165150623145835787252611448610529463378728049014510114049535364711089088861971023633826019620452794455),
  (42147201003,142,47317341707,2180896351843850000329666825613461606795444382446163087133317914495463483772253986069161784918671795648148137033507363618104357514666104579068375042057873195230879025447276321880945834210411521987155537153669509700818076907434068711807359695410571821474912068935695362178925312655485695450074818441008152476051319996626137763504959192901935483419465670069723907248409284796201780569347708862836572768630311326068953747508662017116533013820798181594762886306908311620425206217493809195912712047175277078071454816097514998366189724245164174),
  (42443830544,60,47474380876,57826480683212038246396684669660117002319962006761455955891209102763192430171490141006204026848525484645855307425660413959243744486968654804183560918204424205917774858464827843038573026731022012034704072157779118340786058568726186657890906893784504567061637669932734042497173282131397427093712539183944965317536564408767336648852622852525982188726047317781164316869891870237851167516893099111315887083117093587780557106573094764084124021247078352305394210320384138734573158868878882114009701554322986769340387590163),
  (43037089627,97,47788459214,82653376666981247510029103455535080575113789734236374166601450356317745292328252177885324160038215833426037210389024113384256945914530001199251044184676239005047046782663876610420978772868836460016099116061115526459382461479814925337036800393149316065819021049651123162283583971641124869289902084872416902697559522224012054976460865685251657857131257158165295595652948272986217596266573881731506584043656800986317222786814249175624063645210142548544008834954370988579180920692399690676422313420714435871119925514872119279837848994993804954688240619132369043543),
  (43926978250,53,48259576720,2903596271706140983012376223272460324280490916394458187203067998962028219303016474441557021865480591964035350860552378328750025851255752627202071604808771919168889102417454968263089465485848682174293178147353731366986618272513599031389389559853026364571867175206553160849240662748260925139277836173511945016216107783797968221126188149290549389687528947352158308813973815108659175879965929634881539292533890351164143552791959409468266597358433158700470013613352106446062524364549520102491836770566808396954792859008816921642760207601698809988558795425055331822477386269163539),
  (45410125955,105,49044772564,103820279932763221530673560078598139765626732401434572805923148261349165342288524673647090992706014123995399291092713702960901742994186768749889516222803346699532725806329327746064597226899544219447084448623180746551443109039189613909824408408677291736303484109902081637735633250950058027232123032498436949061137615632113297898370854464310741647915465811675624664847213758016809804171612130399148686936479756571642326978037233880859398330239064235783357881025183445024547987620852521464099547693727856426426398773202366263733415332620032775371873666093694897941406324904641131569635197023),
  (46893273661,182,49829968408,42029470343838569113199929385603647562241182101161934234569218237258405010772267192438789682161817626337936301439276509565844103203348992232525353764706678852880388046574200202460794438621600196390768294244242151470994789788961839800443043644841532850911117789079394080372587430122018863395384976874503042214261716778787156428501667214995608669988411007466436110177631191066621436542607888630458765740415700284295186925108359497108321913789714471231562002554705588522327849845374609841259999765112446011592159346583787546641100705964005574045314201030702827313762967139360540146658919940278),
  (47338217972,82,50065527161,3623951329883388548752412892785651733951120865445642768786920265961661339959453490620217998839811313568462969028275707188004098086806983091634211679845644815671930401142594799386402675478384326438290390734108619671445531683800761667089257887839461280846615007872586586632252242691760363624628984331183324609174607283042474638302685023496361126220334618315678259545233015460586649462050203787191332841064256227627518105794709515109550594266838961594663536048643832065015837900598475657818495235402153734799410921636691498872813187830324804388790681313721123115348448009780271124373412937746074699137095),
  (48228106596,48,50536644668,24960403636558307732833201652489897753546142395128474534829600998034746420898195001517772424024107656190298086620385646900458883734790439221749399059192183870359953415981199445633617040422694459253416639737018378149110648962149479232941024618095689456951553628990884205416808365183910556290295192748029535213302577671393643041646640721175684617724020860079350369668058225602596180148040997281626828978254174106773968149176431114706555605208145376967181997853222485783965291717182420600561456803034418412890297500929505168645741511859838733393348654523362099526505362686000),
  (49859569072,54,51400360096,3364673442414814278929755746004603645302471929289902355745068688154353348990302459839992492356177506143997331641543624395855799518850179984082708885680416470016642235906472053375293097570689538583116206794020842308396396138959131892073350261512430676192985979306471733081974056146240328683844684125914485355206256558768363039181126143344322106080817739296345191256286977834004878603384871350769120307731356920716606927499741253776531090703331082829362024015093128726722712258081296564791311163066720050351861348698065546491794340255510702737691405274146880827091360957150823818204915248398390),
  (51342716777,46,52185555940,3873800166787649079901081950454298669013940560776311473296657185879751351360782115771700994437276655282641826851617267327841840753911702004315738738130382473033454292667992048358300886609589562280726518857020470991247413535845480241420889542465074309371871340366322953645313992670302465518891480968147313579833124259082989102592936631580010556661863107019220606760408496380802121681663658411115405057129141910452622048009648615280208601254145166174572564124470489533676602304850305652157981881115089757341968065733492300716418192260594947266151747849463446443021832891978269326804184592132966197740103219740718),
  (53080006310,182,53105297458,26447562267250450218618802093238469414741798209051765355523315855419979604172345356957629465887712961588427642357547313674268037983910978481913477818072791281814414029461007719929082363346908419817852714349254889853247903822147851032675714936348021046668322756890919537437528291057055845903409782095012791433405919037483053691720832559920356660993134200089835678772687385861826088448736120619414639099350833020898126687950563691473648004125344406238207470927677781592702202743338344351044830597060023475781811079316295696111130106109919230427566038495474997516707611173390425353521097431725174044556376476577628636703575982693051483870145597535711672095146166)]
def pre1 := after hist fin0
def fin1 : Script := [
  (105258000000,17674,136448470588,35382502422333758393849522109686112429297581241860691157021385221658788231460224793724309072771014843844731692220551721168901073370482254806937151987482373302029230112339540852739326025479814270336304029826148188976441429583428155549520158631735779667913029154176543461523479707911304321035401514853834850012376543416924854642034434706347254822240943483914018501623168158515331882060444902144150145881716295981849364828965183234597776521175787608626288145065113505694120112247541590013610754635196981216933032398364344392283114751095435689348435445603773197591226071547572354229861184769546343915158397397673569556641062180801707294279099620024728300510353758654303670339751196415557863661878441939958617024200723),
  (108864906035,2587,138358009077,7310259850157259015058645176989344282465925057839555898257603148467192650454809874737936454475744936858549474834123454280470220738363385474623966179756296259102938097105034241742485546020618314466890901650690835324490911165603333874292257768023968700926657802392924356985097925461021405126207317440754282728381185584756082499501833605707316738609881601150462328940073889226992695222921345104252609317155807723743199207186721021957353293897652130352947499939954623520911886308186138289426613209440870610458816693059381315515164130204532514032282842926530265512828649457159313178729915998961189504528263092688280603093042510259619083310988693998740367107194775907076483701966761058941106094167),
  (109676648713,90,138787755200,239527977373457840266121692077345253020770943671285623732863869768165643495894830106595176101120841810749290895863136811109104278930234582786925371536547949206042170891448323399283014473691701272194828149908393992655657846122660397870457089715770257850904808160368064354970767266189762811313249745894245326983291022329183494406397629506384023982952340425537839608637384516762416806805541013206278199079199723427271289928225671584203465376537538393936955007639296584070409232057209063832141676164620341047812229342213287598330918148326534446040259244911435409742585192028445976435201920920016269339654770566606231356609709229082908046228588854169280542564163101190864861689883145191998466170912858),
  (110658570650,115,139307596226,296539369179978645338906681293117003372674053577494963121836268079250964562164186501666521113000436325230117138807410433593349373315183862753994331704630059125944889841456192669239405633153605557050193237878203977526903701170006568310736644674884057174815067193392706893766873995159041375159746861723138951306728859146686272494137796017885385823273964871207754914595829482631308711809490977661332676194291489331171412857005466270932402873213974759037962626584091968691705091464026595363894603860042252332229056847891979495590169844044533156749983103600831665851979142843670118488181245637262287274976935629535317762074167574568627359181787967638988559838977919368981188096007828216170286074482871209057011344155134376411223),
  (111149531618,55,139567516738,257199054978633026066244425806092208995181420227344783073710760206176818429619948910004542184716267180389742728391390189844022381928414333379858143096912555007046040740869822646045741238195162869071401035192388668221559947973293012880473253311243329357493574794358645676388360258622646196814799746647963370821421077631080136943446257955778865993323176399002638448124794309526493398532865266625466393058662082343061515848931058172589222674786413656347541302001155215886130494468970192966859271428976068728369189596035048463231835145212096965414114721637613532449710606378819877848584121912034247736889810086934637478885655124350590459418241508040775800686791986619647843160891056020325911493886276362928183),
  (111640492586,35,139827437251,257387398708352197001203447854981554311565858177267502309454459779525225082270744571190288390953708762282309154209456279381310726180814839261164526486052591619644129234097446917945041492222490558051388063587753787720943550815306771923544239827071465304666413259243302291104637249939523059375511832475504066748616626369208668470703069951658802958739277709063213134194948022184531349027054341937104176318166109972898243695054608019769677961596588937956749105010246096018653793948132605338886107015665094403875239702987770929237986460295384723263252917344795337917685824667935277011417396131536877252773346751689314634549249265839165238841403217688948858238569526150501075193743111392166258620347586348548131),
  (112622414522,73,140347278276,345746205246306943253607470740261660967874614873230737658863191087809107695170313400478971541406154103508836190021813344100555710603767844150270596938589909011399069715768418951136741379972505283557037098007223139147238616914347434091113068146707551801470584203192855135798487443292827825604911894126396893355548151090117735560977757297991594901782553998792771412211785681073385790883322788198896367043523253538868168473473459760705618234410569791362594307781336434035060675510812561230639793222845294965995500079798622305394028339845059077866982115115381416323489311952800577948817850655218457488762054996907207781368299503727341879284589817949877326300291094353913634937597653580807318805030820454546061042150377970124431649559531897323593),
  (114586258395,276,141386960326,296539369180223002712023960007081745979573879732512630683756125293167951378169063962060370299138579369049184802358669792792197794745018588909020864323184414216887224430025887987452672000000459618932097395880367242646021625542238875118866936965661290433346759154478078749880969441143695954031831440440562334645046547391922551335816764636449857303591562164287727085655743930701674063183674790878452303419343421404666629242060651096707097268570159381225886881440453926739800911432366390690670020285816450312276874488223611393683465447557158587476902057194166170866068142024561502479229199364570289644603181468668734380061338903421667098122903444253661382642299453136754069886965697721458491608612820550727153905737783933370503),
  (115077219363,52,141646880839,276148529712970979400963087400379763679670665490097399819002730132826778936964536024472755609905375441779313112010278371311185888185846714528874756168262339592165170474760638137090483284969778155923071598310547104175866486326350589079301392315395486103771577862395141379730506360910754790827593057641708233387339491997039073853024260992410925961862150365762872816741250247131848349967033456874696660799057031434348585207571399472440515314594815569289424750865400286466468624564480260804827952048899425146674207060553667849118427722471194145514254284667353438786858112691012270828449533524208407619152752908701367014957046913418228751955963423938797673441372427553781064424722935442616862952247924023276294455590951),
  (116059141300,109,142166721864,9716705573255578389295009097454306905491100346761361634392136545795937826472864295421015381879717541069532804075472449369525533232817838203559179719833403861310590704004541754444478322923060447460816561501758371658644384590733340571332770453843981498073812101835048541436964327481373326479701000477662270875633866191718387702270702248450498856112819293355766492529940164107630956492181584375164757676419944107546260843362423579293861883723983559293070894403599426832817057478449455022512044295017240816053456102571872545644151001688366218776191483240379514994601281501029177968064795296024410649876025830154089178167103784541299016268889156229938769615811309655181784672833101433815011972029462110746738465835009063957016281191),
  (116550102268,53,142426642377,7848852762553392569698664719211180842566296813110513882598355217081198619089756800867914008534885425279658273982827961106268297616083320094419559167006014037145625112720730940346247047648178018440770723886464510064987363825295585777244615420367669325660333174165890622993442681946197042085718862281600396003824341033467333394247438822753441650033635388841805050303612278319932580723595514554543777626419209185342835606610589491025590221590729991300501758087564219108143296692143624633651405790085009665548421552813150220556853142980948969626335811536699232174514570553749353419452521052037302219938635541365399567889723755250811236852943195469667012007377700542107698602342706061514822304624142417973),
  (117041063236,47,142686562889,10441509972208582365108878292672176649320332722850398399751790365055631110469576773456079812303992425914769615978258608232509281856951621598651481434398106089455173705732579092527309463421756014889552485765395994532809475857322685507240664404204801083317341928037336086378507182569651596857797007279067548988672187458336714082320330388770289455330008318395470239792579937395871127630157489510716890686489653724616995052213018352084378745445531793258707348266105921239141391761801196065182532863504145958190001498938154082980545875657968817277521670847234746072207886326863927339585309406372026104009552991735372590073800313369163242314514873418637655850658069743734317084011108328719750141023781570573849756899194700902167407621400330287),
  (118022985172,93,143206403914,7868012077526995453940325007024589612109669751596416025498505102017535794311213889195298157278918929977142709198882471604084856028478059136721188502161693996726245201792772987976477117050891097560923341460304251660531383098905971153416940692274003151260838769689711189129231258374759049499559706306912408768341175358401336501469577051627880105663931195338309898792064436130061044846429280259939450682262187548769751561520511279236314869257417341945139933267792120855967435289376297896023665935155735219177495226633352673992547704470320457038625412729866778607013703513254578045420827020572574167100566401719803697141177975663463995606992439621460334387422600779570075468736154028412403215028664631389),
  (119983832848,122,144244499743,307830936912956547804068044277116749208959534256071172160782328178995023589776214385566835684467436194273166406860050491858224479956392071666287323961141380633268188207842424199215522994015814269050664223049897883900418651454809405834051862324275709257994067520938876638478949330857862951872597614335560628046464984245876640119267277063582309375980533219917365902707670941385321611129509553886354411410055395724197006588904914299986495980184604345974977114766692965840995523018665299724473904286201087490328557653395153342431551920282733495382808407308713361786554862583549116201435389234081505869801819849924474641501452603200687433360424910029387396414126909014568425415158684506237871919911539524569390083586470198247546),
  (121459711949,64,145025847502,381244250353957349721151110467287715011979108092020814180075314653574239765877792899423180118502106875317948422689349410672078328330647944804108853340747893516189548047779427015623686360739560659381841906226822300740285292665233771865340783081665492158266688449961686471209674784494311919465315892718572367419587183324101965857412106754891571638286542433191278345464159553617434266504063302172343796794421036336494706816061005309860697005904588421124618693784656851857168153163877820815811196244360707095046995424798560636752028181619688750225599433625298518074683844720936701274263971780192675154218182021056136170643147027355201896108705638480962387392182576698919955895742234915650832424839176245093417349318979330121209683858358016193720314789927),
  (123914516790,40,146325450065,439454301272844967692435972206757546027543778542898312332543824287920199713263292864023387581266413256424170015831198991967494640946749410456688837015336706863296300318977568729022905687256638860088426066158061435597275079444907947538041713330733614519775170532159912589016621097999199386809295809440430226172761105015036376668338674340625831466062122545700441809067252131348591666359576422849686334709362774740592438388145369496279768383254900584682327927912660829471582233916384255616989501373281776170772559936703895886977706822160774492492922837821341182198949545934376986628713540420621378977183513275344282500699292293540028913383535713275435884196266039239104361649891503926649986745632845140312756996781632351163679655608553169373787496330273928511483571437608),
  (125387399695,21,147105211603,11634309381288160728252153491964317512812061494902705303178888968446317026637018643729090268760596336053696689982018275512017265080013991768280275881328580590290801113760154084032039463526379002545410638276815298551827947956782698772476006393054983959846448323761864905757313608673274441362602913328619705927021793720594117791908887166719164116355428564826586325002685653019858893375043529242200531432101259257281008537087954266762922449190257588576005050251001617089796933846893192218307966378932416983332883403137328042057668674578074239022676077220434953497573182484168449192360485564504725910032054755874619088530849315245840099140067898194349486521580459680167930966350265707325838037507388967105919227275943805425849222040700894728155660309),
  (126860282599,42,147884973140,355050945473862434831039721576921223480936821644043124508717010073949129476106494059155264057166012650862166524037806307771458922520073863722439392008054652766260369389589459901946266333250460837255702701857447877021994821072700487321398405985020564927956477571891586176680522587173052832000935073730864218782579192357791781249964197465214048927456720078760007101046997432023853237426919534023631685420514473692052079118164842633048680073455693381816968570648779500316979937091745989344611539718369327956910498984029754573226626815432111401918084160542365898665768826753593182126886077157435891960178843305415625424998191927969246222457626773710689350397404187501109172847036250176206557381941052413374869324189960063340173845770785346191402),
  (127842204535,714,148404814165,7310036806378667307004567650992490300871316729979927017728465341734795896463771432072779945149165867092486347010080643677616733504989183850593414805776198761547166536810127192176954042699149614149014807737951656959694695127507226660825524895809610320380112004781319208174740304251349846872796463415195868414994057739963391815708739771439109590847198826408666191606228271321383054084555007514205855752494040825876644225336863526871508166415404519020813062978272546916975866721063947606783386353270029570303507240033212938368486956191205898379935775787223751432399536176869956272225121700387667683471243826635613632102353332601917675002759610600351050742394773100454188500953103347406289993934),
  (128333165504,53,148664734678,193465543546831205785002727223023424197821872116753562823905443241379038964657009388187222841319937525984656336199279228465549719876858494314175787800465463892853317085101832656403815268142591248067441248179776172377390440430526124854906140120504770911927536828680816708164235083259315974584641466836398691993429652270067497703425390882712758141657418883570435398011034957404489131613689162621726486617741813392573864808477465229169797588440704512374909894501639269599584555065387365350216789860165082286577334104635750249593776873084227677009182578996405960295737197054898939829324284060685011495525367742274634351248206364991166739405065144976031278990708764033744915),
  (128824126472,38,148924655191,9744870796559800242677091894095025663009016137386056213850702827796252580541324653252151353201090283423158519490317470527115861525461793637958320872021141720135486096146203617589727716917183562877386065172916701294589643487596972931362056756501161154682608936027138112513964658528222093343254438505499071766597246705652250853677381526999149052086703851636110091354421728307274776717467988113852574032825481323918715810589832900039496575050700662178644558737799028526248948640394295769294879824679244190256444833766880565694270355879710451850595129771632615857096353282095203175417690873286051940694740250199186744393904319802040362424153348825647057977895694447742344639534889636002763547481942879083815803435121274197565407270),
  (129806048408,100,149444496215,10436416552690091996687607641908225143807240967819139079981717700605141702656033651112881241738903087633938669513945203094900048795744703770357861452013661377588724752347674772299663539445403809456444382668392661831615234408284555979761673178761638985951123852991470747829979069507657041258663998218254971532744805566536131799442482713419007597585928070364354612398819263063405570811567615123874826470304106172363426123853122912464994905972267065806034801691405483161650421336081906185382285321684437358113784316635500371270553108101846479710562946292760173199628723183519309954266340393622191597161447303530865383252869823571685123494182229962039007518651916420292246652335129626847216066642637680455032923926279741938050954109549477988),
  (130297009376,52,149704416728,296539369180206150002754306997580625676802225015753019586821926771620899406762024327648744620155628689404912344176637338569366817512713667186205378905031038540622567490912932167894741145643871329724669723288091460564977435931180573098830973556911250138522798465096592634324651919676343313588510878551344465043735548282377598824649722347232565886523280372958219895870769040497298179773022273911653375634151498550803552585344132662287479302443443563435506481129831215095646281414682387498347218973958346746785323217807080290317989435231481464063307641497239944751651842359830182759111365369568835244609205076535152361728938934259539273728465951907041200274748721563138460871976869901165291240320459697344892061786063915581492),
  (131278931313,61,150224257753,12154219566602204923866287049049795568148786408839776575117125616930359478911257058118903922619760704259745234844714010979100822946957917615945575888936758660948890146385540751021385820107858573101604362041450755619505735239339765810365935322840832176635656532987609808535949640528552396599955256885679489698052072263774994490345268361781270376711292776394653923204122583277674182672987787490408506345205548884427633292596463819062090934824804204547231398995835967435807598035167300075233661773205372994740250721395158956365219661825374043652366467102909624758416657454322553306520653314584013659031813262890468397717514240585915660842175501178611170379035263697802797127212187187989592286435960604968893757136829279377197997765496443226177370555109015591),
  (131769892281,26,150484178266,345412402908648559014169839749966196387033664164668988705937527355883509153526891394757273064571477923036149911271960743907382841678435654346955697866503742503068383430541108089227329657591315370745927045799323772257639855882340097815361411949114493076590804361224494270353179012016835383481730318496348950934751115913428986935922209833933164711461718337515237368821570444516291954948737061201425880038426986290626226626803364454680966159560395283041200553925952066062243828931858828551751288607946600360989835543334510058146496042317969670075959879990738791150010550936807941419196642224547893074242702955294968111373120032386541617342189379328188108800138707850960239154744946670943205429085609635784783914643860367782395087220012880920602),
  (133418192873,214,151356807991,12027230800864547485814146916792830425882520076125519200322789568678557237459276299120146347624289428706752841515326925662439205150018896102321967989450229661311337711594788730038231816035916456304196815241527668836285886825696755637852892548704726208264991364495985205461995088297976936784631379341337691157360168182052422262603184762759041423625812330851775646558012384395466936984781599648662349228289520180668963370949049516571465708918777838215511880809933017634139204208683776495400376560460264058163863164879160593809678762347971021374385021541913067803085058412230451042907525523714274996267055974262710045377447008617441071771811634006272122099525750466796815878610528115016436877216774854069792929030317422350181392684843167753249167602921996383),
  (134224697122,70,151783780829,12028698879112956467447255414905136609799259436066053841390211124734137773964886061222882920049700931373113032316530188703251277660155843890377815950189319214203458828722447603907261549084075994064784418038347147639537637351009098721522179779369833500366688472787157157775681774143743255103757448536714718853703482930378828235766439888969906552726845949722070727480705412593226102904022500304806345178829513785308228780209696750795765316024854361146130178893559077127792285910605002466940627422915821584923979494870934426933563070535430399442730004851390393531759167613331999374763272190028648246331903570007255624506505063586376390737415645429217666734554423487961310676131005141923970502772956405551259139399094884991695682754594920560639302287734603846),
  (135206619058,97,152303621854,12026864027720737717987881620385948013822942739126450325803265016035801622295376274534721435152213140762056211335738242217203089339095095663820129399594814326020800289995781416973915130005611290970160838681169662512625382574563558480372613363305530888068518718690225817893269079003929691039713553214381896403496825195089921847308683637979181520583986613617038494924552619227180160460731582816576580003567702214086648528412067180075382617873964256426841391417184954361153257565279600314364994415439905533223433987843315369605127086447466467612008118343272562009974470159351466528689681488493563164302632689332661655761756026251089144864969399304678033502472837057921265236880413246854166739229781566909390591146259195703740860664000499291515054026599366683),
  (135697580026,46,152563542366,423157650343261724834252364760530804431485071079292510915521858646186780907603469864880946862161822402913983094391632376362796530037907638760164282170507084814737309049446279526942599842894011453008593730615384972139887277922360135803746338193556136317370462830444326187036880195470180146818696051078087588502036456185611188045220605186940466984755981481325179154794344153389270720619528004142972392466771639928794877030604931890750746131984999937934395630544973193131429999063130462073547162561425084070848744529308094614789023604560177523557468870925020853782380949682233223056514072253529885945078908866084208222219557774363760409752806802322301731728608121050951028038965172536609664713676814135911764609670991730905972188897634291038625007331321626468184830804014),
  (136679501962,79,153083383391,16020593726302591232737435557486239013764451208425073846102703540981574837086450366402307172408722437793332412372379567434086125646209238138387446313799899891306039034785053266483323608384553622840443571464382802245441521736673753085460670924860965932197382979988249421217670038849107708167663908132619948420774534347551832324999486141030989446286354245952480816011910342757091640478360035511341178160792376200433243652066951160812672547034994109054630235613273191613145962291323658714534938640364865800627431122700751433017494210222280000201856461457525416079682176912158313488519749836335602951718923784407122020395761233406490944145714835681534174462933873154898633056758733799022221827392277462383853273329944561010336105744217049627415714731867481063990719608173560062242267963667710031),
  (137661423899,24,153603224417,424048671671120423001602655110857187311342340463629167326576620381003096707909884101667326689411526082881487354533758770143398510457381680867869006961938455525974993001718104167699089869121169791872565568085248618532806694794555514331018401722443863623678707960120680886843939467949118397263289284784595206818168098260113582687825393113863448755877485416820018211049446097048751077293296768679021826762540759551874065780705358620460327451663348435981063101181027673237849881560730946325463479766888036333380763417413387351623855987635608608858879848721808424357872003557092724724365686572408004549594185920816270775676358905066595579932593971942527632231464415717003125459254381339894179226881027233412299433779700539984673078424548521323096631826261489385727536365592),
  (139134306803,96,154382985954,564086485711189110281182336036710212865283895381117228802342838894735477194727716555220742486101938036729098943925725294227806565792703398647094127248915987249264789988562652152279889912711697530438174041437674284252168172739695983981447738042679411737700098791511489727668484223669637175178018204291225855479896476080694233587046537297324916534811365948037194991443840701760541382435003745876821656899746525797300181282020442543905830978684661082204883210948402923364346578219569757515341455725257791663036821510673476496172527235411462550985437264364256758170340052303556396333726309097272427242034959941067493831872639964857968166581316691990854917704727262638685432640537071887163436333348930115136601585862554036680985032127153656864816076454224419904511824121930064533117211882406715247528946073619),
  (140116228740,26,154902826979,13901574044536103032053326963011316308350082333261433373298182441294576520116823115853004017634348135954517110698076999198762443125966789717007504927181001968412795494395135471477606253113609418343105269783834974513229847853159557778228458608535035314222133552535676186168211188144944353254031780937806023817270076036185316186877717593602439714305405256372897911614996638338422835176295300102647064666158176313526646255423452583724070090809202550756818030757216134841816715699650476729953971709051412973743329256332451543048524361996706180706604872181617324012263727471783201765290965377186993328551747937697122132708298609621882048022376817378426983200653781885674872460541723649033812553268633986051068797411651816246988324012943897578660520253058511261232257155257827347),
  (141589111644,23,155682588517,14918068855232680938972316310457611965808668662352224129529322276484658974402561036167083037358765948924736272504888759102466816493296245974860625452157475211944541355950814591848552958489187503167102897373075304117488562775897870369098716753516112787540138095850693108644140634249653827404030442590036122820878174020530086479710504045610758123160211911116251659880732100457192125467394013908593704706440247913675349805981189528136756553253142472852502338103722746979755238473582669940417462094336169439760325397108813284530491970769677445923335462212466843850668208088690018011340966212027042501381304522192908945056897909412572692301820942566296993870061404665884912197532435654590295696169166869413343621042819632493304524271605613551924308944719488040192170620129548015204368407),
  (144534877453,35,157242111592,17188362006355620852020572122813635915599216117381292771030128141583731407831311716947888165045580823082122265512994982112564322244040699100985219019347081084534737984700873651465139643692571624545731154002309510260312774888911212681341740924815623410502632598593991437045585454104198286810434788016009704642449435700138488626939603436840671914540461150261984949139837933188998746784257105222193180394955184896424481834982225778391830850737910140975255058657671938592182751401530930068331806198267864380207908562946783539447898317470847436121581329783117383607593052754554375920154687867676274701546791821329527436489012043546718861971049223172635781957316593794217468784627908273017858897786888403717075229881882271747748246844915086287284817769798339523520191779517997290961031731866583783625687075),
  (146989682294,74,158541714155,615416737490280396452818228597141754450822937699689352180729455120517811108515278789706933772524067212152356463513986813660464732425197685425542126381974379993771324053893637406383514813839892469850163019549586851152435895096443102949321004129184965535663300465908909511368526452570123713847956169842718438996090280949354262170272444272064191227209340055069885121599413038852940945112097086188108154701334716571689178403278234973489403017796156321681843056736377703652302314370251923471450635251656816146928347187148614379485666149178659163504400456962488218082171011181707248188422388449587580889161180020605764649106619005929171318882287037267534576576107902528409235537604943079960948313247609835320968078438203681207984095646680790194354556012115994235163916102485707398562558367937898208955614543255614619722),
  (151899291975,189,161140919280,16197756332243554941302707530160724664476234727153599878090887220178240148363298294975949038724925069781691463638823626069419891886318511666242213292656642345161114547712124908502178257480820109094778006033761961410557286486770312649452383664025628984185057154288822401628422400473789001116261336870370932374343699443894821077158029514902919648492686007352751143231414107441449682350337619337162090551529357538635398524277262353050448996127805306064384576525153697534392418594954197809832833718708863740601654580566264794986440951651147764976269738660188508375450038491166619311993551786962119837499382409189961715165129815025446803655131328968037683690073451759679824539404340679697755392227160075630168159669441939165695043113927375144090207371007406250337499528754813993322721991507673159),
  (153863135848,23,162180601331,428454382206300601544322835183372717146855103556570984200235832101895912608200606139014141112549704523043771003094052264584410651926593021391590264118040538078542000981771380457852706929821693118024201374788285476835976516484936113197225436075020759520695783806563972918134323396586724246010114873517050654434562336512941070260579811861644088617508048915512030286214733142661202652631424514108668247675224973016902404815719572598442277164385293509665701032799197934956053098143994637693345672200577913615608124930189811502536183011459454057153936582420263526790535204003470292141793931568350139247527921943287941124436723582165122614665040449671860678619357762350549243541733794099279217823119764335682202096383296913497636146768284855156766398983434248272017495064599),
  (156317940689,38,163480203894,493408858732635375634109751740895271584291466557698101436937150989859633402273390156255673206175697997940065220033109421317241491614303174718150806359047237923221765839372534512648873093428141805767174144151696478673509118149684066756474328550099972044595817103250333850911692680207660386373114240902095139392160296101547431846601311607339994302811737776045895104742122247749047514684101992473265746729868699260292451397229436464497499323358412984247539781045912502448990939703511794154637501193484453631403520634251414122183281975197769608394374419344635257940900604350889255323401286102265600048570551057995886367988129892467562283889512161076942987235283036780946429897264214862655339826351854796260402913331963351191141769361362740468591465225083321080405540171955413514911295963174),
  (158281784562,15,164519885944,17352433115914828298690064398002239002850283816414543629406027105108273385581829032505310723327816823358484521933190292200993727706022196922780797349767066172330613044194429381834258965791347068777615447598545534028190629180354295783898017999509466713913111123042521619388852194590088172166862814937646289124589026338528589643211425789946583859725046622321603054305751287309855648583553388052241726889173423258705428574094970865301492830537593139396016264852277809401141250199664654253483067705868458776909554897782634892499487265186764202920193482347355182129119946870384221463024310416342374379639370915827344452100431711467306101540437715802595075699326318720447335981144411883711212777329237514147737233360649081243343112241922124903568391230957338095801058168337673602261925844190798018780528655),
  (160245628434,77,165559567994,528323621507847085704445094902546182267487159566630825085636436469283093158847768747180861930892034841014290068384017592981677821044093806733755467631816582399636786041771938200767924086945081535521529053594031143013865521033145793909223346916365782757676911960128138374549913397123381510831079495160947117392626493061262878226897235709343350888555011810656796477654497429978510956010085857430177407376402963263631606156160850274912253933715867937251127250728959893393922080666177360710927088007205221082981635380011876996714505695371287427263631577252803972371147223598656594297297648974939714718134268753277539811258809772720187646004929566801823450779953304983771447662020427619847294419124998640883483160433387928311071245285478726727650858925923388047506287453233950671439799002142259773517),
  (162209472307,43,166599250044,17289589364800599132463741549338421142827619894221196228562515803228242978958633733885662969396978964391266037991834463134358731152642342046641989062940866242903589551569304951119594737657907513733229147022909959329723091029775508579508164976898929055072037670016835883015752523699775912264549560177307628499910628660998903554690329345123926803667102763021523315763995405680544457340582796273462838735348991342190067839814922997063864851355369412284202193389415171151527161610474458118114240785953963956030654673654210233862600535487949060204298116038613530793536605405028401108794837617473324591111320670031851120625871663353642297168432507885302481195159689130989472715914424539908974494059315966120081635488121341196154518959194601834930374776984897627675297848332574880382550974765046550779133971),
  (163682355211,14,167379011582,14989972161644324362045357138674269716191361100004817764325178181933354890543133672524655748078852348471648012373801852165661725154148981715284375184894416536157671518850774191925227427217548162554694403452570638312790977886847532731307590036279690951550989028985983333832094553167686441556975195441779276195357518575626184069512309968961136418560635854654224611929163154510177563871790051727763776563715654496962864882372067721260365427307577663352029553634689456673085570825314293498138724080297048818267604799907737368327258065143214349445979185596164292639392364145643853096064365861265781222666006797846474249401631853396280441157981686410490530998006728684509459222819222175293138203163349277999565302457770672190335033343198269120015928886389499062295848878587980027432108046),
  (165646199084,19,168418693632,652529624353302719217429128807817259489259998601589658263568211960358095036810902932773081778131399225650921995485275880264049332814849541454653773424096642082897718837760607258158620111993680778199601812296681214014712605067110609670237727622904509190582945946245670962411007888686108817597328954733526069493880958288124361516773925450600194485796958012893587536564592767274696810283592714284265664465191837459408725761645537608060262538498336880917034019684028139809895364774765274416575580853730430804310096457555741849313776431412971212868953083976357089672579880388342619828281020483948913901902073437416635757180929465349628518128245749145923860943671740223145873636334206507767836461798792782392493527569219216370226470704796599866165413571614814929657475067289805512889068368733932216830454778298655975034977714195),
  (168591964893,25,169978216708,866703511164741530760036112050100359730951370223991787973551293956066008530138191144059286664600748673951366350269235193703744101619203391910135226805935537579329036134935911127193655322617667199450276828626288881883675176289011348120924691135099889235007404611567169521482658634733907120040930917059324002769002308437663455593444460540649062511042054915491503302410112497429443317248886652229165509204619062322234450686518592629594429293373861112519202186149889692396700466015210467142329197060076081894821680835060597335060672283543628566289979776246647790790623460151249523392434958031351024228720163301532774022708098627079019571612313195214811252187696656997237136838645502299259183968797445130843336606342658888122939652748944055165554277131196340685140842255334687516713816516351347895957935609189545303327163165255573585799033665226407670952736948249),
  (171387131567,181,171458010829,3191081474577780956836952264848896365810243278978001265279599487592565458823512992257929309654749794674060159850836402309018027304563620254836679033557030070074499428581218546015516841614603080146713917268138128477723266774407514507392036916570680191890988077229240995211857193726235364601509988171752726674635630446070086592462818177441011790395655882026770878469042120166258050281243821883478205126283729660869510409000893353385729158682571543175925116647164695235895316223816956959652740406879113087544254014764298651424751130180434203400897491660141765350667085859342325347755589240451027690548917866988829323940181438456813125158078183138907023983766995453916406304394854904889446926774734317400583706323713430404452626715294731584245770629850096283506356056290265215109513549979373471864305278988853184844017857701445815895883957)]
def pre2 := after pre1 fin1
def fin2 : Script := [
  (339983340000,17677,440706007058,142746604970791049386038580991921978368831548743445569622143477193284762848413425750421109543145937704459734338001592781611604921158594931728739606392149874716968373439996604557647855271476528181860883650537685353440253643324606732032354003385497762567478437154548323606309110141207558065695627987487094635500178021779877632454383812993404620960813274270802250620815531911243307392483098810459073322419878890997441697668894825787158765935307023510811312949103184222949378796279286621813402896839687134664737750157182809040523645464045558133062324920817219746866716920590085046592188343160732642074018447656502518504176591603750280982390052808904185384413636616292379241051136184911990391143842227528892881532006269715424233985013060184893127590147072231618974950565171189205527073927803210440999314134609736505840978557139598574807529211095251778122542660340797666701861433453865729097835957528770183812373590153806509157389257256512117312523134891751475791269257334947065610735231917951961381313066835606544968183646083442326628306792325040559315091538),
  (348550135050,2478,445241369144,2506179642741579220251118163116923896310318614074412450300970406317211064093399272361527571752081170499051017530104408707874363693060082010973021729720682792763416177476401984627077110050664704026642961637953616143606294366660487880773772592584766164826999306761908699255410131020177109217977652702791553393254077152817662688369686282842653869943610990236887114386958789136003918205449336716301496055425405454567503855958078625179388157060102929877497819297678250963674642778228999822958511429731237025734146662149760749702810562691231475905810860162175540546543047546110579633384363243101804382222012223368268630840267410093007960622804792449136131597378131420340398378151057558726992091048305191987506123019783240699523775371876334759568507820950808144237693970304767114441401768899920998676268105507236546839659009996951414404096933553420051458214690753992124314847257239781587058544701879485368761830829846727865663579918943463370242405494187501002237114375199588005134816989880317195976801),
  (349496033563,30,445742138945,76480201402644696479495836827367892856840267757300813069560938700423113314773951448516936164900630668843550328162049860418617257860714666499300846735725409381880314569504043052567436654307328967266173251543392575326459661261121934023266495948903302588977188735356707105165009465069951767595505630207904926704141555634055700863500494419892590522528144455655164375638620686382279723037227392838912365375223320775488947924928939417372497194831715151721676980551070315456370375332711807375896127121264155971504201733004937928689689421178890445162153851814853091644667573303653209380073560484786648922555021773452541765201615084419875554839286314105985681544267521935542590142605009687379557227576399355252405791719959761694180418097455941268214034812692051191459679371384145019781772822299605772759863613620521713231368288768012785534713109439399986288444839119371677330504757964079422211407745134682384042031676362567480394631952659743356210692398518622739173108848423975795104447430659833886),
  (351081482490,59,446581494259,94677909701052045742628168611203476506989552635529142840823666856897952495332795843594964406573360082938215679475879865444115666619993477901755443198529241879008600234195928655582863057328890064898255773719873479426608612980522526137040829068283085730109244632954835796767085395959918125521671403813591868679943765022395677604617987238852908798163480719090064338237192948787899894916423667636599437894471467341820655533925081047276947737354002581505234041522328967596889355568686294689797358714190645667564527093375212095612845089477479126594074339349214717479175223097637483736844184902647041469110620030907929365215152583563541664138563934477797457722570281007159951718784611013877526508087385814435948552744769409200909077577226762745813880666255197227497683953541785557844050535478082471880943111698508421789978096610785550541348399332974520366569043659157891794938880022753089854792549299519412828378688282899740482455353139753156917001016930284391758930513490586235576298077434478023841546352780301087802327099),
  (354252380345,116,448260204888,2690907783386608142416247780598003905782271559342533233009448389966370680174395482876193812292463611455877009940544911007013502139035087700921488201984146830183295057565723221491914792142222593635128984305701654087863133828730231686310780356949984498709558839364615421587931937797955681108841489389550999651542197804196097709322144204242448643530450048532074730475874300676011477466678236402975074989650156051186386905832121025192896577117952008118947829054871066699745546132835049293377520130582582945756561283390922435437304335317376153108254656255357645222024141406572173987434568862311829883563184063331818545195752616751060674532502160036873263168015875296066185379148710005299475852733613124473858395146901022620789738239729026221914289981210668772990534724357722314687729912972953568920039597471092928970079689990282176778938304932499728941124751928612797431139711394645559241952811441084682860849039140142531748652227093823714394988473584919971204794237081173245219151225559354740014758609059907),
  (355837829272,57,449099560202,101659621798063757892671225332554974476256263374307108783198872025061615036401992345524683371222512952003667700944389215112183238315752257812290881819750455448297494550752526519824242721752321462686087583025025389087297197733499725343482451825515614131421510331782906727245751229687604467202299684718352635456835331183522504127412389023963349549905557903637865507307923480586803114840485293612692015845097592582813480985429961689014614377962002351491122721881649751843680604027942657061313385165265209198102300656453824685691687043928778200028706451872540866310728335578687959887026321320173386867596112706777915544876784472858227889958438822977416311727540843157861369399011481769687496585901531454502726602949195914691876235048584409900252906550174953617992932968966986219497704906591924462555900754249925059280254982947260683234126509684160811048887243489925096129005757408610800993828272928470461429699470194450081690710624243568168267757910085189220620150945351492697359917318370699884602167886431019362241581854938562579),
  (357423278199,43,449938915517,16312444423892301617441761250948331772547484142690780692683043163708753710323045442496558785980635033653465029232924342317658159340777940844090346990296567592265955875465944701421749321927271825956185625022016876193779827415519393434811184149580205133993377028580304404117340108589753707231715372314046394113328590092037465433578262110678802784915334732201157386927340189975165346863749842912517049882045499162049639388393308248681060215661310716141339699138181323205339417837402937264043448834493336756489955664608691192360799424881420927525320582197609661304138169218245854915864815474897495684570153675824270116522536637439648120200566383383537927563698964694280119537200649700183778057740912934544718174692490426068184779150224033604883056914860219614196521895986478403527431964582586767657278870682872747352371730422915608566225479957168980674572922249329479955153030827231072712855260651638562204666579284769412678712668425516507023659085118859293488772021502017990782535928857272450867329469209206620203),
  (360594176054,78,451617626146,102872625310114860516158211638399350255554505304454569093004316931691274319097754100166981867598024192362704259046388475823796845538741269333263536638150679958202204930871619707456991113809051512254079560736208928877809765474155308914788811351188885956363574105891437738537928479095311188415917459319783757457645401296840146117665250676450183306945093269916203451249253005483825517851231887825357881890361751074816358731751163629629065565643299847007061817049302837430326720306786069151620393683671962271056690556773257827659452739252253086564275315681773192138635049237110137853769070522673623669752540128943933626568658189010170817650685162743600090459721427885443555754017681108435122781504572983900538324616743483539255851938979689746367870686323834383593924909199868600596898777565229591731159640618321397325348345938078871729384278746803892489638035079475400908600170965663898580628025156754848363297040051590581254378765794608453044023900943185854188451149426045584601768021617412876614860136080150747049899790338064455),
  (363765073908,32,453296336774,89195489172851323439944232515086604390546297520419100756481667195936221347555715970930118641234383946568985006414450068101175233944650952582010061319178592458337160490693575551244990077751849761281486407923291625900948591037895797972310567561236356440113046502912714635040521862289144607809474055477184161331444860644523660982200979372661088829975745281067099665907003526194386141791340241054575525409681533300187695985698377737002133167096473616675201961660833521781121044068853087543367378448519160913711489764695122740379504011780308924148577250872941735177880042648441621367687568835023279289452206923836958396878820066542641537732173675442084459100226456290539008456316505084876629539290779592414533671136827108779163878242973699705990885281113971849175748854785608543107996374277834585664642051069957590173498200618026040690338314481396754408403459317365000174065494394703111950381826031226415041712758991966732533773972368346443807040086286929768620070015732766977211012833416835537428665696168378400),
  (365350522835,40,454135692089,67127520157175440830515026155541326454863360163726255841319700159153898288705531139248846762062359210219182101043203626065674183859990132018707427573890140455360658319974173653272580684601670977112063828772881571217450080408776920656605989929612074976355604231944637197490621837030463841832546691837401253977211881031455697342052024962927909887385904495804438496151781118896804808352031612574803921465291938628522720166442094514439031175483747178025785795277284514713048228317918016285166392451996366472349541298476739969036300472993170564155733767692211124659821970057348030948771194138221928700117899067546422064026527175708045206957493872519639855822324071270324351929732538580898665187389224713783749215601530718178257413369417793102903564226204536480344543549146392986374532466994431991525593893666401290630526020585687409033511870386582890117709257384973797025234756851593770808746933040373238022661656183058032723791828475487005344750478958871650944452056042176552),
  (368521420690,247,455814402718,3331182567739033606469316099246676275986270355904326326061517560265044530461773669295792612591213919845193629995375709142967066346078338326233722193856581741293154252803808441115152468025141339466409068527095330580255886520399856079936355768324367453862415979261573353226728924539461858897682239216458874597090640583301628714479460150806326058460305607445883510410985665029634775975817745200788250339727218441536562650816769695468371640530850008721137692404509081001206561500377171553624340757293942030525453151469800712766899403982875887416541070032176173052196111942912406438510474184875529822472102232454317994566709073309669691887656533333323395965461777973427365582871081464103054244907154294577600353351416413613415772927270450440033409943976671402320955839906074597766322127464829504558958037326221349169475010807364666842695439987645105580269315594949459203026963451201319893701311718801287297877966870721397606260610848405970342951348875746126799448608851298934138410241298339500390890289250129107180660117324526253441206),
  (370106869617,50,456653758032,3587526939708022099864187914980369221290264851044636302377387173106710723438921179064709392781986727356118823537860935884773084375208288759638632688582769913373814063552102943602860630707468129795662294476557676018038010525690452839001857312900895952416867183153669091580610764009510333576790956934141897960320123508940366226699349218117294093971370682346006367276638370918317427023086409752488535679644348731401432574427601436057665954786562630825353969370262412538769150379380232323527031568694298209462103568046158294404317990026054636378389519342483853547154950037612552933897317017016448658191842262747047036344745182214810713758041260454582428829871442878954711063456231140172878297135091306896098600330690179393944538534530862287027508703234118931405079575793515399931927485402243822296499664874678812416427931383756075703892218967795158339360995327110057131250035018566032662458548618928854464460937538732026396963676525934753594787521880985026450668578156672102773501600380864093623309329350594458805746048214118402698516279459890),
  (371692318544,41,457493113346,117606156851235963126073042551464408061098121602340886950107603280867463084577580568812089047020862865237796246360579090165137434780936861423121393129710755221262812332879501211440655150856538902757914583576543204330459689183635791516138891904205350950350561545278000018027685025498232192643114438145199390315948069163391505543497105843205048681109540979357075113938898804292078199866562250176628306883915177352496100821317636767666971479518877942838162234562301234660703297887382701039366749385919173240965866681302897269060692266615157613917795695304943578536828489078284865011100581119744205878996180353178854249919642920412113718740010626852170057950673550712764301555470681328066409184884857169914561885844502877719002608765720855212203412909324649118691650793095713648831111763964798737226490891691889681568461016858395194474594789974222391696137129476237342076952054709692817335634716396150313764648856575399884738118351247450552058017082523235725916730299458403140142374127095617567639974586765378098955570431281788912280798366191386665),
  (373277767471,72,458332468661,3102405473494380152285954259157548370948754240568613923789207300089478312903316783854723936277933339948657300450209585595651571813189239905342518158059362717827893561155778753056371912710218983973511264298365042085550940891256967627295307373103041032681925136293907087365364912466734035976621486254196376932218960634936898278304271999421139247622772019373960372980297980621593335792608845727046905768980899881328732378753977010027239808816301218449522525176720013373393258147600086803109389639502122855666484888760475842653342315090805095005157243171176885275161954464903792518010947891634145497185010500073511196851291097180999715370687881838852448573390042599031429607834332530342039364512076312489796836652615242810989783999783084864471781113262036957225347837661697427532069436784816009965347500132853035036931001510373243804445538535870353105810064752561126392178161788983640105340907018909684724620112348736394488101962783180022564164082767928049697197674346213068964103036037072933929308346062302329510690406301768),
  (374863216399,53,459171823975,88175666246024905208787941473245850889858883607422969643842580970856790830569978858896644783113480771142116914282760487894581086215844778254386642084997858192277515132908225482114024304650425142574650591518159817180794817548329519735053256235911304487990399986578030205977335267461285420897878632976264511341139594470568021961181920756526784069157369090214277626645937683244271950986849014141031664543105689374153386582313709345477000367272280943223334617157513413806481849175106330710103819327696442169270058049994761547002748194410785949257171829775976104295066859018818938231404854540024581133113793867972218653145140764550062302637206403276003389551031198742488421911156952640004565551307158126762709170434962230272951278064966032689080163175463628056062517320707553972242657985042379659747471897490478485396484306973644456634891648206485728007718453483963477776768285119324996348988836969793065868392532761256468096702171963041809960891298593464394053753799918046954827536982166451674763548564586037267),
  (376448665326,37,460011179290,101721668013715718313235721900345762688521166127047498244075703749480783543978306144486439159614055359139871762832624896628236184838808174610937871595291809860531563426827938706350946311426094535153608272497472809715661419956285009074158752839618808680652941282982891842330076295126095534645144918189162280802095469706528387895757333580908224431673442007924270746610315848927935475508017326351717497907525640216098080931778650849931650760533976940099293651014300461598798548777422361857433660805434692270997462799752970204825204873739070095361870223583218169401424842111913763862968958704853884111905589184354647881837798371348023860222041717491636728405171783120949380890664141997078554236830381253445896543599277703829958294659141990911907529940032950895222870026475804175260447658041730845404406875251837255327412261771287155845964090320497335801809521022788559657987983215172579889453426466483500601270848128716984377838237150614130011303843681800802499891872403847664810197839271458019092657222543676073231669880814207013),
  (378034114253,39,460850534604,3333520587028296951827895013028522967493508903377312148192711177670945801985899640421117866593387378788902012245218308381011277211432444839155479189876393892537701453025046716129458973724007157310717072134514236200191039705250001991376822961361129686169590536556751447996962699098693840108933977580149751126436280605623193959629657562665445046629030211939370525779869875604520888201087738190820771995152655828929407990044637560992611673971452962428682162029913790422508286044572466194824756652216778353034848185989559113388543683246308599255576110221297042790981396421518768060725561389804419756334998408788261509257701057065885944214060234498376141873373077747121441318234360256217091170170928173082047444329819130768196369389198580308451654803529272210326129692298160679220858928583456796546276034715148290457738396707669328263081011275066341299399610751462926444396306308788343829961678113291321545393560090834833320921185202088875024967304953870222632242603043733898589880283452072848322366542405554658736866836864890340737063),
  (379619563180,40,461689889918,2892426285797687062185308965094637967567381991779463591188196732460671512653642671044316817546675546609549205347476310687400543999084110857645337620454725367818120959140252601486786757777425775091661053185575532991912743421919020972043360046524508518875664358524064001910795956928261484916831357697950100764361163058382827306387182452392638982936744726037104775089939867728631014416561312392142373577001942189903529261648034788726197904714821110431213086263528745616874359558800174066674295976984005711596466631440134071929108655382293219263617156937625592256816552371052141111072871900336293093570882082996041370393258455454598435268008340651058823268654063361407882989329170077021702118868322554636024418266667090005532132512391962884459874589225495905186005980876960194064037728429804763609287708507871236257902536093736205656494576333446291117209828202840947719154004792962945012758853168272085979061817194357616947190079163518308214769389418672350855511212606451782303196435069784999397449746455555271262248),
  (384375909962,28,464207955862,3589928302667897772204949848403504654073821920798079619426529513132318617646283598412959660825863479224547050691488923024138916108251004577172536666553758843641071762821584765326626545305013716044956210233375677534260718309373778266469263805386282394554947403016550725461624921046364682431656986786348175851544684326569800143079424671561978430147643882306939523056295298325856468842033429667640178054329301520088821916374988333905317696918657296462959115978844903606163302802792230424654386823740728515654746503778800313348622895593042693839339586137999565150359559830124961271440758289923403781707887568288353147111657370218318061375340119377500463314204883108003556292537769907936080600757120071164700573804328711698364157411421579391385376682875528866110740637004909384726004429224720669082430910196644515870785650446763528454599293428050142013670394659103800978935784402750691258488233175461636066389543758526026823611856241103442315985770803259464152369928232222381457009675579584288171376950925579233797667808316145271556562612387868),
  (387206459586,144,465706482133,130706716723417946353905751279127479738621229577405528340930054043955692298565030528742781629107570004874697886083177044383904697881579797146382791218483619652573775914940962679195317047728124227473497765714861519889596809786244055583504248579122481219729967004822112218675244673749753321572957992466287473883532067740182537083482088607692000115692890479719668574435642039284061572318506359838189297283162091464760476671270331296929491975900144018364356546698743470283187866078633100564285184116004388688720020612747482060822270522246039870426748884080705019982025247536855038519305894313695529787032573891769703205674368257171709321491128254387287707168491344199081067159585561165035124782098674526001161905283023689116988642866319078245647336444229615776583199847156234049318405853046324547256213846015049361736755453313585448576582318056976974112805190838785616514302910711148173879043346703814581479168772702478846371381608919797272778809027403094386727268555769598077738983426562189779806483736400189006969360740626372355829854893840381113623740519),
  (392303154598,52,468404732434,150690156741095991762258923242418639757034742873227059358724713844249350308972484679280926702456208443198803030895038913997298435342129951752151939797533332486865257261486831183602528459381588419328816461907214068187303790876357699830546579921951918602981572995824521499643033600135258314912985019309777932058726935939144536006163903628521617001515446729925377966556549976427952792551231045145707534909984172339576590021831414001781799857856523376004639190533763320983785556137817835763182403154626634448780720442143841208644571982690952372463813810808724476718361735400494339018650152439897488185138817699924054409170359796074004569643474604395875844311185250801754055992238984719460916557288166382503254279135080287560518453465784667664419441424293216625046170296934159463792498484937729817705380556503588390152501952705808872982624883322991182322319564504225413123861810270575156728308198936985763134456860945389342643609095644206483890294817903566691344035460491390030627266086584836300269265377078598809675071596300344295659118012180782243845875894432973188320165940),
  (397059501379,20,470922798377,91574179059405430763062697282639167313828365171317008906774883209486339529533533227101262036611923434020106760776427568321105037432893924464071565502253889527585238617220890116047626285869114639165567310807289610345536265174560662889850956427314213386417154319858690393075091525627198724164711265929880493446615817676695272984184138184108550501051388819343457662189236418971205172667402906741454713258661189089497569619182610949475639109337026775068601417663235052572550390971109632900666982826891620097402085602509292878970653825683106491015903278312777107502655540693718815679633112349431511350113190657565804283880824158528957677463517650755557818498000322216911908880019285805480269888320624815970933721196348400886419546300718150197963841737521021764521376676517151661942330474525961584140789888804884112632070530680472065860923847016933106760817442176656225930799891179847631226507608502444976951918900323387203346471226555048619135122261017351084872460742922467238428522025561451027611491243963056148),
  (401815848161,35,473440864320,140320526353675499180990633022963268613478316565770207213512344529370918021404399771083920371069359650406385053642010719220945533844307044139665505558255344000920544591443286614758484779562814000201029086036122087382910968897663003670217117178441381601418453698342582297728289007374697744703300885502989548263056868480392553073293417162415787116746092184404732361174617233035017100688061306996919906580607648023188282684766023830468088009625778281726474514232652614704739613029990795971129904069497412825915117404742052884869139930159849363545425543188564237489755795382970843383920005223216557062576217824174253615243376033200656564035806087375605787136155232211298850616519139732722079015624801159538459583391887687808886866757073882096608731333204326513554355940930141865489732021861420586563979672222276223267609637829419212793077804070271671147821379391758417096501088573719458903652886813414827411957473665075290044580927816870177515025854301668830257415865113652933750756740258422000953513858681000170409130819783754539377972300842396149285907760000008211),
  (403401297088,25,474280219634,130683673875104169529863971458155634995713522198155064461113669966032204296975569883390637278820873658893412350458412804993722324340659906383729029021408932513880476258248427912871618801145563183981694157894177475134197180746175639911933794611074601590821465020586121723858942427742910208327692921067508824888611226724054100131832338684203357711028377277653525917593199850139211232359976403690771287055559146020188897170548723073596257294804936054953427098234983646550016826123848332175723573906345507554271704487277361120940048458802404978946203602252762974699086397865303770350190017924914123382734702518225293754605623647265142193750780646670850074216787454210388582082571278654776816958241138454751432500296651206606545681071596296872226004390468373947131668645063847052078287112879210931440082582324034103174945681746094046131987676653670528675781129462928457482671499276721732164151995962258511414253591892902457178203176578479321409694933030082538883276887093924019215731068901538314733189108118729364596021650165896943947161735809958467100311577),
  (406572194943,16,475958930263,140345268423654089232391217785744941080816088228209376439336737611774849585008799962040770567449947343958512493306519884693277730989276742966235564597259713662967954514806444526955066873599363848501082952324346863144579075200287237856574274680834593831165726780395958269375950797753552122980118141002440856389986414072175640389345403126947682310867049217936038375184694683985914451120288406779147638183780443893269192739626613053681058436046928157779645296552997038236372835751920968894251595447038181800981058925998296820178910061354677166017100704160955862366500686500196008966604446820818924007220534871104857030819577366405067520731603528833104626200460791112416978586839476243132465890904392477284961321186130188379437419197418961388279471470405440167495943240311503697792500715413105747662084578706543846107690437541676099928569376162957686203004253791650360451114085196655200704972088526610293160913145591203516112399877505551162589921906039312104880446104558063830514360530587662928217815903388516336385149040943015182981666345112373540942270601722888208),
  (411100398227,709,478356214355,2690907783386608126078884448825526033836740612166000686276485890776765604668763990804762678544725020679267787973318506474774937794404185032798414897823942639536212145793630719611188368872792246055868907435957614094611539125327034258835398785815724813507861329347810232106980786524239689753856070901736371639753542322168078294266399616428306414487665733562200307345551665535665807419645043380779287334447981592590114054734869554441623442332445668411344797540931496776664573561613813587114417892192205175356663260215376821736789960658128291345688999366532746463346056176256812885311698868301314670686431514000019600276467876403984633422972253366331888297948570446193051224823044244667433273773628781034596101736045366392512994883540291332244563207365975298194751144341355431227409787817247223149818410950757206898085653341007825017457029543399146274668826375767299391442566929768090751782375831922874256671120179604303688530201337291786508508559886246014840416220188779041891595070467147755093887185158171),
  (412913990651,55,479316351521,3331284143599008557090762881871695716680144038431878397546231350460147591854082998218441870404155107075601864637050499350152723346838206629591911935526900889422505610602554472093837045726001620373059856924538249396317029107576263010440350062023819992496627412126745610187008580595535682252313727408763870935900175438948336560974812594053691195383281621793470854504537596071374352738785715762157125757479298966912050836439301815797004505536904974404906793532623980656382325029915228833111648909531115656938869185547427893449204596488402838857334075402815483988357467983066305543740667887237014020215949168540840116413051802111258572982138739753734849079674094161570693730970062839161553614782363040842423803688736486018357704706021509093685446558444428955710123682651148837286329501750248623817543585482775364361319039963846248945420407960656415474308219601292182010515703571966511194813085320923287503523999364814861286064778576246662532347949702678391572348398548973578240677465810961104380565420911311817710610394016086556770359),
  (414499439579,49,480155706835,82119996460369385478530181594028336694458772795289058862725484389812815200757476130139417143859738334017031293816213095677654076534361929610954877061925019402311853873937539277343739500192345610025632391821298392588369007631561520220988551768340017024236068199059408664443986549354070358596700992303499318220889289937673077935860663908151736947064723448283968796246279561662257430254172397346745671704371963946987507621255270884259321694611883549865423075139104819519643090665780884766998630584084821549380744905850549217301436263230575234752090003415003439338201020097173716174620226287636512236199948260336647932249594132169613410858582124447458931548327294237418197676166485608766715478646903431145408101157048026058942985833565248730464122756903486650096325335847515302820783955069979606721166966713347989853633991829065319151653162555647972008511086709042339795334849408525945110723505317167121390854739405141013250517177109736229075536246025380800635643955039581463051678972547098311087980593),
  (417670337433,93,481834417464,125913804272793213045295811761042459563575705143756754144775599799942619958486718790856668088600733759352709013593943820750222672437578929279872828639409526165642440889978440475641537412184931960287440815685612883591204020179922112258130638127088440487955681890984262881768179425872469042766677437039179306264713445669135345516429765776265305343935196851392831649316116232153599632663855269929748646340123541791291703796193806403414117619662368933437493947765530475026658983076571668021049494644202230317664318631277612768893632858595531258711449970821843029768451140399020931902907959541081996879987967140609293256942317409057915340333196074082982338253729679359862307699314493012431168869203008795230475840409249863120039826314132704098115915288420715881993956406793132391741880606027344624370900700465990867979031604838031737065392508727576629124536558656037839876813394782383644066753915078872176861831552506207359645172631145539296133528815244675155043753053501184049961733177481150508963052894910231651959878798193849648967845507892769401988808797),
  (419255786360,50,482673772778,3841529541024103967268678563769543712733011318586156438116383543040004759185893584119253018628519714897504310097793485099935168190212337128596095698461840003174847541694145663394508115922015573251594155333868283156260583642523106715016480032731595661481002441544905678104712437956377358782022939738571984744734801388489231779571731309347244754644787234033193406986731963669351978829342986694168286899184551188540598424307429699526218144521703458066051561817131610835166646942360505958807889065918699319671327862801744450118968883622849449884670402694966646533515675529122413958997867066365410299201920869459315210255516090265922350660901418280611158068139331224899991183784229231396885987985528977346907646664049872542464733050276145495305641497180593014600009743456424348942804941860980059639495498745842825736421858748937143400770752817234436068840963642750297469685773811071926068147605925405640628014321471727615145116870349293436787182707254820707136677602954385265227204903034155935305478021199546530605707772465489667279897859730208082264114),
  (420841235288,29,483513128093,3333317274020943828727882694069202833737323785973621526404984711023231894964003316681842156690719692699226438507124230100783560059416154164093595376658099769431724952186183703099320272733749681206748610282651900821711592234905056204114397871090221167248367717036775549521028769589585324667544459905048825788291200821467324577075567949649280517912103533740570030307767451790754243955724269761255816343831385714004765434607413199677339635069360409894202977673061865071552107830348188439178480026272429719616004378762573340696159300048679624721170776729169122078098763266012651538490489096200433329733038023228232322672355566071902121350568900571400889279469466851900713130265771719944952411239696525116593747134415445289472396941829475065246950016865870691291971392769715395557912540233542884673936645766460546049685479411497676288300875280747861956576052616923463256506037514181555923442965415371682625728497908830173529981672997548339820370826129676533768452764465932244442067538549167665619053301748546636290963852010212107190301),
  (422426684215,42,484352483407,3137151179552999398036840689347495313195674395848680494035625790498616372991608447157179781141683576118422893770236659519732129078824735407647043813867739674002013301478258967977105739864299291971076317095697993947337818340495617032137067316930110381353115025527502072588337181297950130593489969481280947807949254864867164410420064464982872422184094093590127686110731965142654094727375789249123305634019429423391582277139142229747382641699280952838058406298636939273829261079689782466325218744088840009579875168873700285256813046753729346954684865815360987480255688093611024779529340569850910559905528012227480821407262862389309212256210308849856889419283089344057492317040719586572980192458137214957782633078797493895366950216775454179593130758491058879171417418764808298738405814970154131929735346059504963300890726144926354542413293007148283243758196754854475146671490526735000511851940549110604900838839548030485126459812579655392761583631233215339227160721570590388365963094322823524335709910660596499291326856527899),
  (424012133142,20,485191838722,146714022969263172693221516156954484191798700882997454634284835348193611843365376170588235949660621648206712390196291787640073693729966241232786120682770043027337261047567688005185738206025679843295916862439562568107347039105807938088419901860056229309395843417022414843088728447192812223619362916862679795380986751238481536753806815310462284900919093836653150444592237026314270627092417273966696017327431074897189779838059332020861161824551247878627949920468715692054201779642907950036629151091304336863251999751633092847602562231917105896638664954689228961271055011509579119468036298578032450993980802687622484601179306096955792961870396504387625197315262405210656681406404892198992673164296910570423959940780935706768824010493018481963575779278476296058396890479374654529616016782665501374887287074747188172701795454482306535069793193307259463608649622353568282209232638272979734982282835607562006683847240950268708394169254455983759328542241477053166647345460626451124014473974557384461507023567174170044224974077145370882475077566361150476137855475439767463540654100),
  (427183030996,38,486870549350,4475870286422156662178254075462321981565038289192878444957197920675697369005347682284438295385906498245181160573370887708632969988308369551807549128884982899885559658088512085406712663617425443183892481700428824770689720013704107591995909109990472092329012910394944247273957958428441124726409937345879676704438109664794546205724878257241756091714052215447369032620838663147011709860263220350986889050623676610528778522036354698589862138823487197153126566474701808193940348289443741296571644240107133092635500459438988116924938701656016656426741318012376887325062182187749785545981577411223594625039291713019902448080869621279287617909175723109580118365131307367653914740295883429830016526313911175589463217933925940006462189152243274844081280645060946329817949196327907565878456123930298697928015429127133318133231346069957216172713921087287956735045164803658548746991245515398588338670401526284035710023481509895493322968627266031710063898421608714521167817339691480404373971496220977216533342910856278247837937016864220368233947923489584474492782998743418460045350),
  (430353928851,201,488549259979,135157681083313203474785487450709395566110020365136972072692703155479475197756552108767165100852097407772913835775695661738263166481127881656131256876047122341595344845326456706485565603676713413129257178851989311124769044665761566811946277765749260309900139755959247582513458778016245160022936036806981806084313109219055732008789040220094409344316574943241085149183036534339402010983658150352278297366598296655758902249432461401677061580181359845850763461649054168536373575664017683942259229294729336891442013961206115134888781316974486339213911677791981066470070650033365471112767963538694972971882935001678066050188455501542819225472714127424375081312669225055828988180872819829677199980361425571788406428931248696022814370131382515203827593749301431637867838778033237795627627479036754652139100851545979386507419706462807415267417617883623983893676227494497108684392666651057352838682058485794692238909297934327448568356179245214590610991457099093722598169429289478192911145545078376353067694752644044659017895779133160189797815186569369081844355475070910646),
  (431939377778,47,489388615294,3840591939429928567931523248461869128383796383883158624025582903645499680666182611294971704663416889918503555325341040899264201496225683985398415209391895307799566831412220359729261923926376203471854525444531880570671084910993032030907041231535500624074069279694460616236856307851736393540490011183469571806876384242359660516776120883085512127242744516071209576596846572246975898699459466918573630345264889043772686455006191353429153840077381022571596167480304778774486052883187894528043929429655432926433672435505762036614063948079131033871516491917142385043295313232522360206805099649829469465893725614011708198617485585144309396347480849759042912683454899775740030772591091395154967008627727831527039436361761077684389204109227885956223118226056673082096397613849924625456002398654258731760484772612162411094831214132057671632120453944838906135974358950188580982438405339997538736348288587474130153395483097870777634487375476389859021915601651331474083984370166215584235742942593596525470369774066056200697832560518904497954626846769705187672083),
  (433524826705,38,490227970608,109492626900176318650408851142718177287104614718606122856955433808949661511924479183653965539888570713687028330851601893015887339043838580701515150873973379604249152834933770423002683206823310773951786678372126563665845240296722599464531295948448872087115131191994146113202613094619707042509920679624340014053916366205230267338370730294028266375789494193180342505954197791615115368286041445901100252770656415998794198638903800088013250657024491312468089609288290303746095726008595834207746927928354231116597925143596562044946234754794511692064252556031028704488521469391951943707582629375056030684833382900764589011430650664578210108976058298153546621373622003007256179849452904038541007223573383714375991239877928559654821103296335561849060451513588629555924482850803072655379290125513667375580908616314218377711967433293884225305795126912756101491162901143324927473625752364009699244129125592013348172610530675923116118225586692729842324532488983576314783569464012427396352523011114582545188209126665493935154806632750500966695403558),
  (436695724560,99,491906681237,101734077256623494408445950096008357708523183848811156168198815362504559938741989556359315072004627666984622823780912492831655400965770055708660306931068398108088991075898239220544701213430953400922405900731722806155640630514924158587470906927313708309157157673729831394929165289333755110103741346085269730750105964174771516378930214480862906684219669578280730035623354046144510577427645225600622072690788569974615396467500988961836231090454935908424208681017272308017989534034505007639586851890789083954199570418909218199158119565301004247522376166290365716081830613923582976711176999015800877853340789794282690366158642119501045033308014246076468700542042887653376579169229055599949283631348073599166339394282167163785661410284490594863386098326514936407792693055234590960161798526359247303798658171502069632747994741823915227585653076149105032709646023512088116518516528019450717617500853817839714077333906360842418517843914885384686375903733432680952020589973793364177936169120287349710480819043149457888193641657559875683),
  (438281173487,45,492746036551,2691072018351415139114817048132173960518427058302769054292963015512437990361353033157945339496431042205798776063278797912230585749084526439295685530647604780279965450493418456071457840031994628788797026075133166564562314329871073510790412314967610779569019587604791084584774470122398326603018540723729290979537015704874016808547595911748300392331154895679450053410011915150670573921964060349802919111764068270116235297808227153546445400158291910638673587310101175138874478920635331912073984826375759905456807842735344604016609783721642575558632312266533034173524583888048772775925315012609631076295026863382358775382654767819516550560360517789654895145070395901868141985208662695983384745543731307371044671174781756357712208941165231253705488152357507042433101210064031202186049691527924994115398946152310279244683399680685278775336979402079586333823669331107978202845626802850091131776776728288128616764095526441650015397424800860859909383932722930499822897224684236344212347663126474429009485144096813),
  (439866622414,31,493585391866,117291405420702097285882977002106022440164233768994876858350330737341000080448563581913207876669063446524359117047087456833184765411204727701308728671702264906821778621546752396972918339632341171093422386506014290383831788571088532248391028466326422204170996202060938234424221653497509382562073271265122855578494794841794032078463496458257591611269784107951790043084042458077430762453346846837796055527999126212902819062807365788509997846646082390699862547361097443534116613744583599002012521213859304214378982595005168411317415871876476685921605097179015340427203438936037005815499407946977344802544346375862604899001646838519003535632761437877100223297703783840238863593158014568805648631424984002694968897214356952090942524852763754468681545074022522556035526296363660050755758442951118001068365325190248109736102722728535617080728833211262197537323428064301244106608531571637349516285503624517444737632128041219532655429475328122725881757804078246025878281728031805062661545990553200411186746386952184334429386284641216659808238099819298847),
  (441452071341,41,494424747180,117438050973861462737421573188778652558286496418971375065308285023592404486795616269189669245611351826918416830197585522158364870200756272718613183571764944883342485300988853769997854807066312620997411665842778623641414594138912588310092817066820906226835134123853224563542162063742550381438375502723305324455440715188908879072506041573559285814954125420017675732038288430250055502325435374404994320746790454162844613352241405574891868496605393045874667196456062878091120014601640853249164185183746746671078780968026563891742951694694605756121383319924847840627926362122255874158790485364763864874333438120402504882846776917339984705844446106274625926665462718112370940880962778205681261205220288279476011756776760065151992504776686618189194982819433876771247954838239736982654218602947111926784428042649365591277730015699996642400463152978528811206504458882934559359021948221580194260083324857296334611051716337795473855197572297790754211005459463022934374483438336190972067828618883659096997573543835916855069010847998724206991414983340916775),
  (446208418123,23,496942813123,109426005283928092782003411615720889744501191382635571774186883798694555511585018661727850967905612934404405248431376984697242556300137471127414535198137292157692818442754305526888160505087142217342784596450617113945947934782517962004563764113927640431774181972638284966060077549144031053512123005877471787687736606406811994049669901872080863039745431121741389292370696479621255717071032662170733970584350960203713129892761915387863362385675831366357888208192908840942802151477297796724502411707388656941182467377977631217616043738185696378714931798709933612744735623954379958301064928723375583574820634300407374572807566424167062531991057084053813425707657123849710365505795683552690520907966277777098376393146771950908489892513963517373368117912794365161834600209881145650972891965386020826513180689300475090710057519835191155965415805087996046311907335159193050241308333981583370285879314905622160575097634134927283664663639750982011378780392267528439304439889827182744211184025741514755773809312475265077809594367586194790609616919),
  (449379315977,111,498621523752,3339619978239001967805436200670400504645704866400446674301909146230057621674800701333838878460394914146313684615414590547416939966721467845353777205439501691532541382194320615147905674031408426935634373280574979780828424174869139872891306804989271909658577440995688548505665308531077908095963186489136598971443899103852145603922159287479879871949096727204508789215452842829383631960786871045595678406914737828559613919309969630814305677187611448135237510553066182164022693979956500860764793453136215914835309385630531908648435207843509667675262059485067967225710806090908665418335630496502847969098394990942199631405749671294853026693658288821569340822472504011869644193829313255894148570118200116665193336857279633859463647317829759950359979782830122240767308892093157669830795981438760428031598714792882075006942001752814814485181259352212805560558772521677753890413734873796868784468567262154526370048679040170655904320420626957154444715143809533336686851722776579224278507427588739867673140788894952830657008315712213725708336),
  (452550213832,17,500300234381,4132990840305435410769003710357299026211688560702691042840975323812193577591848145350748321265654454401125947580091420540669263566643942172588967894802962076201601220126067148354322938322305988983649610014384731366140938067291534089588486699314489347539384817791544286818517874020223464614954523467526802232433168295450722468149192790558180330399368988663947072047055760790129332978340518139980581542125939594414022740322657476841613705106704937751871553425313427506711382503174728769064287510902866201479457834593098446832888617631552152853152217275491932480230295879226237030632446878784569719544858915295925639910432111047275047827575231959127249465203913015709241861269274219457722217489457500777415814176962919412862419849250256292913973264402103943130562575438520058036147773285468990277774961795521724710194519225909969675946860182173325026908886529238908771995384241625127079905893324590673600898025583650666002733199047619875838687985502100784103348430572779730581419432333736179665143435950556908758791708413708612139637493544062121078237846765585),
  (458892009540,18,503657655638,3847975650383299931088300055420166130908035992411243754014830475278542830020702040289280089517675174879683944335610176842310552093376366102454221455737272979795805717181521198424541340098797560788455249531973653272225565365197968699323066219490011564759573055920671353665343316682280286838937701870392046064799254290220356311799060616324991470596917819692479130140570792895488641761929621361900102697536497647655529877448361145426798826945104527835316949932551920669562025666063026722370502165274358223477544897359825359639876296246481440256516849567245204273764938583960800661878276466798259353364691832661602961928040319418950714692518400291358456512856281264334934477551887594825718402016834152848253427918343579679978636273403134599921621896665042693584184993662621805344576252464616710402785084490796817700779018167250511510506591872951886485621569740360256072006319795707486844156555783820575496563493259335808730004677837725402111869651077749519599424627474202800403486708800431048966991499033238341932549309293189838532699385121597788028946),
  (465233805249,10,507015076896,126063582788751673875935706352058858965165077817368774648250785568058491075910826200918237080539489288942076406315797030227653724327124530937244979094074257511482361338649201930826603983741473122571335993299957328347533027721885425697624955508500464897392391866888564859180836559502033265852731677606063270146124369308069484656248752596426660632545314555116411056879016380728528606404355304823021031799073093760924095341122364951196437513889606489840297375788520368828517372821875316812987818769743188081630905331586547767798316599936417224040239079123439490377728005297604562915269490593558672763547025366382918978654063287901575136030734991877381575765493771524394192376319917861856138583848648700868427280643499171107215892442744692818819285326798777664071524375098541603519735415757010736491798684606470846583912714290083347932855175522230418283408150306115070897985474770049430745789935526575036090491791524659225678112694580851403938812605785510033562268624489775309788577342894657065620844374452141620384573673407490824055863703365401477722472458),
  (469990152031,66,509533142839,145124455016188440899092204362633196203284129988690540833783958240685508517888772056213119832636612739724102411559814177600771127036430023633974709409188369664189217060182718608632146290516064299563426930629307073741828818008731874652991921587583628384327227835411174689722524882496984253205986776570087595965346450731863099675903177947685684169574773661087987526542755280252495363971653131887865276453871319282188153854574975845219624896304483699997114945589706829921012246702439926600957885598276283960893734861053792617458453243986363959838378792201892620063948809922459098748522309901533549045250533146804647440036775251308351650391843065687612747355809759500246254196768505796214664845947664484961374507827429262699252435105629161761048027624588491935791843823712844447573444854323831984850131986193190441246811152623959230439931322105974270414731478095141663715863241407904958053099325290280320831082354156881711657137109448743632571802917700046020837564604357259703188910389345545811526648004231080919341795729838645620075173733164374135143271270590052118366060610),
  (474746498813,36,512051208783,158745861798098448087493959778936578775598327706753900436900564683131574493957254890032110777946988985946445541574402876519522763669921853444535564104572540706855266114706572367894440600275358835231063166836094041939329009882767135136263592577397918195944446149587133197647992153117598197242000082948225271464865181602930807879184112294093583569390140174315961905471669124637082428714196579953982204637210865237570762609662385871178305132033914000544574260238788598893806085640260894202951133024880265720371841791739919517671604055312194507463003821141632167343655913060438382047277182074829232322219282029064774682059293049773347592348994698870329196133971751622548618977375761277078692916018756680709282455929698728371027701493922926926855727094122005367066293966637024865640626086650467797382612341129454751461829473330466601979993237254455826646573826978874640753769276590695399157638702561612888747122481651480853042677657516349016660449254897719009112931188674928663288936269872029097215719440586166474546104172746715018039601159485647504992993611530812889044908264085356580),
  (484259192376,177,517087340669,147059943125339245862184402727712423920499546046015511703831504904825843085208340536260242526018562063906149950006024257421313171427353629587030426964528346272598963073985844716816238293553991857727973501973883059130657558358606593721351302642907023298188154328071314865895288166388389213127283381254534768746632909716490338789751006899454879126453055571912071177180341789296504256847054175737065103018887226710618276316872302003433358024747343584266609591078769372227955559168901391520141629084256417640539270449918870823664568840253434996771316547885862650818665327806406321174601164344024218647771486803192538617190488201392880467170964922145780152954624417072014642624719042187949053238503848484361695813864820216611999398177065515212471306237583760328022242509294567595108203890794397537194733067169156505654817548908379039934740207313094110758510144155909308931730721329375325316538390168445392015341890698554691220390376540470746486561780699164733624203174250185424151336648812947237496480625770930471280630050329409135966036977963875002375855238009605577080143975),
  (490600988085,26,520444761927,146944915934554012031025246612324443217324363722385198736480655417652648147632035671223239308206692067057070094786349841729046317877068064987160912817836460355821765059961819640819221747142969067425144241792460704504129834004204041461300723328033254445553648470368995201783299822641191898514135622866344228712661645725927314643824620503478001033706014986273218452680433818548849741463755809085074461440334682543020083724805423175139092224658692846837100071680132513536977519682288498008813604651784628077077885127426298569818619356368097291599084117246490328706728072567312236009660123385451288421018873139101866957077786055124553759688830000287181315183263475646458196918764370730457686094379796763944499041895568475342718056813473421427520402003108468144388360946588725882607824586202650260737984861493762766817414353814406513361561122958573277619479441502595105829119703630318673737485967308735217645757578643182777276979660369498120824658007851590068170274917352494338161728033879348081987576162458099121217190790831758529234294362821056359722136134998905590988177434),
  (495357334866,23,522962827870,136758342047796064147070114979301495143823347331679526126534738973594137258783260351631535672654897160059744627302936689362914978696423659363928216160567147880515098451530908194193300319382694134449398644343513897472459916833685821397519072360610920136287000767178589299637325729133155218630381938169965512979093371174819925750984631410539560683501910328222901057193172434963182640032053692062709694122493140939613062141554880578075352108337999771640890558106532335850800953609383874834514030849307279228964706923518019236716901040115716941861263669887055580768428149325765637588738243518632049248464727620135507445554753498666346305512635739241983651665491043600225433880926232657116305400587382736196781655489707478908127972098229366130886123446927619539253770292461703689720113920462694628311193309884652160302967327265193710731653819128957892982359226392222350640465243279187461200201956508908810876046441965992171370728574157662280746058935174753356167011277158494081351844272553019199725418390470496535666981216344061914740591438349761710663581730972729367),
  (501699130575,95,526320249127,168813771255916587985772023753839905048340678024955652108574258403821097077685366214018219980511986985923134061044014584099784594156544442732397780664853670794467198196651251793648885351144415632122132714746542476925167638705211588783444552743013986416953128348808048317201248102184297355356726973839052736713817885978583323505592570245713148643845539187753666847385465052162383730304077220119322348408898192579872345311118407192880815405482961711262524381908415448691709717231917641412576865447098734913949238934702599572261624489424508278409023549532030308993870949515748486905953186405109171158355620494911406484053446724681979506849238180311457042083277717606814132330277025789275378827449327842745720996433949013303877573192323905838123150111696234525975126800755853296518975951712783853888134411958426528765293190889438805901152188764618893707358451094503414181226399700020126712462606451028264071464511109622108902494151948906406654509076376513851830338431531625141638203029294671144132698689780381210388526363899157087472574589597026768263545396425147085400205900697724875688214623),
  (504870028429,9,527998959756,4160449331974144362817806871140149389422045375712028914206517175379351326845164687005094642594965436007068811821097145821595972132504658656004264645879590341232622513798173287566398783368740861558090776246372831567089363820857403144176156204964627698803845904161557431928491896421575603521255426147543163359113402675410056729214977513014160515716075848379661727211153939471188663643437255539721477245376447739338094313955302079354759003214504290292545333800776404074267231839216993011824035495299508836870063147252611865955688419362022885095660757606592303074558750477618281950882121836400333516081336421813655158331250255413566669814782650709401085408199634690031834136156328578457584672981524735470783104452864480839938523135318196655140989441148267792080957993862185699649396635022029168082677236409439080687527607043492302920457846396564354940295797185867229643282685752550698954356619658485642648705709289094074172658102509003078367630774679544402976222749724082706958361650173358709211780921145404701841308006170739830756401636825909678615646629494793),
  (514382721993,11,533035091643,157125169858149073854509782316477905696833057440055165477497363573969954983685416868473517862972460185348902689565971762037601383970213676705779386083730277889573846036229391270395128509190006283996986182758854893704041791059311372892763601816395208587754395984112390315055867934303586956311579597213869021245231080729937846853411724562857325600392111321962385570274045123751691963572310452239234179635015347035122768596273047911482086544461597142343443866616452752712923357364045124394080073297108903831688416617459235453377565679878030524982235974817937507158455361438416417784252748110746901406617654844027051285143790096898414721496732237821855830990211883334468902765211645339134160133558137996600580042971387542962023919858925614859989549543216082409881217534588764804359773356231006769062159256885453072267483015609730212757431303659427174967847068654377487636206437770554955790479289495373504935029656897508548655927669551424432568217243445736570378943449423649189945702643452835305740938207757525927236957632984710651554203122523803189304700457616523695150865978726055947),
  (520724517702,41,536392512901,32596600921933869346928396450068813949396883757789200322593319337400771542008463355481164326483382582638794732179578237755062644766703200116002515239817106820476233673856962298088268131877726738095001596968578029968990230687080851124203869898900677066274096537777574240139495569484961696068678950901392991488718329102261808064066247179468491575584144743844956549082036210069826197938867389157054910755378094943529219183034463022663024175521457588005527020249739956518144553584262604150188289542314314897237789713250691257472191805707433567831067734730820761576544634776730424984894058610725789843934949011921150493465129318842543118567022206006112562444908449054753210795991355686059928042948069676523704399842175849089996895156019661097589422379302950884047758674272746116377604229031708735663729846189216078830717408840392548040836525511492103741017983953878115981184539794203697988275685328375879451466054289675825337088695947144005782617392192203708743484544340978514670487887081759556362179330645903332790564478068737090456589378210078966011360085531754332201),
  (525480864483,17,538910578843,34934549377489197262608428791872082925992900460284874344519906879123163381191327729760698029625785653504800476525092420584747475771301039498380079337553040521844723166393799735383418439981197424045096747840410387868033190885021974653694650149425346688465595087914670481738948170317324488644518526771032509299524412826252221672335503838953503670961831952967251593429165447269625825352947154065630036934271008228655014478918861668846780018275178277906607617995402921582136744389863186889670231158976245290183599566066397349487293920069111562001112818269752269693412330369653673070000664829019850091122919312219036862908175833244548240988275561630300299661087653172240323986949767166490167334858460773233592816404085222370793310201521532458617155368187643654909078868318897081520385615808579762754161207885019564868477694030885614940162821629788509148625294097609143043412856472134249602074688100604955798174831941971131588540271727746853349497465818553342535506553474027614915434998098361559782686595785525141069875544882886707345840696817984221056308836299515309026609630540685672465),
  (531822660192,19,542268000101,180731120683664664225586680168411810799560527546941514476951740520431496914063892219784952179327429080628657787624025389632669260737709898763799672321724666688286947324740128481448278781753979349385559755595782129550436483791420256227505911843143490750064926376922655394218142298040723164718610430245907932859965764601399584151475475673099251661667177013218627323917075975712435256605635162621931722579336058322877004614092458216783696163518681188501827471922011861836110999204253857719646241213508776904588141026228478238752477492352191338407291779431742561268944908513999559898629615929088836015349444259337157244695944876997234167202192388436809826997223281990065023179728699200347814387701214348575046558803964637256507279643066639249300211343882154195154023912844144227603771219908077972149041047328693709211503570090844490767893622910370337716507917894890828307997073029695228915404489154049041100860851741974949472050282634034657859111858134634026479915310984490902445905498790626520548359810177170351081593850348327628145442646781272325721555529690114181823951954779110765618016167855161363),
  (534993558046,9,543946710730,180681824702644101730569345730750943521913209243727384500327898603930203166411635337868606380489927614407131375566604079777483634604670568456178146068769272402875927084339699907444294698695564797739476370479834799412828842625357330126154341887035647432364121406692415977074879713836319599702900075768132643243975740888741382840141499443049347002327513607826011071463361804949135865714690286573932223480867618319663977223217333795366972533234750147095811027868391667280054848130283122374325085611352613563770978184763641967336120561316309380632330396991096626364711006870365534392155935648700230602899048984073331204243488350716501743132829118100512890922871655267672962550799276356264447891245831156878314455968762234231892523500689255644765456018952520057282583557549032205494541353723011471281071458562583104766374657569313391444018733094032887009875733510797063647036610281054012705645425699140781574818369566466405348513815682641477193340681605360514575195965796027637099837535396752125703338192248864608263341024959659451471107364195133051988447266844160822557432325730708309107111750768623625),
  (541335353755,15,547304131987,6354286205305637647210649374958401630284715383312210583821788957431176170268244876357541055339326421331424385438482666863565203192522097095326654256877556183881082786706974256615542622622052437089132738204614983544317404940917474526191474060838594511529633971339127185560479965631507578468141970791318739255777226118979261315120580563479754761648027437996387106709580662905524184302056549416630502921603284877397224141698993613818967679893756388748486667185399068998800542529870407769404143947096045111400740919787399153773157950411936290132046094225325201448176405697044119151365737871335703312734877166661735568506538005883336053250568666411905006678435300890006124852925441854369662083165992593272287926022669378489406907851487074464864212000729529683244453682505200924351679791213408283041497182458154166402297940961162822435757923177703776403909961125384047077322084280534845588147716231691232246522205214995173996753519637768210456690175656326324880606578892729097430496859740150156196782795876978957387516976611470792638011774767237775466108037570625567526588983717883659799691987574814431471450911440911),
  (547370812242,181,550499374716,25372435438729875833332836060169326696969711170508783799611477540961057353503522705502957942926332445534925761239101801224525238335716613643581469832658173809080275681268696647069323557563959130710680139520296149391308667204130709082013199952006491960889014612704974094623762502401471934471270527001718552509529070245993792038936020001947042784108712869861340277872240919016220488457977752300903826571801228127249570404453403984830882557145015494028384709385557701258437105141126200923024266771135683886742687278135964374594353019823574436266957959644408724750961776112855331735697942732333551679304683024833892711853239057888882047386882162093813572907144207272739631388135220042370010756328374799014415825575541446666592376874297221082188754403926382050206826258906530502700563498583942569335776041273452454338240197091033098573683747590366896945560689281198074682603575202930117721942674486711029854986134019614888221554350064051667970233241550136368801185208272009941645057011087660143981566369487359811720513364792649333621674046665107467211898138443855757751756794206591924269114512858953483924766759)]
def pre3 := after pre2 fin2
def fin3 : Script := [
  (633164417186,12000,931124209961,140843337505103224587295955445079200228757044900323626569397101279122096444168551281305313092993570909973128323952419550228121985964948367738823005579132969990109652928319238163653743528270994599700699261401821979968602123487896159791914811210813778941202448910517322950226009876234785265682307658737813827057095236886231841655506907116443733431590656468986813108590380610446894343214492954463838245125477078678019775482918482861671816964107842669613145097898425666536237262578860942048016381839200341396353096268936957856014729951438298569416948231026006753143060640283126136290920134227375024026907924773030819892358698994792546713614219161285390283979983018576312282412445352360569615025344255171393673940334544841326685300424193789627508377366089225337343585939307352830811589023668392859160090401808218118658231225598928762040327666822897364657018550255281747659752471159841559134182403411918392503613131798960302348834137281159041500755268602508936724825096661372713014874615612792126306406133795074117064942455174462654545456910470423839404992319937336282131098767071645248853067640330138776311066168852251183564396805943368259655784392079905514773766296362496276548799019132936036616918868248665451238810875015317558764601365),
  (712542359923,4845,973147826704,13822793592918216395910739103963034507631412212983902023273959794568077344025524792889536703907959404630242096491321930365513678589786552804272723292616533525903495243323498043782861734089475530527527683759757446188435317724988616768434898101224327726869139648908547830467002897171370221363377103142264000086293273820508155348488119887335507472706386004774001850970332244553915678172620609517481259413962951796909167814290719940880408521336593947282157861794163805423719781445056271871757075943809530862957875972919711306018570594051746957071590809888902954377449433759746140789332074535157131855680536320396866153928625283054348182136727185485273167703518923501809075963769533857738325822696004005788236051027518942929167951877589104117250785627995778441024390878870016262692704905002135376448875551398429330152421514343261475977984966239175260572861011021827995199756592943173587971103418161067236495139299523794356409499850381063151688259298005804018686450041977954034047806361152438623823203970552842053691225941710490828183887491272194701577763553145734178450158977446784888522923318752673022873990806876726581482496879954140273410134130369388002197364238375003778322779530322778762175484334075208411480167),
  (714571270825,36,974221956005,18373644223663257077878783182648928478787351785327430381285806927635329592909064673684715111701335277789690909514041613000856071677891159832205202990503440470631106638293407987276927638974327058873845223200552788496919994047728653045689225436617989617863447648434013223409505915015158074777724663675522522767335634483489412102112947188404633200494258990978675346337454905987348661121666202987054802587994284397569396158806260436816420885875660388715934580197135940130517441401189050043729548494885804256205668932488478244949988654350037902340759858306591261148781505924508172983384175893953950760122597902203051427032590665986726712425535226494974367412892217111178654782136887950070775763652493690591526472022428567238325531578463708029749028897766061644187619297485693588824496748088530179255750385689775284248022816158219584694170897340439186424415021680598140359351193720068855683106445762409619882197765980861587555008425487734856172758802617545847229338237347629724402248693025208054707621126510109833817707432501365784958571403802929922471047286141859638306119448348188559947474602135371222506232268515397441411266393383000360543930992797047983516474032302632172605287756864321692228409748547182208981336604138885951126883299604019450249252),
  (718189353208,64,976137411385,17111789643451365895851019916530729120179184116326669626269767213385231892959035454715317311495390975827740411806599220313001483051318935275774176701424737137426907828417864644707281248304493015437293987288290862206947203810736728646801750107313745195948054508479146431803438730500279285946690931063333840403258959496632510683905499295002795584233244359282078930846051119197268605372978568177239582867362322225629612979244427755678997909565565591226922555671644441799415833233477884959778121186327156231073019671253154963001197786400348300985869491918895040545998923493779454585584270174683109069995851989061985400749405550573157228069361028508856969735313527131830619979324143532331382702289384060961942277329045784428923253275115015098426156316169346358575142213710820818411275651607124137858879755621210400563897765215329549539576922910365958738246025822920641194645533996725621387188366514038515424986162349127056091024793958796730978066137942576187631135847352559168044427940412391838362479330640551033000637073154573260169368027419622209801087370725616438724258541584618202913050721428945454795325525483560257959022230213020581174886972269507907362240909279333141825977335635726535348432373107772900597886562826312099683919103164435),
  (719998394400,32,977095139074,17111789691258722184701904100042047125279777848798823681129159310559897179109414546512015170914174675364607982208084104826102207323867121686450284672198052023911955526197122010823796254539966095219222641072813514697912802532389024029581775354914163138970581335887822842155110113862822855495894174931402307467387772457194829708158931158377460284654059930958623294010589232623594846976626999422390647511812541741505859364648821039138706735336025649229062748630696757442780353396846676041376538530702179221690600178073392392802546338086534323177039100700992118943379202301395104647373145006087451604386982479701674093007262490746632001175546501873009620541277590459896878812659669781214819095857426401720737902505147993746956329714691008306831745539608051322280845983575482535870000472840680088828070598101648996476018602395989751432342381351043600542184895184527174972058111574899484977887371835203925166192623900378874040370965599988623795117241851156253734740986804754734396223126308875043208535339659033258204581228870888545450301768151768797467607292990401080197592854398036190735462522829581900779280429716316627785266369691983094747334718968046752587012572534119584860349398312084565469842408313423859452270478163789694043981957038112),
  (721807435592,23,978052866764,694369663156456247711577694534194191027981328857879212376475942989401731483179244514076904363087053003520981794935292834966883766880407789350304429569451520059268868708938062453132382125073532018709882292345171284227985131726271203803263733018991470384514007334999378644409724269848108981304012650305356187659850232528305691826088178818323654472444917421496808744350436754205371280364563873540225758567932907090861614263672816497656463575408666567414526546098024995375373160948680888474720340290031918414631031236161182664940129146768114572754487372832030284718605329642168989886189687701532083198958523903988168566817353940964460183748174634180041183728905197828692149064042490858857834357557402735694659899159324044203110694570072268884348536547814419796340410728992901481537223992768115384711053848440699649816607145121863785790527477538045811851009854277343988980922516522684478809909092588933491796655934974706857594806395324170366996986511893453463429838633261750298222591298645419303044736366475637734528417279441563900888203999823203096344290346250809817167332009052883989132364773883673383996360324722380612754176649189221031870082003129388606939046537679898833318871585484458629832876188638862068649189078524896077123622980351620154033705916395720577003814935),
  (725425517976,43,979968322144,24509217180976341934470703139808575670697902538848884884418166735504381635755103403069339876894801563999184490024507325463560052442836092965935485429298264738033269079729432288098420297596172421342807348522175161646964335560503451649872708536894773919117242111114469003486939346787280053773494988658991032413299582867383243683485780951622822929253368658251316075484606424494755579874902561591771298749560544722223315868633561533363665636419685791189852567129013115699272457483413167643794639858850872935666717702951751057278880502387195374057251952330196419947226868252446300783798933909651322790218021304073563570250098120537973623506041614975058303529635010607912589533366321829614729207885373213485263113670706964846928474860754450500633794403614723641162091538341993284397235821217149609105653686609577383192493366147410479501588946006134518513132166338427901086765789772549839539055778331556060146615421855385762130559094827325074397995996216115516035174413932577150615029430782236484446300854853233673621280257890132428423164001864211122666977932525068456298615114534282737014365239705363521006716725377911421746404823185695186577570171665521960480182628328108834060752352732822362326422232504057552760984808972335072881846967455338931888158489385171548518095195599108393402395),
  (728724084763,62,981714622208,28239158809035422285382922525623628377777440222226647445782738465719699264016473581359715992484862713758551468942050690687996031829275333832257890571569946428193915733731898985701948000150985185794056011215401970951473430427168829165479421792826713212777179767653389974799946279896167030387970884225313374790283545269622149627172462507934186397560983169328712492575728645963402298859977399777619708944132820479764923947845553856047525731201842239241980436511129781980296030096451801018222199437181820602713110964784102806271460416349569683028706129329402279163344523341429833414885291449147909921348485616962218254920794501328936607836538351630776606640918825656764638141164287663231393420374983986089024234070533216413615249789330856265279235423877081549030344579621399644667848230951342647468345335785049164707047759412850563907975684893212135130465202194711043783314251271305257417733581469314673584143860867102776079013693698031383478481637988014078751487148040757862148090622467945140954664323860802927758895386288077151276934648492997711296781331031888662551688328753759825645332094675210536973782794611865815793913625423933345175644833712277437550301099467691175197362735470462862358588048534455270820677847383009064271963576663868495159934057410089223565043797261624222397054839839513874825278),
  (732661682744,91,983799232904,859456893378448020700003052012847880558564824024499813100990332853955171297347030996840594100043078222116585614217011580669134465301105240756703773932106957045821979006075447261655873946259274738788863784203144734406356084546777780566703757742921962382473142987749775441379225647403240571414774216962463276616995712218279294094162840955038940115741613461225237348155340819761113908992517125170448588804226435137665437859328749854335972260067381896731016956841572402077887991237643025702910911881744245337782109063489059505067136247661477097401205580418296668127663891214232529545192059298494452063228106457308386935116772206515675514612075423810442465951897902226430047423081905878398406086493875650475616004490000496183968451791563800689901507723278519074123737100502528317721106805273058213122196408634056541222791875734022619395093287563546136500660036543372548694093222004048581507736377588985039315989944913442667443152217786674150687735353117094779261179828412613355099415458493461244827802005161037214125013793873129239909344811374928841298104862945777610124561398971803558201309962801837332154293356760395726148577113057374483007011675907632487023096697094205801327775849968406080362593443299475761768139518169126726130170517322474259471110054214226467416978580331042302991315335869562971),
  (734470723936,31,984756960593,646465136799316223503080342088727369003875740483947369733382748924670951162283117408714258760284921438305133510901284690479309093122429167208556366281290568290324939398841074714470542714473116689733150840714383400591985559942486873221922488174409201232296440721051294237335574487465885481277046678423620891803805226907216480432309469775397161528479452069631097799528902153782680023670683984265525417031234454935383889470579430338978196997484100326915243285237392397023023479027891070478182776923999019893778150981463201729214925668584033414905527023474538310197955782705001197498273892985005872195505387959657952193789018521073373815737611136639895086934769282600544044832139506541818940236595497339307344511966589018383865320947614283064667161805200146227196159751343041377160461270332952234895185035234671424972724810801095239357324001700974727147778763219442183397077929934434794929255006422543794397830503782964831200510846382059571846195646756715819441631755423628732109373292085866207345068248229119601943095062485945404857381930146825189201899031196342719291698395930624288286720644583694502332411114333804154111394442287311838916979129001273126738001635512661775983584108334588034654027750212318050869508223210226284888121675928024200568194621789536287),
  (738088806320,18,986672415973,1074928401252190655658558716164672280957599668063730155682662114008820501014516583357013216655783842617603686182965387303388471360393191050942760485376965820640810709909153045840505536055278060864366438319396765261791447038949205703131311368023728890887191706256964112394264335497298595985302796123371280268318264522281916867602986962045137854306519377668999998678533390055436907760961072431787074529128647778028348396087929188144157053302548995444517475656896004023861233040627206176239061780644912754749101620715064944518857109243960164208979382967115902768856179552511531261934497715973611074597754470910682979157141689041866474236014371296873719877951007605899262560465019608322055365094104784501085543124411912326985159552378964881832067472470094777304534019797168503881035091060726468777664916699237168200604824653482344745463815974368211672148395400170591057336940441454293527877174686214853085505747076413925397420641188681772425446160113482493757210728814891786536329164098324532816154526666979954938035628302182353681491444652624310539284639822139080255618664726995108455443023233328033108864314240766174415404301634702199390973484657780226943856793020375461830806851053103606350570791172855509354871167986248347097968892167705944617641251155056793381495765519177320438786122417296016640254786390146182899022397458),
  (745324971088,142,990503326733,24460772628148543193746393022637482143815780696876110859058600361839744930250707969379945774932125277138379924488553183341572722948958008850075875084719670636403531134489171427645747027390802000577850905103385401866183185864673016713857177489549810770038052656750313428494575860026846970169643886857320765151725652360783067159254755930414886814418383238496452219284606985853245714455071358941588443408327952588476507516358621130351542871766057247812242456071894830332521353748076922835032534736702452263246037266428936241494420432563150946676257637245138128464815352933692551226833628236026434173994422535464588220320053629911838111555298250383670369694535494095299138110439179446942881497283094472115814669271790742700721804997308045077914564420787653788639468172279240593854640708351136941901884989673407437423202059854371517881689350497272519114378785611084389277641508478683869028906801427627166168886197278161283066636052426949317907897601854673246496686244123818374204051521028173569478592788644964264217999323334409165380253687873601175657240212582147072529692942304292228824053631048032736682204329711028892752800676878082645914630596698480217917614956989825065908840168336812479583599258412960989259237795850985149033437118505158393055542689855204437232610687236326231179406),
  (748943053472,63,992418782113,746278836695098801078966999210834073212330583638033975817176496944969352591100679936289362016899875100740061140086859889243925409056210608794374878771033832399946995089290361868404648493989929198719725712817120500908309611552321667374833608907291070966817879727276058663225595459222166738010455077938595334605644289934358676733919056801715781338266740847792994513278862769713929458589806183855159219991879132372210645210428139630086124725220442416416023280724136120325163557543181223555398859029843939768071940853586342423327556922201764472080804238797897497420389192763400420736118439982001067444361547726584201726329219378484462184682077341309450644502525175159983662584564736075064001485198733477329156804490674949121600482499879396958048057762588004495189296462184094400955869704088592694624511983809359633511244131359019930474409125587009777604024650894507235332502981960372433359446630972379371766554241012431508169914970095823787606562270868261828227115979763730971682915257636624999123811361439530492408078586943891509706691904561639654256804640588014926749516158464143830790029916727517271617820032119996228058440787228413351462363209937320000833836978728868173253821318052920020643350871759226307393993309818558686324000178426465790794774799433684183398792675648602151),
  (750752094664,55,993376509802,34857331447800606003373781336175625280781105702736356084766967833268073251466986242464424683241836013830617678570862062598121241580689870952714802695891649265950834684841197378753648807549420660614185791297120458788144747977523166643996410787591373187247360310202860243205430482470016930732614780888549908134101814178062320825506079657879383381103294039377483587174372995466738855783446800496565751711927562373706265250332412378083004785077353771845173663748071333362021927126645692152121176122663087880081118714828520182522374614018070014947693777858826404396398803864317188718963390805396197534091020601171905431956434274226559633712037233866193073223040815427626746270655243217408250780312557530575375612571085188041466267191734494086062907473223424991669285597501377082252060281034282658948508917200861673483514184044407761470155629597484976886988519548408606870603122017935672891780138168918142328175900236143426749763344868376954208958010884111696849996064395723506086283305370106684581641418091028214543826182030004285535579272286447067103267551008781672212495760827268703032572046743940667739939639047923353625602734520958898773410476807460295946998504478850286503695556975845500285774198338403142508744161831494238164037001774670046682359707764416390394011575415861651546336703601540864638359347078619969903448085725239),
  (752561135856,29,994334237492,34873287056206841527395136367023124282558055859203993943797086663504163365318155235294607560349004837473110835698248574900590619086148292086788756863470162312471770333726576929680314074816154279916976260565917449589213193937148608111383138150946499542316854119784178770367342532826729775172637595518363439700033144808313539472189771305539435148711230297935332914479058281021879196416586561769239379936898427721626105675856041136747934663515834955299364359005050231710135368115900482378497401792570822535008431305328752295340531946207113446738460245010492796846997797403390104676935577069263474919986154037753316389275392877684872516286012916807006480450514631160260334195182960998190431811250588991253527881440680449022824830448406948069628653565380659555598377687290892210128883465830543792724849905523602785448150777875836169313717541748669170765254711147730703435696795304203993348380333613856688025555041704376630270757552554260579320173984824726227459395219567744742931199901881219713677659210509097250512137430404214871010945606985414127851538918154831545235906875552230807155057617312371772692396053801663879821718384847535337754349526480278320682229289884301836656083852563682547644470312837512857067369785788968285249676555127608818141874796541931738465432632766336062281547406446262205878897289432694114054175637340189),
  (756179218240,63,996249692872,26223741325098587776595629221776996961668223281778579107600479739381959518121643991821893887182365775263585418279129932240561108668177553004886300051135335870685739513958543045135029255316833769266980826317461990974606988148911859230179451773840192527540429615794103194861171757259763003494220243751481932525556193086480241221943539975923490106048678742113676339029075295240961583095209732135561730454435380525699833224072418570314736511194805906900560701375939469810261193314180651719539867979339326891997101065190560323256313564047317446422864234227134925727633934428791187093682234345627811617759345769803569881235973150119673300275422493870239606766564860899464599026418833892267401557320508638113144671494798783472564824025302702919050842772204514998770904298390872002257364545661515726240873408726646027666554248453726266675840039575108812948164564627595998918479130474535949426945051615558216651576895725424040701602590886685118303550219050244697229043955161745527974429464267585330032969805302450076770788550538863931064276818568425834586692289617983933895353389411629307186615812856833237434793542840718141521759518492043095884656138663725897673161827893827593456093058010796284440283712028707655570062288810144661100336484919972453770218806366284309707108034402280827026045825843227),
  (761606341816,16,999122875942,46877726307560145850098756846834531046378532968092703533672824133122843524506479236718169925766510076667211242621004345106195756312267729388050131232208803451426057336785959796689424030805034199210553788210965662035731339978366231678510059455782930635578960767627989316097688501991544792758756555555965846931512086872344452669359247571885086858563529299985419416976371068571977704618048007733399848434342994280554182983961134045983186735398427128740863817595474087300158116205825614853678857405244859443620325681648716643321939432809409501146965600422601181765030655729947907862819658660125872813199858674279664383157463291700470912484345147348452978552811259580151135080244566392288624027158244800677556771358567674645739565060698842151663150297810140339155838545448276669143146172557879879778775820481230113267414128723995740480801150641643875556199157323726142855850739651254107878817748371292734163985659158063371114781179525999794775660064999084643004018579971595368600938591070478365402391657449174811990161200211283997365255480306662375790578362052718619399019431659504352821981811427984350719475076658726008212070839093853746943145295615354379856595120685754390674551456009821698281744195315914372942815724107043970567630338825691224733830950569731072755830147543175433818661521079443374190572425325840605970231899248039376339727063882533995108044518686736),
  (767033465391,33,1001996059011,50284477426072429224130741423053066287608992842312197772982703104866270513581993796030904954273291965539570874098219937508726159739867637597526013533736020541999705254864280395663001679879466081409876161499023240461038383091585429733011717578462787273369923539952743787364210326276116319143813893340181867169143835521297067543306129379467115241023837232497795618420119221798049187050166951627859574084602569668029603592538137868431288409677204827920649894290533911068163601298330065798085004014259817987644431890096931543085540061595854982828342969064664348607714412347940431412864705281071531856169909109789231335613455572561219155981671891186941250221650615148053923213673695356816260904804444521715052063906528669187173507532613428734778330699509504197410090148809607614926109954599441437497717198691023680023630879995925131440607621417358823367367816893860693738642519317543589906904600369290795449655709586647964937899849996530762020087979738763255463663159171978095445145611389375725875319852569918129793486779279178505846436764695904246431250438834045461890818260507125739426064270448921409355987389980893853087938599360301784380846902881922992321582195782478274690065790577187233898176260043057130333347991862273918089531742848339726175150212314233662625708390909232900636413165550878801685691013964995821580384579924514659726073679145174993558072833193788123381793),
  (770651547775,52,1003911514391,1328929374008293898929091956813130271709711286222553910074355473084832894164232179583543737829231927531878530904617372980918703332922784293963616110173154282693093474228193655118768332510898806488959329727219356541437904217572425369877720384251892594002096315511321742011854359571184051486282208282323332590078332655733938829305261301715991490574898094421914146439537119936313284636513020832298897557176698436947418258548383515859835347585042416504938372274602046936535725421021603305767690755638738852350856058465122803112326188617940341336692860626676244802951362920312402540792111062041657388648908125935596997394474442524558810227676737410036907256063650178737062846651796566264636758954055903218800474690162225845160084392248135027689213916399120447213346653743763457685166107249614020207392130512901931368286924019093309066293776960590360067909007311853958831389221780005989698754978257362707491707733829216272190619232067316610923613815036188578562024016870473321137648714574553380867477395457009863379260860044633054070693086947950473692119510939161860025925157575887554381624921013344690637718301547548518756092520794174907871501847652360408808373377407489006321003723000550016229881202591551553971371134034167389255240906871638373291350798144888604158434987500708887925901127912295948022290042164849360367005384104535448784514549135061057563),
  (772460588967,13,1004869242080,11614617751676058565159584571769720205470888793570500505629730595904516146558682260402452232433953331488834308356370618305197090028721955765647041831215848659948572626232170450912011809721200257840429316903201342902172298347634266546316293702190692144615029523078998252960492969315261437765661173832926551496946357116123829383512368577341760273551929387471504831079657230988864888202369929713534983382848573132009458101504387716276003966478543464454276032809662754843994548331467419962469348932585252356069258818787052453198846657988025723130423185066630621830196289964160783979292504292813739094548934551201147022703998855354098846028183367010202290899731949833641903147858148452517230755173833634935210907621627417398459406423264503134592584985474814107654803052889624326989278627595330615015493794317585957074199168349753115018482619074135430802401785258778952718031946197529136394603636006788888655887013738108832394139317429422166144468301890965829568361616016714988620871834312550901931467748421688995285727134356688828537100403476312792819382080270644594304359923704423574770953408344362678463776132954066141754797837484699900051220810753243848923776739136354527011070517769311143121333179933416521265379657661015696629458634491422822908591369650554465145808671696450029409204669347198343303262338764480426139121859796148102309002390722445325),
  (776078671351,213,1006784697460,800285078336575667540455579417213006419845742479935657570171666438257764321390863144771126469055932119805044402534549971579141851450729519943640970641353547325966369345330476268067754181736150975993724448125629909021397720911480575581884704178783042293958852227889840403512957046029633125110587314333515756838960037373922756181238462926438176354688928977599763011796697198911154206743508952266687101390059633637747974752304710489776368018359655219183826512424479911287774427009155666814937710167469923057318691836525374668519400701100219917518755622774126687692017450682297372974703924913906073116823755534656694050136053121297067477822681521899935868630362834260729520213443921539822319477517652456972313801651771118881056232553531704616697405200492279823738947952579743922925978305549040353895353127975635476014415662592405352685739338123552102846621012300127763583495501022068320554670523332448499590569999026051792359936989121824995078762817625541013468773456477418766775840584048191168646042333856422531956126334568151639216511770846914837071153262986525851758889112100443488974986803064861161739951077409691806463207019856525849000347167531460369305929708669334040619441758311546785811761789388570133437210405724088091452092177829029443064392413377645875402287179906877725682237467),
  (777887712543,27,1007742425150,991521227504049113199907540777446115734210899118180734937884472771550098735300033475591654748047037543870115490841780242173213843708116780912099782622681597010573308708954815417890454655511170617761244254571360110005968948140091641945164565104018495086676418255806969649190566283652313565809515665387775232743369618999697506900674895934257985525815699293801126551486421002231075824487500254393507173558279219302508726595242484487949794275306185355027772481043891876056480096052671743510100553124463374419845476734305131879962728434758153091776908156927287787976220951646916301480113536852136121916368599846856111804003299980423912245512171024378206064469719178466074691439557038395388953502035113346712407251973730034548837082097854233999892079773053125917177145038159896364780886460059900536542540952400667334585622821799594606500425470528272011209316053825002152416611094118739410850862607349163831302605849063101336028318695551510205533730290399537509272039579208373212897954752903320561399805018873337252940312521182255961180838815291015853837212532958553474830943760931050381195016015008790297945201605640668572806176719217222069226197418208663571554252456240281747844381916782011473356919204806343425883937048569319435128849976196642891719504113688429181270884598113939434456849846558219037263447632061988891),
  (779696753735,29,1008700152840,1317596095150826938204679958701757043270548649262360988459548335148184107837422077142383904557999620324180605332389473984471342193720008335665828248264458393687184344665119206342178793609571678931468784403983637839721878279067909850293923506063280815735975553861254855322754865087827222301888312948806173307421918052617583427196941708040223829482664142806952047984518166584036327548923557133718762298415222495586361925906670323791881132965024342693410520246082784791831817979796799661415075065124637724672963937902256738663427239222866840874982809758614136205157737778543895445119132421795873764894967701631085767253303224556763048289154351471626850683550387407115121799898569236654908154717769551173148422960057186664329346718274436495400546231720582893441230307804611597921234948529805281276891130905714685782083068980497246379874307307909513149928336605499941276435442402490501763005606326270473515787470705062681871007516836065411611630644294908804266918985249464584998780586229787447361816699636171943177305610637294603872793507327446425701188748305870222866690070165878261395387970603356097977794044678763169763394828909150944654063867080829431227172822253878401135780776060376256290464844300056006503280104319867975773558797357927595205030495895668416307790478514467266311612514174674281995173382547761269001730574106122707460999363684271980563),
  (781505794927,20,1009657880530,1080545352043617340936510104392943210952244398761506973555157026254994986991092153768110174405381192415626181369268675954537204223854278811207476462419780150938807136566276523096348759715568607386380501229864053534800976823796944406754561908646032171833964974659620832852481628636753625266492594494784286218799318312169958480932012340511529794606959921204707286777877477502479527995092351195139640068097525494699922302175452093080647293863612972188093569017320368996459288885157259597079913624435715663115571348540547980460708353112611612753360408043344517862275076966761579777291971346088299280663477822758729903325507927814200211986690672867399562278465644163707285013654309963248488941695098856592328224248394687731338474259875265802337015211595831047500392866270729321402681523745845742039463174406542055104532763381656319877779904485833864501492252178505796670261097670060433778712393531064536825874944763378051347434739136642256470078302146097882264273023610748337205624571352295371904208587877531060017970071351012418991274132464810691963402204042050779512041697926955175486225960920563734108508588151602616833870115341619692661967871623251869542874303557909270447794013702057199228920992411447506557984893854447830888206310708317043946519391255452739559887256845711769983343280309020065542448919315786617077452119498194964),
  (800946638807,320,1019950091996,49750045419609305455923010757392112937702830611197987320135044283769689514211942803765206791557076368897010297157417786821132131406521942434404113880847008371693484188334474147101366992874956930070738828677194287369326698644041253798361280702467364232786047265111663798599269761211600049786089878736730701604787200658003571332725549672936806669515764688078493299725375869027227869221573374563240102868942163919758419799691792683712332227264979584368618841506938956577630240253059523389227986303921574750523803203010447613488931036335197738194822806353875941163579486332181088127800742098205092543478652543190420156292960002990557908438996442541888929417759906636721053508006850720899643268662839221208026718103384894632003458107469022694582369329126900827163465811284017944281113583236017678253776673678041142057347361043592385092307444263883418254591420143179631230748787836412053740867569421455981160324350415612482952441465220924056851074497106452045896317306730089101376482904139063515032697540766502118233310098113081975935374810004551595247306808212108123987670707451891210080489441193075859755399120960879595944636281991027777817174069418672710788752002532995889932929276122655590406597894338100754238905577803445015449747380203483566607164002802281627298062604786115878366797987135166764828626053346183248969270572058910306179679287478655221847977755253668515512402),
  (806832371615,19,1023066068188,1549896360079036784348965686569739674546042206650620844124467800166482240856596199032632436960530190562932690633419501642620018594484388360071398106180437796205126561907836883652281761446458699479691260589549771410649467267474549824606095629188002547766183528570374573501221230914430030330778654906929832777642958610335312299166691304950668208262329948507955719125055853492886714348161469145328843542489044409729115880514774185404662414974930989877219922265559672295962068486990637880968742661554826207080425842932958681632200009776921381017144731996498152825306812634270121513328877418485048332484291436361860078109197914448101572856959990610236388528034036015274540800549353540825828716517176873049706115955509452060206654978698603882461949047633682932128428977639566531421165693315278163834896077080306730988982148098769253072752998447397578283443897528917996136453251796647461702857697832468740499499622974840789365248584293617976537360632072608169168632528612519136621321408450814220478112007710332902425561775343207503043963369881396734607070742228018356532008042109158981870397247311958475116824937122955745924728410229527449676168260506682330907590881601046772297438322429218393866205239559016327358786474089670317466734231571458934719052990851118510251508410456741497135003778188830373975691272247987015445647741036203621549910659468926875756157346635874762771),
  (817128363647,225,1028516887499,1751011697298803550837001981747494371193676199752719823568228014989083923212600280893496205571909089403523940325374079501476457222922482269772497287558079876122915836231074713894481937582324442906596068552133018543741697629193217133550435748261341421886740700014275811586863792158965885305676639571006713160683831550297115514778341882575766921949025984872068708344205590754586767957021620709797911463419626336019584261825655892881723342814889411568216824600475543685719996482601636996886182498757787260141469459341818573112369255986625943125793426849324476895569024743459686936246722378157334243145093806139658090348655315257971872124536943747696987486351854373698772975300837810072764267562397882052029430275080814829945078081043392875364402417550243877768541295582021667651860213814606321915080854755571727261604346364089723881817069053525248458609092065230266077271578160074847222811419607932201889560372252396888027303878514313270874339778403175355827425809772536014139064979764418488510271610345002813456545277116238804126237754371423698371625053137251394011571130348184227163978316878224196975292809900602764206856668751669617858253447598139381026028893821339845840542596666789705988013324333515721620176282111519764311664004162335193000718593544236753642881302718330148548023385892614151270996834902124112591772033561696018604028255785005742154072694812809457634970427049766584501),
  (819495659958,19,1029770162017,61873249007607155743817533789227438063959345058777303352582906132902322581027995207832384852073424373366148013886403182281370088841031191184386450637361173337552106342407587245075943432111860322988044950038839302146065772888512426096735014268535792983771658256850285593902795290566165419447178608913625398078557173916062112125004022520590033239827031969357027755623481641129497336268291078809071330006120588838321848506281296694116991385825389339560284558574179695596076466901356216354171970844171402396111034116893074778364711858265306301586559935747683332335181541408396365947964267583623716249142629447628297362004190994193094796967642501244044712195362851554103363395723015986058763997132787015223712507590249778875074316661212541968620534474495855583767237858851619795195908588184322378756933190170297494753359156418112187555491482724861974338319812493346649613150724560360991923110758801573488617522390106667952008545639665519046842265877705493622458294269777779678373630372229909681091505664972960892257737897683929703245534732975680669651880624913310093187523445381946098274683266052079401456715961096004391927210925145920687357314070522361023215949045792201980157055138248075032498766735648163994819933363620189565337260834652260257308006664504915756454876464308309635214144384699476048654569342329083848214750590288996304796354801768468979944412703533457150060852582665810963791089277960211),
  (824922783534,39,1032643345087,220071615649432697018525994583485493462346330827014641601814193118214844310139265259238999577916686137151904861799176391199425234588018402069883273629700809197970033647561477505388681857839145972662300977189435559176514181052593003311367830973856149010894976615666093336535708867999463241234409329510937988494782518121630364363285165655471130216553182821669613127410281113486625119489893782960546733228906570399827713028872979070863300460032977463212772691813730202895031289175819823991192292899886113739054949502050982368063147517987324884074750339311518625905026363801713723764168532596626570911383981931816797316570000047219275773471542960961911703273920263832819791202194827501458464939004949592454361671733170752582042369236489051957746418816708704171609904486370228268118170174940342168048302796456044289061185647347375906162592063687427282914439474420686943538039850603500085897942587603068447949474645473876373088262577059360326990961687420630882795606022376337440641846589050361926121339494090797530766704965059649969912828016300696366030451150460758045208463659551735170592578960982897008855229389703074223668685754949164426654396988921748220574056917575711128179585379869006635452676934898387929707747895819971133741111302070649581650486511235346572702041761578926885286565872899946215025587144415857878663813058039435051229728292124963037893369887690878889165576568871),
  (826731824726,12,1033601072776,53684420551260344443860310072901762794974325048760600160603117881528751081697282743774354307872150201199293763512540191868065670404300880610289926428195825304854510126996518021518794705318128400335538657414401766869645044416151424593290092513165953536685963512279951907930865139122534649467049918614358177255735696027575079853953786023018749012096701522424689692205472037653259312901930803991888013833107571974262037030468827798771728505246462814041548168625191711363122326098185671835160630433785136566847688152381649635682140465528117929757704041345080010272902782012043353978151955619736008884551570673948287619998241935845011630257741175657615551889550474269300054962010404538360957523464115684961636139587153184884029715454668862488349768428933044480475466163043543826574576961317958376896356821187395332959860101427631248167030097766227568436628468935529993533987978196531267061322170395949260245432494178153041420318391615430584328542313591512919429429196986460738229342763393925128177179291244509433298415879210356057633058285101544551793128240025364851593096285254794434906739706315041914050194802922898457304216167352582560484527765340795427430800651509917072256747962662673836619513016902760098747399161307271898848463298797717530965699394292559564557443491901446196673387015833325355745929044795327148445917696313360827512699233447157293758672063197125844990425191120908),
  (830349907110,28,1035516528156,71319831362907754032704189512172112716898364862422299562460849973008069016053812747455907174449401988662882608962565059704664848686407129219882350536371233029818580781631213415375928676804863049463549240095595656877032163168422377895101399327771664347464080019562734847998580611003171569637323231283529529879628278691292382965072976112116048508608268701310415500078454801957010037696466676202736382807359384755692750794892740119842649756791287072896593756599731279439566138674831058872867657202534894463212429218612766334455150116591659120968007217041910947507566801470801446210463829064957701838866732757818498247309759152486272336629609118612086237184232854825272071802850646207631227688639580249705617006080405803490733785444802817863606632568426168308007379183813415282544340691139402786090562575881172518460131271465324783810801585725162241295972325175647185211899442354781430064391328025598178661360204897894688144230493470223106878020269207377730321625191665748101362727578498119581559039406234996901773292989655682633413390516653477199587523866826739294378541237564263965804102111284167335192795522619750894269133437100772006619756325190293378954379323928138840444875772100481781121613687078050965192930011467426782107407283683462254452943061610220652581067591096190388032004762610269079124016217199412017298170769876570531832055345738418533931703183353906070945636110800758493030587231155187423840665426329628),
  (832158948302,38,1036474255846,2034298635466966362476979154848303786249021268668439962894326374738588182444666291952038422986038857556586286985314149053671556305803207331337193054636292958221599701874451225683037374272601904993272118434873387303357217773808720399946659307210036965648638071489369097961507480397639251234370611274655970696280958429993717710242948031290213126694466080986682582420113808519980865603141787564196579573581053268804363314002084711460702162455882017540125059562179197047694847138706238743180235986662779526245573565669791801713004504187879972411090914867345342796788829810621974332515561134881012071643944800759519068237975745199204287189135429921602732120129236632201414101648174034485547830107257513047183482051663610419720077045648899980072927963431723622025572326214465311551384420543182247453822389548882299530509276964780085555220223916891994218230580498341889256066366103554299772515341081709844146369766726509486729582789383750908103679845870361892960689615354261985748663274023220545577176117013008955988994795150307177322637640535641610135554994492402805978273252188882840943209339019827666248885433675607222940462068809222918292747136620170184983433334700223388689876073233063106534987564009962116245527521880721409779066305808319528014343934768202243674386187268464933396128949413323886628197016995846007193719802759544102725654891958835134863163378128316488956371497436364080951904920241582243878),
  (839395113070,211,1040305166606,1226433308261459883615432909382910774984904038118263958690621746528705576361957440677443523731250296067477889017252987388654451572924925721335797047334374944663245811797281180716399235790418047245863870072967096524235878175938798842395914371849964016114670025009032020227865502129189451305202854326868070331265924314284923400947943455300057260758898254778079027410920586594962215318729194953392536139776813894225988135577286957472314847284324664841990639844155520030162323771692773729362182590996997516625698475939428016999427157035624876690410147378416349108489585634082233022947608600658816463562647017520907303197640223011534186904317717184490744475201198721213735316995254472326354537721001646176500512461513569408946737394348200022763450674085732752169515686657007835783586151068745888171951201413832849143796178686876209439247040846790513235089454734550579731708045000922502651570817926053989828383833425627432670109480756989364938813086199823185463208856022570744926801822512411028712139605635610152081395191923565052053681585663289958451742618362914278074415345998095162331547223795206528477415250884881010718527624649935616405712232951923515207143640191685332410976491206285067930700864764284175236280807008576190151728514647810471446439432349496128759471321838012603443065035724999395333658018803236608414835555069683582177661288475),
  (843013195454,42,1042220621985,49800146170123691817003528702495658308732716407381344007170810821768302193042559039887804030794191808417863343537451188831343170016872167697645823467168397086351252809191000080398050429413650636355445842020142053233539689770111542966907660559129584232869184266520852756005669137296297002801193575409137983119735954249738078336423084508941683565421144158990044385668403231898142046453625608445611207031309760563370491559840644749293558588138130732889295910490501279673651189800046287342515368131835218139934037764470505234675953666296850365246512626993298473717816525075172572973564225543961977491611371938144802441510131382346150318664490931078900644804463016038658627611927925541553906148323734406223183776982984052098340945543114557037714969620073828608603819636394185689119717848578004631126781327718957239901904175416079940858978238228502962581732204105744748199363871774699474895046477386326989324673423797795181701207619433825315968936357884657224991819546257310728783996725158127940632574875861006789735370904972725786307970954273266467098172889332923014480297793006408381158059967484307621139373944962909295973575565048852320329548731760760405307475542395928401381970862539961300498709388062310972922330381290025640564225243923255117793388000198316854388342643002957942651901053735270581914910365016163140863605677370591088825256154600462686964145052566476250382378),
  (844822236646,40,1043178349675,1518250897810090543860089656252490362208462765220936170759511214226717136584780563760225422823622029838614744336797633852423254754033101343274901567937056908478934887025155912806415187314426305499905197100544720078789927038285840993507055622385912748690081463322158392748929128168362477627400723829747040587938368002410839192020230177518928612756761461636994982420326439126343575072394822628053519660716011103872255380690319823685893041035648033893761072695147144990883728514331054163846894164749529763485084806678692385952494148225246152118064628876442683283458652130445224998233216582938380907096901790187766678443921535153426368038373780687808632966189087673208405206533257088258398030462731880140438777916151129494662555921389341640596178209785525560216878233067160176846504298144911490371995221938762839271980707974407324088652202105373830510013817372408108130006206466953494641510658550201120931773762333574291672257843681971166419805496651658819924266142461711471467679103028948110271074636916835161048745700293105474040229203679621917202375882439032543396654302072484858247652773921347201866288200071421187386079170447960960460019216873144016388448710485972191419974817293328658930568551847932931601252636394292656516428269276091973050077343665749062897003244198256863586645446281388971424132672285424287607227864825785828432554172253666053009962302835770327080),
  (846631277838,20,1044136077365,1414024485031149093613938815446739360510908723084654841772741357093166705017640882343408735737505351667642580526224525853687274556438540912135908906182214966276212514956177387124964876063164121349731513890230439567306142603075139241461881765168265294300107892374837528183390386066867523439001321318023662168727925149376841764295818179094450583473954220369295904572000421835352882448599059338933856983647901360048197116785484756503311040501463989996775069519677106422386552544081779901767452325137725906184692471200408476537435022348861035647012730221955198378782108422277266175059507443441751394262696720091954950973123788823188906250813714223976253252176497235557906575284439113873135745182644701509753701862708532220329483024717113547272465683677315329230145296555900972623149837703977351111656321855222390236629942653602477403556503191503544633772390313325370219670623475363955914888204859630348445563594500435239714880684899630343990692805515726057026843974236729771028837256001153628291754117527070147861735311705298182280817843448766633278819015059158905346122326742804521565836853030588224761155603608642416802969833416507193356268648767385132758169185571398122989812866401757616852401688757097452259652197740264262985611818888730596059509844247867945825823293368210786607065489693736135674686987132261452850913494415852854530006337405968931426902048788),
  (850249360222,37,1046051532745,43176305678518173688856338540779883889370602203527658544050499178379261489968003005395584716437328948302129978190586623676969143195373130930997981388725548609810867753137729801673088367858178852269222541814585721274028044249220283038172502748357138055730155738276954084714003309019245065387933501641494781629742884788799203559822806678974401308524086407067098645108574997342842495547797300621055006087316144097098635774404433846086375641713741870837670416532148230171804049742612784726976807255001702512942928774724447269151626251048418213204486509857237776322960333263024152474227059526813027460834477592557045185865847861250720233679371299513273393404086133339992422429443211908959235813164422447245538192750462039265916404822801109780226378706312554795221322761223625510509408748465645007982414989632320546189804367911744459300944404037283112098396881654353957478314615779864763127473513879176723175165162636727705847166681131591845965773366158877181467833640526545370408881789467474497973368749193432995166580680075936677690268493871270606368106629452115201256816131941586956157238586800503539703926596507802442550002451811364403526880850116449979250528017167956184152874055428899261789354553377194585860421840997114845911688409512339967711820983594376230808144222547072999701546716772364054797495473586689700331518967007705720944317249474568353284123),
  (855676483797,44,1048924715814,2327209755106625030244251806295844425615554103855108695211583249395070448453307859771887588193367129108434133972319656345833538501894877769544692348883152852428140397481265357961931260570259859742560247727987988985734942128958035433103382669698458526939640523700641137366699910698222840391275201229897547937435770282877040629385856726481150753812263243412711978261332438970699591777015808041061251163595553080044378254941917324046477424787789514289639415911327646518452874943356884800632793776068109236212564572354321933851893203200021738957492613890141785562998069337923915376806735745058302796584494846429720175702398084069580102656008097508330048221224584710541997415776456572584134019535976115512211162936974761730178564827088978122685252952325573823187656374895063063479930429428581194271682162817553133967085973719553743812991794455711860522828360051424179255977787752938491938194681119492732476736519178221992810305019601724451132573647345242284295729432375800907455972056329617185268965061819327636613628793724834875507738506508841000068755413205836938497148322007081640397132053386029503786651589498980342560083399726261245845754332546147382776653611780508283177398697860694535504132549718792742475342856368983618019761979117186472813140778707292172884700538662692200541026328290574420761538640811057686340713175467798030957752409869721352401394178476996684590938390883555712271738448029186164994437989842430361644),
  (857485524989,68,1049882443504,53686050709832476541984167391060964941829752785006477437803432432936244832596168642771553526075820016170622795795795245053770869631298417586255456419017001839556778257125107123283955293206826073908608414008288417470413091770800096964983452017275020443081829570009122652000142579802387307704850027054303935993681230113341818166611444460843328372351653682490569086844567661086151911531838944556534702773107708961527502405662095092723177206661786988068880796008027853296172994713665875275685488114364153018104969081187450704546091365229535743268926645818017724163284263172073078805373778599577924673253918055033983198234961367625315870108571502459722102604571249508746164161127546339791400236329615239757546392469875940478515821194361799618283037052141940637141749092641453908865785491436955252240725955427207206463494397190254144358702607589851620053571648471981972071204164672564985367998008250335977657172481444757355395226194277483627916842392459167094338453270335236542374784441471292193190929770062877097496785237623171555982925464535246944236559061184266753342710575808060736119993769681371903233175498626722887684131006012681155634200435125010082912348483878338949426155619346834212306540279268367574901717333264577056623052800635791549736296494764998353588642290250196498575870021979600537327916298799530195777236713659085002925509287665540890355440362464494568413605228052548),
  (859294566181,14,1050840171194,453346062332882432053967816177124782091773115923265254831031500722234459736450410718141169184583496233092767804759283990446567585530337499472543271152095671248178268832555374624052023491808136950516486812095522160701268520234686895033469181767404023033198463411045367335548167257722598542319234935125397403604881962267106177456460149243581921062169905780632225965541416306032102529977592896733038119865454058735598568591191993024276882312384386854453087544518867033183899320932678921741444775573247738514267566526116847205701299460806454088065730485521927886163184481826794297068367064899264629421744121959990554267216237747868831125831417857781359398924061939790642306898258965050850288291866437739208354206112051092885017139672731158124858688093503049222496704595003589585539973260258665350519772504993979619496013366216599627931243177254744454989993480711648638966573315900566891662153261637009255059821491112488323603553997241471579661149633790455465540101261312811213933352358430545160832837548038067392764485543764367255773683683393617581485711608802086029329871956051625246576923515324242039333962070338210201213787706966613984969559851156173080511284933222562564743685721811971698452611475022450757727005257053714621186699754545010125853919586913113837629995840801362133402237736270241574667084889182342542793446471856528032286527550010984870422603053082569573282960213567223234574),
  (862912648565,85,1052755626574,49753081828574228032886500810689744071557186231509996418271073549700589795059179984641229127162797271071350886000374932901224927508629072747970478916404173865950534446690811993837626525842305103957574526527296519602151205281794434718437000939589278059334616654579465313394010253135832627152506916622348531486626551091419164753240999859213589868103839444130955503260224601851159930755502666404517487758584271651762614032774979562070977157869563901590404032074227918084302240002341040555124687736458561850112486657585945950976776753127377097191518962874073239182294646509443682732016111354640823324757241170508718890993229921094471975465210066847034114759803369377248794330808976136540797080564486435562364752884593627202436399802975643218895904001878573826397506706883656402901525389142580173577358957197656671672066367488455818124070277015615979555011158817667033299656587559557580957545204106229220728615877941730510243673616712435449689324700284428965491217801688813030503849037850609471204736546461285203037280059010208812085380780434194867809571983334774202649026162934675371882169223485575561521543704672403223416741831214359027051092992142851365884442905175404854660793952217223356119636900668310190720676004296267329908136204373315611547233617322122944354162823262908698623689989603266563202617110431646884592994809137992647856574745217096544159843766921655329030171),
  (864721689757,27,1053713354263,1879503577830458079524685175482906463494991893716702264827261257549175139808475633249414135030794989591038157701316253507242102323585564367550273329539405980046552884002606516522797134012961728530070456066490738904927785438400795948569225351342347730741308930412721538754375895865575030750106956210845085904889237192146656603969378857841294703157794146871832881370248778848673457384568506125107749683778473692822480238804753630582900177027056946047634408652109804828094930759726490253033764076579594223992460732990136308262153820169553662719355777488706047002027713153318042065002119757050973284529059351144033034907373692512040230953514131173261476070549122736845818549863583222200214499696873393584923167395665882399942102932382533655337120406244052093976029936949491530331324451706003897971142182248706413055058189269349456948090464720681326959525116616308786477741594389620751210967896348211116545206504271630687296410111621132143727767300819294497522609226863997061271105003274731463280580856913220803095435186521596563228074294247727290794476308090044285273643336498554768601097928028923691544072957329627944600088223762175029078688853512537574126476484908117245498710220322992224261117824841737367538110606047910715567900038473358572364562903028324424601884564491500504278860040006439077364064150334022271677181557526021045102935287538310890121012072003294834880468690331844582029071220755),
  (868339772141,51,1055628809643,40278519940910608965548387800631979005358859231773833983806483979413666123676874084991691532336347375815448312204145795280900878226003674198339760122852045951342265543955567415992569150693218448944522211480396653884713585031174522243186502756094076625049453713087763041151558189813233572686198598253232990062231326041117987576328892934009080473765721400093696216605335171794529968592144721425857390357248168904356849363467851958516188855610286814714383666569378179708020814551594756242765377084486995066464564363103416871579693479554012270999496383861701646877073437489430388739096778006667628890329632446502361274160619468976810772448551462660708546888907014243853823248416168798908259513170403657068837948844558296832957613737191586232361700673367132522049268087411660345612714789710820863858196386189436481394036920183091152390974763104579838884570670504407993469324615599712082464445257598344306874187480351539514983228839405936025895762319801207804384554513644537289672627300952516593296563535252191272214106465159041389943427662564705954169788589869605803793542400270972850692448264435652822438578873443985719848113104141025395171189528474490283088290374641388258535814313647701877082755418514974731420243344414006041796150921197363948609467922186944296607273769311439377025858913162617217909209171864622954691689735509917413348780461097011),
  (873766895717,27,1058501992713,57462919463548041075433732498721597428834012701187049418360083225001753414174339784220004260579613681275495671351970212651038984311391505208365968693168527877563845134736538023321290468645456824090925556350584266854388458276946721543664954215224708817138235788206698929878927667478854789654347432156908954091395237304323920336627361054127002504464175960253930322036456626101434957020893172693378997121411515861955182960314614797855044892431318078155121856648031033442674723664673732955335465806283814920537144725567965518795394185095086507443643596702907314513369458394951500550390134534931917255139137762190581506630372735201410811883390842260400719437850445737110545945014773778046595829721440060983204614499570451067785097071328152252005953286841704024016235466846749914092406157743161186205441084863846676361495802807708539920972152499632408163634753382063966570797796363062375347537009551553530827477325488080444774380600125013275226585456068514056122732729993182936672612410787350047961549170449248283762104236614414641267089516375253142262092065601251689317769157688181749262449224058101266739334995601723830623148374377907279041274368753515689970257287505179372641344935213133804745782061746498824375474295917083364584076486509090141568719619071752196120670169394452077138051590910543318730599387615834065424146072397426823847737589724476867580502491886347339453414624387188288749595),
  (875575936909,66,1059459720403,1631104961872042275080598289282346354583078054539935568567344451084027452030028886770732865481554608816042764706539614978927007914915938373199048721996254750097340236322534933432552628170459905696241101750780711804278057351621022346075506618994940290005766187823173083194026749314415275367599112237397410465739994370842842235658531515949943391673772833758460425530851421623830547977474606665740038746520621077024040713586937083627342345527312439246198855804049007249624073749631620016876869829572286639238334376048068679290945641726676606904411524114330610191017416025629852009987642610640951620991133329192628306479813253033877527028678700817895217268984579200754133820652165451855302211661923167608800219659799181080434533711058311147497144549604779833323707700241280946687186869657087210979283950356052572161507882577381346381510407527056380973480767703301613994376491139988405615140012395982227104099229772174908047431818745225924321087795897723651708899195614610696438258605802254381938540105773167743272560072467801540462465612843751470415128435186765494096846196365233823065536638876149520476101015558298391972545761641327530982367273272208225160097254121934212662441445011313408187703989122037551407060442820660805291318621768142410515463889409504989171190674836979813402593843006504699798620278732383702734051465626166029081627397519921133128761164197297902322403082306),
  (877384978101,36,1060417448093,1905428554433142711372925499587214037721758078221272497751162288091426090756043841494907598017734551467820129062039711083905626936247913628808863925763500335692360166740206646109030605653071727678188042148863217234204544761211342341535774906462793693458416793197512460427915411228147523562773400417583700975471116466520330563846022235518493747872391245493758724814841341943411310711223573269562728209754140539197685138024699891794842790015083955074128343018397859382804719746387654878151307354817568789276293453782293990736158637200205210449856696359309607359668519574839672045844939303811760154176049874105202907179199071892347462342005340877743335312546104118613604721178819355689547772869579136042023404945276070602455588401009137263910878590233295800283134831878931182316422546974542820546133800105394399371473453106675409810523600501034904242684063149586688368957091507848917519393637858514383598252874912373250400635325102771435058953829949766338769840462760881262385402755927052651302808861403512025749613849401247886268747854105254424365436390785008548956057280801907566872889372278393181566520406239867122893840162704168921806844674810996611789287685467740615214943165627575293710072343642252460056266307715866192633086179217378081569707504839588065185205825446579892516086619232216874347117996560368267584156185496484907170595508101848352270423559889110859034447720233106383915767103524),
  (884621142869,38,1064248358852,1599841420219314522609426990454105423218921670842418485342561533752192401952077820688435856534348915483294977178364928581509085246827196051965430116256530470491861290646088860039431694510494999888080972306414438273552399471562859977757052800421582933450619003095328753191979696985213137055092182657330066799856434752227957274954603213758085857089748875114819299266443576328623995978876757218925780758075868613044635919829894001080227881320645982178826534165266928598447101094723219475615870358808267686511589789174984438276480209097836946293911512925365688468144880177091372550541745363079648005475815505181399288917233522994181539484363768118002119249402609293408405063207998283734579474396978260705214744129295518286796027582351913187216860499342015546470806713265748027165591037932189139613636408546509618802259992671209282881908820167507561727003369525252243978272400047738192458662368668565479319125835057949050914611086658945171194511334748528468037769143593494433691028373824786106025545492048143026831679029305329862090631595132907622830902078142385826625287672019257899761667436187875485879184700383279618887834032347645514697407932784195877805667519655095305928250723843269483877755984029219747239318423365764524884285350445690820235742942406918362137477259583931810759218934243071944029368682368341213350086127851319586494527473072571719253961110936433033254),
  (890048266445,18,1067121541922,64895398525354726732324961357388435122127012197023176296167543840460660053821565029539494251590631683218034264696122494974284107308511279739444985219323774204270241141391731419852281695778365454740609504902690102395997387258379083066411258233800853214519129055652283667955273764107988628935834880894909307862658845255343649592228754732839883836769288042392417387416584873585998853060277835951904935313816980293952833022173099916113315399567432447220051108994707293678822034370177500170222682759186440222100251690542346618817801256049602243515769807572647995010440495120912122597890037886388167665170614331217643386740078470884168009246221862858515821492664758576669998867992010881635008175951850909276822485440689970948516289143137620381350222574539759608890648609327089803920821659050065587897518011033054069800625017691700625486894493552862979835417593207109931732698891569571526019224279177416178569062817799210301796194175838070559629595276633618447629438364414262393056207743733209083131287367537645679041225090150865066579261334178113166489640863842027645122313932298163475456133954755765623623158297459933934597444111248978196526223820111955428907758134254345127336165254968659109537452726596843956611817185890706154000887720621326725253027948237919098384103068470445348854283466476069724776429003713740342710184040678662691445351262319808004127103820559292365240073440310879415700232881766418),
  (895475390021,14,1069994724991,4034248702844041212490579932252921611544637943907262817797434799171470201557073852823756928628078559239875025318369780030016662469941946649595652983556137256813790046512878200033889701418337963965006051802560577175342768939845593036976779827374208378994137717745718478548923181160129383863377714500833827600240852661108572958720149110910660939558002341003258291572527562285653256755204935995613661376917838357313132880527895384531259285679732439876004296927404684506538887862641871793533367558481921964285281566207881493300755101723497706819115749397255572553902939550843229683838078965220617473172328819373854745311697181122779874554553901863013122462450216087650516322390036360440862930107590860183364779479839416484237269021595411093609514728981051396491843484167506737109460193093907258118829762848253194323477175985394681673238424618117900374304198295183383850264848997285716374801470840960103387102281955674102299920091818146564709827014031470286568232633247410771901319554950168961910818202074469848090962252574071760845412877181971143354203336648816902578173302628874747976670862470612140562575235045717840081046206237341370425267337512738719687782060702936596180321020936700285509253635750796073528830775611189940101863395786959221433003000635706871173224082847822301889603645792875293612730052300520503552354598242169537005558845853920272988394512901733763253330205181959274943977241999993353716548513742569063268739033167936629164945725385836357720669261975237814355734626318),
  (899093472405,13,1071910180371,144076116105026422077683213955987172049794598493521851152310563294176526627019194581834699286661604364296202347022916535889686769923537938716171286847086774749969002384596786840103991672925329947343331063427770155074211617900955119783842672118110766006632901908974177060341103627073019302471173163039529087856555744176978037396463364459728781754735112322429189149668451518178391109965955324394483767717372485154344109645607325305987097693515362835180179256398061020476323122211556499734853207932376926405724791204707681943403921264049396609006805996554797873989830175199761298485387007638283801883236689647107382108499521830870554774039461041016489509281003949620528489223269970905074459306736302459220702019547087519623191292384734016204153292583628665202018906602224336525251603640177010309057797516881882298492352016670952716737983262607270132517483727012197553983545404215664695430319729173756586338365595062680660740895431812877372432103508162641452169217988458117536788897474559007496172962089688422976330489404877158860727097642122801091810302377012571498335368755651372114214517226227173471179648068189960999684189105307768976427448986328977350032155835488456711925116285814880983095348247156321513445141608688855026608607117903510183664269653856019601520026617824709852013337387587676911189041369884809435970383389903933028388131089079434305902773653623681850119781233935342743240435915092013861735156260304243763566083486249320461),
  (904520595980,34,1074783363440,2825119750295068133046275939993909709406367323713505265459315637905676345536626293704675488589260860748327639709137173920731951403608645554044868660144844506470245065651816678763823054139791767748639538990150638732669375690787565772896789977203807739664121570343714887089214514450595823550686738850218757146989713322036648642753820481920253676021014447481194854262502651753502047661276659525402706430636411592975828161562099508829586668111115513395109854213696946245444382396882384067237568217158278600220209599146835253578489406336343151189613930088210047038185260952600370308516011445208686411789084979599086467165355859944725694412425123809962728582941762447668809766125292036682320708339243905477021786509097322724592047781358688654819231675621807298214387117747219287900468416553608522221068564268920333334830854829240342922154712894290043842469929363957197012342690803900982824685048618128240375261690327593971323218716782173605404224582749849877293138832351766054864675360439476584414002197951268776882216308538947728412601984097398688205838570852979661652612278951860254686058335969926271844790629353420641342208270031221757884350023685512448440058700886114337484374272793682233105077204541241190734853220798782945753883846218293016182107824438416363927055280994216428444915389567389324398386627883172482171667817356275740329539638548843380747593697928829221514362484362792392207165330322255873882962931762714300089326688564794392601),
  (911756760748,367,1078614274200,2166920090848758071875718285140057416751005159696270220521282464767329161292014072591078245612596898072281766346328355227636057601495491499640322979103664604289272979604329356991171951413655870879734423968753360199043593816760144973199113852548250197092333783147854412937515212954020970225665179337399480727472991675449193102013134920787334577385808063790750177097332526917892817471753515845242794968904771314619116599947496733790513263162329550459927111648687736427620158201716094070538537951871379766545094344828130929956695355911338012323120306823451715031462220335772169414391594167006178156350920419094052165610167914411110461268749821683688868615227357033613140250023268065509783667065278392708394859560811832236541363044117816659766972585717747190861047428883126407369740261589374247821637147775773850710503666045712749306536860679814480475302224110993254411516936275574648214205085166021200810739883034230773694388545937394913221042383447293171073550232761955483410107145463004459790695516483465546582471028218355247018566479556796713255692422698645467411807991130982328773475371622809334492480648758878324983739476638851575010353721339047582306163617614381874431481100908355694891487754620310100004942746233865810638403667587502647081932440160923718980103237509499033380964673440675598641747857727019995054942657035960681021378302211806426126501160126256906444038003920300090795968570497696599926853009427),
  (913565801940,26,1079572001890,71005637536950266859381232112728945763539264344828306143271560486593403491356740356298776927413026978480545154401099877478772442142343690599308134260532732706201619609934276837587195917172106133871081914317799991507034184446747947156661703814634144525708707998008458816251384002569257451867185209047879387871204551619212961291157915041456680095560174692760439023817144198034492808008028841774151487792329682953537003080501671809962277185124728289318498933838941607691483175576895161353662862867948044774329425432639813103980182791718271685871197303338487878584083758297912537998879531041673796548718338644315331462300423210733230790234754857712766399912593119194794086806593069940818740557287181574688160000792113734275418751879734552829753823414953476094445474790413131641435788102726244135203613376142299491752818110914608960589905525552409231223954906049653580387056710893602511501883432974339307108413083128887025933716145796711350534747018569142130383300278336545627512061733021184250028693063264802460838419823041103490520974110860698134259386477427656718627900300956923327069529567905088677383071500060183380673281147978265407807046271613919524057923934052173088046290683515980074753996655241913611663990784982482677298300718628183952986172825515556399496330117069056575678158390023153471056414552700277791278127736906225925754159696170865246299198779807511855878660951311312629035547742830479087397802617307155),
  (917183884324,50,1081487457269,81863926464755199403099939388896761383250802034368901975272126012234306590690524880146263698197429474859370663269557747745674765187464278597253048416803642263603372841492136166566087063218682207280270168303049877887835648325795332015981777788205491344689016759413012956141017243866030714191824361813674144764383579334120817505451837390454665262525134343101381115435421940413731226549717104356884852459979799411323339224358950858804244052588436236186173936748396632654962970192302057393977957937810448686100383644316885670184273173433544569264756177736328905861568569464944754769435677484299139744871046503024889127032291963062696386369891106565984751482845860111981120969744187813712691553118137387386039080599229553731986114276225209376739577209148925789214031973842381792253754292803609199242826962069954081021131722857785244780217186734044349643294630814234757418999664481629047953700252803225612516203144919462890258123218358321932454230834796583437945192573842469209796111100332311400651305476137455767264693001252548352753674746168106314690111997809765423914916226884936439847125025995993304083885888660318455786023104494958991931233734517315302158197921296962889392939065667858810034433429406311265982767208143582194087557465736991869297659979195272693476573779580974576147697459182149926127479545495036348633932977971877239620440743881131698915657335334684241010827370658177884553672393033689843560871656431791111705677633028110),
  (920801966708,50,1083402912649,2499432362445267285001119924845496044206424924712480003874576327195879998502229365791791122084113809641299516507208092510064403796678401391057548712163454945325384493937497941613520030665764622787993234036869888529133505441473951917015280395454740709330812427740476904392788628922327452491462095348254846752924429549349758635902371000491874980396039942913500311694573526670604106915799821464623777066117115903750843155788124818312544781266494222810867461376628708401469505368242288902014555857086317115948948701355603226006035310290444055527526409126565208637686855505366919299517457695493494566594709472865251340779465561357830942408611516950347113289049384713796649547455330512268529541312710611185961569934885711925348476368148043052218176620412329105182488790273322264089402876473533883225574849393507657426993479236953302574215796697793851493299712159579798484585903040256597048265065587297758970506310427669156004433245937896071416261783461752668392354617522656211825179532753511508478463789940527268579884326363665177952820611563411068584008068733090856783784268682254198211862955695276633868325833240180319474259603096339087227902971799855867398295190393585202231761998126127061607421686224364373339380790477433992895061748082839366405729096880896522764218769404370808704774982366134698169206572408152820237878581765760791422437255260274321151007244122889530053846488831701932510465060934313705864555624684611065971940229163),
  (922611007900,25,1084360640339,61587573181022058788135027388169030353084655084479182911806448360617536001858951473325410087662190856433884089948532508816766021941398257966579011401360018529028457210876656647998198819638977782340287211584515058925271572471556716152136410640053815950233678541568835299627432758907798320218008156985491457624161631336033260672082069452204366241837142360369213647713855328760203670429608758736559933953854022176938591286066035798558465353517024204359479347351105423070598656279286962966510473590598743180169049480796763784383026656918061150569094107757767872461145544021911408128507340737734995746937395522136559890916982574672216609617037536146446936642508520032780042505962475837279858093933556930303173934206890984335488808634243323337348368713098926671485288261341853404812714756194235814868088059093791248888550119104451128196937062477414364312844369227624068400110092506922861712168877421210258191009045285604977124769622010542975904503496572606973164863712627546277804307759417361478569620044897853231500360447625035514207583373486383201320916335156314727422436933783415055842941346040330984629447267757166060501950697424037631699345158472034688212426423932421742301874006191152324384894374736560401256496073733620109434646942052043770393173680685517965219428791256639082396563746206362669204639882270135988192864511871475657476595858107912890116160440795131972420898280051269187156982080307225),
  (926229090284,47,1086276095719,81973850484316481688603531179840630495479109351923647699354520021183293741748393718175435069189959232753930500593306924883929626747420794709159047451707082320262352558328626756113789135093058547139391699104538795555768293345751836642320897939184584762844445121824633942687962266649148462691157702462987346318666146799867760170412391197512519856713634302507700011038464123251689896833509060857325681861636608611246464568828030960679297381300272555959298886836172995260510966188655691430014966515911318322098968467788738827943965999921454952101791777213074711210143829509033815658908977039437505424822444481333719888588471665379454832657033677363790618581644306700498515805145814803687424240250562637594111266314711923023567402492469246119476407513347569947274869638973748050798769444983504614375859178840432199142466201770323877668506445320235518491912396360585748015404840283566643713832740731472111987068129888367657470572650232669956268968647302618284445760728446456960324917214993358909074841817062020662657808836771927380141090544635033504288331828925835088302392195808416113038915514778991556767055771395629615493720747992162429474248761532037787964623127451816455240076975884866288393354566209283617274308373310223533105800020627879341357976607483354731146751858959875433158423763931918800972405779987841686087714336823229938501883468948166192049373586294090630982818654288542495980429305463143263002531782241873866854247150125071),
  (931656213860,74,1089149278789,76258009255279717640976102840033429998159844280046325351296086129557362651348706967722909088580830529804874208267666361758492226384721249419191232194010718286976198487860446333924138535298552853874246326029359495250632851567257351874158474195770219399435165266003501066774723868094959580527312627234172495418375397599446995088707573831834742068229948649976195781606180483977062258874204952611213841303201120282907513143988863653248024355220614775938361885965247362246719511320290017913957116483033534236632712148088300445061095221019183787005535328263109054518777450594780153010058330128725296592432867179566451805039268783560149188284716314220826914996182711594911005590065682094902885514590351287799627846832391097936732289637014161244487911672672724932690750005832338240704853667109883078539281494464925030968126511887268736930346900888213173338646767783575972146340566872035938878443549020848905830645275511954681515586751343977331136466022197220601801225111775680698914422692711264479000424753959663459253528852306895068987920442921480059854652177563388449486025955897021191688699692974704643946310703332599559848491363464189265343091308683569000051928184152782999509714641376525081764075387313816675377663057468099978690476484357758567767900538899547254153095707905426711903153720146702227384047890634320047677167375232030652733652248738470081598959059034935293612769216897258243053594638803081533193532279682936781635622),
  (933465255052,25,1090107006478,2881913014094414330316635881170348175095601012717334799253501410491063969519863272743398455247000355617051301644176340769814334590617594752268720548322221154155039488731619475562238040524040369117173914380140352580310922140693092590273956359202136086186543343117189259084687682429123160572574812640243242559789203455990776395568891447132398417020615509880069885509194222937831709633935948755400024692052537571477364745887824698970126626886002302559594327868381662136552093905903829448568590224232496418339422580968765986826817551805742929801006070637347117415641976059229419394961533106224405724179985945430109444098099856441282963193171323957478028207613623417796269362829853186120441825207235595525499208119879527879844335197147422910964076968731945273298817411705152395435195605901223361579637047473547272800826122903934446827530706514442252858445601635465320548286718902669211051913505730004961264857356034321317406516619723288046284607410695286366829990170918656957684430113443823770428341565368598872514029163667326939105738762304485641071740289806107144326960716788429251945761709410139310682668624942606774253283085601283204439784959520393372473621837750643216128800125938005708834112749916098592605329788482116303069114993925218959909608491022121665316925479425454824888296557250735225879781240578770690954733939505180507383559643425683075527283854480175363482129132136959461262589315794845623986969842222617245055809123578580092578668445721),
  (937083337436,51,1092022461858,81863927150781798916765577507785766296960141293783450059611308965289627610301566207360142276221246403159528913006624191095575056828116657148178028524236282696804963223925922203736581386328624764717904805060324076437322439941422831389391566306666270866894585612426214309702313506233427145940211566646703373989762068644954138603820536234646150293423358729876015031035205072799549112103585408834053438998276363906032154489250846549903710043899029266367014523304178350510903743065604245165806791713853307775862150336382386429791384387431589329317024255690967273284529450125322022954977773994578548039702908865286886755499392560398531791297077024030788753475052032538294048249230287021322143049087877512099722396624550928476500215237988355453610161724728724954568387846623014073369540217531460889576954012283719631377536094704932451855594053253515205885835241132256366439329610223705370598926151772059297030800847889997428974519922767866911097111916422300125636359594716370412397187569270241577939909500574888187526351338600178470602317241578438372378560097924768696521104839727222219714174589338727473019401698155449329871288937746780065213515349226260351478095291564454805019805273826736181898325358838425103347712735653345069927241031640733706542907817536063511026499315043896444356610518823866922352441506676421366102974356663452643294296702930512811324482195865272638918485628688310234502870607211132161750976118821704576521595882700823),
  (938892378628,23,1092980189548,116843665730578530174420037412636716692768108734102815154578415614583093303459644771661498660308317653041554622287107525582885309355599109743897747748057435848958577431661391706408937844266628707498522422624916738454297896707293389895793586949769289504168674810300104131517797018598155371906971935077955839600812741223612727438178552879104183378021685672200151916037538496720266563435834053717076556411215674651327362450649953390902703829704901579003398195055149435356256922853077398943697954486237091688559937104014445172590291822975453796247861341762742439190563964168697747849843192516467043280036380643942962155455598302800868556311882723873142477057542509250467430092642187416567192355465730756237183005463719325466059294234580583479345871827062349086171914107659920994455305981533064461412924775615526867618989159993635131260512520466610696961119668056073124604118323022345386424516971957561150460020623482854640001178243738308245571856931120644951216430115168690791518491152181686881935150398810978340976644988987385531369159242100703356958855650998055094282705384150558131553716238774940471729573896583539293773806055497137883360290901263970793502010202631591673356630549109150727008077144843091368316413638928451535239580306842577319087813480646550886425293320310359494898705949603732620009136269341761704100063097564257242358631158788030010848402607183424385655869037514416722729780234336807440723126653409126093319439577111346542709205541417595085749419982027240542666775),
  (942510461012,35,1094895644928,101596228604673604247053423529995905148947464519505878579266225480417372553253167783217040800833331661795628500723398894292879317716457687965744257713713366483961014331179892921620725252447083449564362050064821769246830103120003355499582502636585538100321076390814160398889353617471135988179617956551201556818519977206613315309358075445213386195196880224819542654751781240655306168459350799473437107961840373495748135317085767484733511271288052473863267331769086178349013551470273599148483925888383419381991858149329641296616098593353874823115532805144415748734117668333397026312925651653692418833971288848145480973044886214479689281970735594754169012153463591663930946248458037966344635738050001792902136813451566374238895844575575292248968876285711157777537657231461048858000473930776313474878612219318548652236022149594280249270124475527528497954412287606411782698417893332709475422761500478094390254684645022604053731408200316442466270396784387835171583148029805353483289733752718887127033116932159245910951168489130506199816574035080011824588026975758000271872164182089298987672795221199694853270143078746414815154955434025158702954436863344331836308062001533126753751779028950130699802111487441541028117916827085984797326251738425344244586133663137452096036914462502726120322975261574291315809091099354088455755285406441408105192400823138059373330868858889920444956419032430880456261653525795869990571673651524929667973398640410975627421057555521748203044899),
  (946128543396,52,1096811100308,164173936865052955106619639545357346075450863420473967587381709251084796058605134046100370203665270823176767310292610390507545680181698816695499221596643269218580577102023624610327406842907652775150433092511688553723477998913043721990511920540774053127049274678173357651827343197183694018564065084726564697379400274341283034499454127151578271187390748265023873754468952954107561147263155031881985081366722740872883802687295441448280891409936551569663480602228940084082674314805762631054236008866571459486991750641707644803732852373298303130229651618651688327393805625007053992550005509893268849958683984505359806978398286875089053149463261653379383654023459204181421886169964539536583008550622582149661491702623344455400640256760549759871829397091143027739065248731111499218106013961875822875901425727283774563583927232340688472574591719408895095009097794866968440716902595726654839994384659195560570787830212306278298235787795174360235311212105543287483587110577408107149987866450399184256324880705995564274358560015606333341479537986585989552854422760654744475046267900342576120012469480580558614740580804795490531400158680417109271139043709486859900606826239560829611093045269812964106445991121128390926665840689707252319073249931355436387971231580449611714423297727694185125144672340478323140304956187185748650402584399586088499938037795123198686867764886740458333403325150942385825989116553798703171014570846317064429127551325293386967237224267828),
  (949746625779,60,1098726555687,125486730262169762135317896390229131460261583547551902816173541074255559340688412201995222841573484853732270676850321997483993746188690078435994506594076173648641127627541107547554778587928974566658944601724926897699223691450718254631562307682002214970723240929716889609819654861535688869064554452798774755052052421148299079848737372858723117366602407665662010673755092015197931197840557686300310734600534193402325251206026238124910539725354519689687907886853524656080230242689776108056822074914438376732514477128041227964338368273484255656819076683043361960853721339341396606635122341053547431881923300256822379343516778981095773866554734991829444003100101032674556920222596404203191499114864045274015904030127853449143600438490311602685322518589368800388240585360405367741882441831264046022425151959259655517419667378054575683928879026148956309690521298848485694737960504980888875319696521789973253881608499339826028663302896080566163843432284382667932681366694761893104179828597807317870704946375492676202360153914637509694264728469281672612522111038056992350844471353731228162312039627497782433059907056470702519295029877602809409567367749865092557988129712617181708759909721521400215451508972843901151780465491085770438371368236035470011204786239532682312048391313601221635058487239206342109665641214429808789004262092364152537701979456799119547974885016867070049082387927299046724662189197235732852949677598103267983443164010671821921666880903731858173794250502671321628837352618721340),
  (951555666971,25,1099684283377,2880418747438984221575138579054484394075601763509397466061752622651130134223264645945620627169537339032908378278252838169321177284879906074396816779969210389076655200556783601871582340174941700039956791332258134448814504713687579770255125261369012026910610642484283155330069735077774146904744372392064853322983965836191731405577247788978155612495884936250570022572599832230640059546269288972445335493298278645008629874027413192064153330878672371166999373880582569243100881157706529312588608870647520803714336623608177761736800794533320723411761748204684546774106022834427308512353226959321348766539678635081376162867139103645448100754862759466845170426526751995375577825388516895904433298717866356732853130903113669088341787781553839256459558847510323164446420031175844970576904053982024880800440941104591520601364194494645074498212069800298405380394965585332940831130662018555462084504219520678700079710309185319626995850648446013673721519593448507110087142695341466044830215175308631246685059831538191471294910607345460359433453773511776599287556112182381398231258645187745741745960291534652502446745792794897378793294250182753273576140902381046439416586729297293118414207790872268041254657226858412214947036659777110307073939983992624405094288477909840786138659835283052297637259001416510758442998307051341052747990029012132457586131342072659266660229208129574912784023599514847157976065177284391640717357443268727874513373696847330431804273885209),
  (955173749355,16,1101599738756,3603761260668488525174517615188863831807209924598934237807790876186493179485534177378949680965001004507782587301741734803365277928831341135175849064677787215115596835343145766314393232199726532975448727779807449039142211263506287991531933463062961569373060164401905669907683078379753226301662707077716253680937073483322588738261308100035806296804470483621215290456444203981987785927250904440559714028282913220299330408546219717857828838161874271856989118097922582848532983668397864459872546468543458704895837236365762693682960546486980376649078902574926570638542002223467548254710750904107022744632042690277353393209130505621395566640367481488672063529922220011725787732471273046239625965037363731999660288558585895002202133885427317549983645526375087146934837890524866712386210433093273943864711782654577741300694693492499879604312552190838385258693766604141569278003730639753502013764212751357830303472315127228349360296341987572029296875311729576018712933256561699389460627297248539656441596689504090965067093969904958451476286608675462938515246911212506963040065237852577717376447950934547176552345306352636224814223242330343652788038985508001078471653932887153181614257510344853809598499587189396283444122907327130601461733750124278665967042042274646417300706929637660306178813653372459303158944775377828368855452867053512004602595391575497691308951238141362954567368359069996968582877932955835017129839748873110782410097737344540347320576789859991422843174396902626852880),
  (958791831739,14,1103515194136,3125198351543316309681179191507360531207121470023414629951762324048145553946822832414354624877028018180340231590534268825715095445566051634660594090321316861424394910533784742262900357235659554417234080714213876696557129613196766132551759414802610227507627197043116773621484071060533917694431788577482548661997915187413062657890789834997188142427978007570058373062159249131729627638487654082523735141523447515499914909009001581144909941993345657825028284525680718897277035245632701045439669504017125822693290676732666118768704421036540574559947514830127913786853274675233539563045812318772124944025964848324756144808436696631030169015394320538531446355435858988989234651173704643344547112761724103038914598593834115643544837640203294436927504601635369138659919422598263477278147501119673724615364470228407643780539989039029858637747659439795222576969215877653597098737868877800847251705787216379115149245964014539185382151021504305771699965632397378065507827318167420335308646498866984508600863738359838838184453876544712014309291420884489977646054744621583261876485344651501316755601871821604256550178991520810422729958767238797744154837829492048455017164917507783450004307609872171579332467250613759347140457069067498083926788605257143584168114232051967465143107871136782408189468737604556934592025619007509041448133038946438063908248142163500191229794597130903736480907732284928761101645170972912566382495386047876236276236263476728610312031044112952590350),
  (966027996507,25,1107346104896,156894848891095139520894295775313923568119481871151830984908975509587010081072810875118988451575947016872595236549807735502252244519308986881398597091774156971506278380729215913793135773520247179333280756459232129721929244288198069941334403608328304923374189585817050559946505271423644914756295034321346515263496906062969250499085662950310906938900081942328526449807973586959153484621526096216863012845851848112861443259969425508626905589792138983136857615345526527792470094932888280103339063311279666115511722094097174450156407643880045547441370278545190716565749899422980740907538516347941615270860088595972753697306115269590719846434493865401962443137413633415563234430107546658666273402302947760382307763210831850470303725849265965360761671795599463356794561983584044983423822256973761026096288304512460322773311672005846056341817540276247733235623982949588853536431920555810175009758223343941709319135632095504120175086301592954000194182863652335952049416683100779329261214569978761467103452982003975147884185009630032219414515445093501115624721168753184597799022064370286905228814355472008014094486226812045949715094133567928437894485034966560904246848596409690958009487033270035737117739623351205660679244116461849711323230907759726329236751978230629665631277488765387299522779154410277241699674970107665875960782623793377050409168027130068433547394094668015801276262772039670510479461225035528791490777745019124334309044571021314532285138179220515348329387777076866402465730157482454937518062712063576202739737),
  (973264161275,34,1111177015655,146027021464217900113826696897332725263992677245235375340759765769921676321595358315793996168553921629663100408856824200222228233279202247150859408252467733067100975830534839842266667921553815534324324565146043631062638236760720809365737651156890932116284998784614910142401670571759708611040200330238807804447033546424352900046050996187347467762288887403272954361187682691314819175149339042413976717830925533742048882534164215651915784785669922726104983888656229265384467431078641730872870580176200333485576812028880819741987703229375982399059104090549204854177079902500094734157323584313021072199747764837154772280990041595710745115808635044978346746850386975023595694768641466082853981426122064254046528721796249805746019497909807362355148695637663101985085845827480865505933785386389050535676552561962494464116419231989592438931462738607502508678439690713169577358023452157505486071051261612499115379147967146637950993065286092075500200224114463563942359093719782292814268110801448480985767633120600976807366166308505568839192898075887292336084301216272359708165665053804306137211114653556933882088915015285074403976902379702203679093714110677776869237066491520638720204160669395892089329393387557745409205292118033592483723256133576449235478269295599943712813996748475192483283470969659294304157124884329607446025663793188916486054765497107836563078961661442676662081797489052040077824667119756480459707697572122073226130995042042028600498694015898667840233172011225003822412202671495768184623135849775128),
  (975073202467,217,1112134743345,3321707432496163246331188833362918532863734671229412554791710618076510845321618321959820532497968557645886023141391955146239570271140442348384978871103296797163938727809080628503627237862277862565467680134681599115834609912767045702852402250063280431883645605108573149319518259192573182430988163581144944231812776296775574360981293248919387323376797664782154303672358616007630435853922553310829965048218886149608365237089771490908798969417946005557026560136229375520998040575254498891387674432693865098580587210836913760268752815787147330775918694118207009702279587200768446759370424853235812016789994838260258887403696037709744647842879799832895872542185459286428021124083639878624694060967916734038125480702027418268997431876747798183188245648611973283453755112184168452635408946758505119564825816274702990331799670509964722608811827421283071077345353242620024215333945555238953170733956053773323097030050924876216751592590598955092835334727130299033518364132834988407580177878938129115250054363314451246689244022578023923040129348136388225856280573385555743773541739001378000063010687342375784176331690120490082198316899149997123970033050974119107016586341345706689204341833327586977656061267554356000219879575292394694111715842019228008127728257466804269660599750778322332414658198441701795262314411569446563926168573063293352400084361606862293477159963366937782422768781431400872222517710971986683800151963218413793786732488716042846217926550882611251808330186771),
  (976882243659,23,1113092471035,134707464077824942337468510470862833586056015786067451720396765459505531330033817289099955132473210072813434422519576362431771202253476402073825507685965601641086933693407110021107571126142512608078328923342064644129766098561925113614726840548210495506199922396167786194276221294473215989697352700125509316905705381100174534351130165631952138941783725667139631384151442516618672916679579436166506063027617499000914665841686276362711338429653296395056400987332369693807213942025530989617653719035453685677034771069041939431091324138349920593097132757793069541726878765043736054247117715796283066287216864892977467775430997077328001741377909323128725892620277145753783842799997909958244508591060355156085110388557131734555345553890184519737847223149376933585097055722356795923857075390374782927977471350339020836851267522200936895517035876001927998719929487191465180751208209887878280014863097798426599898375402969548492624996341217962454576328284493191715648494002435179171600307993116864965405243044663876691649470084241929655229240534133135902476673242173271802839231675214399909731032794397398881149662873577850830044963180011966470728879588891310782785395026708252171026470528710434359978620463575590262450122546380100890530643169206604560220764908980977125587783949353345952364800218424236835099532652678178023350493166336736611589679138039082570529441226250393239494218153030762845487471775876706511129820851777284059920402577754342597799045595470413882028898743865464956295550481096358662111251),
  (980500326043,38,1115007926415,108942009275073003919964433390299526793575334732407057865876713683729299343907070574999097878245702236742082164164459312028583791699508469956965011655418841809669830148290440064715888866926929145972376131303802559018425454068185135412918226182427110280552911169299077274479302881012756806631442318554834179181125589784653710582713830460373651067349720718851251606773927926548042680179374153375918054731988118155567661428395434930748477554322888357357319318800754362173221945516709694846415707932276962336900671484254312871110157657708366151791712934226975320604307305856823681281864464811050508593783836638616313930578751391703505057224073766934037384259917611121326385814261062324254261497227489554822086398435839449979957527359820857346025597992282808055506639818023343998579287865360483915175514996075344506196263700615603369255264066831225645391142886484660660591064836857415097254336669391194119067219519855334550812946386337215217968583762973705670868696019802844233145437515090990933197457896729250935910739226947174563730564611285342320503470406441757227304872538508835340412741494425924949346958614018024409776575040741400918825316626297594218772998972615585560307953953223678315939773844723713899602847271917182355989961898277467101427083755528159931120082880310862161325726004438245230689466191887248308425206624419850584083974320762489857012593504041715319120192680688520332255907233952529760218754495895472422869139451513201820856137462218596417265241504317478),
  (982309367235,31,1115965654105,134933559183645945333350672142608857068538606413334429636678940341974699910371518815276899594523559719396971818772552389398571555253754875793963796094197268632196871757526296701889470215439691403867113509507047868801701076154172367649093365515675348787885878085177684679169612720557352312573718864190622890844246736854259760523762167928597493158309744038121531148918759809993163946739107672838294436536788446384664822357441374520568690070482613461221861770591749155115456039443470988750554575029276596520606046917865882312899110764585849260588895735145888064448343230827373803782993178669970996610676793921361621914345458399539859484715603366099837456836094885225298139823025989792086287011255159280992354638266671643412876850470547101902169734651546460635414004947413511272171875815376237026361659752181614255893796603397147778356626146906311348354830020311172431770728137894898823004001853898483825951419608214501419620895710912231172398376588456543498207555305450804427522069984928021915458824539877335955011243685798848825855354961671001212784534487981140666470436288024530042204129073065967669959897292356437309808204793292033352655690752495248557595309842542516552302404120093604882139806293512819078623638575595657300897799343314287217824139844919899267943908598937550941700692912547689812521622964965306779608681701040143377508077108537044718803433853122363433650945059097063326333088078436152238284425482781335770758791721859857149776630653606513574826558875962174498202038168454243135193119),
  (985927449619,49,1117881109484,134711574897855112014775301145320552494666370067708434464995651312701261477165328705994651206805304999641850796471159021196250387188614890637230440080907981503806643995434356014218694305075919900929596163991627162501081973178472000336960537421005689228130753966467462668003549321452775322529448919931682955703894119833041481868848364232549242535301885525834139537575938155060196242282118628012339992756908105454621049453506040764728923213078195209608528037680418278135786756415270622826037719520166334290277312350201186268341526458574142782936930197551523691557633327461050458584303288802346830710796973801425954557734802352917088031980376682338271865127199556168818951538459255100869149030221147536702995355787318974887309138589001766706027038928788118553322728957173772504461430289815560816226376698418213195589966767966503791029348816686685051570900313417346133417639562952689718187431894860611297422300404419990810236197303363446919479431547868383269012233865481894178129466305866553928708717424937067758903648681525105156047654676006840874426145982033924422077459906585650928681702012360581635361034044918833915839524821080394397916344617773225960798073257463138445393844163789848068898051087331043631866122597669902648523929941377631660360922380969169128338979799926077835215670951492537543697784373747741905185041967889277808712162228759791720223687004761203216480211488491832257614471481171718405430774005257607336257995779992980071378885917150847006295514226708637676148375550370584434802714),
  (987736490811,14,1118838837174,4415444912061514873168698547935580951759430801513504391440772687921966045964181585125247355414842333521152684753938824882908458051555951877956586712721071030884585168145110328843791346796511999661569451833590297867150237683933358940605067579965676488384279701945302859304828099481043244084047138235101497295277227494316096782576129068746163157411645970467305722057436460922318678187304766664220715045579107293132773142821324413181817059441893580980793706472226668277288148115838529658210299403114387610412415423847928108489557843221895823418577247472608679003247678244182977947772017840227825432411847457583434941025402990661683911507295252369778019854718856729738764532570041070715822744313017999662823202093133149502118077336586465093397853072525106249266982102751647585188300062260456757118633914431239956617585293392745812971126279497247586071080247571411629473098097760015011896444769116486646631222264157624826272125581418784750009677922993680017948103198170895517791105537474749887132095340327546670884645043572995884638706694058505637685886961558910835985987462874816063209277811063585498227206401197231053213430360998019595491233540818177272861404435355393316675400987570410933959034188721609053142617009003685421144634534473267940708247757292808698188295669757140936239600108549556513006842145589314466820095440852658364048413336367155786415740912492139751474238973281494590684153064965724812142766671952021559645694283483499774730399662214667780059542342029904039731547052093743165507657072654),
  (991354573195,16,1120754292554,5132588776840300274841554504209954430676798396998219900863337892505323857915226949718174098463863920457980371403428132252198069213299087213946738382327599802481100311174280420620928156889875723183767354270995714686566582470063925533785318231737607039021250572367413005922635668328243235378479714902355235467481245448736843754236333936415885731733102200030728200516922259599467732358968043323679677832387965265691612543093907669767152283757124931730579014910596857680243083534619791299032033835471058136593645876331354939101356786913852716648600123141254032208576406087924271471983629633132796588198474655296907607241845485495656384200003870821598597747259442306535078722572905943913701503113722842864353774878559548311616145428379199357483527480682747668712348983376988165469042981843235594373348553100519962023816629846970089786322698976561608444946742235802407402941242629937783509481735232308038216516103634359255533977222446412827710304693447856213846502927683138331541524538839077176155167923494546470557034959515234141807910557043046164194494511120660711747304288576628287316655235809855761199200927007483340261805665041773259211959676662018120969687792103314273357397753609434733957474082233036994982039543093310173677116922693483063098135902778568248384948124398580400449123147604846624859936939842603232678025423514628452195569139603732950286939867451714813696951486849512992791313815937449835382974950826364545262360050213674543576411108440979573704075737205609559501597533008089754925098169931804493545938026512),
  (996810710126,83,1123642835635,135702282544038792098452875859111604014156599175500301189616777009505338338446418652162175999003377009791705143514035782871593435397980418316728497311685265831758691094104252772491872414225169361048036843812137829787842029241003720486315523385292345919166625184738026544889937619259768253468365870473556364427403877545130775647993485709943089789343194318274927501483686733313453844537705455064704709350258592380232258983133483145860376332918952556786164751143252800473594521435289809914966414907595353575222510483728210480872901517878194508794958631304848790955966034094277186655812417591366631177173782550252868665326481578700798923426507147980759955542810187984748528314066083736749475610849901544705917303477310928402497184684853001232120353642783363839553740630982526600274366023531025249807262044170741975195954878454767848170015296306120420176946588047306912631567598905506009090094798652905439406978489181511078627338899345226860272569609829625190924673644464845653351533520651223048761273922667277688408234292004372951700024364326301565703237571936373455782405862194761895477190121892049932068492731517579510568188119986444701883852843923759845476384127686258073069613277091161340581723169854636791620348058503212470622099522088523742824790950111812695916184725275004865417692797182491251300502341107969296558402240422320250060682450299718318023382917510425885871897301375225295143527259569629748270324797638594555880468977466432406658049808081880871835398767839450823048661834232450461728789),
  (998590737962,37,1124585203313,1026752917816335247572299646189337925740963193312366571066976327135453304759808428142969208175476490288877540957470049596557811753788433246544439566688994625756000316418981308267280756364840878188852272093482177228050749494813998817011357668127175622533096966429216943647183313505950344470582585714827113157988110970969473322599625902387459630225716106745828573332673139247655721279201533907584916333182569965269003225445820887920164237896905211197099403577215088174286758054184059455169405661867007543567259672232622195624657177643271010787996364623029642204970205972481621633688896795082674182303160760723866977280441646685237954459510869573568138797214489153837629240208043242238015570528134172697204254534776982174748395204199202149372649035642355633057626032984677062587041975649047367752814526881487069168109504292262569875412431310887333313021604225505940994401408723352317183471395010268172147030296687536097217143591106899489980277017821969310359071199635610646883179507537109753029526114574169893356753863237404929429125008659885925814458360203744637140011881248422834210934495381008188694176711996777107171868343869635867055381323218971316015148397102745571577184007802196991393108068880762685127863510648756421155656912396604629255116950402193375275974776196972338391510302351946992614486679954150340948792021535159807959954098646117226253890214749789467833875484542466323274809920727359780194241665718728904255501782190649405588107765917273297104175848958838089504274230441064949369115264360186003219829174799144264834453621702677),
  (1000399779154,35,1125542931003,179056932493349286687800593730670394448703451479886714213851803064221764616449431140316091316887444735708298609332736410098500653346028089995136526357851185133133726224368271221420261987787364384196787833818871523910666467704564205952802202537907689967632377915166294882808047571981747417207695470930286577792555479261405796104531332374105044343944903309041118924301003534184004593960985849236358771071859036288652055130389882147522435288368398674784005509767687154956005959899082777346655340451069809538331502992573435595098791656286961252836584848242442526713135341544868612446663027443598931009113971764825479337250808891503728402966522452767502960154970037328825153391427932982903112231942515157133503352072263815173293636817385792907276770865087277351524001341698741542723357088307169909576851689209496499658833335174691516732544049106252454415522943778192242533575334459621628087566063333966008603992731732314110981593014100525867448936135129246570816664852777648933581822026055614233616924889078398912485228681092465993202971347106770141074212582550723204803448602973253704421964429148238076564199055973368447197485729619437068705480122965798671402462779846609107237347349065088399438814922040045218459155774468646556020523524889021620491173693095380453089713934803182512226363257308183635533389450702765359936699680306887246695156205417547311462263382534647525904940295690303419582608276512381045624953728822712500079013658075758935884210292013065041647623400617790905112328956104589436908337931368467109129457940971033888817179),
  (1004017861538,43,1127458386383,192436932050966760403859017074423255119225575198163780446992418834881454356766576448641117615489464502659321382522106024953720254165438665852009866250518732223787870113950880316578023384390337715687766985642228230915434741395453436394236998163811786424002639548212598023891890449797206082987700947108344843774864736280894343093472465570425927588482074954491468119692093751985938109267544157467408526544868432592571748555002713095281724560719368815174111668159588129628674240447364098051158604936941896585661853512823911373167062076084718533614733259281151738277605367674450128778150109374279017210532457990853398376632524569939451143756715432841773636442322115601565185686345290721858527501254180568736035075852456461047829146612117988816882596792255751281391185848539150951818941700943851496656993214741356354606480693325918828923615588913176018229248407696939447771662609547101909418543882742388284784501069430767661435617947855738268623461562264790788758302705794471691381286673452399608205113222067828208210319988007671688732983070227877783875242508127670144092113450322766810652193802244629862920494004346669082758980216653639910682616541448074545912314227723771222930241941830379369655125481977412798345602147002921259920643960803613585061135826493578839905010445132449783536106133610066460248658339298998606104535380695343031886405746117754318607103788112260851385846251847678733086541890815160529947538486528502944770499019148130629252946295847892663181129126350746661833670690588198631827684382914730326681264464416502007944185956630571),
  (1007635943922,32,1129373841763,167019299761444129223370641691520093232350423550585527230960758333070422575727904438070473465735004982669513609113989606764509970285030250466192706474942559099048207934255562304862028189765185305833568499222723513399421314249042164767633671540248991837906113831680598870879292893847494976280693309397494998666280113898061752028339531656720280362326763720276669404268528225486504396765827023958295024213585189175543671462782674898769148650268969086338492068544952972117659959030098529695801958677363302522843883516221330601161851128027772844168447277066334619505024394603281899866195440197176481611323288221328242625664834829352490748495225114278251605916424455909525086989499913526430618461357519508490500343099567321567882983247381103303104141880384589224441607056969982957420773736097578968133699380039193160578529912679451183368043769538989583735450508988114576640675652095238328401644198965855293169826516105211763454888636860401705846553240237228768513323078707765211628030562795470996414440795955061661865969812142656884099785211396876039294432393812008044823969438695228409346010762759384757106396107743075900498113105581273420370781341481207244111841047063229667919460938283218459797695103135946300764252709208922653194884979131759422024147275923724176622366171261900716311795078099460258462102437569905056003478841043021230769681945276206487310091555009302810369506293775900529047241867212224030441880197766992117211522406157680745294045591171671677009175263889762369390231884494505368534827652279306590220124668788768),
  (1009444985114,14,1130331569452,4748275736704648354981823990169610040625758334520236140724249938072622506606372868514290138624990723461594279308982700366183387664278243947562168647603913985694695835640456572646170098681464837531055964735562831580449578433438141628353568506988047982228706385480248342321096399101368250275113744563162788881994206557373205917315268995349960901769976324369662207376944134561368293214293057137227541826276066935508851033224037828754063535821250949655848529589368413441015028922137252768884427672991042211215414586279987202474183170297800821601009042822464686834435222594225557847982142569565412882738324984242803326695337304656120316503279431955339794217954073908883152675747087287811812273292306243354378590142207937265144130588585916796865827077902322038768156731287641709686957168699079871094451399052585098214265720493171275642902462586306664797804182141108481444927735699107394681183115512656414956675842452206449340779775049241039095827991228796073404766965531457268886351180659864998873710899585545602889770230360115748525916371850054782307465154681775520480544942265186315671964874063529300135139889710738289024356455528799542980784154043658469038263391648361868135642891505662889128947314840802436156608830890501498947913017860994206799417475115128202496894594461945727264356934206554846479297184179815092578257059181601267591623984918684154818047814441871221718961504426990057526015465827083121459211535249986397426995690024892504777297048452924031069371172006255379515952978560893858839521488593568497678),
  (1013063067498,69,1132247024832,5465050944887264282081941422817544913178553703055796519389399081456499012903078202985453892971591305575651270256200825536804755437811979292499301832451154987946537382769763381792182871188333423992245905443347646678414443081343068968654670103312375733625199880183352517018895604093397758005600479085689395304295207491846174287232556120320905075552165452883213677264301642500910633607977322454715086299257165455239248959657986973724526736482916108223197360995025429168248974473711804327859118895112692830548488592098607224314403378277919025272277293154049474605707815003269107151189520565469223012540765506779993524426384081513076255773711485683524627863045904073298428627858899330373630901450582421479911545132243645337790237811081124016138955663373082480813390877746732935464140857146646131207501403284139098006618559774257632327509699213439692439570460252792627912820782974439948676022687748394490941024594381852854939493013532479348313726916591485037486581064949862851457136781574951865770103245547776715150705632383035215220917884411238903246748522128477923603093649629485897424333404331539691998794089527143079372235905648723608781262795546245122742128675398500953653314782965528816688682385098009416421641127912193017525293382883419993987669730280144760746705145470474534434124679866674013915183062375918977794521319755149082589877501771008636197001967409648766500515867839845904805176254118016173811403103192926053377133534475452055826530583827769799302991621029766386703523426766344838092460301581383280724159656387435495493),
  (1016681149882,34,1134162480212,166836097606133891116365167785994197036304865510396421907477205643285997959553081897217283856179392913233094761005141505305092348332650080868973467255525631032582106470998615273753151459902398070045208231568365269896719591014339114809067896918303753761810141568174727445467974161201865133452762590090143391539079865722365621176365991792220227226293865723655298495744420293883080711429531764933601929587468171279350619999183780708568859609729927131821886339003998948512607892728916007981443345858178870787918417581560065092658445424845541223336258628349850072648230056828564306311757374936069906803501733538289620412196768817879699398680366931207118004850609756690431468203514333670160400177708638132168790339700122078536669390306860439785550698324481163128216919362724176436276247037871006891499311591975704414160343415457285672191129135911230943832778353633665112732808552905449389384386081338537920432789489549334217338675334258035590373602911419364957114247665186203312474504642683747814250743785146661848896001261671061243188066286279327968719363788813989034063340897889755895156093360018957069640334542538593749389309516164615947773315149509530623836249836216838076296585693878900212633859677811334636194505288104021392158290625463177960412833131944429350766300796900143274693132417618521399949105550547754363603946046544624396665404569988370382824883221909598307349511487222218191379176437765697116513895539589283593345591130708806613713959924145918535344500473755722730964621950226590057058632017847559208627643286192162),
  (1022108273458,16,1137035663282,4415575919859384154509560360427161113660626622272946965054274873115142401309147655572485623308262038084460183238751127702367088919558036616590815540656378610992891022179698738709022600992785208320955658321213712989959716418381083317433724174409087863808473254510853448090983085617674706731229068345317339168131122503055295100945373302443948197695758415216055795101987103808452418966938623504299859348304677070719861006768814355675385299692680289718002375395343300835965922732126853211892462318135842387980010002104317078050772202322248941471776567687560653354295611756736575655814159755699221424485396869978764784490003280035622706514049731175095923984188114062773659081937617387091664077148729533386894014437874503841688660736165212048726454606106476895748866380911194346826744051432312855737485610199862496800665438391658556513419110212128954703380573665900095125568441475795509070366891950501612247739068850667344508119196679221112066961506959461868916405820451959052748026355394504982716634607496011934791773738422631317402484907290099398027499587558231450423797429703850258147455743968566203250973702872692232571062557368471437937302392350674801471275486279103811136244749944723013566267066736452408052954327608958882571406356326642217417009127321892602624685961225992733442806966311951942171297201378321177922915593667976046274945314134397184223635179378921758549152977451091184112766819306765935522078182672721672099468103447651083162003347338935067097948361466062840525850498100631526885288902672),
  (1031153479418,35,1141824301731,8376699508570371833235918878998081534340259596090786769337036476389523106111875851540341846446387394194425797878414673645562591641835330178792990467826029102098386589822222540887155104254485745810702804182140330177024363921376095712596941658564471608923296332357738923088365136599001254344345351313823263024711871533975814008570477256316987606901116469983979916787160279225334608328903053507643179936420389957457097006727337061848889177369321571578750827518523791896120175120929176598662275775121858757989191166294792293069468894347857887475152922227747148879545462468818288282636308738355114687265680195748102539158354870750051098063576419439299992984792463949445509806189962505395035651348553256982941641442098670486859183092299186114210948407587154287144696314453980960496272288509429961844411528440769327746096198343099631110594521390218051205145664666637139987986164900934264778435699129784893721321960469431405939402057598207226332862874129722267714555240837050276416542140484115020677424440944154971699663747455382678549083497597507245177587358626296555641151234937631649233086577330974240716338751459549043482110251665069979895577896923271757812476100937857301490797999513460880667382290418601674993289707078567905576364482815816445688625558329076747043039455650452692353611206367487613937280987522842566998910575618576016844463398436875223977264065641609129789732714461449112523487697916499109404195377054136541599633134459504286724295048895749015748679535853103943726724948123316425258251221572468105339888810288543848629278803655589900272076733305146082692275391642955415587),
  (1036580602994,43,1144697484801,226004473659600594538120258004435472562886313549650823571129739808083601791692972043738499169783215373714998886463123346729935853668975724337181068448003501747804392918793662598810679361417912498081034529754522801297419531876870392757725610889930083820034441384830974667492089486031654543101900270464164574768006475279088748910057137853654209640845942978687873577904731541967082893271980706668950748038901154545634016414631175272056938722198916138485632961100630419148638541560049402367386875513556949122191968057732481293403268459698595170410547930777692763258232254026062482518190590860029142588834295456058761345605299971369136760878779063567141781396733056194850126675645797489264940957339124670229925525329653477716253142340806646453818126558749350495768120118387393705462986334173134581703217520420901863774939365248261587720263983930616623726570460583617444820479104583645034782635551450858902705213671014714669031304444026766144161335189994816522788730121859144955125800549929063674719325528706797572375719621555384959197561200932189246854563969471199675694953776862522186453392456057553154952566133784686917877173595111102673793828191497435754538352748963320890586277118624022769949326013715012530684270226592793930074028649437075897071526797872362281812768961662728912046034016682836478974664195318732453873917739278571412147958705399331940362596272094372302468795886068423127831248630610026819815323345020816870349110461964500703443434036211132367640782831567947310895250180866533422757816802698112754019462487940240867487869317612588756315401203318827),
  (1042007726569,30,1147570667870,7401071959657398959051512374926651834588336224740179439484615531489460460819072300715984234445954432099227703814313763829065636640631428489251005126588965339634613892397647973545529228594602600194358349684360237165276297651898979038660915984833266614805933104459897897544597327081619634854503049951598397350290044562188792180112150739324484407118483999227601168336608384981073768136685760986542499103306906606929820729516278704000542608750611582813079943105389196220514786105828606563030241971624547744627566988354885041552492730810382486885278244193728661167404777424138060514591120838487797449470507295805069475100955694577127319922111691006278923580217287617680189758152142314593845405754369624044954120678441889315259638556987035768350982776419782885179324681478932645663392777181168575835611402994616397739570849471828649402999822874453862355243835455519199756872839157049039716516137504991121906411348888925164084445553228069766210517760915337138680371702050803505078097184924131106106976613971624570806732516316322250378844748136402422545249532890907408460839518903932492247374822192347795119491611148417076899205469764785355152778508634943261168957570772956596961799797018010520213378567035425313874250030269010357538756280125547555966352570429120598291708452499459461836897853541064526722278213595012503835938722892603305301490924428584067447153227091759855237899809768012218612726235860672578997121877162869093722098480372064387784843413274763741300094790526067241540135831520861480255693893489792804992792956522815367475226083991022345066966844434051072030),
  (1045625808953,22,1149486123250,7941604500587646695629517179215918244396270409542502582881054523074664289841951867325078661614901712130323134090354986275395490471339612366403342276835320193259103498347206154884625838509776791697757800716961744279235307013655488793797377182288334576485284758006255708396542499959120876163368575133744052117522286820384339004180645665403307789773952201027596237144983353382815566635064662188064088862347985194885402328554162587425174964912895287018174010727082793509507312625128926158050053900225926598302464271922784614971148529806517717574775875739157324000029288079708193898884281417712473874447583160217039551276540853686124474554194661873952048486577989243023476988706676794447028729273985958877240469677655666024885091386356385169498889211357280463515859828756459011815376513503858285599151361591472159656444658829078972909296101236872989714285740417565421174537498450347531011124569997155045741844186671547125190024379984885901051901450601127277563706751881883729639595381420833475000013411707570492869643209304864617102555314500541316912674177148865149881657346096807981053965862919867918071216296020099509212350015789579346601426533023215824956978434623032905713207004985200494779110704924902932318055514705285900719531845333743111620393808012982328271744072241019502474884359634379864325052996337761789248049338505354644734696347203601081432589369605043657806084755761903531945980847575081736595379054274142447016956461641136629567087800219488981431447174919574135935005322377010866096508000179112510821731408524514355511347375723927053962739941700934302570669604886),
  (1049243891337,16,1151401578629,210111723798766861266680607321951995719133094632932493214038689328741285378832229047024182508586723794910535254086917681676105640821522407237501380675124038293056279841162428806471971657003534767740312825117358932340766290832343549096411570555317756115142278997035111711909512714749647628490022988400262856641412598391609979427785389370266969470196285999464994712224117125237923927626259713858796147782973997548569800905100546925997088371939409277535898379823139459489816668297122234691416951136329000190377827892171049659455052185332379838698364354929436426198698202067359778720372769886212418625978976404786336078397065587071119696506597440364624495041239895954960367326292165460847109527985474120053925676492523484192248274375770239070744060418104860076918884426962710583594582277268702471208514861018911747887118777564884290209158577053423709548608149393820945975667083403230268319190284559720503711835563700366381755759071500364619385045596740016159479434021634847995702852317249098371049587260394136185489996454151637655078204752464964790139573816634141834701923565822993812197998600462599207646757749796013961301928928268701429377617069547279283784502378818307482178885745418393378260585636071347560229535840955978509085195908571943019076094425552078202490402574509854066956660273154577529473461463004894115744638419161221272283554453315164321288618717463611308092501168759752936348309840522242977149280167328449771677598845097066977827211958056731616073899883143750241709819075183823819363196523792303306847100345366463665527963589421053256597520),
  (1054671014913,15,1154274761699,158051860878196918428139170212377814346430842850285312627426707039531018776323071463448609841383864147507919876228006520168474786098057312793230167060544000635681217926433482133662885526661961823967340844813722714479841309157704048315290861959008033334475020650573554742648229152665363714186208522334527619355979072238619838479289506128010311755933049940251404209240850882115122958301462803525494586640440229682470813104309635600931676768335524641364221417770163167282102206193694356192719360567588176926087107294407308656916553285343285993701371351994171275982735977336219135610759904243732401121616802016639204025602466603918627264015015285576536544482399765143833783869917615345535129240627073784255430204461090327526244656296062997738185495269486929195206748336097684133805818766874730784135180304073624204034707636840252168900358687016681005263666833029664374558522143617503633087632795390547489617905143738153819646269684919720548239230295328594187763789799016566483234106694095928288456161335452298800480582612160736828667284708809183428532454482232144407207048675094929609000500750071936476260179749765074170431174729475199265081998410838419334813106932983036710790063258400584986805331671227490119972599910888044224589037914272499682615449488190999166931904757425555114006311075709880660841793333807182274389815064334640534005991151641376110761870545986579511262065775652247561795380256789216649500988327166149949969388403263929416695618844917107984388915864251889678551191050712313292766857815865755699098591815080575696241260738444757351005135074854423997821295713012883871685410831),
  (1061488759638,153,1157884155965,5543142218984494824014696854054411039475251431922428792858736717773373351048994091042768304637809681520434459187194238840544414599629103726323359622821262006006628805288398201355081148995849850656801640995047173913509177198194352268873889716283630970017440978407053114870425827582776728242701102741487306714192087905446742268727613193782995255492921815542241498681822341015091079120381017709341183757386331807175279270407217682644675329717823351851296933569629462975885372569928867884027640790223010270147048563655361249035076942736006960030578324520616330903171970927323635891972827135121851161085816435143411288299379930600009582684688768958051254676801599025040107395210587878351323726520669039976914635338427987050095923365567964663414612747033626082657672771668526404661735119581585642232237087021788273761732611332382591834899534993102963235505354289046671603974125128502256609658566139324136717372864031848248533290932162286695798013372035385002961845222643577459516488748056149427195072741152161132023621543145788511149555568143575333311402823470203857052591906488289720844940259061433057091611937957326611653424240117784498644053446335839800374671476494329067410976428285709659751420443913232350764341627993485474472715354919504324141311739119377533949607996144520324592991344377688378021430308088292340832272291473093481541946863261836659552629215393553963165587168480468477638076779496082388170462463698103574672303520780863584932020795927175723579153385680933105085679334751442957325106802014015649704037432005799337566405946445687827036883479274369512016334361197425520085220955365054798635342470073187705815137),
  (1070952385641,26,1162894310908,6863678049181920899669514913328790323093206835469404404329311356883339362711663168686040197287446642772325148398934136588752193437679425802338216810832153832666588603816373991551379318195753825722537427859099939242508489674602557552980065657892115896743582060552331814957172255317777100023003077276314761250832264344069484343820036028614129439857457949819513952358201869857484369017553684121687985417743850512950434356562260514242932032142211003206812640785348763904382300719742110411302258334534616249073178055025707302578521791684269299997480630126691300505784755407725249612331249497030918504454543057479069132559194334857740655267315261422421571677808146017753426712681177914637812519844702460222054194973299334860518368695182966844044263577662502748382134256066107437645995321557401837097003651237460229812793482371494829213212869846183655397899269236185246598394947749938925088684507106891386752300675176569306423311755799711757250367024786527175410287689458558606853867976085960415044848009144249286383232488287796359496094142321084734319251726298019922813638648112877103379688010244861481445909922899059987638098797609659747890499193933345671949540262648181351517953361339151566846431016174520069785184996875905859767207603907559173974623796850048683282677576668313690163559946598131669223665501158475506041527332017138346748934244168003212739743675268579518464053760318411490291402905239076769788914105764403724316861357655983385509256537320558715376638155719797742514437016752114327907402233757080284250873556670598233025731722424168986741321498650),
  (1076379509217,31,1165767493978,111158626394023530374077911467404466994173347178636592528700076152587379304978842492403680903517941499877932286564254898166930002079623664519217977673825081142014829056299142780906560982162931960675684156136110964288321890713209494956526173461548874301504717945192218213424347953596610900794244006828407806773886303626507011848336149602993884076720961709933662724558373700689774136198596692652376997741809107454762498351805497889820579036468684415371458074272012074833142018719091796748713635413905596030435587079413310042172018102129391022094438300726563503601540328317700003828892810031573942820947522502314396946782214799882197736144573391024089909208525863140339512871836063378857735110894915913584408870627703955905806113504778684073949528370863457584280586927431817264230422541791834548256715865110478403594932187325768177680271619641576315077559671592884778641595970775197882079844290430832151414599257897856567113446836822099703663428163457888837340072750723026532927492976625938559040610476740403338278272139137183394263285793666437101613590056956381483589590070327315103808402862479281108139547362549288773647530096655765360197492157084216313246248578921307483163567213091384851907884388502947790970103401290077913163653283861040990941764124291592087298187229041246468741490466763276703826300888904065761882779478152031999470305474102624710508058994456913808282824136993886821373195909462033354883396138338303626146574545669199128031576060359321928290457564429743056183661439597439907871411635163196909094291581619766539950440790675963090127770370744220958424104991),
  (1078188550409,209,1166725221667,6818262876519185400713152777821705076654096836837138482316186138959389421623722293175350558509459211867289822372050853054302744037488981224404805792032443289198894313708950753260908817886887087808473728776188710638250855149037277738483813774018322369887839264074329619395083544160698516136759897854455095313054667822006154821304117025128150207461501489326075500266878987246281261014781626181293187441437982936914938944230434589232732448617891578184875924786632576306190174447793252198144540141547828559239999486594878058784595944764770192845066500499406520731097056232859301782954538837464269718369937225342920415326871485749375910982186627808197839927641104953103417416056615438331966006253969819065031585109932344291381217884455434621122060258590247222356828973948532025180320520752474055081451609002724238753639158315827532772284334782081668381846448639736842017294308928981761477539536672569416018643830739217315205310828553490583415248303956254934024547954260355999509361031572570695847730479978375349408356383169918137752502131480341447064820302589332938635549090288568476338289001694015621109736795986272738033465627823159269736468131890660701612856009168753074323490547350475528047006254464267789476663092089232193776343059894472789045611379189601991148537516191779457940238997933557671303885935484961041586534600218450259094594552679022003195339022538308087311119112374466065348964814173637454094133342834753133504390700338075798418325239635736086011506296068510232341400360083842822925735039743173264962347977415240051333418790752485438741420802179),
  (1081806632793,22,1168640677047,223278431254038822090682926456264757388217592100331626843405761807403388229264317971233967432753073291199689070068583361930356210297870554570743489108674826619321634573915818637256486113218401825703180422744720998369601240014835025963856493382619183113997862804435610259052706666775739694839870837186438104195554196470742026131397460044661842792268670354253053203944476577258124115348123879406012558519744298452055625710895633387277829824767609014308899325685569584717786835608876122731088817001043160673086578908099186245897131541669176561278378004415892850182259363916020690077893203034406610329865149198264241768998042144380131039209899154400371109962097206946062565432967820378639632496963875810832290150099809217649134184212019248710087493246623347065023740287660191168128200723891550798580528293792252193043578299899946505367122114308304159719050150933711300486237896363298787932876911614677537336190734042479319981406017132255100753645236537223644389208544552018242357078351959651459918468071142008232690552980050440771319027496779719626056614327753021498454042258870193694181694203797123397467549823113659951912219714000735922456847071312454497256514861915480271833224347418655163834153233773977233021925818801799839778716348738758756055168055088562329391201113998722516049579743832270431240735589392073916757421742096114114272097687125604483640668117060967710634692786497227377881833902477347493665272679699632951725766822853550583573930640799292040911876618283629423454579607848088267549341206247642233841690815982649726862334923081358404626051706486806),
  (1087233756368,23,1171513860116,5907812555939469850868085596966319937566857828574647206158474410564887087061282577518636796387214036889683653866654062062810320109208708078190941973641652557006499490225624692667960557912561619737458901489142704633200474685008619870386486381017017969901871914373060653065151829771359738137179380831165105767880964742103348214094763568652900334800283077819037240622319610419147478955783196059006700350354245670946143905875877926142775021304513871186602049806173232376347547661577577023792628385246927049006002830297652055895061663593627918702403719168610879892572595818821293528232020951122052170595486305896024779818257673030550492952464345982891618301964602180918409457294770761842596058785885426432464803099023708597886174226708990071003534939030739923319539799892449648235718782951892165497379812586801641421859726837750414459234037112504892700023403875203065884205769791595554757429013873803868448171190176740890641428932282044621653419550908026840153372415799994960395562393696795711361087940091541387336803042968153255876047094591545173232563884787404865551473390681982473409010944257869754515938738579297889301223179768376318762383618590746671542052497762344325054571667598894960466150844686728441079107718955018152088488787080727658814954693261891495096199074619998271525068393905420339413177662425005645092099063637674690360918398656056627739301751138158362764820575191351702370274098795894611563281747403564674146440257989875185797812033433762935325815128698210668923587237226941362174975025153406623691231116626351934143069290515),
  (1094469921136,19,1175344770876,2163096316645912751321083890953018924858971550964759000975270635872903190355854666079524215012474293578634241554349573847218478267431272931695882750686579666116354518465748451317788225804627795687088662915933760390065869163497163790516237557477051135811752333618972505614564441083332185779210183579593174571899747182842857748056411349964802866727351844130855954067149910540655257722377777979472624116525454324958585761713496836738068091533066457101071725075984413350310136858647680514530467548237909287660754569719709243838370956424835441385460036996415115308327420334775495605835302293523174679694791770631098210365339359588882478617450045222683242170330653571535392897473658329216950310798249773431779215948157532911598845567075487867398118529800146356374199723384417172491554746830586237554002565318111213287290953242002101331469770522918571994863688926656172001781222909090429490815657813065201790130772343992047589101277916200932471316081088077284553099349260065116864782906379877641898789060373704906627757603203731830747718568009801875639939464520045465640382029104267347785979176824152830304836999243823568571510420765164890901049297756515900760502849597064286666424315636251567212314285418243042746432760593799770617273539165907560489041235650590656715390836656502787928204091789383646973571490092336972266433317167642144916092357389675854923285185158086669763632141923706597576417927586898091004050892112501086928630890232460932166414038970110232677752284438876180386860117138592620564848417047548825315196850245660213331091747524868854952280217421936436903269826359332211461042655642413167247379),
  (1099897044712,14,1178217953945,367061200310120300708526159174587158766398334757791864799250752228316537493791079738682966385776087147633614193840746715942951485505732608133185979714199492564222070887401575079405474933733639866119152191645423127822213372186862745401370191357174547500888218560063257045034476891031883181055547359256055378486834062807561034387192828466828002400247739294834772741150681308044979705179684867075709152981137607236159853751741074550802468313717520018995991511332968938959574096652680721694021623794598700820036265566511816038973345605685981841448015504181474075048581531907693642832574100268178288364477962752066738819083496495868801751844644311252755067087775562700304057104206687836523459300217058651463158139029530247133418734261899848854824934772840734867477371334646853684973987118501670397324730309448736809242493541596404305420669641826534508591145710959565324392279478002266821246133000066765447398628430763665492270957563482311879389996677577826198025694233203798958776185316987079157431657496225435715537433883691983628458354085757373064150872891262126887413828935579457560790051541064097791113841097952453276976973744688334612328060426004821490253970901345204446680719428296126190883816912029222583087044531193094588694356355937758120609418693570544050523409058891640048567617078014619680051946818188204971207588571836439494050270152677673475272849061714751920780864663020192969746594926765173977919451254242916791614806333678560207892518309133805631136075892213946293380228717779425897877546178168814409664238542852141709458150566596544725075102123139062086406884505332466712330495837537984281292393740574494057660430),
  (1105324168288,36,1181091137015,276681648276574658480964696657845170291971120617668276552078813685025066822595639339300032381702593240803701507310553252675525178020216591526531352843192322895042856577629918525578358936942310335347207639394186939527584162032449851589608324425219309808838686758077216939603783091110584481031361978678955092920697192918647378780557868743591958107330228758038218211905818353478868255199521005164283929227645141457530123759949922197638918662678126496053757251404433827528879523122376879704910763450971531045028861627084538425638315311610133957152370935145448087178687095599674577302706585640300554607948357712418796182654371599526202401697673018039284612253218804632707059310363680067739654028720746593782506856692666815548504455797849763733741962538615765072296954467571474263158243952487521153612435674721005313445526880379610968665811616752071490498052633665825863881224795217808585091158234057355647187490955455865760682547172893866179216879919775838365153351324625583403383005176163689501225753457225135043405069800084838905234710990727170428257424915005476585123268501701278331532321154650251343193269335446896173396803747348529224882467504340956061700338234676603775227796163594595985651501740026807129018045669848241975761124254972853522193907338145745967686758675814298391021960233533170571226353204259235900563495814005372351706222504774330660134440004621364138670100844309583959545688997701099209498658170688133765095481043074930363490342807494856685208360077715266853561517675991352025214045570574400172164816052362385890947333424450216763050548016154473936697623159364235150426148),
  (1110751291864,288,1183964320085,12240847254515687740189174805374336954071031478439034256342336755027436834327916168672232982451076047539679001800340967011280687309260470881479380008268345014113863933156848153612445429149705733245912393099039272269115275548151132504585017490355846371585167120508182090546900030312048209339836195204965163388931011691525531191787603149489376519453468034489169438111494979996403198930347130514729240410487868698388119334751851291071044975845938629301564921587789810100316264052902869993575288973167288157986941336518533630325103703926761906761233932902318764290878040571585230848638519640522256344842876122911904753311180917079821419436751622523284995159830276724117728021129772847000705721511973369409074859640009796695322907351891150110650143341058036231140436021538195985640734442533515114707142305063162643613661294460582076011049830875002862748301057588476298155803658743281167068441383368998769903339171680062570228305006569844577398858856913086494996915125243441022535629440612207688176501945004438508289749640311218377213386518892938884324161732233041408855757186726673482762393277112186447124223170281197485730438368327295339888646450753377912245218789953761536568564799125159210329718467003889463601586675907454144824119999772331414157635598609331186444244651537293067115565807985632394552964567690837367165636476841871699065389603898910872176793334721801299021169736929820006198435688154376988599705563174303969647661516281583763987559119771141171856418998473103418992114582207018813253344914864005590473548286179341020457425292183268400670003281223402548586531035281078131189445756711567990208987049150920361328794894495),
  (1116178415440,20,1186837503154,326580608957606933386166685981959949430249322245279543794732353894638518458845770913633687246570023364559123504748397042923724511382568332282038060494843316545990927831296590875953593292951194542681574808009182290032196691120150752348209481805700206904824630982525872993914043841071929742173975569368592088949900555311218659195415373232228062048115809147833714272673312752966931845919182161590444522494414767877926640966951658408915019600075214391142966476187600085626714924442116370908376518501456095162287021466570452896891997990275867493866440457317963510163592166483556719773110403695279348924447076524975516757095314675148716054346970128592560697645670444091698955424138672591758157398535895078011365703775303328824051071898561862336480839330192642556057113412621319642885849964337887351252694361134497954906379319783125200712627257594650585266588792007888161060191723882859355713954076007421465900084121347250989052841109575962756355586247382016158965535491071450248046979459168302022129638094449939980329449151225667284668016736940330046914154459178758849232634722940161219771260484845564706439147193625204643087696637045176973685179241848374774935051367647221500515252904567212691572298564633538458286422150845915735785609983776336774673450129720830004806603088550219628102566840263344523228202506337644571828783064457146395703904883288317306628234676065159586993000591889755961605658561026398014034046519169381175114273329727485646823209152683947486951699652524201746942206031221174315678747699159774951986614281674932448496822656208593121903129933985794039349743343698508783711391606952819894059028),
  (1123414580208,13,1190668413914,19993723505357282687252831488761425738634447588669184011587695832324729061609515895977756620323222724469336498310075891278844344344723128190220773804342182198651604923306766194473733083422373618428169090385655497544699905200181257589835167874533769793409002433065190716083442431821220163525512203959787705069400977424199799398373434858375537843113309588554240350938071363697295558620199503345508091509075966681618363354669512702193720441821243849312936529250325212767284901234649100400520988776505810107392411979438562779905753864225239517711316115183785510816606046268161610557209852046901013417300486171597683850819643305474101952777363777905799180611263442667940020820860328212738409859093293183640192414454001721346327036528799391078924219189801296046371182626431519446082056796116560039097832097185204884266547020826823742106988308266139828363839590443393660757382507976188341796739284695041410074080948995033680939140357390962397039426980778483368802619339629053809320856810361850012708804474870304588383401321855535511163784673330621494786220839346221551504489964848574971779225354104955060557336784360891126442184114808566280870247515370924094029246864681161325853773405803397494172773113123655043212122750355852759779138274308576267091044656945675700472173819471867406269952083762523041112037517006900883134683201965891549043977143430218017562658765084141342483520869665344920994310945648897071099815381291321942599355309460692876673640104940498251188548590710209451861822791007165114626026880245325607830160732499317966082563091231021700938907949849260692916973451592120783293039727169421400425972167000052406566651360148376686825071887122445),
  (1134268827359,14,1196414780053,13473266790755904467382128791856221308585693377224811513991643156209889775682037723760439187016493131765061680004871698930908663738021536293233763470973012621594009263798192405571129832485516477691376828663792880540962519583710088870682862466858351830597621707174128612213367781226723562110586448441689304276260440291128305478467942943850343373895734884339727979397568395110995702867881419108889673410600973932614367090927772869562059558881761153236855889712816142885443463059815414337878432373891330191932258117006168608363747643768208461859395630845868815432350560985706861159540106321612050709423362006841308179960995560647491171546966225118461654617560201964564238853915095379777767945277044557681637190029184641618020146935016781618570044819336270983223860359966069113906332452344491855397743658542147818952097905301393382469352835982573735494593961155073907236297007242082810978440254726230291448830666769401669334016790631995249933003483931643779164328920925845932944201964917506627843490123376594947853257032458334553100523005298555214646402712199823767958861740090683780476536208868580559512136477516326621012904267649484544269277862236093012080812960916452160304008921862023271946869195492452419658937526157866264336578786016289441783571311119229381540118911850793225017227869080313732040182425397378700978960500463839576268579623549455400608708845895942207668959031037890237651334392850047691671317401451525573649555287680411538334280817169592605418465069989609123377963264797240397258647454983688456666882886309504879921287508962876627023633363409070326064298114405351778478916842256054422385241622139388542695752367772507996174),
  (1137886909743,23,1198330235432,15523235788051122481911469198773000591437370515823520367094415442203160656273991253548951717275967722200935477139143222568617830507296557126053944305704588820630405602367174449902725807145875201070954539147714284071211362068097540759108180117478562729572974997907724476798290132965197273855777012429008840349359123839966639054498799029210545494465345967123950249315158529077793900380286138260568562631227771152616351577639833389367778378171492137567431934872199825893860247210608021105465352759694103241301344122599624116713764782588110591176687298639685397171843758269412079801421650716411244837362315278575265368276414986146977172069448153218802814409622828944565850926879363114791564675635338333450850992277492375913707519972369146403439012168438935763202572596818301916263993196027822402017223260665976012256912403677547615510380902733206001168762818801009074815619670668392032381653413087094343352128991343905832121447421134796639727232487057141278860301780911134940740911603757737192097040760527854213729095171677290309779504784587638857862259522257906353050634598180215257520027512129754167671149464492884349501523770662481872705532754780165233574903142751197566382241133376549667563144377075244131876402614304809648588773373049720418881846120887251607554740491832339012324783674324824449518332744145789499745537910264859418969146942025818939432972189074138802204921625165018426268776977029492481848848969825625311313201876754482584936572421207280220085970179611170637470988727260568624890489997520630664310161492452566871915990797707832114332408732579721447367502542862004840316315021327260335976451189144642963557466896205752592094872071352210620439),
  (1146932115703,33,1203118873882,9424671580639155544203467171147702610794980421931075555026824827793249156093598973812691230657246396179908010295837225827360084004175671414424311375948996459490866088697998295660027350219195236741243426931730599279432303600290370945615430059807480436096443430279749302103070469784554412987934881069590014279409353815320503890491046680234187045845620861292235901302740717694872119957654664669220855328371826257459457923304787422624216190712095243529118581763743904703022089078365064275427905330378905189264485450525041179155757577113519063958108345829495552827056839722370664001969619883412979989992215461124816676628853425789012387175536077949645001441306806194277769012010578094796263970417649175394107417739498337107043563384982359858909852775593744212700390805908346990828723226794782798979830495346303526488763896232294294922542545079411852944940190116080320533391489121314864056029124771885593292686697795486890714987167477303811043482164285104586377741672488695220990763677136902097109346742617275612815111905024349831937175596036325506486086334391321584968914621343159861753011122030715759304439467108442335998993098317201510584124211979611117592496617714944114177827210949141910338492306052122186828191641897799846564722632600827118623363898600014598183435988951457768666142594408651147993543017193962208069907298496355475519788811032191483308572297310169610876637257227520640372988945334556132081920390863288439545836463416617598072940454851376271230840410568676984967926687812161306104941220093201502760014991252949233190692800832035012196474344554505462709362800410360843378245730337),
  (1150550198087,9,1205034329262,15504278307530469325165590936902639660095036073115967526457189962572678257588827697828341798688131688054007570289921030812460425059635541771437580633007849228290919269662342331046004530320149028209814515589167123083350024999792234546191115158595696360752952203575810230233556808049428655025043681659450846599309529913685947397383274152928210684006830699994070548159813003102178735228475698770842808266295664478099865783234168650310482181593898336385957288933366524601644205859736746074733175531513093105296009396070624905470416939202106671767986338959208395967757108148502453396978804562168214813166182119836541938770032270584668865435484687434782072116234835924416070377283851498689963945524936642696601865166170693930037199240220873357754780427671194778309188967211304413609798807888618126833404118869934471611580370948305976539755682475870456043556210454193865453311216258099235727007744001674457529543794159498191985556664141803591730241475866735238129895196050672416066775475195324824872156648039690400429557953156905081635633908520592908550911813094274592190896388442174171219099089008214309130993174059776594728970424090238683476979966185558313939687775891472399190903004423165175092533325558555640736642071289647753012795543388182644226252858572787449163135469227676913902494247845150849002511419911512237204739426400937659797363747619328680556980924935940011907649567288527752935465008675318373473698269164930469724366451988603234603928711461455416897355123072855640995148894885099812261499999015876288462200720316945736927604407974445678808557618771192235826612713491672072775943556952994178883599226007978898780396066226036353385097587373902954505),
  (1157786362855,17,1208865240021,382020835008973219298214166657244585774061929734381953359405914794868454259171924860981913952410672171313209604163423873551904082283299875840093103257787375231103913288198774907601419681525796568081106421465389145815639769520968061092092645672231789018870121345988258018184491409531593123257826653727748195733422611942319132851286739574536278743291792222519137302262282807985512233153771842975523364830546479721546031739288012715326521520549943219217608677642563910591024558876791098213274635400227258280797681796960036122770149522809464481845350907740578336881823890557482443424413739635740912322444271902287488816497786758824186416826366169898821902774619323145571415179209448409027991407075156936465904645127144668521617780626415042977827607798571933803097577140153449879856227299492613232465799045730850004118453785239429272793532551960765759966061436816777672246770550322972022297449060225269776948074272117273397181566625952724078852209854474562880092234161467191731618335603287701191372059725154970828297758151062336326221046022336030270605223557905891483089174614312966738520674401718625509232577860457469815902599188265923704860093552425389626816041267800437660276377312339488520179916742333671489304585462655754371933422030849937782878196551001985269989742833619831769248558747371732645755398601645605872414551003854757576040011207390453098735506195471755246624959300739714981952172119544893974106089071970932789393357311471084247144581976478935478720873530413689572210603465112950056978925249972926790022896386250322317363626384036061475500521557192571007896936323815743052896839488382034099547621238598865527275537),
  (1170449651199,31,1215569333850,440042326575450848405742053694997460161517870643168785969300094430905358631482672919466304447694219407048515718916771404621094936050093474617231456757391237376796587160481413480424474337739731008501704230193973579429057332259676089036997606084886575652240411981596032875718147880908333200621918459458962794674782261762775953382549137086199524212491835697997972869382409699884085154081265195047656282019006334305767308518497758451184539032466041970786076415172004084964967267640613582167453368957910207183043158828585040596439614557498083110081005687422849028057443470006518506971523510011726362322818431727831216047762645340282228141167746796841270166882974669411758619815301269817089756776469782731836202086702755167571105451670095639299910881356694033720334845906421466726512603680343692451919133230268843090520053025037007693760147445592724197833706322206710427377095367710953622227670868885922726971551875174204847011443302820393707780046265840006319872194682112283508921960525863444517831036332337850065181102128425463744286554007941280787771970599635445489086754568738261886646511296015295013074423280913342312409140465758193981643348548585532998135119102707370562795594073350272495916608774057428251948724392674553655719541757583526706144875734558750222457782743530032079486371737342423155323155208622204586690229521086186701497959094240721345417756279874413065921325190974289105001271764119327080988639583350134952280113565036373107116722772379069122079939125995236180943918922919930305324318280633741051768674043589275570594880353135179088588637896051818369003569560066518139997845708719768512102264809098705128809248803355257362481183),
  (1174067733583,12,1217484789230,13424330182452476898071522767911030225654200135826876036576298433625149936987968595318861126364410581139570405245921093637478148789554208505548476047817088778760585169896058736114919365255506638133328684512774005157332227111125086628328014472433859562060724033037763649054385131125906516608888676492919329565998403999690281933355974377531708598933658394565817398835794812002189417829809352458928373506788652334835858966166722042910154071116083425968024213095607105882576072406944211555227749332695684417822505799809936021322105931135683531532934291309731600367664315367700606412036156999223416627168272593396506154351885522529053999370633176876772548908115326403985492851272022139650544756695640405718424572311331834420801035634710360957970676176542705367043628601164544152153238765887163667793913126216855197085019263674250115570006360842944656254220820675128399996836512512180020581240664599181713592460725748789726037077565679303055868647952118979376028916870585818202011280112180863018780899641445790701246705222527713889549390027851566070530408081330231397830202462170222464510621451211569784207460053000708860412318351067593880398483095981355045898284898390863747421454688665379730215787168417608521501198820326596306446224308548989299918709675679647009432201789111752963200658862127406595903712196635697298845978280552235053291192956312987997569680856525316445784351949137889119164861916073107979436479590276230059387501893667403483306898178280607487168164136172353537679403547847946073403796371393272748423306159493746338210263511816735650726594944395935122302694894451838770737617457453758014757086107831913513813505310467956899852),
  (1188540063118,13,1225146610749,586690828171237125876479379433239638460705796360102706411157331106797829596194642184442288569397200564616771248075857184507502986179383401627756999395861945508521502671751216276989585767816846496259981471292382257703146373734758619733568807115951842536836389402980750642376218431199187058477716961938193293687239901818825850510870532724906902484692317936176002465393980821351634796378959986232680658703145923757772934136534792650503771996985490364026122171308054061011649345638078871359733714372068141758699407731227311730188040465500212431617437951832293683836669994667904556424157153055697632767704377084728244865149529354307080851216559821235212784140616708544753823858475998394340892007818283913948525203494441552553831012132221607033330882034353977718770249648130512170756461110205325194825797054875139955062129637035438353241664116190862001774725608543161241501665500230046582203550109500247661831635305172864072366838297931526604108906993673862202557012931232040180964682635678978471964669657273591235672916865089440657626083830481081853260960565682941943766987464595202719525098112023432505765753576969089912797472334438395942957911253080180412722603513273787134998444058832253565054858759577113039387728492593892693255584468103316702589708001144782589404213915001561904813920468979810393354969310062168798609648906219038880669324446445712948907292003993623070213363199975266792622184617560993280242260963258607330293095298302533219883061263906389200542899200324354414283622757866053943717102527908133474341669346119458343509664297895762131642206797864101110738188278079901592844172812671760544997036337402187885009582472449884173),
  (1199394310270,6,1230892976888,20559852748199108863677655968346744040708565099575438942585012626391834227056963538340000472640268883735054032587464260611009531866284025216610935690142527769671867215183871258926431538152964779109930023543477527516365536330102625776575969863722497955566672981087399495979497732595630246908930315367939748639276421611223925510009725755515143070322591078451504621133726009230354383885337180953324699816657001064735141198281052148987331951323560618489468007456096796567730863941328997059375297018397056433052594106584847908622287142365023784766886868082848478361892031357115106137319894689713294436936617415783789386327914568772434798934409930312820514077659407478331900020317750188539539291919799619061296062445081884872859642046566285058499924481502680435523024305746200875016146972794980053906569868895104900325714093499313982135770879283967168935936906972992775629303112913337457963397459774566635674106610987908057148727131745216286790815474606031463783843061604763987782874428712302768366237889114094099102591881630206715385122950876099107987698109413953626113180444163348978285959103084121434184790805412331686090549416825395414623892647176626872270776002207087764311135466022842717264232228000692144232164128021307489356028170172754945700682394386803841258560757924554651000170045970485465890231097640874065026688981662942442602355759559616203555761325150132181407077803249313248768400512180708220764222497302488538647590133786689928386247734808396830940111583009507112360364240671219491321484040338356138377583488816159505630653258255912264420459466760386904545745108910519535809376958439994797351402722078352057217207771555454002241598273257478),
  (1215675680998,9,1239512526097,23561205608597511204837425955389592449538453655965327124005177951539472152693472700353418376043068401049412693021259248017455071035884801717320453118978920300632042446307828762379357256273438522021380440595254312491116242319391704756515371556710635755565377161278963155933898403855865440457266519791279819795835788160124244756099586979692357655982204936401192511541218306643231744848466737841346295376937256443712981626125249105091540443081667141135332447118996830677149178280493836172984844459017384133782022890893210882008243792453044109094865812870701135601280342181055823365737835609126130976044252164540515120137778350387711602143770841968971307662822341173407872266789659552477366112183802707656465276665996437015076227636745291182058480781762394283395747510739312430551923150837759691237827853012825558498457545239123528270899482589227207512731583139518974127930530912530137088759269689880384106712716856369293782320444358638335327195225607809115267374373472423199140984148192984327499821411313658270349499557989129284315598690885354388629446866002885259314882118245871212066629862028560113507399561118958607553075428126137148365342464737586100100578182375921040203975249950486221610275499113115233573601811664150908358458401024059287706355851606536988946721091731045018702301531189310707345478148042771935739729669545231688012310048916046555269865101359035810572259428613261140282001561825557935755771974475283794265161798516838445443910155757628313430733775838221865621667345383498841826062300013228002816243298808838106659185343409421009244826717780842238086784003479222622471137501405612703929443357904934027597863598822590473944492896662001989071983450718217),
  (1226529928149,11,1245258892236,20549355557448336526934399431558139169036944645509508230144878170822374336544212289755659628370773438231760212738178947381473449698804139029535168412209949046142817116731712919706608248272917055544485161899201143033586180213664588419505511467987752739870892757270928434089128802200386601004380322441855481825709533779982030489232940194576180837340914297320078879529809314329955128076922509917595164282708476914705728379190044781512133496406164825044324794074169197470042284905611246246421517328241619111060893478043820075931252751447496384633430904050793182041502679385710808119374376628487506399535333114273709260210815382964081900374745179101167819315523191382953916990141128947316436848489468854877965794395638286692259146198767684754531036139842729294526769533738416528830183314039370653004408587813942231185001751032118330240408019688622030341740690399718254454037886050352582534939708707044163076636411022304670860038018245088753791373208465716666049860502049760960602983734207417356302700552242073983388474940171730177796049957732892889154496803949096705900339724501252363545815383763920736457750845284485403610659712258646355151877346183729380904076019411540166054551207761366605232030187680174240482220861391593971436457007470398111395643795094025675778336672449610465740111756931251915365328653102330214301323620938211797461658741439605701483261563468982851397113351700259542744613540065263597161909078559390431239652184761158051725256578419455830339257379053004907395861093296972515877678692448528059900988063217650306307114178028075121392647475326637447087349187563013613293659586096797653561452225082734152347248323563531531779110137774051401280934639621589523326588488656026370059),
  (1239193216493,122,1251962986065,437823122820334422451188441140881878595254386445297034148942401295308605777260515851377691538520787305733190087599114909945684590340238609287474197637166457468122592998727709514120619625840391452810164712184922021134798071786737787220536943563052574092458538573302813243795584490329371034529428822800706211005274358524841934504889172491232430298234605443141599828645640797106036623828890189173826536850614199066458039709721010500309961903066456937762755071022595968325298713543029414115224869898134888516204187481511057614460112890001736193837396216516272775355235756717514939287955852359407024756596590436330118982868572405554367406778752656266546313601246195966469930079560589643022492803860943221413111297539356010205820675670005105342374734866820682981201391549086256833131309893899664553663831888309448502642533995075124011140261675864566138836444122783247095297926690588204533419397506649399617071316255730601464713963836907333669777893564610178281969508022754499337864305557151242832577892239515057605128705529500960421854155114932817031397489265923858174402898699745525176668052180033648003466440184058891794281889986534913372474329593153658907579562523794135586179041787563294550639830861450392118310132016372766113277090150600584661107105514642507905573521824274444607251092937620960582572503885673240005623048198720933984929266320445213969036568396982236742257445127799950918641855397619352451335673160103537746100243773139296813714156061024685091155084685620309621069423410529458508144858524659400219118792310032789036873843352426304701192117307926529763787182705061261784343164033356005892601222146078017569359598158554199335731322),
  (1242811298877,9,1253878441445,13357777840826920984551925681420306488535293363867589082404976521038415656190122789792398244164968017471015641519055727571684587299316809721216646872943443008542120469015730819509689617083882022563699654491293448440449826898710291390756559515232376698246659400092520661371073351208961921737899620008216941429133587496527535299418723235440167735366152105451024252975401843285867136895167183303912078412870657609227584407031599917580929896411580507487190453334247299572118354778385775363244569791772509528346370273976879539756570178368717451404900606130329241503523952045612400052209475816053843929532819653166219779596300709463762272161364214805136819667575157533632068314155311028340318730829524723531337206091951421285174065881925358044316975395818707032949265809565789878624367560832084409338232270703339281336504881200167536443356851752079605573597437547360519454401253218668879733773336949067818436232999879191794622525098230398882484808627863730578873821086679551825630600718861101323611592716428839978041008846741621117082092114647715251486473358138540010895229076330622915338435479120753158766559034519505647964471258165703407912117850731660652105509964105405227320736312592810649086677407244217016430501676438626092662238851009520789137527498032072281213165640377833011876989588343325443014912031922613760052403626470943918978430548978978899284026573575769579461513838522203852424909710095541222320564649898424962821416925696564830072153658448497475801974835924512265502734733790046433306248885379766627274182031869287179240898695016039306321256146761382908412747307409799975367565139772465980811436179596965224640573420253505978377),
  (1250047463645,17,1257709352204,26040801371923247779988311728590223351057753825175890493841217602023658369358733032574717314784985906200568777789073653713575628218896269809973730304874130680592496256127910480418982435550440130045972117253896998504878782280367335156906866448485695620657683467963631133319038289426686132249785549102465665817132045836664786208513671125801196444038548198842080063977446980921074196202928671726313669896459360756428635793987533491785711579419084752509170422386602992547424970823037134362464522253714175994641496416512987354168079707732531233956163237575121440471176957320604490347321815764989346412030187339595893002596051482660535692670201872532592372535926927828033780437386612478451160892249287895152471545767827783849916996499621748150941192798135997983125017646272358550151781371239431207700388318015104550651795222764204245772832107552397397137775008685968805523234400195442897658437031676854200882544229748939931920212605421786480127621493305826548616729993132243069905175553178258345110193532149458692345449397218590054608382612381202660414664514477640096140284709443468753635428067739172011572912062105418026055989981037766771970684385994313110961646979623580116049465059530366143984158940925201682375632893977472153803453140638120152463093659444329595611464479324747121347338008456194306948922621237592527571258462118952659176086396666738743693804115455642762592229826335858601079834658757894762614609940099010296819438765893700282383131148688502744173756100343132954483337009114996148789913801724100698930052339578789116831126581698141139876875756365252010677648013672196606107695024206122791070218714375912022915598747077141219739239346465552848629483197206268710767555969440510090969105),
  (1257283628413,16,1261540262964,15385574457469817845465136695622545593388632182470070735148925295069977982983928406252901410193985210438464706431653501607599540546813333505833823892755884536586536775014287614491899931927398604699604607213022821744221119863283644628465793516737578813616802317968757750224648384013804300951881406988666423461540347262085458902625372213955227841162636277476326248009952949031859930540614957289798666224511628464334938215818850555522192529551168826577118453331883281529953630937325617618689331215928763387207077306394546795203975296754890116437778714525216394519806165959413194478832588377503865660354497885235616876523564895185721548771477710101462721856909507491418659630454813322257140042469566102664691766902568122239045050719788120921852528127385209139232662241815208226217308057452217722515726097366231398952336454900391272502854840279991139013042136909173418987818992058822725940533126200547137879774928277078704594933445492811226274500307904573744605550847509443831625190303874382030447471049803356601531270244171967040528901457590611810934547872163079604684573357338039299233071897473973637992787957299533093563336680389067027960763499893354576294844869563566100582666052120683775474573149279413883208862734207493025054608238216462764018048934957566248042849225180510474974264644922371602384189205491842031852242197576417677045665312665579970284273709283255291393495500535557375176988156963080366544883575241567296543489834290974376336203661822157239882414606798970762281672629542685457870098435533533337384873636631051782973299043627543739780727467940939352889931007397394799001095144078574056768810189493749126233407897338932263756867473337441878032),
  (1262710751989,9,1264413446033,25549345190820991322086961477687359761779145855036242956884015935652651602340717079313729339024984247074477530457854128360108432653664998929436327055938754804829540551664197327376659845030767573776284965465813612222196391500283186475588381334988249400513181698440519073615209691462967427046478574399523467925867536161364013089117984887198604208492377625642446431313738113324611327086825082470986116834223382838093233608188097232432272117082294339719780689531053351614367015363359599231090555596023161746091868196832170825230656087406942511163919383764319632120474174785444757801900399784121547197189774764192241484032607581429825517302987028389353848270363901831038204709652960034593524852971449905850671322497966457576452353353857537538307632195777572775178696615587426427967393614583260016187475623950693646273372141799871235432290300845610251468756894238706670779967524807577362396546903799209802833269610940189998131923843598499026436387127798148806050126957790240189715896080871460196370933627397841923887012847899827536468391485261207526825578286610507119537340922711345677424965245567175448706684940704843873240646466424495006330245564122295068071113967297032828479231937678465130307071118496336120144054411365836520603833427905497048558255324303116359164687762267563649655865509918658720262289849285156996118898581743644553232782283173024437948704669484058095103997992031791920329451458249146972931314692565826121179262370078773571231262337534334463418165961491913230581739756789072736960387432980435284260692073449856326712697452717111843247186124723387775508949893702100274891277858706442624461287744923170567364351918747972189994677813900367738789286431126162797210554885160808728756233),
  (1266328834373,1300,1266328901413,14795831761028575112224189281879851331757549063471484047325322622609864588895513298160147805007056916151004018761312510400819498667887076283190619578379998046421738734360995697326785237952294026283890869268169244960381149794875574694794449129990172664238919315414705291783057635523264255876524158811992228462402340461129146888939258743015286469412345494942196466567828068598405840546868558526524146682783491390200197834789148506240938767640783654981012823204753350786128396324245562404001500715075160506766816236239167856518850768942171266749227640510309379758366987728142214617361012530136458033651734497275463124984228438124796471942364856834800309656167831187069292548583536553949338732629136505767281264879707454318829731829701675486692844758300475212650499020763053897254661912538064767289295159521561709703784665672389980506184576059720966482249073871511269189135489395336671689302883258333915377827692878435046890664718295542106287628925376481885706890544651409739134398121728885081755115343750362947583115523590947795048180003364932738683461986058219624639409256192869177955690033343838774288173379971598595355318152845920352346996167127545584325107200503044243569508882118278476114255774513668135343513913861851779391103586529452381388567935723676511706723222240961795757306461276157663278232057743723583174631948108215287626840320670178784468251609904445487529475559484095697458338444546785439703171935968889736787113622029475404173000491510218891790073709592620432169832679616668322286119677032475812141353912259627020205007804289411947372548578216501380228284751953659673721195502455777806798740631434454701436607505824158586984215975173342659860)]
def pre4 := after pre3 fin3
structure Cert : Prop where
  first : verifies front 43511744705 24000 firstQ = true
  mid : verified M front middle = true
  last : verifies finalH 54099980000 22767 lastQ = true
  step0 : verified M hist fin0 = true
  step1 : verified M pre1 fin1 = true
  step2 : verified M pre2 fin2 = true
  step3 : verified M pre3 fin3 = true


theorem after_bag (s : Row) (r : Script) (z b : ℚ) :
    bag (after s r) z b = bag s z b + bag (pattern r) z b := by
  simp [bag,after_jobs]

def belowCut (s : Row) := s.all fun e => e.1 < cut

theorem no_shift {s : Row} (h : belowCut s = true) (z b : ℚ) :
    bag s z b = bag s z 0 := by
  unfold belowCut at h
  induction s with
  | nil => rfl
  | cons e t ih =>
    cases e
    simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bag_cons,bag_cons,ih h.2]
    simp [price,not_le.mpr h.1]

def cmp : Row → Row → Bool
  | [],[] => true
  | (x,n)::s, (y,m)::t => n == m && 100*x ≤ 341*y && cmp s t
  | _,_ => false

theorem cmp_ok {s t : Row} (h : cmp s t = true) {z w : ℚ}
    (hz : 0 ≤ z) (hw : 341*z ≤ 100*w) : Dom (bag s z 0) (bag t w 0) := by
  induction s generalizing t with
  | nil => cases t with
    | nil => exact Dom.refl _
    | cons a t => cases a; simp [cmp] at h
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    cases t with
    | nil => simp [cmp] at h
    | cons a t =>
      rcases a with ⟨y,m⟩
      simp only [cmp,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,le⟩,e⟩ := h
      rw [bag_cons,bag_cons]
      refine Dom.add (Dom.mul (Dom.unit ?_) _) (ih e)
      simp only [price,ite_self,add_zero]
      have l : (100:ℚ)*x ≤ 341*y := by exact_mod_cast le
      linarith [mul_le_mul_of_nonneg_left l hz,
        mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) y)]

theorem oneBound {s : Row} {u : ℕ} (hs : (s.all fun e => e.1 ≤ u) = true)
    (z : ℚ) (hz : 0 ≤ z) : Dom (bag s z 0) (count s • ({z*u} : B)) := by
  induction s with
  | nil => simp [bag,jobs,count,Dom.refl]
  | cons e s ih =>
    rcases e with ⟨x,n⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    have ce : count ((x,n)::s) = n+count s := by simp [count]
    rw [bag_cons,ce,add_smul]
    apply Dom.add _ (ih hs.2)
    apply Dom.mul; apply Dom.unit
    simp only [price,ite_self,add_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs.1) hz

theorem shiftHist {z w : ℚ} (hz : 0 ≤ z) (hw : 341*z ≤ 100*w) :
    Dom (bag hist z 0) (bag old w 0) := by
  let s := top ++ (10000002933,17788)::bulk
  have e : hist = s ++ (bottom ++ tailR) := by simp [hist,s,old,List.append_assoc]
  have f : cmp s (bulk ++ bottom) = true := by decide +kernel
  rw [e,bag_append,show old = (bulk++bottom)++tailR from rfl,bag_append (bulk++bottom)]
  apply Dom.add (cmp_ok f hz hw)
  rw [bag_append]
  have eb := oneBound (s:=bottom) (u:=117334426) (by decide +kernel) z hz
  rw [show count bottom = M by decide +kernel] at eb
  have bt (a : ℚ) : bag tailR a 0 = M • ({a*48686484} : B) := by
    rw [tailR,bag_cons]
    simp [price,bag,jobs,M]
  rw [bt,bt]
  apply (eb.add (Dom.refl _)).trans
  rw [← smul_add]
  exact Dom.mul (Dom.one (by simp; linarith)) _

def upper := (10000002933 : ℚ)

def stock (z d : ℚ) : B :=
  bag smallH z 0 + 2054 • ({10000000000*z - d} : B)

theorem hist_eq (z : ℚ) :
    bag hist z 0 = bag smallH z 0 + 2054 • ({upper*z} : B) := by
  unfold hist smallH
  rw [bag_append,bag_cons,bag_append,bag_cons]
  have h : price z 0 10000002933 = upper*z := by simp [price,upper,mul_comm]
  rw [h,show (17788:ℕ) = 15734+2054 from rfl,add_smul]
  simp only [add_comm,add_left_comm]

theorem stock_le {z d : ℚ} (hz : 0 ≤ z) (hd : 0 ≤ d) :
    Dom (stock z d) (bag hist z 0) := by
  rw [hist_eq]
  exact (Dom.refl _).add ((Dom.unit (by unfold upper; linarith)).mul _)

def largeRow := (54100000000,206)::(pattern middle).reverse

def compareNew : Row → Row → Bool
 | [],[] => true
 | (x,n)::s,(y,m)::t => n == m && 100*x ≤ 341*y && cut ≤ x && D ≤ y && compareNew s t
 | _,_ => false

theorem cmpNew {s t : Row} (h : compareNew s t = true) {z w : ℚ}
    (hz : 0 ≤ z) (hw : 341*z ≤ 100*w) :
    Dom (bag s z (10000000000*w-34100000000*z)) (bag t w 0) := by
  induction s generalizing t with
  | nil => cases t with
    | nil => exact Dom.refl _
    | cons a t => cases a; simp [compareNew] at h
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    cases t with
    | nil => simp [compareNew] at h
    | cons a t =>
      rcases a with ⟨y,m⟩
      simp only [compareNew,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,le⟩,lx⟩,ly⟩,e⟩ := h
      rw [bag_cons,bag_cons]
      refine Dom.add (Dom.mul (Dom.unit ?_) _) (ih e)
      simp only [price,if_pos lx,ite_self,add_zero]
      have l : (100:ℚ)*x ≤ 341*y := by exact_mod_cast le
      have ll : (10000000000:ℚ) ≤ y := by unfold D at ly; exact_mod_cast ly
      linarith [mul_le_mul_of_nonneg_left l hz, mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ll)]



theorem bag_rev (s : Row) (z b : ℚ) : bag s.reverse z b = bag s z b := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a; rw [List.reverse_cons,bag_append,ih,bag_cons,bag_cons]
    simp [bag,jobs,add_comm]

def plate (X z d : ℚ) : B :=
  2054 • ({X-d} : B) + 15734 • ({X+10000*z} : B)

def mid (X z : ℚ) := bag (pattern middle) z (X-34100000000*z)

theorem renew {z X d t a : ℚ} (hz : 0 ≤ z) (hX : 34100000000*z ≤ X)
    (hd : 0 ≤ d) (ha : a ≤ X+20000000000*z) :
    Dom (stock z d + plate X z t + mid X z + 206 • ({a} : B)) (stock (X/10000000000) t) := by
  let w := X/10000000000
  let b := X-34100000000*z
  have hw : 341*z ≤ 100*w := by unfold w; linarith
  have left := (stock_le hz hd).trans (shiftHist hz hw)
  have big : Dom (mid X z + 206 • ({a} : B)) (bag top w 0) := by
    have hc := cmpNew (s:=largeRow) (t:=top) (by decide +kernel) hz hw
    have eb : 10000000000*w-34100000000*z = b := by unfold b w; ring
    rw [eb,largeRow,bag_cons,bag_rev,add_comm] at hc
    refine ((Dom.refl _).add (Dom.mul (Dom.unit ?_) _)).trans hc
    simp [price,cut,b]; linarith
  have eq : bag smallH w 0 = bag top w 0 + (15734 • ({upper*w} : B) + bag old w 0) := by
    rw [smallH,bag_append,bag_cons]
    rw [show price w 0 10000002933 = upper*w by simp [upper,price,mul_comm]]
  have up : X+10000*z ≤ upper*w := by unfold upper w; linarith
  have hh := (big.add (((Dom.unit up).mul 15734).add left)).add
    (Dom.refl (2054 • ({X-t} : B)))
  change Dom _ (bag smallH w 0 + 2054 • ({10000000000*w-t} : B))
  rw [eq,show 10000000000*w = X by unfold w; ring]
  unfold plate
  simpa only [add_assoc,add_left_comm,add_comm] using hh

theorem frontFits (c : Cert) {z X d : ℚ} (hz : 0 ≤ z) (hX : 34100000000*z ≤ X)
    (hd : 0 ≤ d) :
    Fits (stock z d + 17788 • ({X+10000*z} : B)) (X+9411744705*z) := by
  have p := (verifies_ok c.first).dom hz (sub_nonneg.mpr hX) (Or.inr (by decide))
  change Dom (bag front z (X-34100000000*z)) _ at p
  rw [front,bag_cons,no_shift (s:=hist) (by decide +kernel),add_comm,
    show price z (X-34100000000*z) 34100010000 = X+10000*z by simp [price,cut]; ring,
    show z * (43511744705:ℕ) + (X - 34100000000*z) = X+9411744705*z by norm_num; ring] at p
  exact ((stock_le hz hd).add (Dom.refl _)).trans p

theorem plate_le {z X d t : ℚ} (hz : 0 ≤ z) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    Dom (stock z d + plate X z t) (bag front z (X-34100000000*z)) := by
  rw [front,bag_cons,no_shift (s:=hist) (by decide +kernel),
    show price z (X-34100000000*z) 34100010000 = X+10000*z by simp [price,cut]; ring,
    add_comm (17788 • _), show (17788:ℕ) = 2054 + 15734 from rfl, add_smul]
  exact (stock_le hz hd).add (((Dom.unit (by linarith)).mul _).add (Dom.refl _))

theorem endFits (c : Cert) {z X d t e : ℚ} (hz : 0 ≤ z) (hX : 34100000000*z ≤ X)
    (hd : e ≤ 2*d) (ht : 0 ≤ t) (he : e ≤ 20000*z) :
    Fits (stock z d + plate X z t + mid X z + 206 • ({X+20000000000*z-e} : B))
      (X+20000000000*z-e) := by
  let a := X+20000000000*z-e
  have p := (verifies_ok c.last).dom hz (sub_nonneg.mpr hX) (Or.inr (by decide))
  change Dom (bag finalH z (X-34100000000*z)) _ at p
  rw [finalH,after_bag,bag_cons,no_shift (s:=smallH) (by decide +kernel),
    show price z (X-34100000000*z) 34100010000 = X+10000*z by simp [price,cut]; ring] at p
  have le : z * (54099980000:ℕ) + (X-34100000000*z) ≤ a := by unfold a; norm_num; linarith
  have q := p.trans ((Dom.unit le).mul 22767)
  have xx : Dom ({X-t} : B) {X+10000*z} := Dom.unit (by linarith)
  have hh := ((((xx.mul 1027).add (Dom.refl (15734 • ({X+10000*z} : B)))).add
    (Dom.refl (bag smallH z 0))).add (Dom.refl (mid X z)))
  rw [← add_smul] at hh
  have hh' := hh.trans q
  have vv : Dom (({X-t} : B) + 2 • ({10000000000*z-d} : B)) {a} := by
    apply Dom.one
    rw [Multiset.sum_add, Multiset.sum_nsmul,Multiset.sum_singleton,Multiset.sum_singleton,
      nsmul_eq_mul]
    unfold a; norm_num; linarith
  have m := (hh'.add (vv.mul 1027)).add (Dom.refl (206 • ({a} : B)))
  rw [smul_add,smul_smul,← add_smul,← add_smul] at m
  change Dom _ ((24000:ℕ) • ({a} : B))
  unfold stock plate
  rw [show (2054:ℕ) = 1027 + 1027 from rfl,add_smul,add_smul]
  have me : (1027:ℕ)*2 = 1027+1027 := by decide
  rw [me, add_smul (1027:ℕ) 1027] at m
  simpa only [show (22767:ℕ) + 1027 + 206 = 24000 from rfl, a,add_assoc,add_comm,add_left_comm] using m



set_option maxHeartbeats 1200000 in
theorem finish (c : Cert) {z X d t e Y : ℚ} {v : V} (hz : 0 < z)
    (hX : 34100000000*z ≤ X) (hd : e ≤ 2*d) (ht : 0 ≤ t) (he : e ≤ 20000*z)
    (ep : 0 ≤ e) (cond : 160000000000*z < 9*Y + X + 8*e)
    (h : Reach (stock z d + plate X z t) v)
    (l : ∀ i, Y ≤ v i) (f : 17788 ≤ above v (Y+X)) :
    ∃ w, Reach (stock (X/10000000000) t) w ∧ v ≤ w ∧ ∀ i, Y+X ≤ w i := by
  let b := X-34100000000*z
  have hb : 0 ≤ b := sub_nonneg.mpr hX

  have test : (middle.all fun p => 34100000000 ≤ p.1 && p.2.2.1 < 2*cut &&
    17*p.2.2.1 < 432799800000+9*p.1) = true := by decide +kernel
  have H := proceed (T:=Y+X) (u:=X) h (plate_le hz.le (by linarith) ht) hz.le hb c.mid
  have hp : ∀ p ∈ middle, (b = 0 ∨ p.2.2.1 < 2*cut) ∧ 0 ≤ price z b p.1 ∧
      X ≤ price z b p.1 ∧ 17*(z*p.2.2.1+b) < 9*(Y+X+price z b p.1) := by
    intro p hmem
    have q := List.all_eq_true.mp test p hmem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at q
    have qx : (34100000000:ℚ) ≤ p.1 := by exact_mod_cast q.1.1
    have qt : (17:ℚ)*p.2.2.1 < 432799800000+9*p.1 := by exact_mod_cast q.2
    rw [price,if_pos (show cut ≤ p.1 from q.1.1)]
    refine ⟨Or.inr q.1.2, add_nonneg (mul_nonneg hz.le (Nat.cast_nonneg _)) hb, ?_, ?_⟩ <;> unfold b <;>
      linarith [mul_le_mul_of_nonneg_left qx hz.le, mul_lt_mul_of_pos_left qt hz]
  obtain ⟨u,hu,hvu,num⟩ := H hp (by intro i; linarith [l i])
  have len : count (pattern middle) = 6006 := by decide +kernel
  rw [len] at num
  let a := X+20000000000*z-e
  have ha : 0 ≤ a := by unfold a; linarith
  have hh : Reach (stock z d + plate X z t + mid X z) u := hu
  obtain ⟨w,hw,uw,nw⟩ := many (b:=Y+X) 206 hh ha ha (endFits c hz.le hX hd ht he)
    (by unfold a; linarith) (by intro i; unfold a; linarith [l i,hvu i])
  refine ⟨w,hw.mono (renew hz.le hX (by linarith) (by unfold a; linarith)),
    hvu.trans uw,above_all ?_⟩
  unfold M; omega


theorem extra {s : B} {v : V} {b x T C : ℚ} (n : ℕ) (h : Reach s v)
    (hx : 0 ≤ x) (ht : 0 ≤ T) (p : Fits (s+n • ({x} : B)) T)
    (g : 17*T < 9*(b+x)) (bc : b ≤ C) (l : ∀ i, C ≤ v i + x) :
    ∃ w, Reach (s+n • ({x} : B)) w ∧ v ≤ w ∧ above v b + n ≤ above w b ∧ above v C + n ≤ above w C := by
  induction n generalizing s v with
  | zero => exact ⟨v, by simpa, le_rfl, by simp⟩
  | succ n ih =>
    rw [succ_nsmul,← add_assoc] at p ⊢
    have e : Dom (s+n • ({x} : B)) (s+n • ({x} : B)+{x}) := by
      simpa using (Dom.refl (s+n • ({x} : B))).add (Dom.drop hx)
    obtain ⟨w,hw,le,a,ab⟩ := ih h (e.trans p) l
    obtain ⟨i,hi⟩ := hw.step x hx
    have hv := hi.bound p ht i
    have u := put_ge w i hx
    simp only [put,if_true] at hv
    have z := increase u (le_refl b) i (by linarith) (by simp only [put,if_true]; linarith [le i,l i])
    have z' := increase u (le_refl C) i (by linarith) (by simp only [put,if_true]; linarith [le i,l i])
    exact ⟨_,hi, le.trans u, by omega,by omega⟩



theorem minfront {s : B} {X U K : ℚ} (n m : ℕ)
    (p : Fits (s + m • ({U} : B)) K) (le : n ≤ m)
    (hu : 0 ≤ U) (hx : X ≤ U) : Fits (s + n • ({X} : B)) K := by
  have q := (Dom.refl (n • ({U} : B))).add ((Dom.drop hu).mul (m-n))
  rw [smul_zero,add_zero,← add_smul,Nat.add_sub_of_le le] at q
  exact ((Dom.refl s).add (((Dom.unit hx).mul n).trans q)).trans p

def Ready (z Y : ℚ) :=
  ∃ v, Reach (stock z 0) v ∧ (∀ i, Y ≤ v i) ∧ 15734 ≤ above v (Y+1000*z)

set_option maxHeartbeats 900000 in
theorem fixedPhase (c : Cert) {z X d e Y : ℚ} {v : V} (hz : 0 < z)
    (hX : 34100000000*z ≤ X) (uX : X ≤ 80000000000*z)
    (hd : e ≤ 2*d) (he : e ≤ 20000*z)
    (ep : 0 ≤ e) (cond : 160000000000*z < 9*Y + X + 8*e)
    (h : Reach (stock z d) v) (l : ∀ i, Y ≤ v i) :
    Ready (X/10000000000) (Y+X) := by
  have h0 : 0 ≤ X := by linarith
  have p := frontFits c hz.le hX (by linarith : 0 ≤ d)
  have k : 0 ≤ X+9411744705*z := by positivity
  obtain ⟨w,hw,lw,aw⟩ := many (b:=Y+X) 2054 h h0 k
    (minfront _ _ p (by decide) (by positivity) (by linarith)) (by linarith)
    (by intro i; linarith [l i])
  have p' : Fits (stock z d + 2054 • ({X} : B) + 15734 • ({X+10000*z} : B))
      (X+9411744705*z) := by
    have dd := ((Dom.unit (show X ≤ X+10000*z by linarith)).mul 2054).add
      (Dom.refl (15734 • ({X+10000*z} : B)))
    rw [← add_smul] at dd
    rw [add_assoc]
    exact ((Dom.refl _).add dd).trans p
  obtain ⟨u,hu,wu,au,bu⟩ := extra (b:=Y+X) (C:=Y+X+10000*z) 15734 hw
    (show 0 ≤ X+10000*z by positivity) k p' (by linarith) (by linarith)
    (by intro i; linarith [l i,lw i])
  have fm : 17788 ≤ above u (Y+X) := by omega
  have ph : Reach (stock z d + plate X z 0) u := by
    simpa only [plate, sub_zero, add_assoc] using hu
  obtain ⟨r,hr,le,lr⟩ := finish c hz hX hd (le_refl 0) he ep cond ph
    (fun i => ((l i).trans (lw i)).trans (wu i)) fm
  exact ⟨r,hr,lr,(show 15734 ≤ above u (Y+X+10000*z) by omega).trans
    (above_mono le (by linarith))⟩



theorem toPlate {L X z : ℚ} {k : ℕ} (hk : 2054 ≤ k) (kl : k ≤ 12000)
    (lo : L ≤ X) (hz : 0 ≤ z) :
    Dom (k • ({(3*L+X)/4} : B) + (12000-k) • ({L+1000*z} : B) + 5788 • ({X} : B))
      (plate X z (3*(X-L)/4)) := by
  have eq : (3*L+X)/4 = X - 3*(X-L)/4 := by ring
  rw [eq,show k = 2054+(k-2054) by omega]
  rw [add_smul,add_assoc,add_assoc]
  apply Dom.add (Dom.refl _)
  have h := ((Dom.unit (show X-3*(X-L)/4 ≤ X+10000*z by linarith)).mul (k-2054)).add
    (((Dom.unit (show L+1000*z ≤ X+10000*z by linarith)).mul (12000-(2054+(k-2054)))).add
    ((Dom.unit (show X ≤ X+10000*z by linarith)).mul 5788))
  rw [← add_smul,← add_smul,show k-2054+(12000-(2054+(k-2054))+5788)=15734 by omega] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem adaptivePhase (c : Cert) {z Y L F : ℚ} (hz : 0 < z) (hL : 34100000000*z ≤ L)
    (hF : 4 ≤ F) (eF : F = R 12000)
    (cond : 160000000000*z ≤ 9*Y+L) (h : Ready z Y) :
    ∃ X v, L+1000*z/F ≤ X ∧ X ≤ L+1000*z ∧
      Reach (stock (X/10000000000) (3*(X-L)/4)) v ∧ (∀ i, Y+X ≤ v i) := by
  obtain ⟨u,hu,lu,au⟩ := h
  have fl : 0 < F := by linarith
  have zz : 0 < 1000*z/F := by positivity
  have lp : 0 ≤ L := by linarith
  have p := frontFits c hz.le hL (le_refl 0)
  have pk := minfront (X:=L+1000*z) 12000 _ p (by decide) (by positivity) (by linarith)
  have gap : R 12000 * ((L+1000*z/F)-L) ≤ L+1000*z-L := by
    rw [← eF,add_sub_cancel_left,add_sub_cancel_left]; exact le_of_eq (mul_div_cancel₀ _ fl.ne')
  obtain ⟨X,w,k,lx,ux,kn,uw,aw,bw,hw⟩ := separate 12000 hu lu lp (by positivity) pk
    (by linarith) (Y+1000*z) (by linarith) (by linarith)
    _ _ (by linarith) (le_refl _) gap
  have low : L + 1000*z/F ≤ X := by linarith
  have xp : 0 ≤ X := by linarith
  have hk : 2054 ≤ k := by
    have ee : above w (Y+1000*z) ≤ 24000 := above_le _ _
    omega
  have cap := frontFits c hz.le (show 34100000000*z ≤ X by linarith) (le_refl 0)
  have t := toPlate hk kn (show L ≤ X by linarith) hz.le
  have dt := (Dom.refl (stock z 0)).add t
  rw [← add_assoc,← add_assoc] at dt
  have uf : Fits (stock z 0 + k • ({(3*L+X)/4} : B) + (12000-k) • ({L+1000*z} : B)
      + 5788 • ({X} : B)) (X+9411744705*z) := by
    apply dt.trans
    have g := ((Dom.unit (show X-3*(X-L)/4 ≤ X+10000*z by linarith)).mul 2054).add
      (Dom.refl (15734 • ({X+10000*z} : B)))
    rw [← add_smul] at g
    exact ((Dom.refl _).add g).trans cap
  obtain ⟨b,hb,wb,ab⟩ := many (b:=Y+X) 5788 hw xp (by positivity) uf
    (by linarith) (fun i => by linarith [lu i,uw i])
  have hh := hb.mono dt
  obtain ⟨v,hv,_,lv⟩ := finish (e:=0) c hz (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl (by linarith) hh (fun i => (lu i).trans ((uw i).trans (wb i))) (by omega)
  exact ⟨X,v,low,ux,hv,lv⟩



def At (z : ℚ) (s : Row) (x : ℕ) :=
  ∃ v, Reach (bag s z 0) v ∧ ∀ i, z * x ≤ v i

theorem advance {s : Row} {x u : ℕ} {r : Script} {z : ℚ} (hz : 0 < z)
    (h : At z s x) (c : verified M s r = true)
    (t : r.all (qualifies u (x+u) false) = true)
    (l : M ≤ count (pattern r)) :
    At z (after s r) (x+u) ∧ count (pattern r) ≤ M := by
  obtain ⟨v,hv,lo⟩ := h
  let T := z*((x+u:ℕ) : ℚ)
  have hp : ∀ e ∈ r, ( (0:ℚ) = 0 ∨ e.2.2.1 < 2*cut) ∧ 0 ≤ price z 0 e.1 ∧
      z*u ≤ price z 0 e.1 ∧ 17*(z*e.2.2.1+0) < 9*(T+price z 0 e.1) := by
    intro e he
    have g := List.all_eq_true.mp t e he
    simp only [qualifies, Bool.and_eq_true,decide_eq_true_eq] at g
    have q : (17:ℚ)*e.2.2.1 < 9*(↑(x+u:ℕ)+(e.1:ℚ)) := by exact_mod_cast g.1.2
    simp only [price,ite_self,add_zero]
    refine ⟨Or.inl trivial,mul_nonneg hz.le (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.1.1) hz.le,?_⟩
    unfold T
    linarith only [mul_lt_mul_of_pos_left q hz]
  obtain ⟨w,hw,_,f⟩ := proceed hv (Dom.refl _) hz.le le_rfl c hp
    (by intro i; unfold T; rw [Nat.cast_add,mul_add]; exact add_le_add_left (lo i) _)
  rw [← after_bag] at hw
  have hh := above_le w T
  exact ⟨⟨w,hw,above_all (by change M ≤ above w T; omega)⟩,by omega⟩

set_option maxRecDepth 10000 in
theorem terminal (c : Cert) {z Y : ℚ} (hz : 0 < z) (hy : 14130000000*z ≤ Y)
    (h : Ready z Y) : False := by
  obtain ⟨v,hv,l,_⟩ := h
  have g : At z hist 14130000000 :=
    ⟨v,hv.mono (stock_le hz.le le_rfl),fun i => by norm_num; linarith [l i]⟩
  have a := (advance (u:=33100000000) hz g c.step0 (by decide +kernel) (by decide +kernel)).1
  have b := (advance (u:=105258000000) hz a c.step1 (by decide +kernel) (by decide +kernel)).1
  have d := (advance (u:=339983340000) hz b c.step2 (by decide +kernel) (by decide +kernel)).1
  have e := (advance (u:=633164417186) hz d c.step3 (by decide +kernel) (by decide +kernel)).2
  exact (by decide +kernel : ¬ count (pattern fin3) ≤ M) e



theorem blank (s : Row) : Dom 0 (bag s 1 0) := by
  induction s with
  | nil => exact Dom.refl _
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    rw [bag_cons]
    have d := Dom.drop (show 0 ≤ price 1 0 x by simp [price])
    simpa using (d.mul n).add ih

theorem bigTop (s : Row) (h : (s.all fun x => D ≤ x.1) = true) :
    Dom (count s • ({10000000000} : B)) (bag s 1 0) := by
  induction s with
  | nil => simp [count,bag,jobs,Dom.refl]
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [show count ((x,n)::s) = n+count s by simp [count],add_smul,bag_cons]
    apply Dom.add _ (ih h.2)
    apply Dom.mul; apply Dom.unit
    simp only [price,ite_self,add_zero,one_mul]
    exact_mod_cast h.1

theorem firstReady (c : Cert) (h : Reach 0 0) : Ready 8 90000000000 := by
  have p : Fits (0 + M • ({10000000000} : B)) 10000000000 := by
    rw [zero_add]; exact Dom.refl _
  obtain ⟨v,hv,_,n⟩ := many (b:=10000000000) M h (by norm_num) (by norm_num) p
    (by norm_num) (by simp)
  have l := above_all ((Nat.le_add_left M _).trans n)
  have hh : Reach (stock 1 0) v := by
    have z : Dom (21946 • ({10000000000} : B)) (bag smallH 1 0) := by
      rw [smallH,bag_append,bag_cons]
      have a := (Dom.unit (show 10000000000 ≤ price 1 0 10000002933 by norm_num [price])).mul 15734
      have j := (bigTop top (by decide +kernel)).add (a.add (blank old))
      rw [add_zero,← add_smul,show count top = 6212 by decide +kernel] at j
      exact j
    -- 单位阶段只需要为余下的机器补上同样大小的一个作业。
    have m : Dom (0 + M • ({10000000000} : B)) (stock 1 0) := by
      unfold stock
      rw [mul_one,sub_zero,zero_add]
      have j := z.add (Dom.refl (2054 • ({10000000000} : B)))
      rw [← add_smul] at j
      exact j
    exact hv.mono m
  have e := fixedPhase c (X:=80000000000) (e:=0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh l
  norm_num at e
  exact e



-- 两个阶段合起来有严格的正增量，未截断时差额为 8 (3Y-4Z)^2 + δ Z。
set_option maxHeartbeats 1300000 in
theorem growth {Z Y δ : ℚ} (hz : 0 < Z) (_hy : Z ≤ Y) (hut : 1000*Y ≤ 1413*Z)
    (hd : 0 < δ) (hu : 1000000*δ ≤ Z) :
    let L := max (341*Z/100) (16*Z-9*Y)
    let X := L+δ
    let b := max (341*X/100) (7*X-9*Y-7*δ)
    δ*Z ≤ (Y+X+b)*Z - Y*b := by
  have a := mul_le_mul_of_nonneg_right hut hz.le
  have d := mul_le_mul_of_nonneg_right hut hd.le
  have u := mul_le_mul_of_nonneg_right hu hz.le
  have p := sq_nonneg Z
  dsimp only
  rcases le_total (16*Z-9*Y) (341*Z/100) with h|h
  · rw [max_eq_left h]
    rw [max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right h]
    rcases le_total (7*(16*Z-9*Y+δ)-9*Y-7*δ) (341*(16*Z-9*Y+δ)/100) with e|e
    · rw [max_eq_left e]
      linarith [sq_nonneg (1413*Z-1000*Y)]
    · rw [max_eq_right e]
      linarith [sq_nonneg (3*Y-4*Z)]



set_option maxHeartbeats 1500000 in
theorem improve (c : Cert) {z Y F : ℚ}
    (hz : 0 < z) (hy : 10000000000*z ≤ Y) (hut : Y ≤ 14130000000*z)
    (hf : 4 ≤ F) (eq : F = R 12000)
    (h : Ready z Y) :
    ∃ z' Y', 0 < z' ∧ Ready z' Y' ∧
      Y/(10000000000*z) + 1/(10000000000*F) ≤ Y'/(10000000000*z') := by
  let Z := 10000000000*z
  have hZ : 0 < Z := by unfold Z; positivity
  have fp : 0 < F := by linarith
  let L := max (341*Z/100) (16*Z-9*Y)
  have lb : 34100000000*z ≤ L := le_trans (by unfold Z; linarith) (le_max_left _ _)
  have ll : 160000000000*z ≤ 9*Y+L := by
    have hl : 16*Z-9*Y ≤ L := le_max_right _ _
    unfold Z at hl; linarith
  have ul : L ≤ 7*Z := by unfold L Z; apply max_le <;> linarith
  obtain ⟨X,v,lx,ux,hv,lv⟩ := adaptivePhase c hz lb hf eq ll h
  let δ := X-L
  have dp : 0 < δ := by unfold δ; linarith [show 0 < 1000*z/F by positivity]
  have up : δ ≤ 1000*z := by unfold δ; linarith
  have xp : 0 < X := by unfold δ at dp; linarith
  let A := max (341*X/100) (7*X-9*Y-7*δ)
  have al : 341*X/100 ≤ A := le_max_left _ _
  have ar : 7*X-9*Y-7*δ ≤ A := le_max_right _ _
  have au : A ≤ 8*X := by unfold A; apply max_le <;> linarith
  have ap : 0 < A := by linarith
  have nx : Ready (A/10000000000) (Y+X+A) :=
    fixedPhase (X:=A) (e:=δ) c (by positivity) (by linarith) (by linarith)
      (by unfold δ; linarith) (by unfold δ at *; linarith) dp.le (by linarith) hv lv
  refine ⟨A/10000000000,Y+X+A,by positivity,nx,?_⟩
  rw [show 10000000000*(A/10000000000) = A by ring]
  have gg : δ*Z ≤ (Y+X+A)*Z - Y*A := by
    have gg' := growth hZ hy (by unfold Z; linarith) dp (by unfold Z; linarith)
    change δ*Z ≤ (Y+(L+δ)+max (341*(L+δ)/100) (7*(L+δ)-9*Y-7*δ))*Z -
      Y * max (341*(L+δ)/100) (7*(L+δ)-9*Y-7*δ) at gg'
    rw [show L+δ = X by unfold δ; ring] at gg'
    exact gg'
  have lδ : 1000*z ≤ δ*F := (div_le_iff₀ fp).mp (by unfold δ; linarith)
  have bd : 1/(10000000000*F) ≤ δ/A := by
    rw [div_le_div_iff₀ (by positivity) ap]
    unfold Z at ul
    linarith
  apply le_trans (add_le_add_right bd (Y/Z))
  change Y/Z + δ/A ≤ (Y+X+A)/A
  rw [div_add_div _ _ hZ.ne' ap.ne', div_le_div_iff₀ (by positivity) ap]
  nlinarith only [mul_le_mul_of_nonneg_right gg ap.le]



-- 只使用 R 的存在性和下界，避免展开巨大的有理数分母。
theorem impossible (c : Cert) (F : ℚ) (hf : 4 ≤ F) (eq : F = R 12000)
    (h : Reach 0 0) : False := by
  let ε := 1/(10000000000*F)
  have fp : 0 < F := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have go (n : ℕ) : ∃ z Y, 0 < z ∧ Ready z Y ∧ 1 + n*ε ≤ Y/(10000000000*z) := by
    induction n with
    | zero => exact ⟨8,90000000000, by norm_num,firstReady c h,by norm_num⟩
    | succ n ih =>
      obtain ⟨z,Y,hz,hr,lo⟩ := ih
      have low : 10000000000*z ≤ Y := by
        have h1 : 1 ≤ Y/(10000000000*z) := le_trans
          (le_add_of_nonneg_right (by positivity)) lo
        simpa using (le_div_iff₀ (by positivity : 0 < 10000000000*z)).mp h1
      have up : Y ≤ 14130000000*z := le_of_not_gt (fun hy => terminal c hz hy.le hr)
      obtain ⟨u,V,hu,hv,hb⟩ := improve c hz low up hf eq hr
      refine ⟨u,V,hu,hv,?_⟩
      rw [Nat.cast_succ]
      exact le_trans (by linarith only [lo] :
        1+((n:ℚ)+1)*ε ≤ Y/(10000000000*z)+ε) hb
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨z,Y,hz,hr,lo⟩ := go n
  have h2 : 2 ≤ Y/(10000000000*z) := by
    linarith [(div_lt_iff₀ he).mp hn]
  have m := (le_div_iff₀ (by positivity : 0 < 10000000000*z)).mp h2
  exact terminal c hz (by linarith) hr

theorem answer (c : Cert) : type_of% @OMA.S_online_makespan_many_machines.main := by
  by_contra h
  exact impossible c _ (R_ge 12000) rfl (start h)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem certStart : verifies front 43511744705 24000 firstQ = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem certEnd : verifies finalH 54099980000 22767 lastQ = true := by decide +kernel
def aproofM := List.take 8 middle
def bproofM := List.drop 8 middle
def hproofM := after front aproofM
def aproofMa := List.take 4 aproofM
def bproofMa := List.drop 4 aproofM
def hproofMa := after front aproofMa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem proofMaa : verified M front aproofMa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem proofMab : verified M hproofMa bproofMa = true := by decide +kernel
theorem proofMa : verified M front aproofM = true := by
  have eq : aproofMa ++ bproofMa = aproofM := List.take_append_drop ..
  rw [← eq]; exact glue proofMaa proofMab
def aproofMb := List.take 4 bproofM
def bproofMb := List.drop 4 bproofM
def hproofMb := after hproofM aproofMb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem proofMba : verified M hproofM aproofMb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem proofMbb : verified M hproofMb bproofMb = true := by decide +kernel
theorem proofMb : verified M hproofM bproofM = true := by
  have eq : aproofMb ++ bproofMb = bproofM := List.take_append_drop ..
  rw [← eq]; exact glue proofMba proofMbb
theorem proofM : verified M front middle = true := by
  have eq : aproofM ++ bproofM = middle := List.take_append_drop ..
  rw [← eq]; exact glue proofMa proofMb
def acheck0 := List.take 13 fin0
def bcheck0 := List.drop 13 fin0
def hcheck0 := after hist acheck0
def acheck0a := List.take 6 acheck0
def bcheck0a := List.drop 6 acheck0
def hcheck0a := after hist acheck0a
def acheck0aa := List.take 3 acheck0a
def bcheck0aa := List.drop 3 acheck0a
def hcheck0aa := after hist acheck0aa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0aaa : verified M hist acheck0aa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0aab : verified M hcheck0aa bcheck0aa = true := by decide +kernel
theorem check0aa : verified M hist acheck0a = true := by
  have eq : acheck0aa ++ bcheck0aa = acheck0a := List.take_append_drop ..
  rw [← eq]; exact glue check0aaa check0aab
def acheck0ab := List.take 3 bcheck0a
def bcheck0ab := List.drop 3 bcheck0a
def hcheck0ab := after hcheck0a acheck0ab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0aba : verified M hcheck0a acheck0ab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0abb : verified M hcheck0ab bcheck0ab = true := by decide +kernel
theorem check0ab : verified M hcheck0a bcheck0a = true := by
  have eq : acheck0ab ++ bcheck0ab = bcheck0a := List.take_append_drop ..
  rw [← eq]; exact glue check0aba check0abb
theorem check0a : verified M hist acheck0 = true := by
  have eq : acheck0a ++ bcheck0a = acheck0 := List.take_append_drop ..
  rw [← eq]; exact glue check0aa check0ab
def acheck0b := List.take 6 bcheck0
def bcheck0b := List.drop 6 bcheck0
def hcheck0b := after hcheck0 acheck0b
def acheck0ba := List.take 3 acheck0b
def bcheck0ba := List.drop 3 acheck0b
def hcheck0ba := after hcheck0 acheck0ba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0baa : verified M hcheck0 acheck0ba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0bab : verified M hcheck0ba bcheck0ba = true := by decide +kernel
theorem check0ba : verified M hcheck0 acheck0b = true := by
  have eq : acheck0ba ++ bcheck0ba = acheck0b := List.take_append_drop ..
  rw [← eq]; exact glue check0baa check0bab
def acheck0bb := List.take 3 bcheck0b
def bcheck0bb := List.drop 3 bcheck0b
def hcheck0bb := after hcheck0b acheck0bb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0bba : verified M hcheck0b acheck0bb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check0bbb : verified M hcheck0bb bcheck0bb = true := by decide +kernel
theorem check0bb : verified M hcheck0b bcheck0b = true := by
  have eq : acheck0bb ++ bcheck0bb = bcheck0b := List.take_append_drop ..
  rw [← eq]; exact glue check0bba check0bbb
theorem check0b : verified M hcheck0 bcheck0 = true := by
  have eq : acheck0b ++ bcheck0b = bcheck0 := List.take_append_drop ..
  rw [← eq]; exact glue check0ba check0bb
theorem check0 : verified M hist fin0 = true := by
  have eq : acheck0 ++ bcheck0 = fin0 := List.take_append_drop ..
  rw [← eq]; exact glue check0a check0b
def acheck1 := List.take 23 fin1
def bcheck1 := List.drop 23 fin1
def hcheck1 := after pre1 acheck1
def acheck1a := List.take 11 acheck1
def bcheck1a := List.drop 11 acheck1
def hcheck1a := after pre1 acheck1a
def acheck1aa := List.take 5 acheck1a
def bcheck1aa := List.drop 5 acheck1a
def hcheck1aa := after pre1 acheck1aa
def acheck1aaa := List.take 2 acheck1aa
def bcheck1aaa := List.drop 2 acheck1aa
def hcheck1aaa := after pre1 acheck1aaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1aaaa : verified M pre1 acheck1aaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1aaab : verified M hcheck1aaa bcheck1aaa = true := by decide +kernel
theorem check1aaa : verified M pre1 acheck1aa = true := by
  have eq : acheck1aaa ++ bcheck1aaa = acheck1aa := List.take_append_drop ..
  rw [← eq]; exact glue check1aaaa check1aaab
def acheck1aab := List.take 3 bcheck1aa
def bcheck1aab := List.drop 3 bcheck1aa
def hcheck1aab := after hcheck1aa acheck1aab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1aaba : verified M hcheck1aa acheck1aab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1aabb : verified M hcheck1aab bcheck1aab = true := by decide +kernel
theorem check1aab : verified M hcheck1aa bcheck1aa = true := by
  have eq : acheck1aab ++ bcheck1aab = bcheck1aa := List.take_append_drop ..
  rw [← eq]; exact glue check1aaba check1aabb
theorem check1aa : verified M pre1 acheck1a = true := by
  have eq : acheck1aa ++ bcheck1aa = acheck1a := List.take_append_drop ..
  rw [← eq]; exact glue check1aaa check1aab
def acheck1ab := List.take 6 bcheck1a
def bcheck1ab := List.drop 6 bcheck1a
def hcheck1ab := after hcheck1a acheck1ab
def acheck1aba := List.take 3 acheck1ab
def bcheck1aba := List.drop 3 acheck1ab
def hcheck1aba := after hcheck1a acheck1aba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1abaa : verified M hcheck1a acheck1aba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1abab : verified M hcheck1aba bcheck1aba = true := by decide +kernel
theorem check1aba : verified M hcheck1a acheck1ab = true := by
  have eq : acheck1aba ++ bcheck1aba = acheck1ab := List.take_append_drop ..
  rw [← eq]; exact glue check1abaa check1abab
def acheck1abb := List.take 3 bcheck1ab
def bcheck1abb := List.drop 3 bcheck1ab
def hcheck1abb := after hcheck1ab acheck1abb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1abba : verified M hcheck1ab acheck1abb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1abbb : verified M hcheck1abb bcheck1abb = true := by decide +kernel
theorem check1abb : verified M hcheck1ab bcheck1ab = true := by
  have eq : acheck1abb ++ bcheck1abb = bcheck1ab := List.take_append_drop ..
  rw [← eq]; exact glue check1abba check1abbb
theorem check1ab : verified M hcheck1a bcheck1a = true := by
  have eq : acheck1ab ++ bcheck1ab = bcheck1a := List.take_append_drop ..
  rw [← eq]; exact glue check1aba check1abb
theorem check1a : verified M pre1 acheck1 = true := by
  have eq : acheck1a ++ bcheck1a = acheck1 := List.take_append_drop ..
  rw [← eq]; exact glue check1aa check1ab
def acheck1b := List.take 11 bcheck1
def bcheck1b := List.drop 11 bcheck1
def hcheck1b := after hcheck1 acheck1b
def acheck1ba := List.take 5 acheck1b
def bcheck1ba := List.drop 5 acheck1b
def hcheck1ba := after hcheck1 acheck1ba
def acheck1baa := List.take 2 acheck1ba
def bcheck1baa := List.drop 2 acheck1ba
def hcheck1baa := after hcheck1 acheck1baa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1baaa : verified M hcheck1 acheck1baa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1baab : verified M hcheck1baa bcheck1baa = true := by decide +kernel
theorem check1baa : verified M hcheck1 acheck1ba = true := by
  have eq : acheck1baa ++ bcheck1baa = acheck1ba := List.take_append_drop ..
  rw [← eq]; exact glue check1baaa check1baab
def acheck1bab := List.take 3 bcheck1ba
def bcheck1bab := List.drop 3 bcheck1ba
def hcheck1bab := after hcheck1ba acheck1bab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1baba : verified M hcheck1ba acheck1bab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1babb : verified M hcheck1bab bcheck1bab = true := by decide +kernel
theorem check1bab : verified M hcheck1ba bcheck1ba = true := by
  have eq : acheck1bab ++ bcheck1bab = bcheck1ba := List.take_append_drop ..
  rw [← eq]; exact glue check1baba check1babb
theorem check1ba : verified M hcheck1 acheck1b = true := by
  have eq : acheck1ba ++ bcheck1ba = acheck1b := List.take_append_drop ..
  rw [← eq]; exact glue check1baa check1bab
def acheck1bb := List.take 6 bcheck1b
def bcheck1bb := List.drop 6 bcheck1b
def hcheck1bb := after hcheck1b acheck1bb
def acheck1bba := List.take 3 acheck1bb
def bcheck1bba := List.drop 3 acheck1bb
def hcheck1bba := after hcheck1b acheck1bba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1bbaa : verified M hcheck1b acheck1bba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1bbab : verified M hcheck1bba bcheck1bba = true := by decide +kernel
theorem check1bba : verified M hcheck1b acheck1bb = true := by
  have eq : acheck1bba ++ bcheck1bba = acheck1bb := List.take_append_drop ..
  rw [← eq]; exact glue check1bbaa check1bbab
def acheck1bbb := List.take 3 bcheck1bb
def bcheck1bbb := List.drop 3 bcheck1bb
def hcheck1bbb := after hcheck1bb acheck1bbb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1bbba : verified M hcheck1bb acheck1bbb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check1bbbb : verified M hcheck1bbb bcheck1bbb = true := by decide +kernel
theorem check1bbb : verified M hcheck1bb bcheck1bb = true := by
  have eq : acheck1bbb ++ bcheck1bbb = bcheck1bb := List.take_append_drop ..
  rw [← eq]; exact glue check1bbba check1bbbb
theorem check1bb : verified M hcheck1b bcheck1b = true := by
  have eq : acheck1bb ++ bcheck1bb = bcheck1b := List.take_append_drop ..
  rw [← eq]; exact glue check1bba check1bbb
theorem check1b : verified M hcheck1 bcheck1 = true := by
  have eq : acheck1b ++ bcheck1b = bcheck1 := List.take_append_drop ..
  rw [← eq]; exact glue check1ba check1bb
theorem check1 : verified M pre1 fin1 = true := by
  have eq : acheck1 ++ bcheck1 = fin1 := List.take_append_drop ..
  rw [← eq]; exact glue check1a check1b
def acheck2 := List.take 30 fin2
def bcheck2 := List.drop 30 fin2
def hcheck2 := after pre2 acheck2
def acheck2a := List.take 15 acheck2
def bcheck2a := List.drop 15 acheck2
def hcheck2a := after pre2 acheck2a
def acheck2aa := List.take 7 acheck2a
def bcheck2aa := List.drop 7 acheck2a
def hcheck2aa := after pre2 acheck2aa
def acheck2aaa := List.take 3 acheck2aa
def bcheck2aaa := List.drop 3 acheck2aa
def hcheck2aaa := after pre2 acheck2aaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2aaaa : verified M pre2 acheck2aaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2aaab : verified M hcheck2aaa bcheck2aaa = true := by decide +kernel
theorem check2aaa : verified M pre2 acheck2aa = true := by
  have eq : acheck2aaa ++ bcheck2aaa = acheck2aa := List.take_append_drop ..
  rw [← eq]; exact glue check2aaaa check2aaab
def acheck2aab := List.take 4 bcheck2aa
def bcheck2aab := List.drop 4 bcheck2aa
def hcheck2aab := after hcheck2aa acheck2aab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2aaba : verified M hcheck2aa acheck2aab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2aabb : verified M hcheck2aab bcheck2aab = true := by decide +kernel
theorem check2aab : verified M hcheck2aa bcheck2aa = true := by
  have eq : acheck2aab ++ bcheck2aab = bcheck2aa := List.take_append_drop ..
  rw [← eq]; exact glue check2aaba check2aabb
theorem check2aa : verified M pre2 acheck2a = true := by
  have eq : acheck2aa ++ bcheck2aa = acheck2a := List.take_append_drop ..
  rw [← eq]; exact glue check2aaa check2aab
def acheck2ab := List.take 7 bcheck2a
def bcheck2ab := List.drop 7 bcheck2a
def hcheck2ab := after hcheck2a acheck2ab
def acheck2aba := List.take 3 acheck2ab
def bcheck2aba := List.drop 3 acheck2ab
def hcheck2aba := after hcheck2a acheck2aba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2abaa : verified M hcheck2a acheck2aba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2abab : verified M hcheck2aba bcheck2aba = true := by decide +kernel
theorem check2aba : verified M hcheck2a acheck2ab = true := by
  have eq : acheck2aba ++ bcheck2aba = acheck2ab := List.take_append_drop ..
  rw [← eq]; exact glue check2abaa check2abab
def acheck2abb := List.take 4 bcheck2ab
def bcheck2abb := List.drop 4 bcheck2ab
def hcheck2abb := after hcheck2ab acheck2abb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2abba : verified M hcheck2ab acheck2abb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2abbb : verified M hcheck2abb bcheck2abb = true := by decide +kernel
theorem check2abb : verified M hcheck2ab bcheck2ab = true := by
  have eq : acheck2abb ++ bcheck2abb = bcheck2ab := List.take_append_drop ..
  rw [← eq]; exact glue check2abba check2abbb
theorem check2ab : verified M hcheck2a bcheck2a = true := by
  have eq : acheck2ab ++ bcheck2ab = bcheck2a := List.take_append_drop ..
  rw [← eq]; exact glue check2aba check2abb
theorem check2a : verified M pre2 acheck2 = true := by
  have eq : acheck2a ++ bcheck2a = acheck2 := List.take_append_drop ..
  rw [← eq]; exact glue check2aa check2ab
def acheck2b := List.take 15 bcheck2
def bcheck2b := List.drop 15 bcheck2
def hcheck2b := after hcheck2 acheck2b
def acheck2ba := List.take 7 acheck2b
def bcheck2ba := List.drop 7 acheck2b
def hcheck2ba := after hcheck2 acheck2ba
def acheck2baa := List.take 3 acheck2ba
def bcheck2baa := List.drop 3 acheck2ba
def hcheck2baa := after hcheck2 acheck2baa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2baaa : verified M hcheck2 acheck2baa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2baab : verified M hcheck2baa bcheck2baa = true := by decide +kernel
theorem check2baa : verified M hcheck2 acheck2ba = true := by
  have eq : acheck2baa ++ bcheck2baa = acheck2ba := List.take_append_drop ..
  rw [← eq]; exact glue check2baaa check2baab
def acheck2bab := List.take 4 bcheck2ba
def bcheck2bab := List.drop 4 bcheck2ba
def hcheck2bab := after hcheck2ba acheck2bab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2baba : verified M hcheck2ba acheck2bab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2babb : verified M hcheck2bab bcheck2bab = true := by decide +kernel
theorem check2bab : verified M hcheck2ba bcheck2ba = true := by
  have eq : acheck2bab ++ bcheck2bab = bcheck2ba := List.take_append_drop ..
  rw [← eq]; exact glue check2baba check2babb
theorem check2ba : verified M hcheck2 acheck2b = true := by
  have eq : acheck2ba ++ bcheck2ba = acheck2b := List.take_append_drop ..
  rw [← eq]; exact glue check2baa check2bab
def acheck2bb := List.take 7 bcheck2b
def bcheck2bb := List.drop 7 bcheck2b
def hcheck2bb := after hcheck2b acheck2bb
def acheck2bba := List.take 3 acheck2bb
def bcheck2bba := List.drop 3 acheck2bb
def hcheck2bba := after hcheck2b acheck2bba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2bbaa : verified M hcheck2b acheck2bba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2bbab : verified M hcheck2bba bcheck2bba = true := by decide +kernel
theorem check2bba : verified M hcheck2b acheck2bb = true := by
  have eq : acheck2bba ++ bcheck2bba = acheck2bb := List.take_append_drop ..
  rw [← eq]; exact glue check2bbaa check2bbab
def acheck2bbb := List.take 4 bcheck2bb
def bcheck2bbb := List.drop 4 bcheck2bb
def hcheck2bbb := after hcheck2bb acheck2bbb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2bbba : verified M hcheck2bb acheck2bbb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check2bbbb : verified M hcheck2bbb bcheck2bbb = true := by decide +kernel
theorem check2bbb : verified M hcheck2bb bcheck2bb = true := by
  have eq : acheck2bbb ++ bcheck2bbb = bcheck2bb := List.take_append_drop ..
  rw [← eq]; exact glue check2bbba check2bbbb
theorem check2bb : verified M hcheck2b bcheck2b = true := by
  have eq : acheck2bb ++ bcheck2bb = bcheck2b := List.take_append_drop ..
  rw [← eq]; exact glue check2bba check2bbb
theorem check2b : verified M hcheck2 bcheck2 = true := by
  have eq : acheck2b ++ bcheck2b = bcheck2 := List.take_append_drop ..
  rw [← eq]; exact glue check2ba check2bb
theorem check2 : verified M pre2 fin2 = true := by
  have eq : acheck2 ++ bcheck2 = fin2 := List.take_append_drop ..
  rw [← eq]; exact glue check2a check2b
def acheck3 := List.take 60 fin3
def bcheck3 := List.drop 60 fin3
def hcheck3 := after pre3 acheck3
def acheck3a := List.take 30 acheck3
def bcheck3a := List.drop 30 acheck3
def hcheck3a := after pre3 acheck3a
def acheck3aa := List.take 15 acheck3a
def bcheck3aa := List.drop 15 acheck3a
def hcheck3aa := after pre3 acheck3aa
def acheck3aaa := List.take 7 acheck3aa
def bcheck3aaa := List.drop 7 acheck3aa
def hcheck3aaa := after pre3 acheck3aaa
def acheck3aaaa := List.take 3 acheck3aaa
def bcheck3aaaa := List.drop 3 acheck3aaa
def hcheck3aaaa := after pre3 acheck3aaaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aaaaa : verified M pre3 acheck3aaaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aaaab : verified M hcheck3aaaa bcheck3aaaa = true := by decide +kernel
theorem check3aaaa : verified M pre3 acheck3aaa = true := by
  have eq : acheck3aaaa ++ bcheck3aaaa = acheck3aaa := List.take_append_drop ..
  rw [← eq]; exact glue check3aaaaa check3aaaab
def acheck3aaab := List.take 4 bcheck3aaa
def bcheck3aaab := List.drop 4 bcheck3aaa
def hcheck3aaab := after hcheck3aaa acheck3aaab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aaaba : verified M hcheck3aaa acheck3aaab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aaabb : verified M hcheck3aaab bcheck3aaab = true := by decide +kernel
theorem check3aaab : verified M hcheck3aaa bcheck3aaa = true := by
  have eq : acheck3aaab ++ bcheck3aaab = bcheck3aaa := List.take_append_drop ..
  rw [← eq]; exact glue check3aaaba check3aaabb
theorem check3aaa : verified M pre3 acheck3aa = true := by
  have eq : acheck3aaa ++ bcheck3aaa = acheck3aa := List.take_append_drop ..
  rw [← eq]; exact glue check3aaaa check3aaab
def acheck3aab := List.take 7 bcheck3aa
def bcheck3aab := List.drop 7 bcheck3aa
def hcheck3aab := after hcheck3aa acheck3aab
def acheck3aaba := List.take 3 acheck3aab
def bcheck3aaba := List.drop 3 acheck3aab
def hcheck3aaba := after hcheck3aa acheck3aaba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aabaa : verified M hcheck3aa acheck3aaba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aabab : verified M hcheck3aaba bcheck3aaba = true := by decide +kernel
theorem check3aaba : verified M hcheck3aa acheck3aab = true := by
  have eq : acheck3aaba ++ bcheck3aaba = acheck3aab := List.take_append_drop ..
  rw [← eq]; exact glue check3aabaa check3aabab
def acheck3aabb := List.take 4 bcheck3aab
def bcheck3aabb := List.drop 4 bcheck3aab
def hcheck3aabb := after hcheck3aab acheck3aabb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aabba : verified M hcheck3aab acheck3aabb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3aabbb : verified M hcheck3aabb bcheck3aabb = true := by decide +kernel
theorem check3aabb : verified M hcheck3aab bcheck3aab = true := by
  have eq : acheck3aabb ++ bcheck3aabb = bcheck3aab := List.take_append_drop ..
  rw [← eq]; exact glue check3aabba check3aabbb
theorem check3aab : verified M hcheck3aa bcheck3aa = true := by
  have eq : acheck3aab ++ bcheck3aab = bcheck3aa := List.take_append_drop ..
  rw [← eq]; exact glue check3aaba check3aabb
theorem check3aa : verified M pre3 acheck3a = true := by
  have eq : acheck3aa ++ bcheck3aa = acheck3a := List.take_append_drop ..
  rw [← eq]; exact glue check3aaa check3aab
def acheck3ab := List.take 15 bcheck3a
def bcheck3ab := List.drop 15 bcheck3a
def hcheck3ab := after hcheck3a acheck3ab
def acheck3aba := List.take 7 acheck3ab
def bcheck3aba := List.drop 7 acheck3ab
def hcheck3aba := after hcheck3a acheck3aba
def acheck3abaa := List.take 3 acheck3aba
def bcheck3abaa := List.drop 3 acheck3aba
def hcheck3abaa := after hcheck3a acheck3abaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abaaa : verified M hcheck3a acheck3abaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abaab : verified M hcheck3abaa bcheck3abaa = true := by decide +kernel
theorem check3abaa : verified M hcheck3a acheck3aba = true := by
  have eq : acheck3abaa ++ bcheck3abaa = acheck3aba := List.take_append_drop ..
  rw [← eq]; exact glue check3abaaa check3abaab
def acheck3abab := List.take 4 bcheck3aba
def bcheck3abab := List.drop 4 bcheck3aba
def hcheck3abab := after hcheck3aba acheck3abab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3ababa : verified M hcheck3aba acheck3abab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3ababb : verified M hcheck3abab bcheck3abab = true := by decide +kernel
theorem check3abab : verified M hcheck3aba bcheck3aba = true := by
  have eq : acheck3abab ++ bcheck3abab = bcheck3aba := List.take_append_drop ..
  rw [← eq]; exact glue check3ababa check3ababb
theorem check3aba : verified M hcheck3a acheck3ab = true := by
  have eq : acheck3aba ++ bcheck3aba = acheck3ab := List.take_append_drop ..
  rw [← eq]; exact glue check3abaa check3abab
def acheck3abb := List.take 7 bcheck3ab
def bcheck3abb := List.drop 7 bcheck3ab
def hcheck3abb := after hcheck3ab acheck3abb
def acheck3abba := List.take 3 acheck3abb
def bcheck3abba := List.drop 3 acheck3abb
def hcheck3abba := after hcheck3ab acheck3abba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abbaa : verified M hcheck3ab acheck3abba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abbab : verified M hcheck3abba bcheck3abba = true := by decide +kernel
theorem check3abba : verified M hcheck3ab acheck3abb = true := by
  have eq : acheck3abba ++ bcheck3abba = acheck3abb := List.take_append_drop ..
  rw [← eq]; exact glue check3abbaa check3abbab
def acheck3abbb := List.take 4 bcheck3abb
def bcheck3abbb := List.drop 4 bcheck3abb
def hcheck3abbb := after hcheck3abb acheck3abbb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abbba : verified M hcheck3abb acheck3abbb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3abbbb : verified M hcheck3abbb bcheck3abbb = true := by decide +kernel
theorem check3abbb : verified M hcheck3abb bcheck3abb = true := by
  have eq : acheck3abbb ++ bcheck3abbb = bcheck3abb := List.take_append_drop ..
  rw [← eq]; exact glue check3abbba check3abbbb
theorem check3abb : verified M hcheck3ab bcheck3ab = true := by
  have eq : acheck3abb ++ bcheck3abb = bcheck3ab := List.take_append_drop ..
  rw [← eq]; exact glue check3abba check3abbb
theorem check3ab : verified M hcheck3a bcheck3a = true := by
  have eq : acheck3ab ++ bcheck3ab = bcheck3a := List.take_append_drop ..
  rw [← eq]; exact glue check3aba check3abb
theorem check3a : verified M pre3 acheck3 = true := by
  have eq : acheck3a ++ bcheck3a = acheck3 := List.take_append_drop ..
  rw [← eq]; exact glue check3aa check3ab
def acheck3b := List.take 30 bcheck3
def bcheck3b := List.drop 30 bcheck3
def hcheck3b := after hcheck3 acheck3b
def acheck3ba := List.take 15 acheck3b
def bcheck3ba := List.drop 15 acheck3b
def hcheck3ba := after hcheck3 acheck3ba
def acheck3baa := List.take 7 acheck3ba
def bcheck3baa := List.drop 7 acheck3ba
def hcheck3baa := after hcheck3 acheck3baa
def acheck3baaa := List.take 3 acheck3baa
def bcheck3baaa := List.drop 3 acheck3baa
def hcheck3baaa := after hcheck3 acheck3baaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3baaaa : verified M hcheck3 acheck3baaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3baaab : verified M hcheck3baaa bcheck3baaa = true := by decide +kernel
theorem check3baaa : verified M hcheck3 acheck3baa = true := by
  have eq : acheck3baaa ++ bcheck3baaa = acheck3baa := List.take_append_drop ..
  rw [← eq]; exact glue check3baaaa check3baaab
def acheck3baab := List.take 4 bcheck3baa
def bcheck3baab := List.drop 4 bcheck3baa
def hcheck3baab := after hcheck3baa acheck3baab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3baaba : verified M hcheck3baa acheck3baab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3baabb : verified M hcheck3baab bcheck3baab = true := by decide +kernel
theorem check3baab : verified M hcheck3baa bcheck3baa = true := by
  have eq : acheck3baab ++ bcheck3baab = bcheck3baa := List.take_append_drop ..
  rw [← eq]; exact glue check3baaba check3baabb
theorem check3baa : verified M hcheck3 acheck3ba = true := by
  have eq : acheck3baa ++ bcheck3baa = acheck3ba := List.take_append_drop ..
  rw [← eq]; exact glue check3baaa check3baab
def acheck3bab := List.take 7 bcheck3ba
def bcheck3bab := List.drop 7 bcheck3ba
def hcheck3bab := after hcheck3ba acheck3bab
def acheck3baba := List.take 3 acheck3bab
def bcheck3baba := List.drop 3 acheck3bab
def hcheck3baba := after hcheck3ba acheck3baba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3babaa : verified M hcheck3ba acheck3baba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3babab : verified M hcheck3baba bcheck3baba = true := by decide +kernel
theorem check3baba : verified M hcheck3ba acheck3bab = true := by
  have eq : acheck3baba ++ bcheck3baba = acheck3bab := List.take_append_drop ..
  rw [← eq]; exact glue check3babaa check3babab
def acheck3babb := List.take 4 bcheck3bab
def bcheck3babb := List.drop 4 bcheck3bab
def hcheck3babb := after hcheck3bab acheck3babb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3babba : verified M hcheck3bab acheck3babb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3babbb : verified M hcheck3babb bcheck3babb = true := by decide +kernel
theorem check3babb : verified M hcheck3bab bcheck3bab = true := by
  have eq : acheck3babb ++ bcheck3babb = bcheck3bab := List.take_append_drop ..
  rw [← eq]; exact glue check3babba check3babbb
theorem check3bab : verified M hcheck3ba bcheck3ba = true := by
  have eq : acheck3bab ++ bcheck3bab = bcheck3ba := List.take_append_drop ..
  rw [← eq]; exact glue check3baba check3babb
theorem check3ba : verified M hcheck3 acheck3b = true := by
  have eq : acheck3ba ++ bcheck3ba = acheck3b := List.take_append_drop ..
  rw [← eq]; exact glue check3baa check3bab
def acheck3bb := List.take 15 bcheck3b
def bcheck3bb := List.drop 15 bcheck3b
def hcheck3bb := after hcheck3b acheck3bb
def acheck3bba := List.take 7 acheck3bb
def bcheck3bba := List.drop 7 acheck3bb
def hcheck3bba := after hcheck3b acheck3bba
def acheck3bbaa := List.take 3 acheck3bba
def bcheck3bbaa := List.drop 3 acheck3bba
def hcheck3bbaa := after hcheck3b acheck3bbaa
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbaaa : verified M hcheck3b acheck3bbaa = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbaab : verified M hcheck3bbaa bcheck3bbaa = true := by decide +kernel
theorem check3bbaa : verified M hcheck3b acheck3bba = true := by
  have eq : acheck3bbaa ++ bcheck3bbaa = acheck3bba := List.take_append_drop ..
  rw [← eq]; exact glue check3bbaaa check3bbaab
def acheck3bbab := List.take 4 bcheck3bba
def bcheck3bbab := List.drop 4 bcheck3bba
def hcheck3bbab := after hcheck3bba acheck3bbab
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbaba : verified M hcheck3bba acheck3bbab = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbabb : verified M hcheck3bbab bcheck3bbab = true := by decide +kernel
theorem check3bbab : verified M hcheck3bba bcheck3bba = true := by
  have eq : acheck3bbab ++ bcheck3bbab = bcheck3bba := List.take_append_drop ..
  rw [← eq]; exact glue check3bbaba check3bbabb
theorem check3bba : verified M hcheck3b acheck3bb = true := by
  have eq : acheck3bba ++ bcheck3bba = acheck3bb := List.take_append_drop ..
  rw [← eq]; exact glue check3bbaa check3bbab
def acheck3bbb := List.take 7 bcheck3bb
def bcheck3bbb := List.drop 7 bcheck3bb
def hcheck3bbb := after hcheck3bb acheck3bbb
def acheck3bbba := List.take 3 acheck3bbb
def bcheck3bbba := List.drop 3 acheck3bbb
def hcheck3bbba := after hcheck3bb acheck3bbba
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbbaa : verified M hcheck3bb acheck3bbba = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbbab : verified M hcheck3bbba bcheck3bbba = true := by decide +kernel
theorem check3bbba : verified M hcheck3bb acheck3bbb = true := by
  have eq : acheck3bbba ++ bcheck3bbba = acheck3bbb := List.take_append_drop ..
  rw [← eq]; exact glue check3bbbaa check3bbbab
def acheck3bbbb := List.take 4 bcheck3bbb
def bcheck3bbbb := List.drop 4 bcheck3bbb
def hcheck3bbbb := after hcheck3bbb acheck3bbbb
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbbba : verified M hcheck3bbb acheck3bbbb = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem check3bbbbb : verified M hcheck3bbbb bcheck3bbbb = true := by decide +kernel
theorem check3bbbb : verified M hcheck3bbb bcheck3bbb = true := by
  have eq : acheck3bbbb ++ bcheck3bbbb = bcheck3bbb := List.take_append_drop ..
  rw [← eq]; exact glue check3bbbba check3bbbbb
theorem check3bbb : verified M hcheck3bb bcheck3bb = true := by
  have eq : acheck3bbb ++ bcheck3bbb = bcheck3bb := List.take_append_drop ..
  rw [← eq]; exact glue check3bbba check3bbbb
theorem check3bb : verified M hcheck3b bcheck3b = true := by
  have eq : acheck3bb ++ bcheck3bb = bcheck3b := List.take_append_drop ..
  rw [← eq]; exact glue check3bba check3bbb
theorem check3b : verified M hcheck3 bcheck3 = true := by
  have eq : acheck3b ++ bcheck3b = bcheck3 := List.take_append_drop ..
  rw [← eq]; exact glue check3ba check3bb
theorem check3 : verified M pre3 fin3 = true := by
  have eq : acheck3 ++ bcheck3 = fin3 := List.take_append_drop ..
  rw [← eq]; exact glue check3a check3b
theorem verifiedAll : Cert := ⟨certStart,proofM,certEnd,check0,check1,check2,check3⟩


end Schedule

theorem OMA.solution : type_of% @OMA.S_online_makespan_many_machines.main :=
  Schedule.answer Schedule.verifiedAll
