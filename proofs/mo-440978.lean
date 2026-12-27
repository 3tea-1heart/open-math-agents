import OMAStatements.S_mo_440978
import Mathlib

/-
本证明采用 Xiyu Hu 在 arXiv:2611.25952 第 2 节提出的抛物面接触方法。
下文以有限支撑算子的平方和恒等式、分行估计和高阶差分证明局部符号检测。

令 v = u - 1。若正值点稀疏，菱形边界插值给出 v 的指数增长上界。
若某些大尺度上增长很快，移动抛物面的顶点并在接触点作指数归一化。
局部估计与双重计数给出正值点数的二次下界，矛盾。
若所有充分大尺度上的倍增比都有界，振荡估计和显式比较函数给出同样的矛盾。
-/
open Finset Real OMA.S_mo_440978
noncomputable section
namespace Grid440978

-- 每个符号变化的相邻点对提供一个插值节点。用 Neville 递推估计插值误差。
section Interpolation
open Polynomial Lagrange

set_option maxHeartbeats 800000 in
private lemma neville {s : Finset ℕ} {v r : ℕ → ℝ} {x D E : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hv : Set.InjOn v s)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (j : ℝ) - i ≤ v j - v i)
    (hx : ∀ i ∈ s, |x - v i| ≤ D) (hr : ∀ i ∈ s, |r i| ≤ E)
    (n : ℕ) (hn : s.card = n + 1) :
    |(interpolate s v r).eval x| ≤ (2*D)^n / n.factorial * E := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp hn
    simpa using hr i (by simp)
  | succ n ih =>
    have hs : s.Nonempty := card_pos.mp (by omega)
    let i := s.min' hs
    let j := s.max' hs
    have hi : i ∈ s := min'_mem _ _
    have hj : j ∈ s := max'_mem _ _
    have hw : i + (n+1) ≤ j := by
      have h := card_le_card (show s ⊆ Icc i j from fun k hk =>
        mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩)
      rw [Nat.card_Icc] at h
      omega
    have hdist : (n:ℝ)+1 ≤ v j - v i := by
      refine le_trans ?_ (hsep i hi j hj (by omega))
      rw [le_sub_iff_add_le]
      exact_mod_cast (show n+1+i ≤ j by omega)
    have hsub (k : ℕ) (hk : k ∈ s) :
        |(interpolate (s.erase k) v r).eval x| ≤ (2*D)^n / n.factorial * E :=
      ih (hv.mono (erase_subset _ _))
        (fun a ha b hb => hsep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun a ha => hx a (mem_of_mem_erase ha))
        (fun a ha => hr a (mem_of_mem_erase ha)) (by rw [card_erase_of_mem hk, hn]; omega)
    have hb (a b : ℕ) (hb : b ∈ s) (hd : (n:ℝ)+1 ≤ |v a - v b|) :
        |(basisDivisor (v a) (v b)).eval x| ≤ D / (n+1:ℝ) := by
      rw [basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, abs_mul, abs_inv,
        mul_comm, ← div_eq_mul_inv]
      exact div_le_div₀ hD (hx b hb) (by positivity) hd
    rw [interpolate_eq_add_interpolate_erase r hv hi hj (by omega), eval_add, eval_mul, eval_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hsub j hj) (hb i j hj (by
      rw [abs_sub_comm]; exact hdist.trans (le_abs_self _))) (abs_nonneg _) (by positivity))
      (mul_le_mul (hsub i hi) (hb j i hi (hdist.trans (le_abs_self _))) (abs_nonneg _)
        (by positivity))).trans ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    exact le_of_eq (by field_simp; ring)

def dif (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => f j
  | k+1, j => dif f k (j+1) - dif f k j

set_option maxHeartbeats 800000 in
private lemma approx_seq {f : ℤ → ℝ} {N k : ℕ} {B : ℝ}
    (hk : 0 < k) (hB : 0 ≤ B) (hd : ∀ i : ℕ, i ≤ N → |dif f k i| ≤ B) :
    ∃ p : ℝ[X], p.degree < k ∧ ∀ i : ℕ, i ≤ N → |f i - p.eval (i:ℝ)| ≤ 2^N * B := by
  have hv : Set.InjOn (fun i : ℕ => (i : ℝ)) (range k) := Nat.cast_injective.injOn
  let p := interpolate (range k) (fun i : ℕ => (i : ℝ)) (fun i => f i)
  have hp : p.degree < k := by simpa only [card_range,p] using degree_interpolate_lt (fun i : ℕ => f i) hv
  have hp' : p.natDegree < k := by
    by_cases h : p = 0
    · simpa [h] using hk
    simpa [degree_eq_natDegree h] using hp
  let g : ℤ → ℝ := fun i => f i - p.eval (i:ℝ)
  have hz (m i : ℕ) (h : i+m < k) : dif g m i = 0 := by
    induction m generalizing i with
    | zero =>
      have he : p.eval (i:ℝ) = f i := eval_interpolate_at_node (fun i : ℕ => f i) hv (mem_range.mpr (by omega))
      simp [dif, g, he]
    | succ m ih =>
      rw [dif, ← Nat.cast_succ, ih (i+1) (by omega), ih i (by omega), sub_zero]
  have he (m : ℕ) (i : ℤ) :
      dif g m i = dif f m i - (fwdDiff 1)^[m] p.eval (i : ℝ) := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [dif, dif, ih, ih, Function.iterate_succ_apply']
      simp only [fwdDiff, Int.cast_add, Int.cast_one]
      ring
  have hbound (i : ℕ) (hi : i ≤ N) (m : ℕ) (hm : m ≤ k) :
      |dif g m i| ≤ 2^i * B := by
    induction i generalizing m with
    | zero =>
      rcases hm.eq_or_lt with rfl|hl
      · rw [he, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp', Pi.zero_apply, sub_zero,
          pow_zero, one_mul]
        exact hd 0 hi
      rw [hz _ _ (by omega), abs_zero]
      positivity
    | succ i ih =>
      rcases hm.eq_or_lt with rfl|hl
      · rw [he, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp', Pi.zero_apply, sub_zero]
        exact (hd _ hi).trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
      rw [Nat.cast_succ, show dif g m ((i:ℤ)+1) = dif g (m+1) i + dif g m i by rw [dif, sub_add_cancel]]
      refine (abs_add_le _ _).trans ((add_le_add (ih (by omega) (m+1) hl)
        (ih (by omega) m hm)).trans ?_)
      rw [pow_succ]; exact le_of_eq (by ring)
  refine ⟨p, hp, fun i hi => ?_⟩
  exact (by simpa [dif, g] using hbound i hi 0 (by omega) :
    |f i - p.eval (i:ℝ)| ≤ 2^i * B).trans (by gcongr; norm_num)

set_option maxHeartbeats 800000 in
private lemma small_between (p : ℝ[X]) {a b x y E : ℝ} (hab : a ≤ b) (h : x*y ≤ 0)
    (hx : |x - p.eval a| ≤ E) (hy : |y - p.eval b| ≤ E) :
    ∃ z ∈ Set.Icc a b, |p.eval z| ≤ E := by
  have hE := (abs_nonneg _).trans hx
  by_cases ha : |p.eval a| ≤ E
  · exact ⟨a, Set.left_mem_Icc.mpr hab, ha⟩
  by_cases hb : |p.eval b| ≤ E
  · exact ⟨b, Set.right_mem_Icc.mpr hab, hb⟩
  have hv : (0 : ℝ) ∈ p.eval '' Set.Icc a b := by
    rcases lt_abs.mp (lt_of_not_ge ha) with h1|h1 <;>
      rcases lt_abs.mp (lt_of_not_ge hb) with h2|h2
    · exact False.elim ((not_lt.mpr h) (mul_pos (by linarith [(abs_le.mp hx).1])
        (by linarith [(abs_le.mp hy).1])))
    · exact intermediate_value_Icc' hab p.continuous.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc hab p.continuous.continuousOn ⟨by linarith, by linarith⟩
    · exact False.elim ((not_lt.mpr h) (mul_pos_of_neg_of_neg
        (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hy).2])))
  obtain ⟨z,hz,h0⟩ := hv
  change p.eval z = 0 at h0
  exact ⟨z,hz,by rwa [h0, abs_zero]⟩

set_option maxHeartbeats 800000 in
lemma sign_bound {f : ℤ → ℝ} {k : ℕ} {B : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hd : ∀ i : ℕ, i ≤ 8*k → |dif f k i| ≤ B)
    (hs : k ≤ ((range (2*k)).filter fun i : ℕ => f (2*(i:ℤ))*f (2*i+1) ≤ 0).card)
    (j : ℕ) (hj : j ≤ 8*k) :
    |f j| ≤ exp (30*k) * B := by
  obtain ⟨p,hp,ha⟩ := approx_seq hk hB hd
  obtain ⟨s,hsub,hcard⟩ := exists_subset_card_eq hs
  let E : ℝ := 2^(8*k)*B
  have hE : 0 ≤ E := by unfold E; positivity
  have hz (i : ℕ) (hi : i ∈ s) :
      ∃ z ∈ Set.Icc (2*(i:ℝ)) (2*i+1), |p.eval z| ≤ E := by
    obtain ⟨hi',hi''⟩ := mem_filter.mp (hsub hi)
    have h := mem_range.mp hi'
    apply small_between p (by linarith) hi''
    · simpa [E] using ha (2*i) (by omega)
    · simpa [E] using ha (2*i+1) (by omega)
  choose! v hv hval using hz
  have hsep (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s) (hab : a ≤ b) :
      (b:ℝ) - a ≤ v b - v a := by
    rcases hab.eq_or_lt with rfl|hlt
    · simp
    have h : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
    linarith [(hv a ha).2, (hv b hb).1]
  have hinj : Set.InjOn v s := by
    intro a ha b hb he
    rcases le_total a b with h|h
    · exact le_antisymm h (by exact_mod_cast (show (b:ℝ) ≤ a by linarith [hsep a ha b hb h]))
    · exact le_antisymm (by exact_mod_cast (show (a:ℝ) ≤ b by linarith [hsep b hb a ha h])) h
  have hx (i : ℕ) (hi : i ∈ s) : |(j:ℝ) - v i| ≤ 8*k := by
    have h : 2*(i:ℝ)+1 ≤ 8*k := by
      have := mem_range.mp (mem_filter.mp (hsub hi)).1
      exact_mod_cast (show 2*i+1 ≤ 8*k by omega)
    have h' : (j:ℝ) ≤ 8*k := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith [(hv i hi).2, Nat.cast_nonneg (α := ℝ) j],
      by linarith [(hv i hi).1, Nat.cast_nonneg (α := ℝ) i]⟩
  have hi := neville (by positivity) hE hinj hsep hx hval (k-1) (by omega)
  rw [← eq_interpolate hinj (by rwa [hcard] : p.degree < s.card)] at hi
  have h1 := Real.pow_div_factorial_le_exp _ (show 0 ≤ 2*(8*(k:ℝ)) by positivity) (k-1)
  have h2 : E ≤ exp (8*k) * B := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    unfold E
    apply mul_le_mul_of_nonneg_right _ hB
    convert! pow_le_pow_left₀ (by norm_num) he (8*k) using 1
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : E ≤ exp (2*(8*k)) * E :=
    le_mul_of_one_le_left hE (Real.one_le_exp (by positivity))
  have h4 : 2 * (exp (2*(8*k)) * E) ≤ exp (30*k) * B := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ exp 1 * (exp (2*(8*k)) * (exp (8*k) * B)) := by
        gcongr
        linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hB
  have h5 := hi.trans (mul_le_mul_of_nonneg_right h1 hE)
  have ht := abs_sub_le (f j) (p.eval (j:ℝ)) 0
  rw [sub_zero, sub_zero] at ht
  exact ht.trans ((add_le_add ((ha _ hj).trans h3) h5).trans (by linarith))

end Interpolation

abbrev Pt := ℤ × ℤ
abbrev Fn := Pt → ℝ
def exc (u : Fn) (N : ℕ) := (Q N).filter fun x => 0 < u x

lemma memQ {N : ℕ} {x y : ℤ} :
    (x,y) ∈ Q N ↔ |x| ≤ (N:ℤ) ∧ |y| ≤ (N:ℤ) := by
  simp [Q, abs_le]

lemma memExc {u : Fn} {N : ℕ} {x y : ℤ} :
    (x,y) ∈ exc u N ↔ (|x| ≤ (N:ℤ) ∧ |y| ≤ (N:ℤ)) ∧ 0 < u (x,y) := by
  rw [exc, mem_filter, memQ]

def sparse (u : Fn) (ε : ℝ) :=
  ∃ n : ℕ, ∀ N : ℕ, n ≤ N → ((exc u N).card:ℝ) ≤ ε * N^2

set_option maxHeartbeats 800000 in
lemma make_sparse {ε : ℝ} (he : 0 < ε) {u : Fn} (hu : BoundedAboveOnPortion ε u) :
    sparse (fun x => u x - 1) (9*ε) := by
  obtain ⟨n,h⟩ := hu
  refine ⟨n+1, fun N hN => ?_⟩
  have hc : (Q N).card = (2*N+1)^2 := by
    simp only [Q, card_product, Int.card_Icc, pow_two]
    congr 1 <;> omega
  have hs := h N (by omega)
  rw [show {x | x ∈ Q N ∧ u x ≤ 1} = ↑((Q N).filter fun x => u x ≤ 1) by
    ext; simp, Set.ncard_coe_finset] at hs
  have ha := card_filter_add_card_filter_not (s := Q N) (fun x => u x ≤ 1)
  rw [show ((Q N).filter fun x => ¬u x ≤ 1) = exc (fun x => u x - 1) N by
    ext; simp [exc, sub_pos]] at ha
  have ha' := congrArg Nat.cast (α := ℕ) (β := ℝ) ha
  rw [Nat.cast_add] at ha'
  have hb : ((Q N).card:ℝ) ≤ 9 * N^2 := by
    rw [hc]; push_cast
    have : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hb he.le]

set_option maxHeartbeats 800000 in
lemma row_count {f : ℕ → ℕ → Pt} {s : Finset Pt} {k m : ℕ} (_hk : 0 < k)
    (hc : s.card < k*m)
    (hi : ∀ a b c d, f a b = f c d → a = c ∧ b = d) :
    ∃ a < k, ((range (4*m)).filter fun j => f a j ∈ s).card < m := by
  by_contra! h
  let t := fun a => (range (4*m)).filter fun j => f a j ∈ s
  have hb : k*m ≤ ((range k).sigma t).card := by
    rw [card_sigma]
    simpa using sum_le_sum (s := range k) (f := fun _ => m) (g := fun a => (t a).card)
      (fun i hi => h i (mem_range.mp hi))
  refine (not_le.mpr hc) (hb.trans (card_le_card_of_injOn
    (fun p => f p.1 p.2) ?_ ?_))
  · intro p hp
    exact (mem_filter.mp (mem_sigma.mp hp).2).2
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    obtain ⟨rfl,rfl⟩ := hi a b c d he
    rfl

set_option maxHeartbeats 800000 in
lemma pairs_count {f : ℤ → ℝ} {t : Finset ℕ} {k : ℕ} (ht : t.card < k)
    (ha : ∀ i : ℕ, i < 2*k → 0 < f (2*i) * f (2*i+1) → 2*i ∈ t ∨ 2*i+1 ∈ t) :
    k ≤ ((range (2*k)).filter fun i : ℕ => f (2*(i:ℤ))*f (2*i+1) ≤ 0).card := by
  let p := fun i : ℕ => f (2*(i:ℤ)) * f (2*i+1) ≤ 0
  have hb : ((range (2*k)).filter fun i => ¬p i) ⊆ t.image (· / 2) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rcases ha i (mem_range.mp hi) (lt_of_not_ge h) with h'|h'
    · exact mem_image.mpr ⟨_,h',by omega⟩
    · exact mem_image.mpr ⟨_,h',by omega⟩
  have hc := (card_le_card hb).trans card_image_le
  have hd := card_filter_add_card_filter_not (s := range (2*k)) p
  rw [card_range] at hd
  change k ≤ ((range (2*k)).filter p).card
  omega

def alt (i : ℤ) : ℝ := if Even i then 1 else -1

lemma alt_next (i : ℤ) : alt (i+1) = -alt i := by
  by_cases h : Even i <;> simp only [alt, Int.even_add_one, h] <;> norm_num

lemma abs_alt (i : ℤ) : |alt i| = 1 := by unfold alt; split <;> norm_num

lemma dif_shift (f : ℤ → ℝ) (n : ℕ) (j a : ℤ) :
    dif (fun i => f (a+i)) n j = dif f n (a+j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [dif, ih, add_assoc]

lemma dif_up_bound {f : ℤ → ℝ} {B : ℝ} {k : ℕ} {j : ℤ}
    (h : ∀ a, j ≤ a → a ≤ j+k → |f a| ≤ B) : |dif f k j| ≤ 2^k * B := by
  induction k generalizing j with
  | zero => simpa [dif] using h j le_rfl (by simp)
  | succ k ih =>
    rw [dif, pow_succ]
    refine (abs_sub _ _).trans ((add_le_add (ih (j := j+1) (fun a ha hb =>
      h _ (by omega) (by omega))) (ih (j := j) (fun a ha hb => h _ ha (by omega)))).trans ?_)
    exact le_of_eq (by ring)

-- 沿 x + y 为常数的直线交替变号。一次差分可以换成更靠近原点的两层数据。
section Diamond

def diagon (u : Fn) (i j : ℤ) := alt j * u (j,i-j)

lemma diag_abs (u : Fn) (i j : ℤ) : |diagon u i j| = |u (j,i-j)| := by
  rw [diagon, abs_mul, abs_alt, one_mul]

set_option maxHeartbeats 800000 in
lemma diag_eq {u : Fn} (hu : IsHarmonic u) (i j : ℤ) (l : ℕ) :
    dif (diagon u i) (l+1) j =
    dif (diagon u (i-2)) (l+1) (j-1) - 4 * dif (diagon u (i-1)) l j := by
  induction l generalizing j with
  | zero =>
    have h := hu j (i-1-j)
    simp only [dif, diagon, sub_add_cancel, alt_next]
    have he : alt (j-1) = -alt j := by
      have := alt_next (j-1)
      rw [sub_add_cancel] at this
      linarith
    rw [he]
    rw [show i-(j+1) = i-1-j by omega, show i-2-(j-1) = i-1-j by omega,
      show i-j = i-1-j+1 by omega, show i-2-j = i-1-j-1 by omega]
    linear_combination 4 * alt j * h
  | succ l ih =>
    rw [dif, ih, ih, dif.eq_2 (diagon u (i-2)) (j-1) (k := l+1), dif.eq_2 (diagon u (i-1)) j (k := l),
      show j+1-1 = j-1+1 by omega]
    ring

set_option maxHeartbeats 800000 in
lemma diag_inward {u : Fn} (hu : IsHarmonic u) {b : ℤ} {B : ℝ}
    (h : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x+y ≤ b → |u (x,y)| ≤ B)
    (l : ℕ) (i j : ℤ) (hx : (l:ℤ) ≤ j) (hy : 2*(l:ℤ) ≤ i-j)
    (hi : i ≤ b+l) :
    |dif (diagon u i) l j| ≤ 6^l * B := by
  induction l generalizing i j with
  | zero =>
    rw [dif, diag_abs, pow_zero, one_mul]
    exact h _ _ (by omega) (by omega) (by omega)
  | succ l ih =>
    rw [diag_eq hu, dif, sub_add_cancel, pow_succ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine (add_le_add ((abs_sub _ _).trans (add_le_add
      (ih (i-2) j (by omega) (by omega) (by omega))
      (ih (i-2) (j-1) (by omega) (by omega) (by omega))))
      (mul_le_mul_of_nonneg_left (ih (i-1) j (by omega) (by omega) (by omega))
        (by norm_num))).trans ?_
    exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
lemma diag_strip {u : Fn} (hu : IsHarmonic u) {b t a : ℤ} {m : ℕ} {B : ℝ}
    (hb : ∀ i j, b ≤ i → i ≤ t → a-m ≤ j → j ≤ a →
      |dif (diagon u i) m j| ≤ 2^m * B)
    (ht : ∀ i j, i = b ∨ i = t → a-m ≤ j → j ≤ a+m → |diagon u i j| ≤ B)
    (n : ℕ) (hn : n ≤ m) (i j : ℤ) (hi : b ≤ i) (hi' : i ≤ t)
    (hj : a-((m-n : ℕ):ℤ) ≤ j) (hj' : j ≤ a) :
    |dif (diagon u i) (m-n) j| ≤ 2^(m-n) * B := by
  induction n generalizing i j with
  | zero => exact hb i j hi hi' (by omega) hj'
  | succ n ih =>
    by_cases he : i = b ∨ i = t
    · exact dif_up_bound fun x hx hx' => ht _ _ he (by omega) (by omega)
    have h := diag_eq hu (i+1) j (m-(n+1))
    rw [show i+1-2 = i-1 by omega, add_sub_cancel_right,
      show m-(n+1)+1 = m-n by omega] at h
    have hp := ih (by omega) (i+1) j (by omega) (by omega) (by omega) hj'
    have hm := ih (by omega) (i-1) (j-1) (by omega) (by omega) (by omega) (by omega)
    rw [show m-n = m-(n+1)+1 by omega, pow_succ] at hp hm
    rw [show m-n = m-(n+1)+1 by omega] at h
    rw [abs_le] at hp hm ⊢
    constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma diamond_side {u : Fn} (hu : IsHarmonic u) {n k : ℕ} (hk : 0 < k)
    (hc : (exc u (2*n)).card < k*k) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x+y ≤ (n:ℤ)-k → |u (x,y)| ≤ B)
    (x y : ℤ) (hx : 40*(k:ℤ) ≤ x) (hy : 40*(k:ℤ) ≤ y)
    (hn : x+y ≤ n) :
    |u (x,y)| ≤ exp (30*((4*k:ℕ):ℝ)) * (6^(4*k)*B) := by
  let m := 4*k
  let a := x-(m:ℤ)
  let f : ℕ → ℕ → Pt := fun l j => (a+j,(n:ℤ)+l-(a+j))
  have hm : (m:ℤ) = 4*k := by simp [m]
  have hmk : k ≤ m := by omega
  have hc' : (exc u (2*n)).card < k*m :=
    hc.trans_le (Nat.mul_le_mul_left k hmk)
  obtain ⟨l,hl,hl'⟩ := row_count (f := f) hk hc' (by
    intro b c d e he; simp [f] at he; omega)
  let t : ℤ := n+l
  let g := fun i => diagon u t (a+i)
  let U := 6^m * B
  have hu' : 0 ≤ U := by unfold U; positivity
  have he : U ≤ exp (30*m) * U := le_mul_of_one_le_left hu' (one_le_exp (by positivity))
  have hB' : B ≤ exp (30*m) * U :=
    (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n := m))).trans he
  by_cases hlow : (n:ℤ)-k ≤ x+y
  case neg => exact (h x y (by omega) (by omega) (by omega)).trans hB'
  have hd (i : ℕ) (hi : i ≤ 8*m) : |dif g m i| ≤ U := by
    rw [show g = (fun i => diagon u t (a+i)) from rfl, dif_shift]
    apply diag_inward hu h <;> simp only [a,t] <;> omega
  have hp : m ≤ ((range (2*m)).filter fun i : ℕ => g (2*(i:ℤ))*g (2*i+1) ≤ 0).card := by
    apply pairs_count hl'
    intro i hi hpos
    let z := a+2*(i:ℤ)
    have hz : g (2*i) * g (2*i+1) =
        -(alt z)^2 * (u (z,t-z)*u (z+1,t-(z+1))) := by
      simp only [g,diagon,← add_assoc,alt_next,z]; ring
    rw [hz] at hpos
    have hu1 : 0 < u (z,t-z) ∨ 0 < u (z+1,t-(z+1)) := by
      by_contra! hh
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos hh.1 hh.2))) hpos
    rcases hu1 with h1|h1
    · left; apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), ?_⟩
      simp only [f,Nat.cast_mul,Nat.cast_ofNat]
      exact memExc.mpr ⟨by simp only [abs_le]; unfold a; omega, h1⟩
    · right; apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), ?_⟩
      simp only [f,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one, ← add_assoc]
      exact memExc.mpr ⟨by simp only [abs_le]; unfold a; omega, h1⟩
  have hstrip := diag_strip (b := (n:ℤ)-k) (t := t) (a := x) (m := m)
    (B := exp (30*m)*U) hu (by
      intro i j hi hi' hj hj'
      refine (diag_inward hu h m i j (by omega) (by omega) (by unfold t at hi'; omega)).trans
        (he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))) (by
      intro i j hij hj hj'
      rcases hij with rfl|rfl
      · rw [diag_abs]; exact (h _ _ (by omega) (by omega) (by omega)).trans hB'
      have hj0 : a ≤ j := hj
      have e : a+((j-a).toNat:ℤ) = j := by omega
      have hh := sign_bound (by omega) hu' hd hp (j-a).toNat (by unfold a; omega)
      simpa only [g,e] using hh)
    m le_rfl (x+y) x hlow (by unfold t; omega) (by omega) le_rfl
  simpa only [Nat.sub_self, dif, diag_abs, add_sub_cancel_left, pow_zero, one_mul] using hstrip

def flipX (u : Fn) : Fn := fun x => u (-x.1,x.2)
def flipY (u : Fn) : Fn := fun x => u (x.1,-x.2)
def flipD (u : Fn) : Fn := fun x => u (x.2,x.1)

set_option maxHeartbeats 800000 in
lemma harmX {u : Fn} (h : IsHarmonic u) : IsHarmonic (flipX u) := by
  intro a b
  simp only [flipX, show -(a+1) = -a-1 by omega, show -(a-1) = -a+1 by omega]
  linarith [h (-a) b]
set_option maxHeartbeats 800000 in
lemma harmY {u : Fn} (h : IsHarmonic u) : IsHarmonic (flipY u) := by
  intro a b
  simp only [flipY, show -(b+1) = -b-1 by omega, show -(b-1) = -b+1 by omega]
  linarith [h a (-b)]
set_option maxHeartbeats 800000 in
lemma harmD {u : Fn} (h : IsHarmonic u) : IsHarmonic (flipD u) := by
  intro a b; simp only [flipD]; linarith [h b a]

set_option maxHeartbeats 800000 in
lemma countX (u : Fn) (n : ℕ) : (exc (flipX u) n).card ≤ (exc u n).card := by
  apply card_le_card_of_injOn (fun x => (-x.1,x.2))
  · rintro ⟨x,y⟩ hx; simpa [memExc,flipX] using hx
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h; simpa using h
set_option maxHeartbeats 800000 in
lemma countY (u : Fn) (n : ℕ) : (exc (flipY u) n).card ≤ (exc u n).card := by
  apply card_le_card_of_injOn (fun x => (x.1,-x.2))
  · rintro ⟨x,y⟩ hx; simpa [memExc,flipY] using hx
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h; simpa using h
set_option maxHeartbeats 800000 in
lemma countD (u : Fn) (n : ℕ) : (exc (flipD u) n).card ≤ (exc u n).card := by
  apply card_le_card_of_injOn (fun x => (x.2,x.1))
  · rintro ⟨x,y⟩ hx; simpa [memExc,flipD,and_comm] using hx
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h; simpa [and_comm] using h

def layer (u : Fn) (n : ℤ) (B : ℝ) :=
  ∀ x y : ℤ, |x|+|y| ≤ n → |u (x,y)| ≤ B

lemma layerX {u : Fn} {n B} (h : layer u n B) : layer (flipX u) n B :=
  fun x y hx => h (-x) y (by simpa)
lemma layerY {u : Fn} {n B} (h : layer u n B) : layer (flipY u) n B :=
  fun x y hx => h x (-y) (by simpa)
lemma layerD {u : Fn} {n B} (h : layer u n B) : layer (flipD u) n B :=
  fun x y hx => h y x (by rwa [add_comm])

set_option maxHeartbeats 800000 in
lemma diamond_cap {u : Fn} (hu : IsHarmonic u) {n k : ℕ} (hk : 0 < k)
    (hn : 200*k ≤ n) (hc : (exc u (2*n)).card < k*k) {B : ℝ} (hB : 0 ≤ B)
    (h : layer u ((n:ℤ)-k) B) (j : ℕ) (x y : ℤ) (hx : 0 ≤ x)
    (hy : |y| ≤ (n:ℤ)-50*k-j) (hx' : x ≤ (n:ℤ)-50*k+j)
    (hxy : x+|y| ≤ n) (hj : j ≤ 50*k) :
    |u (x,y)| ≤ 7^j * (exp (30*((4*k:ℕ):ℝ)) * (6^(4*k)*B)) := by
  induction j generalizing x y with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases hz : x+|y| ≤ (n:ℤ)-k
    · apply (h x y (by rwa [abs_of_nonneg hx])).trans
      apply le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)) |>.trans'
      exact le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
    rcases le_total 0 y with hy'|hy'
    · rw [abs_of_nonneg hy'] at hy hxy hz
      exact diamond_side hu hk hc hB (fun a b ha hb hab =>
        h a b (by rwa [abs_of_nonneg ha,abs_of_nonneg hb])) x y (by omega) (by omega) hxy
    · rw [abs_of_nonpos hy'] at hy hxy hz
      simpa only [flipY,neg_neg] using diamond_side (harmY hu) hk
        ((countY _ _).trans_lt hc) hB (fun a b ha hb hab =>
          layerY h a b (by rwa [abs_of_nonneg ha,abs_of_nonneg hb])) x (-y)
        (by omega) (by omega) hxy
  | succ j ih =>
    by_cases hz : x ≤ (n:ℤ)-50*k+j
    · by_cases hy' : |y| ≤ (n:ℤ)-50*k-j
      · exact (ih x y hx hy' hz hxy (by omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
      exfalso
      omega
    have ha := ih (x-1) y (by omega) (by omega) (by omega) (by omega) (by omega)
    have hb := ih (x-2) y (by omega) (by omega) (by omega) (by omega) (by omega)
    have hy1 : |y+1| ≤ |y|+1 := by simpa using abs_add_le y 1
    have hy2 : |y-1| ≤ |y|+1 := by simpa using abs_sub y 1
    have hd := ih (x-1) (y+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have he := ih (x-1) (y-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm := hu (x-1) y
    rw [sub_add_cancel, show x-1-1 = x-2 by omega] at hm
    rw [abs_le] at ha hb hd he
    rw [pow_succ, abs_le]
    constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma grow_step {u : Fn} (hu : IsHarmonic u) {n k : ℕ} (hk : 0 < k)
    (hn : 200*k ≤ n) (hc : (exc u (2*n)).card < k*k) {B : ℝ} (hB : 0 ≤ B)
    (h : layer u ((n:ℤ)-k) B) : layer u n (exp (500*k) * B) := by
  have hcap {v : Fn} (hv : IsHarmonic v) (hc' : (exc v (2*n)).card < k*k)
      (h' : layer v ((n:ℤ)-k) B)
      (x y : ℤ) (hx : 0 ≤ x) (hy : |y| ≤ (n:ℤ)-100*k) (hxy : x+|y| ≤ n) :
      |v (x,y)| ≤ exp (500*k)*B := by
    have hy0 := abs_nonneg y
    apply (diamond_cap hv hk hn hc' hB h' (50*k) x y hx (by omega)
      (by omega) hxy le_rfl).trans
    have h7 : (7:ℝ)^(50*k) ≤ exp (7*(50*k)) := by
      have he : (7:ℝ) ≤ exp 7 := by linarith [add_one_le_exp 7]
      convert! pow_le_pow_left₀ (by norm_num) he (50*k) using 1
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h6 : (6:ℝ)^(4*k) ≤ exp (6*(4*k)) := by
      have he : (6:ℝ) ≤ exp 6 := by linarith [add_one_le_exp 6]
      convert! pow_le_pow_left₀ (by norm_num) he (4*k) using 1
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    push_cast
    refine (mul_le_mul h7 (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h6 hB) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])) hB
  have hcap' {v : Fn} (hv : IsHarmonic v) (hc' : (exc v (2*n)).card < k*k)
      (h' : layer v ((n:ℤ)-k) B)
      (x y : ℤ) (hy : |y| ≤ (n:ℤ)-100*k) (hxy : |x|+|y| ≤ n) :
      |v (x,y)| ≤ exp (500*k)*B := by
    rcases le_total 0 x with hx|hx
    · exact hcap hv hc' h' _ _ hx hy (by rwa [abs_of_nonneg hx] at hxy)
    · simpa only [flipX, neg_neg] using hcap (harmX hv) ((countX _ _).trans_lt hc')
        (layerX h') (-x) y (by omega) hy (by rwa [abs_of_nonpos hx] at hxy)
  intro x y hxy
  by_cases hy : |y| ≤ (n:ℤ)-100*k
  · exact hcap' hu hc h x y hy hxy
  exact hcap' (harmD hu) ((countD _ _).trans_lt hc) (layerD h) y x (by omega) (by omega)

set_option maxHeartbeats 800000 in
lemma exp_growth {u : Fn} (hu : IsHarmonic u) (hs : sparse u (1/1000000)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, layer u n (exp (500*n) * B) := by
  obtain ⟨N,hN⟩ := hs
  obtain ⟨B,hB⟩ := ((Q (N+400)).finite_toSet.image (fun p => |u p|)).bddAbove
  refine ⟨|B|+1,by positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N+400
    · intro x y hxy
      have hp : (x,y) ∈ Q (N+400) := memQ.mpr (by have := abs_nonneg x; have := abs_nonneg y; omega)
      exact (hB (Set.mem_image_of_mem _ hp)).trans
        ((le_trans (le_abs_self B) (by linarith : |B| ≤ |B|+1)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))))
    let k := n/200
    have hk : 0 < k := by unfold k; omega
    have h1 : 200*k ≤ n := by unfold k; omega
    have h2 : n ≤ 400*k := by unfold k; omega
    have hc : (exc u (2*n)).card < k*k := by
      have ha := hN (2*n) (by omega)
      push_cast at ha
      have hb : (n:ℝ) ≤ 400*k := by exact_mod_cast h2
      have hd : (0:ℝ) < k := by exact_mod_cast hk
      have he : ((exc u (2*n)).card:ℝ) < k*k := by
        nlinarith [sq_lt_sq₀ (by positivity : (0:ℝ) ≤ n)
          (by positivity : (0:ℝ) ≤ 500*k) |>.mpr (show (n:ℝ) < 500*k by linarith)]
      exact_mod_cast he
    have hi := ih (n-k) (by omega)
    rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ n)] at hi
    have hf := grow_step hu hk h1 hc (by positivity) hi
    rwa [← mul_assoc, ← Real.exp_add, show 500*(k:ℝ)+500*(n-k) = 500*n by ring] at hf

end Diamond

def peak (u : Fn) (n : ℕ) := (Q n).sup' (show (Q n).Nonempty from
  ⟨(0,0),memQ.mpr (by simp)⟩) (fun p => |u p|)

lemma peak_ge {u : Fn} {n : ℕ} {x y : ℤ} (h : (x,y) ∈ Q n) :
    |u (x,y)| ≤ peak u n := le_sup' (fun p => |u p|) h

lemma peak_eq (u : Fn) (n : ℕ) :
    ∃ x y : ℤ, (x,y) ∈ Q n ∧ peak u n = |u (x,y)| := by
  obtain ⟨⟨x,y⟩,hp,he⟩ := exists_mem_eq_sup' (show (Q n).Nonempty from
    ⟨(0,0),memQ.mpr (by simp)⟩) (fun p => |u p|)
  exact ⟨x,y,hp,he⟩

lemma peak_mono (u : Fn) : Monotone (peak u) := by
  intro m n h
  obtain ⟨x,y,hp,he⟩ := peak_eq u m
  rw [he]
  exact peak_ge (memQ.mpr (by rw [memQ] at hp; omega))

lemma peak_pos {u : Fn} (hu : ¬ ∃ c, ∀ x, u x = c) :
    ∃ N, ∀ n, N ≤ n → 0 < peak u n := by
  push Not at hu
  obtain ⟨⟨x,y⟩,h⟩ := hu 0
  refine ⟨x.natAbs+y.natAbs, fun n hn => ?_⟩
  exact (abs_pos.mpr h).trans_le (peak_ge (memQ.mpr (by simp only [← Int.natCast_natAbs]; omega)))

set_option maxHeartbeats 800000 in
lemma peak_exp {u : Fn} (hu : IsHarmonic u) (hn : ¬ ∃ c, ∀ x, u x = c)
    (hs : sparse u (1/1000000)) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < peak u n ∧ peak u (2*n) ≤ peak u n * exp (3000*n) := by
  obtain ⟨B,hB,h⟩ := exp_growth hu hs
  obtain ⟨N,hN⟩ := peak_pos hn
  obtain ⟨K,hK⟩ := exists_nat_gt (B / peak u N)
  refine ⟨N+K, fun n hn => ⟨hN n (by omega),?_⟩⟩
  obtain ⟨x,y,hp,he⟩ := peak_eq u (2*n)
  rw [he]
  have ht : B ≤ exp (1000*n) * peak u n := by
    have h1 : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    exact ((div_lt_iff₀ (hN N le_rfl)).mp hK).le.trans
      (mul_le_mul (h1.trans ((show (n:ℝ) ≤ 1000*n+1 by linarith [Nat.cast_nonneg (α := ℝ) n]).trans
      (add_one_le_exp _))) (peak_mono u (by omega)) (hN N le_rfl).le (exp_pos _).le)
  refine (h (4*n) x y (by rw [memQ] at hp; omega)).trans
    ((mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← Real.exp_add, mul_comm _ (peak u n)]
  push_cast
  apply le_of_eq; ring_nf

-- 若大倍增比出现，选择一个外层增长仍受控的尺度。指数上界排除了无限地提升增长率。
set_option maxHeartbeats 800000 in
lemma pick_scale {M : ℕ → ℝ} {N : ℕ}
    (hm : ∀ n ≥ N, 0 < M n ∧ M (2*n) ≤ M n * exp (3000*n))
    (hN : 0 < N) {D : ℝ} (hD : 1 ≤ D)
    (hg : M N * exp D < M (2*N)) :
    ∃ n ≥ N, ∃ t : ℝ, D ≤ t ∧ t ≤ 3000*n ∧
      M n * exp t < M (2*n) ∧ M (256*n) ≤ M n * exp (2048*t) := by
  let bad (n : ℕ) (t : ℝ) := M n * exp t < M (2*n)
  have advance (n : ℕ) (t : ℝ) (hn : N ≤ n) (ht : 0 < t)
      (hh : M n * exp (2048*t) < M (256*n)) :
      ∃ m ≥ n, ∃ s : ℝ, t ≤ s ∧ s * n ≥ 2*t*m ∧ bad m s := by
    by_contra! h
    have hh' (m : ℕ) (hm' : n ≤ m) (s : ℝ) (hs : t ≤ s) (hs' : 2*t*m ≤ s*n) :
        M (2*m) ≤ M m * exp s := le_of_not_gt (h m hm' s hs hs')
    have hi (i : ℕ) : M (2^i*n) ≤ M n * exp (2*t*((2:ℝ)^i-1)) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        have hp : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
        apply (hh' (2^i*n) (Nat.le_mul_of_pos_left _ (by positivity))
          (2*t*2^i) (by nlinarith) (by push_cast; exact le_of_eq (by ring))).trans
        refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans ?_
        rw [mul_assoc, ← exp_add]
        exact le_of_eq (by ring_nf)
    have ha := hi 8
    norm_num at ha
    exact hh.not_ge (ha.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) (hm n hn).1.le))
  by_contra! h
  have hi (j : ℕ) : ∃ n ≥ N, ∃ t : ℝ, D ≤ t ∧ 2^j * n ≤ t*N ∧ bad n t := by
    induction j with
    | zero =>
      exact ⟨N,le_rfl,D,le_rfl,by simpa using mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) N),hg⟩
    | succ j ih =>
      obtain ⟨n,hn,t,ht,hj,hb⟩ := ih
      have hn' : (0:ℝ) < n := by exact_mod_cast (hN.trans_le hn)
      have ht' : t ≤ 3000*n := exp_le_exp.mp (le_of_mul_le_mul_left
        (hb.le.trans (hm n hn).2) (hm n hn).1)
      obtain ⟨m,hm',s,hs,hsm,hb'⟩ := advance n t hn (by linarith)
        (h n hn t ht ht' hb)
      refine ⟨m,hn.trans hm',s,ht.trans hs,?_,hb'⟩
      apply le_of_mul_le_mul_right _ hn'
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ 2*m),
        mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg (α := ℝ) N)]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3000*(N:ℝ)) (by norm_num : (1:ℝ)<2)
  obtain ⟨n,hn,t,ht,hj',hb⟩ := hi j
  have ht' : t ≤ 3000*n := exp_le_exp.mp (le_of_mul_le_mul_left
    (hb.le.trans (hm n hn).2) (hm n hn).1)
  have hn' : (0:ℝ) < n := by exact_mod_cast (hN.trans_le hn)
  nlinarith only [hj', mul_lt_mul_of_pos_right hj hn',
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) N)]

-- 指数归一化后，调和方程的系数变成 a、1/a、b、1/b。用有限和实现平移的伴随。
section Energy

def tr (i j : ℤ) (f : Fn) : Fn := fun x => f (x.1+i,x.2+j)

def ip (n : ℕ) (f g : Fn) := ∑ x ∈ Q n, f x * g x
def mass (n : ℕ) (f : Fn) := ip n f f
def supported (n : ℕ) (f : Fn) := ∀ p, p ∉ Q n → f p = 0

lemma ip_comm (n : ℕ) (f g : Fn) : ip n f g = ip n g f := by
  unfold ip; apply sum_congr rfl; intros; ring

lemma mass_eq (n : ℕ) (f : Fn) : mass n f = ∑ p ∈ Q n, f p ^ 2 := by
  simp only [mass, ip, sq]

lemma mass_nn (n : ℕ) (f : Fn) : 0 ≤ mass n f := by
  rw [mass_eq]; exact sum_nonneg fun _ _ => sq_nonneg _

lemma shift_mem {m n : ℕ} {x : Pt} (hx : x ∈ Q n) (i j : ℤ)
    (hi : |i| ≤ (m:ℤ)) (hj : |j| ≤ (m:ℤ)) :
    (x.1+i,x.2+j) ∈ Q (n+m) := by
  rcases x with ⟨a,b⟩
  rw [memQ] at hx
  simp only [memQ, abs_le] at *
  omega

set_option maxHeartbeats 800000 in
lemma ip_adj {f : Fn} {n : ℕ} (hf : supported n f) (g : Fn) (i j : ℤ)
    (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    ip (n+1) (tr i j f) g = ip (n+1) f (tr (-i) (-j) g) := by
  let a : Pt → Pt := fun x => (x.1-i,x.2-j)
  have ha : Function.Injective a := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h; simpa [a] using h
  unfold ip
  have h1 : ∑ p ∈ Q (n+1), tr i j f p * g p =
      ∑ p ∈ (Q n).image a, tr i j f p * g p := by
    symm
    apply sum_subset
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      simpa [a,sub_eq_add_neg] using shift_mem (m := 1) hx (-i) (-j) (by simpa) (by simpa)
    · rintro ⟨x,y⟩ hp hn
      have hh : (x+i,y+j) ∉ Q n := fun h =>
        hn (mem_image.mpr ⟨_,h,by simp [a]⟩)
      simp [tr,hf _ hh]
  rw [h1, sum_image ha.injOn]
  have h2 : Q n ⊆ Q (n+1) := by
    rintro ⟨x,y⟩ hp; rw [memQ] at *; omega
  rw [← sum_subset h2 (f := fun p => f p * tr (-i) (-j) g p)
    (fun x _ hx => by rw [hf _ hx,zero_mul])]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp [tr,a,sub_eq_add_neg]

def op (a b : ℝ) (f : Fn) : Fn := fun x =>
  a*tr 1 0 f x + a⁻¹*tr (-1) 0 f x + b*tr 0 1 f x + b⁻¹*tr 0 (-1) f x - 4*f x

def delta (a b : ℝ) (f : Fn) : Fn := fun x =>
  tr 1 0 f x + tr (-1) 0 f x - tr 0 1 f x - tr 0 (-1) f x -
  (a+a⁻¹-b-b⁻¹)*f x

def mix (a b : ℝ) (f : Fn) : Fn := fun x =>
  (a*b+1)*(tr 1 0 f x + tr 0 1 f x) - (a+b)*(tr 1 1 f x + f x)

def mixR (a b : ℝ) (f : Fn) : Fn := fun x =>
  (a*b+1)*(tr (-1) 0 f x + tr 0 (-1) f x) - (a+b)*(tr (-1) (-1) f x + f x)

set_option maxHeartbeats 800000 in
lemma op_adj {f : Fn} {n : ℕ} (hf : supported n f) (g : Fn) (a b : ℝ) :
    ip (n+1) (op a b f) g = ip (n+1) f (op a⁻¹ b⁻¹ g) := by
  have h := ip_adj hf g
  unfold ip at *
  simp only [op,inv_inv,add_mul,sub_mul,mul_add,mul_sub,mul_assoc, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    mul_left_comm (f _) a, mul_left_comm (f _) b, mul_left_comm (f _) a⁻¹,
    mul_left_comm (f _) b⁻¹, mul_left_comm (f _) 4]
  rw [h 1 0 (by norm_num) (by norm_num), h (-1) 0 (by norm_num) (by norm_num),
    h 0 1 (by norm_num) (by norm_num), h 0 (-1) (by norm_num) (by norm_num)]
  simp only [neg_neg,neg_zero]
  ring

set_option maxHeartbeats 800000 in
lemma delta_adj {f : Fn} {n : ℕ} (hf : supported n f) (g : Fn) (a b : ℝ) :
    ip (n+1) (delta a b f) g = ip (n+1) f (delta a b g) := by
  have h := ip_adj hf g
  unfold ip at *
  simp only [delta,add_mul,sub_mul,mul_add,mul_sub,mul_assoc,
    mul_left_comm (f _) a, mul_left_comm (f _) b, mul_left_comm (f _) a⁻¹,
    mul_left_comm (f _) b⁻¹, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [h 1 0 (by norm_num) (by norm_num), h (-1) 0 (by norm_num) (by norm_num),
    h 0 1 (by norm_num) (by norm_num), h 0 (-1) (by norm_num) (by norm_num)]
  simp only [neg_neg,neg_zero]
  ring

set_option maxHeartbeats 800000 in
lemma mix_adj {f : Fn} {n : ℕ} (hf : supported n f) (g : Fn) (a b : ℝ) :
    ip (n+1) (mix a b f) g = ip (n+1) f (mixR a b g) := by
  have h := ip_adj hf g
  unfold ip at *
  unfold mix mixR
  generalize a*b+1 = c
  generalize a+b = d
  simp only [add_mul,sub_mul,mul_add,mul_sub,mul_assoc,
    mul_left_comm (f _) c, mul_left_comm (f _) d, sum_add_distrib,
    sum_sub_distrib, ← Finset.mul_sum]
  rw [h 1 0 (by norm_num) (by norm_num), h 0 1 (by norm_num) (by norm_num),
    h 1 1 (by norm_num) (by norm_num)]
  simp only [neg_zero]

-- 关键的算子分解为 P*P = Δ*Δ + (ab)⁻¹ M*M，其中 P、Δ、M 分别对应 op、delta、mix。
set_option maxHeartbeats 3000000 in
lemma sos_pt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : Fn) (x : Pt) :
    op a⁻¹ b⁻¹ (op a b f) x = delta a b (delta a b f) x + (a*b)⁻¹ * mixR a b (mix a b f) x ∧
    op a⁻¹ b⁻¹ (op a b f) x = op a b (op a⁻¹ b⁻¹ f) x := by
  rcases x with ⟨i,j⟩
  simp only [op, delta, mix, mixR, tr, inv_inv, add_assoc,add_zero,
    add_neg_cancel,neg_add_cancel]
  constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma sos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : Fn} {n : ℕ} (hf : supported n f) :
    mass (n+1) (op a b f) =
      mass (n+1) (delta a b f) + (a*b)⁻¹ * mass (n+1) (mix a b f) ∧
    mass (n+1) (op a b f) = mass (n+1) (op a⁻¹ b⁻¹ f) := by
  unfold mass
  rw [op_adj hf,delta_adj hf,mix_adj hf,op_adj hf (op a⁻¹ b⁻¹ f) a⁻¹ b⁻¹,inv_inv,inv_inv]
  constructor
  · unfold ip
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [(sos_pt ha hb f x).1]; ring
  · exact congrArg (ip (n+1) f) (funext fun x => (sos_pt ha hb f x).2)

def cut (n : ℕ) : Fn := fun x =>
  (max (4 - ((x.1:ℝ)/n)^2 - ((x.2:ℝ)/n)^2) 0)^2

lemma cut_bounds (n : ℕ) (p : Pt) : 0 ≤ cut n p ∧ cut n p ≤ 16 := by
  unfold cut
  constructor
  · positivity
  apply le_trans (b := (4:ℝ)^2) _ (by norm_num)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le
    (by nlinarith [sq_nonneg ((p.1:ℝ)/n),sq_nonneg ((p.2:ℝ)/n)]) (by norm_num)) _

lemma coord_bound {i : ℤ} {n : ℕ} (hn : 0 < n) {k : ℕ} :
    |(i:ℝ)/n| ≤ k ↔ |i| ≤ (k:ℤ)*n := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),div_le_iff₀ (by positivity)]
  norm_cast

lemma cut_one {n : ℕ} (hn : 0 < n) {p : Pt} (hp : p ∈ Q n) : 1 ≤ cut n p := by
  rcases p with ⟨x,y⟩
  rw [memQ] at hp
  have h (i : ℤ) (hi : |i| ≤ (n:ℤ)) : ((i:ℝ)/n)^2 ≤ 1 := by
    have hb := (coord_bound hn (i := i) (k := 1)).mpr (by simpa)
    rw [Nat.cast_one,abs_le] at hb; nlinarith
  apply one_le_pow₀
  exact le_max_of_le_left (by dsimp; linarith [h x hp.1,h y hp.2])

set_option maxHeartbeats 800000 in
lemma cut_support {n : ℕ} (hn : 0 < n) : supported (2*n) (cut n) := by
  rintro ⟨x,y⟩ hp
  simp only [cut, max_eq_right_iff]
  have h : 4 - ((x:ℝ)/n)^2 - ((y:ℝ)/n)^2 ≤ 0 := by
    by_contra! he
    apply hp
    rw [memQ]
    constructor
    · push_cast; apply (coord_bound hn (k := 2)).mp
      rw [Nat.cast_ofNat,abs_le]; constructor <;> nlinarith [sq_nonneg ((y:ℝ)/n)]
    · push_cast; apply (coord_bound hn (k := 2)).mp
      rw [Nat.cast_ofNat,abs_le]; constructor <;> nlinarith [sq_nonneg ((x:ℝ)/n)]
  rw [max_eq_right h]; norm_num

set_option maxHeartbeats 800000 in
lemma cut_err (x t : ℝ) :
    |(max (x+t) 0)^2 - (max x 0)^2 - 2 * max x 0 * t| ≤ t^2 := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 (x+t) with k|k
  · rw [max_eq_left h,max_eq_left k,abs_le]; constructor <;> nlinarith [sq_nonneg t]
  · rw [max_eq_left h,max_eq_right k,abs_le]
    constructor <;> nlinarith [sq_nonneg (x+t),sq_nonneg t,mul_nonpos_of_nonneg_of_nonpos h k]
  · rw [max_eq_right h,max_eq_left k,abs_le]
    constructor <;> nlinarith [sq_nonneg (x+t),sq_nonneg t,mul_nonpos_of_nonpos_of_nonneg h k]
  · rw [max_eq_right h,max_eq_right k]; simp [sq_nonneg]

set_option maxHeartbeats 800000 in
lemma cut_1d (x y r : ℝ) (hx : |x| ≤ 3) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let w := fun u : ℝ => (max (4-u^2-y^2) 0)^2
    |w (x+r)-w x| ≤ 110*r ∧ |w (x-r)-w x| ≤ 110*r ∧
    |w (x+r) + w (x-r) - 2*w x| ≤ 120*r^2 := by
  dsimp
  let v := 4-x^2-y^2
  let a := -(2*x*r)-r^2
  let b := 2*x*r-r^2
  have h1 : 4-(x+r)^2-y^2 = v+a := by unfold v a; ring
  have h2 : 4-(x-r)^2-y^2 = v+b := by unfold v b; ring
  rw [h1,h2]
  have h3 : 0 ≤ max v 0 := le_max_right _ _
  have h4 : max v 0 ≤ 4 := max_le (by unfold v; nlinarith [sq_nonneg x,sq_nonneg y]) (by norm_num)
  rw [abs_le] at hx
  have ha : |a| ≤ 7*r := by unfold a; rw [abs_le]; constructor <;> nlinarith
  have hb : |b| ≤ 7*r := by unfold b; rw [abs_le]; constructor <;> nlinarith
  have ht (t : ℝ) (h : |t| ≤ 7*r) :
      |(max (v+t) 0)^2 - (max v 0)^2 - 2 * max v 0 * t| ≤ 49*r^2 :=
    (cut_err v t).trans (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs t])
  have hl (t : ℝ) (h : |t| ≤ 7*r) :
      |(max (v+t) 0)^2 - (max v 0)^2| ≤ 110*r := by
    have he := abs_le.mp (ht t h)
    have hi := abs_le.mp h
    rw [abs_le]; constructor <;> nlinarith
  refine ⟨hl a ha, hl b hb, ?_⟩
  have he : 2 * max v 0 * a + 2 * max v 0 * b = -4 * max v 0 * r^2 := by
    unfold a b; ring
  have ht' : max v 0 * r^2 ≤ 4*r^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp (ht a ha),abs_le.mp (ht b hb),
    mul_nonneg h3 (sq_nonneg r)]

set_option maxHeartbeats 800000 in
lemma cut2 {n : ℕ} (hn : 0 < n) {p : Pt} (hp : p ∈ Q (2*n+1)) :
    let r := (n:ℝ)⁻¹
    let w := cut n
    |tr 1 0 w p-w p| ≤ 110*r ∧ |tr (-1) 0 w p-w p| ≤ 110*r ∧
    |tr 0 1 w p-w p| ≤ 110*r ∧ |tr 0 (-1) w p-w p| ≤ 110*r ∧
    |tr 1 0 w p+tr (-1) 0 w p - 2*w p| ≤ 120*r^2 ∧
    |tr 0 1 w p+tr 0 (-1) w p - 2*w p| ≤ 120*r^2 := by
  rcases p with ⟨i,j⟩
  rw [memQ] at hp
  have hb (x : ℤ) (hx : |x| ≤ ((2*n+1 : ℕ):ℤ)) : |(x:ℝ)/n| ≤ 3 := by
    simpa using (coord_bound hn (i := x) (k := 3)).mpr (by omega)
  have hr : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have h1 := cut_1d ((i:ℝ)/n) (j/n) _ (hb i hp.1) (by positivity) hr
  have h2 := cut_1d ((j:ℝ)/n) (i/n) _ (hb j hp.2) (by positivity) hr
  simp only [tr,cut,Int.cast_add,add_zero,Int.cast_one,Int.cast_neg, Int.cast_sub, sub_div, add_div,
    one_div,neg_div,← sub_eq_add_neg]
  simp only [sub_right_comm (4:ℝ) _ (((i:ℝ)/n)^2)] at h2
  exact ⟨h1.1,h1.2.1,h2.1,h2.2.1,h1.2.2,h2.2.2⟩

structure Tilt (a b C r : ℝ) : Prop where
  a1 : 1 ≤ a
  b1 : 1 ≤ b
  ba : b ≤ a
  ac : a ≤ C
  ar : a-1 ≤ r

variable {a b C r : ℝ}

set_option maxHeartbeats 800000 in
lemma Tilt.basic (h : Tilt a b C r) :
    1 ≤ C ∧ 0 < a ∧ 0 < b ∧ 0 ≤ r ∧
    0 ≤ a⁻¹ ∧ 0 ≤ b⁻¹ ∧ a⁻¹ ≤ 1 ∧ b⁻¹ ≤ 1 ∧
    a-a⁻¹ ≤ 2*r ∧ b-b⁻¹ ≤ 2*r ∧
    a+a⁻¹+b+b⁻¹-4 ≤ 2*r^2 := by
  obtain ⟨ha,hb,hba,hc,hr⟩ := h
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have he (x : ℝ) (hx : 1 ≤ x) (hxr : x-1 ≤ r) :
      x-x⁻¹ ≤ 2*r ∧ x+x⁻¹-2 ≤ r^2 := by
    have hx' : 0 < x := by linarith
    have hs : x+x⁻¹-2 = (x-1)^2/x := by field_simp; ring
    have hh := div_nonneg (sq_nonneg (x-1)) hx'.le
    constructor
    · linarith
    rw [hs]
    exact (div_le_self (sq_nonneg _) hx).trans (by nlinarith)
  obtain ⟨h1,h2⟩ := he a ha hr
  obtain ⟨h3,h4⟩ := he b hb (by linarith)
  exact ⟨by linarith,ha',hb',by linarith,by positivity,by positivity,
    inv_le_one_of_one_le₀ ha,inv_le_one_of_one_le₀ hb,h1,h3,by linarith⟩

set_option maxHeartbeats 800000 in
lemma cut_op {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {p : Pt} (hp : p ∈ Q (2*n+1)) :
    let m := a+a⁻¹+b+b⁻¹-4
    |op a b (cut n) p - m * cut n p| ≤ 700*C*r*(n:ℝ)⁻¹ ∧
    op a⁻¹ b⁻¹ (cut n) p ≤ 800*C*r^2 := by
  dsimp only
  obtain ⟨hc,ha,hb,hr0,hai,hbi,hai',hbi',hda,hdb,hm⟩ := h.basic
  have hx := h.a1
  have hy := h.b1
  have haC := h.ac
  have hba := h.ba
  obtain ⟨xp,xm,yp,ym,xx,yy⟩ := cut2 hn hp
  let t : ℝ := n
  have ht : 0 < t := by unfold t; positivity
  have aux (z x y w : ℝ) (hz : 1 ≤ z) (hzC : z ≤ C) (hz' : z-z⁻¹ ≤ 2*r)
      (hx : |x-w| ≤ 110*t⁻¹) (hxy : |x+y-2*w| ≤ 120*(t⁻¹)^2) :
      |z*x+z⁻¹*y-(z+z⁻¹)*w| ≤ 350*C*r*t⁻¹ := by
    have hi := inv_le_one_of_one_le₀ hz
    rw [show z*x+z⁻¹*y-(z+z⁻¹)*w = z⁻¹*(x+y-2*w)+(z-z⁻¹)*(x-w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hi.trans hz)),
      abs_of_nonneg (by positivity : 0 ≤ z⁻¹)]
    refine (add_le_add (mul_le_mul hi hxy (abs_nonneg _) zero_le_one)
      (mul_le_mul hz' hx (abs_nonneg _) (by positivity))).trans ?_
    have hrt : t⁻¹ ≤ r := hr
    nlinarith only [mul_le_mul_of_nonneg_right hrt (inv_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ r*t⁻¹ by positivity),
      show 0 ≤ r*t⁻¹ by positivity]
  have h1 := aux _ _ _ _ hx haC hda xp xx
  have h2 := aux _ _ _ _ hy (hba.trans haC) hdb yp yy
  have h3 := aux _ _ _ _ hx haC hda xm (by simpa only [add_comm (tr (-1) 0 (cut n) p)] using xx)
  have h4 := aux _ _ _ _ hy (hba.trans haC) hdb ym (by simpa only [add_comm (tr 0 (-1) (cut n) p)] using yy)
  change _ ≤ 700*C*r*t⁻¹ ∧ _
  simp only [op, inv_inv]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor
  · constructor <;> linarith only [h1,h2]
  have h5 := mul_le_mul hm (cut_bounds n p).2 (cut_bounds n p).1 (by positivity)
  have h6 : C*r*t⁻¹ ≤ C*r^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  nlinarith only [h3,h4,h5,h6,mul_le_mul_of_nonneg_right hc (sq_nonneg r),sq_nonneg r]

def diff (i j : ℤ) (g : Fn) : Fn := fun x => tr i j g x - g x

def grad (g : Fn) : Fn := fun x => diff 1 0 g x ^ 2 + diff (-1) 0 g x ^ 2 +
  diff 0 1 g x ^ 2 + diff 0 (-1) g x ^ 2

lemma grad_nn (g : Fn) (x : Pt) : 0 ≤ grad g x := by unfold grad; positivity

set_option maxHeartbeats 800000 in
lemma grad_pt (h : Tilt a b C r) {g : Fn} (hg : op a b g = 0) (p : Pt) :
    grad g p ≤ C * (op a b (fun x => g x ^ 2) p + 2*r^2*g p^2) := by
  obtain ⟨hc,ha,hb,hr,hai,hbi,_,_,_,_,hm⟩ := h.basic
  have h1 : 1 ≤ C * a := one_le_mul_of_one_le_of_one_le hc h.a1
  have h2 : 1 ≤ C * b := one_le_mul_of_one_le_of_one_le hc h.b1
  have h3 : 1 ≤ C * a⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div ha).mpr h.ac
  have h4 : 1 ≤ C * b⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hb).mpr (h.ba.trans h.ac)
  have he := congrFun hg p
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (sq_nonneg (g p)))
    (show 0 ≤ C by linarith)
  have u1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (diff 1 0 g p))
  have u2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (diff 0 1 g p))
  have u3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (diff (-1) 0 g p))
  have u4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (diff 0 (-1) g p))
  simp only [grad,diff,op,tr,Pi.zero_apply] at he u1 u2 u3 u4 ⊢
  linear_combination u1 + u2 + u3 + u4 + ht - 2 * C * g p * he

lemma incQ {n m : ℕ} (h : n ≤ m) : Q n ⊆ Q m := by
  rintro ⟨x,y⟩ hp; rw [memQ] at *; omega

lemma mass_mono (f : Fn) : Monotone (fun n => mass n f) := by
  intro i j hij; dsimp; rw [mass_eq,mass_eq]
  exact sum_le_sum_of_subset_of_nonneg (incQ hij) (fun _ _ _ => sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma grad_est {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {g : Fn} (hg : op a b g = 0) :
    (∑ x ∈ Q n, grad g x) ≤ 900*C^2*r^2*mass (2*n+1) g := by
  have hc := h.a1.trans h.ac
  have hc' : 0 ≤ C := by linarith
  let S := Q (2*n+1)
  let w := cut n
  let v : Fn := fun x => g x ^ 2
  have h1 : (∑ x ∈ Q n, grad g x) ≤ ∑ x ∈ S, w x * grad g x := by
    refine (sum_le_sum fun x hx => le_mul_of_one_le_left (grad_nn g x)
      (cut_one hn hx)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (incQ (by omega : n ≤ 2*n+1))
      (fun x _ _ => mul_nonneg (cut_bounds n x).1 (grad_nn g x))
  have h2 : (∑ x ∈ S, w x * grad g x) ≤
      C*(ip (2*n+1) w (op a b v) + 32*r^2*mass (2*n+1) g) := by
    rw [ip,mass_eq,Finset.mul_sum,← sum_add_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro x _
    refine (mul_le_mul_of_nonneg_left (grad_pt h hg x) (cut_bounds n x).1).trans ?_
    have ht : w x ≤ 16 := (cut_bounds n x).2
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hc'
    unfold v
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ r^2*g x^2 by positivity)]
  have h3 : ip (2*n+1) w (op a b v) ≤ 800*C*r^2*mass (2*n+1) g := by
    have he := op_adj (cut_support hn) v a⁻¹ b⁻¹
    rw [inv_inv,inv_inv] at he
    rw [← he, ip, mass_eq, Finset.mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (cut_op hn h hr hp).2 (sq_nonneg _)
  have h4 := mass_nn (2*n+1) g
  refine (h1.trans h2).trans ?_
  have h5 := mul_le_mul_of_nonneg_left h3 hc'
  nlinarith only [h5, mul_le_mul_of_nonneg_right hc
    (show 0 ≤ C*r^2*mass (2*n+1) g by positivity),show 0 ≤ C*r^2*mass (2*n+1) g by positivity]

lemma sq5 (x y z u v : ℝ) :
    (x+y+z+u+v)^2 ≤ 5*(x^2+y^2+z^2+u^2+v^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-u),sq_nonneg (x-v),
    sq_nonneg (y-z),sq_nonneg (y-u),sq_nonneg (y-v),sq_nonneg (z-u),
    sq_nonneg (z-v),sq_nonneg (u-v)]

set_option maxHeartbeats 800000 in
lemma cut_product {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {g : Fn} (hg : op a b g = 0) {p : Pt} (hp : p ∈ Q (2*n+1)) :
    op a b (cut n * g) p ^ 2 ≤
    3000000*C^2*((n:ℝ)⁻¹)^2 * (r^2*g p^2 + grad g p) := by
  obtain ⟨hc,ha,hb,hr0,hai,hbi,hai',hbi',_⟩ := h.basic
  have hc0 : 0 ≤ C := by linarith
  let K := 700*C*(n:ℝ)⁻¹
  let w := cut n
  let m := a+a⁻¹+b+b⁻¹-4
  let e := fun (c : ℝ) i j => c * diff i j w p * diff i j g p
  let d := op a b w p - m*w p
  have hd : (d*g p)^2 ≤ K^2*(r^2*g p^2) := by
    rw [mul_pow, ← mul_assoc, ← mul_pow K r]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) ((cut_op hn h hr hp).1.trans
      (le_of_eq (by unfold K; ring))) 2
  have he (c : ℝ) (i j : ℤ) (hc : 0 ≤ c) (hc' : c ≤ C)
      (hf : |diff i j w p| ≤ 110*(n:ℝ)⁻¹) :
      e c i j ^ 2 ≤ K^2 * diff i j g p ^ 2 := by
    unfold e
    rw [mul_pow, ← sq_abs (c*_)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_mul,abs_of_nonneg hc]
    refine (mul_le_mul hc' hf (abs_nonneg _) hc0).trans ?_
    unfold K
    linarith [show 0 ≤ C*(n:ℝ)⁻¹ by positivity]
  have heq : op a b (cut n * g) p =
      d*g p + e a 1 0 + e a⁻¹ (-1) 0 + e b 0 1 + e b⁻¹ 0 (-1) := by
    have h0 := congrFun hg p
    simp only [d,e,m,w,diff,op,tr,Pi.mul_apply,Pi.zero_apply] at h0 ⊢
    linear_combination cut n p * h0
  obtain ⟨x,y,z,t,_⟩ := cut2 hn hp
  rw [heq]
  refine (sq5 _ _ _ _ _).trans ?_
  have h1 := he a 1 0 ha.le h.ac x
  have h2 := he a⁻¹ (-1) 0 hai (hai'.trans hc) y
  have h3 := he b 0 1 hb.le (h.ba.trans h.ac) z
  have h4 := he b⁻¹ 0 (-1) hbi (hbi'.trans hc) t
  have h5 := mul_nonneg (sq_nonneg K) (add_nonneg
    (show 0 ≤ r^2*g p^2 by positivity) (grad_nn g p))
  simp only [K,grad] at h1 h2 h3 h4 h5 hd ⊢
  linarith only [h1,h2,h3,h4,h5,hd]

set_option maxHeartbeats 800000 in
lemma op_cut_est {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {g : Fn} (hg : op a b g = 0) :
    mass (2*n+1) (op a b (cut n * g)) ≤
      3000000000*C^4*r^2*((n:ℝ)⁻¹)^2 * mass (5*n+3) g := by
  have hc := h.a1.trans h.ac
  have hc0 := zero_le_one.trans hc
  have ht : (↑(2*n+1 : ℕ):ℝ)⁻¹ ≤ r :=
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (show n ≤ 2*n+1 by omega) : (n:ℝ) ≤ ((2*n+1:ℕ):ℝ)) |>.trans
      (by rwa [one_div] : 1/(n:ℝ) ≤ r)) |>.trans' (by rw [one_div])
  have hu := grad_est (by omega) h ht hg
  have hm : 2*(2*n+1)+1 ≤ 5*n+3 := by omega
  have h1 := hu.trans (mul_le_mul_of_nonneg_left (mass_mono g hm) (by positivity))
  have h2 := mass_mono g (by omega : 2*n+1 ≤ 5*n+3)
  have h3 := mass_nn (5*n+3) g
  have h4 : r^2 * mass (2*n+1) g ≤ C^2*r^2 * mass (5*n+3) g := by
    apply (mul_le_mul_of_nonneg_left h2 (sq_nonneg r)).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc)) h3
  rw [mass_eq]
  apply (sum_le_sum (fun p hp => cut_product hn h hr hg hp)).trans
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← mass_eq]
  refine (mul_le_mul_of_nonneg_left (add_le_add h4 h1) (by positivity)).trans ?_
  dsimp
  linarith only [show 0 ≤ C^4*r^2*((n:ℝ)⁻¹)^2*mass (5*n+3) g by positivity]

-- 三个不同半径的截断函数作线性组合，抵消二次项和四次项，得到内框上恒为 1 的权。
def plate (n : ℕ) : Fn := fun x =>
  (5*cut n x - 128*cut (2*n) x + 243*cut (3*n) x)/1920

lemma plate_eq {n : ℕ} (hn : 0 < n) {p : Pt} (hp : p ∈ Q n) : plate n p = 1 := by
  have he (k : ℕ) (hk : n ≤ k) :
      cut k p = (4 - ((p.1:ℝ)/k)^2 - ((p.2:ℝ)/k)^2)^2 := by
    have ha := cut_one (hn.trans_le hk) (incQ hk hp)
    unfold cut at *
    rw [max_eq_left]
    by_contra! h
    rw [max_eq_right h.le] at ha
    norm_num at ha
  unfold plate
  rw [he _ le_rfl,he _ (by omega),he _ (by omega)]
  push_cast
  field_simp
  ring

lemma far {n : ℕ} {p : Pt} (hp : p ∉ Q (n+1)) (i j : ℤ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    (p.1+i,p.2+j) ∉ Q n := by
  intro hh
  have ht := shift_mem (m := 1) hh (-i) (-j) (by simpa) (by simpa)
  apply hp; simpa using ht

lemma op_support {f : Fn} {n : ℕ} (hf : supported n f) (a b : ℝ) :
    supported (n+1) (op a b f) := by
  intro p hp
  have h0 : f p = 0 := hf p (fun h => hp (incQ (by omega) h))
  have hz (i j : ℤ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
      tr i j f p = 0 := hf _ (far hp _ _ hi hj)
  simp only [op,h0,hz 1 0 (by norm_num) (by norm_num),hz (-1) 0 (by norm_num) (by norm_num),
    hz 0 1 (by norm_num) (by norm_num),hz 0 (-1) (by norm_num) (by norm_num)]
  ring

lemma mass_support {f : Fn} {n m : ℕ} (hf : supported n f) (hm : n ≤ m) :
    mass m f = mass n f := by
  rw [mass_eq,mass_eq]
  exact (sum_subset (incQ hm) (fun p _ hp => by simp [hf p hp])).symm

lemma cut_support_g {n : ℕ} (hn : 0 < n) (g : Fn) :
    supported (2*n) (cut n * g) := by
  intro p hp
  simp [cut_support hn p hp]

set_option maxHeartbeats 800000 in
lemma plate_est {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {g : Fn} (hg : op a b g = 0) :
    mass (6*n+1) (op a b (plate n * g)) ≤
      10000000000*C^4*r^2*((n:ℝ)⁻¹)^2 * mass (18*n) g := by
  let K := 3000000000*C^4*r^2*((n:ℝ)⁻¹)^2 * mass (18*n) g
  have hK : 0 ≤ K := by unfold K; have := mass_nn (18*n) g; positivity
  have ht (m : ℕ) (hm : n ≤ m) (hm' : m ≤ 3*n) :
      mass (6*n+1) (op a b (cut m * g)) ≤ K := by
    have hm0 := hn.trans_le hm
    have hi : (m:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
        (by exact_mod_cast hm : (n:ℝ) ≤ m)
    rw [mass_support (op_support (cut_support_g hm0 g) a b) (by omega)]
    refine (op_cut_est hm0 h (hi.trans hr) hg).trans ?_
    unfold K
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2)
      (by positivity)) (mass_mono g (by omega : 5*m+3 ≤ 18*n))
      (mass_nn _ _) (by positivity)
  have he (x : Pt) : op a b (plate n * g) x =
      (5 * op a b (cut n * g) x -128 * op a b (cut (2*n) * g) x +
        243 * op a b (cut (3*n) * g) x)/1920 := by
    simp only [op,tr,Pi.mul_apply,plate]; ring
  have aux (x y z : ℝ) : ((5*x-128*y+243*z)/1920)^2 ≤ x^2+y^2+z^2 := by
    nlinarith only [sq5 (5*x) (-(128*y)) (243*z) 0 0,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have h3 : mass (6*n+1) (op a b (plate n * g)) ≤
      mass (6*n+1) (op a b (cut n * g)) + mass (6*n+1) (op a b (cut (2*n) * g)) +
      mass (6*n+1) (op a b (cut (3*n) * g)) := by
    simp only [mass_eq,← sum_add_distrib]
    apply sum_le_sum; intro x _
    rw [he]; apply aux
  refine h3.trans ((add_le_add (add_le_add (ht n le_rfl (by omega)) (ht (2*n)
    (by omega) (by omega))) (ht (3*n) (by omega) le_rfl)).trans ?_)
  unfold K at *
  linarith only [hK]

def residual (a b : ℝ) (g : Fn) : Fn := fun p =>
  op a⁻¹ b⁻¹ g p ^ 2 + delta a b g p ^ 2 + mix a b g p ^ 2

lemma res_nn (a b : ℝ) (g : Fn) (p : Pt) : 0 ≤ residual a b g p := by
  unfold residual; positivity

set_option maxHeartbeats 800000 in
lemma local_sos {n : ℕ} (hn : 0 < n) (h : Tilt a b C r) (hr : (n:ℝ)⁻¹ ≤ r)
    {g : Fn} (hg : op a b g = 0) :
    ∑ p ∈ Q n, residual a b g p ≤
      30000000000*C^6*r^2*((n:ℝ)⁻¹)^2 * mass (36*n) g := by
  let f := plate (2*n) * g
  have hs : supported (6*(2*n)) f := by
    intro p hp
    have hh (k : ℕ) (hk : 0 < k) (hk' : k ≤ 3*(2*n)) : cut k p = 0 :=
      cut_support hk p (fun hx => hp (incQ (by omega) hx))
    simp only [f,Pi.mul_apply,plate,hh (2*n) (by omega) (by omega),
      hh (2*(2*n)) (by omega) (by omega),hh (3*(2*n)) (by omega) (by omega)]
    ring
  have h1 : (∑ p ∈ Q n, residual a b g p) ≤ ∑ p ∈ Q (6*(2*n)+1), residual a b f p := by
    have he (p : Pt) (hp : p ∈ Q n) : residual a b g p = residual a b f p := by
      have hf (x : Pt) (hx : x ∈ Q (2*n)) : f x = g x := by
        simp [f,plate_eq (by omega) hx]
      have htr (i j : ℤ) (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
          tr i j f p = tr i j g p :=
        hf _ (incQ (show n+1 ≤ 2*n by omega) (shift_mem hp i j (by simpa) (by simpa)))
      simp only [residual,op,delta,mix,hf p (incQ (by omega) hp),
        htr 1 0 (by norm_num) (by norm_num),htr (-1) 0 (by norm_num) (by norm_num),
        htr 0 1 (by norm_num) (by norm_num),htr 0 (-1) (by norm_num) (by norm_num),
        htr 1 1 (by norm_num) (by norm_num)]
    rw [sum_congr rfl he]
    exact sum_le_sum_of_subset_of_nonneg (incQ (by omega)) (fun _ _ _ => res_nn ..)
  have hc := h.a1.trans h.ac
  have hc' : 0 ≤ C := by linarith
  have ha : 0 < a := by linarith [h.a1]
  have hb : 0 < b := by linarith [h.b1]
  have hab : a*b ≤ C^2 := by
    rw [sq]; exact mul_le_mul h.ac (h.ba.trans h.ac) hb.le hc'
  have h2 : (∑ p ∈ Q (6*(2*n)+1), residual a b f p) ≤
      3*C^2*mass (6*(2*n)+1) (op a b f) := by
    let N := 6*(2*n)+1
    obtain ⟨he,he'⟩ := sos ha hb hs
    have hd := mass_nn N (delta a b f)
    have hm := mass_nn N (mix a b f)
    have ho := mass_nn N (op a b f)
    have hy : mass N (mix a b f) ≤ C^2*mass N (op a b f) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hab ho)
      rw [he,mul_add,← mul_assoc (a*b),mul_inv_cancel₀ (by positivity),one_mul]
      exact le_add_of_nonneg_left (by positivity)
    have hx : mass N (delta a b f) ≤ mass N (op a b f) := by
      rw [he]; exact le_add_of_nonneg_right (by positivity)
    simp only [residual,sum_add_distrib,← mass_eq,← he']
    change mass N _ + mass N _ + mass N _ ≤ 3*C^2*mass N _
    linarith only [hx,hy,le_mul_of_one_le_left ho (one_le_pow₀ hc (n := 2))]
  refine (h1.trans h2).trans ?_
  have hi : (↑(2*n : ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (show n ≤ 2*n by omega) : (n:ℝ) ≤ ((2*n:ℕ):ℝ))
  refine (mul_le_mul_of_nonneg_left (plate_est (by omega) h (hi.trans hr) hg)
    (by positivity : 0 ≤ 3*C^2)).trans ?_
  rw [show 18*(2*n) = 36*n by omega]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 2)
    (show 0 ≤ 30000000000*C^6*r^2*mass (36*n) g by
      have := mass_nn (36*n) g; positivity)
  linarith only [he]

end Energy

-- 用相邻两个格点构造振幅。理想的平移保持振幅，实际的误差由上面的平方和控制。
section Transport
variable {a b C r : ℝ}

def ch (a : ℝ) := (a+a⁻¹)/2
def cy (a b : ℝ) := (2-ch a*(ch a-ch b))/(ch a+ch b)
def cx (a b : ℝ) := cy a b + (ch a-ch b)
def drift (a b : ℝ) := (b-b⁻¹)/(a-a⁻¹)
def mid (a b : ℝ) := (a*b+1)/(a+b)

lemma ch_bound {a : ℝ} (ha : 1 ≤ a) : 1 ≤ ch a ∧ ch a ≤ a := by
  have hp : 0 < a := by linarith
  have h : ch a - 1 = (a-1)^2/(2*a) := by unfold ch; field_simp; ring
  exact ⟨sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ (a-1)^2/(2*a))),
    by unfold ch; linarith [inv_le_one_of_one_le₀ ha]⟩

lemma ch_order {a b : ℝ} (hb : 1 ≤ b) (h : b ≤ a) : ch b ≤ ch a := by
  have hb' : 0 < b := by linarith
  have ha' := hb'.trans_le h
  have h1 : ch a - ch b = (a-b)*(a*b-1)/(2*a*b) := by unfold ch; field_simp; ring
  have h2 := one_le_mul_of_one_le_of_one_le (hb.trans h) hb
  apply sub_nonneg.mp; rw [h1]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)) (by positivity)

set_option maxHeartbeats 800000 in
lemma freq_bounds (h : Tilt a b C (a-1)) :
    (a-1)^2 ≤ 2*C^2*(1-cy a b) ∧ 1-cy a b ≤ (a-1)^2 ∧
    0 ≤ 1-cy a b ∧ 1 ≤ mid a b ∧ mid a b ≤ a := by
  obtain ⟨ha,hb,hba,hc,_⟩ := h
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨h1,h2⟩ := ch_bound ha
  obtain ⟨h3,h4⟩ := ch_bound hb
  have h5 := ch_order hb hba
  have hs : 0 < ch a + ch b := by linarith
  have he : 1-cy a b = (a-1)^2*(ch a-ch b+2)/(2*a*(ch a+ch b)) := by
    have hh : ch a - 1 = (a-1)^2/(2*a) := by unfold ch; field_simp; ring
    unfold cy
    rw [show (a-1)^2*(ch a-ch b+2)/(2*a*(ch a+ch b)) =
      ((a-1)^2/(2*a))*(ch a-ch b+2)/(ch a+ch b) by field_simp, ← hh]
    field_simp; ring
  rw [he]
  have h6 : 0 < ch a-ch b+2 := by linarith
  have h7 : ch a+ch b ≤ 2*C := by linarith
  have h8 := mul_le_mul hc h7 hs.le (by linarith)
  have h9 := mul_le_mul ha (by linarith : ch a-ch b+2 ≤ ch a+ch b) h6.le ha'.le
  refine ⟨?_,?_,by positivity,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have he' : 2*a*(ch a+ch b) ≤ 2*C^2*(ch a-ch b+2) := by
      nlinarith only [h8,mul_le_mul_of_nonneg_left (show 2 ≤ ch a-ch b+2 by linarith)
        (sq_nonneg C)]
    linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg (a-1))]
  · rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_pos ha' hs]) (sq_nonneg _)
  · unfold mid; rw [le_div_iff₀ (by positivity)]; nlinarith
  · unfold mid; rw [div_le_iff₀ (by positivity)]; nlinarith

set_option maxHeartbeats 5000000 in
lemma phase_ident (ha : 1 < a) (hb : 1 ≤ b) :
    (mid a b - cy a b) * drift a b = mid a b - cx a b ∧
    (mid a b - cy a b) * cx a b + mid a b * cy a b - 1 =
      drift a b * (1 - cy a b ^ 2) ∧
    cx a b ^ 2 + drift a b ^ 2 * (1-cy a b ^ 2) = 1 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have he : 0 < a-a⁻¹ := by linarith [inv_le_one_of_one_le₀ ha.le]
  have h2 : 0 < a^2-1 := by nlinarith
  have hd : drift a b = (b^2-1)*a/((a^2-1)*b) := by
    unfold drift
    rw [div_eq_iff he.ne']
    field_simp
  rw [hd]
  unfold cx mid cy ch
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def ey (a b : ℝ) (g : Fn) : Fn := fun p =>
  tr 0 1 g p + tr 0 (-1) g p - 2*cy a b*g p

def exy (a b : ℝ) (g : Fn) : Fn := fun p =>
  (a-a⁻¹)*(tr 1 0 g p - cx a b*g p) + (b-b⁻¹)*(tr 0 1 g p - cy a b*g p)

set_option maxHeartbeats 800000 in
lemma err_id (ha : 0 < a) (hb : 0 < b) (g : Fn) (p : Pt) :
    (ch a + ch b)*ey a b g p =
      (op a b g p + op a⁻¹ b⁻¹ g p)/2 - ch a * delta a b g p ∧
    exy a b g p = (op a b g p - op a⁻¹ b⁻¹ g p)/2 +
      (a-a⁻¹)/2 * delta a b g p + ((a-a⁻¹)+(b-b⁻¹))/2 * ey a b g p := by
  constructor
  · have he : (ch a + ch b) * cy a b = 2-ch a*(ch a-ch b) :=
      mul_div_cancel₀ _ (by unfold ch; positivity)
    simp only [ey,op,inv_inv,delta]
    unfold ch at *
    linear_combination -2 * g p * he
  · simp only [exy,op,cx,inv_inv,ey,delta,ch]
    ring

set_option maxHeartbeats 800000 in
lemma err_bounds (h : Tilt a b C r) {g : Fn} (hg : op a b g = 0) (p : Pt) :
    ey a b g p ^ 2 ≤ 4 * residual a b g p ∧
    exy a b g p ^ 2 ≤ 100*C^2*residual a b g p := by
  have hc := h.a1.trans h.ac
  obtain ⟨ha,hb,hba,haC,_⟩ := h
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have ht := (ch_bound ha).1
  have hu := (ch_bound hb).1
  obtain ⟨h1,h2⟩ := err_id ha' hb' g p
  rw [hg,Pi.zero_apply] at h1 h2
  have hpow {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (z : ℝ) :
      (x*z)^2 ≤ y^2*z^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (sq_nonneg _)
  have he : ey a b g p ^ 2 ≤ 4*residual a b g p := by
    have hh := sq5 0 (op a⁻¹ b⁻¹ g p/2) (-(ch a*delta a b g p)) 0 0
    have hh' : ((ch a+ch b)*ey a b g p)^2 ≤ (ch a+ch b)^2*(4*residual a b g p) := by
      rw [h1]; unfold residual
      have hl := sq_nonneg (op a⁻¹ b⁻¹ g p/2+ch a*delta a b g p)
      linarith only [hl,hpow (show (0:ℝ) ≤ 1 by norm_num) (by linarith : (1:ℝ) ≤ ch a+ch b)
        (op a⁻¹ b⁻¹ g p), hpow (by linarith) (by linarith : ch a ≤ ch a + ch b)
        (delta a b g p), sq_nonneg ((ch a+ch b)*mix a b g p),
        sq_nonneg ((ch a+ch b)*op a⁻¹ b⁻¹ g p),sq_nonneg ((ch a+ch b)*delta a b g p)]
    rw [mul_pow] at hh'
    exact le_of_mul_le_mul_left hh' (by have : 0 < ch a+ch b := by linarith
                                        positivity)
  refine ⟨he,?_⟩
  have h3 : 0 ≤ a-a⁻¹ := by linarith [inv_le_one_of_one_le₀ ha]
  have h4 : 0 ≤ b-b⁻¹ := by linarith [inv_le_one_of_one_le₀ hb]
  have h5 : a-a⁻¹ ≤ C := by linarith [inv_pos.mpr ha']
  have h6 : b-b⁻¹ ≤ C := by linarith [inv_pos.mpr hb']
  rw [h2]
  have hh := sq5 ((0-op a⁻¹ b⁻¹ g p)/2) ((a-a⁻¹)/2*delta a b g p)
    (((a-a⁻¹)+(b-b⁻¹))/2*ey a b g p) 0 0
  have hu1 := hpow (show (0:ℝ) ≤ 1 by norm_num) hc (op a⁻¹ b⁻¹ g p)
  have hu2 := hpow (by linarith) (by linarith : (a-a⁻¹)/2 ≤ C) (delta a b g p)
  have hu3 := hpow (by linarith) (by linarith : (a-a⁻¹+(b-b⁻¹))/2 ≤ C) (ey a b g p)
  have hu4 := mul_le_mul_of_nonneg_left he (sq_nonneg C)
  unfold residual at *
  linarith only [hh,hu1,hu2,hu3,hu4,sq_nonneg (C*op a⁻¹ b⁻¹ g p),
    sq_nonneg (C*delta a b g p),sq_nonneg (C*mix a b g p)]

def amp (c x y : ℝ) := √((y-c*x)^2+(1-c^2)*x^2)

lemma amp_sq {c : ℝ} (hc : 0 ≤ 1-c^2) (x y : ℝ) :
    amp c x y ^ 2 = (y-c*x)^2+(1-c^2)*x^2 := sq_sqrt (by positivity)

lemma amp_dist {c : ℝ} (hc : 0 ≤ 1-c^2) (x y u v : ℝ) :
    (amp c x y - amp c u v)^2 ≤ ((y-v)-c*(x-u))^2+(1-c^2)*(x-u)^2 := by
  have he : (y-c*x)*(v-c*u) + (1-c^2)*x*u ≤ amp c x y * amp c u v := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [mul_nonneg hc (sq_nonneg ((y-c*x)*u-(v-c*u)*x))]
  linarith only [he,amp_sq hc x y, amp_sq hc u v]

set_option maxHeartbeats 800000 in
lemma horiz_rotate (ha : 1 < a) (hb : 1 ≤ b) (x y : ℝ) :
    let u := cx a b*x - drift a b*(y-cy a b*x)
    amp (cy a b) u (mid a b*(u+y)-x) = amp (cy a b) x y := by
  obtain ⟨h1,h2,h3⟩ := phase_ident ha hb
  dsimp only
  unfold amp
  congr 1
  have he : mid a b*(cx a b*x - drift a b*(y-cy a b*x)+y)-x-
      cy a b*(cx a b*x - drift a b*(y-cy a b*x)) =
      cx a b*(y-cy a b*x) + drift a b*(1-cy a b^2)*x := by
    linear_combination -(y-cy a b*x)*h1+x*h2
  rw [he]
  linear_combination ((y-cy a b*x)^2+(1-cy a b^2)*x^2)*h3

def mag (a b : ℝ) (g : Fn) : Fn := fun p => amp (cy a b) (g p) (tr 0 1 g p)

set_option maxHeartbeats 800000 in
lemma mag_y (h : Tilt a b C (a-1)) (hc : 0 ≤ 1-cy a b^2) {g : Fn}
    (hg : op a b g = 0) (p : Pt) :
    diff 0 (-1) (mag a b g) p ^ 2 ≤ 4 * residual a b g p := by
  let x := g p
  let y := tr 0 1 g p
  let z := tr 0 (-1) g p
  have he : tr 0 (-1) (mag a b g) p = amp (cy a b) x (2*cy a b*x-z) := by
    have he' : tr 0 (-1) (mag a b g) p = amp (cy a b) z x := by
      simp [tr,mag,x,z,add_assoc]
    rw [he']
    unfold amp; congr 1; ring
  rw [diff, he, sub_sq_comm]
  refine (amp_dist hc x y x (2*cy a b*x-z)).trans ?_
  convert! (err_bounds h hg p).1 using 1
  unfold ey x y z; ring

set_option maxHeartbeats 800000 in
lemma mag_x (h : Tilt a b C (a-1)) (ha : 1 < a)
    (hc : 0 ≤ 1-cy a b^2) {g : Fn} (hg : op a b g = 0) (p : Pt) :
    diff 1 0 (mag a b g) p ^ 2 ≤ 2000*C^2*residual a b g p := by
  let x := g p
  let y := tr 0 1 g p
  let X := tr 1 0 g p
  let Y := tr 1 1 g p
  let u := cx a b*x - drift a b*(y-cy a b*x)
  let v := mid a b*(u+y)-x
  have hur : amp (cy a b) u v = mag a b g p := horiz_rotate ha h.b1 x y
  have hX : tr 1 0 (mag a b g) p = amp (cy a b) X Y := by
    simp [tr,mag,X,Y]
  rw [diff,hX,← hur]
  apply (amp_dist hc X Y u v).trans
  have hb := h.b1
  have hd : 0 < a-a⁻¹ := by linarith [inv_le_one_of_one_le₀ ha.le]
  have hab : 0 < a+b := by linarith
  have hz : (a-a⁻¹)*(X-u) = exy a b g p := by
    have hz : (a-a⁻¹)*drift a b = b-b⁻¹ := mul_div_cancel₀ _ hd.ne'
    unfold X u x y exy
    linear_combination (tr 0 1 g p - cy a b*g p)*hz
  have hw : Y-v-cy a b*(X-u) =
      (mid a b-cy a b)*(X-u) - mix a b g p/(a+b) := by
    unfold v X Y x y mix mid
    field_simp
    ring
  rw [hw]
  obtain ⟨_,hc1,hc2,hm1,hm2⟩ := freq_bounds h
  have hc3 : 1-cy a b ≤ 2 := by nlinarith
  have hmd : (mid a b-cy a b)^2 ≤ 6*(a-1)^2 := by
    nlinarith [sq_nonneg ((mid a b-1)-(1-cy a b)),
      mul_le_mul_of_nonneg_right hc3 hc2]
  have hq : 1-cy a b^2 ≤ 2*(a-1)^2 := by nlinarith [sq_nonneg (1-cy a b)]
  have hf : (a-1)^2 ≤ (a-a⁻¹)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [inv_le_one_of_one_le₀ ha.le]) _
  have hE : (a-1)^2*(X-u)^2 ≤ 100*C^2*residual a b g p := by
    refine (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans ?_
    rw [← mul_pow,hz]; exact (err_bounds h hg p).2
  have hM : (mix a b g p/(a+b))^2 ≤ C^2*residual a b g p := by
    rw [div_pow]
    refine (div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))).trans ?_
    have hl := le_mul_of_one_le_left (res_nn a b g p) (one_le_pow₀ (h.a1.trans h.ac) (n:=2))
    refine le_trans ?_ hl; unfold residual; exact le_add_of_nonneg_left (by positivity)
  linarith only [hE,hM,sq_nonneg ((mid a b-cy a b)*(X-u) + mix a b g p/(a+b)),
    mul_le_mul_of_nonneg_right hmd (sq_nonneg (X-u)),mul_le_mul_of_nonneg_right hq
      (sq_nonneg (X-u)),mul_nonneg (sq_nonneg C) (res_nn a b g p)]

end Transport

-- 将方框上的平方和估计限制到行列。分别沿两个坐标方向求差，得到振荡界。
section Lines

def seg (n : ℕ) := Icc (-(n:ℤ)) n

lemma mem_seg {n : ℕ} {i : ℤ} : i ∈ seg n ↔ |i| ≤ (n:ℤ) := by
  simp [seg,abs_le]

lemma card_seg (n : ℕ) : (seg n).card = 2*n+1 := by
  rw [seg,Int.card_Icc]; omega

set_option maxHeartbeats 800000 in
lemma jump_le {u : ℤ → ℝ} {n : ℕ} {i j : ℤ} (hi : i ∈ seg n) (hj : j ∈ seg n) :
    (u i - u j)^2 ≤ (|i-j|:ℤ) * ∑ k ∈ seg n, (u (k+1)-u k)^2 := by
  wlog h : j ≤ i generalizing i j
  · rw [sub_sq_comm,abs_sub_comm]; exact this hj hi (by omega)
  let m := (i-j).toNat
  have he : i = j+m := by unfold m; omega
  have ht := sum_range_sub (fun a : ℕ => u (j+a)) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← he,← add_assoc] at ht
  rw [← ht, abs_of_nonneg (by omega : 0 ≤ i-j)]
  have hc := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ))
    (fun k => u (j+k+1)-u (j+k))
  simp only [one_mul, one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hc
  refine hc.trans ?_
  rw [show i-j = (m:ℤ) by omega, Int.cast_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let f := fun k : ℕ => j+(k:ℤ)
  have hf : Function.Injective f := by intro a b; simp [f]
  have hs : (range m).image f ⊆ seg n := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    simp only [mem_seg,abs_le] at hi hj ⊢
    rw [mem_range] at ha; unfold f; omega
  have h0 := sum_le_sum_of_subset_of_nonneg (f := fun k => (u (k+1)-u k)^2)
    hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image hf.injOn] at h0
  exact h0

set_option maxHeartbeats 800000 in
lemma eval_line {u : ℤ → ℝ} {n : ℕ} {i : ℤ} (hi : i ∈ seg n) :
    (n:ℝ) * u i^2 ≤ 2*(∑ j ∈ seg n, u j^2) +
      4*(n:ℝ)^2*(∑ j ∈ seg n, (u (j+1)-u j)^2) := by
  let M := ∑ j ∈ seg n, (u (j+1)-u j)^2
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => sq_nonneg _)
  have ha (j : ℤ) (hj : j ∈ seg n) : u i^2 - 4*n*M ≤ 2*u j^2 := by
    have h0 : (↑|i-j|:ℝ) ≤ 2*n := by
      simp only [mem_seg,abs_le] at hi hj
      exact_mod_cast (by rw [abs_le];omega : |i-j| ≤ 2*(n:ℤ))
    have hl : (u i-u j)^2 ≤ 2*n*M :=
      (jump_le hi hj).trans (mul_le_mul_of_nonneg_right h0 hm)
    nlinarith only [hl,sq_nonneg (u i-2*u j)]
  have hs := sum_le_sum ha
  rw [sum_const,card_seg,nsmul_eq_mul, ← Finset.mul_sum] at hs
  push_cast at hs
  change _ ≤ _ + _ * M
  by_cases he : 0 ≤ u i^2 - 4*n*M
  · linarith only [hs,mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (not_le.mp he).le,show 0 ≤ ∑ j ∈ seg n, u j^2 from sum_nonneg fun _ _ => sq_nonneg _]

def atLine (d : Bool) (i j : ℤ) : Pt := if d then (i,-j) else (j,-i)
def inc (d : Bool) (u : Fn) := if d then diff 1 0 u else diff 0 (-1) u

lemma atLine_succ (d : Bool) (i j : ℤ) (u : Fn) :
    u (atLine d (i+1) j) - u (atLine d i j) = inc d u (atLine d i j) := by
  cases d <;> simp [atLine,inc,diff,tr,neg_add,add_comm]

set_option maxHeartbeats 800000 in
lemma sum_lines (n : ℕ) (u : Fn) (d : Bool) :
    (∑ i ∈ seg n, ∑ j ∈ seg n, u (atLine d i j)) = ∑ p ∈ Q n, u p := by
  rw [← sum_product']
  apply sum_bij (fun p _ => atLine d p.1 p.2)
  · rintro ⟨i,j⟩ hp
    cases d <;> simp [atLine,memQ,mem_seg] at hp ⊢ <;> tauto
  · rintro ⟨i,j⟩ _ ⟨x,y⟩ _ h
    cases d <;> simp [atLine] at * <;> tauto
  · rintro ⟨i,j⟩ hp
    rw [memQ] at hp
    cases d
    · exact ⟨(-j,i),by simp [mem_seg,hp],by simp [atLine]⟩
    · exact ⟨(i,-j),by simp [mem_seg,hp],by simp [atLine]⟩
  · intros; rfl

set_option maxHeartbeats 800000 in
lemma line_mass (n : ℕ) (u : Fn) (d : Bool) (j : ℤ) (hj : j ∈ seg n) :
    n * (∑ i ∈ seg n, u (atLine d i j)^2) ≤
      2 * mass n u + 4*(n:ℝ)^2 * mass n (inc (!d) u) := by
  have ha (i : ℤ) (_ : i ∈ seg n) :=
    eval_line (u := fun k => u (atLine (!d) k i)) hj
  have h := sum_le_sum ha
  simp only [atLine_succ,← Finset.mul_sum,sum_add_distrib] at h
  rw [mass_eq,mass_eq,← sum_lines n _ d, ← sum_lines n _ d]
  simpa only [show ∀ k i, atLine (!d) k i = atLine d i k by cases d <;> intros <;> rfl] using h

lemma allQ (n : ℕ) : (Q n).card = (2*n+1)^2 := by
  rw [show Q n = seg n ×ˢ seg n from rfl,card_product,card_seg,sq]

lemma mass_bound {n : ℕ} {g : Fn} {B : ℝ} (h : ∀ p ∈ Q n, |g p| ≤ B) :
    mass n g ≤ (2*(n:ℝ)+1)^2*B^2 := by
  rw [mass_eq]
  have hb (p : Pt) (hp : p ∈ Q n) : g p^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h p hp) 2
  simpa [allQ] using sum_le_sum hb

def line (n : ℕ) (d : Bool) (j : ℤ) (g : Fn) :=
  ∑ i ∈ seg n, g (atLine d i j)^2

lemma line_comp {g : Fn} {n : ℕ} {d : Bool} {j : ℤ} {K : ℝ}
    (hj : j ∈ seg n) (w : Fn) (h : ∀ p, g p ^ 2 ≤ K * w p ^ 2) (hK : 0 ≤ K) :
    n * line n d j g ≤ K * (2 * mass n w + 4*(n:ℝ)^2 * mass n (inc (!d) w)) := by
  have h1 := sum_le_sum (s := seg n) (fun i _ => h (atLine d i j))
  rw [← Finset.mul_sum] at h1
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (line_mass n w d j hj) hK

set_option maxHeartbeats 800000 in
lemma oscillation {n : ℕ} {u : Fn} {A : ℝ} (_hn : 0 < n) (_hA : 0 ≤ A)
    (h : ∀ d j, j ∈ seg n → n * line n d j (inc d u) ≤ A)
    {m : ℕ} (hm : m ≤ n) {p : Pt} (hp : p ∈ Q m) :
    n * (u p-u (0,0))^2 ≤ 4*m*A := by
  have ha (d : Bool) (j i : ℤ) (hj : j ∈ seg n) (hi : |i| ≤ (m:ℤ)) :
      n * (u (atLine d i j)-u (atLine d 0 j))^2 ≤ m*A := by
    have h1 := jump_le (u := fun k => u (atLine d k j))
      (mem_seg.mpr (by omega : |i| ≤ (n:ℤ))) (mem_seg.mpr (by simp : |(0:ℤ)| ≤ (n:ℤ)))
    simp only [sub_zero,atLine_succ] at h1
    apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)).trans
    rw [mul_left_comm]
    exact mul_le_mul (by exact_mod_cast hi) (h d j hj)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rcases p with ⟨x,y⟩
  rw [memQ] at hp
  have h1 := ha true (-y) x (mem_seg.mpr (by rw [abs_neg]; omega)) hp.1
  have h2 := ha false 0 (-y) (mem_seg.mpr (by simp)) (by simpa using hp.2)
  simp only [atLine,↓reduceIte,neg_neg,Bool.false_eq_true,neg_zero] at h1 h2
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (u (x,y)-2*u (0,y)+u (0,0)))]

lemma op_tr {a b : ℝ} (g : Fn) (x y : ℤ) (p : Pt) :
    op a b (tr x y g) p = op a b g (p.1+x,p.2+y) := by
  simp only [op,tr,add_zero]
  simp only [add_right_comm _ x (1 : ℤ),add_right_comm _ y (1 : ℤ),
    add_right_comm _ x (-1 : ℤ),add_right_comm _ y (-1 : ℤ)]

lemma op_lin {a b : ℝ} {g f : Fn} (c : ℝ) (hg : op a b g = 0) (hf : op a b f = 0) :
    op a b (fun p => c*g p + f p) = 0 := by
  funext p
  have h := congrFun hg p
  have h' := congrFun hf p
  simp only [op,tr,Pi.zero_apply] at *
  linear_combination c*h+h'

lemma op_shift {a b : ℝ} {g : Fn} (hg : op a b g = 0) (x y : ℤ) :
    op a b (tr x y g) = 0 := by
  funext p; rw [op_tr,hg]; rfl

lemma op_diff {a b : ℝ} {g : Fn} (hg : op a b g = 0) (x y : ℤ) :
    op a b (diff x y g) = 0 := by
  simpa only [diff,neg_one_mul,neg_add_eq_sub,sub_eq_add_neg,add_comm] using! op_lin (-1) hg (op_shift hg x y)

set_option maxHeartbeats 800000 in
lemma res_harm {a b : ℝ} {g : Fn} (hg : op a b g = 0) :
    op a b (op a⁻¹ b⁻¹ g) = 0 ∧ op a b (delta a b g) = 0 ∧ op a b (mix a b g) = 0 := by
  have h (A B D E F G : ℝ) :
      op a b (fun x => A*tr 1 0 g x + B*tr (-1) 0 g x + D*tr 0 1 g x +
        E*tr 0 (-1) g x + F*tr 1 1 g x + G*g x) = 0 := by
    funext p
    have h1 := congrFun (op_shift hg 1 0) p
    have h2 := congrFun (op_shift hg (-1) 0) p
    have h3 := congrFun (op_shift hg 0 1) p
    have h4 := congrFun (op_shift hg 0 (-1)) p
    have h5 := congrFun (op_shift hg 1 1) p
    have h6 := congrFun hg p
    simp only [op,tr,Pi.zero_apply] at *
    linear_combination A*h1+B*h2+D*h3+E*h4+F*h5+G*h6
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_mul,add_zero,neg_mul,← sub_eq_add_neg,op] using!
      h a⁻¹ a⁻¹⁻¹ b⁻¹ b⁻¹⁻¹ 0 (-4)
  · simpa only [zero_mul,add_zero,one_mul,neg_mul,← sub_eq_add_neg,delta] using!
      h 1 1 (-1) (-1) 0 (-(a+a⁻¹-b-b⁻¹))
  · have he : mix a b g = fun x => (a*b+1)*tr 1 0 g x+0*tr (-1) 0 g x+
        (a*b+1)*tr 0 1 g x+0*tr 0 (-1) g x+(-(a+b))*tr 1 1 g x+(-(a+b))*g x := by
      funext x; unfold mix; ring
    rw [he]; exact h ..

lemma inc_grad (n : ℕ) (d : Bool) (g : Fn) :
    mass n (inc d g) ≤ ∑ p ∈ Q n, grad g p := by
  rw [mass_eq]
  apply sum_le_sum
  intro p _
  cases d <;> simp only [inc,↓reduceIte,Bool.false_eq_true,grad] <;>
    linarith [sq_nonneg (diff 1 0 g p),sq_nonneg (diff (-1) 0 g p),
      sq_nonneg (diff 0 1 g p),sq_nonneg (diff 0 (-1) g p)]

lemma inc_plain {n : ℕ} (hn : 0 < n) {g : Fn} (hg : op 1 1 g = 0) (d : Bool) :
    mass n (inc d g) ≤ 900*((n:ℝ)⁻¹)^2 * mass (36*n) g := by
  have h : Tilt 1 1 1 (n:ℝ)⁻¹ := ⟨le_rfl,le_rfl,le_rfl,le_rfl,by simp⟩
  refine (inc_grad n d g).trans ((grad_est hn h le_rfl hg).trans ?_)
  simp only [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (mass_mono g (by omega : 2*n+1 ≤ 36*n)) (by positivity)

set_option maxHeartbeats 800000 in
lemma line_plain {n : ℕ} (hn : 0 < n) {g : Fn} (hg : op 1 1 g = 0)
    (d : Bool) {j : ℤ} (hj : j ∈ seg n) :
    n * line n d j g ≤ 4000 * mass (36*n) g := by
  apply (line_mass n g d j hj).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (mass_mono g
      (show n ≤ 36*n by omega)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (inc_plain hn hg (!d)) (by positivity))).trans
  have ht : (n:ℝ)^2*((n:ℝ)⁻¹)^2 = 1 := by field_simp
  linarith only [congrArg (fun x => x*mass (36*n) g) ht, mass_nn (36*n) g]

set_option maxHeartbeats 800000 in
lemma osc_plain {n m : ℕ} (hn : 0 < n) {g : Fn} (hg : op 1 1 g = 0)
    (hm : m ≤ n) {p : Pt} (hp : p ∈ Q m) {B : ℝ} (hb : ∀ x ∈ Q (1296*n), |g x| ≤ B) :
    n * (g p-g (0,0))^2 ≤ 10^15*m*B^2 := by
  have h1 : ∀ d j, j ∈ seg n → n * line n d j (inc d g) ≤ 10^14 * B^2 := by
    intro d j hj
    have h0 : op 1 1 (inc d g) = 0 := by
      cases d <;> simp only [inc,↓reduceIte,Bool.false_eq_true] <;> exact op_diff hg _ _
    refine (line_plain hn h0 d hj).trans ?_
    have ha := inc_plain (by omega : 0 < 36*n) hg d
    rw [show 36*(36*n)=1296*n by omega] at ha
    have hu := ha.trans (mul_le_mul_of_nonneg_left (mass_bound hb) (by positivity))
    apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4000)).trans
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
    have he : (1:ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    nlinarith
  refine (oscillation hn (by positivity) h1 hm hp).trans ?_
  linarith only [show 0 ≤ (m:ℝ)*B^2 by positivity]

structure Regular (a b C : ℝ) : Prop extends Tilt a b C (a-1) where
  ha : 1 < a
  ht : 1 ≤ C*(1+cy a b)

variable {a b C : ℝ}

set_option maxHeartbeats 800000 in
lemma Regular.coeff (h : Regular a b C) :
    0 ≤ 1-cy a b^2 ∧ (a-1)^2 ≤ 2*C^3*(1-cy a b^2) := by
  have hc := h.a1.trans h.ac
  have hc' : 0 < C := by linarith
  have ht := h.ht
  have hs : 0 ≤ 1+cy a b := by
    exact nonneg_of_mul_nonneg_right (zero_le_one.trans ht) hc'
  obtain ⟨he,_,hp,_⟩ := freq_bounds h.toTilt
  constructor
  · linarith only [mul_nonneg hp hs]
  · have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*C^2*(1-cy a b) by positivity)
    linarith only [hh,he]

lemma mag_dom (h : Regular a b C) (g : Fn) (p : Pt) :
    (a-1)^2*g p^2 ≤ 2*C^3*mag a b g p^2 := by
  have hc := h.a1.trans h.ac
  have hc0 : 0 < C := by linarith
  unfold mag
  rw [amp_sq h.coeff.1]
  linarith only [mul_le_mul_of_nonneg_right h.coeff.2 (sq_nonneg (g p)),
    mul_nonneg (pow_nonneg hc0.le 3) (sq_nonneg (tr 0 1 g p - cy a b*g p))]

set_option maxHeartbeats 800000 in
lemma mag_mass {n : ℕ} (hn : 0 < n) (h : Regular a b C)
    (hr : (n:ℝ)⁻¹ ≤ a-1) {g : Fn} (hg : op a b g = 0) :
    mass n (mag a b g) ≤ 1000*C^2*(a-1)^2*mass (2*n+1) g := by
  have hc := h.a1.trans h.ac
  have hl := (freq_bounds h.toTilt).2.1
  have he (p : Pt) : mag a b g p^2 ≤ grad g p + (a-1)^2*(g p^2 + tr 0 1 g p^2) := by
    have hh := (freq_bounds h.toTilt).2.2.1
    unfold mag
    rw [amp_sq h.coeff.1]
    unfold grad
    rw [show diff 0 1 g p = tr 0 1 g p - g p from rfl]
    linarith only [mul_nonneg hh (sq_nonneg (g p-tr 0 1 g p)),
      mul_le_mul_of_nonneg_right hl (add_nonneg (sq_nonneg (g p)) (sq_nonneg (tr 0 1 g p))),
      sq_nonneg (diff 1 0 g p),sq_nonneg (diff (-1) 0 g p),sq_nonneg (diff 0 (-1) g p)]
  rw [mass_eq]
  refine (sum_le_sum fun p _ => he p).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,← mass_eq,← mass_eq]
  have ht : mass n (tr 0 1 g) ≤ mass (2*n+1) g := by
    let f : Pt → Pt := fun p => (p.1+0,p.2+1)
    have hf : Function.Injective f := by
      rintro ⟨i,j⟩ ⟨x,y⟩ h; simpa [f] using h
    have hs : (Q n).image f ⊆ Q (2*n+1) := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact incQ (by omega : n+1 ≤ 2*n+1) (shift_mem hq _ _ (by norm_num) (by norm_num))
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => g p^2) hs (fun _ _ _ => sq_nonneg _)
    rw [sum_image hf.injOn] at hh
    rw [mass_eq,mass_eq]; exact hh
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mass_mono g (by omega : n ≤ 2*n+1)) ht) (sq_nonneg (a-1))
  have h0 := mass_nn (2*n+1) g
  have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=2))
    (mul_nonneg (sq_nonneg (a-1)) h0)
  linarith only [hh,hu, grad_est hn h.toTilt hr hg, mul_nonneg (sq_nonneg (a-1)) h0]

lemma inc_mag (h : Regular a b C) {g : Fn} (hg : op a b g = 0)
    (d : Bool) (p : Pt) : inc d (mag a b g) p ^ 2 ≤ 2000*C^2*residual a b g p := by
  cases d
  · apply (mag_y h.toTilt h.coeff.1 hg p).trans
    have hc := h.a1.trans h.ac
    exact mul_le_mul_of_nonneg_right (by nlinarith) (res_nn ..)
  · exact mag_x h.toTilt h.ha h.coeff.1 hg p

set_option maxHeartbeats 800000 in
lemma line_reg {n : ℕ} (hn : 0 < n) (h : Regular a b C)
    (hr : (n:ℝ)⁻¹ ≤ a-1) {g : Fn} (hg : op a b g = 0)
    (d : Bool) {j : ℤ} (hj : j ∈ seg n) :
    n * line n d j g ≤ 10^15*C^11 * mass (36*n) g := by
  have hc := h.a1.trans h.ac
  have hc0 : 0 < C := by linarith
  have hr0 : 0 < a-1 := sub_pos.mpr h.ha
  have hx : mass n (inc (!d) (mag a b g)) ≤
      2000*C^2*(30000000000*C^6*(a-1)^2*((n:ℝ)⁻¹)^2 * mass (36*n) g) := by
    rw [mass_eq]
    refine (sum_le_sum (fun p _ => inc_mag h hg (!d) p)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (local_sos hn h.toTilt hr hg) (by positivity)
  have hy := (mag_mass hn h hr hg).trans (mul_le_mul_of_nonneg_left
    (mass_mono g (by omega : 2*n+1 ≤ 36*n)) (by positivity))
  have hz (p : Pt) : g p^2 ≤ 2*C^3/(a-1)^2 * mag a b g p^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact mag_dom h g p
  refine (line_comp hj _ hz (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hx (by positivity))) (by positivity)).trans ?_
  have he : C^5 ≤ C^11 := pow_le_pow_right₀ hc (by norm_num)
  have hu := mul_le_mul_of_nonneg_right he (mass_nn (36*n) g)
  have ht : 0 ≤ C^11*mass (36*n) g := mul_nonneg (by positivity) (mass_nn _ _)
  calc
    _ = (4000*C^5+480000000000000*C^11)*mass (36*n) g := by field_simp; ring
    _ ≤ _ := by linarith only [hu,ht]

set_option maxHeartbeats 800000 in
lemma osc_mag {n m : ℕ} (hn : 0 < n) (h : Regular a b C)
    (hr : (n:ℝ)⁻¹ ≤ a-1) {g : Fn} (hg : op a b g = 0)
    (hm : m ≤ n) {p : Pt} (hp : p ∈ Q m) {B : ℝ} (hb : ∀ x ∈ Q (1296*n), |g x| ≤ B) :
    n * (mag a b g p-mag a b g (0,0))^2 ≤ 10^40*C^19*(a-1)^2*m*B^2 := by
  have hc := h.a1.trans h.ac
  have hc0 : 0 < C := by linarith
  have h1 (d j) (hj : j ∈ seg n) :
      n * line n d j (inc d (mag a b g)) ≤ 10^39*C^19*(a-1)^2*B^2 := by
    have ha := sum_le_sum (s := seg n) fun i _ => inc_mag h hg d (atLine d i j)
    rw [← Finset.mul_sum] at ha
    apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)).trans
    rw [mul_left_comm,show (∑ i ∈ seg n, residual a b g (atLine d i j)) =
        line n d j (op a⁻¹ b⁻¹ g) + line n d j (delta a b g) + line n d j (mix a b g)
      by simp only [residual,line,sum_add_distrib],mul_add (n:ℝ),mul_add (n:ℝ)]
    obtain ⟨ho,hd,hx⟩ := res_harm hg
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (line_reg hn h hr ho d hj) (line_reg hn h hr hd d hj))
      (line_reg hn h hr hx d hj)) (by positivity)).trans ?_
    rw [← mul_add,← mul_add,← show (∑ p ∈ Q (36*n), residual a b g p) =
        mass (36*n) (op a⁻¹ b⁻¹ g) + mass (36*n) (delta a b g) + mass (36*n) (mix a b g)
      by simp only [residual,mass_eq,sum_add_distrib]]
    have hi : (↑(36*n:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
        (by exact_mod_cast (show n ≤ 36*n by omega) : (n:ℝ) ≤ ((36*n:ℕ):ℝ))
    have hu := local_sos (by omega) h.toTilt (hi.trans hr) hg
    rw [show 36*(36*n) = 1296*n by omega] at hu
    have hv := hu.trans (mul_le_mul_of_nonneg_left (mass_bound hb) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ (10:ℝ)^15*C^11)) (by positivity)).trans ?_
    have he : (1:ℝ) ≤ n := by exact_mod_cast hn
    have ht : (2*((1296*n:ℕ):ℝ)+1)^2 ≤ (3000*(n:ℝ))^2 := by
      push_cast; gcongr; linarith
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (sq_nonneg B))
        (by positivity)) (by positivity)) (by positivity)).trans
    push_cast
    calc
      _ = (2000*10^15*30000000000*3000^2/36^2)*C^19*(a-1)^2*B^2 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  refine (oscillation hn (by positivity) h1 hm hp).trans ?_
  linarith only [show 0 ≤ C^19*(a-1)^2*m*B^2 by positivity]

end Lines

-- 当 cy 接近或低于 −1 时，用相邻两点之和的收缩估计控制交替变号序列的高阶差分。
section Critical
variable {a b C : ℝ}
def pairOp (g : Fn) : Fn := fun p => tr 0 1 g p + g p

lemma op_pair {g : Fn} (hg : op a b g = 0) : op a b (pairOp g) = 0 := by
  simpa only [one_mul] using! op_lin 1 (op_shift hg 0 1) hg

set_option maxHeartbeats 800000 in
lemma y_ibp {f : Fn} {n : ℕ} (hf : supported n f) (g : Fn) :
    (∑ p ∈ Q (n+1), f p * (tr 0 1 g p + tr 0 (-1) g p - 2*g p)) =
      ∑ p ∈ Q (n+1), (tr 0 1 f p + tr 0 (-1) f p - 2*f p) * g p := by
  have h1 := ip_adj hf g 0 1 (by norm_num) (by norm_num)
  have h2 := ip_adj hf g 0 (-1) (by norm_num) (by norm_num)
  unfold ip at h1 h2
  simp only [neg_neg, neg_zero] at h1 h2
  simp only [mul_sub,mul_add,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,h1,h2,
    mul_assoc,mul_left_comm (f _) (2:ℝ)]
  ring

set_option maxHeartbeats 800000 in
lemma crit_step {n : ℕ} (hn : 0 < n) (h : Tilt a b C (a-1))
    (hr : (n:ℝ)⁻¹ ≤ a-1) (hc : 1+cy a b ≤ (n:ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) :
    mass n (pairOp g) ≤ 10^15*C^8*(n:ℝ)⁻¹*mass (108*n) g := by
  let m := 2*n+1
  let w := cut n
  let v : Fn := fun x => g x^2
  have hC := h.a1.trans h.ac
  have hC' : 0 < C := by linarith
  have hn' : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hm : (m:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (show n ≤ m by unfold m; omega) : (n:ℝ) ≤ m)
  have h1 : mass n (pairOp g) ≤
      ∑ p ∈ Q m, (80*(n:ℝ)⁻¹ * g p^2 + 64*n * residual a b g p +
       w p*(tr 0 1 v p+tr 0 (-1) v p-2*v p)) := by
    rw [mass_eq]
    have hm' : Q n ⊆ Q m := incQ (by unfold m; omega)
    refine (sum_le_sum (s := Q n) (g := fun p => w p * pairOp g p^2) (fun p hp =>
      le_mul_of_one_le_left (sq_nonneg _) (cut_one hn hp))).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hm' (fun p _ _ =>
      mul_nonneg (cut_bounds _ _).1 (sq_nonneg _))).trans ?_
    apply sum_le_sum
    intro p _
    have h0 : pairOp g p^2 ≤ 4*(1+cy a b)*g p^2+2*g p*ey a b g p+
          (tr 0 1 v p+tr 0 (-1) v p-2*v p) := by
      simp only [pairOp,v,tr,ey]
      linarith only [sq_nonneg (g (p.1+0,p.2+ -1)+g p)]
    have ht : 2*g p*ey a b g p ≤ (n:ℝ)⁻¹*g p^2+n*(ey a b g p)^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
      rw [mul_add,← mul_assoc (n:ℝ) (n:ℝ)⁻¹,mul_inv_cancel₀ (by positivity)]
      nlinarith only [sq_nonneg (g p-n*ey a b g p)]
    have hs : pairOp g p^2 ≤ 5*(n:ℝ)⁻¹*g p^2 + 4*n*residual a b g p +
          (tr 0 1 v p+tr 0 (-1) v p-2*v p) := by
      linarith only [h0,ht,mul_le_mul_of_nonneg_right hc (sq_nonneg (g p)),
        mul_le_mul_of_nonneg_left (err_bounds h hg p).1 (Nat.cast_nonneg (α:=ℝ) n)]
    have hw : w p ≤ 16 := (cut_bounds n p).2
    have hn0 : 0 ≤ w p := (cut_bounds n p).1
    linarith only [mul_le_mul_of_nonneg_left hs hn0,
      mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)⁻¹*g p^2 by positivity),
      mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (res_nn a b g p))]
  have h2 : (∑ p ∈ Q m, w p*(tr 0 1 v p+tr 0 (-1) v p-2*v p)) ≤
      120*(n:ℝ)⁻¹*mass m g := by
    rw [y_ibp (cut_support hn),mass_eq, Finset.mul_sum]
    apply sum_le_sum; intro p hp
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (le_abs_self _).trans ((cut2 hn hp).2.2.2.2.2.trans
      (by nlinarith [show 0 ≤ (n:ℝ)⁻¹ by positivity]))
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← mass_eq] at h1
  have h3 := local_sos (by unfold m; omega : 0 < m) h (hm.trans hr) hg
  have he : 36*m ≤ 108*n := by unfold m; omega
  have h4 := mass_mono g he
  have h5 := mass_mono g (show m ≤ 108*n by omega)
  have h6 : (a-1)^2 ≤ C^2 := pow_le_pow_left₀ (by linarith [h.a1]) (by linarith [h.ac]) _
  have h7 := mass_nn (108*n) g
  have h8 := mass_nn (36*m) g
  have hz : (∑ p ∈ Q m, residual a b g p) ≤
      30000000000*C^6*C^2*((n:ℝ)⁻¹)^2*mass (108*n) g := by
    apply h3.trans; gcongr
  have hm0 : mass m g ≤ C^8*mass (108*n) g :=
    h5.trans (le_mul_of_one_le_left h7 (one_le_pow₀ hC))
  refine h1.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm0
    (by positivity : (0:ℝ) ≤ 80*(n:ℝ)⁻¹)) (mul_le_mul_of_nonneg_left hz (by positivity)))
    (h2.trans (mul_le_mul_of_nonneg_left hm0 (by positivity)))).trans ?_)
  calc
    _ = 1920000000200*C^8*(n:ℝ)⁻¹*mass (108*n) g := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma op_iter {g : Fn} (hg : op a b g = 0) (k : ℕ) :
    op a b (pairOp^[k] g) = 0 := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact op_pair ih

set_option maxHeartbeats 800000 in
lemma crit_iter {N : ℕ} (hN : 0 < N) (h : Tilt a b C (a-1))
    (hr : (N:ℝ)⁻¹ ≤ a-1) (hc : 1+cy a b ≤ ((108^4*N:ℕ):ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) (j : ℕ) (hj : j ≤ 4) (n : ℕ) (hn : N ≤ n)
    (hn' : 108^j*n ≤ 108^4*N) :
    mass n (pairOp^[j] g) ≤ (10^15*C^8*(N:ℝ)⁻¹)^j*mass (108^j*n) g := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_right_comm] at hn'
    have hn0 := hN.trans_le hn
    have h1 : (n:ℝ)⁻¹ ≤ (N:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < N)
        (by exact_mod_cast hn : (N:ℝ) ≤ n)
    have hn2 : n ≤ 108^4*N := (Nat.le_mul_of_pos_left n (by positivity : 0 < 108^j*108)).trans
      (by rwa [mul_right_comm])
    have h2 : ((108^4*N:ℕ):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
        (by exact_mod_cast hn2 : (n:ℝ) ≤ ((108^4*N:ℕ):ℝ))
    rw [Function.iterate_succ_apply']
    apply (crit_step hn0 h (h1.trans hr) (hc.trans h2) (op_iter hg j)).trans
    have he := ih (by omega) (108*n) (by omega) (by rw [mul_comm 108 n,← mul_assoc]; exact hn')
    rw [pow_succ' (10^15*C^8*(N:ℝ)⁻¹),pow_succ (108:ℕ),mul_assoc (108^j),
      mul_assoc (10^15*C^8*(N:ℝ)⁻¹)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) he (mass_nn _ _) (by positivity)

lemma iter_tr (g : Fn) (k : ℕ) (x y : ℤ) :
    pairOp^[k] (tr x y g) = tr x y (pairOp^[k] g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' pairOp k g]
    funext p
    simp only [pairOp,tr,add_zero,add_right_comm _ y (1:ℤ)]

set_option maxHeartbeats 800000 in
lemma crit_block {N : ℕ} (hN : 2 ≤ N)
    (hN' : (10^15*C^8)^4 * (300000000:ℝ)^2 ≤ exp (-800) * (N:ℝ)^2)
    (h : Tilt a b C (a-1)) (hc : 1+cy a b ≤ ((108^4*N:ℕ):ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p ∈ Q (108^4*N), |g p| ≤ B) :
    |pairOp^[4] g (0,0)| ≤ exp (-400) * B := by
  have hn : 0 < N := by omega
  have hr : (N:ℝ)⁻¹ ≤ a-1 := by
    have h1 : ((108^4*N:ℕ):ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 108^4*N))
    have h2 : (N:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    exact h2.trans (by nlinarith [h.a1,(freq_bounds h).2.1])
  have ht := crit_iter hn h hr hc hg 4 le_rfl N le_rfl le_rfl
  have hv := ht.trans (mul_le_mul_of_nonneg_left (mass_bound hb) (by positivity))
  rw [mass_eq] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (single_le_sum (f := fun p => pairOp^[4] g p ^ 2)
    (fun _ _ => sq_nonneg _) (memQ.mpr (by simp : |(0:ℤ)| ≤ N ∧ |(0:ℤ)| ≤ N))).trans
      (hv.trans ?_)
  have he : (2*((108^4*N:ℕ):ℝ)+1)^2 ≤ (300000000*(N:ℝ))^2 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    push_cast; gcongr; linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg B))
    (by positivity)).trans ?_
  rw [mul_pow (exp _),← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)* -400 = -800 by norm_num]
  calc
    _ = ((10^15*C^8)^4*(300000000:ℝ)^2/(N:ℝ)^2)*B^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hN') (sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma crit_many {N : ℕ} (hN : 2 ≤ N)
    (hN' : (10^15*C^8)^4 * (300000000:ℝ)^2 ≤ exp (-800) * (N:ℝ)^2)
    (h : Tilt a b C (a-1)) (hc : 1+cy a b ≤ ((108^4*N:ℕ):ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) {B : ℝ} (hB : 0 ≤ B) (j : ℕ) {x y : ℤ}
    (hb : ∀ p ∈ Q (108^4*N*j), |tr x y g p| ≤ B) :
    |pairOp^[4*j] g (x,y)| ≤ exp (-400*j) * B := by
  induction j generalizing x y with
  | zero =>
    simpa [tr] using hb (0,0) (memQ.mpr (by simp))
  | succ j ih =>
    have ht := crit_block hN hN' h hc (op_shift (op_iter hg (4*j)) x y)
      (mul_nonneg (exp_pos (-400*j)).le hB) (by
        rintro ⟨i,l⟩ hp
        rw [memQ] at hp
        apply ih (x:=i+x) (y:=l+y)
        rintro ⟨u,v⟩ hq
        rw [memQ] at hq
        simp only [tr]
        rw [← add_assoc,← add_assoc v]
        apply hb (u+i,v+l)
        rw [memQ,Nat.mul_succ]
        simp only [abs_le] at hp hq ⊢
        omega)
    rw [iter_tr] at ht
    rw [Nat.mul_succ,add_comm (4*j),Function.iterate_add_apply,Nat.cast_succ,
      show (-400:ℝ)*(j+1) = -400+ -400*j by ring,exp_add,mul_assoc]
    simpa only [tr,zero_add] using ht

lemma alt_dif (g : Fn) (x y : ℤ) (k : ℕ) (i : ℤ) :
    dif (fun j => alt j * g (x,y+j)) k i = (-1:ℝ)^k * alt i * pairOp^[k] g (x,y+i) := by
  induction k generalizing i with
  | zero => simp [dif]
  | succ k ih =>
    rw [dif,ih,ih,alt_next,Function.iterate_succ_apply',pow_succ]
    simp only [pairOp,tr,add_zero,add_assoc]; ring

set_option maxHeartbeats 800000 in
lemma crit_row {N : ℕ} (hN : 2 ≤ N)
    (hN' : (10^15*C^8)^4 * (300000000:ℝ)^2 ≤ exp (-800) * (N:ℝ)^2)
    (h : Tilt a b C (a-1)) (hc : 1+cy a b ≤ ((108^4*N:ℕ):ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) {j k : ℕ} (hk : 0 < k) (hj : k = 4*j)
    (hb : ∀ p ∈ Q ((108^4*N+10)*k), |g p| ≤ exp k)
    {t : Finset ℕ} (ht : t.card < k)
    {x : ℤ} (hx : |x| ≤ (k:ℤ))
    (hs : ∀ i : ℕ, i < 4*k → 0 < g (x,-4*k+i) → i ∈ t)
    {y : ℤ} (hy : |y| ≤ (k:ℤ)) : |g (x,y)| ≤ exp (-60*k) := by
  let f := fun i : ℤ => alt i * g (x,-4*k+i)
  have hd (i : ℕ) (hi : i ≤ 8*k) : |dif f k i| ≤ exp (-400*j)*exp k := by
    have he : |dif f k i| = |pairOp^[4*j] g (x,-4*k+i)| := by
      unfold f
      rw [alt_dif,abs_mul,abs_mul,abs_pow,abs_alt,abs_neg,abs_one,one_pow,one_mul,one_mul,hj]
    rw [he]
    apply crit_many hN hN' h hc hg (exp_pos _).le
    rintro ⟨u,v⟩ hp
    rw [memQ] at hp
    apply hb
    rw [memQ,add_mul]
    have hu := Nat.mul_le_mul_left (108^4*N) (show j ≤ k by omega)
    simp only [abs_le,Prod.fst,Prod.snd] at hp hx ⊢
    omega
  have hs' : k ≤ ((range (2*k)).filter fun i : ℕ => f (2*i)*f (2*i+1) ≤ 0).card := by
    apply pairs_count ht
    intro i hi h1
    simp only [f,alt_next] at h1
    by_contra! hh
    have h2 : g (x,-4*k+2*i) ≤ 0 := by
      by_contra! he
      exact hh.1 (hs (2*i) (by omega) (by simpa using he))
    have h3 : g (x,-4*k+(2*i+1)) ≤ 0 := by
      by_contra! he
      exact hh.2 (hs (2*i+1) (by omega) (by simpa using he))
    linarith only [h1, mul_nonneg (sq_nonneg (alt (2*i))) (mul_nonneg_of_nonpos_of_nonpos h2 h3)]
  have h0 := sign_bound hk (by positivity) hd hs' (y+4*k).toNat (by rw [abs_le] at hy; omega)
  have he : -4*(k:ℤ)+(↑(y+4*k).toNat:ℤ) = y := by rw [abs_le] at hy; omega
  unfold f at h0
  rw [abs_mul,abs_alt,one_mul,he,← exp_add,← exp_add] at h0
  exact h0.trans (exp_le_exp.mpr (by rw [hj];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]))

set_option maxHeartbeats 800000 in
lemma row_forward (h : Tilt a b C (a-1)) {g : Fn} (hg : op a b g = 0)
    {x y : ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h0 : |g (x,y)| ≤ B) (h1 : |g (x-1,y)| ≤ B)
    (h2 : |g (x,y+1)| ≤ B) (h3 : |g (x,y-1)| ≤ B) : |g (x+1,y)| ≤ 7*B := by
  have he := congrFun hg (x,y)
  simp only [op,tr,add_zero,← sub_eq_add_neg,Pi.zero_apply] at he
  obtain ⟨ha,hb,hba,_,_⟩ := h
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hx {c z : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hz : |z| ≤ B) :
      -(a*B) ≤ c*z ∧ c*z ≤ a*B :=
    abs_le.mp (by rw [abs_mul,abs_of_nonneg hc]; exact mul_le_mul hca hz (abs_nonneg _) ha'.le)
  have h1' := hx (inv_nonneg.mpr ha'.le) ((inv_le_one_of_one_le₀ ha).trans ha) h1
  have h2' := hx hb'.le hba h2
  have h3' := hx (inv_nonneg.mpr hb'.le) ((inv_le_one_of_one_le₀ hb).trans ha) h3
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ ha' <;>
    linarith only [he,h1',h2',h3',abs_le.mp h0,le_mul_of_one_le_left hB ha]

set_option maxHeartbeats 800000 in
lemma rows_to_origin (h : Tilt a b C (a-1)) {g : Fn} (hg : op a b g = 0)
    {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x y : ℤ, (x = -(k:ℤ) ∨ x = -k-1) → |y| ≤ (k:ℤ) → |g (x,y)| ≤ B) :
    |g (0,0)| ≤ 7^k*B := by
  have ht (l : ℕ) (x y : ℤ) (hx : x = -k+(l:ℤ) ∨ x = -k+(l:ℤ)-1)
      (hy : |y|+l ≤ (k:ℤ)) : |g (x,y)| ≤ 7^l * B := by
    induction l generalizing x y with
    | zero =>
      rw [pow_zero,one_mul]
      exact hs x y (by omega) (by omega)
    | succ l ih =>
      rw [pow_succ',mul_assoc]
      rcases hx with h1|h1
      · rw [show x=x-1+1 by omega]
        have hy1 : |y+1| ≤ |y|+1 := by simpa using abs_add_le y 1
        have hy2 : |y-1| ≤ |y|+1 := by simpa using abs_sub y 1
        exact row_forward h hg (by positivity)
          (ih _ _ (by omega) (by omega)) (ih _ _ (by omega) (by omega))
          (ih _ _ (by omega) (by omega)) (ih _ _ (by omega) (by omega))
      · exact (ih x y (by omega) (by omega)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact ht k 0 0 (by omega) (by simp)

set_option maxHeartbeats 800000 in
lemma critical {N : ℕ} (hN : 2 ≤ N)
    (hN' : (10^15*C^8)^4 * (300000000:ℝ)^2 ≤ exp (-800) * (N:ℝ)^2)
    (h : Tilt a b C (a-1)) (hc : 1+cy a b ≤ ((108^4*N:ℕ):ℝ)⁻¹)
    {g : Fn} (hg : op a b g = 0) (h0 : |g (0,0)| = 1)
    {j k : ℕ} (hk : 0 < k) (hj : k = 4*j)
    (hb : ∀ p ∈ Q ((108^4*N+10)*k), |g p| ≤ exp k) :
    k*k ≤ 2*(exc g (8*k)).card := by
  by_contra! hn
  let s := exc g (8*k)
  let t := s ∪ s.image (fun p => (p.1+1,p.2))
  let f := fun i l : ℕ => (-(i:ℤ),-4*(k:ℤ)+l)
  have ht : t.card < k*k :=
    (card_union_le _ _).trans_lt ((add_le_add (le_refl s.card) card_image_le).trans_lt
      (by change s.card+s.card < _; unfold s; omega))
  obtain ⟨i,hi,hi'⟩ := row_count (f:=f) hk ht (by
    intro a b c d h; simp [f] at h; omega)
  have he : |g (0,0)| ≤ 7^i * exp (-60*k) := by
    apply rows_to_origin h hg (exp_pos _).le
    intro x y hx hy
    apply crit_row hN hN' h hc hg hk hj hb hi' (by rw [abs_le]; omega) _
      (by rw [abs_le] at hy ⊢; omega)
    intro l hl hp
    have hm : (x,-4*(k:ℤ)+l) ∈ s := memExc.mpr
      ⟨by simp only [abs_le]; omega,hp⟩
    refine mem_filter.mpr ⟨mem_range.mpr hl,?_⟩
    rcases hx with rfl|rfl
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_image.mpr ⟨_,hm,by simp [f]⟩)
  rw [h0] at he
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7)
    (show (7:ℝ) ≤ exp 7 by linarith [add_one_le_exp 7]) i
  have ht' := he.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
  rw [← Real.exp_nat_mul,← exp_add,one_le_exp_iff] at ht'
  have : (i:ℝ) < k := by exact_mod_cast hi
  linarith [Nat.cast_nonneg (α := ℝ) i]

end Critical

-- 振幅下界先给出平方和下界。再用伴随方程控制带权平均，迫使正值点占据固定比例。
section Detection
variable {a b C : ℝ}

set_option maxHeartbeats 800000 in
lemma cut_rev {n : ℕ} (hn : 0 < n) (h : Tilt a b C (a-1))
    (hr : (n:ℝ)⁻¹ ≤ a-1) {p : Pt} (hp : p ∈ Q (2*n+1)) :
    |op a⁻¹ b⁻¹ (cut n) p - (a+a⁻¹+b+b⁻¹-4)*cut n p| ≤ 700*C*(a-1)*(n:ℝ)⁻¹ := by
  have he (x : Pt) : cut n (-x.1,-x.2) = cut n x := by
    simp [cut,neg_div]
  have hp' : (-p.1,-p.2) ∈ Q (2*n+1) := by
    rcases p with ⟨x,y⟩; simpa [memQ] using hp
  have ht := (cut_op hn h hr hp').1
  have hv : op a b (cut n) (-p.1,-p.2) = op a⁻¹ b⁻¹ (cut n) p := by
    have ht (i j : ℤ) :
        tr i j (cut n) (-p.1,-p.2) = tr (-i) (-j) (cut n) p := by
      simpa [tr,add_comm] using he (p.1+ -i,p.2+ -j)
    simp only [op,inv_inv,ht,neg_neg,neg_zero,he];ring
  rwa [hv,he] at ht

set_option maxHeartbeats 800000 in
lemma positive_mass {n : ℕ} (hn : 0 < n) (h : Tilt a b C (a-1))
    (hr : (n:ℝ)⁻¹ ≤ a-1) {g : Fn} (hg : op a b g = 0)
    (hb : ∀ p ∈ Q (2*n+1), |g p| ≤ 4) :
    (a-1)*n * mass n g ≤ 512*((a-1)*n)*(exc g (2*n+1)).card +
      12000*C^2*((Q (2*n+1)).card:ℝ) := by
  let d := a+a⁻¹+b+b⁻¹-4
  let w := cut n
  have ha := h.a1
  have hc := ha.trans h.ac
  have hC : 0 < C := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith [h.b1]
  have hr' : 0 < a-1 := lt_of_lt_of_le (by positivity) hr
  have he : (a-1)^2 ≤ d*C := by
    have h1 : (a-1)^2 / a ≤ d := by
      have ht := (ch_bound h.b1).1
      unfold ch at ht
      unfold d
      rw [show (a-1)^2/a = a+a⁻¹-2 by field_simp; ring]
      linarith
    have h2 := (div_le_iff₀ ha').mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left h.ac
      ((div_nonneg (sq_nonneg _) ha'.le).trans h1))
  have hd : 0 < d := pos_of_mul_pos_left ((sq_pos_of_pos hr').trans_le he) hC.le
  let E := 700*C*(a-1)*(n:ℝ)⁻¹
  have hu (p : Pt) (hp : p ∈ Q (2*n+1)) :
      d*(w p * g p^2) + 4*(op a⁻¹ b⁻¹ w p * g p) ≤
        (if 0 < g p then 512*d else 0) + 16*E := by
    have h1 : w p*(g p^2+4*g p) ≤ if 0 < g p then 512 else 0 := by
      have h2 := abs_le.mp (hb p hp)
      split
      · exact (mul_le_mul (cut_bounds n p).2 (show g p^2+4*g p ≤ 32 by nlinarith)
          (by nlinarith) (by norm_num)).trans (by norm_num)
      · exact mul_nonpos_of_nonneg_of_nonpos (cut_bounds n p).1 (by nlinarith)
    have h2 : (op a⁻¹ b⁻¹ w p-d*w p)*g p ≤ E*4 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (cut_rev hn h hr hp) (hb p hp) (abs_nonneg _) (by unfold E; positivity))
    by_cases ht : 0 < g p <;> simp only [ht, ↓reduceIte] at h1 ⊢
    all_goals linarith only [h2,mul_le_mul_of_nonneg_left h1 hd.le]
  have hs := sum_le_sum hu
  have hz := op_adj (cut_support hn) g a⁻¹ b⁻¹
  rw [inv_inv,inv_inv,hg,ip,ip] at hz
  change (∑ p ∈ Q (2*n+1), op a⁻¹ b⁻¹ w p*g p) = _ at hz
  simp only [Pi.zero_apply,mul_zero,sum_const_zero] at hz
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hz,mul_zero,add_zero,
    sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hm : mass n g ≤ ∑ p ∈ Q (2*n+1), cut n p*g p^2 := by
    rw [mass_eq]
    exact (sum_le_sum fun p hp => le_mul_of_one_le_left (sq_nonneg (g p))
      (cut_one hn hp)).trans (sum_le_sum_of_subset_of_nonneg (incQ (by omega : n ≤ 2*n+1))
        (fun p _ _ => mul_nonneg (cut_bounds _ _).1 (sq_nonneg _)))
  have hs' := (mul_le_mul_of_nonneg_left hm hd.le).trans hs
  change d*mass n g ≤ ((exc g (2*n+1)).card:ℝ)*(512*d) +
    ((Q (2*n+1)).card:ℝ)*(16*E) at hs'
  apply le_of_mul_le_mul_left _ hd
  have h1 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ (a-1)*(n:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left he
    (show 0 ≤ C*((Q (2*n+1)).card:ℝ) by positivity)
  have h3 : (a-1)*(n:ℝ) * (((Q (2*n+1)).card:ℝ)*(16*E)) =
      11200*C*((Q (2*n+1)).card:ℝ)*(a-1)^2 := by unfold E; field_simp; ring
  linarith only [h1,h2,h3,show 0 ≤ d*C^2*((Q (2*n+1)).card:ℝ) by positivity]

variable {D L : ℕ}

lemma largeC (hc : 1 ≤ C) (hd : 10^50*C^22 ≤ (D:ℝ)) (k : ℕ) (hk : k ≤ 22) :
    10^50*C^k ≤ (D:ℝ) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hk) (by positivity)).trans hd

lemma largeD (hc : 1 ≤ C) (hd : 10^50*C^22 ≤ (D:ℝ)) : 10000 ≤ D := by
  have hh := largeC hc hd 0 (by norm_num)
  rw [pow_zero,mul_one] at hh
  exact_mod_cast (show (10000:ℝ) ≤ D by linarith)

lemma invBound (hc : 1 ≤ C) (hd : 10^50*C^22 ≤ (D:ℝ))
    (hr : (D:ℝ) ≤ (a-1)*L) {n : ℕ} (hn : L ≤ n) (hn' : 0 < n) :
    (n:ℝ)⁻¹ ≤ a-1 := by
  have hh : (10000:ℝ) ≤ D := by exact_mod_cast largeD hc hd
  have ha : 0 < a-1 := pos_of_mul_pos_left (by linarith : 0 < (a-1)*L)
    (Nat.cast_nonneg _)
  rw [← one_div,div_le_iff₀ (by positivity)]
  exact le_trans (by linarith : 1 ≤ (a-1)*L)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) ha.le)

set_option maxHeartbeats 800000 in
lemma patch_amp (h : Regular a b C) (hl : 0 < L) (hd : 10^50*C^22 ≤ (D:ℝ))
    (hr : (D:ℝ) ≤ (a-1)*L) {g : Fn} (hg : op a b g = 0) (h0 : |g (0,0)| = 1)
    (hb : ∀ p ∈ Q (1296*(D*L)), |g p| ≤ 4) (p : Pt) (hp : p ∈ Q (200*L)) :
    (a-1)^2 ≤ 10*C^3 * mag a b g p^2 := by
  have hc := h.a1.trans h.ac
  have hc' : 0 < C := by linarith
  have hD := largeD hc hd
  have hD' : 0 < D := by omega
  have hl' : L ≤ D*L := Nat.le_mul_of_pos_left _ hD'
  have hn := hl.trans_le hl'
  have ht := osc_mag hn h (invBound hc hd hr hl' hn) hg
    (Nat.mul_le_mul_right L (by omega : 200 ≤ D)) hp hb
  have hz := mag_dom h g (0,0)
  rw [← sq_abs (g (0,0)),h0] at hz
  push_cast at ht
  have h1 : D * (mag a b g p-mag a b g (0,0))^2 ≤ 10^44*C^19*(a-1)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < L)
    linarith only [ht,show 0 ≤ C^19*(a-1)^2*L by positivity]
  have h2 : 10*C^3*(mag a b g p-mag a b g (0,0))^2 ≤ (a-1)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 10^49*C^19)
    linarith only [h1,mul_le_mul_of_nonneg_right hd
      (sq_nonneg (mag a b g p-mag a b g (0,0))),show 0 ≤ C^19*(a-1)^2 by positivity]
  linarith only [h2,hz,mul_nonneg (pow_nonneg hc'.le 3)
    (sq_nonneg (mag a b g (0,0)-2*mag a b g p)),sq_nonneg (a-1)]

set_option maxHeartbeats 800000 in
lemma patch_mass (h : Regular a b C) (hl : 0 < L) (hd : 10^50*C^22 ≤ (D:ℝ))
    (hr : (D:ℝ) ≤ (a-1)*L) {g : Fn} (hg : op a b g = 0) (h0 : |g (0,0)| = 1)
    (hb : ∀ p ∈ Q (1296*(D*L)), |g p| ≤ 4) (x y : ℤ) (hp : (x,y) ∈ Q (100*L)) :
    (L:ℝ)^2 ≤ 10000*C^5 * mass (2*L+1) (tr x y g) := by
  have hc := h.a1.trans h.ac
  have hc' : 0 < C := by linarith
  have hs (p : Pt) (hp' : p ∈ Q L) :
      (a-1)^2 ≤ 10*C^3*mag a b (tr x y g) p ^ 2 := by
    rw [memQ] at hp
    have ht := patch_amp h hl hd hr hg h0 hb (p.1+x,p.2+y) (by
      simpa [show 200*L = L+199*L by omega] using
        shift_mem (m:=199*L) hp' x y (by omega) (by omega))
    simpa only [mag,tr,add_zero,add_right_comm _ y (1:ℤ)] using ht
  have ht := sum_le_sum hs
  rw [sum_const,allQ,nsmul_eq_mul,← Finset.mul_sum,← mass_eq] at ht
  push_cast at ht
  have hm := mag_mass hl h (invBound hc hd hr le_rfl hl) (op_shift hg x y)
  have hr' := sub_pos.mpr h.ha
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr')
  linarith only [ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ 10*C^3 by positivity),
    mul_le_mul_of_nonneg_right (show (L:ℝ)^2 ≤ (2*L+1)^2 by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) L])
      (sq_nonneg (a-1))]

def Wide (D L : ℕ) (g : Fn) : Prop :=
  (L:ℝ)^2 ≤ D*((exc g (8*L)).card:ℝ) ∧
  ∀ x y : ℤ, (x,y) ∈ Q (100*L) → ∃ i j : ℤ, (i,j) ∈ Q (4*L) ∧
    1 ≤ D*|g (i+x,j+y)|

lemma exc_mono (g : Fn) {n m : ℕ} (h : n ≤ m) :
    (exc g n).card ≤ (exc g m).card :=
  card_le_card fun _ hp => mem_filter.mpr ⟨incQ h (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

set_option maxHeartbeats 800000 in
lemma wide_reg (h : Regular a b C) (hl : 0 < L) (hd : 10^50*C^22 ≤ (D:ℝ))
    (hr : (D:ℝ) ≤ (a-1)*L) {g : Fn} (hg : op a b g = 0) (h0 : |g (0,0)| = 1)
    (hb : ∀ p ∈ Q (1296*(D*L)), |g p| ≤ 4) : Wide D L g := by
  have hc := h.a1.trans h.ac
  have hc' : 0 < C := by linarith
  have hD := largeD hc hd
  have hD' : (10000:ℝ) ≤ D := by exact_mod_cast hD
  have hr' := sub_pos.mpr h.ha
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h5 : 10^10*C^5 ≤ (D:ℝ) := by
    linarith only [largeC hc hd 5 (by norm_num),show 0 ≤ C^5 by positivity]
  have h7 : 10^12*C^7 ≤ (a-1)*L := by
    linarith only [largeC hc hd 7 (by norm_num),hr,show 0 ≤ C^7 by positivity]
  constructor
  · have hs := patch_mass h hl hd hr hg h0 hb 0 0 (memQ.mpr (by simp))
    have he : tr 0 0 g = g := by funext p; simp [tr]
    rw [he] at hs
    have hx := hs.trans (mul_le_mul_of_nonneg_left
      (mass_mono g (show 2*L+1 ≤ 3*L by omega)) (by positivity))
    have hy := positive_mass (show 0 < 3*L by omega) h.toTilt
      (invBound hc hd hr (by omega) (by omega)) hg (fun p hp =>
        hb p (incQ (by have := Nat.le_mul_of_pos_left L (by omega : 0 < D); omega) hp))
    rw [allQ] at hy
    push_cast at hy
    let e := ((exc g (8*L)).card:ℝ)
    have hm : ((exc g (2*(3*L)+1)).card:ℝ) ≤ e := by
      unfold e; exact_mod_cast exc_mono g (show 2*(3*L)+1 ≤ 8*L by omega)
    have ht : (2*(2*(3*(L:ℝ))+1)+1)^2 ≤ 225*(L:ℝ)^2 := by nlinarith
    have hu : 3*(a-1)*L*mass (3*L) g ≤ 1536*(a-1)*L*e + 2700000*C^2*L^2 := by
      linarith only [hy,mul_le_mul_of_nonneg_left ht (sq_nonneg C),
        mul_le_mul_of_nonneg_left hm (show 0 ≤ (a-1)*L by positivity)]
    have hE : 0 ≤ e := Nat.cast_nonneg _
    apply le_of_mul_le_mul_left _ (show 0 < (a-1)*L by positivity)
    change _ ≤ _ * (D*e)
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 3*(a-1)*L by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 10000*C^5 by positivity),
      mul_le_mul_of_nonneg_right h5 (show 0 ≤ (a-1)*L*e by positivity),
      mul_le_mul_of_nonneg_right h7 (sq_nonneg (L:ℝ)),show 0 ≤ C^7*L^2 by positivity,
      show 0 ≤ C^5*(a-1)*L*e by positivity,show 0 ≤ (a-1)*L^3 by positivity]
  · intro x y hp
    by_contra! hw
    have hs := patch_mass h hl hd hr hg h0 hb x y hp
    have hdp : (0:ℝ) < D := by linarith
    have ht : ∀ p ∈ Q (2*L+1), |tr x y g p| ≤ (D:ℝ)⁻¹ := by
      rintro ⟨i,j⟩ hij
      rw [← one_div,le_div_iff₀ hdp,mul_comm]
      exact (hw i j (incQ (by omega) hij)).le
    have hu := mass_bound ht
    push_cast at hu
    have hv : (2*(2*(L:ℝ)+1)+1)^2 ≤ 49*L^2 := by nlinarith
    have hh := hs.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))) (by positivity))
    have hh' : (L:ℝ)^2*(D:ℝ)^2 ≤ 490000*C^5*L^2 := by
      exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (D:ℝ))).trans
          (le_of_eq (show 10000*C^5*(49*L^2*((D:ℝ)⁻¹)^2)*D^2 = 490000*C^5*L^2 by
            field_simp; ring))
    have ht' : 490000*C^5 < (D:ℝ)^2 := by nlinarith [show 0 < C^5 by positivity]
    exact (not_lt.mpr hh') (by simpa only [mul_comm ((L:ℝ)^2)] using mul_lt_mul_of_pos_right ht' (show 0 < (L:ℝ)^2 by positivity))

end Detection

-- 交换坐标和反射保持格点数，从而可以只处理 0 ≤ q ≤ p。
section Rotation
variable {D L k T : ℕ} {p q : ℝ} {g : Fn}

structure AtContact (D L k T : ℕ) (P p q : ℝ) (g : Fn) : Prop where
  eq : op (exp p) (exp q) g = 0
  norm : |g (0,0)| = 1
  small : ∀ x ∈ Q (1296*(D*L)), |g x| ≤ 4
  large : ∀ x ∈ Q (T*k), |g x| ≤ exp k
  left : |p| ≤ P
  right : |q| ≤ P
  high : (D:ℝ) ≤ |p| * L ∨ (D:ℝ) ≤ |q| * L

def detected (D L k : ℕ) (g : Fn) : Prop :=
  Wide D L g ∨ k*k ≤ 2*(exc g (8*k)).card

variable {P : ℝ}

set_option maxHeartbeats 800000 in
lemma contactX (h : AtContact D L k T P p q g) :
    AtContact D L k T P (-p) q (flipX g) := by
  refine ⟨?_,by simpa [flipX] using h.norm,?_,?_,by simpa using h.left,h.right,by simpa using h.high⟩
  · funext z
    rcases z with ⟨x,y⟩
    have he := congrFun h.eq ((-x),y)
    simp only [op,tr,flipX,exp_neg,inv_inv,add_zero,neg_add,neg_neg,Pi.zero_apply] at he ⊢
    linarith only [he]
  · rintro ⟨x,y⟩ hz
    exact h.small ((-x),y) (by simpa [memQ,and_comm] using hz)
  · rintro ⟨x,y⟩ hz
    exact h.large ((-x),y) (by simpa [memQ,and_comm] using hz)

lemma detectX (h : detected D L k (flipX g)) : detected D L k g := by
  rcases h with ⟨hc,hw⟩|hc
  · left
    refine ⟨hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (countX g _))
      (Nat.cast_nonneg _)),?_⟩
    intro x y hp
    obtain ⟨i,j,ht,he⟩ := hw (-x) y (by simpa [memQ,and_comm] using hp)
    exact ⟨(-i),j,by simpa [memQ,and_comm] using ht,by simpa [flipX,neg_add,add_comm] using he⟩
  · exact Or.inr (hc.trans (Nat.mul_le_mul_left _ (countX g _)))

set_option maxHeartbeats 800000 in
lemma contactY (h : AtContact D L k T P p q g) :
    AtContact D L k T P p (-q) (flipY g) := by
  refine ⟨?_,by simpa [flipY] using h.norm,?_,?_,h.left,by simpa using h.right,by simpa using h.high⟩
  · funext z
    rcases z with ⟨x,y⟩
    have he := congrFun h.eq (x,(-y))
    simp only [op,tr,flipY,exp_neg,inv_inv,add_zero,neg_add,neg_neg,Pi.zero_apply] at he ⊢
    linarith only [he]
  · rintro ⟨x,y⟩ hz
    exact h.small (x,(-y)) (by simpa [memQ,and_comm] using hz)
  · rintro ⟨x,y⟩ hz
    exact h.large (x,(-y)) (by simpa [memQ,and_comm] using hz)

lemma detectY (h : detected D L k (flipY g)) : detected D L k g := by
  rcases h with ⟨hc,hw⟩|hc
  · left
    refine ⟨hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (countY g _))
      (Nat.cast_nonneg _)),?_⟩
    intro x y hp
    obtain ⟨i,j,ht,he⟩ := hw x (-y) (by simpa [memQ,and_comm] using hp)
    exact ⟨i,(-j),by simpa [memQ,and_comm] using ht,by simpa [flipY,neg_add,add_comm] using he⟩
  · exact Or.inr (hc.trans (Nat.mul_le_mul_left _ (countY g _)))

set_option maxHeartbeats 800000 in
lemma contactD (h : AtContact D L k T P p q g) :
    AtContact D L k T P q p (flipD g) := by
  refine ⟨?_,by simpa [flipD] using h.norm,?_,?_,h.right,h.left,h.high.symm⟩
  · funext z
    rcases z with ⟨x,y⟩
    have he := congrFun h.eq (y,x)
    simp only [op,tr,flipD,exp_neg,inv_inv,add_zero,neg_add,neg_neg,Pi.zero_apply] at he ⊢
    linarith only [he]
  · rintro ⟨x,y⟩ hz
    exact h.small (y,x) (by simpa [memQ,and_comm] using hz)
  · rintro ⟨x,y⟩ hz
    exact h.large (y,x) (by simpa [memQ,and_comm] using hz)

lemma detectD (h : detected D L k (flipD g)) : detected D L k g := by
  rcases h with ⟨hc,hw⟩|hc
  · left
    refine ⟨hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (countD g _))
      (Nat.cast_nonneg _)),?_⟩
    intro x y hp
    obtain ⟨i,j,ht,he⟩ := hw y x (by simpa [memQ,and_comm] using hp)
    exact ⟨j,i,by simpa [memQ,and_comm] using ht,by simpa [flipD,neg_add,add_comm] using he⟩
  · exact Or.inr (hc.trans (Nat.mul_le_mul_left _ (countD g _)))

set_option maxHeartbeats 800000 in
lemma detect_reduce (h : AtContact D L k T P p q g)
    (hd : ∀ p q g, 0 ≤ q → q ≤ p → AtContact D L k T P p q g → detected D L k g) :
    detected D L k g := by
  have h1 {p q : ℝ} {g : Fn} (h : AtContact D L k T P p q g)
      (hp : 0 ≤ p) (hq : 0 ≤ q) : detected D L k g := by
    rcases le_total p q with he|he
    · exact detectD (hd _ _ _ hp he (contactD h))
    exact hd _ _ _ hq he h
  have h2 {p q : ℝ} {g : Fn} (h : AtContact D L k T P p q g)
      (hp : 0 ≤ p) : detected D L k g := by
    rcases le_total 0 q with hq|hq
    · exact h1 h hp hq
    exact detectY (h1 (contactY h) hp (by linarith))
  rcases le_total 0 p with hp|hp
  · exact h2 h hp
  exact detectX (h2 (contactX h) (by linarith))

set_option maxHeartbeats 800000 in
lemma detector (P : ℝ) (hP : 1 ≤ P) :
    ∃ D T : ℕ, 10000 ≤ D ∧ 1 ≤ T ∧
      ∀ (L j : ℕ), 0 < L → 0 < j → ∀ (p q : ℝ) (g : Fn),
        AtContact D L (4*j) T P p q g → detected D L (4*j) g := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 + (10^15*(exp P)^8)^4 * (300000000:ℝ)^2 / exp (-800))
  have hh : 0 ≤ (10^15*(exp P)^8)^4 * (300000000:ℝ)^2 / exp (-800) := by positivity
  have hn : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  have hn' : (10^15*(exp P)^8)^4 * (300000000:ℝ)^2 ≤ exp (-800) * (N:ℝ)^2 := by
    rw [mul_comm (exp _),← div_le_iff₀ (exp_pos _)]
    nlinarith [show (2:ℝ) ≤ N by exact_mod_cast hn]
  let C := exp P + ((108^4*N:ℕ):ℝ)
  have hC : exp P ≤ C := le_add_of_nonneg_right (by positivity)
  have hc := (one_le_exp (by linarith : 0 ≤ P)).trans hC
  obtain ⟨D,hD⟩ := exists_nat_gt (10^50*C^22)
  have hd := largeD hc hD.le
  refine ⟨D,108^4*N+10,hd,by omega,?_⟩
  intro L j hl hj p q g h
  apply detect_reduce h
  clear h p q g
  intro p q g hq hp h
  have he : exp q ≤ exp p := exp_le_exp.mpr hp
  have ha := one_le_exp hq
  have hb := ha.trans he
  have hpc : exp p ≤ exp P := exp_le_exp.mpr ((le_abs_self _).trans h.left)
  have ht : Tilt (exp p) (exp q) (exp P) (exp p - 1) := ⟨hb, ha, he,hpc,le_rfl⟩
  have hg : (D:ℝ) ≤ (exp p-1)*L := by
    have hhi := h.high
    rw [abs_of_nonneg (hq.trans hp),abs_of_nonneg hq] at hhi
    refine le_trans (b:=p*L) ?_ (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp p]) (Nat.cast_nonneg _))
    exact hhi.elim id (fun he => he.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))
  by_cases hy : 1+cy (exp p) (exp q) ≤ ((108^4*N:ℕ):ℝ)⁻¹
  · exact Or.inr (critical hn hn' ht hy h.eq h.norm (by omega : 0 < 4*j) rfl h.large)
  have hpa : 1 < exp p := by
    have hd' : (10000:ℝ) ≤ D := by exact_mod_cast hd
    exact sub_pos.mp (pos_of_mul_pos_left (show 0 < (exp p-1)*L by linarith) (Nat.cast_nonneg _))
  have hq' : 1 ≤ C*(1+cy (exp p) (exp q)) := by
    have hm : 0 < ((108^4*N:ℕ):ℝ) := by
      have : 0 < N := by omega
      positivity
    have hv : ((108^4*N:ℕ):ℝ) ≤ C := le_add_of_nonneg_left (exp_pos _).le
    have hi := (inv_lt_iff_one_lt_mul₀ hm).mp (lt_of_not_ge hy)
    rw [mul_comm (1+cy _ _)] at hi
    exact hi.le.trans (mul_le_mul_of_nonneg_right hv
      ((inv_pos.mpr hm).le.trans (lt_of_not_ge hy).le))
  exact Or.inl (wide_reg ⟨⟨hb,ha,he,hpc.trans hC,le_rfl⟩,hpa,hq'⟩ hl hD.le hg h.eq h.norm h.small)

end Rotation

-- 使 |u(y)| exp(−s |y−c|²) 最大的 y 是接触点。比较两处的上界以控制计数重数。
section Geometry
variable {u : Fn} {R L D k T : ℕ} {s t : ℝ} {c y : Pt}

def xx (x : Pt) := (x.1:ℝ)
def yy (x : Pt) := (x.2:ℝ)
def rad (x : Pt) := xx x ^ 2 + yy x ^ 2
def dot (x y : Pt) := xx x * xx y + yy x * yy y

lemma box (x : Pt) (n : ℕ) : x ∈ Q n ↔ |xx x| ≤ n ∧ |yy x| ≤ n := by
  rcases x with ⟨i,j⟩; rw [memQ]; unfold xx yy; dsimp; norm_cast

lemma box_add {m n : ℕ} {x y : Pt} (hx : x ∈ Q m) (hy : y ∈ Q n) :
    x+y ∈ Q (m+n) := by
  rw [box] at *
  simp only [xx,yy,Prod.fst_add,Prod.snd_add,Int.cast_add,Nat.cast_add] at *
  exact ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
    (abs_add_le _ _).trans (add_le_add hx.2 hy.2)⟩

lemma box_sub {m n : ℕ} {x y : Pt} (hx : x ∈ Q m) (hy : y ∈ Q n) :
    x-y ∈ Q (m+n) := by
  rw [sub_eq_add_neg]
  exact box_add hx (by simpa [box,xx,yy] using hy)

lemma box_sq {x : Pt} {n : ℕ} (hx : x ∈ Q n) : rad x ≤ 2*(n:ℝ)^2 := by
  rw [box] at hx
  unfold rad
  have ha := pow_le_pow_left₀ (abs_nonneg _) hx.1 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
  rw [sq_abs] at ha hb
  linarith

lemma outside_sq {x : Pt} {n : ℕ} (hx : x ∉ Q n) : (n:ℝ)^2 < rad x := by
  rw [box] at hx
  unfold rad
  push Not at hx
  by_cases he : |xx x| ≤ n
  · have hh := pow_lt_pow_left₀ (hx he) (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hh; nlinarith [sq_nonneg (xx x)]
  have hh := pow_lt_pow_left₀ (lt_of_not_ge he) (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hh; nlinarith [sq_nonneg (yy x)]

lemma exp_cmp {A B x y : ℝ} (h : A*exp x ≤ B*exp y) :
    A ≤ B*exp (y-x) := by
  rwa [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]

structure Touch (u : Fn) (R : ℕ) (s : ℝ) (c y : Pt) : Prop where
  center : c ∈ Q (R/4)
  inner : y ∈ Q (200*R)
  outer : y ∉ Q R
  pos : 0 < |u y|
  bd : ∀ z ∈ Q (256*R), |u z| ≤ |u y| * exp (s*(rad (z-c)-rad (y-c)))

set_option maxHeartbeats 800000 in
lemma find_touch (hr : 4 ≤ R) (hs : 0 < s) (he : 16*s*(R:ℝ)^2 = t)
    (h0 : 0 < peak u R)
    (h1 : peak u R * exp t < peak u (2*R))
    (h2 : peak u (256*R) ≤ peak u R * exp (2048*t))
    (hc : c ∈ Q (R/4)) : ∃ y, Touch u R s c y := by
  let v : Fn := fun z => |u z| * exp (-s*rad (z-c))
  obtain ⟨y,hy,hm⟩ := exists_max_image (Q (256*R)) v
    ⟨(0,0),memQ.mpr (by simp)⟩
  have h3 : peak u R < v y := by
    obtain ⟨i,j,hx,hh⟩ := peak_eq u (2*R)
    rw [hh] at h1
    have hd := box_sq (box_sub hx hc)
    have hd' : 2*(((2*R+R/4):ℕ):ℝ) ≤ 5*R := by
      exact_mod_cast (show 2*(2*R+R/4) ≤ 5*R by omega)
    have hh' : rad ((i,j)-c) ≤ 16*(R:ℝ)^2 := by
      nlinarith only [hd,pow_le_pow_left₀ (by positivity) hd' 2,sq_nonneg (R:ℝ)]
    have ht : s * rad ((i,j)-c) ≤ t := by
      linarith only [he,mul_le_mul_of_nonneg_left hh' hs.le]
    refine lt_of_lt_of_le ?_ (hm _ (incQ (by omega) hx))
    unfold v
    rw [neg_mul,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) h0.le).trans_lt h1
  have hv : v y ≤ |u y| :=
    mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
        (by unfold rad; positivity)))
  have h4 : y ∉ Q R := by
    intro ht
    exact (h3.trans_le hv).not_ge (peak_ge (u := u) (x:=y.1) (y:=y.2) ht)
  have h5 : y ∈ Q (200*R) := by
    by_contra! h
    have hf : y-c ∉ Q (190*R) := by
      intro hz
      have hi := incQ (by omega : 190*R+R/4 ≤ 200*R) (box_add hz hc)
      rw [sub_add_cancel] at hi
      exact h hi
    have hd := outside_sq hf
    push_cast at hd
    have ht : 2048*t ≤ s*rad (y-c) := by
      linarith only [he,mul_lt_mul_of_pos_left hd hs,
        mul_nonneg hs.le (sq_nonneg (R:ℝ))]
    have hy' : |u y| ≤ peak u (256*R) := peak_ge (x:=y.1) (y:=y.2) hy
    unfold v at h3
    rw [neg_mul,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)] at h3
    exact (h3.trans_le (hy'.trans h2)).not_ge
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) h0.le)
  refine ⟨y,hc,h5,h4,h0.trans (h3.trans_le hv),?_⟩
  intro z hz
  have hh := hm z hz
  unfold v at hh
  have ha := exp_cmp hh
  rwa [show s*(rad (z-c)-rad (y-c)) = -s*rad (y-c)- -s*rad (z-c) by ring]

def normalized (u : Fn) (s : ℝ) (c y : Pt) : Fn :=
  fun w => u (w+y) * exp (-(2*s*dot (y-c) w)) / |u y|

lemma norm_sign {w : Pt} (hy : 0 < |u y|) :
    0 < normalized u s c y w ↔ 0 < u (w+y) := by
  rw [normalized,lt_div_iff₀ hy,zero_mul]
  exact mul_pos_iff_of_pos_right (exp_pos _)

set_option maxHeartbeats 800000 in
lemma norm_harm (hu : IsHarmonic u) (s : ℝ) (c y : Pt) :
    op (exp (2*s*xx (y-c))) (exp (2*s*yy (y-c))) (normalized u s c y) = 0 := by
  funext p
  let w := normalized u s c y
  let F := exp (-(2*s*dot (y-c) p)) / |u y|
  have hv (i j : ℤ) :
      exp (2*s*(xx (y-c)*i+yy (y-c)*j)) * tr i j w p =
      u (p.1+y.1+i,p.2+y.2+j) * F := by
    have he : (p.1+i,p.2+j)+y = (p.1+y.1+i,p.2+y.2+j) := by
      ext <;> simp [add_right_comm]
    simp only [w,tr,normalized,F,he, ← mul_div_assoc]
    rw [mul_left_comm,← Real.exp_add]
    congr 3
    simp only [dot,xx,yy,Int.cast_add]; ring
  have h1 := hv 1 0
  have h2 := hv (-1) 0
  have h3 := hv 0 1
  have h4 := hv 0 (-1)
  have h5 := hv 0 0
  simp only [Int.cast_one,Int.cast_zero,Int.cast_neg,mul_zero,mul_one,add_zero,
    zero_add,mul_neg,exp_neg,exp_zero,one_mul,← sub_eq_add_neg,zero_sub] at h1 h2 h3 h4 h5
  change op (exp (2*s*xx (y-c))) (exp (2*s*yy (y-c))) w p = 0
  unfold op
  have h6 : w p = u (p.1+y.1,p.2+y.2) * F := by simpa [tr] using h5
  rw [h1,h2,h3,h4,h6]
  linear_combination -4*F*hu (p.1+y.1) (p.2+y.2)

lemma norm_abs {w : Pt} (h : Touch u R s c y) :
    |u (w+y)| = |normalized u s c y w| * (|u y| * exp (2*s*dot (y-c) w)) := by
  rw [normalized,abs_div,abs_mul,abs_abs,abs_of_pos (exp_pos _),exp_neg]
  have := h.pos
  field_simp

set_option maxHeartbeats 800000 in
lemma norm_le (h : Touch u R s c y) {w : Pt} (hw : w ∈ Q R) :
    |normalized u s c y w| ≤ exp (s*rad w) := by
  have hz := h.bd (w+y) (incQ (by omega : R+200*R ≤ 256*R) (box_add hw h.inner))
  have he : rad (w+y-c)-rad (y-c) = rad w + 2*dot (y-c) w := by
    simp only [rad,xx,yy,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Int.cast_add,Int.cast_sub]
    ring
  rw [norm_abs h,he,mul_add,show s*(2*dot (y-c) w)=2*s*dot (y-c) w by ring,
    exp_add] at hz
  have := h.pos
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hz)
    (show 0 < |u y| * exp (2*s*dot (y-c) w) by positivity)

structure Scales (R L D k T S : ℕ) (s : ℝ) : Prop where
  lp : 0 < L
  dp : 10000 ≤ D
  tp : 1 ≤ T
  sp : 0 < S
  rp : 4 ≤ R
  pos : 0 < s
  small : 1296*(D*L) ≤ R
  large : T*k ≤ R
  bound : s*R ≤ 200
  near : s*(2*((1296*(D*L):ℕ):ℝ)^2) ≤ 1
  far : s*(2*((T*k:ℕ):ℝ)^2) ≤ k
  close : 1 ≤ 64*(S:ℝ)^2*s*L^2
  high : (D:ℝ) ≤ s*R*L

variable {S : ℕ}

lemma smallrad (a : Scales R L D k T S s) : 200*L ≤ R := by
  have hh := Nat.mul_le_mul_right L a.dp
  have := a.small; omega

set_option maxHeartbeats 800000 in
lemma norm_contact (a : Scales R L D k T S s) (hu : IsHarmonic u) (h : Touch u R s c y) :
    AtContact D L k T 100000 (2*s*xx (y-c)) (2*s*yy (y-c)) (normalized u s c y) := by
  have hs := a.pos
  have hh := h.center
  have hr : (↑(R/4:ℕ):ℝ)*2 ≤ R := by exact_mod_cast (show R/4*2 ≤ R by omega)
  have ht := box_sub h.inner hh
  have hb (x : ℝ) (hx : |x| ≤ ((200*R+R/4:ℕ):ℝ)) :
      |2*s*x| ≤ 100000 := by
    push_cast at hx
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
    linarith only [a.bound, mul_le_mul_of_nonneg_left (show |x| ≤ 201*R by
      linarith [Nat.cast_nonneg (α:=ℝ) R]) hs.le]
  rw [box] at ht
  refine ⟨norm_harm hu _ _ _,?_,?_,?_,hb _ ht.1,hb _ ht.2,?_⟩
  · have := h.pos
    have he := norm_abs (w:=((0:ℤ),(0:ℤ))) h
    have hz : (0,0)+y = y := zero_add y
    simp only [hz,dot,xx,yy,Int.cast_zero,mul_zero,add_zero,exp_zero,mul_one] at he
    exact mul_right_cancel₀ this.ne' (by simpa using he.symm : |normalized u s c y (0,0)| * |u y| = 1 * |u y|)
  · intro x hx
    apply (norm_le h (incQ a.small hx)).trans
    apply le_trans _ (show exp 1 ≤ 4 by linarith [Real.exp_one_lt_d9])
    exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (box_sq hx) hs.le).trans a.near)
  · intro x hx
    exact (norm_le h (incQ a.large hx)).trans
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (box_sq hx) hs.le).trans a.far))
  · have ha : (R:ℝ) ≤ 2*|xx (y-c)| ∨ (R:ℝ) ≤ 2*|yy (y-c)| := by
      by_contra! hz
      apply h.outer
      rw [box] at hh ⊢
      simp only [xx,yy,Prod.fst_sub,Prod.snd_sub,Int.cast_sub] at hz hh ⊢
      exact ⟨by linarith [abs_sub_abs_le_abs_sub (y.1:ℝ) (c.1:ℝ)],
        by linarith [abs_sub_abs_le_abs_sub (y.2:ℝ) (c.2:ℝ)]⟩
    have he' (x : ℝ) (hh' : (R:ℝ) ≤ 2*|x|) : (D:ℝ) ≤ |2*s*x| * L := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
      refine a.high.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      linarith only [mul_le_mul_of_nonneg_left hh' hs.le]
    exact ha.imp (he' _) (he' _)

def mult (T : ℕ) := 10000*T^2
def threshold (D : ℕ) : ℝ := 1024*((10000:ℝ)*D)^2*D^2

set_option maxHeartbeats 800000 in
lemma scales_exist (hd : 10000 ≤ D) (ht : 1 ≤ T)
    (hr : 3000*(10000*D)^2+mult T ≤ R)
    (hlo : threshold D ≤ t) (hhi : t ≤ 3000*R) :
    ∃ L s, 16*s*(R:ℝ)^2 = t ∧
      Scales R L D (4*(R/mult T)) T (10000*D) s := by
  let S := 10000*D
  let j := R/mult T
  have hd' : 0 < D := by omega
  have hs : 0 < S := by unfold S; omega
  have hm : 0 < mult T := by unfold mult; positivity
  have hmr : mult T ≤ R := by omega
  have hr' := hm.trans_le hmr
  have hR : (3000:ℝ)*S^2 ≤ R := by
    exact_mod_cast (show 3000*S^2 ≤ R by unfold S; omega)
  have ht' : 1024*(S:ℝ)^2*D^2 ≤ t := by simpa [threshold,S] using hlo
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht'
  have hS : (1:ℝ) ≤ S := by exact_mod_cast hs
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd'
  have ht1 : 1 ≤ t := by
    have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS (n:=2)) (one_le_pow₀ hD (n:=2))
    linarith
  let s := t/(16*R^2)
  have hs0 : 0 < s := by unfold s; positivity
  have he : 16*s*R^2 = t := by unfold s; field_simp
  have hsr : s*R ≤ 200 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < R)
    linarith only [he,hhi,Nat.cast_nonneg (α:=ℝ) R]
  have hsl : (S:ℝ)^2*t ≤ (R:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hhi (sq_nonneg (S:ℝ)),
      mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) R)]
  have hex : ∃ n : ℕ, (R:ℝ)^2 < S^2*t*n^2 := by
    refine ⟨R+1,?_⟩
    push_cast
    have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS (n:=2)) ht1
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((R:ℝ)+1)),
      Nat.cast_nonneg (α:=ℝ) R]
  let L := Nat.find hex - 1
  have hl : 0 < L := by
    have hh := Nat.find_spec hex
    by_contra! h
    have h0 : Nat.find hex = 0 ∨ Nat.find hex = 1 := by unfold L at h; omega
    rcases h0 with h0|h0 <;> rw [h0] at hh <;> push_cast at hh <;> nlinarith
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hl' : L+1 = Nat.find hex := by unfold L at *; omega
  have hu : (S:ℝ)^2*t*L^2 ≤ (R:ℝ)^2 :=
    le_of_not_gt (Nat.find_min hex (show L < Nat.find hex by omega))
  have hv : (R:ℝ)^2 ≤ 4*S^2*t*L^2 := by
    have hh := Nat.find_spec hex
    rw [← hl',Nat.cast_succ] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left
      (show ((L:ℝ)+1)^2 ≤ 4*L^2 by nlinarith) (show 0 ≤ (S:ℝ)^2*t by positivity)]
  have hsmall : 16*s*(S:ℝ)^2*L^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
    rw [← he] at hu
    linarith only [hu]
  have hlarge : 1 ≤ 64*(S:ℝ)^2*s*L^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
    rw [← he] at hv
    linarith only [hv]
  have hmax : S*L ≤ R := by
    have hh : ((S:ℝ)*L)^2 ≤ (R:ℝ)^2 := by
      linarith only [hu,mul_le_mul_of_nonneg_right ht1
        (show 0 ≤ (S:ℝ)^2*L^2 by positivity)]
    exact_mod_cast (le_of_sq_le_sq hh (Nat.cast_nonneg (α:=ℝ) R))
  have hj : 10000*T^2*j ≤ R := Nat.mul_div_le _ _
  have hj' : 0 < j := Nat.div_pos hmr hm
  have hk : 400*(T:ℝ)^2*(4*j) ≤ R := by
    have : 400*T^2*(4*j) ≤ R := by nlinarith only [hj,show 0 ≤ T^2*j from Nat.zero_le _]
    exact_mod_cast this
  have hr4 : 4 ≤ R := by
    have hS2 : 0 < S^2 := by positivity
    have hR2 : 3000*S^2 ≤ R := by unfold S; omega
    omega
  refine ⟨L,s,he,hl,hd,ht,hs,hr4,hs0,?_,?_,hsr,?_,?_,hlarge,?_⟩
  · unfold S at hmax; nlinarith only [hmax,show 0 ≤ D*L from Nat.zero_le _]
  · change T*(4*j) ≤ R
    have hh := Nat.mul_le_mul_right j (show T ≤ T^2 by nlinarith)
    nlinarith only [hh,hj,show 0 ≤ T^2*j from Nat.zero_le _]
  · unfold S at hsmall
    push_cast at hsmall ⊢
    linarith only [hsmall,show 0 ≤ s*D^2*L^2 by positivity]
  · change s*(2*((T*(4*j):ℕ):ℝ)^2) ≤ ((4*j:ℕ):ℝ)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ s*4*j by positivity),
      mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg (α:=ℝ) j)]
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1024*(S:ℝ)^2 by positivity)
    rw [← he] at ht'
    linarith only [ht',mul_le_mul_of_nonneg_right hlarge (show 0 ≤ 16*s*R^2 by positivity)]

variable {d z : Pt}

set_option maxHeartbeats 800000 in
lemma compare_touch (a : Scales R L D k T S s)
    (hy : Touch u R s c y) (hz : Touch u R s d z)
    {w : Pt} (hw : w ∈ Q (104*L)) (hl : 1 ≤ D*|normalized u s c y w|) :
    2*s*dot (d-c) (w+y-z) ≤ D+1 := by
  have hd := a.dp
  have hl' : 104*L ≤ 1296*(D*L) := by have := Nat.le_mul_of_pos_left L (by omega : 0 < D); omega
  have ht := hz.bd (w+y) (incQ (by have := a.small;omega : 104*L+200*R ≤ 256*R)
    (box_add hw hy.inner))
  have ht' := hy.bd z (incQ (by omega : 200*R ≤ 256*R) hz.inner)
  have hu := ht.trans (mul_le_mul_of_nonneg_right ht' (exp_pos _).le)
  rw [norm_abs hy,mul_assoc |u y|,← exp_add] at hu
  have hu' : |normalized u s c y w| * exp (2*s*dot (y-c) w) ≤
      exp (s*(rad (z-c)-rad (y-c))+s*(rad (w+y-d)-rad (z-d))) := by
    apply le_of_mul_le_mul_left _ hy.pos
    rwa [mul_left_comm |u y|]
  have hD : (D:ℝ) ≤ exp D := by linarith [add_one_le_exp D]
  have he : 1 ≤ exp ((D:ℝ) + (s*(rad (z-c)-rad (y-c))+s*(rad (w+y-d)-rad (z-d))
       - 2*s*dot (y-c) w)) := by
    rw [exp_add]
    exact hl.trans (mul_le_mul hD (exp_cmp (by simpa only [one_mul] using hu' :
      |normalized u s c y w| * exp (2*s*dot (y-c) w) ≤
        1 * exp (s*(rad (z-c)-rad (y-c))+s*(rad (w+y-d)-rad (z-d)))) |>.trans
          (le_of_eq (one_mul _))) (abs_nonneg _) (exp_pos _).le)
  rw [one_le_exp_iff] at he
  have hh : s*rad w ≤ 1 :=
    (mul_le_mul_of_nonneg_left (box_sq (incQ hl' hw)) a.pos.le).trans a.near
  simp only [dot,rad,xx,yy,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
    Int.cast_sub,Int.cast_add] at he hh ⊢
  linarith only [he,hh]

def target (L : ℕ) (v : ℝ) : ℤ := if 0 ≤ v then 100*L else -(100*(L:ℤ))

lemma target_abs (L : ℕ) (v : ℝ) : |target L v| ≤ ((100*L:ℕ):ℤ) := by
  unfold target; split <;> simp

set_option maxHeartbeats 800000 in
lemma target_dot (L : ℕ) (v e f : ℝ) (he : |e| ≤ 4*L) (hf : |f| ≤ 16*L) :
    80*(L:ℝ)*|v| ≤ v*(e+(target L v:ℝ)+f) := by
  rw [abs_le] at he hf
  unfold target
  split
  next h =>
    rw [abs_of_nonneg h]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left he.1 h,mul_le_mul_of_nonneg_left hf.1 h]
  next h =>
    have hh := (lt_of_not_ge h).le
    rw [abs_of_nonpos hh]
    push_cast
    linarith only [mul_le_mul_of_nonpos_left he.2 hh,mul_le_mul_of_nonpos_left hf.2 hh]

def cover (D S : ℕ) := (D+1)*64*S^2

set_option maxHeartbeats 800000 in
lemma centers (a : Scales R L D k T S s)
    (hy : Touch u R s c y) (hz : Touch u R s d z)
    (hw : Wide D L (normalized u s c y)) (hp : y-z ∈ Q (16*L)) :
    d-c ∈ Q (cover D S * L) := by
  let U := xx (d-c)
  let V := yy (d-c)
  obtain ⟨i,j,hij,hh⟩ := hw.2 (target L U) (target L V)
    (memQ.mpr ⟨target_abs ..,target_abs ..⟩)
  have h1 := compare_touch a hy hz (w := (i+target L U,j+target L V))
    (incQ (by omega : 4*L+100*L ≤ 104*L) (box_add hij
      (memQ.mpr ⟨target_abs L U,target_abs L V⟩))) hh
  rw [box] at hij hp
  push_cast at hij hp
  have h2 : 80*(L:ℝ)*(|U|+|V|) ≤
      dot (d-c) ((i+target L U,j+target L V)+y-z) := by
    rw [mul_add]
    convert! add_le_add (target_dot L U _ _ hij.1 hp.1)
      (target_dot L V _ _ hij.2 hp.2) using 1
    simp only [dot,U,V,xx,yy,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Int.cast_add,Int.cast_sub]
    ring
  have h3 : s*L*(|U|+|V|) ≤ D+1 := by
    have hs := a.pos
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hs.le,
      show 0 ≤ s*L*(|U|+|V|) by positivity]
  have h4 : |U|+|V| ≤ ((cover D S * L:ℕ):ℝ) := by
    unfold cover; push_cast
    linarith only [mul_le_mul_of_nonneg_right a.close (add_nonneg (abs_nonneg U) (abs_nonneg V)),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ 64*(S:ℝ)^2*L by positivity)]
  exact (box _ _).mpr ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h4,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h4⟩

lemma exc_translate (h : Touch u R s c y) {n : ℕ} (hn : n ≤ 8*R) :
    (exc (normalized u s c y) n).card ≤
      ((exc u (256*R)).filter fun x => x-y ∈ Q n).card := by
  apply card_le_card_of_injOn (· + y)
  · intro x hx
    obtain ⟨hh,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨incQ (by omega) (box_add hh h.inner),
      (norm_sign h.pos).mp hx'⟩,by simpa using hh⟩
  · exact (add_left_injective y).injOn

set_option maxHeartbeats 800000 in
lemma count_centers (a : Scales R L D k T S s) (f : Pt → Pt)
    (ht : ∀ c ∈ Q (R/4), Touch u R s c (f c))
    (hw : ∀ c ∈ Q (R/4), Wide D L (normalized u s c (f c))) :
    (R:ℝ)^2 ≤ 16*D*((2*(cover D S:ℝ)+1)^2)*(exc u (256*R)).card := by
  let rel := fun c p : Pt => p - f c ∈ Q (8*L)
  have hl := a.lp
  have hd := a.dp
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have up (p : Pt) (_ : p ∈ exc u (256*R)) :
      (((Q (R/4)).bipartiteBelow rel p).card:ℝ) ≤ (2*(cover D S:ℝ)+1)^2*L^2 := by
    let b := (Q (R/4)).bipartiteBelow rel p
    by_cases h0 : b.Nonempty
    · obtain ⟨c,hc⟩ := h0
      obtain ⟨hc,hpc⟩ := mem_bipartiteBelow rel |>.mp hc
      have hh : b.card ≤ (Q (cover D S*L)).card := by
        apply card_le_card_of_injOn (· - c)
        · intro d hdd
          obtain ⟨hd,hpd⟩ := mem_bipartiteBelow rel |>.mp hdd
          apply centers a (ht c hc) (ht d hd) (hw c hc)
          change p-f c ∈ Q (8*L) at hpc
          change p-f d ∈ Q (8*L) at hpd
          have he := box_sub hpd hpc
          rwa [show p-f d-(p-f c) = f c-f d by abel,show 8*L+8*L = 16*L by omega] at he
        · intro x _ y _ hxy; exact sub_left_inj.mp hxy
      rw [allQ] at hh
      apply (Nat.cast_le.mpr hh : (b.card:ℝ) ≤ _).trans
      push_cast
      rw [← mul_pow]
      have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
      gcongr; linarith
    · have hh : b = ∅ := not_nonempty_iff_eq_empty.mp h0
      change (b.card:ℝ) ≤ _
      rw [hh,card_empty,Nat.cast_zero]; positivity
  have lo (c : Pt) (hc : c ∈ Q (R/4)) :
      (L:ℝ)^2/D ≤ (((exc u (256*R)).bipartiteAbove rel c).card:ℝ) := by
    rw [div_le_iff₀ hd',mul_comm]
    exact (hw c hc).1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (exc_translate (ht c hc) (by have := smallrad a; omega : 8*L ≤ 8*R))) hd'.le)
  have he := card_nsmul_le_card_nsmul rel lo up
  rw [nsmul_eq_mul,nsmul_eq_mul,allQ,← mul_div_assoc,div_le_iff₀ hd'] at he
  have hR := a.rp
  have hr : (R:ℝ) ≤ 4*↑(2*(R/4)+1:ℕ) := by exact_mod_cast (show R ≤ 4*(2*(R/4)+1) by omega)
  rw [Nat.cast_pow] at he
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^2 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg _) hr 2) (sq_nonneg (L:ℝ))]

def loss (D T : ℕ) : ℝ :=
  16*D*(2*(cover D (10000*D):ℝ)+1)^2 + 2*(mult T:ℝ)^2

set_option maxHeartbeats 800000 in
lemma high_detection (hu : IsHarmonic u) (hd : 10000 ≤ D) (ht : 1 ≤ T)
    (det : ∀ (L j : ℕ), 0 < L → 0 < j → ∀ (p q : ℝ) (g : Fn),
        AtContact D L (4*j) T 100000 p q g → detected D L (4*j) g)
    (hr : 3000*(10000*D)^2+mult T ≤ R)
    (hlo : threshold D ≤ t) (hhi : t ≤ 3000*R)
    (h0 : 0 < peak u R)
    (h1 : peak u R * exp t < peak u (2*R))
    (h2 : peak u (256*R) ≤ peak u R * exp (2048*t)) :
    (R:ℝ)^2 ≤ loss D T * (exc u (256*R)).card := by
  obtain ⟨L,s,he,a⟩ := scales_exist hd ht hr hlo hhi
  have ht' (c : Pt) := find_touch (u:=u) (c:=c) a.rp a.pos he h0 h1 h2
  choose! f hf using ht'
  let j := R/mult T
  have hm : 0 < mult T := by unfold mult; positivity
  have hj : 0 < j := Nat.div_pos (by omega) hm
  by_cases hw : ∀ c ∈ Q (R/4), Wide D L (normalized u s c (f c))
  · refine (count_centers a f hf hw).trans ?_
    unfold loss
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)
  push Not at hw
  obtain ⟨c,hc,hh⟩ := hw
  have hk := (det L j a.lp hj _ _ _ (norm_contact a hu (hf c hc))).resolve_left hh
  have hj' : T*(4*j) ≤ R := a.large
  have hn := (Nat.le_mul_of_pos_left (4*j) ht).trans hj'
  have ha := exc_translate (hf c hc) (show 8*(4*j) ≤ 8*R by omega)
  have hb := hk.trans (Nat.mul_le_mul_left _ (ha.trans (card_filter_le _ _)))
  have hn' : R ≤ mult T*(4*j) := by
    have hh' : R < mult T*(j+1) := by
      rw [mul_comm,← Nat.div_lt_iff_lt_mul hm]
      exact Nat.lt_succ_self j
    exact hh'.le.trans (Nat.mul_le_mul_left _ (by omega))
  have hz : R^2 ≤ 2*mult T^2*(exc u (256*R)).card := by
    apply (Nat.pow_le_pow_left hn' 2).trans
    rw [mul_pow,sq (4*j)]
    exact (Nat.mul_le_mul_left _ hb).trans (le_of_eq (by ring))
  refine (show (R:ℝ)^2 ≤ 2*(mult T:ℝ)^2*(exc u (256*R)).card by exact_mod_cast hz).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)

end Geometry

-- 倍增比有界时，若正值稀少，模长峰值附近必须为负。用严格次调和的比较函数传到原点。
section Slow

def barrier (p : Pt) : ℝ := 1 / (rad p + 1)

lemma rad_pos (p : Pt) : 0 < rad p + 1 := by unfold rad; positivity

lemma inv_pair (x y : ℝ) (h : 0 < x) (hp : 0 < x+y) (hm : 0 < x-y) :
    2/x+2*y^2/x^3 ≤ 1/(x+y)+1/(x-y) := by
  field_simp
  nlinarith only [show 0 ≤ y^4 by positivity]

set_option maxHeartbeats 800000 in
lemma barrier_strict (i j : ℤ) (h : 4 ≤ rad (i,j)) :
    4*barrier (i,j) < barrier (i+1,j)+barrier (i-1,j)+barrier (i,j+1)+barrier (i,j-1) := by
  let x := (i:ℝ)
  let y := (j:ℝ)
  let r := rad (i,j)
  have hr : 4 ≤ r := h
  have he : r = x^2+y^2 := rfl
  have hx : r+2+2*x = rad (i+1,j)+1 := by simp [r,rad,xx,yy,x]; ring
  have hx' : r+2-2*x = rad (i-1,j)+1 := by simp [r,rad,xx,yy,x]; ring
  have hy : r+2+2*y = rad (i,j+1)+1 := by simp [r,rad,xx,yy,y]; ring
  have hy' : r+2-2*y = rad (i,j-1)+1 := by simp [r,rad,xx,yy,y]; ring
  have h1 := inv_pair (r+2) (2*x) (by linarith) (by rw [hx];exact rad_pos _)
    (by rw [hx'];exact rad_pos _)
  have h2 := inv_pair (r+2) (2*y) (by linarith) (by rw [hy];exact rad_pos _)
    (by rw [hy'];exact rad_pos _)
  rw [hx,hx'] at h1
  rw [hy,hy'] at h2
  have ht : 4*(1/(r+1)) < 4/(r+2)+8*r/(r+2)^3 := by
    have hh : 0 < r := by linarith
    field_simp
    nlinarith
  unfold barrier
  rw [add_assoc _ (1/(rad (i,j+1)+1))]
  apply lt_of_lt_of_le _ (add_le_add h1 h2)
  refine ht.trans_eq ?_
  rw [show 8*r = 8*(x^2+y^2) by rw [← he]]
  ring

set_option maxHeartbeats 800000 in
lemma barrier_max {u : Fn} (hu : IsHarmonic u) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) {H M : ℝ} (hH : 1 ≤ H) (hM : 0 < M) (hK : H*m^2 = 1000*n^2)
    (hlo : ∀ p ∈ Q m, u p ≤ -M/2)
    (hhi : ∀ p ∈ Q (8*n), H*u p ≤ M)
    {q : Pt} (hq : q ∈ Q n) (hq0 : -M < H*u q) : False := by
  have hn : 0 < n := by omega
  have hH0 : 0 < H := by linarith
  have hq' : q ∉ Q m := by
    intro h
    have ht : (1000:ℝ)*m^2 ≤ H*m^2 := by
      rw [hK]
      gcongr
    have : (1000:ℝ) ≤ H := le_of_mul_le_mul_right ht (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (hlo q h) hH0.le]
  let f := fun p => 8*H*u p + 1000*n^2*M*barrier p
  let s := (Q (8*n)).filter fun p => p ∉ Q (m/2)
  have hs : q ∈ s := mem_filter.mpr ⟨incQ (by omega) hq,fun h => hq' (incQ (by omega) h)⟩
  have hf : 100*M < f q := by
    have ht : rad q+1 ≤ 3*(n:ℝ)^2 := by
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [box_sq hq]
    have h2 : 200*M ≤ 1000*n^2*M*barrier q := by
      rw [barrier,← mul_div_assoc,le_div_iff₀ (rad_pos _)]
      nlinarith only [mul_le_mul_of_nonneg_right ht hM.le,show 0 ≤ (n:ℝ)^2*M by positivity]
    unfold f; linarith
  obtain ⟨⟨x,y⟩,hp,hmax⟩ := exists_max_image s f ⟨q,hs⟩
  have hmax' := hf.trans_le (hmax _ hs)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  have hb : (m:ℝ)^2 ≤ 4*rad (x,y) := by
    rw [memQ,abs_le,abs_le] at hp'
    have ht : (m:ℤ) ≤ 2*|x| ∨ (m:ℤ) ≤ 2*|y| := by
      simp only [abs_eq_max_neg]; omega
    have hx : 0 ≤ (x:ℝ)^2 := sq_nonneg _
    have hy : 0 ≤ (y:ℝ)^2 := sq_nonneg _
    simp only [rad,xx,yy]
    rcases ht with h1|h1
    · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast h1 : (m:ℝ) ≤ 2*|(x:ℝ)|) 2
      rw [mul_pow,sq_abs] at hh; linarith
    · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast h1 : (m:ℝ) ≤ 2*|(y:ℝ)|) 2
      rw [mul_pow,sq_abs] at hh; linarith
  have hi : (x,y) ∉ Q m := by
    intro he
    have hh : 1000*n^2*M*barrier (x,y) ≤ 4*H*M := by
      rw [barrier,← mul_div_assoc,div_le_iff₀ (rad_pos _)]
      linarith only [congrArg (fun z => z*M) hK,
        mul_le_mul_of_nonneg_right hb (show 0 ≤ H*M by positivity),show 0 ≤ H*M by positivity]
    unfold f at hmax'
    linarith [mul_le_mul_of_nonneg_left (hlo _ he) hH0.le]
  have ho : (x,y) ∈ Q (7*n) := by
    by_contra! he
    have hh := outside_sq he
    push_cast at hh
    have ht : 1000*n^2*M*barrier (x,y) ≤ 50*M := by
      rw [barrier,← mul_div_assoc,div_le_iff₀ (rad_pos _)]
      linarith only [mul_le_mul_of_nonneg_right hh.le hM.le,hM,show 0 ≤ (n:ℝ)^2*M by positivity]
    unfold f at hmax'
    linarith [hhi _ hp]
  have hmem (i j : ℤ) (hi' : |i| ≤ 1) (hj' : |j| ≤ 1) :
      f (x+i,y+j) ≤ f (x,y) := by
    apply hmax
    apply mem_filter.mpr
    refine ⟨incQ (by omega : 7*n+1 ≤ 8*n)
      (shift_mem ho i j (by simpa) (by simpa)),?_⟩
    intro hz
    have hv := incQ (by omega : m/2+1 ≤ m)
      (shift_mem hz (-i) (-j) (by simpa) (by simpa))
    apply hi; simpa using hv
  have h1 := hmem 1 0 (by norm_num) (by norm_num)
  have h2 := hmem (-1) 0 (by norm_num) (by norm_num)
  have h3 := hmem 0 1 (by norm_num) (by norm_num)
  have h4 := hmem 0 (-1) (by norm_num) (by norm_num)
  simp only [f,add_zero,← sub_eq_add_neg] at h1 h2 h3 h4
  have hb' := barrier_strict x y (by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [outside_sq hi])
  have hu' := congrArg (fun z => 32*H*z) (hu x y)
  linarith only [h1,h2,h3,h4,hu',
    mul_lt_mul_of_pos_left hb' (show 0 < 1000*n^2*M by positivity)]

lemma plain {u : Fn} (hu : IsHarmonic u) : op 1 1 u = 0 := by
  funext p
  rcases p with ⟨x,y⟩
  simp only [op,tr,add_zero,← sub_eq_add_neg,one_mul,inv_one,Pi.zero_apply]
  linarith [hu x y]

lemma peak_at {u : Fn} {p : Pt} {n : ℕ} (hp : p ∈ Q n) : |u p| ≤ peak u n :=
  peak_ge (x:=p.1) (y:=p.2) hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
lemma peak_large {u : Fn} (hu : IsHarmonic u) (hne : ¬ ∃ c, ∀ p, u p = c) (B : ℝ) :
    ∃ n : ℕ, B < peak u n := by
  push Not at hne
  obtain ⟨⟨x,y⟩,h⟩ := hne (u (0,0))
  let m := x.natAbs+y.natAbs
  have hp : (x,y) ∈ Q m := memQ.mpr (by
    unfold m; simp only [← Int.natCast_natAbs]; omega)
  have he := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt (10^15*m*B^2/(u (x,y)-u (0,0))^2)
  let n := k+m+1
  by_contra! hb
  have ht := osc_plain (show 0 < n by unfold n; omega) (plain hu)
    (show m ≤ n by unfold n; omega) hp (B:=B)
    (fun p hp => (peak_at (u:=u) (n:=1296*n) (p:=p) hp).trans (hb (1296*n)))
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  exact ((div_lt_iff₀ he).mp (hk.trans_le hkn)).not_ge ht

lemma osc_at {u : Fn} (hu : IsHarmonic u) {n m : ℕ} {B : ℝ}
    (hn : 0 < n) (hm : m ≤ n) (hb : peak u (2048*n) ≤ B) {x y : Pt}
    (hx : x ∈ Q (9*n)) (hy : y ∈ Q m) :
    n * (u (y+x)-u x)^2 ≤ 10^15*m*B^2 := by
  have ht := osc_plain hn (op_shift (plain hu) x.1 x.2) hm hy (B:=B)
    (fun p hp => (peak_at (incQ (by omega : 1296*n+9*n ≤ 2048*n)
      (box_add hp hx))).trans hb)
  simpa only [tr,zero_add,Prod.mk_add_mk,Prod.mk.eta] using! ht

set_option maxHeartbeats 800000 in
lemma local_small {u : Fn} (hu : IsHarmonic u) {n m : ℕ} {F M H : ℝ}
    (hn : 0 < n) (hm : m ≤ n) (hb : peak u (2048*n) ≤ F*M)
    (_hH : 0 ≤ H) (hM : 0 ≤ M)
    (he : 10^15*m*F^2*H^2 ≤ n) {x y : Pt}
    (hx : x ∈ Q (9*n)) (hy : y ∈ Q m) :
    H*|u (y+x)-u x| ≤ M := by
  have ht := osc_at hu hn hm hb hx hy
  apply le_of_sq_le_sq _ hM
  rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg M),
    mul_le_mul_of_nonneg_left ht (sq_nonneg H)]

set_option maxHeartbeats 800000 in
lemma force_count {u : Fn} (hu : IsHarmonic u) {n m l : ℕ} {F M H : ℝ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hl : l ≤ n)
    (hH : 1 ≤ H) (hK : H*m^2 = 1000*n^2)
    (hM : peak u n = M) (hz : H*|u (0,0)| < M)
    (hb : peak u (2048*n) ≤ F*M)
    (he : 10^15*m*F^2*2^2 ≤ n) (he' : 10^15*l*F^2*H^2 ≤ n) :
    l^2 ≤ (exc u (10*n)).card := by
  have hn : 0 < n := by omega
  have hH' : 0 < H := by linarith
  have hM' : 0 < M := (mul_nonneg hH'.le (abs_nonneg _)).trans_lt hz
  by_contra! hc
  have hh (x : Pt) (hx : x ∈ Q (9*n)) : H*u x ≤ M := by
    by_contra! h
    have hcard : (Q l).card ≤ (exc u (10*n)).card := by
      apply card_le_card_of_injOn (· + x)
      · intro y hy
        apply mem_filter.mpr
        refine ⟨incQ (by omega) (box_add hy hx),?_⟩
        have ht := local_small hu hn hl hb hH'.le hM'.le he' hx hy
        have he := mul_le_mul_of_nonneg_left (neg_le_abs (u (y+x)-u x)) hH'.le
        apply pos_of_mul_pos_right _ hH'.le
        linarith
      · exact (add_left_injective x).injOn
    rw [allQ] at hcard
    exact hc.not_ge ((Nat.pow_le_pow_left (by omega : l ≤ 2*l+1) 2).trans hcard)
  obtain ⟨i,j,hx,hv⟩ := peak_eq u n
  let x := (i,j)
  have hx' : x ∈ Q (9*n) := incQ (by omega) hx
  have hv' : u x = -M := by
    have h1 : |u x| = M := hv.symm.trans hM
    have ht : 1000 ≤ H := by
      have h2 : (1000:ℝ)*m^2 ≤ H*m^2 := by rw [hK]; gcongr
      exact le_of_mul_le_mul_right h2 (by positivity)
    rcases le_total (u x) 0 with h|h
    · rw [abs_of_nonpos h] at h1; linarith
    · rw [abs_of_nonneg h] at h1
      nlinarith only [h1, hh x hx', hM',mul_le_mul_of_nonneg_right ht h]
  have hut : IsHarmonic (fun p => u (p+x)) := by
    intro a b
    simpa [Prod.mk_add_mk,x,sub_eq_add_neg,add_right_comm,add_assoc,add_left_comm,add_comm]
      using hu (a+i) (b+j)
  apply barrier_max hut hm hmn hH hM' hK (q:=-x)
  · intro p hp
    have ht := local_small hu hn hmn hb (by norm_num) hM'.le he hx' hp
    linarith [le_abs_self (u (p+x)-u x)]
  · intro p hp
    exact hh _ (incQ (by omega) (box_add hp hx))
  · simpa [box,xx,yy,x] using hx
  · rw [neg_add_cancel]
    have he := mul_le_mul_of_nonneg_left (neg_le_abs (u (0,0))) hH'.le
    change -M < H*u (0,0)
    linarith

end Slow

lemma sparse_mono {u : Fn} {e f : ℝ} (h : sparse u e) (hef : e ≤ f) : sparse u f := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N, fun n hn => (hN n hn).trans (mul_le_mul_of_nonneg_right hef (sq_nonneg _))⟩

set_option maxHeartbeats 800000 in
lemma slow_impossible (F : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ u : Fn, IsHarmonic u → sparse u δ → (∃ N : ℕ, ∀ n ≥ N,
      peak u (2048*n) ≤ F * peak u n) → ∃ c, ∀ p, u p = c := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1+10^15*F^2*2^2)
  have hK1 : (1:ℝ) ≤ K := by nlinarith [sq_nonneg F]
  have hK0 : 0 < K := by exact_mod_cast hK1
  let H := 1000*(K:ℝ)^2
  have hH : 1 ≤ H := by unfold H; nlinarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (1+10^15*F^2*H^2)
  have hJ1 : (1:ℝ) ≤ J := by linarith [show 0 ≤ 10^15*F^2*H^2 by positivity]
  have hJ0 : 0 < J := by exact_mod_cast hJ1
  refine ⟨1/(200*(K:ℝ)^2*J^2),by positivity,?_⟩
  rintro u hu ⟨N,hN⟩ ⟨A,hA⟩
  by_contra! hne
  obtain ⟨b,hb⟩ := peak_large hu (not_exists.mpr fun c =>
    not_forall.mpr (hne c)) (H*|u (0,0)|)
  let l := N+A+b+2
  let m := J*l
  let n := K*m
  have hl : 2 ≤ l := by unfold l; omega
  have hm : l ≤ m := Nat.le_mul_of_pos_left _ hJ0
  have hn : m ≤ n := Nat.le_mul_of_pos_left _ hK0
  have hnl : l ≤ n := hm.trans hn
  have hM := hb.trans_le (peak_mono u (show b ≤ n by unfold l at hnl;omega))
  have he : 10^15*m*F^2*2^2 ≤ (n:ℝ) := by
    unfold n
    rw [Nat.cast_mul K m]
    linarith only [mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) m]
  have he' : 10^15*l*F^2*H^2 ≤ (n:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr hn : (m:ℝ) ≤ n)
    unfold m; rw [Nat.cast_mul J l]
    linarith only [mul_le_mul_of_nonneg_right hJ.le (Nat.cast_nonneg (α:=ℝ) l),
      Nat.cast_nonneg (α:=ℝ) l]
  have ht := force_count hu (hl.trans hm) hn hnl hH
    (by unfold H n; push_cast;ring) rfl hM (hA n (by unfold l at hnl; omega)) he he'
  have hf := (Nat.cast_le.mpr ht : ((l^2:ℕ):ℝ) ≤ _).trans (hN (10*n) (by unfold l at hnl;omega))
  unfold n m at hf
  push_cast at hf
  have hl0 : 0 < l := by omega
  field_simp at hf
  nlinarith

set_option maxHeartbeats 800000 in
lemma slow_from_sparse (D T : ℕ) (hd : 10000 ≤ D) (ht : 1 ≤ T)
    (det : ∀ (L j : ℕ), 0 < L → 0 < j → ∀ (p q : ℝ) (g : Fn),
        AtContact D L (4*j) T 100000 p q g → detected D L (4*j) g)
    {u : Fn} (hu : IsHarmonic u) (hne : ¬ ∃ c, ∀ p, u p = c)
    (hs : sparse u (1/1000000)) (he : sparse u (1/(100000*(loss D T + 1)))) :
    ∃ N : ℕ, ∀ n ≥ N, peak u (2048*n) ≤ exp (threshold D)^11 * peak u n := by
  obtain ⟨N,hN⟩ := peak_exp hu hne hs
  obtain ⟨M,hM⟩ := he
  let A := N+M+3000*(10000*D)^2+mult T+1
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hlo : 1 ≤ threshold D := by
    unfold threshold
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hd'))) (one_le_pow₀ hd')
  have hb (n : ℕ) (hn : A ≤ n) : peak u (2*n) ≤ peak u n * exp (threshold D) := by
    by_contra! hg
    unfold A at hn
    obtain ⟨R,hr,t,h1,h2,h3,h4⟩ := pick_scale (N:=n) (M:=peak u)
      (fun m hm => hN m (by omega)) (by omega) hlo hg
    have hy := high_detection hu hd ht det (by omega) h1 h2 (hN R (by omega)).1 h3 h4
    have hl : 0 ≤ loss D T := by unfold loss; positivity
    have hh := hy.trans (mul_le_mul_of_nonneg_left (hM (256*R) (by omega)) hl)
    have hR : 0 < R := by omega
    push_cast at hh
    field_simp at hh
    nlinarith
  refine ⟨A,fun n hn => ?_⟩
  have hi (i : ℕ) : peak u (2^i*n) ≤ exp (threshold D)^i * peak u n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      apply (hb _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans
      rw [pow_succ',mul_assoc,mul_comm (peak u _)]
      exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  exact hi 11

end Grid440978
end

open Grid440978

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_440978.main := by
  obtain ⟨D,T,hd,ht,det⟩ := detector 100000 (by norm_num)
  obtain ⟨δ,hδ,hslow⟩ := slow_impossible (exp (threshold D)^11)
  have hl : 0 ≤ loss D T := by unfold loss; positivity
  let e := min (1/1000000 : ℝ) (min δ (1/(100000*(loss D T+1))))
  have he : 0 < e := by unfold e; positivity
  have hb : e ≤ 1/1000000 := min_le_left _ _
  refine ⟨e/9,by positivity,by linarith,?_⟩
  intro u hu hs
  let v : Fn := fun x => u x - 1
  have hv : IsHarmonic v := by
    intro x y
    simp only [v]
    linarith [hu x y]
  have he' : sparse v e := by
    simpa only [show 9*(e/9) = e by ring] using make_sparse (by positivity) hs
  have hconst : ∃ c, ∀ p, v p = c := by
    by_contra hn
    have hu' := slow_from_sparse D T hd ht det hv hn (sparse_mono he' hb)
      (sparse_mono he' ((min_le_right _ _).trans (min_le_right _ _)))
    exact hn (hslow v hv (sparse_mono he' ((min_le_right _ _).trans (min_le_left _ _))) hu')
  obtain ⟨c,hc⟩ := hconst
  exact ⟨c+1,fun p => sub_eq_iff_eq_add.mp (hc p)⟩
