import OMAReductions.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A finite partition theorem for sliding windows

Averaging over offsets allows a short initial block and a truncated final block.
For the absolute moment we use first passage to an integer threshold within each
block. Mixing two adjacent thresholds by a single cut controls both budgets.
For the square moment the offset alone suffices. At scales one and two a direct
mix of singletons and pairs works.
-/

namespace A118738Offset
open Filter Finset

lemma gridSum (f : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ range k, ∑ j ∈ range m, f (i + j*k)) = ∑ j ∈ range (m*k), f j := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih]
    simp only [Nat.add_comm (m*k)]

lemma tailZero (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → f i = 0) :
    ∑ i ∈ range b, f i = ∑ i ∈ range a, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sum_range_add, sum_eq_zero (f := fun j => f (a+j)) (fun j _ => h _ (by omega)), add_zero]

lemma align (f : List ℕ → ℝ) (hf : f [] = 0) {k : ℕ} (hk : 0 < k)
    (m : ℕ) (w : List ℕ) (hm : w.length ≤ m) :
    ∃ B : List (List ℕ), B.flatten = w ∧ (∀ b ∈ B, b.length ≤ k) ∧
      k * B.length < w.length + k ∧
      (B.map f).sum = ∑ j ∈ range m, f ((w.drop (j*k)).take k) := by
  induction m generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact ⟨[], by simp [hk]⟩
  | succ m ih =>
    by_cases e : w = []
    · subst w
      exact ⟨[], by simp [hf,hk]⟩
    obtain ⟨B,hB,hb,hc,hs⟩ := ih (w.drop k) (by simp only [List.length_drop]; omega)
    refine ⟨w.take k :: B, ?_, ?_, ?_, ?_⟩
    · simp [hB]
    · intro b h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact hb b h
    · rw [List.length_cons, Nat.mul_succ]
      by_cases h : k ≤ w.length
      · rw [List.length_drop] at hc
        omega
      · have hlen : 0 < w.length := List.length_pos_of_ne_nil e
        rw [List.length_drop, Nat.sub_eq_zero_of_le (by omega), zero_add] at hc
        have hz : B.length = 0 := by
          by_contra hB'
          have := Nat.le_mul_of_pos_right k (show 0 < B.length by omega)
          omega
        rw [hz, Nat.mul_zero]
        omega
    · rw [List.map_cons, List.sum_cons, hs, sum_range_succ']
      simp only [zero_mul, List.drop_zero, List.drop_drop, Nat.succ_mul,
        Nat.add_comm k, add_comm (f _)]

lemma average (g : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    ∃ i < k, (k:ℝ) * g i ≤ ∑ j ∈ range k, g j := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := range k) ⟨0, mem_range.mpr hk⟩
    (f := fun _ => ∑ j ∈ range k, g j) (g := fun i => (k:ℝ) * g i)
    (fun i hi => h i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hlt
  exact (lt_irrefl _ hlt)

theorem offset (w : List ℕ) (f : List ℕ → ℝ) (hf : f [] = 0)
    {k : ℕ} (hk : 0 < k) {M : ℝ} (hb : ∀ i < k, f (w.take i) ≤ M) :
    ∃ B : List (List ℕ), B.flatten = w ∧ (∀ b ∈ B, b.length ≤ k) ∧
      k * B.length ≤ w.length + 2*k ∧
      (k:ℝ)*(B.map f).sum ≤ (∑ i ∈ range w.length, f ((w.drop i).take k)) + (k:ℝ)*M := by
  let g (i : ℕ) := f ((w.drop i).take k)
  obtain ⟨i,hi,hg⟩ := average (fun i => ∑ j ∈ range w.length, g (i+j*k)) k hk
  have h0 : ∀ a, w.length ≤ a → g a = 0 := by
    intro a ha
    simp [g,List.drop_eq_nil_of_le ha,hf]
  rw [gridSum,tailZero _ _ _ (Nat.le_mul_of_pos_right _ hk) h0] at hg
  obtain ⟨B,he,hl,hc,hs⟩ := align f hf hk w.length (w.drop i) (by simp)
  refine ⟨w.take i :: B, ?_, ?_, ?_, ?_⟩
  · simp [he]
  · intro b h
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.length_take]
      exact (min_le_left _ _).trans hi.le
    · exact hl b h
  · rw [List.length_cons, Nat.mul_succ]
    rw [List.length_drop] at hc
    omega
  · rw [List.map_cons, List.sum_cons, mul_add, hs]
    simp only [List.drop_drop]
    rw [add_comm _ ((k:ℝ) * _)]
    exact add_le_add hg (mul_le_mul_of_nonneg_left (hb i hi) (by positivity))

end A118738Offset


namespace A118738Cut
open Filter Finset

lemma abs_imbalance_le (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) :
    |(w.length:ℝ) - 2*w.sum| ≤ w.length := by
  have h : w.sum ≤ w.length := by
    induction w with
    | nil => simp
    | cons x t ih =>
      have h₁ := hw x (by simp)
      have h₂ := ih (fun y hy => hw y (by simp [hy]))
      rw [List.sum_cons, List.length_cons]
      omega
  have hr : (w.sum:ℝ) ≤ w.length := by exact_mod_cast h
  exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) w.sum]⟩

lemma hitZ (b : List ℕ) (hb : ∀ x ∈ b, x ≤ 1) (z : ℤ)
    (hz : (0 ≤ z ∧ z ≤ (b.length:ℤ) - 2*b.sum) ∨
      ((b.length:ℤ) - 2*b.sum ≤ z ∧ z ≤ 0)) :
    ∃ u v : List ℕ, u ++ v = b ∧ (u.length:ℤ) - 2*u.sum = z := by
  induction b using List.reverseRecOn with
  | nil =>
    simp at hz
    exact ⟨[], [], by simp; omega⟩
  | append_singleton t x ih =>
    have hx := hb x (by simp)
    by_cases h : (0 ≤ z ∧ z ≤ (t.length:ℤ) - 2*t.sum) ∨
        ((t.length:ℤ) - 2*t.sum ≤ z ∧ z ≤ 0)
    · obtain ⟨u,v,hu,hz'⟩ := ih (fun y hy => hb y (by simp [hy])) h
      exact ⟨u,v ++ [x],by rw [← List.append_assoc,hu],hz'⟩
    · refine ⟨t ++ [x], [], List.append_nil _, ?_⟩
      simp only [List.sum_append,List.length_append,List.length_singleton,List.sum_singleton,
        Nat.cast_add,Nat.cast_one] at hz ⊢
      omega

lemma hit (b : List ℕ) (hb : ∀ x ∈ b, x ≤ 1) (p : ℕ)
    (h : (p:ℝ) < |(b.length:ℝ) - 2*b.sum|) :
    ∃ u v : List ℕ, u ++ v = b ∧ |(u.length:ℝ) - 2*u.sum| = p ∧
      |(v.length:ℝ) - 2*v.sum| + p = |(b.length:ℝ) - 2*b.sum| := by
  have hi : (p:ℤ) < |(b.length:ℤ) - 2*b.sum| := by exact_mod_cast h
  rcases lt_abs.mp hi with hp | hp
  · obtain ⟨u,v,hb',hu⟩ := hitZ b hb p (Or.inl ⟨by omega, hp.le⟩)
    have hu' : (u.length:ℝ) - 2*u.sum = p := by exact_mod_cast hu
    have hp' : (p:ℝ) < (b.length:ℝ) - 2*b.sum := by exact_mod_cast hp
    refine ⟨u,v,hb',by rw [hu',abs_of_nonneg (by positivity)],?_⟩
    rw [hb'.symm,List.length_append,List.sum_append] at hp' ⊢
    simp only [Nat.cast_add] at hp' ⊢
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨u,v,hb',hu⟩ := hitZ b hb (-p) (Or.inr ⟨by omega, by omega⟩)
    have hu' : (u.length:ℝ) - 2*u.sum = -p := by exact_mod_cast hu
    have hp' : (b.length:ℝ) - 2*b.sum < -p := by
      have : (b.length:ℤ) - 2*b.sum < -p := by omega
      exact_mod_cast this
    refine ⟨u,v,hb',by rw [hu',abs_neg,abs_of_nonneg (by positivity)],?_⟩
    rw [hb'.symm,List.length_append,List.sum_append] at hp' ⊢
    simp only [Nat.cast_add] at hp' ⊢
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith

lemma split_one (k p : ℕ) (hp : 0 < p) (b : List ℕ) (hb : ∀ x ∈ b, x ≤ 1)
    (hbk : b.length ≤ k) :
    ∃ C : List (List ℕ), C.flatten = b ∧ (∀ c ∈ C, c.length ≤ k) ∧
      (p:ℝ)*C.length ≤ p + max 0 (|(b.length:ℝ) - 2*b.sum|-1) ∧
      (C.map fun c => ((c.length:ℝ) - 2*c.sum)^2).sum ≤ p * |(b.length:ℝ) - 2*b.sum| := by
  induction k' : b.length using Nat.strong_induction_on generalizing b with
  | h n ih =>
    subst n
    by_cases h : (p:ℝ) < |(b.length:ℝ) - 2*b.sum|
    · obtain ⟨u,v,huv,hu,hv⟩ := hit b hb p h
      have hl : u.length + v.length = b.length := by rw [← List.length_append,huv]
      have hlen : 0 < u.length := by
        by_contra! hn
        have : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst u
        have hz : (p:ℝ) = 0 := by simpa using hu.symm
        exact (ne_of_gt (by positivity : (p:ℝ) > 0)) hz
      have hvr : 0 < |(v.length:ℝ) - 2*v.sum| := by linarith only [h,hv]
      have hvz : 0 < |(v.length:ℤ) - 2*v.sum| := by exact_mod_cast hvr
      have hv1 : (1:ℝ) ≤ |(v.length:ℝ) - 2*v.sum| := by
        have : (1:ℤ) ≤ |(v.length:ℤ) - 2*v.sum| := by omega
        exact_mod_cast this
      have hvb : ∀ x ∈ v, x ≤ 1 := by
        intro x hx
        apply hb
        rw [← huv]
        exact List.mem_append.mpr (.inr hx)
      obtain ⟨C,hC,hlC,hc,he⟩ := ih v.length (by omega) v hvb (by omega) rfl
      refine ⟨u::C, by rw [List.flatten_cons,hC,huv],?_,?_,?_⟩
      · intro c hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · omega
        · exact hlC c hmem
      · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
        rw [max_eq_right (by linarith only [hv1])] at hc
        refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
        linarith only [hc,hv]
      · rw [List.map_cons,List.sum_cons, ← sq_abs,hu,← hv]
        linarith only [he]
    · refine ⟨[b],by simp,by simpa using hbk,?_,?_⟩
      · simp only [List.length_singleton,Nat.cast_one,mul_one]
        exact le_add_of_nonneg_right (le_max_left _ _)
      · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        rw [← sq_abs,pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (abs_nonneg _)

lemma split_many (k p : ℕ) (hk : 0 < k) (hp : 0 < p) (B : List (List ℕ))
    (hb : ∀ x ∈ B.flatten, x ≤ 1) (hbk : ∀ b ∈ B, b.length ≤ k) :
    ∃ C : List (List ℕ), C.flatten = B.flatten ∧ (∀ c ∈ C, c.length ≤ k) ∧
      (k:ℝ)*p*(C.length-B.length : ℝ) ≤
        (k-1:ℝ)*(B.map fun b => |(b.length:ℝ) - 2*b.sum|).sum ∧
      (C.map fun c => ((c.length:ℝ) - 2*c.sum)^2).sum ≤
        p * (B.map fun b => |(b.length:ℝ) - 2*b.sum|).sum := by
  induction B with
  | nil => exact ⟨[], by simp⟩
  | cons b B ih =>
    have hb₀ : ∀ x ∈ b, x ≤ 1 := fun x hx => hb x (by simp [hx])
    have hb₁ : ∀ x ∈ B.flatten, x ≤ 1 := fun x hx => hb x (by simp [hx])
    have hbk₀ := hbk b (by simp)
    obtain ⟨C,hC,hlC,hc,he⟩ := split_one k p hp b hb₀ hbk₀
    obtain ⟨D,hD,hlD,hd,hf⟩ := ih hb₁ (fun c h => hbk c (by simp [h]))
    refine ⟨C++D,by rw [List.flatten_append,hC,hD,List.flatten_cons],?_,?_,?_⟩
    · intro c h
      exact (List.mem_append.mp h).elim (hlC c) (hlD c)
    · rw [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,
        List.map_cons,List.sum_cons]
      have h0 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h1 : |(b.length:ℝ) - 2*b.sum| ≤ k :=
        (abs_imbalance_le b hb₀).trans (by exact_mod_cast hbk₀)
      have h2 : (k:ℝ)*max 0 (|(b.length:ℝ) - 2*b.sum|-1) ≤
          (k-1:ℝ)*|(b.length:ℝ) - 2*b.sum| := by
        rcases le_total 0 (|(b.length:ℝ) - 2*b.sum|-1) with h | h
        · rw [max_eq_right h]
          linarith only [h1]
        · rw [max_eq_left h, mul_zero]
          exact mul_nonneg (by linarith) (abs_nonneg _)
      linarith only [hd,h2,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)]
    · rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
      exact add_le_add he hf

lemma cutAt {α : Type} (w : List α) (f : α → ℝ) (r k : ℝ) (hk : 0 ≤ k)
    (h : ∀ x ∈ w, f x ≤ k) (hr : 0 ≤ r) (hr' : r ≤ (w.map f).sum) :
    ∃ a b : List α, a ++ b = w ∧ (a.map f).sum ≤ r ∧ r ≤ (a.map f).sum + k := by
  induction w generalizing r with
  | nil =>
    simp at hr'
    exact ⟨[],[],by simp; constructor <;> linarith⟩
  | cons x w ih =>
    by_cases ex : f x ≤ r
    · rw [List.map_cons,List.sum_cons] at hr'
      obtain ⟨a,b,hab,ha,hb⟩ := ih (r - f x) (fun y hy => h y (by simp [hy]))
        (by linarith) (by linarith)
      refine ⟨x::a,b,by simp [hab],?_⟩
      rw [List.map_cons,List.sum_cons]
      constructor <;> linarith
    · refine ⟨[],x::w,rfl,?_,?_⟩
      · simpa using hr
      · simpa using (le_of_not_ge ex).trans (h x (by simp))


lemma blend_budget {k p T x y a b : ℝ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hpT : p ≤ T) (hTp : T < p+1) (hTk : k ≤ T^2) (hs : 0 ≤ a+b)
    (ha : (T-p)*(a+b) ≤ a+k)
    (hx : k*(p+1)*x ≤ (k-1)*a) (hy : k*p*y ≤ (k-1)*b) :
    T*(k*(x+y)-2*k) ≤ (k-1/2)*(a+b) := by
  have hk0 : 0 ≤ k := by linarith
  have hp0 : 0 < p := by linarith
  have hT0 : 0 < T := by linarith
  have hU : k ≤ 2*p*(p+1) := by
    nlinarith only [hTk,hTp,hT0,hp]
  have hX : k*(p*(p+1))*(x+y) ≤ (k-1)*((2*p+1-T)*(a+b)+k) := by
    linarith only [mul_le_mul_of_nonneg_left hx hp0.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ p+1 by linarith),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ k-1 by linarith)]
  have hA : T*(k-1)*(2*p+1-T) ≤ (k-1/2)*(p*(p+1)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (T-p-1/2)), hU]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < p*(p+1))).mp
  linarith only [mul_le_mul_of_nonneg_left hX hT0.le,
    mul_le_mul_of_nonneg_right hA hs, mul_le_mul_of_nonneg_left
      (show k-1 ≤ 2*p*(p+1) by linarith only [hU]) (show 0 ≤ T*k by positivity)]

lemma blend (k : ℕ) (hk : 0 < k) (T : ℝ) (ht : 1 ≤ T) (hTk : (k:ℝ) ≤ T^2)
    (B : List (List ℕ)) (hb : ∀ x ∈ B.flatten, x ≤ 1) (hbk : ∀ b ∈ B, b.length ≤ k) :
    ∃ C : List (List ℕ), C.flatten = B.flatten ∧ (∀ c ∈ C, c.length ≤ k) ∧
      T*(k*(C.length-B.length:ℝ)-2*k) ≤
        (k-1/2:ℝ)*(B.map fun b => |(b.length:ℝ) - 2*b.sum|).sum ∧
      (C.map fun c => ((c.length:ℝ) - 2*c.sum)^2).sum ≤
        T * (B.map fun b => |(b.length:ℝ) - 2*b.sum|).sum := by
  let p := ⌊T⌋₊
  have hp : 0 < p := Nat.floor_pos.mpr ht
  have hpT : (p:ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTp : T < (p:ℝ)+1 := Nat.lt_floor_add_one T
  let f := fun b : List ℕ => |(b.length:ℝ) - 2*b.sum|
  have hf : ∀ b ∈ B, f b ≤ k := by
    intro b h
    have hb' : ∀ x ∈ b, x ≤ 1 := fun x hx => hb x (List.mem_flatten.mpr ⟨b,h,hx⟩)
    exact (abs_imbalance_le _ hb').trans (by exact_mod_cast hbk b h)
  have hs : 0 ≤ (B.map f).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)
  have hr : (T-p)*(B.map f).sum ≤ (B.map f).sum :=
    mul_le_of_le_one_left hs (by linarith only [hTp])
  obtain ⟨A,D,hAD,ha,ha'⟩ := cutAt B f _ _ (Nat.cast_nonneg k) hf
    (mul_nonneg (sub_nonneg.mpr hpT) hs) hr
  subst B
  rw [List.map_append,List.sum_append] at ha ha' hs
  rw [List.flatten_append] at hb
  obtain ⟨A',hA,hlA,hcA,heA⟩ := split_many k (p+1) hk (by omega) A
    (fun x hx => hb x (List.mem_append.mpr (.inl hx)))
    (fun b h => hbk b (List.mem_append.mpr (.inl h)))
  obtain ⟨D',hD,hlD,hcD,heD⟩ := split_many k p hk hp D
    (fun x hx => hb x (List.mem_append.mpr (.inr hx)))
    (fun b h => hbk b (List.mem_append.mpr (.inr h)))
  rw [Nat.cast_add,Nat.cast_one] at hcA heA
  refine ⟨A'++D',by rw [List.flatten_append,List.flatten_append,hA,hD],?_,?_,?_⟩
  · intro c h
    exact (List.mem_append.mp h).elim (hlA c) (hlD c)
  · have h := blend_budget (by exact_mod_cast hk : (1:ℝ) ≤ k)
      (by exact_mod_cast hp) hpT hTp hTk hs ha' hcA hcD
    rw [List.length_append,List.length_append,Nat.cast_add,Nat.cast_add,
      List.map_append,List.sum_append]
    unfold f at h
    linarith only [h]
  · rw [List.map_append,List.sum_append,List.map_append,List.sum_append]
    unfold f at ha
    linarith only [heA,heD,ha]

end A118738Cut


namespace A118738Budget
open Filter Finset

lemma preparation {k n L S : ℝ} (hk : 1 ≤ k) (hn : 32*k^3 ≤ n)
    (hlo : 2*n ≤ L) (hhi : L ≤ 3*n) (hs : 0 ≤ S) (hb : S ≤ 3*n*k)
    (hv : S^2 ≤ 4*n*k*(4*n-L)+n^2) :
    ∃ T : ℝ, 1 ≤ T ∧ k ≤ T^2 ∧ T*(S+k^2) = 4*n*k ∧
      (k-1/2)*(S+k^2) ≤ T*k*(4*n-L-4*k) := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hk2 : k ≤ k^2 := by nlinarith only [hk]
  have hk3 : k^2 ≤ k^3 := by nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg k)]
  have hk4 : k^4 ≤ n*k^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show k ≤ n by linarith) (pow_nonneg hk0.le 3)]
  have hu : (S+k^2)^2 ≤ 4*n*k*(4*n-L)+(5/4)*n^2 := by
    linarith only [hv,hk4,mul_le_mul_of_nonneg_right hb (sq_nonneg k),
      mul_le_mul_of_nonneg_right hn hn0.le, sq_nonneg n]
  have h1 : (S+k^2)^2 ≤ 16*n^2*k := by
    linarith only [hu,mul_le_mul_of_nonneg_right hlo (show 0 ≤ n*k by positivity),
      mul_le_mul_of_nonneg_right hk (sq_nonneg n),sq_nonneg n]
  have h2 : (k-1/2)*(S+k^2)^2 ≤ 4*n*k^2*(4*n-L-4*k) := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ k-1/2 by linarith),
      mul_le_mul_of_nonneg_right hhi (show 0 ≤ n*k by positivity),
      mul_le_mul_of_nonneg_right (show 32*k^2 ≤ n by linarith) (show 0 ≤ n*k by positivity),
      sq_nonneg n, show 0 ≤ n^2*k by positivity]
  let T := 4*n*k/(S+k^2)
  have hU : 0 < S+k^2 := by positivity
  have hT : 0 < T := by unfold T; positivity
  have he : T*(S+k^2) = 4*n*k := div_mul_cancel₀ _ hU.ne'
  have hkT : k ≤ T^2 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (S+k^2)^2)).mp
    rw [← mul_pow,he]
    linarith only [mul_le_mul_of_nonneg_right h1 hk0.le]
  refine ⟨T,by nlinarith only [hk,hkT,hT],hkT,he,?_⟩
  apply (mul_le_mul_iff_left₀ hU).mp
  rw [show T*k*(4*n-L-4*k)*(S+k^2) = T*(S+k^2)*k*(4*n-L-4*k) by ring, he]
  linarith only [h2]

end A118738Budget

namespace A118738Windows
open Finset Filter A118738Offset A118738Cut A118738Budget

theorem word {k n : ℕ} (hk : 0 < k) (hn : 32*k^3 ≤ n)
    (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) (hlo : 2*n ≤ w.length) (hhi : w.length ≤ 3*n)
    (hv :
      (∑ i ∈ range w.length, |(((w.drop i).take k).length:ℝ) - 2*((w.drop i).take k).sum|)^2
        ≤ 4*(n:ℝ)*k*(4*n-w.length)+n^2 ∨
      (∑ i ∈ range w.length, ((((w.drop i).take k).length:ℝ) - 2*((w.drop i).take k).sum)^2)
          + (k:ℝ)^3 ≤ 4*(n:ℝ)*k) :
    ∃ C : List (List ℕ), C.flatten = w ∧ (∀ c ∈ C, c.length ≤ k) ∧ k*C.length ≤ 4*n ∧
      (C.map fun c => ((c.length:ℝ) - 2*c.sum)^2).sum ≤ 4*(n:ℝ) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by positivity
  have hprefix : ∀ i < k, |((w.take i).length:ℝ) - 2*(w.take i).sum| ≤ k := by
    intro i hi
    refine (abs_imbalance_le _ (fun x h => hw x (List.mem_of_mem_take h))).trans ?_
    exact_mod_cast (show (w.take i).length ≤ k by rw [List.length_take]; omega)
  rcases hv with h | h
  · let f := fun b : List ℕ => |(b.length:ℝ) - 2*b.sum|
    let S := ∑ i ∈ range w.length, f ((w.drop i).take k)
    have hS : 0 ≤ S := sum_nonneg (fun i _ => abs_nonneg _)
    have hhi' : (w.length:ℝ) ≤ 3*n := by exact_mod_cast hhi
    have hb : S ≤ 3*n*(k:ℝ) := by
      calc
        S ≤ ∑ _i ∈ range w.length, (k:ℝ) := by
          refine sum_le_sum (fun i _ => ?_)
          have hw' : ∀ x ∈ (w.drop i).take k, x ≤ 1 :=
            fun x hx => hw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          exact (abs_imbalance_le _ hw').trans (by exact_mod_cast
            (show ((w.drop i).take k).length ≤ k by simp))
        _ = w.length * (k:ℝ) := by rw [sum_const,card_range,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hhi' hk0.le
    obtain ⟨T,hT,hTk,he,hq⟩ := preparation hk' (by exact_mod_cast hn)
      (by exact_mod_cast hlo) hhi' hS hb h
    obtain ⟨B,hB,hkB,hcount,hcost⟩ := offset w f (by simp [f]) hk hprefix
    rw [← pow_two] at hcost
    change (k:ℝ)*(B.map f).sum ≤ S+(k:ℝ)^2 at hcost
    obtain ⟨C,hC,hkC,hc,hs⟩ := blend k hk T hT hTk B (by rwa [hB]) hkB
    refine ⟨C,hC.trans hB,hkC,?_,?_⟩
    · have hc' : (k:ℝ)*B.length ≤ w.length + 2*(k:ℝ) := by exact_mod_cast hcount
      have h0 : 0 < T := by linarith
      have h1 : (k:ℝ)*C.length ≤ 4*(n:ℝ) := by
        apply (mul_le_mul_iff_right₀ (show 0 < T*k by positivity)).mp
        change T*(k*(C.length-B.length:ℝ)-2*k) ≤ (k-1/2:ℝ)*(B.map f).sum at hc
        linarith only [hq, mul_le_mul_of_nonneg_left hc hk0.le,
          mul_le_mul_of_nonneg_left hcost (show 0 ≤ (k:ℝ)-1/2 by linarith),
          mul_le_mul_of_nonneg_left hc' (show 0 ≤ T*k by positivity)]
      exact_mod_cast h1
    · apply (mul_le_mul_iff_right₀ hk0).mp
      refine (mul_le_mul_of_nonneg_left hs hk0.le).trans ?_
      change (k:ℝ) * (T*(B.map f).sum) ≤ _
      linarith only [he,mul_le_mul_of_nonneg_left hcost (show 0 ≤ T by linarith)]
  · have hprefix' : ∀ i < k, (((w.take i).length:ℝ) - 2*(w.take i).sum)^2 ≤ (k:ℝ)^2 := by
      intro i hi
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hprefix i hi) 2
    obtain ⟨B,hB,hkB,hcount,hcost⟩ := offset w
      (fun b => ((b.length:ℝ) - 2*b.sum)^2) (by simp) hk hprefix'
    refine ⟨B,hB,hkB,?_,?_⟩
    · have h1 : k ≤ k^3 := by
        simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 3)
      omega
    · apply (mul_le_mul_iff_right₀ hk0).mp
      linarith only [h,hcost]

end A118738Windows

namespace A118738Small
open Filter A118738Cut A118738Budget

lemma ones (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) :
    ∃ B : List (List ℕ), B.flatten = w ∧ (∀ b ∈ B, b.length ≤ 1) ∧
      B.length = w.length ∧
      (B.map fun b => ((b.length:ℝ)-2*b.sum)^2).sum ≤ (w.length:ℝ) := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons x w ih =>
    obtain ⟨B,hB,hb,hl,he⟩ := ih (fun y hy => hw y (by simp [hy]))
    have hx := hw x (by simp)
    refine ⟨[x]::B,by simp [hB],?_,by simp [hl],?_⟩
    · intro b h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact hb b h
    · have e : ((([x]:List ℕ).length:ℝ)-2*([x]:List ℕ).sum)^2 ≤ 1 := by
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> norm_num
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at e ⊢
      linarith only [e,he]

lemma mix (t : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) (ht : 2*t ≤ w.length) :
    ∃ B : List (List ℕ), B.flatten = w ∧ (∀ b ∈ B, b.length ≤ 2) ∧
      B.length+t = w.length ∧
      (B.map fun b => ((b.length:ℝ)-2*b.sum)^2).sum ≤ w.length + 2*(t:ℝ) := by
  induction t generalizing w with
  | zero =>
    obtain ⟨B,hB,hb,hl,he⟩ := ones w hw
    exact ⟨B,hB,fun b h => (hb b h).trans (by decide),by simpa using hl,by simpa using he⟩
  | succ t ih =>
    cases w with
    | nil => simp at ht
    | cons x w =>
      cases w with
      | nil => simp at ht; omega
      | cons y w =>
        rw [List.length_cons,List.length_cons] at ht
        obtain ⟨B,hB,hb,hl,he⟩ := ih w (fun z hz => hw z (by simp [hz])) (by omega)
        have hxy : ∀ z ∈ [x,y], z ≤ 1 := by
          intro z hz
          apply hw
          simp at hz ⊢
          tauto
        have e := abs_imbalance_le [x,y] hxy
        have e2 : ((([x,y]:List ℕ).length:ℝ)-2*([x,y]:List ℕ).sum)^2 ≤ 4 := by
          rw [← sq_abs]
          have := pow_le_pow_left₀ (abs_nonneg _) e 2
          simpa only [show (([x,y]:List ℕ).length:ℝ) = 2 by norm_num,
            show (2:ℝ)^2 = 4 by norm_num] using this
        refine ⟨[x,y]::B,by simp [hB],?_,?_,?_⟩
        · intro b h
          rcases List.mem_cons.mp h with rfl | h
          · simp
          · exact hb b h
        · simp only [List.length_cons]
          omega
        · rw [List.map_cons,List.sum_cons]
          simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at e2 ⊢
          linarith only [e2,he]

end A118738Small

open A118738Small

theorem OMA.solution : OMA.R_oeis_a118738_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k n hk hn w hw hlo hhi D hv
  rcases hv with small | moments
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · obtain ⟨B, hB, hb, hl, he⟩ := ones w hw
      exact ⟨B, hB, hb, by omega, he.trans (by exact_mod_cast (show w.length ≤ 4*n by omega))⟩
    · let t := w.length - 2*n
      have ht : 2*t ≤ w.length := by unfold t; omega
      obtain ⟨B, hB, hb, hl, he⟩ := mix t w hw ht
      have he' : w.length + 2*t ≤ 4*n := by unfold t; omega
      refine ⟨B, hB, hb, ?_, he.trans (by exact_mod_cast he')⟩
      unfold t at hl
      omega
  · exact A118738Windows.word hk hn w hw hlo (by omega) moments
