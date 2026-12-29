import OMAStatements.S_opg_random_stable_roommates

/-
随机稳定室友问题。沿用 Mertens 的稳定置换求和方法，渐近估计参考
Caden Young 和 Ian Studebaker 的 Sharp Asymptotics for the Solvability
Probability of Random Stable Roommates (arXiv:2610.07741)。

这里用行列式证明逐实例的交错和恒等式。分析部分直接估计一阶多项式
近似的积分余项，最后对系数的部分和作分部求和。
-/

open OMA.S_opg_random_stable_roommates Filter Topology Finset
noncomputable section
namespace Roommates

theorem positive {n : ℕ} (hn : 2 ≤ n) (he : Even n) : 0 < solvableProb n := by
  classical
  obtain ⟨k,rfl⟩ := he
  let e : Fin (k+k) ≃ Bool × Fin k := Fintype.equivOfCardEq (by simp [two_mul])
  let m := fun v => e.symm (!(e v).1, (e v).2)
  have hm (v) : m (m v) = v := by simp [m]
  have hd (v) : m v ≠ v := by
    intro h
    have H := congrArg (fun x => (e x).1) h
    simp [m] at H
  let z : Fin (k+k-1) := ⟨0, by omega⟩
  let f (v : Fin (k+k)) : {u // u ≠ v} ≃ Fin (k+k-1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (fun u => u = v), Fintype.card_subtype_eq, Fintype.card_fin])
  let I : Instance (k+k) := fun v =>
    (f v).trans (Equiv.swap (f v ⟨m v, hd v⟩) z)
  have s : IsStableMatching I m := by
    refine ⟨hm, hd, ?_⟩
    rintro ⟨u,w,_,_,⟨hw,hu,hlt⟩,_⟩
    have hz : I u ⟨m u,hu⟩ = z := Equiv.swap_apply_left _ _
    rw [hz] at hlt
    exact Nat.not_lt_zero _ hlt
  let : Nonempty (Instance (k+k)) := ⟨I⟩
  let : Nonempty {J : Instance (k+k) // ∃ m, IsStableMatching J m} := ⟨⟨I,m,s⟩⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

def scaled (n : ℕ) := solvableProb n * (n : ℝ) ^ (1/4 : ℝ)

theorem of_eventual (h : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ n : ℕ in atTop, Even n → scaled n ∈ Set.Icc a b) :
    type_of% @OMA.S_opg_random_stable_roommates.main := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have aux : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → Even n → scaled n ∈ Set.Icc c C := by
    clear h
    have H : ∀ j, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ n : ℕ, 2 ≤ n → Even n → n < j ∨ N ≤ n → scaled n ∈ Set.Icc c C := by
      intro j
      induction j with
      | zero =>
        exact ⟨a,b,ha,hb, fun n _ he hj => hN n (by omega) he⟩
      | succ k ih =>
        obtain ⟨c,C,hc,hC,hh⟩ := ih
        by_cases h : 2 ≤ k ∧ Even k
        · have hk : 0 < scaled k := mul_pos (positive h.1 h.2)
            (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _)
          refine ⟨min c (scaled k),max C (scaled k),lt_min hc hk,
            hC.trans_le (le_max_left _ _),fun n hn he hj => ?_⟩
          by_cases eq : n = k
          · subst n
            exact ⟨min_le_right _ _,le_max_right _ _⟩
          obtain ⟨l,u⟩ := hh n hn he (by omega)
          exact ⟨(min_le_left _ _).trans l,u.trans (le_max_left _ _)⟩
        · refine ⟨c,C,hc,hC,fun n hn he hj => hh n hn he ?_⟩
          have : n ≠ k := by rintro rfl; exact h ⟨hn,he⟩
          omega
    obtain ⟨c,C,hc,hC,hh⟩ := H N
    exact ⟨c,C,hc,hC,fun n hn he => hh n hn he (by omega)⟩
  obtain ⟨c,C,hc,hC,H⟩ := aux
  refine ⟨c,C,hc,hC,fun n hn he => ?_⟩
  have hp : 0 < (n : ℝ) ^ (1/4 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact ⟨(div_le_iff₀ hp).2 (H n hn he).1,(le_div_iff₀ hp).2 (H n hn he).2⟩

open Equiv Equiv.Perm
open scoped Classical
variable {n : ℕ}
abbrev P (n : ℕ) := Perm (Fin n)

def r (I : Instance n) (x y : Fin n) : ℕ :=
  if h : y ≠ x then (I x ⟨y,h⟩).val else n

variable {I : Instance n} {b m p : P n}

lemma rinj (I : Instance n) (x : Fin n) : Function.Injective (r I x) := by
  intro y z
  unfold r
  split <;> split
  · exact fun h => congrArg Subtype.val ((I x).injective (Fin.ext h))
  · rename_i h _
    have := (I x ⟨y,h⟩).isLt
    omega
  · rename_i _ h
    have := (I x ⟨z,h⟩).isLt
    omega
  · grind

lemma rself (I : Instance n) (x y : Fin n) : r I x y ≤ r I x x := by
  simp only [r, ne_eq, not_true_eq_false, ↓reduceDIte]
  split
  · rename_i h
    have := (I x ⟨y,h⟩).isLt
    omega
  · exact le_rfl

lemma pref {x y z : Fin n} (hz : z ≠ x) : Prefers I x y z ↔ r I x y < r I x z := by
  by_cases h : y = x
  · subst y
    simp [Prefers, not_lt.mpr (rself I x z)]
  · simp [Prefers, h, hz, r]

def Free (I : Instance n) (p : P n) :=
  ∀ x y, r I x y < r I x (p x) → r I y (p y) ≤ r I y x

structure Good (I : Instance n) (p : P n) : Prop where
  ne : ∀ x, p x ≠ x
  free : Free I p
  step : ∀ x, r I x (p⁻¹ x) ≤ r I x (p x)

structure SM (I : Instance n) (m : P n) : Prop extends Good I m where
  inv : ∀ x, m (m x) = x

lemma sm_iff : SM I m ↔ IsStableMatching I m := by
  constructor
  · intro h
    refine ⟨h.inv,h.ne,?_⟩
    rintro ⟨x,y,_,_,hx,hy⟩
    exact (not_lt.mpr (h.free x y ((pref (h.ne x)).1 hx))) ((pref (h.ne y)).1 hy)
  · rintro ⟨hi,hd,h⟩
    refine ⟨⟨hd,?_,?_⟩,hi⟩
    · intro x y hx
      by_contra! hy
      exact h ⟨x,y,by rintro rfl; exact (rself I x (m x)).not_gt hx,
        by intro he; rw [he] at hx; exact lt_irrefl _ hx,
        (pref (hd x)).2 hx,(pref (hd y)).2 hy⟩
    · intro x
      rw [show m⁻¹ x = m x by apply m.injective; simp [hi]]

lemma exists_sm : (∃ m, IsStableMatching I m) ↔ ∃ m, SM I m := by
  refine ⟨?_,fun ⟨e,h⟩ => ⟨e,sm_iff.mp h⟩⟩
  rintro ⟨f,h⟩
  exact ⟨⟨f,f,h.1,h.1⟩,sm_iff.mpr h⟩

def long (p : P n) : Finset (Fin n) := (p*p).support

lemma lng (p : P n) (x) : x ∈ long p ↔ p (p x) ≠ x := by simp [long]

lemma pinv (q : P n) (x) : q (q⁻¹ x) = x := q.apply_symm_apply x
lemma invp (q : P n) (x) : q⁻¹ (q x) = x := q.symm_apply_apply x

lemma lng' (p : P n) (x) : x ∈ long p ↔ p⁻¹ x ≠ p x := by
  rw [lng, ← p.injective.ne_iff (x := p⁻¹ x), pinv, ne_comm]

@[simp] lemma lng_next (p : P n) (x) : p x ∈ long p ↔ x ∈ long p := by
  simp only [lng, p.injective.ne_iff]

@[simp] lemma lng_prev (p : P n) (x) : p⁻¹ x ∈ long p ↔ x ∈ long p := by
  rw [← lng_next p (p⁻¹ x), pinv]

def Alt (p : P n) := ∃ d : Fin n → Prop, ∀ x, x ∈ long p → (d (p x) ↔ ¬ d x)

def resolve (p : P n) (d : Fin n → Prop) [DecidablePred d] (x : Fin n) :=
  if d x then p⁻¹ x else p x

lemma resolution {d : Fin n → Prop} [DecidablePred d]
    (hd : ∀ x, x ∈ long p → (d (p x) ↔ ¬d x)) (hp : Good I p) :
    IsStableMatching I (resolve p d) := by
  have hle (x) : r I x (resolve p d x) ≤ r I x (p x) := by
    unfold resolve
    split
    · exact hp.step x
    · exact le_rfl
  have eq (x) (hx : x ∉ long p) : resolve p d x = p x := by
    rw [lng',not_ne_iff] at hx
    simp [resolve,hx]
  refine ⟨?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ long p
    · have h' := hd (p⁻¹ x) ((lng_prev p x).2 h)
      rw [pinv] at h'
      by_cases hx : d x
      · simp only [resolve,if_pos hx,if_neg (h'.mp hx),pinv]
      · simp [resolve,hx,(hd x h).mpr hx]
    · rw [eq x h, eq _ (by simpa), not_ne_iff.mp (mt (lng p x).mpr h)]
  · intro x
    unfold resolve
    split
    · intro he
      have := congrArg p he
      rw [pinv] at this
      exact hp.ne x this.symm
    · exact hp.ne x
  · rintro ⟨x,y,hxy,_,⟨hy,hx,h⟩,⟨_,hy',h'⟩⟩
    exact (hp.free x y (((pref hx).mp ⟨hy,hx,h⟩).trans_le (hle x))).not_gt
      (((pref hy').mp ⟨hxy,hy',h'⟩).trans_le (hle y))

-- b 是参照匹配。W 记录比起 b 更喜欢当前搭档的人，D 用置换的前驱作比较。
def W (I : Instance n) (b p : P n) (x : Fin n) := r I x (p x) < r I x (b x)

def D (I : Instance n) (b p : P n) (x : Fin n) := r I x (p⁻¹ x) < r I x (b x)

lemma cyc_imp (f : P n) (A : Fin n → Prop) (h : ∀ x, A x → A (f x)) (x) :
    A (f x) → A x := by
  have hh (k : ℕ) : A (f x) → A ((f^k) (f x)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply]; exact fun ha => h _ (ih ha)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos f).ne'
  have he := pow_orderOf_eq_one f
  rw [hk,pow_succ] at he
  simpa only [← mul_apply,he,one_apply] using hh k

lemma compare_root (hb : SM I b) (hp : Good I p) (x : Fin n) :
    (D I b p x ↔ r I (b x) x < r I (b x) (p (b x))) ∧
    (D I b p x ↔ r I (p⁻¹ x) (b (p⁻¹ x)) < r I (p⁻¹ x) x) ∧
    (D I b p x → r I x (p x) ≤ r I x (b x)) := by
  let L (i : Fin n) := r I i (b i) < r I i (p i)
  have a (i) (hi : L i) : D I b p (b i) := by
    unfold D
    rw [hb.inv]
    refine ((hp.step _).trans (hp.free _ _ hi)).lt_of_ne fun he => ?_
    have e := congrArg p (rinj _ _ he)
    rw [pinv] at e
    exact hi.ne (congrArg _ e)
  have c (i) (hi : D I b p i) : L (p⁻¹ i) := by
    unfold L
    rw [pinv]
    exact (hb.free _ _ hi).lt_of_ne fun he => hi.ne (congrArg _ (b.injective
      ((rinj _ _ he).trans (hb.inv i).symm)))
  have d (i) (hi : D I b p i) : L (b i) := by
    apply cyc_imp (p⁻¹ * b) L (fun j hj => c _ (a j hj))
    rw [mul_apply,hb.inv]
    exact c i hi
  have e : D I b p x ↔ L (b x) := ⟨d x, fun h => by simpa [hb.inv] using a _ h⟩
  refine ⟨by simpa [L,hb.inv] using e,?_,?_⟩
  · have : D I b p x ↔ L (p⁻¹ x) :=
      ⟨c x,cyc_imp (b * p⁻¹) (D I b p) (fun i h => a _ (c _ h)) x ∘ a _⟩
    simpa [L] using this
  · intro h
    simpa [hb.inv] using hp.free _ _ (d x h)

lemma dnext (hb : SM I b) (hp : Good I p) (x) (hx : x ∈ long p) :
    D I b p (p x) ↔ ¬ D I b p x := by
  rw [(compare_root hb hp (p x)).2.1, invp]
  exact ⟨fun h g => h.not_ge ((compare_root hb hp x).2.2 g),
    fun h => lt_of_le_of_lt (le_of_not_gt h)
      ((hp.step x).lt_of_ne ((rinj I x).ne ((lng' p x).mp hx)))⟩

lemma smD (hm : SM I m) (x) : D I b m x ↔ W I b m x := by
  unfold D W
  rw [show m⁻¹ x = m x by apply m.injective; rw [pinv,hm.inv]]

lemma worse (hb : SM I b) (hm : SM I m) (x) :
    W I b m x ↔ r I (m x) (b (m x)) < r I (m x) x := by
  rw [← smD hm, (compare_root hb hm.toGood x).2.1,
    show m⁻¹ x = m x by apply m.injective; rw [pinv,hm.inv]]

-- 在愿意离开现任搭档转向 x 的人中，y 是 x 最喜欢的一位。
def Next (I : Instance n) (m : P n) (x y : Fin n) :=
  r I y x < r I y (m y) ∧
  ∀ z, r I z x < r I z (m z) → r I x y ≤ r I x z

def Moves (I : Instance n) (b m p : P n) :=
  ∀ x, p x ≠ m x → W I b m x ∧ Next I m x (p x)

lemma next_unique {x y z} (h : Next I m x y) (g : Next I m x z) : y = z :=
  rinj I x (le_antisymm (h.2 _ g.1) (g.2 _ h.1))

lemma next_exists (hb : SM I b) (hm : SM I m) (x) (hx : W I b m x) :
    ∃ y, Next I m x y := by
  have h := ((compare_root hb hm.toGood x).1.mp ((smD hm x).mpr hx))
  obtain ⟨y,hy,g⟩ := Finset.exists_min_image
    (univ.filter fun z => r I z x < r I z (m z)) (r I x)
    ⟨b x,by simp [h]⟩
  exact ⟨y,(mem_filter.mp hy).2,fun z hz => g _ (by simp [hz])⟩

lemma next_bounds (hb : SM I b) (hm : SM I m) {x y}
    (hx : W I b m x) (h : Next I m x y) :
    r I x (m x) < r I x y ∧ r I x y ≤ r I x (b x) ∧ W I b m (m y) := by
  have a := h.2 _ ((compare_root hb hm.toGood x).1.mp ((smD hm x).mpr hx))
  have e : m x ≠ y := by
    rintro rfl
    exact h.1.ne (by rw [hm.inv])
  refine ⟨(hm.free _ _ h.1).lt_of_ne ((rinj I x).ne e),a,?_⟩
  rw [worse hb hm, hm.inv]
  rcases a.eq_or_lt with he|hl
  · rw [← show b y = x by rw [rinj _ _ he,hb.inv]] at h
    simpa [hb.inv] using h.1
  · exact (hb.free _ _ hl).trans_lt h.1


lemma of_moves (hb : SM I b) (hm : SM I m) (h : Moves I b m p) :
    Good I p ∧ Alt p ∧ (∀ x, m x = resolve p (D I b p) x) ∧
    (long p).card = 2 * (m * p).support.card := by
  have f (x) (hx : W I b m x) : p (m x) = x := by
    have hlt := (worse hb hm x).1 hx
    by_contra he
    have ht := (h (m x) (by rwa [hm.inv])).1
    unfold W at ht
    rw [hm.inv] at ht
    exact ht.not_ge hlt.le
  have g (x) (hx : p x ≠ m x) : p⁻¹ x = m x ∧ p (p x) = m (p x) ∧
      r I x (m x) < r I x (p x) ∧ r I x (p x) ≤ r I x (b x) := by
    obtain ⟨a,c⟩ := h x hx
    obtain ⟨d,e,t⟩ := next_bounds hb hm a c
    refine ⟨p.injective ((pinv _ _).trans (f _ a).symm),?_,d,e⟩
    simpa only [hm.inv] using f _ t
  have key (x) : x ∈ long p ↔ p x ≠ m x ∨ p (m x) ≠ x := by
    by_cases hx : p x = m x
    · simp [lng,hx]
    · rw [lng',(g x hx).1]
      simp [hx,Ne.symm hx]
  have good : Good I p := by
    refine ⟨?_,?_,?_⟩
    · intro x
      by_cases hx : p x = m x
      · rw [hx]; exact hm.ne x
      intro he
      have z := (h x hx).2.1
      rw [he] at z
      exact (rself I x _).not_gt z
    · intro x y hxy
      by_contra! hyx
      by_cases hx : p x = m x <;> by_cases hy : p y = m y
      · rw [hx] at hxy
        rw [hy] at hyx
        exact (hm.free _ _ hxy).not_gt hyx
      · rw [hx] at hxy
        exact hyx.not_ge ((h y hy).2.2 _ hxy)
      · rw [hy] at hyx
        exact hxy.not_ge ((h x hx).2.2 _ hyx)
      · exact (hb.free x y (hxy.trans_le (g x hx).2.2.2)).not_gt
          (hyx.trans_le (g y hy).2.2.2)
    · intro x
      by_cases hx : p x = m x
      · by_cases hy : p (m x) = x
        · rw [show p⁻¹ x = m x by apply p.injective; rw [pinv,hy],hx]
        · have e : p (p⁻¹ x) ≠ m (p⁻¹ x) := by
            rw [pinv]
            intro he
            apply hy
            calc
              p (m x) = p (m (m (p⁻¹ x))) := congrArg (fun a => p (m a)) he
              _ = x := by rw [hm.inv,pinv]
          have z := (h _ e).2.1
          rw [pinv] at z
          rw [hx]
          exact z.le
      · rw [(g x hx).1]
        exact (g x hx).2.2.1.le
  refine ⟨good, ⟨_,dnext hb good⟩,?_,?_⟩
  · intro x
    unfold resolve
    by_cases hx : p x = m x
    · rw [hx]
      split
      · rename_i hd
        by_contra he
        have hx' := (lng' p x).mpr (by rw [hx]; exact Ne.symm he)
        have hne : p (m x) ≠ x := ((key x).1 hx').resolve_left (not_not.mpr hx)
        have hl := (worse hb hm (m x)).1 (h _ (by rwa [hm.inv])).1
        rw [hm.inv] at hl
        have ht := (compare_root hb good x).2.2 hd
        rw [hx] at ht
        exact hl.not_ge ht
      · rfl
    · have hd : D I b p x := by unfold D; rw [(g x hx).1]; exact (h x hx).1
      rw [if_pos hd,(g x hx).1]
  · let s := (m*p).support
    have ms (x) : x ∈ s ↔ p x ≠ m x := by
      rw [show s = _ from rfl,mem_support,mul_apply,← m.injective.ne_iff,hm.inv]
    have mt (x) : x ∈ s.image m ↔ p (m x) ≠ x := by
      rw [mem_image]
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [hm.inv]
        exact (ms _).mp hy
      · intro he
        exact ⟨m x,(ms _).mpr (by rwa [hm.inv]),hm.inv _⟩
    have eq : long p = s ∪ s.image m := by ext x; rw [key,mem_union,ms,mt]
    have dis : Disjoint s (s.image m) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (mt x).mp hy (f _ (h _ ((ms x).mp hx)).1)
    rw [eq,card_union_of_disjoint dis,card_image_of_injective _ m.injective,two_mul]

lemma make_moves (hb : SM I b) (hp : Good I p) :
    ∃ m, SM I m ∧ Moves I b m p := by
  have H := resolution (dnext hb hp) hp
  let f := resolve p (D I b p)
  let m : P n := ⟨f,f,H.1,H.1⟩
  have hm : SM I m := sm_iff.mpr H
  have eq (x) : m x = if D I b p x then p⁻¹ x else p x := rfl
  have hle (x) : r I x (m x) ≤ r I x (p x) := by
    rw [eq]
    split
    · exact hp.step _
    · exact le_rfl
  refine ⟨m,hm,fun x hx => ?_⟩
  rw [eq] at hx
  split at hx
  · rename_i hd
    have l := (lng' p x).mpr (Ne.symm hx)
    refine ⟨?_,?_,fun z hz => by_contra fun h =>
      (hp.free x z (lt_of_not_ge h)).not_gt (hz.trans_le (hle z))⟩
    · unfold W
      rw [eq,if_pos hd]
      exact hd
    · rw [eq,if_neg (mt (dnext hb hp x l).mp (not_not.mpr hd))]
      have z := (hp.step (p x)).lt_of_ne ((rinj I _).ne
        ((lng' p _).mp ((lng_next p x).2 l)))
      rwa [invp] at z
  · exact (hx rfl).elim


-- 行列式展开中，每个非零项都对应一个稳定置换。若 m ≠ b，
-- W 的指示向量是矩阵的非零零空间向量，从而这些项相消。
def mat (I : Instance n) (b m : P n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun x y => if y = x then 1 else
    if W I b m x ∧ Next I m x (m y) then -1 else 0

lemma det_mat (hb : SM I b) (hm : SM I m) :
    (mat I b m).det = if m = b then 1 else 0 := by
  by_cases h : m = b
  · subst m
    have e : mat I b b = 1 := by
      ext i j
      simp [mat,W,Matrix.one_apply,eq_comm]
    rw [e,Matrix.det_one,if_pos rfl]
  rw [if_neg h]
  let v : Fin n → ℝ := fun x => if W I b m x then 1 else 0
  have hv : v ≠ 0 := by
    intro he
    have z (x) : ¬ W I b m x := by
      intro hx
      have := congrFun he x
      simp [v,hx] at this
    apply h
    apply Perm.ext
    intro x
    have hle := (worse hb hm (m x)).not.mp (z _)
    rw [hm.inv] at hle
    exact rinj I x (le_antisymm (not_lt.mp hle) (not_lt.mp (z x)))
  have ha : (mat I b m).mulVec v = 0 := by
    ext x
    change (∑ y, mat I b m x y * v y) = 0
    by_cases hx : W I b m x
    · obtain ⟨z,hz⟩ := next_exists hb hm x hx
      obtain ⟨lt,_,hw⟩ := next_bounds hb hm hx hz
      have ne : m z ≠ x := fun eq => lt.ne (by rw [← eq,hm.inv])
      have he (y) : Next I m x (m y) ↔ y = m z := by
        constructor
        · intro hy
          apply m.injective
          rw [hm.inv]
          exact next_unique hy hz
        · rintro rfl
          rwa [hm.inv]
      have ht (y) : mat I b m x y * v y =
          (if y = x then (1 : ℝ) else 0) - (if y = m z then 1 else 0) := by
        by_cases h1 : y = x
        · subst y
          simp [mat,v,hx,Ne.symm ne]
        by_cases h2 : y = m z
        · subst y
          simp [mat,v,hx,ne,hw,he]
        simp [mat,h1,hx,he,h2]
      simp_rw [ht]
      simp [sum_sub_distrib]
    · apply sum_eq_zero
      intro y _
      by_cases hy : y = x
      · subst y
        simp [v,hx]
      simp [mat,hy,hx]
  by_contra hne
  exact hv (Matrix.mulVec_injective_of_det_ne_zero hne (ha.trans (by simp)))

def sgn (p : P n) : ℝ := ((Perm.sign p : ℤ) : ℝ)
def wt (p : P n) := sgn p * (-1 : ℝ)^(n/2) * (-1 : ℝ)^((long p).card/2)

lemma sgn_inv (hm : SM I m) : sgn m = (-1 : ℝ)^(n/2) := by
  have h : m^2 = 1 := by ext i; rw [sq,mul_apply,hm.inv,one_apply]
  have he : IsEmpty (Function.fixedPoints m) := ⟨fun x => hm.ne _ x.2⟩
  simp [sgn,sign_of_pow_two_eq_one h]

lemma det_term (hb : SM I b) (hm : SM I m) (p : P n) :
    sgn (m*p) * ∏ i, mat I b m i ((m*p) i) =
    if Moves I b m p then wt p else 0 := by
  have e (i) : (m*p) i = i ↔ p i = m i := by
    rw [mul_apply,← m.injective.eq_iff,hm.inv]
  by_cases h : Moves I b m p
  · have hprod (i) : mat I b m i ((m*p) i) =
        if i ∈ (m*p).support then (-1 : ℝ) else 1 := by
      simp only [mem_support,ne_eq,e]
      by_cases hi : p i = m i
      · rw [(e i).2 hi]; simp [mat,hi]
      · have ne : m (p i) ≠ i := mt (e i).mp hi
        simp only [mat,Matrix.of_apply,mul_apply,if_neg ne,hm.inv,
          if_pos (h i hi),if_pos hi]
    have mul : sgn (m*p) = sgn m * sgn p := by simp [sgn]
    simp_rw [hprod]
    rw [if_pos h, ← Finset.prod_filter, show univ.filter (· ∈ (m*p).support) =
      (m*p).support by ext; simp, prod_const,mul,sgn_inv hm,wt,
      (of_moves hb hm h).2.2.2,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  · rw [if_neg h]
    unfold Moves at h
    push Not at h
    obtain ⟨i,hi,ht⟩ := h
    have a : ¬ (W I b m i ∧ Next I m i (p i)) := by tauto
    have ne : m (p i) ≠ i := mt (e i).mp hi
    rw [prod_eq_zero (mem_univ i) (by
      simp only [mat,Matrix.of_apply,mul_apply,if_neg ne,hm.inv,if_neg a]),mul_zero]

lemma row_sum (hb : SM I b) (hm : SM I m) :
    (∑ p : P n, if Moves I b m p then wt p else 0) =
      if m = b then 1 else 0 := by
  rw [← det_mat hb hm,← Matrix.det_transpose,Matrix.det_apply']
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft m)]
  exact sum_congr rfl fun p _ => det_term hb hm p

theorem mertens (I : Instance n) :
    (if ∃ m, IsStableMatching I m then (1 : ℝ) else 0) =
      ∑ p : P n, if Alt p ∧ Good I p then wt p else 0 := by
  by_cases he : ∃ m, IsStableMatching I m
  · rw [if_pos he]
    obtain ⟨b,hb⟩ := exists_sm.mp he
    let T := univ.filter (SM I)
    have hh : b ∈ T := mem_filter.mpr ⟨mem_univ _,hb⟩
    calc
      (1 : ℝ) = ∑ m ∈ T, if m = b then (1 : ℝ) else 0 := by simp [hh]
      _ = ∑ m ∈ T, ∑ p, if Moves I b m p then wt p else 0 :=
        sum_congr rfl fun m hm => (row_sum hb (mem_filter.mp hm).2).symm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        by_cases h : Good I p
        · obtain ⟨m,hm,mv⟩ := make_moves hb h
          have a := of_moves hb hm mv
          rw [if_pos ⟨a.2.1,h⟩,sum_eq_single_of_mem m (mem_filter.mpr ⟨mem_univ _,hm⟩),if_pos mv]
          intro z hz ne
          refine if_neg (fun hmv => ne ?_)
          have u := of_moves hb (mem_filter.mp hz).2 hmv
          exact Perm.ext fun x => (u.2.2.1 x).trans (a.2.2.1 x).symm
        · rw [if_neg (fun ha => h ha.2)]
          exact sum_eq_zero fun m hm =>
            if_neg fun mv => h (of_moves hb (mem_filter.mp hm).2 mv).1
  · rw [if_neg he]
    symm
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨⟨d,hd⟩,hp⟩
    exact he ⟨_,resolution hd hp⟩


def prob (p : P n) :=
  (∑ I : Instance n, if Good I p then (1 : ℝ) else 0) / Nat.card (Instance n)

theorem prob_sum (n) :
    solvableProb n = ∑ p : P n, if Alt p then wt p * prob p else 0 := by
  classical
  have h : (Nat.card {I : Instance n // ∃ m, IsStableMatching I m} : ℝ) =
      ∑ I : Instance n, if ∃ m, IsStableMatching I m then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
    simp
  unfold solvableProb
  rw [h]
  simp_rw [mertens]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro p _
  by_cases hp : Alt p
  · rw [if_pos hp,prob,← mul_div_assoc,mul_sum]
    simp only [hp,true_and,mul_ite,mul_one,mul_zero]
  · simp [hp]


open MeasureTheory

-- 排名中 a 在指定集合的所有元素之后，概率为 1 / (集合大小 + 1)。
lemma count_max {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (s : Finset α)
    (a : α) (ha : a ∉ s) :
    (∑ f : α ≃ Fin k, if ∀ y ∈ s, f y < f a then (1 : ℝ) else 0) =
      (Fintype.card (α ≃ Fin k) : ℝ) / (s.card + 1 : ℝ) := by
  let t := insert a s
  have hat : a ∈ t := mem_insert_self _ _
  let F (x : α) (f : α ≃ Fin k) : ℝ := if ∀ y ∈ t, f y ≤ f x then 1 else 0
  have hF (f : α ≃ Fin k) : (∑ x ∈ t, F x f) = 1 := by
    obtain ⟨y,hy,h⟩ := exists_max_image t f ⟨a,hat⟩
    rw [sum_eq_single_of_mem y hy]
    · exact if_pos h
    · intro z hz ne
      exact if_neg (fun hh => ne (f.injective (le_antisymm (h _ hz) (hh _ hy))))
  have hG (x) (hx : x ∈ t) : (∑ f, F x f) = ∑ f, F a f := by
    let e := Equiv.swap a x
    have mem (y) (hy : y ∈ t) : e y ∈ t := by
      by_cases h : y = a
      · simpa [h,e]
      by_cases g : y = x
      · simpa [g,e]
      rwa [show e y = y from swap_apply_of_ne_of_ne h g]
    rw [← Equiv.sum_comp (e.equivCongr (Equiv.refl (Fin k))) (F x)]
    refine sum_congr rfl fun f _ => ?_
    have iff : (∀ y ∈ t, f (e y) ≤ f a) ↔ ∀ y ∈ t, f y ≤ f a :=
      ⟨fun h y hy => by simpa [e] using h (e y) (mem _ hy),fun h y hy => h _ (mem _ hy)⟩
    simp only [F,equivCongr_apply_apply,Equiv.refl_apply,
      show e.symm = e from rfl, show e x = a from swap_apply_right _ _,iff]
  have h : (∑ x ∈ t, ∑ f, F x f) = (Fintype.card (α ≃ Fin k) : ℝ) := by
    rw [sum_comm]; simp [hF]
  rw [sum_congr rfl hG,sum_const,nsmul_eq_mul, show t.card = s.card+1 from
    card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,mul_comm] at h
  rw [eq_div_iff (by positivity),← h]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  have iff : (∀ y ∈ s, f y < f a) ↔ ∀ y ∈ t, f y ≤ f a := by
    simp only [t,forall_mem_insert,le_refl,true_and]
    exact ⟨fun h y hy => (h y hy).le,fun h y hy =>
      (h y hy).lt_of_ne (f.injective.ne (by rintro rfl; contradiction))⟩
  simp only [F,iff]

abbrev Row (x : Fin n) := {u : Fin n // u ≠ x} ≃ Fin (n-1)
def before (x a : Fin n) (s : Finset (Fin n)) (f : Row x) :=
  ∀ y ∈ s, (if h : y ≠ x then (f ⟨y,h⟩).val else n) <
    (if h : a ≠ x then (f ⟨a,h⟩).val else n)

lemma count_row (x a : Fin n) (s : Finset (Fin n)) (hx : x ∉ s) (ha : a ∉ s) (hne : a ≠ x) :
    (∑ f : Row x, if before x a s f then (1 : ℝ) else 0) =
    (Fintype.card (Row x) : ℝ) / (s.card + 1 : ℝ) := by
  have hs (y) (hy : y ∈ s) : y ≠ x := by rintro rfl; contradiction
  have hc : (s.subtype (· ≠ x)).card = s.card := by
    rw [Finset.card_subtype,filter_true_of_mem hs]
  have H := count_max (k := n-1) (s.subtype (· ≠ x)) ⟨a,hne⟩ (by simpa)
  rw [hc] at H
  rw [← H]
  refine sum_congr rfl fun f _ => ?_
  have iff : before x a s f ↔ ∀ y ∈ s.subtype (· ≠ x), f y < f ⟨a,hne⟩ := by
    simp only [before,dif_pos hne,mem_subtype]
    constructor
    · rintro h ⟨y,hy⟩ hys
      have hh := h y hys
      rwa [dif_pos hy] at hh
    · intro h y hy
      rw [dif_pos (hs _ hy)]
      exact h ⟨y,hs _ hy⟩ hy
  simp only [iff]

abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)
abbrev Vec (n : ℕ) := Fin n → ℝ
def mon (s : Rows n) (x : Vec n) := ∏ i, x i ^ (s i).card
def allBefore (p : P n) (s : Rows n) (I : Instance n) :=
  ∀ i, ∀ y ∈ s i, r I i y < r I i (p i)

lemma mon_cube (s : Rows n) :
    (∫ x in Set.Icc (0 : Vec n) 1, mon s x) = ∏ i, 1 / ((s i).card + 1 : ℝ) := by
  have E : Set.Icc (0 : Vec n) 1 = Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1) :=
    Set.pi_univ_Icc _ _ |>.symm
  rw [E, volume_pi, Measure.restrict_pi_pi]
  unfold mon
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ (s i).card)]
  refine prod_congr rfl fun i _ => ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp

lemma count_rows (s : Rows n) (hp : ∀ i, p i ≠ i)
    (hs : ∀ i, i ∉ s i ∧ p i ∉ s i) :
    (∑ I : Instance n, if allBefore p s I then (1 : ℝ) else 0) =
      (Nat.card (Instance n) : ℝ) * ∫ x in Set.Icc (0 : Vec n) 1, mon s x := by
  let U (i : Fin n) (f : Row i) : ℝ := if before i (p i) (s i) f then 1 else 0
  have h (I : Instance n) :
      (if allBefore p s I then (1 : ℝ) else 0) = ∏ i, U i (I i) := by
    by_cases h : allBefore p s I
    · rw [if_pos h]
      exact (prod_eq_one fun i _ => if_pos (show before i (p i) (s i) (I i) from h i)).symm
    rw [if_neg h]
    change ¬ ∀ i, before i (p i) (s i) (I i) at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (show U i (I i) = 0 from if_neg hi)).symm
  simp_rw [h]
  rw [← Fintype.prod_sum U,mon_cube,Nat.card_eq_fintype_card,Fintype.card_pi,
    Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_one_div]
  exact count_row _ _ _ (hs i).1 (hs i).2 (hp i)


def more (s : Rows n) (i j : Fin n) : Rows n := Function.update s i (insert j (s i))

lemma mon_more (s : Rows n) {i j} (h : j ∉ s i) (x) :
    mon (more s i j) x = mon s x * x i := by
  unfold mon
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun z => x z ^ (s z).card) (mem_univ i)]
  rw [mul_assoc]
  congr 1
  · apply prod_congr rfl
    intro y hy
    rw [more,Function.update_of_ne (mem_erase.mp hy).1]
  · rw [more,Function.update_self,card_insert_of_notMem h,pow_succ]

lemma before_more (s : Rows n) (i j) :
    allBefore p (more s i j) I ↔ allBefore p s I ∧ r I i j < r I i (p i) := by
  constructor
  · intro h
    refine ⟨?_,h i j (by simp [more])⟩
    intro y z hz
    apply h
    by_cases hy : y = i
    · subst y; simp [more,hz]
    simp [more,hy,hz]
  · rintro ⟨h,hh⟩ y
    by_cases hy : y = i
    · subst y; simpa [more] using And.intro hh (h i)
    simpa [more,hy] using h y

abbrev Edges (n) := Finset (Fin n × Fin n)
def edges (p : P n) : Edges n :=
  univ.filter fun e => e.1 < e.2 ∧ p e.1 ≠ e.2 ∧ p e.2 ≠ e.1

def kernel (t : Edges n) (x : Vec n) := ∏ e ∈ t, (1 - x e.1 * x e.2)
def clearOf (p : P n) (t : Edges n) (I : Instance n) :=
  ∀ e ∈ t, ¬ (r I e.1 e.2 < r I e.1 (p e.1) ∧ r I e.2 e.1 < r I e.2 (p e.2))

-- 加入一条边时减去两个端点互相偏好的情形，积分中相应多出因子 1 - xᵢ xⱼ。
lemma integral_clear (hp : ∀ i, p i ≠ i) (t : Edges n) (ht : t ⊆ edges p)
    (s : Rows n) (hs : ∀ i, i ∉ s i ∧ p i ∉ s i)
    (hn : ∀ e ∈ t, e.2 ∉ s e.1 ∧ e.1 ∉ s e.2) :
    (∑ I : Instance n, if allBefore p s I ∧ clearOf p t I then (1 : ℝ) else 0) =
      (Nat.card (Instance n) : ℝ) *
       ∫ x in Set.Icc (0 : Vec n) 1, mon s x * kernel t x := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [clearOf,kernel] using count_rows s hp hs
  | @insert e t he ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨hij,hi,hj⟩ := (mem_filter.mp (ht (mem_insert_self _ _))).2
    change i < j at hij
    change p i ≠ j at hi
    change p j ≠ i at hj
    have hji := hij.ne'
    have hij' := hij.ne
    have hsub := (subset_insert (i,j) t).trans ht
    have hh := hn _ (mem_insert_self _ _)
    let u := more (more s i j) j i
    have hu : ∀ z, z ∉ u z ∧ p z ∉ u z := by
      intro z
      by_cases h : z = i
      · subst z; simp [u,more,hij',hi,hs]
      by_cases g : z = j
      · subst z; simp [u,more,hji,hj,hs]
      simp [u,more,h,g,hs]
    have hn' : ∀ e ∈ t, e.2 ∉ s e.1 ∧ e.1 ∉ s e.2 :=
      fun e h => hn _ (mem_insert_of_mem h)
    have hv : ∀ e ∈ t, e.2 ∉ u e.1 ∧ e.1 ∉ u e.2 := by
      rintro ⟨a,b⟩ h
      have hlt : a < b := (mem_filter.mp (hsub h)).2.1
      have hab : (a,b) ≠ (i,j) := fun eq => he (eq ▸ h)
      have hab' : (a,b) ≠ (j,i) := by simp; omega
      have h0 : b ∉ s a ∧ a ∉ s b := hn' _ h
      simp only [u,more,Function.update_apply]
      simp only [ne_eq,Prod.mk.injEq] at hab hab'
      split_ifs <;> grind
    have int (v : Rows n) :
        IntegrableOn (fun x => mon v x * kernel t x) (Set.Icc (0 : Vec n) 1) := by
      apply Continuous.integrableOn_Icc
      unfold mon kernel
      fun_prop
    have monu (x) : mon u x = mon s x * x i * x j := by
      dsimp [u]
      rw [mon_more _ (show i ∉ more s i j j by simpa [more,hji] using hh.2),mon_more _ hh.1]
    have eq (x : Vec n) : mon s x * kernel (insert (i,j) t) x =
        mon s x * kernel t x - mon u x * kernel t x := by
      rw [monu,kernel,kernel,prod_insert he]
      ring
    simp_rw [eq]
    rw [integral_sub (int s) (int u),mul_sub,← ih hsub s hs hn',← ih hsub u hu hv,
      ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    simp only [clearOf,forall_mem_insert,u,before_more]
    by_cases h : allBefore p s I <;>
      by_cases a : r I i j < r I i (p i) <;>
      by_cases b : r I j i < r I j (p j) <;>
      by_cases c : ∀ e ∈ t, ¬ (r I e.1 e.2 < r I e.1 (p e.1) ∧ r I e.2 e.1 < r I e.2 (p e.2)) <;>
      simp only [h,a,b,c,true_and,false_and,not_true_eq_false,not_false_eq_true,
        and_false,and_true,↓reduceIte,sub_zero,sub_self]

def initial (p : P n) : Rows n := fun i => if i ∈ long p then {p⁻¹ i} else ∅

lemma exact_integral (hp : ∀ i, p i ≠ i) :
    prob p = ∫ x in Set.Icc (0 : Vec n) 1, mon (initial p) x * kernel (edges p) x := by
  have h (i j) : j ∈ initial p i ↔ i ∈ long p ∧ p j = i := by
    unfold initial
    split
    · rename_i h
      simp only [mem_singleton,h,true_and,← p.injective.eq_iff (a := j) (b := p⁻¹ i),pinv]
    · rename_i hi; simp [hi]
  have hs (i) : i ∉ initial p i ∧ p i ∉ initial p i := by
    rw [h,h,lng]; exact ⟨fun a => hp _ a.2,fun a => a.1 a.2⟩
  have hn : ∀ e ∈ edges p, e.2 ∉ initial p e.1 ∧ e.1 ∉ initial p e.2 := by
    intro e he
    obtain ⟨_,a,b⟩ := (mem_filter.mp he).2
    rw [h,h]; tauto
  have iff (I : Instance n) : Good I p ↔ allBefore p (initial p) I ∧ clearOf p (edges p) I := by
    constructor
    · intro hg
      refine ⟨fun i y hy => ?_,fun e _ g => (hg.free _ _ g.1).not_gt g.2⟩
      obtain ⟨hi,e⟩ := (h _ _).mp hy
      rw [show y = p⁻¹ i by apply p.injective; rw [e,pinv]]
      exact (hg.step i).lt_of_ne ((rinj I i).ne ((lng' p i).1 hi))
    · rintro ⟨a,b⟩
      refine ⟨hp,?_,?_⟩
      · intro i j hij
        by_contra! hji
        have h1 : p i ≠ j := fun e => hij.ne (by rw [e])
        have h2 : p j ≠ i := fun e => hji.ne (by rw [e])
        rcases lt_trichotomy i j with ht|ht|ht
        · exact b (i,j) (by simp [edges,ht,h1,h2]) ⟨hij,hji⟩
        · subst j; exact (rself I _ _).not_gt hij
        · exact b (j,i) (by simp [edges,ht,h1,h2]) ⟨hji,hij⟩
      · intro i
        by_cases hi : i ∈ long p
        · exact (a i _ (by simp [initial,hi])).le
        rw [not_ne_iff.mp (mt (lng' p i).mpr hi)]
  unfold prob
  simp_rw [iff]
  rw [integral_clear hp (edges p) (Subset.refl _) _ hs hn]
  have ne (i : Fin n) : Nonempty (Row i) :=
    ⟨Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (fun u => u = i),Fintype.card_subtype_eq,Fintype.card_fin])⟩
  have hpos : (0:ℝ) < Nat.card (Instance n) := Nat.cast_pos.mpr Nat.card_pos
  exact mul_div_cancel_left₀ _ hpos.ne'

namespace Analysis


open ProbabilityTheory Real

-- 用矩母函数识别指数加权后坐标之和的分布，从一维 Gamma 积分求出所有所需矩。
lemma laplace_unique {μ ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, t < 1 → f t ≠ 0)
    (hμ : ∀ t, t < 1 → mgf id μ t = f t)
    (hν : ∀ t, t < 1 → mgf id ν t = f t) : μ = ν := by
  have aux (ρ : Measure ℝ) (h : ∀ t, t < 1 → mgf id ρ t = f t) :
      IsFiniteMeasure ρ ∧ AnalyticOnNhd ℂ (complexMGF id ρ) {z | z.re < 1} := by
    have h1 (t) (ht : t < 1) : Integrable (fun x : ℝ => exp (t * id x)) ρ :=
      Integrable.of_integral_ne_zero ((h _ ht).trans_ne (hf _ ht))
    refine ⟨by simpa [integrable_const_iff] using h1 0 zero_lt_one,?_⟩
    exact analyticOnNhd_complexMGF.mono fun z hz =>
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (gt_mem_nhds hz)
        (fun t ht => h1 t ht))
  obtain ⟨h1,a⟩ := aux μ hμ
  obtain ⟨h2,b⟩ := aux ν hν
  have eq : Set.EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re < 1} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq a b
      ((convex_Iio (1:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := 0) (by simp)
    have h : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
      apply Filter.Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx
      rw [complexMGF_ofReal,complexMGF_ofReal,hμ x hx,hν x hx]
    rw [frequently_iff_seq_forall] at h ⊢
    obtain ⟨s,hs,he⟩ := h
    refine ⟨fun k => (s k : ℂ),?_,he⟩
    rw [tendsto_nhdsWithin_iff] at hs ⊢
    exact ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hs.1,
      hs.2.mono fun i hi => by simpa using hi⟩
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I,← complexMGF_id_mul_I]
  exact eq (by simp)

def tilt {α : Type} [MeasurableSpace α] (μ : Measure α) (w S : α → ℝ) :=
  (μ.withDensity fun x => ENNReal.ofReal (w x * exp (-S x))).map S

lemma tilt_int {α : Type} [MeasurableSpace α] {μ : Measure α} {w S : α → ℝ}
    (hw : Measurable w) (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hs : Measurable S)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂tilt μ w S) = ∫ x, w x * exp (-S x) * f (S x) ∂μ := by
  unfold tilt
  rw [integral_map hs.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

lemma tilt_mgf {α : Type} [MeasurableSpace α] {μ : Measure α} {w S : α → ℝ}
    (hw : Measurable w) (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hs : Measurable S) (t : ℝ) :
    mgf id (tilt μ w S) t = ∫ x, w x * exp (-((1-t) * S x)) ∂μ := by
  unfold mgf
  rw [tilt_int hw hn hs _ (by fun_prop)]
  simp_rw [id_eq,mul_assoc,← exp_add]
  congr 1
  ext; ring_nf

lemma tilt_gauss {α : Type} [MeasurableSpace α] {μ : Measure α} {w S : α → ℝ}
    (hw : Measurable w) (hn : ∀ᵐ x ∂μ, 0 ≤ w x) (hs : Measurable S) :
    (∫ y, exp (y - y^2/2) ∂tilt μ w S) = ∫ x, w x * exp (-(S x)^2/2) ∂μ := by
  rw [tilt_int hw hn hs _ (by fun_prop)]
  simp_rw [mul_assoc,← exp_add]
  congr 1
  ext; ring_nf

open scoped Nat
lemma gamma_int (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Set.Ici 0, x ^ k * exp (-(r*x))) = (k ! : ℝ) / r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < k+1 by positivity) hr
  rw [add_sub_cancel_right,← Nat.cast_succ,Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Nat.cast_succ,Real.Gamma_nat_eq_factorial] at h
  rw [integral_Ici_eq_integral_Ioi,h]
  simp [div_eq_mul_inv,mul_comm]


def J (l : ℕ) := (2 : ℝ)^l * l ! / (2*l) !

lemma Jpos (l) : 0 < J l := by unfold J; positivity

lemma Js (l : ℕ) : J (l+1) = J l / (2*l+1 : ℝ) := by
  unfold J
  rw [show 2*(l+1) = 2*l+1+1 by omega,Nat.factorial_succ (2*l+1),
    Nat.factorial_succ (2*l),Nat.factorial_succ l,pow_succ]
  push_cast
  field_simp
  ring

lemma gauss_int (l : ℕ) :
    (∫ x : ℝ in Set.Ici 0, x ^ (2*l+1) * exp (-x^2/2)) =
    (((2*l+1) !) : ℝ) * J (l+1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (0:ℝ) < 2) (by push_cast; linarith : (-1:ℝ) < ((2*l+1:ℕ) : ℝ))
    (by norm_num : (0:ℝ) < 1/2)
  rw [show (((2*l+1:ℕ):ℝ)+1)/2 = l+1 by push_cast; ring,
    neg_div,show (((2*l+1:ℕ):ℝ)+1)/2 = l+1 by push_cast; ring,
    Gamma_nat_eq_factorial,rpow_neg (by norm_num),← Nat.cast_succ,rpow_natCast] at h
  simp only [rpow_natCast,rpow_two,show ∀ x : ℝ, -(1/2)*x^2 = -x^2/2 by intro; ring] at h
  rw [integral_Ici_eq_integral_Ioi,h,Js,J,Nat.factorial_succ (2*l),pow_succ]
  push_cast
  field_simp
  rw [← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow]

abbrev Exps (n : ℕ) := Fin n → ℕ
def M (a : Exps n) (x : Vec n) := ∏ i, x i ^ a i
def S (x : Vec n) := ∑ i, x i
def A (a : Exps n) := ∏ i, ((a i) ! : ℝ)
def G (a : Exps n) (x : Vec n) := M a x * exp (-(S x)^2/2)
def orth (n : ℕ) := (volume : Measure (Vec n)).restrict (Set.Ici 0)

lemma lap (a : Exps n) {t : ℝ} (ht : 0 < t) :
    (∫ x, M a x * exp (-(t * S x)) ∂orth n) = A a / t^(n+∑ i,a i) := by
  have E : Set.Ici (0 : Vec n) = Set.univ.pi (fun _ : Fin n => Set.Ici (0:ℝ)) :=
    (Set.pi_univ_Ici _).symm
  rw [orth,E,volume_pi,Measure.restrict_pi_pi]
  simp only [M,S,mul_sum,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ a i * exp (-(t*x)))]
  simp_rw [gamma_int _ ht]
  rw [prod_div_distrib,prod_pow_eq_pow_sum]
  simp [A,sum_add_distrib,add_comm]

lemma Gint (a : Exps n) {l : ℕ} (hl : n + ∑ i, a i = 2 * (l+1)) :
    (∫ x, G a x ∂orth n) = A a * J (l+1) := by
  let k := 2*l+1
  let v := (volume : Measure ℝ).restrict (Set.Ici 0)
  let w (x : ℝ) := (A a / (k ! : ℝ)) * x^k
  have hp : 0 < A a := by unfold A; exact Finset.prod_pos (by intros; positivity)
  have hn : ∀ᵐ x ∂orth n, 0 ≤ M a x := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Vec n)))] with x hx
    exact prod_nonneg fun i _ => pow_nonneg (hx i) _
  have hn' : ∀ᵐ x ∂v, 0 ≤ w x := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:ℝ)))] with x hx
    exact mul_nonneg (by positivity) (pow_nonneg hx _)
  have hm : Measurable (M a) := by unfold M; fun_prop
  have hs : Measurable (S (n:=n)) := by unfold S; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have eq : tilt (orth n) (M a) S = tilt v w id := by
    apply laplace_unique (f := fun t => A a / (1-t)^(k+1))
    · intro t ht
      exact (div_pos hp (pow_pos (sub_pos.mpr ht) _)).ne'
    · intro t ht
      rw [tilt_mgf hm hn hs,lap a (sub_pos.mpr ht),hl,show 2*(l+1) = k+1 by unfold k; omega]
    · intro t ht
      rw [tilt_mgf hw hn' measurable_id]
      simp only [w,id_eq,mul_assoc]
      rw [integral_const_mul,gamma_int k (sub_pos.mpr ht)]
      field_simp
  unfold G
  rw [← tilt_gauss hm hn hs,eq,tilt_gauss hw hn' measurable_id]
  simp only [w,id_eq,mul_assoc]
  rw [integral_const_mul,gauss_int l]
  dsimp [k]
  field_simp


def refM (a : Exps n) (l : ℕ) := (orth n).withDensity fun x => ENNReal.ofReal (G a x / J l)

lemma g_nonneg (a : Exps n) : ∀ᵐ x ∂orth n, 0 ≤ G a x := by
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Vec n)))] with x hx
  exact mul_nonneg (prod_nonneg fun i _ => pow_nonneg (hx i) _) (exp_pos _).le

lemma ref_int (a : Exps n) (l : ℕ) (f : Vec n → ℝ) :
    (∫ x, f x ∂refM a l) = (∫ x, G a x * f x ∂orth n) / J l := by
  unfold refM
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold G M S; fun_prop)
    (by simp),← integral_div]
  apply integral_congr_ae
  filter_upwards [g_nonneg a] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg hx (Jpos l).le),smul_eq_mul,div_mul_eq_mul_div]

lemma ref_nn (a : Exps n) (l : ℕ) : ∀ᵐ x ∂refM a l, 0 ≤ x := by
  exact (ae_restrict_mem (measurableSet_Ici (a := (0 : Vec n)))).filter_mono
    (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))

structure Std (a : Exps n) (l : ℕ) : Prop where
  pos : 0 < l
  dim : n + ∑ i, a i = 2 * l
  small : ∀ i, a i ≤ 1

lemma valA {a : Exps n} {l} (h : Std a l) : A a = 1 := by
  apply prod_eq_one
  intro i _
  have hh := h.small i
  rcases show a i = 0 ∨ a i = 1 by omega with e|e <;> simp [e]

lemma ref_prob {a : Exps n} {l} (h : Std a l) : IsProbabilityMeasure (refM a l) := by
  have hh := h.pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have H := ref_int a (k+1) (fun _ => 1)
  simp only [integral_const,smul_eq_mul,mul_one] at H
  rw [Gint a h.dim,valA h,one_mul,div_self (Jpos _).ne'] at H
  exact isProbabilityMeasure_iff_real.mpr H

def up (a : Exps n) (i : Fin n) : Exps n := fun j => a j + if j = i then 1 else 0
lemma upsum (a : Exps n) (i) : (∑ j, up a i j) = (∑ j, a j) + 1 := by
  simp [up,sum_add_distrib]

lemma upG (a : Exps n) (i) (x) : G (up a i) x = G a x * x i := by
  unfold G M up
  simp_rw [pow_add,prod_mul_distrib]
  simp [mul_right_comm]

lemma upA (a : Exps n) (i) : A (up a i) = A a * ((a i : ℝ) + 1) := by
  have e (j) : ((up a i j) ! : ℝ) = ((a j) ! : ℝ) * if j = i then ((a i : ℝ) + 1) else 1 := by
    by_cases h : j = i
    · subst j; simp [up,Nat.factorial_succ,mul_comm]
    simp [up,h]
  simp only [A,e,prod_mul_distrib]
  simp

def pair (a : Exps n) (i j : Fin n) := ((a i:ℝ)+1) * ((up a i j : ℝ)+1)
def raise2 (a : Exps n) (i j : Fin n) := up (up a i) j
lemma raw2 (a : Exps n) {l : ℕ} (h : n + ∑ i, a i = 2*l) (i j : Fin n) :
    (∫ x, G a x * (x i * x j) ∂orth n) = A a * pair a i j * J (l+1) := by
  have e : n + ∑ k, up (up a i) j k = 2*(l+1) := by rw [upsum,upsum]; omega
  simpa only [upG,upA,pair,mul_assoc] using Gint _ e

variable {a : Exps n} {l : ℕ}
lemma moment2 (h : Std a l) (i j : Fin n) :
    (∫ x, x i * x j ∂refM a l) = pair a i j / (2*l+1 : ℝ) := by
  rw [ref_int,raw2 _ h.dim,valA h,Js]
  have := Jpos l
  field_simp

lemma moment4 (h : Std a l) (i j k m : Fin n) :
    (∫ x, x i * x j * (x k * x m) ∂refM a l) =
      pair a i j * pair (raise2 a i j) k m / ((2*l+1 : ℝ)*(2*l+3)) := by
  have e : n + ∑ r, up (up a i) j r = 2*(l+1) := by rw [upsum,upsum]; have := h.dim; omega
  have E (x : Vec n) : G a x * (x i * x j * (x k * x m)) =
      G (up (up a i) j) x * (x k * x m) := by simp [upG,mul_assoc]
  rw [ref_int]
  simp_rw [E]
  rw [raw2 _ e,upA,upA,valA h,Js,Js]
  unfold pair raise2
  push_cast
  rw [show (2*((l:ℝ)+1)+1) = 2*l+3 by ring]
  have := Jpos l
  field_simp


lemma moment6 (h : Std a l) (i : Fin n) :
    (∫ x, x i ^ 6 ∂refM a l) =
      pair a i i * pair (raise2 a i i) i i * pair (raise2 (raise2 a i i) i i) i i /
        ((2*l+1 : ℝ)*(2*l+3)*(2*l+5)) := by
  have e : n + ∑ r, up (up (up (up a i) i) i) i r = 2*(l+2) := by
    rw [upsum,upsum,upsum,upsum]; have := h.dim; omega
  have E (x : Vec n) : G a x * x i ^ 6 =
      G (up (up (up (up a i) i) i) i) x * (x i * x i) := by simp only [upG]; ring
  rw [ref_int]
  simp_rw [E]
  rw [raw2 _ e,upA,upA,upA,upA,valA h,Js,Js,Js]
  unfold pair raise2
  push_cast
  rw [show (2*((l:ℝ)+1)+1) = 2*l+3 by ring,show (2*((l:ℝ)+2)+1) = 2*l+5 by ring]
  have := Jpos l
  field_simp

lemma pair_pos (a : Exps n) (i j) : 0 < pair a i j := by unfold pair; positivity

lemma pairop (a : Exps n) {k : ℕ} (h : ∀ i, a i ≤ k) (i j : Fin n) :
    pair a i j ≤ ((k:ℝ)+1)*(k+2) := by
  have hj : up a i j ≤ k+1 := by
    unfold up
    have := h j
    split <;> omega
  unfold pair
  gcongr ?_ * ?_
  · gcongr; exact h _
  · have : (up a i j : ℝ) ≤ k+1 := by exact_mod_cast hj
    linarith

lemma small_raise (h : Std a l) (i j k : Fin n) : raise2 a i j k ≤ 3 := by
  unfold raise2 up
  have := h.small k
  split_ifs <;> omega

lemma moment2_int (h : Std a l) (i j) :
    Integrable (fun x => x i * x j) (refM a l) := by
  apply Integrable.of_integral_ne_zero
  rw [moment2 h]
  exact (div_pos (pair_pos _ _ _) (by positivity)).ne'

lemma moment4_int (h : Std a l) (i j k m) :
    Integrable (fun x => x i * x j * (x k * x m)) (refM a l) := by
  apply Integrable.of_integral_ne_zero
  rw [moment4 h]
  exact (div_pos (mul_pos (pair_pos _ _ _) (pair_pos _ _ _)) (by positivity)).ne'

lemma fourth (h : Std a l) (i) :
    Integrable (fun x => x i ^ 4) (refM a l) ∧
      (∫ x, x i ^ 4 ∂refM a l) ≤ 120/(n:ℝ)^2 := by
  have e : (fun x : Vec n => x i ^ 4) = (fun x => x i * x i * (x i * x i)) := by ext; ring
  rw [e]
  refine ⟨moment4_int h _ _ _ _,?_⟩
  rw [moment4 h]
  have hn : (n:ℝ) ≤ 2*l := by exact_mod_cast (show n ≤ 2*l by have := h.dim; omega)
  have nn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h1 : pair a i i ≤ 6 := by convert pairop a h.small i i using 1; norm_num
  have h2 : pair (raise2 a i i) i i ≤ 20 := by
    convert pairop _ (small_raise h i i) i i using 1; norm_num
  rw [show (120:ℝ) = 6*20 by norm_num,sq]
  have := pair_pos a i i
  have := pair_pos (raise2 a i i) i i
  gcongr <;> linarith

lemma sixth (h : Std a l) (i) :
    Integrable (fun x => x i ^ 6) (refM a l) ∧
      (∫ x, x i ^ 6 ∂refM a l) ≤ 5040/(n:ℝ)^3 := by
  have hn : (n:ℝ) ≤ 2*l := by exact_mod_cast (show n ≤ 2*l by have := h.dim; omega)
  have nn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have p1 := pair_pos a i i
  have p2 := pair_pos (raise2 a i i) i i
  have p3 := pair_pos (raise2 (raise2 a i i) i i) i i
  constructor
  · apply Integrable.of_integral_ne_zero
    rw [moment6 h]
    positivity
  rw [moment6 h]
  have h1 : pair a i i ≤ 6 := by convert pairop a h.small i i using 1; norm_num
  have h2 : pair (raise2 a i i) i i ≤ 20 := by
    convert pairop _ (small_raise h i i) i i using 1; norm_num
  have hm (k) : raise2 (raise2 a i i) i i k ≤ 5 := by
    have := small_raise h i i k
    simp only [raise2, up] at *
    split_ifs at * <;> omega
  have h3 : pair (raise2 (raise2 a i i) i i) i i ≤ 42 := by
    convert pairop _ hm i i using 1; norm_num
  rw [show (5040:ℝ) = 6*20*42 by norm_num,pow_succ,sq]
  gcongr <;> linarith


def Q (p : P n) (c : Vec n) (x : Vec n) := ∑ i, c i * (x i * x (p i))
def B (p : P n) (c : Vec n) (a : Exps n) (l : ℕ) :=
  ∑ i, c i * (pair a i (p i) / (2*l+1 : ℝ))

lemma Q_int (h : Std a l) (p : P n) (c) : Integrable (Q p c) (refM a l) :=
  integrable_finsetSum _ fun i _ => (moment2_int h _ _).const_mul (c i)

lemma Q_mean (h : Std a l) (p : P n) (c) :
    (∫ x, Q p c x ∂refM a l) = B p c a l := by
  unfold Q B
  rw [integral_finsetSum _ (fun i _ => (moment2_int h i (p i)).const_mul (c i))]
  simp_rw [integral_const_mul,moment2 h]

-- 两个乘积没有公共下标时协方差非正。每一项最多有三项需要单独估计。
lemma Q_var (h : Std a l) (p : P n) (c : Vec n) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (t : ℝ) :
    Integrable (fun x => (Q p c x - t)^2) (refM a l) ∧
    (∫ x, (Q p c x - t)^2 ∂refM a l) ≤ 360 / n + (B p c a l - t)^2 := by
  let _ := ref_prob h
  let μ := refM a l
  let U (i : Fin n) := c i * (pair a i (p i) / (2*l+1 : ℝ))
  let V (i j : Fin n) (x : Vec n) := c i * c j * (x i * x (p i) * (x j * x (p j)))
  have hV (i j) : Integrable (V i j) μ :=
    (moment4_int h i (p i) j (p j)).const_mul _
  have u (i) : 0 ≤ U i :=
    mul_nonneg (hc i).1 (div_nonneg (pair_pos _ _ _).le (by positivity))
  have nle : (n:ℝ) ≤ 2*l := by exact_mod_cast (show n ≤ 2*l by have := h.dim; omega)
  have hcov (i) :
      (∑ j, ∫ x, V i j x ∂μ) ≤ (∑ j, U i * U j) + 360 / (n:ℝ)^2 := by
    let s : Finset (Fin n) := {i,p i,p⁻¹ i}
    have hs : s.card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    have hh (j) : (∫ x, V i j x ∂μ) ≤ U i * U j + if j ∈ s then 120 / (n:ℝ)^2 else 0 := by
      dsimp [V,μ]
      rw [integral_const_mul,moment4 h]
      have hp := pair_pos a i (p i)
      have hp' := pair_pos a j (p j)
      have hp'' := pair_pos (raise2 a i (p i)) j (p j)
      by_cases hj : j ∈ s
      · rw [if_pos hj]
        apply le_add_of_nonneg_of_le (mul_nonneg (u _) (u _))
        have h1 : pair a i (p i) ≤ 6 := by convert pairop a h.small i (p i) using 1; norm_num
        have h2 : pair (raise2 a i (p i)) j (p j) ≤ 20 := by
          convert pairop _ (small_raise h i (p i)) j (p j) using 1; norm_num
        have h3 : c i * c j ≤ 1 := mul_le_one₀ (hc _).2 (hc _).1 (hc _).2
        rw [show (120:ℝ) = 6*20 by norm_num,sq]
        apply le_trans (mul_le_of_le_one_left (by positivity) h3)
        gcongr <;> linarith
      rw [if_neg hj,add_zero]
      have hji : j ≠ i := by intro e; simp [s,e] at hj
      have hjp : j ≠ p i := by intro e; simp [s,e] at hj
      have hpji : p j ≠ i := by
        intro he
        have he' : j = p⁻¹ i := p.injective (by rw [he]; exact (p.apply_symm_apply i).symm)
        exact hj (by simp [s,he'])
      have ep : pair (raise2 a i (p i)) j (p j) = pair a j (p j) := by
        simp [pair,raise2,up,hji,hjp,hpji,p.injective.ne hji]
      rw [ep]
      have e : U i * U j = c i * c j * (pair a i (p i) * pair a j (p j) /
          ((2*l+1:ℝ)*(2*l+1))) := by unfold U; field_simp
      rw [e]
      have hi := (hc i).1
      have hj' := (hc j).1
      gcongr; linarith
    apply le_trans (sum_le_sum (fun j _ => hh j))
    rw [sum_add_distrib,← sum_filter,show univ.filter (· ∈ s) = s by ext; simp,
      sum_const,nsmul_eq_mul]
    apply add_le_add_right
    rw [← mul_div_assoc]
    gcongr
    have hh' : (s.card:ℝ) ≤ 3 := by exact_mod_cast hs
    linarith
  have he (x) : Q p c x ^ 2 = ∑ i, ∑ j, V i j x := by
    rw [sq,Q,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold V; ring
  have hsq : Integrable (fun x => Q p c x ^ 2) μ := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hV i j
  have msq : (∫ x, Q p c x ^ 2 ∂μ) ≤ B p c a l ^ 2 + 360 / n := by
    simp_rw [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hV i j]
    simp_rw [integral_finsetSum _ (fun j _ => hV _ j)]
    apply le_trans (sum_le_sum fun i _ => hcov i)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    simp_rw [← mul_sum,← sum_mul]
    change (B p c a l)*(B p c a l) + _ ≤ _
    rw [sq (B _ _ _ _)]
    apply le_of_eq
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have hx (x) : (Q p c x - t)^2 = Q p c x ^ 2 - 2*t*Q p c x + t^2 := by ring
  have hi := (Q_int h p c).const_mul (2*t)
  simp_rw [hx]
  refine ⟨(hsq.sub hi).add (integrable_const _),?_⟩
  have hx' : Integrable (fun x => Q p c x ^ 2 - 2*t*Q p c x) (refM a l) := hsq.sub hi
  rw [integral_add hx' (integrable_const _), integral_sub hsq hi,integral_const_mul,
    Q_mean h,integral_const]
  simp only [probReal_univ,one_smul]
  unfold μ at msq
  linarith


def poly (k : ℕ) (x : Vec n) := ∑ i, x i ^ k

lemma rem_moments (h : Std a l) (hn : 0 < n) :
    Integrable (fun x => poly 4 x + n * poly 6 x) (refM a l) ∧
    (∫ x, poly 4 x + n * poly 6 x ∂refM a l) ≤ 5160 / n := by
  have I4 : Integrable (poly 4) (refM a l) :=
    integrable_finsetSum _ fun i _ => (fourth h i).1
  have I6 : Integrable (poly 6) (refM a l) :=
    integrable_finsetSum _ fun i _ => (sixth h i).1
  refine ⟨I4.add (I6.const_mul _),?_⟩
  rw [integral_add I4 (I6.const_mul _),integral_const_mul]
  unfold poly
  rw [integral_finsetSum _ fun i _ => (fourth h i).1,
      integral_finsetSum _ fun i _ => (sixth h i).1]
  apply le_trans (add_le_add (sum_le_sum fun i _ => (fourth h i).2)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (sixth h i).2) (Nat.cast_nonneg _)))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp
  norm_num

open Real

-- 提取二次指数后，每个阻塞对因子的偏差至多为 z³，此界在整个单位区间成立。
def F (z : ℝ) := (1-z) * exp (z + z^2/2)
lemma antiF : Antitone F := by
  apply antitone_of_deriv_nonpos (by unfold F; fun_prop)
  intro x
  have h : HasDerivAt F _ x :=
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).mul
      (((hasDerivAt_id' x).add (((hasDerivAt_id' x).pow 2).div_const 2)).exp)
  rw [h.deriv]
  norm_num [Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
  nlinarith [mul_nonneg (sq_nonneg x) (exp_pos (x+x^2/2)).le]

lemma boundF {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    1-z^3 ≤ F z ∧ F z ≤ 1 ∧ 0 ≤ F z := by
  obtain ⟨h0,h1⟩ := h
  refine ⟨?_,by simpa [F] using antiF h0,mul_nonneg (by linarith) (exp_pos _).le⟩
  have a := quadratic_le_exp_of_nonneg (show 0 ≤ z + z^2/2 by positivity)
  have b : 1 + z + z^2 ≤ exp (z + z^2/2) := by nlinarith [pow_nonneg h0 3,sq_nonneg (z^2)]
  unfold F
  nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)]

lemma product_F {α : Type} (s : Finset α) (z : α → ℝ)
    (h : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    (1 - ∑ i ∈ s, z i ^ 3) ≤ ∏ i ∈ s, F (z i) ∧ (∏ i ∈ s, F (z i)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    obtain ⟨a,b,c⟩ := boundF (h i)
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr ih.2)],
      (mul_le_of_le_one_right c ih.2).trans b⟩

def K := exp 6
lemma Kpos : 0 < K := exp_pos _
lemma Ktop : exp (1/2) ≤ K := exp_le_exp.mpr (by norm_num)

lemma exp_lin {y : ℝ} (hy : y ≤ 2) : exp y ≤ 1+y+exp 2*y^2 := by
  have a := add_one_le_exp y
  have b : (1-y)*exp y ≤ 1 := by
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,neg_add_cancel,exp_zero] at t
    linarith
  rcases le_total y 0 with h|h
  · nlinarith [mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg y),mul_le_mul_of_nonpos_right a h]
  · nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy) (sq_nonneg y),
      mul_le_mul_of_nonneg_right b h]

lemma approxE {L E r u v T : ℝ}
    (he : E = 1/2+L-u+r) (hc : E ≤ 6)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : exp E * (1-v) ≤ T) (ht' : T ≤ exp E) :
    |T - exp (1/2)*(1+L)| ≤ K * (L^2+u+r+v) := by
  have hb : exp E ≤ K := exp_le_exp.mpr hc
  have h0 := Kpos
  have h1 := Ktop
  have h2 := exp_pos (1/2)
  rw [abs_le]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (E-1/2)) h2.le
    rw [← exp_add,add_sub_cancel] at h3
    rw [he] at h3
    rw [he] at ht hb
    nlinarith [mul_le_mul_of_nonneg_right hb hv,mul_le_mul_of_nonneg_right h1 hu,
      mul_nonneg h2.le hr,mul_nonneg h0.le (sq_nonneg L),mul_nonneg h0.le hr]
  · by_cases hl : L ≤ 2
    · have hl' := mul_le_mul_of_nonneg_left (exp_lin hl) h2.le
      rw [← exp_add] at hl'
      have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos E).le
      rw [← exp_add] at h3
      have h4 : exp (-r+E) ≤ exp (1/2+L) := exp_le_exp.mpr (by linarith)
      have h5 : exp (1/2)*exp 2 ≤ K := by rw [← exp_add]; exact exp_le_exp.mpr (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg L),mul_nonneg h0.le hu,
        mul_nonneg h0.le hv,mul_le_mul_of_nonneg_right hb hr]
    · have h3 : 1 ≤ L^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L^2+u+r+v by linarith) h0.le]

def coef (p : P n) : Vec n := fun i => if i ∈ long p then 1 else 1/2

lemma coef_range (p : P n) (i) : coef p i ∈ Set.Icc (0:ℝ) 1 := by
  unfold coef
  split <;> norm_num

lemma qbounds (p : P n) (x : Vec n) (hx : 0 ≤ x) :
    0 ≤ Q p (coef p) x ∧ Q p (coef p) x ≤ poly 2 x := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (coef_range p i).1 (mul_nonneg (hx i) (hx _)),?_⟩
  have h : Q p (coef p) x ≤ ∑ i, (x i ^ 2 + x (p i) ^ 2)/2 := by
    apply sum_le_sum
    intro i _
    refine le_trans (mul_le_of_le_one_left (mul_nonneg (hx i) (hx _)) (coef_range p i).2) ?_
    nlinarith [sq_nonneg (x i - x (p i))]
  rw [← sum_div,sum_add_distrib,Equiv.sum_comp p (fun i => x i ^ 2)] at h
  unfold poly; linarith


variable {p : P n}
lemma sum_edges (hp : ∀ i, p i ≠ i) (x : Vec n) :
    (∑ e ∈ edges p, x e.1 * x e.2) = (S x ^ 2 - poly 2 x)/2 - Q p (coef p) x := by
  let U (i j : Fin n) := if i < j ∧ p i ≠ j ∧ p j ≠ i then x i * x j else 0
  let H (i j : Fin n) := if p i = j then coef p i * (x i * x j) else 0
  have e (i j) : U i j + U j i + H i j + H j i + (if j = i then x i ^ 2 else 0) =
      x i * x j := by
    by_cases h : i = j
    · subst j; simp [U,H,hp,sq]
    unfold U H
    by_cases h1 : p i = j
    · have c := lng_next p i
      rw [h1] at c
      have z : i ∈ long p ↔ p j ≠ i := by rw [lng,h1]
      by_cases h2 : p j = i <;> simp [h1,h2,coef,c,z,Ne.symm h]; ring
    by_cases h2 : p j = i
    · have z : j ∈ long p ↔ p i ≠ j := by rw [lng,h2]
      simp [h1,h2,coef,z,Ne.symm h,mul_comm]
    rcases lt_or_gt_of_ne h with hl|hl <;> simp [h1,h2,Ne.symm h,hl,hl.not_gt,mul_comm]
  have hU : (∑ e ∈ edges p, x e.1 * x e.2) = ∑ i, ∑ j, U i j := by
    rw [edges,sum_filter,Fintype.sum_prod_type]
  have hH : (∑ i, ∑ j, H i j) = Q p (coef p) x := by
    simp [H,Q]
  have eq := sum_congr (s₁ := univ) rfl
    (fun (i : Fin n) _ => sum_congr (s₁ := univ) rfl (fun j _ => e i j))
  simp only [sum_add_distrib, sum_ite_eq',mem_univ,↓reduceIte] at eq
  rw [sum_comm (f := fun i j => U j i),sum_comm (f := fun i j => H j i),hH] at eq
  simp_rw [← mul_sum,← sum_mul] at eq
  rw [hU,S,poly]
  linarith

def R (p : P n) (x : Vec n) := (poly 4 x)/4 + Q p (coef p) (fun i => x i ^ 2)/2
def L (p : P n) (x : Vec n) := Q p (coef p) x - 1/2 - (poly 2 x - 2)/2
def E (p : P n) (x : Vec n) := (S x)^2/2 -
  ∑ e ∈ edges p, (x e.1*x e.2 + (x e.1*x e.2)^2/2)

lemma Eeq (hp : ∀ i, p i ≠ i) (x : Vec n) :
    E p x = 1/2 + L p x - (poly 2 x - 2)^2/4 + R p x := by
  have e := sum_edges hp (fun i => x i ^ 2)
  have v : poly 2 (fun i => x i ^ 2) = poly 4 x := by simp [poly,← pow_mul]
  have w : S (fun i => x i ^ 2) = poly 2 x := rfl
  rw [v,w] at e
  unfold E L R
  simp_rw [sum_add_distrib,← sum_div,mul_pow]
  rw [sum_edges hp x,e]
  ring

lemma Rbounds (p : P n) (x : Vec n) :
    0 ≤ R p x ∧ R p x ≤ poly 4 x := by
  obtain ⟨a,b⟩ := qbounds p (fun i => x i ^ 2) (fun i => sq_nonneg _)
  have v : poly 2 (fun i => x i ^ 2) = poly 4 x := by simp [poly,← pow_mul]
  rw [v] at b
  unfold R
  constructor <;> linarith

lemma Ecap (hp : ∀ i, p i ≠ i) (x : Vec n) (hx : x ∈ Set.Icc (0 : Vec n) 1) :
    E p x ≤ 6 := by
  have h : poly 4 x ≤ poly 2 x := by
    refine sum_le_sum fun i _ => ?_
    exact pow_le_pow_of_le_one (hx.1 i) (hx.2 i) (by decide)
  have H : R p x ≤ (3/4)*poly 4 x := by
    have hb := (qbounds p (fun i => x i ^ 2) (fun i => sq_nonneg _)).2
    rw [show poly 2 (fun i => x i ^ 2) = poly 4 x by simp [poly,← pow_mul]] at hb
    unfold R; linarith
  rw [Eeq hp,L]
  nlinarith only [h,H,(qbounds p x hx.1).2,sq_nonneg (poly 2 x - 9/2)]

lemma cube3 (p : P n) (x : Vec n) (hx : 0 ≤ x) :
    (∑ e ∈ edges p, (x e.1 * x e.2)^3) ≤ (n:ℝ) * poly 6 x := by
  have e : (∑ e ∈ edges p, (x e.1 * x e.2)^3) ≤
      ∑ e : Fin n × Fin n, (x e.1 * x e.2)^3 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => pow_nonneg (mul_nonneg (hx _) (hx _)) _
  refine e.trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [mul_pow,← mul_sum,← sum_mul,← sq]
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f:=fun i => x i ^ 3)).trans ?_
  rw [card_univ,Fintype.card_fin,poly]
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i _ => by ring

def T (p : P n) (x : Vec n) :=
  (Set.Icc (0 : Vec n) 1).indicator (fun y => exp ((S y)^2/2) * kernel (edges p) y) x

def loss (p : P n) (x : Vec n) := (Q p (coef p) x - 1/2)^2 +
  (poly 2 x - 2)^2 + (poly 4 x + n*poly 6 x)

lemma lin_sq (p : P n) (x : Vec n) : (L p x)^2 ≤
    2*(Q p (coef p) x - 1/2)^2 + (poly 2 x - 2)^2/2 := by
  unfold L
  nlinarith [sq_nonneg (Q p (coef p) x - 1/2 + (poly 2 x - 2)/2)]

lemma approxT (hp : ∀ i, p i ≠ i) (x : Vec n) (hx : 0 ≤ x) :
    |T p x - exp (1/2)*(1 + L p x)| ≤ (3*K) * loss p x := by
  have h6 : 0 ≤ (n:ℝ)*poly 6 x :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun i _ => pow_nonneg (hx _) _))
  have h4 : 0 ≤ poly 4 x := sum_nonneg (fun i _ => pow_nonneg (hx _) _)
  have hk := Kpos
  have a := sq_nonneg (Q p (coef p) x - 1/2)
  have b := sq_nonneg (poly 2 x - 2)
  by_cases hc : x ∈ Set.Icc (0 : Vec n) 1
  · let z (e : Fin n × Fin n) := x e.1 * x e.2
    have hz (e) : z e ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hx _) (hx _),mul_le_one₀ (hc.2 _) (hx _) (hc.2 _)⟩
    have tt : T p x = exp (E p x) * ∏ e ∈ edges p, F (z e) := by
      rw [T,Set.indicator_of_mem hc]
      unfold E kernel F z
      rw [prod_mul_distrib,← Real.exp_sum,mul_left_comm,← exp_add,sub_add_cancel,mul_comm]
    obtain ⟨u,v⟩ := product_F (edges p) z hz
    have h := approxE (Eeq hp x) (Ecap hp x hc) (Rbounds p x).1
      (by positivity) (sum_nonneg (s:=edges p) fun e _ => pow_nonneg (hz e).1 3)
      (show exp (E p x) * _ ≤ T p x by rw [tt]; gcongr)
      (by rw [tt]; exact mul_le_of_le_one_right (exp_pos _).le v)
    apply h.trans
    rw [show 3*K*loss p x = K*(3*loss p x) by ring]
    apply mul_le_mul_of_nonneg_left _ hk.le
    unfold z loss
    linarith [lin_sq p x,(Rbounds p x).2,cube3 p x hx]
  · rw [T,Set.indicator_of_notMem hc,zero_sub,abs_neg,abs_mul,abs_of_pos (exp_pos _)]
    have h : 1 ≤ poly 4 x := by
      have hn : ¬ x ≤ 1 := fun h => hc ⟨hx,h⟩
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (one_le_pow₀ (le_of_not_ge hi)).trans
        (single_le_sum (f:=fun j => x j ^ 4) (fun j _ => pow_nonneg (hx j) _) (mem_univ i))
    rw [show 3*K*loss p x = K*(3*loss p x) by ring]
    apply mul_le_mul Ktop _ (abs_nonneg _) hk.le
    unfold loss
    rw [abs_le]
    constructor <;> nlinarith [lin_sq p x,sq_nonneg (L p x - 1),sq_nonneg (L p x + 1)]


def ex (p : P n) : Exps n := fun i => if i ∈ long p then 1 else 0

lemma exp_dim (p : P n) : ∑ i, ex p i = (long p).card := by
  simp [ex]

lemma beq (hp : ∀ i, p i ≠ i) (l : ℕ) :
    B p (coef p) (ex p) l = ((n:ℝ) + 7*(long p).card)/(2*(2*l+1)) := by
  have eq (i) : coef p i * (pair (ex p) i (p i) / (2*l+1:ℝ)) =
      (1 + 7 * (ex p i:ℝ)) / (2*(2*l+1)) := by
    by_cases hi : i ∈ long p <;> simp [pair,up,hp,ex,coef,hi] <;> field_simp; ring
  unfold B
  simp_rw [eq]
  rw [← sum_div,sum_add_distrib,← mul_sum,← Nat.cast_sum,exp_dim]
  simp

lemma qeq (p : P n) (l : ℕ) :
    B 1 1 (ex p) l = (2*(n:ℝ) + 4*(long p).card)/(2*l+1) := by
  have eq (i) : pair (ex p) i i = (2 + 4 * (ex p i:ℝ)) := by
    by_cases hi : i ∈ long p <;> norm_num [pair,up,ex,hi]
  unfold B
  simp only [Pi.one_apply,one_apply,one_mul,eq]
  rw [← sum_div,sum_add_distrib,← mul_sum,← Nat.cast_sum,exp_dim]
  simp [mul_comm]

lemma qPoly : Q (1 : P n) 1 = poly 2 := by
  ext x
  simp [Q,poly,sq]

lemma bias_sq {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) {a : ℝ}
    (ha : |a| ≤ 4*(v+1)) :
    (a/(u+v+1))^2 ≤ 32/u + 32*(v/u)^2 := by
  have hn : 0 < u := by linarith
  calc
    _ ≤ (4*(v+1)/u)^2 := by
      rw [← sq_abs,abs_div,abs_of_pos (by linarith : 0 < u+v+1)]
      gcongr; linarith
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg (v-1)]

lemma loss_int (hp : ∀ i, p i ≠ i) (h : Std (ex p) l) (hn : 0 < n) :
    Integrable (loss p) (refM (ex p) l) ∧
    (∫ x, loss p x ∂refM (ex p) l) ≤ 6000/n + 64*((long p).card/(n:ℝ))^2 := by
  obtain ⟨ia,ha⟩ := Q_var h p (coef p) (coef_range p) hn (1/2)
  obtain ⟨ib,hb⟩ := Q_var h 1 1 (by intro i; simp) hn 2
  obtain ⟨ic,hc⟩ := rem_moments h hn
  rw [qPoly] at ib hb
  refine ⟨(ia.add ib).add ic,?_⟩
  have iab : Integrable (fun x => (Q p (coef p) x - 1/2)^2 +
      (poly 2 x - 2)^2) (refM (ex p) l) := ia.add ib
  unfold loss
  rw [integral_add iab ic,integral_add ia ib]
  have hh : n + (long p).card = 2*l := by rw [← exp_dim]; exact h.dim
  have e : 2*(l:ℝ) = n + (long p).card := by exact_mod_cast hh.symm
  rw [beq hp,e] at ha
  rw [qeq,e] at hb
  let m := ((long p).card : ℝ)
  have v : 0 ≤ m := by unfold m; positivity
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have e1 : ((n:ℝ)+7*m)/(2*(n+m+1))-1/2 = (3*m-1/2)/(n+m+1) := by
    field_simp; ring
  have e2 : (2*(n:ℝ)+4*m)/(n+m+1)-2 = (2*m-2)/(n+m+1) := by
    field_simp; ring
  rw [e1] at ha
  rw [e2] at hb
  have a1 := bias_sq u v (a:=3*m-1/2) (by rw [abs_le]; constructor <;> linarith)
  have a2 := bias_sq u v (a:=2*m-2) (by rw [abs_le]; constructor <;> linarith)
  change _ ≤ 6000/n + 64*(m/n)^2
  simp only [div_eq_mul_inv] at ha hb hc a1 a2 ⊢
  linarith only [ha,hb,hc,a1,a2,show 0 < (n:ℝ)⁻¹ by positivity]


-- 主项保留长环顶点数 m 的一阶修正，因此按环型取绝对值后仍可控制余项。
def profile (n m : ℕ) := exp (1/2) * (1 + (4*(m:ℝ) + 1)/(2*(n+m+1)))

lemma expectT (p : P n) (l : ℕ) :
    (∫ x, T p x ∂refM (ex p) l) =
      (∫ x in Set.Icc (0 : Vec n) 1, M (ex p) x * kernel (edges p) x) / J l := by
  rw [ref_int]
  have e (x : Vec n) : G (ex p) x * T p x =
      (Set.Icc (0 : Vec n) 1).indicator (fun y => M (ex p) y * kernel (edges p) y) x := by
    unfold T G
    by_cases h : x ∈ Set.Icc (0 : Vec n) 1
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,mul_assoc,← mul_assoc (exp _),
        ← exp_add,neg_div,neg_add_cancel,exp_zero,one_mul]
    simp [Set.indicator_of_notMem h]
  simp_rw [e]
  rw [integral_indicator measurableSet_Icc,orth,Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left Set.Icc_subset_Ici_self]

lemma approx_int (hp : ∀ i, p i ≠ i) (h : Std (ex p) l) (hn : 0 < n) :
    |(∫ x, T p x ∂refM (ex p) l) - profile n (long p).card| ≤
      (3*K)*(6000/n + 64*((long p).card/(n:ℝ))^2) := by
  let _ := ref_prob h
  let μ := refM (ex p) l
  let f (x : Vec n) := exp (1/2)*(1 + L p x)
  have hq : Integrable (poly 2) μ := qPoly ▸ Q_int h 1 1
  have hb := Q_int h p (coef p)
  have hu : Integrable (fun x => Q p (coef p) x - 1/2) μ := hb.sub (integrable_const _)
  have hv : Integrable (fun x => (poly 2 x - 2)/2) μ :=
    (hq.sub (integrable_const _)).div_const _
  have hi : Integrable (L p) μ := hu.sub hv
  have Hf : Integrable f μ := ((integrable_const _).add hi).const_mul _
  have e : (∫ x, f x ∂μ) = profile n (long p).card := by
    unfold f
    rw [integral_const_mul,integral_add (integrable_const _) hi]
    unfold L
    rw [integral_sub hu hv,integral_sub hb (integrable_const _),integral_div,integral_div,
      integral_sub hq (integrable_const _)]
    have hh : n + (long p).card = 2*l := by rw [← exp_dim]; exact h.dim
    have e : 2*(l:ℝ) = n + (long p).card := by exact_mod_cast hh.symm
    unfold μ
    simp only [integral_const,probReal_univ,one_smul,Q_mean h,beq hp,
      show (∫ x, poly 2 x ∂refM (ex p) l) = B 1 1 (ex p) l from qPoly ▸ Q_mean h 1 1,
      qeq,e,profile]
    field_simp; ring
  obtain ⟨il,bl⟩ := loss_int hp h hn
  have ineq : ∀ᵐ x ∂μ, ‖T p x - f x‖ ≤ 3*K * loss p x := by
    filter_upwards [ref_nn (ex p) l] with x hx
    rw [Real.norm_eq_abs]
    exact approxT hp x hx
  have it : Integrable (fun x => T p x - f x) μ :=
    (il.const_mul (3*K)).mono' (by
      unfold f T L S Q kernel poly
      exact ((Measurable.indicator (by fun_prop) measurableSet_Icc).sub
        (by fun_prop)).aestronglyMeasurable) ineq
  have ht : Integrable (T p) μ := by
    have e' : T p = (fun x => T p x - f x) + f := by ext x; simp
    rw [e']
    exact it.add Hf
  have b := norm_integral_le_of_norm_le (il.const_mul (3*K)) ineq
  rw [integral_sub ht Hf,e,Real.norm_eq_abs,integral_const_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left bl (mul_nonneg (by norm_num) Kpos.le))


def err (n m : ℕ) := (3*K)*(6000/n + 64*(m/(n:ℝ))^2)

theorem estimate (hp : ∀ i, p i ≠ i) (hn : 0 < n)
    (h : n + (long p).card = 2*l) :
    |prob p - J l * profile n (long p).card| ≤ J l * err n (long p).card := by
  have hs : Std (ex p) l :=
    ⟨by omega,by rw [exp_dim,h],fun i => by unfold ex; split <;> omega⟩
  have e : mon (initial p) = M (ex p) := by
    funext x
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ long p <;> simp [initial,ex,hi]
  have ht := approx_int hp hs hn
  rw [expectT,← e,← exact_integral hp] at ht
  change |prob p / J l - profile n (long p).card| ≤ err n (long p).card at ht
  have hj := Jpos l
  have hh := mul_le_mul_of_nonneg_left ht hj.le
  rwa [← abs_of_pos hj,← abs_mul,abs_of_pos hj,mul_sub,mul_div_cancel₀ _ hj.ne'] at hh

end Analysis

-- 标记置换中的一个环，删除后在剩余顶点上递推。布尔参数区分带符号计数和总数。
namespace Count
open scoped Nat
variable {p q c : P n}

lemma long_sub (p : P n) : long p ⊆ p.support := by
  intro i hi
  rw [lng] at hi
  exact mem_support.mpr (fun e => hi (by rw [e,e]))

lemma long_mul (h : Perm.Disjoint p q) : long (p*q) = long p ∪ long q := by
  unfold long
  simp only [← sq,h.commute.mul_pow]
  exact (h.pow_disjoint_pow 2 2).support_mul

lemma long_add (h : Perm.Disjoint p q) :
    (long (p*q)).card = (long p).card + (long q).card := by
  rw [long_mul h,card_union_of_disjoint
    (h.disjoint_support.mono (long_sub _) (long_sub _))]

lemma act (h : Perm.Disjoint p q) {i} (hi : i ∈ p.support) : (p*q) i = p i :=
  by rw [mul_apply,notMem_support.mp (h.mem_imp hi)]

lemma alt_mul (h : Perm.Disjoint p q) : Alt (p*q) ↔ Alt p ∧ Alt q := by
  have a (i) (hi : i ∈ long p) := act h (long_sub p hi)
  have b (i) (hi : i ∈ long q) : (p*q) i = q i := by
    rw [h.commute.eq]; exact act h.symm (long_sub q hi)
  constructor
  · rintro ⟨d,hd⟩
    rw [long_mul h] at hd
    exact ⟨⟨d,fun i hi => by rw [← a _ hi]; exact hd i (mem_union_left _ hi)⟩,
      ⟨d,fun i hi => by rw [← b _ hi]; exact hd i (mem_union_right _ hi)⟩⟩
  · rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
    refine ⟨fun x => if x ∈ long p then d x else e x,fun i hi => ?_⟩
    rw [long_mul h,mem_union] at hi
    rcases hi with hi|hi
    · simp only [a i hi,lng_next,if_pos hi,hd i hi]
    · have hh (j) (hj : j ∈ long q) : j ∉ long p :=
        fun ht => h.mem_imp (long_sub p ht) (long_sub q hj)
      simp only [b _ hi,if_neg (hh _ hi),if_neg (hh _ ((lng_next q i).mpr hi)),he i hi]

lemma lng_cycle (h : c.IsCycle) (ht : c.support.card ≠ 2) : long c = c.support := by
  rw [long,← sq]
  exact h.support_pow_of_pos_of_lt_orderOf (by decide)
    (by rw [h.orderOf]; have := h.two_le_card_support; omega)

lemma lng_two (h : c.IsCycle) (ht : c.support.card = 2) : long c = ∅ := by
  rw [long,← sq,← ht,← h.orderOf,pow_orderOf_eq_one,support_one]

lemma alt_cycle (h : c.IsCycle) : Alt c ↔ Even c.support.card := by
  by_cases he : c.support.card = 2
  · rw [he,Alt,lng_two h he]
    simp
  obtain ⟨x,hx⟩ := h.nonempty_support
  rw [Alt,lng_cycle h he,← h.orderOf]
  constructor
  · rintro ⟨d,hd⟩
    have H (k : ℕ) : (c^k) x ∈ c.support ∧
        (d ((c^k) x) ↔ (if Even k then d x else ¬d x)) := by
      induction k with
      | zero => simp [hx]
      | succ k ih =>
        rw [pow_succ',mul_apply]
        refine ⟨by simpa using ih.1,?_⟩
        simp only [hd _ ih.1,ih.2,Nat.even_add_one]
        split_ifs <;> tauto
    by_contra ht
    have hh := (H (orderOf c)).2
    rw [pow_orderOf_eq_one,one_apply,if_neg ht] at hh
    tauto
  · intro ht
    let d (y : Fin n) := ∃ k : ℕ, (c^k) x = y ∧ Even k
    have iff (k : ℕ) : d ((c^k) x) ↔ Even k := by
      refine ⟨?_,fun hk => ⟨k,rfl,hk⟩⟩
      rintro ⟨j,hj,hj'⟩
      have hh : c ^ j = c ^ k := h.pow_eq_pow_iff.mpr ⟨x,mem_support.mp hx,hj⟩
      have heq : j ≡ k [MOD 2] :=
        (pow_eq_pow_iff_modEq.mp hh).of_dvd (even_iff_two_dvd.mp ht)
      rw [Nat.even_iff,← show j % 2 = k % 2 from heq]
      exact Nat.even_iff.mp hj'
    refine ⟨d,fun y hy => ?_⟩
    obtain ⟨k,rfl⟩ := h.exists_pow_eq (mem_support.mp hx) (mem_support.mp hy)
    rw [← mul_apply,← pow_succ',iff,iff,Nat.even_add_one]

lemma alt_factors (p : P n) :
    Alt p ↔ ∀ c ∈ p.cycleFactorsFinset, Even c.support.card := by
  induction p using cycle_induction_on with
  | base_one => simp [Alt,long]
  | base_cycles p h => simp [h.cycleFactorsFinset_eq_singleton,alt_cycle h]
  | induction_disjoint p q h _ hp hq =>
    rw [alt_mul h,h.cycleFactorsFinset_mul_eq_union,hp,hq,Finset.forall_mem_union]

lemma long_even (h : Alt p) : Even (long p).card := by
  induction p using cycle_induction_on with
  | base_one => simp [long]
  | base_cycles c hc =>
    by_cases he : c.support.card = 2
    · simp [lng_two hc he]
    rw [lng_cycle hc he]
    exact (alt_cycle hc).mp h
  | induction_disjoint p q hd _ hp hq =>
    rw [long_add hd]
    exact (hp ((alt_mul hd).mp h).1).add (hq ((alt_mul hd).mp h).2)

lemma mark (p : P n) (b : Bool) :
    (∑ c ∈ p.cycleFactorsFinset,
       if b = true ∧ c.support.card = 2 then 0 else c.support.card) =
      if b then (long p).card else p.support.card := by
  induction p using cycle_induction_on with
  | base_one => simp [long]
  | base_cycles c hc =>
    rw [hc.cycleFactorsFinset_eq_singleton,sum_singleton]
    by_cases he : c.support.card = 2
    · simp [lng_two hc he,he]
    simp [lng_cycle hc he,he]
  | induction_disjoint p q hd _ hp hq =>
    rw [hd.cycleFactorsFinset_mul_eq_union,sum_union hd.disjoint_cycleFactorsFinset,
      hp,hq,hd.card_support_mul,long_add hd]
    split <;> rfl


def cycles (s : Finset (Fin n)) (j : ℕ) :=
  univ.filter fun c : P n => c.IsCycle ∧ c.support ⊆ s ∧ c.support.card = j

lemma cyc_card {s : Finset (Fin n)} {j} (hj : 2 ≤ j) (hs : j ≤ s.card) :
    (cycles s j).card = (j-1) ! * s.card.choose j := by
  have h := Perm.card_of_cycleType_singleton (α := ↥s) hj (by simpa)
  rw [Fintype.card_coe] at h
  rw [← h]
  symm
  apply card_bij (fun (g : Perm ↥s) _ => Perm.ofSubtype g)
  · intro g hg
    have e : (Perm.ofSubtype g).cycleType = {j} := by
      rw [cycleType_ofSubtype]; exact (mem_filter.mp hg).2
    have a : (Perm.ofSubtype g).IsCycle :=
      card_cycleType_eq_one.mp (by rw [e]; simp)
    refine mem_filter.mpr ⟨mem_univ _,a,?_,?_⟩
    · exact fun x hx => ((mem_support_ofSubtype x g).mp hx).choose
    rw [← sum_cycleType,e]; simp
  · intro g hg k hk eq
    apply Perm.ext
    intro x
    apply Subtype.ext
    simpa [ofSubtype_apply_of_mem _ x.property] using DFunLike.congr_fun eq x.val
  · intro c hc
    obtain ⟨hc,hs,hj⟩ := (mem_filter.mp hc).2
    have inv := isInvariant_of_support_le hs
    have he : Perm.ofSubtype (c.subtypePerm inv) = c :=
      (ofSubtype_eq_iff inv).mpr ⟨hs,fun _ => rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    rw [← cycleType_ofSubtype,he,hc.cycleType,hj]


def cls (s : Finset (Fin n)) (k : ℕ) :=
  univ.filter fun p : P n => p.support = s ∧ Alt p ∧ (long p).card = 2*k

variable {s : Finset (Fin n)} {k j i : ℕ}
lemma cls_iff : p ∈ cls s k ↔ p.support = s ∧ Alt p ∧ (long p).card = 2*k := by
  simp [cls]

lemma cycle_in (hp : p ∈ cls s k) (hc : c ∈ p.cycleFactorsFinset) :
    c.IsCycle ∧ c.support ⊆ s ∧ Even c.support.card ∧
      (c.support.card ≠ 2 → c.support.card ≤ 2*k) := by
  obtain ⟨rfl,ha,hk⟩ := cls_iff.mp hp
  have h := (mem_cycleFactorsFinset_iff.mp hc).1
  refine ⟨h,mem_cycleFactorsFinset_support_le hc,(alt_factors p).mp ha _ hc,fun he => ?_⟩
  have hd := long_add (disjoint_mul_inv_of_mem_cycleFactorsFinset hc)
  rw [inv_mul_cancel_right,lng_cycle h he,hk] at hd
  omega

def z (b : Bool) : ℝ := if b then -1 else 1
def weight (b : Bool) (p : P n) : ℝ := if b then sgn p else 1
def num (b : Bool) (s : Finset (Fin n)) (k : ℕ) := ∑ p ∈ cls s k, weight b p

lemma cycle_split (b : Bool) (hc : c ∈ cycles s j) (he : Even j)
    (hij : 2*k = 2*i + if j = 2 then 0 else j) :
    (∑ p ∈ (cls s k).filter (fun p => c ∈ p.cycleFactorsFinset), weight b p)
      = num b (s \ c.support) i * z b := by
  obtain ⟨hc,hs,hj⟩ := (mem_filter.mp hc).2
  have ha : Alt c := (alt_cycle hc).mpr (hj.symm ▸ he)
  have hl : (long c).card = if j = 2 then 0 else j := by
    split
    · rename_i h; rw [lng_two hc (hj.trans h),card_empty]
    · rename_i h; rw [lng_cycle hc (by omega),hj]
  rw [← hl] at hij
  have hw : weight b c = z b := by
    cases b <;> simp [weight,z,sgn,hc.sign,hj,he.neg_one_pow]
  rw [num,sum_mul]
  symm
  refine sum_bij (fun q _ => q*c) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hsq,haq,hlq⟩ := cls_iff.mp hq
    have hd : Perm.Disjoint q c := by
      rw [disjoint_iff_disjoint_support,hsq]; exact sdiff_disjoint
    rw [mem_filter,cls_iff,hd.support_mul,hsq,alt_mul hd,long_add hd,hlq,hij,
      hd.cycleFactorsFinset_mul_eq_union,hc.cycleFactorsFinset_eq_singleton]
    exact ⟨⟨sdiff_union_of_subset hs,⟨haq,ha⟩,rfl⟩,by simp⟩
  · exact fun _ _ _ _ eq => mul_right_cancel eq
  · intro p hp
    obtain ⟨hP,hc'⟩ := mem_filter.mp hp
    obtain ⟨hs',ha',hl'⟩ := cls_iff.mp hP
    have hd := disjoint_mul_inv_of_mem_cycleFactorsFinset hc'
    have a := hd.support_mul
    have r := alt_mul hd
    have g := long_add hd
    rw [inv_mul_cancel_right,hs'] at a
    rw [inv_mul_cancel_right] at r
    rw [inv_mul_cancel_right,hl'] at g
    refine ⟨p*c⁻¹,cls_iff.mpr ⟨?_,(r.mp ha').1,by omega⟩,inv_mul_cancel_right _ _⟩
    rw [a]
    exact (union_sdiff_cancel_right hd.disjoint_support).symm
  · intro q _
    rw [← hw]
    cases b <;> simp [weight,sgn]

def marked (b : Bool) (s : Finset (Fin n)) (k j : ℕ) :=
  ∑ p ∈ cls s k, (∑ c ∈ cycles s j, if c ∈ p.cycleFactorsFinset then (j:ℝ) else 0) * weight b p

lemma marked_eval (b : Bool) (he : Even j) (hj : 2 ≤ j) (hs : j ≤ s.card)
    (hij : 2*k = 2*i + if j = 2 then 0 else j)
    (R : ℝ) (ih : ∀ t : Finset (Fin n), t.card = s.card - j →
      num b t i = (t.card ! : ℝ) * R) :
    marked b s k j = (s.card ! : ℝ) * R * z b := by
  unfold marked
  simp_rw [sum_mul]
  rw [sum_comm]
  have H (c) (hc : c ∈ cycles s j) :
      (∑ p ∈ cls s k, (if c ∈ p.cycleFactorsFinset then (j:ℝ) else 0) * weight b p)
        = (j:ℝ) * (((s.card-j) ! : ℝ)*R*z b) := by
    obtain ⟨_,hs',hj'⟩ := (mem_filter.mp hc).2
    have hh : (s \ c.support).card = s.card - j := by rw [card_sdiff_of_subset hs',hj']
    simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
    rw [cycle_split b hc he hij,ih _ hh,hh]
  rw [sum_congr rfl H,sum_const,nsmul_eq_mul,cyc_card hj hs]
  have e : (s.card.choose j : ℝ) * (j * ((j-1) ! : ℝ)) * ((s.card-j) ! : ℝ) = (s.card ! : ℝ) := by
    exact_mod_cast (show s.card.choose j * (j * (j-1) !) * (s.card-j) ! = (s.card !) by
      rw [Nat.mul_factorial_pred (by omega),Nat.choose_mul_factorial_mul_factorial hs])
  push_cast
  rw [← e]
  ring


lemma marks (hp : p ∈ cls s k) (j) :
    (∑ c ∈ cycles s j, if c ∈ p.cycleFactorsFinset then (j:ℝ) else 0) =
    ∑ c ∈ p.cycleFactorsFinset, if c.support.card = j then (c.support.card : ℝ) else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_congr
  · ext c
    simp only [cycles,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h =>
      ⟨⟨(cycle_in hp h.1).1,(cycle_in hp h.1).2.1,h.2⟩,h.1⟩⟩
  · intro c hc
    rw [(mem_filter.mp hc).2]

lemma marks_short (b : Bool) (s : Finset (Fin n)) :
    marked b s 0 2 = s.card * num b s 0 := by
  unfold marked num
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [marks hp]
  congr 1
  have e : (∑ c ∈ p.cycleFactorsFinset, c.support.card) = s.card := by
    simpa [(cls_iff.mp hp).1] using mark p false
  rw [← e,Nat.cast_sum]
  refine sum_congr rfl fun c hc => if_pos ?_
  obtain ⟨a,_,_,g⟩ := cycle_in hp hc
  have := a.two_le_card_support
  by_contra he
  have := g he
  omega

lemma marks_long (b : Bool) (s : Finset (Fin n)) (k : ℕ) :
    (∑ t ∈ range (k-1), marked b s k (2*(k-t))) = 2*(k:ℝ)*num b s k := by
  unfold marked num
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [← sum_mul,marks hp]
  congr 1
  have e := mark p true
  simp only [true_and,↓reduceIte,(cls_iff.mp hp).2.2] at e
  have er : 2*(k:ℝ) = ((2*k:ℕ):ℝ) := by push_cast; rfl
  rw [sum_comm,er,← e,Nat.cast_sum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨a,_,⟨r,hr⟩,g⟩ := cycle_in hp hc
  have := a.two_le_card_support
  by_cases h : c.support.card = 2
  · rw [if_pos h,Nat.cast_zero]
    exact sum_eq_zero fun t ht => if_neg (by rw [mem_range] at ht; omega)
  · have := g h
    rw [if_neg h,sum_eq_single_of_mem (k-r) (mem_range.mpr (by omega)),if_pos (by omega)]
    exact fun t ht ne => if_neg (by rw [mem_range] at ht; omega)

def d (b : Bool) : ℕ → ℝ
  | 0 => 1
  | k+1 => (∑ i ∈ (range k).attach, d b i.val) * z b / (2*(k+1:ℝ))
termination_by k => k
decreasing_by have := mem_range.mp i.property; omega

lemma d_rec (b : Bool) (k : ℕ) :
    d b (k+1) = (∑ i ∈ range k, d b i) * z b / (2*(k+1:ℝ)) := by
  rw [d,sum_attach]

def factor (b : Bool) (r : ℕ) := z b ^ r / (2^r * (r ! : ℝ))

lemma num_zero (b : Bool) (r : ℕ) (s : Finset (Fin n)) (hs : s.card = 2*r) :
    num b s 0 = (s.card ! : ℝ) * factor b r := by
  induction r generalizing s with
  | zero =>
    have h : cls s 0 = {1} := by
      have eq : s = ∅ := card_eq_zero.mp (by omega)
      ext p
      rw [cls_iff,eq,support_eq_empty_iff,mem_singleton]
      exact ⟨fun h => h.1,by rintro rfl; simp [Alt,long]⟩
    cases b <;> simp [num,h,hs,weight,sgn,factor]
  | succ r ih =>
    have h := marked_eval (s:=s) (k:=0) (i:=0) (j:=2) b (by decide) le_rfl
      (by omega) (by simp) (factor b r) (fun t ht => ih t (by omega))
    rw [marks_short] at h
    apply mul_left_cancel₀ (show (s.card:ℝ) ≠ 0 by exact_mod_cast (show s.card ≠ 0 by omega))
    rw [h]
    have he : (s.card:ℝ) = 2*(r+1) := by exact_mod_cast hs
    rw [he,factor,factor,pow_succ,pow_succ,Nat.factorial_succ]
    push_cast
    field_simp

theorem num_eval (b : Bool) (r k : ℕ) (s : Finset (Fin n)) (hs : s.card = 2*(r+k)) :
    num b s k = (s.card ! : ℝ) * (factor b r * d b k) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    cases k with
    | zero => rw [d,mul_one]; exact num_zero b r _ hs
    | succ k =>
      have H (t) (ht : t ∈ range k) :
          marked b s (k+1) (2*(k+1-t)) = (s.card ! : ℝ) * (factor b r * d b t) * z b := by
        rw [mem_range] at ht
        refine marked_eval (i:=t) b (even_two_mul _) (by omega) (by omega)
          (by rw [if_neg (by omega)]; omega) _ (fun v hv => ih t (by omega) v (by omega))
      have eq := marks_long b s (k+1)
      rw [Nat.add_sub_cancel,sum_congr rfl H,Nat.cast_succ] at eq
      simp_rw [← sum_mul,← mul_sum] at eq
      rw [d_rec]
      apply mul_left_cancel₀ (show (2*(k+1:ℝ)) ≠ 0 by positivity)
      rw [← eq]
      field_simp


def amp (N k : ℕ) := (((2*N) ! : ℝ) / (2^(N-k) * ((N-k) ! : ℝ)))

lemma weighted (N k : ℕ) (hk : k ≤ N) :
    (∑ p ∈ cls (univ : Finset (Fin (2*N))) k, wt p) = amp N k * d true k := by
  let u : Finset (Fin (2*N)) := univ
  have hu : u.card = 2*N := by simp [u]
  have e (p) (hp : p ∈ cls u k) :
      wt p = weight true p * (-1:ℝ)^(N+k) := by
    simp [wt,weight,(cls_iff.mp hp).2.2,pow_add,mul_assoc]
  rw [sum_congr rfl e,← sum_mul,← num, num_eval true (N-k) k _ (by omega),hu]
  unfold amp factor z
  rw [if_pos rfl]
  have he : (-1:ℝ)^(N-k) * (-1:ℝ)^(N+k) = 1 := by
    rw [← pow_add,show N-k+(N+k) = 2*N by omega,pow_mul]; norm_num
  linear_combination (((2*N) ! : ℝ) * d true k / (2^(N-k)*((N-k) ! : ℝ))) * he

lemma unsigned (N k : ℕ) (hk : k ≤ N) :
    ((cls (univ : Finset (Fin (2*N))) k).card : ℝ) = amp N k * d false k := by
  have h := num_eval false (N-k) k (univ : Finset (Fin (2*N))) (by simp; omega)
  simpa [num,weight,factor,z,amp,div_eq_mul_inv,mul_assoc] using h

lemma abs_wt (p : P n) : |wt p| = 1 := by
  have he : sgn p = 1 ∨ sgn p = -1 := by
    rcases Int.units_eq_one_or (Perm.sign p) with h|h <;> simp [sgn,h]
  rcases he with h|h <;> simp [wt,h,abs_mul]

lemma class_sum (N : ℕ) (f : P (2*N) → ℝ) (hf : ∀ p : P (2*N),
    (∃ i, p i = i) → f p = 0) :
    (∑ p, if Alt p then f p else 0) =
      ∑ k ∈ range (N+1), ∑ p ∈ cls (univ : Finset (Fin (2*N))) k, f p := by
  unfold cls
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : ∃ i, p i = i
  · simp [hf _ he]
  have h : p.support = univ := by
    ext i
    simpa using not_exists.mp he i
  by_cases ha : Alt p
  · obtain ⟨k,hk⟩ := long_even ha
    have hs : (long p).card ≤ 2*N := by simpa using (long p).card_le_univ
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)),if_pos ha,if_pos ⟨h,ha,by omega⟩]
    intro j _ hj
    exact if_neg fun hh => by have := hh.2.2; omega
  simp [ha]

end Count

-- R 是带符号系数的部分和。δ 是相邻权重之差，总质量为 1，二阶矩至多为 5N。
namespace Scalar
open Roommates.Count Roommates.Analysis
open scoped Nat

lemma d0 (b : Bool) : d b 0 = 1 := by rw [d]
lemma du (k : ℕ) : d false k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact (d0 _).le
    | succ k =>
      rw [d_rec,z,if_neg (by decide),mul_one,div_le_iff₀ (by positivity)]
      have h := sum_le_sum (s:=range k) fun i hi => ih i (by rw [mem_range] at hi; omega)
      simp only [sum_const,nsmul_eq_mul,card_range,mul_one] at h
      linarith

def R (k : ℕ) := ∑ i ∈ range (k+1), d true i
lemma R0 : R 0 = 1 := by simp [R,d0]
lemma R1 : R 1 = 1 := by norm_num [R,sum_range_succ,d_rec,z,d0]

lemma rrec (k : ℕ) : R (k+2) = R (k+1) - R k/(2*(k+2:ℝ)) := by
  rw [R,sum_range_succ,d_rec]
  unfold R z
  push_cast
  simp only [↓reduceIte]
  ring

lemma rbound (k : ℕ) : 0 ≤ R (k+1) ∧ R (k+1) ≤ R k ∧
    (k+1:ℝ)*R k ≤ (k+2:ℝ)*R (k+1) := by
  induction k with
  | zero => norm_num [R0,R1]
  | succ k ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have h3 : (k+3:ℝ)*R k ≤ 2*(k+2:ℝ)*R (k+1) := by
      by_cases h : k = 0
      · subst k; norm_num [R0,R1]
      have h4 : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      nlinarith [mul_nonneg (sub_nonneg.mpr h4) (h0.trans h1)]
    have H : (k+2:ℝ)*R (k+1) ≤ (k+3:ℝ)*R (k+2) := by
      rw [rrec, mul_sub,← mul_div_assoc]
      rw [le_sub_comm,div_le_iff₀ (by positivity)]
      linarith
    have H' : 0 ≤ R (k+2) := nonneg_of_mul_nonneg_right
      ((mul_nonneg (by positivity) h0).trans H) (by positivity)
    refine ⟨H',?_,?_⟩
    · rw [rrec]
      exact sub_le_self _ (div_nonneg (h0.trans h1) (by positivity))
    · push_cast; linarith

lemma rnn (k : ℕ) : 0 ≤ R k := (rbound k).1.trans (rbound k).2.1

lemma r1 (k : ℕ) : R k ≤ 1 := by
  induction k with
  | zero => exact R0.le
  | succ k ih => exact (rbound k).2.1.trans ih

lemma ds (k : ℕ) : |d true k| * (k+1:ℝ) ≤ 1 := by
  rcases k with _|k
  · simp [d0]
  rcases k with _|k
  · norm_num [d_rec,z]
  rw [d_rec]
  change |R k * z true / _| * _ ≤ _
  rw [abs_div,abs_mul,abs_of_nonneg (rnn k),abs_of_pos (by positivity : (0:ℝ) < 2*(((k+1:ℕ):ℝ)+1))]
  simp only [z,↓reduceIte,abs_neg,abs_one,mul_one]
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have := r1 k
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr this)]

lemma rstep (k : ℕ) :
    ((k+1:ℝ))*R (k+2)^2 ≥ k*R (k+1)^2 ∧
    (k+3:ℝ)*R (k+2)^2 ≤ (k+2:ℝ)*R (k+1)^2 := by
  have h := rbound k
  have lo : (2*(k+1:ℝ)-1)*R (k+1) ≤ 2*(k+1:ℝ)*R (k+2) := by
    rw [rrec,mul_sub,← mul_div_assoc,le_sub_comm,div_le_iff₀ (by positivity)]
    linarith [h.2.2]
  have hi : 2*(k+2:ℝ)*R (k+2) ≤ (2*(k+2:ℝ)-1)*R (k+1) := by
    rw [rrec,mul_sub,mul_div_cancel₀ _ (by positivity)]
    linarith [h.2.1]
  constructor
  · have hlo := pow_le_pow_left₀
      (mul_nonneg (by linarith : 0 ≤ 2*(k+1:ℝ)-1) h.1) lo 2
    apply le_of_mul_le_mul_left _ (show 0 < 4*(k+1:ℝ) by positivity)
    linarith [sq_nonneg (R (k+1))]
  · have hhi := pow_le_pow_left₀
      (mul_nonneg (by positivity) (rnn (k+2))) hi 2
    apply le_of_mul_le_mul_left _ (show 0 < 4*(k+2:ℝ)^2 by positivity)
    have hv := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (k+3:ℝ) by positivity)
    linarith only [hv,mul_nonneg (show 0 ≤ 3*(k:ℝ)+5 by positivity) (sq_nonneg (R (k+1)))]

lemma rup (k : ℕ) : (k+1:ℝ)*R k^2 ≤ 2 := by
  match k with
  | 0 => norm_num [R0]
  | 1 => norm_num [R1]
  | k+2 =>
    have h := rup (k+1)
    push_cast at h ⊢
    linarith [(rstep k).2]

lemma rlo (k : ℕ) : 1/4 ≤ (k+1:ℝ)*R k^2 := by
  have H (i : ℕ) : 1/4 ≤ (i+1:ℝ)*R (i+2)^2 := by
    induction i with
    | zero => norm_num [rrec,R1,R0]
    | succ i ih =>
      have h := (rstep (i+1)).1
      push_cast at h ⊢
      linarith
  match k with
  | 0 => norm_num [R0]
  | 1 => norm_num [R1]
  | k+2 =>
    push_cast
    linarith [H k,sq_nonneg (R (k+2))]


def a (N k : ℕ) := if k ≤ N then amp N k * J (N+k) else 0
def δ (N k : ℕ) := a N k - a N (k+1)
def mass (N : ℕ) := ∑ k ∈ range (N+1), a N k
def leading (N : ℕ) := ∑ k ∈ range (N+1), a N k * d true k

lemma a_zero (N) : a N 0 = 1 := by
  simp only [a,zero_le,↓reduceIte,amp,J,Nat.sub_zero,add_zero]
  field_simp
lemma a_last (N) : a N (N+1) = 0 := by simp [a]
lemma a_nn (N k) : 0 ≤ a N k := by
  rw [a]
  split
  · exact mul_nonneg (by unfold amp; positivity) (Jpos _).le
  · exact le_rfl

variable {N k : ℕ}
lemma a_rec (h : k ≤ N) :
    a N (k+1) * (2*N+2*k+1:ℝ) = a N k * (2*N-2*k:ℝ) := by
  rcases h.eq_or_lt with e|e
  · subst k; rw [a_last]; ring
  have h := e.le
  rw [a,a,if_pos (show k+1 ≤ N from e),if_pos h,← Nat.add_assoc,Js,amp,amp,
    show N-k = N-(k+1)+1 by omega,pow_succ,Nat.factorial_succ]
  push_cast [Nat.cast_sub (show k+1 ≤ N from e)]
  have hn : (k:ℝ) < N := by exact_mod_cast e
  rw [show (N:ℝ)-(k+1)+1 = N-k by ring]
  have hne : (N:ℝ)-k ≠ 0 := by linarith
  rw [show (2:ℝ)*N+2*k+1 = 2*(N+k)+1 by ring,show (2:ℝ)*N-2*k = 2*(N-k) by ring]
  field_simp

lemma deq (h : k ≤ N) :
    δ N k * (2*N+2*k+1:ℝ) = a N k * (4*k+1:ℝ) := by
  unfold δ
  rw [sub_mul,a_rec h]; ring

lemma dnn (h : k ≤ N) : 0 ≤ δ N k := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < (2*N+2*k+1:ℝ) by positivity)
  rw [deq h]; exact mul_nonneg (a_nn _ _) (by positivity)

lemma abel (N : ℕ) (f g : ℕ → ℝ) (h : f 0 = g 0) (hs : ∀ k, f (k+1) = f k + g (k+1)) :
    (∑ k ∈ range (N+1), δ N k * f k) = ∑ k ∈ range (N+1), a N k * g k := by
  have H (j) : (∑ k ∈ range (j+1), δ N k * f k) + a N (j+1) * f j =
      ∑ k ∈ range (j+1), a N k * g k := by
    induction j with
    | zero => simp [δ,h]; ring
    | succ j ih =>
      rw [sum_range_succ,sum_range_succ (f:=fun k => a N k * g k) (j+1),← ih,hs,δ]
      ring
  simpa only [a_last,zero_mul,add_zero] using H N

lemma total (N : ℕ) : (∑ k ∈ range (N+1), δ N k) = 1 := by
  simpa [a_zero] using abel N (fun _ => 1) (fun k => if k = 0 then 1 else 0)
    (by simp) (by simp)

lemma first (N : ℕ) : (∑ k ∈ range (N+1), δ N k * (k+1:ℝ)) = mass N := by
  simpa [mass] using abel N (fun k => (k+1:ℝ)) (fun _ => 1) (by simp) (by simp)

lemma lead (N : ℕ) : (∑ k ∈ range (N+1), δ N k * R k) = leading N := by
  exact abel N R (d true) (by rw [R0,d0]) (by intro k; rw [R,sum_range_succ,R])

lemma second (h : 0 < N) : (∑ k ∈ range (N+1), δ N k * (k+1:ℝ)^2) ≤ 5*N := by
  rw [abel N (fun k => (k+1:ℝ)^2) (fun k => (2*k+1:ℝ))
    (by norm_num) (by intro; push_cast; ring)]
  calc
    _ ≤ ∑ k ∈ range (N+1), δ N k * (5*N:ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have he := Nat.le_of_lt_succ (mem_range.mp hk)
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast he
      have h' : 1 ≤ (N:ℝ) := by exact_mod_cast h
      calc
        _ ≤ a N k * (4*k+1:ℝ) := by gcongr; exact a_nn _ _; linarith
        _ = _ := (deq he).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (dnn he)
    _ = _ := by rw [← sum_mul,total,one_mul]

lemma mass_bound (h : 0 < N) {t : ℝ} (ht : t^4 = N) : mass N ≤ 3*t^2 := by
  have pt (k) (hk : k ∈ range (N+1)) :
      2*t^2 * (δ N k * (k+1:ℝ)) ≤ δ N k * (k+1:ℝ)^2 + δ N k * t^4 := by
    have hd := dnn (Nat.le_of_lt_succ (mem_range.mp hk))
    nlinarith only [mul_nonneg hd (sq_nonneg ((k+1:ℝ)-t^2))]
  have eq := sum_le_sum pt
  rw [← mul_sum,first,sum_add_distrib,← sum_mul,total,one_mul] at eq
  have nn : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*t^2 by
    have : t ≠ 0 := fun he => by rw [← ht,he] at nn; norm_num at nn
    positivity)
  linarith only [eq,second h,ht]

lemma quad_bound (h : 0 < N) :
    (∑ k ∈ range (N+1), a N k * (k:ℝ)^2) ≤ 5*N * mass N := by
  rw [← first,mul_sum]
  apply sum_le_sum
  intro k hk
  have he := Nat.le_of_lt_succ (mem_range.mp hk)
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast he
  have h' : 1 ≤ (N:ℝ) := by exact_mod_cast h
  calc
    _ ≤ a N k * (4*k+1:ℝ) * (k+1:ℝ) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (a_nn _ _)
      nlinarith
    _ = _ := congrArg (· * (k+1:ℝ)) (deq he).symm
    _ ≤ 5*N * (δ N k * (k+1:ℝ)) := by
      rw [← mul_assoc (5*(N:ℝ)),mul_comm (5*(N:ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (dnn he))
        (by positivity)


lemma leading_low (h : 0 < N) {t : ℝ} (ht : t^4 = N) (hp : 0 < t) :
    1/9 ≤ t * leading N := by
  have e (k : ℕ) : 1 ≤ 6*t*R k + (k+1:ℝ)/(9*t^2) := by
    by_cases he : (k+1:ℝ) ≤ 9*t^2
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have he' := mul_le_mul_of_nonneg_right he (sq_nonneg (R k))
      have hh : 0 ≤ 6*t*R k := mul_nonneg (by positivity) (rnn k)
      nlinarith only [he',rlo k,hh]
    · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (rnn k))
        ((one_le_div (by positivity)).2 (le_of_not_ge he))
  have H (k) (hk : k ∈ range (N+1)) :
      δ N k ≤ 6*t*(δ N k*R k) + (δ N k*(k+1:ℝ))/(9*t^2) := by
    have hh := mul_le_mul_of_nonneg_left (e k) (dnn (Nat.le_of_lt_succ (mem_range.mp hk)))
    rw [mul_one,mul_add,← mul_div_assoc] at hh
    linarith
  have eq := sum_le_sum H
  rw [total,sum_add_distrib,← mul_sum,lead,← sum_div,first] at eq
  have hm : mass N / (9*t^2) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mass_bound h ht]
  linarith

lemma lead_square (h : 0 < N) :
    (∑ k ∈ range (N+1), δ N k * R k^2) ≤ 4 * mass N / N := by
  rw [mass,mul_sum,sum_div]
  apply sum_le_sum
  intro k hk
  have he := Nat.le_of_lt_succ (mem_range.mp hk)
  have hδ := dnn he
  have ha := a_nn N k
  have eq : δ N k * (2*N:ℝ) ≤ a N k * (4*(k+1):ℝ) := by
    rw [← show (4*k+1:ℝ)+3 = 4*(k+1:ℝ) by ring,mul_add,← deq he]
    nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) k)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right eq (sq_nonneg (R k)),
    mul_le_mul_of_nonneg_left (rup k) ha]

lemma leading_high (h : 0 < N) {t : ℝ} (ht : t^4 = N) :
    t * leading N ≤ 7 := by
  have H (k) (hk : k ∈ range (N+1)) :
      2*t*(δ N k*R k) ≤ δ N k + t^2 * (δ N k * R k^2) := by
    linarith only [mul_nonneg (dnn (Nat.le_of_lt_succ (mem_range.mp hk)))
      (sq_nonneg (t * R k - 1))]
  have eq := sum_le_sum H
  rw [← mul_sum,lead,sum_add_distrib,total,← mul_sum] at eq
  have e : t^2 * (∑ k ∈ range (N+1), δ N k * R k^2) ≤ 12 := by
    apply (mul_le_mul_of_nonneg_left (lead_square h) (sq_nonneg t)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (mass_bound h ht) (sq_nonneg t),ht]
  linarith

end Scalar


namespace Bounds
open Roommates.Analysis Roommates.Count Roommates.Scalar Real
variable {N k : ℕ}
def block (N k : ℕ) :=
  ∑ p ∈ cls (univ : Finset (Fin (2*N))) k, wt p * prob p

lemma group_prob (N : ℕ) :
    solvableProb (2*N) = ∑ k ∈ range (N+1), block N k := by
  rw [prob_sum]
  apply class_sum
  rintro p ⟨i,hi⟩
  have he (I : Instance (2*N)) : ¬ Good I p := fun h => h.ne i hi
  simp [prob,he]

lemma block_approx (hN : 0 < N) (hk : k ≤ N) :
    |block N k - a N k * d true k * profile (2*N) (2*k)| ≤
      a N k * err (2*N) (2*k) := by
  let s := cls (univ : Finset (Fin (2*N))) k
  let J' := J (N+k)
  let B' := profile (2*N) (2*k)
  let E' := err (2*N) (2*k)
  have aE : 0 ≤ amp N k := by unfold amp; positivity
  have hJ : 0 < J' := Jpos _
  have hE : 0 ≤ E' := by
    unfold E' err
    have := Kpos
    positivity
  have eq : a N k * d true k * B' = ∑ p ∈ s, wt p * (J' * B') := by
    rw [← sum_mul,weighted N k hk,a,if_pos hk]
    unfold J'
    ring
  rw [block,eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have H (p) (hp : p ∈ s) :
      |wt p * prob p - wt p * (J' * B')| ≤ J' * E' := by
    obtain ⟨hs,_,he⟩ := cls_iff.mp hp
    have hd (i) : p i ≠ i := mem_support.mp (by rw [hs]; exact mem_univ _)
    have hb := estimate hd (by omega) (l:=N+k) (by omega)
    rw [he] at hb
    rw [← mul_sub,abs_mul,abs_wt,one_mul]
    exact hb
  apply (sum_le_sum H).trans
  rw [sum_const,nsmul_eq_mul,unsigned N k hk,a,if_pos hk]
  change amp N k * d false k * (J' * E') ≤ amp N k * J' * E'
  rw [mul_assoc (amp N k) J']
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right aE (du k)) (mul_nonneg hJ.le hE)

lemma bias (hN : 0 < N) (k : ℕ) :
    |a N k * d true k * profile (2*N) (2*k) - a N k * d true k * exp (1/2)| ≤
      a N k * (2*exp (1/2) / N) := by
  have e : profile (2*N) (2*k) - exp (1/2) =
      exp (1/2) * ((8*k+1:ℝ)/(2*(2*N+2*k+1))) := by
    rw [profile]
    push_cast
    ring
  rw [← mul_sub,e,abs_mul,abs_mul,abs_of_nonneg (a_nn N k),
    abs_of_nonneg (by positivity : 0 ≤ exp (1/2) * ((8*k+1:ℝ)/(2*(2*N+2*k+1)))),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (a_nn N k)
  have div : (8*k+1:ℝ)/(2*(2*N+2*k+1)) ≤ 2*(k+1:ℝ)/N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) N)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left div (exp_pos _).le) (abs_nonneg _))
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (ds k) (exp_pos (1/2)).le]

def C := 3*K*3320+2*exp (1/2)
lemma Cpos : 0 < C := by unfold C; have := Kpos; positivity

lemma totals (hN : 0 < N) :
    |solvableProb (2*N) - leading N * exp (1/2)| ≤ C * mass N / N := by
  rw [group_prob,leading,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (k) : a N k * err (2*N) (2*k) + a N k * (2*exp (1/2) / N) =
      (3*K*3000+2*exp (1/2))/N * a N k +
      (3*K*64/(N:ℝ)^2) * (a N k * (k:ℝ)^2) := by
    unfold err
    push_cast
    field_simp
    ring
  have H (k) (hk : k ∈ range (N+1)) :
      |block N k - a N k * d true k * exp (1/2)| ≤
      (3*K*3000+2*exp (1/2))/N * a N k +
      (3*K*64/(N:ℝ)^2) * (a N k * (k:ℝ)^2) := by
    rw [← he]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (block_approx hN (Nat.le_of_lt_succ (mem_range.mp hk))) (bias hN k))
  apply (sum_le_sum H).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have eq : (∑ k ∈ range (N+1), a N k) = mass N := rfl
  rw [eq]
  have := Kpos
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (quad_bound hN)
    (by positivity : 0 ≤ 3*K*64/(N:ℝ)^2)) _)
  unfold C
  field_simp
  linarith

lemma tail (hN : 0 < N) {t : ℝ} (ht : t^4 = N) (hp : 54*C ≤ t) :
    1/18 ≤ t * solvableProb (2*N) ∧ t * solvableProb (2*N) ≤ 7 * exp (1/2) + 1 := by
  have hc := Cpos
  have ht' : 0 < t := by linarith
  have hz : t * (C * mass N / N) ≤ 1/18 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mass_bound hN ht) hc.le) ht'.le)
    linarith only [ht,mul_le_mul_of_nonneg_right hp (pow_pos ht' 3).le]
  have ha := mul_le_mul_of_nonneg_left (totals hN) ht'.le
  rw [← abs_of_pos ht',← abs_mul,abs_of_pos ht',mul_sub] at ha
  obtain ⟨lo,hi⟩ := abs_le.mp (ha.trans hz)
  have h1 : 1 ≤ exp (1/2) := one_le_exp_iff.mpr (by norm_num)
  constructor
  · linarith only [lo,mul_le_mul_of_nonneg_right (leading_low hN ht ht') (exp_pos (1/2)).le,h1]
  · linarith only [hi,mul_le_mul_of_nonneg_right (leading_high hN ht) (exp_pos (1/2)).le]

end Bounds


end Roommates

open Roommates Roommates.Bounds Real

theorem OMA.solution : type_of% @OMA.S_opg_random_stable_roommates.main := by
  apply of_eventual
  let w := (2:ℝ)^(1/4:ℝ)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨w*(1/18),w*(7*exp (1/2)+1),by positivity,by positivity,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * (54*C)^4)
  filter_upwards [eventually_ge_atTop M] with n hn he
  obtain ⟨N,rfl⟩ := he
  rw [← two_mul]
  have ht0 : (54*C)^4 < (N:ℝ) := by
    have h : (M:ℝ) ≤ (N:ℝ)+N := by exact_mod_cast hn
    linarith
  have hN' : (0:ℝ) < N := lt_of_le_of_lt (by positivity) ht0
  have hN : 0 < N := by exact_mod_cast hN'
  let t := (N:ℝ)^(1/4:ℝ)
  have ht : t^4 = N := by
    unfold t
    rw [← Real.rpow_mul_natCast hN'.le]
    norm_num
  have hb : 54*C ≤ t := by
    by_contra! h
    have ht' : 0 ≤ t := by unfold t; positivity
    have hh := pow_le_pow_left₀ ht' h.le 4
    linarith
  obtain ⟨lo,hi⟩ := Roommates.Bounds.tail hN ht hb
  have eq : scaled (2*N) = w * (t * solvableProb (2*N)) := by
    rw [scaled,Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) hN'.le]
    unfold w t
    ring
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left lo hw.le,mul_le_mul_of_nonneg_left hi hw.le⟩

