import OMAStatements.S_mo_402670_c2
import Mathlib

open OMA.S_mo_402670_c2

namespace BinaryRows

variable {s p m r c : ℕ} {P Q : Multiset ℕ} {a : Mask s}

-- 在已有的较短行上方，检查长度为 p、下方已有 r 个等长行的候选行。
def Fits (s : ℕ) (P : Multiset ℕ) (p r : ℕ) : Prop :=
  ∀ c, 1 ≤ c → c ≤ p →
    hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1

def Tracks (s : ℕ) (P : Multiset ℕ) (p : ℕ) (a : Mask s) : Prop :=
  ∀ r, testBit s a r = true ↔ Fits s P p r

lemma hook_gap (h : ∀ q ∈ P, q < p → q < c) :
    hookBase P p c = p - c + 1 := by
  have he : P.filter (fun q => c ≤ q ∧ q < p) = 0 :=
    Multiset.filter_eq_nil.mpr fun q hq h' => (h q hq h'.2).not_ge h'.1
  simp [hookBase, he]

lemma hook_append (h : ∀ q ∈ Q, p ≤ q) :
    hookBase (P + Q) p c = hookBase P p c := by
  have he : Q.filter (fun q => c ≤ q ∧ q < p) = 0 :=
    Multiset.filter_eq_nil.mpr fun q hq h' => (h q hq).not_gt h'.2
  simp [hookBase, Multiset.filter_add, he]

-- 末列钩长为 r + 1，因此掩码之外的所有偏移量都有确定的答案。
lemma tracks_of_short (hp : 1 ≤ p)
    (h : ∀ r, r < s - 1 → (testBit s a r = true ↔ Fits s P p r)) :
    Tracks s P p a := by
  intro r
  by_cases hr : r < s - 1
  · exact h r hr
  rw [testBit, dif_neg hr, decide_eq_true_eq]
  constructor
  · intro hsr c _ _
    unfold hookBase
    omega
  · intro hf
    have ht := hf p hp le_rfl
    rw [hook_gap (fun _ _ hq => hq)] at ht
    omega

lemma initial (s : ℕ) : Tracks s 0 1 (fun _ => true) := by
  apply tracks_of_short le_rfl
  intro r hr
  rw [testBit, dif_pos hr]
  refine iff_of_true rfl ?_
  intro c hc hc'
  rw [hook_gap (by simp)]
  omega

lemma hook_double (hp : 1 ≤ p) (hP : ∀ q ∈ P, q < p) (hc : c ≤ p) :
    hookBase (P + Multiset.replicate m p) (p * 2) c =
      hookBase P p c + (p + m) := by
  have he : P.filter (fun q => c ≤ q ∧ q < p * 2) =
      P.filter (fun q => c ≤ q ∧ q < p) := by
    apply Multiset.filter_congr
    intro q hq
    have := hP q hq
    omega
  have hr : (Multiset.replicate m p).filter (fun q => c ≤ q ∧ q < p * 2) =
      Multiset.replicate m p := by
    apply Multiset.filter_eq_self.mpr
    intro q hq
    have := (Multiset.mem_replicate.mp hq).2
    omega
  unfold hookBase
  rw [Multiset.filter_add, he, hr, Multiset.card_add, Multiset.card_replicate]
  omega

lemma le_after (hP : ∀ q ∈ P, q < p) :
    ∀ q ∈ P + Multiset.replicate m p, q ≤ p := by
  intro q hq
  rcases Multiset.mem_add.mp hq with hq | hq
  · exact (hP _ hq).le
  · exact (Multiset.mem_replicate.mp hq).2.le

-- 前 p 列复用旧的检查，后 p 列的钩长恰好覆盖 r+1 到 r+p。
lemma tracks_advance (hp : 1 ≤ p) (hP : ∀ q ∈ P, q < p) (ha : Tracks s P p a) :
    Tracks s (P + Multiset.replicate m p) (p * 2) (advance s p m a) := by
  apply tracks_of_short (by omega)
  intro r hr
  rw [testBit, dif_pos hr]
  unfold Tracks at ha
  simp only [advance, Bool.and_eq_true, decide_eq_true_eq, ha]
  constructor
  · rintro ⟨hs, hf⟩ c hc hcp
    by_cases h : c ≤ p
    · rw [hook_double hp hP h, Nat.add_assoc]
      exact hf c hc h
    · rw [hook_gap (fun q hq _ => lt_of_le_of_lt (le_after hP q hq) (by omega))]
      omega
  · intro hf
    constructor
    · by_contra! h
      have ht := hf (p * 2 + 1 + r - s) (by omega) (by omega)
      rw [hook_gap (fun q hq _ => lt_of_le_of_lt (le_after hP q hq) (by omega))] at ht
      omega
    · intro c hc hcp
      have ht := hf c hc (by omega)
      rw [hook_double hp hP hcp, Nat.add_assoc] at ht
      exact ht

lemma choice_iff (hs : 1 ≤ s) (ha : Tracks s P p a) :
    m ∈ choices s a ↔ ∀ r, r < m → Fits s P p r := by
  unfold Tracks at ha
  simp only [choices, Finset.mem_filter, Finset.mem_range, ha]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hm
  have ht := (ha (s - 1)).mpr (h _ (by omega))
  simp only [testBit, dif_neg (lt_irrefl _), decide_eq_true_eq] at ht
  omega

-- 添加较长的行不会改变已有的钩长。
lemma keep_short (h : IsBinaryCore s (P + Q))
    (hsep : ∀ x ∈ P, ∀ y ∈ Q, x ≤ y) : IsBinaryCore s P := by
  constructor
  · exact fun x hx => h.1 x (Multiset.mem_add.mpr (.inl hx))
  · intro x hx c hc hcx r hr
    have ht := h.2 x (Multiset.mem_add.mpr (.inl hx)) c hc hcx r
      (by rw [Multiset.count_add]; omega)
    rw [hook_append (hsep x hx)] at ht
    exact ht

lemma append_iff (hs : 1 ≤ s) (hp : ∃ i : ℕ, p = 2 ^ i)
    (hP : ∀ q ∈ P, q < p) (hc : IsBinaryCore s P) (ha : Tracks s P p a) :
    IsBinaryCore s (P + Multiset.replicate m p) ↔ m ∈ choices s a := by
  have hn : p ∉ P := fun h => (hP _ h).false
  have hcount : (P + Multiset.replicate m p).count p = m := by
    rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hn,
      Multiset.count_replicate_self, zero_add]
  have hrep : ∀ q ∈ Multiset.replicate m p, p ≤ q :=
    fun _ hq => (Multiset.mem_replicate.mp hq).2.ge
  rw [choice_iff hs ha]
  constructor
  · intro h r hr c h1 h2
    have hmem : p ∈ P + Multiset.replicate m p :=
      Multiset.count_pos.mp (by rw [hcount]; omega)
    have ht := h.2 p hmem c h1 h2 r (by rw [hcount]; exact hr)
    rw [hook_append hrep] at ht
    exact ht
  · intro h
    constructor
    · intro q hq
      rcases Multiset.mem_add.mp hq with hq | hq
      · exact hc.1 _ hq
      · rw [(Multiset.mem_replicate.mp hq).2]
        exact hp
    · intro q hq c h1 h2 r hr
      rcases Multiset.mem_add.mp hq with hq | hq
      · have hlt := hP q hq
        have hnq : q ∉ Multiset.replicate m p := fun he => hlt.not_ge (hrep q he)
        rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnq, add_zero] at hr
        rw [hook_append (fun x hx => hlt.le.trans (hrep x hx))]
        exact hc.2 q hq c h1 h2 r hr
      · have he := (Multiset.mem_replicate.mp hq).2
        subst q
        rw [hcount] at hr
        rw [hook_append hrep]
        exact h r hr c h1 h2

lemma power_gap {q : ℕ} (hp : ∃ i : ℕ, p = 2 ^ i) (hq : ∃ j : ℕ, q = 2 ^ j)
    (hlt : p < q) : p * 2 ≤ q := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rw [← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  by_contra! h
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

-- 若 p ≥ 2s，则第 p+1-s 列没有较短行，且最下方的 p 行有钩长 s。
lemma part_bound (hs : 1 ≤ s) (h : IsBinaryCore s P) (hp : p ∈ P) : p < 2 * s := by
  by_contra! hbig
  have ht := h.2 p hp (p + 1 - s) (by omega) (by omega) 0 (Multiset.count_pos.mpr hp)
  have hg : ∀ q ∈ P, q < p → q < p + 1 - s := by
    intro q hq hlt
    have := power_gap (h.1 _ hq) (h.1 _ hp) hlt
    omega
  rw [hook_gap hg] at ht
  omega

-- X 只记录待添加的行，权重也只对 X 计算。
def Valid (s : ℕ) (P : Multiset ℕ) (p : ℕ) (X : Multiset ℕ) : Prop :=
  (∀ q ∈ X, p ≤ q) ∧ IsBinaryCore s (P + X)

lemma valid_split {X : Multiset ℕ} (hs : 1 ≤ s) (hp : ∃ i : ℕ, p = 2 ^ i)
    (hP : ∀ q ∈ P, q < p) (hc : IsBinaryCore s P) (ha : Tracks s P p a) :
    Valid s P p X ↔ ∃ m ∈ choices s a, ∃ Y,
      Valid s (P + Multiset.replicate m p) (p * 2) Y ∧
      Multiset.replicate m p + Y = X := by
  constructor
  · rintro ⟨hx, hcore⟩
    let m := X.count p
    let Y := X.filter (fun q => ¬p = q)
    have he : Multiset.replicate m p + Y = X := by
      unfold m Y
      rw [← Multiset.filter_eq]
      exact Multiset.filter_add_not (Eq p) X
    have hy : ∀ q ∈ Y, p * 2 ≤ q := by
      intro q hq
      obtain ⟨hq', hne⟩ := Multiset.mem_filter.mp hq
      exact power_gap hp (hcore.1 q (Multiset.mem_add.mpr (.inr hq')))
        (lt_of_le_of_ne (hx q hq') hne)
    have hall : IsBinaryCore s (P + Multiset.replicate m p + Y) := by
      rw [add_assoc, he]
      exact hcore
    refine ⟨m, ?_, Y, ⟨hy, hall⟩, he⟩
    apply (append_iff hs hp hP hc ha).mp
    apply keep_short hall
    intro x hx' y hy'
    have := le_after hP x hx'
    have := hy y hy'
    omega
  · rintro ⟨m, _, Y, ⟨hy, hall⟩, rfl⟩
    refine ⟨?_, by rwa [← add_assoc]⟩
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · exact (Multiset.mem_replicate.mp hq).2.ge
    · have := hy q hq
      omega

variable {R : Type} [CommSemiring R]

-- 用重数区分各分支，即使它们产生同一个后继掩码也不会发生重计。
def branch (p : ℕ) (F : ℕ → Finset (Multiset ℕ)) (m : ℕ) : Finset (Multiset ℕ) :=
  (F m).image fun Y => Multiset.replicate m p + Y

lemma branch_count {F : ℕ → Finset (Multiset ℕ)} {X : Multiset ℕ}
    (hp : 1 ≤ p) (hF : ∀ Y ∈ F m, ∀ q ∈ Y, p * 2 ≤ q)
    (hX : X ∈ branch p F m) : X.count p = m := by
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
  have hn : p ∉ Y := by
    intro h
    have := hF Y hY p h
    omega
  rw [Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem hn, add_zero]

lemma branch_sum {F : ℕ → Finset (Multiset ℕ)} {M : Finset ℕ} (hp : 1 ≤ p)
    (hF : ∀ m ∈ M, ∀ Y ∈ F m, ∀ q ∈ Y, p * 2 ≤ q) (w : ℕ → R) :
    (∑ X ∈ M.biUnion (branch p F), (X.map w).prod) =
      ∑ m ∈ M, w p ^ m * ∑ Y ∈ F m, (Y.map w).prod := by
  have hd : (M : Set ℕ).PairwiseDisjoint (branch p F) := by
    intro m hm n hn hne
    apply Finset.disjoint_left.mpr
    intro X hx hy
    exact hne ((branch_count hp (hF m hm) hx).symm.trans (branch_count hp (hF n hn) hy))
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro m _
  unfold branch
  rw [Finset.sum_image (by intro X _ Y _ h; exact add_left_cancel h), Finset.mul_sum]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]

lemma transfer_apply (w : ℕ → R) (v : Mask s → R) :
    (transfer s p w).mulVec v a =
      ∑ m ∈ choices s a, w p ^ m * v (advance s p m a) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [transfer, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

noncomputable def run (s i k : ℕ) (w : ℕ → R) : Mask s → R :=
  ((List.range' i k).map (fun j => transfer s (2 ^ j) w)).prod.mulVec (fun _ => 1)

lemma run_zero (i : ℕ) (w : ℕ → R) : run s i 0 w a = 1 := by
  simp [run, Matrix.one_mulVec]

lemma run_succ (i k : ℕ) (w : ℕ → R) :
    run s i (k + 1) w a =
      ∑ m ∈ choices s a, w (2 ^ i) ^ m * run s (i+1) k w (advance s (2 ^ i) m a) := by
  unfold run
  rw [List.range'_succ, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, transfer_apply]

-- 终点处的下一个二次幂至少为 2s。对剩余的转移次数归纳，
-- 在选择系数半环及权重之前先构造有限集。
def Enumerates (s i k : ℕ) (P : Multiset ℕ) (a : Mask s) (F : Finset (Multiset ℕ)) : Prop :=
  (∀ X, X ∈ F ↔ Valid s P (2 ^ i) X) ∧
  ∀ (R : Type) [CommSemiring R] (w : ℕ → R), (∑ X ∈ F, (X.map w).prod) = run s i k w a

lemma enumerate (hs : 1 ≤ s) (i k : ℕ) (hend : 2 * s ≤ 2 ^ (i + k))
    (hP : ∀ q ∈ P, q < 2 ^ i) (hc : IsBinaryCore s P) (ha : Tracks s P (2 ^ i) a) :
    ∃ F, Enumerates s i k P a F := by
  classical
  induction k generalizing i P a with
  | zero =>
    refine ⟨{0}, ?_, ?_⟩
    · intro X
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨by simp, by simpa using hc⟩
      · rintro ⟨hx, hall⟩
        apply Multiset.eq_zero_of_forall_notMem
        intro q hq
        have hlt := part_bound hs hall (Multiset.mem_add.mpr (.inr hq))
        exact hlt.not_ge (hend.trans (hx q hq))
    · intro R _ w
      simp [run_zero]
  | succ k ih =>
    have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hpow : ∃ j : ℕ, 2 ^ i = 2 ^ j := ⟨i, rfl⟩
    have hnext : ∀ m ∈ choices s a, ∃ F,
        Enumerates s (i+1) k (P + Multiset.replicate m (2 ^ i)) (advance s (2 ^ i) m a) F := by
      intro m hm
      apply ih
      · rwa [show i + 1 + k = i + (k + 1) by omega]
      · intro q hq
        have := le_after hP q hq
        rw [pow_succ]
        omega
      · exact (append_iff hs hpow hP hc ha).mpr hm
      · rw [pow_succ]
        exact tracks_advance hp hP ha
    choose! F hF using hnext
    have hmem : ∀ m ∈ choices s a, ∀ Y, Y ∈ F m ↔
        Valid s (P + Multiset.replicate m (2 ^ i)) (2 ^ i * 2) Y := by
      intro m hm
      simpa only [pow_succ] using (hF m hm).1
    refine ⟨(choices s a).biUnion (branch (2 ^ i) F), ?_, ?_⟩
    · intro X
      rw [Finset.mem_biUnion, valid_split hs hpow hP hc ha]
      apply exists_congr
      intro m
      apply and_congr_right
      intro hm
      simp only [branch, Finset.mem_image, hmem m hm]
    · intro R _ w
      rw [branch_sum hp (fun m hm Y hY => ((hmem m hm Y).mp hY).1), run_succ]
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [(hF m hm).2 R w]

end BinaryRows

open BinaryRows

theorem OMA.solution : type_of% @OMA.S_mo_402670_c2.main := by
  intro s hs
  let k := Nat.log 2 (2 * s - 1) + 1
  have hend : 2 * s ≤ 2 ^ (0 + k) := by
    rw [zero_add]
    have h : 2 * s - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have he : IsBinaryCore s 0 := by simp [IsBinaryCore, IsCore]
  obtain ⟨F, hF, hw⟩ := enumerate hs 0 k hend (by simp) he (initial s)
  have hmem : ∀ X, X ∈ F ↔ IsBinaryCore s X := by
    intro X
    rw [hF, Valid, zero_add, pow_zero]
    refine and_iff_right_of_imp ?_
    intro h q hq
    obtain ⟨j, rfl⟩ := h.1 q hq
    exact Nat.one_le_pow _ _ (by decide)
  refine ⟨?_, F, hmem, hw⟩
  have heq : {X : Multiset ℕ | IsBinaryCore s X} = (F : Set (Multiset ℕ)) :=
    Set.ext fun X => (hmem X).symm
  rw [heq, Set.ncard_coe_finset]
  have h := hw ℕ (fun _ => 1)
  simp only [Multiset.prod_map_one, Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one] at h
  exact h
