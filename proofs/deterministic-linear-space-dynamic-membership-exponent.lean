import OMAStatements.S_deterministic_linear_space_dynamic_membership_exponent

open Finset
open OMA.S_deterministic_linear_space_dynamic_membership_exponent

namespace CellSampling

/-- 固定 d 个地址。每增加一个必须包含的地址，样本数至多缩小 a 倍。 -/
private lemma sampleRatio {s r d a : ℕ} (hrs : r ≤ s) (hd : d ≤ r)
    (ha : s ≤ a * (r - d)) :
    s.choose r ≤ a ^ d * (s - d).choose (r - d) := by
  induction d generalizing s r with
  | zero => simp
  | succ d ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    rw [Nat.succ_sub_succ_eq_sub] at ha
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    have hs : s + 1 ≤ a * (r + 1) :=
      ha.trans (Nat.mul_le_mul_left _ (by omega))
    calc
      (s + 1).choose (r + 1) ≤ a * s.choose r := by
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
        rw [← Nat.add_one_mul_choose_eq]
        exact (Nat.mul_le_mul_right (s.choose r) hs).trans_eq (Nat.mul_right_comm _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left a (ih (by omega) (by omega) (by omega))

/-- 对键与覆盖其全部地址的 r 元样本之间的关联作双重计数。 -/
private lemma countKeys {α : Type} {s r L B : ℕ} (U : Finset α)
    (p : α → Finset (Fin s)) (hr : r ≤ s)
    (hit : ∀ x ∈ U, (p x).card ≤ r ∧
      s.choose r ≤ L * (s - (p x).card).choose (r - (p x).card))
    (cap : ∀ R : Finset (Fin s), R.card = r →
      (U.filter (fun x => p x ⊆ R)).card ≤ B) :
    U.card ≤ L * B := by
  let T := (univ : Finset (Fin s)).powersetCard r
  have hT : T.card = s.choose r := by simp [T]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hr)
  calc
    U.card * s.choose r = ∑ _x ∈ U, s.choose r := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ U, L * (T.filter (p x ⊆ ·)).card := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hd, he⟩ := hit x hx
      dsimp [T]
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hd, card_univ, Fintype.card_fin]
      exact he
    _ = L * ∑ R ∈ T, (U.filter fun x => p x ⊆ R).card := by
      rw [← mul_sum]
      exact congrArg (L * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := U) (t := T) (fun x R => p x ⊆ R))
    _ ≤ L * ∑ _R ∈ T, B :=
      Nat.mul_le_mul_left _ (sum_le_sum fun R hR => cap R (mem_powersetCard.mp hR).2)
    _ = L * B * s.choose r := by rw [sum_const, smul_eq_mul, hT]; ring

/-- 若样本能解码 N*b 个新键，就能把它们分成 N 组，每组任选一个插入。
这些 b^N 个插入集在样本上的存储内容必须两两不同。 -/
private lemma capacity {N C b : ℕ} {p : Probes N C} (ok : Supports p)
    {q : List (Word N)} (hq : q.length < N)
    (R : Finset (Fin (C * N))) (Y : Finset (Word N))
    (covered : ∀ x ∈ Y, x ∉ q ∧ p q x ⊆ R)
    (small : (2 ^ (2 * Nat.clog 2 N)) ^ R.card < b ^ N) :
    Y.card ≤ N * b := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin N × Fin b) (s := Y) (by simpa using h.le)
  obtain ⟨store, read, spec⟩ := ok q hq
  let keys (f : Fin N → Fin b) := univ.image (fun i => e (i, f i))
  have keysCard (f : Fin N → Fin b) : (keys f).card = N := by
    unfold keys
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    exact congrArg Prod.fst (e.injective hij)
  have fresh (f : Fin N → Fin b) : ∀ y ∈ q, y ∉ keys f := by
    intro y hy hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    exact (covered _ (he ⟨(i, f i), rfl⟩)).1 hy
  let code (f : Fin N → Fin b) : ↥R → Word N := fun j => store (keys f) j.val
  have inj : Function.Injective code := by
    intro f g hfg
    funext i
    let x := e (i, f i)
    have sub : p q x ⊆ R := (covered x (he ⟨(i, f i), rfl⟩)).2
    have eq : (fun j : ↥(p q x) => store (keys f) j.val) =
        (fun j : ↥(p q x) => store (keys g) j.val) := by
      funext j
      exact congrFun hfg ⟨j.val, sub j.property⟩
    have hx : x ∈ keys f := mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have ans := (spec (keys f) (keysCard f) (fresh f) x).mpr hx
    rw [eq] at ans
    have hxg := (spec (keys g) (keysCard g) (fresh g) x).mp ans
    obtain ⟨j, _, hj⟩ := mem_image.mp hxg
    have pair : (j, g j) = (i, f i) := e.injective hj
    have hj' : j = i := congrArg Prod.fst pair
    subst j
    exact (congrArg Prod.snd pair).symm
  apply small.not_ge
  simpa only [Fintype.card_fun, Fintype.card_coe, Word, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

private def cheap {N C : ℕ} (p : Probes N C) (q : List (Word N)) : Finset (Word N) :=
  univ.filter (fun x => x ∉ q ∧ 4 * Nat.clog 2 (8 * C) * (p q x).card ≤ Nat.clog 2 N)

/-- 对低成本键，均匀选取 N/4 个地址时，覆盖概率至少为 2^(-⌊m/4⌋)。 -/
private lemma frequent {N C d : ℕ} (hN : 256 ≤ N) (hC : 1 ≤ C)
    (hd : 4 * Nat.clog 2 (8 * C) * d ≤ Nat.clog 2 N) :
    d ≤ N / 4 ∧ (C * N).choose (N / 4) ≤
      2 ^ (Nat.clog 2 N / 4) * (C * N - d).choose (N / 4 - d) := by
  have hlog : Nat.clog 2 N ≤ N :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hc : 3 ≤ Nat.clog 2 (8 * C) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 2 < 8 * C)
  have hcd := Nat.mul_le_mul_right d hc
  rw [mul_assoc] at hd
  have hd12 : 12 * d ≤ N := by omega
  have hn : N ≤ C * N := by simpa using Nat.mul_le_mul_right N hC
  refine ⟨by omega, ?_⟩
  have hscale : C * N ≤ 8 * C * (N / 4 - d) := by
    calc
      C * N ≤ C * (8 * (N / 4 - d)) := by
        apply Nat.mul_le_mul_left
        omega
      _ = _ := by ring
  have hpow : (8 * C) ^ d ≤ 2 ^ (Nat.clog 2 N / 4) := by
    calc
      _ ≤ (2 ^ Nat.clog 2 (8 * C)) ^ d :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (sampleRatio (by omega) (by omega) hscale).trans (Nat.mul_le_mul_right _ hpow)

/-- 一个样本有 2*m*⌊N/4⌋ 位，装不下每组 ⌊m/2⌋+1 位的 N 组独立选择。 -/
private lemma fewCheap {N C : ℕ} (hN : 256 ≤ N) (hC : 1 ≤ C)
    {p : Probes N C} (ok : Supports p) (q : List (Word N)) (hq : q.length < N) :
    2 * (cheap p q).card ≤ 2 ^ (2 * Nat.clog 2 N) := by
  let m := Nat.clog 2 N
  have hm : 8 ≤ m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 7 < N)
  have hn : N ≤ C * N := by simpa using Nat.mul_le_mul_right N hC
  have hbits : 2 * m * (N / 4) < (m / 2 + 1) * N := by
    have h₁ := Nat.mul_le_mul_left (2 * m) (show 4 * (N / 4) ≤ N by omega)
    have h₂ := Nat.mul_lt_mul_of_pos_right (show 2 * m < 4 * (m / 2 + 1) by omega)
      (show 0 < N by omega)
    nlinarith only [h₁, h₂]
  have bound : (cheap p q).card ≤ 2 ^ (m / 4) * (N * 2 ^ (m / 2 + 1)) := by
    refine countKeys (r := N / 4) (cheap p q) (p q) (by omega) ?_ ?_
    · intro x hx
      exact frequent hN hC (mem_filter.mp hx).2.2
    · intro R hR
      refine capacity ok hq R _ ?_ ?_
      · intro x hx
        obtain ⟨hx, sub⟩ := mem_filter.mp hx
        exact ⟨(mem_filter.mp hx).2.1, sub⟩
      · rw [hR, ← pow_mul, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) hbits
  calc
    _ ≤ 2 * (2 ^ (m / 4) * (N * 2 ^ (m / 2 + 1))) := Nat.mul_le_mul_left _ bound
    _ ≤ 2 * (2 ^ (m / 4) * (2 ^ m * 2 ^ (m / 2 + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) N)))
    _ = 2 ^ (1 + (m / 4 + (m + (m / 2 + 1)))) := by simp only [pow_add, pow_one]
    _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)

/-- 排除已插入、已查询、低成本三类键，仍有可选的键。 -/
private lemma nextQuery {N C : ℕ} (hN : 256 ≤ N) (hC : 1 ≤ C)
    {p : Probes N C} (ok : Supports p) {A : Finset (Word N)} (hA : A.card = N)
    {q : List (Word N)} (hq : q.length < N) :
    ∃ x : Word N, x ∉ q ∧ x ∉ A ∧
      Nat.clog 2 N < 4 * Nat.clog 2 (8 * C) * (p q x).card := by
  have hu : (univ : Finset (Word N)).card = 2 ^ (2 * Nat.clog 2 N) := by
    rw [card_univ, Fintype.card_fin]
  have large : 4 * N ≤ 2 ^ (2 * Nat.clog 2 N) := by
    have he := Nat.le_pow_clog (by decide : 1 < 2) N
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (by omega) he
  have less : ((A ∪ q.toFinset) ∪ cheap p q).card < (univ : Finset (Word N)).card := by
    have h₁ := card_union_le A q.toFinset
    have h₂ := card_union_le (A ∪ q.toFinset) (cheap p q)
    have h₃ := q.toFinset_card_le
    have h₄ := fewCheap hN hC ok q hq
    omega
  obtain ⟨x, hx, outside⟩ := exists_mem_notMem_of_card_lt_card less
  have hq' : x ∉ q := fun hxq =>
    outside (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hxq)))
  have ha : x ∉ A := fun hxa => outside (mem_union_left _ (mem_union_left _ hxa))
  refine ⟨x, hq', ha, lt_of_not_ge fun le => ?_⟩
  exact outside (mem_union_right _ (show x ∈ cheap p q from mem_filter.mpr ⟨hx, hq', le⟩))

end CellSampling

open CellSampling

theorem OMA.solution :
    type_of% @OMA.S_deterministic_linear_space_dynamic_membership_exponent.main := by
  intro N C hN hC p ok
  refine ⟨fewCheap hN hC ok, ?_⟩
  intro A hA
  have build : ∀ k : ℕ, k ≤ N →
      ∃ q : List (Word N), q.length = k ∧ q.Nodup ∧ (∀ x ∈ q, x ∉ A) ∧
        k * Nat.clog 2 N + k ≤ 4 * Nat.clog 2 (8 * C) * queryCost p q := by
    intro k hk
    induction k with
    | zero => exact ⟨[], by simp [queryCost]⟩
    | succ k ih =>
      obtain ⟨q, len, nd, neg, cost⟩ := ih (by omega)
      obtain ⟨x, fresh, miss, high⟩ := nextQuery hN hC ok hA (q := q) (by omega)
      refine ⟨x :: q, by simp [len], List.nodup_cons.mpr ⟨fresh, nd⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact miss
        · exact neg y hy
      · rw [queryCost, Nat.mul_add, Nat.succ_mul]
        omega
  obtain ⟨q, len, nd, neg, cost⟩ := build N le_rfl
  exact ⟨q, len, nd, neg, by omega⟩
