import OMAStatements.S_oeis_a341883

/-!
来源 https://oeis.org/A341883 以及 https://oeis.org/A339506 和 https://oeis.org/A249876。
以下下标从 0 开始。令 F(j) 为稳定后的第 j 项，B 为网格最右端。

若 F(2B) > 2((2B)^3+1)+1，前 (2B)^3+1 个目标数只能用前 2B 项表示。
有序三元组最多有 (2B)^3 个，故至少一个目标数无法表示。

为证明这个不等式，逆向追踪各次筛除的下标。第 j 个步长至多是 F(j)，
而且对 j ≤ B 会用到 j 次。只保留 F(j) ≤ B 的因子，得到增长率下界
∏ (1+1/F(j))^j。下文用整数区间计算证明此积大于 16 B²+1。

网格记录每一代不超过各端点的项数。小步长在打包的自然数上精确执行。
对其余步长，按网格区间累计个数，把它们分别放到左右端点，给出乘积的
上下界。每个检查点均由内核从上一个状态重新计算，末态还需满足稳定条件。
-/

namespace OMA.S_oeis_a341883

theorem rounds_le (a : ℕ → ℕ) (s r i : ℕ) :
    ∃ j ≥ i, sieveRounds a s r i = a j := by
  induction r generalizing a s with
  | zero => exact ⟨i, le_rfl, rfl⟩
  | succ r ih =>
    obtain ⟨j, hj, he⟩ := ih (deleteEvery a (a s)) (s+1)
    exact ⟨j + j / (a s - 1), hj.trans (Nat.le_add_right _ _), he⟩

theorem gen_bound (g i : ℕ) : i + 1 ≤ generation g i := by
  induction g generalizing i with
  | zero => exact le_rfl
  | succ g ih =>
    simp only [generation]
    obtain ⟨j, hj, he⟩ := rounds_le (generation g) (g+1) (i+1) i
    rw [he]
    exact le_trans (by omega : i+1 ≤ j+1) (ih j)

theorem rounds_fixed (a : ℕ → ℕ) (ha : ∀ j, j + 1 ≤ a j)
    (s r i : ℕ) (hi : i < s) : sieveRounds a s r i = a i := by
  induction r generalizing a s with
  | zero => rfl
  | succ r ih =>
    rw [sieveRounds, ih _ _ (s+1) (by omega)]
    · have hs := ha s
      simp [deleteEvery, Nat.div_eq_of_lt (show i < a s - 1 by omega)]
    · intro j
      unfold deleteEvery
      exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)

def finalTerm (i : ℕ) : ℕ := generation i i

theorem stable (g i : ℕ) (hi : i ≤ g) : generation g i = finalTerm i := by
  induction g, hi using Nat.le_induction with
  | base => rfl
  | succ g h ih =>
    simp only [generation]
    rw [rounds_fixed _ (gen_bound g) (g+1) (i+1) i (by omega), ih]

theorem nested {g h : ℕ} (hgh : g ≤ h) :
    Set.range (generation h) ⊆ Set.range (generation g) := by
  induction h, hgh using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ h _ ih =>
    rintro _ ⟨i, rfl⟩
    apply ih
    simp only [generation]
    obtain ⟨j, _, he⟩ := rounds_le (generation h) (h+1) (i+1) i
    exact ⟨j, he.symm⟩

theorem survives_iff (x : ℕ) : Survives x ↔ ∃ i < x, finalTerm i = x := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h x
    have hb := gen_bound x i
    exact ⟨i, by omega, (stable x i (by omega)).symm.trans hi⟩
  · rintro ⟨i, _, rfl⟩ g
    exact nested (le_max_left g i) ⟨i, stable _ _ (le_max_right g i)⟩

/-- A common prefix of the sequence after a longer run. -/
theorem extend_rounds (a : ℕ → ℕ) (ha : ∀ j, j + 1 ≤ a j)
    (s r t i : ℕ) (hi : i < s+r) :
    sieveRounds a s (r+t) i = sieveRounds a s r i := by
  induction r generalizing a s with
  | zero =>
    simp only [zero_add, sieveRounds]
    exact rounds_fixed a ha s t i (by omega)
  | succ r ih =>
    rw [Nat.succ_add, sieveRounds, sieveRounds]
    apply ih _ _ _ (by omega)
    intro j
    exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)

/-- Every deleted sequence has an increasing and superadditive index map. -/
def Good (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ a 0 = 1 ∧ ∀ i j, a i + a j ≤ a (i+j) + 1

theorem delete_good {a : ℕ → ℕ} (ha : Good a) (k : ℕ) :
    Good (deleteEvery a k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact ha.1 (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))
  · simpa [deleteEvery] using ha.2.1
  · intro i j
    unfold deleteEvery
    refine (ha.2.2 _ _).trans (Nat.add_le_add_right (ha.1.monotone ?_) _)
    rw [add_add_add_comm]
    apply Nat.add_le_add_left
    by_cases hk : k - 1 = 0
    · simp [hk]
    · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).2
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem rounds_good {a : ℕ → ℕ} (ha : Good a) (s r : ℕ) :
    Good (sieveRounds a s r) := by
  induction r generalizing a s with
  | zero => exact ha
  | succ r ih => exact ih (delete_good ha _) _

theorem gen_good (g : ℕ) : Good (generation g) := by
  induction g with
  | zero =>
    simp only [generation, Good]
    exact ⟨fun _ _ h => Nat.succ_lt_succ h, trivial, fun i j => by omega⟩
  | succ g ih =>
    have align (r i : ℕ) (h : i+1 ≤ r) :
        generation (g+1) i = sieveRounds (generation g) (g+1) r i := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (extend_rounds _ (gen_bound g) (g+1) (i+1) t i (by omega)).symm
    refine ⟨?_, (rounds_good ih (g+1) 1).2.1, ?_⟩
    · intro i j hij
      rw [align (j+1) i (by omega), align (j+1) j le_rfl]
      exact (rounds_good ih _ _).1 hij
    · intro i j
      rw [align (i+j+1) i (by omega), align (i+j+1) j (by omega),
        align (i+j+1) (i+j) le_rfl]
      exact (rounds_good ih _ _).2.2 _ _

theorem final_good : Good finalTerm := by
  refine ⟨?_, rfl, ?_⟩
  · intro i j h
    rw [← stable j i h.le, ← stable j j le_rfl]
    exact (gen_good j).1 h
  · intro i j
    rw [← stable (i+j) i (by omega), ← stable (i+j) j (by omega),
      ← stable (i+j) (i+j) le_rfl]
    exact (gen_good _).2.2 i j

/-- Prefix length after removing every kth element. -/
def shrink (k n : ℕ) := n - n / k

theorem shrink_spec {k : ℕ} (hk : 2 ≤ k) (n i : ℕ) :
    i + i / (k-1) < n ↔ i < shrink k n := by
  have hp : 0 < k-1 := by omega
  have hm := Nat.div_mul_le_self n k
  have hu := Nat.mod_lt n (show 0 < k by omega)
  have he := Nat.mod_add_div n k
  rw [mul_comm k] at he
  have hd : n / k * (k-1) ≤ shrink k n := by
    unfold shrink
    rw [Nat.mul_sub, mul_one]
    omega
  have hu' : shrink k n ≤ (n / k + 1) * (k-1) := by
    unfold shrink
    rw [Nat.add_mul, one_mul, Nat.mul_sub, mul_one]
    omega
  constructor
  · intro h
    by_contra! hi
    have hl := (Nat.le_div_iff_mul_le hp).2 (hd.trans hi)
    unfold shrink at hi
    omega
  · intro hi
    have hl := (Nat.div_lt_iff_lt_mul hp).2 (hi.trans_le hu')
    unfold shrink at hi
    omega

def rankAfter : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, n => n
  | a, s, r+1, n =>
    rankAfter (deleteEvery a (a s)) (s+1) r (shrink (a s) n)

theorem rankAfter_spec {a : ℕ → ℕ} (ha : ∀ j, j+1 ≤ a j)
    {s : ℕ} (hs : 1 ≤ s) (r x n : ℕ) (hn : ∀ i, a i ≤ x ↔ i < n) (i : ℕ) :
    sieveRounds a s r i ≤ x ↔ i < rankAfter a s r n := by
  induction r generalizing a s n with
  | zero => exact hn i
  | succ r ih =>
    rw [sieveRounds, rankAfter]
    refine ih ?_ (by omega) _ ?_
    · intro j
      exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)
    · intro j
      unfold deleteEvery
      rw [hn]
      exact shrink_spec (by have := ha s; omega) _ _

def rankGen : ℕ → ℕ → ℕ
  | 0, x => x
  | g+1, x => rankAfter (generation g) (g+1) (x+1) (rankGen g x)

theorem rankGen_spec (g x i : ℕ) : generation g i ≤ x ↔ i < rankGen g x := by
  induction g generalizing i with
  | zero => exact Nat.succ_le_iff
  | succ g ih =>
    have he := rankAfter_spec (gen_bound g) (Nat.succ_pos g) (x+1) x _ ih i
    rw [rankGen, ← he]
    by_cases hi : i ≤ x
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hi)
      change x + 1 = (i+1) + t at ht
      rw [ht, extend_rounds _ (gen_bound g) (g+1) (i+1) t i (by omega)]
      exact Iff.rfl
    · obtain ⟨j, hj, hj'⟩ := rounds_le (generation g) (g+1) (x+1) i
      rw [hj']
      have := gen_bound g j
      have := gen_bound (g+1) i
      omega

def countFinal (x : ℕ) := rankGen x x

theorem countFinal_spec (x i : ℕ) : finalTerm i ≤ x ↔ i < countFinal x := by
  unfold countFinal
  rw [← rankGen_spec]
  by_cases h : i ≤ x
  · rw [stable x i h]
  · have hi : i+1 ≤ finalTerm i := gen_bound i i
    have := gen_bound x i
    omega

theorem generation_mono (g i : ℕ) : generation g i ≤ generation (g+1) i := by
  obtain ⟨j, hj, he⟩ := rounds_le (generation g) (g+1) (i+1) i
  exact ((gen_good g).1.monotone hj).trans_eq he.symm

theorem rounds_prefix {a : ℕ → ℕ} (ha : Good a) (s r i : ℕ) (hi : i+1 < a s) :
    sieveRounds a s r i = a i := by
  induction r generalizing a s with
  | zero => rfl
  | succ r ih =>
    have hb : a s < deleteEvery a (a s) (s+1) :=
      ha.1 (lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _))
    rw [sieveRounds, ih (delete_good ha _) _ (hi.trans hb)]
    simp [deleteEvery, Nat.div_eq_of_lt (show i < a s - 1 by omega)]

theorem fast_stable (g i : ℕ) (hi : i+1 < generation g (g+1)) :
    finalTerm i = generation g i := by
  have aux (h : ℕ) (hh : g ≤ h) :
      generation h i = generation g i ∧ i+1 < generation h (h+1) := by
    induction h, hh using Nat.le_induction with
    | base => exact ⟨rfl, hi⟩
    | succ h _ ih =>
      refine ⟨(rounds_prefix (gen_good h) (h+1) (i+1) i ih.2).trans ih.1, ?_⟩
      exact (ih.2.trans_le (generation_mono h _)).trans
        ((gen_good (h+1)).1 (Nat.lt_succ_self _))
  exact (stable (max g i) i (le_max_right _ _)).symm.trans (aux _ (le_max_left _ _)).1

theorem fast_count (g x : ℕ) (h : rankGen g x < generation g (g+1)) :
    countFinal x = rankGen g x := by
  have aux (i : ℕ) : i < countFinal x ↔ i < rankGen g x := by
    rw [← countFinal_spec, ← rankGen_spec]
    constructor
    · intro hi
      have hm : Monotone (fun j => generation j i) :=
        monotone_nat_of_le_succ (fun j => generation_mono j i)
      exact (hm (le_max_left g i)).trans
        ((stable _ _ (le_max_right g i)).le.trans hi)
    · intro hi
      have hb := (rankGen_spec _ _ _).1 hi
      rwa [fast_stable g i (by omega)]
  have := aux (countFinal x)
  have := aux (rankGen g x)
  omega

theorem gen_le_final (g i : ℕ) : generation g i ≤ finalTerm i := by
  have hm : Monotone (fun j => generation j i) :=
    monotone_nat_of_le_succ (fun j => generation_mono j i)
  exact (hm (le_max_left g i)).trans_eq (stable _ _ (le_max_right g i))

theorem rounds_upper (g r j : ℕ) :
    sieveRounds (generation g) (g+1) r j ≤ finalTerm j := by
  refine le_trans ?_ (gen_le_final (g+1) j)
  simp only [generation]
  rcases le_total (j+1) r with h|h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (extend_rounds _ (gen_bound g) (g+1) (j+1) t j (by omega)).le
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    suffices ∀ (a : ℕ → ℕ) (s : ℕ), Good a →
        sieveRounds a s r j ≤ sieveRounds a s (r+t) j from this _ _ (gen_good g)
    intro a s ha
    clear h ht
    induction r generalizing a s with
    | zero =>
      obtain ⟨k, hk, he⟩ := rounds_le a s t j
      rw [zero_add, he, sieveRounds]
      exact ha.1.monotone hk
    | succ r ih =>
      rw [Nat.succ_add, sieveRounds, sieveRounds]
      exact ih _ _ (delete_good ha _)

noncomputable def gain (B j : ℕ) : ℚ :=
  if finalTerm j ≤ B then 1 + 1 / (finalTerm j : ℚ) else 1

theorem gain_ge (B j : ℕ) : 1 ≤ gain B j := by
  unfold gain
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

theorem one_stride (B s k i : ℕ) (h2 : 2 ≤ k) (hk : k ≤ finalTerm s) :
    gain B s * ((i : ℚ) - B) ≤ (↑(i + i/(k-1) : ℕ) : ℚ) - B := by
  unfold gain
  push_cast
  split
  next h =>
    have hf : 0 < finalTerm s := lt_of_lt_of_le (Nat.succ_pos s) (gen_bound s s)
    · have hm := Nat.mod_lt i (show 0 < k-1 by omega)
      have hd := Nat.mod_add_div i (k-1)
      have hl := Nat.mul_le_mul_right (i/(k-1)) (show k-1 ≤ finalTerm s by omega)
      have hn : i ≤ B + finalTerm s * (i/(k-1)) := by omega
      have hc : (i : ℚ) ≤ B + (finalTerm s : ℚ) * ↑(i/(k-1) : ℕ) := by exact_mod_cast hn
      have hp : 0 < (finalTerm s : ℚ) := by exact_mod_cast hf
      have hu : (finalTerm s : ℚ)⁻¹ * (i - (B : ℚ)) ≤ ↑(i/(k-1) : ℕ) :=
        (inv_mul_le_iff₀ hp).2 (by linarith)
      rw [add_mul, one_mul, one_div]
      linarith
  next => simp

theorem expand_rounds (B : ℕ) (a : ℕ → ℕ) (s r i : ℕ)
    (ha : Good a) (hs : 1 ≤ s)
    (hu : ∀ j, sieveRounds a s r j ≤ finalTerm j) :
    ∃ j ≥ i, sieveRounds a s r i = a j ∧
      (∏ t ∈ Finset.range r, gain B (s+t)) * ((i : ℚ) - B) ≤ (j : ℚ) - B := by
  induction r generalizing a s with
  | zero => exact ⟨i, le_rfl, rfl, by simp⟩
  | succ r ih =>
    obtain ⟨j,hj,he,hg⟩ := ih (deleteEvery a (a s)) (s+1) (delete_good ha _)
      (by omega) hu
    refine ⟨j + j/(a s - 1), hj.trans (Nat.le_add_right _ _), he, ?_⟩
    have hk : a s ≤ finalTerm s := by
      obtain ⟨z,hz,hze⟩ := rounds_le a s (r+1) s
      exact (ha.1.monotone hz).trans (hze.ge.trans (hu _))
    have h2 : 2 ≤ a s := by
      have hh := ha.1 (show 0 < s by omega)
      rw [ha.2.1] at hh
      omega
    have hp : 0 ≤ gain B s := le_trans zero_le_one (gain_ge _ _)
    rw [Finset.prod_range_succ', Nat.add_zero, mul_comm _ (gain B s), mul_assoc]
    have eq : (∏ t ∈ Finset.range r, gain B (s+(t+1))) =
        ∏ t ∈ Finset.range r, gain B (s+1+t) :=
      Finset.prod_congr rfl (fun t _ => congrArg (gain B) (by omega))
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hg hp).trans (one_stride B s (a s) j h2 hk)

noncomputable def growth (B n : ℕ) : ℚ :=
  ∏ g ∈ Finset.range n, ∏ t ∈ Finset.range B, gain B (g+1+t)

theorem growth_nonneg (B n : ℕ) : 0 ≤ growth B n := by
  apply Finset.prod_nonneg
  intro g _
  exact Finset.prod_nonneg (fun _ _ => zero_le_one.trans (gain_ge _ _))

theorem gen_growth (B n i : ℕ) (hi : B ≤ i) :
    growth B n * ((i : ℚ) - B) ≤ (generation n i : ℚ) - B := by
  induction n generalizing i with
  | zero =>
    simp [generation, growth]
  | succ n ih =>
    obtain ⟨j,hj,he,hg⟩ := expand_rounds B (generation n) (n+1) (i+1) i
      (gen_good n) (by omega) (rounds_upper n (i+1))
    have heq : (∏ t ∈ Finset.range (i+1), gain B (n+1+t)) =
        ∏ t ∈ Finset.range B, gain B (n+1+t) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show B ≤ i+1 by omega)
      rw [hd, Finset.prod_range_add]
      have h1 : (∏ t ∈ Finset.range d, gain B (n+1+(B+t))) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        have hb : n+1+(B+t)+1 ≤ finalTerm (n+1+(B+t)) := gen_bound _ _
        exact if_neg (by omega : ¬ finalTerm (n+1+(B+t)) ≤ B)
      rw [h1, mul_one]
    rw [heq] at hg
    simp only [generation, he, growth, Finset.prod_range_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (growth_nonneg B n)).trans (ih j (hi.trans hj))

theorem too_few (N : ℕ) (hN : 2*(N^3+1)+1 < finalTerm N) :
    ¬ (∀ n : ℕ, 0 < n → ∃ x y z : ℕ,
      Survives x ∧ Survives y ∧ Survives z ∧ x+y+z = 2*n+1) := by
  intro h
  let R := Finset.range N
  let f : ℕ × ℕ × ℕ → ℕ := fun p =>
    (finalTerm p.1 + finalTerm p.2.1 + finalTerm p.2.2 - 3)/2
  have sub : Finset.range (N^3+1) ⊆ (R ×ˢ R ×ˢ R).image f := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h (i+1) (by omega)
    obtain ⟨a,_,rfl⟩ := (survives_iff x).1 hx
    obtain ⟨b,_,rfl⟩ := (survives_iff y).1 hy
    obtain ⟨c,_,rfl⟩ := (survives_iff z).1 hz
    refine Finset.mem_image.mpr ⟨(a,b,c), ?_, ?_⟩
    · simp only [R, Finset.mem_product, Finset.mem_range]
      exact ⟨final_good.1.lt_iff_lt.mp (by omega), final_good.1.lt_iff_lt.mp (by omega),
        final_good.1.lt_iff_lt.mp (by omega)⟩
    · dsimp [f]
      omega
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [R, Finset.card_range, Finset.card_product] at hc
  nlinarith

theorem growth_obstruction (B : ℕ) (hB : 4 ≤ B)
    (h : 16*(B : ℚ)^2+1 < growth B B) :
    ¬ (∀ n : ℕ, 0 < n → ∃ x y z : ℕ,
      Survives x ∧ Survives y ∧ Survives z ∧ x+y+z = 2*n+1) := by
  apply too_few (2*B)
  have h1 := gen_growth B B (2*B) (by omega)
  have h2 : (generation B (2*B) : ℚ) ≤ finalTerm (2*B) :=
    by exact_mod_cast gen_le_final B (2*B)
  have h3 : (4 : ℚ) ≤ B := by exact_mod_cast hB
  have h4 := mul_lt_mul_of_pos_right h (show (0 : ℚ) < B by linarith)
  have h5 : (2 : ℚ)*((2*B)^3+1)+1 < finalTerm (2*B) := by
    push_cast at h1
    linarith
  exact_mod_cast h5

theorem growth_diag (B : ℕ) :
    growth B B = ∏ j ∈ Finset.range B, gain B j ^ j := by
  have tail (j : ℕ) (h : B ≤ j) : gain B j = 1 := by
    have hh : j+1 ≤ finalTerm j := gen_bound j j
    exact if_neg (by omega : ¬ finalTerm j ≤ B)
  have row (g : ℕ) (hg : g ∈ Finset.range B) :
      (∏ t ∈ Finset.range B, gain B (g+1+t)) =
      ∏ j ∈ Finset.range B, if g < j then gain B j else 1 := by
    rw [Finset.mem_range] at hg
    let d := B-(g+1)
    have L : Finset.range B = Finset.range (d+(g+1)) := by
      congr 1
      omega
    have R : Finset.range B = Finset.range (g+1+d) := by
      congr 1
      omega
    conv_lhs => rw [L, Finset.prod_range_add]
    conv_rhs => rw [R, Finset.prod_range_add]
    rw [Finset.prod_eq_one (s := Finset.range (g+1))
        (f := fun i => gain B (g+1+(d+i))) (fun i _ => tail _ (by omega)),
        Finset.prod_eq_one (s := Finset.range (g+1))
        (f := fun j => if g < j then gain B j else 1)
        (fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)),
        mul_one, one_mul]
    exact Finset.prod_congr rfl (fun i _ => (if_pos (by omega : g < g+1+i)).symm)
  unfold growth
  rw [Finset.prod_congr rfl row, Finset.prod_comm]
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  have h : (Finset.range B).filter (fun g => g < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.prod_filter, h, Finset.prod_const, Finset.card_range]

noncomputable def partialProduct (B n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, gain B j ^ j

theorem bucket_bound {B x c d : ℕ} (hx : x ≤ B) (hd : c+d ≤ countFinal x) :
    partialProduct B c * (1 + 1/(x : ℚ)) ^ (∑ j ∈ Finset.range d, (c+j)) ≤
      partialProduct B (c+d) := by
  unfold partialProduct
  rw [Finset.prod_range_add, ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hn := (countFinal_spec x (c+j)).2 (by omega)
    have hp : 0 < finalTerm (c+j) :=
      lt_of_lt_of_le (Nat.succ_pos _) (gen_bound _ _)
    unfold gain
    rw [if_pos (hn.trans hx)]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by exact_mod_cast hp)
      (by exact_mod_cast hn))
  · exact Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (gain_ge _ _)) _


/-! Packed finite prefixes. The i-th digit occupies bits w*i through w*(i+1)-1. -/
def radix (w n : ℕ) := 1 <<< (w*n)
def digit (w v i : ℕ) := (v >>> (w*i)) % (2^w)
def catD (w n a b : ℕ) := a + (b <<< (w*n))

theorem rad_eq (w n : ℕ) : radix w n = (2^w)^n := by
  simp [radix, Nat.shiftLeft_eq, pow_mul]
theorem rad_pos (w n : ℕ) : 0 < radix w n := by rw [rad_eq]; positivity
theorem cat_eq (w n a b : ℕ) : catD w n a b = a + b * radix w n := by
  simp [radix, catD, Nat.shiftLeft_eq]
theorem rad_add (w n m : ℕ) : radix w (n+m) = radix w n * radix w m := by
  simp only [rad_eq, pow_add]
theorem digit_eq (w a i : ℕ) : digit w a i = a / radix w i % 2^w := by
  simp [digit, radix, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
theorem digit_mod (w a : ℕ) {i n : ℕ} (h : i < n) :
    digit w (a % radix w n) i = digit w a i := by
  have hd : radix w (i+1) ∣ radix w n := by
    rw [rad_eq, rad_eq]
    exact pow_dvd_pow _ h
  have aux (x : ℕ) : digit w x i = (x % radix w (i+1)) / radix w i := by
    rw [digit_eq, rad_eq, rad_eq, pow_succ, Nat.mod_mul_right_div_self]
  rw [aux, aux a, Nat.mod_mod_of_dvd _ hd]

theorem cat_low {w n a i : ℕ} (b : ℕ) (ha : a < radix w n) (hi : i < n) :
    digit w (catD w n a b) i = digit w a i := by
  rw [← digit_mod _ _ hi, cat_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem cat_high {w n a : ℕ} (b i : ℕ) (ha : a < radix w n) :
    digit w (catD w n a b) (n+i) = digit w b i := by
  rw [digit_eq, digit_eq, cat_eq, rad_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (rad_pos _ _), Nat.div_eq_of_lt ha, zero_add]

theorem cat_bound {w n m a b : ℕ} (ha : a < radix w n) (hb : b < radix w m) :
    catD w n a b < radix w (n+m) := by
  rw [rad_add, cat_eq, mul_comm (radix w n)]
  exact (Nat.add_lt_add_right ha _).trans_le (by
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hb)

theorem digit_tail (w v n i : ℕ) :
    digit w (v >>> (w*n)) i = digit w v (n+i) := by
  rw [digit_eq, digit_eq, rad_add, ← Nat.div_div_eq_div_mul]
  simp [radix, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

def cut (k : ℕ) (b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ v => v % radix 16 (k-1))
    (fun _ recu t v =>
      if t ≤ 1 then v % radix 16 (k-1)
      else
        let l := t/2
        catD 16 (l*(k-1)) (recu l (v % radix 16 (l*k)))
          (recu (t-l) (v >>> (16*(l*k))))) b

def del (v n k : ℕ) :=
  if n < k then v else
    let t := n/k
    catD 16 (t*(k-1)) (cut k 16 t (v % radix 16 (t*k))) (v >>> (16*(t*k)))

theorem offset (k l i : ℕ) (hk : 2 ≤ k) :
    l*(k-1)+i + (l*(k-1)+i)/(k-1) = l*k+(i+i/(k-1)) := by
  rw [show (l*(k-1)+i)/(k-1) = l+i/(k-1) by rw [mul_comm l, Nat.mul_add_div (by omega : 0 < k-1)], Nat.mul_sub, mul_one]
  have := Nat.mul_le_mul_left l (by omega : 1 ≤ k)
  omega

theorem cut_ok (k : ℕ) (hk : 2 ≤ k) (b t v : ℕ) (ht : 1 ≤ t) (hb : t ≤ 2^b) :
    cut k b t v < radix 16 (t*(k-1)) ∧
    ∀ i < t*(k-1), digit 16 (cut k b t v) i = digit 16 v (i+i/(k-1)) := by
  have unit (v u : ℕ) : cut k u 1 v = v % radix 16 (k-1) := by
    cases u <;> rfl
  induction b generalizing t v with
  | zero =>
    rw [show t = 1 by simpa using le_antisymm hb ht, unit, one_mul]
    exact ⟨Nat.mod_lt _ (rad_pos _ _), fun i hi => by
      rw [digit_mod _ _ hi, Nat.div_eq_of_lt hi, add_zero]⟩
  | succ b ih =>
    by_cases h : t ≤ 1
    · rw [le_antisymm h ht, unit, one_mul]
      exact ⟨Nat.mod_lt _ (rad_pos _ _), fun i hi => by
        rw [digit_mod _ _ hi, Nat.div_eq_of_lt hi, add_zero]⟩
    rw [pow_succ] at hb
    let l := t/2
    have hl : 1 ≤ l := by unfold l; omega
    have hr : 1 ≤ t-l := by unfold l; omega
    have L := ih l (v % radix 16 (l*k)) hl (by unfold l; omega)
    have R := ih (t-l) (v >>> (16*(l*k))) hr (by unfold l; omega)
    have ht' : t*(k-1) = l*(k-1)+(t-l)*(k-1) := by
      rw [← add_mul, Nat.add_sub_of_le (by unfold l; omega)]
    have he : cut k (b+1) t v = catD 16 (l*(k-1))
        (cut k b l (v % radix 16 (l*k))) (cut k b (t-l) (v >>> (16*(l*k)))) :=
      if_neg h
    rw [he, ht']
    refine ⟨cat_bound L.1 R.1, fun i hi => ?_⟩
    rcases lt_or_ge i (l*(k-1)) with H|H
    · rw [cat_low _ L.1 H, L.2 _ H, digit_mod]
      have hh := (Nat.div_lt_iff_lt_mul (show 0 < k-1 by omega)).2 H
      rw [Nat.mul_sub, mul_one] at H
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le H
      rw [cat_high _ _ L.1, R.2 _ (by omega), digit_tail, offset k l j hk]

theorem del_ok {k n v : ℕ} (hk : 2 ≤ k) (hn : n < 65536) (i : ℕ) (hi : i < shrink k n) :
    digit 16 (del v n k) i = digit 16 v (i+i/(k-1)) := by
  unfold del
  split
  next h =>
    have hin : i < n := hi.trans_le (Nat.sub_le _ _)
    have : i < k-1 := by omega
    rw [Nat.div_eq_of_lt this, add_zero]
  next h =>
    let t := n/k
    have hc := cut_ok k hk 16 t (v % radix 16 (t*k))
      (Nat.div_pos (by omega) (by omega)) ((Nat.div_le_self _ _).trans (by norm_num; omega))
    rcases lt_or_ge i (t*(k-1)) with H|H
    · rw [cat_low _ hc.1 H, hc.2 _ H, digit_mod]
      have hh := (Nat.div_lt_iff_lt_mul (show 0 < k-1 by omega)).2 H
      rw [Nat.mul_sub, mul_one] at H
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le H
      rw [cat_high _ _ hc.1, digit_tail, offset _ _ _ hk]
      have ht : n = t*k+n%k := (Nat.div_add_mod' n k).symm
      have he : n/k = t := rfl
      have hu := Nat.mod_lt n (by omega : 0 < k)
      unfold shrink at hi
      rw [Nat.mul_sub, mul_one] at hi
      rw [Nat.div_eq_of_lt (by omega : j < k-1), add_zero]

def Dbase : ℕ := 2^56
def Cbase : ℕ := 2^80
def Rbase : ℕ := 2^144
def recip (k : ℕ) := (Cbase+k-1)/k
def mask (len : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun _ a => (Dbase-1) + (a <<< 144)) len
def vec (k m v : ℕ) := v - (((v*recip k) >>> 80) &&& m)

theorem recip_correct {k n : ℕ} (hk : 2 ≤ k) (hk' : k < 65536) (hn : n < Dbase) :
    n * recip k / Cbase = n/k ∧ n * recip k < Rbase := by
  have hp : 0 < k := by omega
  have hu := Nat.div_mul_le_self (Cbase+k-1) k
  change recip k * k ≤ _ at hu
  have hd := Nat.mod_add_div' (Cbase+k-1) k
  have hm := Nat.mod_lt (Cbase+k-1) hp
  have hl : Cbase ≤ recip k * k := by unfold recip; omega
  have hC : 0 < Cbase := by decide
  have hx : n*k < Cbase := (Nat.mul_le_mul hn.le hk'.le).trans_lt (by decide)
  constructor
  · apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hC).2
      apply Nat.lt_of_mul_lt_mul_right (a := k)
      have H := Nat.mul_le_mul_left n (show recip k * k ≤ Cbase+k by omega)
      have H' := Nat.mul_le_mul_right Cbase (show n+1 ≤ (n/k+1)*k by
        rw [add_mul,one_mul]
        have := Nat.mod_lt n hp
        have := Nat.mod_add_div' n k
        omega)
      nlinarith
    · apply (Nat.le_div_iff_mul_le hC).2
      apply Nat.le_of_mul_le_mul_right _ hp
      have H := Nat.mul_le_mul_left n hl
      have H' := Nat.mul_le_mul_right Cbase (Nat.div_mul_le_self n k)
      nlinarith
  · have hr : recip k ≤ Cbase+65536 :=
      (Nat.div_le_self _ _).trans (by omega)
    exact (Nat.mul_le_mul hn.le hr).trans_lt (by decide)

def Fits (n v : ℕ) : Prop := ∀ i < n, digit 144 v i < Dbase

theorem vec_ok {k : ℕ} (hk : 2 ≤ k) (hk' : k < 65536)
    (n v : ℕ) (h : Fits n v) (i : ℕ) (hi : i < n) :
    digit 144 (vec k (mask n) v) i = shrink k (digit 144 v i) := by
  induction n generalizing i v with
  | zero => omega
  | succ n ih =>
    let a := v % Rbase
    let b := v / Rbase
    have ha : a < Dbase := by simpa [a,Rbase,digit] using h 0 (by omega)
    have hv : v = a + b * Rbase := (Nat.mod_add_div' _ _).symm
    have hb (j : ℕ) : digit 144 b j = digit 144 v (j+1) := by
      rw [add_comm j, ← digit_tail]
      simp [b, Rbase, Nat.shiftRight_eq_div_pow]
    have hr := recip_correct hk hk' ha
    let q := fun v m : ℕ => ((v * recip k) >>> 80) &&& m
    have hm : mask (n+1) = Dbase-1 + mask n * Rbase := by
      change (Dbase-1) + (mask n <<< 144) = _
      rw [Nat.shiftLeft_eq]; rfl
    have h1 : v*recip k = a*recip k + b*recip k * Rbase := by
      conv_lhs => rw [hv]
      ring
    have h2 : q v (mask (n+1)) % Rbase = a/k := by
      unfold q Rbase
      rw [Nat.and_mod_two_pow, hm]
      change _ &&& ((Dbase-1 + mask n * Rbase) % Rbase) = _
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide : Dbase-1 < Rbase)]
      rw [show Dbase = 2^56 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 56 ≤ 144)), Nat.shiftRight_eq_div_pow, h1]
      have hc : Rbase = 2^56*2^80*256 := by decide
      rw [hc, show a * recip k + b * recip k * (2^56*2^80*256) =
            a * recip k + (b * recip k * 256 * 2^56) * 2^80 by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right,
          show 2^80 = Cbase from rfl, hr.1]
      exact Nat.mod_eq_of_lt ((Nat.div_le_self a k).trans_lt ha)
    have h3 : q v (mask (n+1)) / Rbase = q b (mask n) := by
      unfold q Rbase
      rw [Nat.and_div_two_pow, hm]
      change _ &&& ((Dbase-1 + mask n * Rbase) / Rbase) = _
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < Rbase),
        Nat.div_eq_of_lt (by decide : Dbase-1 < Rbase), zero_add,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        mul_comm (2^80), ← Nat.div_div_eq_div_mul, h1, show 2^144 = Rbase from rfl,
        Nat.add_mul_div_right _ _ (by decide : 0 < Rbase), Nat.div_eq_of_lt hr.2, zero_add]
    have h4 := Nat.mod_add_div' (q v (mask (n+1))) Rbase
    rw [h2,h3] at h4
    have h5 : q b (mask n) ≤ b := by
      have hh : recip k ≤ Cbase := by
        apply (Nat.div_le_iff_le_mul (by omega : 0 < k)).2
        have : Cbase * 2 ≤ Cbase * k := Nat.mul_le_mul_left _ hk
        omega
      refine Nat.and_le_left.trans ?_
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hh)
    have he : vec k (mask (n+1)) v =
        catD 144 1 (shrink k a) (vec k (mask n) b) := by
      rw [cat_eq, rad_eq, pow_one]
      change v - q v (mask (n+1)) = a - a/k + (b - q b (mask n)) * Rbase
      rw [← h4, Nat.sub_mul]
      have := Nat.mul_le_mul_right Rbase h5
      have := Nat.div_le_self a k
      omega
    have ht : shrink k a < radix 144 1 := by
      have : Dbase ≤ radix 144 1 := by decide
      unfold shrink; omega
    rw [he]
    cases i with
    | zero =>
      rw [cat_low _ ht (by decide)]
      have hs : shrink k a < Rbase := by exact ht
      simp only [digit, mul_zero, Nat.shiftRight_zero]
      exact Nat.mod_eq_of_lt hs
    | succ i =>
      rw [add_comm i, cat_high _ _ ht, ih b (fun j hj => by rw [hb]; exact h _ (by omega))
        i (by omega), hb, add_comm i]

def first (n : ℕ) := (n * radix 16 n * 65535 + 1 - radix 16 n) / (65535*65535)

theorem first_ok (n : ℕ) (hn : n < 65536) :
    first n < radix 16 n ∧
    first n * (65535*65535) + radix 16 n = n * radix 16 n * 65535 + 1 ∧
    ∀ i < n, digit 16 (first n) i = i+1 := by
  induction n with
  | zero => exact ⟨by decide, by decide, by omega⟩
  | succ n ih =>
    obtain ⟨hl,he,hd⟩ := ih (by omega)
    let y := catD 16 n (first n) (n+1)
    have hr : radix 16 1 = 65536 := by decide
    have hi : n+1 < radix 16 1 := by omega
    have h : y * (65535*65535) + radix 16 (n+1) =
        (n+1) * radix 16 (n+1) * 65535 + 1 := by
      unfold y
      rw [cat_eq, rad_add, hr]
      nlinarith only [he]
    have hy : first (n+1) = y := by
      unfold first
      rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]
    rw [hy]
    refine ⟨cat_bound hl hi, h, fun i hi' => ?_⟩
    rcases lt_or_eq_of_le (by omega : i ≤ n) with lt|rfl
    · exact (cat_low _ hl lt).trans (hd _ lt)
    · change digit 16 (catD 16 i (first i) (i+1)) (i+0) = _
      rw [cat_high _ _ hl]
      simpa [digit] using Nat.mod_eq_of_lt (show i+1 < 2^16 from hn)

/-! A complete pass is the pointwise eventual value of its finite prefixes. -/
def Pass (a : ℕ → ℕ) (s : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i, ∃ r, ∀ t ≥ r, sieveRounds a s t i = b i

theorem pass_gen (g : ℕ) : Pass (generation g) (g+1) (generation (g+1)) := by
  intro i
  refine ⟨i+1, fun t ht => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact extend_rounds _ (gen_bound g) _ _ _ _ (by omega)

variable {a b : ℕ → ℕ} {s : ℕ}

theorem Pass.step (h : Pass a s b) : Pass (deleteEvery a (a s)) (s+1) b := by
  intro i
  obtain ⟨r,hr⟩ := h i
  exact ⟨r, fun t ht => hr (t+1) (by omega)⟩

theorem Pass.entry (h : Pass a s b) (ha : Good a) (hk : s+1 < a s) :
    a s = b s := by
  obtain ⟨r,hr⟩ := h s
  exact (rounds_prefix ha s r s hk).symm.trans (hr r le_rfl)

theorem Good.lb (ha : Good a) (i : ℕ) : i+1 ≤ a i := by
  have hm : ∀ j, j+1 ≤ a j := by
    intro j
    induction j with
    | zero => rw [ha.2.1]
    | succ j ih => exact lt_of_le_of_lt ih (ha.1 (Nat.lt_succ_self j))
  exact hm i

theorem Good.exists (ha : Good a) (x : ℕ) : ∃ i, x < a i :=
  ⟨x,ha.lb x⟩

noncomputable def cnt (a : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : Good a then Nat.find (h.exists x) else 0

theorem count_spec (ha : Good a) (x i : ℕ) : a i ≤ x ↔ i < cnt a x := by
  classical
  unfold cnt
  rw [dif_pos ha]
  constructor
  · intro h
    exact ha.1.lt_iff_lt.mp (h.trans_lt (Nat.find_spec (ha.exists x)))
  · intro h
    exact le_of_not_gt (Nat.find_min (ha.exists x) h)

theorem cnt_ext {u v : ℕ} (h : ∀ i, i < u ↔ i < v) : u = v := by
  have := h u
  have := h v
  omega

theorem count_gen (g x : ℕ) : cnt (generation g) x = rankGen g x := by
  apply cnt_ext
  intro i
  rw [← count_spec (gen_good g), rankGen_spec]

theorem count_drop (ha : Good a) {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    cnt (deleteEvery a k) x = shrink k (cnt a x) := by
  apply cnt_ext
  intro i
  rw [← count_spec (delete_good ha k)]
  unfold deleteEvery
  rw [count_spec ha, shrink_spec hk]

theorem pass_le (h : Pass a s b) (ha : Good a) (hb : Good b) (x : ℕ) :
    cnt b x ≤ cnt a x := by
  by_contra! hh
  obtain ⟨r,hr⟩ := h (cnt a x)
  obtain ⟨j,hj,he⟩ := rounds_le a s r (cnt a x)
  have hl := (count_spec hb x _).2 hh
  rw [← hr r le_rfl, he] at hl
  exact (count_spec ha x j).mp hl |>.not_ge hj

theorem pass_fixed (h : Pass a s b) (ha : Good a) (hb : Good b)
    (x : ℕ) (hc : cnt a x < a s) : cnt b x = cnt a x := by
  refine le_antisymm (pass_le h ha hb x) ?_
  by_contra! hh
  obtain ⟨r,hr⟩ := h (cnt b x)
  have he := (rounds_prefix ha s r (cnt b x) (by omega)).symm.trans (hr r le_rfl)
  have hl := (count_spec ha x _).2 hh
  rw [he] at hl
  exact (lt_irrefl _) ((count_spec hb x _).1 hl)

theorem shrink_mono (k : ℕ) (hk : 2 ≤ k) : Monotone (shrink k) := by
  intro m n h
  by_contra! hh
  have := (shrink_spec hk m _).2 hh
  exact (lt_irrefl _) ((shrink_spec hk n _).1 (this.trans_le h))

theorem cnt_mono_gen {g h : ℕ} (hg : g ≤ h) (x : ℕ) :
    cnt (generation h) x ≤ cnt (generation g) x := by
  induction h, hg using Nat.le_induction with
  | base => exact le_rfl
  | succ h _ ih => exact (pass_le (pass_gen h) (gen_good _) (gen_good _) _).trans ih

/-! A geometric grid, exact small strides, and outward rounding for all larger ones. -/
def K : ℕ := 55000
def W : ℕ := 580
def X (i : ℕ) := Nat.rec (motive := fun _ => ℕ) K (fun _ x => x+(x+23)/24) i
def Q : ℕ := 2^64
def lo (u i : ℕ) := digit 144 u (2*i)
def hi (u i : ℕ) := digit 144 u (2*i+1)
def put (u i a b : ℕ) := catD 144 (2*i) u (catD 144 1 a b)
def initial (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
    (fun i u => put u i (X (i+1)) (X (i+1))) n

structure Data where
  n : ℕ
  v : ℕ
  u : ℕ

def front (fuel : ℕ) : ℕ → Data → Data :=
  Nat.rec (motive := fun _ => ℕ → Data → Data) (fun _ a => a)
    (fun _ recu s a =>
      if s < a.n then
        let k := digit 16 a.v s
        recu (s+1) ⟨shrink k a.n, del a.v a.n k, vec k (mask (2*W)) a.u⟩
      else a) fuel

def seek (z fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => j)
    (fun _ recu j => if X j < z then recu (j+1) else j) fuel

structure Row where
  l : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  p : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  u : ℕ

def startRow (n : ℕ) : Row := ⟨0,0,n,n,0,0,Q,Q,0,0⟩
def rd (t i : ℕ) := digit 72 t i
def roundUp (m d : ℕ) := (m+d-1)/d
def bot (n x d : ℕ) := roundUp (min n x * d) Q
def top (m e f : ℕ) := min m (m*e/Q+f)
def updD (d y q : ℕ) := d*(y-q)/y
def updE (e x p : ℕ) := roundUp (e*x) (x+p)

def cell (s w u i : ℕ) (t : Row) : Row :=
  let n := lo u i
  let m := hi u i
  let l := min i (seek n W t.l)
  let r := min i (seek m W t.r - 1)
  let a := max t.a (bot n (X l) (rd t.d l))
  let b := max t.b (top m (rd t.e r) (rd t.f r))
  let q := max t.q ((if w = 1 then b else m)-s)
  let p := max t.p (a-(s+w-1))
  let d := updD (rd t.d i) (X i) (w*(q-t.q))
  let e := updE (rd t.e i) (X (i+1)) (w*(p-t.p))
  ⟨l,r,a,b,q,p,catD 72 (i+1) t.d d,catD 72 (i+1) t.e e,
    catD 72 (i+1) t.f (w*p),put t.u i a b⟩

def sweep (s w u n i : ℕ) := Nat.rec (motive := fun _ => Row) (startRow n)
    (cell s w u) i

structure State where
  g : ℕ
  dat : Data

def init : State := ⟨0,K,first K,initial W⟩
def width (g n : ℕ) := if g+1 < n then 1 else min 65536 (max 1 (g/30))

def doBlock (fuel : ℕ) (c : State) : State :=
  let x := front fuel (c.g+1) c.dat
  let w := width c.g c.dat.n
  let t := sweep (max (c.g+1) x.n) w x.u x.n W
  ⟨c.g+w,x.n,x.v,t.u⟩

def block (c : State) := doBlock K c

def it (c : State) (b : ℕ) := Nat.rec (motive := fun _ => State) c (fun _ y => block y) b

/-! A tail begins where the stride values already agree with the output. -/
def Tail (a : ℕ → ℕ) (s : ℕ) (b : ℕ → ℕ) :=
  Good a ∧ Pass a s b ∧ s+1 < a s

theorem Tail.step (h : Tail a s b) : Tail (deleteEvery a (a s)) (s+1) b := by
  refine ⟨delete_good h.1 _,h.2.1.step,lt_of_le_of_lt h.2.2 ?_⟩
  exact h.1.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))

noncomputable def fac (x : ℕ) : ℚ := 1 - 1/(x:ℚ)
noncomputable def coeff (b : ℕ → ℕ) (s q : ℕ) :=
  ∏ j ∈ Finset.range q, fac (b (s+j))

theorem fac_box (x : ℕ) (hx : 0 < x) : 0 ≤ fac x ∧ fac x ≤ 1 := by
  have h : (1:ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x from hx)
  unfold fac
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ) < x)).2 (by linarith)),
    sub_le_self _ (by positivity)⟩

theorem fac_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : fac x ≤ fac y :=
  sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)) _

theorem coeff_box (hb : Good b) (s q : ℕ) : 0 ≤ coeff b s q ∧ coeff b s q ≤ 1 := by
  unfold coeff
  have h (i : ℕ) := fac_box (b i) ((Nat.succ_pos _).trans_le (hb.lb i))
  exact ⟨Finset.prod_nonneg (fun j _ => (h _).1),
    Finset.prod_le_one (fun j _ => (h _).1) (fun j _ => (h _).2)⟩

theorem coeff_cons (b : ℕ → ℕ) (s q : ℕ) :
    coeff b s (q+1) = fac (b s) * coeff b (s+1) q := by
  unfold coeff
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [show s+(i+1)=s+1+i by omega])

theorem shrink_box (k n : ℕ) (hk : 2 ≤ k) :
    (n:ℚ)*fac k ≤ shrink k n ∧ (shrink k n : ℚ) ≤ (n:ℚ)*fac k + 1 := by
  have hp : (0:ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl : (↑(n/k:ℕ):ℚ) ≤ n/(k:ℚ) :=
    (le_div_iff₀ hp).2 (by exact_mod_cast Nat.div_mul_le_self n k)
  have hu : (n:ℚ)/k < ↑(n/k:ℕ)+1 :=
    (div_lt_iff₀ hp).2 (by
      exact_mod_cast (show n < (n/k+1)*k by
        rw [add_mul,one_mul]
        have := Nat.mod_lt n (show 0 < k by omega)
        have := Nat.mod_add_div' n k
        omega))
  unfold fac shrink
  rw [Nat.cast_sub (Nat.div_le_self _ _), mul_sub, mul_one, ← mul_div_assoc, mul_one]
  constructor <;> linarith

theorem tail_upper (h : Tail a s b) (hb : Good b) (q z : ℕ) :
    (cnt b z : ℚ) ≤ (cnt a z : ℚ)*coeff b s q + q := by
  induction q generalizing a s with
  | zero =>
    simpa [coeff] using (show (cnt b z : ℚ) ≤ cnt a z by
      exact_mod_cast pass_le h.2.1 h.1 hb z)
  | succ q ih =>
    have hk : 2 ≤ a s := by have := h.2.2; omega
    have hu := ih h.step
    rw [count_drop h.1 hk] at hu
    rw [coeff_cons, ← h.2.1.entry h.1 h.2.2, Nat.cast_succ]
    obtain ⟨hl,hr⟩ := coeff_box hb (s+1) q
    have he := mul_le_mul_of_nonneg_right (shrink_box _ (cnt a z) hk).2 hl
    linarith

theorem tail_lower (h : Tail a s b) (hb : Good b) (q x z n : ℕ)
    (hx : cnt b x ≤ s+q) (hn : n ≤ cnt a z) (hn' : n ≤ x) :
    (n:ℚ)*coeff b s q ≤ cnt b z := by
  induction q generalizing a s n with
  | zero =>
    simp only [coeff, Finset.range_zero, Finset.prod_empty, mul_one]
    suffices n ≤ cnt b z by exact_mod_cast this
    have hk : x < a s := by
      rw [h.2.1.entry h.1 h.2.2]
      exact lt_of_not_ge (fun he => by have := (count_spec hb _ _).1 he; omega)
    by_contra! hh
    obtain ⟨r,hr⟩ := h.2.1 (cnt b z)
    have he := (rounds_prefix h.1 s r (cnt b z) (by omega)).symm.trans (hr r le_rfl)
    have hl := (count_spec h.1 z _).2 (hh.trans_le hn)
    rw [he] at hl
    exact (lt_irrefl _) ((count_spec hb z _).1 hl)
  | succ q ih =>
    have hk : 2 ≤ a s := by have := h.2.2; omega
    rw [coeff_cons, ← h.2.1.entry h.1 h.2.2, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (shrink_box _ n hk).1 (coeff_box hb _ _).1).trans
      (ih h.step _ (by omega) ?_ ((Nat.sub_le _ _).trans hn'))
    rw [count_drop h.1 hk]
    exact shrink_mono _ hk hn

variable {c : ℕ → ℕ → ℕ} {w : ℕ}

structure Batch (c : ℕ → ℕ → ℕ) (s w : ℕ) : Prop where
  good : ∀ j, Good (c j)
  pos : 1 ≤ w
  small : w ≤ 65536
  tails : ∀ j < w, Tail (c j) (s+j) (c (j+1))

noncomputable def vol (c : ℕ → ℕ → ℕ) (s w q : ℕ) :=
  ∏ j ∈ Finset.range w, coeff (c (j+1)) (s+j) q

theorem Batch.mono (H : Batch c s w) {j k : ℕ} (h : j ≤ k) (hk : k ≤ w) (x : ℕ) :
    cnt (c k) x ≤ cnt (c j) x := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (pass_le (H.tails k hk).2.1 (H.good _) (H.good _) _).trans (ih (by omega))

theorem Batch.box (H : Batch c s w) (k q : ℕ) :
    0 ≤ vol c s k q ∧ vol c s k q ≤ 1 := by
  unfold vol
  exact ⟨Finset.prod_nonneg (fun _ _ => (coeff_box (H.good _) _ _).1),
    Finset.prod_le_one (fun _ _ => (coeff_box (H.good _) _ _).1)
      (fun _ _ => (coeff_box (H.good _) _ _).2)⟩

theorem Batch.upper (H : Batch c s w) (p z m : ℕ) (hm : cnt (c 0) z ≤ m)
    (k : ℕ) (hk : k ≤ w) :
    (cnt (c k) z : ℚ) ≤ (m : ℚ)*vol c s k p + ↑(k*p : ℕ) := by
  induction k with
  | zero => simpa [vol] using (show (cnt (c 0) z : ℚ) ≤ m by exact_mod_cast hm)
  | succ k ih =>
    have he := tail_upper (H.tails k hk) (H.good _) p z
    have h := coeff_box (H.good (k+1)) (s+k) p
    have h1 := mul_le_mul_of_nonneg_right (ih (by omega)) h.1
    have h2 := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (↑(k*p:ℕ) : ℚ))
    rw [vol, Finset.prod_range_succ, ← show vol c s k p = ∏ j ∈ Finset.range k, coeff (c (j+1)) (s+j) p from rfl, Nat.succ_mul, Nat.cast_add]
    linarith

theorem Batch.lower (H : Batch c s w) (q x z n : ℕ)
    (hx : ∀ j < w, cnt (c (j+1)) x ≤ s+j+q) (hn : n ≤ cnt (c 0) z) (hn' : n ≤ x)
    (k : ℕ) (hk : k ≤ w) :
    (n:ℚ)*vol c s k q ≤ cnt (c k) z := by
  induction k with
  | zero => simpa [vol] using (show (n:ℚ) ≤ cnt (c 0) z by exact_mod_cast hn)
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_left (H.box k q).2 (by positivity : 0 ≤ (n : ℚ))
    have h3 : (n:ℚ)*vol c s k q ≤ (min (cnt (c k) z) x : ℕ) := by
      rw [Nat.cast_min]
      exact le_min h1 (by simpa using h2.trans (by rw [mul_one]; exact_mod_cast hn'))
    have he := tail_lower (H.tails k hk) (H.good _) q x z _ (hx k hk)
      (min_le_left _ _) (min_le_right _ _)
    rw [vol, Finset.prod_range_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h3 (coeff_box (H.good _) _ _).1).trans he

theorem vol_add (c : ℕ → ℕ → ℕ) (s w q d : ℕ) :
    vol c s w (q+d) = vol c s w q *
    ∏ j ∈ Finset.range w, ∏ i ∈ Finset.range d, fac (c (j+1) (s+j+(q+i))) := by
  simp only [vol, coeff, Finset.prod_range_add, Finset.prod_mul_distrib]

theorem vol_low (H : Batch c s w) {q y : ℕ}
    (hy : ∀ j < w, cnt (c (j+1)) y ≤ s+j+q) (hy' : 0 < y) (d : ℕ) :
    vol c s w q * fac y ^ (w*d) ≤ vol c s w (q+d) := by
  rw [vol_add, mul_comm w, pow_mul, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range]
  apply mul_le_mul_of_nonneg_left _ (H.box _ _).1
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (fac_box _ hy').1 _) ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.card_range d, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => (fac_box _ hy').1) ?_
  intro i hi
  apply fac_mono hy'
  have hh := hy j hj
  by_contra! lt
  have := (count_spec (H.good (j+1)) y _).1 lt.le
  omega

theorem vol_high (H : Batch c s w) {p d x : ℕ}
    (hx : ∀ j < w, p+d ≤ cnt (c (j+1)) x - (s+j)) :
    vol c s w (p+d) ≤ vol c s w p * fac x ^ (w*d) := by
  rw [vol_add, mul_comm w, pow_mul, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range]
  apply mul_le_mul_of_nonneg_left _ (H.box _ _).1
  have hp (j i : ℕ) : 0 < c j i := (Nat.succ_pos _).trans_le ((H.good j).lb i)
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => (fac_box _ (hp _ _)).1)) ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.card_range d, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => (fac_box _ (hp _ _)).1) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  exact fac_mono (hp _ _) ((count_spec (H.good _) x _).2 (by have := hx j hj; omega))

theorem bern (x : ℚ) (h : 0 ≤ 1+x) (n : ℕ) : 1+n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have := mul_le_mul_of_nonneg_right ih h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg x)]

theorem floor_box (u v : ℕ) (hv : 0 < v) :
    (↑(u/v:ℕ):ℚ)*v ≤ u ∧ (u:ℚ) < ((↑(u/v:ℕ):ℚ)+1)*v := by
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u v, by
    exact_mod_cast (show u < (u/v+1)*v by
      rw [add_mul,one_mul]
      have := Nat.mod_lt u hv
      have := Nat.mod_add_div' u v
      omega)⟩

theorem round_box (u v : ℕ) (hv : 0 < v) :
    (u:ℚ) ≤ (roundUp u v:ℚ)*v ∧ (roundUp u v:ℚ)*v < (u:ℚ)+v := by
  have := Nat.mod_lt (u+v-1) hv
  have := Nat.mod_add_div' (u+v-1) v
  unfold roundUp
  constructor
  · exact_mod_cast (by omega : u ≤ (u+v-1)/v*v)
  · exact_mod_cast (by omega : (u+v-1)/v*v < u+v)

theorem round_le {u v a : ℕ} (hv : 0 < v) (h : u ≤ a*v) :
    roundUp u v ≤ a := by
  apply (Nat.div_le_iff_le_mul hv).2
  omega

theorem Qpos : 0 < Q := by decide
theorem Qrat : (0 : ℚ) < Q := by exact_mod_cast Qpos

theorem updD_le (d y q : ℕ) : updD d y q ≤ d := by
  have := Nat.mul_le_mul_left d (Nat.sub_le y q)
  exact Nat.div_le_of_le_mul (by rwa [mul_comm y])

theorem updE_le (e x p : ℕ) (hx : 0 < x) : updE e x p ≤ e :=
  round_le (by omega : 0 < x+p) (Nat.mul_le_mul_left _ (by omega))

theorem D_bound (d y q : ℕ) (hy : 0 < y) :
    (updD d y q:ℚ) ≤ (d:ℚ) * (fac y)^q := by
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  by_cases h : q ≤ y
  · have hu := (floor_box (d*(y-q)) y hy).1
    rw [Nat.cast_mul, Nat.cast_sub h] at hu
    have hf := bern (-(1/(y:ℚ))) (by rw [← sub_eq_add_neg]; exact (fac_box y hy).1) q
    rw [← sub_eq_add_neg] at hf
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ hy'
    unfold updD
    refine hu.trans_eq ?_
    field_simp; ring
  · simp only [updD, Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero, Nat.zero_div,
      Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (fac_box _ hy).1 _)

theorem E_bound (e x p : ℕ) (hx : 0 < x) :
    (e:ℚ) * (fac x)^p ≤ (updE e x p:ℚ) := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hh : fac x * (1+1/(x:ℚ)) ≤ 1 := by
    unfold fac
    nlinarith [sq_nonneg (1/(x:ℚ))]
  have hp := pow_le_pow_left₀ (mul_nonneg (fac_box x hx).1 (by positivity)) hh p
  rw [mul_pow, one_pow] at hp
  have hb := bern (1/(x:ℚ)) (by positivity) p
  have h1 := (mul_le_mul_of_nonneg_left hb (pow_nonneg (fac_box _ hx).1 p)).trans hp
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℚ) ≤ (e:ℚ)*x by positivity)
  have h3 := (round_box (e*x) (x+p) (by omega)).1
  rw [Nat.cast_add,Nat.cast_mul] at h3
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (x:ℚ)+p by positivity)
  refine le_trans ?_ h3
  rw [mul_one] at h2
  convert h2 using 1
  field_simp

theorem bot_le (n x d : ℕ) (hd : d ≤ Q) : bot n x d ≤ n :=
  round_le Qpos (Nat.mul_le_mul (min_le_left _ _) hd)

theorem bot_ok (n x d v : ℕ) (h : (min n x : ℕ) * (d : ℚ) ≤ (v : ℚ) * Q) :
    bot n x d ≤ v :=
  round_le Qpos (by exact_mod_cast h)

theorem top_ok (m e f v : ℕ) (hv : v ≤ m)
    (h : (v : ℚ)*Q ≤ (m : ℚ)*e + (f : ℚ)*Q) : v ≤ top m e f := by
  refine le_min hv ?_
  have ht := (floor_box (m*e) Q Qpos).2
  rw [Nat.cast_mul] at ht
  have h1 : (v:ℚ) < (↑(m*e/Q:ℕ):ℚ)+f+1 := by
    apply lt_of_mul_lt_mul_right _ Qrat.le
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h1)

/-! Invariants for the exact part of a block. -/
structure Exact (a : ℕ → ℕ) (n v : ℕ) : Prop where
  len : n = cnt a K
  vals : ∀ i < n, digit 16 v i = a i

structure Grid (a : ℕ → ℕ) (u : ℕ) (n : ℕ) : Prop where
  bounds : ∀ i < n, lo u i ≤ cnt a (X (i+1)) ∧
    cnt a (X (i+1)) ≤ hi u i ∧ hi u i < Dbase

structure Valid (a : ℕ → ℕ) (d : Data) : Prop where
  small : Exact a d.n d.v
  grid : Grid a d.u W

theorem Grid.fits {u n : ℕ} (h : Grid a u n) : Fits (2*n) u := by
  intro i hi
  obtain ⟨hl,hm,hu⟩ := h.bounds (i/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · rw [show i = 2*(i/2) by omega]
    exact hl.trans_lt (hm.trans_lt hu)
  · rw [show i = 2*(i/2)+1 by omega]
    exact hu

theorem count_le (ha : Good a) (x : ℕ) : cnt a x ≤ x := by
  by_contra! h
  exact (Nat.not_succ_le_self _) ((ha.lb x).trans ((count_spec ha _ _).2 h))

theorem Klt : K < 65536 := by decide

theorem Valid.drop {d : Data} (ha : Good a) (hd : Valid a d)
    {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ K) :
    Valid (deleteEvery a k) ⟨shrink k d.n,del d.v d.n k,vec k (mask (2*W)) d.u⟩ := by
  have hn : d.n < 65536 := hd.small.len.trans_lt ((count_le ha K).trans_lt Klt)
  constructor
  · constructor
    · exact (congrArg (shrink k) hd.small.len).trans (count_drop ha hk _).symm
    · intro i hi
      rw [del_ok hk hn _ hi, hd.small.vals _ ((shrink_spec hk _ _).2 hi)]
      rfl
  · constructor
    intro i hi
    have hh := hd.grid.bounds i hi
    simp only [lo,OMA.S_oeis_a341883.hi, count_drop ha hk, vec_ok hk (hk'.trans_lt Klt) _ _ hd.grid.fits _
      (by omega : 2*i < 2*W), vec_ok hk (hk'.trans_lt Klt) _ _ hd.grid.fits _
      (by omega : 2*i+1 < 2*W)]
    exact ⟨shrink_mono _ hk hh.1, shrink_mono _ hk hh.2.1,
      (Nat.sub_le _ _).trans_lt hh.2.2⟩

def Ready (a : ℕ → ℕ) (s n : ℕ) := s+1 < a s ∨ (s = 1 ∧ a s = 2 ∧ 4 ≤ n)

theorem front_ok (fuel : ℕ) (d : Data) (ha : Good a) (hab : Pass a s b)
    (hd : Valid a d) (hr : Ready a s d.n) (hf : d.n ≤ s+fuel) :
    ∃ u, Valid u (front fuel s d) ∧ Tail u (max s (front fuel s d).n) b ∧
      (d.n ≤ s → u = a) ∧ min s d.n ≤ (front fuel s d).n := by
  induction fuel generalizing a s d with
  | zero =>
    have h : d.n ≤ s := by omega
    change ∃ u, Valid u d ∧ Tail u (max s d.n) b ∧ _
    rw [max_eq_left h]
    exact ⟨a,hd,⟨ha,hab,by unfold Ready at hr; omega⟩,fun _ => rfl, min_le_right _ _⟩
  | succ fuel ih =>
    by_cases hs : s < d.n
    · let k := a s
      have hk : 2 ≤ k := by unfold k; unfold Ready at hr; omega
      have hk' : k ≤ K := (count_spec ha K _).2 (hd.small.len ▸ hs)
      let t : Data := ⟨shrink k d.n, del d.v d.n k, vec k (mask (2*W)) d.u⟩
      have he : front (fuel+1) s d = front fuel (s+1) t := by
        unfold front
        simp only [if_pos hs, hd.small.vals _ hs]
        rfl
      have hn : s+1 ≤ t.n := by
        rcases hr with h|⟨h1,h2,h3⟩
        · exact (shrink_spec hk d.n s).1 (by
            rw [Nat.div_eq_of_lt (show s < k-1 by unfold k; omega), add_zero]; exact hs)
        · change s+1 ≤ shrink k d.n
          rw [h1]
          refine le_trans ?_ (shrink_mono _ hk h3)
          rw [show k = 2 from h2]
          decide
      have hr' : Ready (deleteEvery a k) (s+1) t.n := by
        left
        unfold deleteEvery
        rcases hr with h|⟨h1,h2,h3⟩
        · exact lt_of_le_of_lt h (ha.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
        · rw [show k = 2 from h2, h1]
          exact lt_of_lt_of_le (by decide : 1+1+1 < 4+1) (ha.lb _)
      have ht : t.n ≤ d.n := Nat.sub_le _ _
      obtain ⟨u,hu,htail,_,hmin⟩ := ih t (delete_good ha _) hab.step (hd.drop ha hk hk') hr' (by omega)
      rw [he]
      have hnu : s+1 ≤ (front fuel (s+1) t).n := by
        omega
      rw [max_eq_right (by omega : s ≤ (front fuel (s+1) t).n)]
      rw [max_eq_right hnu] at htail
      exact ⟨u,hu,htail,by omega,by omega⟩
    · have he : front (fuel+1) s d = d := if_neg hs
      rw [he,max_eq_left (by omega : d.n ≤ s)]
      exact ⟨a,hd,⟨ha,hab,by unfold Ready at hr; omega⟩,fun _ => rfl, min_le_right _ _⟩

theorem Xmono : Monotone X := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.le_add_right (X i) ((X i+23)/24)

theorem Xpos (i : ℕ) : 0 < X i :=
  lt_of_lt_of_le (by decide : 0 < X 0) (Xmono (Nat.zero_le i))

set_option maxRecDepth 10000 in
theorem Xlimit : X W < Dbase := by decide +kernel

theorem Xlt {i : ℕ} (h : i ≤ W) : X i < Dbase := (Xmono h).trans_lt Xlimit

structure Point (c : ℕ → ℕ → ℕ) (s w i q p d e f : ℕ) : Prop where
  cover : ∀ j < w, cnt (c (j+1)) (X i) ≤ s+j+q
  inside : ∀ j < w, p ≤ cnt (c (j+1)) (X i) - (s+j)
  low : (d : ℚ) ≤ Q * vol c s w q
  high : (Q : ℚ) * vol c s w p ≤ e
  cap : e ≤ Q
  err : f = w*p

variable {i q p d e f : ℕ}

theorem Point.dle (h : Point c s w i q p d e f) (H : Batch c s w) : d ≤ Q := by
  have := h.low.trans (mul_le_of_le_one_right Qrat.le (H.box _ _).2)
  exact_mod_cast this

theorem Point.flt (h : Point c s w i q p d e f) (H : Batch c s w) (hw : i ≤ W) :
    f < 2^72 := by
  have hp := h.inside 0 H.pos
  have h1 := count_le (H.good (0+1)) (X i)
  have h2 := Xlt hw
  rw [h.err]
  have hl : 65536 * Dbase = 2^72 := by decide
  rw [← hl]
  exact (Nat.mul_le_mul_right p H.small).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by decide))

theorem Point.bot (h : Point c s w i q p d e f) (H : Batch c s w)
    (z n : ℕ) (hn : n ≤ cnt (c 0) z) :
    OMA.S_oeis_a341883.bot n (X i) d ≤ cnt (c w) z := by
  apply bot_ok
  have h1 := H.lower q (X i) z (min n (X i)) h.cover
    ((min_le_left _ _).trans hn) (min_le_right _ _) w le_rfl
  have h2 := mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg (α := ℚ) (min n (X i)))
  have h3 := mul_le_mul_of_nonneg_right h1 Qrat.le
  linarith

theorem Point.top (h : Point c s w i q p d e f) (H : Batch c s w)
    (z m : ℕ) (hm : cnt (c 0) z ≤ m) :
    cnt (c w) z ≤ OMA.S_oeis_a341883.top m e f := by
  apply top_ok _ _ _ _ ((H.mono (Nat.zero_le w) le_rfl z).trans hm)
  rw [h.err]
  have h1 := mul_le_mul_of_nonneg_right (H.upper p z m hm w le_rfl) Qrat.le
  have h2 := mul_le_mul_of_nonneg_left h.high (Nat.cast_nonneg (α := ℚ) m)
  linarith

theorem Point.next (h : Point c s w i q p d e f) (H : Batch c s w)
    (q' p' : ℕ) (hq : q ≤ q') (hp : p ≤ p')
    (h1 : ∀ j < w, cnt (c (j+1)) (X (i+1)) ≤ s+j+q')
    (h2 : ∀ j < w, p' ≤ cnt (c (j+1)) (X (i+1)) - (s+j)) :
    Point c s w (i+1) q' p' (updD d (X i) (w*(q'-q)))
      (updE e (X (i+1)) (w*(p'-p))) (w*p') := by
  refine ⟨h1,h2,?_,?_,(updE_le _ _ _ (Xpos _)).trans h.cap,rfl⟩
  · have hV := vol_low H h.cover (Xpos i) (q'-q)
    rw [Nat.add_sub_of_le hq] at hV
    have hD := D_bound d (X i) (w*(q'-q)) (Xpos _)
    refine hD.trans ((mul_le_mul_of_nonneg_right h.low
      (pow_nonneg (fac_box _ (Xpos i)).1 _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hV Qrat.le
  · have hV := vol_high H (p := p) (d := p'-p) (x := X (i+1))
      (by rw [Nat.add_sub_of_le hp]; exact h2)
    rw [Nat.add_sub_of_le hp] at hV
    refine (mul_le_mul_of_nonneg_left hV Qrat.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.high
      (pow_nonneg (fac_box _ (Xpos _)).1 _)).trans (E_bound _ _ _ (Xpos _))

theorem small144 {a : ℕ} (ha : a < Dbase) : a < radix 144 1 :=
  ha.trans_le (by decide)

theorem put_bound {a b u i : ℕ} (hu : u < radix 144 (2*i)) (ha : a < Dbase)
    (hb : b < Dbase) : put u i a b < radix 144 (2*(i+1)) := by
  rw [show 2*(i+1) = 2*i+(1+1) by omega]
  exact cat_bound hu (cat_bound (small144 ha) (small144 hb))

theorem put_last {a b u i : ℕ} (hu : u < radix 144 (2*i)) (ha : a < Dbase)
    (hb : b < Dbase) : lo (put u i a b) i = a ∧ hi (put u i a b) i = b := by
  unfold put lo hi
  have h1 := small144 ha
  have h2 := small144 hb
  have h3 : ∀ x : ℕ, x < radix 144 1 → digit 144 x 0 = x := by
    intro x hx
    simpa [digit] using Nat.mod_eq_of_lt (show x < 2^144 from hx)
  constructor
  · exact (cat_high _ 0 hu).trans ((cat_low _ h1 (by decide)).trans (h3 a h1))
  · rw [cat_high _ _ hu]
    exact (cat_high _ 0 h1).trans (h3 _ h2)

theorem Grid.push {a b u i : ℕ} {v : ℕ → ℕ} (h : Grid v u i)
    (hu : u < radix 144 (2*i)) (hl : a ≤ cnt v (X (i+1))) (hr : cnt v (X (i+1)) ≤ b)
    (hb : b < Dbase) : Grid v (put u i a b) (i+1) := by
  constructor
  intro j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|rfl
  · unfold lo hi put
    rw [cat_low _ hu (by omega : 2*j < 2*i), cat_low _ hu (by omega : 2*j+1 < 2*i)]
    exact h.bounds _ hji
  · obtain ⟨h1,h2⟩ := put_last hu (hl.trans_lt (hr.trans_lt hb)) hb
    rw [h1,h2]
    exact ⟨hl,hr,hb⟩

theorem cnt_mono (ha : Good a) : Monotone (cnt a) := by
  intro x y h
  by_contra! hh
  have := (count_spec ha x _).2 hh
  exact lt_irrefl _ ((count_spec ha y _).1 (this.trans h))

structure Trace (c : ℕ → ℕ → ℕ) (s w i : ℕ) (t : Row) : Prop where
  last : Point c s w i t.q t.p (rd t.d i) (rd t.e i) (rd t.f i)
  hist : ∀ j ≤ i, ∃ q p, Point c s w j q p (rd t.d j) (rd t.e j) (rd t.f j)
  db : t.d < radix 72 (i+1)
  eb : t.e < radix 72 (i+1)
  fb : t.f < radix 72 (i+1)
  ub : t.u < radix 144 (2*i)
  track : Grid (c w) t.u i
  low : t.a ≤ cnt (c w) (X i)
  high : t.b < Dbase

theorem rd_last {v x i : ℕ} (hv : v < radix 72 (i+1)) (hx : x < 2^72) :
    rd (catD 72 (i+1) v x) (i+1) = x := by
  exact (cat_high x 0 hv).trans (by simpa [digit] using Nat.mod_eq_of_lt hx)

theorem Trace.push {t : Row} (h : Trace c s w i t) (H : Batch c s w) (hw : i+1 ≤ W)
    (l r a b q p d e f : ℕ)
    (hp : Point c s w (i+1) q p d e f)
    (ha : a ≤ cnt (c w) (X (i+1))) (hb : cnt (c w) (X (i+1)) ≤ b)
    (hl : b < Dbase) :
    Trace c s w (i+1) ⟨l,r,a,b,q,p,catD 72 (i+1) t.d d,catD 72 (i+1) t.e e,
      catD 72 (i+1) t.f f,put t.u i a b⟩ := by
  have hd : d < 2^72 := (hp.dle H).trans_lt (by decide)
  have he : e < 2^72 := hp.cap.trans_lt (by decide)
  have hf := hp.flt H hw
  have hx := ha.trans_lt (hb.trans_lt hl)
  refine ⟨?_,?_,cat_bound h.db (m := 1) hd,cat_bound h.eb (m := 1) he,cat_bound h.fb (m := 1) hf,
    put_bound h.ub hx hl,h.track.push h.ub ha hb hl,ha,hl⟩
  · simp only [rd_last h.db hd,rd_last h.eb he,rd_last h.fb hf]
    exact hp
  · intro j hj
    rcases lt_or_eq_of_le hj with hj|rfl
    · unfold rd
      rw [cat_low _ h.db hj, cat_low _ h.eb hj, cat_low _ h.fb hj]
      exact h.hist j (by omega)
    · simp only [rd_last h.db hd,rd_last h.eb he,rd_last h.fb hf]
      exact ⟨q,p,hp⟩

theorem Trace.cell {t : Row} (h : Trace c s w i t) (H : Batch c s w)
    {u : ℕ} (hg : Grid (c 0) u W) (hw : i < W) :
    Trace c s w (i+1) (OMA.S_oeis_a341883.cell s w u i t) := by
  let l := min i (seek (lo u i) W t.l)
  let r := min i (seek (hi u i) W t.r - 1)
  obtain ⟨_,_,hL⟩ := h.hist l (min_le_left _ _)
  obtain ⟨_,_,hR⟩ := h.hist r (min_le_left _ _)
  obtain ⟨hl,hm,hu⟩ := hg.bounds i hw
  let a := max t.a (bot (lo u i) (X l) (rd t.d l))
  let b := max t.b (top (hi u i) (rd t.e r) (rd t.f r))
  let q := max t.q ((if w = 1 then b else hi u i)-s)
  let p := max t.p (a-(s+w-1))
  have ha : a ≤ cnt (c w) (X (i+1)) := max_le
    (h.low.trans (cnt_mono (H.good _) (Xmono (by omega)))) (hL.bot H _ _ hl)
  have hb : cnt (c w) (X (i+1)) ≤ b := (hR.top H _ _ hm).trans (le_max_right _ _)
  have hb' : b < Dbase := max_lt h.high ((show top (hi u i) (rd t.e r) (rd t.f r) ≤ hi u i from min_le_left _ _).trans_lt hu)
  have hq (j : ℕ) (hj : j < w) : cnt (c (j+1)) (X (i+1)) ≤ s+j+q := by
    unfold q
    split
    next he =>
      rw [show j+1 = w by omega]
      omega
    next =>
      have := (H.mono (Nat.zero_le (j+1)) hj _).trans hm
      omega
  have hp (j : ℕ) (hj : j < w) : p ≤ cnt (c (j+1)) (X (i+1)) - (s+j) := by
    have h1 := h.last.inside j hj
    have h2 := cnt_mono (H.good (j+1)) (Xmono (show i ≤ i+1 by omega))
    have h3 := H.mono (show j+1 ≤ w from hj) le_rfl (X (i+1))
    unfold p
    omega
  exact h.push H hw l r a b q p _ _ _
    (h.last.next H q p (le_max_left _ _) (le_max_left _ _) hq hp) ha hb hb'

theorem Tail.exact {n v : ℕ} (h : Tail a s b) (hb : Good b) (he : Exact a n v)
    (hn : n ≤ s) : Exact b n v := by
  refine ⟨he.len.trans (pass_fixed h.2.1 h.1 hb K
      (by have := he.len; have := h.2.2; omega)).symm,fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := h.2.1 i
  rw [he.vals i hi]
  exact (rounds_prefix h.1 s r i (by have := h.2.2; omega)).symm.trans (hr r le_rfl)

theorem Batch.exact {n v : ℕ} (H : Batch c s w) (he : Exact (c 0) n v)
    (hn : n ≤ s) (j : ℕ) (hj : j ≤ w) : Exact (c j) n v := by
  induction j with
  | zero => exact he
  | succ j ih => exact (H.tails j hj).exact (H.good _) (ih (by omega)) (by omega)

theorem Batch.start (H : Batch c s w) {n v : ℕ} (he : Exact (c 0) n v)
    (hn : n ≤ s) : Trace c s w 0 (startRow n) := by
  have hp : Point c s w 0 0 0 Q Q 0 := by
    constructor
    · intro j hj
      have hh := (H.exact he hn (j+1) hj).len
      change cnt _ K ≤ _
      omega
    · intro j _; omega
    · simp [vol,coeff]
    · simp [vol,coeff]
    · exact le_rfl
    · simp
  have hl := (H.exact he hn w le_rfl).len
  exact ⟨hp,fun j hj => by rw [show j = 0 by omega]; exact ⟨0,0,hp⟩,
    by exact (by decide : Q < radix 72 1),by exact (by decide : Q < radix 72 1),
    by exact (by decide : 0 < radix 72 1),by exact (by decide : 0 < radix 144 0),⟨fun _ h => by omega⟩,hl.le,
    he.len.trans_lt ((count_le (H.good _) _).trans_lt (by decide))⟩

theorem Batch.result (H : Batch c s w) {y : Data} (h : Valid (c 0) y)
    (hn : y.n ≤ s) :
    Valid (c w) ⟨y.n,y.v,(sweep s w y.u y.n W).u⟩ := by
  have ht (i : ℕ) (hi : i ≤ W) : Trace c s w i (sweep s w y.u y.n i) := by
    induction i with
    | zero => exact H.start h.small hn
    | succ i ih => exact (ih (by omega)).cell H h.grid hi
  exact ⟨H.exact h.small hn _ le_rfl,(ht W le_rfl).track⟩

theorem gen_gap (g i : ℕ) (hg : 1 ≤ g) (hi : 2 ≤ i) : i+1 < generation g i := by
  have hm : Monotone (fun j => generation j i) :=
    monotone_nat_of_le_succ (fun j => generation_mono j i)
  refine lt_of_lt_of_le ?_ (hm hg)
  obtain ⟨j,hj,he⟩ := rounds_le (deleteEvery (fun i => i+1) 2) 2 i i
  change i+1 < sieveRounds (deleteEvery (fun i => i+1) 2) 2 i i
  rw [he]
  simp [deleteEvery]
  omega

def Sound (x : State) : Prop := Valid (generation x.g) x.dat

set_option maxRecDepth 10000 in
theorem block_ok {x : State} (h : Sound x) (fuel : ℕ) (hf : K ≤ fuel) : Sound (doBlock fuel x) := by
  let g := x.g
  let y := front fuel (g+1) x.dat
  let w := width g x.dat.n
  let s := max (g+1) y.n
  have hr : Ready (generation g) (g+1) x.dat.n := by
    by_cases hg : g = 0
    · have he : x.dat.n = K := by
        have := h.small.len
        change x.dat.n = cnt (generation g) K at this
        rw [hg,count_gen] at this
        exact this
      rw [hg,he]
      exact Or.inr ⟨rfl,rfl,by decide⟩
    exact Or.inl (gen_gap g (g+1) (by omega) (by omega))
  have hn : x.dat.n ≤ K := h.small.len.trans_le (count_le (gen_good _) _)
  obtain ⟨a,ha,ht,he,_⟩ := front_ok fuel x.dat (gen_good g) (pass_gen g) h hr (by omega)
  change Valid a y at ha
  let c : ℕ → ℕ → ℕ := fun j => if j = 0 then a else generation (g+j)
  have h0 : c 0 = a := if_pos rfl
  have hj (j : ℕ) (hj : 0 < j) : c j = generation (g+j) := if_neg (by omega)
  have H : Batch c s w := by
    constructor
    · intro j
      by_cases h : j = 0
      · rw [h,h0]; exact ht.1
      rw [hj _ (by omega)]
      exact gen_good _
    · unfold w width
      split <;> omega
    · unfold w width
      split <;> omega
    · intro j h1
      rw [hj (j+1) (by omega)]
      by_cases h2 : j = 0
      · rw [h2,h0,add_zero]
        exact ht
      have h3 : x.dat.n ≤ g+1 := by
        unfold w width at h1
        split at h1 <;> omega
      have h4 : y.n = x.dat.n := by
        rw [ha.small.len, he h3]
        exact h.small.len.symm
      have hs : s = g+1 := max_eq_left (by omega)
      rw [hj j (by omega), hs, show g+1+j = g+j+1 by omega, ← add_assoc]
      exact ⟨gen_good _,pass_gen _,gen_gap _ _ (by omega) (by omega)⟩
  have hv := H.result (y := y) (by rwa [h0]) (by unfold s; omega)
  rw [hj _ H.pos] at hv
  exact hv

theorem it_ok {x : State} (h : Sound x) (b : ℕ) : Sound (it x b) := by
  induction b with
  | zero => exact h
  | succ b ih => exact block_ok ih K le_rfl

theorem init_ok : Sound init := by
  have h (x : ℕ) : cnt (generation 0) x = x := count_gen 0 x
  have aux (i : ℕ) (hi : i ≤ W) :
      Grid (generation 0) (initial i) i ∧ initial i < radix 144 (2*i) := by
    induction i with
    | zero => exact ⟨⟨fun _ h => by omega⟩,by decide⟩
    | succ i ih =>
      obtain ⟨hg, hu⟩ := ih (by omega)
      exact ⟨hg.push hu (h _).ge (h _).le (Xlt hi), put_bound hu (Xlt hi) (Xlt hi)⟩
  exact ⟨⟨(h K).symm,(first_ok _ Klt).2.2⟩,(aux W le_rfl).1⟩

/-! The last computation rounds a lower estimate for the product down at every step. -/
def weight (c d : ℕ) := d*(2*c+d-1)/2
def credit (p x h : ℕ) := p + p*(2*x*h+h*(h-1))/(2*x*x)
def unitScore : ℕ := 10^10
def exactScore (v n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) unitScore (fun j p => credit p (digit 16 v j) j) n

structure Score where
  index : ℕ
  val : ℕ

def extend (u i : ℕ) (e : Score) : Score :=
  let d := lo u i - e.index
  ⟨e.index+d,credit e.val (X (i+1)) (weight e.index d)⟩

def score (y : Data) (i : ℕ) : Score :=
  Nat.rec (motive := fun _ => Score) ⟨y.n,exactScore y.v y.n⟩ (extend y.u) i

theorem weight_ok (c d : ℕ) : weight c d = ∑ j ∈ Finset.range d, (c+j) := by
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, (c+j))*2 + k = k*(2*c+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; nlinarith
  unfold weight
  rw [Nat.mul_sub, mul_one, ← aux d, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

theorem quadratic (z : ℚ) (hz : 0 ≤ z) (h : ℕ) :
    1 + h*z + (h:ℚ)*(h-1)*z^2/2 ≤ (1+z)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ (1+z) h, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+z))
    have h0 : (0:ℚ) ≤ (h:ℚ)*(h-1) := by
      cases h
      · simp
      · push_cast
        ring_nf
        positivity
    linarith [mul_nonneg h0 (pow_nonneg hz 3)]

theorem credit_le (p x h : ℕ) (hx : 0 < x) :
    (credit p x h:ℚ) ≤ (p:ℚ) * (1+1/(x:ℚ))^h := by
  have hxp : (0:ℚ) < x := by exact_mod_cast hx
  by_cases h0 : h = 0
  · simp [h0,credit]
  have hu := (floor_box (p*(2*x*h+h*(h-1))) (2*x*x) (by positivity)).1
  simp only [Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (by omega : 1 ≤ h)] at hu
  push_cast at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic (1/(x:ℚ)) (by positivity) h)
    (Nat.cast_nonneg _))
  unfold credit
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2*x*x)
  rw [add_mul]
  refine (add_le_add (le_refl _) hu).trans_eq ?_
  field_simp; ring

theorem score_step {B x c d p : ℕ} (hx : x ≤ B) (hp : 0 < x)
    (hd : c+d ≤ countFinal x)
    (h : (p:ℚ) ≤ unitScore * partialProduct B c) :
    (credit p x (weight c d):ℚ) ≤ unitScore * partialProduct B (c+d) := by
  refine (credit_le p x _ hp).trans ?_
  rw [weight_ok]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bucket_bound hx hd) (by positivity)

theorem final_cnt_mono : Monotone countFinal := by
  intro x y h
  by_contra! hh
  have := (countFinal_spec x _).2 hh
  exact lt_irrefl _ ((countFinal_spec y _).1 (this.trans h))

theorem final_cnt_le (x : ℕ) : countFinal x ≤ x := by
  unfold countFinal
  rw [← count_gen]
  exact count_le (gen_good _) _

theorem stable_counts {x : State} (h : Sound x)
    (h1 : hi x.dat.u (W-1) ≤ X 213) (h2 : hi x.dat.u 212 ≤ x.g+1)
    (z : ℕ) (hz : z ≤ X W) : countFinal z = cnt (generation x.g) z := by
  have hh := (h.grid.bounds (W-1) (by decide)).2.1.trans h1
  have hk := (h.grid.bounds 212 (by decide)).2.1.trans h2
  have hu : X 213 < generation x.g (x.g+1) := by
    exact lt_of_not_ge (fun he => ((count_spec (gen_good x.g) _ _).1 he).not_ge hk)
  rw [count_gen]
  apply fast_count
  rw [← count_gen]
  exact ((cnt_mono (gen_good x.g) hz).trans hh).trans_lt hu

theorem exact_score_bound {a : ℕ → ℕ} (ha : Good a) {n v : ℕ}
    (he : Exact a n v) (hc : ∀ z ≤ X W, countFinal z = cnt a z)
    (i : ℕ) (hi : i ≤ n) :
    (exactScore v i:ℚ) ≤ unitScore * partialProduct (X W) i := by
  induction i with
  | zero =>
    change (unitScore:ℚ) ≤ _
    simp [partialProduct]
  | succ j ih =>
    have hv : digit 16 v j = a j := he.vals j hi
    have hl : a j ≤ K := (count_spec ha K _).2 (by rw [← he.len]; exact hi)
    have hx : a j ≤ X W := hl.trans (Xmono (Nat.zero_le W))
    have hcnt : j+1 ≤ countFinal (a j) := by
      rw [hc _ hx]
      exact (count_spec ha (a j) j).1 le_rfl
    have hh := score_step hx ((Nat.succ_pos j).trans_le (ha.lb j)) hcnt (ih (by omega))
    rw [weight_ok, Finset.sum_range_one, add_zero] at hh
    change (credit (exactScore v j) (digit 16 v j) j:ℚ) ≤ _
    rwa [hv]

theorem score_bound {x : State} (hx : Sound x)
    (hc : ∀ z ≤ X W, countFinal z = cnt (generation x.g) z) (i : ℕ) (hi : i ≤ W) :
    (score x.dat i).index ≤ countFinal (X i) ∧
    ((score x.dat i).val:ℚ) ≤ unitScore * partialProduct (X W) (score x.dat i).index := by
  induction i with
  | zero =>
    have h0 : countFinal (X 0) = x.dat.n :=
      (hc _ (Xmono (Nat.zero_le W))).trans hx.small.len.symm
    exact ⟨h0.ge,exact_score_bound (gen_good _) hx.small hc _ le_rfl⟩
  | succ i ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    let e := score x.dat i
    let d := lo x.dat.u i - e.index
    have ha : e.index ≤ countFinal (X (i+1)) := h1.trans
      (final_cnt_mono (Xmono (Nat.le_succ i)))
    have hb : lo x.dat.u i ≤ countFinal (X (i+1)) := by
      rw [hc _ (Xmono hi)]
      exact (hx.grid.bounds i hi).1
    have hd : e.index+d ≤ countFinal (X (i+1)) := by unfold d; omega
    exact ⟨hd,score_step (Xmono hi) (Xpos _) hd h2⟩

theorem partial_le_growth {B c : ℕ} (h : c ≤ B) :
    partialProduct B c ≤ growth B B := by
  rw [growth_diag]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  conv_rhs =>
    arg 1
    rw [hd]
  rw [Finset.prod_range_add]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg (fun _ _ => pow_nonneg (zero_le_one.trans (gain_ge _ _)) _))
    (Finset.one_le_prod (fun _ _ => one_le_pow₀ (gain_ge _ _)))

theorem conclude {x : State} (h : Sound x)
    (h1 : hi x.dat.u (W-1) ≤ X 213) (h2 : hi x.dat.u 212 ≤ x.g+1)
    (h3 : unitScore * (16 * (X W)^2 + 1) < (score x.dat W).val) :
    ¬ (type_of% @main) := by
  have hc := stable_counts h h1 h2
  obtain ⟨hi,hu⟩ := score_bound h hc W le_rfl
  have he := partial_le_growth (hi.trans (final_cnt_le _))
  have hl : (unitScore:ℚ) * (16*(X W:ℚ)^2+1) < (score x.dat W).val := by exact_mod_cast h3
  have hp : (0:ℚ) < unitScore := by norm_num [unitScore]
  exact growth_obstruction (X W) (le_trans (by decide : 4 ≤ X 0) (Xmono (Nat.zero_le _)))
    ((lt_of_mul_lt_mul_left (hl.trans_le hu) hp.le).trans_le he)

/-! Break the kernel computation at exact integer checkpoints. Only equality of
the full states transfers the invariant from one interval to the next. -/
def unpack (v : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i u => catD 144 i u (digit 48 v i)) (2*W)

def check (x y : State) : Bool :=
  x.dat.u == y.dat.u && x.dat.v == y.dat.v && x.dat.n == y.dat.n && x.g == y.g

theorem transfer {x y : State} (hx : Sound x) (n : ℕ) (h : check (it x n) y = true) :
    Sound y := by
  have eq {l r : State} (h : check l r = true) : l = r := by
    rcases l with ⟨g,n,v,u⟩
    rcases r with ⟨g',n',v',u'⟩
    simp [check] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
    rfl
  rw [← eq h]
  exact it_ok hx n
def pt1 : State := ⟨1,5500,0xd6c9d6bdd6a9d6a7d697d67bd677d661d657d653d64fd631d62fd61bd609d603d5f7d5edd5e9d5e1d5dfd5d9d5cdd5c7d5b7d5a3d59fd59bd575d573d56dd563d561d55fd553d549d51dd519d50fd50dd4fdd4fbd4f9d4e7d4e1d4d1d4c3d4b5d4afd4a3d49fd48fd481d47dd467d45fd43bd413d40fd40dd405d3f7d3efd3e1d3d1d3cdd3afd3a7d393d38dd387d383d381d379d35fd359d351d345d343d33dd333d325d319d301d2ffd2f1d2e7d2e3d2d9d2d7d2cbd2c5d2c3d2b1d2afd2a1d299d28dd26bd265d261d257d253d24bd22fd22dd223d21fd21bd217d201d1f3d1f1d1e9d1ddd1cbd1bfd1a3d19fd193d181d179d177d16bd15bd13bd139d133d121d11dd10dd103d0ffd0edd0ebd0dfd0d1d0c5d0a9d0a5d07bd073d05fd055d04fd04dd043d03fd03bd039d023d01dd01bd019d011cfffcffdcfebcfd3cfd1cfc3cfc1cfbfcfb7cfadcf9fcf95cf91cf81cf7dcf6dcf69cf5dcf5bcf4fcf4bcf49cf33cf19cf17cf09cf03ceedced3ced1cebfceb9ceb1ceabcea9ce9bce83ce7dce79ce75ce61ce5bce57ce4bce47ce27ce1fce0fce0bcdfdcdf1cdd5cdcfcdc9cdc3cdb5cdb1cda7cd7dcd67cd55cd37cd21cd17cd07ccf7cce9cce7ccdbcccfccc9ccb1ccabcc99cc8dcc81cc6bcc67cc61cc5dcc5bcc57cc4dcc09cc07cbffcbfdcbefcbe5cbdbcbcfcbbbcbb7cbb1cba7cb9dcb99cb93cb6bcb67cb61cb57cb4dcb41cb3fcb31cb1bcb07caffcae7cadfcac1cab9caafcaabca97ca8fca85ca7bca69ca5fca4fca4bca49ca3fca3bca35ca31ca27ca1fca1dca0bc9f9c9f7c9f5c9f1c9e7c9e5c9d3c9d1c9cfc9cdc9b5c99fc99dc997c98dc979c96dc955c94dc94bc947c945c939c933c929c925c913c905c8f3c8dfc8c5c8bbc8b9c8afc89bc899c897c893c885c87bc879c875c85dc853c84bc82dc82bc823c811c7fdc7d5c7d1c7c9c7c5c7bfc7bbc7b1c7a7c7a3c78dc785c783c77bc759c747c735c72bc717c711c707c6f9c6f7c6f5c6edc6e5c6e3c6d1c6cdc6bbc6a7c6a3c68bc67dc673c655c653c649c63fc631c623c61dc611c60fc60dc609c605c5fbc5f9c5ebc5dbc5cdc5c3c5b5c5b3c5a9c5a5c5a3c587c573c56dc563c54fc53dc53bc533c52bc529c50fc50dc4fbc4edc4ebc4e7c4dbc4d7c4b9c4abc495c493c48dc48bc489c479c469c459c455c447c439c42dc427c419c411c40fc409c3fdc3f3c3f1c3d5c3cdc3c9c3bbc3b9c39bc389c36bc369c361c34dc341c335c32fc32dc325c319c315c311c30bc307c2f9c2f1c2efc2edc2e7c2d9c2cbc2b1c28fc289c281c277c26fc26bc265c24dc249c247c239c21fc217c1f7c1e9c1e5c1e1c1cdc1c5c1c3c1afc1a5c1a3c19bc199c17fc177c159c157c149c12fc125c121c0ffc0ebc0e9c0dfc0d3c0cdc0cbc0abc0a5c097c08bc087c083c073c05fc051c04fc04bc047c041c021c019c013c00dbff7bfedbfe5bfe3bfd7bfd1bfc5bfb9bfafbfa1bf97bf95bf83bf81bf7fbf69bf61bf5fbf59bf57bf4dbf47bf45bf3dbf33bf27bf1dbf19bf11bf07beffbef7bedfbed3bec5beb5beb1beabbe8dbe7fbe73be6bbe67be57be51be3fbe37be15be11be0fbe0dbe0bbe05bdf9bde3bdbfbdbdbdadbd8fbd89bd83bd67bd65bd5dbd57bd39bd2bbd29bd09bd07bcf5bcf3bcedbce9bce3bce1bcd1bcbdbcafbc95bc91bc8fbc89bc71bc5fbc5dbc55bc4bbc49bc45bc37bc21bc1bbc0fbbf1bbefbbe5bbe1bbcbbbbfbba9bba5bb95bb8fbb85bb7dbb73bb5bbb53bb51bb41bb33bb21bb13bb0dbb01baf1bae5baddbad3babdbabbbab5baa1ba91ba8dba89ba7dba65ba63ba51ba37ba2fba27ba1fba0fba0bb9f1b9ebb9e7b9e3b9dfb9d5b9d3b9cfb9cdb9b1b9afb9a1b987b971b96fb96bb969b967b95fb95bb941b92fb92bb925b923b919b901b8e3b8d3b8c9b8bfb8b1b8a9b89db88bb881b87bb879b865b861b85db853b84fb845b83bb831b821b811b801b7efb7e9b7e3b7dfb7d1b7cdb7c1b7bbb7b3b7a3b79db785b76bb763b761b753b74fb727b725b70db709b6ffb6d3b6d1b6cbb6c1b6bfb6bdb6b3b6afb6adb6a1b699b691b679b65bb637b62db627b61fb60bb5ffb5efb5e1b5ddb5d9b5d1b5c7b5bfb5bdb5b3b5a1b591b589b587b581b561b55bb54db541b51fb519b511b509b507b505b4fbb4f3b4e7b4ddb4c9b4c1b4b9b4a3b491b48db47db471b461b45bb44bb449b43fb433b429b425b40fb407b3fdb3f9b3f7b3e5b3e3b3d1b3bfb3a9b39fb389b371b36bb367b365b361b359b347b343b339b327b325b321b31fb31bb30bb301b2fdb2f9b2f7b2edb2cbb2c7b2c3b2bbb2b9b29bb295b287b275b271b243b23fb23bb22fb22db22bb221b217b1fdb1f5b1e9b1e7b1d7b1d5b1adb1a3b19fb187b183b181b177b16fb169b165b15db155b145b141b131b123b10db0ffb0f5b0ddb0d3b0cfb0bbb0b5b0afb0abb09fb09db08db08bb07db079b075b059b04db037b033b029b01db019b00fb00baffdaff7afe9afe7afddafc9afa7afa5af97af8daf85af83af7faf6faf6baf5faf3faf39af37af2daf2baf1baf19af0baf03af01aefbaef9aee3aed5aecfaec7aec5aeb5ae9dae99ae93ae89ae6dae6bae67ae65ae63ae5dae5bae49ae39ae17ae13ae0dadffadf9ade1addfadd7adc7adb7adb3adadada9ada3ad9dad95ad7bad6dad67ad61ad41ad3bad35ad31ad2dad1dad0dad07acfdacfbacf9ace7ace5ace1acd5acd3acc9acc3acbfacb7acb5ac9bac97ac91ac85ac81ac73ac51ac4bac49ac47ac3bac35ac17ac0babf9abf7abdbabd7abd3abc9aba7ab9dab95ab91ab79ab69ab55ab47ab45ab43ab31ab27ab11ab09aaf3aaebaae7aadfaad9aacfaac3aaa5aa93aa85aa79aa67aa5faa5baa3faa33aa25aa1baa0fa9fba9f3a9f1a9e3a9dfa9c9a9c1a9b1a993a98fa97fa97ba979a977a971a95da959a953a939a931a929a925a91fa913a911a909a907a903a8f7a8e1a8dba8d1a8c1a8bda8a7a89fa887a87ba867a859a857a841a83fa835a82fa81ba811a80fa807a7fba7f1a7efa7e5a7dda7bda7b7a7b5a7afa7a5a79fa799a791a781a771a753a749a741a73da73ba729a71fa719a713a709a6fba6efa6e5a6dda6d7a6c7a6c5a6b5a6b3a697a691a681a677a665a659a63ba631a623a613a607a601a5f1a5e3a5e1a5dda5cfa5cda5b9a5afa5a5a5a3a599a593a591a58da55da555a553a551a547a543a541a539a529a521a50fa501a4fba4f9a4e5a4d9a4d1a4cba4bfa4b7a4a7a49da493a48fa47ba46da45ba457a451a44da447a445a43fa433a42fa42ba421a41ba3cfa3cda3c5a3c1a3b3a3afa39ba37ba36da36ba359a355a34ba331a32fa317a305a303a2fda2fba2dda2d5a2cba2bfa2b7a2ada2a1a299a297a28fa285a283a27da279a273a271a25fa25ba24ba245a221a21fa219a215a20fa1f7a1f1a1d7a1b3a1afa1aba1a5a193a165a15fa15ba157a14da143a13ba137a131a129a10fa109a0fda0f5a0f1a0eda0e1a0dfa0d5a0cda0bfa0b1a0ada0a5a097a08da089a07ba079a073a06ba05fa05ba043a041a03da033a023a015a00f9ffd9ff79fef9fe59fdd9fc99fc59fb79fb59fa99f939f8d9f6d9f639f5d9f599f3f9f2f9f1b9f0d9ef79ef39eeb9ee39edf9ecf9ec79ebb9e919e899e7d9e7b9e6d9e639e5d9e499e419e399e319e239e1d9e179e119e0f9e0d9dfd9dfb9de99de19ddd9dd19dc99dbf9db59dab9d9f9d919d8d9d8b9d599d539d4b9d479d419d3f9d359d2d9d2b9d219d179d0f9d0d9d099d019cf59cd79cc99ca99c979c8b9c879c7d9c799c6b9c579c4f9c3d9c339c299c1b9c139c079c019bfb9bf59bf39bdd9bd59bd39bcf9bcb9bc19bb59b9d9b9b9b979b8d9b7f9b6f9b619b539b419b399b359b339b1b9b059af39ae99ae79add9acf9ab79ab59aab9a8b9a859a819a7f9a5b9a539a499a3f9a3b9a399a319a2f9a279a1199ff99fd99f999ed99d199bd99b999b799b399ad999399919989997f9967995f9955994f99379935991b9917991198fd98f998ef98d398c998ad989f989998879885987d987b9869985b984998359823980d980397ff97f997f197eb97e797e597c797bd97b997ab97a7979f97979791976597599751974f974b9747973b9737971b971997159713970b970996f796f596e996e796cf96c396bb96ab969d969b969996939691968d9683967b966f966b9667965796539643963d962f962b9615960d960595f795f395e995d195bd95a995a795a395859583956f956595579545953b95339525950794fd94f994f794ef94eb94d594d194c794af94a994a5949394879481947b9473945d9457944d944994459435942d941b9417940d940793f993f193e793e593d793d593d393cb93c793c393bd93a99399938d93879385937b93699363935b93599327932393219315930f930d930592cd92c992bb92a9929792879283927992759263925b923b9233923192299227921b920791f791ed91e191d991d591b991b59197918f918d9185917b9173916f91699167914b91379133912d91219107910390f790f390f190e590cf90bb90b790ab908f9085908390799071906b90679065904990479025901f9015900b90038ff98ff38fef8fed8feb8fb38fa98f9f8f998f958f878f818f718f678f638f5f8f538f4b8f398f318f2b8f218f178f098f058efd8ef58ee78ed18ecd8ec78eb78ead8eab8ea38e958e918e878e7d8e5d8e4b8e498e458e418e318e218e158e058dff8df18de58dd38dd18dc78dbd8dab8da78d9f8d9d8d8b8d898d7d8d778d6b8d578d558d4d8d338d2f8d298d258d098d018ceb8cd78cd38cc38cb58caf8cab8ca58c7f8c718c698c658c518c4b8c478c3f8c2f8c2d8c238c158c058c018bf38be58bdf8bdd8bcf8bbd8bb58bb18ba98b938b758b6d8b678b658b5d8b538b3f8b338b318b2f8b0d8b078b018aff8afd8aef8adf8acf8ac18abb8aa78aa58a9d8a938a8b8a818a7f8a6d8a618a538a418a3f8a358a278a218a0f8a098a0789fd89f589e789c989c789c189b389a989a1899b89838969895f894f893f893d8935892d8927891d8919890f8905890388f988f588f188ed88e788dd88cd88c588b188af888b887d887988738869886188558851884f884b884588418831881d881b880f87ff87ed87e787cd87c387b987a587a3879b8793878987858783877f876b8767876587498743873f8739872f8725870586f386e986d186cf86c186bd86b186ad86a386998693868b867b866f865d865b8659864f86338625861b8609860185ff85eb85e185cd85c785b185ad85a985a78585857d855f8557854f8549853b852d852b8521851184ef84d784d384c984b984b784ab84a38497848d847b8471846d845d8451844b843d84378431842d840583f783ef83eb83e583e383dd83d783d183bf83b583a1839d838b83878379836f8359834583438341833b833783298327831f8315830b83078305830182ed82eb82e382cf82c982c182bf82bb82b982b782ad82ab82a78283827982718265825f824d82478235822d822b821b820d81fb81f781e381dd81db81cb81c781b781ad81a381a1819d8195818f818b818581838161815b8147813f81398129810b810980f580ed80e580e380e180d780d580b380a3809f8095808f807d807b8077806b8063804380418023801b801780037fff7fdd7fc77fbf7fb57fab7fa17f8f7f877f797f737f6f7f677f5b7f537f4b7f497f3f7f3d7f297f1f7f157efb7ef97ef77edb7ed77ec97eb97ea77ea57e957e837e817e597e557e4d7e477e457e2d7e277e257e237e1b7e0f7e097e077e057e017de37de17ddd7dc97dbf7db77db17da77da57da17d9d7d9b7d977d897d837d7d7d737d5b7d537d477d417d3d7d257d0d7d077cf77ced7ce77cdd7cd37cbd7cbb7ca37c937c897c857c837c777c597c4d7c3d7c297c1d7c1b7c177c137c097c037c017bf57beb7be57bd77bd57bc77bc57bc17bbd7bad7b9d7b997b877b817b7d7b717b6b7b677b577b317b217b177b077b057b037ae17add7ad17acb7ac97abd7aa37a917a717a697a677a637a597a537a517a417a297a217a1d7a177a0f79fb79f979f779dd79d179c979c379a9799f7997798779817979796b7969794f794b793b7927791b791378ff78fb78f578f378f178cb78c378bf78bb78a778a1788f787978697857785378417833782f782978257821781f78177805780177f377f177df77d577c977b777b577ad77a777a3779d7795778f7783776f775d7749774577437733772f7721771b770d770776f376db76d176c776c576bd76a776a376857681767d767b7673764d763f763176217613760375f575f375e575dd75db75d575c975c175bf75b975b375a9759f7595758d7585757d756d7565755f7551754f7545753f7535751d750974fb74ef74ed74e774e174dd74d974cf74c774b574b174a5749b748d747f746d7463745f74597437742f742d741d741b7419740b740573f373eb73df73d973cf73bf7399738773757371736f736773577353734b7347733d7339733773357321731972f772f372e572dd72db72d372cb72c172bd72bb72b572a772a3729f729d72997297728d72657263725772537251724d7243723372217211720171ff71f571ef71d771d571cb71c171bb71af71a57199718f717b717571637153714f7145713f713b7135711d711771117109710570f970ef70e570d770cd70c170b570a1709f7091707d7077706f706d706970517041703f7037701570036fff6ff56ff16fe36fd76fd16fcf6fbb6fa16f9d6f8b6f896f5f6f576f516f436f3d6f336f2d6f296f1f6f1d6f1b6f096eff6ef76ee16edd6ed56ed36eb76eb56ead6ea76e9d6e976e7b6e5d6e5b6e556e436e3f6e376e2b6e296e196e176e156e036df76ddb6dd36dc16dbb6db16dab6d9d6d956d8f6d8d6d896d7b6d6d6d6b6d576d496d396d1d6d136d116d016cfd6cf76cef6cc76cbd6cbb6cb76cb36ca96c9b6c956c896c816c676c616c5d6c556c4f6c4b6c3f6c376c316c2d6c216c176c0f6c0d6c036bf96beb6bdf6bc76bbf6bb76baf6bab6b8f6b7b6b776b696b676b5f6b5b6b476b3d6b376b336b276b176b096b016afb6af76aef6ae56ae16add6acf6ac76a956a876a7d6a776a756a6f6a6b6a576a556a476a3d6a316a2f6a2d6a136a116a096a0769f569e969e769d369cd69c969c569c169bb69b569a16991697f6975696b6969695d695769536951691b6915690d690b690568f968f368ef68e568d968cf68bb68b368ad68ab68a36897688f688d688b686f686d6865685d685968496835683168296817680b67fd67f567ef67e367d967cf67bd67b767af67a767a56793677f6775675d67556753673b6731672d67196717670f670766f566eb66e766e566db66cb66bf66956691668b667b6679666f666d66696655664f663b6633662d662766136605660365e765dd65db65d765d1659d658d65876583656b6569656565596555653d6539652d6523651d651565136509650564f764f364e164dd64cf64cd64c964c5649b64976493649164756473645d645b64536443644164396433641b640d640b640363f963f763e363d563d163a3639d638f638b63836381637b63796377636d634d633b632b6329631b63156313630162db62d962d562cf62cb62c762af62a7629962936289627b6271626162576245623b6235620d6209620361fb61f961f561ef61eb61df61d761d361cb61b361af61a961a36197618f617b616f616d61656159614f614b6149613b6137610d61056103610160f960f760f160ef60d960d360d160c560bf60b160ab60a5608d6079606f606b6059605160476039602960236015600f5ffb5fed5fe35fe15fdf5fd95fb95fb75fb55fad5fab5fa35f8d5f855f835f795f755f715f6f5f535f415f395f2d5f2b5f235f115f055efd5ef95eed5ee35edd5ec55ec15ebf5eb15ea95e955e8d5e755e715e6d5e6b5e575e515e4d5e455e395e335e1d5e135e0b5e035df75def5de35dd75dcf5dc15db35da75d855d775d755d6b5d695d675d5d5d4f5d4b5d495d435d355d2f5d275d255d235d1d5ceb5ce95cdd5cd15cbf5cab5ca35c9b5c8f5c8b5c835c815c775c735c6f5c6d5c635c535c415c3f5c2b5c295c275c215c155c0b5bff5beb5bc75bc55bbf5bbd5bb15baf5bab5ba75ba55ba15b915b6f5b5b5b4d5b435b3b5b315b235b135b075b055af35acf5ac95abf5ab75aaf5aab5a9b5a8d5a855a835a7b5a695a5f5a515a4d5a435a2f5a235a1f5a155a0b5a0159fb59ed59e559df59dd59c759bd59b559b159ab59a959a759995993598f598159755971595b593f5931592f592b591358fd58f958e558d958cf58c758bd58b358af58a958a55893588b5889586d585958555853584d584358355831582f582b5811580757ff57fb57ef57eb57df57c957c757b557a5579b5791577b575d57515745573d572d572b57295721571f571d57195713570156f956ef56ed56db56d356c756c556bb56b956b1568d56795673566b5663564f564756415633562f5627562556235613560b560955fb55f755f155e755e155cb55c555c355bb55af5591558f558d55875573556b5565554955475533552d552955255521551b550354fb54f154ef54ed54e754db54cb54c754bf54a15499548554815477546f545b544f544d543d5427541753f753ed53e953e553d953d753d153c753c153bd53a7539b538b53895377536b5361535d53595357534f5343533f53275325532353175309530352ff52fd52f552ef52eb52e152db52cb529f5283527d527952775267526552595251523d5237522b52275221521f520351ff51fb51ef51dd51d951c751bb51b551b1519f519751895187517d5165515f515b5155514d5137512d510f5107510550f150eb50e950e150df50cd50c350bf50b750af50ab509b5099508f508350695067505f5039502f50255021501f501550014fe34fdd4fdb4fd34fcb4fc94fc14fbb4f9f4f9d4f774f6b4f5d4f594f4f4f4d4f474f434f334f2b4f254f134f074ef94ef74eeb4ee34edf4ec74ec54eb94e9f4e9d4e954e8f4e8b4e7b4e6d4e694e614e4d4e494e414e3b4e354e274e094e034df34de74ddf4dcd4dbf4dbd4db54dad4da94da14d9b4d994d914d8b4d7d4d7b4d774d734d654d634d554d3b4d2d4d294d1f4d1d4d154d054d034cdb4cd14ccd4cc94cc74cc54cbd4cbb4cb54cb34ca54c934c874c814c774c694c654c614c434c294c1b4c0b4c094c074bf34bdd4bd94bd34bc94bc34bb14ba74ba34b9d4b9b4b974b854b834b7f4b7d4b6b4b5f4b574b4b4b474b3d4b394b2b4b254b214b114b074b054b014ae74ae54adf4ad14ab74aab4aa94aa14a9f4a8f4a8b4a894a794a754a634a594a474a434a3d4a1f4a134a0b49f949ef49eb49e549d549c349bd49bb49b349b149a5499b498549714961495949494941493f493b4937491d491949174907490548fd48f548e148df48db48d548c748bd48b548b348a148994891488748814859484f484748454841483d48354831482948234819480f480347f147e347e147c747bd47b547b147af47a5479d4793478d477d4773476947594751474f4745473d473b4729471f4719470f470946f746f146e746e346df46c346bb46b946b546a746a546a3469d469346754661464d463d462d4625461b46174615460345f945e545d545c545a945a3459945974593458f45894577456f4565455d455b4559454d45454533453145174513450344e944e144db44d944d144cd44c744b744a3449d4491447f447b446d44634461445f44554453444544414431442d4423441d4419440d43f943ef43e743e143db43d143c743b943af43ad43a3439f43954381437b4373436d4367434f434b4347433b4335431d431342f942f742e142cf42cd42bb42b1429f4297429542874279426d42634261425b42594257424f4243423d42394231421d4215420f420b41ff41fb41ed41eb41e141d941c541c341b141a14199418f417d416f4155414d413f4137412d412b411f41174115410d410340fd40e940d940d140c540b340a14093408b40814071406d40534049403d403940354029401f40093fff3ffd3ff33fef3fe33fdf3fd53fd13fcf3fcd3fcb3fbb3fa93f9d3f933f893f813f7b3f713f6b3f633f613f533f3f3f353f2d3f213f133f113eff3ef13eef3eeb3edb3ed33ecd3ec93ec33eb93eaf3ea33e993e973e733e6d3e5b3e593e3f3e3b3e353e313e2b3e293e233e193e173e033dfb3df53deb3de13dd93dcf3dbd3db53dab3da93d973d933d8b3d7f3d753d5f3d553d393d333d2f3d1f3d1d3d193d0b3cff3cfd3cf33ce13cd73ccf3ccd3cc13cbb3caf3c9d3c993c893c873c7f3c793c753c613c573c513c473c333c213c1b3c0b3c073bfd3be73be33bdb3bd33bbb3bb33bb13bad3ba93b8d3b7f3b793b6b3b673b613b5d3b513b3f3b353b2b3b1b3b173b073af73adb3acb3ac53ab13aad3aa93a9d3a953a913a893a7f3a7b3a733a693a593a573a553a4b3a493a413a393a1b3a133a0f3a0d3a0939ff39fd39f339f139df39dd39cb39b5399b3997398b398139773967395f39553951394f394b393f393d3929392739193915390d390b390538fb38e738e538e138db38d338d138cf38b938b538b138a738953893387f387938773873386f3865385738553847383b3837381f3815381337f537f137eb37df37d937d537cf37cb37bb378d3785377d377b37753767375737493747373d372f3725371b3711370f370b370736fb36f136ed36c536bb36b336b1368d368936853683367b3677366f366d366b365d36593651364d36393627361d361b3609360335f335eb35d535c735b735b335ad359b3591358b3589357d35773571355d3553354535393537353135273525351d3519350534f534f334e534db34cd34c934c134b734b534a534953491347934773465344f34453441343d343b342b34293413340d340b3409340133fb33f733ef33ed33eb33d933cd33c733c333b133a933a733a5339d339733933391338d33733361335b33573351331b33193315330b330532f532ed32e732d732d532cb32b932b532af3299328d3285326732653261325732513243323932353233322d32113205320331f331ef31e331df31cb31c931bf31b731ad31a131993195318f318931813179315b314f3143313f3139313131293127311b30f730eb30e330e130cf30c730c530b730b3308b308130773073306930673055304f304d304b30393031302d302b30273017301330112fd52fd12fcd2fcb2fc92fbf2fb92fb32fa12f972f952f8f2f8b2f792f712f6d2f692f632f5f2f592f512f4f2f412f332f2d2f212f192f0b2f092f012ef72ef12eef2eeb2edd2ed92ec52ec32ea92e952e8d2e892e812e6d2e552e472e3d2e392e2f2e2d2e292e272e1d2e192e132e092df52de32de12dd52dcd2dc92dc52dc12db12da52d912d8f2d892d872d792d6b2d652d5d2d552d4d2d432d332d2f2d2b2d252d152d0d2d052d012cf72ce92ce32cdd2cd92cd32cd12cbd2cb72cb52cb12ca32c9d2c952c8b2c832c652c5d2c532c3f2c352c2f2c2b2c252c1f2bff2bfd2bf52bef2bd12bc32bc12bb32ba92ba32b9f2b852b732b6b2b612b5d2b532b412b2d2b1d2b112af52af12aef2ae92adf2add2ad12acb2ac32ac12abf2abd2ab32aa12a972a8b2a872a7d2a732a6d2a692a5b2a532a492a452a3f2a292a232a212a0f2a0d29e729e329dd29d729cf29cd29bb29b329a1299d299b299529932991298b298129792973296d29632961294f294d29452941293d292f2927291d2915290528ff28fd28f528e728c528b128ad289d2891287d287b2873286b2869285b284b2847283f283d2829281b2807280327fd27f127ed27df27dd27cf27c527bb27b327a927a1279d27992795278527832779276d276b2763274527432731272f271f271b2711270326e926e126d926c726ad26a926a726a5269b269326892681267f2677266b26672663265f2653264f2641263f26392631262b26272613260f25fb25e725df25d125c925bf25b725ad25ab25a525a325a1258b257d257b2579256d2565255f255b254b2545252b251f251925172505250324ff24fb24e324db24d124cf24c924c7249f24972493248b2487248324812473246524592445243d243b24312423241b2411240f240923ff23e323dd23cd23cb23af23ab23a323992391238f2371236f23652361235d235b2351234b23412337232323192311230b22f922ef22e722e522df22d522c122bf22a9229f229d2297228f228d227b2279226b22592251224d22492247223f22292227221d22152211220b2203220121f921eb21d721cf21cb21bb21b921ad21a721a3219d219121872181217b216d216921552143213f211d211b2117210720ff20ef20eb20e720e120dd20db20d720cb20c920a3209f2097207b2079206f206320592055204f203b2035202d20232021200920051fff1ff91ff51fed1fe51fe31fdd1fdb1fd71fcf1fc31fbd1fbb1fb31f8b1f871f7d1f751f691f611f571f551f4b1f451f411f371f331f2f1f251f131f0f1f0b1f051f011efd1ef31eeb1ee91ecd1ecb1ebf1ebb1eb91eb71ea51e971e851e7f1e791e671e5b1e551e4b1e3d1e391e331e2b1e211e171e0d1e031ded1de91de51de31dd31dc11db71dab1d9f1d951d8b1d891d7f1d771d711d651d591d571d491d431d3b1d351d331d151d131d031d011cf51ce51cdf1ccb1cbb1cb11cad1ca91ca51c9d1c9b1c8b1c771c691c671c631c591c571c531c4d1c451c431c411c3b1c371c351c251c1d1c1b1c071bf51be51bdd1bcb1bc31bb91bb71bb51ba31b9f1b951b811b7d1b771b6d1b651b5d1b531b4b1b491b291b231b1d1b191b171b091af51af11ad91ad71ad11acd1ac31abd1abb1ab51aa91aa51a9d1a971a7f1a651a631a5b1a591a451a431a3b1a1f1a1d1a131a0519f519eb19e919df19dd19cf19cb19c919c119bb19af19a719a519a3197f197b1975197119551953193f19351933192f192919231917190f190518f918f718f318ef18d918d518c918c718c118b518a318a1189f189d18971893188f18831879184f1847183d1839182f18271825182118091807180317ff17e917db17d717d517c517c117b117a3179f179d17951789177f177d177b1775176d176717631759173f173717351727171717091705170316ff16fb16e916e116db16d716d116cd16c316bf16b916b716b516a916a51695168f1687168516731665165f16531651163d1633162d16271617160d160915ff15e315e115db15d915cf15c715c315b515b115a715a11593158d157f156d15611559154f1547154515311523151b15151507150114fd14f514cf14c114b714b114af14a714a514a1149b1499148f1487147b1479147514731471146b145f1451144d143f1433142d141f141b14191415140d140713e713df13d913d513cb13c513bb13ab13a11395138f138d1381137f13751371136f134f133f133b13391331132b1325131b13151307130112fd12f912e312df12d112cf12cd12c312bd12bb12b112af12a512a3129b12991293128712811277125d125912531245123b1225121d12191217120d11fd11f311dd11cd11cb11b511ab11a5119f119b11971191118d11851181117b117911731171116f114f1145113d11331121111f111d1119110110fb10f710f510e310dd10db10d910cd10bf10b310a91093108b1081107f10751073106d106b104b1041103b103910331025101910131011100910010ff70ff10fe90fe10fdf0fd50fd30fbb0fb10faf0f9b0f910f8f0f8d0f890f7b0f6b0f5b0f570f530f510f3f0f390f370f330f2d0f290f230f1f0f170f150f110f0b0f030efd0ee90edd0ed90ecb0ebf0ebb0eb70ead0ea10e950e930e8b0e890e770e750e6f0e630e610e5b0e530e390e2b0e210e1f0e1d0e170e150e0b0e030df70ded0deb0dcf0dc70db90db70daf0d9f0d9d0d910d8f0d810d7b0d770d730d710d690d5f0d490d430d3f0d390d270d230d1b0d190d090cf90cf10cef0ceb0ce10cdd0cd10cc90cc10cb90cb70ca90c9f0c8d0c8b0c830c7b0c790c6d0c690c670c590c530c470c410c310c2d0c190c0f0c0d0c090bff0bfb0bef0bed0beb0bdb0bd90bc70bc30bbb0bb30bab0ba10b9f0b9b0b970b950b910b650b5b0b550b510b410b3d0b3b0b370b2f0b270b1f0b1d0b190b150b010afd0af70af30aeb0ae90ae10ad70acf0ac90abf0ab50ab10aa10a8d0a890a7f0a790a710a670a530a4b0a410a370a330a2f0a250a1f0a170a0d0a050a0109fb09f109dd09db09d109cf09cb09c909bd09b509b109ad099909950993098d098509810979096b0965096109530951094d093f093b0935092b091f0913090b090908fd08f708f508ed08eb08d908d708d108cd08b308b108990895088b087f087d087b0875086d0869085f0857084f0837082d08250819081708130811080707ff07fb07f307f107e907e707dd07d107cb07c707bd07b907af07a90791078f07870785077d0773076f076d0767076507550753074907450737073507330731072d071d070d070b070506f506f106eb06dd06d906c906c706bb06b906b506af06a5069b068706770675066d0669065f065b0657064f064d0643063906310629061d060f060b060705fd05fb05ed05eb05dd05d905d305cb05c905c505b905b105a505a305970591058f0589057d0579056f0561055d05570551054b05470543053d0539052905250511050504fd04f904f104ef04e304db04d304cb04c904c504c104bd04ad04ab04a904a7049904950485047b04750471046d046b0467045704510449043d0439042f042b042704150413041103fd03f903f303e103db03d903d703d503cd03c503c303bb03b703b303b103ad03a3039b0395038f037d03770375036d0361035d0353034f034b03490337032f032d032b0325031b030d030902fb02f502f102eb02e502e102d502d302c902c702b702b302ab02a502a302a102990291028d028b027b027902770271026f025b0255024b02470241023b02350231022b022702210213020f020301f701f501f101e501e301db01d901d301cf01cd01c301bf01bb01af01a901a701a50197018d018b018701830181016f016b016501630151014f014d014501430141013b01370131012d011901130111010f010b010900ff00fb00ed00eb00e900e300d900d700d500d300c900c500b900b700b100af00a1009900970093008f008d00850083007f007b0071006b006900650061005f00570053004b00490041003f00390037002f002d002b00290023001f0019001700150011000d000b0007000500030001,unpack 0x1e0a3cb660c717da5bdba7541cde948eced816ee1814922e1bbe9c56ba6d160afac1647a1aa9df43297c1530a9151b02199fed193627145ecbc87f9d18a05a00637613950ef725c917aabe56bb7712d321fdc36216beb686a5511218b759d88f15dbe2de610b1165848a98d21501e76919ca10b941f309ef14306bc97d5f1013aabd4b7713671b15ca160f747cbefbd712a5a3b546320edb785eb0f411ebb73f0eb80e48607a76e511390a5a354a0dbafa4f4e75108d549f1af50d330d619d1c0fe85079ff310cb0636688e70f49bb0eb54f0c32c82e34e20eb1541d754e0bba098ed5e00e1edde8bc8a0b45f75097520d921d1c34500ad6631a482f0d0ad8b4939c0a6b205ec7dd0c88d9e872090a04044b2b9e0c0bec12037d09a0e5b595e30b93dc99b1de09419d0cb7c00b207ae18d8208e60447f6a90ab198318b96088df6d82fe00a4707a489910839519912bf09e09e160fbd07e7f2c30d64097e3210c9b10799b9ddc4e3091f9bbdad97074e87b3138c08c4b4d3cde907063e42899c086d5888cb5506c0c0b568de08196381e2ff067df353188107c8b3c592ae063dbb760b9e077b28adcbec05ffff8115930730a2dab22505c4a6d5296f06e90425dc81058b99c77ddf06a42f9617c00554c198141c06620953a2fb052008689cf90622769ce11a04ed5933b78605e55dbb7c4e04bc9fc487c605aaa5f9f5e7048dc8aea05c057237999ea10460c1463cca053bfbc8f2c104357798c85d0507dc9a5856040bda65b0b904d5c4fb378703e3d9177dd404a5a0ab6e5603bd63bd304304775c35188303986b03e049044ae4e4aa0a0374e0309c9d042028c158cd0352b51a866303f71685d1ed0331dc25274e03cf9d9938140312483afff003a9ae0867ea02f3ecc84c690385387f7fad02d6bdb5fcda03622e43a82d02baaf64e0250340812d1aa1029fb6a8fdd9032023a163de0285c8c51f680301088ddf85026cdb6684bc02e323626b750254e4a0c41d02c6680c4f4b023ddae9d27f02aacaf157fe0227b51633fa029040eb22ea02126a5550eb0276bf42993d01fdf22df0d3025e3bab983c01ea447ad7830246ac40c40d01d75967834c0230077f85b901c5296d0d04021a4444301f01b3ad4f259d020559c64c1d01a2de19328201f13f9508ef0192b51b861301dded93d18201832be8b47101cb5bf7025701743c5301c101b98340c1a20165e069eb1001a85c3df5fa01581277c6b70197e0035c41014accff7d18018807eab943013e0aba56f60178cd9029d60131c695e362016a2acf8aeb0125fbb1f006015c19c1fdbc011aa55e97d5014e94bb840f010fbf1a63fb01419648b39b010544907ef50135192c81de00fb3196faa20129185e250900f1822d26c1011d8f070a1300e83279f7e801127880df9e00df3eca7ea00107d053b42300d6a3906d8700fd923426d000ce5d60ae1700f3ba01ab3500c668f2040500ea43c4dd0d00bec31bbd0800e12bade5cd00b768d46ed000d86e12f1cd00b05730c0b200d0076eb4a600a98b6241ac00c7f45efd1a00a302b64a4b00c031a35645009cba94e8d100b8bc1bb6ce0096b07fd87400b190c73e0e0090e211837800aaacc2fc5b008b4cfc0e1200a40d48c8900085ef086b68009dafae21110080c6157bc6009791631795007bd01733350091aff147ec00770b15c86e008c08fad9cd0072752cecca00869a398ae7006e0c8b0a4e0081617dc4900069cf708b1d007c5cadb8de0065bc2f269c007789c489c60061d12936330072e6d17820005e0cd1107f006e71f71ab3005a6da86aee006a296a9dd10056f23fc1ad00660b73099400539935c537006216688fca00506136cd75005e48b3e10b004d48fc52b7005aa0cd87d0004a4f4c6b9000571d3d4ac5004772f950410053bc9994650044b2e0e1fa00507d86e16400420dec37d4004d5eb7343a003f830f2fc1004a5ee98e46003d114803c400477ce96e1b003ab79ee3380044b78e534e00387525909b00420dbb4644003648f7024a003f7e5e65de0034323707f5003d0870781000323011f24e003aaaf480df003041bc3fba003864f75aae002e66724a400036358f55f4002c9d77fb1c00341bdbd9a1002ae6187eb20032170508c300293fa5fd350030263b6bf30027a97955c0002e48b79d6b002622f1db92002c7db9f81d0024ab7515e4002ac48a4b3c0023426e836200291c778f720021e74f5e72002784d79f6f0020998e646e0025fd06f3d7001f58a79fa70024846860ba001e241c326500231a64d68d001cfb7224d30021be6b2544001bde34347200206fefc1ee001acbf1a59e001f2e6c8dd60019c43e1646001df960a1660018c6b153b3001cd05017a20017d2e7309e001bb2c3dc290016e87f5d62001aa0497bc10016071d421a00199872f59600152e67d95200189ad68f9c00145e098d530017a70eab4f001395b0159d0016bcb99d4a0012d50c56a00015db7985b000121bd24215001502f42a9d001169b8b903001432d2d34e0010be796e6b00136ac225c1001019d0cbd10012aa72051c000f7b7dd6300011f19570e7000ee34213e700113fe2670c000e50e174da00109511c4d1000dc422395d000ff0df2b36000d3cccdc5b000f5308e301000cbaabfcc4000ebb4fc26c000c3d8c488b000e297713c0000bc53c686d000d9d447cca000b518cec03000d167fe78c000ae2503762000c94f36b6d000a775a70c6000c186b37fd000a10816f3a000ba0b57fb30009ad9ca9df000b2da2640d00094e8527f7000abf03e27d0008f3157171000a54adc19500089b297fda0009ee757f470008469eb02c00098c3240770007f553b58200092dbcbfb10007a7288b480008d2ef3dba00075bfe68d900087ba572a2000713b7b579000827bc7e9d0006ce37fbfb0007d712dcc400068b63e06000078988551d00064b21147700073efdefaa00060d564d760006f755e7e10005d1eb39e40006b273a156000598c8787f0006703b9b9c000561d78e5300063093676200052d02de390005f3619bfa0004fa35a03b0005b88dcd390004c95bd95b00058000813600049a625372000549a3274500046d3695f7000515600ee9000441c6de6a0004e3225ece0004180219440004b2d60d0d0003efd7dbc200048467d6110003c9385c55000457c5362a0003a4146dad00042cdc612d0003805d77d40004039c3b7500035e0572880003dbf4535800033cfedff50003b5d4dab200031d3cc7710003912e9fe20002feb2afdb00036df307e80002e1549b0100034c14093d0002c517012800032b8425560002a9eecbe400030c3663a500028fd152380002ee1e4c53000276b4541f0002d12fe33700025e8df6770002b55fa2ff00024754bf4c00029aa27901000230ff9230000280edc00000021b85ac1e000268373ca1000206dea0b80002507518f60001f30256590002399de06e0001dfe90314000223a87ca50001cd8b2a0100020e8c30fe0001bbe197a10001fa4097c70001aae55fac0001e6bd9e5c00019a8fd9b40001d3fb825a00018ada9f070001c1f2ce2500017bbf87ee0001b09c564100016d38a98400019ff1363800015f4052d400018feacda2000151d10ad700018082be7f000144e58efc000171b2e90d00013878cfb9000163756af600012c85eff8000155c49bba0001210842110001489b0b45000115fb46a100013bf37f3f00010b5aaa6300012fc8f1330001012244cb000124168c3d0000f74e15f9000118d7abf40000edda45eb00010e07d91a0000e4c321a6000103a2c9390000dc051b1e0000f9a45c5e0000d39cc7470000f0089b420000cb86dc810000e6cbb5f10000c3c0317f0000ddea02760000bc45bc350000d55ffaca0000b51490420000cd2a3c0d0000ae29de360000c54584d00000a782f2440000bdaeb41f0000a11d33290000b662c75900009af620e00000af5eda760000950b54960000a8a025b200008f5a7e960000a223fcce000089e1661500009be7cdff0000849de818000095e9210100007f8df6ac0000902595d500007aaf97ed00008a9ae45300007600e59500008546daa8000071800bf0000080275cca00006d2b493300007b3a636400006900eccf0000767dfbc4000064ff5737000071f045b100006124f81c00006d8f740700005d704f1a00006959cb8f000059dfea730000654da1ce00005672665b000061695d0d000053266cfb00005dab734300004ffab56b00005a1269bc00004cee037c0000569cd432000049ff26f90000534954e20000472cfb90000050169aea0000447667be00004d03633a000041da5d9300004a0e766d00003f57d89c00004736a99800003cedded40000447add4900003a9b7fc1000041d9fd3d0000385fd43300003f52ff8c00003639fd8d00003ce4e4fb00003429262600003a8eb8040000322c80420000384f8c5a0000304345df000036267f4e00002e6cb92100003412b66d00002ca822d400003213600b00002af4d32300003027b2870000295220f400002e4eebd4000027bf697200002c8851bd0000263c105500002ad330d0000024c77ef40000292edce40000236124bd0000279ab03b000022087688000026160be4000020bceebc000024a0564900001f7e0c3600002338fc6c00001e4b536c000021df70e600001d244d6b000020932b6500001c08878c00001f53a95d00001af7940700001e206ccc000019f108aa00001cf8fce6000018f47fd700001bdce54f00001801977500001acbb65e00001717f18d000019c5048e00001637338d000018c868920000155f064c000017d57eff0000148f15f8000016ebe868000013c712230000160b490c00001306ad5400001533487f0000124d9ced0000146391db0000119b99540000139bd38a000010f05d94000012dbbf210000104ba76e00001223093700000fad374400001171694600000f14cfa8000010c6994700000e8235a000001022568300000df5309700000f84607e00000d6d8a0300000eec78f600000ceb0d2600000e5a647400000c6d87cb00000dcde9d200000bf4c9a000000d46d1b200000b80a3a700000cc4e75f00000b10e93300000c47f78d00000aa56ed800000bcfd19d00000a3e0b6d00000b5c464f000009da96d500000aed28750000097aeaba00000a824c6d0000091ee22d00000a1b8872000008c6599f000009b8b42e000008712edb00000959a8d70000081f4127000008fe4171000007d070d5000008a65a1a000007849f8000000851d06f0000073bb00f000008008365000006f58644000007b25321000006b2070500000767210200000671185d0000071ecfa900000632a133000006d9430c000005f689cb000006965f95000005bcba9b000006560b66000005851db0000006182d460000054f9d63000005dcad0f0000051c2545000005a37384000004eaa1790000056c6a55000004bafeef000005377be90000048d2b5100000504939c000004611501000004d39dbf00000436ab3b000004a486f20000040ddd7c000004773d08000003e69c320000044bae3e000003c0d82300000421c9a10000039c82fe000003f97edd000003798eaf000003d2be4e00000357edca000003ad78c1000003379360000003899fc200000318731b000003672542000002fa80f800000345fbd2000002ddb1680000032616aa000002c1f98e00000307694b000002a74ea3000002e9e7c40000028da674000002cd86b200000274f74a000002b23ac20000025d377200000297f9b4000002465e130000027eb90d000002306237000002666f370000021b3b9d0000024f12a600000206e21c000002389a18000001f34dcc00000222fd07000001e0775a0000020e330b000001ce577a000001fa33ef000001bce73c000001e6f815000001ac2006000001d478040000019bfb62000001c2ac7e0000018c7324000001b18e920000017d8144000001a117ca0000016f204a00000191418c000001614a7e0000018205c700000153faa7000001735e7b000001472bf600000165462b0000013ad90300000157b74f0000012efd570000014aaccb0000012394830000013e2163000001189a140000013210210000010e09db00000126747d00000103dfd10000011b4a15000000fa181b000001108c70000000f0aefa000001063763000000e7a0e1000000fc4705000000deea55000000f2b778000000d687fd000000e98503000000ce76c9000000e0ac14000000c6b370000000d8298d000000bf3b5d000000cff97d000000b80b2b000000c8193f000000b12086000000c085c7000000aa78ca000000b93bdd000000a41131000000b238d30000009de76c000000ab7a3400000097f959000000a4fcff0000009244600000009ebf1a0000008cc6af00000098bdc7000000877de300000092f70700000082683a0000008d683a0000007d8353000000880f8d00000078cdce00000082eadd0000007445d50000007df8200000006fe96e00000079357e0000006bb73200000074a13d00000067ad9400000070395200000063ca9d0000006bfc42000000600d5400000067e8270000005c73f100000063fbae00000058fd6000000060355600000055a81a0000005c93920000005273050000005914ed0000004f5ca200000055b85b0000004c643a000000527c6000000049885e0000004f5fbc00000046c8140000004c6157000000442250000000497ff20000004195d400000046ba620000003f2206000000440fd90000003cc5de000000417f1a0000003a80470000003f07220000003850a40000003ca72000000036361f0000003a5e32000000342f9d000000382b52000000323c96000000360da8000000305c6c0000003404b70000002e8e90000000320f700000002cd1a6000000302cf60000002b25610000002e5cc80000002989690000002c9e2600000027fcf60000002af063000000267f31000000295301000000250fc600000027c51100000023ae050000002646420000002259ce00000024d5cd00000021124c00000023736f0000001fd72e000000221e5f0000001ea78500000020d5b50000001d835f0000001f99db0000001c69fb0000001e69dd0000001b5b500000001d45690000001a56f70000001c2bf8000000195c6d0000001b1d31000000186b440000001a18980000001782b4000000191df200000016a2fd000000182cbe00000015cbb900000017448700000014fc780000001665090000001434f7000000158e1d00000013752000000014bf0c00000012bc4b00000013f7e1000000120a8c000000133835000000115f7b000000127fd300000010bada00000011ce6f000000101c020000001123c30000000f830e000000107f7c0000000eefda0000000fe15e0000000e622f0000000f493b0000000dd9d40000000eb6c40000000d568e0000000e29cd0000000cd8360000000da21b0000000c5ea00000000d1f830000000be99a0000000ca1f40000000b79180000000c291d0000000b0cd80000000bb4960000000aa46e0000000b449f0000000a40160000000ad8c500000009df6f0000000a70d200000009824b0000000a0d070000000928df00000009acc400000008d2a900000009504d000000087f9e00000008f715000000082f1300000008a17000000007e1c0000000084ec500000007973000000007ff5d000000074f7f00000007b2cd000000070a6300000007692a00000006c7e300000007223b0000000687df00000006ddd6000000064a20000000069c66000000060f10000000065d0900000005d5d300000006201f000000059ed000000005e5a8000000056a0400000005ad3b0000000537120000000576ac0000000505c500000005428f00000004d6bc00000005106100000004a96f00000004dfd9000000047d8b00000004b0e7000000045322000000048436000000042ac100000004591c0000000403d3000000042f6e00000003de3000000004072c00000003b9d000000003e09b0000000396f100000003bb9d00000003758200000003980300000003555800000003757f00000003361f00000003543700000003180c00000003341f00000002fb0300000003159800000002df7000000002f83100000002c4e200000002dc0300000002a8ee00000002c09c00000002904100000002a616000000027854000000028c7900000002613c0000000273b4000000024ae4000000025c610000000235e80000000245e90000000221a800000002302e000000020e17000000021b3000000001fb330000000206f300000001e8f700000001f36c00000001d75c00000001e08800000001c64b00000001ce4000000001b5d100000001bca100000001a5ec00000001ab8d00000001967b000000019b9600000001881b000000018c5a000000017a64000000017d98000000016d17000000016f510000000160420000000161950000000153e30000000154500000000147ed000000014780000000013c5d000000013b16000000013127000000012f16000000012650000000012386000000011bea0000000118500000000111c8000000010d7b0000000107fd00000001031200000000fe9600000000f90000000000f57a00000000ef3800000000ec9e00000000e5da00000000e42b00000000dca200000000dbcb00000000d41a00000000d41a00000000cc5700000000cc5700000000c4eb00000000c4eb00000000bda300000000bda300000000b6b900000000b6b900000000b00600000000b00600000000a9a000000000a9a000000000a36400000000a364000000009d66000000009d660000000097a70000000097a700000000921f00000000921f000000008cca000000008cca0000000087aa0000000087aa0000000082b20000000082b2000000007def000000007def0000000079520000000079520000000074e00000000074e00000000070ab0000000070ab000000006c88000000006c8800000000689a00000000689a0000000064cc0000000064cc00000000611a00000000611a000000005d8b000000005d8b000000005a28000000005a280000000056e60000000056e60000000053bd0000000053bd0000000050b80000000050b8000000004dc4000000004dc4000000004af3000000004af300000000483900000000483900000000459800000000459800000000430e00000000430e0000000040a60000000040a6000000003e4d000000003e4d000000003c0d000000003c0d0000000039dc0000000039dc0000000037ca0000000037ca0000000035c50000000035c50000000033cc0000000033cc0000000031ec0000000031ec00000000301d00000000301d000000002e68000000002e68000000002cb6000000002cb6000000002b16000000002b1600000000298c00000000298c00000000280b00000000280b00000000269b00000000269b00000000253b00000000253b0000000023dc0000000023dc000000002292000000002292000000002154000000002154000000002024000000002024000000001eff000000001eff000000001de5000000001de5000000001cc8000000001cc8000000001bc1000000001bc1000000001ac3000000001ac30000000019cc0000000019cc0000000018e00000000018e00000000017ff0000000017ff00000000171d00000000171d00000000164e00000000164e⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify1 : check (it init 1) pt1 = true := by decide +kernel
theorem sound1 : Sound pt1 := transfer init_ok 1 verify1

def pt6 : State := ⟨6,481,0xd59bd575d553d467d3efd319d299d05fd03fd039d01dcf17ceabce5bce0bcd21cbdbca8fca85c99dc893c823c7bfc6f7c6f5c623c61dc563c4abc3f3c3f1c307c1e1c0abc073c04fc013c00dbf47bf45bf07beb1be11bc89bc49bbe1bba5bb85bae5bab5baa1ba89b9b1b95bb901b8bfb88bb821b6c1b5c7b3fdb3a9b365b2f9b287b1a3b181b08baf7fae89ad7bad61ad41acd3abf7a9c1a80fa7f1a7e5a681a659a5cda541a39ba36da2d5a2bfa283a279a1b3a1afa157a0439fc99f1b9e6d9e499dd19db59d9f9c019b979acf987d97f197519747958394af94a5944d93d393c3930f928791979133912190f390ab90658f398ed18eb78e5d8da78d6b8c718bdd8a538a218a0789c1891d8903884b87a5877f85c785858557843d842d834583378265825f821b81a18183807b7f877f3f7e837e1b7e0f7da17d417ae17a917a677a6379fb799f78bf7869785377d5774976d175b3759f73cf735371cb713b70cd706970376fbb6f8b6d6d6d6b6c4f6c376c2d6c0d6b336a776957685d67f567ef673b6605658d653964e164736381632b626161f961a96197618f6149610560f1608d606f600f5fab5e4d5e0b5ce95cd15c6d5c295bc75b3b5abf5a8559bd5993586d5843571d562f552554cb5481534f533f52795237522b519f515550df50694f9f4ef74ec74e7b4d9b4d7b4cb54b9b4b2b4b254b054ab749f948fd48c74891480347af475146f146614577453344cd446143e743d1439f4395425940c540393f933f6b3f2d3eff3e2b3de13d753d553cff3c573bdb3b5d3aad394f390538953857378d3767370b36b13685366b35f33539343b342b33ef331b3179314f30f7308b30812f6d2f412f192ec52e472e3d2e292d8f2d2f2ce32c5d2c532bff2bef2b112a232995291528b1283f27ed27bb279926a52693251f24db24c923cd23ab238f22d522a9229f2247222721ad218720ff20a3207b20351f751f251ea51e4b1ded1cf51ce51ccb1c9d1c691bb71ab51a7f1a1f1a0519eb19dd19a7190518d9189317db17d7179d1789163d1593150714c114b114a51499147314191371136f12cd11ab117b114f1119109310810fe90f8f0f6b0f570f110e8b0e770d9f0d7b0d5f0d270d090ca90bff0bab0b510b190af70ae10ab10a410a370a1709c90999093f08cd0895086d081307e707bd07a9072d070506f506d9067705dd05c90597057d055d04e304d304c504ab046b041303db03b3036d034902f502f102ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0xe3003dbc4000a0e69abaa800da4803053e009acb669e6800d1e5ad5dc10094eba1f82900c9d5ec6a60008f4508cfc700c2166379630089cf49ba7800baa2573e03008494cef2ea00b377b1d8a8007f8d34739600ac93aec54d007ab68b283f00a5f375afed00760ef58efb009f946f0304007194a7e7eb0099742c3ea3006d446c9b3b00939036b7d300691575c539008de63ffd4a0065169db8560088740a665b0061415d98fd0083377000d4005d9164f22d007e2e608759005a0548138b007956dfd2f100569a0dc6e40074af054a68005351adbc6d007034fa5b6800502938ad2d006be6fcfc4c004d1f7672100067c36bb258004a333ea46e0063c8805955004763703984005ff4bd457f0044aef68269005c46a052e8004214c7562d0058bcd89de9003f93e2ae7d005555bb324f003d2b525c6c005210157216003ada2972db004eec46262e00389ce2833a004be5ad2328003677fdc7f10048fcd4fcf7003467eddea9004630987dc000326b31d26400437fe4780d003082794b4f0040e99c5e7e002eac4bdc4b003e6cc2ff8c002ce6b0a979003c089f7edd002b338e7a950039bbb5ec3e002990edfc7d0037856b45880027fd68e6d2003564de583a002679f700b0003359393a1f00250536bc04003161adb0e800239e990722002f7d75d9a00022421b2d1d002dabd360700020f64c43c8002bec0f92e0001fb7101821002a3d7a764b001e83effaeb00289f6af692001d5c74a16000271145249b001c402c9fd40025925eba67001b2eaa44c800242228b96b001a27866f410022c012832400192a5b2d0500216b9124560018366d4b1a0020242bd6fa00174af72450001ee947ee0f0016698d5b37001dba7762bf001590add59e001c97436f950014bf6976a7001b7f39d5da0013f6ae2548001a71ef62f30013352a4f7f00196ef4f8e200127b5d693c001875e836740011c899e2d70017866736cf00111c9b4fde0016a012b2260010771ff3900015c293012c000fd7e83b260014ed90a1ce000f3eb7f3810014213d8a4e000eab543d9100135c383f38000e1d84c64b00129ebf724f000d9513611b0011e888e847000d11cbd8840011394d55b2000c937c1df2001090c824d5000c19c4b8bb000feeb7621f000ba39ad604000f52de4bb9000b3325952b000ebcfa4a8d000ac6f176fe000e2cd3b5d4000a5ed522d6000da232203d0009fa272534000d1cdf5c950009997e3e02000c9ca7486700093c96b266000c215c8cd90008e36412ab000baac50a8c00088d908c64000b38b8b5ed00083afc2419000acb0887230007eb86fc94000a618afed500079f12c8590009fc16ddee00075582641800099a8472ff00070eb9d32400093cadbdc20006ca9e18f80008e26e11dd0006891543c600088ba156b600064a06616d00083827431a00060d40b1270007e7de8a500005d2df715a00079aa7d93e00059ab2a5790007506d9a96000564a5379e000709014fe3000530a26f2b0006c4501ea20004fe968222000682407f4c0004ce6e604e000642b6051100049fd7f44700060599491500047307611d0005cad291a400044823f1ee0005924ae74f00041e697bc700055c0a5f9a0003f6b789bb000527be50810003d08527810004f571ce250003abc3d1ee0004c513b9d60003886591530004968c20870003665cf4e1000469cb87d40003459cd53a00043ec08a870003260bd9b50004155a6179000307b9044e0003ed88f77d0002ea8b182b0003c73cccbe0002ce76eac70003a266fae50002b371d40500037ef91cac000299718f4500035ce53d110002806c4ad700033c1ea3140002685883c200031c9844f80002511f85a00002fe45ee9e00023ac11cce0002e11bcdc80002254d8c040002c50f2195000210a8eb080002aa1703720001fcaf68fa0002902318810001e99297780002772ca16a0001d72e1f2100025f29ef060001c57b059000024811acc00001b472a0b9000231dae6e10001a407257a00021c7d36540001944149df000207f0bba7000185137d920001f42be9d20001764c2cb10001e12808680001683f0fc80001ceddb56800015ab95fc10001bd45db9100014db600850001ac59a9940001413001c900019c128a7200013522b00100018c7310c8000129823c2000017d630c3a00011e59067500016ee5f72600011391b056000160f60a690001093bc3e70001538e25300000ff496227000146a8f5be0000f5b6c7e000013a41bf360000ec72b66e00012e532bd60000e39573cb000122d8e8e10000db098599000117ce84290000d2d3d7f400010d31015a0000caed29ad000102f9a1bf0000c352891b0000f925e8e40000bc0113980000efb1d0070000b4f6057f0000e699cfe80000ae2ebaf00000dddac6bf0000a7a8a4fd0000d57083b10000a1614e140000cd58362d00009b5274440000c58ebd4b00009581bc420000be11166a00008fd202a10000b6dc5daa00008a6fd4c50000afedca4e0000854167050000a942ac1d00008044c62b0000a2d877f800007b78153000009caca252000076d73e46000096bce66d00007265180e000091070bbf00006e17108d00008b889c67000069f905250000863f9f9200006602871d0000812a0ad700006232196200007c48b89600005e864cde00007794132700005afdc0f10000730d20e00000579721fa00006eb2bdd30000544ef1cc00006a821ed10000512878f20000667a3a5100004e203b9800006299af0d00004b35189500005edea40400004863339100005b47d974000045af1f4e000057d3ee1e00004314fa57000054818e5900004092803a0000514f72c100003e2962f100004e3c5f2c00003bd7640000004b47291300003994367a0000486eac130000376aa5ae000045b1c8d9000035594cf10000430f8e830000335bc67300004086d4490000317153dd00003e16b40d00002f993daa00003bbe3d3400002dd18f8d0000397c8fad00002c1c2f0600003750c05b00002a7730240000353a0180000028e1f2450000333785f10000275bddcd0000314888b8000025e2dc9200002f6c4bcf00002478b45600002da267ab0000231cda1b00002be98ac5000021ce02df00002a415ffc0000208bb0fe000028aa327e00001f556c0800002721807a00001e2ac026000025a7ac4f00001d0b3e3e0000243c236f00001bf67aed000022de5e7200001aea47bc0000218ddd4a000019e9dfbb0000204a0bf7000018f2543a00001f127e0000001804be9400001de6bce40000171ce4de00001cc64e8500001640d5fc00001bb0c8dd0000156cfe4b00001aa5c1b80000149fbdf4000019a4d364000013db7676000018ad9bb70000131e833b000017bfbc76000012689c21000016dadab0000011b9802e000015fe9f3200001110ec7b0000152abf9d0000106ea2bd0000145ef19100000fd266300000139abbb100000f3bfdca000012ddeee600000eab312b0000122843bd00000e1f5d6c0000117973f900000d983bdb000010d1422700000d17141f0000102f65da00000c9abcaa00000f93a5d800000c22bf7900000efdc5bd00000baf823b00000e6d8db900000b40118600000de317c300000ad5454e00000d5d897700000a6e739c00000cdd04cc00000a0b761500000c6158f0000009aac5c100000bea56e20000094f104a00000b77d1b9000008f6c46100000b099ddb000008a1c1fd00000a9f96890000084fe96700000a3988e600000800dade000009d753d9000007b4fe7e00000978d23e0000076bf45e0000091debd400000724f091000008c667f3000006e14155000008722d5d000006a01663000008212004000006610c8d000007d31ec800000624a54c000007880c4a000005ea7c7d0000073fce0a000005b27d3a000006fa47d60000057c9257000006b75f7f00000548a81b00000676fba800000516ab970000063903ba000004e68a52000005fd60c1000004b80a31000005c3fbd20000048b6bf80000058cbf5e00000460760f000005579939000004365952000005248dd20000040e8aac000004f34f43000003e83605000004c3ea76000003c30416000004964e7d0000039f4f790000046a6e6f0000037d1a6e000004402d8d0000035c2a5d0000041783010000033c72af000003f05f740000031de828000003cab41d000003007f29000003a6723d000002e42d37000003838d22000002c8ced700000361f76a000002ae8cf400000341a42b00000295320a0000032287610000027cd93700000304955c000002656732000002e7c2dd0000024ed34c000002cc0648000002391579000002b1528c000002242549000002979f200000020fb6980000027ee2f9000001fc4e05000002671349000001e94f620000025027e6000001d7522a0000023a1855000001c5ff3900000224df12000001b5402c000002107a6f000001a52f8b000001fccd1700000195ab60000001e9dbf600000186c57d000001d7a0a6000001786c43000001c613f60000016a9aee000001b52f4d0000015d4c1b000001a4ec92000001507afe0000019545740000014423170000018634e8000001382f5200000177b4110000012cbcdf00000169bdfc000001219e2c0000015c4d480000011700c00000014f5d020000010cbd2400000142e87b00000102e4b900000136eb13000000f961a00000012b605f000000f03ff00000012043f6000000e74d6200000115933e000000ded5ff0000010b46d9000000d6ae53000001015d20000000ced398000000f7d20a000000c7431e000000eea218000000bff9d2000000e5c9ed000000b8eac9000000dd464f000000b22876000000d518fd000000aba5e9000000cd348e000000a54b54000000c59b510000009f3cbd000000be4a81000000996c2f000000b73f7200000093d26a000000b077890000008e6d44000000a9f051000000893aea000000a3a7550000008439730000009d9a2f0000007f670100000097c6c40000007ac1e2000000922b8a0000007648990000008cc4f600000071de4c0000008791ab0000006db83900000082902200000069b8ff0000007dbe2b00000065d7b0000000791a4200000062229200000074a24f0000005e878d0000007054b00000005b16fb0000006c301700000057c6bd0000006832d00000005495bf000000645b8a00000051827e00000060a8c90000004e8c0f0000005d1b200000004bb18e00000059ad2d00000048f1c4000000565fc700000046472d0000005331ce00000043b7ad0000005021f6000000413f880000004d2f960000003ee1940000004a58db0000003c99a8000000479cee0000003a670e00000044fb0e000000383913000000427211000000362f9700000040010d0000003438ee0000003da72b0000003254970000003b638c00000030820700000039357c0000002ec08e000000371c120000002d0ab70000003516690000002b67950000003323f000000029d5bd0000003143e20000002852890000002f759f00000026dd660000002db8700000002575ee0000002c0bac000000241b990000002a6fee00000022cde600000028e2190000002188cb00000027630c00000020530700000025f2170000001f2882000000248ec60000001e07b500000023389b0000001cecce00000021eeee0000001bde9b00000020b1840000001add810000001f7fae00000019e5e90000001e592000000018f7210000001d3d9b0000001811260000001c2c540000001733870000001b2536000000165dec0000001a27d60000001590190000001933ac00000014c76e0000001848a100000014079300000017661a000000134e61000000168be6000000129ba400000015b9c100000011f08000000014ef5a000000114bcf000000142cab00000010ad040000001370d50000001013ef00000012bbd10000000f8082000000120d8e0000000eef310000001165970000000e664e00000010c3c50000000de1c00000001027f50000000d62850000000f91e60000000ce5d10000000f012f0000000c6fc20000000e75f70000000bfd100000000defac0000000b8f7e0000000d6e3e0000000b25d70000000cf1be0000000ac0100000000c79c70000000a5ddd0000000c063c00000009ff3b0000000b96ad00000009a38b0000000b2b5c000000094bc70000000ac3e400000008f6530000000a604700000008a4990000000a00860000000853f900000009a3fa000000080695000000094ae100000007bd9b00000008f50000000007771600000008a23200000007333d00000008528500000006f1640000000805a100000006b25000000007bbb000000006757f000000077443000000063a8f000000072f8b00000006021100000006ed5900000005cb8100000006ad830000000596a100000006700b0000000563400000000634b800000005326d00000005fb9f00000005033f00000005c49800000004d5dd000000058f9900000004a8f7000000055c76000000047ee8000000052b4c00000004561200000004fbc2000000042ed400000004ce0c00000004091e00000004a1ed00000003e4b900000004776a00000003c156000000044e5f000000039f520000000426ef000000037e340000000400da000000035edb00000003dc2b00000003407700000003b8df00000003231e0000000396ba0000000306f80000000375e800000002ebc400000003563300000002d1960000000337ae00000002b81b000000031a3c000000029ee300000002fde700000002875400000002e2980000000270ab00000002c848000000025a9200000002aee0000000024567000000029666000000023131000000027eb1000000021da60000000267f8000000020ad500000002520300000001f879000000023cf100000001e6ad00000002288800000001d5d50000000214e500000001c5800000000201d200000001b5b800000001ef9f00000001a67800000001de0600000001973f00000001ccf500000001892e00000001bc89000000017ba200000001acbf000000016e8b000000019d920000000161c4000000018edc0000000155840000000180cc0000000149a100000001731e000000013e380000000165f700000001334a0000000159310000000128c1000000014ce6000000011e6400000001411a0000000114930000000135bf000000010b2c000000012ac40000000101d700000001203100000000f8c900000001160100000000f03a000000010c3400000000e80500000001029800000000e01100000000f96f00000000d84d00000000f09e00000000d10500000000e80100000000c9ce00000000dfc300000000c2fe00000000d7c700000000bc3f00000000d02500000000b5d700000000c8c700000000afa600000000c1c100000000a9b200000000baed00000000a3e900000000b45f000000009e3500000000adea0000000098e200000000a7c10000000093a800000000a1df000000008e86000000009c220000000089ba00000000969700000000850d000000009147000000008091000000008c2a000000007c4400000000873c00000000782000000000828100000000741f000000007de3000000007026000000007980000000006c4e000000007538000000006889000000007119000000006510000000006d030000000061ab00000000693d000000005e6200000000659a000000005b3e00000000620c000000005835000000005e9e000000005532000000005b5200000000524600000000582a000000004f83000000005508000000004cdc00000000520b000000004a48000000004f270000000047b6000000004c620000000045530000000049a80000000043060000000047040000000040c1000000004499000000003ea7000000004238000000003c8d000000003fe7000000003a8e000000003dba0000000038a1000000003b940000000036bd00000000398a0000000034ea00000000378500000000333300000000359a00000000316c0000000033be000000002fc50000000031f8000000002e40000000003037000000002cbb000000002e90000000002b33000000002cee0000000029cf000000002b520000000028700000000029dc00000000272200000000286a0000000025b400000000270100000000247c00000000259e0000000023430000000024490000000022140000000023030000000020f30000000021d4000000001fe80000000020b3000000001edf000000001f9a000000001de2000000001e85000000001cdb000000001d7c000000001bf3000000001c7e000000001b05000000001b81000000001a24000000001a8b00000000194b0000000019a70000000018750000000018c50000000017a60000000017e30000000016e700000000171e00000000162600000000165400000000157b00000000159a0000000014cd0000000014e000000000142a00000000142e0000000013870000000013800000000012e30000000012d400000000123f00000000122a0000000011b60000000011870000000011240000000010f500000000109900000000105d000000001011000000000fcd000000000f8c000000000f43000000000f12000000000eb5000000000e93000000000e3b000000000e1d000000000db3000000000da8000000000d36000000000d36000000000cd0000000000cd0000000000c5b000000000c5b000000000bf9000000000bf9000000000b97000000000b97000000000b37000000000b37000000000ade000000000ade000000000a80000000000a80000000000a2e000000000a2e0000000009d70000000009d70000000009860000000009860000000009390000000009390000000008eb0000000008eb0000000008a10000000008a100000000085f00000000085f0000000008120000000008120000000007d50000000007d50000000007980000000007980000000007590000000007590000000007210000000007210000000006e30000000006e30000000006af0000000006af00000000067200000000067200000000063c00000000063c0000000006100000000006100000000005dc0000000005dc0000000005b10000000005b100000000057d00000000057d00000000055700000000055700000000052d00000000052d0000000005010000000005010000000004d90000000004d90000000004b00000000004b000000000048b00000000048b00000000046b00000000046b0000000004480000000004480000000004290000000004290000000004070000000004070000000003e40000000003e40000000003c70000000003c70000000003a80000000003a800000000038c00000000038c00000000037100000000037100000000035800000000035800000000033d00000000033d00000000032000000000032000000000030d00000000030d0000000002f20000000002f20000000002dd0000000002dd0000000002c30000000002c30000000002b30000000002b300000000029e00000000029e00000000028800000000028800000000027400000000027400000000026000000000026000000000025200000000025200000000023f00000000023f00000000022c00000000022c00000000021e00000000021e00000000020f00000000020f0000000001fc0000000001fc0000000001f40000000001f4⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify6 : check (it pt1 5) pt6 = true := by decide +kernel
theorem sound6 : Sound pt6 := transfer sound1 5 verify6

def pt20 : State := ⟨20,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x1e5496a6610014c81011d2001d2baaf7230013ff683659001c0e1ff14600133e2e11b6001afb85cf060012842a23e80019f38cf6450011d0a2488c0018f5950ead001124ae6cad00180157d4c300107f3a096800171677e880000fe00651d3001634950492000f46cc2eb200155b577ca8000eb366538300148a6de8f8000e254030100013c182b697000d9b705aa9001300494a44000d17c183e40012467690b1000c9978dc6f001193c04ad8000c1fe763f30010e7e1777f000baafae3b800104296e8ba000b3a433989000fa3a003e5000acddb7e02000f0abe8795000a65a7ca17000e77b7171b000a016d7602000dea527e910009a0f4933a000d62542d4600094413067f000cdf89d8f30008eaadb903000c61c0a516000894c14344000be8cbafc200084212d327000b74728c8c0007f2830306000b048ca99f0007a5ee369e000a992719ca00075be6a721000a31a4054f000714f8b2200009ce1652c60006d0b5f00500096e5706dc00068efd121700091241dcf400064fced75f0008b9b111530006130a046f00086482c9440005d8658b2a0008129f46970005a0212fa60007c3d31700000569e1c1860007780a6e80000535ae1eb200072f26eb4300050387da7e0006e90c786c0004d34970340006a59fbb910004a4c42e51000664c671ad000477a3e36a00062667664c00044caab1550005ea6a5bc10004234fb6430005b0b7c3930003fb80d587000579393e860003d532837e000543da360d0003b05548c800051083e5a100038cd1b1f30004df2362c200036ab0c55e0004afa576d2000349d4be93000481f7adf200032a2da69200045609fba100030b9daa9700042bc7c2df0002ee59ed5f000403227df70002d22a35bf0003dc0a3dbb0002b6fb9b800003b66ff01100029cdd68bf0003924533cd000283b7b10d00036f7b56a800026b911c4400034e0567fd000254466ad700032dd6001300023de8ba4200030ee0c1b900022860b47a0002f119c7e9000213a8591e0002d4758ad10001ffb8d5cf0002b8fae5bb0001ec8683a800029e7a59dc0001da0a4225000284fc8b210001c84555a300026c776be10001b7292fc2000254e192810001a6b3e59900023e31d4c1000196d6c2920002285f6ce10001876d3e2a000213624405000178c168640001ff31733100016aa468c60001ebc592ce00015d0df2720001d917199a00014fe642ad0001c71ed3b3000143483aaa0001b5d5bc9f00013722ee910001a535da2b00012b79f37a00019537560e000120423bec000185d4e4c100011578121700017708391a00010b140e15000168cbe0cc00010114763400015b1a39820000f773ec4600014dedf0700000ee31e3660001414201ec0000e54795c20001351189ad0000dcb4235600012957aebc0000d47225da00011e1028d40000cc7c238c0001133676360000c4d61afa000108c66a5e0000bd7a345b0000febd293c0000b664fa8c0000f51474a20000af918e020000ebc9c8b40000a8ff9ab10000e2d9ba270000a2adf2a20000da407c6900009c8fe6ee0000d1faea8d000096adafbc0000ca05dbe40000910cc80b0000c25e370800008b91c2100000bb05241e0000865b65410000b3ef6f3b00008155eeab0000ad1ea53e00007c8107a10000a6907b9a000077db28450000a041c44d00007361548200009a305de600006f12587d00009459f30700006aeb117500008ebc47f1000066edc5ee00008955346600006316bacc00008422a8e200005f647cb400007f229b8800005bd2980000007a5323bf00005865f640000075b260ba00005518aff90000713e9e76000051ec7cb400006cf61ba500004edc8780000068d734d700004be980c3000064e052e1000049153e590000611006170000465b082500005d6519db000043b83b91000059dd5cfb00004132162500005677e30600003ec4127a0000533361ce00003c6d660e0000500e97ac00003a2d58c500004d08506400003801d85600004a1f6f77000035ec142400004752def5000033e98c8a000044a15387000031f4055c00004209e85200003017cfca00003f8ba03a00002e4d334c00003d2587c400002c9407a600003ad6b05a00002aeb87aa0000389e395e00002952e1440000367c7eae000027c8852b0000346e365d0000264d40f200003273dc0b000024df43500000308ca8380000238065c700002eb7ea9c0000222e4ac400002cf4ea3b000020e921f600002b43049100001fae46fc000029a17f7f00001e80e4350000280fc6b200001d5dfb2c0000268d408600001c4672e100002519867300001b392c6a000023b3ae7300001a366df20000225b656d0000193cea890000211018e10000184d1d6b00001fd1533100001766401700001e9ea86700001687d79800001d7785b9000015b1a72e00001c5b8ab8000014e3056700001b4a4b000000141c825000001a435e230000135a82fe00001946600e000012a2d11900001852f0da000011f1e5cf00001768b28f000011478e06000016874d15000010a370a8000015ae68be000010051c1e000014ddb5f700000f6d2ba400001414e85700000ed9b28100001353aa0e00000e4cb9cb00001299b70500000dc52bd4000011e6c8c000000d42a8d10000113afdfd00000cc4e9eb000010954cb400000c4bbc0a00000ff5d7e900000bd7202200000f5c7a6800000b66ae1000000ec8d18600000afab64100000e3ab9aa00000a92b78b00000db2034d00000a2e943e00000d2e6de4000009cdc0d700000cafce0400000970e69200000c35f3f2000009177cfa00000bc0b0ec000008c141b000000b4fd9160000086e509500000ae340cb0000081e7ab100000a7abfaf000007d0b3d600000a162e1d000007864a25000009b565100000073f1f4d000009584354000006fa7b64000008fea0af000006b88af1000008a85e0f00000679065b000008555aa70000063baf6800000805774d00000600cb63000007b893f8000005c816600000076e952000000591760e000007275e8a0000055cd31a000006e2d58e0000052a034c000006a0e03d000004f92f3300000661705e000004ca30770000062457d30000049cf381000005e98b240000047163f1000005b114c0000004477aef0000057a9c5d0000041f1163000005462fa7000003f8361e00000513badc000003d2c9d0000004e32b36000003ae82ce000004b46f310000038bd1290000048772e90000036a4b4f0000045c27610000034a1e95000004327c060000032ab1580000040a60280000030ce343000003e3c5aa000002f02f37000003be9dd3000002d45c780000039adabf000002b99ee7000003786ee10000029ffa72000003574d6c00000287475c0000033769d80000026f789a00000318b8260000025891cc000002fb2e5400000242810f000002dec1fe0000022d465d000002c3628c00000218cf39000002a9098d000002051b530000028fad27000001f210300000027743aa000001dfabe30000025fc4e4000001ce1660000002492668000001bd27120000023360ae000001acb5f20000021e6b7c0000019d01720000020a3ec30000018dca99000001f6debe0000017f3275000001e42cb700000171274b000001d22d9d00000163a43e000001c0dab1000001566f97000001b02d9700000149e4e1000001a020010000013dd1b600000190abd9000001322ed300000181cc3e00000126fd22000001737a1a0000011c2b8d00000165b0db00000111c57a000001586b5f00000107c2860000014ba689000000fdfb4d0000013f5a11000000f4b35c0000013382bf000000ebbfd8000001281cb6000000e319160000011d2356000000dacf97000001129297000000d2d3d10000010866c6000000cb1fc3000000fe9bf4000000c3b770000000f52ec1000000bc92a3000000ec1b52000000b5b309000000e35e73000000af11a6000000daf4d7000000a8a8e9000000d2db98000000a2831a000000cb0f790000009c90c1000000c38e0200000096c204000000bc57e2000000914385000000b562420000008bfa6c000000aeaee400000086d896000000a83b5c00000081e894000000a206230000007d2f8e0000009c0aee00000078a1370000009648a6000000743f2f00000090bd330000007004510000008b667c0000006bf140000000864263000000680524000000814f5c0000006437580000007c8b4300000060928200000077f4810000005d0d8900000073896b00000059adb90000006f4832000000566c960000006b2f6d0000005349c3000000673dde00000050452e0000006371630000004d5bb30000005fc8fd0000004a83d70000005c435b00000047cfe300000058df02000000452b94000000559ae700000042a8b50000005275cd000000403f860000004f6ed90000003de9320000004c85d00000003baa1100000049b6b3000000397fe1000000470229000000376c1e00000044675b000000356ad900000041e51b000000337d460000003f7a91000000319ffe0000003d27110000002fd5140000003ae96b0000002e1a6100000038c11e0000002c6d8b00000036ad1e0000002ad39400000034accc00000029442100000032bf4300000027c7a000000030e4170000002655730000002f1a4700000024f4400000002d6180000000239e210000002bb8ed00000022561c0000002a200d00000021138b00000028966b0000001fe2b3000000271b0a0000001ebc4700000025ada30000001da140000000244db70000001c90e100000022fadb0000001b8a4300000021b4590000001a8b050000002079e50000001996b20000001f4bdc00000018ab430000001e27df00000017c5680000001d0eee00000016ea450000001c002f00000016177d0000001afb76000000154c5f0000001a00350000001488c9000000190e4e00000013cca700000018251f00000013175f0000001744c7000000126895000000166c5f00000011bf9c000000159c09000000111d0700000014d35a000000107be30000001412040000000fe5080000001357be0000000f538500000012a43b0000000ec5e500000011f7680000000e3ebc0000001150d80000000dbb9400000010b0560000000d3e310000001015c40000000cc59e0000000f80d80000000c512e0000000ef1670000000be0b20000000e67200000000b743f0000000de2370000000b0b790000000d61e90000000aa6990000000ce64f0000000a44e40000000c6f1b00000009e70d0000000bfc56000000098cab0000000b8dba00000009360b0000000b233a00000008e23f0000000abc890000000891d20000000a599f0000000841a300000009fa5200000007f66a000000099e7d00000007ae2f0000000945e800000007681e00000008f08d00000007250d000000089e7000000006e443000000084f3a00000006a52b0000000802cb00000006690100000007b94b000000062f0a00000007726200000005f72c000000072e1e00000005c13a00000006ec53000000058d0400000006acc9000000055ab7000000066fe1000000052a900000000634d800000004fb3300000005fc1900000004ce6400000005c55300000004a32500000005908b000000047937000000055db600000004503d000000052caf0000000428fb00000004fd780000000403ae00000004cfef00000003df4300000004a40b00000003bca50000000479c2000000039b0b0000000450e5000000037a9d0000000429b7000000035b710000000403ca000000033d8200000003df4e00000003204000000003bc0c000000030425000000039a2300000002e91a00000003797700000002cebb0000000359e000000002b5bf000000033b6e000000029d91000000031e310000000286260000000301f6000000026fad00000002e6b7000000025a0f00000002cc5e0000000244bc00000002b31d000000023090000000029aae000000021d11000000028325000000020a6c000000026c6900000001f7e600000002568800000001e67300000002417000000001d586000000022d0e00000001c55100000002198500000001b5a900000002068b00000001a69b00000001f44600000001980b00000001e2b0000000018a1100000001d1b5000000017c6300000001c15d000000016f5600000001b18e0000000162ab00000001a25000000001567d0000000193a6000000014a71000000018590000000013ee20000000177de000000013410000000016ab5000000012997000000015e00000000011f670000000151cd000000011587000000014601000000010c2b000000013a9c0000000102fb000000012f9400000000fa2800000001250000000000f1ad000000011ac000000000e9730000000110f100000000e18d00000001076700000000d9cd00000000fe3000000000d26100000000f55000000000cb3000000000eccd00000000c46b00000000e49000000000bd8e00000000dc8700000000b73900000000d4d300000000b10a00000000cd7f00000000ab1200000000c66000000000a55000000000bf6b000000009fc900000000b8d2000000009a6f00000000b26e00000000953800000000ac2f00000000902300000000a646000000008b5c00000000a0820000000086c1000000009afe0000000082340000000095a3000000007dd70000000090740000000079b6000000008b830000000075ae0000000086c60000000071b300000000821f000000006dc6000000007d9a000000006a260000000079610000000066a500000000753700000000632500000000712a000000005fe2000000006d49000000005cb60000000069860000000059a10000000065f60000000056b90000000062700000000053d8000000005f0f000000005115000000005bdb000000004e6e0000000058bc000000004be30000000055b70000000049670000000052cc0000000046fd000000005008000000004496000000004d4f000000004260000000004ab6000000004030000000004827000000003e280000000045c9000000003c21000000004366000000003a2b000000004129000000003848000000003ef000000000366b000000003ce50000000034c0000000003ad300000000330f0000000038dd00000000315e0000000036e6000000002fca000000003524000000002e54000000003360000000002cce0000000031ae000000002b580000000030080000000029fc000000002e800000000028a8000000002cf0000000002759000000002b6c000000002622000000002a090000000024e80000000028a80000000023bf00000000274e0000000022a600000000260c0000000021850000000024c000000000207300000000238f000000001f72000000002270000000001e7700000000214a000000001d84000000002034000000001c92000000001f29000000001baf000000001e29000000001ad8000000001d240000000019f9000000001c37000000001929000000001b4b000000001860000000001a6c0000000017ac00000000198f0000000016e70000000018bf00000000163c0000000017f70000000015960000000017330000000014e000000000166f00000000143e0000000015c000000000139700000000150a00000000130800000000145c0000000012700000000013bb0000000011eb00000000131b00000000115100000000127f0000000010e20000000011f6000000001050000000001153000000000fd30000000010e2000000000f5900000000104a000000000eea000000000fc8000000000e78000000000f4a000000000e0d000000000ed0000000000d9e000000000e62000000000d3a000000000df1000000000cd7000000000d7a000000000c78000000000d1a000000000c1b000000000cb0000000000bc3000000000c54000000000b6c000000000bf0000000000b12000000000b90000000000ac5000000000b3b000000000a73000000000ae2000000000a25000000000a890000000009d6000000000a4000000000099c0000000009e900000000094c0000000009a90000000009090000000009530000000008c700000000090f00000000088c0000000008c800000000085100000000088b0000000008090000000008450000000007d10000000008010000000007a20000000007cb0000000007620000000007960000000007330000000007570000000007030000000007260000000006d50000000006f30000000006a30000000006c300000000067400000000068f00000000064600000000066200000000061d0000000006320000000005ee0000000006020000000005cc0000000005da0000000005a20000000005b000000000057a00000000058300000000055500000000055a00000000052b00000000053600000000050b0000000005120000000004e50000000004e90000000004cb0000000004cc0000000004ad0000000004a900000000048900000000048900000000046d00000000046b00000000045200000000044600000000043800000000042a00000000041600000000040d0000000003fb0000000003ea0000000003e00000000003d20000000003c30000000003ae0000000003a600000000039600000000039200000000037d00000000037c0000000003640000000003640000000003500000000003500000000003370000000003370000000003220000000003220000000003110000000003110000000002fa0000000002fa0000000002e80000000002e80000000002d60000000002d60000000002c20000000002c20000000002ae0000000002ae00000000029f00000000029f00000000028b00000000028b00000000027d00000000027d00000000026c00000000026c00000000026000000000026000000000025100000000025100000000024400000000024400000000023a00000000023a00000000022d00000000022d0000000002200000000002200000000002110000000002110000000002050000000002050000000001f90000000001f90000000001e80000000001e80000000001df0000000001df0000000001d10000000001d10000000001c80000000001c80000000001c10000000001c10000000001b40000000001b40000000001a90000000001a900000000019f00000000019f00000000019700000000019700000000018c00000000018c00000000018400000000018400000000017d00000000017d00000000017300000000017300000000016b00000000016b00000000016000000000016000000000015600000000015600000000014f00000000014f00000000014500000000014500000000013e00000000013e00000000013800000000013800000000013100000000013100000000012e00000000012e00000000012900000000012900000000012500000000012500000000011e00000000011e00000000011a00000000011a0000000001150000000001150000000001110000000001110000000001090000000001090000000001050000000001050000000001010000000001010000000000f70000000000f70000000000f60000000000f60000000000ee0000000000ee0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify20 : check (it pt6 14) pt20 = true := by decide +kernel
theorem sound20 : Sound pt20 := transfer sound6 14 verify20

def pt40 : State := ⟨40,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0xc9584d9b900087f06b3fc000c1a908b2700082d32b86e000ba45030810007de61e569000b3295ba4c000792802218000ac540579f00074941ccaf000a5c0dcd530007031e20910009f6e110fb0006bf9a14ca00099593a64d00067ea42a43000937fdc6150006401f7b1a0008ddfb43e4000603f5ed170008876a80840005c9f1eee30008342828d1000591b2fe6b0007e4149ad800055bf1350e00079710d011000528631f7b00074cfe27590004f6c0cca5000705c01ce80004c70401170006c13aee7b000498fa7c6600067f53e94800046cb3b0cd00063ff15ad3000442224b1b000602fabfff000419300c0f0005c85948320003f1c42f2400058ff3ed670003cbd1ae9e000559b5e9ee0003a74c15b40005258a3b730003842ddfcf0004f35e4eed000362636ec80004c31ad555000341df21e0000494af0dbc000322904a160004682073980003044e08ad00043d2d9ba50002e74f7d6b000413de6ac40002cb6653600003ec22c6b70002b085c7790003c5ebafc4000296b033220003a129897200027dd5a4dd00037dce5465000265d8d8cc00035bd0409200024ed22cdf00033b1a03df0002389ff06400031ba371de0002234438850002fd5ff4f900020ebd67900002e043f03c0001fafffd880002c444165d0001e7f5f9d50002a9558ac50001d57cfa3700028f6ddee40001c3e573d0000276830c970001b2f75b5800025e8b54850001a2aa1c6a0002477d7485000192fb3e0d00023150e63c000183e268ac00021bfc3fc8000175567c7500020777ac310001675c596d0001f3bb3680000159e672070001e0bf3d8500014cee9e880001ce7d1c430001406832e00001bcec4866000134694e9d0001ac06c08d000128dc41bf00019bc5ebc000011db75e8b00018c238b2900011303279c00017d19aca2000108b4280e00016ea238ce0000fecd388d000160b7d4720000f53fff9f00015354ef3a0000ec142888000146746d580000e33f820b00013a1160c10000dac040f700012e2702fa0000d2927904000122b833420000cab27e0e000117b134500000c31d37c500010d15a1fa0000bbd2b05f000102e1516e0000b4cd252f0000f9105ca50000ae0afeae0000ef9ef7760000a787cba00000e6897e4f0000a133d8ec0000ddcc983100009b2dea0d0000d56492ea0000956280de0000cd4e5dab00008fce5b760000c586d8b800008a66baa00000be0b06a20000853849020000b6d7ff570000803b19240000afeb48a100007b70bef60000a941a274000076d50ef00000a2d8d87700007265b88600009cae4f4300006e20c228000096bfc48d00006a04c7b40000910ae2360000660fb66200008b8d727500006241496c00008645611f00005e96808e00008130a63300005b0fc8cd00007c4d3f53000057aa27c000007799648e00005463ffee0000731338100000513ec20700006eb8fdcb00004e379bf500006a8986ca00004b4d7c76000066823a400000487e9c48000062a20d98000045ca6c7900005ee7958600004330ad4f00005b513e0a000040abf5cb000057ddb91000003e4003630000548bb6b400003beecb9500005159ed8a000039ad0e9300004e48d9ed000037877d9200004b53d14400003575ceb50000487b7a67000033785620000045bee1ba0000318dff170000431cb4b100002fb5f0f600004094112900002def8c1700003e23feaa00002c39647100003bcb8f5400002a94463900003989de03000028ff25db0000375e0f42000027790ac4000035474a4f00002600332300003344c3fc00002496b74500003155b4450000233a225900002f79660a000021eb351900002daf1ea2000020a7b57c00002bf62f4700001f70474900002a4deefa00001e453cbb000028b5c4b800001d2502af0000272d2fd800001c0e8731000025b3470200001b03e25b00002447a80200001a03203a000022e9c9760000190bd62a00002199257d0000181e079b000020553c2000001738ac4500001f1d96990000165c21d500001df1c14a00001587973500001cd1323c000014b86df500001bbb8a8a000013f3acb600001ab0606b00001336204c000019af4eab0000127fccfe000018b7f1cf000011d04208000017c9eca90000112735e9000016e565c7000010842c6700001608fd7b00000fe75b5300001534e7ab00000f5007d500001468d16200000ebee0ed000013a4710400000e3300d1000012e779a600000dac81f100001231a7b500000d2a2b8900001182ad5500000cad71c1000010da4d1900000c350ac800001038468300000bc15ae900000f9c6f5000000b51d41c00000f06658700000ae6b76800000e7606d200000a7f562c00000deb15d100000a1becf900000d65619b000009bc517800000ce4bd5f000009602ecb00000c68eb8e00000907701300000bf1c432000008b1cdad00000b7f19e30000085f84fd00000b10c13a0000080f160100000aa6905a000007c2ecd500000a405f4e000007799083000009de06c200000732eccc0000097f622b000006eedbd5000009244cd4000006ad29fb000008cca5880000066e1cc4000008784c4d00000630daeb000008271d86000005f65a56000007d8fc81000005be17ef0000078dcbfe00000587edd20000074598e200000553b91e000006fff3ea00000521622a000006bceb89000004f0f25e0000067c70b2000004c23c9c0000063e59c00000049561a60000060297d10000046a2c39000005c91788000004408f9600000591bd7f000004184e780000055c776f000003f1b2ef0000052931d4000003cc7ce4000004f7d8d8000003a8a10c000004c85a640000038623260000049aa3d700000364ee720000046ea4b30000034494fa000004444c0b000003259e2a0000041b89e200000307fc60000003f45025000002eb6c8e000003ce8e06000002cff56d000003aa368e000002b583df000003873bfe0000029bf8e00000036591390000028371ec0000034529110000026bd14200000325f7cf0000025508f500000307f1980000023f1886000002eb0b4900000229ed00000002cf3a44000002159319000002b4786e00000201fd0f0000029ab22c000001ef1df500000281e330000001dcf30b0000026a0fa8000001cb77ac000002531276000001ba9a080000023cf13a000001aa63ca00000227a40a0000019ac6080000021322a30000018ba1d7000001ff66390000017d2262000001ec65fc0000016f2116000001da1b8f00000161b2dd000001c8808000000154929e000001b78d80000001482057000001a73ca50000013c20b30000019787bc00000130800b0000018869110000012553db00000179daee0000011a99340000016bd7da00000110466b0000015e5a9d0000010650f9000001515e35000000fcbd1600000144de79000000f380e500000138d71a000000ea9d190000012d40d0000000e20bd900000122193f000000d9cd99000001175bf4000000d1d4e60000010d053f000000ca20cf000001031187000000c2c397000000f97c55000000bbabde000000f04284000000b4c74e000000e760a2000000ae32da000000ded367000000a7d28c000000d69c64000000a1b41c000000ceaf140000009bcf0c000000c70d1000000096244c000000bfb3b80000009099db000000b8a05c0000008b5785000000b1d05a00000086465b000000ab4148000000816435000000a4f0ae0000007cb1370000009edc2a00000078263e00000099014100000073c7c2000000935e0a0000006f93850000008df13d0000006b773b00000088b77800000067908400000083af0c00000063cd2f0000007ed68a00000060299c0000007a2c0f0000005cae1a00000075adbd0000005952e3000000715a0e00000056154f0000006d2f7b00000052f7f3000000692c8d0000004ff5dd000000654f930000004d10d400000061973e0000004a46930000005e023200000047936e0000005a8f2400000044fc14000000573cc1000000427adb000000540a0e00000040084a00000050f7370000003db7780000004dffbe0000003b7d460000004b24410000003953500000004863f5000000373e8b00000045bdfb00000035402d0000004330940000003353b600000040bb47000000317a7e0000003e5d5b0000002fb0ec0000003c15df0000002df81600000039e3a90000002c501b00000037c6650000002ab4e000000035bd09000000292ac000000033c6f000000027ae1f00000031e3660000002641190000003011ab00000024e0c30000002e5113000000238d4f0000002ca12000000022465e0000002b0106000000210aae0000002970140000001fd6af00000027ee260000001eb19e000000267a2f0000001d935e0000002514030000001c831b00000023bb0f0000001b7dcc000000226ed20000001a8093000000212f67000000198cb10000001ffafb00000018a2150000001ed1d700000017c05d0000001db3c900000016e67d0000001ca01d0000001615100000001b967a000000154a5b0000001a96ad0000001487c800000019a04a00000013cbd800000018b2da0000001315c600000017ce1000000012679f00000016f1d200000011bdf7000000161d9c000000111c4e00000015510b000000107ea7000000148bee0000000fe89800000013ce220000000f56f40000001317460000000ecb260000001267040000000e420e00000011bd5d0000000dc0400000001119d00000000d42fe000000107c330000000cca720000000fe4610000000c568b0000000f52340000000be6780000000ec52a0000000b79b50000000e3d5e0000000b116b0000000dbac50000000aaced0000000d3c890000000a4ab40000000cc31800000009ed510000000c4e0500000009935c0000000bdd23000000093cb20000000b704900000008e91b0000000b079e00000008989c0000000aa284000000084b1a0000000a415b00000008005400000009e38e00000007b7d000000009892300000007726500000009320f000000072d6200000008de2500000006ecb2000000088d4800000006ae52000000083f2e0000000671c600000007f4120000000637a200000007ab8300000005ff6d0000000765ce00000005c98d00000007227100000005958f00000006e19900000005639b00000006a3240000000533450000000666e500000005049a000000062cef00000004d7be00000005f4f600000004ac4f00000005bef7000000048235000000058afd0000000459de0000000558d20000000432f1000000052866000000040da800000004f9e300000003e99000000004cce600000003c71200000004a19500000003a4790000000477e90000000383fe000000044fa80000000364e10000000428c30000000346b000000004034a0000000329a700000003df37000000030da600000003bc7200000002f255000000039ac400000002d86e000000037a8300000002bf46000000035b3c00000002a725000000033d21000000028fcd00000003203300000002792000000003042500000002635400000002e950000000024e8200000002cf35000000023a0100000002b63500000002269d000000029dfd0000000213e700000002868d0000000201af00000002701800000001efdd000000025a6c00000001dee200000002456500000001ce9f00000002313200000001bea2000000021dcb00000001af84000000020b0500000001a0e200000001f8d10000000192bd00000001e75300000001850f00000001d68000000001781000000001c625000000016b5900000001b66b000000015ef700000001a7450000000153260000000198a50000000147a3000000018a85000000013ca2000000017ceb000000013219000000016fd60000000127e100000001634c000000011e0a000000015705000000011481000000014b36000000010b38000000013fec00000001025d0000000134eb00000000f9ae000000012a5b00000000f18800000001201500000000e95500000001163d00000000e1a2000000010cb700000000da1f00000001038f00000000d2d800000000fab000000000cbf500000000f20f00000000c54500000000e9c600000000beca00000000e1be00000000b89900000000da0600000000b28a00000000d28900000000acb300000000cb6300000000a70f00000000c47100000000a1a000000000bdb9000000009c3700000000b75c00000000970e00000000b12c00000000923a00000000ab31000000008d8100000000a570000000008900000000009fe5000000008485000000009a8400000000804d00000000955f000000007c18000000009068000000007824000000008b9e00000000744a0000000086f300000000708d000000008292000000006cea000000007e360000000069570000000079f90000000065fa0000000075fb0000000062ad00000000721a000000005f8a000000006e4a000000005c69000000006aa000000000598e0000000067150000000056b00000000063ba0000000053e9000000006073000000005153000000005d44000000004ec8000000005a44000000004c4b0000000057540000000049ee0000000054700000000047950000000051bd00000000455b000000004f1b000000004346000000004c90000000004125000000004a1e000000003f250000000047b1000000003d3f00000000456e000000003b580000000043480000000039810000000041200000000037b1000000003f06000000003606000000003d13000000003469000000003b220000000032d300000000394300000000314f000000003773000000002fd50000000035bd000000002e66000000003418000000002d1900000000327b000000002bc30000000030ed000000002a6d000000002f6900000000292d000000002dff0000000027fd000000002c990000000026d3000000002b3f0000000025b40000000029f30000000024850000000028a700000000237000000000276c00000000225c00000000263400000000215b0000000025210000000020650000000023f4000000001f6b0000000022da000000001e800000000021c7000000001d9b0000000020c6000000001cc7000000001fbe000000001bf1000000001ecb000000001b23000000001dde000000001a5e000000001cf90000000019a0000000001c170000000018e4000000001b46000000001826000000001a7b0000000017800000000019ba0000000016d90000000018f800000000163600000000182d0000000015930000000017830000000014f50000000016d900000000146200000000162e0000000013dc00000000158d0000000013490000000014df0000000012be00000000144b0000000012460000000013be0000000011be00000000132e00000000114a0000000012a70000000010cd00000000122100000000105e00000000119a000000000ff1000000001115000000000f820000000010a0000000000f17000000001029000000000eb9000000000fb8000000000e61000000000f48000000000dfd000000000eed000000000da6000000000e85000000000d51000000000e24000000000cf6000000000dbe000000000ca3000000000d67000000000c48000000000d0d000000000bf8000000000cb4000000000ba5000000000c5f000000000b58000000000c00000000000b06000000000bab000000000acc000000000b5d000000000a80000000000b07000000000a38000000000acc0000000009f3000000000a7d0000000009b6000000000a320000000009780000000009e80000000009420000000009a600000000090700000000096d0000000008d10000000009320000000008980000000008f30000000008650000000008be0000000008320000000008830000000008010000000008520000000007d50000000008190000000007a60000000007e60000000007830000000007bb00000000075900000000079200000000072d00000000076400000000070100000000073a0000000006e00000000007080000000006b20000000006e40000000006890000000006b600000000066300000000068d0000000006430000000006630000000006200000000006420000000005ee0000000006170000000005cb0000000005e80000000005ae0000000005c60000000005880000000005a700000000056c00000000058200000000054900000000056200000000052800000000053e00000000050300000000051a0000000004e20000000004f30000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify40 : check (it pt20 20) pt40 = true := by decide +kernel
theorem sound40 : Sound pt40 := transfer sound20 20 verify40

def pt60 : State := ⟨60,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x829417b92000574b0e95c0007d99b42ef00054038031e00078d00297d00050daae1600007435267350004dd02bcd70006fc7cca640004ae09d77a0006b85477740004810f243f000676c6aa47000455c0d7ea000637ba7ff700042c1732890005fb163d4d000403fb7b900005c0c280a40003dd63d85d000588a98cab0003b82ad38e000552b4875500039415fad300051ecefc1500037198ae550004ece4d9d40003508561740004bce2503b000330ad1aec00048eb4ee340003120a7b190004624ac0c60002f47f9f030004379281420002d814fa9600040e7b90300002bcc2b40e0003e6f611b40002a27a705c0003c0f3450c0002892cdf2400039c62f969000270d1ca5d00037937bf0200025960079000035763fd2d000242d4c375000336dbb03800022d22ce7a0003178fc2f1000218424d660002f9755ce50002042709700002dc90141f0001f0b995160002c0b5817a0001de1bb7a60002a5eac8e10001cc2f3eb700028c257ff20001baecdd5c0002735bf0ef0001aa548b5000025b8400e500019a5e5a0100024494a1cb00018af5abc200022e877a8800017c2a97740002194ebff400016de85704000204e52a500001602fab340001f1429361000152fff1260001de5f769400014650d9160001cc3482c400013a155fda0001babaafda00012e3653640001a9eb3db3000122e84312000199bfaed7000118063fa400018a31b27700010d8c68ef00017b3b4adb00010377eef300016cd6f3270000f9c3fc9500015efe92260000f06a7307000151ad15ae0000e76dd389000144dd55c40000dec6bab50001388a62960000d67029c300012cafeeb30000ce62337800012148714a0000c6ab9e1f0001165006ed0000bf3e1a9f00010bc26a230000b813a7e50001019b8e1a0000b1313aca0000f7d79a2b0000aa901c1b0000ee729ac10000a43156c90000e56918e600009e0c5bd30000dcb778db00009825f0ca0000d45a6b9700009277ca6b0000cc4ebfe800008d0055120000c4915d82000087bd59360000bd2423e8000082abf07e0000b5fa424800007dcae9490000af1612ed00007919ac000000a874e1e700007494a6660000a21428ac0000703b223700009bf170ba00006c0a0de80000960a5eda000067f76c480000905cc7d700006416c42200008ae645970000605bd369000085a4dbf800005cc463790000809684ae00005949468300007bb94edc000055f335d00000770b58ad000052bce3260000728b071400004fa7275100006e363de500004caf81f300006a0b8fea000049d4229c000066094c16000047142d420000622dfbc50000446e7f2500005e781aad000041e1d6de00005ae63a2900003f6e17aa00005777017d00003d114266000054291eba00003acb93ce000050fb44b70000389b4bca00004dec4b450000367f239c00004afafcda0000347827b4000048263987000032847c1c0000456d3cad000030a3a611000042ce56ce00002ed447f300004048db5800002d16239900003ddbde3700002b68f71000003b865960000029c940cd00003947744d000028397f8b0000371e54d8000026baea730000350a2535000025465b6e0000330b372e000023e3fe6c0000311e81bb0000228e583300002f44721700002145bf2700002d7c6a120000200978ba00002bc58e0900001ed8ee2a00002a1f4aef00001db3b13900002888ff8500001c990c7600002702119f00001b89600100002589ec9600001a83f6eb000024200177000019883c02000022c3c3e00000189500b100002174aff5000017abada00000203243a1000016caa30800001efc098d000015f271c100001dd1884100001521a39400001cb24e2b000014588e3100001b9deddf000013977b9600001a9403ca000012dd6111000019943c9500001229874f0000189e00610000117d4428000017b10fb6000010d776d8000016cd10e700001037c35e000015f1ad6900000f9e26900000151e91df00000f09fd3500001453712800000e7b782d00001390004d00000df2212c000012d3e59900000d6c40870000121ee34100000ced1b6b00001170b4b900000c72a072000010c9182500000bfcc58a00001027ccd400000b8b4b1500000f8c963b00000b1e04e400000ef78dcb00000ab4984200000e67ce5200000a4f321b00000ddd79a6000009ed5db900000d585a080000098f81ed00000cd83fca000009350e0600000c5cf8a0000008de125500000be658a400000889c1ca00000b742d53000008390be800000b064e93000007eb2bb000000a9c92cd000007a053c000000a36de2f000007582864000009d4f13e00000712d72200000976b56b000006cff3910000091c02e50000068f9697000008c4b9ec00000651b31600000870bd5a00000616125d0000081fe514000005dc9f60000007d21711000005a52f180000078736010000056fe69a0000073f25490000053bd0f6000006f9ca1a0000050a79a3000006b70a05000004daf8ee00000676cbd8000004ad369900000638f78100000481215e000005fd754e000004568ef7000005c42f970000042db42c0000058d11580000040601bc0000055803d2000003e0178500000524f3d8000003bba395000004f3ced10000039888cc000004c49d0900000376b2530000049715ad000003560f3c0000046b42b800000336a5f30000044119d6000003185bf4000004188036000002fb479b000003f16c26000002df418b000003cbd0f3000002c443d3000003a79cd0000002aa280500000384c3c5000002911c4200000363394e00000278f5b900000342f01600000261b34c00000323dcc50000024b537400000305f32000000235c6da000002e9282100000220c89a000002cd71070000020cae57000002b2c370000001f970fa0000029915fa000001e6e7a5000002805db4000001d5129700000268925c000001c3e85c00000251aadd000001b350f20000023b9eb0000001a362dd00000226651e00000194093400000211f6bb000001853d10000001fe4bcb00000176fda9000001eb5cb1000001693c33000001d923040000015c0375000001c79a540000014f47ef000001b6b63900000143036e000001a673af0000013734d700000196d5780000012bd81100000187c36700000120e15200000179410700000116560e0000016b494a0000010c2e300000015dd6e40000010254cc00000150e532000000f8e726000001446eb6000000efcb2a000001386eec000000e70e9e0000012ce223000000de846e00000121c2f2000000d66a05000001170df8000000ce9adf0000010cbf2d000000c7099e00000102d260000000bfc405000000f9445b000000b8c80d000000f01144000000b20ed7000000e735c2000000ab91dd000000deaea1000000a554fe000000d679180000009f5156000000ce92610000009986e3000000c6f5c300000093f22f000000bfa18c0000008e92f3000000b892f0000000896040000000b1c785000000845b12000000ab3cf40000007f8e63000000a4f0640000007aeee00000009edf8d00000076702000000099086d0000007225260000009368a80000006dfd680000008e017a00000069ffc700000088caaa0000006627f200000083c5180000006275bc0000007eef1d0000005ed82f0000007a47030000005b690f00000075cb22000000581ab40000007179c400000054eacb0000006d51a100000051da030000006950970000004ee2790000006575580000004c07b700000061bead00000049493b0000005e2bb50000004699ce0000005aba41000000440d8e0000005769180000004198050000005437820000003f37180000005124060000003cf0320000004e2d950000003abed60000004b531c00000038a0460000004893af0000003696e600000045ee2a000000349ef000000043619d00000032ba1200000040ed3d00000030e6de0000003e8ff80000002f22a50000003c49040000002d70c20000003a17a20000002bcce500000037fafc0000002a32a300000035f35300000028aec400000033fd8300000027396f000000321a2300000025cee80000003048d20000002472000000002e88ad0000002323b60000002cd8a600000021e1680000002b389900000020ab8400000029a7da0000001f7fea0000002825e40000001e5f0a00000026b1ba0000001d490f000000254bab0000001c3b7f00000023f2880000001b398400000022a60a0000001a400f0000002165cd0000001950870000002031320000001869730000001f0809000000178af30000001de9be00000016b48d0000001cd5d100000015e5830000001bcbfb000000151b000000001acc08000000145ae000000019d53a000000139eee00000018e78d00000012ec400000001802820000001240a60000001725ea000000119a0b0000001651c000000010f9e90000001584ab000000105fbd00000014bf2f0000000fcb660000001400fb0000000f3bfb00000013499a0000000eb2450000001298f90000000e2cef00000011eec00000000dad0d000000114aaa0000000d314d00000010acac0000000cb9280000001014510000000c46990000000f818f0000000bd6f30000000ef41a0000000b6c590000000e6ba10000000b047c0000000de8430000000aa1790000000d698b0000000a417e0000000cef8400000009e55e0000000c79df000000098acd0000000c08990000000935010000000b9b3b00000008e2570000000b31f00000000892e00000000acc7e0000000846510000000a6aac00000007fc200000000a0c5300000007b46200000009b175000000076f66000000095a01000000072cee00000009056e00000006ebcd00000008b40f00000006adfa00000008658d0000000672660000000819e200000006390f00000007d0cf000000060176000000078a7900000005cc0e00000007469a0000000598ae00000007055100000005670f00000006c65c0000000536f40000000689950000000508c2000000064efa00000004dafa00000006167a00000004b00e00000005dfea00000004868f00000005ab66000000045e820000000578db0000000438040000000547d70000000412bf0000000518d500000003eef100000004eb6800000003cc6600000004bf9c00000003ab4d00000004957c000000038b38000000046c9f000000036c35000000044572000000034e57000000041f9800000003317800000003faff00000003156b00000003d7ce00000002fa6600000003b5c800000002e0760000000394f700000002c79400000003755400000002af730000000356d2000000029856000000033945000000028133000000031cf4000000026b7d0000000301970000000256b100000002e71100000002429200000002cd8f000000022f5200000002b4f0000000021c9a000000029d34000000020a5900000002863500000001f90200000002702200000001e825000000025ab700000001d7f200000002462b00000001c83f00000002325500000001b8fa000000021f1e00000001aa21000000020cc9000000019c1400000001facf000000018e3600000001e99200000001811900000001d8f500000001746100000001c8cf00000001682c00000001b95c000000015c2100000001aa6900000001509e000000019be40000000145ae000000018def000000013ae900000001808c0000000130bd0000000173980000000126e300000001670d000000011d6c000000015af5000000011428000000014f50000000010b7600000001440f0000000102da00000001392100000000fa6e000000012eae00000000f25b00000001248900000000ea6c000000011ab200000000e2e600000001113e00000000dbac00000001082d00000000d49a00000000ff5c00000000cde000000000f6bb00000000c74c00000000ee6e00000000c0de00000000e66f00000000bab400000000dea600000000b4c800000000d72700000000af3000000000cff100000000a98900000000c8f900000000a43e00000000c240000000009f1900000000bbcc000000009a1500000000b5a700000000954900000000afab0000000090a400000000a9e8000000008c2f00000000a4540000000087f1000000009f080000000083c40000000099dd000000007fb00000000094eb000000007bb90000000090170000000077df000000008b7c00000000741200000000871c0000000070640000000082d3000000006cef000000007e9f000000006988000000007a9700000000664c0000000076a90000000063130000000072df000000006012000000006f32000000005d15000000006b9b000000005a5400000000682e00000000579c0000000064d90000000054f80000000061b000000000526d000000005e95000000004fe8000000005b99000000004d850000000058cd000000004b340000000056100000000049060000000053620000000046cc0000000050ce0000000044c1000000004e480000000042c1000000004bf50000000040c70000000049aa000000003ee8000000004767000000003d1b000000004546000000003b550000000043330000000039980000000041240000000037f0000000003f34000000003657000000003d520000000034d8000000003b8500000000335b0000000039bd0000000031f0000000003808000000003099000000003667000000002f360000000034d8000000002de9000000003358000000002ca80000000031dc000000002b71000000003076000000002a47000000002f10000000002915000000002dc10000000027f6000000002c7e0000000026e9000000002b400000000025d9000000002a090000000024d70000000028d50000000023c70000000027b10000000022bd0000000026990000000021c400000000258c0000000020da000000002471000000001ff400000000235f000000001f0d00000000225c000000001e2500000000215f000000001d5a000000002068000000001c89000000001f74000000001bcc000000001e9f000000001b17000000001dbc000000001a61000000001ce90000000019b3000000001c1e000000001905000000001b62000000001867000000001a9b0000000017c10000000019ec00000000172700000000193a00000000168700000000188b0000000015f20000000017dc00000000155c0000000017410000000014c70000000016a100000000144e0000000016050000000013d200000000156b0000000013580000000014cd0000000012df0000000014510000000012640000000013d20000000011ea00000000135100000000117a0000000012da00000000110a00000000125500000000109d0000000011d6000000001043000000001162000000000fda0000000010f6000000000f7900000000108b000000000f1d000000001026000000000ece000000000fbd000000000e7c000000000f53000000000e2a000000000efe000000000dcb000000000ea7000000000d78000000000e54000000000d39000000000df9000000000cf2000000000da3000000000cae000000000d54000000000c60000000000d0f000000000c09000000000cc1000000000bc2000000000c75000000000b6d000000000c1f000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify60 : check (it pt40 20) pt60 = true := by decide +kernel
theorem sound60 : Sound pt60 := transfer sound40 20 verify60

def pt80 : State := ⟨80,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x61c5f0bc500040cff6b720005e0c85ae50003e61324bd0005a7781e9b0003c0957dc200057058168800039c7f27a800053b586f2e000379a727ee00050859200f0003584a6b670004d74c26530003382a2d2c0004a81ee95f00031941b2e500047abe30580002fb80858400044f1880e10002dedf6b9e0004251d9dce0002c341ada30003fcbc749b0002a87bfb5b0003d5e5bb1900028ee423520003b08a73b300027659ccde00038c9bcfa300025eb8254600036a0c0636000247fcd347000348cdad3f000232108030000328d3dbb400021cf930f500030a122587000208b26ed40002ec7cb1080001f5312f980002d00876ce0001e26924ba0002b4a95d210001d055865d00029a5558860001beee5964000281023f300001ae321bcd000268a7177200019e173dfd00025138999900018e97f67400023aaeab3100017faaada70002250bff010001713dcc0700021030d9780001636b2f380001fc21150f0001561c512a0001e8d4e9ef0001494b9d1e0001d645161200013cf944010001c46a0aa20001311ef6ea0001b33d0275000125ad0d770001a2b9401200011ab0d381000192d470c20001101a14740001838aa2f8000105e904a2000174d5be960000fc1d9c3c000166b024c70000f2b1a693000159145d420000e99b9af200014bfd254c0000e0ca3fe500013f6571420000d86484c300013348658d0000d04e86da000127a149f40000c885df1800011c6ba2e90000c108d5bd000111a3502d0000b9d3261900010743c1f50000b2e0d41e0000fd492d5c0000ac3358180000f3afb6840000a5c4ffa60000ea73ac7400009f92e1370000e191d7b600009996a1a60000d9061426000093db08180000d0cd794400008e55e4b00000c8e4d5180000890226d20000c1491fef000083e42a700000b9f7792700007ef6c1f00000b2eceb9100007a3a9bf30000ac26e043000075a918e40000a5a2a3f600007146110800009f5dbca500006d0d0f0400009955c6e7000068fc7d230000938871dd000065130dbe00008df726680000614e5a820000889849aa00005dad60ed0000836da04100005a302d6900007e752483000056d3cf35000079acf27a000053979e2100007513320a000050797986000070a61ff600004d71eeaf00006c641d0500004a8f96cd0000684b5d00000047c952f90000645a63f40000451d60010000608fade80000428667ca00005ce9c6c40000400aece80000596745f600003da72cc200005606f81d00003b5b8a84000052c7486c000039265dbb00004fa725b5000037061c6800004ca54bbf000034fa2f72000049c0a1b500003301eb1d000046f805920000311c34010000444a642800002f490079000041b6bbd400002d86b96500003f3c0f4d00002bd5cdf100003cd9656900002a34c04900003a8ddfca000028a2b189000038589751000027204fa400003638b40a000025ac396e0000342da2ea0000244645720000323620a1000022ed3d3100003051aba0000021a1140600002e7f93b4000020617a3700002cbf145500001f2bdaa500002b0f8b3c00001e022e1600002970550800001ce54125000027e0d19c00001bcfc516000026613edc00001ac7c2c0000024ef557e000019c94d030000238b67ee000018d4861100002234ffca000017e8ef20000020eb787000001706079100001fae637c0000162b7e2700001e7d486c00001558eb1b00001d57b3960000148e766400001c3d35b5000013cbaefd00001b2d638400001310091700001a27d4110000125ac25d0000192c243a000011acdffe00001839f2c300001105230700001750e7a300001063f47a00001670a7ec00000fc8498700001598de6600000f326199000014c9391700000ea27476000014016d4c00000e17b021000013413c9200000d918f7f00001288350a00000d111d18000011d6275e00000c957d260000112ad01500000c1e616100001085ee5300000babce8b00000fe7437000000b3d4abb00000f4e960000000ad2fd5800000ebbad8f00000a6c8e1d00000e2e46f300000a08a99100000da633a9000009a9ca9400000d2340710000094e6c3100000ca53be7000008f67cfa00000c2bf5a1000008a1d0bc00000bb7401400000850418400000b472e6e00000801928c00000adb14c2000007b5e7db00000a730c6b0000076ce11c00000a0eed0700000726d09b000009ae930b000006e349cd00000951d8a5000006a25ad8000008f89cdb000006636a73000008a2b9b7000006272491000008501124000005ecfbfd00000800842c000005b51aec000007b3fdeb0000057f363b0000076a4e7f0000054b70550000072365200000051978cf000006df23dd000004e966320000069d72ff000004bb2d670000065e3caf0000048ea0d200000621629100000463b1e5000005e6d14f0000043a47ca000005ae72fa0000041277e0000005783207000003eb8c3e00000543fa51000003c6aac600000511b81b000003a329cd000004e1582400000380f6e3000004b2c8ee00000360043100000485f81a0000034031070000045ad5de00000321a52700000431522a00000303f946000004095be2000002e7a135000003e2e4c5000002cc5e9a000003bddee6000002b21eb50000039a507500000298d1f2000003780283000002806b7400000356fcca00000268ed430000033737ad000002524402000003189e960000023c8583000002fb2a8e000002278f09000002ded20a000002135dc1000002c387b6000001ffd42e000002a94257000001ed17fc0000028ff8a6000001db062600000277a08e000001c99d430000026031c3000001b8de1900000249a2f7000001a8bd6300000233ebe50000019907110000021f044f00000189fa2c0000020ae4b70000017b9119000001f785d70000016db111000001e4df7e0000016056aa000001d2eb7f000001537c01000001c1a314000001470e70000001b0ffba0000013b20f7000001a0faf90000012fa1d3000001918f31000001248af600000182b6aa00000119de93000001746b8d0000010f900c00000166a8ff00000105a786000001596bc4000000fc1bea0000014caa7d000000f2eb1d0000014062ff000000ea11a4000001349733000000e18d12000001293523000000d954c90000011e3f2a000000d16d3a00000113b1a2000000c9d0830000010988cb000000c26ce6000000ffc0c1000000bb5ab7000000f655b9000000b485ca000000ed43fa000000adf866000000e4890d000000a78fbc000000dc20a7000000a17b2a000000d408690000009b9f45000000cc3d1e00000095f1ac000000c4bbd6000000907c00000000bd81e00000008b3e46000000b68c9d0000008632cf000000afd96400000081538a000000a965d40000007ca492000000a32fc30000007821040000009d352800000073c84500000097727c0000006f974d00000091e6640000006b8f2b0000008c8eb400000067a8180000008769f800000063e34900000082761100000060486f0000007db0c80000005ccfa30000007918af000000596f3a00000074ac1200000056350600000070693c0000005315df0000006c512c000000501607000000685dbf0000004d328e000000648f530000004a6b1d00000060e4b500000047b31a0000005d5cf7000000451e0900000059f67e00000042a14300000056b03a000000403c040000005388e50000003deda7000000507f620000003bb2030000004d9250000000398c0b0000004ac0f4000000377b5b000000480a810000003575c5000000456d6d000000338a8f00000042e8a400000031b082000000407bb30000002fe5fc0000003e25a20000002e2ef40000003be5ae0000002c887c00000039ba960000002aeff100000037a42700000029674700000035a10300000027eba700000033b108000000267e9800000031d366000000251e8800000030070e00000023c9bf0000002e4b9900000022831c0000002ca0a00000002146d40000002b05190000002011730000002979c20000001eed6800000027fbb10000001dd3e2000000268ba70000001cc25d0000002529520000001bbb5000000023d3cd0000001abf4d000000228ab500000019cc24000000214d9a00000018e267000000201c140000001800600000001ef5ae0000001726240000001dd9de00000016547b0000001cc8b000000015890d0000001bc14100000014c61f0000001ac36b0000001409af00000019cede0000001354bb00000018e32e00000012a5ea00000018001e00000011fdd2000000172567000000115bd300000016526100000010bf0800000015870a00000010260400000014c3490000000f94a800000014068a0000000f06050000001350870000000e7f1e00000012a1490000000dfd4500000011f8530000000d7ee60000001155c60000000d05a300000010b88b0000000c90d90000001021390000000c20560000000f8f640000000bb3cc0000000f02c60000000b4b590000000e7b290000000ae6150000000df87a0000000a85340000000d7a770000000a27020000000d011500000009cbea0000000c8c0b0000000974e20000000c1b5100000009200d0000000bae8400000008cf240000000b457700000008801f0000000ae0740000000834fc0000000a7efa00000007ec030000000a20ea00000007a5d500000009c6500000000760ec000000096ef7000000071f9f000000091ab200000006e08200000008c95400000006a3fa000000087b3f00000006699d000000082fbd0000000630e100000007e6de00000005fa1a00000007a09200000005c54d000000075cfb0000000592ab000000071ba70000000560ee00000006dcb00000000531a1000000069fe300000005042700000006654500000004d84f000000062cb000000004adea00000005f62800000004852d00000005c18e000000045dfb000000058ef000000004382e000000055e1b000000041377000000052ee500000003f04e00000005016000000003cd4d00000004d58300000003ac9d00000004ab14000000038cfa000000048236000000036e27000000045ad70000000350b60000000434ae00000003340a0000000410030000000318a200000003ec8f00000002fe0800000003ca5500000002e47f00000003a98400000002cbf400000003898700000002b412000000036ae8000000029d0b000000034d450000000286c600000003309c00000002713200000003150e000000025c7b00000002fa520000000248a300000002e0a500000002358000000002c7e400000002230900000002afd90000000211590000000298a600000001ff9700000002824900000001eece000000026cc600000001dec40000000257e100000001cf260000000243bc00000001c01100000002305400000001b15e000000021da700000001a311000000020b8a00000001959400000001fa1300000001886c00000001e912000000017bcc00000001d8d0000000016fa700000001c91e0000000163e100000001b9c300000001586c00000001ab22000000014d77000000019cdb0000000142c6000000018f340000000138a00000000181f4000000012ebf00000001751b00000001253a0000000168f7000000011bdd000000015d2f000000011303000000015191000000010a9e00000001466e00000001023e000000013bc800000000fa3e00000001317400000000f26f00000001276400000000eade000000011dac00000000e37600000001145c00000000dc79000000010b6100000000d59c00000001029500000000cef700000000fa1b00000000c89d00000000f1dd00000000c25c00000000e9d300000000bc5f00000000e1ff00000000b6b400000000da8e00000000b12900000000d35d00000000abc900000000cc6400000000a68800000000c5b400000000a17200000000bf46000000009c9d00000000b90a0000000097d700000000b32e00000000935f00000000ad78000000008ee200000000a7e0000000008abe00000000a28b0000000086ae000000009d780000000082ab000000009888000000007ecb0000000093be000000007aff000000008f29000000007754000000008ac80000000073c70000000086a000000000704300000000827d000000006ce2000000007e790000000069a3000000007a8b0000000066710000000076bf00000000634b000000007311000000006049000000006f7d000000005d86000000006c05000000005ada0000000068b700000000584400000000656f00000000559e00000000624d00000000532d000000005f510000000050cb000000005c7d000000004e890000000059c7000000004c50000000005714000000004a2700000000547e000000004818000000005202000000004611000000004f96000000004423000000004d48000000004243000000004b0d00000000406e0000000048e2000000003e8c0000000046c8000000003ce00000000044c0000000003b360000000042dd00000000398d0000000040fa00000000380f000000003f100000000036a0000000003d4e00000000352d000000003b940000000033bd0000000039da00000000325d00000000384d00000000310c0000000036cc000000002fd4000000003556000000002ea10000000033de000000002d80000000003271000000002c62000000003117000000002b3a000000002fd4000000002a1b000000002e9e0000000028ff000000002d6e0000000027f5000000002c450000000026f4000000002b180000000025e90000000029f70000000024e70000000028dd0000000023ef0000000027cd0000000022f50000000026bd00000000220f0000000025b10000000021270000000024a70000000020390000000023a3000000001f5b0000000022b0000000001e8d0000000021b4000000001dc20000000020cc000000001cfb000000001fe5000000001c39000000001f03000000001b8f000000001e26000000001ad9000000001d57000000001a2a000000001c9d000000001990000000001bdf0000000018f6000000001b30000000001865000000001a740000000017cb0000000019cc00000000174800000000192a0000000016b200000000189200000000161f0000000017f900000000158d0000000017680000000015080000000016cc00000000149200000000163500000000141a0000000015a30000000013b200000000151a00000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify80 : check (it pt60 20) pt80 = true := by decide +kernel
theorem sound80 : Sound pt80 := transfer sound60 20 verify80

def pt100 : State := ⟨100,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x4f301e5db0003415633bf0004c2c77d990003221557cd000494643579000303fbb138000467c610d60002e701e94200043ce045030002cb07d80c00041398e9b90002b03cc71b0003ebe4aca500029670fc270003c5b485d100027d9f00b80003a0f8e984000265ba448700037da3b5b400024ebbd39e00035ba7ca1b0002388e088000033af758a80002230dd14600031b86044000020e7f9b690002fd47ae180001fac97b2b0002e0305c510001e7ce137c0002c434ea330001d58c05830002a94a7f0b0001c3ef945700028f66a9980001b2fdf35a0002767f5e600001a2b45b5100025e8b07e70001930910f300024780bb32000183f26f0200023156af120001756c3e3800021c04c406000167710e6600020782c1bb000159fee3ec0001f3c9661900014d0e72b50001e0cf90f40001409a39e40001ce8eb54f0001349be2c60001bd090475000129046ec80001ac24cdc500011de8df3f00019be531c000011336ef3400018c43e628000108ea6e8600017d3b0b8e0000ff03887300016ec485420000f57c9d5c000160dad8bb0000ec49a96f0001537a312d0000e37558160001469a34120000daf2a2cc00013a37b0a70000d2c11bec00012e4db9590000cae1b2c0000122d7c14c0000c34ed35b000117d15bee0000bc010d5400010d3647f50000b4ea1be20001030270590000ae29d7c30000f931e6b10000a7a9b8860000efc0d9650000a1679ec60000e6aba82200009b62173c0000ddeefc81000095960c9b0000d58725200000900035050000cd71108f00008aa16a4c0000c5a99f6f00008575703f0000be2dd53a00008079eb630000b6fb179f00007ba9bea30000b00e0c690000770d3bcc0000a96459070000729cc59c0000a2fb67e400006e53eb1700009cd0c4eb00006a365457000096e21c460000663f95ee0000912d089b000062708d3700008baf71b400005ec3d66c0000866727e800005b3c5d3c000081522a1b000057d6aa8200007c6e8973000054918517000077ba65ce0000516bc74e00007336e4cd00004e63828a00006edc3d5900004b781b0200006aabdf5a000048a9678a000066a427a7000045f5183e000062c38e550000435a904600005f08956a000040d8513e00005b71cf6d00003e682d89000057fdec6c00003c15ec7a000054ab778b000039da3e87000051793d54000037b3ccd600004e6603a80000359e2c8900004b709d4e0000339e96b800004897e613000031b22736000045dae56300002fd9258400004338535500002e121a35000040af529400002c5beb3d00003e3edcc300002ab61df800003be60e570000292027c6000039a3fc7800002798ff4600003777c82b00002620d84c00003560a0ee000024b646760000335db98900002359a48c0000316e485300002209c53200002f919919000020c6025f00002dc6f0ca00001f8ecee900002c0da02a00001e631ae500002a65307200001d42cae7000028cc9b9400001c2ce03d00002743788a00001b213fcd000025c938db00001a1fcf2a0000245d3d1f000019265f09000022ff01e7000018368cbb000021ae030500001750f3d500002069be8000001671639400001f32671a0000159ca83f00001e062352000014cf943c00001ce536680000140a52f600001bcf40670000134c7b1600001ac3bc05000012959951000019c24f8c000011e573ff000018ca99bc0000113bbb7d000017dc3c94000010988937000016f6ddde00000ffb82230000161a26af00000f6442c900001545c20900000ed220f5000014795faf00000e45ed4c000013b4b0a600000dbeb255000012f76d8000000d3cbf17000012414cd200000cbf391800001192097c00000c46591b000010e960ea00000bd249d600001047169300000b625f4400000faaf7e300000af6314d00000f14a8c100000a8e993d00000e84027500000a2ae37500000df8ce7c000009caca2900000d72d8580000096e612800000cf1ed1a000009153a9e00000c75de5e000008bf74e800000bfe7e360000086cd06b00000b8b964a0000081c393500000b1d00dc000007cfa90900000ab2944e00000785ef6500000a4c28a10000073efa33000009e996cc000006faa42b0000098ab97f000006b8d0b30000092fa09200000679503b000008d7c05e0000063c3ca5000008832dc000000601483c00000831c784000005c8bb1c000007e3710f0000059237a9000007980bd00000055dc9140000074f7cf60000052af88900000709a5c7000004fa4e92000006c66dc0000004cb567a00000685bbec0000049e372e000006477f3600000472b1a20000060b90cf00000448df55000005d1e30f0000042085290000059a5dd2000003f9b01c00000564ed96000003d45886000005318100000003b05cb5000004ffff270000038daee3000004d0587d0000036c38be000004a27b110000034c0fc80000047655690000032c9fc70000044bd7450000030ed19d00000422f0af000002f223a2000003fb91b1000002d6820a000003d5ac71000002bbe088000003b131cd000002a22a3e0000038e1514000002897aa90000036c4936000002717f790000034bc0450000025a96870000032c6eaf000002448f0c0000030e49350000022f5559000002f154d00000021ae1b2000002d56502000002072829000002ba7fd0000001f4277a000002a09f6b000001e1d52c00000287b2d9000001d03f390000026fb498000001bf49fe000002589ccd000001aef5a80000024260ae0000019f275c0000022cf8d20000018ffea4000002185dab0000018160200000020486ec0000017349f9000001f16de000000165bcf4000001df0b1400000158b0b9000001cd57ca0000014bf9d3000001bc4d470000013fcbc8000001abe55d0000013422a30000019c1a2900000128e8010000018ce55c0000011e18150000017e418100000113b02000000170291a000001099f5d00000162972b000000fff6d2000001558652000000f6a87e00000148f1e0000000edaceb0000013cd544000000e5091c000001312bdf000000dcb05100000125f1b0000000d4a96e0000011b23d0000000cceea700000110bafc000000c57c6400000106b53f000000be5089000000fd1421000000b76a13000000f3c931000000b0c06b000000ead643000000aa587a000000e2386d000000a42d27000000d9ec840000009e2f80000000d1ef630000009874be000000ca3e1c00000092eadb000000c2d5910000008d9a88000000bbb39d000000886864000000b4d516000000837a36000000ae37c90000007eb9e8000000a7d9210000007a1f5c000000a1b6e300000075b1a20000009bce8e00000071720f000000961e670000006d5b4900000090a40a0000006967a90000008b5d75000000659b4400000086491c00000061f1f30000008165360000005e6b600000007caec80000005b046f0000007824d400000057be8900000073c58a0000005493a90000006f8fcb00000051846f0000006b820d0000004e9735000000679a2a0000004bc58000000063d74f00000049073a0000006037a30000004668690000005cba4e00000043df35000000595fcd000000416f030000005623200000003f16000000005304990000003cd3b30000005003790000003a9e570000004d1ebe0000003884c10000004a5518000000367f0700000047a5aa000000348c49000000450faf00000032abfb0000004291ed00000030db2e000000402b8d0000002f1b8a0000003ddb990000002d6db50000003ba1c20000002bc8b3000000397c9a0000002a3920000000376b2f00000028b79b000000356d8600000027427c00000033824d00000025dd5d00000031a95a00000024858c0000002fe1550000002339410000002e2a4100000021f9cb0000002c82cb00000020c4ac0000002aeb110000001f9b970000002962650000001e7cb000000027e7cc0000001d6746000000267b010000001c5d0f000000251ba50000001b5b7f00000023c9060000001a5f950000002283900000001971b0000000214907000000188c6c0000002019e200000017ad4e0000001ef5f000000016d6c90000001ddc7b00000016090b0000001ccd480000001542be0000001bc7c50000001483f10000001acbdc00000013cbb400000019d8eb00000013195800000018eec3000000126e45000000180d3200000011c8140000001733b60000001128e200000016622a000000108edb0000001598140000000ffaea00000014d5500000000f6c090000001419900000000ee2960000001364b90000000e5e0500000012b63d0000000ddddb000000120de20000000d60bb000000116bd70000000ce9a600000010cfa90000000c74f80000001038ee0000000c067c0000000fa7c10000000b9c160000000f1bc00000000b34940000000e95040000000ad13e0000000e129c0000000a716a0000000d95130000000a152e0000000d1c1000000009bc170000000ca74900000009666d0000000c36b20000000913530000000bca2900000008c3c00000000b615a0000000876780000000afc88000000082bd10000000a9b2d00000007e43b0000000a3d51000000079e5c00000009e2d6000000075bd0000000098b63000000071acb00000009374100000006dce700000008e5fd00000006a09e0000000897ae0000000666d8000000084c14000000062e1700000008032000000005f82300000007bcd800000005c3ee0000000778db00000005922b0000000737af0000000561f300000006f88500000005331100000006bb9e0000000505dc0000000680cd00000004da6400000006485400000004b0b10000000611990000000487aa00000005dcb30000000460c500000005a9e9000000043b700000000578db00000004174700000005493a00000003f468000000051b8500000003d2b600000004ef6700000003b26a00000004c4e1000000039330000000049bca0000000374b800000004741700000003579f000000044dd9000000033a820000000428d7000000031f6a00000004051900000003051800000003e2a100000002eb7100000003c16d00000002d31d00000003a13900000002bb5300000003823b00000002a460000000036444000000028e4b000000034740000000027919000000032b710000000264a90000000310640000000250ef00000002f667000000023ded00000002dd63000000022b9b00000002c52b0000000219d600000002adaf00000002089a0000000296f000000001f7f300000002810100000001e7e0000000026beb00000001d85a00000002577d00000001c9660000000243c900000001ba680000000230b800000001ac2b000000021e71000000019e94000000020cab00000001916c00000001fb5c0000000184c500000001eac300000001787f00000001dab5000000016ca500000001cb2100000001617a00000001bc1e00000001567a00000001ad7d000000014bda000000019f840000000141a20000000192160000000137cc0000000184e7000000012e2900000001785c000000012502000000016c3b000000011c1100000001609b000000011386000000015532000000010b76000000014a1e00000001037c000000013f8c00000000fb7500000001357000000000f3c0000000012b6200000000ec640000000121bb00000000e51c00000001187400000000de32000000010f8c00000000d7750000000106e900000000d11d00000000fe6e00000000cae400000000f62300000000c4ef00000000ee1e00000000beff00000000e64500000000b94000000000deba00000000b3ed00000000d77300000000aea000000000d08400000000a97700000000c9c300000000a48500000000c343000000009fc600000000bd0b000000009b3800000000b7150000000096b400000000b17900000000924a00000000abff000000008e1d00000000a690000000008a1000000000a17d000000008654000000009ca200000000827a0000000097d7000000007ebe00000000933b000000007b0d000000008ed9000000007773000000008aa20000000073f70000000086a200000000707a0000000082ba000000006d2f000000007ec7000000006a12000000007b0000000000670700000000774b0000000064050000000073ac00000000611a000000007012000000005e49000000006cae000000005ba000000000697a00000000592500000000665a0000000056ca00000000633d00000000545f00000000604a00000000520d000000005d6a000000004fb5000000005acf000000004d8d000000005852000000004b680000000055dd00000000497300000000536300000000477f0000000050fe0000000045a6000000004eb80000000043dc000000004c80000000004221000000004a5c00000000405800000000485c000000003e9500000000466c000000003cfc000000004489000000003b4d0000000042c40000000039c50000000040ed000000003841000000003f230000000036e1000000003d740000000035a2000000003bc400000000345f000000003a2b00000000330f0000000038920000000031b400000000371f0000000030750000000035d7000000002f4f000000003486000000002e45000000003336000000002d520000000031d4000000002c44000000003086000000002b29000000002f58000000002a15000000002e45000000002906000000002d4f0000000027f1000000002c320000000026fb000000002b0d0000000025fa0000000029f50000000024ef0000000028e40000000024000000000027d400000000232b0000000026d30000000022370000000025c300000000215e0000000024bb00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify100 : check (it pt80 20) pt100 = true := by decide +kernel
theorem sound100 : Sound pt100 := transfer sound80 20 verify100

def pt125 : State := ⟨125,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x40c1210ad0002a31c7e8a0003e4a99d45000289d0938d0003bec1e2a5000271742afb00039a4c30d700025a0009bc0003773e19db0002435aaf3b0003558275b700022daa6cec000335100869000218c8d9ab000315da8c57000204b156040002f7d5517b0001f159431c0002daf4cf650001debc19c40002bf2e4eba0001ccc7469b0002a4768a420001bb5ecd0500028ac36af60001aaba523d0002720b0c4900019ac480f200025a43a71f00018b65bc9d00024364221b00017c9d147300022d63a39900016e5a677600021839a4cd000160a19a50000203ddf2eb0001537139730001f048ba1b000146c0a0510001dd72b38100013a88062f0001cb53e0fb00012ec4dd9f0001b9e5a0f500012372082c0001a9213d150001188dd52000019900c8d000010e12daea0001897cd02c000103fc670700017a8ff9f20000fa451f1800016c3c134d0000f0e14eae00015e6c1ca70000e7e1cac600015122a6830000df378af20001445a8d680000d6dfb40a0001380f05f70000ced9e66600012c3b12630000c721b17c000120da392b0000bfadb9c3000115e9597a0000b8862fd400010b61a0080000b1a0881c0001014072660000aafcf2920000f781ca4a0000a49bc12a0000ee21f02100009e785f6a0000e51d47260000988d14e20000dc705573000092ce3ac20000d417c58400008d554cf80000cc10615a00008810852d0000c4570a47000082fdf6510000bce8ca6800007e1c51b60000b5c2e763000079696bed0000aee25ce2000074e249840000a844a96800007087ae360000a1e73fbc00006c56673500009bc7af2e0000684c40a9000095e3d7ab00006465179900009038fbd7000060a8010000008ac52f5900005d0e7d1c000085865577000059950cbc0000807a6d790000563eb3f500007b9f903e00005307c6b9000076f3c87400004ff1053100007275608a00004cf61a9300006e228eaf00004a1952a2000069f9afd700004757e7ff000065f92fa7000044b0dcef0000621f85a200004223446000005e6da2e300003fad964400005add289800003d4f421a0000576f446a00003b08293a000054229fb6000038d683a9000050f5fa51000036b9b9e800004de81bb7000034b09e5c00004af7d997000032b6354500004824211f000030d401760000456bc17200002f041afb000042cdbf4400002d45725b0000404919e700002b94627000003ddcdadf000029f531a300003b88135c00002865865300003949f84b000026e59b54000037217d7000002574462b0000350dee040000241095bb0000330e7356000022ba25f400003122539300002170980100002f48ceb500002033050f00002d812e4900001f019cda00002bcac7ed00001ddb3b7c00002a24f3f800001cc022ab0000288f0d3400001baf622800002708806500001aa8738a00002590b4c2000019abb4d5000024271ad7000018b84e51000022cb5174000017ce20ac0000217c828e000016ec5cfb0000203a57ea00001612fa2800001f045d5a00001541d78000001dda10150000147731c700001cbb050c000013b45d9d00001ba6cfba000012f9d37300001a9d0609000012442da90000199dd1b500001197541c000018a7aec5000010f0ad8b000017bad49c0000105069e8000016d6f47f00000fb623a0000015fba1a900000f2180be00001528926c00000e925b470000145d776900000e08664d0000139a03d900000d83bf9b000012ddeda400000d041ccd00001228edcc00000c8925680000117abf0300000c125924000010d31f5300000ba05afd00001031ce5600000b32664e00000f96919000000ac8bb1a00000f012d0000000a62a5c900000e7167e900000a005d0800000de70bf8000009a1f95f00000d61e78200000946f12f00000ce1d168000008eef4f800000c667de70000089aae5100000befcda20000084990d200000b7d93c8000007fb624100000b0fa58e000007b033f900000aa5d90c00000767acd800000a40088b00000721e1a2000009de0e46000006dea4490000097fbdcc0000069d101000000924f8390000065ec0a1000008cd9b7600000622c1e50000087986ab000005e8ff4f0000082899e5000005b15f2c000007dab6b30000057bca0e0000078fea310000054816b700000747c1b4000005165ebb000007024e93000004e65f17000006bf759b000004b853fd0000067f1f160000048bf072000006413256000004613c4d00000605994300000437d950000005cc3aad0000041036e300000595026a000003e9f5a70000055fdc3c000003c535ad0000052cba14000003a1c376000004fb7c1c0000037fb4d2000004cc17280000035ed5370000049e77380000033f351a000004728c9600000320caca0000044848e3000003037b2d0000041f97a4000002e73b21000003f86c2f000002cbf793000003d2b7cd000002b1c417000003ae6c430000029826560000038b7bf00000027fdcd900000369da28000002687dc30000034979af00000251f84f0000032a4f280000023c45460000030c4e21000002274dcc000002ef6c46000002132ec4000002d39ed3000001ffa087000002b8da75000001ecf2890000029f1597000001dafb70000002864728000001c9ab230000026e7329000001b8fcb7000002577514000001a8e5250000024151f70000019965140000022c04e50000018a712b0000021780210000017c183e00000203bf070000016e41e9000001f0bb3800000160ee64000001de6bd600000154094c000001cccafe00000147a9d2000001bbd2090000013bbbc5000001ab7aa5000001303be20000019bbf16000001252c4c0000018c99100000011a83f30000017e03480000011021f30000016ff84a000001062f630000016272cb000000fca91e000001556e21000000f37de600000148e528000000eaa8bb0000013cd32d000000e22938000001313418000000d9efd900000126034e000000d20c1f0000011b3cc8000000ca70c100000110dc71000000c319a700000106de9b000000bc0954000000fd3f96000000b53707000000f3fbfd000000aea68f000000eb118c000000a854d4000000e27a1e000000a23dbe000000da34330000009c6030000000d2413000000096bbc4000000ca94e8000000914880000000c331230000008c0b03000000bc137600000086fead000000b53913000000821818000000ae9f980000007d677b000000a8447f00000078dfe2000000a225550000007486a40000009c405400000070468b0000009692b80000006c3e0b000000911aea000000685b670000008bd6b200000064963700000086c3fc00000060f6bf00000081e1070000005d7ba00000007d2c810000005a227c00000078a42500000056e56800000074464900000053c8c60000007011fe00000050c8900000006c05a30000004de515000000681ea20000004b1ae8000000645c55000000486c5f00000060bd3a00000045d3510000005d404200000043514500000059e47300000040ea5800000056a7a50000003e9a720000005389820000003c5a110000005088390000003a33450000004da394000000381e320000004adb62000000361df1000000482bfa0000003430470000004595550000003255530000004316ff0000003084f400000040b01b0000002ecb3b0000003e5f780000002d22050000003c249d0000002b88a500000039fec100000029fe0c00000037ed07000000287feb00000035ee6f00000027107d00000034025500000025af2100000032289500000024555200000030600a000000230d2a0000002ea79b00000021d0670000002cff88000000209d570000002b66a40000001f77dd00000029dd250000001e5d0100000028612c0000001d4b6100000026f3730000001c44910000002592b80000001b464c000000243eda0000001a51f800000022f7910000001965d900000021bbcf00000018818b000000208b8900000017a61a0000001f664300000016d1be0000001e4b990000001602020000001d3bcb000000153dbc0000001c35250000001480e60000001b37b800000013c9000000001a43bb0000001317f9000000195857000000126e3b00000018757200000011ca74000000179a9f000000112cd500000016c7b200000010947e00000015fc4900000010010300000015383e0000000f73b8000000147b340000000eea5300000013c4ca0000000e66c00000001315170000000de776000000126b7e0000000d6cfb00000011c80e0000000cf6b4000000112a6d0000000c84eb0000001092910000000c17130000000fffee0000000bacd70000000f72650000000b45310000000eea2b0000000ae2620000000e66d00000000a819e0000000de7df0000000a25e50000000d6d9600000009cd850000000cf7ae0000000977980000000c862e0000000925230000000c183700000008d5680000000bae490000000888c00000000b4838000000083ed60000000ae59c00000007f7ae0000000a868400000007b2890000000a2acb00000007704800000009d247000000072fba000000097cf100000006f164000000092a9400000006b58900000008db12000000067b32000000088e800000000643ae00000008444f000000060d5e00000007fcfb00000005d97c00000007b80b00000005a7150000000775800000000576d300000007354e00000005473b00000006f757000000051a2b00000006bb8d00000004ee9d0000000681a800000004c507000000064a53000000049cb400000006147e0000000475a900000005e08600000004500a00000005ae6c000000042bcc000000057e5800000004090d000000054f8c00000003e6d000000005226a00000003c64800000004f6f400000003a6f100000004cd090000000388a000000004a452000000036b5e000000047d25000000034eef0000000457560000000333b20000000432ce000000031969000000040f9100000002ffb700000003ed7700000002e71500000003cc8400000002ceba00000003acc000000002b7c9000000038df900000002a179000000037044000000028bd90000000353970000000277480000000337aa000000026344000000031cfe000000025018000000030312000000023da900000002e9fe000000022be400000002d221000000021ad800000002bab4000000020a3500000002a41000000001fa00000000028e3500000001ea4a00000002790e00000001db000000000264af00000001cc3500000002510200000001bdd4000000023df000000001aff1000000022b8a00000001a2810000000219dd0000000195ae0000000208b10000000188e200000001f7f7000000017cc400000001e7d100000001715700000001d82c00000001664400000001c8ff000000015b9a00000001ba6600000001512000000001ac340000000146e9000000019e84000000013d590000000191660000000133f2000000018490000000012ae4000000017849000000012259000000016ca20000000119f20000000161370000000111b9000000015635000000010a08000000014b540000000102670000000140f900000000faf90000000136e900000000f395000000012d2000000000ec5a0000000123c300000000e537000000011ab100000000de6b0000000111c000000000d7f100000001094100000000d1b40000000100ff00000000cbc700000000f8db00000000c60800000000f0d200000000c05700000000e8fd00000000bacb00000000e15200000000b5b100000000da1100000000b09c00000000d30a00000000ab9700000000cc6200000000a6b900000000c60700000000a1fd00000000bfd2000000009d9f00000000b9ce00000000995400000000b44000000000952000000000aef200000000911d00000000a998000000008d2c00000000a481000000008939000000009fc5000000008598000000009b210000000081f90000000096a2000000007e70000000009260000000007add000000008e29000000007772000000008a1100000000740000000000863e00000000709a00000000827f000000006d68000000007eba000000006a48000000007b1900000000675500000000777a0000000064790000000073f4000000006198000000007075000000005ee6000000006d24000000005c4d0000000069eb0000000059d70000000066de0000000057880000000063ed00000000553a0000000060f70000000052ff000000005e350000000050c9000000005b92000000004eb700000000591a000000004c9a0000000056ca000000004ab00000000054730000000048e3000000005226000000004710000000004fea000000004553000000004dc20000000043c0000000004bb40000000042330000000049d10000000040780000000047e6000000003eca000000004616000000003d3d000000004460000000003bbf0000000042d4000000003a3200000000411b0000000038be000000003f4d00000000376f000000003db9000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify125 : check (it pt100 25) pt125 = true := by decide +kernel
theorem sound125 : Sound pt125 := transfer sound100 25 verify125

def pt150 : State := ⟨150,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x3735f9da700023a6a1da4000351cbc8900002250f456d0003317f90ce0002107e0f040003126e77230001fcb132510002f48f9b860001e9928e230002d7d0f9ea0001d742bc2e0002bc2ab74f0001c5a1726a0002a19261860001b4aa4fa5000287fd2bc40001a4552f4000026f6144500001949d7044000257b58c8200018573b81e000240f06c15000176c0887200022b094c25000168b27981000215f7c0ae00015b383ef0000201b3771b00014e3d55e70001ee34b04e000141c0d71f0001db73e308000135b5a8460001c969cd3800012a1eb35f0001b80f743700011efae4860001a75e2d000001144326730001974fc681000109f05901000187dd71f400010000e451000179018a0b0000f67005dd00016ab658010000ed3cc01000015cf6d05d0000e462312800014fbc9a510000dbdc7c9d0001430327d80000d3a735ac000136cc04270000cbb847c300012b0549280000c41e209000011fb127bb0000bccbf34d000114cb40480000b5bf2e1f00010a4f7d270000aef7d542000100399e410000a871d8e30000f685d4470000a2259e050000ed31759f00009c19eb250000e436b14600009645b40e0000db93509d000090a97a1b0000d343e54800008b450dfb0000cb4545710000861515990000c3945d3000008114596c0000bc2e365c00007c391fbf0000b50ffa420000779908a70000ae36ec4900007324df120000a7a0643300006edb3c230000a149dc6400006abadab500009b31022b000066c1f4c500009553435c000062ee1c4c00008fae7dc000005f3fba5600008a40849e00005bb4591900008507445100005849eb6b00008000ed00000054fd207e00007b2b2931000051d3d7d300007684554d00004ec89c1c0000720aa55500004bd881bb00006dbc63df00004905fb2f00006997f1f90000464e13c10000659ba4bc000043b151c1000061c607260000412c1d3900005e15932300003ec05f2e00005a88e3dd00003c6bafaf0000571ea0a100003a2d5ad8000053d57b000000380476fb000050ae4126000035efd8f700004da383bf000033eef7af00004ab644c100003201aae7000047e55fcf0000302688220000452fc45400002e5d06ae00004294677e00002ca42d88000040124b8500002af7aea100003da886060000295fb4a700003b561317000027d72a010000391a1cd10000265d3062000036f3c84d000024eebd4a000034e2439b0000238f4fad000032e4c3130000223d159c000030fa99b0000020f818a500002f22e2db00001fbf83f000002d5d045400001e92636300002ba8471800001d70894b00002a040ccb00001c598b270000286fb1ce00001b4cacda000026ea9a7d00001a4a1bf80000257435b300001950d7360000240bf4810000186125f0000022b149ea0000177a2cc700002163b89c0000169b898500002022be29000015c57dbb00001eede041000014f760bb00001dc4cc3800001431119200001ca6cb3600001371db4300001b9393af000012b9c31500001a8ac2b9000012089fca0000198be8ed0000115cff4900001896aa90000010b7f5a0000017aaab3f00001019f5a0000016c7909800000f80116b000015ed7e3200000eeda4ff0000151b28e800000e6073b700001450c06f00000dd8a98c0000138e014100000d55f2bd000012d28f1b00000cd7fba80000121e2aa400000c5eae3500001170909e00000be9c06b000010c97f5c00000b79546500001028b7b500000b0d231e00000f8dfd3300000aa4ea8900000ef914a800000a4034c700000e69c5ca000009df938e00000ddfd9ae00000982598200000d5b1e8b00000928c43900000cdb60fc000008d2344b00000c6070e10000087edeb800000bea1f910000082ed0f300000b784306000007e1a23700000b0ab80d00000797041c00000aa13dda0000074f8e2d00000a3bb9c60000070ac350000009da0584000006c875de0000097bfc7d00000688b2f4000009217b020000064b2ed6000008ca60d10000060ffc78000008768d98000005d6f02800000825dba30000059f4d1a000007d8304e0000056a6d6d0000078d6ebe00000537871d000007457afd00000506846c0000070039b2000004d75339000006bd90f7000004a9dac80000067d8bbe0000047dfa970000063fc84d00000453c6d40000060455630000042b09af000005cb1bb200000403f2db000005940729000003de48180000055f02b0000003ba07f00000052bfb6300000396e8b0000004fadbdc0000037543e8000004cb928f00000354cc550000049e0e690000033599ce00000472434d0000031783450000044815f7000002fa9a290000041f7d27000002deb19c000003f8677d000002c3d6c9000003d2c7a2000002aa0469000003ae914f000002911fef0000038bb3010000027923820000036a222500000261fb1f00000349d1cb0000024bba210000032ab63300000235f7c40000030cc3680000022155e6000002efeec30000020d7a09000002d42ce7000001fa562c000002b9741f000001e7e45d0000029fb9cd000001d612ec00000286f539000001c4f90e0000026f1d20000001b458e50000025827d4000001a47830000002420d140000019530b40000022cc5520000018678660000021853a900000178487f0000020499610000016a9981000001f19a520000015d6b82000001df52a500000150b473000001cdb64a000001448010000001bcc19f00000138bbb3000001ac6ee10000012d65b70000019cb68e000001226c5e0000018d93ae00000117e4f20000017f00890000010dbcc200000170f7ca00000103f2f4000001637476000000fa893f000001567127000000f1776000000149e985000000e8a0b30000013dd8d6000000e02946000001323a65000000d80cf3000001270a4e000000d03dd80000011c4447000000c8b88300000111e419000000c17b2e00000107e66c000000ba79ff000000fe472c000000b3c179000000f50324000000ad464c000000ec169a000000a70450000000e37e6d000000a0ff65000000db37b00000009b2ee9000000d33f4a000000959648000000cb93350000009033a5000000c42e950000008b0275000000bd0fb9000000860219000000b637fe0000008131f1000000af9cd70000007c8c65000000a93fe70000007814f7000000a31f1b00000073c6f60000009d38060000006f99a40000009788cb0000006b9a4d000000920ee400000067bd1e0000008cc89600000064078600000087b40800000060677c00000082ceeb0000005cf63a0000007e181100000059a4b0000000798d69000000566cc2000000752d5c0000005354de00000070f626000000505ba00000006ce6eb0000004d7f8200000068fdb70000004abb360000006538be0000004812a50000006197b60000004582420000005e18f5000000430a150000005aba4000000040a73e000000577b010000003e5c630000005459f40000003c239e00000051567600000039fe430000004e6f6400000037f04f0000004ba2ee00000035f58100000048f0e10000003408450000004657a40000003230c700000043d71600000030684b000000416ee60000002eb2000000003f1c290000002d0ba60000003cdea50000002b750a0000003ab61500000029e79d00000038a19f000000286d6200000036a06f00000027012600000034b21300000025a2b000000032d59f0000002450d7000000310a740000002309cc0000002f4fe400000021cf290000002da53500000020a06a0000002c0a560000001f77d00000002a7e410000001e5e6700000029000e0000001d4ea5000000278fe40000001c476f000000262cf10000001b4bd800000024d7190000001a5954000000238cf8000000196ed6000000224f2c000000188d3b000000211c7200000017b2cd0000001ff4ef00000016e0c90000001ed8360000001615fb0000001dc5690000001551bb0000001cbc8b00000014954b0000001bbd3100000013deea0000001ac6e4000000132c5000000019da1800000012837e00000018f51e00000011e0d500000018181d00000011428600000017435400000010a9fc0000001675f10000001017b200000015afca0000000f8aa800000014f0bb0000000f02e200000014386f0000000e7f8a0000001386b60000000e007e00000012db430000000d86d50000001235fe0000000d104800000011966a0000000c9eb800000010fcad0000000c30cf0000001068210000000bc7010000000fd8f80000000b60da0000000f4ede0000000afe640000000ec9be0000000a9f880000000e491c0000000a43ae0000000dcce800000009e9f50000000d55560000000994500000000ce1fc0000000940aa0000000c727c00000008f13f0000000c070c00000008a4c40000000b9f5e000000085a4b0000000b3b870000000812e30000000adab700000007cdd70000000a7d81000000078b3f0000000a2395000000074af400000009ccbe000000070d030000000978d000000006d0c80000000927ff00000006971900000008d9c6000000065ee9000000088e7b0000000628b80000000845a000000005f47c00000007ff6200000005c19300000007bbab000000059125000000077a080000000561e2000000073ad20000000534ac00000006fdc80000000508a800000006c2de00000004deae0000000689db00000004b5750000000652f4000000048e44000000061df700000004686d00000005ea6e00000004445500000005b93600000004213800000005897e00000003ff65000000055b5400000003de8e000000052ea000000003bef10000000503b400000003a08500000004da2700000003829c00000004b1f6000000036612000000048b09000000034a7e00000004658d000000032fd200000004413b000000031631000000041e3000000002fd2c00000003fc4000000002e53b00000003db8100000002ce1900000003bbe600000002b79b000000039d6200000002a1eb000000037fd2000000028c4300000003632e0000000278210000000347670000000264c1000000032ca00000000251cb0000000312ed000000023fe700000002f9d0000000022e9300000002e1b7000000021ddd00000002ca7f000000020d9c00000002b3ef00000001fdbf000000029dfd00000001ee7800000002888c00000001df8d00000002743a00000001d10e00000002608100000001c2f3000000024d5800000001b522000000023ade00000001a7c6000000022905000000019ae20000000217d0000000018e8e0000000207180000000182b400000001f6cc00000001776c00000001e6ef000000016c3500000001d7b70000000161ad00000001c8e900000001577c00000001ba81000000014d6a00000001ac9a0000000143dd000000019f38000000013abf00000001924c00000001319a0000000185c70000000129050000000179cb0000000120e7000000016e3700000001190700000001633400000001113a0000000158620000000109d4000000014da500000001028100000001437b00000000fb4900000001399700000000f410000000012ff100000000ed3300000001269b00000000e66b000000011dac00000000dfb60000000114ef00000000d920000000010c7900000000d2fd00000001042700000000cd4300000000fc0900000000c79100000000f42700000000c21b00000000ec6a00000000bcd100000000e4af00000000b7ca00000000dd2e00000000b2e600000000d5fa00000000ae3800000000cf3700000000a95e00000000c8cf00000000a4af00000000c2a800000000a06d00000000bcd0000000009c3600000000b75500000000980d00000000b20400000000942c00000000acde00000000906900000000a7ca000000008cab00000000a2e30000000088ee000000009e7500000000853a000000009a170000000081c50000000095c5000000007e420000000091cb000000007ae5000000008dd800000000776e0000000089df0000000074150000000086070000000070b9000000008262000000006d74000000007ec4000000006a6b000000007b2d0000000067780000000077a70000000064a900000000741d0000000061ef0000000070ad000000005f5b000000006d52000000005cd2000000006a29000000005a8500000000672100000000584d00000000643c0000000056260000000061680000000053f1000000005ec70000000051e5000000005c33000000004fe20000000059e0000000004df900000000579d000000004c0100000000556c000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify150 : check (it pt125 25) pt150 = true := by decide +kernel
theorem sound150 : Sound pt150 := transfer sound125 25 verify150

def pt175 : State := ⟨175,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x307b107b80001f06e3ea50002ea39b4300001dddc21000002cde1bbc70001cbf966b30002b29e29020001bac127990002986735870001aa20743200027f2d139600019a338543000266e8e0cd00018ade22f000024f9174de00017c1cc74e0002391d574900016de7f7ae00022383ecc80001603c174e00020ebd35450001530ba5cb0001fac0c7b30001464234cb0001e7871b8100013a0854100001d508ce4f00012e4f16860001c33e93990001230468ba0001b221a07100011827bbfa0001a1ab58f500010dad7325000191d55fd7000103984f720001829996310000f9e746c7000173f223650000f09418ac000165d9992a0000e798c23800015849ff0b0000def3b5d100014b3e61650000d6a0fd7b00013eb1bdb60000ce9f7c2b0001329fa7070000c6eb34d6000127028c630000bf80b57100011bd66ee80000b85c25610001111cab340000b174bc86000106c58b370000aad721840000fcd2fc6e0000a47809b90000f341291600009e555f7e0000ea0c7bbe0000986f045a0000e1313a0f000092c191b40000d8ac0c6700008d463a100000d07a9d4000008803316f0000c897d19a000082f03d8c0000c101b8c800007e0e28190000b9b5501c0000795c654f0000b2afd118000074d878d80000abee88ca0000707d78c30000a56eddcc00006c432d8300009f2e52a60000683c4c050000992a80fc0000645b943c0000936113de0000609fef2600008dcfd53a00005d0822e200008874bb4000005992b98b0000834d84240000563d81a400007e58511000005308ed4100007993396a00004ff2c2fc000074fc6ab800004cf94dd1000070924e1a00004a19977c00006c52d73c00004758c82e0000683c960a000044b21fd80000644df6dd0000422312050000608579e800003fadc20a00005ce1b31100003d4f9c83000059612bb200003b0911a0000056029c8a000038d71d03000052c4aef5000036bb3ccb00004fa629ce000034b37e3000004ca5de67000032bf2ea5000049c2a768000030dd90b4000046fd3a1f00002f0d8fe400004450d05d00002d4ebb4d000041be4d0800002ba0f4d400003f44afa600002a02f4bd00003ce309020000287449a200003a986f08000026f416e80000386402fb0000257ea12000003644f7250000241b14490000343a6780000022c4f37d00003243983c0000217b86630000305fc9210000203c1b6a00002e8e41ea00001f09c90700002cce4fad00001de2f15f00002b1f5abe00001cc7a05f000029809a3500001bb71ff1000027f186dc00001ab0917b000026717ffd000019b3dd44000024fffa8d000018c097cf0000239c66ff000017d628fb000022463c96000016f4b37d000020fcfc070000161b572e00001fc0276b0000154a506c00001e8f434700001480e9cd00001d69e15b000013bec3e900001c4f8f31000013041e5e00001b3fe153000012505f2500001a3a8f09000011a36c610000193ef803000010fcaa5d0000184cdb550000105c14f000001763e26000000fc1910e00001683ab3200000f2bd917000015abe54800000e9bde5e000014dc3fb000000e12059b000014146af500000d8bbecc0000135486a500000d0bf8570000129b6f6200000c90c6cf000011e94f9300000c1a45230000113debda00000ba8347d00001098f33200000b3a45c100000ffa2de300000ad067ac00000f6160e100000a6a5b4500000ece525600000a08387200000e40cb1d000009a9c6e300000db895c10000094ecc1100000d357e82000008f6e05e00000cb75406000008a280f700000c3de5bf000008511cc000000bc9082a00000802e55600000b588e09000007b751fb00000aec4d1b0000076e91f700000a841c8300000728ab7700000a1fd713000006e5471f000009bf5de7000006a4208100000962780900000665b990000009090e0300000629a48c000008b2fe56000005efbcac00000860289e000005b8087d000008106d920000058249a9000007c3b1160000054e942e00000779d6980000051cbde800000732bd08000004ec24de000006ee4d26000004bdf443000006ac6d5c000004917b2e0000066d051000000466a5770000062ffc3c0000043d680a000005f53c1d00000415aada000005bcce6a000003ef52a3000005865d36000003ca739900000551f592000003a6d9790000051f82d700000384afdb000004eef35c00000363c5d6000004c034950000034416ef0000049335fb00000325652100000467e48d00000307feee0000043e30f6000002eb9d11000004160c1d000002d057ad000003ef6b7c000002b609ff000003ca37050000029cc493000003a66696000002845d7e00000383eb160000026ce17b00000362b895000002564ccb00000342c46c00000240872b00000323ff100000022b8ce9000003065f56000002174a3f000002e9d9cc00000203d26c000002ce6401000001f0c7f9000002b3f3d7000001deb9710000029a7fa6000001cd59a700000281fd5b000001bc99810000026a64b6000001ac743300000253ac2e0000019cda7f0000023dcc1e0000018de1fc00000228bc720000017f52ca000002147485000001716c5800000200ed5c000001640c24000001ee201400000157293a000001dc0f9d0000014abd79000001caa08d0000013ec184000001b9d6bd000001333692000001a9ae6e0000012813320000019a1d280000011d61890000018b1fa50000011311440000017cb0e80000010921290000016eca3d000000ff83b7000001616764000000f64a7b000001548368000000ed6410000001481971000000e4cfd00000013c2527000000dc8f7900000130a1b1000000d49ba5000001258b6c000000ccdb630000011addf9000000c56eb5000001109565000000be522300000106ae20000000b778bc000000fd2483000000b0dfb9000000f3f4b8000000aa854b000000eb1bd5000000a45f7f000000e296320000009e79e6000000da614800000098ca2b000000d27985000000934c3b000000cadc3c0000008e0374000000c386da00000088e8ba000000bc76b800000083fea7000000b5a9d70000007f440b000000af1c240000007ab613000000a8cc09000000765236000000a2bac60000007218cb0000009cdf0b0000006e04b1000000973a2f0000006a18d600000091ca9e0000006651380000008c8de400000062a5e100000087827f0000005f229800000082a6290000005bbd010000007df779000000587a440000007974b2000000554a22000000751bdb00000052434a00000070ebee0000004f58c60000006ce3060000004c840e00000068ffe400000049cb530000006540be000000472d7e00000061a51600000044a9450000005e2af20000004239d40000005ad0f40000003fe2940000005796c30000003da085000000547ad30000003b740e000000517b49000000395a1c0000004e97aa0000003754f90000004bceb7000000355f9e000000491fda000000337b20000000468a4100000031ab71000000440c340000002fed0a00000041a58a0000002e3ab50000003f54e20000002c9b400000003d1a070000002b08f10000003af4da0000002986b100000038e2a800000028125f00000036e34800000026abd500000034f67f000000254d22000000331b7e00000023ffd100000031518c00000022bebe0000002f9840000000218a000000002deee8000000205ff90000002c54ce0000001f3f2c0000002ac99d0000001e2924000000294c570000001d1dab00000027dd1a0000001c17b5000000267b020000001b1f7b0000002525360000001a2ff500000023dbe000000019479a000000229e3b00000018690f000000216c3a0000001792610000002044aa00000016c2c40000001f280600000015fb130000001e15340000001539ed0000001d0c530000001480640000001c0d1100000013cd010000001b1693000000131f440000001a28eb00000012785e0000001943bb00000011d6650000001866a10000001138240000001791f600000010a25e00000016c44300000010124900000015fda40000000f85a3000000153e560000000efe590000001485970000000e7c9000000013d3500000000dff8b0000001327540000000d87130000001281620000000d128c00000011e14c0000000ca1750000001146cd0000000c353800000010b1cc0000000bcbb20000001021f30000000b66bf0000000f97430000000b050a0000000f11240000000aa6e80000000e8fdc0000000a4bda0000000e132e00000009f41e0000000d9ae2000000099f7d0000000d268a000000094dab0000000cb64000000008fdb50000000c4a1300000008b1690000000be19b0000000866cd0000000b7cb9000000081ffd0000000b1b5400000007dbd60000000abd5400000007991e0000000a62de00000007592b0000000a0b0f000000071b3b00000009b67200000006df970000000964d000000006a5ee0000000915e2000000066e5b00000008c9950000000638760000000880250000000604c10000000838e400000005d21500000007f45300000005a17800000007b2090000000572c30000000771f500000005450800000007343400000005196000000006f86500000004ef2a00000006bec200000004c6c70000000686d7000000049f730000000651260000000479c6000000061d2d0000000454fc00000005eab100000004320800000005ba2e000000041029000000058b5500000003efb3000000055e3d00000003d03600000005322e00000003b1be0000000507df00000003943800000004df180000000377af00000004b7ac000000035c040000000491480000000340f9000000046c370000000327420000000448a5000000030e5700000004260300000002f61c00000004046d00000002ded900000003e41e00000002c85f00000003c4cc00000002b2c100000003a692000000029d9a0000000389690000000288ff000000036d2000000002759e00000003518b00000002623d0000000336fd000000025022000000031d65000000023ec80000000304a4000000022de200000002ecaa000000021dd900000002d59c000000020de600000002bf3600000001fe7900000002a94f00000001ef7c0000000293ff00000001e0ee000000027f9700000001d2d6000000026bcb00000001c4fd0000000258d700000001b76f00000002466f00000001aa4f00000002347a000000019da300000002236800000001918a0000000212ae0000000185d3000000020264000000017a9e00000001f284000000016ff500000001e33d0000000165d000000001d45d000000015b8000000001c5c200000001519800000001b7d400000001484e00000001aa2c000000013f40000000019d320000000136810000000190a9000000012e0300000001847a0000000125e90000000178b3000000011e3f000000016db60000000116a20000000162c1000000010f5f000000015831000000010845000000014dc100000001013c0000000143a900000000fa38000000013a2c00000000f32e00000001309c00000000ec6200000001277d00000000e5e9000000011e9200000000df6e00000001160800000000d903000000010d9200000000d30b00000001056300000000cd7500000000fd3d00000000c80500000000f56400000000c2a000000000ed9800000000bd8200000000e5ef00000000b8c000000000de5100000000b41700000000d70300000000af6e00000000d03e00000000aacc00000000c9e500000000a62e00000000c3d300000000a1d700000000be03000000009deb00000000b8bf0000000099c500000000b3a40000000095dd00000000ae9200000000923500000000a976000000008ea700000000a4b1000000008b0200000000a04d000000008777000000009c040000000083d00000000097b20000000080800000000093b8000000007d2c000000008ff60000000079da000000008c2f00000000767100000000885f00000000732e000000008490000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify175 : check (it pt150 25) pt175 = true := by decide +kernel
theorem sound175 : Sound pt175 := transfer sound150 25 verify175

def pt200 : State := ⟨200,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x2b6e75d910001b8cf74af00029c85a8ec0001a8553912000283251c3b00019876610200026abbea350001892eb853000253431eb600017a6d8e4500023cac95aa00016c4b993b000226f226da00015eb047bd0002120ba165000151981e400001fdf08ba4000144fc99f30001ea9932bf000138daa4180001d7fe6e6000012d260b760001c618b814000121ccde7e0001b4e1527c000116f30ce10001a451a27000010c8b26600001946320040001028597b70001850fb7940000f8e1543c000176517f4d0000ef9482af00016822c57f0000e6a154aa00015a7e100c0000de06f6e000014d5e23d10000d5bff170000140be25160000cdc6c44300013498bbff0000c61a0f80000128e97a510000beb688ff00011dabe4860000b79afbf6000112dc05140000b0c4030800010874e0ca0000aa2e6daf0000fe72e4530000a3d6e4310000f4d748b700009db5aac90000eb93fc40000097d5e1490000e2aab99a0000922da0590000da18123600008cbaeda20000d1d8d0f50000877dbfc40000c9e99fac0000827320ce0000c247808b00007d94dc0e0000baf05cfd000078e89dbc0000b3dfa2e00000746714130000ad1395f400007010da4b0000a689848000006be576d90000a03ef2b2000067e2d83100009a31763f000064047dae0000945ebbab000060432d0d00008ec4887600005caf832f00008960b6b00000593da50e000084312fe4000055ecce9700007f33f976000052bbac3a00007a67405500004fa9192c000075c8ff6d00004cb3234c000071578a09000049da1e7700006d112aea0000471c118e000068f4404e00004477919d000064ff5e5b000041e9e2c000006130af4100003f77a60a00005d86e9b600003d1ca99e00005a00a44000003ad693570000569c8728000038a768c4000053594c3f0000368cd16a00005035a41f00003487222800004d30696700003293ca1b00004a4869ce000030b406a40000477c8cb800002ee62079000044cbc2e700002d297d3700004235064200002b7d628c00003fb8f95c000029e0ef3100003d53552800002853b8bb00003b04e516000026d5a78d000038ccc3b8000025658ef6000036aa1adc000024031a2f0000349c18ff000022ad876e000032a1f6af000021617745000030bafb9a00002025533300002ee65b8500001ef5158800002d236e1000001dd021c900002b71875400001cb41133000029d0024a00001ba3a2fa0000283e3e9600001a9d66fc000026bbb485000019a169f700002547b02e000018af0bba000023e1b864000017c58546000022893d3f000016e4bc720000213dc22b0000160c5f5800001ffec6700000153bd3b000001ecbcfa50000147346f900001da46bac000013b1f4c800001c8829ea000012f8017100001b769b8d00001244d85100001a6f5dd0000011981d81000019720a1a000010f2126a0000187e40490000105224d900001793bf1b00000fb83ec0000016b1f6f300000f23db45000015d8addd00000e94f67400001507962700000e0b713c0000143e584500000d862fd40000137cabf600000d060a47000012c248d800000c8b56450000120ee7ae00000c13cef400001162a50600000ba21301000010bc7b9a00000b3467fd0000101c914100000acae5bf00000f82b11600000a6558b900000eee925200000a03794500000e600308000009a5331800000dd6ce5a0000094a52c600000d52c09e000008f2f0fb00000cd3a81f0000089ed62800000c59552c0000084dcd2f00000be39962000007ff7f8400000b72487b000007b45f5a00000b0536f70000076be41400000a9c3dd50000072639da00000a3734a3000006e2e823000009d5f546000006a21d65000009785b2700000663da140000091e44d500000627cfd5000008c796df000005edc3a1000008741e10000005b628af00000823c55f000005809e7b000007d66ec20000054d03e20000078bfd4f0000051b623600000744553a000004eb8139000006ff5d06000004bd6d4e000006bcfb1a00000491009d0000067d11d100000465adb80000063f8c390000043c800700000604537c00000414db5a000005cb5192000003eeac940000059470fc000003c9e9e80000055f9d5e000003a67f3f0000052cdf7000000384504b000004fbe9cd000003637214000004ccc87c00000343b5900000049f68ae00000325417900000473bac400000307ea0e00000449adea000002ebab39000004213376000002d04b7d000003fa3a46000002b61351000003d4b49c0000029cc353000003b094f200000284722c0000038dd1eb0000026cfb840000036c55e4000002566fe30000034c199000000240ab050000032d0f680000022bb7d70000030f2cb900000217926d000002f267f10000020423eb000002d6b325000001f169ab000002bc061f000001df5460000002a2569f000001cdf35f000002899b4c000001bcf40300000271cb01000001acd4ef0000025add3c0000019d508700000244c8c40000018e5ab80000022f86520000017fef4d0000021b0d410000017201010000020756d900000164a2ad000001f45bcc00000157a2f6000001e214360000014b3885000001d07a0b0000013f4586000001bf86f000000133c1d9000001af3da300000128a80f0000019f85550000011df1a10000019061ad000001139fa200000181cf3800000109aafe00000173c49f000001001c1b000001663eeb000000f6e4ef00000159399a000000ee03a10000014caed2000000e56b05000001409a8d000000dd2b1100000134f872000000d534c300000129c424000000cd87f60000011ef9ac000000c626810000011494b3000000bf09f70000010a9201000000b81ae200000100edae000000b175ed000000f7a41c000000ab1864000000eeb234000000a4f717000000e614860000009f0f2c000000ddc7c8000000995f54000000d5c94700000093de8e000000ce15bc0000008e96c4000000c6aafc000000897eba000000bf859f000000849369000000b8a3750000007fd810000000b201de0000007b4689000000ab9ea700000076e029000000a5783800000072a4b50000009f8aab0000006e90b600000099d4940000006aa26900000094572d00000066d9a00000008f09e60000006331ad00000089ee2b0000005fadf10000008502530000005c4a9100000080445600000059005f0000007bb2c000000055d97d000000774ba100000052cde8000000730db20000004fe14c0000006ef74a0000004d05230000006b06cb0000004a4db2000000673b2800000047af6f0000006392af000000452531000000600c5d00000042b3740000005ca67c000000405a0900000059609a0000003e177a0000005638fd0000003be7b5000000532e6e00000039cd5600000050408c00000037c5910000004d6e0e00000035d1140000004ab51800000033ed4400000048155e000000321c75000000458dcf0000003059dc000000431dc50000002ea6cf00000040c4900000002d06210000003e809f0000002b74aa0000003c51de00000029ee200000003a36fa000000287870000000382fd8000000270ebc000000363c5200000025b34b0000003459de00000024645800000032887d00000023221e00000030c7ed00000021e6ef0000002f175f00000020bb1d0000002d76410000001f998a0000002be4410000001e835e0000002a60a20000001d76eb00000028ead60000001c72f90000002782810000001b788f0000002626bb0000001a87f700000024d7ad000000199c3800000023948900000018bc4e000000225c8400000017e3fa000000212fc8000000171227000000200da20000001649650000001ef60c0000001587a10000001de7dd00000014cc640000001ce39f0000001418530000001be83b0000001369cc0000001af5df00000012c2540000001a0c35000000122008000000192a8f0000001182fa0000001850df00000010ec04000000177ee600000010597000000016b43b0000000fca1000000015f1480000000f42870000001534980000000ec024000000147e590000000e411c00000013cebc0000000dc6cb0000001325150000000d512600000012815a0000000cdfa400000011e3560000000c724a000000114ac50000000c089e00000010b78f0000000ba2030000001029760000000b3fe70000000fa05b0000000ae0270000000f1be50000000a84620000000e9c210000000a2b8a0000000e209400000009d5e50000000da96700000009831f0000000d36600000000933870000000cc77800000008e6a70000000c5c09000000089c070000000bf4650000000853560000000b9078000000080df80000000b2fed00000007ca130000000ad29b00000007895a0000000a7899000000074ade0000000a219b000000070e0d00000009cdd600000006d380000000097c91000000069ad8000000092e1800000006646900000008e271000000062fbe00000008993a00000005fcd200000008526800000005cb39000000080e10000000059beb00000007cc18000000056dd4000000078c38000000054128000000074e8a00000005163300000007131400000004eca600000006d99000000004c50300000006a1bc000000049e5b000000066c1000000004795600000006381f0000000455970000000605f600000004336d00000005d5230000000411c900000005a65400000003f1b800000005793400000003d28d000000054d2d00000003b4cb0000000522c500000003981100000004f9bc000000037be900000004d25b00000003608100000004abf40000000346250000000486d8000000032ccb0000000462c40000000313da00000004403d00000002fc0c000000041e9a00000002e4df00000003fe0700000002cebd00000003de5a00000002b94d00000003bfea00000002a45a00000003a27b000000029040000000038610000000027cc3000000036a63000000026a03000000034f65000000025833000000033577000000024682000000031c7900000002360900000003044700000002263d00000002ecbb00000002168e00000002d65a00000002077700000002c05800000001f86300000002aadb00000001e9ea0000000295dd00000001dbe300000002818400000001ce2f000000026e5500000001c0c1000000025b7400000001b37700000002496d00000001a6a50000000237d4000000019a870000000226fb000000018eb900000002169c00000001839b0000000206800000000178b700000001f6b2000000016e7e00000001e7780000000164b700000001d8e5000000015b2b00000001ca6c00000001514d00000001bc4e00000001485200000001aec3000000013fa700000001a1cf00000001372100000001956a000000012ee800000001895c000000012725000000017da6000000011fb300000001728e00000001183f00000001681a000000011104000000015d84000000010a5f00000001531a00000001037500000001491b00000000fc8f000000013f7e00000000f5a100000001363400000000eef4000000012ccd00000000e8520000000123e700000000e233000000011b1800000000dbea0000000112ac00000000d5bb000000010a4d00000000d06600000001022a00000000cb1000000000fa1900000000c5d500000000f24400000000c09300000000ea7800000000bbba00000000e2cf00000000b79400000000db4a00000000b2f000000000d41f00000000ae7100000000cdb200000000a9cf00000000c79100000000a57000000000c1c000000000a17a00000000bc2c000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify200 : check (it pt175 25) pt200 = true := by decide +kernel
theorem sound200 : Sound pt200 := transfer sound175 25 verify200

def pt225 : State := ⟨270,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x221892c1100015052a3a400020cdb7ee6000143c70e320001f8f729c9000137b196270001e5d47a2a00012c0f0b570001d36e04ef000120d2b3e70001c1b8b7d60001160e0afa0001b0afcaa200010bb12fcb0001a04cc54c000101b80d64000190890ef20000f81d99eb0001815ea1bd0000eedf1f9b000172c7e7280000e5f34a33000164bef6390000dd4e01a30001573e8c140000d50997f700014a4180e10000cd1bed7e00013dc2b2020000c5790acb000131bd621d0000be1f208f0001262cf0090000b708cc6f00011b0ce98d0000b036a2cc0001105902b50000a9a7fc2c0001060d21090000a358535e0000fc2579bd00009d43f93e0000f29de00f0000976a2cf30000e972d7cf000091c81fd80000e0a0e0d900008c5cdb130000d824e41b0000872512720000cffaf7be0000821f64600000c8204ddc00007d495e180000c095e0320000789ca9130000b950a85600007421b5e20000b251ff8d00006fd066bc0000ab97381600006ba889c40000a51dd146000067a95d5d00009ee32a9c000063d0b4d9000098e4eea5000060197784000093217b6700005c88587700008d953d69000059180cab0000883ed738000055c8bfb60000831c2bc40000529a0a6700007e2b4a7200004f89f3010000796a504500004c95baa0000074d76882000049b7e02600007070d605000046fcccf900006c34ec300000445b8529000068220306000041d2ef1f00006436907b00003f62f4e400006071275700003d0a48d500005cd0328800003ac7724e00005952604a0000389a7222000055f65bcb000036820789000052badad90000347d4aaf00004f9ec1ad0000328a00a900004ca0a00c000030ab98cc000049bf74f200002ede5fda000046fa239400002d21a48a0000444f9e2400002b765118000041bee6f7000029daa8f300003f46f5810000284ebabb00003ce6e4f4000026d0c5de00003a9dc61900002561d9b40000386abbbc000024008b090000364cf125000022ac3f030000344399f1000021649c4f0000324f37010000202907d90000306c6a5400001ef90e7500002e9bd5f700001dd4a81000002cdcc42d00001cba9b1500002b2e8e2500001bab4e0100002990903d00001aa5cdbe000028022c6e000019a789c500002682d3b9000018b55eaf00002511e4d5000017cc5253000023aedcf1000016ebf92b00002259340d00001612678800002110694200001541a93500001fd3ff5600001478bb7000001ea38b08000013b7b73e00001d7e7ebd000012fe0e9400001c647c020000124b297d00001b5512320000119ecbbb00001a4fde98000010f8f5a8000019547d3d000010592aa3000018628cda00000fbf77c900001779b51000000f2b33d6000016999c6900000e9c98df000015c1ed0d00000e1337ec000014f258c800000d8ebf000000142a8fe600000d0f4ec20000136a467100000c948ccf000012b14a3100000c1e7af1000011ff295e00000bac99b400001153b7a400000b3ecf40000010aeb74700000ad534940000100fe3f700000a6eeb4700000f77054400000a0c89b700000ee3e233000009ae425600000e56425000000952680100000dce3cda000008fb0d8100000d4b0427000008a6cfbe00000cccb5c200000855b1b700000c5328d3000008079e6c00000bde2382000007bc687b00000b6d7f3a00000773f65500000b0112450000072e125900000a98b3c3000006ead73200000a343cce000006aa3404000009d388240000066bed3a0000097670b90000062faf4d0000091cd453000005f5e04c000008c69067000005be1fea0000087386060000058889200000082395ea00000554b2ad000007d6a1b600000522ceab0000078c8d0d000004f2e2bd000007453de2000004c4a37b000007009e7a00000497ec6d000006be865d0000046d16200000067ee54800000443dbe400000641a32a0000041c153b00000606a9c1000003f5d9be000005cde2c4000003d0f0d8000005973a9d000003ad714b000005629d030000038b30aa0000052ff28500000369d153000004ff2ae20000034a12dd000004d033b50000032b8193000004a2fbd80000030e175f000004777267000002f1bd810000044d873c000002d66c5e000004254155000002bc0d29000003fe6340000002a2b6f6000003d8f6c20000028a39b8000003b4ed4a00000272bd25000003923a450000025c146b00000370d0dd0000024649c100000350a51700000231256a00000331a9780000021ce2d700000313d352000002095098000002f7181a000001f6883b000002db7081000001e46251000002c0cb58000001d2f1f0000002a722f2000001c219310000028e6c82000001b1e564000002769fda000001a24bd50000025fb5870000019343ff00000249a28000000184c1f100000234601800000176be540000021fe6490000016946c30000020c2dd80000015c1d86000001f92f9f0000014f9ff0000001e6e4ee000001439879000001d54674000001380335000001c44e4a0000012cd489000001b3f5b00000012204fe000001a4375500000117a75f000001950d910000010d919000000186721000000103e870000001786006000000fa9fd90000016ad255000000f1b1270000015dcb81000000e90e660000015137af000000e0be77000001451a09000000d8b8b1000001396fac000000d0fdd40000012e3104000000c98e0e000001235be3000000c2642e00000118ecb8000000bb77e00000010edf06000000b4c875000001052f73000000ae5b1a000000fbda7d000000a826a7000000f2dcda000000a22b62000000ea33600000009c6c81000000e1dac500000096e0d2000000d9d02c00000091775f000000d210c50000008c4a0f000000ca99970000008751a9000000c3683d00000082889c000000bc7a300000007dec03000000b5cc48000000797a56000000af5ccc000000752ee9000000a92906000000711211000000a32f590000006d18be0000009d6d030000006941b100000097e035000000658f520000009286e700000061fec40000008d5f5c0000005e8e5600000088685d0000005b3e26000000839e84000000580c220000007f00e400000054f7610000007a90840000005200d80000007646940000004f22f400000072242e0000004c60db0000006e27f900000049b98b0000006a5080000000472465000000669c8700000044aad3000000630a890000004245af0000005f996f0000003ff8ee0000005c48070000003dba260000005914f50000003b95cc00000055ff6b00000039861700000053060700000037870700000050280c0000003599550000004d641600000033bdaf0000004ab9cc00000031f5ef0000004827c4000000303d0500000045ad190000002e93850000004349710000002cf81000000040fbcd0000002b6e4b0000003ec2b000000029f1c50000003c9de00000002882490000003a8c8a000000271e1f000000388e2400000025c76700000036a220000000247e0800000034c735000000233ee800000032fd52000000220bb800000031437600000020e55e0000002f997b0000001fc5320000002dff4e0000001eb31a0000002c72dc0000001daa850000002af4250000001cab000000002983050000001baed5000000281ed40000001ac24200000026c70e00000019de06000000257b6900000018ff94000000243b68000000182b4f000000230692000000175d3f00000021dc9d00000016938d00000020bcd100000015d4620000001fa7460000001518fb0000001e9b6a0000001465bd0000001d987e00000013b97b0000001c9ebc0000001312c30000001bad7d0000001271c40000001ac4d800000011d64000000019e3cf00000011411c000000190adb00000010affe0000001839220000001023f8000000176eb90000000f9d8000000016ab6e0000000f1aec00000015ee9a0000000e9c2d0000001538480000000e23260000001488370000000dadb700000013de200000000d3a75000000133a530000000cccd4000000129ba60000000c63ac0000001202370000000bfce5000000116e420000000b99f000000010df2a0000000b3b100000001054f00000000adece0000000fcf610000000a86450000000f4e480000000a30840000000ed19500000009dccb0000000e5910000000098d090000000de4a1000000093eef0000000d741200000008f46d0000000d075b00000008ac110000000c9e230000000865fa0000000c387e0000000822da0000000bd65100000007e1b40000000b777500000007a2f10000000b1b8e0000000765b70000000ac2b40000000729990000000a6d1000000006f0070000000a1a1800000006b7c200000009c9f000000006827e000000097c63000000064ec3000000093165000000061c5d00000008e90e00000005ebbf00000008a2bb00000005bc91000000085ed7000000058fac000000081d370000000563bb00000007dd9400000005390c00000007a00f00000005107f00000007649a00000004e94b000000072b0a00000004c2fe00000006f353000000049e4100000006bd7e000000047b0c0000000689640000000458e20000000656e900000004388600000006260d00000004189400000005f6f300000003fa2000000005c93200000003dca1000000059cee00000003c0100000000571fd00000003a3e60000000548a10000000388da0000000520a7000000036ed000000004f98800000003559000000004d3d4000000033d4100000004af66000000032513000000048c42000000030df20000000469e700000002f76600000004489500000002e1a800000004282600000002cc560000000408fe00000002b82c00000003eacd00000002a4ac00000003cd6900000002920e00000003b0bb000000027fa100000003951d000000026e10000000037a62000000025d25000000036073000000024d3200000003471e000000023d9f000000032e9f000000022f010000000316f7000000021fda00000003001900000002115c00000002e9e000000002038c00000002d43d00000001f5ae00000002bf9000000001e83500000002ab2a00000001daf100000002973200000001ce030000000283a500000001c1690000000270c800000001b4cf000000025ef400000001a8a8000000024d4a000000019cba000000023c670000000191a4000000022bd4000000018770000000021bf7000000017d22000000020c7700000001735b00000001fd290000000169f300000001ee200000000160d100000001df9f00000001582800000001d1b9000000014fad00000001c3e800000001474e00000001b668000000013f3700000001a96f000000013728000000019d41000000012fb800000001916d0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify225 : check (it pt200 25) pt225 = true := by decide +kernel
theorem sound225 : Sound pt225 := transfer sound200 25 verify225

def pt250 : State := ⟨593,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x119e7d58f00009c1da7ff00010f4de25000009659b5e10001051aa14f000090cba8040000fb4a30f700008b72cde80000f1d9c71c00008647c5700000e8c3d4dd0000815278d50000e005cb9900007c8e79210000d79c7178000077f670ea0000cf8463bf0000738a84890000c7ba9a4800006f4932930000c03c39db00006b2d38de0000b9064c130000673083030000b21610dc00006360bc640000ab68ef2f00005fb946bb0000a4fc493e00005c3358f600009ecdbd85000058ced022000098daf41900005589d7c80000932198a300005262d9d900008d9f871400004f5b599200008852a1ff00004c71408600008339033d000049a1ccf600007e508a6d000046ecdadd0000799770b300004451d5510000750be6b6000041d071f4000070ac609200003f66263000006c76de4f00003d12d3c200006869f49500003ad5eef2000064862886000038ab3dec000060c5cd2a00003697f4cd00005d29998c000034976e37000059b02dc3000032aa430f000056584918000030cf6f20000053208c3100002f067c7d00005007c5f400002d4d884e00004d0d232f00002ba4fcfe00004a2ed27100002a0c2c080000476c1fad000028825b09000044c3f8aa0000270726e600004235586b0000259a929100003fbf51550000243af51d00003d60ed24000022e497fb00003b194f150000219eb849000038e7979c00002065040c000036caefc100001f360a53000034c28ba600001e12a9bc000032cdb90200001cfa5238000030eba03600001beb894400002f1b956500001ae7488900002d5cecbe000019ec515d00002baefd86000018fa34e600002a1138c1000018108dba00002882debe000017308e82000027036d9400001657f91e00002592514c000015876ae90000242f03d1000014bee5d1000022d90373000013fd73c30000218fc68a00001343aed900002052d72a0000129032aa00001f21be02000011e39d3500001dfc05710000113db43200001ce143030000109d908000001bd10f3a00001003765500001acbaa0400000f6f0094000019cf590000000edf80fa000018dc6f6f00000e55f5ab000017f28ea600000dd119260000171162f100000d50c58d00001638984900000cd577f100001567de7500000c5d544b0000149eea7400000beafb0a000013dd6afe00000b7cac41000013231cd000000b1282d40000126fb8fc00000aab9844000011c2ff6200000a48bf1e0000111cae3d000009e961170000107c90aa0000098dc13100000fe25c95000009359d1500000f4de129000008e0b7cd00000ebee5d40000088ec19c00000e3537900000083fdc5b00000db0a2e6000007f3d0ee00000d30f791000007aaa0ee00000cb6059800000763e92d00000c3f9fa300000720076c00000bcd9c3f000006de651c00000b5fcf8d0000069f588a00000af6144e000006625c6200000a903f7e00000627b05600000a2e39a6000005ef65fd000009cfc766000005b8e6cf00000974d1230000058448db0000091d390900000551c856000008c8d8c300000520c20d0000087795cc000004f1904200000829509c000004c43cf3000007dded340000049833830000079578ab0000046e3b3d0000074f868a00000445c3820000070c274e0000041eab39000006cb45f8000003f915b00000068cc37a000003d4ee30000006508d38000003b20ea9000006168c280000039055b5000005deac930000036fda02000005a8d9ca00000350b25e000005750083000003329125000005430d2e00000315782100000512ef2e000002f9948d000004e4937a000002dea930000004b7e994000002c4a8c70000048ce29f000002ab9ce0000004636e0c000002936d210000043b7cee0000027c36ad0000041500d600000265ba31000003efefd3000002500e6f000003cc33cc0000023b5139000003a9c4fc0000022736aa00000388962c00000213e163000003689c2e000002015a2900000349cb74000001ef3e0a0000032c19ae000001dde9340000030f7c1a000001cd4471000002f3e617000001bcd2af000002d94fef000001ad55ad000002bfaff20000019e68f2000002a6fd200000018fe53e0000028f2e7f00000181fd32000002783c340000017491c6000002622a12000001678a7d0000024cd7660000015b15920000023848ff0000014efe08000002247829000001436191000002115e160000013839f2000001fef3e50000012d6ebc000001ed338400000122f43e000001dc15ed00000118dd8b000001cb95e80000010f236d000001bbad6400000105d538000001ac5876000000fcc69a0000019d8e28000000f41cf60000018f4c5e000000ebb1ca000001818b99000000e39dbe0000017448c0000000dbcfe4000001677fe2000000d44b1a0000015b2bed000000cd073f0000014f477c000000c6019700000143cf94000000bf3fc600000138c06d000000b8a2940000012e169b000000b258d500000123ccd9000000ac439d00000119e065000000a66814000001104e8d000000a0c12d0000010713d90000009b48b6000000fe2bf7000000960746000000f5952a00000090ebe8000000ed4bf10000008c04cb000000e54de500000087482a000000dd97bd00000082b6f9000000d62b4c0000007e539f000000cefdb30000007a15e7000000c810e700000075fa26000000c16383000000720d17000000baf0e20000006e3ab3000000b4b84e0000006a94d3000000aeb7ac000000670a74000000a8ecbe000000639a2f000000a3559a000000604ec70000009df0960000005d18f700000098bbc30000005a03ed00000093b586000000570c530000008edbf20000005430320000008a2d3e00000051612c00000085a8120000004eb4d6000000814ae50000004c22a70000007d145d00000049a1dd000000790316000000473c5600000075156800000044e5c2000000714a7000000042aac20000006da09f0000004081ed0000006a17420000003e64a400000066acb70000003c62b30000006360290000003a70c300000060304a0000003888b10000005d1c7900000036ba850000005a23da00000034f2430000005744b0000000333ee5000000547e76000000319c7a00000051d1e20000002ffe430000004f3b080000002e7ba60000004cba770000002d032d0000004a4fac0000002b8fad00000047f9b70000002a318100000045b80200000028dc070000004389c6000000278ef6000000416e3d0000002655030000003f64df000000251e790000003d6cf100000023f3130000003b860500000022d84100000039af7300000021c4be00000037e89400000020b6850000003630bb0000001fb74f0000003487b10000001ebdfb00000032ecbb0000001dcab4000000315f520000001ce3010000002fdf250000001c03d40000002e6bd20000001b2ac70000002d04410000001a5c330000002ba8960000001991bd0000002a581800000018c9ab0000002912ba000000180f7600000027d81100000017590d00000026a75500000016a3b000000025807e00000015f9660000002462f20000001556c4000000234ed100000014b2f50000002244010000001417d600000021413a00000013832300000020468600000012f3870000001f53df00000012651b0000001e68d000000011dbdc0000001d850e00000011589e0000001ca87700000010d9bb0000001bd2c9000000105e740000001b03ba0000000fe71a0000001a3b2c0000000f71060000001978d00000000f038900000018bca30000000e955b0000001806500000000e2d720000001755650000000dc7ef00000016aa0a0000000d65bc0000001603d30000000d06ce0000001562d10000000caa4800000014c6780000000c5169000000142f110000000bfaeb000000139c1a0000000ba7be000000130dab0000000b559a0000001283a60000000b066500000011fdaf0000000aba64000000117bc90000000a6eb000000010fdde0000000a275f0000001083a900000009dfe8000000100d67000000099c980000000f9a56000000095b470000000f2a94000000091d5a0000000ebe3e00000008df6e0000000e54fe00000008a15a0000000deedc0000000868f10000000d8bbb0000000831e60000000d2b7e00000007fb9d0000000cce2400000007c7ba0000000c73730000000792b70000000c1b57000000075f100000000bc5c0000000072fa00000000b72b900000006fdbc0000000b21f300000006cf3a0000000ad39900000006a3e70000000a87930000000677250000000a3dba000000064d7700000009f5cd0000000623ce00000009afdb00000005f907000000096bf400000005d1a20000000929d700000005ab1400000008e9ac00000005849700000008ab20000000056166000000086e3f000000053dbb00000008332e000000051aae00000007f97800000004fa5500000007c17b00000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify250 : check (it pt225 25) pt250 = true := by decide +kernel
theorem sound250 : Sound pt250 := transfer sound225 25 verify250

def pt275 : State := ⟨1330,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x8476570c00003d29cb2a00007f985a6a00003afa4d1500007ae8c9cd000038d84de900007665f051000036ce6bdf0000720e9de2000034d64a6300006de04f5a000032f2054b000069d9c5b00000312185ff000065f9a5fd00002f60fff60000623e7a2400002db154df00005ea6c20a00002c1129c400005b31437000002a7f3096000057dcc212000028f71063000054a7d78b0000277fead8000051916c9400002618160800004e98637c000024bcba8c00004bbb87210000236e50cf000048f9d7ff0000222bd3a5000046526247000020f4c5b7000043c4085800001fc9d9180000414de10b00001ea9a05100003eef2c7a00001d92687800003ca6cfdc00001c85782100003a7412fe00001b82b579000038561f3c00001a88df390000364c44ff00001998dee6000034559d9d000018b0f779000032718090000017d1bd83000030a03ef0000016f9382400002edf265f0000162a3bf800002d2e9980000015612c0800002b8df9560000149fd66f000029fcb984000013e55c570000287a33c100001331fe4d00002705e8ba0000128536260000259f7093000011ddf39500002445f4820000113d7cc1000022f9348b000010a26ced000021b8a96c0000100ceb5400002083d54f00000f7cbe4500001f5a578f00000ef1931400001e3bbb9e00000e6a32d100001d27a17000000de91c5900001c1d9e7500000d6d0ce200001b1d531f00000cf4c03900001a265e8700000c8113430000193877f300000c115cce0000185334fc00000ba5515f000017764abf00000b3d8f41000016a1679c00000ad91e0a000015d4494000000a7895150000150ea0bb00000a1ad6c4000014501c48000009c11e1e00001398852d0000096a4a71000012e7916f0000091647f20000123d0dfd000008c54c9700001198b9dd00000877547c000010fa4f4b0000082c1c3200001061a753000007e3c0d200000fce85310000079dc1d600000f40ab010000075a9d3d00000eb7f11600000719825400000e3431f7000006dab00100000db57a960000069e44ee00000d3b041b0000066411a900000cc4fcc50000062bd75700000c532d1e000005f5a3a300000be5793f000005c1247800000b7bb9060000058eb4d700000b15c1880000055d31ab00000ab377460000052e4fc300000a54b47f00000500cffc000009f955e7000004d51cae000009a13c1e000004aa918f0000094c4a9800000481fc43000008fa63220000045a8488000008ab69b200000434605b0000085f41720000040fd51300000815cd8b000003ec9947000007cef9a8000003ca82060000078aac2a000003a9beb700000748ca060000038a184500000709423c0000036b6cd5000006cbfbfe0000034dd6ed00000690e0bb000003319cd000000657e01000000315fbca00000620e47e000002fb8cba000005ebdb12000002e231b5000005b8b0ea000002c9535a000005875cb8000002b1af9b00000557c14b0000029ac54500000529d33e000002848de2000004fd86e90000026f4373000004d2c5570000025a98c4000004a98708000002465ce200000481baac0000023350d80000045b52920000022079000000043657a60000020e94dc0000041293f3000001fd783b000003f00df2000001ecb55f000003cebdc7000001dc8774000003ae959c000001cd167b0000038f8a5e000001bdf57f00000371935d000001af83cd00000354a60a000001a1719800000338b79b00000193e9bb0000031dc07a00000186d2fa00000303b7580000017a1118000002ea934f0000016dfb38000002d24d8d00000162308e000002badbc100000156bc1e000002a437650000014bb8ed0000028e5bf4000001410a4f000002793d2200000136dcdb00000264d7760000012ce39100000251291c000001235e4f0000023e202d0000011a08700000022bbe8500000111177300000219fe2c00000108709500000208d5a6000001000b9a000001f843b5000000f802f7000001e842de000000f027f6000001d8ca9e000000e8abc4000001c9d8bf000000e13f24000001bb6929000000da3ad9000001ad7446000000d36c320000019ff725000000ccdfd400000192f00a000000c6739c000001865604000000c065af0000017a2f33000000ba5d430000016e6a4d000000b4a7e2000001630998000000af082a0000015809c4000000a9ac160000014d67e4000000a47efb00000143216c0000009f6baa00000139316c0000009a8edd0000012f957400000095cf12000001264a98000000914ed70000011d4ec90000008cd763000001149eed00000088a29e0000010c371800000084760000000104177b000000808565000000fc3a920000007ca95c000000f49f7c00000078f3f2000000ed443c000000755b23000000e626d400000071edb8000000df44120000006e857a000000d89a000000006b556d000000d228500000006824d5000000cbec5d000000651f71000000c5e36f000000622a04000000c00c570000005f5e4b000000ba65c90000005ca2d7000000b4edf000000059f288000000afa1f40000005760cb000000aa821200000054dc5d000000a58c11000000527848000000a0bea70000005017d10000009c18aa0000004de126000000979ad80000004ba651000000933ec10000004997c10000008f05c000000047739b0000008aef0e0000004587ea00000086f7d6000000438ac200000083204f00000041b4f50000007f67610000003fe4860000007bcb360000003e1eef000000784bec0000003c6e1e00000074e8450000003abb48000000719ea3000000392df40000006e6f2c0000003796f30000006b5874000000361f570000006859ce00000034a02900000065725d000000332d2500000062a18100000031d0590000005fe65d00000030761f0000005d405c0000002f32dc0000005aaeaa0000002df4780000005830bc0000002cc76c00000055c5be0000002b9d9a000000536d870000002a77c30000005126cc00000029675c0000004ef17100000028542f0000004cccc0000000274cbd0000004ab89400000026524200000048b42500000025581400000046bea40000002468b200000044d7d500000023864300000043002500000022add400000041354a00000021df980000003f77fc0000002103440000003dc7650000002039a30000003c23ad0000001f77c70000003a8c5b0000001eb50600000039007e0000001dfe4e0000003780130000001d45e0000000360a840000001ca005000000349f260000001bf0db000000333e380000001b4eaf00000031e7640000001ac0130000003099a80000001a19ae0000002f553000000019899b0000002e198700000018e8ee0000002ce652000000185b2d0000002bbb9c00000017c7920000002a991e000000173a84000000297e9200000016b412000000286b6d000000162651000000275eba00000015a782000000265905000000151e20000000255a5700000014ae88000000246225000000142fde00000023705f00000013b8850000002284eb000000134432000000219f1600000012cd5e00000020bf81000000125c8a0000001fe5cd00000011e8090000001f10d2000000117f280000001e41250000001115c70000001d764400000010a8160000001cb0290000001047d80000001bef230000000fdd620000001b32cc0000000f81690000001a7b730000000f22bf00000019c9100000000ec43a000000191aeb0000000e6fbb0000001871420000000e16c300000017cc3d0000000dc259000000172b030000000d6b7a000000168da50000000d179900000015f46d0000000cc7e3000000155ece0000000c74f900000014cd330000000c297e000000143f290000000bde3e00000013b4e50000000b963e000000132e1a0000000b4f1500000012aad60000000b048e000000122b1f0000000ac15a00000011aeba0000000a7dae0000001135a90000000a388d00000010bf8200000009fa2c000000104c7800000009b7160000000fdcce000000097c4f0000000f6f7700000009426b0000000f04fa00000009066d0000000e9d8500000008cd750000000e387d00000008930f0000000dd639000000085dd50000000d76a7000000082b050000000d198400000007f4ea0000000cbee900000007c37a0000000c66b10000000790190000000c109d000000075c830000000bbcda000000072e8d0000000b6b7800000006fd6e0000000b1c1b00000006ceee0000000acef600000006a3e70000000a84020000000677250000000a3b06000000064d7700000009f3cc0000000623ce00000009ae6c00000005f907000000096aef00000005d1a200000009292700000005ab1400000008e94100000005849700000008aae0000000056166000000086e1a000000053dbb00000008331b000000051aae00000007f96f00000004fa5500000007c17800000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify275 : check (it pt250 25) pt275 = true := by decide +kernel
theorem sound275 : Sound pt275 := transfer sound250 25 verify275

def pt300 : State := ⟨2999,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x3aa8ab46000014cbb4ba000038a5b8590000141d323d000036b53321000013701b32000034d6731e000012ca835e00003308e5930000122d5f690000314b94b4000011956bb900002f9e194400001103074900002dffde5300001075bc9a00002c704fcc00000feb459600002aeeead300000f683b190000297b30a400000ee9e4fe00002814a7b800000e6abc27000026bab36700000df26c930000256d01d400000d7d72b60000242b14cc00000d0bc9e6000022f4792a00000ca1dec1000021c8db6e00000c3b6901000020a7b36a00000bd8536700001f90c10300000b78e5c500001e837cbc00000b11251f00001d7fc34d00000ab7718900001c85038200000a61117000001b931ff000000a0dc1f500001aa98d84000009bd0358000019c838280000096d75b9000018eea15c0000091de6720000181c918b000008d2e2a90000175245210000088b63170000168e79a900000846fb2b000015d177d000000803e1530000151afb69000007c25a190000146ac6a7000007835f3d000013c0988f00000746d8d70000131c4ff00000070ca03f0000127da80b000006d396d7000011e471350000069cb6b30000115069a0000006679d1d000010c182e0000006348be400001037651000000603624800000fb2168b000005d3426a00000f31431a000005a44af600000eb4da15000005774e3300000e3ca0010000054c7cb200000dc884d3000005224f6300000d5850e8000004f969a400000cebf0b3000004d28d5c00000c8338a5000004ac998500000c1e029c00000488280d00000bbc435e000004645a6600000b5dc5b7000004421b6d00000b02846e00000420b61500000aaa446c00000400c3c900000a5500a2000003e18bba00000a0299bd000003c36322000009b2f04c000003a6381a00000965f8830000038a52f00000091b828a0000036ef715000008d3922100000354df140000088e032e0000033b5fde0000084abd3900000322eba200000809b03c0000030b372f000007cacca6000002f455180000078e2445000002de0ec70000075352c5000002c8b93c0000071a7751000002b3eaf3000006e3722a0000029fe15d000006ae46570000028c7a4b0000067acafc000002798b250000064908640000026743f700000618da9200000255b8dc000005ea47da00000244ad65000005bd363c00000234085600000591980100000224050a000005676c7c00000214c9870000053e9a6700000205c08100000517203f000001f727d1000004f0e2f0000001e91d5e000004cbe50a000001db8ae8000004a8155f000001ce0d570000048567b1000001c16d3a00000463d82b000001b510bf0000044357d2000001a8fca500000423e1a80000019d3967000004055fe800000192171c000003e7d95a00000186f92a000003cb42f70000017c390e000003af8bfb00000172247a00000394b75a000001680aea0000037ab6170000015e91f800000361817d00000155194500000349136d0000014c1a410000033166a8000001435d800000031a75720000013ab74a0000030434a1000001325d7b000002eea3b50000012a75a7000002d9b8ab000001225beb000002c57a7e0000011ae9be000002b1d14d0000011384fb0000029ebe0a0000010c48ad0000028c3fb9000001055a450000027a509a000000fe950800000268e7f1000000f8550400000258063a000000f2067e00000247a626000000ebb47600000237c12f000000e631550000022857dd000000e0283400000219606b000000dab3540000020add5c000000d5358b000001fcc927000000cfdbe5000001ef1cc7000000cacf62000001e1d8d9000000c5a5f8000001d4f9af000000c0f600000001c87900000000bc54ba000001bc5627000000b7b016000001b0907b000000b366bd000001a51daf000000aed6e700000199fe41000000aad4d80000018f3378000000a6af4100000184b42b000000a2cffb0000017a83700000009efd3c000001709c630000009b2d9d00000166fd5a00000097abfd0000015da620000000940f560000015492e600000090a1120000014bbf9f0000008d2295000001432d5f00000089fcab0000013ad8b100000086c69c00000132bda600000083e92c0000012ae0e000000080e17c0000012335c20000007e13a60000011bc1d60000007b549e00000114824a00000078ba790000010d73fc000000761eb200000106995500000073b57f000000ffed75000000712ff4000000f96f3a0000006ee7f3000000f31e660000006c909d000000ecf8ab0000006a52a2000000e6fd6300000067f156000000e12aaf00000065d39d000000db800e000000638bdf000000d5fc230000006190e3000000d09e0f0000005f7ad6000000cb64330000005d58f4000000c64f430000005b69cb000000c15a9e000000594bab000000bc863a00000057731c000000b7d2b6000000556a8e000000b33c2f00000053b0aa000000aec4cf00000051b4f6000000aa6b25000000501134000000a62e2a0000004e3c81000000a20e640000004c8df90000009e07500000004ac08a0000009a1b0200000049328e0000009647b1000000479b2a0000009288f500000045f58d0000008ee2d50000004477240000008b538600000042d99100000087d6d400000041704a0000008470050000003fd9c9000000811c600000003e8d290000007ddd6f0000003d033e0000007ab2a70000003bbb30000000779b480000003a584900000074979900000039092a00000071a54700000037c23e0000006ec5a6000000365b280000006bf907000000352e32000000693cc900000033dab200000066926800000032c90700000063f8e100000031925a000000616e81000000306e540000005ef5330000002f65640000005c8b1d0000002e47e50000005a305f0000002d3e2f00000057e5250000002c231e00000055a7c30000002b3abf0000005378d20000002a3acb000000515839000000294c620000004f442e0000002861140000004d3e7f000000276f3b0000004b459e00000026892e00000049593d000000259ea6000000477a0f00000024d5e300000045a5ff00000023e9c400000043ddeb0000002332bf0000004222f50000002267c80000004071a500000021a5b10000003ecc1900000020dcad0000003d31930000002013f60000003ba15c0000001f635c0000003a1c050000001ea11900000038a0540000001df5c6000000372ddc0000001d3de600000035c50c0000001c9e450000003464930000001bf0db000000330d770000001b4eaf00000031bfc20000001ac01300000030791b0000001a19ae0000002f3af000000019899b0000002e04c300000018e8ee0000002cd5f7000000185b2d0000002baf3000000017c7920000002a9002000000173a8400000029780700000016b412000000286702000000162651000000275bae00000015a782000000265705000000151e2000000025592e00000014ae88000000246181000000142fde00000023701400000013b8850000002284d1000000134432000000219f0c00000012cd5e00000020bf81000000125c8a0000001fe5cd00000011e8090000001f10d2000000117f280000001e41250000001115c70000001d764400000010a8160000001cb0290000001047d80000001bef230000000fdd620000001b32cc0000000f81690000001a7b730000000f22bf00000019c9100000000ec43a000000191aeb0000000e6fbb0000001871420000000e16c300000017cc3d0000000dc259000000172b030000000d6b7a000000168da50000000d179900000015f46d0000000cc7e3000000155ece0000000c74f900000014cd330000000c297e000000143f290000000bde3e00000013b4e50000000b963e000000132e1a0000000b4f1500000012aad60000000b048e000000122b1f0000000ac15a00000011aeba0000000a7dae0000001135a90000000a388d00000010bf8200000009fa2c000000104c7800000009b7160000000fdcce000000097c4f0000000f6f7700000009426b0000000f04fa00000009066d0000000e9d8500000008cd750000000e387d00000008930f0000000dd639000000085dd50000000d76a7000000082b050000000d198400000007f4ea0000000cbee900000007c37a0000000c66b10000000790190000000c109d000000075c830000000bbcda000000072e8d0000000b6b7800000006fd6e0000000b1c1b00000006ceee0000000acef600000006a3e70000000a84020000000677250000000a3b06000000064d7700000009f3cc0000000623ce00000009ae6c00000005f907000000096aef00000005d1a200000009292700000005ab1400000008e94100000005849700000008aae0000000056166000000086e1a000000053dbb00000008331b000000051aae00000007f96f00000004fa5500000007c17800000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify300 : check (it pt275 25) pt300 = true := by decide +kernel
theorem sound300 : Sound pt300 := transfer sound275 25 verify300

def pt325 : State := ⟨6786,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x1c24722600000791fb7700001b5785220000075e588d00001a9143660000072d6eb1000019d10f5b00000700d7db00001916fa3d000006d4b8880000186281d0000006a53523000017b3a9d80000067aaf810000170a48c00000065395e000001665e5340000062c18fd000015c6b66f0000060369290000152c5f76000005dc6bcf00001496bc65000005b829f2000014059cab00000594774f00001378e52e0000057102db000012f0716f0000054b623f0000126c13a10000052c6763000011ebd1db0000050d4e250000116f5099000004f01bf9000010f68e39000004d1de33000010817a85000004b0ccce0000100ff1f200000494c20800000fa1956300000479238a00000f36b8660000045ed81f00000ecedfce00000444623300000e6a3bdc0000042ad32600000e0885b200000410cf9400000da992c3000003f956ac00000d4dc439000003e2476c00000cf45f3c000003cb41de00000c9d9cc5000003b52ba900000c496c5c0000039f6beb00000bf7b3f40000038ab19c00000ba85d8f00000376e08f00000b5b342f00000363375600000b1072700000034fedab00000ac7bac70000033d09a900000a8133b70000032b019400000a3ca41d000003190bea000009fa051c000003097008000009b95481000002f8d9090000097a7167000002e88a580000093d5eba000002d85ce100000902029a000002c972c2000008c8495f000002baba4a000008902c2c000002ad122c00000859a5e60000029f70c2000008249e49000002918061000007f11042000002848747000007bee97f00000277c1040000078e2eb80000026b95a40000075ecb520000025f751200000730b62c00000252d4d500000703e5db0000024751d9000006d8498c0000023ca8d9000006ade1d900000231ce2c000006849d9500000226983c0000065c6c4d0000021c2336000006355ab300000211ec920000060f4b82000002084fab000005ea46e5000001fdd78f000005c63fff000001f4b4b1000005a331de000001ebb6c7000005812ada000001e2d0970000055ff16a000001d9b0110000053f9ba4000001d140ab000005201a71000001c911ed000005016f3c000001c0405d000004e38bcf000001b837e3000004c66b0e000001afedf6000004aa0319000001a8481a0000048e502a0000019f94dc0000047352ea00000198106e00000458fe43000001905da20000043f5892000001892b87000004264e400000018105df0000040dd8b60000017ab823000003f60154000001734bda000003deb6c70000016ccb01000003c7fc67000001654f52000003b1ce7c0000015f10d10000039c221c00000158314800000386fc8000000151e3fd000003724b8e0000014bac120000035e197400000144c62a0000034a58a10000013ecc8f0000033710210000013859e20000032432ec00000132fd8a00000311c2190000012c25cc000002ffc1b600000126e68a000002ee18d90000012090ff000002dcdd8f0000011b47ec000002cbff9e000001154b66000002bb827e000001101551000002ab5d480000010a314a0000029b91ca000001056a2f0000028c25ef000000ffaa9a0000027d0c5d000000fb657b0000026e4a90000000f603580000025fcd07000000f17d5300000251a2e1000000ec6b1900000243c778000000e7d2170000023633bc000000e2f19600000228f61c000000de88ff0000021bf85a000000d9acff0000020f496b000000d5c62a00000202e291000000d0f1cb000001f6c0bb000000cd1ee6000001eae7b4000000c89c39000001df4d17000000c4bd5d000001d3fac5000000c0976b000001c8e18a000000bcbcd7000001be09c1000000b8a6b0000001b36df5000000b4e5d4000001a90a1b000000b0ea9f0000019ee7cd000000ad7a9700000194f50f000000a975cc0000018b3e9a000000a63a7900000181c359000000a26e1c000001787a3f0000009f67290000016f6cc10000009bd8c9000001668f3e00000098c2aa0000015deae60000009588c7000001557aee000000924c840000014d3c690000008f20f10000014530c80000008bdf210000013d4dad000000892c11000001359ced00000085fadc0000012e15170000008376a000000126bc2a0000008071920000011f8d860000007de94a0000011887a10000007b2b2e00000111ae4900000078b0850000010afca60000007614f500000104731300000073b57f000000fe1341000000712ff4000000f7d63b0000006ee7f3000000f1bfde0000006c909d000000ebce9e0000006a52a2000000e6005200000067f156000000e0571400000065d39d000000dad045000000638bdf000000d56b890000006190e3000000d029c60000005f7ad6000000cb069f0000005d58f4000000c606150000005b69cb000000c12266000000594bab000000bc5b1600000057731c000000b7b2ec000000556a8e000000b3246800000053b0aa000000aeb41200000051b4f6000000aa6022000000501134000000a6270b0000004e3c81000000a20a6f0000004c8df90000009e054f0000004ac08a0000009a1a4200000049328e0000009647a0000000479b2a0000009288f500000045f58d0000008ee2d50000004477240000008b538600000042d99100000087d6d400000041704a0000008470050000003fd9c9000000811c600000003e8d290000007ddd6f0000003d033e0000007ab2a70000003bbb30000000779b480000003a584900000074979900000039092a00000071a54700000037c23e0000006ec5a6000000365b280000006bf907000000352e32000000693cc900000033dab200000066926800000032c90700000063f8e100000031925a000000616e81000000306e540000005ef5330000002f65640000005c8b1d0000002e47e50000005a305f0000002d3e2f00000057e5250000002c231e00000055a7c30000002b3abf0000005378d20000002a3acb000000515839000000294c620000004f442e0000002861140000004d3e7f000000276f3b0000004b459e00000026892e00000049593d000000259ea6000000477a0f00000024d5e300000045a5ff00000023e9c400000043ddeb0000002332bf0000004222f50000002267c80000004071a500000021a5b10000003ecc1900000020dcad0000003d31930000002013f60000003ba15c0000001f635c0000003a1c050000001ea11900000038a0540000001df5c6000000372ddc0000001d3de600000035c50c0000001c9e450000003464930000001bf0db000000330d770000001b4eaf00000031bfc20000001ac01300000030791b0000001a19ae0000002f3af000000019899b0000002e04c300000018e8ee0000002cd5f7000000185b2d0000002baf3000000017c7920000002a9002000000173a8400000029780700000016b412000000286702000000162651000000275bae00000015a782000000265705000000151e2000000025592e00000014ae88000000246181000000142fde00000023701400000013b8850000002284d1000000134432000000219f0c00000012cd5e00000020bf81000000125c8a0000001fe5cd00000011e8090000001f10d2000000117f280000001e41250000001115c70000001d764400000010a8160000001cb0290000001047d80000001bef230000000fdd620000001b32cc0000000f81690000001a7b730000000f22bf00000019c9100000000ec43a000000191aeb0000000e6fbb0000001871420000000e16c300000017cc3d0000000dc259000000172b030000000d6b7a000000168da50000000d179900000015f46d0000000cc7e3000000155ece0000000c74f900000014cd330000000c297e000000143f290000000bde3e00000013b4e50000000b963e000000132e1a0000000b4f1500000012aad60000000b048e000000122b1f0000000ac15a00000011aeba0000000a7dae0000001135a90000000a388d00000010bf8200000009fa2c000000104c7800000009b7160000000fdcce000000097c4f0000000f6f7700000009426b0000000f04fa00000009066d0000000e9d8500000008cd750000000e387d00000008930f0000000dd639000000085dd50000000d76a7000000082b050000000d198400000007f4ea0000000cbee900000007c37a0000000c66b10000000790190000000c109d000000075c830000000bbcda000000072e8d0000000b6b7800000006fd6e0000000b1c1b00000006ceee0000000acef600000006a3e70000000a84020000000677250000000a3b06000000064d7700000009f3cc0000000623ce00000009ae6c00000005f907000000096aef00000005d1a200000009292700000005ab1400000008e94100000005849700000008aae0000000056166000000086e1a000000053dbb00000008331b000000051aae00000007f96f00000004fa5500000007c17800000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify325 : check (it pt300 25) pt325 = true := by decide +kernel
theorem sound325 : Sound pt325 := transfer sound300 25 verify325

def pt350 : State := ⟨15384,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x1356410b0000054aa0ff000012f0aa5e00000534bd550000128d61b40000051ef79c0000122c535c0000050d08e5000011cd6e62000004f9447e0000117085ee000004e222ec00001115c787000004cfb4cd000010bceaa9000004bc51d100001065eb65000004ab11b200001010e4d700000497d66500000fbd929e000004828d8100000f6c290e00000471fdd400000f1c73d40000045dc15000000ece54e90000044de52800000e81d75300000438ccd400000e3706d7000004265e8500000dedb34100000418f5d900000da600cd00000407a45300000d5fa600000003f7e7d700000d1ac782000003e6e10500000cd76824000003d5dd8b00000c955674000003c6912b00000c549c84000003b7faf000000c152906000003a86c5a00000bd7182c00000398e7de00000b9a28d300000388533800000b5e67950000037c23a700000b2427cb0000036cd44700000aeab5ef0000035f852c00000ab296880000035142b000000a7b6b18000003428d3600000a455410000003375ca200000a103678000003293107000009dc01880000031c4924000009a8cea60000030f57f100000976859000000301679e00000945140d000002f49ca100000914a836000002e8047e000008e4e933000002dcb87a000008b6292f000002d0732b000008882523000002c3924f0000085b10ce000002b8704d0000082ebb7d000002acaa4f0000080352c4000002a1ea59000007d8a50b000002972d91000007aeee060000028abb0900000785e6f10000028068510000075dd67600000275311e0000073662440000026b1c550000070fe600000002608fa2000006e9ea2300000255c499000006c4d6f30000024b8950000006a03f40000002402a780000067c8102000002383a3a0000065959220000022d751000000636f9c000000223f0a4000006152c47000002198887000005f4235f00000210a37f000005d3b875000002070c90000005b407a9000001fcd42f00000594f9f0000001f44a1d000005768e32000001eb4e1d00000558d2ed000001e2d0970000053b92e3000001d9b0110000051eed52000001d140ab00000502c5fb000001c911ed000004e7459d000001c0405d000004cc30bb000001b837e3000004b1c3a7000001afedf600000497a931000001a8481a0000047e34130000019f94dc0000046526de00000198106e0000044ca7f9000001905da2000004349bb6000001892b870000041d03880000018105df00000405de760000017ab823000003ef2adc000001734bda000003d8f1140000016ccb01000003c31c4d000001654f52000003adcb100000015f10d100000398c8c200000158314800000384453400000151e3fd0000037018070000014bac120000035c5a0300000144c62a00000348fb300000013ecc8f0000033601d40000013859e20000032369c800000132fd8a000003112c850000012c25cc000002ff5bf400000126e68a000002edd0640000012090ff000002dcaf620000011b47ec000002cbe2de000001154b66000002bb7271000001101551000002ab55a80000010a314a0000029b8ea4000001056a2f0000028c25db000000ffaa9a0000027d0c5d000000fb657b0000026e4a90000000f603580000025fcd07000000f17d5300000251a2e1000000ec6b1900000243c778000000e7d2170000023633bc000000e2f19600000228f61c000000de88ff0000021bf85a000000d9acff0000020f496b000000d5c62a00000202e291000000d0f1cb000001f6c0bb000000cd1ee6000001eae7b4000000c89c39000001df4d17000000c4bd5d000001d3fac5000000c0976b000001c8e18a000000bcbcd7000001be09c1000000b8a6b0000001b36df5000000b4e5d4000001a90a1b000000b0ea9f0000019ee7cd000000ad7a9700000194f50f000000a975cc0000018b3e9a000000a63a7900000181c359000000a26e1c000001787a3f0000009f67290000016f6cc10000009bd8c9000001668f3e00000098c2aa0000015deae60000009588c7000001557aee000000924c840000014d3c690000008f20f10000014530c80000008bdf210000013d4dad000000892c11000001359ced00000085fadc0000012e15170000008376a000000126bc2a0000008071920000011f8d860000007de94a0000011887a10000007b2b2e00000111ae4900000078b0850000010afca60000007614f500000104731300000073b57f000000fe1341000000712ff4000000f7d63b0000006ee7f3000000f1bfde0000006c909d000000ebce9e0000006a52a2000000e6005200000067f156000000e0571400000065d39d000000dad045000000638bdf000000d56b890000006190e3000000d029c60000005f7ad6000000cb069f0000005d58f4000000c606150000005b69cb000000c12266000000594bab000000bc5b1600000057731c000000b7b2ec000000556a8e000000b3246800000053b0aa000000aeb41200000051b4f6000000aa6022000000501134000000a6270b0000004e3c81000000a20a6f0000004c8df90000009e054f0000004ac08a0000009a1a4200000049328e0000009647a0000000479b2a0000009288f500000045f58d0000008ee2d50000004477240000008b538600000042d99100000087d6d400000041704a0000008470050000003fd9c9000000811c600000003e8d290000007ddd6f0000003d033e0000007ab2a70000003bbb30000000779b480000003a584900000074979900000039092a00000071a54700000037c23e0000006ec5a6000000365b280000006bf907000000352e32000000693cc900000033dab200000066926800000032c90700000063f8e100000031925a000000616e81000000306e540000005ef5330000002f65640000005c8b1d0000002e47e50000005a305f0000002d3e2f00000057e5250000002c231e00000055a7c30000002b3abf0000005378d20000002a3acb000000515839000000294c620000004f442e0000002861140000004d3e7f000000276f3b0000004b459e00000026892e00000049593d000000259ea6000000477a0f00000024d5e300000045a5ff00000023e9c400000043ddeb0000002332bf0000004222f50000002267c80000004071a500000021a5b10000003ecc1900000020dcad0000003d31930000002013f60000003ba15c0000001f635c0000003a1c050000001ea11900000038a0540000001df5c6000000372ddc0000001d3de600000035c50c0000001c9e450000003464930000001bf0db000000330d770000001b4eaf00000031bfc20000001ac01300000030791b0000001a19ae0000002f3af000000019899b0000002e04c300000018e8ee0000002cd5f7000000185b2d0000002baf3000000017c7920000002a9002000000173a8400000029780700000016b412000000286702000000162651000000275bae00000015a782000000265705000000151e2000000025592e00000014ae88000000246181000000142fde00000023701400000013b8850000002284d1000000134432000000219f0c00000012cd5e00000020bf81000000125c8a0000001fe5cd00000011e8090000001f10d2000000117f280000001e41250000001115c70000001d764400000010a8160000001cb0290000001047d80000001bef230000000fdd620000001b32cc0000000f81690000001a7b730000000f22bf00000019c9100000000ec43a000000191aeb0000000e6fbb0000001871420000000e16c300000017cc3d0000000dc259000000172b030000000d6b7a000000168da50000000d179900000015f46d0000000cc7e3000000155ece0000000c74f900000014cd330000000c297e000000143f290000000bde3e00000013b4e50000000b963e000000132e1a0000000b4f1500000012aad60000000b048e000000122b1f0000000ac15a00000011aeba0000000a7dae0000001135a90000000a388d00000010bf8200000009fa2c000000104c7800000009b7160000000fdcce000000097c4f0000000f6f7700000009426b0000000f04fa00000009066d0000000e9d8500000008cd750000000e387d00000008930f0000000dd639000000085dd50000000d76a7000000082b050000000d198400000007f4ea0000000cbee900000007c37a0000000c66b10000000790190000000c109d000000075c830000000bbcda000000072e8d0000000b6b7800000006fd6e0000000b1c1b00000006ceee0000000acef600000006a3e70000000a84020000000677250000000a3b06000000064d7700000009f3cc0000000623ce00000009ae6c00000005f907000000096aef00000005d1a200000009292700000005ab1400000008e94100000005849700000008aae0000000056166000000086e1a000000053dbb00000008331b000000051aae00000007f96f00000004fa5500000007c17800000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify350 : check (it pt325 25) pt350 = true := by decide +kernel
theorem sound350 : Sound pt350 := transfer sound325 25 verify350

def pt370 : State := ⟨29626,219,0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001,unpack 0x12e41c390000054aa0ff0000128961a900000534bd55000012306d2b0000051ef79c000011d8bd570000050d08e50000118295ff000004f9447e0000112db40f000004e222ec000010da478e000004cfb4cd0000108841fc000004bc51d1000010374230000004ab11b200000fe7f6b200000497d66500000f999321000004828d8100000f4cf56d00000471fdd400000f0131260000045dc15000000eb709c40000044de52800000e6da75100000438ccd400000e260359000004265e8500000ddf1b7600000418f5d900000d99def700000407a45300000d5572a6000003f7e7d700000d1280ee000003e6e10500000cd09689000003d5dd8b00000c8ff336000003c6912b00000c5047ba000003b7faf000000c11d7c9000003a86c5a00000bd484cf00000398e7de00000b9847f600000388533800000b5d08a00000037c23a700000b233e3d0000036cd44700000aea1ac90000035f852c00000ab23d7d0000035142b000000a7b37ef000003428d3600000a453cea000003375ca200000a102cb7000003293107000009dbff110000031c4924000009a8cea60000030f57f100000976859000000301679e00000945140d000002f49ca100000914a836000002e8047e000008e4e933000002dcb87a000008b6292f000002d0732b000008882523000002c3924f0000085b10ce000002b8704d0000082ebb7d000002acaa4f0000080352c4000002a1ea59000007d8a50b000002972d91000007aeee060000028abb0900000785e6f10000028068510000075dd67600000275311e0000073662440000026b1c550000070fe600000002608fa2000006e9ea2300000255c499000006c4d6f30000024b8950000006a03f40000002402a780000067c8102000002383a3a0000065959220000022d751000000636f9c000000223f0a4000006152c47000002198887000005f4235f00000210a37f000005d3b875000002070c90000005b407a9000001fcd42f00000594f9f0000001f44a1d000005768e32000001eb4e1d00000558d2ed000001e2d0970000053b92e3000001d9b0110000051eed52000001d140ab00000502c5fb000001c911ed000004e7459d000001c0405d000004cc30bb000001b837e3000004b1c3a7000001afedf600000497a931000001a8481a0000047e34130000019f94dc0000046526de00000198106e0000044ca7f9000001905da2000004349bb6000001892b870000041d03880000018105df00000405de760000017ab823000003ef2adc000001734bda000003d8f1140000016ccb01000003c31c4d000001654f52000003adcb100000015f10d100000398c8c200000158314800000384453400000151e3fd0000037018070000014bac120000035c5a0300000144c62a00000348fb300000013ecc8f0000033601d40000013859e20000032369c800000132fd8a000003112c850000012c25cc000002ff5bf400000126e68a000002edd0640000012090ff000002dcaf620000011b47ec000002cbe2de000001154b66000002bb7271000001101551000002ab55a80000010a314a0000029b8ea4000001056a2f0000028c25db000000ffaa9a0000027d0c5d000000fb657b0000026e4a90000000f603580000025fcd07000000f17d5300000251a2e1000000ec6b1900000243c778000000e7d2170000023633bc000000e2f19600000228f61c000000de88ff0000021bf85a000000d9acff0000020f496b000000d5c62a00000202e291000000d0f1cb000001f6c0bb000000cd1ee6000001eae7b4000000c89c39000001df4d17000000c4bd5d000001d3fac5000000c0976b000001c8e18a000000bcbcd7000001be09c1000000b8a6b0000001b36df5000000b4e5d4000001a90a1b000000b0ea9f0000019ee7cd000000ad7a9700000194f50f000000a975cc0000018b3e9a000000a63a7900000181c359000000a26e1c000001787a3f0000009f67290000016f6cc10000009bd8c9000001668f3e00000098c2aa0000015deae60000009588c7000001557aee000000924c840000014d3c690000008f20f10000014530c80000008bdf210000013d4dad000000892c11000001359ced00000085fadc0000012e15170000008376a000000126bc2a0000008071920000011f8d860000007de94a0000011887a10000007b2b2e00000111ae4900000078b0850000010afca60000007614f500000104731300000073b57f000000fe1341000000712ff4000000f7d63b0000006ee7f3000000f1bfde0000006c909d000000ebce9e0000006a52a2000000e6005200000067f156000000e0571400000065d39d000000dad045000000638bdf000000d56b890000006190e3000000d029c60000005f7ad6000000cb069f0000005d58f4000000c606150000005b69cb000000c12266000000594bab000000bc5b1600000057731c000000b7b2ec000000556a8e000000b3246800000053b0aa000000aeb41200000051b4f6000000aa6022000000501134000000a6270b0000004e3c81000000a20a6f0000004c8df90000009e054f0000004ac08a0000009a1a4200000049328e0000009647a0000000479b2a0000009288f500000045f58d0000008ee2d50000004477240000008b538600000042d99100000087d6d400000041704a0000008470050000003fd9c9000000811c600000003e8d290000007ddd6f0000003d033e0000007ab2a70000003bbb30000000779b480000003a584900000074979900000039092a00000071a54700000037c23e0000006ec5a6000000365b280000006bf907000000352e32000000693cc900000033dab200000066926800000032c90700000063f8e100000031925a000000616e81000000306e540000005ef5330000002f65640000005c8b1d0000002e47e50000005a305f0000002d3e2f00000057e5250000002c231e00000055a7c30000002b3abf0000005378d20000002a3acb000000515839000000294c620000004f442e0000002861140000004d3e7f000000276f3b0000004b459e00000026892e00000049593d000000259ea6000000477a0f00000024d5e300000045a5ff00000023e9c400000043ddeb0000002332bf0000004222f50000002267c80000004071a500000021a5b10000003ecc1900000020dcad0000003d31930000002013f60000003ba15c0000001f635c0000003a1c050000001ea11900000038a0540000001df5c6000000372ddc0000001d3de600000035c50c0000001c9e450000003464930000001bf0db000000330d770000001b4eaf00000031bfc20000001ac01300000030791b0000001a19ae0000002f3af000000019899b0000002e04c300000018e8ee0000002cd5f7000000185b2d0000002baf3000000017c7920000002a9002000000173a8400000029780700000016b412000000286702000000162651000000275bae00000015a782000000265705000000151e2000000025592e00000014ae88000000246181000000142fde00000023701400000013b8850000002284d1000000134432000000219f0c00000012cd5e00000020bf81000000125c8a0000001fe5cd00000011e8090000001f10d2000000117f280000001e41250000001115c70000001d764400000010a8160000001cb0290000001047d80000001bef230000000fdd620000001b32cc0000000f81690000001a7b730000000f22bf00000019c9100000000ec43a000000191aeb0000000e6fbb0000001871420000000e16c300000017cc3d0000000dc259000000172b030000000d6b7a000000168da50000000d179900000015f46d0000000cc7e3000000155ece0000000c74f900000014cd330000000c297e000000143f290000000bde3e00000013b4e50000000b963e000000132e1a0000000b4f1500000012aad60000000b048e000000122b1f0000000ac15a00000011aeba0000000a7dae0000001135a90000000a388d00000010bf8200000009fa2c000000104c7800000009b7160000000fdcce000000097c4f0000000f6f7700000009426b0000000f04fa00000009066d0000000e9d8500000008cd750000000e387d00000008930f0000000dd639000000085dd50000000d76a7000000082b050000000d198400000007f4ea0000000cbee900000007c37a0000000c66b10000000790190000000c109d000000075c830000000bbcda000000072e8d0000000b6b7800000006fd6e0000000b1c1b00000006ceee0000000acef600000006a3e70000000a84020000000677250000000a3b06000000064d7700000009f3cc0000000623ce00000009ae6c00000005f907000000096aef00000005d1a200000009292700000005ab1400000008e94100000005849700000008aae0000000056166000000086e1a000000053dbb00000008331b000000051aae00000007f96f00000004fa5500000007c17800000004d938000000078b1e00000004baff000000075620000000049dba00000007229d000000047fb100000006f0970000000464c500000006bfd50000000448ab000000069061000000042d2e00000006625700000004144100000006359800000003f96d0000000609fe00000003e05600000005df9b00000003c79800000005b68e00000003aef5000000058e6500000003980500000005675f000000037fb700000005415b0000000368a0000000051c7600000003531500000004f89d000000033cb400000004d55a00000003284900000004b31e0000000313670000000491db00000002fdfe0000000471a000000002e9da0000000451ed00000002d7160000000432fd00000002c4180000000414c500000002b27200000003f7ac00000002a0b000000003db4b000000028fa800000003bf98000000027fe500000003a47b000000026f54000000038a4800000002605f0000000370d2000000025198000000035810000000024373000000033fc90000000235eb0000000328430000000227ce0000000311810000000219b100000002fb77000000020c2000000002e5ef00000001fe9f00000002d0ed00000001f1c400000002bcce00000001e4b700000002a8e400000001d7d200000002955600000001cb8800000002822500000001bf12000000026f9500000001b299000000025df800000001a70f000000024c7e000000019b98000000023bc1000000019089000000022b4c0000000186e2000000021b8a000000017c97000000020c2100000001731100000001fce50000000169d800000001eded0000000160b600000001df7800000001582800000001d19e000000014fad00000001c3d500000001474e00000001b65d000000013f3700000001a969000000013728000000019d3e000000012fb800000001916c0000000128920000000185e700000001222d000000017aa4000000011afd000000016ff10000000113b20000000165c9000000010ddb000000015b7b00000001075c0000000151530000000100b700000001477f00000000fa0f000000013e1500000000f3260000000134f500000000ecf5000000012baa00000000e6f50000000122df00000000e0d8000000011a1700000000dac20000000111c100000000d52b00000001097700000000cffd00000001015600000000cace00000000f95a00000000c5a800000000f18600000000c06f00000000e9ba00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify370 : check (it pt350 20) pt370 = true := by decide +kernel
theorem sound370 : Sound pt370 := transfer sound350 20 verify370

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem close_num :
    hi pt370.dat.u (W-1) ≤ X 213 ∧ hi pt370.dat.u 212 ≤ pt370.g+1 ∧
    unitScore * (16 * (X W)^2 + 1) < (score pt370.dat W).val := by decide +kernel

end OMA.S_oeis_a341883

open OMA.S_oeis_a341883

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341883.main) :=
  conclude sound370 close_num.1 close_num.2.1 close_num.2.2
