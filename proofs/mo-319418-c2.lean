import OMAStatements.S_mo_319418_c2

namespace OMA_mo_319418_c2

open OMA.S_mo_319418_c2

/-- The set of cardinalities of valid subsets of `{1, ..., n}^2`. -/
def validCardSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ S : Finset (ℤ × ℤ), IsValid n S ∧ S.card = k}

/-- In a valid set, any horizontal line contains at most two points. -/
lemma card_filter_snd_le_two {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsValid n S) (y : ℤ) :
    (S.filter (fun p => p.2 = y)).card ≤ 2 := by
  by_contra h
  have hgt : 2 < (S.filter (fun p => p.2 = y)).card := Nat.lt_of_not_le h
  set F := S.filter (fun p => p.2 = y)
  have hne1 : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne1
  have hne2 : (F.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨q, hq⟩ := hne2
  have hne3 : ((F.erase p).erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨r, hr⟩ := hne3
  rcases Finset.mem_erase.mp hr with ⟨hrq, hr1⟩
  rcases Finset.mem_erase.mp hr1 with ⟨hrp, hrF⟩
  rcases Finset.mem_erase.mp hq with ⟨hqp, hqF⟩
  rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
  rcases Finset.mem_filter.mp hqF with ⟨hqS, hq2⟩
  rcases Finset.mem_filter.mp hrF with ⟨hrS, hr2⟩
  rcases hS with ⟨_, hcol, _⟩
  have hnc := hcol p hpS q hqS r hrS (Ne.symm hqp) (Ne.symm hrp) (Ne.symm hrq)
  exact hnc (by simp [Collinear3, hp2, hq2, hr2])

/-- Every valid subset of `{1, ..., n}^2` has cardinality at most `2 * n`. -/
lemma card_le_two_mul_of_isValid {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsValid n S) :
    S.card ≤ 2 * n := by
  have hpart : S.card = ∑ y ∈ Finset.Icc (1 : ℤ) (n : ℤ), (S.filter (fun p => p.2 = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.Icc (1 : ℤ) (n : ℤ))]
    intro p hp
    rcases hS with ⟨hgrid, _, _⟩
    rcases hgrid p hp with ⟨_, _, hy1, hy2⟩
    exact Finset.mem_Icc.mpr ⟨hy1, hy2⟩
  rw [hpart]
  calc
    ∑ y ∈ Finset.Icc (1 : ℤ) (n : ℤ), (S.filter (fun p => p.2 = y)).card
        ≤ ∑ _y ∈ Finset.Icc (1 : ℤ) (n : ℤ), 2 := by
          apply Finset.sum_le_sum
          intro y _
          exact card_filter_snd_le_two hS y
    _ = (Finset.Icc (1 : ℤ) (n : ℤ)).card * 2 := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * n := by
          rw [Int.card_Icc]
          have hsub : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
          rw [hsub, Int.toNat_natCast]
          ring

lemma isValid_empty (n : ℕ) : IsValid n ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.notMem_empty p hp).elim
  · intro p hp
    exact (Finset.notMem_empty p hp).elim
  · intro a ha
    exact (Finset.notMem_empty a ha).elim

lemma isValid_singleton_one {n : ℕ} (hn : 1 ≤ n) : IsValid n {(1, 1)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> omega
  · intro p hp q hq _ _ hpq
    rw [Finset.mem_singleton] at hp hq
    exact (hpq (hp.trans hq.symm)).elim
  · intro a ha b hb _ _ _ _ hab
    rw [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim

lemma validCardSet_nonempty (n : ℕ) : (validCardSet n).Nonempty :=
  ⟨0, ∅, isValid_empty n, rfl⟩

lemma validCardSet_bddAbove (n : ℕ) : BddAbove (validCardSet n) := by
  refine ⟨2 * n, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact card_le_two_mul_of_isValid hS

lemma g4_le_two_mul (n : ℕ) : g4 n ≤ 2 * n := by
  change sSup (validCardSet n) ≤ 2 * n
  refine csSup_le (validCardSet_nonempty n) ?_
  rintro k ⟨S, hS, rfl⟩
  exact card_le_two_mul_of_isValid hS

lemma card_le_g4 {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsValid n S) : S.card ≤ g4 n := by
  change S.card ≤ sSup (validCardSet n)
  exact le_csSup (validCardSet_bddAbove n) ⟨S, hS, rfl⟩

lemma one_le_g4 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ g4 n := by
  simpa using card_le_g4 (isValid_singleton_one hn)

lemma isValid_mono {m n : ℕ} {S : Finset (ℤ × ℤ)} (hmn : m ≤ n) (hS : IsValid m S) :
    IsValid n S := by
  rcases hS with ⟨hgrid, hcol, hcoc⟩
  refine ⟨?_, hcol, hcoc⟩
  intro p hp
  rcases hgrid p hp with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨hx1, ?_, hy1, ?_⟩ <;> omega

lemma g4_mono {m n : ℕ} (hmn : m ≤ n) : g4 m ≤ g4 n := by
  change sSup (validCardSet m) ≤ sSup (validCardSet n)
  refine csSup_le_csSup (validCardSet_bddAbove n) (validCardSet_nonempty m) ?_
  rintro k ⟨S, hS, rfl⟩
  exact ⟨S, isValid_mono hmn hS, rfl⟩

/-- Signed area determinant for three points. -/
def det3 {R : Type*} [CommRing R] (x₁ y₁ x₂ y₂ x₃ y₃ : R) : R :=
  (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)

/-- Explicit 3x3 determinant. -/
def det3x3 {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) : R :=
  a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂)

/-- Cocircularity determinant for four points (after subtracting row 1). -/
def det4 {R : Type*} [CommRing R] (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : R) : R :=
  det3x3
    (x₂ - x₁) (y₂ - y₁) ((x₂ ^ 2 + y₂ ^ 2) - (x₁ ^ 2 + y₁ ^ 2))
    (x₃ - x₁) (y₃ - y₁) ((x₃ ^ 2 + y₃ ^ 2) - (x₁ ^ 2 + y₁ ^ 2))
    (x₄ - x₁) (y₄ - y₁) ((x₄ ^ 2 + y₄ ^ 2) - (x₁ ^ 2 + y₁ ^ 2))

lemma det3_intCast (p q r : ℤ × ℤ) {R : Type*} [CommRing R] :
    det3 (p.1 : R) (p.2 : R) (q.1 : R) (q.2 : R) (r.1 : R) (r.2 : R) =
      ((det3 p.1 p.2 q.1 q.2 r.1 r.2 : ℤ) : R) := by
  simp only [det3]
  push_cast
  rfl

lemma det4_intCast (a b c d : ℤ × ℤ) {R : Type*} [CommRing R] :
    det4 (a.1 : R) (a.2 : R) (b.1 : R) (b.2 : R) (c.1 : R) (c.2 : R) (d.1 : R) (d.2 : R) =
      ((det4 a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 : ℤ) : R) := by
  simp only [det4, det3x3]
  push_cast
  rfl

lemma det3_eq_zero_of_collinear3 {p q r : ℤ × ℤ} (h : Collinear3 p q r) :
    det3 p.1 p.2 q.1 q.2 r.1 r.2 = 0 := by
  unfold det3
  exact sub_eq_zero.mpr h

lemma det4_eq_zero_of_cocircular4 {a b c d : ℤ × ℤ} (h : Cocircular4 a b c d) :
    det4 a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 = 0 := by
  rcases h with ⟨cx, cy, r2, ha, hb, hc, hd⟩
  have hreal : det4 (a.1 : ℝ) a.2 b.1 b.2 c.1 c.2 d.1 d.2 = 0 := by
    have hba : ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) - ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) =
        2 * cx * ((b.1 : ℝ) - a.1) + 2 * cy * ((b.2 : ℝ) - a.2) := by
      linear_combination hb - ha
    have hca : ((c.1 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2) - ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) =
        2 * cx * ((c.1 : ℝ) - a.1) + 2 * cy * ((c.2 : ℝ) - a.2) := by
      linear_combination hc - ha
    have hda : ((d.1 : ℝ) ^ 2 + (d.2 : ℝ) ^ 2) - ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) =
        2 * cx * ((d.1 : ℝ) - a.1) + 2 * cy * ((d.2 : ℝ) - a.2) := by
      linear_combination hd - ha
    unfold det4
    rw [hba, hca, hda]
    unfold det3x3
    ring
  have hcast : ((det4 a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 : ℤ) : ℝ) = 0 := by
    rw [← det4_intCast]
    exact hreal
  exact Int.cast_eq_zero.mp hcast

lemma det3_shift_one {R : Type*} [CommRing R] (x₁ y₁ x₂ y₂ x₃ y₃ : R) :
    det3 (x₁ + 1) (y₁ + 1) (x₂ + 1) (y₂ + 1) (x₃ + 1) (y₃ + 1) =
      det3 x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold det3
  ring

lemma det4_shift_one {R : Type*} [CommRing R] (x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ : R) :
    det4 (x₁ + 1) (y₁ + 1) (x₂ + 1) (y₂ + 1) (x₃ + 1) (y₃ + 1) (x₄ + 1) (y₄ + 1) =
      det4 x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ := by
  unfold det4 det3x3
  ring

lemma det3_parabola {R : Type*} [CommRing R] (t₁ t₂ t₃ : R) :
    det3 t₁ (t₁ ^ 2) t₂ (t₂ ^ 2) t₃ (t₃ ^ 2) =
      (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) := by
  unfold det3
  ring

lemma det4_parabola {R : Type*} [CommRing R] (t₁ t₂ t₃ t₄ : R) :
    det4 t₁ (t₁ ^ 2) t₂ (t₂ ^ 2) t₃ (t₃ ^ 2) t₄ (t₄ ^ 2) =
      (t₁ + t₂ + t₃ + t₄) * (t₂ - t₁) * (t₃ - t₁) * (t₄ - t₁) *
        (t₃ - t₂) * (t₄ - t₂) * (t₄ - t₃) := by
  unfold det4 det3x3
  ring

lemma det3_linear_transform {R : Type*} [CommRing R] (α x₁ y₁ x₂ y₂ x₃ y₃ : R) :
    det3 (x₁ + α * y₁) (x₁ - α * y₁) (x₂ + α * y₂) (x₂ - α * y₂)
        (x₃ + α * y₃) (x₃ - α * y₃) =
      (-2 * α) * det3 x₁ y₁ x₂ y₂ x₃ y₃ := by
  unfold det3
  ring

lemma det3x3_linear_transform {R : Type*} [CommRing R]
    (α dx₂ dy₂ dz₂ dx₃ dy₃ dz₃ dx₄ dy₄ dz₄ : R) :
    det3x3
        (dx₂ + α * dy₂) (dx₂ - α * dy₂) dz₂
        (dx₃ + α * dy₃) (dx₃ - α * dy₃) dz₃
        (dx₄ + α * dy₄) (dx₄ - α * dy₄) dz₄ =
      (-2 * α) * det3x3 dx₂ dy₂ dz₂ dx₃ dy₃ dz₃ dx₄ dy₄ dz₄ := by
  unfold det3x3
  ring

lemma det3x3_vandermonde {R : Type*} [CommRing R] (t₁ t₂ t₃ t₄ : R) :
    det3x3
        (t₂ - t₁) (t₂ ^ 2 - t₁ ^ 2) (t₂ ^ 3 - t₁ ^ 3)
        (t₃ - t₁) (t₃ ^ 2 - t₁ ^ 2) (t₃ ^ 3 - t₁ ^ 3)
        (t₄ - t₁) (t₄ ^ 2 - t₁ ^ 2) (t₄ ^ 3 - t₁ ^ 3) =
      (t₂ - t₁) * (t₃ - t₁) * (t₄ - t₁) * (t₃ - t₂) * (t₄ - t₂) * (t₄ - t₃) := by
  unfold det3x3
  ring

lemma four_ordered_sum_bounds {m a b c d : ℕ}
    (hb : b < m) (hd : d < m)
    (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    6 ≤ a + b + c + d ∧ a + b + c + d + 10 ≤ 4 * m := by
  rcases lt_or_gt_of_ne hac with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbd with h3 | h3 <;>
  rcases lt_or_gt_of_ne had with h4 | h4 <;> omega

lemma four_distinct_sum_bounds {m a b c d : ℕ}
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    6 ≤ a + b + c + d ∧ a + b + c + d + 10 ≤ 4 * m := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact four_ordered_sum_bounds hb hd h1 h2 hac had hbc hbd
  · have res := four_ordered_sum_bounds hb hc h1 h2 had hac hbd hbc
    omega
  · have res := four_ordered_sum_bounds ha hd h1 h2 hbc hbd hac had
    omega
  · have res := four_ordered_sum_bounds ha hc h1 h2 hbd hbc had hac
    omega

/-- Part 3: Thiele's modular parabola bound `p ≤ 4 * g4 p` for every prime `p`. -/
lemma prime_le_four_mul_g4 (p : ℕ) (hp : Nat.Prime p) : p ≤ 4 * g4 p := by
  by_cases hp4 : p ≤ 4
  · have h1 : 1 ≤ g4 p := one_le_g4 (by have := hp.two_le; omega)
    omega
  have hp5 : 5 ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := (p + 9) / 4
  have hm_le : m ≤ p := by omega
  have h4m_ge : p ≤ 4 * m := by omega
  have h4m_le : 4 * m ≤ p + 9 := by omega
  let pt : ℕ → ℤ × ℤ := fun t => ((t : ℤ) + 1, ((t * t % p : ℕ) : ℤ) + 1)
  have hpt_inj : Function.Injective pt := by
    intro t₁ t₂ h
    have h1 : (t₁ : ℤ) + 1 = (t₂ : ℤ) + 1 := congrArg Prod.fst h
    omega
  have hpt_cast : ∀ t : ℕ,
      (((pt t).1 : ℤ) : ZMod p) = (t : ZMod p) + 1 ∧
      (((pt t).2 : ℤ) : ZMod p) = (t : ZMod p) ^ 2 + 1 := by
    intro t
    refine ⟨by simp [pt], ?_⟩
    simp only [pt]
    push_cast
    ring
  have hsub_ne : ∀ {t₁ t₂ : ℕ}, t₁ < m → t₂ < m → t₁ ≠ t₂ →
      (t₂ : ZMod p) - (t₁ : ZMod p) ≠ 0 := by
    intro t₁ t₂ ht₁ ht₂ hne
    apply sub_ne_zero.mpr
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le ht₂ hm_le),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le ht₁ hm_le)] at hv
    exact hne hv.symm
  set S : Finset (ℤ × ℤ) := (Finset.range m).image pt
  have hS_valid : IsValid p S := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      have htm : t < m := Finset.mem_range.mp ht
      have hmod : t * t % p < p := Nat.mod_lt _ hp.pos
      dsimp only [pt]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · intro q₁ hq₁ q₂ hq₂ q₃ hq₃ h12 h13 h23 hcol
      rcases Finset.mem_image.mp hq₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨t₂, ht₂, rfl⟩
      rcases Finset.mem_image.mp hq₃ with ⟨t₃, ht₃, rfl⟩
      have ht₁m : t₁ < m := Finset.mem_range.mp ht₁
      have ht₂m : t₂ < m := Finset.mem_range.mp ht₂
      have ht₃m : t₃ < m := Finset.mem_range.mp ht₃
      have hne12 : t₁ ≠ t₂ := fun h => h12 (congrArg pt h)
      have hne13 : t₁ ≠ t₃ := fun h => h13 (congrArg pt h)
      have hne23 : t₂ ≠ t₃ := fun h => h23 (congrArg pt h)
      have hdet0 : det3 (pt t₁).1 (pt t₁).2 (pt t₂).1 (pt t₂).2 (pt t₃).1 (pt t₃).2 = 0 :=
        det3_eq_zero_of_collinear3 hcol
      have hz0 : det3 (((pt t₁).1 : ℤ) : ZMod p) (((pt t₁).2 : ℤ) : ZMod p)
          (((pt t₂).1 : ℤ) : ZMod p) (((pt t₂).2 : ℤ) : ZMod p)
          (((pt t₃).1 : ℤ) : ZMod p) (((pt t₃).2 : ℤ) : ZMod p) = 0 := by
        rw [det3_intCast, hdet0, Int.cast_zero]
      rcases hpt_cast t₁ with ⟨hx₁, hy₁⟩
      rcases hpt_cast t₂ with ⟨hx₂, hy₂⟩
      rcases hpt_cast t₃ with ⟨hx₃, hy₃⟩
      rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, det3_shift_one, det3_parabola] at hz0
      have hprod_ne : ((t₂ : ZMod p) - t₁) * ((t₃ : ZMod p) - t₁) * ((t₃ : ZMod p) - t₂) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hsub_ne ht₁m ht₂m hne12) (hsub_ne ht₁m ht₃m hne13))
          (hsub_ne ht₂m ht₃m hne23)
      exact hprod_ne hz0
    · intro q₁ hq₁ q₂ hq₂ q₃ hq₃ q₄ hq₄ h12 h13 h14 h23 h24 h34 hcoc
      rcases Finset.mem_image.mp hq₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨t₂, ht₂, rfl⟩
      rcases Finset.mem_image.mp hq₃ with ⟨t₃, ht₃, rfl⟩
      rcases Finset.mem_image.mp hq₄ with ⟨t₄, ht₄, rfl⟩
      have ht₁m : t₁ < m := Finset.mem_range.mp ht₁
      have ht₂m : t₂ < m := Finset.mem_range.mp ht₂
      have ht₃m : t₃ < m := Finset.mem_range.mp ht₃
      have ht₄m : t₄ < m := Finset.mem_range.mp ht₄
      have hne12 : t₁ ≠ t₂ := fun h => h12 (congrArg pt h)
      have hne13 : t₁ ≠ t₃ := fun h => h13 (congrArg pt h)
      have hne14 : t₁ ≠ t₄ := fun h => h14 (congrArg pt h)
      have hne23 : t₂ ≠ t₃ := fun h => h23 (congrArg pt h)
      have hne24 : t₂ ≠ t₄ := fun h => h24 (congrArg pt h)
      have hne34 : t₃ ≠ t₄ := fun h => h34 (congrArg pt h)
      have hdet0 : det4 (pt t₁).1 (pt t₁).2 (pt t₂).1 (pt t₂).2
          (pt t₃).1 (pt t₃).2 (pt t₄).1 (pt t₄).2 = 0 :=
        det4_eq_zero_of_cocircular4 hcoc
      have hz0 : det4 (((pt t₁).1 : ℤ) : ZMod p) (((pt t₁).2 : ℤ) : ZMod p)
          (((pt t₂).1 : ℤ) : ZMod p) (((pt t₂).2 : ℤ) : ZMod p)
          (((pt t₃).1 : ℤ) : ZMod p) (((pt t₃).2 : ℤ) : ZMod p)
          (((pt t₄).1 : ℤ) : ZMod p) (((pt t₄).2 : ℤ) : ZMod p) = 0 := by
        rw [det4_intCast, hdet0, Int.cast_zero]
      rcases hpt_cast t₁ with ⟨hx₁, hy₁⟩
      rcases hpt_cast t₂ with ⟨hx₂, hy₂⟩
      rcases hpt_cast t₃ with ⟨hx₃, hy₃⟩
      rcases hpt_cast t₄ with ⟨hx₄, hy₄⟩
      rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, hx₄, hy₄, det4_shift_one, det4_parabola] at hz0
      have hsum_bounds :=
        four_distinct_sum_bounds ht₁m ht₂m ht₃m ht₄m hne12 hne13 hne14 hne23 hne24 hne34
      have hsum_pos : 0 < t₁ + t₂ + t₃ + t₄ := by omega
      have hsum_lt : t₁ + t₂ + t₃ + t₄ < p := by omega
      have hsum_ne : (t₁ : ZMod p) + t₂ + t₃ + t₄ ≠ 0 := by
        have hcast : ((t₁ + t₂ + t₃ + t₄ : ℕ) : ZMod p) = (t₁ : ZMod p) + t₂ + t₃ + t₄ := by
          push_cast
          rfl
        rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hsum_pos hsum_lt
      have hprod_ne :
          ((t₁ : ZMod p) + t₂ + t₃ + t₄) *
            ((t₂ : ZMod p) - t₁) * ((t₃ : ZMod p) - t₁) * ((t₄ : ZMod p) - t₁) *
            ((t₃ : ZMod p) - t₂) * ((t₄ : ZMod p) - t₂) * ((t₄ : ZMod p) - t₃) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · apply mul_ne_zero
              · apply mul_ne_zero
                · exact mul_ne_zero hsum_ne (hsub_ne ht₁m ht₂m hne12)
                · exact hsub_ne ht₁m ht₃m hne13
              · exact hsub_ne ht₁m ht₄m hne14
            · exact hsub_ne ht₂m ht₃m hne23
          · exact hsub_ne ht₂m ht₄m hne24
        · exact hsub_ne ht₃m ht₄m hne34
      exact hprod_ne hz0
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hm_le_g4 : m ≤ g4 p := by
    rw [← hcard]
    exact card_le_g4 hS_valid
  omega

/-- Part 2: Universal linear lower bound `n ≤ 8 * g4 n`. -/
lemma id_le_eight_mul_g4 (n : ℕ) : n ≤ 8 * g4 n := by
  by_cases hn0 : n = 0
  · subst hn0
    omega
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : 1 ≤ g4 1 := one_le_g4 le_rfl
    omega
  have hn2 : 2 ≤ n := by omega
  have hm_ne : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hm_ne
  have hpn : p ≤ n := by omega
  have hn2p : n ≤ 2 * p := by omega
  have h4 : p ≤ 4 * g4 p := prime_le_four_mul_g4 p hp
  have hmono : g4 p ≤ g4 n := g4_mono hpn
  omega

/-- Part 4: Full-density lower bound `p ≤ g4 p` for primes `p ≡ 1 (mod 4)`. -/
lemma prime_le_g4_of_mod_four_eq_one (p : ℕ) (hp : Nat.Prime p) (hmod : p % 4 = 1) :
    p ≤ g4 p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 := by omega
  obtain ⟨α, hα⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hne3
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hcast : ((2 : ℕ) : ZMod p) = (2 : ZMod p) := by norm_num
    rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα
    have h10 : (1 : ZMod p) = 0 := by linear_combination -hα
    exact one_ne_zero h10
  have h2α : (2 : ZMod p) * α ≠ 0 := mul_ne_zero h2 hα0
  let fx : ZMod p → ZMod p := fun t => (t + t ^ 2) / 2
  let fy : ZMod p → ZMod p := fun t => (t - t ^ 2) / (2 * α)
  have hsum : ∀ t : ZMod p, fx t + α * fy t = t := by
    intro t
    simp only [fx, fy]
    field_simp
    ring
  have hdiff : ∀ t : ZMod p, fx t - α * fy t = t ^ 2 := by
    intro t
    simp only [fx, fy]
    field_simp
    ring
  have hsq : ∀ t : ZMod p, fx t ^ 2 + fy t ^ 2 = t ^ 3 := by
    intro t
    linear_combination (fx t - α * fy t) * hsum t + t * hdiff t - fy t ^ 2 * hα
  let pt : ZMod p → ℤ × ℤ := fun t => (((fx t).val : ℤ) + 1, ((fy t).val : ℤ) + 1)
  have hpt_inj : Function.Injective pt := by
    intro t₁ t₂ h
    have h1 : ((fx t₁).val : ℤ) + 1 = ((fx t₂).val : ℤ) + 1 := congrArg Prod.fst h
    have h2' : ((fy t₁).val : ℤ) + 1 = ((fy t₂).val : ℤ) + 1 := congrArg Prod.snd h
    have hxv : (fx t₁).val = (fx t₂).val := by omega
    have hyv : (fy t₁).val = (fy t₂).val := by omega
    have hx : fx t₁ = fx t₂ := ZMod.val_injective p hxv
    have hy : fy t₁ = fy t₂ := ZMod.val_injective p hyv
    calc
      t₁ = fx t₁ + α * fy t₁ := (hsum t₁).symm
      _ = fx t₂ + α * fy t₂ := by rw [hx, hy]
      _ = t₂ := hsum t₂
  have hpt_cast : ∀ t : ZMod p,
      (((pt t).1 : ℤ) : ZMod p) = fx t + 1 ∧
      (((pt t).2 : ℤ) : ZMod p) = fy t + 1 := by
    intro t
    refine ⟨?_, ?_⟩ <;>
      · simp only [pt]
        push_cast
        rw [ZMod.natCast_zmod_val]
  set S : Finset (ℤ × ℤ) := Finset.univ.image pt
  have hS_valid : IsValid p S := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, _, rfl⟩
      have hxlt : (fx t).val < p := ZMod.val_lt (fx t)
      have hylt : (fy t).val < p := ZMod.val_lt (fy t)
      dsimp only [pt]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · intro q₁ hq₁ q₂ hq₂ q₃ hq₃ h12 h13 h23 hcol
      rcases Finset.mem_image.mp hq₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨t₂, _, rfl⟩
      rcases Finset.mem_image.mp hq₃ with ⟨t₃, _, rfl⟩
      have hne12 : t₁ ≠ t₂ := fun h => h12 (congrArg pt h)
      have hne13 : t₁ ≠ t₃ := fun h => h13 (congrArg pt h)
      have hne23 : t₂ ≠ t₃ := fun h => h23 (congrArg pt h)
      have hdet0 : det3 (pt t₁).1 (pt t₁).2 (pt t₂).1 (pt t₂).2 (pt t₃).1 (pt t₃).2 = 0 :=
        det3_eq_zero_of_collinear3 hcol
      have hz0 : det3 (((pt t₁).1 : ℤ) : ZMod p) (((pt t₁).2 : ℤ) : ZMod p)
          (((pt t₂).1 : ℤ) : ZMod p) (((pt t₂).2 : ℤ) : ZMod p)
          (((pt t₃).1 : ℤ) : ZMod p) (((pt t₃).2 : ℤ) : ZMod p) = 0 := by
        rw [det3_intCast, hdet0, Int.cast_zero]
      rcases hpt_cast t₁ with ⟨hx₁, hy₁⟩
      rcases hpt_cast t₂ with ⟨hx₂, hy₂⟩
      rcases hpt_cast t₃ with ⟨hx₃, hy₃⟩
      rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, det3_shift_one] at hz0
      have htr := det3_linear_transform α (fx t₁) (fy t₁) (fx t₂) (fy t₂) (fx t₃) (fy t₃)
      rw [hsum t₁, hdiff t₁, hsum t₂, hdiff t₂, hsum t₃, hdiff t₃, det3_parabola, hz0,
        mul_zero] at htr
      have hprod_ne : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne12))
          (sub_ne_zero.mpr (Ne.symm hne13))) (sub_ne_zero.mpr (Ne.symm hne23))
      exact hprod_ne htr
    · intro q₁ hq₁ q₂ hq₂ q₃ hq₃ q₄ hq₄ h12 h13 h14 h23 h24 h34 hcoc
      rcases Finset.mem_image.mp hq₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨t₂, _, rfl⟩
      rcases Finset.mem_image.mp hq₃ with ⟨t₃, _, rfl⟩
      rcases Finset.mem_image.mp hq₄ with ⟨t₄, _, rfl⟩
      have hne12 : t₁ ≠ t₂ := fun h => h12 (congrArg pt h)
      have hne13 : t₁ ≠ t₃ := fun h => h13 (congrArg pt h)
      have hne14 : t₁ ≠ t₄ := fun h => h14 (congrArg pt h)
      have hne23 : t₂ ≠ t₃ := fun h => h23 (congrArg pt h)
      have hne24 : t₂ ≠ t₄ := fun h => h24 (congrArg pt h)
      have hne34 : t₃ ≠ t₄ := fun h => h34 (congrArg pt h)
      have hdet0 : det4 (pt t₁).1 (pt t₁).2 (pt t₂).1 (pt t₂).2
          (pt t₃).1 (pt t₃).2 (pt t₄).1 (pt t₄).2 = 0 :=
        det4_eq_zero_of_cocircular4 hcoc
      have hz0 : det4 (((pt t₁).1 : ℤ) : ZMod p) (((pt t₁).2 : ℤ) : ZMod p)
          (((pt t₂).1 : ℤ) : ZMod p) (((pt t₂).2 : ℤ) : ZMod p)
          (((pt t₃).1 : ℤ) : ZMod p) (((pt t₃).2 : ℤ) : ZMod p)
          (((pt t₄).1 : ℤ) : ZMod p) (((pt t₄).2 : ℤ) : ZMod p) = 0 := by
        rw [det4_intCast, hdet0, Int.cast_zero]
      rcases hpt_cast t₁ with ⟨hx₁, hy₁⟩
      rcases hpt_cast t₂ with ⟨hx₂, hy₂⟩
      rcases hpt_cast t₃ with ⟨hx₃, hy₃⟩
      rcases hpt_cast t₄ with ⟨hx₄, hy₄⟩
      rw [hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, hx₄, hy₄, det4_shift_one] at hz0
      unfold det4 at hz0
      rw [hsq t₁, hsq t₂, hsq t₃, hsq t₄] at hz0
      have htr := det3x3_linear_transform α
        (fx t₂ - fx t₁) (fy t₂ - fy t₁) (t₂ ^ 3 - t₁ ^ 3)
        (fx t₃ - fx t₁) (fy t₃ - fy t₁) (t₃ ^ 3 - t₁ ^ 3)
        (fx t₄ - fx t₁) (fy t₄ - fy t₁) (t₄ ^ 3 - t₁ ^ 3)
      have hls : ∀ u v : ZMod p, (fx u - fx v) + α * (fy u - fy v) = u - v := by
        intro u v
        linear_combination hsum u - hsum v
      have hld : ∀ u v : ZMod p, (fx u - fx v) - α * (fy u - fy v) = u ^ 2 - v ^ 2 := by
        intro u v
        linear_combination hdiff u - hdiff v
      rw [hls t₂ t₁, hld t₂ t₁, hls t₃ t₁, hld t₃ t₁, hls t₄ t₁, hld t₄ t₁,
        det3x3_vandermonde, hz0, mul_zero] at htr
      have hprod_ne :
          (t₂ - t₁) * (t₃ - t₁) * (t₄ - t₁) * (t₃ - t₂) * (t₄ - t₂) * (t₄ - t₃) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · apply mul_ne_zero
              · exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne12))
                  (sub_ne_zero.mpr (Ne.symm hne13))
              · exact sub_ne_zero.mpr (Ne.symm hne14)
            · exact sub_ne_zero.mpr (Ne.symm hne23)
          · exact sub_ne_zero.mpr (Ne.symm hne24)
        · exact sub_ne_zero.mpr (Ne.symm hne34)
      exact hprod_ne htr
  have hcard : S.card = p := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, ZMod.card]
  calc
    p = S.card := hcard.symm
    _ ≤ g4 p := card_le_g4 hS_valid

end OMA_mo_319418_c2

theorem OMA.solution : type_of% @OMA.S_mo_319418_c2.main :=
  ⟨OMA_mo_319418_c2.g4_le_two_mul,
   OMA_mo_319418_c2.id_le_eight_mul_g4,
   OMA_mo_319418_c2.prime_le_four_mul_g4,
   OMA_mo_319418_c2.prime_le_g4_of_mod_four_eq_one⟩
