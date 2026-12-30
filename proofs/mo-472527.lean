import OMAStatements.S_mo_472527

open OMA.S_mo_472527

namespace Toric472527

private theorem coords {u v w : ℤ × ℤ} {a b : ℕ} (h : a • u + b • v = w) :
    (a : ℤ) * u.1 + b * v.1 = w.1 ∧ (a : ℤ) * u.2 + b * v.2 = w.2 := by
  have h₁ : a • u.1 + b • v.1 = w.1 := congrArg Prod.fst h
  have h₂ : a • u.2 + b • v.2 = w.2 := congrArg Prod.snd h
  simpa only [nsmul_eq_mul] using And.intro h₁ h₂

-- 若第一个生成元竖直，则横坐标为 1 的格点迫使第二个生成元的横坐标为 1。
-- 再用斜边上的点 (r,p) 迫使该生成元落在斜边上。
private theorem vertical {r : ℕ} (hr : 0 < (r : ℤ)) {p : ℤ}
    {u v : ℤ × ℤ} (hu : u ∈ cone r p) (hv : v ∈ cone r p) (hu₀ : u.1 = 0)
    (gen : ∀ w ∈ cone r p, ∃ a b : ℕ, a • u + b • v = w) : (r : ℤ) ∣ p := by
  have hu₂ : 0 ≤ u.2 := by
    apply (mul_nonneg_iff_of_pos_left hr).mp
    simpa [hu₀] using hu.2
  have hpt : (1, p / (r : ℤ) + 1) ∈ cone r p := by
    refine ⟨by simp, ?_⟩
    change p * 1 ≤ (r : ℤ) * (p / (r : ℤ) + 1)
    rw [mul_one, mul_add, mul_one]
    have := Int.emod_add_mul_ediv p (r : ℤ)
    have := Int.emod_lt_of_pos p hr
    omega
  obtain ⟨a, b, hab⟩ := gen _ hpt
  have hb := (coords hab).1
  simp only [hu₀, mul_zero, zero_add] at hb
  have hb₁ : 1 ≤ (b : ℤ) := by
    have : (b : ℤ) ≠ 0 := by intro e; simp [e] at hb
    omega
  have hv₁ : v.1 = 1 := by
    have hpos := hv.1
    have hn : v.1 ≠ 0 := by intro e; simp [e] at hb
    have := mul_le_mul_of_nonneg_right hb₁ hpos
    omega
  obtain ⟨c, d, hcd⟩ := gen ((r : ℤ), p) ⟨hr.le, le_of_eq (mul_comm _ _)⟩
  obtain ⟨hd, hp⟩ := coords hcd
  simp only [hu₀, hv₁, mul_zero, zero_add, mul_one] at hd
  change (c : ℤ) * u.2 + d * v.2 = p at hp
  rw [hd] at hp
  refine ⟨v.2, le_antisymm ?_ ?_⟩
  · simpa [hv₁] using hv.2
  · have := mul_nonneg (Int.natCast_nonneg c) hu₂
    omega

private theorem generators {r : ℕ} (hr : 0 < (r : ℤ)) (p : ℤ) :
    (∃ u ∈ cone r p, ∃ v ∈ cone r p, ∀ w ∈ cone r p,
      ∃ a b : ℕ, a • u + b • v = w) ↔ (r : ℤ) ∣ p := by
  constructor
  · rintro ⟨u, hu, v, hv, gen⟩
    obtain ⟨a, b, hab⟩ := gen (0, 1) ⟨le_rfl, by simp⟩
    have h : (a : ℤ) * u.1 + b * v.1 = 0 := (coords hab).1
    have ha := mul_nonneg (Int.natCast_nonneg a) hu.1
    have hb := mul_nonneg (Int.natCast_nonneg b) hv.1
    by_cases e : u.1 = 0
    · exact vertical hr hu hv e gen
    have ea := (mul_eq_zero.mp (show (a : ℤ) * u.1 = 0 by omega)).resolve_right e
    have ev : v.1 = 0 := by
      rcases mul_eq_zero.mp (show (b : ℤ) * v.1 = 0 by omega) with eb | ev
      · have h₂ : (a : ℤ) * u.2 + b * v.2 = 1 := (coords hab).2
        simp [ea, eb] at h₂
      · exact ev
    apply vertical hr hv hu ev
    intro w hw
    obtain ⟨c, d, hcd⟩ := gen w hw
    exact ⟨d, c, (add_comm _ _).trans hcd⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(0, 1), ⟨le_rfl, by simp⟩,
      (1, k), ⟨by simp, by simp⟩, ?_⟩
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change 0 ≤ s at hs
    change (r : ℤ) * k * s ≤ r * t at ht
    rw [mul_assoc] at ht
    have h := sub_nonneg.mpr ((mul_le_mul_iff_right₀ hr).mp ht)
    refine ⟨(t - k * s).toNat, s.toNat, Prod.ext ?_ ?_⟩
    · change (t - k * s).toNat • (0 : ℤ) + s.toNat • (1 : ℤ) = s
      simp [Int.toNat_of_nonneg hs]
    · change (t - k * s).toNat • (1 : ℤ) + s.toNat • k = t
      rw [nsmul_eq_mul, nsmul_eq_mul, Int.toNat_of_nonneg hs, Int.toNat_of_nonneg h]
      ring

-- 测试两条边射线即可刻画全部整性条件。
private theorem polar {r : ℕ} (hr : 0 < (r : ℤ)) (p : ℤ) :
    integral r p = cone r (-p) := by
  ext v
  constructor
  · intro h
    have h₀ := h (0, 1) ⟨le_rfl, by simp⟩
    have h₁ := h ((r : ℤ), p) ⟨hr.le, le_of_eq (mul_comm _ _)⟩
    refine ⟨by simpa using h₀, ?_⟩
    change 0 ≤ (r : ℤ) * v.2 + p * v.1 at h₁
    rw [neg_mul]
    omega
  · rintro ⟨hv, hv'⟩ m ⟨hm, hm'⟩
    apply (mul_nonneg_iff_of_pos_left hr).mp
    linear_combination m.1 * hv' + v.1 * hm'

private theorem mem {r : ℕ} (hr : 0 < (r : ℤ)) (p : ℤ) (m : ℤ × ℤ) :
    m ∈ integral r p ↔ 0 ≤ m.1 ∧ 0 ≤ p * m.1 / (r : ℤ) + m.2 := by
  rw [polar hr]
  change 0 ≤ m.1 ∧ -p * m.1 ≤ (r : ℤ) * m.2 ↔ _
  have h : -m.2 ≤ p * m.1 / (r : ℤ) ↔ -m.2 * r ≤ p * m.1 :=
    Int.le_ediv_iff_mul_le hr
  rw [neg_mul, mul_comm m.2] at h
  rw [neg_mul]
  omega

private theorem split_div {r : ℕ} (hr : 0 < (r : ℤ)) (p i a : ℤ) :
    p * (i + (r : ℤ) * a) / (r : ℤ) = p * i / (r : ℤ) + p * a := by
  rw [mul_add, show p * ((r : ℤ) * a) = (r : ℤ) * (p * a) by ring,
      Int.add_mul_ediv_left _ _ hr.ne']

-- 每个余数类是沿两条边射线的一个自由平移，且分解唯一。
private def lattice {r : ℕ} (hr : 0 < (r : ℤ)) (p : ℤ) :
    (Fin r × ℕ × ℕ) ≃ integral r p where
  toFun s := ⟨((s.1.val : ℤ) + (r : ℤ) * s.2.1,
    -(p * (s.1.val : ℤ) / (r : ℤ)) + (-p) * s.2.1 + s.2.2), by
      apply (mem hr p _).mpr
      dsimp only
      constructor
      · positivity
      · rw [split_div hr, neg_mul]
        omega⟩
  invFun v := (⟨(v.val.1 % (r : ℤ)).toNat, by
                  have := Int.emod_lt_of_pos v.val.1 hr
                  omega⟩,
              (v.val.1 / (r : ℤ)).toNat, (p * v.val.1 / (r : ℤ) + v.val.2).toNat)
  left_inv := by
    rintro ⟨i, a, b⟩
    have h : ((i.val : ℤ) + (r : ℤ) * a) / (r : ℤ) = a ∧
        ((i.val : ℤ) + (r : ℤ) * a) % (r : ℤ) = i.val :=
      (Int.ediv_emod_unique'' hr.ne').2 ⟨rfl, by omega, by rw [abs_of_pos hr]; omega⟩
    refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [h.2, Int.toNat_natCast]
    · rw [h.1, Int.toNat_natCast]
    · rw [split_div hr, neg_mul]
      omega
  right_inv := by
    rintro ⟨⟨s, t⟩, h⟩
    obtain ⟨hs, ht⟩ := (mem hr p _).mp h
    dsimp only at hs ht
    have hi := Int.emod_nonneg s hr.ne'
    have ha := Int.ediv_nonneg hs hr.le
    have hd := split_div hr p (s % (r : ℤ)) (s / (r : ℤ))
    rw [Int.emod_add_mul_ediv] at hd
    refine Subtype.ext (Prod.ext ?_ ?_) <;> dsimp only
    · rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg ha, Int.emod_add_mul_ediv]
    · rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg ht, neg_mul]
      omega

private theorem productSum {ι κ : Type} {f : ι → ℂ} {g : κ → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun x : ι × κ ↦ f x.1 * g x.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

-- 有限个二维几何级数。沿系数为 1 的余数类取子级数，得到收敛的必要条件。
set_option maxHeartbeats 600000 in
private theorem series {r : ℕ} (f : Fin r → ℂ) (i : Fin r) (hi : f i = 1)
    (A B z : ℂ) :
    HasSum (fun s : Fin r × ℕ × ℕ ↦ f s.1 * (A ^ s.2.1 * B ^ s.2.2)) z ↔
      ‖A‖ < 1 ∧ ‖B‖ < 1 ∧ z = (∑ j, f j) / ((1 - A) * (1 - B)) := by
  have eval (ha : ‖A‖ < 1) (hb : ‖B‖ < 1) :
      HasSum (fun s : Fin r × ℕ × ℕ ↦ f s.1 * (A ^ s.2.1 * B ^ s.2.2))
        ((∑ j, f j) / ((1 - A) * (1 - B))) := by
    have hA := hasSum_geometric_of_norm_lt_one ha
    have hB := hasSum_geometric_of_norm_lt_one hb
    have hAB := productSum hA hB
    have h := productSum (hasSum_fintype f) hAB
    rw [div_eq_mul_inv, mul_inv]
    exact h
  constructor
  · intro h
    have ha : ‖A‖ < 1 := by
      apply summable_geometric_iff_norm_lt_one.mp
      have hinj : Function.Injective (fun n : ℕ ↦ (i, n, (0 : ℕ))) :=
        fun _ _ e ↦ congrArg (fun s ↦ s.2.1) e
      simpa only [Function.comp_def, hi, pow_zero, mul_one, one_mul] using
        h.summable.comp_injective hinj
    have hb : ‖B‖ < 1 := by
      apply summable_geometric_iff_norm_lt_one.mp
      have hinj : Function.Injective (fun n : ℕ ↦ (i, (0 : ℕ), n)) :=
        fun _ _ e ↦ congrArg (fun s ↦ s.2.2) e
      simpa only [Function.comp_def, hi, pow_zero, mul_one, one_mul] using
        h.summable.comp_injective hinj
    exact ⟨ha, hb, h.unique (eval ha hb)⟩
  · rintro ⟨ha, hb, rfl⟩
    exact eval ha hb

end Toric472527

open Toric472527

theorem OMA.solution : type_of% @OMA.S_mo_472527.main := by
  intro r hr p
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  refine ⟨generators hr' p, polar hr' p, ?_⟩
  intro x y hx hy z
  let f : Fin r → ℂ := fun i ↦ x ^ i.val * y ^ (-(p * (i.val : ℤ) / (r : ℤ)))
  let i₀ : Fin r := ⟨0, hr⟩
  have hi₀ : f i₀ = 1 := by simp [f, i₀]
  rw [← (lattice hr' p).hasSum_iff]
  have transform :
      (fun v : integral r p ↦ x ^ v.val.1 * y ^ v.val.2) ∘ lattice hr' p =
      (fun s : Fin r × ℕ × ℕ ↦ f s.1 * ((x ^ r * y ^ (-p)) ^ s.2.1 * y ^ s.2.2)) := by
    funext s
    dsimp only [Function.comp_apply, lattice, Equiv.coe_fn_mk, f]
    rw [zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hy, zpow_mul x, zpow_mul y, mul_pow]
    simp only [zpow_natCast]
    ring
  rw [transform]
  exact series f i₀ hi₀ _ _ _
