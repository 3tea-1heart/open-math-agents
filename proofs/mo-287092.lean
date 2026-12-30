import OMAStatements.S_mo_287092

open OMA.S_mo_287092

namespace FourHoledSphere

-- 将两个自由生成元都送到 1，得到自由部分的总指数。
private def exponentSum : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

private def weight (f : Mod04) : ℤ :=
  (∑ i, f.1.toAdd i) + (exponentSum f.2).toAdd

private lemma weight_mul (f g : Mod04) : weight (f * g) = weight f + weight g := by
  simp only [weight, Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul,
    Pi.add_apply, Finset.sum_add_distrib]
  abel

private lemma conj_coords {x y : Mod04} (h : IsConj x y) :
    y.1 = x.1 ∧ exponentSum y.2 = exponentSum x.2 := by
  exact ⟨isConj_iff_eq.mp ((MonoidHom.fst _ _).map_isConj h.symm),
    isConj_iff_eq.mp ((exponentSum.comp (MonoidHom.snd _ _)).map_isConj h.symm)⟩

-- 第三个内部扭转权重为 2，其余扭转为 1。每多出一个单位，
-- 四个边界坐标都至少增加一个单位。
private lemma twist_bounds {t : Mod04} (ht : IsRightTwist t) (i : Fin 4) :
    1 ≤ weight t ∧ weight t ≤ 1 + t.1.toAdd i := by
  rcases ht with ⟨j, rfl⟩ | ⟨b, h⟩ | h
  · by_cases he : i = j <;> simp [weight, boundary, he]
  · obtain ⟨h₁, h₂⟩ := conj_coords h
    unfold weight
    rw [h₁, h₂]
    simp [innerTwist, exponentSum]
  · obtain ⟨h₁, h₂⟩ := conj_coords h
    unfold weight
    rw [h₁, h₂]
    norm_num [thirdTwist, exponentSum]

private lemma word_bounds (w : List Mod04) (hw : ∀ t ∈ w, IsRightTwist t) (i : Fin 4) :
    (w.length : ℤ) ≤ weight w.prod ∧ weight w.prod ≤ w.length + w.prod.1.toAdd i := by
  induction w with
  | nil => simp [weight]
  | cons t w ih =>
    have ht := twist_bounds (hw t (by simp)) i
    have hw' := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      weight_mul, Prod.fst_mul, toAdd_mul, Pi.add_apply]
    omega

private lemma join_words {x y : Mod04} {p q : ℕ} (hx : HasPositiveLength x p)
    (hy : HasPositiveLength y q) : HasPositiveLength (x * y) (p + q) := by
  obtain ⟨u, hu, rfl, rfl⟩ := hx
  obtain ⟨v, hv, rfl, rfl⟩ := hy
  refine ⟨u ++ v, ?_, List.prod_append, List.length_append⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (hu t) (hv t)

private lemma repeat_word {x : Mod04} {p : ℕ} (hx : HasPositiveLength x p) (n : ℕ) :
    HasPositiveLength (x ^ n) (p * n) := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact join_words ih hx

private lemma boundary_add (a b : Fin 4 → ℤ) :
    boundary (a + b) = boundary a * boundary b := by
  apply Prod.ext
  · rfl
  · exact (one_mul _).symm

private lemma boundary_power (n : ℕ) (a : Fin 4 → ℤ) :
    boundary (n • a) = boundary a ^ n := by
  apply Prod.ext
  · rw [Prod.pow_fst]
    exact ofAdd_nsmul n a
  · rw [Prod.pow_snd]
    exact (one_pow n).symm

-- 将每个非负边界指数展开为相应次数的单个边界扭转。
private lemma boundary_word (a : Fin 4 → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ∃ p : ℕ, HasPositiveLength (boundary a) p ∧ (p : ℤ) = ∑ i, a i := by
  let e : Fin 4 → Fin 4 → ℤ := fun i j => if j = i then 1 else 0
  have aux (s : Finset (Fin 4)) :
      HasPositiveLength (boundary (∑ i ∈ s, (a i).toNat • e i)) (∑ i ∈ s, (a i).toNat) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨[], by simp, rfl, rfl⟩
    | @insert i s hi ih =>
      have single : HasPositiveLength (boundary (e i)) 1 := by
        refine ⟨[boundary (e i)], ?_, by simp, rfl⟩
        simpa only [List.mem_singleton, forall_eq] using
          (show IsRightTwist (boundary (e i)) from Or.inl ⟨i, rfl⟩)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, boundary_add, boundary_power]
      exact join_words (by simpa using repeat_word single (a i).toNat) ih
  have hsum : (∑ i, (a i).toNat • e i) = a := by
    funext j
    simp [Finset.sum_apply, e, nsmul_eq_mul, ha]
  refine ⟨∑ i, (a i).toNat, ?_, ?_⟩
  · have hw := aux Finset.univ
    rw [hsum] at hw
    exact hw
  · rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (ha i)

private lemma lantern : HasPositiveLength (boundary (fun _ => 1)) 3 := by
  refine ⟨[innerTwist false, innerTwist true, thirdTwist], ?_, ?_, rfl⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨false, IsConj.refl _⟩)
    · exact Or.inr (Or.inl ⟨true, IsConj.refl _⟩)
    · exact Or.inr (Or.inr (IsConj.refl _))
  · simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    apply Prod.ext
    · simp [innerTwist, thirdTwist, boundary]
    · simp [innerTwist, thirdTwist, boundary]

-- 对给定长度 ℓ，恰好把 d 组四个边界扭转替换为三项灯笼分解。
private lemma boundary_lengths (a : Fin 4 → ℤ) (ℓ : ℕ) :
    HasPositiveLength (boundary a) ℓ ↔
      (ℓ : ℤ) ≤ ∑ i, a i ∧ ∀ i, (∑ j, a j) ≤ ℓ + a i := by
  constructor
  · rintro ⟨w, hw, hp, hl⟩
    have hb (i : Fin 4) := word_bounds w hw i
    simp [hp, hl, weight, boundary] at hb
    exact ⟨(hb 0).1, fun i => (hb i).2⟩
  · rintro ⟨hlo, hhi⟩
    let d := ((∑ i, a i) - ℓ).toNat
    have hd : (d : ℤ) = (∑ i, a i) - ℓ := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
    let r : Fin 4 → ℤ := fun i => a i - d
    have hr (i : Fin 4) : 0 ≤ r i := by
      dsimp [r]
      specialize hhi i
      omega
    obtain ⟨p, hw, hp⟩ := boundary_word r hr
    have hs : (∑ i, r i) = (∑ i, a i) - 4 * d := by
      simp [r, Finset.sum_sub_distrib]
    have hword := join_words hw (repeat_word lantern d)
    have he : r + d • (fun _ : Fin 4 => (1 : ℤ)) = a := by
      funext i
      simp [r, nsmul_eq_mul]
    have hl : p + 3 * d = ℓ := by omega
    rw [← boundary_power, ← boundary_add, he, hl] at hword
    exact hword

end FourHoledSphere

open FourHoledSphere

theorem OMA.solution : type_of% @OMA.S_mo_287092.main := by
  rintro ⟨a, u⟩ n k hn h
  -- 自由群无挠，故自由周期类的自由群坐标必为单位元。
  have hu : u ^ n = 1 := by
    simpa only [Prod.pow_snd, boundary] using congrArg Prod.snd h
  have hu' := (pow_eq_one_iff_left hn.ne').mp hu
  subst u
  change boundary a.toAdd ^ n = boundary k at h
  rw [← boundary_power] at h
  have hk : n • a.toAdd = k := congrArg (fun x : Mod04 => x.1.toAdd) h
  subst k
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  constructor
  · simp only [Pi.smul_apply, nsmul_eq_mul, mul_nonneg_iff_of_pos_left hn']
    constructor
    · intro ha
      obtain ⟨p, hw, _⟩ := boundary_word a.toAdd ha
      exact ⟨p, hw⟩
    · rintro ⟨ℓ, hℓ⟩ i
      obtain ⟨hlo, hhi⟩ := (boundary_lengths a.toAdd ℓ).mp hℓ
      specialize hhi i
      omega
  · intro ℓ
    simp only [Pi.smul_apply, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add,
      mul_le_mul_iff_right₀ hn']
    exact boundary_lengths a.toAdd ℓ
