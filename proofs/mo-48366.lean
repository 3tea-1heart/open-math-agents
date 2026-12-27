import OMAStatements.S_mo_48366

namespace OMA.P48366

open OMA.S_mo_48366

noncomputable def S (m n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) n

theorem mem_S {m n : ℕ} {i j : ℤ} : (i, j) ∈ S m n ↔ 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n := by
  simp [S, and_assoc]

theorem hom_le (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : ℤ → ℤ → ℝ)
    (hw : IsSol m n 0 0 0 0 w) : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j ≤ 0 := by
  obtain ⟨hD, hN, hL⟩ := hw
  obtain ⟨⟨i0, j0⟩, h0, hmax⟩ := Finset.exists_max_image (S m n) (fun p => w p.1 p.2)
    ⟨(1, 1), mem_S.2 ⟨le_rfl, by exact_mod_cast hm, le_rfl, by exact_mod_cast hn⟩⟩
  set M := w i0 j0
  have hmx : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j ≤ M :=
    fun i j a b c d => hmax (i, j) (mem_S.2 ⟨a, b, c, d⟩)
  intro i j hi1 hi2 hj1 hj2
  by_contra! hp
  have hM : 0 < M := hp.trans_le (hmx i j hi1 hi2 hj1 hj2)
  have hlt : ∀ k : ℕ, (k : ℤ) ≤ m → ∀ j : ℤ, 1 ≤ j → j ≤ n → w k j < M := by
    intro k
    induction k with
    | zero => intro _ j hj1 hj2; rw [Nat.cast_zero, (hD j hj1 hj2).1]; exact hM
    | succ k ih =>
      intro hk j hj1 hj2
      have h1 : 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
      have hleft : w ((k + 1 : ℕ) - 1 : ℤ) j < M := by
        simpa [Nat.cast_add] using ih (by omega) j hj1 hj2
      have hright : w (((k + 1 : ℕ) : ℤ) + 1) j ≤ M := by
        rcases eq_or_lt_of_le hk with he | hl
        · rw [he, (hD j hj1 hj2).2]; exact hM.le
        · exact hmx _ _ (by omega) (by omega) hj1 hj2
      have hbot : w (k + 1 : ℕ) (j - 1) ≤ M := by
        rcases eq_or_lt_of_le hj1 with he | hl
        · have e := (hN _ h1 hk).1; simp only [Pi.zero_apply, sub_eq_zero] at e
          rw [← he, sub_self, e]; exact hmx _ _ h1 hk le_rfl (by omega)
        · exact hmx _ _ h1 hk (by omega) (by omega)
      have htop : w (k + 1 : ℕ) (j + 1) ≤ M := by
        rcases eq_or_lt_of_le hj2 with he | hl
        · have e := (hN _ h1 hk).2; simp only [Pi.zero_apply, sub_eq_zero] at e
          rw [he, e]; exact hmx _ _ h1 hk (by omega) le_rfl
        · exact hmx _ _ h1 hk (by omega) (by omega)
      linarith [hL (k + 1 : ℕ) j h1 hk hj1 hj2]
  obtain ⟨hi01, hi02, hj01, hj02⟩ := mem_S.1 h0
  have := hlt i0.toNat (by omega) j0 hj01 hj02
  rw [show (i0.toNat : ℤ) = i0 by omega] at this
  exact lt_irrefl M this

theorem sub_sol (m n : ℕ) (a b c d : ℤ → ℝ) (u v : ℤ → ℤ → ℝ) (hu : IsSol m n a b c d u)
    (hv : IsSol m n a b c d v) : IsSol m n 0 0 0 0 (fun i j => v i j - u i j) := by
  refine ⟨fun j x y => ?_, fun i x y => ?_, fun i j x y z t => ?_⟩
  · have := hu.1 j x y; have := hv.1 j x y; simp only [Pi.zero_apply]; constructor <;> linarith
  · have := hu.2.1 i x y; have := hv.2.1 i x y; simp only [Pi.zero_apply]; constructor <;> linarith
  · linarith [hu.2.2 i j x y z t, hv.2.2 i j x y z t]

theorem hom_zero (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : ℤ → ℤ → ℝ)
    (hw : IsSol m n 0 0 0 0 w) : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j = 0 := by
  have hz : IsSol m n 0 0 0 0 (fun _ _ => 0) :=
    ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ _ => by simp⟩
  intro i j a b c d
  linarith [hom_le m n hm hn w hw i j a b c d,
    hom_le m n hm hn _ (sub_sol m n 0 0 0 0 w _ hw hz) i j a b c d]

noncomputable def val {m n : ℕ} (w : S m n → ℝ) (i j : ℤ) : ℝ :=
  if h : (i, j) ∈ S m n then w ⟨(i, j), h⟩ else 0

noncomputable def ext (m n : ℕ) (a b c d : ℤ → ℝ) (w : S m n → ℝ) (i j : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ m then
    if 1 ≤ j ∧ j ≤ n then val w i j
    else if j = 0 then val w i 1 + c i
    else if j = n + 1 then val w i n + d i else 0
  else if i = 0 then a j else if i = m + 1 then b j else 0

theorem ext_bdry (m n : ℕ) (hn : 1 ≤ n) (a b c d : ℤ → ℝ) (w : S m n → ℝ) :
    (∀ j : ℤ, 1 ≤ j → j ≤ n → ext m n a b c d w 0 j = a j ∧ ext m n a b c d w (m + 1) j = b j) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ m → ext m n a b c d w i 0 - ext m n a b c d w i 1 = c i ∧
      ext m n a b c d w i (n + 1) - ext m n a b c d w i n = d i) := by
  refine ⟨fun j _ _ => ⟨?_, ?_⟩, fun i x y => ⟨?_, ?_⟩⟩ <;> simp only [ext]
  · simp
  · simp [show (m : ℤ) + 1 ≠ 0 by omega]
  · simp [x, y, show 1 ≤ (n : ℤ) by omega]
  · simp [x, y, show (1 : ℤ) ≤ n by omega, show (n : ℤ) + 1 ≠ 0 by omega, show ¬((n : ℤ) + 1 ≤ n) by omega]

theorem ext_add (m n : ℕ) (a b c d : ℤ → ℝ) (w : S m n → ℝ) (i j : ℤ) :
    ext m n a b c d w i j = ext m n a b c d 0 i j + ext m n 0 0 0 0 w i j := by
  unfold ext val; split_ifs <;> simp <;> ring

theorem ext_lin (m n : ℕ) (r : ℝ) (w w' : S m n → ℝ) (i j : ℤ) :
    ext m n 0 0 0 0 (r • w + w') i j = r * ext m n 0 0 0 0 w i j + ext m n 0 0 0 0 w' i j := by
  unfold ext val; split_ifs <;> simp

noncomputable def res (u : ℤ → ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u (p.1 - 1) p.2 + u (p.1 + 1) p.2 + u p.1 (p.2 - 1) + u p.1 (p.2 + 1) - 4 * u p.1 p.2

noncomputable def L (m n : ℕ) : (S m n → ℝ) →ₗ[ℝ] (S m n → ℝ) where
  toFun w p := res (ext m n 0 0 0 0 w) p.1
  map_add' w w' := by
    funext p
    have e : ∀ i j, ext m n 0 0 0 0 (w + w') i j = ext m n 0 0 0 0 w i j + ext m n 0 0 0 0 w' i j :=
      fun i j => by simpa only [one_smul, one_mul] using ext_lin m n 1 w w' i j
    simp only [res, Pi.add_apply, e]; ring
  map_smul' r w := by
    funext p
    have h0 : ∀ i j, ext m n 0 0 0 0 0 i j = 0 := fun i j => by unfold ext val; split_ifs <;> simp
    have e : ∀ i j, ext m n 0 0 0 0 (r • w) i j = r * ext m n 0 0 0 0 w i j :=
      fun i j => by simpa only [add_zero, h0] using ext_lin m n r w 0 i j
    simp only [res, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, e]; ring

end OMA.P48366

open OMA.S_mo_48366 OMA.P48366 in
theorem OMA.solution : type_of% @OMA.S_mo_48366.main := by
  intro m n hm hn a b c d
  have hinj : Function.Injective (L m n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨hD, hN⟩ := ext_bdry m n hn 0 0 0 0 w
    have hsol : IsSol m n 0 0 0 0 (ext m n 0 0 0 0 w) :=
      ⟨hD, hN, fun i j x y z t => by
        have := congrFun hw ⟨(i, j), mem_S.2 ⟨x, y, z, t⟩⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, res, Pi.zero_apply] at this; linarith⟩
    funext ⟨⟨i, j⟩, hp⟩
    obtain ⟨x, y, z, t⟩ := mem_S.1 hp
    have h := hom_zero m n hm hn _ hsol i j x y z t
    simpa [ext, val, x, y, z, t, hp] using h
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj (fun p => -res (ext m n a b c d 0) p.1)
  obtain ⟨hD, hN⟩ := ext_bdry m n hn a b c d w
  have hsol : IsSol m n a b c d (ext m n a b c d w) :=
    ⟨hD, hN, fun i j x y z t => by
      have := congrFun hw ⟨(i, j), mem_S.2 ⟨x, y, z, t⟩⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, res] at this
      simp only [ext_add m n a b c d w]; linarith⟩
  refine ⟨_, hsol, fun v hv i j hi0 hi1 hj0 hj1 hij => ?_⟩
  have hdiff := sub_sol m n a b c d _ v hsol hv
  have hz := hom_zero m n hm hn _ hdiff
  rcases hij with ⟨x, y⟩ | ⟨z, t⟩
  · by_cases hj : 1 ≤ j ∧ j ≤ n
    · linarith [hz i j x y hj.1 hj.2]
    · rcases (show j = 0 ∨ j = n + 1 by omega) with rfl | rfl
      · linarith [(hv.2.1 i x y).1, (hsol.2.1 i x y).1, hz i 1 x y le_rfl (by omega)]
      · linarith [(hv.2.1 i x y).2, (hsol.2.1 i x y).2, hz i n x y (by omega) le_rfl]
  · by_cases hi : 1 ≤ i ∧ i ≤ m
    · linarith [hz i j hi.1 hi.2 z t]
    · rcases (show i = 0 ∨ i = m + 1 by omega) with rfl | rfl
      · rw [(hv.1 j z t).1, (hsol.1 j z t).1]
      · rw [(hv.1 j z t).2, (hsol.1 j z t).2]
