import OMAStatements.S_mo_150125_c2

namespace OMA.P_mo_150125_c2
open OMA.S_mo_150125_c2
open scoped Manifold ContDiff

/-- reflection in the horizontal axis -/
noncomputable def rho : Plane ≃ᵢ Plane where
  toFun p := !₂[p 0, - p 1]
  invFun p := !₂[p 0, - p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    ring

lemma rho_apply (p : Plane) : rho p = !₂[p 0, - p 1] := rfl

lemma rho_rho (p : Plane) : rho (rho p) = p := rho.toEquiv.left_inv p

lemma mem_ball_iff (p : Plane) : p ∈ Metric.ball (0 : Plane) 1 ↔ p 0 ^ 2 + p 1 ^ 2 < 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
  simp [Fin.sum_univ_two]

/-- the positions of the punctures -/
noncomputable def pt (n k : ℕ) : ℝ := (2 * k + 1 - n) / n

lemma pt_inj {n : ℕ} (hn : 2 ≤ n) {j k : ℕ} (h : pt n j = pt n k) : j = k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold pt at h
  field_simp at h
  have : (j : ℝ) = k := by linarith
  exact_mod_cast this

lemma pt_sq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) : pt n k ^ 2 < 1 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  unfold pt
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  constructor
  · rw [lt_div_iff₀ hn']; linarith
  · rw [div_lt_iff₀ hn']; linarith

lemma pt_neg {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) : pt n (n - 1 - k) = - pt n k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  unfold pt
  rw [this]
  field_simp
  ring

noncomputable def SA (n : ℕ) : Finset Plane := (Finset.range n).image fun k => !₂[pt n k, 0]
noncomputable def SB (n : ℕ) : Finset Plane := (Finset.range n).image fun k => !₂[0, pt n k]

lemma mem_SA {n : ℕ} {p : Plane} : p ∈ SA n ↔ ∃ k < n, p 0 = pt n k ∧ p 1 = 0 := by
  simp only [SA, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp, by simp⟩
  · rintro ⟨k, hk, h0, h1⟩
    refine ⟨k, hk, ?_⟩
    ext i; fin_cases i <;> simp [h0, h1]

lemma mem_SB {n : ℕ} {p : Plane} : p ∈ SB n ↔ ∃ k < n, p 0 = 0 ∧ p 1 = pt n k := by
  simp only [SB, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp, by simp⟩
  · rintro ⟨k, hk, h0, h1⟩
    refine ⟨k, hk, ?_⟩
    ext i; fin_cases i <;> simp [h0, h1]

def disc (S : Finset Plane) : TopologicalSpace.Opens Plane :=
  ⟨Metric.ball 0 1 \ (S : Set Plane), Metric.isOpen_ball.sdiff S.finite_toSet.isClosed⟩

lemma mem_disc {S : Finset Plane} {p : Plane} :
    p ∈ disc S ↔ p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p ∉ S := by
  rw [← mem_ball_iff]; rfl

lemma punctured_A {n : ℕ} (hn : 2 ≤ n) : IsPuncturedDisc n (disc (SA n) : Set Plane) := by
  refine ⟨SA n, ?_, ?_, ⟨Homeomorph.refl _⟩⟩
  · intro p hp
    obtain ⟨k, hk, h0, h1⟩ := mem_SA.1 hp
    rw [mem_ball_iff, h0, h1]
    simpa using pt_sq hn hk
  · rw [SA, Finset.card_image_of_injective, Finset.card_range]
    intro j k h
    exact pt_inj hn (by simpa using congrArg (fun p : Plane => p 0) h)

lemma punctured_B {n : ℕ} (hn : 2 ≤ n) : IsPuncturedDisc n (disc (SB n) : Set Plane) := by
  refine ⟨SB n, ?_, ?_, ⟨Homeomorph.refl _⟩⟩
  · intro p hp
    obtain ⟨k, hk, h0, h1⟩ := mem_SB.1 hp
    rw [mem_ball_iff, h0, h1]
    simpa using pt_sq hn hk
  · rw [SB, Finset.card_image_of_injective, Finset.card_range]
    intro j k h
    exact pt_inj hn (by simpa using congrArg (fun p : Plane => p 1) h)

lemma image_eq {S : Finset Plane} (h : ∀ p ∈ S, rho p ∈ S) :
    rho '' (disc S : Set Plane) = disc S := by
  have key : ∀ p ∈ disc S, rho p ∈ disc S := by
    intro p hp
    rw [mem_disc] at hp ⊢
    refine ⟨by simpa [rho_apply] using hp.1, fun hq => hp.2 ?_⟩
    simpa [rho_rho] using h _ hq
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩; exact key q hq
  · intro hp; exact ⟨rho p, key p hp, rho_rho p⟩

lemma rho_SA {n : ℕ} : ∀ p ∈ SA n, rho p ∈ SA n := by
  intro p hp
  obtain ⟨k, hk, h0, h1⟩ := mem_SA.1 hp
  exact mem_SA.2 ⟨k, hk, by simp [rho_apply, h0], by simp [rho_apply, h1]⟩

lemma rho_SB {n : ℕ} (hn : 2 ≤ n) : ∀ p ∈ SB n, rho p ∈ SB n := by
  intro p hp
  obtain ⟨k, hk, h0, h1⟩ := mem_SB.1 hp
  exact mem_SB.2 ⟨n - 1 - k, by omega, by simp [rho_apply, h0],
    by simp [rho_apply, h1, pt_neg hn hk]⟩

/-- Two points of the axis in `A` on different sides of a puncture cannot be mapped to points of the
axis whose joining segment lies in `B`. -/
lemma no_cross {n : ℕ} (g : disc (SB n) → disc (SA n)) (hg : Continuous g)
    (hfix : ∀ b : disc (SB n), (b : Plane) 1 = 0 → (g b : Plane) 1 = 0)
    (b c : disc (SB n)) (hb : (b : Plane) 1 = 0) (hc : (c : Plane) 1 = 0)
    (hsign : 0 ≤ (b : Plane) 0 * (c : Plane) 0)
    (k : ℕ) (hk : k < n) (h1 : (g b : Plane) 0 < pt n k) (h2 : pt n k < (g c : Plane) 0) :
    False := by
  have hbB := mem_disc.1 b.2
  have hcB := mem_disc.1 c.2
  rw [hb] at hbB
  rw [hc] at hcB
  set s := (b : Plane) 0 with hs
  set t := (c : Plane) 0 with ht
  have hs1 : |s| < 1 := (sq_lt_one_iff_abs_lt_one s).1 (by linarith [hbB.1])
  have ht1 : |t| < 1 := (sq_lt_one_iff_abs_lt_one t).1 (by linarith [hcB.1])
  rw [abs_lt] at hs1 ht1
  have hmem : ∀ u : Set.uIcc s t, (!₂[(u : ℝ), 0] : Plane) ∈ disc (SB n) := by
    rintro ⟨u, hu⟩
    have hu' := Set.mem_uIcc.1 hu
    rw [mem_disc]
    refine ⟨?_, fun hS => ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : u ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one, abs_lt]
        rcases hu' with h | h <;> constructor <;> linarith [h.1, h.2, hs1.1, hs1.2, ht1.1, ht1.2]
      linarith
    · obtain ⟨j, hj, e0, e1⟩ := mem_SB.1 hS
      have e0 : u = 0 := by simpa using e0
      have e2 : (0 : ℝ) = pt n j := by simpa using e1
      subst e0
      have : s = 0 ∨ t = 0 := by
        by_contra hcon
        push Not at hcon
        rcases hu' with h | h
        · have := lt_of_le_of_ne h.1 hcon.1
          have := lt_of_le_of_ne h.2 (Ne.symm hcon.2)
          nlinarith
        · have := lt_of_le_of_ne h.1 hcon.2
          have := lt_of_le_of_ne h.2 (Ne.symm hcon.1)
          nlinarith
      rcases this with h | h
      · exact hbB.2 (mem_SB.2 ⟨j, hj, h, by rw [hb, e2]⟩)
      · exact hcB.2 (mem_SB.2 ⟨j, hj, h, by rw [hc, e2]⟩)
  let γ : Set.uIcc s t → disc (SB n) := fun u => ⟨!₂[(u : ℝ), 0], hmem u⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hh : Continuous fun u => (g (γ u) : Plane) 0 := by
    have : Continuous fun u => (g (γ u) : Plane) := continuous_subtype_val.comp (hg.comp hγ)
    fun_prop
  have hpre : PreconnectedSpace (Set.uIcc s t) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  have es : γ ⟨s, Set.left_mem_uIcc⟩ = b := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [γ, hs, hb]
  have et : γ ⟨t, Set.right_mem_uIcc⟩ = c := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [γ, ht, hc]
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := pt n k) hh
    ⟨⟨s, Set.left_mem_uIcc⟩, by rw [es]; exact h1.le⟩
    ⟨⟨t, Set.right_mem_uIcc⟩, by rw [et]; exact h2.le⟩
  exact (mem_disc.1 (g (γ u)).2).2 (mem_SA.2 ⟨k, hk, hu, hfix _ (by simp [γ])⟩)

lemma point_mem {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m) (hm' : m < 4 * n)
    (hodd : ∀ k : ℕ, m ≠ 4 * k + 2) :
    (!₂[((m : ℝ) / 2 - n) / n, 0] : Plane) ∈ disc (SA n) := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (m : ℝ) < 4 * n := by exact_mod_cast hm'
  rw [mem_disc]
  constructor
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (((m : ℝ) / 2 - n) / n) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]
      constructor
      · rw [lt_div_iff₀ hn']; linarith
      · rw [div_lt_iff₀ hn']; linarith
    linarith
  · intro h
    obtain ⟨k, -, h0, -⟩ := mem_SA.1 h
    have h0 : ((m : ℝ) / 2 - n) / n = pt n k := by simpa using h0
    unfold pt at h0
    rw [div_left_inj' hn'.ne'] at h0
    apply hodd k
    have : (m : ℝ) = 4 * k + 2 := by linarith
    exact_mod_cast this

lemma main_aux (n : ℕ) (hn : 2 ≤ n) : ¬ Question n := by
  intro H
  obtain ⟨f, hf⟩ := H (disc (SA n)) (disc (SB n)) (punctured_A hn) (punctured_B hn)
  have hf := hf rho (image_eq rho_SA) (image_eq (rho_SB hn))
  have hn' : (0 : ℝ) < n := by positivity
  have fixed : ∀ p : Plane, p 1 = 0 → rho p = p := by
    intro p hp; ext i; fin_cases i <;> simp [rho_apply, hp]
  have fixed' : ∀ p : Plane, rho p = p → p 1 = 0 := by
    intro p hp
    have := congrArg (fun p : Plane => p 1) hp
    simp only [rho_apply, PiLp.toLp_apply, Matrix.cons_val_one] at this
    simp at this
    linarith
  have hF : ∀ a : disc (SA n), (a : Plane) 1 = 0 → (f a : Plane) 1 = 0 := fun a ha =>
    fixed' _ (hf a a (fixed _ ha).symm).symm
  have hG : ∀ b : disc (SB n), (b : Plane) 1 = 0 → (f.symm b : Plane) 1 = 0 := by
    intro b hb
    have hm : rho (f.symm b) ∈ disc (SA n) := by
      have : rho (f.symm b) ∈ (disc (SA n) : Set Plane) := by
        rw [← image_eq (rho_SA (n := n))]; exact ⟨_, (f.symm b).2, rfl⟩
      exact this
    have h := hf (f.symm b) ⟨_, hm⟩ rfl
    rw [f.apply_symm_apply, fixed _ hb] at h
    have h2 : (⟨_, hm⟩ : disc (SA n)) = f.symm b := by
      apply f.injective
      exact (Subtype.ext h : f ⟨_, hm⟩ = b).trans (f.apply_symm_apply b).symm
    exact fixed' _ (congrArg Subtype.val h2)
  let a : disc (SA n) := ⟨_, point_mem hn 1 (by omega) (by omega) (by omega)⟩
  let b : disc (SA n) := ⟨_, point_mem hn 4 (by omega) (by omega) (by omega)⟩
  let c : disc (SA n) := ⟨_, point_mem hn 7 (by omega) (by omega) (by omega)⟩
  have a1 : (a : Plane) 1 = 0 := by simp [a]
  have b1 : (b : Plane) 1 = 0 := by simp [b]
  have c1 : (c : Plane) 1 = 0 := by simp [c]
  have hab : (a : Plane) 0 < pt n 0 := by
    simp only [a, pt, Matrix.cons_val_zero]
    gcongr; norm_num
  have hb0 : pt n 0 < (b : Plane) 0 := by
    simp only [b, pt, Matrix.cons_val_zero]
    gcongr; norm_num
  have hb1 : (b : Plane) 0 < pt n 1 := by
    simp only [b, pt, Matrix.cons_val_zero]
    gcongr; norm_num
  have hc1 : pt n 1 < (c : Plane) 0 := by
    simp only [c, pt, Matrix.cons_val_zero]
    gcongr; norm_num
  have cross := fun (x y : disc (SA n)) (hx : (x : Plane) 1 = 0) (hy : (y : Plane) 1 = 0)
      (hs : 0 ≤ (f x : Plane) 0 * (f y : Plane) 0) (k : ℕ) (hk : k < n)
      (h1 : (x : Plane) 0 < pt n k) (h2 : pt n k < (y : Plane) 0) =>
    no_cross f.symm f.symm.continuous hG (f x) (f y) (hF x hx) (hF y hy) hs k hk
      (by rwa [f.symm_apply_apply]) (by rwa [f.symm_apply_apply])
  have n1 := lt_of_not_ge fun h => cross a b a1 b1 h 0 (by omega) hab hb0
  have n2 := lt_of_not_ge fun h => cross b c b1 c1 h 1 (by omega) hb1 hc1
  have n3 := lt_of_not_ge fun h => cross a c a1 c1 h 0 (by omega) hab (hb0.trans (hb1.trans hc1))
  have := mul_pos_of_neg_of_neg n1 n2
  nlinarith [mul_neg_of_pos_of_neg this n3, sq_nonneg ((f a : Plane) 0 * (f b : Plane) 0 * (f c : Plane) 0)]

end OMA.P_mo_150125_c2

theorem OMA.solution : type_of% @OMA.S_mo_150125_c2.main :=  by
  exact OMA.P_mo_150125_c2.main_aux
