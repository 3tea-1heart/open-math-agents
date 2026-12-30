import OMAStatements.S_mo_343150_c2

namespace OMA.P_mo_343150_c2
open OMA.S_mo_343150_c2

/-- joint surjectivity from the relations -/
theorem core {S : Type*} [Monoid S] (p q d c : S) (G : Set S) (hG : Submonoid.closure G = ⊤)
    (hdp : d * p = 1) (hdq : d * q = 1) (hcp : c * p = q) (hcq : c * q = p)
    (h : ∀ g ∈ G, ∃ X, X * p = p * g ∧ X * q = q) (x y : S) : ∃ s, s * p = x ∧ s * q = y := by
  have key : ∀ x : S, ∃ X, X * p = p * x ∧ X * q = q := by
    intro x
    have hx : x ∈ Submonoid.closure G := hG ▸ Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem g hg => exact h g hg
    | one => exact ⟨1, by simp, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨X, h1, h2⟩ := ha
      obtain ⟨Y, h3, h4⟩ := hb
      exact ⟨X * Y, by rw [mul_assoc, h3, ← mul_assoc, h1, mul_assoc], by rw [mul_assoc, h4, h2]⟩
  obtain ⟨X, h1, h2⟩ := key x
  obtain ⟨Y, h3, h4⟩ := key y
  refine ⟨d * X * c * Y * c, ?_, ?_⟩
  · calc d * X * c * Y * c * p = d * X * c * (Y * (c * p)) := by simp only [mul_assoc]
      _ = d * (X * (c * q)) := by rw [hcp, h4]; simp only [mul_assoc]
      _ = d * p * x := by rw [hcq, h1, mul_assoc]
      _ = x := by rw [hdp, one_mul]
  · calc d * X * c * Y * c * q = d * X * c * (Y * (c * q)) := by simp only [mul_assoc]
      _ = d * (X * (c * p)) * y := by rw [hcq, h3]; simp only [mul_assoc]
      _ = d * q * y := by rw [hcp, h2]
      _ = y := by rw [hdq, one_mul]

theorem astral_of_pair {S : Type*} [Monoid S] (p q : S)
    (h : ∀ x y : S, ∃ s, s * p = x ∧ s * q = y) : Astral S := by
  classical
  intro k
  induction k with
  | zero => exact ⟨∅, fun x => ⟨1, fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨insert q (F.image (fun f => p * f)), fun x => ?_⟩
    obtain ⟨s, hs⟩ := hF (fun i => x i.castSucc)
    obtain ⟨t, ht1, ht2⟩ := h s (x (Fin.last k))
    refine ⟨t, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact ⟨q, Finset.mem_insert_self _ _, ht2.symm⟩
    | cast i =>
      obtain ⟨f, hf, hx⟩ := hs i
      exact ⟨p * f, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf), by
        rw [← mul_assoc, ht1]; exact hx⟩

abbrev W := FreeMonoid (Fin (6 + 6))
/-- generator `g` of the first copy: `p, q, d, c, e, a` are `0, 1, 2, 3, 4, 5` -/
def g (i : Fin 6) : W := FreeMonoid.of (Fin.castAdd 6 i)
/-- generator `g'` -/
def g' (i : Fin 6) : W := FreeMonoid.of (Fin.natAdd 6 i)

/-- all the relations, indexed by a finite type -/
def relFun : Fin 4 ⊕ (Fin 6 × Fin 4) → W × W
  | .inl j => ![(g 2 * g 0, 1), (g 2 * g 1, 1), (g 3 * g 0, g 1), (g 3 * g 1, g 0)] j
  | .inr (i, j) => ![(g' i * g 0, g 0 * g i), (g' i * g 1, g 1),
      (g 5 * g' i * g 4 * g 0, g 0 * g' i), (g 5 * g' i * g 4 * g 1, g 1)] j

open Classical in
/-- the relations -/
noncomputable def R : Finset (W × W) := Finset.univ.image relFun

/-- the monoid -/
abbrev M : Type := PresentedMonoid (fun u v => (u, v) ∈ R)

theorem rel (t) : PresentedMonoid.mk (fun u v => (u, v) ∈ R) (relFun t).1 =
    PresentedMonoid.mk (fun u v => (u, v) ∈ R) (relFun t).2 := by
  classical
  exact (Con.eq _).2 (ConGen.Rel.of _ _ (Finset.mem_image_of_mem relFun (Finset.mem_univ t)))

theorem astral : Astral M := by
  let m := PresentedMonoid.mk (fun u v => (u, v) ∈ R)
  apply astral_of_pair (m (g 0)) (m (g 1))
  apply core _ _ (m (g 2)) (m (g 3)) _ (PresentedMonoid.closure_range_of _)
  · simpa [relFun] using rel (.inl 0)
  · simpa [relFun] using rel (.inl 1)
  · simpa [relFun] using rel (.inl 2)
  · simpa [relFun] using rel (.inl 3)
  · rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨m (g' i), rel (.inr (i, 0)), rel (.inr (i, 1))⟩
    | right i =>
      exact ⟨m (g 5) * m (g' i) * m (g 4), rel (.inr (i, 2)), rel (.inr (i, 3))⟩

/-- action of the first copy on the natural numbers -/
def act : Fin 6 → ℕ → ℕ :=
  ![fun n => 2 * n, fun n => 2 * n + 1, fun n => n / 2,
    fun n => if n % 2 = 0 then n + 1 else n - 1,
    fun n => if n % 4 = 0 then n / 2 else if n % 4 = 2 then n - 1 else 2 * n + 1,
    fun n => if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2]

/-- action of the second copy -/
def act' (i : Fin 6) (n : ℕ) : ℕ := if n % 2 = 0 then 2 * act i (n / 2) else n

def actAll : Fin (6 + 6) → Function.End ℕ := Fin.append act act'

theorem lift_g (i : Fin 6) (n : ℕ) : FreeMonoid.lift actAll (g i) n = act i n := by
  have h1 : FreeMonoid.lift actAll (g i) = actAll (Fin.castAdd 6 i) := FreeMonoid.lift_eval_of _ _
  have h2 : actAll (Fin.castAdd 6 i) = act i := Fin.append_left _ _ _
  rw [h1, h2]
theorem lift_g' (i : Fin 6) (n : ℕ) : FreeMonoid.lift actAll (g' i) n = act' i n := by
  have h1 : FreeMonoid.lift actAll (g' i) = actAll (Fin.natAdd 6 i) := FreeMonoid.lift_eval_of _ _
  have h2 : actAll (Fin.natAdd 6 i) = act' i := Fin.append_right _ _ _
  rw [h1, h2]
theorem lift_mul (u v : W) (n : ℕ) : FreeMonoid.lift actAll (u * v) n =
    FreeMonoid.lift actAll u (FreeMonoid.lift actAll v n) := by
  rw [map_mul]; rfl
theorem lift_one' (n : ℕ) : FreeMonoid.lift actAll 1 n = n := by
  rw [map_one]; rfl

theorem act0 (n : ℕ) : act 0 n = 2 * n := rfl
theorem act1 (n : ℕ) : act 1 n = 2 * n + 1 := rfl
theorem act2 (n : ℕ) : act 2 n = n / 2 := rfl
theorem act3 (n : ℕ) : act 3 n = if n % 2 = 0 then n + 1 else n - 1 := rfl
theorem act4 (n : ℕ) : act 4 n =
    if n % 4 = 0 then n / 2 else if n % 4 = 2 then n - 1 else 2 * n + 1 := rfl
theorem act5 (n : ℕ) : act 5 n =
    if n % 2 = 0 then 2 * n else if n % 4 = 1 then n + 1 else n / 2 := rfl

theorem act'_even (i : Fin 6) (n : ℕ) : act' i (2 * n) = 2 * act i n := by
  have h1 : 2 * n % 2 = 0 := by omega
  have h2 : 2 * n / 2 = n := by omega
  rw [act', if_pos h1, h2]
theorem act'_odd (i : Fin 6) (n : ℕ) (h : n % 2 = 1) : act' i n = n := by
  rw [act', if_neg (by omega)]

theorem last_p (i : Fin 6) (n : ℕ) : act 5 (act' i (act 4 (act 0 n))) = act 0 (act' i n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have : act 4 (act 0 (2 * m)) = 2 * m := by rw [act0, act4]; split_ifs <;> omega
    rw [this, act'_even, act5, act0, if_pos (by omega)]
  · have : act 4 (act 0 (2 * m + 1)) = 4 * m + 1 := by rw [act0, act4]; split_ifs <;> omega
    rw [this, act'_odd _ _ (by omega), act'_odd _ _ (by omega), act5, act0]
    split_ifs <;> omega

theorem last_q (i : Fin 6) (n : ℕ) : act 5 (act' i (act 4 (act 1 n))) = act 1 n := by
  have : act 4 (act 1 n) = 4 * n + 3 := by rw [act1, act4]; split_ifs <;> omega
  rw [this, act'_odd _ _ (by omega), act5, act1]
  split_ifs <;> omega

theorem respects (t) : FreeMonoid.lift actAll (relFun t).1 = FreeMonoid.lift actAll (relFun t).2 := by
  funext n
  rcases t with j | ⟨i, j⟩
  · fin_cases j
    · change FreeMonoid.lift actAll (g 2 * g 0) n = FreeMonoid.lift actAll 1 n
      simp only [lift_mul, lift_g, lift_one', act0, act2]; omega
    · change FreeMonoid.lift actAll (g 2 * g 1) n = FreeMonoid.lift actAll 1 n
      simp only [lift_mul, lift_g, lift_one', act1, act2]; omega
    · change FreeMonoid.lift actAll (g 3 * g 0) n = FreeMonoid.lift actAll (g 1) n
      simp only [lift_mul, lift_g, act0, act1, act3]; split_ifs <;> omega
    · change FreeMonoid.lift actAll (g 3 * g 1) n = FreeMonoid.lift actAll (g 0) n
      simp only [lift_mul, lift_g, act0, act1, act3]; split_ifs <;> omega
  · fin_cases j
    · change FreeMonoid.lift actAll (g' i * g 0) n = FreeMonoid.lift actAll (g 0 * g i) n
      simp only [lift_mul, lift_g, lift_g', act0, act'_even]
    · change FreeMonoid.lift actAll (g' i * g 1) n = FreeMonoid.lift actAll (g 1) n
      simp only [lift_mul, lift_g, lift_g', act1]; exact act'_odd _ _ (by omega)
    · change FreeMonoid.lift actAll (g 5 * g' i * g 4 * g 0) n =
        FreeMonoid.lift actAll (g 0 * g' i) n
      simp only [lift_mul, lift_g, lift_g']; exact last_p i n
    · change FreeMonoid.lift actAll (g 5 * g' i * g 4 * g 1) n = FreeMonoid.lift actAll (g 1) n
      simp only [lift_mul, lift_g, lift_g']; exact last_q i n

/-- the homomorphism to maps of the natural numbers -/
noncomputable def φ : M →* Function.End ℕ := PresentedMonoid.lift actAll (by
  classical
  intro u v h
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
  have := respects t
  rwa [ht] at this)

theorem inf : Infinite M := by
  let p : M := PresentedMonoid.of _ (Fin.castAdd 6 0)
  have h1 : φ p = act 0 := (PresentedMonoid.lift_of _ _).trans (Fin.append_left (α := Function.End ℕ) act act' 0)
  have h2 : ∀ n : ℕ, φ (p ^ n) 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih =>
      rw [pow_succ', map_mul]
      change φ p (φ (p ^ n) 1) = _
      rw [ih, h1, pow_succ']; rfl
  apply Infinite.of_injective (fun n : ℕ => p ^ n)
  intro a b hab
  have : φ (p ^ a) 1 = φ (p ^ b) 1 := by rw [show p ^ a = p ^ b from hab]
  rw [h2, h2] at this
  exact Nat.pow_right_injective le_rfl this

end OMA.P_mo_343150_c2

theorem OMA.solution : type_of% @OMA.S_mo_343150_c2.main :=
  ⟨OMA.P_mo_343150_c2.M, inferInstance, OMA.P_mo_343150_c2.inf,
    ⟨6 + 6, OMA.P_mo_343150_c2.R, ⟨MulEquiv.refl _⟩⟩, OMA.P_mo_343150_c2.astral⟩
