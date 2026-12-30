import OMAStatements.S_mo_254698_c2

namespace OMA.P_mo_254698_c2
open OMA.S_mo_254698_c2

def IsV (x y z : ℤ) : Prop := x * y - z ^ 2 + 1 = 0

/-- A predicate on triples invariant under both maps, holding at the two base points, holds on V. -/
theorem reach (P : ℤ → ℤ → ℤ → Prop)
    (h1 : ∀ x y z, IsV x y z → (P x y z ↔ P y x (-z)))
    (h2 : ∀ x y z, IsV x y z → (P x y z ↔ P y (x + y + 2 * z) (-y - z)))
    (he : P 0 0 1) (ho : P 1 0 1) :
    ∀ x y z, IsV x y z → P x y z := by
  -- the translation fixing y
  have hT : ∀ x y z, IsV x y z → (P x y z ↔ P (x + y + 2 * z) y (z + y)) := by
    intro x y z h
    rw [h2 x y z h, h1 y (x + y + 2 * z) (-y - z) (by unfold IsV at *; linear_combination h)]
    rw [show -(-y - z) = z + y by ring]
  have hT' : ∀ x y z, IsV x y z → (P x y z ↔ P (x + y - 2 * z) y (z - y)) := by
    intro x y z h
    rw [hT (x + y - 2 * z) y (z - y) (by unfold IsV at *; linear_combination h)]
    rw [show x + y - 2 * z + y + 2 * (z - y) = x by ring, show z - y + y = z by ring]
  -- points (x, 0, 1)
  have hx1 : ∀ x : ℤ, P x 0 1 := by
    have up : ∀ x : ℤ, P x 0 1 ↔ P (x + 2) 0 1 := by
      intro x
      have := hT x 0 1 (by simp [IsV])
      simpa using this
    have key : ∀ k : ℤ, P (2 * k) 0 1 ∧ P (2 * k + 1) 0 1 := by
      intro k
      induction k using Int.induction_on with
      | zero => exact ⟨by simpa using he, by simpa using ho⟩
      | succ i ih =>
        refine ⟨?_, ?_⟩
        · have := (up _).1 ih.1
          rwa [show 2 * (i : ℤ) + 2 = 2 * (i + 1) by ring] at this
        · have := (up _).1 ih.2
          rwa [show 2 * (i : ℤ) + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
      | pred i ih =>
        refine ⟨(up _).2 ?_, (up _).2 ?_⟩
        · rw [show 2 * (-(i : ℤ) - 1) + 2 = 2 * (-i) by ring]; exact ih.1
        · rw [show 2 * (-(i : ℤ) - 1) + 1 + 2 = 2 * (-i) + 1 by ring]; exact ih.2
    intro x
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact (key k).1
    · exact (key k).2
  -- z = 0
  have hm : P (-1) 1 0 := by
    have a := (h1 1 0 1 (by simp [IsV])).1 ho
    have b := (hT 0 1 (-1) (by simp [IsV])).1 a
    simpa using b
  have hp : P 1 (-1) 0 := by
    have := (h1 (-1) 1 0 (by simp [IsV])).1 hm
    simpa using this
  -- points (x, 0, -1)
  have hx2 : ∀ x : ℤ, P x 0 (-1) := by
    have up : ∀ x : ℤ, P x 0 (-1) ↔ P (x + 2) 0 (-1) := by
      intro x
      have := hT' x 0 (-1) (by simp [IsV])
      simpa using this
    have e0 : P 0 0 (-1) := by simpa using (h1 0 0 1 (by simp [IsV])).1 he
    have o0 : P 1 0 (-1) := by
      have a := (hT (-1) 1 0 (by simp [IsV])).1 hm
      have b := (h1 _ _ _ (by simp [IsV])).1 a
      simpa using b
    have key : ∀ k : ℤ, P (2 * k) 0 (-1) ∧ P (2 * k + 1) 0 (-1) := by
      intro k
      induction k using Int.induction_on with
      | zero => exact ⟨by simpa using e0, by simpa using o0⟩
      | succ i ih =>
        refine ⟨?_, ?_⟩
        · have := (up _).1 ih.1
          rwa [show 2 * (i : ℤ) + 2 = 2 * (i + 1) by ring] at this
        · have := (up _).1 ih.2
          rwa [show 2 * (i : ℤ) + 1 + 2 = 2 * (i + 1) + 1 by ring] at this
      | pred i ih =>
        refine ⟨(up _).2 ?_, (up _).2 ?_⟩
        · rw [show 2 * (-(i : ℤ) - 1) + 2 = 2 * (-i) by ring]; exact ih.1
        · rw [show 2 * (-(i : ℤ) - 1) + 1 + 2 = 2 * (-i) + 1 by ring]; exact ih.2
    intro x
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact (key k).1
    · exact (key k).2
  -- descent on |z|
  have main : ∀ n : ℕ, ∀ x y z, z.natAbs = n → IsV x y z → P x y z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hn h
      -- the step when 0 < |y| < |z| (in fact |y| < 2|z|)
      have step : ∀ x y z, z.natAbs = n → IsV x y z → y ≠ 0 → |y| < |z| → P x y z := by
        intro x y z hn h hy hyz
        have c : (z + y).natAbs < n ∨ (z - y).natAbs < n := by
          rw [abs_lt] at hyz
          rcases abs_cases z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rcases c with c | c
        · exact (hT x y z h).2 (ih _ c _ _ _ rfl (by unfold IsV at *; linear_combination h))
        · exact (hT' x y z h).2 (ih _ c _ _ _ rfl (by unfold IsV at *; linear_combination h))
      have h' : x * y = z ^ 2 - 1 := by unfold IsV at h; linarith
      by_cases hz : 2 ≤ |z|
      · have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
        have hxy : |x| * |y| = |z| ^ 2 - 1 := by
          rw [← abs_mul, h', hz2, abs_of_nonneg]; nlinarith
        have hx0 : x ≠ 0 := by rintro rfl; simp at hxy; nlinarith
        have hy0 : y ≠ 0 := by rintro rfl; simp at hxy; nlinarith
        by_cases hyz : |y| < |z|
        · exact step x y z hn h hy0 hyz
        · have hxz : |x| < |z| := by
            by_contra hc
            push Not at hc hyz
            nlinarith
          refine (h1 x y z h).2 (step y x (-z) (by simpa using hn) ?_ hx0 (by simpa using hxz))
          unfold IsV at *; linear_combination h
      · have : z = 0 ∨ z = 1 ∨ z = -1 := by
          push Not at hz
          rw [abs_lt] at hz; omega
        rcases this with rfl | rfl | rfl
        · have h3 : x * y = -1 := by simpa using h'
          rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp
          · exact hm
        · have h3 : x * y = 0 := by simpa using h'
          rcases mul_eq_zero.1 h3 with rfl | rfl
          · exact (h1 0 y 1 h).2 (hx2 y)
          · exact hx1 x
        · have h3 : x * y = 0 := by simpa using h'
          rcases mul_eq_zero.1 h3 with rfl | rfl
          · exact (h1 0 y (-1) h).2 (by simpa using hx1 y)
          · exact hx2 x
  intro x y z h
  exact main _ x y z rfl h

/-- The element of the free product given by `g1`. -/
noncomputable def a : G := Monoid.Coprod.inl ⟨g1, Subgroup.mem_zpowers g1⟩
noncomputable def b : G := Monoid.Coprod.inr ⟨g2, Subgroup.mem_zpowers g2⟩

theorem a_smul (p : V) : a • p = g1 p := by
  change (Monoid.Coprod.lift (Subgroup.zpowers g1).subtype (Subgroup.zpowers g2).subtype a) p = _
  simp [a]

theorem b_smul (p : V) : b • p = g2 p := by
  change (Monoid.Coprod.lift (Subgroup.zpowers g1).subtype (Subgroup.zpowers g2).subtype b) p = _
  simp [b]

/-- A set invariant under both maps is invariant under the whole group. -/
theorem inv_of (S : Set V) (h1 : ∀ p, p ∈ S ↔ g1 p ∈ S) (h2 : ∀ p, p ∈ S ↔ g2 p ∈ S) (g : G) :
    ∀ p, p ∈ S ↔ g • p ∈ S := by
  have zp : ∀ f : Equiv.Perm V, (∀ p, p ∈ S ↔ f p ∈ S) →
      ∀ u ∈ Subgroup.zpowers f, ∀ p, p ∈ S ↔ u p ∈ S := by
    intro f hf u hu
    rw [Subgroup.zpowers_eq_closure] at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hf
    | one => intro p; rfl
    | mul x y _ _ hx hy => intro p; rw [hy p, hx (y p)]; rfl
    | inv x _ hx => intro p; rw [hx (x⁻¹ p)]; simp
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    intro p
    have e : (Monoid.Coprod.inl m : G) • p = m.1 p := by
      change (Monoid.Coprod.lift (Subgroup.zpowers g1).subtype
        (Subgroup.zpowers g2).subtype (Monoid.Coprod.inl m)) p = _
      simp
    rw [e]; exact zp g1 h1 m.1 m.2 p
  | inr m =>
    intro p
    have e : (Monoid.Coprod.inr m : G) • p = m.1 p := by
      change (Monoid.Coprod.lift (Subgroup.zpowers g1).subtype
        (Subgroup.zpowers g2).subtype (Monoid.Coprod.inr m)) p = _
      simp
    rw [e]; exact zp g2 h2 m.1 m.2 p
  | mul x y hx hy => intro p; rw [mul_smul, ← hx, ← hy]

theorem even_inv (g : G) : ∀ p, p ∈ evenPart ↔ g • p ∈ evenPart := by
  apply inv_of
  · intro p
    change (Even p.1.1 ∧ Even p.1.2.1) ↔ (Even p.1.2.1 ∧ Even p.1.1)
    tauto
  · intro p
    change (Even p.1.1 ∧ Even p.1.2.1) ↔ (Even p.1.2.1 ∧ Even (p.1.1 + p.1.2.1 + 2 * p.1.2.2))
    grind

theorem odd_iff (p : V) : p ∈ oddPart ↔ p ∉ evenPart := by
  change (Odd p.1.1 ∨ Odd p.1.2.1) ↔ ¬ (Even p.1.1 ∧ Even p.1.2.1)
  rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd]; tauto

def e0 : V := ⟨(0, 0, 1), by simp [V]⟩
def o0 : V := ⟨(1, 0, 1), by simp [V]⟩

theorem cover (p : V) : p ∈ MulAction.orbit G e0 ∨ p ∈ MulAction.orbit G o0 := by
  have oi : ∀ (g : G) (w p : V), p ∈ MulAction.orbit G w ↔ g • p ∈ MulAction.orbit G w := by
    intro g w p; rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
  have := reach (fun x y z => ∀ h : (x, y, z) ∈ V,
      (⟨(x, y, z), h⟩ : V) ∈ MulAction.orbit G e0 ∨ (⟨(x, y, z), h⟩ : V) ∈ MulAction.orbit G o0)
    ?_ ?_ (fun _ => Or.inl (MulAction.mem_orbit_self _)) (fun _ => Or.inr (MulAction.mem_orbit_self _))
    p.1.1 p.1.2.1 p.1.2.2 p.2
  · exact this p.2
  · intro x y z h
    have h' : (x, y, z) ∈ V := h
    have e := a_smul ⟨(x, y, z), h'⟩
    have i1 := oi a e0 ⟨(x, y, z), h'⟩
    have i2 := oi a o0 ⟨(x, y, z), h'⟩
    rw [e] at i1 i2
    exact ⟨fun H _ => (or_congr i1 i2).1 (H h'), fun H _ => (or_congr i1 i2).2 (H (g1 ⟨(x, y, z), h'⟩).2)⟩
  · intro x y z h
    have h' : (x, y, z) ∈ V := h
    have e := b_smul ⟨(x, y, z), h'⟩
    have i1 := oi b e0 ⟨(x, y, z), h'⟩
    have i2 := oi b o0 ⟨(x, y, z), h'⟩
    rw [e] at i1 i2
    exact ⟨fun H _ => (or_congr i1 i2).1 (H h'), fun H _ => (or_congr i1 i2).2 (H (g2 ⟨(x, y, z), h'⟩).2)⟩

theorem e0_mem : e0 ∈ evenPart := by
  change Even (0 : ℤ) ∧ Even (0 : ℤ); simp

theorem o0_mem : o0 ∉ evenPart := by
  change ¬ (Even (1 : ℤ) ∧ Even (0 : ℤ)); simp

theorem orb_e : MulAction.orbit G e0 = evenPart := by
  have sub : ∀ p ∈ MulAction.orbit G e0, p ∈ evenPart := by
    rintro _ ⟨g, rfl⟩; exact (even_inv g e0).1 e0_mem
  ext p
  refine ⟨sub p, fun hp => (cover p).resolve_right ?_⟩
  rintro ⟨g, rfl⟩
  exact o0_mem ((even_inv g o0).2 hp)

theorem orb_o : MulAction.orbit G o0 = oddPart := by
  ext p
  rw [odd_iff]
  constructor
  · rintro ⟨g, rfl⟩ hp
    exact o0_mem ((even_inv g o0).2 hp)
  · intro hp
    refine (cover p).resolve_left ?_
    rw [orb_e]; exact hp

end OMA.P_mo_254698_c2

open OMA.S_mo_254698_c2 OMA.P_mo_254698_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_254698_c2.main := by
  refine ⟨?_, ?_, orb_e, orb_o⟩
  · ext O
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      rcases cover p with h | h
      · left; rw [MulAction.orbit_eq_iff.2 h, orb_e]
      · right; rw [MulAction.orbit_eq_iff.2 h, orb_o]
    · rintro (rfl | rfl)
      · exact ⟨e0, orb_e⟩
      · exact ⟨o0, orb_o⟩
  · intro h
    have := e0_mem
    rw [h, odd_iff] at this
    exact this e0_mem
