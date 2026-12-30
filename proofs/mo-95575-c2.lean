import OMAStatements.S_mo_95575_c2

namespace OMA.P_mo_95575_c2
open OMA.S_mo_95575_c2

universe u v

section
variable {S : Type u} [Semigroup S]

theorem mem_mul {A B : Pow S} {x : S} : x ∈ (A * B).1 ↔ ∃ a ∈ A.1, ∃ b ∈ B.1, a * b = x :=
  Iff.rfl

theorem mm {A B : Pow S} {a b : S} (ha : a ∈ A.1) (hb : b ∈ B.1) : a * b ∈ (A * B).1 :=
  ⟨a, ha, b, hb, rfl⟩

theorem mof {X : Pow S} {u w : S} (h : u = w) (hw : w ∈ X.1) : u ∈ X.1 := h ▸ hw

theorem pext {A B : Pow S} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B :=
  Subtype.ext (Set.ext h)

theorem passoc (A B C : Pow S) : A * B * C = A * (B * C) := by
  apply pext
  intro x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b * c, mm hb hc, (mul_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a * b, mm ha hb, c, hc, mul_assoc a b c⟩

/-- singletons -/
def sg (a : S) : Pow S := ⟨{a}, Set.singleton_nonempty a⟩

theorem mem_sg {a x : S} : x ∈ (sg a).1 ↔ x = a := Iff.rfl

theorem sg_mul (a b : S) : sg a * sg b = sg (a * b) := by
  apply pext
  intro x
  constructor
  · rintro ⟨_, rfl, _, rfl, rfl⟩
    rfl
  · rintro rfl
    exact mm rfl rfl

theorem sg_inj {a b : S} (h : sg a = sg b) : a = b := by
  have : a ∈ (sg b).1 := h ▸ (rfl : a = a)
  exact this

theorem eq_sg {A : Pow S} {a : S} (h : ∀ x ∈ A.1, x = a) : A = sg a := by
  apply pext
  intro x
  refine ⟨h x, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := A.2
  exact h y hy ▸ hy

/-- the two-sided absorber -/
def Abs (A B : Pow S) : Prop :=
  A * B = B ∧ B * A = B ∧ (∀ X, A * X = B → X = B) ∧ (∀ X, X * A = B → X = B)

theorem lem1L {A X : Pow S} (hA : A * A = A) (hX : A * X = X) (hu : ∀ Y, A * Y = X → Y = X)
    {x a : S} (hx : x ∈ X.1) (ha : a ∈ A.1) : a * x = x := by
  have cl : ∀ {a x}, a ∈ A.1 → x ∈ X.1 → a * x ∈ X.1 := fun {a x} ha hx => by
    have := mm ha hx
    rwa [hX] at this
  have h1 : ∀ x ∈ X.1, ∃ a ∈ A.1, a * x = x := by
    intro x hx
    obtain ⟨a0, ha0⟩ := A.2
    let Y : Pow S := ⟨{y | (y ∈ X.1 ∧ y ≠ x) ∨ ∃ a ∈ A.1, a * x = y}, a0 * x, Or.inr ⟨a0, ha0, rfl⟩⟩
    have hY : A * Y = X := by
      apply pext
      intro z
      constructor
      · rintro ⟨a, ha, y, hy | ⟨b, hb, rfl⟩, rfl⟩
        · exact cl ha hy.1
        · exact cl ha (cl hb hx)
      · intro hz
        rw [← hX] at hz
        obtain ⟨a, ha, w, hw, rfl⟩ := hz
        by_cases hwx : w = x
        · subst hwx
          rw [← hA] at ha
          obtain ⟨b, hb, c, hc, rfl⟩ := ha
          exact ⟨b, hb, c * w, Or.inr ⟨c, hc, rfl⟩, (mul_assoc b c w).symm⟩
        · exact mm ha (Or.inl ⟨hw, hwx⟩)
    have hxY : x ∈ Y.1 := by rw [hu Y hY]; exact hx
    rcases hxY with h | h
    · exact absurd rfl h.2
    · exact h
  by_contra hne
  let Z : Pow S := ⟨{z | z ∈ X.1 ∧ z ≠ a * x}, x, hx, fun h => hne h.symm⟩
  have hZ : A * Z = X := by
    apply pext
    intro w
    constructor
    · rintro ⟨b, hb, z, hz, rfl⟩
      exact cl hb hz.1
    · intro hw
      by_cases hwy : w = a * x
      · rw [hwy]
        exact mm ha ⟨hx, fun h => hne h.symm⟩
      · obtain ⟨b, hb, h⟩ := h1 w hw
        exact ⟨b, hb, w, ⟨hw, hwy⟩, h⟩
  have : a * x ∈ Z.1 := by rw [hu Z hZ]; exact cl ha hx
  exact this.2 rfl

theorem lem1R {A X : Pow S} (hA : A * A = A) (hX : X * A = X) (hu : ∀ Y, Y * A = X → Y = X)
    {x a : S} (hx : x ∈ X.1) (ha : a ∈ A.1) : x * a = x := by
  have cl : ∀ {a x}, a ∈ A.1 → x ∈ X.1 → x * a ∈ X.1 := fun {a x} ha hx => by
    have := mm hx ha
    rwa [hX] at this
  have h1 : ∀ x ∈ X.1, ∃ a ∈ A.1, x * a = x := by
    intro x hx
    obtain ⟨a0, ha0⟩ := A.2
    let Y : Pow S := ⟨{y | (y ∈ X.1 ∧ y ≠ x) ∨ ∃ a ∈ A.1, x * a = y}, x * a0, Or.inr ⟨a0, ha0, rfl⟩⟩
    have hY : Y * A = X := by
      apply pext
      intro z
      constructor
      · rintro ⟨y, hy | ⟨b, hb, rfl⟩, a, ha, rfl⟩
        · exact cl ha hy.1
        · exact cl ha (cl hb hx)
      · intro hz
        rw [← hX] at hz
        obtain ⟨w, hw, a, ha, rfl⟩ := hz
        by_cases hwx : w = x
        · subst hwx
          rw [← hA] at ha
          obtain ⟨b, hb, c, hc, rfl⟩ := ha
          exact ⟨w * b, Or.inr ⟨b, hb, rfl⟩, c, hc, mul_assoc w b c⟩
        · exact mm (A := Y) (Or.inl ⟨hw, hwx⟩) ha
    have hxY : x ∈ Y.1 := by rw [hu Y hY]; exact hx
    rcases hxY with h | h
    · exact absurd rfl h.2
    · exact h
  by_contra hne
  let Z : Pow S := ⟨{z | z ∈ X.1 ∧ z ≠ x * a}, x, hx, fun h => hne h.symm⟩
  have hZ : Z * A = X := by
    apply pext
    intro w
    constructor
    · rintro ⟨z, hz, b, hb, rfl⟩
      exact cl hb hz.1
    · intro hw
      by_cases hwy : w = x * a
      · rw [hwy]
        exact mm (A := Z) ⟨hx, fun h => hne h.symm⟩ ha
      · obtain ⟨b, hb, h⟩ := h1 w hw
        exact ⟨w, ⟨hw, hwy⟩, b, hb, h⟩
  have : x * a ∈ Z.1 := by rw [hu Z hZ]; exact cl ha hx
  exact this.2 rfl

theorem lem2 {A X : Pow S} (hA : A * A = A) (h : Abs A X) {y : S} (hy : y ∈ X.1) :
    Abs A (sg y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have L : ∀ {x a}, x ∈ X.1 → a ∈ A.1 → a * x = x := fun hx ha => lem1L hA h1 h3 hx ha
  have R : ∀ {x a}, x ∈ X.1 → a ∈ A.1 → x * a = x := fun hx ha => lem1R hA h2 h4 hx ha
  obtain ⟨a0, ha0⟩ := A.2
  refine ⟨eq_sg ?_, eq_sg ?_, fun Z hZ => eq_sg ?_, fun Z hZ => eq_sg ?_⟩
  · rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact L hy ha
  · rintro _ ⟨_, rfl, a, ha, rfl⟩
    exact R hy ha
  · intro z hz
    have hc : ∀ a ∈ A.1, ∀ z ∈ Z.1, a * z = y := fun a ha z hz => by
      have := mm ha hz
      rwa [hZ] at this
    let W : Pow S := ⟨X.1 ∪ Z.1, y, Or.inl hy⟩
    have hW : A * W = X := by
      apply pext
      intro w
      constructor
      · rintro ⟨a, ha, w, hw | hw, rfl⟩
        · exact mof (L hw ha) hw
        · exact mof (hc a ha w hw) hy
      · intro hw
        exact ⟨a0, ha0, w, Or.inl hw, L hw ha0⟩
    have hzX : z ∈ X.1 := by rw [← h3 W hW]; exact Or.inr hz
    rw [← L hzX ha0]
    exact hc a0 ha0 z hz
  · intro z hz
    have hc : ∀ a ∈ A.1, ∀ z ∈ Z.1, z * a = y := fun a ha z hz => by
      have := mm hz ha
      rwa [hZ] at this
    let W : Pow S := ⟨X.1 ∪ Z.1, y, Or.inl hy⟩
    have hW : W * A = X := by
      apply pext
      intro w
      constructor
      · rintro ⟨w, hw | hw, a, ha, rfl⟩
        · exact mof (R hw ha) hw
        · exact mof (hc a ha w hw) hy
      · intro hw
        exact ⟨w, Or.inl hw, a0, ha0, R hw ha0⟩
    have hzX : z ∈ X.1 := by rw [← h4 W hW]; exact Or.inr hz
    rw [← R hzX ha0]
    exact hc a0 ha0 z hz

theorem lem3 {B E : Pow S} (hB : B * B = B) (hE : E * E = E) (h : Abs B E)
    (hall : ∀ X, Abs B X → E * X * E = X) : ∃ p, E = sg p := by
  have key : ∀ y ∈ E.1, ∀ x ∈ E.1, x * y = y ∧ y * x = y := by
    intro y hy x hx
    have h0 := hall _ (lem2 hB h hy)
    have h1 : E * sg y = sg y := by
      rw [← h0, passoc, ← passoc, hE]
    have h2 : sg y * E = sg y := by
      rw [← h0, passoc, hE]
    constructor
    · have := mm (B := sg y) hx (mem_sg.2 rfl)
      rwa [h1] at this
    · have := mm (A := sg y) (mem_sg.2 rfl) hx
      rwa [h2] at this
  obtain ⟨p, hp⟩ := E.2
  exact ⟨p, eq_sg fun x hx => ((key x hx p hp).2).symm.trans (key p hp x hx).1⟩

theorem idem_mul (hS : IsInverse S) {e f : S} (he : e * e = e) (hf : f * f = f) :
    (e * f) * (e * f) = e * f := by
  obtain ⟨x, ⟨h1, h2⟩, hu⟩ := hS (e * f)
  have he' : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have hf' : ∀ z, f * (f * z) = f * z := fun z => by rw [← mul_assoc, hf]
  simp only [mul_assoc] at h1 h2
  have h2' : ∀ z, x * (e * (f * (x * z))) = x * z := fun z => by
    rw [← mul_assoc f, ← mul_assoc e, ← mul_assoc x, h2]
  have hx : f * (x * e) = x := by
    apply hu
    constructor
    · simp only [mul_assoc, he', hf', h1]
    · simp only [mul_assoc, he', hf', h2']
  have hxx : x * x = x := by
    have : f * (x * e) * (f * (x * e)) = f * (x * e) := by
      simp only [mul_assoc, h2']
    rwa [hx] at this
  have hself : e * f = x := by
    obtain ⟨y, _, hy⟩ := hS x
    rw [hy (e * f) ⟨by simp only [mul_assoc, h2], by simp only [mul_assoc, h1]⟩,
      hy x ⟨by rw [hxx, hxx], by rw [hxx, hxx]⟩]
  rw [hself, hxx]

theorem idem_comm (hS : IsInverse S) {e f : S} (he : e * e = e) (hf : f * f = f) :
    e * f = f * e := by
  have h1 := idem_mul hS he hf
  have h2 := idem_mul hS hf he
  have he' : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have hf' : ∀ z, f * (f * z) = f * z := fun z => by rw [← mul_assoc, hf]
  obtain ⟨y, _, hy⟩ := hS (e * f)
  rw [hy (e * f) ⟨by rw [h1, h1], by rw [h1, h1]⟩, hy (f * e) ⟨?_, ?_⟩]
  · simp only [mul_assoc, he', hf'] at h1 ⊢
    exact h1
  · simp only [mul_assoc, he', hf'] at h2 ⊢
    exact h2

theorem invL (hS : IsInverse S) {e y z : S} (he : e * e = e) (h1 : e * y = e)
    (hz1 : y * z * y = y) (hz2 : z * y * z = z) : e * (y * z) = e := by
  have hf : (y * z) * (y * z) = y * z := by rw [← mul_assoc, hz1]
  have hef := idem_comm hS he hf
  have hze : z * e = e := by
    obtain ⟨w, _, hw⟩ := hS (e * y)
    have h2 : e = w := hw e ⟨by rw [h1, he, he], by rw [h1, he, he]⟩
    refine (hw (z * e) ⟨?_, ?_⟩).trans h2.symm
    · calc e * y * (z * e) * (e * y) = e * (y * z) * (e * e) * y := by simp only [mul_assoc]
        _ = e * ((y * z) * e) * y := by rw [he, mul_assoc e]
        _ = e * e * (y * z * y) := by rw [← hef]; simp only [mul_assoc]
        _ = e * y := by rw [he, hz1]
    · calc z * e * (e * y) * (z * e) = z * (e * e) * (y * z) * e := by simp only [mul_assoc]
        _ = z * (e * (y * z)) * e := by rw [he, mul_assoc z]
        _ = z * y * z * (e * e) := by rw [hef]; simp only [mul_assoc]
        _ = z * e := by rw [he, hz2]
  calc e * (y * z) = e * e * (y * z) := by rw [he]
    _ = e * y * (z * e) := by rw [mul_assoc, hef]; simp only [mul_assoc]
    _ = e := by rw [h1, hze, he]

theorem invR (hS : IsInverse S) {e y z : S} (he : e * e = e) (h1 : y * e = e)
    (hz1 : y * z * y = y) (hz2 : z * y * z = z) : e * (z * y) = e := by
  have hf : (z * y) * (z * y) = z * y := by rw [← mul_assoc, hz2]
  have hef := idem_comm hS he hf
  have hze : e * z = e := by
    obtain ⟨w, _, hw⟩ := hS (y * e)
    have h2 : e = w := hw e ⟨by rw [h1, he, he], by rw [h1, he, he]⟩
    refine (hw (e * z) ⟨?_, ?_⟩).trans h2.symm
    · calc y * e * (e * z) * (y * e) = y * (e * e) * (z * y) * e := by simp only [mul_assoc]
        _ = y * (e * (z * y)) * e := by rw [he, mul_assoc y]
        _ = y * z * y * (e * e) := by rw [hef]; simp only [mul_assoc]
        _ = y * e := by rw [he, hz1]
    · calc e * z * (y * e) * (e * z) = e * (z * y) * (e * e) * z := by simp only [mul_assoc]
        _ = e * ((z * y) * e) * z := by rw [he, mul_assoc e]
        _ = e * e * (z * y * z) := by rw [← hef]; simp only [mul_assoc]
        _ = e * z := by rw [he, hz2]
  calc e * (z * y) = e * e * (z * y) := by rw [he]
    _ = e * z * (y * e) := by rw [mul_assoc, hef]; simp only [mul_assoc]
    _ = e := by rw [h1, hze, he]

theorem lem4 (hS : IsInverse S) {e : S} (he : e * e = e) :
    ∃ A : Pow S, A * A = A ∧ Abs A (sg e) ∧ ∀ X, Abs A X → sg e * X * sg e = X := by
  let A : Pow S := ⟨{a | a * a = a ∧ e * a = e}, e, he, he⟩
  have heA : e ∈ A.1 := ⟨he, he⟩
  have hA : A * A = A := by
    apply pext
    intro x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨idem_mul hS ha.1 hb.1, by rw [← mul_assoc, ha.2, hb.2]⟩
    · intro hx
      exact ⟨x, hx, x, hx, hx.1⟩
  refine ⟨A, hA, ⟨eq_sg ?_, eq_sg ?_, fun Y hY => eq_sg ?_, fun Y hY => eq_sg ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact (idem_comm hS ha.1 he).trans ha.2
  · rintro _ ⟨_, rfl, a, ha, rfl⟩
    exact ha.2
  · intro y hy
    have hc : ∀ a ∈ A.1, a * y = e := fun a ha => by
      have := mm ha hy
      rwa [hY] at this
    have h1 := hc e heA
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ := hS y
    have := hc (y * z) ⟨by rw [← mul_assoc, hz1], invL hS he h1 hz1 hz2⟩
    rwa [hz1] at this
  · intro y hy
    have hc : ∀ a ∈ A.1, y * a = e := fun a ha => by
      have := mm hy ha
      rwa [hY] at this
    have h1 := hc e heA
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ := hS y
    have := hc (z * y) ⟨by rw [← mul_assoc, hz2], invR hS he h1 hz1 hz2⟩
    rwa [← mul_assoc, hz1] at this
  · intro X hX
    obtain ⟨h1, h2, h3, h4⟩ := hX
    have h5 : sg e * X = X := by
      apply pext
      intro x
      constructor
      · rintro ⟨_, rfl, x, hx, rfl⟩
        exact mof (lem1L hA h1 h3 hx heA) hx
      · intro hx
        exact ⟨e, rfl, x, hx, lem1L hA h1 h3 hx heA⟩
    rw [h5]
    apply pext
    intro x
    constructor
    · rintro ⟨x, hx, _, rfl, rfl⟩
      exact mof (lem1R hA h2 h4 hx heA) hx
    · intro hx
      exact ⟨x, hx, e, rfl, lem1R hA h2 h4 hx heA⟩

end

section
variable {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]

theorem abs_map (Φ : Pow S ≃* Pow T) {A B : Pow S} (h : Abs A B) : Abs (Φ A) (Φ B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [← map_mul, h1], by rw [← map_mul, h2], fun X hX => ?_, fun X hX => ?_⟩
  · rw [← Φ.apply_symm_apply X, ← map_mul] at hX
    rw [← h3 _ (Φ.injective hX), Φ.apply_symm_apply]
  · rw [← Φ.apply_symm_apply X, ← map_mul] at hX
    rw [← h4 _ (Φ.injective hX), Φ.apply_symm_apply]

theorem map_idem (hS : IsInverse S) (Φ : Pow S ≃* Pow T) {e : S} (he : e * e = e) :
    ∃ p, Φ (sg e) = sg p := by
  obtain ⟨A, hA, h1, h2⟩ := lem4 hS he
  refine lem3 (B := Φ A) (by rw [← map_mul, hA]) (by rw [← map_mul, sg_mul, he])
    (abs_map Φ h1) fun X hX => ?_
  have h3 := abs_map Φ.symm hX
  rw [Φ.symm_apply_apply] at h3
  have h4 := congrArg Φ (h2 _ h3)
  rwa [map_mul, map_mul, Φ.apply_symm_apply] at h4

theorem map_sg (hS : IsInverse S) (Φ : Pow S ≃* Pow T) (a : S) : ∃ p, Φ (sg a) = sg p := by
  obtain ⟨b, ⟨h1, h2⟩, _⟩ := hS a
  obtain ⟨p, hp⟩ := map_idem hS Φ (e := a * b) (by rw [← mul_assoc, h1])
  obtain ⟨q, hq⟩ := map_idem hS Φ (e := b * a) (by rw [← mul_assoc, h2])
  rw [← sg_mul, map_mul] at hp hq
  have h3 : Φ (sg a) = Φ (sg a) * sg q := by
    rw [← hq, ← map_mul, ← map_mul, sg_mul, sg_mul, ← mul_assoc, h1]
  obtain ⟨x0, hx0⟩ := (Φ (sg a)).2
  obtain ⟨y0, hy0⟩ := (Φ (sg b)).2
  refine ⟨p * x0, eq_sg fun x hx => ?_⟩
  rw [h3] at hx
  obtain ⟨u, hu, _, rfl, rfl⟩ := hx
  have e1 := mm hu hy0
  have e2 := mm hy0 hx0
  rw [hp, mem_sg] at e1
  rw [hq, mem_sg] at e2
  rw [← e1, ← e2, mul_assoc]

end

end OMA.P_mo_95575_c2

open OMA.S_mo_95575_c2 OMA.P_mo_95575_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_95575_c2.main := by
  intro S T _ _ hS hT ⟨Φ⟩
  choose g hg using map_sg hS Φ
  choose f hf using map_sg hT Φ.symm
  refine ⟨MulEquiv.ofBijective (MulHom.mk g ?_) ⟨?_, ?_⟩⟩
  · intro a b
    apply sg_inj
    rw [← hg, ← sg_mul, map_mul, hg, hg, sg_mul]
  · intro a b hab
    apply sg_inj
    apply Φ.injective
    rw [hg, hg]
    exact congrArg sg hab
  · intro y
    refine ⟨f y, sg_inj ?_⟩
    change sg (g (f y)) = _
    rw [← hg, ← hf, Φ.apply_symm_apply]
