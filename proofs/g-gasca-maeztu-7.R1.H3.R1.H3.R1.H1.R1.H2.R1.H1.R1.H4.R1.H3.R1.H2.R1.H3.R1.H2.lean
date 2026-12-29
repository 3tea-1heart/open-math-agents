import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1

-- Credit: @winsid96

open Finset

namespace PositiveGrid

lemma grid_affine_injective (d u : ℚ) (hd : d ≠ 0) :
    Function.Injective (fun x : ℚ => d*x+u) :=
  fun _ _ h => mul_left_cancel₀ hd (add_right_cancel h)

lemma grid_change (a b x y d u v : ℚ) :
    (d*a)*(d*x+u)+(d*b)*(d*y+v) = d^2*(a*x+b*y) + d*(a*u+b*v) := by
  ring

-- Separate the incidence conditions from the coordinate formula for w.
variable (E : Fin 7 → Fin 7 → Fin 7 → Prop) (w : Fin 7 → Fin 7 → ℚ)
    (C : Finset ℚ) (L D : ℚ)

def entry (t : ℚ) (m n z : Fin 7) : Prop :=
  E m n z ∧ w m n ≠ t ∧
    (w m n ∈ C ∨ (w m n - L) * (t - w m n) = D)

def supported (t : ℚ) (m n z : Fin 7) : Prop :=
  entry E w C L D t m n z ∧ ∀ x ∈ C, x ≠ t → x ≠ w m n →
    ∃ f g h, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ entry E w C L D t f g h ∧ w f g = x

def conditions : Prop :=
  let R := supported E w C L D
  let B := fun x => ∃ t ∈ C, ∃ m n z, R t m n z ∧ w m n = x
  (∀ t ∈ C, ∃ f g h m n z, f ≠ m ∧ g ≠ n ∧ h ≠ z ∧ R t f g h ∧ R t m n z ∧
    (w f g-L)+(w m n-L)=t-L ∧ (w f g-L)*(w m n-L)=D) ∧
  (∀ c d : ℚ, d ≠ 0 → ¬∀ x, B x → ∃ h : Fin 26, d*x+c = h.val) ∧
  (∀ t ∈ C, ∀ m, (∃ n z, R t m n z) ∧ (∃ n z, R t n m z) ∧ (∃ n z, R t n z m)) ∧
  (∀ m, ∃ t ∈ C, ∃ n z, R t m n z ∧ n ≠ m)

-- All witnesses keep their indices. Only the labels in C change.
lemma transport (a b : ℚ) (ha : a ≠ 0) (h : conditions E w C L D) :
    let F := fun x : ℚ => a*x+b
    conditions E (fun m n => F (w m n)) (C.image F) (F L) (a^2*D) := by
  intro F
  let W := fun m n => F (w m n)
  have inj : Function.Injective F := grid_affine_injective a b ha
  have sub (x y) : F x - F y = a*(x-y) := by dsimp [F]; ring
  have prod (x y z : ℚ) (he : (x-L)*(y-z) = D) :
      (F x - F L)*(F y - F z) = a^2*D := by
    rw [sub, sub, ← he]
    ring
  have move (t m n z) (e : entry E w C L D t m n z) :
      entry E W (C.image F) (F L) (a^2*D) (F t) m n z := by
    obtain ⟨eq, ne, mem | mul⟩ := e
    · exact ⟨eq, inj.ne ne, Or.inl (mem_image_of_mem F mem)⟩
    · exact ⟨eq, inj.ne ne, Or.inr (prod _ _ _ mul)⟩
  have liftR (t m n z) (e : supported E w C L D t m n z) :
      supported E W (C.image F) (F L) (a^2*D) (F t) m n z := by
    refine ⟨move _ _ _ _ e.1, ?_⟩
    intro y hy hyt hyw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨f, g, k, hf, hg, hk, he, hfg⟩ :=
      e.2 x hx (fun hxt => hyt (congrArg F hxt)) (fun hxw => hyw (congrArg F hxw))
    exact ⟨f, g, k, hf, hg, hk, move _ _ _ _ he, congrArg F hfg⟩
  obtain ⟨pairs, noGrid, cover, offDiag⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    obtain ⟨f, g, k, m, n, z, hf, hg, hk, h₁, h₂, hs, hp⟩ := pairs t ht
    refine ⟨f, g, k, m, n, z, hf, hg, hk, liftR _ _ _ _ h₁, liftR _ _ _ _ h₂,
      ?_, prod _ _ _ hp⟩
    change (F (w f g) - F L) + (F (w m n) - F L) = F t - F L
    rw [sub, sub, sub, ← mul_add, hs]
  · -- Compose any proposed embedding of the new values with F.
    intro c d hd emb
    apply noGrid (d*b+c) (d*a) (mul_ne_zero hd ha)
    rintro x ⟨t, ht, m, n, z, hr, hx⟩
    obtain ⟨k, hk⟩ := emb (F x)
      ⟨F t, mem_image_of_mem F ht, m, n, z, liftR _ _ _ _ hr, congrArg F hx⟩
    refine ⟨k, ?_⟩
    rw [← hk]
    dsimp [F]
    ring
  · intro y hy m
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨n, z, h₁⟩, ⟨f, k, h₂⟩, ⟨i, j, h₃⟩⟩ := cover t ht m
    exact ⟨⟨n, z, liftR _ _ _ _ h₁⟩, ⟨f, k, liftR _ _ _ _ h₂⟩, ⟨i, j, liftR _ _ _ _ h₃⟩⟩
  · intro m
    obtain ⟨t, ht, n, z, hr, hn⟩ := offDiag m
    exact ⟨F t, mem_image_of_mem F ht, n, z, liftR _ _ _ _ hr, hn⟩

-- Compute the level and product only after specifying the two omitted
-- diagonal indices and the extra entry.
def frame (p q r s : Fin 7) : Prop :=
  let t := w r s
  let C := insert t ((univ \ {p,q}).image (fun m => w m m))
  let L := w p p + w q q - t
  let D := (w p p - L) * (w q q - L)
  C.card = 6 ∧ (∀ m, w m m ≠ t) ∧ 0 < D ∧ conditions E w C L D

lemma frame_map (p q r s : Fin 7) (a b : ℚ) (ha : a ≠ 0) (h : frame E w p q r s) :
    frame E (fun m n => a*w m n+b) p q r s := by
  let F := fun x : ℚ => a*x+b
  let C := insert (w r s) ((univ \ {p,q}).image (fun m => w m m))
  let L := w p p + w q q - w r s
  let D := (w p p - L) * (w q q - L)
  have inj : Function.Injective F := grid_affine_injective a b ha
  have hC : insert (F (w r s)) ((univ \ {p,q}).image (fun m => F (w m m))) = C.image F := by
    simp only [C, image_insert, image_image, Function.comp_def]
  have hL : F (w p p) + F (w q q) - F (w r s) = F L := by dsimp [F, L]; ring
  have hD : (F (w p p) - F L) * (F (w q q) - F L) = a^2*D := by dsimp [F, D]; ring
  obtain ⟨card, avoid, pos, rest⟩ := h
  have value : 0 < D := pos
  have six : C.card = 6 := card
  change frame E (fun m n => F (w m n)) p q r s
  unfold frame
  dsimp only
  rw [hC, hL, hD, card_image_of_injective C inj]
  exact ⟨six, fun m => inj.ne (avoid m), mul_pos (sq_pos_of_ne_zero ha) value,
    transport E w C L D a b ha rest⟩

end PositiveGrid

open PositiveGrid

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  rintro X Y d u v hd ⟨i, k, j, l, p, q, r, s, h⟩
  let U := fun m => d * X m + u
  let V := fun m => d * Y m + v
  let E := fun m n z => X m + Y n = X z + Y z
  let w := fun m n => (Y l - Y j)*X m + (X i - X k)*Y n
  let b := d*((Y l - Y j)*u + (X i - X k)*v)
  have e (m n) : U m + V n = d*(X m + Y n)+(u+v) := by dsimp [U, V]; ring
  have inj := grid_affine_injective d (u+v) hd
  have inc : (fun m n z => U m + V n = U z + V z) = E := by
    funext m n z
    apply propext
    change U m + V n = U z + V z ↔ X m + Y n = X z + Y z
    rw [e, e]
    exact inj.eq_iff
  have weights : (fun m n => (V l - V j)*U m + (U i - U k)*V n) =
      (fun m n => d^2*w m n+b) := by
    have hY : V l - V j = d*(Y l - Y j) := by dsimp [V]; ring
    have hX : U i - U k = d*(X i - X k) := by dsimp [U]; ring
    funext m n
    rw [hY, hX]
    exact grid_change (Y l - Y j) (X i - X k) (X m) (Y n) d u v
  obtain ⟨hX, hY, hsum, hik, hjl, hne, hpq, hC, ht, hD, rigid, rest⟩ := h
  have old : frame E w p q r s := ⟨hC, ht, hD, rest⟩
  have new : frame (fun m n z => U m + V n = U z + V z)
      (fun m n => (V l - V j)*U m + (U i - U k)*V n) p q r s := by
    rw [inc, weights]
    exact frame_map E w p q r s (d^2) b (pow_ne_zero _ hd) old
  obtain ⟨six, avoid, pos, carried⟩ := new
  refine ⟨i, k, j, l, p, q, r, s, (grid_affine_injective d u hd).comp hX,
    (grid_affine_injective d v hd).comp hY, ?_, hik, hjl, ?_, hpq, six, avoid, pos, ?_, carried⟩
  · have imageEq : (univ.image fun m => U m + V m) =
        (univ.image fun m => X m + Y m).image (fun x => d*x+(u+v)) := by
      rw [image_image]
      exact congrArg (fun f : Fin 7 → ℚ => univ.image f) (funext fun m => e m m)
    change 6 ≤ (univ.image fun m => U m + V m).card
    rw [imageEq, card_image_of_injective _ inj]
    exact hsum
  · change U i + V j ≠ U k + V l
    rw [e, e]
    exact inj.ne hne
  · intro A B preserve
    apply rigid A B
    intro m n z eq
    apply preserve
    change U m + V n = U z + V z
    rw [e, e, eq]
