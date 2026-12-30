import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1

/-!
In a smallest tournament without a monochromatic root or a rainbow triangle,
choose one missed vertex f v for each v. Every proper subtournament has a
root. Deleting one vertex at a time forces f to be a permutation and
determines all missed pairs. In fact f has only one orbit.

At a change of color x → y → z along the reverse permutation, the chord
points from x to z. Every monochromatic return from z to x uses the third
color. Along such a return there is an arc u → v crossing from the out-
to the in-neighborhood of y. The two spokes at y have the same color.
We isolate the two-arc return obstruction and the simultaneous constraints
on all changes of color when every return takes at least three arcs.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles Relation

/-- Exclude a two-arc return at a change of color on the spanning cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ k, Relation.TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v)) →
    (∃ v, c (f (f v)) (f v) ≠ c (f v) v) →
    ∀ z, let y := f z; let x := f y
      c x y ≠ c y z → G.Adj x z →
      ∀ k, k ≠ c x y → k ≠ c y z →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = c x y) ∨ (G.Adj w y ∧ c w y = c y z) → False

/-- Exclude a cycle with only long returns, each having a crossing with
equal spoke colors and no shortcut through a single intermediate vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ k, Relation.TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v)) →
    (∃ v, c (f (f v)) (f v) ≠ c (f v) v) →
    (∀ z, let y := f z; let x := f y
      c x y ≠ c y z → G.Adj x z ∧
      ∃ k, k ≠ c x y ∧ k ≠ c y z ∧
        (∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x ≠ k) ∧
        ∃ u v, ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) z u ∧
          G.Adj u v ∧ c u v = k ∧ ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) v x ∧
          G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ c y u ≠ k) → False

variable {V : Type} {G : Digraph V} {c : V → V → Fin 3} {f : V → V}

/-- Cut a walk at an arc leaving a given set. -/
lemma crossing {R : V → V → Prop} {P : V → Prop} {s t : V}
    (h : TransGen R s t) (hs : P s) (ht : ¬ P t) :
    ∃ u v, ReflTransGen R s u ∧ R u v ∧ ReflTransGen R v t ∧ P u ∧ ¬ P v := by
  induction h with
  | single e => exact ⟨_, _, .refl, e, .refl, hs, ht⟩
  | @tail b d h e ih =>
    by_cases hb : P b
    · exact ⟨_, _, h.to_reflTransGen, e, .refl, hb, ht⟩
    · obtain ⟨u, v, hu, huv, hv, pu, pv⟩ := ih hb
      exact ⟨u, v, hu, huv, hv.tail e, pu, pv⟩

lemma one_orbit [Fintype V]
    (small : ∀ S : Set V, S.Nonempty → S ≠ Set.univ →
      ∃ v ∈ S, ∀ w ∈ S, w ≠ v → ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w)
    (miss : ∀ v, f v ≠ v ∧ ¬ ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v (f v)) :
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) ∧
    (∀ v w, w ≠ v → ((∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v w) ↔ w ≠ f v)) := by
  have orbit (S : Set V) (ne : S.Nonempty) (cl : ∀ v ∈ S, f v ∈ S) : S = Set.univ := by
    by_contra hn
    obtain ⟨v, hv, hit⟩ := small S ne hn
    exact (miss v).2 (hit (f v) (cl v hv) (miss v).1)
  have del (w : V) : ∃ v, f v = w ∧
      ∀ t, t ≠ w → t ≠ v → ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v t := by
    obtain ⟨v, _, hit⟩ := small {t | t ≠ w} ⟨f w, (miss w).1⟩
      (fun he => (show w ∈ {t | t ≠ w} from he.symm ▸ Set.mem_univ w) rfl)
    exact ⟨v, Classical.byContradiction fun hn => (miss v).2 (hit _ hn (miss v).1), hit⟩
  have surj : Function.Surjective f := fun w => (del w).imp fun _ h => h.1
  have inj := (Finite.injective_iff_surjective).mpr surj
  refine ⟨orbit, fun v w hw => ⟨fun h e => (miss v).2 (e ▸ h), fun h => ?_⟩⟩
  obtain ⟨u, hu, hit⟩ := del (f v)
  rw [inj hu] at hit
  exact hit w h hw

lemma change_exists [Nonempty V]
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (arc : ∀ v, G.Adj (f v) v)
    (miss : ∀ v, f v ≠ v ∧ ¬ ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) v (f v)) :
    ∃ v, c (f (f v)) (f v) ≠ c (f v) v := by
  by_contra! same
  obtain ⟨v⟩ := ‹Nonempty V›
  let k := c (f (f v)) (f v)
  let R := fun a b => G.Adj a b ∧ c a b = k
  let S := {w | c (f w) w = k ∧ ReflTransGen R w (f v)}
  have eq := orb S ⟨f v, rfl, .refl⟩
    (fun w hw => ⟨(same w).trans hw.1, hw.2.head ⟨arc w, hw.1⟩⟩)
  have hv : v ∈ S := eq.symm ▸ Set.mem_univ v
  refine (miss v).2 ⟨k, ?_⟩
  have convert_path {a b : V} (h : ReflTransGen R a b) (hne : b ≠ a) : TransGen R a b := by
    cases h with
    | refl => exact (hne rfl).elim
    | tail h e => exact TransGen.trans_right h (.single e)
  exact convert_path hv.2 (miss v).1

lemma turn {x y z : V} (ht : IsTournament G)
    (nr : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a)
    (xy : G.Adj x y) (yz : G.Adj y z) (diff : c x y ≠ c y z)
    (my : ¬ ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) y x)
    (mz : ¬ ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) z y)
    (back : ∃ k, TransGen (fun a b => G.Adj a b ∧ c a b = k) z x)
    (short : G.Adj x z → ∀ k, k ≠ c x y → k ≠ c y z →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = c x y) ∨ (G.Adj w y ∧ c w y = c y z) → False) :
    G.Adj x z ∧
      ∃ k, k ≠ c x y ∧ k ≠ c y z ∧
        (∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x ≠ k) ∧
        ∃ u v, ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) z u ∧
          G.Adj u v ∧ c u v = k ∧ ReflTransGen (fun a b => G.Adj a b ∧ c a b = k) v x ∧
          G.Adj y u ∧ G.Adj v y ∧ c y u = c v y ∧ c y u ≠ k := by
  have third (k) (p : TransGen (fun a b => G.Adj a b ∧ c a b = k) z x) :
      k ≠ c x y ∧ k ≠ c y z :=
    ⟨fun e => mz ⟨k, p.tail ⟨xy, e.symm⟩⟩, fun e => my ⟨k, p.head ⟨yz, e.symm⟩⟩⟩
  have xz : G.Adj x z := by
    apply (ht.2 x z (fun e => mz ⟨c x y, .single (by rw [← e]; exact ⟨xy, rfl⟩)⟩)).mpr
    intro zx
    obtain ⟨h₁, h₂⟩ := third (c z x) (.single ⟨zx, rfl⟩)
    exact h₁ (nr x y z xy yz zx diff h₂.symm).symm
  obtain ⟨k, p⟩ := back
  obtain ⟨ka, kb⟩ := third k p
  let R := fun a b => G.Adj a b ∧ c a b = k
  have cross_eq {u v} (zu : ReflTransGen R z u) (uv : R u v)
      (vx : ReflTransGen R v x) (yu : G.Adj y u) (vy : G.Adj v y) :
      c y u = c v y ∧ c y u ≠ k := by
    have h₁ : c y u ≠ k := fun e =>
      my ⟨k, TransGen.trans_left (.single ⟨yu, e⟩) (vx.head uv)⟩
    have h₂ : c v y ≠ k := fun e =>
      mz ⟨k, TransGen.trans_right (zu.tail uv) (.single ⟨vy, e⟩)⟩
    exact ⟨nr y u v yu uv.1 vy (uv.2.symm ▸ h₁) (uv.2.symm ▸ h₂.symm), h₁⟩
  have side {v} (zv : TransGen R z v) (hn : ¬ G.Adj y v) : G.Adj v y := by
    exact (ht.2 v y (fun e => mz ⟨k, e ▸ zv⟩)).mpr hn
  refine ⟨xz, k, ka, kb, ?_, ?_⟩
  · intro w zw hw wx hx
    apply short xz k ka kb w zw hw wx hx
    by_cases yw : G.Adj y w
    · exact .inl ⟨yw, (cross_eq (.single ⟨zw, hw⟩) ⟨wx, hx⟩ .refl yw xy).1⟩
    · have wy := side (.single ⟨zw, hw⟩) yw
      exact .inr ⟨wy, (cross_eq .refl ⟨zw, hw⟩ (.single ⟨wx, hx⟩) yz wy).1.symm⟩
  · have yx : ¬ G.Adj y x := fun e => my ⟨c y x, .single ⟨e, rfl⟩⟩
    obtain ⟨u, v, zu, uv, vx, yu, nv⟩ := crossing (P := G.Adj y) p yz yx
    have vy := side (TransGen.trans_right zu (.single uv)) nv
    exact ⟨u, v, zu, uv.1, uv.2, vx, yu, vy, cross_eq zu uv vx yu vy⟩

lemma no_obstruction (short : H1) (long : H2) (n : ℕ) :
    ∀ (W : Type) [Fintype W] [Nonempty W] (D : Digraph W) (col : W → W → Fin 3),
    Fintype.card W = n → IsTournament D →
    (∀ a b d, D.Adj a b → D.Adj b d → D.Adj d a →
      col a b ≠ col b d → col b d ≠ col d a → col a b = col d a) →
    ∃ v, ∀ w, w ≠ v → ∃ k, TransGen (fun a b => D.Adj a b ∧ col a b = k) v w := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst _ D col hn ht nr
    have small (S : Set W) (hne : S.Nonempty) (hs : S ≠ Set.univ) :
        ∃ v ∈ S, ∀ w ∈ S, w ≠ v →
          ∃ k, TransGen (fun a b => D.Adj a b ∧ col a b = k) v w := by
      let _ : Nonempty S := hne.to_subtype
      let E : Digraph S := ⟨fun a b => D.Adj a.val b.val⟩
      let d : S → S → Fin 3 := fun a b => col a.val b.val
      obtain ⟨t, hnot⟩ : ∃ t, t ∉ S := by
        by_contra! hall
        exact hs (Set.eq_univ_of_forall hall)
      have lt : Fintype.card S < n := hn ▸ Fintype.card_subtype_lt (p := fun a => a ∈ S) hnot
      have he : IsTournament E :=
        ⟨fun a => ht.1 a.val, fun a b hab => ht.2 _ _ (fun h => hab (Subtype.ext h))⟩
      obtain ⟨v, hv⟩ := ih _ lt S E d rfl he (fun a b r => nr a.val b.val r.val)
      refine ⟨v.val, v.property, fun w hw ne => ?_⟩
      obtain ⟨k, p⟩ := hv ⟨w, hw⟩ (fun e => ne (congrArg Subtype.val e))
      exact ⟨k, TransGen.lift (p := fun a b => D.Adj a b ∧ col a b = k)
        (fun a : S => a.val) (fun _ _ h => h) _ _ p⟩
    by_contra bad
    have fail (v : W) : ∃ w, w ≠ v ∧
        ¬ ∃ k, TransGen (fun a b => D.Adj a b ∧ col a b = k) v w := by
      by_contra h
      exact bad ⟨v, fun w ne => Classical.byContradiction fun h' => h ⟨w, ne, h'⟩⟩
    choose g miss using fail
    obtain ⟨orbit, hits⟩ := one_orbit small miss
    have arc (v : W) : D.Adj (g v) v :=
      (ht.2 _ _ (miss v).1).mpr fun e => (miss v).2 ⟨col v (g v), .single ⟨e, rfl⟩⟩
    have change := change_exists orbit arc miss
    apply long W D col g ht nr orbit arc hits change
    intro z y x diff
    have ne : x ≠ z := by
      intro e
      have a : D.Adj x y := arc y
      rw [e] at a
      exact (miss z).2 ⟨col z y, .single ⟨a, rfl⟩⟩
    exact turn ht nr (arc y) (arc z) diff (miss y).2 (miss z).2
      ((hits z x ne).mpr (miss y).1) (short W D col g ht nr orbit arc hits change z diff)

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1.H2 := by
  intro short long W _ _ D col _ ht _ _
  by_cases h : ∃ a b d, D.Adj a b ∧ D.Adj b d ∧ D.Adj d a ∧
      col a b ≠ col b d ∧ col b d ≠ col d a ∧ col a b ≠ col d a
  · exact .inl h
  · refine .inr (no_obstruction short long _ W D col rfl ht ?_)
    intro a b d ab bd da hab hbd
    exact Classical.byContradiction fun ne => h ⟨a, b, d, ab, bd, da, hab, hbd, ne⟩

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4

