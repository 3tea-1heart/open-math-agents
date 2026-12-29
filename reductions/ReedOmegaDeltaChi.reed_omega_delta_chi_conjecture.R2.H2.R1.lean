import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2
import Mathlib

-- Credit: @bigdegenenergy

open SimpleGraph
open scoped ENat

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

-- Deleting a maximal independent set saves a degree and costs at most one color.
-- At a first failure, each of these deletions must attain equality.
def H1 : Prop :=
  ∀ {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (w d k : ℕ),
    G.ecliqueNum = w → G.emaxDegree = d → 0 < d →
    w + d + 1 ≤ 2 * k → ¬ G.Colorable k →
    (∀ T : Set V, (∃ v, v ∉ T) →
        2 * (G.induce T).chromaticNumber ≤ (G.induce T).ecliqueNum + (G.induce T).emaxDegree + 2) →
    w + d + 1 = 2 * k ∧ (∀ S : Set V, Maximal G.IsIndepSet S →
      (G.induce Sᶜ).ecliqueNum = w ∧ (G.induce Sᶜ).emaxDegree + 1 = d ∧
      (G.induce Sᶜ).chromaticNumber = k)

-- Count the colors that occur just once in the neighborhood, then swap components.
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (v : V) (k : ℕ) (c : V → Fin k),
    ¬ G.Colorable k → (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) →
    k ≤ (G.neighborSet v).ncard ∧
        ∃ U : Finset V, 2 * k - (G.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, G.Adj v x ∧ ∀ y, G.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩

-- In the regular case every coloring with a hole puts each color exactly
-- once around the hole. The two-color paths then force a clique.
def H3 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v : V) (c : V → Fin k),
    3 ≤ k → (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) → (∀ (u : V) (f : V → Fin k), (∀ a b, a ≠ u → b ≠ u → G.Adj a b → f a ≠ f b) →
        Function.Bijective (fun a : G.neighborSet u => f a.val)) →
    (∀ x y, G.Adj v x → G.Adj v y →
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩) →
    G.IsClique (G.neighborSet v)

-- The remaining coloring problem has only finite graphs of one parity.
-- The regular case is gone, so the degree exceeds the clique number by at least three.
-- Every maximal independent set leaves an equality graph with the full clique number.
-- At every vertex even the smallest permitted fan has more vertices than a maximum
-- clique. Hence its two-color paths include detours outside the closed neighborhood.
def H4 : Prop :=
  ∀ {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (w d k : ℕ),
    G.ecliqueNum = w → G.emaxDegree = d → w + d + 1 = 2 * k →
    2 ≤ w → w + 3 ≤ d → (∀ S : Set V, Maximal G.IsIndepSet S →
      (G.induce Sᶜ).ecliqueNum = w ∧ (G.induce Sᶜ).emaxDegree + 1 = d ∧
      (G.induce Sᶜ).chromaticNumber = k) →
    (∀ v, k ≤ (G.neighborSet v).ncard ∧
      (∃ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b)) ∧
      ∀ c : V → Fin k, (∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b) →
        ∃ U : Finset V, 2 * k - (G.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, G.Adj v x ∧ ∀ y, G.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩) →
    G.Colorable k

variable {V : Type} (G : SimpleGraph V)

theorem subClique (T : Set V) : (G.induce T).ecliqueNum ≤ G.ecliqueNum := by
  classical
  refine iSup₂_le fun t ht => ?_
  have hc := SimpleGraph.isClique_induce_iff.mp ht
  have hi : G.IsClique (t.image Subtype.val : Finset V) := by
    rw [Finset.coe_image]
    exact hc
  have h := le_iSup₂ (f := fun s : Finset V => fun _ : G.IsClique s => (s.card : ℕ∞))
    (t.image Subtype.val) hi
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h

theorem subDegree (T : Set V) : (G.induce T).emaxDegree ≤ G.emaxDegree := by
  refine iSup_le fun x => le_trans ?_ (le_iSup G.edegree x.val)
  unfold edegree
  rw [← Subtype.val_injective.encard_image]
  exact Set.encard_le_encard fun _ ⟨_,ha,he⟩ => he ▸ ha

private theorem half {a : ℕ∞} {w d : ℕ} (h : 2 * a ≤ (w : ℕ∞) + d + 2) :
    a ≤ (↑((w + d + 2) / 2 : ℕ) : ℕ∞) := by
  enat_to_nat
  omega

private theorem fanFull {k : ℕ} {v : V} {c : V → Fin k} [Finite V]
    (he : (G.neighborSet v).ncard = k)
    (hf :
        ∃ U : Finset V, 2 * k - (G.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, G.Adj v x ∧ ∀ y, G.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩) :
    Function.Bijective (fun a : G.neighborSet v => c a.val) ∧
    ∀ x y, G.Adj v x → G.Adj v y →
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (G.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨U,hu,uniq,conn⟩ := hf
  have sub : U ⊆ (G.neighborSet v).toFinset := fun x hx => Set.mem_toFinset.mpr (uniq x hx).1
  have equal : U = (G.neighborSet v).toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [← Set.ncard_eq_toFinset_card']
    omega
  have mem : ∀ x, G.Adj v x → x ∈ U := by
    intro x hx
    rw [equal]
    exact Set.mem_toFinset.mpr hx
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩,
    fun x y hx hy => conn x (mem x hx) y (mem y hy)⟩
  · intro x y h
    exact Subtype.ext ((uniq _ (mem _ y.property)).2 _ x.property h)
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, he]

private theorem cliqueBound (s : Finset V) (h : G.IsClique s) :
    (s.card : ℕ∞) ≤ G.ecliqueNum :=
  le_iSup₂ (f := fun t : Finset V => fun _ : G.IsClique t => (t.card : ℕ∞)) s h

private theorem finiteBound (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) (n : ℕ) :
    ∀ {W : Type} [Fintype W] (F : SimpleGraph W), Fintype.card W = n →
      2 * F.chromaticNumber ≤ F.ecliqueNum + F.emaxDegree + 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst F hn
    have sub : ∀ T : Set W, (∃ v, v ∉ T) →
        2 * (F.induce T).chromaticNumber ≤ (F.induce T).ecliqueNum + (F.induce T).emaxDegree + 2 := by
      rintro T ⟨v,hv⟩
      exact ih _ (hn ▸ Fintype.card_subtype_lt (p := fun a => a ∈ T) hv) (F.induce T) rfl
    by_cases emp : IsEmpty W
    · simp
    have : Nonempty W := not_isEmpty_iff.mp emp
    rcases eq_or_ne F.emaxDegree ⊤ with hd | hd
    · simp [hd]
    rcases eq_or_ne F.ecliqueNum ⊤ with hw | hw
    · simp [hw]
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp hd
    obtain ⟨w,hw⟩ := ENat.ne_top_iff_exists.mp hw
    let k := (w + d + 2) / 2
    have hk : 0 < k := by unfold k; omega
    suffices h : F.Colorable k by
      rw [← hw, ← hd]
      refine (show 2 * F.chromaticNumber ≤ 2 * (k : ℕ∞) by have := h.chromaticNumber_le; gcongr).trans ?_
      unfold k
      enat_to_nat
      omega
    by_contra bad
    have localFacts : ∀ v, k ≤ (F.neighborSet v).ncard ∧
        (∃ c : W → Fin k, (∀ a b, a ≠ v → b ≠ v → F.Adj a b → c a ≠ c b)) ∧
        ∀ c : W → Fin k, (∀ a b, a ≠ v → b ≠ v → F.Adj a b → c a ≠ c b) →
        ∃ U : Finset W, 2 * k - (F.neighborSet v).ncard ≤ U.card ∧
          (∀ x ∈ U, F.Adj v x ∧ ∀ y, F.Adj v y → c y = c x → y = x) ∧
          ∀ x ∈ U, ∀ y ∈ U,
            let T := {z | z ≠ v ∧ (c z = c x ∨ c z = c y)}
            ∃ hx : x ∈ T, ∃ hy : y ∈ T, (F.induce T).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
      intro v
      let T : Set W := {v}ᶜ
      have hb := sub T ⟨v, by simp [T]⟩
      have hcol : (F.induce T).Colorable k := by
        apply chromaticNumber_le_iff_colorable.mp
        apply half (w := w) (d := d)
        rw [hw, hd]
        exact hb.trans (add_le_add (add_le_add (subClique F _) (subDegree F _)) le_rfl)
      obtain ⟨C⟩ := hcol
      let c : W → Fin k := fun x => if hx : x = v then ⟨0,hk⟩ else C ⟨x,hx⟩
      have pc : (∀ a b, a ≠ v → b ≠ v → F.Adj a b → c a ≠ c b) := by
        intro x y hx hy hxy
        simp only [c, dif_neg hx, dif_neg hy]
        exact C.valid hxy
      exact ⟨(h₂ F v k c bad pc).1, ⟨c,pc⟩, fun f hf => (h₂ F v k f bad hf).2⟩
    obtain ⟨v⟩ := ‹Nonempty W›
    have hdeg : ∀ u, (F.neighborSet u).ncard ≤ d := by
      intro u
      have h : (F.neighborSet u).encard ≤ (d : ℕ∞) := hd.symm ▸ le_iSup F.edegree u
      rw [← Set.coe_ncard_eq_encard] at h
      exact_mod_cast h
    have kd := (localFacts v).1.trans (hdeg v)
    obtain ⟨he,ht⟩ := h₁ F w d k hw.symm hd.symm (hk.trans_le kd) (by unfold k; omega) bad sub
    have wtwo : 2 ≤ w := by
      obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hk.trans_le (localFacts v).1)
      have a : F.Adj v x := hx
      have hc : F.IsClique (↑({v,x} : Finset W) : Set W) := by
        rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
        exact fun _ => a
      have h := (cliqueBound F _ hc).trans hw.ge
      simpa [a.ne] using h
    by_cases hdk : d = k
    · have eq : ∀ u, (F.neighborSet u).ncard = k :=
        fun u => le_antisymm ((hdeg u).trans hdk.le) (localFacts u).1
      have all : (∀ (u : W) (f : W → Fin k), (∀ a b, a ≠ u → b ≠ u → F.Adj a b → f a ≠ f b) →
        Function.Bijective (fun a : F.neighborSet u => f a.val)) := fun u f pf =>
        (fanFull F (eq u) ((localFacts u).2.2 f pf)).1
      obtain ⟨c,pc⟩ := (localFacts v).2.1
      have hc := h₃ F k v c (by omega) pc all (fanFull F (eq v) ((localFacts v).2.2 c pc)).2
      have hh : F.IsClique (↑(F.neighborSet v).toFinset : Set W) := by simpa using hc
      have h := (cliqueBound F _ hh).trans hw.ge
      rw [← Set.ncard_eq_toFinset_card', eq v, Nat.cast_le] at h
      omega
    exact bad (h₄ F w d k hw.symm hd.symm he wtwo (by omega) ht localFacts)

-- Compactness in the form used by the Reed R3 reduction.
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H2 := by
  classical
  intro h₁ h₂ h₃ h₄ V F _
  rcases eq_or_ne F.emaxDegree ⊤ with hd | hd
  · simp [hd]
  rcases eq_or_ne F.ecliqueNum ⊤ with hw | hw
  · simp [hw]
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp hd
  obtain ⟨w,hw⟩ := ENat.ne_top_iff_exists.mp hw
  let k := (w + d + 2) / 2
  have hcol : F.Colorable k := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro A ha
    letI := ha.fintype
    have hb := finiteBound h₁ h₂ h₃ h₄ _ (F.induce A.verts) rfl
    have hc : (F.induce A.verts).Colorable k := by
      apply chromaticNumber_le_iff_colorable.mp
      apply half (w := w) (d := d)
      rw [hw, hd]
      exact hb.trans (add_le_add (add_le_add (subClique F _) (subDegree F _)) le_rfl)
    exact hc.some.comp ⟨fun v => v, fun ha => A.adj_sub ha⟩
  rw [← hw, ← hd]
  refine (show 2 * F.chromaticNumber ≤ 2 * (k : ℕ∞) by have := hcol.chromaticNumber_le; gcongr).trans ?_
  unfold k
  enat_to_nat
  omega

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
