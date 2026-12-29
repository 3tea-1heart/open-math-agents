import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

-- Proof ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1.H1:
-- Let S be any maximal independent set in G. Since G is nonempty, S is nonempty,
-- so the induction hypothesis applies to G.induce Sᶜ. Maximality of S gives every
-- vertex of Sᶜ a neighbor in S, so emaxDegree (G.induce Sᶜ) + 1 ≤ d.
-- Extending any k-coloring of G.induce Sᶜ by one color on S contradicts ¬G.Colorable k,
-- forcing k ≤ χ(G.induce Sᶜ). Combining with 2 * χ(G.induce Sᶜ) ≤ ω + Δ + 2 ≤ w + d + 1 ≤ 2*k
-- yields equality everywhere.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1

open SimpleGraph OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
open scoped ENat

private lemma maxIndep_nonempty {V : Type} [Nonempty V] (G : SimpleGraph V)
    {S : Set V} (hS : Maximal G.IsIndepSet S) : S.Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsing : G.IsIndepSet ({v} : Set V) := fun a ha b hb hab => by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hab
    exact (hab rfl).elim
  have hsub : ({v} : Set V) ⊆ ∅ := hS.2 hsing (Set.empty_subset _)
  exact hsub (Set.mem_singleton v)

private lemma colorable_of_induce_compl {V : Type} (G : SimpleGraph V)
    {S : Set V} (hS : G.IsIndepSet S) {k : ℕ} (hc : (G.induce Sᶜ).Colorable k) :
    G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := hc
  refine ⟨⟨fun v => if h : v ∈ S then Fin.last k else (c ⟨v, h⟩).castSucc, ?_⟩⟩
  intro a b hab
  change (if h : a ∈ S then Fin.last k else (c ⟨a, h⟩).castSucc) ≠
    (if h : b ∈ S then Fin.last k else (c ⟨b, h⟩).castSucc)
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact (hS ha hb hab.ne hab).elim
  · rw [dif_pos ha, dif_neg hb]
    exact (Fin.castSucc_lt_last _).ne'
  · rw [dif_neg ha, dif_pos hb]
    exact (Fin.castSucc_lt_last _).ne
  · rw [dif_neg ha, dif_neg hb]
    intro heq
    exact c.valid (show (G.induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.castSucc_injective k heq)

private lemma chromatic_le_succ_induce_compl {V : Type} [Finite V] (G : SimpleGraph V)
    {S : Set V} (hS : G.IsIndepSet S) {k : ℕ} (hnc : ¬ G.Colorable k) :
    (k : ℕ∞) ≤ (G.induce Sᶜ).chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hcol : (G.induce Sᶜ).Colorable (k - 1) := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hm] at hlt
    have hmlt : m < k := by exact_mod_cast hlt
    have hcm : (G.induce Sᶜ).Colorable m := by
      exact (chromaticNumber_le_iff_colorable.mp (by rw [← hm]))
    exact hcm.mono (by omega)
  have hG := colorable_of_induce_compl G hS hcol
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    -- k = 0 contradicts chromaticNumber < 0
    exact not_lt_of_ge (zero_le : (0 : ℕ∞) ≤ _) (by simpa only [Nat.cast_zero] using hlt)
  rw [Nat.sub_add_cancel hk_pos] at hG
  exact hnc hG

end OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1

open SimpleGraph OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
open OMA.P_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1_H1
open scoped ENat in
theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1.H1 := by
  classical
  intro V _ _ G w d k hw hd hd_pos hle hnc hih
  have hprop : ∀ S : Set V, Maximal G.IsIndepSet S →
      w + d + 1 = 2 * k ∧
      (G.induce Sᶜ).ecliqueNum = w ∧
      (G.induce Sᶜ).emaxDegree + 1 = d ∧
      (G.induce Sᶜ).chromaticNumber = k := by
    intro S hS
    obtain ⟨v, hv⟩ := maxIndep_nonempty G hS
    have hihS := hih Sᶜ ⟨v, not_not.mpr hv⟩
    have hw_le : (G.induce Sᶜ).ecliqueNum ≤ w := hw ▸ subClique G Sᶜ
    have hd_le : (G.induce Sᶜ).emaxDegree + 1 ≤ d := by
      by_cases hne : Nonempty ↑Sᶜ
      · have : ∀ u : ↑Sᶜ, (G.induce Sᶜ).edegree u + 1 ≤ G.edegree u.val := by
          intro u
          have hnb : ∃ s ∈ S, G.Adj u.val s := by
            by_contra hno; push Not at hno
            have hnew : G.IsIndepSet (insert u.val S) := by
              intro a ha b hb hab
              rcases ha with rfl | ha <;> rcases hb with rfl | hb
              · exact (hab rfl).elim
              · exact hno b hb
              · exact fun h => hno a ha h.symm
              · exact hS.1 ha hb hab
            exact u.property (hS.2 hnew (Set.subset_insert _ _) (Set.mem_insert _ _))
          obtain ⟨s, hsS, hus⟩ := hnb
          have hsub : insert s (Subtype.val '' (G.induce Sᶜ).neighborSet u) ⊆ G.neighborSet u.val := by
            intro x hx
            rcases hx with rfl | ⟨t, ht, rfl⟩
            · exact hus
            · exact ht
          have hnm : s ∉ Subtype.val '' (G.induce Sᶜ).neighborSet u := by
            rintro ⟨t, _, rfl⟩; exact t.property hsS
          have hcard : (G.induce Sᶜ).edegree u + 1 =
              (insert s (Subtype.val '' (G.induce Sᶜ).neighborSet u)).encard := by
            rw [Set.encard_insert_of_notMem hnm, Subtype.val_injective.encard_image]; rfl
          rw [hcard]; exact Set.encard_le_encard hsub
        rw [← hd]
        have hsup : (G.induce Sᶜ).emaxDegree + 1 = ⨆ u : ↑Sᶜ, ((G.induce Sᶜ).edegree u + 1) := by
          unfold emaxDegree; exact ENat.iSup_add (f := (G.induce Sᶜ).edegree) (a := 1)
        rw [hsup]
        exact iSup_le fun u => (this u).trans (le_iSup G.edegree u.val)
      · simp only [not_nonempty_iff] at hne
        unfold emaxDegree
        simp only [iSup_of_empty, bot_eq_zero, zero_add]
        exact_mod_cast (by omega : 1 ≤ d)
    have hchi_ge : (k : ℕ∞) ≤ (G.induce Sᶜ).chromaticNumber :=
      chromatic_le_succ_induce_compl G hS.1 hnc
    obtain ⟨w', hw'⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hw_le (ENat.natCast_lt_top w)).ne
    obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp (by
      have : (G.induce Sᶜ).emaxDegree ≤ (d : ℕ∞) := le_trans (le_self_add) hd_le
      exact (lt_of_le_of_lt this (ENat.natCast_lt_top d)).ne)
    obtain ⟨c', hc'⟩ := ENat.ne_top_iff_exists.mp (by
      have h1 : 2 * (G.induce Sᶜ).chromaticNumber ≤ (w : ℕ∞) + d + 1 := by
        calc 2 * (G.induce Sᶜ).chromaticNumber
            ≤ (G.induce Sᶜ).ecliqueNum + (G.induce Sᶜ).emaxDegree + 2 := hihS
          _ = (G.induce Sᶜ).ecliqueNum + ((G.induce Sᶜ).emaxDegree + 1) + 1 := by ac_rfl
          _ ≤ (w : ℕ∞) + (d : ℕ∞) + 1 := by gcongr
      have h2 : (G.induce Sᶜ).chromaticNumber ≤ ((w + d + 1 : ℕ) : ℕ∞) := by
        have h1' : (G.induce Sᶜ).chromaticNumber ≤ 2 * (G.induce Sᶜ).chromaticNumber := by
          rw [two_mul]; exact le_self_add
        exact h1'.trans (by simpa [Nat.cast_add] using h1)
      exact (lt_of_le_of_lt h2 (ENat.natCast_lt_top _)).ne)
    rw [← hw'] at hw_le hihS ⊢
    rw [← hd'] at hd_le hihS ⊢
    rw [← hc'] at hchi_ge hihS ⊢
    have hw_n : w' ≤ w := by exact_mod_cast hw_le
    have hd_n : d' + 1 ≤ d := by exact_mod_cast hd_le
    have hc_n : k ≤ c' := by exact_mod_cast hchi_ge
    have hi_n : 2 * c' ≤ w' + d' + 2 := by exact_mod_cast hihS
    exact ⟨by omega, by exact_mod_cast (show w' = w by omega),
      by exact_mod_cast (show d' + 1 = d by omega), by exact_mod_cast (show c' = k by omega)⟩
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hsing : G.IsIndepSet ({v0} : Set V) := fun a ha b hb hab => by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hab
    exact (hab rfl).elim
  let : Fintype V := Fintype.ofFinite V
  let F : Finset (Finset V) := Finset.univ.filter fun s => G.IsIndepSet (s : Set V)
  have hFne : F.Nonempty := ⟨{v0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsing]⟩⟩
  obtain ⟨s0, hs0, hmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hS0 : Maximal G.IsIndepSet (s0 : Set V) := by
    refine ⟨(Finset.mem_filter.mp hs0).2, ?_⟩
    intro T hT hsub
    have hTin : T.toFinset ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hT⟩
    have hle := hmax T.toFinset hTin
    have hsubf : s0 ⊆ T.toFinset := fun x hx => Set.mem_toFinset.mpr (hsub hx)
    have heq : s0 = T.toFinset := Finset.eq_of_subset_of_card_le hsubf hle
    intro x hx
    exact (heq ▸ Set.mem_toFinset.mpr hx)
  exact ⟨(hprop s0 hS0).1, fun S hS => (hprop S hS).2⟩
