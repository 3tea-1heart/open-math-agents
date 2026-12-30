import OMAStatements.S_mo_485705

open OMA.S_mo_485705

namespace OMA.P_mo_485705

variable {L : Type*} [Order.Frame L]

lemma open_le_iff (j : Nucleus L) (c : L) : openNucleus c ≤ j ↔ j c = ⊤ := by
  constructor
  · intro h
    have hc : c ⇨ c ≤ j c := h c
    simpa using hc
  · intro hc a
    change c ⇨ a ≤ j a
    calc
      c ⇨ a ≤ j (c ⇨ a) := j.le_apply
      _ = j ((c ⇨ a) ⊓ c) := by rw [j.map_inf, hc, inf_top_eq]
      _ ≤ j a := j.monotone himp_inf_le

lemma prenucleus_fixed {F : Set L} (hF : frameFilter F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  constructor
  · intro ha c hc
    refine le_antisymm ?_ le_himp
    suffices h : c ⇨ a ≤ prenucleus F a from h.trans_eq ha
    exact le_sSup ⟨c, hc, himp_inf_le⟩
  · intro h
    apply le_antisymm
    · exact sSup_le fun b ⟨c, hc, hb⟩ => (le_himp_iff.mpr hb).trans_eq (h c hc)
    · exact le_sSup ⟨⊤, hF.1, inf_le_left⟩

lemma iSup_fixed {ι : Type*} (n : ι → Nucleus L) (a : L) :
    (⨆ i, n i) a = a ↔ ∀ i, n i a = a := by
  constructor
  · intro ha i
    exact le_antisymm ((le_iSup n i : n i ≤ ⨆ k, n k) a |>.trans_eq ha) (n i).le_apply
  · intro ha
    let S : Sublocale L :=
      { carrier := {x | ∀ i, x ∈ (n i).toSublocale }
        sInf_mem' := fun s hs i => (n i).toSublocale.sInf_mem fun _ hx => hs hx i
        himp_mem' := fun x _ hx i => (n i).toSublocale.himp_mem (a := x) (hx i) }
    have hSa : a ∈ S := fun i => ⟨a, ha i⟩
    have hfix : S.toNucleus a = a :=
      Nucleus.mem_range.mp (S.range_toNucleus.symm ▸ hSa)
    have hle : (⨆ i, n i) ≤ S.toNucleus := by
      refine iSup_le fun i => Nucleus.range_subset_range.mp ?_
      rw [S.range_toNucleus]
      exact fun _ hx => hx i
    exact le_antisymm ((hle a).trans_eq hfix) (⨆ i, n i).le_apply

end OMA.P_mo_485705

open OMA.P_mo_485705

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  let n := fun c : {c : L // j c = ⊤} => openNucleus c.val
  have hn : (⨆ c, n c) ≤ j :=
    iSup_le fun c => (open_le_iff j c.val).mpr c.property
  constructor
  · constructor
    · rintro ⟨F, hF, hfixed⟩
      have hFle (c : L) (hc : c ∈ F) : openNucleus c ≤ j := by
        intro a
        have ha := (prenucleus_fixed hF (j a)).mp ((hfixed (j a)).mp (j.idempotent a)) c hc
        exact (himp_le_himp_left j.le_apply).trans_eq ha
      apply le_antisymm _ hn
      intro a
      let b := (⨆ c, n c) a
      have hb : ∀ c, n c b = b := (iSup_fixed n b).mp ((⨆ c, n c).idempotent a)
      have hjb : j b = b := (hfixed b).mpr ((prenucleus_fixed hF b).mpr fun c hc =>
        hb ⟨c, (open_le_iff j c).mp (hFle c hc)⟩)
      exact (j.monotone ((⨆ c, n c).le_apply (x := a))).trans_eq hjb
    · intro hj
      let F : Set L := {c | j c = ⊤}
      have hF : frameFilter F := by
        refine ⟨top_unique j.le_apply, ?_, ?_⟩
        · intro a b ha hab
          change j a = ⊤ at ha
          exact top_unique (ha ▸ j.monotone hab)
        · intro a b ha hb
          change j a = ⊤ at ha
          change j b = ⊤ at hb
          change j (a ⊓ b) = ⊤
          rw [j.map_inf, ha, hb, inf_idem]
      refine ⟨F, hF, fun a => ?_⟩
      rw [prenucleus_fixed hF]
      change j = (⨆ c, n c) at hj
      have he : j a = (⨆ c, n c) a := congrArg (fun k : Nucleus L => k a) hj
      rw [he, iSup_fixed]
      exact ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.val c.property⟩
  · intro F hF hfixed
    exact (hfixed ⊥).trans (prenucleus_fixed hF ⊥)
