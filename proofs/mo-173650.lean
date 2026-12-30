import OMAStatements.S_mo_173650

open OMA.S_mo_173650

namespace OMA_mo_173650_helpers

theorem subgrp_zero (G : Type) (grp : AbGrp G) (H : G → Prop) (hH : IsSubgrp grp H) :
    H grp.zero := hH.1

theorem zero_mem_coset_iff (G : Type) (grp : AbGrp G) (H : G → Prop) (g : G)
    (hH : IsSubgrp grp H) : Coset grp g H grp.zero ↔ H g := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have hg : g = grp.neg h := by
      have h1 := congrArg (fun x => grp.add x (grp.neg h)) heq
      rw [grp.zero_add, grp.add_assoc, grp.add_neg, grp.add_zero] at h1
      exact h1.symm
    rw [hg]
    exact hH.2.2 h hh
  · intro hg
    refine ⟨grp.neg g, hH.2.2 g hg, ?_⟩
    exact (grp.add_neg g).symm

theorem coset_subgrp_iff (G : Type) (grp : AbGrp G) (H : G → Prop) (g : G)
    (hH : IsSubgrp grp H) : IsSubgrp grp (Coset grp g H) ↔ H g := by
  constructor
  · intro hc
    exact (zero_mem_coset_iff G grp H g hH).mp hc.1
  · intro hg
    have heq : ∀ x, Coset grp g H x ↔ H x := by
      intro x
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact hH.2.1 g h hg hh
      · intro hx
        refine ⟨grp.add (grp.neg g) x, hH.2.1 _ _ (hH.2.2 g hg) hx, ?_⟩
        rw [← grp.add_assoc, grp.add_neg, grp.zero_add]
    refine ⟨(heq grp.zero).mpr hH.1, ?_, ?_⟩
    · intro a b ha hb
      exact (heq _).mpr (hH.2.1 a b ((heq a).mp ha) ((heq b).mp hb))
    · intro a ha
      exact (heq _).mpr (hH.2.2 a ((heq a).mp ha))

end OMA_mo_173650_helpers

theorem OMA.solution : type_of% @OMA.S_mo_173650.main :=
  ⟨OMA_mo_173650_helpers.subgrp_zero,
   OMA_mo_173650_helpers.zero_mem_coset_iff,
   OMA_mo_173650_helpers.coset_subgrp_iff⟩
