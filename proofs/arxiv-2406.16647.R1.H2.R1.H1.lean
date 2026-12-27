import OMAReductions.R_arxiv_2406_16647_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2406_16647

theorem OMA.solution : OMA.R_arxiv_2406_16647_R1_H2_R1.H1 := by
  intro H h4 hbot
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, fun C _ => ?_⟩
  constructor
  · intro _
    exact ⟨0, fun _ _ => le_rfl⟩
  · intro _
    refine ⟨fun k => k * H.1, fun G _ k => ?_⟩
    by_cases hpack : k * H.1 ≤ G.1
    · left
      let emb : Fin k → Fin H.1 → Fin G.1 := fun i u =>
        ⟨i.val * H.1 + u.val, by
          have hi : i.val + 1 ≤ k := i.isLt
          have hu : u.val < H.1 := u.isLt
          nlinarith⟩
      refine ⟨fun i u => {emb i u}, ?_, ?_⟩
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · intro u
          refine { preconnected := ?_, nonempty := ⟨⟨emb i u, rfl⟩⟩ }
          intro a b
          have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
          subst hab
          exact SimpleGraph.Reachable.refl a
        · intro u v huv
          rw [Set.disjoint_singleton]
          intro heq
          apply huv
          have hval : i.val * H.1 + u.val = i.val * H.1 + v.val := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro u v hadj
          rw [hbot] at hadj
          exact False.elim hadj
      · intro i j hij u v
        rw [Set.disjoint_singleton]
        intro heq
        apply hij
        have hval : i.val * H.1 + u.val = j.val * H.1 + v.val := Fin.mk.inj heq
        have hu : u.val < H.1 := u.isLt
        have hv : v.val < H.1 := v.isLt
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle1 : i.val + 1 ≤ j.val := hlt
          nlinarith
        · have hle2 : j.val + 1 ≤ i.val := hgt
          nlinarith
    · right
      refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; dsimp only; omega, ?_⟩
      intro B hB
      let u0 : Fin H.1 := ⟨0, by omega⟩
      obtain ⟨⟨a, ha⟩⟩ := (hB.1 u0).nonempty
      exact ⟨u0, a, Finset.mem_univ a, ha⟩
