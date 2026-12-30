import OMAReductions.R_oeis_a069056_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a069056.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @oneski

/-!
The small prime test leaves m = 127. The edge from 127 to 5419
already suffices since 127³ - 1 = 378 · 5419.
-/

private theorem onlyModulus :
    ∀ m : Fin 301, 127 ≤ m.val → m.val.Prime → 3 ∣ m.val - 1 →
      ∀ a : Fin m.val, m.val ∣ a.val ^ 2 + a.val + 1 → a.val.Prime → m.val = 127 := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/mse-1402023.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean#L148-L148 (via LTS Wiki)
private theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem OMA.solution : OMA.R_oeis_a069056_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m a B hi hm lo h3 ha hlt hd _ _ _
  have h : m = 127 :=
    onlyModulus ⟨m, by omega⟩ lo hm h3 ⟨a, hlt⟩ hd ha
  subst m
  exact ⟨5419, by decide, Relation.ReflTransGen.single ⟨pr_5419, by decide⟩⟩
