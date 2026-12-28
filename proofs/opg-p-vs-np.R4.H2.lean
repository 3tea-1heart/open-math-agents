import OMAReductions.R_opg_p_vs_np_R4
import Mathlib

-- Step opg-p-vs-np.R4.H2: hypothesis H2 of reduction opg-p-vs-np.R4
-- Credit: @chrisneeley

namespace OMA.R_opg_p_vs_np_R4.H2Proof

open Computability Turing StateTransition OMA.S_opg_p_vs_np
open Turing.TM2.Stmt

/-- Control labels: inspect the first bit, then drain the rest remembering the answer. -/
private inductive Label
  | start
  | drain (r : Bool)
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.start, .drain true, .drain false}
  complete
    | .start => by simp
    | .drain true => by simp
    | .drain false => by simp

private def verifierTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Label
  main := .start
  σ := Option Bool
  initialState := none
  m
    | .start =>
        pop () (fun _ o => o) <|
        branch (fun v => v == some false)
          (load (fun _ => none) <| goto (fun _ => .drain true))
          (load (fun _ => none) <| goto (fun _ => .drain false))
    | .drain r =>
        pop () (fun _ o => o) <|
        branch (fun v => v.isNone)
          (push () (fun _ => r) <| load (fun _ => none) halt)
          (load (fun _ => none) <| goto (fun _ => .drain r))

private def cfg (l : Label) (s : List Bool) : verifierTM.Cfg :=
  ⟨some l, none, fun _ => s⟩

private def haltCfg (r : Bool) : verifierTM.Cfg :=
  ⟨none, none, fun _ => [r]⟩

private lemma initList_eq (s : List Bool) :
    initList verifierTM s = cfg .start s := by
  simp only [initList, cfg, verifierTM]
  rfl

private lemma haltList_eq (r : Bool) :
    haltList verifierTM [r] = haltCfg r := by
  simp only [haltList, haltCfg, verifierTM]
  rfl

private lemma evals_succ {σ : Type*} {f : σ → Option σ} {a a' : σ} {b : Option σ} {k : ℕ}
    (h1 : f a = some a') (h2 : (flip bind f)^[k] (some a') = b) :
    (flip bind f)^[k + 1] (some a) = b := by
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[k] (f a) = b
  rw [h1, h2]

private lemma drain_evals (r : Bool) (s : List Bool) :
    (flip bind verifierTM.step)^[s.length + 1] (some (cfg (.drain r) s)) =
      some (haltCfg r) := by
  induction s with
  | nil =>
    refine evals_succ ?_ rfl
    simp [verifierTM, cfg, haltCfg, TM2.step, TM2.stepAux, Function.update]
    congr 2
  | cons c cs ih =>
    refine evals_succ ?_ ih
    simp [verifierTM, cfg, TM2.step, TM2.stepAux, Function.update]
    congr 2

private lemma start_evals (x w : List Bool) :
    (flip bind verifierTM.step)^[(encodeBitsWithEnd x ++ w).length + 1]
      (some (cfg .start (encodeBitsWithEnd x ++ w))) =
      some (haltCfg x.isEmpty) := by
  cases x with
  | nil =>
    have hstep : verifierTM.step (cfg .start (encodeBitsWithEnd [] ++ w)) =
        some (cfg (.drain true) w) := by
      simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    exact evals_succ hstep (drain_evals true w)
  | cons a xs =>
    have hstep : verifierTM.step (cfg .start (encodeBitsWithEnd (a :: xs) ++ w)) =
        some (cfg (.drain false) (a :: (encodeBitsWithEnd xs ++ w))) := by
      simp [verifierTM, encodeBitsWithEnd, cfg, TM2.step, TM2.stepAux, Function.update]
      congr 2
    exact evals_succ hstep (drain_evals false (a :: (encodeBitsWithEnd xs ++ w)))

end OMA.R_opg_p_vs_np_R4.H2Proof

theorem OMA.solution : OMA.R_opg_p_vs_np_R4.H2 := by
  refine ⟨{
    tm := OMA.R_opg_p_vs_np_R4.H2Proof.verifierTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun ⟨x, w⟩ => {
      steps := (OMA.S_opg_p_vs_np.encodeBitsWithEnd x ++ w).length + 1
      evals_in_steps := by
        convert OMA.R_opg_p_vs_np_R4.H2Proof.start_evals x w using 2
        · rw [← OMA.R_opg_p_vs_np_R4.H2Proof.initList_eq]
          exact congrArg (Option.some ∘ Turing.initList OMA.R_opg_p_vs_np_R4.H2Proof.verifierTM)
            (List.map_id _)
        · rw [← OMA.R_opg_p_vs_np_R4.H2Proof.haltList_eq]
          congr 1
      steps_le_m := by
        simp [OMA.S_opg_p_vs_np.encodeBitPair]
    }
  }⟩
