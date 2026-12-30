import OMAStatements.S_mo_90934
import Mathlib

namespace OMA.P_mo_90934
open OMA.S_mo_90934

@[simp] lemma sh_iter (d c n : Nat) (f x : Term) :
    shift d c (iterApp n f x) = iterApp n (shift d c f) (shift d c x) := by
  induction n <;> simp_all [iterApp, shift]
@[simp] lemma su_iter (j n : Nat) (s f x : Term) :
    subst j s (iterApp n f x) = iterApp n (subst j s f) (subst j s x) := by
  induction n <;> simp_all [iterApp, subst]
lemma shfree (d c k : Nat) (t : Term) :
    hasFree (if k < c then k else k+d) (shift d c t) = hasFree k t := by
  induction t generalizing c k with
  | lam t ih =>
    have := ih (c+1) (k+1)
    grind [shift, hasFree]
  | _ => grind [shift, hasFree]
lemma sufree (t s : Term) (j k : Nat) : hasFree k (subst j s t) =
    (hasFree (if k < j then k else k+1) t || hasFree j t && hasFree k s) := by
  induction t generalizing j k s with
  | lam t ih =>
    have := shfree 1 0 k s
    grind [subst, hasFree]
  | _ => grind [subst, hasFree]
lemma shI (t : Term) (d c : Nat) : IsLambdaI t → IsLambdaI (shift d c t) := by
  induction t generalizing c with
  | lam t ih =>
    have := shfree d (c+1) 0 t
    grind [shift, IsLambdaI]
  | _ => grind [shift, IsLambdaI]
lemma suI (t s : Term) (j : Nat) : IsLambdaI t → IsLambdaI s → IsLambdaI (subst j s t) := by
  induction t generalizing j s <;> grind [subst, IsLambdaI, shI, sufree]
lemma betaI {t u : Term} (h : BetaStep t u) (ht : IsLambdaI t) :
    IsLambdaI u ∧ ∀ k, hasFree k t = true → hasFree k u = true := by
  induction h <;> grind [IsLambdaI, hasFree, suI, sufree]

lemma shsh (t : Term) (d a b : Nat) (hab : a ≤ b) :
    shift d (b+1) (shift 1 a t) = shift 1 a (shift d b t) := by
  induction t generalizing a b <;> grind [shift]
lemma shsu (t s : Term) (d c j : Nat) (hj : j ≤ c) :
    shift d c (subst j s t) = subst j (shift d c s) (shift d (c+1) t) := by
  induction t generalizing s c j <;> grind [shift, subst, shsh]
lemma shbeta {t u : Term} (h : BetaStep t u) (d c : Nat) :
    BetaStep (shift d c t) (shift d c u) := by
  induction h generalizing c <;> simp [shift, shsu] <;> constructor <;> apply_assumption
lemma snsim (f : Term → Term) (hf : ∀ {t u}, BetaStep t u → BetaStep (f t) (f u))
    {t : Term} (h : SN (f t)) : SN t := by
  generalize he : f t = v at h
  induction h generalizing t with
  | intro _ ih => exact .intro fun u hu => ih _ (he ▸ hf hu) rfl
lemma sninsert (t s : Term) (j : Nat) :
    hasFree j t = true → SN (subst j s t) → SN s := by
  induction t generalizing s j <;> intro h hs
  case var => simp_all [hasFree, subst]
  case app t u ih iu =>
    simp [hasFree] at h
    exact h.elim (fun h => ih s j h (snsim (.app · _) .appL hs))
      fun h => iu s j h (snsim (.app _) .appR hs)
  case lam t ih =>
    exact snsim (shift 1 0) (shbeta · 1 0) (ih _ _ h (snsim .lam .lam hs))
lemma map (f : Term → Term) (hf : ∀ {t u}, BetaStep t u → BetaStep (f t) (f u))
    {t u : Term} (h : BetaStar t u) : BetaStar (f t) (f u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hf h) ih
lemma tr {t u v : Term} (h : BetaStar t u) : BetaStar u v → BetaStar t v := by
  induction h <;> grind [BetaStar]
lemma nI (n : Nat) : IsLambdaI (posChurch n) := by
  induction n <;> simp_all [posChurch, iterApp, hasFree, IsLambdaI]
lemma notself {t : Term} (h : SN t) : ¬ BetaStep t t := by
  induction h with
  | intro _ ih => exact fun h => ih _ h h
lemma erase : WN erasingTerm ∧ ¬ SN erasingTerm :=
  ⟨⟨.var 0, .step (.appL (.beta _ _)) (.step (.beta _ _) (.refl _)), fun _ h => by cases h⟩,
    fun h => notself h (.appR (.beta _ _))⟩
lemma numvars (n : Nat) (x : Term) :
    BetaStar (.app (.app (posChurch n) (.var 1)) x) (iterApp n (.var 1) x) := by
  refine .step (.appL (.beta _ _)) (.step (.beta _ _) ?_)
  simp [subst, shift, BetaStar.refl]
lemma iterId (x : Term) : ∀ n, BetaStar (iterApp n (.lam (.var 0)) x) x
  | 0 => .step (.beta _ _) (.refl _)
  | n+1 => .step (.beta _ _) (iterId x n)
lemma constRed (c n : Nat) : BetaStar (.app (constI c) (posChurch n)) (posChurch c) := by
  refine .step (.beta _ _) (.step (.appL (.beta _ _)) (.step (.beta _ _) ?_))
  simp [posChurch, I_term, subst, shift, iterId]
lemma succRed (n : Nat) : BetaStar (.app succI (posChurch n)) (posChurch (n+1)) := by
  refine .step (.beta _ _) ?_
  simp [subst, shift, posChurch]
  exact map (fun v => .lam (.lam (.app (.var 1) v))) (fun h => .lam (.lam (.appR h)))
    (numvars n _)
lemma iterConcat (m n : Nat) (f x : Term) :
    iterApp m f (iterApp n f x) = iterApp (m+n+1) f x := by
  induction m <;> simp_all [iterApp, Nat.add_right_comm]
lemma addRed (m n : Nat) :
    BetaStar (.app (.app addI (posChurch m)) (posChurch n)) (posChurch (m+n+1)) := by
  refine .step (.appL (.beta _ _)) (.step (.beta _ _) ?_)
  simp [subst, shift, posChurch, ← iterConcat]
  exact map (fun v => .lam (.lam v)) (fun h => .lam (.lam h))
    (tr (map (.app _) .appR (numvars n _)) (numvars m _))
end OMA.P_mo_90934

open OMA.S_mo_90934 OMA.P_mo_90934 in
theorem OMA.solution : type_of% @OMA.S_mo_90934.main := by
  refine ⟨⟨?_,?_,?_,nI⟩, fun _ _ h b => by induction b <;> grind [betaI],
      ⟨fun t s ht hs hn => hs (sninsert t s 0 ht.1 hn), erase⟩,
      ⟨?_,constRed,?_,succRed,?_,addRed⟩⟩
  all_goals simp [I_term, K_term, churchZero, constI, succI, addI, IsLambdaI, hasFree, nI]
