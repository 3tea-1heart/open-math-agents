import OMAStatements.S_mo_96438

namespace OMA.P_mo_96438

open OMA.S_mo_96438

theorem primeIdeal_ext {A : F1Alg} {P Q : Spec A} (h : ∀ a : A.carrier, P.mem a ↔ Q.mem a) :
    P = Q := by
  cases P with
  | mk pMem pZ pO pI pP =>
    cases Q with
    | mk qMem qZ qO qI qP =>
      have hEq : pMem = qMem := funext fun a => propext (h a)
      subst hEq
      rfl

theorem part1 (A : F1Alg) : ∃ f : F1Hom F1 A, ∀ g : F1Hom F1 A, g = f := by
  let f0 : F1Hom F1 A := {
    toFun := fun b => match b with | true => A.one | false => A.zero
    map_zero := rfl
    map_one := rfl
    map_mul := fun a b => by
      cases a <;> cases b <;> simp [F1, A.zero_mul, A.one_mul]
  }
  refine ⟨f0, ?_⟩
  intro g
  cases g with
  | mk gF gZ gO gM =>
    have hEq : gF = f0.toFun := funext fun b => by
      cases b
      · exact gZ
      · exact gO
    subst hEq
    rfl

theorem part2 (P Q : Spec F1) : P = Q := by
  apply primeIdeal_ext
  intro a
  cases a
  · exact ⟨fun _ => Q.zero_mem, fun _ => P.zero_mem⟩
  · exact ⟨fun h => absurd h P.one_not_mem, fun h => absurd h Q.one_not_mem⟩

theorem part3 (A : F1Alg) (P : Spec A) :
    BasicOpen A A.one P ∧
    ¬ BasicOpen A A.zero P ∧
    ∀ f g : A.carrier,
      BasicOpen A (A.mul f g) P ↔ BasicOpen A f P ∧ BasicOpen A g P := by
  refine ⟨P.one_not_mem, fun h => h P.zero_mem, fun f g => ?_⟩
  constructor
  · intro h
    refine ⟨fun hf => h (P.ideal_mul f g hf), fun hg => h ?_⟩
    rw [A.mul_comm]
    exact P.ideal_mul g f hg
  · intro ⟨hf, hg⟩ hfg
    cases P.prime f g hfg with
    | inl h => exact hf h
    | inr h => exact hg h

theorem part4 (A : F1Alg) (hnt : A.zero ≠ A.one) :
    ∃ M : Spec A,
      (∀ a : A.carrier, M.mem a ↔ nonUnits A a) ∧
      (∀ P : Spec A, ∀ a : A.carrier, P.mem a → M.mem a) := by
  let M : Spec A := {
    mem := nonUnits A
    zero_mem := fun ⟨b, hb⟩ => by
      rw [A.zero_mul] at hb
      exact hnt hb
    one_not_mem := fun h => h ⟨A.one, A.one_mul A.one⟩
    ideal_mul := fun a b ha ⟨c, hc⟩ => by
      apply ha
      refine ⟨A.mul b c, ?_⟩
      rw [← A.mul_assoc]
      exact hc
    prime := fun a b hab => by
      by_cases ha : IsUnitF1 A a
      · right
        intro hb
        apply hab
        obtain ⟨u, hu⟩ := ha
        obtain ⟨v, hv⟩ := hb
        refine ⟨A.mul v u, ?_⟩
        rw [A.mul_assoc, ← A.mul_assoc b v u, hv, A.one_mul, hu]
      · left
        exact ha
  }
  refine ⟨M, fun _ => Iff.rfl, fun P a ha ⟨b, hb⟩ => ?_⟩
  apply P.one_not_mem
  rw [← hb]
  exact P.ideal_mul a b ha

theorem part5 (P Q : Spec F1Laurent) : P = Q := by
  apply primeIdeal_ext
  intro a
  cases a with
  | none =>
    exact ⟨fun _ => Q.zero_mem, fun _ => P.zero_mem⟩
  | some n =>
    have hnot : ∀ R : Spec F1Laurent, ¬ R.mem (some n) := fun R hmem => by
      apply R.one_not_mem
      have hm : R.mem (F1Laurent.mul (some n) (some (-n))) := R.ideal_mul (some n) (some (-n)) hmem
      have hsum : F1Laurent.mul (some n) (some (-n)) = F1Laurent.one := by
        simp [F1Laurent]
        omega
      rw [hsum] at hm
      exact hm
    exact ⟨fun h => absurd h (hnot P), fun h => absurd h (hnot Q)⟩

end OMA.P_mo_96438

theorem OMA.solution : type_of% @OMA.S_mo_96438.main :=
  ⟨OMA.P_mo_96438.part1,
   OMA.P_mo_96438.part2,
   OMA.P_mo_96438.part3,
   OMA.P_mo_96438.part4,
   OMA.P_mo_96438.part5⟩
