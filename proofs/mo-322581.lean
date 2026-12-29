import OMAStatements.S_mo_322581
import Mathlib

section
open OMA.S_mo_322581

namespace OMA.P_mo_322581

def pre (a : Nat) (c : CompChain) : CompChain := c.map fun p => (p.1, a :: p.2)

lemma pre_cons (a : Nat) (p : Int × List Nat) (c : CompChain) :
    pre a (p :: c) = (p.1, a :: p.2) :: pre a c := rfl

lemma pre_append (a : Nat) (c d : CompChain) : pre a (c ++ d) = pre a c ++ pre a d :=
  List.map_append

lemma pre_scale (a : Nat) (s : Int) (c : CompChain) :
    pre a (chainScale s c) = chainScale s (pre a c) := by
  simp [pre, chainScale, Function.comp_def]

lemma coeff_append (c d : CompChain) (β : List Nat) :
    chainCoeff (c ++ d) β = chainCoeff c β + chainCoeff d β := by
  induction c <;> simp [chainCoeff, *, add_assoc]

lemma coeff_scale (s : Int) (c : CompChain) (β : List Nat) :
    chainCoeff (chainScale s c) β = s * chainCoeff c β := by
  induction c <;> simp_all [chainScale, chainCoeff, mul_add]

lemma coeff_pre (a : Nat) (c : CompChain) (β : List Nat) :
    chainCoeff (pre a c) β =
      match β with | [] => 0 | b::r => if a=b then chainCoeff c r else 0 := by
  induction c <;> cases β <;> simp_all [pre, chainCoeff] <;> split <;> simp_all

lemma aux_eq (l : List Nat) (n : Nat) :
    barDiffAux l n = (List.range n).map fun i => (altSign (i+1), mergeAt i l) := by
  induction n <;> simp [barDiffAux, List.range_succ, *]

lemma diff_cons (a b : Nat) (r : List Nat) :
    barDiffSingle (a::b::r) = (-1,(a+b)::r) :: chainScale (-1) (pre a (barDiffSingle (b::r))) := by
  simp [barDiffSingle, aux_eq, List.range_succ_eq_map, chainScale, pre, mergeAt, altSign]
  intros
  split_ifs <;> omega

lemma diff_scale (s : Int) (c : CompChain) :
    barDiff (chainScale s c) = chainScale s (barDiff c) := by
  induction c <;> simp_all [chainScale, barDiff, Function.comp_def, mul_assoc]

lemma hom_scale (s : Int) (c : CompChain) :
    barHomotopy (chainScale s c) = chainScale s (barHomotopy c) := by
  induction c <;> simp_all [chainScale, barHomotopy, Function.comp_def, mul_assoc]

lemma diff_pre_coeff (a : Nat) (c : CompChain) (h : ∀ p ∈ c, p.2 ≠ []) (β : List Nat) :
    chainCoeff (barDiff (pre a c)) β =
      -chainCoeff (c.map fun p => (p.1, p.2.modifyHead (a+·))) β -
        chainCoeff (pre a (barDiff c)) β := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.1 h
    rcases p with ⟨k,_|⟨b,r⟩⟩
    · exact (hn rfl).elim
    · simp only [pre_cons, barDiff, diff_cons, pre_append, pre_scale, coeff_append, coeff_scale,
        chainCoeff, List.map_cons, List.modifyHead_cons]
      rw [ih ht]; split <;> ring

lemma d_sq_coeff (α β : List Nat) : chainCoeff (barDiff (barDiffSingle α)) β = 0 := by
  induction α generalizing β with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b r =>
      have h : ∀ p ∈ barDiffSingle (b::r), p.2 ≠ [] := by
        simp [barDiffSingle, aux_eq]
        intro i _
        cases i <;> cases r <;> simp [mergeAt]
      have hf : (barDiffSingle (b::r)).map (fun p => (p.1, p.2.modifyHead (a+·))) =
          barDiffSingle ((a+b)::r) := by
        simp [barDiffSingle, aux_eq]
        intro i _
        cases i <;> cases r <;> simp [mergeAt, add_assoc]
      cases β <;> simp [diff_cons a b, barDiff, diff_scale, coeff_scale, coeff_append,
        diff_pre_coeff a _ h, hf, coeff_pre, ih]

lemma hom_pre (a : Nat) (c : CompChain) :
    barHomotopy (pre a c) =
      if a ≥ 2 then chainScale (-1) (pre 1 (pre (a-1) c)) else [] := by
  induction c <;> simp_all [pre, barHomotopy, barHomotopySingle, chainScale] <;> split_ifs <;> simp_all

lemma homotopy_coeff (m : Nat) (hm : m ≥ 2) (α : List Nat) (hα : IsComp m α)
    (β : List Nat) :
    chainCoeff (barDiff (barHomotopySingle α) ++ barHomotopy (barDiffSingle α)) β =
      chainCoeff [(1,α)] β := by
  obtain ⟨h1, rfl⟩ := hα
  rcases α with _|⟨_|_|a, _|⟨b,r⟩⟩ <;> simp [listSum] at hm h1
  · simp [barHomotopySingle, diff_cons, barDiff, barHomotopy, hom_scale, hom_pre, coeff_scale,
      coeff_append, chainCoeff, show 2 ≤ 1+b by omega]
  · simp [barHomotopySingle, barDiffSingle, barDiffAux, barDiff, barHomotopy, chainScale, altSign,
      mergeAt, chainCoeff, Nat.add_comm 1]
  · simp [barHomotopySingle, diff_cons, barDiff, barHomotopy, hom_scale, hom_pre, coeff_scale,
      coeff_append, chainCoeff, pre_cons, pre_scale, Nat.add_comm 1,
      show a+1+1+b-1 = a+1+b by omega, show 2 ≤ a+1+1+b by omega]
    split_ifs <;> omega

lemma length_bound (α : List Nat) (h : ∀ x ∈ α, x ≥ 1) : α.length ≤ listSum α := by
  induction α <;> simp_all [listSum] <;> omega

lemma one_comp (α : List Nat) : IsComp 1 α ↔ α = [1] := by
  refine ⟨fun h => ?_, by rintro rfl; simp [IsComp, listSum]⟩
  have hl := (length_bound α h.1).trans_eq h.2
  rcases α with _|⟨a,_|⟨b,r⟩⟩ <;> simp_all [IsComp, listSum]

lemma acyclic (C : ChainComplex) (N : Nat) (F : FiniteDecFilt C N) (H : GrAcyclic F)
    (x : C.E) : C.d x = C.zero → ∃ y : C.E, x = C.d y := by
  refine Nat.decreasingInduction
    (motive := fun l _ => ∀ x, F.mem l x → C.d x = C.zero → ∃ y, x = C.d y)
    (fun l hl ih x hx hd => ?_)
    (fun x hx _ => ⟨C.zero, (F.bot_eq x hx).trans C.d_zero.symm⟩) N.zero_le x (F.top_eq x)
  obtain ⟨y,-,hy⟩ := H l hl x hx (by rw [hd]; exact F.zero_mem _)
  obtain ⟨z,hz⟩ := ih _ hy (by rw [C.d_add, hd, C.d_neg, C.d_sq, C.add_neg])
  exact ⟨C.add z (C.neg (C.neg y)),
    by rw [C.d_add, ← hz, C.d_neg, C.d_neg, C.add_assoc, C.add_neg, C.add_zero]⟩

lemma mem_mono (C : ChainComplex) (F : ExhaustiveIncFilt C) (x : C.E) : Monotone (F.mem · x) :=
  monotone_nat_of_le_succ fun p => F.monotone p x

lemma global_qi (C D : ChainComplex) (f : ChainMap C D) (FC : ExhaustiveIncFilt C)
    (FD : ExhaustiveIncFilt D) (H : ∀ p, StageQuasiIso f FC FD p) : IsQuasiIso f := by
  refine ⟨fun y hy => ?_, fun x hx ⟨z,hz⟩ => ?_⟩
  · obtain ⟨p,hp⟩ := FD.exhaustive y
    obtain ⟨x,-,hx,z,-,hz⟩ := (H p).1 y hp hy
    exact ⟨x,hx,z,hz⟩
  · obtain ⟨p,hp⟩ := FC.exhaustive x
    obtain ⟨q,hq⟩ := FD.exhaustive z
    obtain ⟨w,-,hw⟩ := (H (max p q)).2 x (mem_mono C FC x (le_max_left p q) hp) hx
      ⟨z,mem_mono D FD z (le_max_right p q) hq,hz⟩
    exact ⟨w,hw⟩

end OMA.P_mo_322581

open OMA.P_mo_322581

theorem OMA.solution : type_of% @OMA.S_mo_322581.main := by
  exact ⟨fun n hn => by simp [grDeconcatCoeff, deconcatCoeff]; omega,
    ⟨one_comp, homotopy_coeff, d_sq_coeff⟩,
    acyclic, fun m α h => (length_bound α h.1).trans_eq h.2, global_qi⟩

end
