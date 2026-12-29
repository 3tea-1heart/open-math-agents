import OMAStatements.S_oeis_a216971
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype

-- Credit: @Carson1903

namespace ShortA216971
open Function Finset

private lemma periodicPts_nonempty {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    (periodicPts f).Nonempty := by
  inhabit α
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => f^[k] default)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨f^[i] default, j - i, by omega, ?_⟩
  change f^[j - i] (f^[i] default) = f^[i] default
  rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

private def incoming {n : ℕ} (f : Fin n → Fin n) :=
  {x | x ∉ periodicPts f ∧ f x ∈ periodicPts f}

private def fiber {n : ℕ} (k : ℕ) (P : Finset (Fin n)) :=
  {f : Fin n → Fin n | periodicPts f = ↑P ∧ (incoming f).ncard = k}

-- Relabelling the vertices preserves the statistic.
private lemma same_size {n k : ℕ} {P Q : Finset (Fin n)} (hPQ : P.card=Q.card) :
    (fiber k P).ncard=(fiber k Q).ncard := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq P Q hPQ
  have hp : σ '' (P : Set (Fin n)) = Q := by rw [←hσ,coe_map];rfl
  refine Set.ncard_congr' (Equiv.subtypeEquiv σ.conj (fun f => ?_))
  have h : periodicPts (σ.conj f) = σ '' periodicPts f := by
    refine Set.Subset.antisymm (fun y hy => ?_) (σ.semiconj_conj f).mapsTo_periodicPts.image_subset
    have e : Semiconj σ.symm (σ.conj f) f := by intro x;simp
    exact ⟨_,e.mapsTo_periodicPts hy,σ.apply_symm_apply y⟩
  have b : incoming (σ.conj f) = σ '' incoming f := by
    ext y
    simp only [incoming,Set.mem_setOf_eq,h,Set.mem_image_equiv,Equiv.conj_apply,Equiv.symm_apply_apply]
  simp only [fiber,Set.mem_setOf_eq,b,h,Set.ncard_image_of_injective _ σ.injective,←hp,
    (Set.image_injective.mpr σ.injective).eq_iff]

private def glue {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) : Fin n → Fin n :=
  fun x => if hx : x ∈ P then (π ⟨x, hx⟩).1 else g ⟨x, hx⟩

private lemma lift_glue {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) :
    Semiconj (Subtype.val : {x // x ∈ P} → Fin n) π (glue P π g) :=
  fun x => by simp [glue,x.2]

private lemma glue_iterate_not_mem {n : ℕ} (P : Finset (Fin n)) (π₁ π₂ : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) {x : Fin n} (h : ∀ j, (glue P π₁ g)^[j] x ∉ P) (m : ℕ) :
    (glue P π₁ g)^[m] x = (glue P π₂ g)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simp [glue, h m]

private lemma periodicPts_glue_eq {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) :
    periodicPts (glue P π g) = periodicPts (glue P 1 g) := by
  ext x
  by_cases hx : x ∈ P
  · have h (τ : Equiv.Perm {x // x ∈ P}) : x ∈ periodicPts (glue P τ g) :=
      (lift_glue P τ g).mapsTo_periodicPts (τ.injective.mem_periodicPts ⟨x,hx⟩)
    exact iff_of_true (h π) (h 1)
  · have haux : ∀ π₁ π₂ : Equiv.Perm {x // x ∈ P},
        x ∈ periodicPts (glue P π₁ g) → x ∈ periodicPts (glue P π₂ g) := by
      rintro π₁ π₂ ⟨k,hk,hkx⟩
      have hnot : ∀ j, (glue P π₁ g)^[j] x ∉ P := fun j hj => by
        have hlt : j ≤ k*j := Nat.le_mul_of_pos_left _ hk
        have r := (lift_glue P π₁ g).iterate_right (k*j-j) ⟨_,hj⟩
        change _ = (glue P π₁ g)^[k*j-j] ((glue P π₁ g)^[j] x) at r
        rw [←iterate_add_apply,Nat.sub_add_cancel hlt,(hkx.mul_const j).eq] at r
        exact hx (r ▸ (π₁^[k*j-j] ⟨_,hj⟩).2)
      exact ⟨k,hk,(glue_iterate_not_mem P π₁ π₂ g hnot k).symm.trans hkx.eq⟩
    exact ⟨haux π 1,haux 1 π⟩

private lemma good_glue_iff {n k : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) : glue P π g ∈ fiber k P ↔ glue P 1 g ∈ fiber k P := by
  simp only [fiber,incoming,Set.mem_setOf_eq,periodicPts_glue_eq P π g]
  apply and_congr_right
  intro hp
  rw [hp]
  refine iff_of_eq (congrArg (fun S : Set (Fin n) => S.ncard=k) ?_)
  ext x
  by_cases hx : x ∈ P <;> simp [glue,hx]

-- Every permutation of P can be used with exactly the same maps off P.
private lemma card_fiber {n k : ℕ} (P : Finset (Fin n)) :
    ∃ C, (fiber k P).ncard=P.card.factorial*C := by
  classical
  let G := {g : {x // x ∉ P} → Fin n // glue P 1 g ∈ fiber k P}
  let F := ↥(fiber k P)
  have e : Equiv.Perm {x // x ∈ P} × G ≃ F :=
    { toFun := fun ⟨π,g⟩ => ⟨glue P π g.1,(good_glue_iff P π g.1).mpr g.2⟩
      invFun := fun ⟨f,hf⟩ =>
        have h : Set.BijOn f (↑P) (↑P) := by rw [←hf.1];exact bijOn_periodicPts f
        let π := Set.BijOn.equiv f h
        let g : {x // x ∉ P} → Fin n := fun x => f x.1
        have hfg : glue P π g = f := by
          funext x;by_cases hx : x ∈ P <;> simp [glue,hx,π,Set.BijOn.equiv,g] <;> rfl
        ⟨π,⟨g,(good_glue_iff P π g).mp (hfg.symm ▸ hf)⟩⟩
      left_inv := fun ⟨π,⟨g,hg⟩⟩ => by
        ext x
        · change (glue P π g x.val).val = _
          simp [glue,x.2]
        · simp [glue,x.2]
      right_inv := fun ⟨f,hf⟩ => by
        ext x;by_cases hx : x ∈ P <;> simp [glue,hx,Set.BijOn.equiv] <;> rfl }
  refine ⟨Nat.card G,?_⟩
  rw [←Nat.card_coe_set_eq]
  change Nat.card F = _
  rw [←Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_coe]

end ShortA216971

open ShortA216971 Function Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a216971.main := by
  classical
  intro n k hn _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let S := {f : Fin (n+1) → Fin (n+1) | (incoming f).ncard=k}
  let U := (univ : Finset (Fin (n+1)))
  have hsum : S.ncard = ∑ P ∈ U.powerset,(fiber k P).ncard := by
    rw [Set.ncard_eq_toFinset_card' S,card_eq_sum_card_fiberwise
      (f:=fun f => (periodicPts f).toFinset) (t:=U.powerset) (by intro f _;simp [U])]
    refine sum_congr rfl fun P _ => ?_
    rw [←Set.ncard_coe_finset]
    congr 1
    ext f
    have eq : (periodicPts f).toFinset = P ↔ periodicPts f = (P : Set (Fin (n+1))) := by
      rw [←Finset.coe_inj,Set.coe_toFinset]
    simp only [mem_coe,mem_filter,Set.mem_toFinset,eq,S,fiber,Set.mem_setOf_eq,and_comm]
  change n+1 ∣ S.ncard
  rw [hsum,sum_powerset]
  apply dvd_sum
  rintro (_|p) hp
  · have h0 : fiber (n:=n+1) k ∅ = ∅ := by
      ext f
      have h := periodicPts_nonempty f
      simp [fiber,h.ne_empty]
    simp [h0]
  · obtain ⟨P,hP⟩ := powersetCard_nonempty.mpr (Nat.le_of_lt_succ (mem_range.mp hp))
    have e := (mem_powersetCard.mp hP).2
    have c : ∀ Q ∈ U.powersetCard (p+1),(fiber k Q).ncard=(fiber k P).ncard :=
      fun Q hQ => same_size ((mem_powersetCard.mp hQ).2.trans e.symm)
    obtain ⟨C,hC⟩ := card_fiber (k:=k) P
    rw [sum_congr rfl c,sum_const,card_powersetCard,smul_eq_mul,hC,e,
      show U.card=n+1 by simp [U],←mul_assoc,mul_comm _ (Nat.factorial _),
      ←Nat.descFactorial_eq_factorial_mul_choose,Nat.succ_descFactorial_succ,mul_assoc]
    exact dvd_mul_right _ _
