import OMAStatements.S_oeis_a235877
open Finset

-- Problem: A235877: Number of (n+1) X (1+1) 0..2 arrays with the minimum plus the upper median equal to the lower median plus the maximum in every 2 X 2 subblock.
-- Upstream: formal-conjectures statements/oeis-a235877.lean:0 (declaration OMA.S_oeis_a235877.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace P235877
open OMA.S_oeis_a235877

abbrev R := Fin 2 → ℕ
def S : Finset R := Fintype.piFinset fun _ => range 3
def box (m : ℕ) := Fintype.piFinset fun _ : Fin m => S
def ok (r s : R) : Prop :=
  smin (r 0) (r 1) (s 0) (s 1) + umed (r 0) (r 1) (s 0) (s 1) =
  lmed (r 0) (r 1) (s 0) (s 1) + smax (r 0) (r 1) (s 0) (s 1)
instance : DecidableRel ok := fun _ _ => by unfold ok; infer_instance

def degree (r : R) := if r 0 = r 1 then 3 else 2
lemma reg : ∀ r ∈ S, (S.filter (ok r)).card = degree r ∧
    ∀ s ∈ S.filter (ok r), degree s = degree r := by decide +kernel

lemma splitRows (n : ℕ) (F : (Fin (n+1) → R) → ℕ) :
    ∑ x ∈ box (n+1), F x = ∑ r ∈ S, ∑ f ∈ box n, F (Fin.cons r f) := by
  rw [← sum_product']
  symm
  apply sum_nbij' (fun p : R × (Fin n → R) => (Fin.cons p.1 p.2 : Fin (n+1) → R))
    (fun x => (x 0,Fin.tail x))
  · rintro ⟨a,f⟩ h
    simpa [box,Fin.forall_fin_succ] using h
  · intro x h
    simp only [box,Fintype.mem_piFinset] at h
    exact mem_product.mpr ⟨h 0,Fintype.mem_piFinset.mpr (fun i => h i.succ)⟩
  · rintro ⟨a,f⟩ h; simp
  · intro x _; simp
  · intro p _; rfl

def W (n : ℕ) (r : R) := ∑ f ∈ box n,
  if ∀ i : Fin n, ok ((Fin.cons r f : Fin (n+1) → R) i.castSucc)
    ((Fin.cons r f : Fin (n+1) → R) i.succ) then 1 else 0

lemma ways (n : ℕ) (r : R) (hr : r ∈ S) : W n r = degree r ^ n := by
  induction n generalizing r with
  | zero => simp [W,box]
  | succ n ih =>
    rw [W,splitRows]
    have h : (∑ _s ∈ S.filter (ok r), degree r ^ n) = degree r ^ (n+1) := by
      rw [sum_const,smul_eq_mul,(reg r hr).1,pow_succ',Nat.mul_comm]
    rw [← h,sum_filter]
    refine sum_congr rfl fun s hs => ?_
    simp only [Fin.forall_fin_succ,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_zero,Fin.cons_succ]
    by_cases b : ok r s
    · rw [← (reg r hr).2 s (mem_filter.mpr ⟨hs,b⟩),← ih s hs]
      simp [b,W]
    · simp [b]

lemma ha (n : ℕ) : a n = 3 * (2 ^ (1+n) + 3 ^ n) := by
  rw [a,card_filter]
  change (∑ x ∈ box (n+1), if ∀ i : Fin n, ok (x i.castSucc) (x i.succ) then 1 else 0) = _
  rw [splitRows]
  change (∑ r ∈ S, W n r) = _
  rw [sum_congr rfl (ways n),← sum_filter_add_sum_filter_not S (fun r => r 0 = r 1)]
  have z : (S.filter fun r => r 0 = r 1).card = 3 ∧
      (S.filter fun r => ¬ r 0 = r 1).card = 6 := by decide +kernel
  simp only [degree,ite_pow]
  rw [sum_congr rfl (g := fun _ => 3^n) (fun r hr => if_pos (mem_filter.mp hr).2),
    sum_congr rfl (g := fun _ => 2^n) (fun r hr => if_neg (mem_filter.mp hr).2)]
  simp [z,pow_add]
  ring

end P235877

open PowerSeries OMA.S_oeis_a235877 P235877 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235877.main := by
  refine ⟨?_, fun n _ => ha n⟩
  ring_nf
  ext (_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,ha,pow_add] <;> norm_num
  ring
