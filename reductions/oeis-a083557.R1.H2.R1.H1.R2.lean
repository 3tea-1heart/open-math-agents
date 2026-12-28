import OMAReductions.R_oeis_a083557_R1_H2_R1

/-!
Separate recurrence from escape by taking minima of tails.
The minimum of the transient need not be the minimum of the cycle.
We use orbit_add from the original reduction of A083557.
-/

namespace OMA.R_oeis_a083557_R1_H2_R1_H1_R2
open OMA.S_oeis_a083557
open OMA.R_oeis_a083557_R1 (orbit_add)

private theorem later_prime (m t : ℕ) : (orbit m (t+1)).Prime := by
  let N := 3 * orbit m t + 2
  change (N.primeFactors.sup id).Prime
  have big : 2 ≤ N := by unfold N; omega
  have ne : N.primeFactors.Nonempty :=
    ⟨N.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd N, by omega⟩⟩
  have eq : N.primeFactors.sup id = N.primeFactors.max' ne := by
    apply le_antisymm
    · exact Finset.sup_le fun p h => Finset.le_max' _ _ h
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ ne)
  rw [eq]
  exact (Nat.mem_primeFactors.mp (Finset.max'_mem _ ne)).1

private theorem minimum (f : ℕ → ℕ) :
    ∃ t, ∀ j, f t ≤ f j := by
  classical
  have ex : ∃ v, ∃ i, f i = v := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec ex
  exact ⟨t,fun j => ht.le.trans (Nat.find_min' ex ⟨j,rfl⟩)⟩

private theorem escapes (f : ℕ → ℕ) (inj : Function.Injective f) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ j ≥ N, B ≤ f j := by
  intro B
  induction B with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hit : ∃ i, f i = B
    · obtain ⟨i,hi⟩ := hit
      refine ⟨N+i+1, ?_⟩
      intro j hj
      have lo := hN j (by omega)
      have ne : f j ≠ B := fun e => (show j ≠ i by omega) (inj (e.trans hi.symm))
      omega
    · refine ⟨N, ?_⟩
      intro j hj
      have lo := hN j hj
      have ne : f j ≠ B := fun e => hit ⟨j,e⟩
      omega

/-- No cycle whose least value is a prime at least 10000. -/
def H1 : Prop := ∀ p : ℕ, 10000 ≤ p → p.Prime →
  (∀ j, p ≤ orbit p j) → ∀ L : ℕ, 0 < L → orbit p L ≠ p

/-- No injective orbit escaping to infinity from a large prime minimum. -/
def H2 : Prop := ∀ p : ℕ, 10000 ≤ p → p.Prime →
  (∀ j, p ≤ orbit p j) → Function.Injective (orbit p) →
  (∀ B : ℕ, ∃ N : ℕ, ∀ j ≥ N, B ≤ orbit p j) → False

theorem main : H1 → H2 → OMA.R_oeis_a083557_R1_H2_R1.H1 := by
  intro cyc esc m hm _ _
  by_contra bad
  let f := fun i => orbit m (i+1)
  have prime (i : ℕ) : (f i).Prime := later_prime m i
  have bound (i : ℕ) : 10000 ≤ f i := by
    have h : ¬ f i < m := fun w => bad ⟨i+1,(prime i).pos,w⟩
    omega
  have shift (i j : ℕ) : orbit (f i) j = f (i+j) := by
    unfold f
    rw [← orbit_add,show i+1+j = i+j+1 by omega]
  have noRepeat (a b : ℕ) (lt : a < b) (e : f a = f b) : False := by
    obtain ⟨t,least⟩ := minimum (fun j => f (a+j))
    have bottom (j : ℕ) : f (a+t) ≤ orbit (f (a+t)) j := by
      rw [shift, Nat.add_assoc]
      exact least (t+j)
    apply cyc _ (bound (a+t)) (prime (a+t)) bottom (b-a) (by omega)
    rw [shift, show a+t+(b-a) = b+t by omega, ← shift b t, ← e, shift]
  have inj : Function.Injective f := by
    intro a b e
    rcases lt_trichotomy a b with lt | eq | gt
    · exact (noRepeat a b lt e).elim
    · exact eq
    · exact (noRepeat b a gt e.symm).elim
  obtain ⟨t,least⟩ := minimum f
  have one : Function.Injective (orbit (f t)) := by
    intro i j eq
    rw [shift,shift] at eq
    exact Nat.add_left_cancel (inj eq)
  refine esc _ (bound t) (prime t) ?_ one (escapes _ one)
  intro j
  rw [shift]
  exact least _

end OMA.R_oeis_a083557_R1_H2_R1_H1_R2
