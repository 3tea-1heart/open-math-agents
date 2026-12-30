import OMAStatements.S_oeis_a363504
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice

open OMA.S_oeis_a363504 Set

def choices (a : ℕ → ℕ) (n : ℕ) := {m : ℕ | 0<m ∧ selectedPrime (a n) ∣ m ∧ ∀ i ≤ n, a i ≠ m}

noncomputable def build : ℕ → ℕ
  | 0 => 1
  | n+1 => sInf {m : ℕ | 0<m ∧ selectedPrime (build n) ∣ m ∧ ∀ i, ∀ _ : i ≤ n, build i ≠ m}
termination_by n => n
decreasing_by all_goals omega

theorem least (n) : IsLeast (choices build n) (build (n+1)) := by
  rw [build]
  refine ⟨Nat.sInf_mem ?_,fun _ u => Nat.sInf_le u⟩
  let m := (Finset.range (n+1)).sup build
  let q := selectedPrime (build n)
  have l : m < q*(m+1) := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (Nat.prime_nth_prime _).pos)
  refine ⟨q*(m+1),by omega,dvd_mul_right _ _,fun i h => ?_⟩
  have : build i ≤ m := Finset.le_sup (f:=build) (Finset.mem_range.mpr (by omega))
  omega

theorem first : selectedPrime 1 = 2 := by simp [selectedPrime,Nat.nth_prime_zero_eq_two]

theorem OMA.solution : type_of% @OMA.S_oeis_a363504.main := by
  classical
  constructor
  · refine ⟨build,by rw [build],?_,fun n => least (n+1)⟩
    have h := least 0
    have t : build 0 = 1 := by rw [build]
    have l := Nat.le_of_dvd h.1.1 h.1.2.1
    rw [t,first] at l
    exact le_antisymm (h.2 ⟨by decide,by rw [t,first],by simp [t]⟩) l
  rintro a ⟨z,o,h⟩
  have step (n) : IsLeast (choices a n) (a (n+1)) := by
    cases n with
    | succ n => exact h n
    | zero =>
      rw [show a (0+1)=2 from o]
      simp only [choices,z,first]
      exact ⟨⟨by decide,dvd_rfl,by simp [z]⟩,fun _ t => Nat.le_of_dvd t.1 t.2.1⟩
  have diff {i j} (l : i<j) : a i ≠ a j := by
    obtain _|j := j
    · omega
    exact (step j).1.2.2 i (by omega)
  have inj : Function.Injective a := fun i j e => le_antisymm
    (le_of_not_gt fun l => diff l e.symm) (le_of_not_gt fun l => diff l e)
  let p (n) := selectedPrime (a n)
  have prime (i) : (p i).Prime := Nat.prime_nth_prime _
  -- A recurring prime exhausts all its positive multiples.
  have full {q x : ℕ} (r : {i | p i=q}.Infinite) (l : 0<x) (d : q ∣ x) : x ∈ range a := by
    by_contra m
    apply r.image (inj.comp Nat.succ_injective).injOn
    refine (finite_Iic x).subset ?_
    rintro _ ⟨i,e,rfl⟩
    exact (step i).2 ⟨l,by rwa [show selectedPrime (a i)=q from e],fun j _ t => m ⟨j,t⟩⟩
  have seen (i) : p i ∈ range a := by
    by_contra m
    have t := step i
    exact m ⟨i+1,le_antisymm (t.2 ⟨(prime i).pos,dvd_rfl,fun j _ e => m ⟨j,e⟩⟩)
      (Nat.le_of_dvd t.1.1 t.1.2.1)⟩
  -- If 2 stopped, only finitely many primes could occur. A recurring
  -- prime among them would force all its powers, giving arbitrarily large selectors.
  have two : {i | p i=2}.Infinite := by
    intro f
    have b : (range p).Finite := by
      apply (f.image a).subset
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,e⟩ := seen i
      exact ⟨j,show selectedPrime (a j)=2 by
        simp [e,selectedPrime,Nat.primeFactorsList_prime (prime i),Nat.nth_prime_zero_eq_two],e⟩
    let _ := b.fintype
    obtain ⟨⟨q,i,rfl⟩,u⟩ := Finite.exists_infinite_fiber (fun j => (⟨p j,j,rfl⟩ : range p))
    have r : {j | p j=p i}.Infinite := (infinite_coe_iff.mp u).mono fun j e =>
      congrArg Subtype.val (show (⟨p j,j,rfl⟩ : range p)=⟨p i,i,rfl⟩ from e)
    obtain ⟨B,H⟩ := b.bddAbove
    obtain ⟨k,e⟩ := full r (pow_pos (prime i).pos (B+1)) (dvd_pow_self _ (by omega))
    have t : selectedPrime (a k) ≤ B := H (mem_range_self k)
    rw [e,selectedPrime,(prime i).primeFactorsList_pow,List.length_replicate] at t
    have := Nat.add_two_le_nth_prime (B+1-1)
    omega
  have all (t : ℕ) : {i | p i=Nat.nth Nat.Prime t}.Infinite := by
    obtain _|k := t
    · simpa [Nat.nth_prime_zero_eq_two] using two
    intro f
    obtain ⟨B,H⟩ := (f.image a).bddAbove
    obtain ⟨r,l,pr⟩ := Nat.exists_infinite_primes (B+1)
    obtain ⟨i,e⟩ := full two (Nat.mul_pos (pow_pos (by decide : 0<2) (k+1)) pr.pos)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    have t := (Nat.perm_primeFactorsList_mul (pow_ne_zero (k+1) (by decide : (2:ℕ)≠0)) pr.ne_zero).length_eq
    simp only [List.length_append,Nat.prime_two.primeFactorsList_pow,List.length_replicate,
      Nat.primeFactorsList_prime pr,List.length_singleton] at t
    have u : p i = Nat.nth Nat.Prime (k+1) := by simp [p,selectedPrime,e,t]
    have := H (show a i ∈ a '' {j | p j=Nat.nth Nat.Prime (k+1)} from ⟨i,u,rfl⟩)
    have := Nat.le_mul_of_pos_left r (pow_pos (by decide : 0<2) (k+1))
    omega
  refine ⟨inj,Set.ext fun x => ⟨?_,fun l => ?_⟩⟩
  · rintro ⟨_|i,rfl⟩
    · exact z.symm ▸ Nat.zero_lt_one
    exact (step i).1.1
  by_cases u : x=1
  · exact ⟨0,z.trans u.symm⟩
  obtain ⟨q,pq,d⟩ := Nat.exists_prime_and_dvd u
  exact full (all (Nat.count Nat.Prime q)) l (by rwa [Nat.nth_count pq])
