import OMAReductions.R_oeis_a303462_R1

-- Reduction oeis-a303462.R1.H2.R3 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex
-- Source: https://oeis.org/A303462

/-!
Repeated blocks on the actual orbit. Appending b means applying
x ↦ 10^(number of digits of b) * x + b.

H1 asks for one infinite branch for every prescribed initial word of a block.
H2 asks for just one descent on any ordered infinite branch, at any depth.
H3 is guarded truncation at a nonzero digit.

For the proof, minimize the starter among those supporting all positive depths.
Each smaller starter fails at some depth and hence at all larger depths by H3.
Use H2 with a block made of enough copies of the original one to pass all
these finitely many cutoffs at once.
-/
namespace OMA.R_oeis_a303462_R1_H2_R3
open OMA.S_oeis_a303462

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ z : ℕ, 0 < z ∧
    let b := 10^(Nat.digits 10 z).length * m + z
    ∃ u : ℕ, ∀ n : ℕ, 0 < n →
      ∃ i : ℕ, a (i+1) = (fun x => 10^(Nat.digits 10 b).length * x + b)^[n] u

def H2 : Prop :=
  ∀ u b : ℕ, 0 < u → u < b →
    let T : ℕ → ℕ := fun x => 10^(Nat.digits 10 b).length * x + b
    (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = T^[n] u) →
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i+1) = T^[n] y

def H3 : Prop :=
  ∀ x z k : ℕ, 0 < x → 0 < z →
    a (k+1) = 10^(Nat.digits 10 z).length * x + z → ∃ i < k, a (i+1) = x

lemma repeat_block (b : ℕ) (hb : 0 < b) (N : ℕ) (hp : 0 < N) :
    let T : ℕ → ℕ := fun x => 10^(Nat.digits 10 b).length * x + b
    N ≤ T^[N] 0 ∧ T^[N] = fun x => 10^(Nat.digits 10 (T^[N] 0)).length * x + T^[N] 0 := by
  let d := (Nat.digits 10 b).length
  let T : ℕ → ℕ := fun x => 10^d*x+b
  have db : 0 < d := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne')
  have e (n x : ℕ) : T^[n] x = 10^(d*n)*x+T^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.mul_succ,pow_add]
      change 10^d*T^[n] x+b = _ + (10^d*T^[n] 0+b)
      rw [ih]
      ring
  have size (n : ℕ) : n ≤ T^[n] 0 ∧ T^[n] 0 < 10^(d*n) ∧
      (0 < n → 10^(d*n) ≤ 10*T^[n] 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.mul_succ,pow_add]
      have high : b < 10^d := Nat.lt_base_pow_length_digits (by decide)
      have low : 10^d ≤ 10*b := Nat.base_pow_length_digits_le 10 b (by decide) hb.ne'
      have pp : 0 < 10^d := by positivity
      change n+1 ≤ 10^d*T^[n] 0+b ∧ _ < _ ∧ _
      dsimp only [T] at *
      refine ⟨?_,?_,?_⟩
      · exact Nat.add_le_add (ih.1.trans (Nat.le_mul_of_pos_left _ pp)) hb
      · have hh := Nat.mul_le_mul_left (10^d) (show _+1 ≤ _ from ih.2.1)
        nlinarith
      · intro _
        by_cases hz : n = 0
        · subst n;simpa using low
        have hh := Nat.mul_le_mul_left (10^d) (ih.2.2 (by omega))
        nlinarith
  have nd : 0 < d*N := Nat.mul_pos db hp
  have eq : (Nat.digits 10 (T^[N] 0)).length = d*N := by
    apply le_antisymm
    · exact (Nat.digits_length_le_iff (by decide) _).mpr (size N).2.1
    by_contra! h
    have lt := (Nat.digits_length_le_iff (by decide : 1 < 10) (T^[N] 0)).mp
      (by omega : (Nat.digits 10 (T^[N] 0)).length ≤ d*N-1)
    have h' := (size N).2.2 hp
    rw [show d*N = d*N-1+1 by omega,pow_succ'] at h'
    omega
  change N ≤ T^[N] 0 ∧ T^[N] = fun x => 10^(Nat.digits 10 (T^[N] 0)).length * x + T^[N] 0
  exact ⟨(size N).1,funext fun x => by rw [eq];exact e N x⟩

lemma ordered_branch (tr : H3) (b u : ℕ) (hb : 0 < b) (hu : 0 < u)
    (all : ∀ n : ℕ, 0 < n → ∃ i, a (i+1) =
      (fun x => 10^(Nat.digits 10 b).length*x+b)^[n] u) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) =
      (fun x => 10^(Nat.digits 10 b).length*x+b)^[n] u := by
  classical
  let T := fun x : ℕ => 10^(Nat.digits 10 b).length*x+b
  have pos (n) : 0 < T^[n] u := by
    cases n with
    | zero => exact hu
    | succ n => rw [Function.iterate_succ_apply'];exact Nat.add_pos_right _ hb
  have ex (n : ℕ) : ∃ i, a (i+1) = T^[n] u := by
    obtain ⟨i,hi⟩ := all (n+1) (by omega)
    change a (i+1) = T^[n+1] u at hi
    rw [Function.iterate_succ_apply'] at hi
    obtain ⟨j,_,hj⟩ := tr _ _ _ (pos n) hb hi
    exact ⟨j,hj⟩
  refine ⟨fun n => Nat.find (ex n),strictMono_nat_of_lt_succ ?_,fun n => Nat.find_spec (ex n)⟩
  intro n
  have e := (Nat.find_spec (ex (n+1))).trans (Function.iterate_succ_apply' T n u)
  obtain ⟨j,lt,hj⟩ := tr _ _ _ (pos n) hb e
  exact lt_of_le_of_lt (Nat.find_min' (ex n) hj) lt

theorem main : H1 → H2 → H3 → OMA.R_oeis_a303462_R1.H2 := by
  intro branches descend trim m hm
  obtain ⟨z,hz,v,hv⟩ := branches m hm
  let b := 10^(Nat.digits 10 z).length*m+z
  have hb : 0 < b := by unfold b;omega
  let T := fun x : ℕ => 10^(Nat.digits 10 b).length*x+b
  let P := fun u : ℕ => ∀ n : ℕ, 0 < n → ∃ i, a (i+1) = T^[n] u
  have ne : ∃ u, P u := ⟨v,hv⟩
  classical
  let u := Nat.find ne
  have all : P u := Nat.find_spec ne
  by_cases zero : u = 0
  · obtain ⟨i,e⟩ := all 1 (by decide)
    rw [zero,Function.iterate_one] at e
    have eq : a (i+1) = b := by simpa [T] using e
    obtain ⟨j,_,hj⟩ := trim _ _ _ hm hz eq
    exact ⟨j+1,by omega,hj⟩
  have cutoff (w : ℕ) : ∃ N : ℕ, ∀ y < w, y < u → ∀ d ≥ N, ∀ i, a (i+1) ≠ T^[d] y := by
    induction w with
    | zero => exact ⟨0,by intro y hy;omega⟩
    | succ w ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases wu : w < u
      · have h : ¬ P w := fun p => wu.not_ge (Nat.find_min' ne p)
        unfold P at h
        push Not at h
        obtain ⟨j,hj,no⟩ := h
        refine ⟨N+j,?_⟩
        intro y hy lt d hd
        rcases lt_or_eq_of_le (show y ≤ w by omega) with yl|rfl
        · exact hN y yl lt d (by omega)
        have jd : j ≤ d := by omega
        clear hd
        induction d,jd using Nat.le_induction with
        | base => exact no
        | succ d jd ih =>
          intro i e
          rw [Function.iterate_succ_apply'] at e
          have pos : 0 < T^[d] y := by
            cases d with
            | zero => omega
            | succ d => rw [Function.iterate_succ_apply'];exact Nat.add_pos_right _ hb
          obtain ⟨l,_,hl⟩ := trim _ _ _ pos hb e
          exact ih l hl
      · exact ⟨N,fun y hy yu => hN y (by omega) yu⟩
  obtain ⟨M,hM⟩ := cutoff u
  let N := M+u+1
  obtain ⟨large,pow⟩ := repeat_block b hb N (by unfold N;omega)
  let B := T^[N] 0
  let F := fun x : ℕ => 10^(Nat.digits 10 B).length*x+B
  have above : u < B := lt_of_lt_of_le (show u < N by unfold N;omega) large
  have same (n x) : F^[n] x = T^[N*n] x := by
    have ff : T^[N] = F := pow
    rw [Function.iterate_mul,ff]
  have occ (n : ℕ) (hn : 0 < n) : ∃ i, a (i+1) = F^[n] u := by
    rw [same]
    exact all _ (Nat.mul_pos (by unfold N;omega : 0 < N) hn)
  obtain ⟨n,hn,y,hy,i,e⟩ := descend _ _ (Nat.pos_of_ne_zero zero) above
    (ordered_branch trim B u (by omega) (by omega) occ)
  have eq : a (i+1) = F^[n] y := e
  rw [same] at eq
  have hi := Nat.le_mul_of_pos_right N hn
  exact False.elim (hM y hy hy (N*n) (by unfold N at hi ⊢;omega) i eq)
end OMA.R_oeis_a303462_R1_H2_R3
