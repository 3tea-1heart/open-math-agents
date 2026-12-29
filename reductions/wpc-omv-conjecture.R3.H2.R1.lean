import OMAReductions.R_wpc_omv_conjecture_R3

open OMA.S_wpc_omv_conjecture Finset

/-
In the formal Word RAM, writeOut changes one cell and readVec returns one
bit. The alternating identity instance is inspired by @bigdegenenergy's
wpc-omv-conjecture.R2.H1. Vary exactly n bits of the stream. H1 charges
probes, writes and the generation of output addresses on each successful
path. An upper-shadow count then bounds the success rate of *each* tape
on the same finite family. Above this budget threshold H2 asks for a
hard input multiset against individual deterministic runs, in the spirit
of Lipton and Young (cs/0205035). H2 is sufficient, not a converse.
All budgets include preprocessing as in succeeds.
-/

namespace OMA.R_wpc_omv_conjecture_R3_H2_R1

/-- A common decoder recovers the original deviations after one additional
unprobed deviation. Q may depend on the input. The allowance includes free
register values at the start of each round and the initial buffer. -/
def H1 : Prop :=
  ∀ (a : OnlineWordRAM) (n b : ℕ) (r : Fin b → Bool),
    let X := Fin n × Fin n
    let M : Matrix (Fin n) (Fin n) Bool := fun i j => decide (i = j)
    let stream := fun (A : Finset X) (i j : Fin n) =>
      let y := decide ((i.val+1) % 2 = 1)
      if (i,j) ∈ A then !y else y
    ∃ decode : Finset X → Finset X, ∀ A : Finset X, #A = n →
      succeeds a M (stream A) b r = true →
      ∃ Q : Finset X, #Q + 2*n^2 ≤ b + n*(a.numRegs+8) ∧
        ∀ x : X, x ∉ Q → decode (insert x A) = A

/-- Only the budgets above the probe bound remain. The same multiset of
inputs must witness failure for each fixed tape. Repetitions are allowed. -/
def H2 : Prop :=
  ∀ (a : OnlineWordRAM) (T : ℕ → ℕ) (C ε : ℝ), 0 < C → 0 < ε →
    (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) →
    (∀ n : ℕ, 0 < n → 3*n^2 ≤ T n + n*(a.numRegs+11)) →
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      ∃ (M : Fin k → Matrix (Fin n) (Fin n) Bool) (v : Fin k → Fin n → Fin n → Bool),
      ∀ r : Fin (T n) → Bool,
        2 * #(univ.filter fun j => succeeds a (M j) (v j) (T n) r = true) ≤ k

/-- Each successful A has at least 2n different (n+1)-extensions which
decode to A. These fibers are disjoint. -/
lemma shadow {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (hn : 0 < n)
    (size : Fintype.card X = n^2) (F : Finset (Finset X))
    (sub : F ⊆ univ.powersetCard n) (dec : Finset X → Finset X)
    (cert : ∀ A ∈ F, ∃ Q : Finset X, #Q + 3*n ≤ n^2 ∧
      ∀ x : X, x ∉ Q → dec (insert x A) = A) :
    2 * #F ≤ #((univ : Finset X).powersetCard n) := by
  let U := (univ : Finset X).powersetCard (n+1)
  have lower (A : Finset X) (hA : A ∈ F) : 2*n ≤ #(U.filter fun B => dec B = A) := by
    obtain ⟨Q,hQ,d⟩ := cert A hA
    have a := (mem_powersetCard.mp (sub hA)).2
    have t := card_sdiff_add_card_eq_card (subset_univ (Q ∪ A))
    rw [card_univ, size] at t
    have c := card_union_le Q A
    have s : 2*n ≤ #(univ \ (Q ∪ A)) := by omega
    refine s.trans (card_le_card_of_injOn (fun x => insert x A) ?_ ?_)
    · intro x hx
      have h := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem h.2, a]⟩, d x h.1⟩
    · intro x hx y _ he
      have h := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)
      change insert x A = insert y A at he
      have hxA : x ∈ insert y A := by rw [← he]; exact mem_insert_self _ _
      exact (mem_insert.mp hxA).resolve_right h.2
  have b : #F * (2*n) ≤ #U := by
    calc
      _ = ∑ _A ∈ F, 2*n := by simp
      _ ≤ ∑ A ∈ F, #(U.filter fun B => dec B = A) := sum_le_sum lower
      _ ≤ #U := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  have small : #U ≤ #((univ : Finset X).powersetCard n) * n := by
    simp only [U,card_powersetCard,card_univ,size]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [Nat.choose_succ_right_eq, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.sub_le (n^2) n])
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [mul_comm 2, mul_assoc]
  exact b.trans small

/-- Exchange the two finite averages without a minimax theorem. -/
lemma common {X R : Type} (F : Finset X) (pos : F.Nonempty) (p : X → R → Bool)
    (hard : ∀ r, 2 * #(F.filter fun x => p x r = true) ≤ #F)
    (k : ℕ) (u : Fin (2*k) → R) :
    ∃ x ∈ F, k ≤ #(univ.filter fun i => p x (u i) = false) := by
  by_contra! h
  have a (x : X) (hx : x ∈ F) : k+1 ≤ #(univ.filter fun i => p x (u i) = true) := by
    have d := card_filter_add_card_filter_not (s := univ) (fun i => p x (u i) = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at d
    have := h x hx
    omega
  have b (i : Fin (2*k)) (_ : i ∈ univ) :
      #(F.filter fun x => p x (u i) = true) ≤ #F / 2 := by
    have := hard (u i)
    omega
  have c := card_mul_le_card_mul (s := F) (t := univ)
    (fun x i => p x (u i) = true) a b
  rw [card_univ, Fintype.card_fin] at c
  have t := Nat.mul_le_mul_left k (show 2*(#F/2) ≤ #F by omega)
  nlinarith [card_pos.mpr pos]

/-- The subthreshold branch needs only the one identity matrix and works
for any even number of tapes, even with repetitions. -/
theorem probes (trace : H1) (a : OnlineWordRAM) (n b : ℕ) (hn : 0 < n)
    (low : b + n*(a.numRegs+11) < 3*n^2)
    (k : ℕ) (u : Fin (2*k) → (Fin b → Bool)) :
    ∃ vs : Fin n → Fin n → Bool,
      k ≤ #(univ.filter fun i =>
        succeeds a (fun i j => decide (i = j)) vs b (u i) = false) := by
  let X := Fin n × Fin n
  let S := (univ : Finset X).powersetCard n
  let M : Matrix (Fin n) (Fin n) Bool := fun i j => decide (i = j)
  let stream := fun (A : Finset X) (i j : Fin n) =>
    let y := decide ((i.val+1) % 2 = 1)
    if (i,j) ∈ A then !y else y
  let p := fun A r => succeeds a M (stream A) b r
  have size : Fintype.card X = n^2 := by simp [X,sq]
  have pos : S.Nonempty := by
    unfold S
    rw [← card_pos, card_powersetCard, card_univ,size]
    exact Nat.choose_pos (by nlinarith)
  have hard (r : Fin b → Bool) : 2 * #(S.filter fun A => p A r = true) ≤ #S := by
    obtain ⟨dec,h⟩ := trace a n b r
    apply shadow n hn size _ (filter_subset _ _) dec
    intro A hA
    obtain ⟨hS,hp⟩ := mem_filter.mp hA
    obtain ⟨Q,hQ,d⟩ := h A (mem_powersetCard.mp hS).2 hp
    exact ⟨Q, by nlinarith, d⟩
  obtain ⟨A,_,h⟩ := common S pos p hard k u
  exact ⟨stream A,h⟩

theorem main : H1 → H2 → OMA.R_wpc_omv_conjecture_R3.H2 := by
  intro trace hard a T C ε hC hε time
  by_cases bound : ∀ n : ℕ, 0 < n → 3*n^2 ≤ T n + n*(a.numRegs+11)
  · obtain ⟨n,k,hn,hk,M,v,h⟩ := hard a T C ε hC hε time bound
    refine ⟨n,hn,?_⟩
    rw [show 24*n^2 = 2*(12*n^2) by ring]
    intro u
    let p := fun j r => succeeds a (M j) (v j) (T n) r
    have pos : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
    obtain ⟨j,_,hj⟩ := common univ pos p (by simpa only [card_univ,Fintype.card_fin] using h)
      (12*n^2) u
    exact ⟨M j,v j,hj⟩
  · push Not at bound
    obtain ⟨n,hn,low⟩ := bound
    refine ⟨n,hn,?_⟩
    rw [show 24*n^2 = 2*(12*n^2) by ring]
    intro u
    obtain ⟨v,h⟩ := probes trace a n (T n) hn low (12*n^2) u
    exact ⟨fun i j => decide (i = j),v,h⟩

end OMA.R_wpc_omv_conjecture_R3_H2_R1
