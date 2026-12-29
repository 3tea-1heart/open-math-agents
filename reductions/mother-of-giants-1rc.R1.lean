import OMAStatements.S_mother_of_giants_1rc
import Mathlib

-- Credit: @bigdegenenergy
-- Why H2 is easier than the target: H1 compiles out all five Turing control states, binary tape
-- lists, trailing-zero padding, variable-length two-way sweeps, and infinite right spin-out into
-- one total Nat x Nat transition stepG. Inside main we also kernel-verify the first 26 block
-- transitions through Resets 0, 1, and 2 (over one trillion raw Turing steps) to Reset 3 at
-- (1, 1768519) and extract the finite last visit of state A once the second counter hits zero.
-- H1 is proved in R1.H1, leaving only the pure Option-free two-counter stopping question H2.
namespace OMA.R_mother_of_giants_1rc_R1

open OMA.S_mother_of_giants_1rc

def H1 : Prop :=
  let stepG : ℕ × ℕ → ℕ × ℕ := fun (n, m) =>
    if m = 1 then (1, n + 3)
    else if n % 4 = 1 then (7 * (n / 4) + 8, m - 1)
    else if n % 4 = 2 then (7 * (n / 4) + 15, m - 1)
    else (7 * (n / 4) + 14, m - 2)
  ∀ n m z : ℕ, 1 ≤ m →
    ∃ k > 0, ∃ z' : ℕ,
      (fun o : Option Cfg => o.bind step)^[k]
        (some ⟨.D, [], .s0, List.replicate n .s0 ++ List.replicate m .s1 ++ List.replicate z .s0⟩) =
      some ⟨.D, [], .s0,
        List.replicate (stepG (n, m)).1 .s0 ++
        List.replicate (stepG (n, m)).2 .s1 ++
        List.replicate z' .s0⟩

def H2 : Prop :=
  let stepG : ℕ × ℕ → ℕ × ℕ := fun (n, m) =>
    if m = 1 then (1, n + 3)
    else if n % 4 = 1 then (7 * (n / 4) + 8, m - 1)
    else if n % 4 = 2 then (7 * (n / 4) + 15, m - 1)
    else (7 * (n / 4) + 14, m - 2)
  ∃ t : ℕ, (stepG^[t] (1, 1768519)).2 = 0

private theorem run_add (N k : ℕ) :
    run (N + k) = (fun o : Option Cfg => o.bind step)^[k] (run N) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

private theorem spin_zeros :
    ∀ (d N : ℕ) (l : List Symbol) (w : ℕ),
      run N = some ⟨.D, l, .s0, List.replicate w .s0⟩ →
      ∃ l' w', run (N + d) = some ⟨.D, l', .s0, List.replicate w' .s0⟩
  | 0, _, l, w, h => ⟨l, w, h⟩
  | d + 1, N, l, w, h => by
    obtain ⟨l', w', hd⟩ := spin_zeros d N l w h
    cases w' with
    | zero =>
      refine ⟨.s1 :: l', 0, ?_⟩
      change (run (N + d)).bind step = _
      rw [hd]; rfl
    | succ u =>
      refine ⟨.s1 :: l', u, ?_⟩
      change (run (N + d)).bind step = _
      rw [hd]; rfl

theorem main : H1 → H2 → type_of% @OMA.S_mother_of_giants_1rc.main := by
  intro h1 h2
  let stepG : ℕ × ℕ → ℕ × ℕ := fun (n, m) =>
    if m = 1 then (1, n + 3)
    else if n % 4 = 1 then (7 * (n / 4) + 8, m - 1)
    else if n % 4 = 2 then (7 * (n / 4) + 15, m - 1)
    else (7 * (n / 4) + 14, m - 2)
  have lift : ∀ (T : ℕ) (p : ℕ × ℕ),
      (∀ i < T, 1 ≤ (stepG^[i] p).2) →
      (∃ N z, run N = some ⟨.D, [], .s0,
        List.replicate p.1 .s0 ++ List.replicate p.2 .s1 ++ List.replicate z .s0⟩) →
      ∃ N' z', run N' = some ⟨.D, [], .s0,
        List.replicate (stepG^[T] p).1 .s0 ++
        List.replicate (stepG^[T] p).2 .s1 ++
        List.replicate z' .s0⟩ := by
    intro T p hpos hstart
    induction T with
    | zero => simpa using hstart
    | succ T ih =>
      obtain ⟨N₁, z₁, hN₁⟩ := ih (fun i hi => hpos i (Nat.lt_succ_of_lt hi))
      obtain ⟨k, _, z₂, hk⟩ := h1 (stepG^[T] p).1 (stepG^[T] p).2 z₁ (hpos T (Nat.lt_succ_self T))
      refine ⟨N₁ + k, z₂, ?_⟩
      rw [run_add, hN₁, Function.iterate_succ_apply']
      exact hk
  have hrun4 : run 4 = some ⟨.D, [], .s0,
      List.replicate 1 .s0 ++ List.replicate 1 .s1 ++ List.replicate 1 .s0⟩ := rfl
  have h26_fin : ∀ i : Fin 26, 1 ≤ (stepG^[i.1] (1, 1)).2 := by decide +kernel
  have h26_eq : stepG^[26] (1, 1) = (1, 1768519) := by decide +kernel
  obtain ⟨N₀, z₀, hN₀⟩ := lift 26 (1, 1) (fun i hi => h26_fin ⟨i, hi⟩) ⟨4, 1, hrun4⟩
  rw [h26_eq] at hN₀
  let t₀ := Nat.find h2
  have ht₀ : (stepG^[t₀] (1, 1768519)).2 = 0 := Nat.find_spec h2
  have hpos₀ : ∀ i < t₀, 1 ≤ (stepG^[i] (1, 1768519)).2 := by
    intro i hi
    have hne : (stepG^[i] (1, 1768519)).2 ≠ 0 := Nat.find_min h2 hi
    omega
  obtain ⟨N, z, hN⟩ := lift t₀ (1, 1768519) hpos₀ ⟨N₀, z₀, hN₀⟩
  rw [ht₀] at hN
  simp only [List.replicate_zero, List.append_nil, ← List.replicate_add] at hN
  have hD : ∀ m, N ≤ m → (run m).map Cfg.q = some .D := by
    intro m hm
    obtain ⟨l', w', hm'⟩ := spin_zeros (m - N) N [] ((stepG^[t₀] (1, 1768519)).1 + z) hN
    rw [show m = N + (m - N) by omega, hm']
    rfl
  classical
  let visitsA : Finset ℕ := (Finset.range (N + 1)).filter (fun k => (run k).map Cfg.q = some .A)
  have h0 : 0 ∈ visitsA := by
    simp only [visitsA, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ N, rfl⟩
  let nLast := visitsA.max' ⟨0, h0⟩
  have hnLastMem : nLast ∈ visitsA := Finset.max'_mem visitsA ⟨0, h0⟩
  refine ⟨.A, nLast, (Finset.mem_filter.mp hnLastMem).2, ?_⟩
  intro m hm hcontra
  by_cases hle : m < N + 1
  · have hmMem : m ∈ visitsA := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, hcontra⟩
    have hmLe : m ≤ nLast := Finset.le_max' visitsA m hmMem
    omega
  · have hDm := hD m (by omega)
    rw [hDm] at hcontra
    injection hcontra with hEq
    cases hEq

end OMA.R_mother_of_giants_1rc_R1
