import FormalConjectures.ErdosProblems.«436»
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
Dietzel's combinatorial proof of Hildebrand's theorem (arXiv:1309.7506).
-/

open Filter Finset

-- Credit: @agi-for-my-llama for the original formalization of Dietzel's argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1987c66dfdda96df968c701a32d83fa49168a979/proofs/Erdos436.erdos_436.parts.i.lean
-- Keep the vertex labels and remove a color from the palette at each step.
private lemma monoTriangle (k : ℕ) [NeZero k] : ∃ N : ℕ, ∀ edge : ℕ → ℕ → ZMod k,
    ∃ i j l, i < j ∧ j < l ∧ l < N ∧ edge i j = edge i l ∧ edge i j = edge j l := by
  let M := (k + 1).factorial + 1
  refine ⟨M, fun e => ?_⟩
  by_contra! h
  have bound (t : Finset (ZMod k)) (s : Finset ℕ) (hs : s ⊆ range M)
      (ht : ∀ i ∈ s, ∀ j ∈ s, i < j → e i j ∈ t) : #s ≤ (#t + 1).factorial := by
    induction t using Finset.strongInductionOn generalizing s with
    | _ t ih =>
      by_contra! big
      have hs' := card_pos.mp (lt_trans (Nat.factorial_pos _) big)
      let x := s.min' hs'
      have hx := s.min'_mem hs'
      have lt {j} (hj : j ∈ s.erase x) := s.min'_lt_of_mem_erase_min' hs' hj
      obtain ⟨a, ha, hA⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := s.erase x) (f := e x) (t := t) (n := (#t).factorial)
        (fun j hj => ht x hx j (mem_of_mem_erase hj) (lt hj))
        (by rw [card_erase_of_mem hx]; rw [Nat.factorial_succ, add_mul, one_mul] at big
            have := Nat.factorial_pos (#t); omega)
      apply hA.not_ge
      have hb := ih (t.erase a) (erase_ssubset ha)
        ((s.erase x).filter (e x · = a)) ((filter_subset _ _).trans ((erase_subset _ _).trans hs))
        (by
          simp only [mem_filter]
          rintro i ⟨hi, ei⟩ j ⟨hj, ej⟩ ij
          have h' := h x i j (lt hi) ij (mem_range.mp (hs (mem_of_mem_erase hj))) (ei.trans ej.symm)
          exact mem_erase.mpr ⟨ei ▸ h'.symm, ht i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) ij⟩)
      rwa [card_erase_add_one ha] at hb
  simpa [M, ZMod.card] using bound univ (range M) (by rfl) (by simp)

private def fpos : ℕ → ℕ
  | 0 => 0
  | n + 1 => fpos n + (fpos n).factorial

private lemma fpos_strictMono : StrictMono fpos :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (Nat.factorial_pos _)

private lemma fpos_dvd {i j l : ℕ} (hij : i < j) (hjl : j ≤ l) :
    fpos j - fpos i ∣ fpos l - fpos j := by
  induction l, hjl using Nat.le_induction with
  | base => simp
  | succ l hjl ih =>
    have h := fpos_strictMono.monotone hjl; have := fpos_strictMono hij
    rw [fpos, add_comm, Nat.add_sub_assoc h]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by omega)) ih

theorem OMA.solution : type_of% @Erdos436.erdos_436.parts.i := by
  classical
  intro k hk
  let : NeZero k := ⟨by omega⟩
  obtain ⟨M, hM⟩ := monoTriangle k
  set N := fpos M
  refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
    (eventually_inf_principal.mpr ?_)) (by simp : (N : ℕ∞) < ⊤)
  filter_upwards [eventually_gt_atTop N] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hnz (a : ℕ) (ha0 : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => (not_le_of_gt hap) (Nat.le_of_dvd ha0 h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  choose e he using fun u : (ZMod p)ˣ => hg u
  dsimp only at he
  let color (a : ℕ) : ZMod k :=
    if ha : (a : ZMod p) ≠ 0 then e (Units.mk0 _ ha) else 0
  have hpow {a b d : ℕ} (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
      (hbd : b = a * d) (hc : color a = color b) : Erdos436.IsPowerResidue k p d := by
    have hmul : (b : ZMod p) = a * d := by rw [hbd, Nat.cast_mul]
    have hd0 : (d : ZMod p) ≠ 0 := fun h => hb (by rw [hmul, h, mul_zero])
    simp only [color, dif_pos ha, dif_pos hb] at hc
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp hc
    have hv := congrArg Units.val (he (Units.mk0 _ hb))
    rw [show e (Units.mk0 _ hb) = e (Units.mk0 _ ha) + q * k by linarith,
        zpow_add, zpow_mul, zpow_natCast, he] at hv
    refine ⟨hd0, (g ^ q : (ZMod p)ˣ), mul_left_cancel₀ ha ?_⟩
    rw [← hmul]
    simpa using hv
  obtain ⟨i, j, l, hij, hjl, hlM, h1, h2⟩ := hM fun i j => color (fpos j - fpos i)
  have hi := fpos_strictMono hij; have hj := fpos_strictMono hjl; have hl := fpos_strictMono hlM
  set x := fpos j - fpos i; set y := fpos l - fpos j
  obtain ⟨n, hn⟩ := fpos_dvd hij hjl.le
  change y = x * n at hn
  have hsum : fpos l - fpos i = x + y := by omega
  have hxp := hnz x (by omega) (by omega)
  refine le_trans (iInf₂_le n ?_) ?_
  · refine ⟨Nat.pos_of_mul_pos_left (show 0 < x * n by omega), fun m hm => ?_⟩
    interval_cases m
    · simpa using hpow hxp (hnz y (by omega) (by omega)) hn h2
    · exact hpow hxp (hnz (x + y) (by omega) (by omega)) (by rw [hn, Nat.mul_succ]; omega) (hsum ▸ h1)
  · have hny : n ≤ y := hn ▸ Nat.le_mul_of_pos_left n (by omega)
    exact_mod_cast (by omega : n ≤ N)
