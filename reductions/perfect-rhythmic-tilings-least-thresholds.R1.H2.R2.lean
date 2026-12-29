import OMAReductions.R_perfect_rhythmic_tilings_least_thresholds_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

-- Reduction perfect-rhythmic-tilings-least-thresholds.R1.H2.R2 of step perfect-rhythmic-tilings-least-thresholds.R1.H2
-- Credit: @flash631
-- A finite certificate for the entire quadruplet tail.
-- Choose a cutoff B and a period P. Below B only a finite interval
-- needs to be checked. At and above B there is one sample per residue.
--
-- Each sample has s individual rows and r families of T rows each.
-- A fixed row can move linearly with T. In a family indexed by k < T
-- the start is A*T + B₀ + V*k and the gap is D*T + E + W*k.
-- The j-th term thus moves with speed V + j*W as k varies.
-- All speeds, including W for gaps, must divide the same positive L.
-- Families, speeds and increments may differ between samples.
--
-- H1 is a general extrapolation lemma for integer arrays. To prove it,
-- fold each cell of width t+L onto a cell of width t, measuring cells
-- from O. A remainder x < t is unchanged. A remainder x ≥ t becomes
-- x-L. All permitted offsets are below t-L relative to O. Comparisons
-- with affine endpoints and congruences modulo each speed survive.
-- A collision at the larger size would pull back to one at the smaller
-- size, or involve two indices on one nonconstant progression.
--
-- H2 asks only for finite data. Test the positions and the gaps at T
-- itself. The proof uses H1 twice, on four position columns and on one
-- gap column. Since r*L divides P, the samples cover every order ≥ B.
-- The existence of successful samples is open. This is a sufficient
-- test, and it need not capture every possible tiling.
--
-- The triplet construction by @s-d-h illustrates affine families with
-- separate boundary rows. This proof uses no triplet theorem or code.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d6c19447eb81f69f476c1fcc7467483b5c4ef18c/proofs/perfect-rhythmic-tilings-least-thresholds.R1.H1.lean
-- Related attempts for quadruplets include #3216795 by @bobjones523.
-- Source: https://lefttosolve.com/p/perfect-rhythmic-tilings-least-thresholds.R1.H2 (via LTS Wiki)

namespace OMA.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R2
open OMA.S_perfect_rhythmic_tilings_least_thresholds
open OMA.R_perfect_rhythmic_tilings_least_thresholds_R1 (mem_prog)

-- Extend the bounded, injective array from T to T + L*q.
def H1 : Prop :=
  ∀ (s r T L m : ℕ) (O : ℤ),
    0 < L → L < T → O ≤ 0 → 4 * (s : ℤ) + L < O + T →
    ∀ F : (t : ℕ) → Fin s ⊕ (Fin r × Fin t) → Fin m → ℤ,
    (∀ i j, ∃ a b : ℤ, O ≤ b ∧ b + L < O + T ∧
      ∀ t : ℕ, F t (.inl i) j = a * t + b) →
    (∀ i j, ∃ a b v : ℤ, O ≤ b ∧ b + L < O + T ∧ v ∣ (L : ℤ) ∧
      ∀ (t : ℕ) (k : Fin t), F t (.inr (i,k)) j = a * t + b + v * (k.val : ℤ)) →
    (∀ i j, 1 ≤ F T i j ∧ F T i j ≤ 4 * ((s : ℤ) + r * T)) →
    (∀ i k j l, F T i j = F T k l → i = k ∧ j = l) →
    ∀ q : ℕ, let u := T + L * q;
             (∀ i j, 1 ≤ F u i j ∧ F u i j ≤ 4 * ((s : ℤ) + r * u)) ∧
             (∀ i k j l, F u i j = F u k l → i = k ∧ j = l)

-- A finite list of samples and the initial orders below B.
def H2 : Prop :=
  ∃ B P : ℕ, 0 < P ∧
    (∀ n : ℕ, 26 ≤ n → n < B → HasPerfectRhythmicTiling 4 n) ∧
    ∀ u : Fin P,
    ∃ (s r T L : ℕ) (O : ℤ)
      (A B₀ D E : Fin s ⊕ Fin r → ℤ) (V W : Fin r → ℤ),
      B + u.val = s + r*T ∧ r*L ∣ P ∧
      0 < L ∧ L < T ∧ O ≤ 0 ∧ 4 * (s : ℤ) + L < O + T ∧
      (∀ i, O ≤ E i ∧ E i + L < O + T) ∧
      (∀ i (j : Fin 4), O ≤ B₀ i + (j.val : ℤ) * E i ∧
        B₀ i + (j.val : ℤ) * E i + L < O + T) ∧
      (∀ i, W i ∣ (L : ℤ)) ∧
      (∀ i (j : Fin 4), V i + (j.val : ℤ) * W i ∣ (L : ℤ)) ∧
      let a : Fin s ⊕ (Fin r × Fin T) → ℤ := Sum.elim
        (fun i => A (.inl i) * T + B₀ (.inl i))
        (fun p => A (.inr p.1) * T + B₀ (.inr p.1) + V p.1 * (p.2.val : ℤ))
      let d : Fin s ⊕ (Fin r × Fin T) → ℤ := Sum.elim
        (fun i => D (.inl i) * T + E (.inl i))
        (fun p => D (.inr p.1) * T + E (.inr p.1) + W p.1 * (p.2.val : ℤ))
      let pos := fun i (j : Fin 4) => a i + (j.val : ℤ) * d i
      (∀ i, 1 ≤ d i ∧ d i ≤ 4 * ((s : ℤ) + r * T)) ∧ Function.Injective d ∧
      (∀ i j, 1 ≤ pos i j ∧ pos i j ≤ 4 * ((s : ℤ) + r * T)) ∧
      (∀ i k j l, pos i j = pos k l → i = k ∧ j = l)

-- There are exactly 4*(s+r*T) entries. Injectivity and the bounds
-- identify their image with the whole interval.
theorem checked_rows (s r T : ℕ)
    (a d : Fin s ⊕ (Fin r × Fin T) → ℤ)
    (pos : ∀ i, 0 < d i)
    (dist : Function.Injective d)
    (bd : ∀ i (j : Fin 4), 1 ≤ a i + (j.val : ℤ) * d i ∧
       a i + (j.val : ℤ) * d i ≤ 4 * ((s : ℤ) + r * T))
    (inj : ∀ i k (j l : Fin 4),
       a i + (j.val : ℤ) * d i = a k + (l.val : ℤ) * d k → i = k ∧ j = l) :
    HasPerfectRhythmicTiling 4 (s+r*T) := by
  let e : Fin (s+r*T) ≃ Fin s ⊕ (Fin r × Fin T) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])
  let A := fun i => (a (e i)).toNat
  let D := fun i => (d (e i)).toNat
  let f := fun p : Fin (s+r*T) × Fin 4 => A p.1 + p.2.val * D p.1
  have hf (i : Fin (s+r*T)) (j : Fin 4) :
      (f (i,j) : ℤ) = a (e i) + (j.val : ℤ) * d (e i) := by
    have ha : 1 ≤ a (e i) := by simpa using (bd (e i) 0).1
    simp only [f, A, D, Int.natCast_add, Int.natCast_mul,
      Int.toNat_of_nonneg (show 0 ≤ a (e i) by omega), Int.toNat_of_nonneg (pos (e i)).le]
  have hinj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have heq : (f (i,j) : ℤ) = (f (k,l) : ℤ) := congrArg Nat.cast h
    rw [hf, hf] at heq
    obtain ⟨hi,hj⟩ := inj _ _ _ _ heq
    exact Prod.ext (e.injective hi) hj
  refine ⟨A, D, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := pos (e i)
    unfold D
    omega
  · intro i k h
    apply e.injective
    apply dist
    have hi := pos (e i)
    have hk := pos (e k)
    unfold D at h
    omega
  · intro i k hik
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,hxj⟩ := mem_prog.mp hx
    obtain ⟨l,hl,hyl⟩ := mem_prog.mp hy
    have eq : (i, (⟨j,hj⟩ : Fin 4)) = (k, ⟨l,hl⟩) := hinj (hxj.trans hyl.symm)
    exact hik (congrArg Prod.fst eq)
  · trans Finset.univ.image f
    · ext x
      constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j,hj,h⟩ := mem_prog.mp hi
        exact Finset.mem_image.mpr ⟨(i, ⟨j,hj⟩), Finset.mem_univ _, h⟩
      · intro hx
        obtain ⟨⟨i,j⟩, -, h⟩ := Finset.mem_image.mp hx
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_prog.mpr ⟨j.val, j.isLt, h⟩⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨⟨i,j⟩, -, rfl⟩ := Finset.mem_image.mp hx
        apply Finset.mem_Icc.mpr
        have hb := bd (e i) j
        rw [← hf] at hb
        exact_mod_cast hb
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod]
        simp [Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.H2 := by
  intro extend cert n hn
  obtain ⟨B, P, hP, base, samples⟩ := cert
  by_cases small : n < B
  · exact base n hn small
  obtain ⟨s, r, T, L, O, A, B₀, D, E, V, W, hsize, hdiv, hL, hTL, hlo, hhi,
      hE, hB, hW, hV, db, di, pb, pi⟩ := samples ⟨(n - B) % P, Nat.mod_lt _ hP⟩
  obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left hdiv ((n - B) / P)
  have size : n = s + r * (T + L * q) := by
    calc
      n = B + (n - B) := (Nat.add_sub_of_le (le_of_not_gt small)).symm
      _ = B + (n - B) % P + P * ((n - B) / P) := by
        rw [Nat.add_assoc, Nat.mod_add_div]
      _ = s + r * T + r * L * q := congrArg₂ Nat.add hsize hq
      _ = s + r * (T + L * q) := by ring
  let a (t : ℕ) : Fin s ⊕ (Fin r × Fin t) → ℤ := Sum.elim
    (fun i => A (.inl i) * t + B₀ (.inl i))
    (fun p => A (.inr p.1) * t + B₀ (.inr p.1) + V p.1 * (p.2.val : ℤ))
  let d (t : ℕ) : Fin s ⊕ (Fin r × Fin t) → ℤ := Sum.elim
    (fun i => D (.inl i) * t + E (.inl i))
    (fun p => D (.inr p.1) * t + E (.inr p.1) + W p.1 * (p.2.val : ℤ))
  let pos := fun t i (j : Fin 4) => a t i + (j.val : ℤ) * d t i
  have hd := extend s r T L 1 O hL hTL hlo hhi (fun t i _ => d t i)
    (fun i _ => ⟨D (.inl i), E (.inl i), (hE _).1, (hE _).2, fun _ => rfl⟩)
    (fun i _ => ⟨D (.inr i), E (.inr i), W i, (hE _).1, (hE _).2, hW i, fun _ _ => rfl⟩)
    (fun i _ => db i) (fun _ _ j l h => ⟨di h, Subsingleton.elim j l⟩) q
  have hp := extend s r T L 4 O hL hTL hlo hhi pos
    (by
      intro i j
      refine ⟨A (.inl i) + (j.val : ℤ) * D (.inl i), _, (hB (.inl i) j).1,
        (hB (.inl i) j).2, ?_⟩
      intro t
      dsimp [pos, a, d, Sum.elim]
      ring)
    (by
      intro i j
      refine ⟨A (.inr i) + (j.val : ℤ) * D (.inr i), _, _, (hB (.inr i) j).1,
        (hB (.inr i) j).2, hV i j, ?_⟩
      intro t k
      dsimp [pos, a, d, Sum.elim]
      ring)
    pb pi q
  rw [size]
  exact checked_rows s r _ (a _) (d _) (fun i => Int.lt_of_add_one_le (hd.1 i 0).1)
    (fun _ _ h => (hd.2 _ _ 0 0 h).1) hp.1 hp.2

end OMA.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R2
