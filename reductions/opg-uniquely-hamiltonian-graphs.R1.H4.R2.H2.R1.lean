import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2

-- Reduction opg-uniquely-hamiltonian-graphs.R1.H4.R2.H2.R1 of step opg-uniquely-hamiltonian-graphs.R1.H4.R2.H2
-- Credit: @minimumnz
-- Source: https://www.openproblemgarden.org/op/uniquely_hamiltonian_graphs
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/044bc6b71288d0afed0521973d08c4339dc15a0a/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean (via LTS Wiki)
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Credit: @bradenchurch
-- Credit: @drobison00
-- Source: https://hexagonmath.org/pdf/2612.06232v1 (Grenfell, Lemma 3)
-- Source: https://arxiv.org/abs/2611.06985 (Liu, Liu and Ning, Section 3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/044bc6b71288d0afed0521973d08c4339dc15a0a/proofs/opg-uniquely-hamiltonian-graphs.R1.H1.lean (via LTS Wiki)
-- Credit: @lzvxck
-- Credit: @27mgz45t8z-svg
-- Source: https://mathematics.distributed.systems/problems/open-sheehan-hamiltonian-cycles.html (degree-four chord cycles, Arthur Collé project)
-- Source: A. G. Thomason, Hamiltonian cycles and uniquely edge colourable graphs, 1978.

/-!
# Protected arcs, odd cuts and size bounds for a second Hamilton cycle

Index the given cycle by Fin n. Write K i for the chord neighbours of i
and k for a lower bound on their number. The proof gives two families of
certificates required of a counterexample, for every rotation q.

* Delete positions 1 through m−1 from the chord graph. Some odd union of
  remaining components lies entirely after m. Otherwise solve a parity
  system over F₂, keep just those chords, and rotate from 0,1. The whole
  initial arc through m stays fixed and all possible tips have odd degree.
* Choose an independent pool along the cycle containing 0. Each vertex
  requests its cycle neighbours at positions ≥ m. Each request can be
  answered by a chord back into the pool. Some request must go unanswered
  after recursive deletions all the way back to 0. The labels d record
  that failure. A surviving set would need chords only at the ends of
  gaps and nothing in the first gap. The second tour keeps the whole arc.

The ordinary odd cuts already force three nonempty closed parts. Two
parallel chords are impossible by the two-pivot case. Missing neighbours
then bound transitions from one part to another. Summing yields
18k + 12 ≤ 5n, strengthened to 4k + 4 ≤ n at even order. See small_order
for the result for graphs of minimum degree k+2 without regularity.

The path-rotation graph, indexing, degree count and walk construction
adapt the two credited proofs above. The restriction to closed path
families lets the same argument handle both certificates. The earlier
one-miss criterion and degree-four component results are linked above.
The residual problems are on finite rows and permutations alone.
-/

namespace ArcSwitch
open SimpleGraph Finset OMA.S_opg_uniquely_hamiltonian_graphs

/-- Thomason rotation can be run in any rotation-closed family of paths.
Only the endpoints reached within the family need odd degree. -/
theorem restricted_rotation (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hc : ∀ i : Fin n, H.Adj i (i + 1)) (F : (Fin n → Fin n) → Prop)
    (start : F (fun i => i))
    (closed : ∀ P : Fin n → Fin n,
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    F P →
      ∀ (k : ℕ) (_hk : k + 2 < n), 1 ≤ k →
        H.Adj (P ⟨n-1,by omega⟩) (P ⟨k,by omega⟩) →
        F (fun j => P ⟨if j.val ≤ k then j.val else n+k-j.val, by split_ifs <;> omega⟩))
    (odd : ∀ P : Fin n → Fin n,
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    F P →
      H.degree (P ⟨n-1,by omega⟩) % 2 = 1) :
    ∃ P : Fin n → Fin n,
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    F P ∧ H.Adj (P ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i < n, P ⟨i,hi⟩ ≠ ⟨i,hi⟩ := by
  classical
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j

  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
      rotIdx n k (rotIdx n k j) = j := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
      rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have := congrArg (rotIdx n k) h
      rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
    · rintro rfl; rfl

  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩

  have rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
      rotFin (rotFin P k hk) k hk = P := by
    ext ⟨j, hj⟩
    simp only [rotFin, rotIdx_invol hk hj]

  have rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
      {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 := hP h
    simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
    exact Fin.ext h1
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    F P
  let LVert := { P : Fin n → Fin n // IsGood P }
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have hL_symm : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, hk1, hadj, hQ_eq⟩
    dsimp only at hadj hQ_eq
    refine ⟨k, hk, hk1, ?_, ?_⟩
    · have hQ_n1 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [hidx]
      have hQ_k : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [hidx]
      change H.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [hQ_n1, hQ_k]
      exact (hP.2.2.2.1 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) hQ_eq.symm)
  have hL_irrefl : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, hP_eq⟩
    dsimp only at hP_eq
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) hP_eq
    have hidx : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have hrot : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [hidx]
    rw [hrot] at hv
    have hval := congrArg Fin.val (hP.1 hv)
    simp at hval
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => hL_symm _ _⟩, ⟨hL_irrefl⟩⟩
  have hrot_good : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk hk1 hadj
    dsimp only at hadj
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, hk1]
      rw [hidx]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2.2.1 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact hadj.symm
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := (hP.2.2.2.1 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2
          ext
          dsimp
          omega
    · exact closed P hP k hk hk1 hadj
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      fun i hi => ?_, start⟩
    have he : (⟨i, by omega⟩ : Fin n)+1 = ⟨i+1,hi⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    exact he ▸ hc ⟨i,by omega⟩
  let P0 : LVert := ⟨fun i : Fin n => i, hP0_good⟩
  have hdeg_eq : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hmap :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have inj_lt : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (hb2 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) hb2) ≠
            rotFin P.1 b.val hb2 := by
        intro a b _ hlt hb2 heq
        have ha2 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) hb2
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) heq
        have hidx1 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt ha2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have hidx2 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt hb2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val ha2 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx1]
        have h2 : rotFin P.1 b.val hb2 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx2]
        rw [h1, h2] at hv
        have hval := congrArg Fin.val (P.2.1 hv)
        simp at hval; omega
      refine Finset.card_bij
        (fun k hk =>
          have hkm := (mem_filter.mp hk).2
          have hk2 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val hk2, hrot_good P k.val hk2 hkm.1 hkm.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have hkm := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, hkm.1, hkm.2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_mem := (mem_filter.mp hk₁).2
        have hk2_mem := (mem_filter.mp hk₂).2
        have hfun : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val heq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqv | hgt
        · exact absurd hfun (inj_lt k₁ k₂ hk1_mem.1 hlt (by omega))
        · exact Fin.ext heqv
        · exact absurd hfun.symm (inj_lt k₂ k₁ hk2_mem.1 hgt (by omega))
      · rintro ⟨Q, hQ⟩ hmem
        rw [Set.mem_toFinset, mem_neighborSet] at hmem
        rcases hmem with ⟨k, hk, hk1, hadj, hQ_eq⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk1, by simp; omega, hadj⟩, ?_⟩
        exact Subtype.ext hQ_eq.symm
    exact hmap.symm.trans (by simp)
  have hdeg_char : ∀ P : LVert,
      (Odd (L.degree P) ↔ H.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
    have hzOdd : H.degree z % 2 = 1 := odd P.1 P.2
    have z69 : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => H.Adj z (P.1 i))
    have z60 : S_idx.card = H.degree z := by
      have : S_idx.card = (H.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := z69.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      exact this
    let z24 : Fin n := ⟨n - 2, by omega⟩
    have z48 : z24 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have z68 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have z44 := (P.2.2.2.2.1 (n - 2) (by omega)).symm
      rwa [z68] at z44
    have z36 : ∀ i ∈ S_idx, i = z24 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = z24
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have z47 : i ≠ ⟨n - 1, by omega⟩ := by
            intro z2
            exact H.loopless.irrefl z (by simpa [z, z2] using (mem_filter.mp hi).2)
          have z119 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have z121 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have z120 : i.val ≠ n - 1 := fun h => z47 (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ H.Adj z (P.1 i)
    change Odd K_idx.card ↔ H.Adj z 0
    have z20 : (S_idx.erase z24).card = H.degree z - 1 := by
      rw [Finset.card_erase_of_mem z48, z60]
    by_cases hadj0 : H.Adj z 0
    · have z34 : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase z24 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro z2
        have z18 := congrArg Fin.val z2
        dsimp only [z24] at z18
        omega
      have z7 : K_idx = (S_idx.erase z24).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, z15⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h0, h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, Finset.card_erase_of_mem z34, z20]
      have z51 := Finset.card_pos.mpr ⟨_, z34⟩
      rw [z20] at z51
      simp only [hadj0, iff_true, Nat.odd_iff]
      omega
    · have z7 : K_idx = S_idx.erase z24 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, z15⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, z15⟩
        · rintro ⟨h2, z15⟩
          have z78 : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, z15⟩
          rcases z36 i z78 with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at z15
          · exact ⟨hk.1, hk.2, z15⟩
      rw [z7, z20]
      simp only [hadj0, iff_false, Nat.odd_iff]
      omega
  have hP0_odd : Odd (L.degree P0) := by
    rw [hdeg_char P0]
    have hl : (⟨n-1, by omega⟩ : Fin n)+1 = 0 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact hl ▸ hc ⟨n-1,by omega⟩
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 hP0_odd
  have hP1_closes : H.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (hdeg_char P1).mp hP1_odd
  have hP1_ne_fun : P1.1 ≠ fun i : Fin n => i := by
    intro heq
    exact hP1_ne (Subtype.ext heq)
  have hdiff : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact hP1_ne_fun (funext h)
  rcases hdiff with ⟨i_diff, hi_diff⟩
  exact ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, P1.2.2.2.2.1, P1.2.2.2.2.2, hP1_closes,
    i_diff.val, i_diff.isLt, hi_diff⟩

/-- If a permutation starts with 0,1 and uses all the specified edges
inside the initial interval, it traverses that interval in order. -/
theorem fixed_prefix {n m : ℕ} (hm : m < n) (hn : 4 ≤ n) (P : Fin n → Fin n)
    (hinj : Function.Injective P)
    (h0 : P ⟨0,by omega⟩ = ⟨0,by omega⟩)
    (h1 : P ⟨1,by omega⟩ = ⟨1,by omega⟩)
    (hedge : ∀ j : ℕ, 0 < j → (hj : j+1 < m) → ∃ k : ℕ, ∃ hk : k+1 < n,
      (P ⟨k,by omega⟩ = ⟨j,by omega⟩ ∧ P ⟨k+1,hk⟩ = ⟨j+1,by omega⟩) ∨
      (P ⟨k,by omega⟩ = ⟨j+1,by omega⟩ ∧ P ⟨k+1,hk⟩ = ⟨j,by omega⟩)) :
    ∀ i : Fin n, i.val < m → P i = i := by
  intro i hi
  rcases i with ⟨i,hi'⟩
  change i < m at hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|i
    · exact h0
    by_cases ht : i = 0
    · subst i; exact h1
    have H := ih i (by omega) (by omega) (by omega)
    obtain ⟨k, hk, ⟨u, v⟩ | ⟨v, u⟩⟩ := hedge i (by omega) hi
    · have he : k = i := congrArg Fin.val (hinj (u.trans H.symm))
      subst k
      exact v
    · have he : k+1 = i := congrArg Fin.val (hinj (u.trans H.symm))
      have e := congrArg Fin.val ((ih k (by omega) (by omega) (by omega)).symm.trans v)
      simp only at e
      omega

/-- The interval from zero to m is left untouched. Only vertices outside it
which border the chosen set need a spare edge. No regularity is used. -/
theorem fixed_arc (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (I : Finset (Fin n)) (h0I : (0 : Fin n) ∈ I)
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, y ≠ x + 1 ∧ x ≠ y + 1)
    (m : ℕ) (hm : m < n) (hm2 : 2 ≤ m)
    (hgap : ∀ u : Fin n, 0 < u.val → u.val < m → u ∉ I)
    (hI_dom : ∀ u : Fin n, u ∉ I → m ≤ u.val → (u - 1 ∈ I ∨ u + 1 ∈ I) → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      (∀ i : Fin n, i.val ≤ m → p i = i) ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  classical
  have h2ne0 : (2 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  have hprev_ne_next : ∀ u : Fin n, u - 1 ≠ u + 1 := by
    intro u h
    apply h2ne0
    have h1 := congrArg (fun x => x - (u - 1)) h
    have h2 : u + 1 - (u - 1) = (2 : Fin n) := by
      have htwo : (2 : Fin n) = (1 : Fin n) + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      rw [htwo]
      abel
    simpa [sub_self, h2] using h1.symm
  let B : Finset (Fin n) := Finset.univ.filter fun u => u ∉ I ∧ m ≤ u.val ∧ (u - 1 ∈ I ∨ u + 1 ∈ I)
  have hg_exists : ∀ u : Fin n, u ∈ B → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1 := by
    intro u hu
    rw [mem_filter] at hu
    exact hI_dom u hu.2.1 hu.2.2.1 hu.2.2.2
  let g : Fin n → Fin n := fun u =>
    if hu : u ∈ B then Classical.choose (hg_exists u hu) else 0
  have hg_spec : ∀ u ∈ B, g u ∈ I ∧ G.Adj u (g u) ∧ g u ≠ u + 1 ∧ u ≠ g u + 1 := by
    intro u hu
    simp only [g, dif_pos hu]
    exact Classical.choose_spec (hg_exists u hu)
  let CAdj : Fin n → Fin n → Prop := fun u w => w = u + 1 ∨ u = w + 1
  let HAdj : Fin n → Fin n → Prop := fun u w =>
    CAdj u w ∨ (u ∈ B ∧ w = g u) ∨ (w ∈ B ∧ u = g w)
  have hH_symm : ∀ u w, HAdj u w → HAdj w u := by
    rintro u w (h | h | h)
    · exact Or.inl (Or.symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hH_irrefl : ∀ u, ¬ HAdj u u := by
    rintro u (⟨h | h⟩ | ⟨hu, hgu⟩ | ⟨hu, hgu⟩)
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this.symm
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
  let H : SimpleGraph (Fin n) := ⟨HAdj, ⟨fun _ _ => hH_symm _ _⟩, ⟨hH_irrefl⟩⟩
  have hH_le_G : H ≤ G := by
    rintro u w (⟨rfl | rfl⟩ | ⟨hu, rfl⟩ | ⟨hw, rfl⟩)
    · exact hc u
    · exact (hc w).symm
    · exact (hg_spec u hu).2.1
    · exact (hg_spec w hw).2.1.symm
  have hH_ind : ∀ u w : Fin n, H.Adj u w → u ∉ I ∨ w ∉ I := by
    intro u w hadj
    by_contra h
    push Not at h
    rcases hadj with (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, _⟩)
    · exact (hI_ind u h.1 (u + 1) h.2).1 rfl
    · exact (hI_ind (w + 1) h.1 w h.2).2 rfl
    · exact (mem_filter.mp hu).2.1 h.1
    · exact (mem_filter.mp hw).2.1 h.2
  have hH_nbr_B : ∀ u ∈ B, ∀ w : Fin n, H.Adj u w ↔ w = u - 1 ∨ w = u + 1 ∨ w = g u := by
    intro u hu w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨hw, hgw⟩)
      · right; left; rfl
      · left; abel
      · right; right; rfl
      · exfalso
        exact (mem_filter.mp hu).2.1 (hgw ▸ (hg_spec w hw).1)
    · rintro (rfl | rfl | rfl)
      · left; right; abel
      · left; left; rfl
      · right; left; exact ⟨hu, rfl⟩
  have hH_nbr_nonB : ∀ u : Fin n, u ∉ I → u ∉ B → ∀ w : Fin n,
      H.Adj u w ↔ w = u - 1 ∨ w = u + 1 := by
    intro u huI huB w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, hgw⟩)
      · right; rfl
      · left; abel
      · exact absurd hu huB
      · exact absurd (hgw ▸ (hg_spec w hw).1) huI
    · rintro (rfl | rfl)
      · left; right; abel
      · left; left; rfl
  let F (P : Fin n → Fin n) : Prop :=
    (∀ u : Fin n, u ∉ I → u + 1 ∉ I →
      ∃ i : ℕ, ∃ (hi : i + 1 < n),
        ((P ⟨i, by omega⟩ = u ∧ P ⟨i + 1, hi⟩ = u + 1) ∨
          (P ⟨i, by omega⟩ = u + 1 ∧ P ⟨i + 1, hi⟩ = u))) ∧
    P ⟨n - 1, by omega⟩ ∉ I
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    F P
  let LVert := { P : Fin n → Fin n // IsGood P }
  have initial : ∀ P : LVert, ∀ i : Fin n, i.val < m → P.1 i = i := by
    intro ⟨P,hP⟩
    refine fixed_prefix hm hn4 P hP.1 hP.2.1 ?_ ?_
    · rw [hP.2.2.1]
      ext
      exact Nat.mod_eq_of_lt (by omega : 1 < n)
    · intro j hj hjm
      let u : Fin n := ⟨j,by omega⟩
      have hu : u + 1 = ⟨j+1,by omega⟩ := by
        ext
        simp [u, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : j+1 < n)]
      have huv : u ∉ I := hgap u hj (by change j < m; omega)
      have hs : u + 1 ∉ I := by rw [hu]; exact hgap _ (by simp) hjm
      have H := hP.2.2.2.2.1 u huv hs
      rw [hu] at H
      exact H
  have initial_end : ∀ P : LVert, m ≤ (P.1 ⟨n-1,by omega⟩).val := by
    intro P
    by_contra! hz
    let z := P.1 ⟨n-1,by omega⟩
    have he : z = (⟨n-1,by omega⟩ : Fin n) := P.2.1 (initial P z hz)
    have hn : z.val < m := hz
    rw [he] at hn
    simp only at hn
    omega
  have hgood_end_B : ∀ P : LVert, P.1 ⟨n - 1, by omega⟩ ∈ B := by
    intro ⟨P, hP⟩
    set z := P ⟨n - 1, by omega⟩
    have hzI : z ∉ I := hP.2.2.2.2.2
    by_contra hzB
    have hzm1 : z - 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, initial_end ⟨P,hP⟩, Or.inl h⟩)
    have hzp1 : z + 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, initial_end ⟨P,hP⟩, Or.inr h⟩)
    have hp1 := hP.2.2.2.2.1 z hzI hzp1
    have hzm1p1 : (z - 1) + 1 = z := by abel
    have hm1 := hP.2.2.2.2.1 (z - 1) hzm1 (by rwa [hzm1p1])
    rw [hzm1p1] at hm1
    have extract_prev : ∀ w : Fin n,
        (∃ i : ℕ, ∃ (hi : i + 1 < n),
          ((P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = w) ∨
            (P ⟨i, by omega⟩ = w ∧ P ⟨i + 1, hi⟩ = z))) →
        w = P ⟨n - 2, by omega⟩ := by
      intro w ⟨i, hi, hpair⟩
      rcases hpair with ⟨hi_z, _⟩ | ⟨hi_w, hi1_z⟩
      · have heq := hP.1 hi_z
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      · have heq := hP.1 hi1_z
        have hval := congrArg Fin.val heq
        simp at hval
        have hi2 : i = n - 2 := by omega
        subst hi2
        exact hi_w.symm
    have hm1' : ∃ i : ℕ, ∃ (hi : i + 1 < n),
        (P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = z - 1) ∨
          (P ⟨i, by omega⟩ = z - 1 ∧ P ⟨i + 1, hi⟩ = z) :=
      let ⟨i, hi, hp⟩ := hm1; ⟨i, hi, hp.symm⟩
    exact hprev_ne_next z ((extract_prev (z - 1) hm1').trans (extract_prev (z + 1) hp1).symm)
  have hgood_nbr_I : ∀ P : LVert, ∀ w : Fin n,
      H.Adj (P.1 ⟨n - 1, by omega⟩) w → w ≠ P.1 ⟨n - 2, by omega⟩ → w ∈ I := by
    intro ⟨P, hP⟩ w hw hne
    set z := P ⟨n - 1, by omega⟩
    have hzB : z ∈ B := hgood_end_B ⟨P, hP⟩
    have hzI : z ∉ I := hP.2.2.2.2.2
    rw [hH_nbr_B z hzB] at hw
    rcases hw with rfl | rfl | rfl
    · by_contra hzmI
      have hzm1p1 : (z - 1) + 1 = z := by abel
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 (z - 1) hzmI (by rwa [hzm1p1])
      rw [hzm1p1] at hpair
      apply hne
      rcases hpair with ⟨hi_w, hi1_z⟩ | ⟨hi_z, _⟩
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp at hval; omega
    · by_contra hzpI
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 z hzI hzpI
      apply hne
      rcases hpair with ⟨hi_z, hi1_w⟩ | ⟨hi_w, hi1_z⟩
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp at hval; omega
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
    · exact (hg_spec z hzB).1
  have through : ∀ P : LVert, ∀ i : Fin n, i.val ≤ m → P.1 i = i := by
    intro P i hi
    rcases hi.lt_or_eq with h | h
    · exact initial P i h
    let j : Fin n := ⟨m-1,by omega⟩
    let k : Fin n := ⟨m-2,by omega⟩
    have hj : j + 1 = i := by
      ext
      simp only [j,Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.mod_eq_of_lt hm]
      exact h.symm
    have hk : k + 1 = j := by
      ext
      simp only [j,k,Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.mod_eq_of_lt (by omega : m-2+1 < n)]
      omega
    have hjm : j.val < m := by change m-1 < m; omega
    have hjI : j ∉ I := hgap j (by change 0 < m-1; omega) hjm
    have hjB : j ∉ B := fun hb => Nat.not_le.mpr hjm (mem_filter.mp hb).2.2.1
    have hN : H.Adj (P.1 j) (P.1 i) := by
      have hi' : i = (⟨m-1+1,by omega⟩ : Fin n) := Fin.ext (by simp; omega)
      rw [hi']
      exact P.2.2.2.2.1 (m-1) (by omega)
    rw [initial P j hjm, hH_nbr_nonB j hjI hjB, hj] at hN
    rcases hN with he|he
    · have hkm : k.val < m := by change m-2 < m; omega
      rw [← hk, add_sub_cancel_right] at he
      have he' := congrArg Fin.val (P.2.1 (he.trans (initial P k hkm).symm))
      change i.val = m-2 at he'
      omega
    · exact he
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j

  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega

  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩

  have closed : ∀ P : Fin n → Fin n, IsGood P →
      ∀ (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
        H.Adj (P ⟨n-1,by omega⟩) (P ⟨k,by omega⟩) →
        F (rotFin P k hk) := by
    intro P hP k hk hk1 hadj
    have hPkI : P ⟨k, by omega⟩ ∈ I := by
      apply hgood_nbr_I ⟨P, hP⟩ _ hadj
      intro heq
      have hval := congrArg Fin.val (hP.1 heq)
      simp at hval
      omega
    have hPk1_notI : P ⟨k + 1, by omega⟩ ∉ I := by
      rcases hH_ind _ _ (hP.2.2.2.1 k (by omega)) with h | h
      · exact absurd hPkI h
      · exact h
    refine ⟨?_,?_⟩
    · intro u huI hu1I
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 u huI hu1I
      have hineq : i ≠ k := by
        rintro rfl
        rcases hpair with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact huI (h1 ▸ hPkI)
        · exact hu1I (h2 ▸ hPkI)
      by_cases hik : i + 1 ≤ k
      · refine ⟨i, hi, ?_⟩
        dsimp only [rotFin]
        have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hpair
      · have ik_gt : k < i := by omega
        let j := n + k - 1 - i
        have hj_lt : j + 1 < n := by omega
        have hj_gt : ¬ (j ≤ k) := by omega
        have hj1_gt : ¬ (j + 1 ≤ k) := by omega
        refine ⟨j, hj_lt, ?_⟩
        have hidx1 : (⟨rotIdx n k j, rotIdx_lt hk (by omega : j < n)⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp only [rotIdx, hj_gt, ↓reduceIte, j]; omega
        have hidx2 : (⟨rotIdx n k (j + 1), rotIdx_lt hk hj_lt⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp only [rotIdx, hj1_gt, ↓reduceIte, j]; omega
        dsimp only [rotFin]
        rw [hidx1, hidx2]
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
          ⟨k + 1, by omega⟩ := by
        ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
      rw [hidx]
      exact hPk1_notI
  have start : F (fun i => i) := by
    refine ⟨fun u _ _ => ?_, ?_⟩
    · by_cases hu : u.val + 1 < n
      · refine ⟨u.val, hu, Or.inl ⟨rfl, ?_⟩⟩
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hu]
      · exfalso
        have hu_lt := u.isLt
        have huv : u = ⟨n - 1, by omega⟩ := Fin.ext (by change u.val = n - 1; omega)
        have hu1 : u + 1 = 0 := by
          rw [huv]
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        exact absurd h0I (hu1 ▸ ‹u + 1 ∉ I›)
    · intro hnm1
      have h0_eq : (0 : Fin n) = (⟨n - 1, by omega⟩ : Fin n) + 1 := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      exact (hI_ind ⟨n - 1, by omega⟩ hnm1 0 h0I).1 h0_eq
  have odd : ∀ p, IsGood p → H.degree (p ⟨n-1,by omega⟩) % 2 = 1 := by
    intro p hp
    let P : LVert := ⟨p,hp⟩
    let z := P.1 ⟨n-1,by omega⟩
    have hzB : z ∈ B := hgood_end_B P
    have hz_nbrs : H.neighborFinset z = {z - 1, z + 1, g z} := by
      ext w
      rw [mem_neighborFinset, hH_nbr_B z hzB]
      simp
    have hcard_z : (H.neighborFinset z).card = 3 := by
      rw [hz_nbrs]
      have h12 : z - 1 ≠ z + 1 := hprev_ne_next z
      have h13 : z - 1 ≠ g z := by
        intro h
        have hg := (hg_spec z hzB).2.2.2
        apply hg
        calc
          z = z - 1 + 1 := by abel
          _ = g z + 1 := by rw [h]
      have h23 : z + 1 ≠ g z := (hg_spec z hzB).2.2.1.symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    change H.degree z % 2 = 1
    rw [← card_neighborFinset_eq_degree, hcard_z]
  obtain ⟨p,hin,h0,h1,ha,hf,hc',hi⟩ := restricted_rotation n hn4 H (fun _ => Or.inl (Or.inl rfl))
    F start closed odd
  exact ⟨p,hin,h0,h1,fun i hi => hH_le_G (ha i hi),hH_le_G hc',
    through ⟨p,hin,h0,h1,ha,hf⟩,hi⟩

set_option maxRecDepth 2400 in
/-- Any specified subset of rows in an undirected graph can be made odd
by selecting edges, unless an odd union of components lies entirely inside
those rows. The proof separates the permitted incidence vectors over F₂.
It also works with isolated vertices. -/
theorem parity_cut {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V)
    (X : Finset V) :
    (∃ (D : SimpleGraph V) (_ : DecidableRel D.Adj), D ≤ C ∧
        ∀ x ∈ X, D.degree x % 2 = 1) ∨
    (∃ U ⊆ X, U.card % 2 = 1 ∧ ∀ i ∈ U, ∀ j, C.Adj i j → j ∈ U) := by
  classical
  have two (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
  let P : Submodule (ZMod 2) (V → ZMod 2) := {
    carrier := {a | ∃ f : V → V → ZMod 2,
      (∀ i j, f i j = f j i) ∧ (∀ i j, ¬ C.Adj i j → f i j = 0) ∧
      ∀ i ∈ X, ∑ j, f i j = a i}
    zero_mem' := ⟨fun _ _ => 0,fun _ _ => rfl,fun _ _ _ => rfl, by simp⟩
    add_mem' := by
      rintro a b ⟨f,hf,hf',fa⟩ ⟨g,hg,hg',gb⟩
      exact ⟨fun i j => f i j + g i j, fun i j => by dsimp only;rw [hf i j, hg i j],
        fun i j h => by dsimp only;rw [hf' i j h,hg' i j h,add_zero],
        fun i hi => by rw [sum_add_distrib,fa i hi,gb i hi];rfl⟩
    smul_mem' := by
      rintro c a ⟨f,hf,hf',fa⟩
      exact ⟨fun i j => c * f i j,fun i j => by dsimp only;rw [hf i j],
        fun i j h => by dsimp only;rw [hf' i j h,mul_zero],
        fun i hi => by rw [← mul_sum,fa i hi];rfl⟩ }
  by_cases hp : (1 : V → ZMod 2) ∈ P
  · left
    obtain ⟨f,hf,hf',fa⟩ := hp
    let D : SimpleGraph V := ⟨fun i j => f i j = 1,
      ⟨fun {i j} h => by change f i j = 1 at h;exact (hf j i).trans h⟩,
      ⟨fun i h => by have := hf' i i (C.loopless.irrefl i);exact zero_ne_one (this.symm.trans h)⟩⟩
    let _ : DecidableRel D.Adj := Classical.decRel _
    refine ⟨D, inferInstance, ?_, ?_⟩
    · intro i j hij
      by_contra h
      exact zero_ne_one ((hf' i j h).symm.trans hij)
    · intro i hi
      have hb (j : V) : f i j = if D.Adj i j then 1 else 0 := by
        split_ifs with h
        · exact h
        · exact (two _).resolve_right h
      have ha : ∑ j, f i j = 1 := fa i hi
      simp_rw [hb] at ha
      have hd : univ.filter (D.Adj i) = D.neighborFinset i := by ext; simp
      rw [sum_boole,hd,card_neighborFinset_eq_degree] at ha
      simpa only [ZMod.val_natCast,show (1:ZMod 2).val = 1 by rfl] using congrArg ZMod.val ha
  right
  obtain ⟨l,hl,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have van (a : V → ZMod 2) (ha : a ∈ P) : l a = 0 := by
    have : l a ∈ P.map l := ⟨a,ha,rfl⟩
    rw [hzero] at this
    exact (Submodule.mem_bot _).mp this
  let e (x : V) : V → ZMod 2 := fun y => if y = x then 1 else 0
  let U := univ.filter fun i : V => l (e i) ≠ 0
  have mem (i : V) : i ∈ U ↔ l (e i) ≠ 0 := by simp [U]
  refine ⟨U,?_,?_,?_⟩
  · intro i hi
    by_contra h
    apply (mem i).mp hi
    apply van
    refine ⟨fun _ _ => 0,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro j hj
    have : j ≠ i := by rintro rfl;exact h hj
    simp [e,this]
  · have splitOne : (1 : V → ZMod 2) = ∑ i, e i := by
      ext x
      simp [e,Finset.sum_apply]
    have he (i : V) : l (e i) = if l (e i) ≠ 0 then 1 else 0 := by
      split_ifs with h
      · exact (two _).resolve_left h
      · exact not_not.mp h
    have ha : l 1 = (U.card : ZMod 2) := by
      rw [splitOne,map_sum]
      calc
        _ = ∑ i, if l (e i) ≠ 0 then (1:ZMod 2) else 0 :=
              sum_congr rfl (fun i _ => he i)
        _ = _ := sum_boole _ _
    have hu : (U.card : ZMod 2) = 1 := ha.symm.trans ((two _).resolve_left hl)
    simpa only [ZMod.val_natCast,show (1:ZMod 2).val = 1 by rfl] using congrArg ZMod.val hu
  · intro i hi j hij
    have hv : l (e i + e j) = 0 := by
      apply van
      refine ⟨fun x y => e i x * e j y + e j x * e i y,?_,?_,?_⟩
      · intro x y;ring
      · intro x y hn
        have u : x ≠ i ∨ y ≠ j := by by_contra! h;exact hn (h.1 ▸ h.2 ▸ hij)
        have v : x ≠ j ∨ y ≠ i := by by_contra! h;exact hn (h.1 ▸ h.2 ▸ hij.symm)
        rcases u with h|h <;> rcases v with k|k <;> simp [e,h,k]
      · intro x _
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        simp [e]
    rw [map_add] at hv
    apply (mem j).mpr
    intro hj
    rw [hj, add_zero] at hv
    exact (mem i).mp hi hv

/-- If interior vertices of the prescribed arc have no chords, every
spanning path with first edge 0,1 has that prefix. -/
theorem forced_prefix {n : ℕ} [NeZero n] (hn : 4 ≤ n) (H : SimpleGraph (Fin n))
    (m : ℕ) (_hm : m + 1 < n)
    (skinny : ∀ i : Fin n, 0 < i.val → i.val < m →
      ∀ j, H.Adj i j → j = i + 1 ∨ i = j + 1)
    (P : Fin n → Fin n) (hinj : Function.Injective P)
    (h0 : P ⟨0,by omega⟩ = 0) (h1 : P ⟨1,by omega⟩ = 1)
    (ha : ∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) :
    ∀ i : Fin n, i.val ≤ m → P i = i := by
  have step (i : ℕ) (h : i+1 < n) :
      (⟨i,by omega⟩ : Fin n)+1 = ⟨i+1,h⟩ := by
    ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt h]
  intro ⟨i,hi⟩ h
  change i ≤ m at h
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|i
    · exact h0
    rcases i with _|i
    · exact h1.trans (by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
    have a := ha (i+1) hi
    rw [ih (i+1) (by omega) (by omega) (by omega)] at a
    rcases skinny _ (by change 0 < i+1; omega) (by change i+1 < m; omega) _ a with e | e
    · exact e.trans (step _ _)
    · rw [← step i (by omega : i+1<n)] at e
      have e' := add_right_cancel e
      have hv := congrArg Fin.val (hinj (e'.symm.trans (ih i (by omega) (by omega) (by omega)).symm))
      simp at hv
      omega
/-- Delete the open prefix (1,...,m−1) from the chord graph. Either the
original graph has a new tour preserving 0,...,m, or the remaining chord
graph has an odd union of components avoiding both ends 0,m. -/
theorem interval_cut {n : ℕ} [NeZero n] (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hc : ∀ i : Fin n, G.Adj i (i+1)) (m : ℕ) (_hm1 : 1 ≤ m) (hm : m+1 < n) :
    (∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧ (∀ i : Fin n, i.val ≤ m → p i = i) ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) ∨
    (∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
      ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) →
        G.Adj i j → j ≠ i + 1 → i ≠ j + 1 → j ∈ U) := by
  classical
  let live (i : Fin n) := i = 0 ∨ m ≤ i.val
  let C : SimpleGraph (Fin n) := ⟨fun i j => G.Adj i j ∧ j ≠ i+1 ∧ i ≠ j+1 ∧ live i ∧ live j,
    ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩⟩,
    ⟨fun _ h => h.1.ne rfl⟩⟩
  let X : Finset (Fin n) := univ.filter fun i => m < i.val
  rcases parity_cut C X with ⟨D,inst,hd,hodd⟩|⟨U,hu,hcU,cl⟩
  · left
    have hn1 (i : Fin n) : i ≠ i+1 := (hc i).ne
    let H : SimpleGraph (Fin n) := ⟨fun i j => j = i+1 ∨ i = j+1 ∨ D.Adj i j,
      ⟨fun _ _ h => h.elim (fun e => Or.inr (Or.inl e))
        (fun k => k.elim Or.inl (fun a => Or.inr (Or.inr a.symm)))⟩,
      ⟨fun i h => h.elim (hn1 i) (fun k => k.elim (hn1 i) (fun a => a.ne rfl))⟩⟩
    have sub : H ≤ G := by
      intro i j a
      rcases a with rfl|rfl|b
      · exact hc _
      · exact (hc _).symm
      · exact (hd b).1
    have skinny : ∀ i : Fin n, 0 < i.val → i.val < m →
        ∀ j, H.Adj i j → j = i + 1 ∨ i = j + 1 := by
      intro i hp hi j a
      rcases a with h|h|b
      · exact Or.inl h
      · exact Or.inr h
      rcases (hd b).2.2.2.1 with he|he
      · simp [he] at hp
      · omega
    have degree (i : Fin n) (hi : m < i.val) : H.degree i % 2 = 1 := by
      have hnbr : H.neighborFinset i = insert (i+1) (insert (i-1) (D.neighborFinset i)) := by
        ext j
        rw [mem_neighborFinset,mem_insert,mem_insert,mem_neighborFinset]
        change (j = i+1 ∨ i = j+1 ∨ D.Adj i j) ↔ _
        rw [eq_sub_iff_add_eq,eq_comm (a:=j+1)]
      have sep : i+1 ≠ i-1 := by
        intro ha
        have ht := congrArg (· + (1:Fin n)) ha
        have ht2 : (1:Fin n)+1 = 2 := by
          ext
          simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt (by omega : 2 < n)]
        rw [sub_add_cancel,add_assoc,ht2] at ht
        have he : (2:Fin n) = 0 := add_left_cancel (show i + 2 = i + 0 by rw [ht, add_zero])
        have hv := congrArg Fin.val he
        simp [Nat.mod_eq_of_lt (by omega : 2<n)] at hv
      have ha : i+1 ∉ D.neighborFinset i := fun h => (hd (by rwa [mem_neighborFinset] at h)).2.1 rfl
      have hb : i-1 ∉ D.neighborFinset i := fun h =>
        (hd (by rwa [mem_neighborFinset] at h)).2.2.1 (sub_add_cancel i 1).symm
      rw [← card_neighborFinset_eq_degree,hnbr,card_insert_of_notMem (by simp [sep,ha]),
        card_insert_of_notMem hb,card_neighborFinset_eq_degree]
      have hs := hodd i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      omega
    have odd : ∀ P : Fin n → Fin n,
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    True → H.degree (P ⟨n-1,by omega⟩) % 2 = 1 := by
      rintro P ⟨hp,ha,hb,he,_⟩
      apply degree
      by_contra! h
      have hf := forced_prefix hn H m hm skinny P hp ha hb he _ h
      have hv := congrArg Fin.val (hp hf)
      simp only at hv
      omega
    obtain ⟨p,hp,ha,hb,he,_,hl,hi⟩ := restricted_rotation n hn H (fun _ => Or.inl rfl)
      (fun _ => True) trivial (by intros;trivial) odd
    exact ⟨p,hp,ha,hb,fun i h => sub (he i h),sub hl,forced_prefix hn H m hm skinny p hp ha hb he,hi⟩
  · right
    have ht (i : Fin n) (hi : i ∈ U) : m < i.val := (mem_filter.mp (hu hi)).2
    exact ⟨U,hcU,ht,fun i hi j hj a b c => cl i hi j ⟨a,b,c,Or.inr (ht i hi).le,hj⟩⟩

/-- An inclusion-minimal odd set with no edges leaving it is a component.
In particular any closed set missing one of its points misses all of them. -/
theorem odd_atom {V : Type} [DecidableEq V] (K : V → Finset V)
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (U : Finset V) (hu : U.card % 2 = 1) (cu : ∀ i ∈ U, K i ⊆ U) :
    ∃ A ⊆ U, A.card % 2 = 1 ∧ (∀ i ∈ A, K i ⊆ A) ∧
      ∀ W : Finset V, (∀ i ∈ W, K i ⊆ W) → ∀ x ∈ A, x ∉ W → Disjoint A W := by
  classical
  let F := U.powerset.filter fun A => A.card % 2 = 1 ∧ ∀ i ∈ A, K i ⊆ A
  have ne : F.Nonempty := ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu,cu⟩⟩
  obtain ⟨A,ha,minA⟩ := exists_min_image F Finset.card ne
  obtain ⟨hau,haodd,ca⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp hau
  refine ⟨A,sub,haodd,ca,?_⟩
  have small (D : Finset V) (hd : D ⊆ A) (h : ∀ i ∈ D, K i ⊆ D)
      (x : V) (hx : x ∈ A) (hxd : x ∉ D) : D.card % 2 ≠ 1 := by
    intro ho
    have lt := card_lt_card (show D ⊂ A from ⟨hd,fun h => hxd (h hx)⟩)
    exact lt.not_ge (minA D (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hd sub),ho,h⟩))
  intro W cw x hx hxw
  rw [Finset.disjoint_left]
  intro y hy hyw
  have ci : ∀ i ∈ A ∩ W, K i ⊆ A ∩ W := by
    intro i hi j hj
    have ⟨a,b⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨ca i a hj,cw i b hj⟩
  have cd : ∀ i ∈ A \ W, K i ⊆ A \ W := by
    intro i hi j hj
    have ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨ca i a hj,fun h => b (cw j h (sym i j hj))⟩
  have a := small _ inter_subset_left ci x hx (by simp [hxw])
  have b := small _ sdiff_subset cd y hy (by simp [hyw])
  have h := card_sdiff_add_card_inter A W
  omega

/-- One avoiding cut for each pair of consecutive points forces a partition
into at least three closed parts. Two are minimal odd parts. The third
either splits into two odd parts or sits between the first two at even order. -/
theorem split_three {n : ℕ} [NeZero n] (K : Fin n → Finset (Fin n))
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (avoid : ∀ i : Fin n, ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ i ∉ U ∧ i+1 ∉ U ∧
      ∀ x ∈ U, K x ⊆ U) :
    ∃ A B C : Finset (Fin n), A.card % 2 = 1 ∧ B.card % 2 = 1 ∧ C.Nonempty ∧
      (∀ x ∈ A, K x ⊆ A) ∧ (∀ x ∈ B, K x ⊆ B) ∧ (∀ x ∈ C, K x ⊆ C) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = univ ∧
      ((∀ i ∈ A, i+1 ∉ B) ∧ (∀ i ∈ B, i+1 ∉ A) ∨
        ∃ D ⊆ C, D.card % 2 = 1 ∧ (∀ x ∈ D, K x ⊆ D)) := by
  classical
  obtain ⟨U,hu,h0,_,cu⟩ := avoid 0
  obtain ⟨A,au,ha,ca,ma⟩ := odd_atom K sym U hu cu
  have neA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,hA,leA⟩ := exists_min_image A Fin.val neA
  have ha0 : a ≠ 0 := by rintro rfl;exact h0 (au hA)
  have hp : a-1 ∉ A := by
    intro h
    have l := leA _ h
    have nz : 0 < a.val := Nat.pos_of_ne_zero (fun e => ha0 (Fin.ext e))
    rw [Fin.val_sub_one_of_ne_zero ha0] at l
    omega
  obtain ⟨W,hw,hpW,haW,cw⟩ := avoid (a-1)
  rw [sub_add_cancel] at haW
  obtain ⟨B,bw,hb,cb,mb⟩ := odd_atom K sym W hw cw
  have ab : Disjoint A B := ma B cb a hA (fun h => haW (bw h))
  let C := (A ∪ B)ᶜ
  have mc (i : Fin n) : i ∈ C ↔ i ∉ A ∧ i ∉ B := by simp [C]
  have cc : ∀ x ∈ C, K x ⊆ C := by
    intro x hx y hy
    have hyx := sym x y hy
    exact (mc y).mpr ⟨fun h => ((mc x).mp hx).1 (ca y h hyx),
      fun h => ((mc x).mp hx).2 (cb y h hyx)⟩
  refine ⟨A,B,C,ha,hb,⟨a-1,(mc _).mpr ⟨hp, fun h => hpW (bw h)⟩⟩,ca,cb,cc,ab,
    Finset.disjoint_left.mpr (fun {i} h k => ((mc i).mp k).1 h),
    Finset.disjoint_left.mpr (fun {i} h k => ((mc i).mp k).2 h),by exact sup_compl_eq_top,?_⟩
  by_cases sep : (∀ i ∈ A, i+1 ∉ B) ∧ (∀ i ∈ B, i+1 ∉ A)
  · exact Or.inl sep
  right
  have hit : ∃ i : Fin n, (i ∈ A ∧ i+1 ∈ B) ∨ (i ∈ B ∧ i+1 ∈ A) := by
    by_contra! hh
    exact sep ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  obtain ⟨i,hi⟩ := hit
  obtain ⟨D,hd,hiD,hi'D,cd⟩ := avoid i
  have d : Disjoint A D ∧ Disjoint B D := by
    rcases hi with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨ma D cd i u hiD,mb D cd _ v hi'D⟩
    · exact ⟨ma D cd _ v hi'D,mb D cd i u hiD⟩
  exact ⟨D,fun x hx => (mc x).mpr ⟨fun h => Finset.disjoint_left.mp d.1 h hx,
    fun h => Finset.disjoint_left.mp d.2 h hx⟩,hd,cd⟩

theorem entering {n : ℕ} [NeZero n] (S : Finset (Fin n)) (ne : S.Nonempty)
    (miss : ∃ z : Fin n, z ∉ S) : ∃ i ∈ S, i-1 ∉ S := by
  obtain ⟨z,hz⟩ := miss
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun i => (i-z).val) ne
  refine ⟨i,hi,?_⟩
  intro hp
  have hh := hmin _ hp
  have hn : i-z ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ hi))
  have hv : 0 < (i-z).val := Nat.pos_of_ne_zero (fun e => hn (Fin.ext e))
  rw [sub_right_comm,Fin.val_sub_one_of_ne_zero hn] at hh
  omega

/-- Count consecutive transitions A→B. Missing chords at the two ends
cover all transitions, with one double count. When A=B, a run start
also sees a predecessor outside the transitions. -/
theorem transitions {n k : ℕ} [NeZero n] (K : Fin n → Finset (Fin n))
    (deg : ∀ i, k ≤ (K i).card) (loop : ∀ i, i ∉ K i)
    (red : ∀ i, i ∉ K (i+1)) (shift : ∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1))
    (A B : Finset (Fin n)) (na : A.Nonempty) (nb : B.Nonempty)
    (miss : ∃ i, i ∉ A) (ca : ∀ i ∈ A, K i ⊆ A) (cb : ∀ i ∈ B, K i ⊆ B) :
    (A.filter fun x => x+1 ∈ B).card + 2*k + 1 + (if A = B then 1 else 0) ≤ A.card + B.card := by
  classical
  let T := A.filter fun x => x+1 ∈ B
  have size (Q : Finset (Fin n)) (h : Q.Nonempty) (c : ∀ i ∈ Q, K i ⊆ Q) :
      k < Q.card := by
    obtain ⟨v,hv⟩ := h
    exact lt_of_le_of_lt (deg v) (card_lt_card ⟨c v hv,fun u => loop v (u hv)⟩)
  have sa := size A na ca
  have sb := size B nb cb
  change T.card + _ + _ + _ ≤ _
  by_cases h : T.Nonempty
  · have mt : ∃ i, i ∉ T := by
      obtain ⟨x,hx⟩ := miss
      exact ⟨x,fun h => hx (mem_filter.mp h).1⟩
    obtain ⟨q,hq,hp⟩ := entering T h mt
    have ⟨qa,qb⟩ := mem_filter.mp hq
    let U := A \ K q
    let W := B \ K (q+1)
    let L := W.image fun i => i-1
    have mem (x : Fin n) (hx : x+1 ∈ W) : x ∈ L :=
      mem_image.mpr ⟨x+1,hx,add_sub_cancel_right _ _⟩
    have sub : T ⊆ U ∪ L := by
      intro i hi
      have ⟨a,b⟩ := mem_filter.mp hi
      by_cases e : i ∈ K q
      · exact mem_union_right _ (mem i (mem_sdiff.mpr ⟨b,shift q i e⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨a,e⟩)
    have inter : 0 < (U ∩ L).card := card_pos.mpr ⟨q,mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨qa,loop q⟩,mem q (mem_sdiff.mpr ⟨qb,loop _⟩)⟩⟩
    have sum := card_union_add_card_inter U L
    have cu : U.card = A.card - (K q).card := card_sdiff_of_subset (ca q qa)
    have cw : W.card = B.card - (K (q+1)).card := card_sdiff_of_subset (cb _ qb)
    have cl : L.card ≤ W.card := card_image_le
    have dx := deg q
    have dy := deg (q+1)
    split_ifs with e
    · have hqW : q ∈ W := mem_sdiff.mpr ⟨e ▸ qa,red q⟩
      have he : q-1 ∈ U ∪ L := mem_union_right _ (mem_image.mpr ⟨q,hqW,rfl⟩)
      have lt := card_lt_card (show T ⊂ U ∪ L from ⟨sub,fun k => hp (k he)⟩)
      omega
    · have le := card_le_card sub
      omega
  · have empty := not_nonempty_iff_eq_empty.mp h
    rw [empty,card_empty]
    split_ifs <;> omega

/-- Quantitative obstruction. Here k counts chords only. No regularity
is required. The rule excluding two parallel chords is used with the
ordinary (no interior deleted) odd cuts. -/
theorem block_bound {n k : ℕ} [NeZero n] (K : Fin n → Finset (Fin n))
    (deg : ∀ i, k ≤ (K i).card) (loop : ∀ i, i ∉ K i)
    (red : ∀ i, i ∉ K (i+1)) (shift : ∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1))
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (avoid : ∀ i : Fin n, ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ i ∉ U ∧ i+1 ∉ U ∧
      ∀ x ∈ U, K x ⊆ U) :
    18*k+12 ≤ 5*n ∧ (n % 2 = 0 → 4*k+4 ≤ n) := by
  classical
  obtain ⟨A,B,C,ao,bo,nc,ca,cb,cc,ab,ac,bc,all,sep⟩ := split_three K sym avoid
  have na : A.Nonempty := card_pos.mp (by omega)
  have nb : B.Nonempty := card_pos.mp (by omega)
  have size (Q : Finset (Fin n)) (h : Q.Nonempty) (c : ∀ i ∈ Q, K i ⊆ Q) :
      k < Q.card := by
    obtain ⟨v,hv⟩ := h
    exact lt_of_le_of_lt (deg v) (card_lt_card ⟨c v hv,fun u => loop v (u hv)⟩)
  have total : A.card + B.card + C.card = n := by
    rw [← card_union_of_disjoint ab,← card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
      all, card_univ, Fintype.card_fin]
  obtain ⟨a,ha⟩ := na
  obtain ⟨b,hb⟩ := nb
  have na : A.Nonempty := ⟨a,ha⟩
  have nb : B.Nonempty := ⟨b,hb⟩
  have ma : ∃ i, i ∉ A := ⟨b,fun h => Finset.disjoint_left.mp ab h hb⟩
  have mb : ∃ i, i ∉ B := ⟨a,Finset.disjoint_left.mp ab ha⟩
  have mc : ∃ i, i ∉ C := ⟨a,Finset.disjoint_left.mp ac ha⟩
  let T (S D : Finset (Fin n)) := S.filter fun i => i+1 ∈ D
  have bound (S D : Finset (Fin n)) (ns : S.Nonempty) (nd : D.Nonempty)
      (ms : ∃ i, i ∉ S) (cs : ∀ i ∈ S, K i ⊆ S) (cd : ∀ i ∈ D, K i ⊆ D) :
      (T S D).card + 2*k+1 ≤ S.card + D.card := by
    have t := transitions K deg loop red shift S D ns nd ms cs cd
    unfold T
    omega
  have self (S : Finset (Fin n)) (ns : S.Nonempty) (ms : ∃ i, i ∉ S)
      (cs : ∀ i ∈ S, K i ⊆ S) :
      (T S S).card + 2*k+2 ≤ S.card + S.card := by
    simpa [T,add_assoc] using transitions K deg loop red shift S S ns ns ms cs cs
  have rows (S : Finset (Fin n)) : S.card = (T S A).card + (T S B).card + (T S C).card := by
    have d (X Y : Finset (Fin n)) (h : Disjoint X Y) : Disjoint (T S X) (T S Y) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact Finset.disjoint_left.mp h (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have eq : S = T S A ∪ T S B ∪ T S C := by
      ext i
      simp only [T,mem_union,mem_filter]
      have e : i+1 ∈ A ∪ B ∪ C := by rw [all];exact mem_univ _
      simp only [mem_union] at e
      tauto
    rw [← card_union_of_disjoint (d _ _ ab),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d _ _ ac,d _ _ bc⟩),← eq]
  have rowA := rows A
  have rowB := rows B
  have aa := self A na ma ca
  have bb := self B nb mb cb
  have aC := bound A C na nc ma ca cc
  have bC := bound B C nb nc mb cb cc
  constructor
  · have rowC := rows C
    have cC := self C nc mc cc
    have aB := bound A B na nb ma ca cb
    have bA := bound B A nb na mb cb ca
    have cA := bound C A nc na mc cc ca
    have cB := bound C B nc nb mc cc cb
    omega
  intro even
  rcases sep with ⟨u,v⟩|⟨D,dc,hd,cd⟩
  · have z (S D : Finset (Fin n)) (no : ∀ i ∈ S, i+1 ∉ D) : (T S D).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨p,q⟩ := mem_filter.mp hi
      exact no i p q
    have ab0 := z A B u
    have ba0 := z B A v
    omega
  · have sa := size A na ca
    have sb := size B nb cb
    have sd := size D (card_pos.mp (by omega)) cd
    have ce : ∀ x ∈ C \ D, K x ⊆ C \ D := by
      intro x hx y hy
      obtain ⟨xc,xd⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨cc x xc hy,fun h => xd (cd y h (sym x y hy))⟩
    have cs := card_sdiff_of_subset dc
    have le := card_le_card dc
    have se := size (C \ D) (card_pos.mp (by omega)) ce
    omega

/-- Chord rows in any rotated labelling exclude the two ordinary neighbours. -/
theorem off_cycle {n : ℕ} [NeZero n] (K : Fin n → Finset (Fin n))
    (red : ∀ i, i+1 ∉ K i) (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (q x y : Fin n) (h : y+q ∈ K (x+q)) : y ≠ x+1 ∧ x ≠ y+1 := by
  constructor
  · rintro rfl
    rw [add_right_comm x 1 q] at h
    exact red _ h
  · rintro rfl
    rw [add_right_comm y 1 q] at h
    exact red _ (sym _ _ h)

/-- Rotating to the longer side of two parallel chords gives an
independent set of two pivots. It suffices to preserve the intervening arc. -/
theorem parallel_free {n : ℕ} [NeZero n] (hn : 5 ≤ n) (K : Fin n → Finset (Fin n))
    (loop : ∀ i, i ∉ K i) (red : ∀ i, i+1 ∉ K i)
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (F : Fin n → SimpleGraph (Fin n))
    (table : ∀ q x y, (F q).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y+q ∈ K (x+q))
    (single : ∀ q, ¬ ∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → (F q).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      (F q).Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) :
    ∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1) := by
  classical
  have side (i j : Fin n) (h : j ∈ K i) (hs : j+1 ∈ K (i+1))
      (far : j ≠ i+1+1) : False := by
    let q := i+1
    let u := j-q
    have uq : u + q = j := sub_add_cancel _ _
    have zu : u ≠ 0 := by
      intro e
      rw [e,zero_add] at uq
      apply red i
      change q ∈ K i
      rwa [uq]
    have ou : u ≠ 1 := by
      intro e
      rw [e,add_comm] at uq
      exact far uq.symm
    have su : 0 ≠ u+1 := by
      intro e
      have he : j = i := by
        calc
          _ = u+1+i := by rw [← uq];unfold q;abel
          _ = i := by rw [← e,zero_add]
      exact loop i (he ▸ h)
    have fm : 2 ≤ u.val := by
      have nz : u.val ≠ 0 := fun he => zu (Fin.ext he)
      have no : u.val ≠ 1 := fun he => ou (Fin.ext
        (he.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm))
      omega
    let I : Finset (Fin n) := {0,u}
    have adj (x : Fin n) : (F q).Adj x (x+1) := (table _ _ _).mpr (Or.inl rfl)
    have hI : ∀ x ∈ I, ∀ y ∈ I, y ≠ x+1 ∧ x ≠ y+1 := by
      simp only [I,mem_insert,mem_singleton]
      rintro x (rfl|rfl) y (rfl|rfl)
      · exact ⟨(adj 0).ne,(adj 0).ne⟩
      · exact ⟨by simpa,su⟩
      · exact ⟨su,by simpa⟩
      · exact ⟨(adj u).ne,(adj u).ne⟩
    have gap : ∀ w : Fin n, 0 < w.val → w.val < u.val → w ∉ I := by
      intro w hw hl
      simp only [I,mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · simp at hw
      · omega
    have dom : ∀ x : Fin n, x ∉ I → u.val ≤ x.val → (x-1 ∈ I ∨ x+1 ∈ I) →
        ∃ y ∈ I, (F q).Adj x y ∧ y ≠ x+1 ∧ x ≠ y+1 := by
      intro x _ hx hxI
      have witness (y : Fin n) (hy : y ∈ I) (ch : y+q ∈ K (x+q)) :
          ∃ z ∈ I, (F q).Adj x z ∧ z ≠ x+1 ∧ x ≠ z+1 :=
        ⟨y,hy,(table _ _ _).mpr (Or.inr (Or.inr ch)),off_cycle K red sym q x y ch⟩
      simp only [I,mem_insert,mem_singleton] at hxI
      rcases hxI with (a|a)|(a|a)
      · have b : x = 1 := sub_eq_zero.mp a
        rw [b] at hx
        have hv : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
        omega
      · apply witness 0 (by simp [I])
        have b := (sub_eq_iff_eq_add.mp a)
        rw [b,add_right_comm u 1 q,uq,zero_add]
        exact sym _ _ hs
      · apply witness u (by simp [I])
        have b : x+q = i := by unfold q;rw [add_comm i,← add_assoc,a,zero_add]
        rw [b,uq]
        exact h
      · have b : x = u-1 := eq_sub_iff_add_eq.mpr a
        rw [b,Fin.val_sub_one_of_ne_zero zu] at hx
        omega
    obtain ⟨p,hp,h0,h1,ha,hl,_,hi⟩ := fixed_arc n (by omega) (F q) adj I (by simp [I])
      hI u.val u.isLt fm gap dom
    exact single q ⟨p,hp,h0,h1,ha,hl,hi⟩
  intro i j hij hs
  by_cases h : j = i+1+1
  · apply side j i (sym _ _ hij) (sym _ _ hs)
    intro e
    have ht : i = i+4 := by
      calc
        _ = j+1+1 := e
        _ = i+(1+1+1+1) := by rw [h];abel
        _ = i+4 := by
          congr 1
          ext
          simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : 2 < n),Nat.mod_eq_of_lt (by omega : 3 < n),
            Nat.mod_eq_of_lt (by omega : 4 < n)]
    have h4 : (0:Fin n) = 4 := add_left_cancel (show i+0 = i+4 by rwa [add_zero])
    have hv := congrArg Fin.val h4
    simp [Nat.mod_eq_of_lt (by omega : 4<n)] at hv
  exact side i j hij hs h

theorem interval_rows {n : ℕ} [NeZero n] (hn : 5 ≤ n) (K : Fin n → Finset (Fin n))
    (_loop : ∀ i, i ∉ K i) (red : ∀ i, i+1 ∉ K i)
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (F : Fin n → SimpleGraph (Fin n))
    (table : ∀ q x y, (F q).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y+q ∈ K (x+q))
    (single : ∀ q, ¬ ∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → (F q).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      (F q).Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) :
    ∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U := by
  intro q m hm1 hm
  rcases interval_cut (by omega : 4 ≤ n) (F q) (fun i => (table _ _ _).mpr (Or.inl rfl))
      m hm1 hm with ⟨p,hp,h0,h1,ha,hl,_,hi⟩|⟨U,hu,gt,cl⟩
  · exact False.elim (single q ⟨p,hp,h0,h1,ha,hl,hi⟩)
  refine ⟨U,hu,gt,?_⟩
  intro i hi j hj e
  have ⟨a,b⟩ := off_cycle K red sym q i j e
  exact cl i hi j hj ((table _ _ _).mpr (Or.inr (Or.inr e))) a b

theorem ordinary_rows {n : ℕ} [NeZero n] (hn : 5 ≤ n) (K : Fin n → Finset (Fin n))
    (cuts : ∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) :
    ∀ i : Fin n, ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ i ∉ U ∧ i+1 ∉ U ∧
      ∀ x ∈ U, K x ⊆ U := by
  intro q
  obtain ⟨U,hu,hg,cl⟩ := cuts q 1 le_rfl (by omega)
  let D := U.image fun x => x+q
  have card : D.card = U.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  refine ⟨D,card ▸ hu,?_,?_,?_⟩
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have e : x = 0 := add_right_cancel (show x+q = 0+q by rwa [zero_add])
    have t := hg x hx
    simp [e] at t
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have e : x = 1 := add_right_cancel (show x+q = 1+q by rw [he,add_comm])
    have t := hg x hx
    simp [e,Nat.mod_eq_of_lt (by omega : 1<n)] at t
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    let j := y-q
    have je : j+q = y := sub_add_cancel y q
    refine mem_image.mpr ⟨j, cl z hz j ?_ (by rwa [je]), je⟩
    rcases Nat.eq_zero_or_pos j.val with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h

theorem orders {n : ℕ} [NeZero n] (hn : 5 ≤ n) (K : Fin n → Finset (Fin n))
    (loop : ∀ i, i ∉ K i) (red : ∀ i, i+1 ∉ K i)
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (F : Fin n → SimpleGraph (Fin n))
    (table : ∀ q x y, (F q).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y+q ∈ K (x+q))
    (single : ∀ q, ¬ ∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → (F q).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      (F q).Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩)
    (k : ℕ) (deg : ∀ i, k ≤ (K i).card) :
    18*k+12 ≤ 5*n ∧ (n % 2 = 0 → 4*k+4 ≤ n) :=
  block_bound K deg loop (fun i h => red i (sym _ _ h))
    (parallel_free hn K loop red sym F table single) sym
    (ordinary_rows hn K (interval_rows hn K loop red sym F table single))

/-- A descending failure certificate on a finite pool. Remove one
unanswered vertex and lift positive ranks on the smaller pool. -/
theorem refusal {X Y : Type} (ask : X → Y → Prop) (reply : Y → X → Prop)
    (x : X) (S : Finset X) (hx : x ∈ S)
    (bad : ∀ U ⊆ S, x ∈ U → ¬ ∀ z ∈ U, ∀ y, ask z y → ∃ w ∈ U, reply y w) :
    ∃ d : X → ℕ, 0 < d x ∧ (∀ z, d z ≤ S.card) ∧
      ∀ z ∈ S, 0 < d z → ∃ y, ask z y ∧ ∀ w ∈ S, reply y w → 0 < d w ∧ d w < d z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := bad S Subset.rfl hx
    push Not at h
    obtain ⟨a,ha,y,hay,block⟩ := h
    have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    by_cases e : x = a
    · refine ⟨fun z => if z = a then 1 else 0, by simp [e],?_,?_⟩
      · intro z
        dsimp only
        split_ifs <;> omega
      · intro z _ hz
        have eq : z = a := by by_contra h; simp [h] at hz
        exact ⟨y,eq ▸ hay,fun w hw r => False.elim (block w hw r)⟩
    have small := erase_ssubset ha
    obtain ⟨d,hx',bound,step⟩ := ih (S.erase a) small (mem_erase.mpr ⟨e,hx⟩)
      (fun U hu => bad U (Subset.trans hu (erase_subset _ _)))
    let D (z : X) := if z = a then 1 else if d z = 0 then 0 else d z + 1
    have up (z : X) (hz : z ≠ a) (hp : 0 < d z) : D z = d z + 1 := by
      simp [D,hz,hp.ne']
    refine ⟨D,by rw [up x e hx'];omega,?_,?_⟩
    · intro z
      have l := bound z
      have lt := card_lt_card small
      unfold D
      split_ifs <;> omega
    · intro z hz hp
      by_cases eq : z = a
      · exact ⟨y,eq ▸ hay,fun w hw r => False.elim (block w hw r)⟩
      have p : 0 < d z := Nat.pos_of_ne_zero (fun h => by simp [D,eq,h] at hp)
      obtain ⟨b,hb,first⟩ := step z (mem_erase.mpr ⟨eq,hz⟩) p
      refine ⟨b,hb,?_⟩
      intro w hw hr
      rw [up z eq p]
      by_cases wa : w = a
      · simp [D,wa,p]
      have ⟨wpos,lt⟩ := first w (mem_erase.mpr ⟨wa,hw⟩) hr
      rw [up w wa wpos]
      omega

theorem ranks {n : ℕ} [NeZero n] (hn : 5 ≤ n) (K : Fin n → Finset (Fin n))
    (_loop : ∀ i, i ∉ K i) (red : ∀ i, i+1 ∉ K i)
    (sym : ∀ i j, j ∈ K i → i ∈ K j)
    (F : Fin n → SimpleGraph (Fin n))
    (table : ∀ q x y, (F q).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y+q ∈ K (x+q))
    (single : ∀ q, ¬ ∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → (F q).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      (F q).Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) :
    ∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z := by
  classical
  intro q S h0 stable m hm2 hm gap
  let ask (z y : Fin n) := m ≤ y.val ∧ (z = y-1 ∨ z = y+1)
  let reply (y w : Fin n) := w+q ∈ K (y+q)
  have bad : ∀ U ⊆ S, 0 ∈ U → ¬ ∀ z ∈ U, ∀ y, ask z y → ∃ w ∈ U, reply y w := by
    intro U hs hu cl
    have adj (x : Fin n) : (F q).Adj x (x+1) := (table _ _ _).mpr (Or.inl rfl)
    have dom : ∀ y : Fin n, y ∉ U → m ≤ y.val → (y-1 ∈ U ∨ y+1 ∈ U) →
        ∃ w ∈ U, (F q).Adj y w ∧ w ≠ y+1 ∧ y ≠ w+1 := by
      intro y _ hy hnbr
      have a : ∃ w ∈ U, reply y w := by
        rcases hnbr with h|h
        · exact cl _ h y ⟨hy,Or.inl rfl⟩
        · exact cl _ h y ⟨hy,Or.inr rfl⟩
      obtain ⟨w,hw,h⟩ := a
      exact ⟨w,hw,(table _ _ _).mpr (Or.inr (Or.inr h)),off_cycle K red sym q y w h⟩
    obtain ⟨p,hp,ha,hb,he,hl,_,hi⟩ := fixed_arc n (by omega) (F q) adj U hu
      (fun i a j b => stable i (hs a) j (hs b)) m hm hm2
      (fun i a b h => gap i a b (hs h)) dom
    exact single q ⟨p,hp,ha,hb,he,hl,hi⟩
  obtain ⟨d,hx,b,step⟩ := refusal ask reply 0 S h0 bad
  refine ⟨d,hx,b,?_⟩
  intro z hz hp
  obtain ⟨y,⟨a,c⟩,s⟩ := step z hz hp
  exact ⟨y,a,c,s⟩

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

private lemma cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := hcyc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hcyc.nodup_dropLast_support
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_dl : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, hlen_sup]; omega
  have hmem_dl : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := hham w
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hsplit : c.support = c.support.dropLast ++ [c.support.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have hlast : c.support.getLast hne = v := Walk.getLast_support c
      have hpos : 0 < c.support.dropLast.length := by rw [hlen_dl]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hne, Walk.head_support c]
      have hmem : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem hpos)
      rw [hlast]
      exact hmem
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [hmem_dl w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, hlen_dl] at h2
    exact h2
  have hn3 : 3 ≤ Fintype.card V := hcard ▸ h3
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt) :=
    fun _ => rfl
  have hgetVert_eq : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [he_def, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have hlast_eq : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [hlen_sup]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [hlen_dl]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (he_def ⟨0, by omega⟩).symm
  have hfin_last : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V), h]
  have hfin_lt : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
      Nat.mod_eq_of_lt hlt]
  have hadj : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have hi_len : i.val < c.length := by rw [hcard]; exact i.isLt
    have hadj_i := c.adj_getVert_succ hi_len
    rw [hgetVert_eq i.val i.isLt] at hadj_i
    by_cases hlast : i.val + 1 = Fintype.card V
    · have hi1 := hfin_last i hlast
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hlast, hi1]; exact hlast_eq
      rwa [hgv] at hadj_i
    · have hi_lt : i.val + 1 < Fintype.card V := by omega
      have hi1 := hfin_lt i hi_lt
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hi1]; exact hgetVert_eq (i.val + 1) hi_lt
      rwa [hgv] at hadj_i
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have hiV : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, hiV⟩, ?_⟩
      rw [← hs, hgetVert_eq i hiV]
      by_cases hlast : i + 1 = Fintype.card V
      · have hi1 := hfin_last ⟨i, hiV⟩ hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt ⟨i, hiV⟩ hi_lt
        rw [hi1, hgetVert_eq (i + 1) hi_lt]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, hgetVert_eq i.val i.isLt]
      by_cases hlast : i.val + 1 = Fintype.card V
      · have hi1 := hfin_last i hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt i hi_lt
        rw [hi1, hgetVert_eq (i.val + 1) hi_lt]
  exact ⟨hn3, e, hadj, hedges⟩

/-- A nonidentity permutation which starts with 0,1 gives a second tour
when all its consecutive pairs, including the last and first, are edges. -/
theorem lift_perm {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v)
    (e : Fin n ≃ V)
    (he_edges : ∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin n, s(x, y) = s(e i, e (i+1)))
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp0 : p ⟨0, by omega⟩ = 0) (hp1 : p ⟨1, by omega⟩ = 1)
    (hp_adj : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (e (p ⟨i, by omega⟩)) (e (p ⟨i + 1, hi⟩)))
    (hp_last : G.Adj (e (p ⟨n - 1, by omega⟩)) (e 0))
    (changed : ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  obtain ⟨i_diff,hi_diff_lt,hi_diff⟩ := changed
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have hl_ne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hl_len : l.length = n := by simp [l]
  have hl_nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn]
    exact hp_adj i hi
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  have hhead : l.head hl_ne = e ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn, hp0]
    rfl
  have hlast : l.getLast hl_ne = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, hl_len, List.getElem_ofFn]
  have hadj_close : G.Adj (l.head hl_ne) (l.getLast hl_ne) := by
    rw [hhead, hlast]
    exact hp_last.symm
  let c' : G.Walk (l.head hl_ne) (l.head hl_ne) := Walk.cons hadj_close q.reverse
  have hc'_edge_not : s(l.head hl_ne, l.getLast hl_ne) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, heq⟩
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn] at heq
    rw [hhead, hlast] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := hp0.symm ▸ e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
  have hc'_cyc : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, hc'_edge_not⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr hl_nodup
  have hc'_ham : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have hp_bij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp hp_bij).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head hl_ne, c', ⟨hc'_cyc, hc'_ham⟩, ?_⟩
  intro hfin
  have hedge_sub : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    have hmem : s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) ∈ c'.edges.toFinset := by
      rw [List.mem_toFinset]
      simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
      right
      refine ⟨i, by rw [hl_len]; exact hi, ?_⟩
      simp [l]
    rw [hfin, List.mem_toFinset] at hmem
    exact (he_edges _ _).mp hmem
  have hp_eq_id : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hk0)) with rfl | hk1
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have hk_m1 : k - 1 < k := by omega
          have hk_m2 : k - 2 < k := by omega
          have hpm1 := ih (k - 1) hk_m1 (by omega)
          have hpm2 := ih (k - 2) hk_m2 (by omega)
          obtain ⟨j, hj⟩ := hedge_sub (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have hstep : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [hpm1] at hstep
          rcases hstep with hplus | hminus
          · have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [hplus, Fin.ext_iff, Fin.val_add, h1val]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have hkp : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) hminus
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this; omega)]
                simp; omega
              exact hv
            have heq := hp_inj (hkp.trans hpm2.symm)
            have hval := congrArg Fin.val heq
            simp at hval; omega
  exact hi_diff (hp_eq_id i_diff hi_diff_lt)

/-- Extract only chord rows. Row sizes are exact, including for irregular
graphs. The two families of certificates are necessary for uniqueness. -/
theorem cycle_table {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v) (hc : IsHamiltonCycle G c)
    [NeZero (Fintype.card V)] (hn : 5 ≤ Fintype.card V)
    (singleTour : ¬ ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset) :
    let n := Fintype.card V
    ∃ (e : Fin n ≃ V) (K : Fin n → Finset (Fin n)),
      (∀ i, (K i).card + 2 = G.degree (e i)) ∧
      (∀ i, i ∉ K i) ∧ (∀ i, i+1 ∉ K i) ∧ (∀ i j, j ∈ K i → i ∈ K j) ∧
      (∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1)) ∧
      (∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) ∧
      (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z) ∧
      ¬ (let edge := fun q x y : Fin n => y = x+1 ∨ x = y+1 ∨ y+q ∈ K (x+q)
      ∃ (q : Fin n) (p : Fin n → Fin n), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i, edge q (p i) (p (i+1))) ∧ ∃ i, p i ≠ i) := by
  classical
  obtain ⟨_, e₀, hadj₀, hedges₀⟩ := cycle_indexing G v c hc
  let n := Fintype.card V
  change 5 ≤ n at hn
  let K (i : Fin n) := univ.filter fun j : Fin n =>
    G.Adj (e₀ i) (e₀ j) ∧ j ≠ i+1 ∧ i ≠ j+1
  have mem (i j : Fin n) :
      j ∈ K i ↔ G.Adj (e₀ i) (e₀ j) ∧ j ≠ i+1 ∧ i ≠ j+1 := by simp [K]
  have loop (i : Fin n) : i ∉ K i := fun h => ((mem _ _).mp h).1.ne rfl
  have red (i : Fin n) : i+1 ∉ K i := fun h => ((mem _ _).mp h).2.1 rfl
  have sym (i j : Fin n) (h : j ∈ K i) : i ∈ K j := by
    have ⟨ha,hb,hc⟩ := (mem _ _).mp h
    exact (mem _ _).mpr ⟨ha.symm,hc,hb⟩
  have deg (i : Fin n) : (K i).card + 2 = G.degree (e₀ i) := by
    have distinct : i+1 ≠ i-1 := by
      intro e
      have ha := congrArg (· + (1:Fin n)) e
      rw [sub_add_cancel,add_assoc] at ha
      have he : (1 : Fin n)+1 = 0 :=
        add_left_cancel (show i+(1+1) = i+0 by rwa [add_zero])
      have hv := congrArg Fin.val he
      simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_eq_of_lt (by omega : 2<n)] at hv
    have lo : i-1 ∉ K i := fun h => ((mem _ _).mp h).2.2 (sub_add_cancel i 1).symm
    let N := univ.filter (fun j => G.Adj (e₀ i) (e₀ j))
    have eq : N = insert (i+1) (insert (i-1) (K i)) := by
      ext j
      simp only [N,mem_filter,mem_univ,true_and,mem_insert,mem]
      constructor
      · intro h
        by_cases a : j = i+1
        · exact Or.inl a
        right
        by_cases b : i = j+1
        · exact Or.inl (eq_sub_iff_add_eq.mpr b.symm)
        exact Or.inr ⟨h,a,b⟩
      · rintro (rfl|rfl|a)
        · exact hadj₀ _
        · have h := hadj₀ (i-1)
          rw [sub_add_cancel] at h
          exact h.symm
        · exact a.1
    have cn : N.card = (G.neighborFinset (e₀ i)).card := by
      refine card_bij (fun x _ => e₀ x) ?_ ?_ ?_
      · intro x hx
        rw [mem_neighborFinset]; exact (mem_filter.mp hx).2
      · exact fun _ _ _ _ h => e₀.injective h
      · intro y hy
        rw [mem_neighborFinset] at hy
        obtain ⟨x,rfl⟩ := e₀.surjective y
        exact ⟨x,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
    rw [eq,card_insert_of_notMem (by simp [distinct,red]),card_insert_of_notMem lo,
      card_neighborFinset_eq_degree] at cn
    exact cn
  let F := fun q : Fin n => SimpleGraph.comap (fun x => e₀ (x+q)) G
  have table (q x y : Fin n) : (F q).Adj x y ↔ y=x+1 ∨ x=y+1 ∨ y+q ∈ K (x+q) := by
    change G.Adj (e₀ (x+q)) (e₀ (y+q)) ↔ _
    have a : y+q = x+q+1 ↔ y=x+1 := by rw [add_right_comm x q 1, add_left_inj]
    have b : x+q = y+q+1 ↔ x=y+1 := by rw [add_right_comm y q 1, add_left_inj]
    rw [mem,ne_eq,ne_eq,a,b]
    constructor
    · tauto
    · rintro (e|e|h)
      · rw [a.mpr e];exact hadj₀ _
      · rw [b.mpr e];exact (hadj₀ _).symm
      · exact h.1
  have single : ∀ q, ¬ ∃ p : Fin n → Fin n, Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → (F q).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      (F q).Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
    rintro i₀ ⟨p,hp,h0,h1,ha,hl,hi⟩
    let rotEquiv : Fin n ≃ Fin n :=
      ⟨fun i => i + i₀, fun i => i - i₀, fun i => add_sub_cancel_right i i₀, fun i => sub_add_cancel i i₀⟩
    let e : Fin n ≃ V := rotEquiv.trans e₀
    have he_edges : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1)) := by
      intro x y
      rw [hedges₀ x y]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j - i₀, ?_⟩
        dsimp only [e, Equiv.trans_apply, rotEquiv, Equiv.coe_fn_mk]
        have h1 : j - i₀ + i₀ = j := sub_add_cancel j i₀
        have h2 : j - i₀ + 1 + i₀ = j + 1 := by abel
        rw [h1, h2, hj]
      · rintro ⟨i, hi⟩
        refine ⟨i + i₀, ?_⟩
        dsimp only [e, Equiv.trans_apply, rotEquiv, Equiv.coe_fn_mk] at hi
        have h2 : i + 1 + i₀ = i + i₀ + 1 := by abel
        rwa [h2] at hi
    exact singleTour (lift_perm (by omega : 4 ≤ n) G v c e he_edges p hp h0 h1 ha hl hi)
  refine ⟨e₀,K,deg,loop,red,sym,parallel_free hn K loop red sym F table single,
    interval_rows hn K loop red sym F table single,ranks hn K loop red sym F table single,?_⟩
  rintro ⟨q,p,hp,h0,h1,ha,i,hi⟩
  have he (j : Fin n) : (F q).Adj (p j) (p (j+1)) := (table _ _ _).mpr (ha j)
  refine single q ⟨p,hp,h0,?_,?_,?_,i.val,i.isLt,hi⟩
  · have t : (⟨1,by omega⟩ : Fin n) = 1 := by
      ext; simp [Nat.mod_eq_of_lt (by omega : 1<n)]
    rwa [t]
  · intro j hj
    have t : (⟨j,by omega⟩ : Fin n)+1 = ⟨j+1,hj⟩ := by
      ext; simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_eq_of_lt hj]
    exact t ▸ he ⟨j,by omega⟩
  · have t : (⟨n-1,by omega⟩ : Fin n)+1 = 0 := by
      ext; simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 1<n)]
      rw [Nat.sub_add_cancel (by omega : 1≤n),Nat.mod_self]
    have h := he ⟨n-1,by omega⟩
    rwa [t,h0] at h

/-- A degree–order test for any Hamiltonian graph, regular or not.
For instance minimum degree six forces a second tour below 17 vertices
at odd order and below 20 at even order. -/
theorem small_order {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v) (hc : IsHamiltonCycle G c)
    (k : ℕ) (hk : 2 ≤ k) (deg : ∀ w, k+2 ≤ G.degree w)
    (cutoff : 5*Fintype.card V < 18*k+12 ∨
      (Fintype.card V % 2 = 0 ∧ Fintype.card V < 4*k+4)) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  have : Nonempty V := ⟨v⟩
  have hn : 5 ≤ Fintype.card V := by
    have h := G.degree_lt_card_verts v
    have hv := deg v
    omega
  by_contra h
  obtain ⟨e,K,row,loop,red,sym,shift,cuts,_⟩ := cycle_table G v c hc hn h
  have lower (i : Fin (Fintype.card V)) : k ≤ (K i).card := by
    have a := deg (e i)
    rw [← row] at a
    omega
  have ⟨a,b⟩ := block_bound K lower loop (fun i e => red i (sym _ _ e)) shift sym
    (ordinary_rows hn K cuts)
  rcases cutoff with lt|⟨ev,lt⟩
  · exact lt.not_ge a
  · exact lt.not_ge (b ev)

end ArcSwitch

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1
open ArcSwitch SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

/-- Even order. Here k is the number of chords at each vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), Even k → 4 ≤ k → k ≤ 14 →
    n % 2 = 0 → 4*k+4 ≤ n →
    ∀ K : Fin n → Finset (Fin n), (∀ i, (K i).card = k) →
      (∀ i, i ∉ K i) → (∀ i, i+1 ∉ K i) → (∀ i j, j ∈ K i → i ∈ K j) →
      (∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1)) →
      (∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) →
      (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z) →
      let edge := fun q x y : Fin n => y = x+1 ∨ x = y+1 ∨ y+q ∈ K (x+q)
      ∃ (q : Fin n) (p : Fin n → Fin n), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i, edge q (p i) (p (i+1))) ∧ ∃ i, p i ≠ i

/-- Odd order. An interval is indexed from a rotated origin q. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ), Even k → 4 ≤ k → k ≤ 14 →
    n % 2 = 1 → 18*k+12 ≤ 5*n →
    ∀ K : Fin n → Finset (Fin n), (∀ i, (K i).card = k) →
      (∀ i, i ∉ K i) → (∀ i, i+1 ∉ K i) → (∀ i j, j ∈ K i → i ∈ K j) →
      (∀ i, ∀ j ∈ K i, j+1 ∉ K (i+1)) →
      (∀ (q : Fin n) (m : ℕ), 1 ≤ m → m+1 < n →
      ∃ U : Finset (Fin n), U.card % 2 = 1 ∧ (∀ i ∈ U, m < i.val) ∧
        ∀ i ∈ U, ∀ j : Fin n, (j = 0 ∨ m ≤ j.val) → j+q ∈ K (i+q) → j ∈ U) →
      (∀ (q : Fin n) (S : Finset (Fin n)), 0 ∈ S →
      (∀ i ∈ S, ∀ j ∈ S, j ≠ i+1 ∧ i ≠ j+1) →
      ∀ m : ℕ, 2 ≤ m → m < n → (∀ i : Fin n, 0 < i.val → i.val < m → i ∉ S) →
        ∃ d : Fin n → ℕ, 0 < d 0 ∧ (∀ z, d z ≤ S.card) ∧
          ∀ z ∈ S, 0 < d z → ∃ y : Fin n, m ≤ y.val ∧ (z = y-1 ∨ z = y+1) ∧
            ∀ w ∈ S, w+q ∈ K (y+q) → 0 < d w ∧ d w < d z) →
      let edge := fun q x y : Fin n => y = x+1 ∨ x = y+1 ∨ y+q ∈ K (x+q)
      ∃ (q : Fin n) (p : Fin n → Fin n), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i, edge q (p i) (p (i+1))) ∧ ∃ i, p i ≠ i

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2.H2 := by
  intro evenCase oddCase V _ _ G _ r he hr hmax reg v c hc
  have : Nonempty V := ⟨v⟩
  have hn : 5 ≤ Fintype.card V := by
    have h := G.degree_lt_card_verts v
    rw [reg.degree_eq v] at h
    omega
  by_contra single
  obtain ⟨e,K,deg,loop,red,sym,shift,cuts,ranking,no⟩ := cycle_table G v c hc hn single
  let k := r-2
  have ek : Even k := by rw [Nat.even_iff] at he ⊢;unfold k;omega
  have hk : 4 ≤ k := by unfold k;omega
  have ku : k ≤ 14 := by unfold k;omega
  have row (i : Fin (Fintype.card V)) : (K i).card = k := by
    have a := deg i
    rw [reg.degree_eq] at a
    unfold k
    omega
  obtain ⟨lo,loev⟩ := block_bound (k:=k) K (fun i => (row i).ge) loop
    (fun i h => red i (sym _ _ h)) shift sym (ordinary_rows hn K cuts)
  apply no
  rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with ev|od
  · exact evenCase _ k ek hk ku ev (loev ev) K row loop red sym shift cuts ranking
  · exact oddCase _ k ek hk ku od lo K row loop red sym shift cuts ranking

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2_H2_R1
