import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R3
import Mathlib

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R3.H2.R1 of step LovaszPlummerConjecture.sheehan_conjecture.R3.H2
-- Credit: @minimumnz
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LovaszPlummerConjecture.lean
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
# Combining subgraphs to force a second Hamilton cycle

Write the given spanning cycle in cyclic order, and keep its edge 0—1.
Rows are spanning subgraphs H between this rim and the ambient graph G.
Columns are pairs (t,B) with t outside the neighbours of zero. B contains
0—1, has degree one at 0 and t, and degree two elsewhere. It need not
be connected. A row hits a column if B ≤ H and H has even degree at t.

If the tour is unique, some *single* selection D of columns has, in
every row H, hit count congruent to deg_H(n−1) modulo two. This follows
by counting open paths in Thomason's rotation graph, then keeping only
the degree patterns with odd multiplicity in the ambient graph. In
particular, paths closing in G but not in H cannot contribute.

Thus one can add rows over the field of two elements. If every column
cancels while the right sides sum to one, there is a second tour.
Theorem parity_certificate works for any rim, with no regularity,
no connectedness assumption on columns, and no path enumeration.

Small example for the general test. On a decagon add 6—9, 2—5, 1—7,
0—2 and 0—3. Use three rows containing the rim and respectively
{6—9}, {6—9, 2—5}, {6—9, 1—7}. The first hits the columns with B
obtained by deleting 9—0 and either 5—6 or 6—7, then inserting 6—9.
Each of these two columns is hit in just one more row. The right sides
are all one. A second tour is 0,1,7,8,9,6,5,4,3,2,0.

The rotation, enumeration and walk arguments adapt the two credited
OPG proofs above. The remaining two problems impose the equations at
every oriented edge. They ask for an alternative cyclic order in the
surviving even and odd cases, without assuming the linear test complete.
-/

open SimpleGraph Finset
open scoped Classical
namespace RimParity

/-- Fix the first edge. In *any* spanning subgraph H retaining the rim,
count the nonclosing paths whose endpoint has even degree in H. Here
nonclosing means even the ambient graph G cannot close the path.
The parity of this count is prescribed by a single degree at the other
end of the original open rim. -/
theorem rotation_balance {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (G H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hc : ∀ i : Fin n, H.Adj i (i+1))
    (unique : ∀ P : Fin n → Fin n,
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) →
      G.Adj (P ⟨n-1,by omega⟩) 0 → P = (fun i => i))
    (le : H ≤ G) :
    ((univ.filter fun P : Fin n → Fin n =>
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) ∧
      ¬ G.Adj (P ⟨n-1,by omega⟩) 0 ∧ H.degree (P ⟨n-1,by omega⟩) % 2 = 0).card) % 2 =
        H.degree ⟨n-1,by omega⟩ % 2 := by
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
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))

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
      exact (hP.2.2.2 k (by omega)).symm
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
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_⟩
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
        exact hP.2.2.2 i hi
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
          have hchain := (hP.2.2.2 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2
          ext
          dsimp
          omega
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      fun i hi => ?_⟩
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
      (Odd (L.degree P) ↔
        if H.Adj (P.1 ⟨n-1,by omega⟩) 0 then H.degree (P.1 ⟨n-1,by omega⟩) % 2 = 1
        else H.degree (P.1 ⟨n-1,by omega⟩) % 2 = 0) := by
    intro P
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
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
      have z44 := (P.2.2.2.2 (n - 2) (by omega)).symm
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
    change Odd K_idx.card ↔ if H.Adj z 0 then H.degree z % 2 = 1 else H.degree z % 2 = 0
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
      simp only [hadj0, ↓reduceIte, Nat.odd_iff]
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
      have hzpos := Finset.card_pos.mpr (show S_idx.Nonempty from ⟨z24,z48⟩)
      rw [z60] at hzpos
      simp only [hadj0, ↓reduceIte, Nat.odd_iff]
      omega
  let last : Fin n := ⟨n-1,by omega⟩
  have close : H.Adj last 0 := by
    have h : last + 1 = 0 := by
      ext
      simp [last, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact h ▸ hc last
  have iff0 (P : LVert) : G.Adj (P.1 last) 0 ↔ P = P0 := by
    exact ⟨fun h => Subtype.ext (unique _ P.2 h), fun h => by
      rw [h]; exact le close⟩
  let A := univ.filter fun P : LVert => Odd (L.degree P)
  have even : A.card % 2 = 0 := Nat.even_iff.mp L.even_card_odd_degree_vertices
  have base : P0 ∈ A ↔ H.degree last % 2 = 1 := by
    unfold A
    rw [mem_filter, hdeg_char]
    change _ ∧ (if H.Adj last 0 then H.degree last % 2 = 1 else H.degree last % 2 = 0) ↔ _
    simp [close]
  have eq : ((univ.filter fun P : Fin n → Fin n =>
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) ∧
      ¬ G.Adj (P last) 0 ∧ H.degree (P last) % 2 = 0).card) = (A.erase P0).card := by
    symm
    apply card_bij (fun P _ => P.1)
    · intro P h
      obtain ⟨ne,mem⟩ := mem_erase.mp h
      have ng : ¬ G.Adj (P.1 last) 0 := mt (iff0 P).mp ne
      have nh : ¬ H.Adj (P.1 last) 0 := fun hu => ng (le hu)
      have hp := (hdeg_char P).mp (mem_filter.mp mem).2
      exact mem_filter.mpr ⟨mem_univ _, P.2.1,P.2.2.1,P.2.2.2.1,P.2.2.2.2,ng,
        by rwa [if_neg nh] at hp⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro P h
      obtain ⟨_,inj,h0,h1,path,ng,d⟩ := mem_filter.mp h
      let Q : LVert := ⟨P,inj,h0,h1,path⟩
      have nh : ¬ H.Adj (Q.1 last) 0 := fun h => ng (le h)
      exact ⟨Q,mem_erase.mpr ⟨mt (iff0 Q).mpr ng,mem_filter.mpr
        ⟨mem_univ _,(hdeg_char Q).mpr (by rw [if_neg nh]; exact d)⟩⟩,rfl⟩
  rw [eq]
  by_cases hm : P0 ∈ A
  · have h := base.mp hm
    have hp := card_pos.mpr (show A.Nonempty from ⟨_,hm⟩)
    rw [card_erase_of_mem hm]
    change _ = H.degree last % 2
    omega
  · have h := mt base.mpr hm
    rw [erase_eq_of_notMem hm, even]
    change _ = H.degree last % 2
    omega

/-- Keep the rows with odd multiplicity. The same choice works for every
predicate on the rows, so it survives arbitrary later restrictions. -/
theorem odd_rows {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :
    ∃ D ⊆ s.image f, ∀ p : β → Prop, ∀ [DecidablePred p],
      (D.filter p).card % 2 = (s.filter fun a => p (f a)).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, fun p _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨D,sub,hD⟩ := ih
    rw [image_insert]
    by_cases hm : f a ∈ D
    · refine ⟨D.erase (f a), (erase_subset _ _).trans (sub.trans (subset_insert _ _)), ?_⟩
      intro p dec
      have hp := hD p
      have hn : a ∉ s.filter (fun a => p (f a)) := fun h => ha (mem_filter.mp h).1
      rw [filter_insert, filter_erase]
      by_cases h : p (f a)
      · have ht := mem_filter.mpr ⟨hm,h⟩
        have hpos := card_pos.mpr (show (D.filter p).Nonempty from ⟨_,ht⟩)
        rw [if_pos h,card_insert_of_notMem hn,card_erase_of_mem ht]
        omega
      · have ht : f a ∉ D.filter p := fun ht => h (mem_filter.mp ht).2
        rw [if_neg h,erase_eq_of_notMem ht]
        exact hp
    · refine ⟨insert (f a) D, insert_subset_insert _ sub, ?_⟩
      intro p dec
      have hp := hD p
      have hn : a ∉ s.filter (fun a => p (f a)) := fun h => ha (mem_filter.mp h).1
      have ht : f a ∉ D.filter p := fun h => hm (mem_filter.mp h).1
      rw [filter_insert,filter_insert]
      by_cases h : p (f a)
      · rw [if_pos h,if_pos h,card_insert_of_notMem hn,card_insert_of_notMem ht]
        omega
      · rw [if_neg h,if_neg h]
        exact hp

/-- The incidence pattern records degrees, without testing connectivity. -/
theorem row_degrees {n : ℕ} [NeZero n] (hn : 4 ≤ n) (P : Fin n → Fin n)
    (inj : Function.Injective P) (h0 : P ⟨0,by omega⟩ = 0)
    (B : SimpleGraph (Fin n)) (hb : B = SimpleGraph.map P (pathGraph n)) (x : Fin n) :
    B.degree x =
      if x = 0 ∨ x = P ⟨n-1,by omega⟩ then 1 else 2 := by
  classical
  let inst : Fintype (B.neighborSet x) := inferInstance
  change @SimpleGraph.degree _ B x inst = _
  subst B
  let e := Equiv.ofBijective P ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  obtain ⟨i, rfl⟩ := e.surjective x
  trans (pathGraph n).degree i
  · exact @SimpleGraph.Iso.degree_eq _ _ _ _ (SimpleGraph.Iso.map e (pathGraph n)) i _ inst
  have fst : e i = 0 ↔ i.val = 0 := by
    change P i = 0 ↔ _
    rw [← h0,inj.eq_iff]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have lst : e i = P ⟨n-1,by omega⟩ ↔ i.val = n-1 := by
    rw [show e i = P i from rfl,inj.eq_iff]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  simp only [fst,lst]
  rw [← card_neighborFinset_eq_degree]
  by_cases h : i.val = 0
  · have he : (pathGraph n).neighborFinset i = {⟨1,by omega⟩} := by
      ext j
      rw [mem_neighborFinset,pathGraph_adj,mem_singleton,Fin.ext_iff]
      dsimp
      omega
    simp [he,h]
  by_cases h' : i.val = n-1
  · have he : (pathGraph n).neighborFinset i = {⟨n-2,by omega⟩} := by
      ext j
      rw [mem_neighborFinset,pathGraph_adj,mem_singleton,Fin.ext_iff]
      dsimp
      omega
    simp [he,h']
  have he : (pathGraph n).neighborFinset i =
      {⟨i.val-1,by omega⟩,⟨i.val+1,by omega⟩} := by
    ext j
    rw [mem_neighborFinset,pathGraph_adj,mem_insert,mem_singleton,Fin.ext_iff,Fin.ext_iff]
    dsimp
    omega
  have ne : (⟨i.val-1,by omega⟩ : Fin n) ≠ ⟨i.val+1,by omega⟩ := by
    simp only [Ne,Fin.ext_iff]; omega
  simp [he,ne,h,h']

theorem row_le {n : ℕ} (P : Fin n → Fin n) (inj : Function.Injective P)
    (H : SimpleGraph (Fin n)) :
    SimpleGraph.map P (pathGraph n) ≤ H ↔
    ∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i+1,hi⟩) := by
  rw [show SimpleGraph.map P (pathGraph n) ≤ H ↔
    pathGraph n ≤ SimpleGraph.comap P H from map_le_iff_le_comap ⟨P,inj⟩ _ _]
  constructor
  · intro h i hi
    exact h (pathGraph_adj.mpr (Or.inl rfl) :
      (pathGraph n).Adj (⟨i,by omega⟩ : Fin n) ⟨i+1,hi⟩)
  · intro h a b e
    rw [comap_adj]
    rcases pathGraph_adj.mp e with ab|ba
    · have hb := b.isLt
      rw [← ab] at hb
      exact (show (⟨a.val+1,hb⟩ : Fin n) = b from Fin.ext ab) ▸ h a.val hb
    · have ha := a.isLt
      rw [← ba] at ha
      exact (show (⟨b.val+1,ha⟩ : Fin n) = a from Fin.ext ba) ▸ (h b.val ha).symm

/-- A single binary linear feasibility problem. There is no connectivity
condition on its columns. Every subgraph H giving a row uses the same D. -/
theorem parity_table {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (G : SimpleGraph (Fin n))
    (single : ∀ P : Fin n → Fin n,
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) →
      G.Adj (P ⟨n-1,by omega⟩) 0 → P = (fun i => i)) :
    ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
      (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
        ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
      ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
        (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
          H.degree ⟨n-1,by omega⟩ % 2 := by
  classical
  let last : Fin n := ⟨n-1,by omega⟩
  let A := univ.filter fun P : Fin n → Fin n =>
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) ∧
      ¬ G.Adj (P last) 0
  let row (P : Fin n → Fin n) := (P last, SimpleGraph.map P (pathGraph n))
  obtain ⟨D,sub,odd⟩ := odd_rows A row
  refine ⟨D,?_,?_⟩
  · intro a ha
    obtain ⟨P,hP,rfl⟩ := mem_image.mp (sub ha)
    obtain ⟨_,inj,h0,h1,path,ng⟩ := mem_filter.mp hP
    have first : (pathGraph n).Adj (⟨0,by omega⟩ : Fin n) ⟨1,by omega⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    have h : (SimpleGraph.map P (pathGraph n)).Adj (P ⟨0,by omega⟩) (P ⟨1,by omega⟩) :=
      (SimpleGraph.map_adj_apply (f := ⟨P,inj⟩)).mpr first
    rw [h0,h1] at h
    refine ⟨?_,?_,ng,(row_le P inj G).mpr path,h,row_degrees hn4 P inj h0 _ rfl⟩
    · intro eq
      have hh := congrArg Fin.val (inj (eq.trans h0.symm))
      dsimp [last] at hh
      omega
    · intro eq
      have hh := congrArg Fin.val (inj (eq.trans h1.symm))
      dsimp [last] at hh
      omega
  · intro H le hc
    have unique : ∀ P : Fin n → Fin n,
        Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) →
        G.Adj (P last) 0 → P = (fun i => i) := by
      rintro P ⟨inj,h0,h1,path⟩
      exact single P ⟨inj,h0,h1,fun i hi => le (path i hi)⟩
    rw [odd (fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0)]
    refine Eq.trans ?_ (rotation_balance hn4 G H hc unique le)
    congr 2
    ext P
    rw [mem_filter,mem_filter,mem_filter]
    change ((_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ SimpleGraph.map P (pathGraph n) ≤ H ∧
        H.degree (P last) % 2 = 0) ↔ _
    constructor
    · rintro ⟨⟨hu,inj,h0,h1,_,ng⟩,sub,hd⟩
      exact ⟨hu,inj,h0,h1,(row_le P inj H).mp sub,ng,hd⟩
    · rintro ⟨hu,inj,h0,h1,path,ng,hd⟩
      exact ⟨⟨hu,inj,h0,h1,fun i hi => le (path i hi),ng⟩,
        (row_le P inj H).mpr path,hd⟩

/-- A certificate need only count degree patterns. Allowing disconnected
patterns enlarges the column set and keeps verification elementary.
No host graph in the family needs to pass the test separately. -/
theorem parity_certificate {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (G : SimpleGraph (Fin n))
    (F : Finset (SimpleGraph (Fin n)))
    (hosts : ∀ H ∈ F, H ≤ G ∧ ∀ i, H.Adj i (i+1))
    (odd : (∑ H ∈ F, H.degree ⟨n-1,by omega⟩) % 2 = 1)
    (cancel : ∀ (t : Fin n) (B : SimpleGraph (Fin n)), t ≠ 0 → t ≠ 1 →
      ¬ G.Adj t 0 → B ≤ G → B.Adj 0 1 →
      (∀ x, B.degree x = if x = 0 ∨ x = t then 1 else 2) →
      (F.filter fun H => B ≤ H ∧ H.degree t % 2 = 0).card % 2 = 0) :
    ∃ P : Fin n → Fin n,
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) ∧
      G.Adj (P ⟨n-1,by omega⟩) 0 ∧ P ≠ (fun i => i) := by
  classical
  by_contra bad
  have only : ∀ P : Fin n → Fin n,
      Function.Injective P ∧ P ⟨0, by omega⟩ = 0 ∧ P ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)) →
      G.Adj (P ⟨n-1,by omega⟩) 0 → P = (fun i => i) := by
    rintro P ⟨inj,h0,h1,path⟩ close
    exact Classical.byContradiction fun ne => bad ⟨P,inj,h0,h1,path,close,ne⟩
  obtain ⟨D,allowed,tab⟩ := parity_table hn4 G only
  have even : (∑ H ∈ F, H.degree ⟨n-1,by omega⟩ : ℕ) ≡ 0 [MOD 2] := by
    let hit (a : Fin n × SimpleGraph (Fin n)) (H : SimpleGraph (Fin n)) :=
      a.2 ≤ H ∧ H.degree a.1 % 2 = 0
    have aux : (∑ H ∈ F, H.degree ⟨n-1,by omega⟩ : ℕ) ≡
        ∑ H ∈ F, (D.filter fun a => hit a H).card [MOD 2] := by
      apply Nat.ModEq.sum
      exact fun H h => (tab H (hosts H h).1 (hosts H h).2).symm
    refine aux.trans ?_
    simp only [card_filter]
    rw [sum_comm]
    refine Nat.ModEq.trans (b:=∑ _a ∈ D, (0:ℕ)) ?_ (by rw [sum_const_zero])
    apply Nat.ModEq.sum
    intro a ha
    obtain ⟨h0,h1,ng,hsub,hadj,hdeg⟩ := allowed a ha
    have h := cancel _ _ h0 h1 ng hsub hadj hdeg
    rw [card_filter] at h
    exact h
  change _ % 2 = 0 % 2 at even
  omega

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

theorem cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : LovaszPlummerConjecture.IsHamiltonianCycle G c) :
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

/-- On a unique cycle, opening at zero and tracing another closed order
can only use rim edges. No direction is imposed on its first step. -/
theorem only_rim {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (c : G.Walk v v)
    (e : Fin n ≃ V)
    (he_edges : ∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin n, s(x, y) = s(e i, e (i+1)))
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp0 : p ⟨0, by omega⟩ = 0)
    (hp_adj : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (e (p ⟨i, by omega⟩)) (e (p ⟨i + 1, hi⟩)))
    (hp_last : G.Adj (e (p ⟨n - 1, by omega⟩)) (e 0))
    (single : ¬ ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset) :
    ∀ i : ℕ, (hi : i+1<n) →
      p ⟨i+1,hi⟩ = p ⟨i,by omega⟩ + 1 ∨ p ⟨i,by omega⟩ = p ⟨i+1,hi⟩ + 1 := by
  classical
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
  have hfin : c'.edges.toFinset = c.edges.toFinset := by
    exact Classical.byContradiction fun ne => single ⟨l.head hl_ne, c', ⟨hc'_cyc, hc'_ham⟩, ne⟩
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
  intro i hi
  obtain ⟨j,hj⟩ := hedge_sub i hi
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ((e.injective h₂).trans (congrArg (· + 1) (e.injective h₁).symm))
  · exact Or.inr ((e.injective h₁).trans (congrArg (· + 1) (e.injective h₂).symm))

/-- Knowing the direction at zero removes the remaining ambiguity. -/
theorem oriented {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp0 : p ⟨0,by omega⟩ = 0) (hp1 : p ⟨1,by omega⟩ = 1)
    (step : ∀ i : ℕ, (hi : i+1<n) →
      p ⟨i+1,hi⟩ = p ⟨i,by omega⟩ + 1 ∨ p ⟨i,by omega⟩ = p ⟨i+1,hi⟩ + 1) :
    p = (fun i => i) := by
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
          have hstep := step (k-1) (by omega)
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k,hk⟩ := by ext; simp; omega
          rw [hidx] at hstep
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
  funext i
  exact hp_eq_id i.val i.isLt

end RimParity

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1
open SimpleGraph Finset RimParity
open scoped Classical

/-- The even case after imposing the simultaneous linear equations in
every orientation. A column is just an endpoint and a degree pattern. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Even n →
    (∀ i, F.degree i = 4) → ¬ F.IsBipartite → (∀ i, F.Adj i (i+1)) →
    (∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

/-- The odd case after imposing the simultaneous linear equations in
every orientation. A column is just an endpoint and a degree pattern. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (hn : 5 ≤ n) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], Odd n →
    (∀ i, F.degree i = 4) → ¬ F.IsBipartite → (∀ i, F.Adj i (i+1)) →
    (∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2) →
    ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1

private theorem red_iff {n : ℕ} [NeZero n] {V : Type} (f : Fin n ≃ V) (a b : Fin n) :
    (∃ i : Fin n, s(f a, f b) = s(f i, f (i+1))) ↔ a+1=b ∨ b+1=a := by
  constructor
  · rintro ⟨i,hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl (by rw [f.injective h,f.injective k])
    · exact Or.inr (by rw [f.injective h,f.injective k])
  · rintro (rfl|rfl)
    · exact ⟨_,rfl⟩
    · exact ⟨_,Sym2.eq_swap⟩

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3.H2 := by
  intro evenCase oddCase V _ _ G _ hdeg hnon v c hc
  classical
  let n := Fintype.card V
  have hn : 5 ≤ n := by
    have h := G.degree_lt_card_verts v
    rw [hdeg v] at h
    exact h
  have hnz : NeZero n := ⟨by omega⟩
  have : NeZero (Fintype.card V) := hnz
  obtain ⟨_,e,edge,rim⟩ := cycle_indexing G v c hc
  by_contra single
  let F : SimpleGraph (Fin n) := SimpleGraph.comap e G
  have deg (i : Fin n) : F.degree i = 4 := by
    let f := SimpleGraph.Iso.comap e G
    exact (show F.degree i = G.degree (f i) from
      (@SimpleGraph.Iso.degree_eq _ _ _ _ f i _ _).symm).trans (hdeg _)
  have nb : ¬ F.IsBipartite := fun col =>
    hnon (SimpleGraph.Colorable.of_hom (SimpleGraph.Iso.comap e G).symm.toHom col)
  have systems : ∀ q : Equiv.Perm (Fin n),
       (∀ i j, (i+1=j ∨ j+1=i) ↔ (q i+1=q j ∨ q j+1=q i)) →
       let G := SimpleGraph.comap q F
       ∃ D : Finset (Fin n × SimpleGraph (Fin n)),
         (∀ a ∈ D, a.1 ≠ 0 ∧ a.1 ≠ 1 ∧ ¬ G.Adj a.1 0 ∧ a.2 ≤ G ∧ a.2.Adj 0 1 ∧
           ∀ x, a.2.degree x = if x = 0 ∨ x = a.1 then 1 else 2) ∧
         ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ i, H.Adj i (i+1)) →
           (D.filter fun a => a.2 ≤ H ∧ H.degree a.1 % 2 = 0).card % 2 =
             H.degree ⟨n-1,by omega⟩ % 2 := by
    intro q hq
    let e' := q.trans e
    have rim' (a b : V) : s(a,b) ∈ c.edges ↔
        ∃ i : Fin n, s(a,b) = s(e' i,e' (i+1)) := by
      obtain ⟨i,rfl⟩ := e'.surjective a
      obtain ⟨j,rfl⟩ := e'.surjective b
      rw [red_iff e',hq i j]
      exact (rim _ _).trans (red_iff e (q i) (q j))
    apply parity_table (n:=n) (by omega)
    rintro P ⟨inj,h0,h1,path⟩ close
    exact oriented (by omega) P inj h0 h1
      (only_rim (by omega) G v c e' rim' P inj h0 path close single)
  have result : ∃ p : Fin n → Fin n, Function.Injective p ∧ p ⟨0,by omega⟩ = 0 ∧
      (∀ i : ℕ, (hi : i+1<n) → F.Adj (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) ∧
      F.Adj (p ⟨n-1,by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ hi : i+1<n, p ⟨i+1,hi⟩ ≠ p ⟨i,by omega⟩ + 1 ∧
        p ⟨i,by omega⟩ ≠ p ⟨i+1,hi⟩ + 1 := by
    rcases Nat.even_or_odd n with ev|od
    · exact evenCase n hn F ev deg nb edge systems
    · exact oddCase n hn F od deg nb edge systems
  obtain ⟨p,inj,h0,path,close,i,hi,ne,ne'⟩ := result
  exact (only_rim (n:=n) (by omega) G v c e rim p inj h0 path close single i hi).elim ne ne'

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3_H2_R1
