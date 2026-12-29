import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4
import Mathlib

/-!
# Three-party shared indices for the row-major half-clique predicate

Two anchors select neighbours independently. A third party controls
the edges between ordinary vertices. The restriction is exactly a
diagonal, even though the original predicate is expressed on lists.

The main result is conditional. The machine-to-tensor implication H1
is the central open problem here. Neither the source paper nor the rank
calculation supplies it. H2 is a specialization of the two-error bound
that would need its own formal proof. No complexity separation is claimed.
-/

-- Credit: @William7743
-- Source: https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2
-- Source: OpenAI, Arithmetic tensor geometry, Theorem 1.1 (December 11, 2026).
-- https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2

open Finset ComplexityTheory


private lemma erase_loss (A : Finset ℕ) (i : ℕ) : A.card ≤ (A.erase i).card + 1 := by
  by_cases h : i ∈ A
  · exact (card_erase_add_one h).ge
  · rw [erase_eq_of_notMem h]; omega

/-- A clique of the required size exists exactly on the shared index.
The last two vertices are unused. The bound k ≥ 2 is needed for the
argument which uses an ordinary edge incident with each ordinary vertex. -/
lemma shared_index (k : ℕ) (hk : 2 ≤ k) (S T U : Finset ℕ)
    (hs : S ∈ (Ico 2 (2*k+2)).powersetCard k)
    (ht : T ∈ (Ico 2 (2*k+2)).powersetCard k)
    (hu : U ∈ (Ico 2 (2*k+2)).powersetCard k) :
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m*m ∧
      s.Nodup ∧ m ≤ 2*s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i*m+j]? = some true
  let m := 2*k+4
  let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m*m) =>
    let i := p.val / m
    let j := p.val % m
    if i = 0 then decide (j = 1 ∨ j ∈ T)
    else if i = 1 then decide (j ∈ U)
    else decide (i ∈ S ∧ j ∈ S)
  clique (G S T U) ↔ S = T ∧ T = U := by
  intro clique m G
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  have hp : 0 < m := by unfold m; omega
  have get (i j : ℕ) (hi : i < m) (hj : j < m) :
      (G S T U)[i*m+j]? = some true ↔
        if i = 0 then (j = 1 ∨ j ∈ T)
        else if i = 1 then j ∈ U else i ∈ S ∧ j ∈ S := by
    have hr : i*m+j < m*m := by
      have := Nat.mul_le_mul_right m (show i+1 ≤ m by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    unfold G
    rw [List.getElem?_ofFn, dif_pos hr]
    simp only [Nat.mul_comm i m, Nat.mul_add_div hp, Nat.mul_add_mod,
      Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]
    split_ifs <;> simp_all only [Option.some.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨n,s,_,hlen,hnd,hsize,hb,hedge⟩
    have hn : m = n := Nat.pow_left_injective (by decide : 2 ≠ 0)
      (show m^2 = n^2 by simpa only [G,List.length_ofFn,pow_two] using hlen)
    subst n
    let A := s.toFinset
    let B := (A.erase 0).erase 1
    have hA : k+2 ≤ A.card := by
      rw [show A.card = s.length from List.toFinset_card_of_nodup hnd]
      unfold m at hsize
      omega
    have hB : k ≤ B.card := by
      have h0 := erase_loss A 0
      have h1 := erase_loss (A.erase 0) 1
      unfold B; omega
    have proj (i : ℕ) (hi : i ∈ B) : 2 ≤ i ∧ i ∈ s := by
      obtain ⟨h1,h⟩ := mem_erase.mp hi
      obtain ⟨h0,h'⟩ := mem_erase.mp h
      exact ⟨by omega,List.mem_toFinset.mp h'⟩
    have ordinary (i j : ℕ) (hi : i ∈ B) (hj : j ∈ B) (hlt : i < j) : i ∈ S ∧ j ∈ S := by
      obtain ⟨hii,hsi⟩ := proj i hi
      have hsj := (proj j hj).2
      have h := (get i j (hb i hsi) (hb j hsj)).mp (hedge i hsi j hsj hlt)
      rwa [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega)] at h
    have sub : B ⊆ S := by
      intro i hi
      obtain ⟨j,hj,hne⟩ := exists_mem_ne (s := B) (by omega) i
      rcases lt_or_gt_of_ne hne with h|h
      · exact (ordinary j i hj hi h).2
      · exact (ordinary i j hi hj h).1
    have eq := eq_of_subset_of_card_le sub (by omega)
    have h0 : 0 ∈ A := by
      by_contra ha
      have h1 := erase_loss A 1
      rw [show B = A.erase 1 by unfold B; rw [erase_eq_of_notMem ha]] at eq hB
      have := congrArg Finset.card eq
      omega
    have h1 : 1 ∈ A := by
      by_contra ha
      have h0' := erase_loss A 0
      have hb' : 1 ∉ A.erase 0 := fun h => ha (mem_of_mem_erase h)
      have h := congrArg Finset.card eq
      unfold B at h
      rw [erase_eq_of_notMem hb'] at h
      omega
    have both (j : ℕ) (hj : j ∈ S) : j ∈ T ∧ j ∈ U := by
      obtain ⟨hj2,hjs⟩ := proj j (by rwa [eq])
      have s0 := List.mem_toFinset.mp h0
      have s1 := List.mem_toFinset.mp h1
      have a := (get 0 j (hb _ s0) (hb _ hjs)).mp (hedge 0 s0 j hjs (by omega))
      have b := (get 1 j (hb _ s1) (hb _ hjs)).mp (hedge 1 s1 j hjs (by omega))
      simpa only [if_true, if_neg (by decide : (1:ℕ) ≠ 0), if_pos rfl,
        show j ≠ 1 by omega, false_or] using And.intro a b
    have e1 : S = T := eq_of_subset_of_card_le (fun j hj => (both j hj).1)
      (by rw [hcard,(mem_powersetCard.mp ht).2])
    have e2 : S = U := eq_of_subset_of_card_le (fun j hj => (both j hj).2)
      (by rw [hcard,(mem_powersetCard.mp hu).2])
    exact ⟨e1,e1.symm.trans e2⟩
  · rintro ⟨rfl,rfl⟩
    have hv (i : ℕ) (hi : i ∈ S) := mem_Ico.mp (hsub hi)
    let V := insert 0 (insert 1 S)
    have hmem (i : ℕ) : i ∈ V.toList ↔ i = 0 ∨ i = 1 ∨ i ∈ S := by simp [V]
    have ub (i : ℕ) (h : i ∈ V.toList) : i < m := by
      unfold m
      rcases (hmem i).mp h with h | h | h
      · omega
      · omega
      · have := hv _ h; omega
    refine ⟨m,V.toList,hp,by simp only [G,List.length_ofFn],V.nodup_toList,?_,ub,?_⟩
    · have h0 : 0 ∉ insert 1 S := by
        simp only [mem_insert]
        rintro (h|h)
        · omega
        · have := hv _ h; omega
      have h1 : 1 ∉ S := by intro h; have := hv _ h; omega
      rw [length_toList]
      unfold V m
      rw [card_insert_of_notMem h0,card_insert_of_notMem h1,hcard]
      omega
    · intro i hi j hj hij
      apply (get i j (ub _ hi) (ub _ hj)).mpr
      have hi' := (hmem i).mp hi
      have hj' := (hmem j).mp hj
      split
      · exact hj'.resolve_left (by omega)
      · split
        · exact (hj'.resolve_left (by omega)).resolve_left (by omega)
        · exact ⟨(hi'.resolve_left (by omega)).resolve_left (by omega),
            (hj'.resolve_left (by omega)).resolve_left (by omega)⟩

private lemma ct_width {K : Type} [Field K] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ ι K)
    (h : A * B = 1) : Fintype.card ι ≤ Fintype.card κ := by
  classical
  calc
    Fintype.card ι = (1 : Matrix ι ι K).rank := by simp
    _ = (A * B).rank := by rw [h]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card κ := Matrix.rank_le_card_width A

lemma triangle_capacity {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (a b c : ℕ)
    (X : ι → Fin a → Fin b → K) (Y : ι → Fin a → Fin c → K)
    (Z : ι → Fin b → Fin c → K)
    (h : ∀ i j k : ι, (∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z k v w) =
      if i = j ∧ j = k then 1 else 0) : Fintype.card ι ^ 3 ≤ (a * b * c) ^ 2 := by
  have hab : Fintype.card ι ≤ a * b := by
    let A : Matrix ι (Fin a × Fin b) K := fun i p => X i p.1 p.2
    let B : Matrix (Fin a × Fin b) ι K :=
      fun p j => ∑ w, Y j p.1 w * Z j p.2 w
    suffices A * B = 1 by simpa using ct_width A B this
    ext i j
    calc
      (A * B) i j = ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z j v w := by
        rw [Matrix.mul_apply]
        simp [A, B, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      _ = (1 : Matrix ι ι K) i j := by
        by_cases hij : i = j <;> simpa [Matrix.one_apply, hij, eq_comm] using h i j j
  have hac : Fintype.card ι ≤ a * c := by
    let A : Matrix ι (Fin a × Fin c) K := fun i p => Y i p.1 p.2
    let B : Matrix (Fin a × Fin c) ι K :=
      fun p j => ∑ v, X j p.1 v * Z j v p.2
    suffices A * B = 1 by simpa using ct_width A B this
    ext i j
    calc
      (A * B) i j = ∑ u, ∑ w, ∑ v, X j u v * Y i u w * Z j v w := by
        rw [Matrix.mul_apply]
        simp [A, B, Fintype.sum_prod_type, Finset.mul_sum,
          mul_assoc, mul_left_comm]
      _ = ∑ u, ∑ v, ∑ w, X j u v * Y i u w * Z j v w := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = (1 : Matrix ι ι K) i j := by
        by_cases hij : i = j <;> simpa [Matrix.one_apply, hij, eq_comm] using h j i j
  have hbc : Fintype.card ι ≤ b * c := by
    let A : Matrix ι (Fin b × Fin c) K := fun i p => Z i p.1 p.2
    let B : Matrix (Fin b × Fin c) ι K :=
      fun p j => ∑ u, X j u p.1 * Y j u p.2
    suffices A * B = 1 by simpa using ct_width A B this
    ext i j
    calc
      (A * B) i j = ∑ v, ∑ w, ∑ u, X j u v * Y j u w * Z i v w := by
        rw [Matrix.mul_apply]
        simp [A, B, Fintype.sum_prod_type, Finset.mul_sum,
          mul_comm, mul_left_comm]
      _ = ∑ v, ∑ u, ∑ w, X j u v * Y j u w * Z i v w := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, X j u v * Y j u w * Z i v w := Finset.sum_comm
      _ = (1 : Matrix ι ι K) i j := by
        by_cases hij : i = j <;> simpa [Matrix.one_apply, hij, eq_comm] using h j j i
  calc
    Fintype.card ι ^ 3 = Fintype.card ι * Fintype.card ι * Fintype.card ι := by ring
    _ ≤ (a * b) * (a * c) * (b * c) := Nat.mul_le_mul (Nat.mul_le_mul hab hac) hbc
    _ = (a * b * c) ^ 2 := by ring

/-- A finite arithmetic case. A multiple of two may be added at every
entry, and an arbitrary error may occur on a finite exceptional set.
Removing only the first coordinates of the exceptions leaves a clean
diagonal after reduction modulo two. We assume integral factors here. -/
lemma modular_capacity {ι : Type} [Fintype ι] [DecidableEq ι] (a b c : ℕ)
    (X : ι → Fin a → Fin b → ℤ) (Y : ι → Fin a → Fin c → ℤ)
    (Z : ι → Fin b → Fin c → ℤ) (bad : Finset (ι × ι × ι))
    (h : ∀ i j k, (i,j,k) ∉ bad → ∃ g : ℤ,
      (∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z k v w) =
        (if i = j ∧ j = k then 1 else 0) + 2*g) :
    (Fintype.card ι - bad.card)^3 ≤ (a*b*c)^2 := by
  let S := (univ : Finset ι) \ bad.image Prod.fst
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have clean (i : ↥S) (j k : ι) : (i.val,j,k) ∉ bad := by
    intro he
    exact (mem_sdiff.mp i.property).2 (mem_image.mpr ⟨(i.val,j,k),he,rfl⟩)
  have hsize : Fintype.card ι - bad.card ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.sub_le_sub_left card_image_le _
  apply le_trans (Nat.pow_le_pow_left hsize 3)
  apply triangle_capacity (K := ZMod 2) a b c
    (fun i u v => f (X i.val u v)) (fun i u w => f (Y i.val u w))
    (fun i v w => f (Z i.val v w))
  intro i j k
  obtain ⟨g,hg⟩ := h i.val j.val k.val (clean i j.val k.val)
  have h2 : f 2 = 0 := by change ((2 : ℤ) : ZMod 2) = 0; norm_num; decide
  have hf := congrArg f hg
  simp only [map_sum, map_mul, map_add, h2, zero_mul, add_zero, apply_ite f, map_zero, map_one,
    Subtype.val_inj] at hf
  exact hf

/-- Quantitative exact lower bound for the response table of any correct detector.
Only the tensor network, not the running time of D, is bounded here. -/
lemma exact_graph_capacity (k : ℕ) (hk : 2 ≤ k) (D : List Bool → Bool) :
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m*m ∧
      s.Nodup ∧ m ≤ 2*s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i*m+j]? = some true
  let m := 2*k+4
  let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m*m) =>
    let i := p.val / m
    let j := p.val % m
    if i = 0 then decide (j = 1 ∨ j ∈ T)
    else if i = 1 then decide (j ∈ U)
    else decide (i ∈ S ∧ j ∈ S)
  let F := (Ico 2 (2*k+2)).powersetCard k
  (∀ x, D x = true ↔ clique x) →
  ∀ (a b c : ℕ) (X : ↥F → Fin a → Fin b → ℚ) (Y : ↥F → Fin a → Fin c → ℚ)
      (Z : ↥F → Fin b → Fin c → ℚ),
    (∀ i j l : ↥F, (∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z l v w) =
      if D (G i.val j.val l.val) = true then 1 else 0) →
    (Nat.choose (2*k) k)^3 ≤ (a*b*c)^2 := by
  intro clique m G F correct a b c X Y Z h
  have hc : Fintype.card ↥F = (2*k).choose k := by
    rw [Fintype.card_coe]
    unfold F
    rw [card_powersetCard, Nat.card_Ico, Nat.add_sub_cancel]
  rw [← hc]
  apply triangle_capacity a b c X Y Z
  intro i j l
  rw [h]
  have hd : clique (G i.val j.val l.val) ↔ i = j ∧ j = l := by
    have hh := shared_index k hk _ _ _ i.property j.property l.property
    dsimp only at hh
    simpa only [Subtype.val_inj] using hh
  exact if_congr ((correct _).trans hd) rfl rfl

/-- The restricted truth table alone is easy to recognize when the three
index words are given. It suffices to compare 2k membership bits twice.
A transfer principle for arbitrary efficiently evaluable tables would
therefore be unjustified. -/
lemma local_comparisons (k : ℕ) (hk : 2 ≤ k) (S T U : Finset ℕ)
    (hs : S ∈ (Ico 2 (2*k+2)).powersetCard k)
    (ht : T ∈ (Ico 2 (2*k+2)).powersetCard k)
    (hu : U ∈ (Ico 2 (2*k+2)).powersetCard k) :
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m*m ∧
      s.Nodup ∧ m ≤ 2*s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i*m+j]? = some true
  let m := 2*k+4
  let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m*m) =>
    let i := p.val / m
    let j := p.val % m
    if i = 0 then decide (j = 1 ∨ j ∈ T)
    else if i = 1 then decide (j ∈ U)
    else decide (i ∈ S ∧ j ∈ S)
  clique (G S T U) ↔
    ∀ j ∈ Ico 2 (2*k+2), (j ∈ S ↔ j ∈ T) ∧ (j ∈ T ↔ j ∈ U) := by
  intro clique m G
  refine (shared_index k hk S T U hs ht hu).trans ?_
  constructor
  · rintro ⟨rfl,rfl⟩ j _
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro h
    have comp (j : ℕ) : (j ∈ S ↔ j ∈ T) ∧ (j ∈ T ↔ j ∈ U) := by
      by_cases hj : j ∈ Ico 2 (2*k+2)
      · exact h j hj
      · have h1 := mt (fun hj' : j ∈ S => (mem_powersetCard.mp hs).1 hj') hj
        have h2 := mt (fun hj' : j ∈ T => (mem_powersetCard.mp ht).1 hj') hj
        have h3 := mt (fun hj' : j ∈ U => (mem_powersetCard.mp hu).1 hj') hj
        simp [h1,h2,h3]
    exact ⟨Finset.ext fun j => (comp j).1, Finset.ext fun j => (comp j).2⟩

/-- Open transfer problem. Soundness and monotonicity are required on
all inputs, not just on the displayed tests. At some k, ask for a strict
exponential saving in wire product for all tensor powers, permitting
dyadic denominator bits n, congruence precision n² and relative
Frobenius error at most 1/√n. No such transfer is assumed as a fact. -/
def H1 : Prop :=
  let clique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m*m ∧
      s.Nodup ∧ m ≤ 2*s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i*m+j]? = some true
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → clique x) →
    (∀ x y : List Bool, x.length = y.length →
      (∀ i : ℕ, x[i]? = some true → y[i]? = some true) →
      D x = true → D y = true) →
    ∃ k : ℕ, 2 ≤ k ∧
    let m := 2*k+4
    let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m*m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    let F := (Ico 2 (2*k+2)).powersetCard k
    let d := F.card
    ∀ n : ℕ, 1 ≤ n →
    let I := Fin n → ↥F
    let T := fun i j l : I => if ∀ s, D (G (i s).val (j s).val (l s).val) = true then (1:ℚ) else 0
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a*b*c)^2 ≤ (d^3-1)^n ∧
    ∃ (X : I → Fin a → Fin b → ℚ) (Y : I → Fin a → Fin c → ℚ)
      (Z : I → Fin b → Fin c → ℚ) (G : I → I → I → ℤ),
    let W := fun i j l : I => ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z l v w
    (∀ i j l, ∃ z : ℤ, (2:ℚ)^n * W i j l = z) ∧
    (n:ℚ) * (∑ i, ∑ j, ∑ l,
      (T i j l - W i j l - (2:ℚ)^(n*n) * G i j l)^2) ≤ (d:ℚ)^n

/-- Arithmetic rigidity on an equilateral triangle of side one.
This is motivated by the lower-bound-per-copy corollary of OpenAI,
Arithmetic tensor geometry. For d ≥ 2 the shared index has weight
(3/2) log₂ d, whereas the proposed wire product costs at most
(n/2) log₂(d³-1). The two error ratios go to zero. This asymptotic
argument is not formalized by the exact and modular lemmas above. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    let d := Fintype.card ι
    ∃ n : ℕ, 1 ≤ n ∧
    let I := Fin n → ι
    ¬ (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (a*b*c)^2 ≤ (d^3-1)^n ∧
    ∃ (X : I → Fin a → Fin b → ℚ) (Y : I → Fin a → Fin c → ℚ)
      (Z : I → Fin b → Fin c → ℚ) (G : I → I → I → ℤ),
    let W := fun i j l : I => ∑ u, ∑ v, ∑ w, X i u v * Y j u w * Z l v w
    (∀ i j l, ∃ z : ℤ, (2:ℚ)^n * W i j l = z) ∧
    (n:ℚ) * (∑ i, ∑ j, ∑ l,
      ((if i = j ∧ j = l then (1:ℚ) else 0) - W i j l - (2:ℚ)^(n*n) * G i j l)^2) ≤ (d:ℚ)^n)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2 := by
  classical
  intro price rigidity
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4.H2
  intro clique D fast sound
  by_contra! complete
  have correct (x : List Bool) : D x = true ↔ clique x := by
    constructor
    · exact sound x
    · intro hx
      specialize complete x hx
      cases h : D x <;> simp_all
  have upwards (x y : List Bool) (hlen : x.length = y.length)
      (h : ∀ i : ℕ, x[i]? = some true → y[i]? = some true)
      (hx : D x = true) : D y = true := by
    obtain ⟨m,s,hm,hl,hn,hs,hb,he⟩ := sound x hx
    exact (correct y).mpr ⟨m,s,hm,hlen.symm.trans hl,hn,hs,hb,
      fun i hi j hj hij => h _ (he i hi j hj hij)⟩
  obtain ⟨k,hk,cheap⟩ := price D fast sound upwards
  let m := 2*k+4
  let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m*m) =>
    let i := p.val / m
    let j := p.val % m
    if i = 0 then decide (j = 1 ∨ j ∈ T)
    else if i = 1 then decide (j ∈ U)
    else decide (i ∈ S ∧ j ∈ S)
  let F := (Ico 2 (2*k+2)).powersetCard k
  obtain ⟨n,hn,expensive⟩ := rigidity ↥F
  let I := Fin n → ↥F
  let T := fun i j l : I => if ∀ s, D (G (i s).val (j s).val (l s).val) = true then (1:ℚ) else 0
  have diag : T = fun i j l : I => if i = j ∧ j = l then (1:ℚ) else 0 := by
    funext i j l
    have hiff : (∀ s, D (G (i s).val (j s).val (l s).val) = true) ↔ i = j ∧ j = l := by
      constructor
      · intro h
        have each (s : Fin n) := (shared_index k hk _ _ _ (i s).property (j s).property
          (l s).property).mp (sound _ (h s))
        exact ⟨funext fun s => Subtype.ext (each s).1,funext fun s => Subtype.ext (each s).2⟩
      · rintro ⟨rfl,rfl⟩ s
        exact (correct _).mpr ((shared_index k hk _ _ _ (i s).property (i s).property
          (i s).property).mpr ⟨rfl,rfl⟩)
    unfold T
    exact if_congr hiff rfl rfl
  obtain ⟨a,b,c,ha,hb,hc,cost,X,Y,Z,E,hint,err⟩ := cheap n hn
  apply expensive
  rw [Fintype.card_coe] at *
  refine ⟨a,b,c,ha,hb,hc,cost,X,Y,Z,E,hint,?_⟩
  have h : ∀ i j l : I,
      (if i = j ∧ j = l then (1:ℚ) else 0) = T i j l := by rw [diag]; exact fun _ _ _ => rfl
  simp only [h]
  exact err

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2
