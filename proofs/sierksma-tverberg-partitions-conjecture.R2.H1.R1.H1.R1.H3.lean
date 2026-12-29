import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H3

open OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1
open OMA.S_sierksma_tverberg_partitions_conjecture
variable {n : ℕ}

private def det2 {K : Type} [CommRing K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def side {K : Type} [CommRing K] (a b c d u v : K × K) : K :=
  det2 c d b * det2 u v a - det2 c d a * det2 u v b

private def liftQ (q : Fin n → ℚ × ℚ) : Fin n → ℝ × ℝ := fun i => ((q i).1, (q i).2)

private noncomputable def vec (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1, a.2]

private abbrev Turns (m : ℕ) := Fin m → Fin m → Fin m → Bool
private abbrev Sides (m : ℕ) := Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → Bool

private def turns (q : Fin n → ℚ × ℚ) : Turns n :=
  fun i j k => decide (0 < det2 (q i) (q j) (q k))

private def sides (q : Fin n → ℚ × ℚ) : Sides n :=
  fun i j k l u v => decide (0 < side (q i) (q j) (q k) (q l) (q u) (q v))

private def triangle (f : Fin n → Fin n → Bool) (b : Finset (Fin n)) : Prop :=
  ∃ i j k, b = {i,j,k} ∧ f i j ∧ f j k ∧ f k i

-- A singleton or a proper crossing fixes the center. All other blocks are triangles.
private def covers (r : ℕ) (t : Turns n) (s : Sides n) :
    Set (Finset (Finset (Fin n))) :=
  {B | B.card = r ∧ (∀ u : Fin n, ∃! b, b ∈ B ∧ u ∈ b) ∧
    ((∃ p, {p} ∈ B ∧ ∀ b ∈ B, b = {p} ∨ triangle (fun i j => t i j p) b) ∨
     (∃ a b c d, {a,b} ∈ B ∧ {c,d} ∈ B ∧
        t c d b ∧ t d c a ∧ t a b c ∧ t b a d ∧
        ∀ w ∈ B, w = {a,b} ∨ w = {c,d} ∨ triangle (s a b c d) w))}


private abbrev Pt := ℝ × ℝ
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem inside {s : Set Plane} (hs : Convex ℝ s)
    {a b c z : Pt} (ha : vec a ∈ s) (hb : vec b ∈ s) (hc : vec c ∈ s)
    (hab : 0 < det2 a b z) (hbc : 0 < det2 b c z) (hca : 0 < det2 c a z) :
    vec z ∈ s := by
  let D := det2 b c z + det2 c a z + det2 a b z
  have hd : 0 < D := add_pos (add_pos hbc hca) hab
  let w : Fin 3 → ℝ := ![det2 b c z / D, det2 c a z / D, det2 a b z / D]
  let v : Fin 3 → Plane := ![vec a, vec b, vec c]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact (div_pos hbc hd).le
    · exact (div_pos hca hd).le
    · exact (div_pos hab hd).le
  have hv : ∀ i ∈ Finset.univ, v i ∈ s := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change det2 b c z / D + det2 c a z / D + det2 a b z / D = 1
    rw [← add_div, ← add_div]
    exact div_self hd.ne'
  have he : ∑ i, w i • v i = vec z := by
    rw [Fin.sum_univ_three]
    change (det2 b c z / D) • vec a + (det2 c a z / D) • vec b +
      (det2 a b z / D) • vec c = vec z
    ext i
    fin_cases i <;> simp [vec, PiLp.add_apply, PiLp.smul_apply] <;>
      field_simp <;> unfold D det2 <;> ring
  rw [← he]
  exact hs.sum_mem hw hsum hv

private noncomputable def meet (a b c d : Pt) : Pt :=
  ((det2 c d b * a.1 - det2 c d a * b.1) / (det2 c d b - det2 c d a),
   (det2 c d b * a.2 - det2 c d a * b.2) / (det2 c d b - det2 c d a))

private theorem flipDet (a b c : Pt) : det2 a b c = -det2 b a c := by
  unfold det2
  ring

private theorem segmentHit {s : Set Plane} (hs : Convex ℝ s)
    {a b c d : Pt} (ha : vec a ∈ s) (hb : vec b ∈ s)
    (h1 : 0 < det2 c d b) (h2 : 0 < det2 d c a) : vec (meet a b c d) ∈ s := by
  rw [flipDet d c a] at h2
  let D := det2 c d b - det2 c d a
  have hd : 0 < D := by unfold D; linarith
  have hw : det2 c d b / D + -det2 c d a / D = 1 := by
    rw [← add_div, ← sub_eq_add_neg]
    exact div_self hd.ne'
  have he : vec (meet a b c d) =
      (det2 c d b / D) • vec a + (-det2 c d a / D) • vec b := by
    ext i
    fin_cases i <;> simp [vec, meet, D, PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [he]
  exact hs ha hb (div_pos h1 hd).le (div_pos h2 hd).le hw

private theorem meetSymm (a b c d : Pt) : meet a b c d = meet c d b a := by
  have he : det2 b a d - det2 b a c = det2 c d b - det2 c d a := by
    unfold det2
    ring
  unfold meet
  rw [he]
  ext <;> congr 1 <;> unfold det2 <;> ring

private theorem sidePos {a b c d u v : Pt}
    (h1 : 0 < det2 c d b) (h2 : 0 < det2 d c a) (h : 0 < side a b c d u v) :
    0 < det2 u v (meet a b c d) := by
  rw [flipDet d c a] at h2
  have hd : 0 < det2 c d b - det2 c d a := by linarith
  have he : det2 u v (meet a b c d) = side a b c d u v / (det2 c d b - det2 c d a) := by
    unfold meet side
    rw [det2]
    dsimp only
    field_simp
    unfold det2
    ring
  rw [he]
  exact div_pos h hd

variable {n r : ℕ}

private theorem turnPos {q : Fin n → ℚ × ℚ} {i j k : Fin n}
    (h : turns q i j k) : 0 < det2 (liftQ q i) (liftQ q j) (liftQ q k) := by
  simp only [turns, det2] at h
  simp only [det2, liftQ]
  exact_mod_cast (of_decide_eq_true h)

private theorem linePos {q : Fin n → ℚ × ℚ} {i j k l u v : Fin n}
    (h : sides q i j k l u v) :
    0 < side (liftQ q i) (liftQ q j) (liftQ q k) (liftQ q l) (liftQ q u) (liftQ q v) := by
  simp only [sides, side, det2] at h
  simp only [side, det2, liftQ]
  exact_mod_cast (of_decide_eq_true h)

private def region (x : Fin n → Pt) (b : Finset (Fin n)) : Set Plane :=
  convexHull ℝ ((vec ∘ x) '' (b : Set (Fin n)))

private theorem vertex {x : Fin n → Pt} {b : Finset (Fin n)} {i : Fin n} (hi : i ∈ b) :
    vec (x i) ∈ region x b :=
  subset_convexHull ℝ _ ⟨i,hi,rfl⟩

private theorem triHit {x : Fin n → Pt} {w : Finset (Fin n)} {z : Pt}
    {f : Fin n → Fin n → Bool} (h : triangle f w)
    (hf : ∀ i j, f i j → 0 < det2 (x i) (x j) z) : vec z ∈ region x w := by
  obtain ⟨i,j,k,rfl,hij,hjk,hki⟩ := h
  exact inside (convex_convexHull ℝ _) (vertex (i := i) (by simp))
    (vertex (i := j) (by simp)) (vertex (i := k) (by simp))
    (hf i j hij) (hf j k hjk) (hf k i hki)

private theorem center {q : Fin n → ℚ × ℚ} {B : Finset (Finset (Fin n))}
    (hB : B ∈ covers r (turns q) (sides q)) :
    ∃ z, ∀ w ∈ B, z ∈ region (liftQ q) w := by
  rcases hB.2.2 with ⟨p,_,h⟩ | ⟨a,b,c,d,_,_,hb,ha,hc,hd,h⟩
  · refine ⟨vec (liftQ q p), ?_⟩
    intro w hw
    rcases h w hw with rfl | ht
    · exact vertex (by simp)
    · exact triHit ht (fun _ _ h' => turnPos h')
  · refine ⟨vec (meet (liftQ q a) (liftQ q b) (liftQ q c) (liftQ q d)), ?_⟩
    intro w hw
    rcases h w hw with rfl | rfl | ht
    · exact segmentHit (convex_convexHull ℝ _) (vertex (i := a) (by simp))
        (vertex (i := b) (by simp)) (turnPos hb) (turnPos ha)
    · rw [meetSymm]
      exact segmentHit (convex_convexHull ℝ _) (vertex (i := c) (by simp))
        (vertex (i := d) (by simp)) (turnPos hd) (turnPos hc)
    · exact triHit ht (fun _ _ h' => sidePos (turnPos hb) (turnPos ha) (linePos h'))

private theorem labeled {q : Fin n → ℚ × ℚ} {B : Finset (Finset (Fin n))}
    (hB : B ∈ covers r (turns q) (sides q)) (e : Fin r ≃ B) :
    IsTverbergPartition (vec ∘ liftQ q) (fun i => (e i).val) := by
  obtain ⟨z,hz⟩ := center hB
  refine ⟨?_, ?_, ?_, z, fun i => hz _ (e i).property⟩
  · intro i
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have h := hz _ (e i).property
    simp [region, he] at h
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    apply hij
    apply e.injective
    apply Subtype.ext
    exact (hB.2.1 u).unique ⟨(e i).property,hi⟩ ⟨(e j).property,hj⟩
  · intro u
    obtain ⟨w,⟨hw,hu⟩,_⟩ := hB.2.1 u
    obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i, by change u ∈ (e i).val; rw [hi]; exact hu⟩

private theorem count (r : ℕ) (q : Fin n → ℚ × ℚ) :
    r.factorial * Set.ncard (covers r (turns q) (sides q)) ≤
      Set.ncard (tverbergPartitionSet (r := r) (vec ∘ liftQ q)) := by
  classical
  let C := covers r (turns q) (sides q)
  let T := tverbergPartitionSet (r := r) (vec ∘ liftQ q)
  let e (B : C) : Fin r ≃ B.val := (Finset.equivFinOfCardEq B.property.1).symm
  let F : Equiv.Perm (Fin r) × C → T := fun p =>
    ⟨_,labeled p.2.property (p.1.trans (e p.2))⟩
  have mem (σ : Equiv.Perm (Fin r)) (B : C) (w : Finset (Fin n)) :
      w ∈ B.val ↔ ∃ i, (F (σ,B)).val i = w := by
    constructor
    · intro hw
      obtain ⟨i,hi⟩ := (σ.trans (e B)).surjective ⟨w,hw⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e B (σ i)).property
  have inj : Function.Injective F := by
    rintro ⟨σ,B⟩ ⟨τ,A⟩ h
    have he : B = A := by
      apply Subtype.ext
      ext w
      rw [mem σ B, mem τ A, h]
    subst A
    have hs : σ = τ := by
      apply Equiv.ext
      intro i
      apply (e B).injective
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
    rw [hs]
  have hc := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Set.fintypeCard_eq_ncard,
    Set.fintypeCard_eq_ncard] at hc
  exact hc

end OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H3
open OMA.P_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_sierksma_tverberg_partitions_conjecture_R2_H1_R1_H1_R1.H3 := by
  intro r n q
  exact count r q
