import OMAReductions.R_mo_513849_R1

-- Reduction mo-513849.R1.H2.R1 of step mo-513849.R1.H2
-- Credit: @para1lel

namespace OMA.R_mo_513849_R1_H2_R1

/-!
# Uniform density bounds and short odd walks

Pass to a coloring on n vertices with positive normalized order n/3^k
and no monochromatic triangles or pentagons. Maximizing a tilted
density on a finite interval improves the bounded-deletion hypothesis.
For every t ≤ k/2, a set avoiding any t colors has size at most

  (1 + η t/k) n/3^t.

In particular the independence bound for each color is (n+U)/3,
where U = η n/k. If X is independent in that color, add to X
each of the three vertex classes outside its closed neighborhood.
This gives 2|X| ≤ |N(X)| + U.

The one-step and two-step neighborhoods from a point are independent.
Consequently 6 deg ≤ n + 4 U. If the three-step neighborhood is
also independent then 12 deg ≤ n + 10 U. For U ≤ n/100, a color
degree above n/10 therefore forces an edge inside the three-step
neighborhood of that point, giving a closed odd walk of length seven.

The two remaining obstructions concern low color degrees and the
intermediate range with this local witness. Neither is assumed proved.
-/
open Finset OMA.S_mo_513849

/-- A density record with a linear error on the whole interval [k/2,k].
If all potential records fail, maximizing a tilted density on [L,A]
moves the maximizer below 2L. Starting at A ≥ 4L, we gain η/2 in
density, a process that cannot be repeated indefinitely. -/
private theorem record (P : ℕ → ℕ → Prop) (δ η : ℝ) (K : ℕ) (hη : 0 < η)
    (hb : ∀ k n, P k n → n ≤ 3^k)
    (large : ∀ L : ℕ, ∃ k n, L ≤ k ∧ P k n ∧ δ ≤ (n : ℝ) / 3^k) :
    ∃ k n, K ≤ k ∧ P k n ∧ δ ≤ (n : ℝ) / 3^k ∧
      ∀ j m, k ≤ 2*j → j ≤ k → P j m →
        (k : ℝ) * ((m : ℝ) / 3^j - (n : ℝ) / 3^k) ≤ η * ((k : ℝ) - j) := by
  classical
  by_contra bad
  have gain (r L : ℕ) : ∃ k n, L ≤ k ∧ P k n ∧ δ + r*(η/2) ≤ (n : ℝ) / 3^k := by
    induction r generalizing L with
    | zero => simpa using large L
    | succ r ih =>
      let B := max L (max K 1)
      have bL : L ≤ B := le_max_left ..
      have bK : K ≤ B := le_trans (le_max_left ..) (le_max_right ..)
      have b1 : 1 ≤ B := le_trans (le_max_right ..) (le_max_right ..)
      obtain ⟨A,N,hA,hN,hd⟩ := ih (4*B)
      have apos : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
      let S := (Icc B A ×ˢ Icc 0 (3^A)).filter fun p => P p.1 p.2
      have mem (k n) (hlo : B ≤ k) (hi : k ≤ A) (hp : P k n) : (k,n) ∈ S :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hlo,hi⟩,
          mem_Icc.mpr ⟨Nat.zero_le _, (hb _ _ hp).trans (Nat.pow_le_pow_right (by decide) hi)⟩⟩,hp⟩
      let score := fun p : ℕ × ℕ => (A:ℝ) * ((p.2:ℝ) / 3^p.1) + η * p.1
      have start := mem A N (by omega) le_rfl hN
      obtain ⟨⟨k,n⟩,hs,best⟩ := S.exists_max_image score ⟨_,start⟩
      obtain ⟨hlo,hi⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp hs).1).1
      change B ≤ k at hlo
      change k ≤ A at hi
      have hp : P k n := (mem_filter.mp hs).2
      have hscore := best _ start
      dsimp only [score] at hscore
      have hka : (k:ℝ) ≤ A := by exact_mod_cast hi
      have hn : (N:ℝ) / 3^A ≤ (n:ℝ) / 3^k := by
        apply le_of_mul_le_mul_left _ apos
        linarith only [hscore, mul_le_mul_of_nonneg_left hka hη.le]
      have low : k < 2*B := by
        by_contra! h
        apply bad
        refine ⟨k,n,bK.trans hlo,hp,?_,?_⟩
        · exact (le_add_of_nonneg_right (by positivity)).trans (hd.trans hn)
        intro j m hj hjk hm
        have hbetter := best _ (mem j m (by omega) (hjk.trans hi) hm)
        dsimp only [score] at hbetter
        by_cases hmn : (m:ℝ) / 3^j ≤ (n:ℝ) / 3^k
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmn)).trans
            (mul_nonneg hη.le (sub_nonneg.mpr (by exact_mod_cast hjk)))
        have hu := mul_le_mul_of_nonneg_right hka (sub_nonneg.mpr (le_of_not_ge hmn))
        linarith only [hbetter, hu]
      refine ⟨k,n,bL.trans hlo,hp,?_⟩
      have ha : 2*(k:ℝ) ≤ A := by exact_mod_cast (show 2*k ≤ A by omega)
      push_cast
      apply le_of_mul_le_mul_left _ apos
      linarith only [hscore, mul_le_mul_of_nonneg_left ha hη.le,
        mul_le_mul_of_nonneg_left hd apos.le]
  obtain ⟨r,hr⟩ := exists_nat_gt ((1-δ)/(η/2))
  obtain ⟨k,n,_,hp,hd⟩ := gain r 0
  have h1 : (n:ℝ) / 3^k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hb _ _ hp)
  linarith only [h1, hd, (div_lt_iff₀ (by positivity : 0 < η/2)).mp hr]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83e53abf634166c988a7dac9b1c8ccda54f8e2b7/reductions/mo-513849.R1.lean#L21-L28 (via LTS Wiki)
private theorem bound {j k n : ℕ} (h : Good j k n) : n ≤ j ^ k := by
  obtain ⟨c, _, _, proper⟩ := h
  choose f hf using proper
  have injective : Function.Injective (fun (v : Fin n) (i : Fin k) => f i v) := by
    intro x y eq
    by_contra ne
    exact hf (c x y) x y ne rfl (congrFun eq (c x y))
  simpa using Fintype.card_le_of_injective _ injective

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83e53abf634166c988a7dac9b1c8ccda54f8e2b7/reductions/mo-513849.R1.lean#L39-L64 (via LTS Wiki)
private theorem restrict_colors {j k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (proper : ∀ i, ∃ f : Fin n → Fin j, ∀ x y, x ≠ y → c x y = i → f x ≠ f y)
    (pent : ¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i)
    (I : Finset (Fin k)) (S : Finset (Fin n)) (room : I.card < k)
    (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) :
    ∃ d : Fin S.card → Fin S.card → Fin (k-I.card),
      (∀ x y, d x y = d y x) ∧
      (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (d x y = i ∧ d y z = i ∧ d x z = i)) ∧
      (∀ i, ∃ f : Fin S.card → Fin j, ∀ x y, x ≠ y → d x y = i → f x ≠ f y) ∧
      ¬ ∃ (i : Fin (k-I.card)) (p : Fin 5 ↪ Fin S.card), ∀ t, d (p t) (p (t+1)) = i := by
  classical
  let vertices : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let colors : ↥(Iᶜ) ≃ Fin (k-I.card) := Fintype.equivFinOfCardEq (by simp)
  let recolor (i : Fin k) : Fin (k-I.card) :=
    if hi : i ∈ I then ⟨0, by omega⟩ else colors ⟨i, mem_compl.mpr hi⟩
  have distinct {x y : Fin S.card} (hne : x ≠ y) :
      (vertices x : Fin n) ≠ vertices y := fun he => hne (vertices.injective (Subtype.ext he))
  have original {x y : Fin S.card} (hne : x ≠ y) {i : Fin (k-I.card)}
      (h : recolor (c (vertices x) (vertices y)) = i) :
      c (vertices x) (vertices y) = (colors.symm i).1 := by
    subst i
    simp [recolor, avoid _ (vertices x).2 _ (vertices y).2 (distinct hne)]
  refine ⟨fun x y => recolor (c (vertices x) (vertices y)), ?_, ?_, ?_, ?_⟩
  · exact fun x y => congrArg recolor (symm _ _)
  · rintro i x y z xy yz xz ⟨hxy, hyz, hxz⟩
    exact tri _ _ _ _ (distinct xy) (distinct yz) (distinct xz)
      ⟨original xy hxy, original yz hyz, original xz hxz⟩
  · intro i
    obtain ⟨f, hf⟩ := proper (colors.symm i).1
    exact ⟨fun x => f (vertices x), fun x y ne h => hf _ _ (distinct ne) (original ne h)⟩
  · rintro ⟨i,p,hp⟩
    let q : Fin 5 ↪ Fin n := ⟨fun t => (vertices (p t)).1, fun _ _ h =>
      p.injective (vertices.injective (Subtype.ext h))⟩
    apply pent
    refine ⟨(colors.symm i).1,q,fun t => original ?_ (hp t)⟩
    exact p.injective.ne (show t ≠ t+1 by revert t; decide)


/-- An edge joining the ends of two paths of length two would close
a pentagon or a triangle. -/
private theorem no_two_step_edge {k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (pent : ¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i)
    (i : Fin k) (x a y z b : Fin n) (xa : x ≠ a) (ay : a ≠ y) (yz : y ≠ z) (bz : b ≠ z)
    (xb : x ≠ b) (hxa : c x a = i) (hay : c a y = i) (hyz : c y z = i)
    (hbz : c b z = i) (hxb : c x b = i) : False := by
  have xy : x ≠ y := by
    rintro rfl
    exact tri i x b z xb bz yz ⟨hxb,hbz,hyz⟩
  have xz : x ≠ z := by
    rintro rfl
    exact tri i x a y xa ay xy ⟨hxa,hay,(symm x y).trans hyz⟩
  have ab : a ≠ b := by
    rintro rfl
    exact tri i a y z ay yz bz ⟨hay,hyz,hbz⟩
  have az : a ≠ z := by
    rintro rfl
    exact tri i x b a xb bz xa ⟨hxb,hbz,hxa⟩
  have by' : b ≠ y := by
    rintro rfl
    exact tri i x a b xa ay xb ⟨hxa,hay,hxb⟩
  let p : Fin 5 → Fin n := ![x,a,y,z,b]
  have inj : Function.Injective p := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [p] <;> grind
  apply pent
  refine ⟨i,⟨p,inj⟩,?_⟩
  intro t
  change c (p t) (p (t+1)) = i
  fin_cases t
  · exact hxa
  · exact hay
  · exact hyz
  · exact (symm z b).trans hbz
  · exact (symm b x).trans hxb


/-- Neighborhood expansion from a nearly sharp independence bound.
Outside the closed neighborhood of X each of three vertex color
classes may be added to X. Sum the three resulting bounds. -/
private theorem expand {n : ℕ} (R : Fin n → Fin n → Prop)
    (symm : ∀ x y, R x y → R y x)
    (proper : ∃ f : Fin n → Fin 3, ∀ x y, R x y → f x ≠ f y)
    (U : ℝ)
    (cap : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) →
      3 * (S.card : ℝ) ≤ n + U)
    (X Y : Finset (Fin n)) (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y)
    (nei : ∀ x ∈ X, ∀ y, R x y → y ∈ Y) : 2 * (X.card : ℝ) ≤ Y.card + U := by
  obtain ⟨f,hf⟩ := proper
  let W := (X ∪ Y)ᶜ
  let A (i : Fin 3) := W.filter fun x => f x = i
  have outside (i) (x) (hx : x ∈ A i) : x ∉ X ∧ x ∉ Y := by
    simpa [W] using (mem_filter.mp hx).1
  have bound (i : Fin 3) : 3 * ((X.card:ℝ) + (A i).card) ≤ n + U := by
    have hd : Disjoint X (A i) := disjoint_left.mpr fun x hx ha => (outside i x ha).1 hx
    rw [← Nat.cast_add, ← card_union_of_disjoint hd]
    apply cap
    intro x hx y hy h
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact ind x hx y hy h
    · exact (outside i y hy).2 (nei _ hx _ h)
    · exact (outside i x hx).2 (nei _ hy _ (symm _ _ h))
    · exact hf _ _ h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have fibres : ∑ i, (A i).card = W.card := by
    simpa [A] using sum_card_fiberwise_eq_card_filter W univ f
  have eq : ∑ i, ((A i).card:ℝ) = W.card := by exact_mod_cast fibres
  have hsum := sum_le_sum (s := univ) fun i _ => bound i
  rw [← mul_sum, sum_add_distrib, eq, sum_const, sum_const] at hsum
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have count : (n:ℝ) ≤ W.card + (X.card:ℝ) + Y.card := by
    exact_mod_cast (show n ≤ W.card + X.card + Y.card by
      have h := card_add_card_compl (X ∪ Y)
      rw [Fintype.card_fin] at h
      have hu := card_union_le X Y
      unfold W
      omega)
  linarith only [count,hsum]


/-- For every vertex the first two open neighborhoods are independent.
A large first neighborhood then forces an edge in the third neighborhood. -/
private theorem degrees {k n : ℕ} (c : Fin n → Fin n → Fin k)
    (symm : ∀ x y, c x y = c y x)
    (tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i))
    (proper : ∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y)
    (pent : ¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i)
    (U : ℝ) (small : 100 * U ≤ n)
    (cap : ∀ i (S : Finset (Fin n)), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ i) →
      3 * (S.card:ℝ) ≤ n + U) :
    let N (i : Fin k) (X : Finset (Fin n)) := univ.filter fun y => ∃ x ∈ X, x ≠ y ∧ c x y = i
    ∀ i x, 6 * ((N i {x}).card:ℝ) ≤ n + 4*U ∧
      (n < 10 * (N i {x}).card → ∃ y ∈ N i (N i (N i {x})),
        ∃ z ∈ N i (N i (N i {x})), y ≠ z ∧ c y z = i) := by
  intro N i x
  let R := fun x y => x ≠ y ∧ c x y = i
  have hN (S) : ∀ x ∈ S, ∀ y, R x y → y ∈ N i S :=
    fun x hx y h => mem_filter.mpr ⟨mem_univ _,x,hx,h⟩
  have hs : ∀ x y, R x y → R y x :=
    fun x y h => ⟨h.1.symm,(symm y x).trans h.2⟩
  obtain ⟨f,hf⟩ := proper i
  have hc (S) (h : ∀ x ∈ S, ∀ y ∈ S, ¬ R x y) := cap i S fun x hx y hy hne he =>
    h x hx y hy ⟨hne,he⟩
  have grow := expand R hs ⟨f,fun x y h => hf x y h.1 h.2⟩ U hc
  have start (a) (ha : a ∈ N i {x}) : R x a := by
    obtain ⟨b,hb,h⟩ := (mem_filter.mp ha).2
    exact mem_singleton.mp hb ▸ h
  let X := N i {x}
  let Y := N i X
  have indX : ∀ a ∈ X, ∀ b ∈ X, ¬ R a b := by
    intro a ha b hb h
    exact tri i x a b (start a ha).1 h.1 (start b hb).1 ⟨(start a ha).2,h.2,(start b hb).2⟩
  have indY : ∀ y ∈ Y, ∀ z ∈ Y, ¬ R y z := by
    intro y hy z hz h
    obtain ⟨a,ha,ay,hay⟩ := (mem_filter.mp hy).2
    obtain ⟨b,hb,bz,hbz⟩ := (mem_filter.mp hz).2
    exact no_two_step_edge c symm tri pent i x a y z b (start a ha).1 ay h.1 bz
      (start b hb).1 (start a ha).2 hay h.2 hbz (start b hb).2
  have hxy := grow X Y indX (hN X)
  constructor
  · change 6 * (X.card:ℝ) ≤ _
    linarith only [hxy,hc Y indY]
  intro high
  by_contra bad
  have hz := hc (N i Y) (fun y hy z hy' h => bad ⟨y,hy,z,hy',h⟩)
  have hyz := grow Y (N i Y) indY (hN Y)
  have big : (n:ℝ) < 10 * (X.card:ℝ) := by exact_mod_cast high
  linarith only [hxy,hyz,hz,big,small, show (0:ℝ) ≤ n by positivity]

/-- Uniform density records with small maximum color degree. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), 2*I.card ≤ k →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (k:ℝ) * (3^I.card * (S.card:ℝ) - n) ≤ η * I.card * n) →
    let N (i : Fin k) (X : Finset (Fin n)) := univ.filter fun y => ∃ x ∈ X, x ≠ y ∧ c x y = i
    (∀ i x, 10 * (N i {x}).card ≤ n) → False

/-- The remaining degree range, with a forced edge between the endpoints
of two three-step walks from a vertex of large color degree. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ,
  ∀ (k n : ℕ) (c : Fin n → Fin n → Fin k), K ≤ k →
    δ ≤ (n : ℝ) / 3 ^ k →
    (∀ x y, c x y = c y x) →
    (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) →
    (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) →
    (¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i) →
    (∀ (I : Finset (Fin k)) (S : Finset (Fin n)), 2*I.card ≤ k →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) →
      (k:ℝ) * (3^I.card * (S.card:ℝ) - n) ≤ η * I.card * n) →
    let N (i : Fin k) (X : Finset (Fin n)) := univ.filter fun y => ∃ x ∈ X, x ≠ y ∧ c x y = i
    (∀ i x, 6 * ((N i {x}).card:ℝ) ≤ n + 4 * (η*n/k)) →
    (∃ i x, n < 10 * (N i {x}).card ∧ ∃ y ∈ N i (N i (N i {x})),
      ∃ z ∈ N i (N i (N i {x})), y ≠ z ∧ c y z = i) → False

theorem main : H1 → H2 → OMA.R_mo_513849_R1.H2 := by
  classical
  intro sparse heavy δ hδ
  obtain ⟨a,ha,A,hA⟩ := sparse δ hδ
  obtain ⟨b,hb,B,hB⟩ := heavy δ hδ
  let η := min a (min b (1/100))
  have hη : 0 < η := by unfold η; positivity
  have ηa : η ≤ a := min_le_left ..
  have ηb : η ≤ b := (min_le_right ..).trans (min_le_left ..)
  have ηsmall : η ≤ 1/100 := (min_le_right ..).trans (min_le_right ..)
  let P := fun k n : ℕ =>
    ∃ c : Fin n → Fin n → Fin k,
      (∀ x y, c x y = c y x) ∧
      (∀ i x y z, x ≠ y → y ≠ z → x ≠ z → ¬ (c x y = i ∧ c y z = i ∧ c x z = i)) ∧
      (∀ i, ∃ f : Fin n → Fin 3, ∀ x y, x ≠ y → c x y = i → f x ≠ f y) ∧
      ¬ ∃ (i : Fin k) (p : Fin 5 ↪ Fin n), ∀ t, c (p t) (p (t+1)) = i
  have size : ∀ k n, P k n → n ≤ 3^k := by
    rintro k n ⟨c,s,t,p,-⟩
    exact bound (show Good 3 k n from ⟨c,s,t,p⟩)
  refine ⟨1,1,by norm_num,?_⟩
  by_contra h
  have large (L : ℕ) : ∃ k n, L ≤ k ∧ P k n ∧ δ ≤ (n:ℝ) / 3^k := by
    by_contra no
    apply h
    refine ⟨L,?_⟩
    intro k n c hk hd s t p _ _ pen
    exact no ⟨k,n,hk,⟨c,s,t,p,pen⟩,hd⟩
  obtain ⟨k,n,hk,⟨c,s,t,p,pen⟩,hd,opt⟩ :=
    record P δ (δ*η) (max 2 (max A B)) (by positivity) size large
  have hk2 : 2 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have uniform (z : ℝ) (hz : η ≤ z) (I : Finset (Fin k)) (S : Finset (Fin n))
      (hi : 2*I.card ≤ k) (avoid : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ∉ I) :
      (k:ℝ) * (3^I.card * (S.card:ℝ) - n) ≤ z * I.card * n := by
    have hj : I.card ≤ k := by omega
    have hrec := opt (k-I.card) S.card (by omega) (by omega)
      (restrict_colors c s t p pen I S (by omega) avoid)
    rw [show (k:ℝ) - ↑(k-I.card) = I.card by rw [Nat.cast_sub hj]; ring] at hrec
    have aux : (S.card:ℝ)/3^(k-I.card) = 3^I.card * (S.card:ℝ)/3^k := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hj, mul_comm]
    rw [aux, ← sub_div, ← mul_div_assoc] at hrec
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (3:ℝ)^k)).mp
    refine hrec.trans ?_
    rw [show z * (I.card:ℝ) * n / 3^k = (n:ℝ) / 3^k * z * I.card by ring]
    gcongr
  let U := η * n / k
  have small : 100 * U ≤ n := by
    unfold U
    rw [← mul_div_assoc, div_le_iff₀ hk0]
    have kl : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [mul_le_mul_of_nonneg_right ηsmall (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg (α := ℝ) n)]
  have cap (i : Fin k) (S : Finset (Fin n))
      (ind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ i) :
      3 * (S.card:ℝ) ≤ n + U := by
    have hu := uniform η le_rfl {i} S (by simpa using hk2)
      (by simpa only [mem_singleton] using ind)
    simp only [card_singleton,Nat.cast_one,pow_one,mul_one] at hu
    unfold U
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hk0, mul_comm]
    exact hu
  let N (i : Fin k) (X : Finset (Fin n)) := univ.filter fun y => ∃ x ∈ X, x ≠ y ∧ c x y = i
  have dg := degrees c s t p pen U small cap
  by_cases lo : ∀ i x, 10 * (N i {x}).card ≤ n
  · exact hA k n c (by omega) hd s t p pen (uniform a ηa) lo
  push Not at lo
  obtain ⟨i,x,high⟩ := lo
  refine hB k n c (by omega) hd s t p pen (uniform b ηb) ?_
    ⟨i,x,high,(dg i x).2 high⟩
  intro j y
  refine (dg j y).1.trans ?_
  unfold U
  gcongr


end OMA.R_mo_513849_R1_H2_R1
