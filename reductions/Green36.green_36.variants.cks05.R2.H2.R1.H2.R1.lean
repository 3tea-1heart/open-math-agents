import OMAReductions.R_Green36_green_36_variants_cks05_R2_H2_R1

-- Reduction Green36.green_36.variants.cks05.R2.H2.R1.H2.R1 of step Green36.green_36.variants.cks05.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
The unconditional part gives a seed for every ε above
ab/(a+b), with a = log₂(4/3) and b = log₂(5/4). The lemma log_weights
checks that this threshold is strictly below 2/11. The support argument
follows CKSU05 and the parent reduction by @emirhanbakir.

For the remaining errors, H1 asks for growth of a weighted count.
H2 concerns sparse intersections of grid walks. The proof first
chooses good column lists, turns the sparse separator into a weighted
packing by induction and discards columns independently in each row.
A common-neighbor argument gives a small fourfold difference set.
We model it in a finite group, select rows with a Gaussian potential,
and pass from approximate agreement to exact agreement by sampling.
Finally we thin the resulting cover to its exclusive part. The labels
of the simultaneous double product family are constructed at this
last stage.
-/

namespace OMA.R_Green36_green_36_variants_cks05_R2_H2_R1_H2_R1

open scoped Pointwise
open Finset

/-- The weighted wedge count for an integer difference graph. The colors
can also come from a mixed residue box. Here U and T are the two
neighborhoods, P records colors on a column and W counts common shifts.
A wedge loses one unit for each disagreement outside a nearly antipodal
cap and for each overlapping column missed by the grid walk. The
subtraction in the final sum is truncated.

One family for testing the bound uses even q, p = q and u = q/2.
In the product of cyclic groups of sizes 6, 12p², u and d copies of m,
put rows at tag 1 and columns at tag 0. Use the whole u coordinate,
words of support sizes s and d-s respectively, and second coordinates
X_i = 4pi + i(i-1)/2 - (p-1)i for 0 ≤ i < 2p on rows and
[0,p) ∪ [4p,5p) on columns. Fill tag 3 with all H = 12p² u m^d
possible centers. Index all vertices consecutively and take F = [-3H,3H).
Take the full difference as color and accept tag 1 and nonzero word
coordinates. Use constant unit vectors. At a fixed row every admitted
column has the same neighborhood. For each fixed column word use a
separate grid with pu horizontal and pu vertical walks for the two
intervals. The gaps of X run through [3p+1,5p-1], so within a word
all cross-interval overlaps are covered. Only u-1 other copies of the
same second coordinate remain. Different words have disjoint colors.

With A = 2pu(m-1)^s, B = 2pu(m-1)^(d-s) the score is at least
H binom(d,s) A B² (q-u+1). For example the inequalities hold at
(k,q,d,s,m) = (20,415876220,491,219,5). This only tests a finite
scale. For growth one can vary the local support patterns and tolerate
errors in the score before choosing any common neighborhood. -/
def H1 : Prop :=
  open scoped Classical in
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ q : ℕ, 2 ≤ q ∧
  ∃ (R D F : Finset ℤ) (δ : ℤ → ℤ → ℤ) (d : ℕ) (r : ℤ) (v : ℤ → Fin d → ℤ)
    (γ : ℤ → ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })),
    let t := q ^ k
    let U (a : ℤ) := R.filter fun b => δ a b ∈ D
    let T (b : ℤ) := R.filter fun x => δ x b ∈ D
    let P (b : ℤ) := (T b).image fun x => δ x b
    let Z (a b : ℤ) := Set.range (γ a b).2.val
    let J (a : ℤ) := R.filter fun x => r < ((32*(2*k+3) : ℕ) : ℤ) * ∑ i, (v a i + v x i)^2
    let W (a b : ℤ) := (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card
    let E (a b c : ℤ) := (((T c \ T b) ∪ (T b \ T c)) ∩ J a).card +
      ((U a).filter fun y => Disjoint (Z a b) (Z a y) ∧ ¬Disjoint (P b) (P y)).card
    ((∀ x y, δ x y = x-y) ∨
      ∃ (l : ℕ) (m : Fin l → ℕ) (g : ℤ → ∀ i, ZMod (m i)),
        (∀ i, m i ≠ 0) ∧ (∏ i, m i) ≤ q^3*(t*t) ∧ Set.InjOn g ↑R ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a ∈ R, g x - g y = g z - g a → δ x y = δ z a) ∧
    R.card ≤ q^3 * (t*t) ∧ F.card ≤ q^3 * (t*t) ∧
    0 < r ∧ (∀ a ∈ R, ∑ i, (v a i)^2 = r ∧ (U a).card ≤ t*q ∧ (T a).card ≤ t*q ∧
      ∀ K ⊆ U a, (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z a b) (Z a c)) →
        2^K.card ≤ q^2) ∧
    t^6 ≤ ∑ a ∈ R, ∑ c ∈ U a, ∑ b ∈ U a, W a b * (q - E a b c)

/-- Weak separator for sparse intersections of finite grid walks.
Joining consecutive points by unit segments gives a string graph with
exactly these edges. Lee's separator theorem in the form of Fox, Pach
and Suk, arXiv 2112.02378, Lemma 2.1, gives this by taking the degree
fraction small enough in terms of r. No dense case is required. -/
def H2 : Prop :=
  open scoped Classical in
  ∀ r : ℕ, 0 < r → ∃ C₀ : ℕ, ∀ (L : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })),
    let Z (b : ℤ) := Set.range (γ b).2.val
    2 ≤ L.card →
    (∀ a ∈ L, 2^C₀ * (L.filter fun b => b ≠ a ∧ ¬Disjoint (Z a) (Z b)).card < L.card) →
    ∃ A ⊆ L, ∃ B ⊆ L, Disjoint A B ∧ 3*A.card ≤ 2*L.card ∧ 3*B.card ≤ 2*L.card ∧
      (4*r-1)*L.card ≤ 4*r*(A.card+B.card) ∧ ∀ a ∈ A, ∀ b ∈ B, Disjoint (Z a) (Z b)

lemma normalize_rows {d : ℕ} (v : ℤ → Fin d → ℤ) (r : ℤ) (hr : 0 < r) :
    ∃ u : ℤ → EuclideanSpace ℝ (Fin d),
      (∀ a, ∑ i, (v a i)^2 = r → ‖u a‖ = 1) ∧
      ∀ a x (B : ℕ), 1 < (B : ℝ) * ‖u a + u x‖^2 ↔
        r < (B : ℤ) * ∑ i, (v a i + v x i)^2 := by
  let f (a) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => (v a i : ℝ)
  let z := Real.sqrt (r:ℝ)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hz : 0 < z := Real.sqrt_pos.2 hr'
  have hsq : z^2 = (r:ℝ) := Real.sq_sqrt hr'.le
  refine ⟨fun a => z⁻¹ • f a,?_,?_⟩
  · intro a ha
    have he : ‖f a‖^2 = (r:ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [f,Real.norm_eq_abs,sq_abs]
      exact_mod_cast ha
    have he' : ‖f a‖ = z := by nlinarith [norm_nonneg (f a)]
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),he',inv_mul_cancel₀ hz.ne']
  · intro a x B
    have he : ‖f a + f x‖ ^ 2 = (∑ i, (v a i + v x i)^2 : ℤ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [f,PiLp.add_apply,Real.norm_eq_abs,sq_abs]
      push_cast
      rfl
    rw [← smul_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,hsq,he,
      inv_mul_eq_div, ← mul_div_assoc,lt_div_iff₀ hr',one_mul]
    exact_mod_cast Iff.rfl

/-- Choose a reference column using the actual weighted count, then
discard every column with zero reward. -/
lemma choose_wedge (q : ℕ) (U : Finset ℤ) (W : ℤ → ℕ) (E : ℤ → ℤ → ℕ) :
    ∃ V ⊆ U, (V = ∅ ∨ ∃ c ∈ U, ∀ b ∈ V, E b c ≤ q) ∧
      ∑ c ∈ U, ∑ b ∈ U, W b * (q - E b c) ≤ U.card*q*∑ b ∈ V, W b := by
  by_cases hu : U.Nonempty
  · let S (c) := U.filter fun b => E b c < q
    obtain ⟨c,hc,hm⟩ := exists_max_image U (fun c => ∑ b ∈ S c, W b) hu
    refine ⟨S c, filter_subset _ _, Or.inr ⟨c,hc,fun b hb => (mem_filter.mp hb).2.le⟩,?_⟩
    calc
      _ ≤ ∑ _d ∈ U, q * ∑ b ∈ S c, W b := by
        refine sum_le_sum fun d hd => ?_
        refine le_trans ?_ (Nat.mul_le_mul_left q (hm d hd))
        rw [mul_sum]
        unfold S
        rw [sum_filter]
        refine sum_le_sum fun b _ => ?_
        by_cases he : E b d < q
        · rw [if_pos he,mul_comm q]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        · rw [if_neg he, Nat.sub_eq_zero_of_le (le_of_not_gt he),mul_zero]
      _ = _ := by simp [mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hu]
    exact ⟨∅,by simp⟩

open scoped Classical in
lemma strip_wedges (h : H1) :
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ q : ℕ, 2 ≤ q ∧
  ∃ (R D F : Finset ℤ) (δ : ℤ → ℤ → ℤ) (L : ℤ → Finset ℤ)
      (d : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin d)),
    let t := q ^ k
    let T (b : ℤ) := R.filter fun x => δ x b ∈ D
    let P (b : ℤ) := (T b).image fun x => δ x b
    let J (a : ℤ) := R.filter fun x => 1 < 32 * ((2*k+3 : ℕ) : ℝ) * ‖v a + v x‖ ^ 2
    ((∀ x y, δ x y = x-y) ∨
      ∃ (l : ℕ) (m : Fin l → ℕ) (g : ℤ → ∀ i, ZMod (m i)),
        (∀ i, m i ≠ 0) ∧ (∏ i, m i) ≤ q^3*(t*t) ∧ Set.InjOn g ↑R ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a ∈ R, g x - g y = g z - g a → δ x y = δ z a) ∧
    R.card ≤ q^3 * (t*t) ∧ F.card ≤ q^3 * (t*t) ∧
    (∀ a ∈ R, L a ⊆ R ∧ (L a).card ≤ t*q ∧ (R.filter fun x => a ∈ L x).card ≤ t*q) ∧
    t^5 ≤ q^2 * ∑ a ∈ R, ∑ b ∈ L a, (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card ∧
    (∀ a ∈ R, ‖v a‖ = 1) ∧
    ∀ a ∈ R, ∃ (S : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })),
      let Z (b : ℤ) := Set.range (γ b).2.val
      a ∈ S ∧
      (∀ K ⊆ L a, (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z b) (Z c)) →
        2^K.card ≤ q^2) ∧
      ∀ b ∈ L a, δ a b ∈ D ∧ (((S \ T b) ∪ (T b \ S)) ∩ J a).card ≤ q ∧
        ((L a).filter fun c => Disjoint (Z b) (Z c) ∧ ¬Disjoint (P b) (P c)).card ≤ q := by
  classical
  intro N
  obtain ⟨k,hk,q,hq,R,D,F,δ,d,r,v,γ,hδ,hR,hF,hr,hdata,hscore⟩ := h N
  obtain ⟨u,hu,hn⟩ := normalize_rows v r hr
  let t := q ^ k
  let U (a : ℤ) := R.filter fun b => δ a b ∈ D
  let T (b : ℤ) := R.filter fun x => δ x b ∈ D
  let P (b : ℤ) := (T b).image fun x => δ x b
  let Z (a b : ℤ) := Set.range (γ a b).2.val
  let J (a : ℤ) := R.filter fun x => r < ((32*(2*k+3) : ℕ) : ℤ) * ∑ i, (v a i + v x i)^2
  let W (a b : ℤ) := (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card
  let E (a b c : ℤ) := (((T c \ T b) ∪ (T b \ T c)) ∩ J a).card +
    ((U a).filter fun y => Disjoint (Z a b) (Z a y) ∧ ¬Disjoint (P b) (P y)).card
  choose L hL hgood hsum using fun a => choose_wedge q (U a) (W a) (E a)
  have hj (a : ℤ) :
      R.filter (fun x => 1 < 32 * ((2*k+3 : ℕ) : ℝ) * ‖u a + u x‖^2) = J a := by
    ext x
    simp only [J,mem_filter]
    refine and_congr_right fun _ => ?_
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hn a x (32*(2*k+3))
  refine ⟨k,hk,q,hq,R,D,F,δ,L,d,u,hδ,hR,hF,?_,?_,fun a ha => hu a (hdata a ha).1,?_⟩
  · intro a ha
    refine ⟨(hL a).trans (filter_subset _ _),
      (card_le_card (hL a)).trans (hdata a ha).2.1,?_⟩
    refine le_trans (card_le_card ?_) (hdata a ha).2.2.1
    intro x hx
    obtain ⟨hxr,hxa⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxr,(mem_filter.mp (hL x hxa)).2⟩
  · have ht : 0 < t := pow_pos (by omega : 0 < q) k
    apply Nat.le_of_mul_le_mul_left _ ht
    calc
      t * t^5 = t^6 := by ring
      _ ≤ ∑ a ∈ R, ∑ c ∈ U a, ∑ b ∈ U a, W a b * (q - E a b c) := hscore
      _ ≤ ∑ a ∈ R, t*q*q*∑ b ∈ L a, W a b := by
        refine sum_le_sum fun a ha => (hsum a).trans ?_
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hdata a ha).2.1)
      _ = t * (q^2 * ∑ a ∈ R, ∑ b ∈ L a, W a b) := by rw [← mul_sum]; ring
  · intro a ha
    have hcl (K : Finset ℤ) (hk : K ⊆ L a) := (hdata a ha).2.2.2 K (hk.trans (hL a))
    rcases hgood a with hempty | ⟨c,hc,hce⟩
    · refine ⟨{a},γ a,mem_singleton_self _,hcl,fun b hb => ?_⟩
      simp [hempty] at hb
    refine ⟨T c,γ a,mem_filter.mpr ⟨ha,(mem_filter.mp hc).2⟩,hcl,fun b hb => ?_⟩
    have he := hce b hb
    unfold E at he
    refine ⟨(mem_filter.mp (hL a hb)).2,?_,?_⟩
    · rw [← hj a] at he
      exact (Nat.le_add_right _ _).trans he
    refine le_trans (card_le_card ?_) ((Nat.le_add_left _ _).trans he)
    exact fun x hx => mem_filter.mpr ((mem_filter.mp hx).imp (fun h => hL a h) id)

/-- Integer Bernoulli inequality. -/
lemma pow_gap (d s : ℕ) (hd : 1 ≤ d) :
    d^(s+1) ≤ d*(d-1)^s + s*d^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Nat.mul_le_mul_right (d-1) ih
    have h2 : d^(s+1)*d = d^(s+1)*(d-1)+d^(s+1) := by
      rw [← Nat.mul_succ, show (d-1).succ = d by omega]
    calc
      _ = d^(s+1)*d := pow_succ d _
      _ ≤ (d*(d-1)^s + s*d^s)*(d-1) + d^(s+1) := (le_of_eq h2).trans (by omega)
      _ = d*(d-1)^s*(d-1) + s*d^s*(d-1) + d^(s+1) := by ring
      _ ≤ d*(d-1)^s*(d-1) + s*d^s*d + d^(s+1) := by gcongr; omega
      _ = _ := by ring

lemma sparse_div {s n x : ℕ} (hx : 3*x ≤ 2*n) :
    (4*(s+1))^(s+1)*x ≤ (4*(s+1)-1)^(s+1)*n := by
  let d := 4*(s+1)
  have h1 := pow_gap d (s+1) (by unfold d;omega)
  have h2 : 2*d^(s+1) ≤ 3*(d-1)^(s+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s+1 by omega)
    rw [show (s+1)*(2*d^(s+1)) = 2*((s+1)*d^(s+1)) by ring]
    rw [pow_succ d (s+1)] at h1
    have he : d^(s+1)*d = 4*((s+1)*d^(s+1)) := by unfold d; ring
    have he' : d*(d-1)^(s+1) = 4*((s+1)*(d-1)^(s+1)) := by unfold d; ring
    rw [he,he'] at h1
    rw [show (s+1)*(3*(d-1)^(s+1)) = 3*((s+1)*(d-1)^(s+1)) by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  calc
    _ = d^(s+1)*(3*x) := by change 3*(d^(s+1)*x) = _; ring
    _ ≤ d^(s+1)*(2*n) := Nat.mul_le_mul_left _ hx
    _ = (2*d^(s+1))*n := by ring
    _ ≤ (3*(d-1)^(s+1))*n := Nat.mul_le_mul_right _ h2
    _ = _ := by unfold d; ring

lemma part_scaled {s n x a K u : ℕ} (hx : 3*x ≤ 2*n)
    (h : x^s ≤ K*a^(s+1)) (hu : K*u^(s+1) < n^s) :
    4*(s+1)*u*x ≤ (4*(s+1)-1)*n*a ∧
    (0 < x → 4*(s+1)*u*x < (4*(s+1)-1)*n*a) := by
  by_cases hx0 : 0 < x
  · let d := 4*(s+1)
    have hh : 4*(s+1)*u*x < (4*(s+1)-1)*n*a := by
      apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero s)).mp
      apply Nat.lt_of_mul_lt_mul_left (a:=K)
      have hd : 0 < d := by unfold d; omega
      calc
        _ = d^(s+1)*x^(s+1)*(K*u^(s+1)) := by
          change K*(d*u*x)^(s+1) = _
          rw [mul_pow, mul_pow]
          ring
        _ < d^(s+1)*x^(s+1)*n^s := Nat.mul_lt_mul_of_pos_left hu (by positivity)
        _ = (d^(s+1)*x)*(x^s*n^s) := by ring
        _ ≤ ((d-1)^(s+1)*n) * ((K*a^(s+1))*n^s) :=
          Nat.mul_le_mul (sparse_div hx) (Nat.mul_le_mul_right _ h)
        _ = K*((d-1)*n*a)^(s+1) := by rw [mul_pow,mul_pow]; ring
    exact ⟨hh.le, fun _ => hh⟩
  · rw [show x = 0 by omega]
    simp

lemma join_sparse {s n x y a b K : ℕ} (hn : 0 < n)
    (hx : 3*x ≤ 2*n) (hy : 3*y ≤ 2*n)
    (hp : (4*(s+1)-1)*n ≤ 4*(s+1)*(x+y))
    (hA : x^s ≤ K*a^(s+1)) (hB : y^s ≤ K*b^(s+1)) :
    n^s ≤ K*(a+b)^(s+1) := by
  by_contra! hu
  have h1 := (part_scaled hx hA hu).2 (by
    by_contra! h
    rw [show x = 0 by omega,zero_add] at hp
    have h9 := Nat.mul_le_mul_left (4*(s+1)) hy
    have hd : 1 ≤ 4*(s+1) := by omega
    have he := Nat.sub_add_cancel hd
    nlinarith only [hp,h9,congrArg (· * n) he, show 0 < (s+1)*n by positivity,hn,
      show n ≤ (s+1)*n by exact Nat.le_mul_of_pos_left n (by omega)])
  have h2 := (part_scaled hy hB hu).1
  have h3 := Nat.mul_le_mul_right (a+b) hp
  nlinarith only [h1,h2,h3]

/-- An integer-power version of the sparse and dense induction in
Fox, Pach and Suk. Every dense descent decreases the clique bound. -/
lemma curve_independence (hcut : H2) (s : ℕ) (hs : 0 < s) :
    ∃ J : ℕ, ∀ (L : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })) (w : ℕ),
      let Z (b : ℤ) := Set.range (γ b).2.val
      (∀ K ⊆ L, (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z b) (Z c)) →
        K.card ≤ w) →
      ∃ V ⊆ L, (↑V : Set ℤ).PairwiseDisjoint Z ∧
        L.card^s ≤ (2^J)^w*V.card^(s+1) := by
  classical
  obtain ⟨C₀,hC⟩ := hcut (s+1) (by omega)
  refine ⟨C₀*s,?_⟩
  intro L γ
  let Z (b : ℤ) := Set.range (γ b).2.val
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro w _Z hw
    by_cases h : 2 ≤ L.card
    · have hlt {L' : Finset ℤ} (hsub : L' ⊆ L) (hc : L'.card < L.card) :
          L' ⊂ L := ssubset_def.mpr ⟨hsub,fun ht => (not_le.mpr hc) (card_le_card ht)⟩
      by_cases hsp : ∀ a ∈ L,
          2^C₀ * (L.filter fun b => b ≠ a ∧ ¬Disjoint (Z a) (Z b)).card < L.card
      · obtain ⟨A,hA,B,hB,hd,ha,hb,hp,hsep⟩ := hC L γ h hsp
        obtain ⟨I,hi,hip,hic⟩ := ih A (hlt hA (by omega)) w
          (fun K hk => hw K (hk.trans hA))
        obtain ⟨J,hj,hjp,hjc⟩ := ih B (hlt hB (by omega)) w
          (fun K hk => hw K (hk.trans hB))
        refine ⟨I ∪ J, union_subset (hi.trans hA) (hj.trans hB),?_,?_⟩
        · rw [coe_union]
          exact hip.union hjp (fun _ h _ g _ => hsep _ (hi h) _ (hj g))
        · rw [card_union_of_disjoint (hd.mono hi hj)]
          exact join_sparse (by omega) ha hb hp hic hjc
      · push Not at hsp
        obtain ⟨a,ha,hle⟩ := hsp
        let S := L.filter fun b => b ≠ a ∧ ¬Disjoint (Z a) (Z b)
        have hS : S ⊆ L := filter_subset _ _
        have haS : a ∉ S := by simp [S]
        have hss : S ⊂ L := ssubset_def.mpr ⟨hS,fun h' => haS (h' ha)⟩
        have hw1 : 1 ≤ w := by
          simpa using hw {a} (singleton_subset_iff.mpr ha) (by simp)
        have hv (K : Finset ℤ) (hK : K ⊆ S)
            (hp : (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z b) (Z c))) :
            K.card ≤ w-1 := by
          have hai : a ∉ K := fun h' => haS (hK h')
          have hk : (insert a K).card ≤ w := by
            refine hw _ (insert_subset ha (hK.trans hS)) ?_
            intro b hb c hc hne
            rcases mem_insert.mp hb with rfl | h₁ <;>
              rcases mem_insert.mp hc with rfl | h₂
            · exact (hne rfl).elim
            · exact (mem_filter.mp (hK h₂)).2.2
            · exact fun h' => (mem_filter.mp (hK h₁)).2.2 h'.symm
            · exact hp h₁ h₂ hne
          rw [card_insert_of_notMem hai] at hk
          omega
        obtain ⟨V,hV,hdis,hbound⟩ := ih S hss (w-1) hv
        refine ⟨V,hV.trans hS,hdis,?_⟩
        calc
          _ ≤ (2^C₀ * S.card)^s := Nat.pow_le_pow_left hle _
          _ = 2^(C₀*s) * S.card^s := by rw [mul_pow,pow_mul]
          _ ≤ 2^(C₀*s) * ((2^(C₀*s))^(w-1)*V.card^(s+1)) := Nat.mul_le_mul_left _ hbound
          _ = _ := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hw1]
    · by_cases he : L = ∅
      · subst L
        refine ⟨∅,Subset.refl _,by simp,?_⟩
        simp [zero_pow hs.ne']
      · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
        have hw1 : 1 ≤ w := by
          simpa using hw {x} (singleton_subset_iff.mpr hx) (by simp)
        refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
        rw [card_singleton,one_pow,mul_one]
        exact (Nat.pow_le_pow_left (show L.card ≤ 1 by omega) s).trans
          ((one_pow s).le.trans (Nat.one_le_iff_ne_zero.mpr (by positivity)))

/-- Convert an independence estimate hereditary on subsets into an estimate
for arbitrary natural weights. Group weights by powers of Q below the
weight of an optimal packing. -/
lemma layer_bound {β : Type} (Z : ℤ → Set β) (L : Finset ℤ) (w : ℤ → ℕ)
    {Q j : ℕ} (hQ : j+1 ≤ Q) (hn : L.card ≤ Q^j)
    (hp : ∀ S ⊆ L, ∃ V ⊆ S, (↑V : Set ℤ).PairwiseDisjoint Z ∧ S.card ≤ Q*V.card) :
    ∃ V ⊆ L, (↑V : Set ℤ).PairwiseDisjoint Z ∧
      ∑ b ∈ L, w b ≤ Q^3 * ∑ b ∈ V, w b := by
  classical
  have hQ0 : 0 < Q := by omega
  let F := L.powerset.filter fun (V : Finset ℤ) => (↑V : Set ℤ).PairwiseDisjoint Z
  obtain ⟨V,hV,hopt⟩ := exists_max_image F (fun V => ∑ b ∈ V, w b)
    (show F.Nonempty from ⟨∅,by simp [F]⟩)
  obtain ⟨hv,hd⟩ := mem_filter.mp hV
  let W := ∑ b ∈ V, w b
  have hw (b) (hb : b ∈ L) : w b ≤ W := by
    simpa using hopt {b} (by simp [F,hb])
  let U (i : ℕ) := L.filter fun b => W < w b * Q^i
  have hs (i) : (U i).card * W ≤ Q * W * Q^i := by
    obtain ⟨A,hA,ha,hc⟩ := hp (U i) (filter_subset _ _)
    have hb := hopt A (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans (filter_subset _ _)),ha⟩)
    calc
      _ ≤ Q*A.card*W := Nat.mul_le_mul_right _ hc
      _ = Q*(∑ _b ∈ A, W) := by simp [mul_assoc]
      _ ≤ Q*(∑ b ∈ A, w b * Q^i) := Nat.mul_le_mul_left _
        (sum_le_sum fun b h => (mem_filter.mp (hA h)).2.le)
      _ ≤ _ := by rw [← sum_mul, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  have total (i : ℕ) : ∑ b ∈ U i, w b ≤ i*(Q^2 * W) := by
    induction i with
    | zero =>
      have he : U 0 = ∅ := by
        ext b
        simp [U]
        exact fun hb => hw _ hb
      simp [he]
    | succ i ih =>
      have hu : U i ⊆ U (i+1) := by
        intro b h
        obtain ⟨hb,h⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hb,h.trans_le
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ0 (by omega)))⟩
      have he (b) (hb : b ∈ U (i+1) \ U i) : w b * Q^i ≤ W := by
        obtain ⟨hb',hn⟩ := mem_sdiff.mp hb
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨(mem_filter.mp hb').1,h⟩)
      have layer : (∑ b ∈ U (i+1) \ U i, w b) ≤ Q^2 * W := by
        apply Nat.le_of_mul_le_mul_right _ (pow_pos hQ0 i)
        rw [sum_mul]
        calc
          _ ≤ ∑ _b ∈ U (i+1) \ U i, W := sum_le_sum he
          _ = (U (i+1) \ U i).card * W := by simp
          _ ≤ (U (i+1)).card * W := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
          _ ≤ Q*W*Q^(i+1) := hs _
          _ = _ := by ring
      rw [← sum_sdiff hu,add_mul,one_mul,add_comm (i*_)]
      exact Nat.add_le_add layer ih
  have tail : (∑ b ∈ L \ U j, w b) ≤ W := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hQ0 j)
    rw [sum_mul]
    calc
      _ ≤ ∑ _b ∈ L \ U j, W := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨hbl,hbu⟩ := mem_sdiff.mp hb
        exact le_of_not_gt fun h => hbu (mem_filter.mpr ⟨hbl,h⟩)
      _ = (L \ U j).card * W := by simp
      _ ≤ Q^j*W := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hn)
      _ = _ := Nat.mul_comm _ _
  refine ⟨V,mem_powerset.mp hv,hd,?_⟩
  rw [← sum_sdiff (show U j ⊆ L from filter_subset _ _)]
  refine (Nat.add_le_add tail (total j)).trans ?_
  calc
    _ ≤ (j+1)*(Q^2*W) := by
      have hW : W ≤ Q^2 * W := Nat.le_mul_of_pos_left _ (by positivity)
      nlinarith
    _ ≤ Q*(Q^2*W) := Nat.mul_le_mul_right _ hQ
    _ = _ := by change _ = Q^3 * W; ring

lemma pack_curves (hcut : H2) (j : ℕ) (hj : 0 < j) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ q : ℕ, 2 ≤ q →
      ∀ (L : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })) (w : ℤ → ℕ),
        let Z (b : ℤ) := Set.range (γ b).2.val
        L.card ≤ q^(m*j) →
        (∀ K ⊆ L, (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z b) (Z c)) →
          2^K.card ≤ q^2) →
        ∃ V ⊆ L, (↑V : Set ℤ).PairwiseDisjoint Z ∧
          ∑ b ∈ L, w b ≤ (q^m)^3 * ∑ b ∈ V, w b := by
  obtain ⟨J,hJ⟩ := curve_independence hcut j hj
  refine ⟨2*J+j+1,?_⟩
  intro m hm q hq L γ w Z hn hcl
  rw [pow_mul] at hn
  have hq0 : 0 < q := by omega
  have hm' : j+1 ≤ q^m :=
    (show j+1 ≤ m by omega).trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq m))
  refine layer_bound Z L w hm' hn ?_
  intro S hS
  let u := Nat.log 2 (q^2)
  obtain ⟨V,hV,hd,hb⟩ := hJ S γ u (fun K hk hpair =>
    Nat.le_log_of_pow_le (by decide) (hcl K (hk.trans hS) hpair))
  have hu : (2^J)^u ≤ q^m := by
    rw [← pow_mul,mul_comm J,pow_mul]
    calc
      _ ≤ (q^2)^J := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by positivity)) _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right hq0 (by omega)
  refine ⟨V,hV,hd,?_⟩
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero j)).mp
  calc
    _ = S.card^j*S.card := pow_succ _ _
    _ ≤ ((2^J)^u*V.card^(j+1))*(q^m)^j := Nat.mul_le_mul hb ((card_le_card hS).trans hn)
    _ ≤ (q^m*V.card^(j+1))*(q^m)^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
    _ = _ := by simp only [Nat.succ_eq_add_one,mul_pow]; ring

lemma scale_block (N M k : ℕ) (hk : (M+4*(N+1)) * (N+1) ≤ k) :
    ∃ m ≥ M, 2 ≤ m ∧ k+1 ≤ m*(N+1) ∧
      5*(m*N)+3*m+2 ≤ 5*k ∧ 2*k+3 ≤ m*(2*N+3) ∧ N ≤ k := by
  let m := k / (N+1) + 1
  have hN : 0 < N+1 := by omega
  have hm : M+4*(N+1) < m := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hN).mpr hk)
  have hm1 : k < m*(N+1) := by rw [mul_comm]; exact Nat.lt_mul_div_succ k hN
  have hm2 : m*(N+1) ≤ k+(N+1) := by
    unfold m
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hn : N ≤ k := by
    have := Nat.div_le_self k (N+1)
    unfold m at hm
    omega
  refine ⟨m,by omega,by omega,hm1,?_,?_,hn⟩
  · rw [mul_add, mul_one] at hm2
    omega
  · nlinarith only [hm1,hm]

open scoped Classical in
lemma thin_curve {j M m q : ℕ} (hm : M ≤ m) (hm2 : 2 ≤ m) (hq : 2 ≤ q)
    (hc : ∀ n ≥ M, ∀ r : ℕ, 2 ≤ r →
      ∀ (L : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 })) (w : ℤ → ℕ),
        let Z (b : ℤ) := Set.range (γ b).2.val
        L.card ≤ r^(n*j) →
        (∀ K ⊆ L, (↑K : Set ℤ).Pairwise (fun b c => ¬Disjoint (Z b) (Z c)) →
          2^K.card ≤ r^2) →
        ∃ V ⊆ L, (↑V : Set ℤ).PairwiseDisjoint Z ∧
          ∑ b ∈ L, w b ≤ (r^n)^3 * ∑ b ∈ V, w b)
    (L : Finset ℤ) (γ : ℤ → (Σ l : ℕ, { f : Fin (l+1) → ℤ × ℤ //
      ∀ i : Fin l, |(f i.castSucc).1 - (f i.succ).1| +
        |(f i.castSucc).2 - (f i.succ).2| ≤ 1 }))
    (P : ℤ → Finset ℤ) (w : ℤ → ℕ)
    (hl : L.card ≤ q^(m*j))
    (hk : ∀ K ⊆ L, (↑K : Set ℤ).Pairwise
        (fun b c => ¬Disjoint (Set.range (γ b).2.val) (Set.range (γ c).2.val)) → 2^K.card ≤ q^2)
    (he : ∀ b ∈ L, (L.filter fun c => Disjoint (Set.range (γ b).2.val) (Set.range (γ c).2.val)
      ∧ ¬Disjoint (P b) (P c)).card ≤ q) :
    ∃ V ⊆ L, (∑ b ∈ L, w b) ≤ (q^m)^3 * (∑ b ∈ V, w b) ∧
      ∀ b ∈ V, (V.filter fun c => ¬Disjoint (P b) (P c)).card ≤ q^m := by
  have hq0 : 0 < q := by omega
  obtain ⟨V,hv,hd,hs⟩ := hc m hm q hq L γ w hl hk
  refine ⟨V,hv,hs,?_⟩
  intro b hb
  let Bad := L.filter fun c => Disjoint (Set.range (γ b).2.val) (Set.range (γ c).2.val) ∧
    ¬Disjoint (P b) (P c)
  have hsub : (V.filter fun c => ¬Disjoint (P b) (P c)) ⊆ insert b Bad := by
    intro c hc'
    obtain ⟨hcv,hcp⟩ := mem_filter.mp hc'
    by_cases hbc : b = c
    · exact hbc ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨hv hcv, hd hb hcv hbc,hcp⟩)
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  have hB : Bad.card ≤ q := he b (hv hb)
  exact le_trans (by nlinarith : Bad.card + 1 ≤ q^2) (Nat.pow_le_pow_right hq0 hm2)

/-- Recover the bounded-overlap lists after changing the base and
selecting a heavy disjoint family independently for each row. -/
lemma strip_curves (h1 : H1) (h2 : H2) :
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ q : ℕ, 2 ≤ q ∧
  ∃ (R D F : Finset ℤ) (δ : ℤ → ℤ → ℤ) (L : ℤ → Finset ℤ)
      (d : ℕ) (v : ℤ → EuclideanSpace ℝ (Fin d)),
    let t := q ^ k
    let T (b : ℤ) := R.filter fun x => δ x b ∈ D
    let P (b : ℤ) := (T b).image fun x => δ x b
    let J (a : ℤ) := R.filter fun x => 1 < 32 * ((2*k+3 : ℕ) : ℝ) * ‖v a + v x‖ ^ 2
    ((∀ x y, δ x y = x-y) ∨
      ∃ (l : ℕ) (m : Fin l → ℕ) (g : ℤ → ∀ i, ZMod (m i)),
        (∀ i, m i ≠ 0) ∧ (∏ i, m i) ≤ q^3*(t*t) ∧ Set.InjOn g ↑R ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a ∈ R, g x - g y = g z - g a → δ x y = δ z a) ∧
    R.card ≤ q^3 * (t*t) ∧ F.card ≤ q^3 * (t*t) ∧
    (∀ a ∈ R, L a ⊆ R ∧ (L a).card ≤ t*q ∧ (R.filter fun x => a ∈ L x).card ≤ t*q) ∧
    t^5 ≤ ∑ a ∈ R, ∑ b ∈ L a, (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card ∧
    (∀ a ∈ R, ‖v a‖ = 1) ∧
    ∀ a ∈ R, ∃ S : Finset ℤ, a ∈ S ∧
      ∀ b ∈ L a, δ a b ∈ D ∧ (((S \ T b) ∪ (T b \ S)) ∩ J a).card ≤ q ∧
        ((L a).filter fun c => ¬Disjoint (P b) (P c)).card ≤ q := by
  classical
  intro N
  have hwg := strip_wedges h1
  obtain ⟨M,hc⟩ := pack_curves h2 (N+1) (by omega)
  obtain ⟨k,hk,q,hq,R,D,F,δ,L,d,v,hδ,hR,hF,hL,hE,hv,hrow⟩ :=
    hwg ((M+4*(N+1))*(N+1))
  obtain ⟨m,hm,hm2,hmk,hm5,hm3,hNk⟩ := scale_block N M k hk
  let Q := q^m
  let w := Q^N
  let t := q^k
  let P (b : ℤ) := (R.filter fun x => δ x b ∈ D).image fun x => δ x b
  let J (a : ℤ) := R.filter fun x => 1 < 32 * ((2*k+3 : ℕ) : ℝ) * ‖v a + v x‖ ^ 2
  let J' (a : ℤ) := R.filter fun x => 1 < 32 * ((2*N+3 : ℕ) : ℝ) * ‖v a + v x‖ ^ 2
  let W (a b : ℤ) := (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card
  have hq0 : 0 < q := by omega
  have hqQ : q ≤ Q := Nat.le_self_pow (by omega : m ≠ 0) q
  have hbound : q^3*(t*t) ≤ Q^3*(w*w) := by
    unfold t w Q
    rw [← pow_add,← pow_add,← pow_add,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right hq0
    nlinarith
  have hbase : t*q ≤ w*Q := by
    unfold w Q t
    rw [← pow_succ,← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right hq0 hmk
  have hb (a : ℤ) (ha : a ∈ R) : (L a).card ≤ q^(m*(N+1)) :=
    (hL a ha).2.1.trans (by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hq0 hmk)
  have hthin (a : ℤ) : ∃ V : Finset ℤ, a ∈ R → V ⊆ L a ∧
      (∑ b ∈ L a, W a b) ≤ Q^3 * (∑ b ∈ V, W a b) ∧
      ∀ b ∈ V, (V.filter fun c => ¬Disjoint (P b) (P c)).card ≤ Q := by
    by_cases h : a ∈ R
    · obtain ⟨S,γ,_,hK,hbad⟩ := hrow a h
      obtain ⟨V,hV⟩ := thin_curve hm hm2 hq hc (L a) γ P (W a) (hb a h) hK
        (fun b hbl => (hbad b hbl).2.2)
      exact ⟨V,fun _ => hV⟩
    · exact ⟨∅,fun ha => (h ha).elim⟩
  choose V hV using hthin
  refine ⟨N,le_rfl,Q,hq.trans hqQ,R,D,F,δ,V,d,v,?_,hR.trans hbound,hF.trans hbound,
    ?_,?_,hv,?_⟩
  · rcases hδ with h | ⟨l,m',g,hg,hm',hi,he⟩
    · exact Or.inl h
    exact Or.inr ⟨l,m',g,hg,hm'.trans hbound,hi,he⟩
  · intro a ha
    obtain ⟨hsub,hsize,hback⟩ := hL a ha
    refine ⟨(hV a ha).1.trans hsub, (card_le_card (hV a ha).1).trans
      (hsize.trans hbase), (card_le_card ?_).trans (hback.trans hbase)⟩
    intro x hx
    obtain ⟨hxr,hxv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxr,(hV x hxr).1 hxv⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 * Q^3 by unfold Q; positivity)
    have hpow : q^2 * Q^3*w^5 ≤ t^5 := by
      unfold t w Q
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
      apply Nat.pow_le_pow_right hq0
      nlinarith
    refine hpow.trans (hE.trans ?_)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_sum]
    exact sum_le_sum fun a ha => (hV a ha).2.1
  · intro a ha
    obtain ⟨S,γ,hs,_,hnear⟩ := hrow a ha
    refine ⟨S,hs,fun b hbl => ?_⟩
    obtain ⟨hab,hw,_⟩ := hnear b ((hV a ha).1 hbl)
    refine ⟨hab,(card_le_card (inter_subset_inter (Subset.refl _) ?_)).trans
      (hw.trans hqQ),(hV a ha).2.2 b hbl⟩
    show J' a ⊆ J a
    intro x hX
    obtain ⟨hxr,hx⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨hxr,?_⟩
    refine hx.trans_le (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)

/-- A popular-difference bound via counting fibers. -/
lemma pop_count (A D : Finset ℤ) {Q t : ℕ} (h : ∀ d ∈ D,
    t*t ≤ Q * ((A ×ˢ A).filter fun z => z.1-z.2 = d).card) :
    D.card * (t*t) ≤ Q * (A.card*A.card) := by
  let f (z : ℤ × ℤ) := z.1-z.2
  have hs : ∑ d ∈ D, ((A ×ˢ A).filter fun z => z.1-z.2 = d).card ≤ A.card*A.card := by
    let S := (A ×ˢ A).filter fun z => f z ∈ D
    have hm : Set.MapsTo f (S : Set (ℤ × ℤ)) (D : Set ℤ) := fun _ h => (mem_filter.mp h).2
    have he (d) (hd : d ∈ D) :
        S.filter (fun z => f z = d) = (A ×ˢ A).filter fun z => z.1-z.2 = d := by
      ext z
      simp only [S,mem_filter]
      change (_ ∧ f z ∈ D) ∧ f z = d ↔ _ ∧ f z = d
      aesop
    rw [← card_product]
    refine le_trans ?_ (card_le_card (filter_subset (fun z => f z ∈ D) (A ×ˢ A)))
    change _ ≤ S.card
    rw [card_eq_sum_card_fiberwise hm]
    exact le_of_eq (sum_congr rfl fun d hd => congrArg Finset.card (he d hd).symm)
  calc
    _ = ∑ _ ∈ D, t*t := by simp
    _ ≤ ∑ d ∈ D, Q*((A ×ˢ A).filter fun z => z.1-z.2 = d).card := sum_le_sum h
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hs

lemma common_count (A R : Finset ℤ) (x y : ℤ) :
    (R.filter fun z => x-z ∈ A ∧ y-z ∈ A).card ≤
      ((A ×ˢ A).filter fun z => z.1-z.2 = x-y).card := by
  apply card_le_card_of_injOn (fun z => (x-z,y-z))
  · intro z hz
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,by dsimp; omega⟩
  · intro a _ b _ he
    have h : x-a = x-b := congrArg Prod.fst he
    omega

open scoped NNRat
lemma fourth_count {q t : ℕ} (X : Finset ℤ) (ht : 0 < t)
    (hx : t*t ≤ q^6*X.card) (hu : X.card ≤ q^3*(t*t))
    (hd : (X-X).card ≤ q^82 * (t*t)) :
    ((X-X)-(X-X)).card ≤ q^355 * (t*t) := by
  have hx0 : 0 < X.card := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hx
    exact (not_le.mpr (Nat.mul_pos ht ht)) hx
  have hr : (X-X).card ≤ q^88*X.card := by
    exact hd.trans ((Nat.mul_le_mul_left _ hx).trans_eq
      (by rw [← mul_assoc, ← pow_add]))
  have hle : (#(X-X):ℚ≥0) / X.card ≤ ((q^88 : ℕ):ℚ≥0) :=
    (div_le_iff₀ (by exact_mod_cast hx0 : (0:ℚ≥0) < X.card)).mpr (by exact_mod_cast hr)
  have hfour := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub (card_pos.mp hx0) X 2 2
  rw [two_nsmul] at hfour
  have hfour' := hfour.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 4) (by positivity))
  have hnat : ((X+X)-(X+X)).card ≤ (q^88)^4*X.card := by exact_mod_cast hfour'
  have hs : (X-X)-(X-X) ⊆ (X+X)-(X+X) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hy
    exact mem_sub.mpr ⟨_,add_mem_add ha hd,_,add_mem_add hb hc,by omega⟩
  exact (card_le_card hs).trans (hnat.trans ((Nat.mul_le_mul_left _ hu).trans_eq
    (by rw [← pow_mul,← mul_assoc,← pow_add])))

/-- Double-count occurrences of a listed edge in a common neighborhood. -/
lemma score_swap (R F : Finset ℤ) (L : ℤ → Finset ℤ) (hl : ∀ a ∈ R, L a ⊆ R) :
    let N (z) := R.filter fun a => a-z ∈ F
    (∑ z ∈ R, ∑ a ∈ N z, (L a ∩ N z).card) =
      ∑ a ∈ R, ∑ b ∈ L a, (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card := by
  let N (z) := R.filter fun a => a-z ∈ F
  have hw (a) (ha : a ∈ R) (z) :
      (L a ∩ N z).card = ∑ b ∈ L a, if b-z ∈ F then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext b
    simp only [N,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hl a ha h.1,h.2⟩⟩
  dsimp only
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hh : a-z ∈ F
  · simpa only [hh,true_and,↓reduceIte] using hw a ha z
  · simp [hh]

/-- Count bad pairs with an arbitrary relation. -/
lemma defects_swap (R F D : Finset ℤ) :
    let N (z) := R.filter fun a => a-z ∈ F
    (∑ z ∈ R, ∑ a ∈ N z, ((N z).filter fun b => a-b ∉ D).card) =
      ∑ a ∈ R, ∑ b ∈ R, if a-b ∈ D then 0 else
        (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card := by
  let L (a : ℤ) := R.filter fun b => a-b ∉ D
  refine Eq.trans ?_ ((score_swap R F L (fun _ _ => filter_subset _ _)).trans ?_)
  · apply sum_congr rfl
    intro z _
    refine sum_congr rfl fun a _ => ?_
    congr 1
    ext b
    simp [L,and_assoc,and_comm,and_left_comm]
  · apply sum_congr rfl
    intro a ha
    simp only [L,sum_filter,ite_not]

lemma rare_sum {q t : ℕ} (R F D : Finset ℤ) (hr : R.card ≤ q^3*(t*t))
    (hd : ∀ a ∈ R, ∀ b ∈ R, a-b ∉ D →
      q^32*(R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card ≤ t*t) :
    let N (z) := R.filter fun a => a-z ∈ F
    q^32 * (∑ z ∈ R, ∑ a ∈ N z, ((N z).filter fun b => a-b ∉ D).card) ≤ q^6*t^6 := by
  dsimp only
  rw [defects_swap R F D]
  rw [mul_sum]
  calc
    _ ≤ ∑ _a ∈ R, ∑ _b ∈ R, t*t := by
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      refine sum_le_sum fun b hb => ?_
      split
      · simp
      · next h => exact hd a ha b hb h
    _ = R.card*(R.card*(t*t)) := by simp
    _ ≤ (q^3*(t*t))*((q^3*(t*t))*(t*t)) := by gcongr
    _ = _ := by ring

lemma select_hub {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t)
    (R : Finset ℤ) (hr : R.card ≤ q^3*(t*t)) (E B : ℤ → ℕ)
    (he : ∀ z ∈ R, E z ≤ q^4*t^3)
    (hs : t^5 ≤ ∑ z ∈ R, E z)
    (hb : q^32 * (∑ z ∈ R, B z) ≤ q^6*t^6) :
    ∃ z ∈ R, t^3 ≤ q^4 * E z ∧ q^18 * B z ≤ t^4 := by
  have hq0 : 0 < q := by omega
  by_contra! hn
  have hall (z) (hz : z ∈ R) : q^4*t*E z ≤ t^4 + q^26*B z := by
    by_cases h : t^3 ≤ q^4 * E z
    · refine le_add_left (le_trans (Nat.mul_le_mul_left _ (he z hz)) ?_)
      calc
        _ = q^8 * t^4 := by ring
        _ ≤ q^8 * (q^18 * B z) := Nat.mul_le_mul_left _ (hn _ hz h).le
        _ = _ := by ring
    · refine le_add_right ?_
      calc
        _ = t * (q^4 * E z) := by ring
        _ ≤ t * t^3 := Nat.mul_le_mul_left _ (le_of_not_ge h)
        _ = _ := by ring
  have hb' : q^26 * (∑ z ∈ R, B z) ≤ t^6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^6 by positivity)
    rw [← mul_assoc, ← pow_add]
    exact hb
  have hq4 : q^3+1 < q^4 := by
    have h1 : 2 ≤ q^3 := hq.trans (Nat.le_self_pow (by decide : 3 ≠ 0) q)
    have h2 := Nat.mul_le_mul_left (q^3) hq
    rw [show q^4 = q^3*q by ring]
    omega
  apply not_le.mpr (Nat.mul_lt_mul_of_pos_right hq4 (pow_pos ht 6))
  calc
    _ = q^4*t * t^5 := by ring
    _ ≤ q^4*t * ∑ z ∈ R, E z := Nat.mul_le_mul_left _ hs
    _ ≤ ∑ z ∈ R, (t^4 + q^26*B z) := by rw [mul_sum]; exact sum_le_sum hall
    _ = R.card*t^4 + q^26*(∑ z ∈ R, B z) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
    _ ≤ q^3*(t*t)*t^4 + t^6 := Nat.add_le_add (Nat.mul_le_mul_right _ hr) hb'
    _ = _ := by ring

/-- Discarding a point loses its incoming and outgoing listed edges. -/
lemma list_loss {M : ℕ} (Y X : Finset ℤ) (L : ℤ → Finset ℤ) (hx : X ⊆ Y)
    (hl : ∀ a ∈ Y, (L a).card ≤ M ∧ (Y.filter fun x => a ∈ L x).card ≤ M) :
    (∑ a ∈ Y, (L a ∩ Y).card) ≤ (∑ a ∈ X, (L a ∩ X).card) +
      2*(Y \ X).card*M := by
  let Z := Y \ X
  have hzy : Z ⊆ Y := sdiff_subset
  have h1 : (∑ a ∈ Z, (L a ∩ Y).card) ≤ Z.card*M := by
    calc
      _ ≤ ∑ _a ∈ Z, M := sum_le_sum fun a ha =>
        (card_le_card inter_subset_left).trans (hl _ (hzy ha)).1
      _ = _ := by simp
  have h2 : (∑ a ∈ X, (L a ∩ Z).card) ≤ Z.card*M := by
    have he (a) : (L a ∩ Z).card = ∑ b ∈ Z, if b ∈ L a then 1 else 0 := by
      rw [← card_filter]
      congr 1
      ext b
      simp [and_comm]
    simp only [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ _b ∈ Z, M := by
        refine sum_le_sum fun b hb => ?_
        rw [← card_filter]
        exact (card_le_card (filter_subset_filter _ hx)).trans (hl _ (hzy hb)).2
      _ = _ := by simp
  have h3 (a) : (L a ∩ Y).card ≤ (L a ∩ X).card + (L a ∩ Z).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro b hb
    obtain ⟨hbl,hby⟩ := mem_inter.mp hb
    by_cases h : b ∈ X
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hbl,h⟩))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hbl,mem_sdiff.mpr ⟨hby,h⟩⟩))
  rw [← sum_sdiff hx (f:=fun a => (L a ∩ Y).card)]
  refine (Nat.add_le_add h1 (sum_le_sum fun a _ => h3 a)).trans ?_
  rw [sum_add_distrib]
  refine (Nat.add_le_add_left (Nat.add_le_add_left h2 _) _).trans_eq ?_
  unfold Z
  ring

lemma prune_hub {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t)
    (Y D : Finset ℤ) (L : ℤ → Finset ℤ)
    (hl : ∀ a ∈ Y, (L a).card ≤ t*q ∧ (Y.filter fun x => a ∈ L x).card ≤ t*q)
    (he : t^3 ≤ q^4 * ∑ a ∈ Y, (L a ∩ Y).card)
    (hb : q^18 * (∑ a ∈ Y, (Y.filter fun b => a-b ∉ D).card) ≤ t^4) :
    ∃ X ⊆ Y, t^3 ≤ q^5 * ∑ a ∈ X, (L a ∩ X).card ∧
      ∀ a ∈ X, q^7 * (Y.filter fun b => a-b ∉ D).card ≤ t*t := by
  let B (a) := (Y.filter fun b => a-b ∉ D).card
  let X := Y.filter fun a => q^7*B a ≤ t*t
  let Z := Y \ X
  have hxy : X ⊆ Y := filter_subset _ _
  have hq0 : 0 < q := by omega
  have hz : Z.card*(t*t) ≤ q^7 * ∑ a ∈ Y, B a := by
    rw [mul_sum]
    calc
      _ = ∑ _a ∈ Z, t*t := by simp
      _ ≤ ∑ a ∈ Z, q^7 * B a := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨hay,han⟩ := mem_sdiff.mp ha
        exact le_of_not_ge fun h => han (mem_filter.mpr ⟨hay,h⟩)
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have hsmall : q^11 * Z.card ≤ t*t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht ht)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ hz).trans ?_
    rw [← mul_assoc,← pow_add]
    exact hb.trans_eq (by ring)
  have hloss : 2*(q^4*(2*Z.card*(t*q))) ≤ t^3 := by
    calc
      _ = (2^2*q^5)*Z.card*t := by ring
      _ ≤ (q^2*q^5)*Z.card*t := by gcongr
      _ ≤ q^11*Z.card*t := by
        rw [← pow_add]
        gcongr
        norm_num
      _ ≤ (t*t)*t := Nat.mul_le_mul_right _ hsmall
      _ = _ := by ring
  have hs := he.trans (Nat.mul_le_mul_left _ (list_loss Y X L hxy hl))
  rw [mul_add] at hs
  refine ⟨X,hxy,?_,fun _ ha => (mem_filter.mp ha).2⟩
  let e := ∑ a ∈ X, (L a ∩ X).card
  change t^3 ≤ q^4*e + q^4*(2*Z.card*(t*q)) at hs
  change t^3 ≤ q^5*e
  calc
    _ ≤ 2*(q^4*e) := by omega
    _ ≤ q*(q^4*e) := Nat.mul_le_mul_right _ hq
    _ = _ := by ring

lemma many_partners {q t : ℕ} (hq : 2 ≤ q) (Y D : Finset ℤ)
    (hy : t*t ≤ q^5 * Y.card) (x y : ℤ)
    (hx : q^7 * (Y.filter fun z => x-z ∉ D).card ≤ t*t)
    (hy' : q^7 * (Y.filter fun z => y-z ∉ D).card ≤ t*t) :
    t*t ≤ q^6 * (Y.filter fun z => x-z ∈ D ∧ y-z ∈ D).card := by
  let A := Y.filter fun z => x-z ∉ D
  let B := Y.filter fun z => y-z ∉ D
  let C := Y.filter fun z => x-z ∈ D ∧ y-z ∈ D
  have hc : Y.card ≤ C.card + (A.card + B.card) := by
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le A B) C.card))
    intro z hz
    simp [A,B,C,hz]
    tauto
  have hA : 4*(q^5*A.card) ≤ t*t := by
    rw [← mul_assoc]
    refine le_trans ?_ hx
    rw [show q^7 = q^2*q^5 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2))
  have hB : 4*(q^5*B.card) ≤ t*t := by
    rw [← mul_assoc]
    refine le_trans ?_ hy'
    rw [show q^7 = q^2*q^5 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2))
  have ht := hy.trans (Nat.mul_le_mul_left _ hc)
  rw [mul_add,mul_add] at ht
  calc
    _ ≤ 2*(q^5*C.card) := by omega
    _ ≤ q*(q^5*C.card) := Nat.mul_le_mul_right _ hq
    _ = _ := by unfold C; ring

/-- Weighted common-neighbor extraction over the integers. No profile
conditions are used. Bound the fourfold difference set of a subset
retaining many listed incidences. -/
lemma common_core :
  ∃ c : ℕ, ∀ (q t : ℕ), 2 ≤ q → 0 < t → ∀ (R F : Finset ℤ) (L : ℤ → Finset ℤ),
    R.card ≤ q^3 * (t*t) → F.card ≤ q^3 * (t*t) →
    (∀ a ∈ R, L a ⊆ R ∧ (L a).card ≤ t*q ∧ (R.filter fun x => a ∈ L x).card ≤ t*q) →
    t^5 ≤ ∑ a ∈ R, ∑ b ∈ L a, (R.filter fun z => a-z ∈ F ∧ b-z ∈ F).card →
    ∃ X ⊆ R, t^3 ≤ q^c * ∑ a ∈ X, (L a ∩ X).card ∧
      ((X-X)-(X-X)).card ≤ q^c * (t*t) := by
  refine ⟨355,?_⟩
  intro q t hq ht R F L hr hf hl hs
  have hq0 : 0 < q := by omega
  let D := (F-F).filter fun d => t*t ≤ q^32 * ((F ×ˢ F).filter fun z => z.1-z.2 = d).card
  have hD : D.card ≤ q^38*(t*t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht ht)
    refine (pop_count F D (Q:=q^32) (fun _ h => (mem_filter.mp h).2)).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hf hf)).trans_eq (by ring)
  have hdr (x) (_ : x ∈ R) (y) (_ : y ∈ R) (hnot : x-y ∉ D) :
      q^32*(R.filter fun z => x-z ∈ F ∧ y-z ∈ F).card ≤ t*t := by
    by_cases h : (R.filter fun z => x-z ∈ F ∧ y-z ∈ F).Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
      refine (Nat.mul_le_mul_left _ (common_count F R x y)).trans ?_
      exact le_of_not_ge fun h => hnot (mem_filter.mpr ⟨mem_sub.mpr ⟨_,h1,_,h2,by omega⟩,h⟩)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  let N (z) := R.filter fun a => a-z ∈ F
  let E (S : Finset ℤ) := ∑ a ∈ S, (L a ∩ S).card
  let B (S : Finset ℤ) := ∑ a ∈ S, (S.filter fun b => a-b ∉ D).card
  have he (S : Finset ℤ) (hu : S ⊆ R) : E S ≤ S.card * (t*q) := by
    calc
      _ ≤ ∑ _a ∈ S, t*q := sum_le_sum fun a ha =>
        (card_le_card inter_subset_left).trans (hl a (hu ha)).2.1
      _ = _ := by simp
  have hend (z) (_ : z ∈ R) : E (N z) ≤ q^4*t^3 := by
    refine (he (N z) (filter_subset _ _)).trans ?_
    have hN := (card_le_card (show N z ⊆ R from filter_subset _ _)).trans hr
    exact (Nat.mul_le_mul_right _ hN).trans_eq (by ring)
  obtain ⟨z,_,heY,hbY⟩ := select_hub hq ht R hr (fun z => E (N z)) (fun z => B (N z))
    hend (hs.trans_eq (score_swap R F L (fun a ha => (hl a ha).1)).symm)
    (rare_sum R F D hr hdr)
  let Y := N z
  have hy : Y ⊆ R := filter_subset _ _
  have hlY (a) (ha : a ∈ Y) :
      (L a).card ≤ t*q ∧ (Y.filter fun x => a ∈ L x).card ≤ t*q :=
    ⟨(hl _ (hy ha)).2.1,(card_le_card (filter_subset_filter _ hy)).trans (hl _ (hy ha)).2.2⟩
  obtain ⟨X,hx,heX,hgood⟩ := prune_hub hq ht Y D L hlY heY hbY
  have hxr := hx.trans hy
  have hX : t*t ≤ q^6 * X.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    refine le_trans (le_of_eq (show t*t*t = t^3 by ring))
      ((heX.trans (Nat.mul_le_mul_left _ (he _ hxr))).trans_eq (by ring))
  have hY : t*t ≤ q^5 * Y.card := by
    apply Nat.le_of_mul_le_mul_right _ ht
    refine le_trans (le_of_eq (show t*t*t = t^3 by ring))
      ((heY.trans (Nat.mul_le_mul_left _ (he _ hy))).trans_eq (by ring))
  have hpop (d) (hd : d ∈ X-X) :
      t*t ≤ q^6 * ((D ×ˢ D).filter fun z => z.1-z.2 = d).card := by
    obtain ⟨x,hx',y,hy',rfl⟩ := mem_sub.mp hd
    exact (many_partners hq Y D hY x y (hgood x hx') (hgood y hy')).trans
      (Nat.mul_le_mul_left _ (common_count D Y x y))
  have hdiff : (X-X).card ≤ q^82 * (t*t) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht ht)
    exact ((pop_count D _ hpop).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hD))).trans_eq (by ring)
  refine ⟨X,hxr,?_,fourth_count X ht hX ((card_le_card hxr).trans hr) hdiff⟩
  have hp (n : ℕ) (hn : 5 ≤ n) : t^3 ≤ q^n * E X :=
    heX.trans (Nat.mul_le_mul_right (E X) (Nat.pow_le_pow_right hq0 hn))
  exact hp 355 (by decide)

/-- Choose one multiplier avoiding every short multiple of m on D.
A union bound over the actual fourfold differences suffices. -/
lemma avoid_multiples (D : Finset ℤ) {p m : ℕ} [Fact p.Prime] (hp : m < p)
    (hd : D.sup Int.natAbs < p) (hm : m = 8 * D.card) :
    ∃ u : ZMod p, ∀ d ∈ D, d ≠ 0 → ∀ k : ℤ,
      k.natAbs ≤ 2*p/m → u * (d : ZMod p) ≠ ↑m * (k : ZMod p) := by
  let r := 2*p/m
  let K := Icc (-(r:ℤ)) (r:ℤ)
  let f (a : ℤ × ℤ) : ZMod p := (m:ZMod p) * (a.2 : ZMod p) / (a.1 : ZMod p)
  let B := (D ×ˢ K).image f
  have hK : K.card = 2*r+1 := by rw [Int.card_Icc]; omega
  have hc : B.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_product,hK]
    have hr : r*m ≤ 2*p := Nat.div_mul_le_self _ _
    rw [hm] at hr hp
    ring_nf at hr ⊢
    omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨u,?_⟩
  intro d hD hne k hk he
  have hdp : (d:ZMod p) ≠ 0 := by
    intro hz
    have hle := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz) hne
    rw [Int.natAbs_natCast] at hle
    exact (not_le.mpr ((le_sup hD).trans_lt hd)) hle
  have hkk : k ∈ K := by
    change k.natAbs ≤ r at hk
    rw [mem_Icc]
    omega
  exact hu (mem_image.mpr ⟨(d,k),mem_product.mpr ⟨hD,hkk⟩,((eq_div_iff hdp).mpr he).symm⟩)

/-- Project via a large prime and reduce the chosen representatives
modulo eight times the number of fourfold differences. -/
lemma compress_integers :
  ∀ X : Finset ℤ, X.Nonempty →
    ∃ (m : ℕ) (_ : NeZero m) (f : ℤ → ZMod m),
      m ≤ 8 * ((X-X)-(X-X)).card ∧ Set.InjOn f ↑X ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ x' ∈ X, ∀ y' ∈ X,
        f x - f y = f x' - f y' → x-y = x'-y' := by
  intro X hx
  obtain ⟨x₀,hx₀⟩ := hx
  let D := (X-X)-(X-X)
  let m := 8 * D.card
  have hD0 : 0 < D.card := card_pos.mpr
    ⟨_,sub_mem_sub (sub_mem_sub hx₀ hx₀) (sub_mem_sub hx₀ hx₀)⟩
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (m+D.sup Int.natAbs+1)
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨u,hu⟩ := avoid_multiples D (p:=p) (m:=m) (by omega) (by omega) rfl
  let r (x : ℤ) : ℤ := (u * (x : ZMod p)).val
  let f (x : ℤ) : ZMod m := r x
  have hr (x : ℤ) : 0 ≤ r x ∧ r x < (p:ℤ) :=
    ⟨Int.natCast_nonneg _,by unfold r; exact_mod_cast ZMod.val_lt _⟩
  have hr' (x : ℤ) : (r x : ZMod p) = u * (x : ZMod p) := by
    simp only [r,Int.cast_natCast,ZMod.natCast_zmod_val]
  have good : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X,
      f x - f y = f z - f w → x-y = z-w := by
    intro x hx y hy z hz w hw he
    let a := (r x-r y) - (r z-r w)
    have ham : (a:ZMod m) = 0 := by
      simp only [a, Int.cast_sub]
      exact sub_eq_zero.mpr he
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp ham
    have hk' : k.natAbs ≤ 2*p/m := by
      rw [Nat.le_div_iff_mul_le hm,mul_comm,← Int.natAbs_natCast m,
        ← Int.natAbs_mul,← hk]
      have h1 := hr x
      have h2 := hr y
      have h3 := hr z
      have h4 := hr w
      unfold a
      omega
    by_contra h
    apply hu _ (sub_mem_sub (sub_mem_sub hx hy) (sub_mem_sub hz hw))
      (sub_ne_zero.mpr h) k hk'
    have hh := congrArg (fun t : ℤ => (t:ZMod p)) hk
    simp only [a,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hr'] at hh
    simp only [Int.cast_sub,mul_sub]
    exact hh
  refine ⟨m,⟨hm.ne'⟩,f,le_rfl,?_,good⟩
  intro x h₁ z h₂ he
  have h := good x h₁ x₀ hx₀ z h₂ x₀ hx₀ (congrArg (· - f x₀) he)
  omega

open ProbabilityTheory MeasureTheory

lemma mgf_identity {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Integrable (fun g => Real.exp (s * inner ℝ v g)) (stdGaussian _) ∧
    (∫ g, Real.exp (s * inner ℝ v g) ∂stdGaussian _) =
      Real.exp (‖v‖^2 * s^2 / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v
  have hf : ‖f‖ = ‖v‖ := (InnerProductSpace.toDual ℝ E).norm_map v
  have hm : ∫ g, f g ∂stdGaussian E = 0 := by
    have hi : Integrable (fun g : E => g) (stdGaussian E) := IsGaussian.integrable_id
    rw [f.integral_comp_comm (φ := fun g : E => g) hi, integral_id_stdGaussian, map_zero]
  have hmgf : mgf f (stdGaussian E) s = Real.exp (‖v‖^2 * s^2 / 2) := by
    rw [mgf_gaussianReal (IsGaussian.map_eq_gaussianReal f), variance_dual_stdGaussian,
      hf, hm, Real.coe_toNNReal _ (sq_nonneg _), zero_mul, zero_add]
  exact ⟨mgf_pos_iff.mp (hmgf.symm ▸ Real.exp_pos _), hmgf⟩

lemma reward_mean {d : ℕ} {Q t : ℝ} (hQ : 2 ≤ Q) (ht : t^2 = 4 * Real.log Q)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    let F := fun g => 4 * Q^6 * (Real.exp (t * inner ℝ v g) - Q) -
      Real.exp ((2*t) * inner ℝ v g)
    Integrable F (stdGaussian _) ∧ Q^8 ≤ ∫ g, F g ∂stdGaussian _ := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hi,he⟩ := mgf_identity v t
  obtain ⟨hi',he'⟩ := mgf_identity v (2*t)
  have hl : Real.exp (‖v‖^2 * t^2 / 2) = Q^2 := by
    rw [hv, ht, show (1:ℝ)^2 * (4*Real.log Q) / 2 = ((2:ℕ):ℝ) * Real.log Q by
      push_cast; ring, Real.exp_nat_mul,Real.exp_log hQ0]
  have hu : Real.exp (‖v‖^2 * (2*t)^2 / 2) = Q^8 := by
    rw [hv, mul_pow, ht, show (1:ℝ)^2 * (2^2 * (4*Real.log Q)) / 2 =
      ((8:ℕ):ℝ) * Real.log Q by push_cast; ring, Real.exp_nat_mul,Real.exp_log hQ0]
  have hfi := (hi.sub (integrable_const Q)).const_mul (4*Q^6)
  simp only [Pi.sub_apply] at hfi
  refine ⟨hfi.sub hi', ?_⟩
  dsimp only
  rw [integral_sub hfi hi', integral_const_mul, integral_sub hi (integrable_const Q),
    integral_const, he, he', hl, hu]
  simp only [probReal_univ,one_smul]
  nlinarith [mul_nonneg (show 0 ≤ Q-2 by linarith) (show 0 ≤ Q^7 by positivity)]

lemma penalty_mean {d : ℕ} {Q t : ℝ} (hQ : 2 ≤ Q) (ht : t^2 = 4 * Real.log Q)
    (r : ℕ) (v : EuclideanSpace ℝ (Fin d)) (hv : 32 * (r : ℝ) * ‖v‖ ^ 2 ≤ 1) :
    let F := fun g => Real.exp ((8*(r:ℝ)*t) * inner ℝ v g)
    Integrable F (stdGaussian _) ∧ (∫ g, F g ∂stdGaussian _) ≤ (Q^r)^4 := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨hi,he⟩ := mgf_identity v (8*(r:ℝ)*t)
  refine ⟨hi, ?_⟩
  dsimp only
  rw [he]
  have hsq : 0 ≤ (r:ℝ)*t^2 := by positivity
  calc
    _ ≤ Real.exp (r*t^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hv hsq]
    _ = (Q^r)^4 := by
      rw [ht, show (r:ℝ) * (4 * Real.log Q) = ((4:ℕ):ℝ)* (r * Real.log Q) by
        push_cast;ring, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hQ0]

lemma reward_cap {Q x : ℝ} (hQ : 2 ≤ Q) :
    4*Q^6*(Real.exp x - Q) - Real.exp (2*x) ≤
      if Real.log Q ≤ x then 4*Q^12 else 0 := by
  have hq : 0 < Q := by linarith
  split
  · rw [two_mul,Real.exp_add]
    nlinarith only [sq_nonneg (Real.exp x - 2 * Q^6), show 0 ≤ Q^7 by positivity]
  · next h =>
    have ha : Real.exp x ≤ Q := (Real.exp_le_exp.mpr (le_of_not_ge h)).trans_eq
      (Real.exp_log hq)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ha)).trans (Real.exp_pos _).le)

lemma penalty_cap {Q x y t : ℝ} (hQ : 2 ≤ Q) (r : ℕ)
    (hx : Real.log Q ≤ t*x) (hy : Real.log Q ≤ t*y) :
    (Q^r)^16 ≤ Real.exp (8*r*t*(x+y)) := by
  have hq : 0 < Q := by linarith
  calc
    _ = Real.exp (((16:ℕ):ℝ)* (r * Real.log Q)) := by
      rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy)
        (show (0:ℝ) ≤ r by positivity)]

lemma find_cap {d r : ℕ} {α : Type} (A : Finset α)
    (v : α → EuclideanSpace ℝ (Fin d)) {Q t : ℝ} (hQ : 2 ≤ Q)
    (ht : t^2 = 4 * Real.log Q) (hpos : 0 < A.card)
    (hn : (A.card:ℝ) ≤ Q^r) (hv : ∀ x ∈ A, ‖v x‖ = 1)
    (B : Finset (α × α)) (hB : B ⊆ A ×ˢ A)
    (hbad : ∀ p ∈ B, 32 * (r:ℝ)*‖v p.1 + v p.2‖^2 ≤ 1) :
    ∃ g : EuclideanSpace ℝ (Fin d),
     (Q^r)^8 * (A.card:ℝ) * Q^8 / 2 +
        (∑ p ∈ B, Real.exp (8*r*t*inner ℝ (v p.1 + v p.2) g)) <
      (Q^r)^8 * (∑ x ∈ A,
        (4*Q^6 * (Real.exp (t * inner ℝ (v x) g) - Q) -
          Real.exp ((2*t)*inner ℝ (v x) g))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let F (x : α) (g : E) := 4*Q^6 * (Real.exp (t * inner ℝ (v x) g) - Q) -
    Real.exp ((2*t)*inner ℝ (v x) g)
  let P (p : α × α) (g : E) := Real.exp (8*r*t*inner ℝ (v p.1 + v p.2) g)
  have hf (x) (hx : x ∈ A) : Integrable (F x) (stdGaussian E) :=
    (reward_mean hQ ht _ (hv x hx)).1
  have hp (p) (h : p ∈ B) : Integrable (P p) (stdGaussian E) :=
    (penalty_mean hQ ht _ _ (hbad p h)).1
  let Z := Q^r
  let n : ℝ := A.card
  have hq : 1 ≤ Q := by linarith
  have hq0 : 0 < Q := by linarith
  have hZ : 1 ≤ Z := one_le_pow₀ hq
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hn0 : 0 < n := by unfold n; exact_mod_cast hpos
  have hsum : n * Q^8 ≤ ∑ x ∈ A, ∫ g, F x g ∂stdGaussian E := by
    calc
      _ = ∑ _x ∈ A, Q^8 := by simp [n]
      _ ≤ _ := sum_le_sum fun x hx => (reward_mean hQ ht _ (hv x hx)).2
  have hcost : (∑ p ∈ B, ∫ g, P p g ∂stdGaussian E) ≤ n * Z^8 := by
    have hc : (B.card : ℝ) ≤ n * n := by
      have h := card_le_card hB
      rw [card_product] at h
      unfold n
      exact_mod_cast h
    calc
      _ ≤ ∑ _p ∈ B, Z^4 := sum_le_sum fun p h => (penalty_mean hQ ht _ _ (hbad p h)).2
      _ = B.card * Z^4 := by simp
      _ ≤ (n * Z) * Z^4 := mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_left hn hn0.le)) (by positivity)
      _ = n * Z^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by norm_num)) hn0.le
  have hq8 : 2 < Q^8 := lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^8)
    (pow_le_pow_left₀ (by norm_num) hQ _)
  let C := Z^8 * n * Q^8 / 2
  by_contra! h
  have hall : (fun g => Z^8 * ∑ x ∈ A, F x g) ≤
      (fun g => C + ∑ p ∈ B, P p g) := h
  have hs := integral_mono ((integrable_finsetSum A hf).const_mul (Z^8))
    ((integrable_const C).add (integrable_finsetSum B hp)) hall
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_add (integrable_const C)
    (integrable_finsetSum B hp), integral_const, probReal_univ, one_smul,
    integral_finsetSum A hf, integral_finsetSum B hp] at hs
  have hh := (mul_le_mul_of_nonneg_left hsum (show 0 ≤ Z^8 by positivity)).trans
    (hs.trans (add_le_add le_rfl hcost))
  unfold C at hh
  nlinarith only [hh,mul_lt_mul_of_pos_left hq8 (show 0 < Z^8*n by positivity)]

/-- A dimension-free selection lemma, proved with a Gaussian potential. -/
lemma sphere_extract :
  ∀ (q r d : ℕ), 2 ≤ q → 3 ≤ r →
    ∀ (α : Type) (A : Finset α) (v : α → EuclideanSpace ℝ (Fin d)),
      A.card ≤ q^r → (∀ x ∈ A, ‖v x‖ = 1) →
      ∃ U ⊆ A, A.card ≤ q^8 * U.card ∧
        ∀ x ∈ U, ∀ y ∈ U, 1 < 32 * (r : ℝ) * ‖v x + v y‖ ^ 2 := by
  classical
  intro q r d hq hr α A v hn hv
  by_cases ha : A.card = 0
  · refine ⟨∅,empty_subset _,?_,by simp⟩
    simp [ha]
  let Q : ℝ := q
  let n : ℝ := A.card
  let Z := Q^r
  let t := Real.sqrt (4 * Real.log Q)
  have hQ : 2 ≤ Q := by unfold Q; exact_mod_cast hq
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have ht : t^2 = 4 * Real.log Q := Real.sq_sqrt (mul_nonneg (by norm_num)
    (Real.log_nonneg hQ1))
  have hZ : Q^3 ≤ Z := pow_le_pow_right₀ hQ1 hr
  have hZ1 : 1 ≤ Z := one_le_pow₀ hQ1
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ1
  have hN : n ≤ Z := by unfold n Z Q; exact_mod_cast hn
  let B := (A ×ˢ A).filter (fun p => 32*(r:ℝ) * ‖v p.1 + v p.2‖^2 ≤ 1)
  obtain ⟨g,hg⟩ := find_cap A v hQ ht (Nat.pos_of_ne_zero ha) hN hv B
    (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
  let U := A.filter (fun x => Real.log Q ≤ t*inner ℝ (v x) g)
  let P (p : α × α) := Real.exp (8*r*t*inner ℝ (v p.1 + v p.2) g)
  let F (x : α) := 4*Q^6 * (Real.exp (t * inner ℝ (v x) g) - Q) -
    Real.exp ((2*t) * inner ℝ (v x) g)
  have hf : (∑ x ∈ A, F x) ≤ U.card * (4 * Q^12) := by
    calc
      _ ≤ ∑ x ∈ A, if Real.log Q ≤ t*inner ℝ (v x) g then 4 * Q^12 else 0 := by
        refine sum_le_sum fun x _ => ?_
        unfold F
        rw [mul_assoc 2 t]
        exact reward_cap hQ
      _ = _ := by rw [← sum_filter]; simp [U]
  have ph (p : α × α) (_ : p ∈ B) : 0 ≤ P p := (Real.exp_pos _).le
  have hg' : Z^8*n*Q^8 / 2 + (∑ p ∈ B, P p) < Z^8*(U.card*(4 * Q^12)) :=
    hg.trans_le (mul_le_mul_of_nonneg_left hf (by positivity))
  have hc : (U.card : ℝ) ≤ Z :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hN
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · have hp := sum_nonneg ph
    have hi : n ≤ Q^8*U.card := by
      by_contra! hsmall
      have hq4 : 8 ≤ Q^4 := le_trans (by norm_num : (8:ℝ) ≤ 2^4)
        (pow_le_pow_left₀ (by norm_num) hQ _)
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      have h8 : 8 * (U.card:ℝ) * Q^4 ≤ n := by
        refine le_trans ?_ hsmall.le
        nlinarith only [mul_le_mul_of_nonneg_right hq4
          (show 0 ≤ (U.card:ℝ)*Q^4 by positivity)]
      nlinarith only [hg',hp,mul_le_mul_of_nonneg_right h8
        (show 0 ≤ Z^8*Q^8 by positivity)]
    unfold n Q at hi
    exact_mod_cast hi
  · intro x hx y hy
    obtain ⟨hxa,hxt⟩ := mem_filter.mp hx
    obtain ⟨hya,hyt⟩ := mem_filter.mp hy
    by_contra! hnear
    have hxy : (x,y) ∈ B := mem_filter.mpr ⟨mem_product.mpr ⟨hxa,hya⟩, hnear⟩
    have hpen : Z^16 ≤ ∑ p ∈ B, P p := by
      refine le_trans ?_ (single_le_sum ph hxy)
      unfold P
      rw [inner_add_left]
      exact penalty_cap hQ r hxt hyt
    have h4 : (4:ℝ) ≤ Z := le_trans (by norm_num : (4:ℝ) ≤ 2^3)
      ((pow_le_pow_left₀ (by norm_num) hQ _).trans hZ)
    have h12 : Q^12 ≤ Z^4 := by
      rw [show (12:ℕ) = 3*4 by norm_num,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hZ _
    have hz : Z^8*(U.card*(4 * Q^12)) ≤ Z^16 := by
      calc
        _ ≤ Z^8*(Z*(Z*Z^4)) := by gcongr
        _ = Z^14 := by ring
        _ ≤ _ := pow_le_pow_right₀ hZ1 (by norm_num)
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    exact (not_lt.mpr ((le_add_of_nonneg_left (by positivity)).trans' (hz.trans hpen))) hg'

/-- A small cyclic model for integer differences, or the original product
of residue coordinates. Equality of differences only has to force
agreement of the colors on the retained set. -/
lemma color_model {q t c : ℕ} (hq : 2 ≤ q) (R X : Finset ℤ)
    (δ : ℤ → ℤ → ℤ) (hx : X ⊆ R) (hne : X.Nonempty)
    (hdd : ((X-X)-(X-X)).card ≤ q^c * (t*t))
    (hδ :
    ((∀ x y, δ x y = x-y) ∨
      ∃ (l : ℕ) (m : Fin l → ℕ) (g : ℤ → ∀ i, ZMod (m i)),
        (∀ i, m i ≠ 0) ∧ (∏ i, m i) ≤ q^3*(t*t) ∧ Set.InjOn g ↑R ∧
        ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ a ∈ R, g x - g y = g z - g a → δ x y = δ z a)) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (f : ℤ → G), Fintype.card G ≤ q^3 * (q^c * (t*t)) ∧ Set.InjOn f ↑X ∧
        ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ a ∈ X, f x - f y = f z - f a → δ x y = δ z a := by
  classical
  rcases hδ with h | ⟨l,m,g,hm,hg,hi,he⟩
  · obtain ⟨z,hz,f,hz0,hf,he⟩ := compress_integers X hne
    refine ⟨ZMod z,inferInstance,inferInstance,inferInstance,f,?_,hf,?_⟩
    · rw [ZMod.card]
      exact hz0.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hq 3) hdd)
    · intro a ha b hb d hd e he' hde
      rw [h a b,h d e]
      exact he a ha b hb d hd e he' hde
  · let (i : Fin l) : NeZero (m i) := ⟨hm i⟩
    refine ⟨(∀ i, ZMod (m i)),inferInstance,inferInstance,inferInstance,g,?_,hi.mono hx,?_⟩
    · simp only [Fintype.card_pi, ZMod.card]
      exact hg.trans (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < q) c)))
    · exact fun x hx' y hy z hz a ha => he x (hx hx') y (hx hy) z (hx hz) a (hx ha)

/-- Transport the templates by reflecting equal differences to equal colors.
Form the new mask from all admitted pairs. -/
lemma push_profiles {G : Type} [AddCommGroup G] [DecidableEq G]
    (R D X U : Finset ℤ) (δ : ℤ → ℤ → ℤ) (L : ℤ → Finset ℤ) (f : ℤ → G)
    (J : ℤ → Finset ℤ) {q w : ℕ}
    (hx : X ⊆ R) (hu : U ⊆ X) (hj : ∀ a ∈ U, U ⊆ J a)
    (hf : Set.InjOn f ↑X)
    (he : ∀ x ∈ X, ∀ y ∈ X, ∀ x' ∈ X, ∀ y' ∈ X,
      f x - f y = f x' - f y' → δ x y = δ x' y')
    (hl : ∀ a ∈ U, w*q ≤ (L a ∩ X).card)
    (hrow :
      let T (b : ℤ) := R.filter fun x => δ x b ∈ D
      let P (b : ℤ) := (T b).image fun x => δ x b
      ∀ a ∈ R, ∃ S : Finset ℤ, a ∈ S ∧
        ∀ b ∈ L a, δ a b ∈ D ∧ (((S \ T b) ∪ (T b \ S)) ∩ J a).card ≤ q ∧
          ((L a).filter fun c => ¬Disjoint (P b) (P c)).card ≤ q) :
    ∃ V D' : Finset G,
      let T' (b : G) := V.filter fun x => x - b ∈ D'
      let P' (b : G) := (T' b).image fun x => x - b
      V.card = U.card ∧
      ∀ a ∈ V, ∃ S M : Finset G, a ∈ S ∧ w*q ≤ M.card ∧
        ∀ b ∈ M, a-b ∈ D' ∧ ((S \ T' b) ∪ (T' b \ S)).card ≤ q ∧
          (M.filter fun c => ¬Disjoint (P' b) (P' c)).card ≤ q := by
  let E := (U ×ˢ X).filter fun p => δ p.1 p.2 ∈ D
  let D' := E.image fun p => f p.1 - f p.2
  let V := U.image f
  let T (b : ℤ) := R.filter fun x => δ x b ∈ D
  let P (b : ℤ) := (T b).image fun x => δ x b
  let T' (b : G) := V.filter fun x => x - b ∈ D'
  let P' (b : G) := (T' b).image fun x => x - b
  have mapD (x) (hxu : x ∈ U) (b) (hb : b ∈ X) :
      f x - f b ∈ D' ↔ δ x b ∈ D := by
    constructor
    · intro h
      obtain ⟨⟨y,c⟩,hc,hc'⟩ := mem_image.mp h
      obtain ⟨hyc,hd⟩ := mem_filter.mp hc
      obtain ⟨hy,hy'⟩ := mem_product.mp hyc
      exact (he y (hu hy) c hy' x (hu hxu) b hb hc') ▸ hd
    · exact fun h => mem_image.mpr ⟨(x,b),mem_filter.mpr
        ⟨mem_product.mpr ⟨hxu,hb⟩,h⟩,rfl⟩
  have mapT (x) (hxu : x ∈ U) (b) (hb : b ∈ X) :
      f x ∈ T' (f b) ↔ x ∈ T b := by
    simp only [T',T,mem_filter,mapD x hxu b hb,show f x ∈ V from mem_image_of_mem f hxu,
      hx (hu hxu),true_and]
  have memP (b) (hb : b ∈ X) (z) (hz : z ∈ P' (f b)) :
      ∃ x ∈ X, δ x b ∈ P b ∧ f x-f b = z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hxu,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact ⟨x,hu hxu,mem_image_of_mem _ ((mapT x hxu _ hb).mp hy),rfl⟩
  refine ⟨V,D',card_image_of_injOn (hf.mono hu),?_⟩
  intro a ha
  obtain ⟨x,hxU,rfl⟩ := mem_image.mp ha
  obtain ⟨S,hS,hb⟩ := hrow x (hx (hu hxU))
  let S' := (S ∩ U).image f
  have hS' (y) (hy : y ∈ U) : f y ∈ S' ↔ y ∈ S := by
    constructor
    · intro h
      obtain ⟨u,hu',huy⟩ := mem_image.mp h
      obtain ⟨hus,huu⟩ := mem_inter.mp hu'
      exact hf (hu huu) (hu hy) huy ▸ hus
    · exact fun h => mem_image_of_mem f (mem_inter.mpr ⟨h,hy⟩)
  refine ⟨S', (L x ∩ X).image f, (hS' _ hxU).mpr hS,
    (hl _ hxU).trans_eq (card_image_of_injOn (hf.mono inter_subset_right)).symm,?_⟩
  intro b hb'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  obtain ⟨hyl,hyx⟩ := mem_inter.mp hy
  obtain ⟨hd,hdiff,hdeg⟩ := hb _ hyl
  refine ⟨(mapD x hxU _ hyx).mpr hd,?_,?_⟩
  · let W := ((S \ T y) ∪ (T y \ S)) ∩ J x
    refine (card_le_card (t := W.image f) ?_).trans (card_image_le.trans hdiff)
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      obtain ⟨u,hu',rfl⟩ := mem_image.mp hm
      obtain ⟨hus,huu⟩ := mem_inter.mp hu'
      exact mem_image_of_mem f (mem_inter.mpr ⟨mem_union.mpr (.inl (mem_sdiff.mpr
        ⟨hus,mt (mapT u huu _ hyx).mpr hn⟩)),hj x hxU huu⟩)
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      obtain ⟨u,huu,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
      exact mem_image_of_mem f (mem_inter.mpr ⟨mem_union.mpr (.inr (mem_sdiff.mpr
        ⟨(mapT u huu _ hyx).mp hm,mt (hS' _ huu).mpr hn⟩)),hj x hxU huu⟩)
  · let B := (L x).filter fun c => ¬Disjoint (P y) (P c)
    refine (card_le_card (t := B.image f) ?_).trans (card_image_le.trans hdeg)
    intro z hz
    obtain ⟨hm,hn⟩ := mem_filter.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
    obtain ⟨hcl,hcx⟩ := mem_inter.mp hc
    refine mem_image_of_mem f (mem_filter.mpr ⟨hcl,?_⟩)
    intro hdj
    apply hn
    refine disjoint_left.mpr ?_
    intro p hpy hpc
    obtain ⟨u,hux,hup,hu'⟩ := memP _ hyx _ hpy
    obtain ⟨v,hvx,hvp,hv'⟩ := memP _ hcx _ hpc
    have huv := he u hux y hyx v hvx c hcx (hu'.trans hv'.symm)
    exact disjoint_left.mp hdj hup (huv.symm ▸ hvp)

/-- Pass from many incidences to rows with many available columns.
Pay for the discarded rows at the original cap on list lengths. -/
lemma many_rows {q t w c : ℕ} (hq : 2 ≤ q) (hw : 0 < w)
    (ht : t = q^(c+5)*w) (X : Finset ℤ) (L : ℤ → Finset ℤ)
    (hx : X.card ≤ q^3*(t*t))
    (hl : ∀ a ∈ X, (L a).card ≤ t*q)
    (hs : t^3 ≤ q^c * ∑ a ∈ X, (L a ∩ X).card) :
    ∃ Y ⊆ X, w*w ≤ Y.card ∧ ∀ a ∈ Y, w*q ≤ (L a ∩ X).card := by
  let P (a : ℤ) := w*q ≤ (L a ∩ X).card
  let Y := X.filter P
  let Z := X.filter (fun a => ¬ P a)
  have hq0 : 0 < q := by omega
  have ht0 : 0 < t := ht.symm ▸ (show 0 < q^(c+5)*w by positivity)
  have hZ : (∑ a ∈ Z, (L a ∩ X).card) ≤ q^3*(t*t)*(w*q) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hx)
    refine (sum_le_sum fun a ha => (le_of_not_ge (mem_filter.mp ha).2 :
      (L a ∩ X).card ≤ w*q)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hY : (∑ a ∈ Y, (L a ∩ X).card) ≤ Y.card*(t*q) := by
    calc
      _ ≤ ∑ _a ∈ Y, t*q := sum_le_sum fun a ha =>
        (card_le_card inter_subset_left).trans (hl a (mem_filter.mp ha).1)
      _ = _ := by simp
  have part : t^3 ≤ q^c * (Y.card*(t*q) + q^3*(t*t)*(w*q)) := by
    rw [← sum_filter_add_sum_filter_not X P] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hY hZ))
  have small : 2*(q^c * (q^3*(t*t)*(w*q))) ≤ t^3 := by
    refine (Nat.mul_le_mul_right _ hq).trans_eq ?_
    rw [ht, pow_add]
    ring
  have big : t^3 ≤ 2*(q^c*(Y.card*(t*q))) := by rw [mul_add] at part; omega
  refine ⟨Y,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q^c*(t*q) by positivity)
  calc
    _ ≤ q^6*q^c*(t*q)*(w*w) := by
      have h6 := hq.trans (Nat.le_self_pow (by decide : 6 ≠ 0) q)
      gcongr
    _ ≤ t^3 := by
      rw [ht,pow_add]
      have hpow : 1 ≤ q^3*q^c := Nat.one_le_iff_ne_zero.mpr (by positivity)
      refine (Nat.le_mul_of_pos_left _ hpow).trans_eq ?_
      ring
    _ ≤ _ := big.trans_eq (by ring)

/-- Convert integer incidences into finite group profiles. -/
lemma profiles_from_integer (h₁ : H1) (h₂ : H2) :
    ∃ C : ℕ, 8 ≤ C ∧ ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∃ q : ℕ, 2 ≤ q ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G)
        (_ : DecidableEq G) (R D : Finset G),
      let t := q ^ k
      let T (b : G) := R.filter fun x => x - b ∈ D
      let P (b : G) := (T b).image fun x => x - b
      Fintype.card G ≤ q^C * (t*t) ∧ t*t ≤ q^8 * R.card ∧
      ∀ a ∈ R, ∃ S L : Finset G, a ∈ S ∧ t*q ≤ L.card ∧
        ∀ b ∈ L, a - b ∈ D ∧ ((S \ T b) ∪ (T b \ S)).card ≤ q ∧
          (L.filter fun c => ¬Disjoint (P b) (P c)).card ≤ q := by
  have h := strip_curves h₁ h₂
  obtain ⟨c,hc⟩ := common_core
  refine ⟨3*c+13,by omega,fun N => ?_⟩
  obtain ⟨m,hmn,q,hq,R,D,F,δ,L,d,v,hδ,hR,hF,hL,hE,hv,hrow⟩ := h (N+(c+5))
  have hq0 : 0 < q := by omega
  let k := m-(c+5)
  let w := q^k
  let t := q^m
  have ht : t = q^(c+5)*w := by
    unfold t w
    rw [← pow_add]
    congr 1
    unfold k
    omega
  have ht0 : 0 < t := pow_pos hq0 _
  have hw : 0 < w := pow_pos hq0 _
  obtain ⟨X,hx,hxm,hdd⟩ := hc q t hq ht0 R F L hR hF hL hE
  obtain ⟨Y,hy,hyc,hyl⟩ := many_rows hq hw ht X L
    ((card_le_card hx).trans hR) (fun a ha => (hL a (hx ha)).2.1) hxm
  have hn : Y.card ≤ q^(2*m+3) := by
    refine (card_le_card (hy.trans hx)).trans (hR.trans (le_of_eq ?_))
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  obtain ⟨U,hu,hsize,hj⟩ := sphere_extract q (2*m+3) d hq (by omega) ℤ Y v hn
    (fun a ha => hv _ (hx (hy ha)))
  have hxne : X.Nonempty := (card_pos.mp ((Nat.mul_pos hw hw).trans_le hyc)).mono hy
  obtain ⟨G,hG,hft,hde,f,hz0,hf,he⟩ := color_model hq R X δ hx hxne hdd hδ
  let J (a : ℤ) := R.filter fun x => 1 < 32 * ((2*m+3 : ℕ) : ℝ) * ‖v a + v x‖ ^ 2
  obtain ⟨V,D',hs,hp⟩ := push_profiles R D X U δ L f J hx (hu.trans hy)
    (fun a ha x hxu => mem_filter.mpr ⟨hx (hy (hu hxu)),hj a ha x hxu⟩)
    hf he (fun a ha => hyl a (hu ha)) hrow
  refine ⟨k,by unfold k; omega,q,hq,G,hG,hft,hde,V,D',?_,?_,hp⟩
  · exact hz0.trans_eq (by rw [ht, pow_add, pow_add, pow_mul]; ring)
  · exact hyc.trans (hsize.trans_eq (by rw [hs]))

/-- The difference formulation of CKSU05, Definition 4.1.
Injectivity is needed only within a label. -/
lemma diff_criterion {ι G : Type*} [AddCommGroup G] (A B : ι → Finset G)
    (C : G → Prop)
    (hinj : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, ∀ x ∈ A i, ∀ y ∈ B i,
      a - b = x - y → a = x)
    (hin : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, C (a - b))
    (hout : ∀ i k, i ≠ k → ∀ a ∈ A i, ∀ b ∈ B k, ¬C (a - b)) :
    Green36.SimultaneousDoubleProduct A B := by
  classical
  constructor
  · intro i
    have hu : Set.InjOn (fun p : G × G => p.1 + p.2) ↑(A i ×ˢ B i) := by
      rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      change a + b = x + y at h
      have he : a - y = x - b := by rw [sub_eq_sub_iff_add_eq_add, h]
      have hax := hinj i a ha y hy x hx b hb he
      exact Prod.ext hax (add_left_cancel (hax ▸ h : x + b = x + y))
    rw [Finset.add_def, card_image_of_injOn hu, card_product]
  · intro i j k hik
    rw [disjoint_left]
    rintro _ hs ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp ht
    have he : a - y = x - b := by rw [sub_eq_sub_iff_add_eq_add, hxy]
    exact hout i k hik a ha y hy (he.symm ▸ hin j x hx b hb)

/-- Extract disjoint translates by taking a maximal disjoint subfamily. -/
lemma pack {ι α : Type*} [DecidableEq ι] [DecidableEq α] {C : Finset ι} (P : ι → Finset α)
    {q t : ℕ} (hq : 0 < q) (hc : t * q ≤ C.card)
    (hdeg : ∀ i ∈ C, #{j ∈ C | ¬ Disjoint (P i) (P j)} ≤ q) :
    ∃ B ⊆ C, t ≤ B.card ∧ (↑B : Set ι).PairwiseDisjoint P := by
  classical
  let F := C.powerset.filter (fun B : Finset ι => (↑B : Set ι).PairwiseDisjoint P)
  have hf : ∅ ∈ F := by simp [F]
  obtain ⟨B,hB,hm⟩ := exists_max_image F Finset.card ⟨∅, hf⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hB
  have hs := mem_powerset.mp hsub
  refine ⟨B,hs,?_,hsep⟩
  let N (i : ι) := insert i (C.filter fun j => ¬ Disjoint (P i) (P j))
  have hcov : C ⊆ B.biUnion N := by
    intro i hi
    by_contra h
    have hne : i ∉ B := fun hib => h (mem_biUnion.mpr ⟨i, hib, mem_insert_self _ _⟩)
    have hiF : insert i B ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hs), ?_⟩
      rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hsep, ?_⟩
      intro j hj _
      by_contra hbad
      exact h (mem_biUnion.mpr ⟨j,hj, mem_insert_of_mem (mem_filter.mpr
        ⟨hi, fun hh => hbad hh.symm⟩)⟩)
    have aux := hm _ hiF
    rw [card_insert_of_notMem hne] at aux
    omega
  have hN : ∀ i ∈ B, (N i).card ≤ q := by
    intro i hi
    by_cases he : P i = ∅
    · simpa [N, he] using (show 1 ≤ q from hq)
    · have hmem : i ∈ C.filter fun j => ¬ Disjoint (P i) (P j) := by
        simp [hs hi, he]
      simpa [N, insert_eq_of_mem hmem] using hdeg i (hs hi)
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    t * q ≤ C.card := hc
    _ ≤ (B.biUnion N).card := card_le_card hcov
    _ ≤ ∑ i ∈ B, (N i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ B, q := sum_le_sum hN
    _ = B.card * q := by simp

/-- Each pair of distinct indices receives equal colors in a fraction 1/r
of all colorings. Shift the color of just the second index. -/
lemma color_count {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hne : i ≠ j)
    (r : ℕ) [NeZero r] :
    r * (∑ f : ι → ZMod r, if f i = f j then 1 else 0) =
      Fintype.card (ι → ZMod r) := by
  classical
  let g (z : ZMod r) (f : ι → ZMod r) : ℕ := if f i = f j + z then 1 else 0
  have hz (z : ZMod r) : (∑ f, g z f) =
      ∑ f : ι → ZMod r, if f i = f j then 1 else 0 := by
    let d : ι → ZMod r := fun x => if x = j then z else 0
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ ?_
    intro f
    change g z f = if (f+d) i = (f+d) j then 1 else 0
    simp [g, d, hne]
  have hf (f : ι → ZMod r) : ∑ z, g z f = 1 := by
    simp only [g, ← sub_eq_iff_eq_add', sum_ite_eq, mem_univ, ↓reduceIte]
  calc
    _ = ∑ z, ∑ f, g z f := by simp only [hz, sum_const, card_univ, ZMod.card, smul_eq_mul]
    _ = ∑ _f : ι → ZMod r, 1 := by rw [sum_comm]; simp only [hf]
    _ = _ := by simp

/-- For each row fix an owner g a and list its other incident indices W a.
Some coloring loses at most one row per r incidences. -/
lemma avoid {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset α) (g : α → ι) (W : α → Finset ι)
    (h : ∀ a ∈ U, g a ∉ W a) (r : ℕ) [NeZero r] :
    ∃ f : ι → ZMod r,
      r * #{a ∈ U | ∃ j ∈ W a, f (g a) = f j} ≤ ∑ a ∈ U, (W a).card := by
  classical
  let M := Fintype.card (ι → ZMod r)
  let loss (a : α) (f : ι → ZMod r) : ℕ :=
    if ∃ j ∈ W a, f (g a) = f j then 1 else 0
  have ha (a : α) (ha : a ∈ U) : r * (∑ f, loss a f) ≤ (W a).card * M := by
    let w (f : ι → ZMod r) (j : ι) : ℕ := if f (g a) = f j then 1 else 0
    have hw (f : ι → ZMod r) : loss a f ≤ ∑ j ∈ W a, w f j := by
      unfold loss
      split
      · next hex =>
        obtain ⟨j,hj,he⟩ := hex
        exact le_trans (by simp [w, he] : 1 ≤ w f j)
          (single_le_sum (f := w f) (fun _ _ => Nat.zero_le _) hj)
      · exact Nat.zero_le _
    calc
      _ ≤ r * ∑ f, ∑ j ∈ W a, w f j := Nat.mul_le_mul_left r (sum_le_sum fun f _ => hw f)
      _ = ∑ j ∈ W a, r * ∑ f, w f j := by rw [sum_comm, mul_sum]
      _ = _ := by
        apply sum_const_nat
        intro j hj
        exact color_count (show g a ≠ j from fun e => h a ha (e.symm ▸ hj)) r
  have ht : ∑ f : ι → ZMod r, r * #{a ∈ U | ∃ j ∈ W a, f (g a) = f j} ≤
      ∑ _f : ι → ZMod r, ∑ a ∈ U, (W a).card := by
    simp only [card_filter, ← mul_sum]
    change r * (∑ f, ∑ a ∈ U, loss a f) ≤ _
    rw [sum_comm, mul_sum]
    refine (sum_le_sum ha).trans ?_
    rw [← sum_mul, sum_const, card_univ, smul_eq_mul]
    exact le_of_eq (Nat.mul_comm _ _)
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty ht
  exact ⟨f,hf⟩

/-- Thin a finite cover to a family with many rows covered exactly once.
There is no disjointness assumption on the initial covering sets. -/
lemma exclusive {G : Type*} [Fintype G] [DecidableEq G]
    (I : Finset (Finset G)) {q m : ℕ} (hq : 0 < q)
    (hu : m ≤ (I.biUnion id).card) (hi : ∑ S ∈ I, S.card ≤ q * m) :
    ∃ J ⊆ I, ∃ A : Finset G → Finset G,
      m ≤ 4 * q * (∑ S ∈ J, (A S).card) ∧
      (∀ S ∈ J, A S ⊆ S) ∧
      ∀ S ∈ J, ∀ T ∈ J, S ≠ T → Disjoint (A S) T := by
  classical
  let U := I.biUnion id
  have ht : ∀ a : G, ∃ S : Finset G, a ∈ U → S ∈ I ∧ a ∈ S := by
    intro a
    by_cases ha : a ∈ U
    · obtain ⟨S,hS,haS⟩ := mem_biUnion.mp ha
      exact ⟨S, fun _ => ⟨hS,haS⟩⟩
    · exact ⟨∅, fun h => (ha h).elim⟩
  choose g hg using ht
  let W (a : G) := I.filter fun S => a ∈ S ∧ g a ≠ S
  have hw : ∑ a ∈ U, (W a).card ≤ q * m := by
    refine le_trans ?_ hi
    simp only [W,card_filter]
    rw [sum_comm]
    refine sum_le_sum fun S _ => ?_
    rw [← card_filter]
    exact card_le_card fun a ha => (mem_filter.mp ha).2.1
  let : NeZero (2 * q) := ⟨by omega⟩
  obtain ⟨f,hf⟩ := avoid U g W (by simp [W]) (2 * q)
  let bad (a : G) := ∃ T ∈ W a, f (g a) = f T
  let V := U.filter fun a => ¬bad a
  have hv : m ≤ 2 * V.card := by
    have hbad : 2 * (U.filter bad).card ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [← mul_assoc, Nat.mul_comm q 2]
      exact hf.trans hw
    have htot : (U.filter bad).card + V.card = U.card :=
      card_filter_add_card_filter_not bad
    change m ≤ U.card at hu
    omega
  let A (S : Finset G) := V.filter fun a => g a = S
  have hsum : ∑ S ∈ I, (A S).card = V.card := by
    have hmaps (a : G) (ha : a ∈ V) : g a ∈ I := (hg a (mem_filter.mp ha).1).1
    simpa [A] using sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  let value (z : ZMod (2*q)) := ∑ S ∈ I with f S = z, (A S).card
  obtain ⟨z,_,hz⟩ := exists_max_image univ value univ_nonempty
  let J := I.filter fun S => f S = z
  have hV : V.card ≤ (2*q) * value z := by
    calc
      _ = ∑ y, value y := by
        unfold value
        rw [sum_fiberwise, hsum]
      _ ≤ ∑ _y : ZMod (2*q), value z := sum_le_sum hz
      _ = _ := by simp [ZMod.card]
  refine ⟨J, filter_subset _ _, A, ?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * ((2*q) * value z) := hv.trans (Nat.mul_le_mul_left _ hV)
      _ = 4 * q * value z := by ring
  · intro S _ a ha
    obtain ⟨haV,he⟩ := mem_filter.mp ha
    exact he ▸ (hg a (mem_filter.mp haV).1).2
  · intro S hS T hT hne
    rw [disjoint_left]
    intro a ha haT
    obtain ⟨haV,he⟩ := mem_filter.mp ha
    have hnot : ¬bad a := (mem_filter.mp haV).2
    apply hnot
    refine ⟨T, mem_filter.mpr ⟨(mem_filter.mp hT).1,haT, by rwa [he]⟩, ?_⟩
    rw [he, (mem_filter.mp hS).2, (mem_filter.mp hT).2]

/-- Keep only large exclusive fibers. -/
lemma prune {ι : Type*} {q t n : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    (ht : q ^ 11 * n = t) (J : Finset ι) (w : ι → ℕ)
    (hJ : J.card ≤ q^2*t) (hw : ∀ S ∈ J, w S ≤ q^3 * t)
    (hs : t*t ≤ 4*q^5 * ∑ S ∈ J, w S) :
    ∃ K ⊆ J, K.card = n ∧ ∀ S ∈ K, n ≤ w S := by
  classical
  let L := J.filter fun S => n ≤ w S
  have hL : n ≤ L.card := by
    by_contra! hsmall
    have hsum : ∑ S ∈ J, w S ≤ n * (q^3*t) + (q^2*t)*n := by
      calc
        _ ≤ ∑ S ∈ J, ((if n ≤ w S then q^3*t else 0) + n) := by
          refine sum_le_sum fun S hS => ?_
          have := hw S hS
          split <;> omega
        _ = L.card * (q^3*t) + J.card*n := by
          rw [sum_add_distrib, ← sum_filter]
          simp [L]
        _ ≤ n * (q^3*t) + (q^2*t)*n := Nat.add_le_add (Nat.mul_le_mul_right _ hsmall.le)
          (Nat.mul_le_mul_right _ hJ)
    have h0 : 0 < q := by omega
    have hp : 0 < t := ht ▸ (by positivity : 0 < q ^ 11 * n)
    have h8 : 8 ≤ q ^ 3 := by simpa using Nat.pow_le_pow_left hq 3
    have hgap : 4*q^5*(q^3+q^2) < q^11 := by
      calc
        _ < 8 * q^8 := by
          have h2 : q^2 < q^3 := by nlinarith [Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (show 0 < q^2 by positivity)]
          nlinarith [Nat.mul_lt_mul_of_pos_left h2 (show 0 < q^5 by positivity)]
        _ ≤ q^3 * q^8 := Nat.mul_le_mul_right _ h8
        _ = _ := by ring
    have hbound := hs.trans (Nat.mul_le_mul_left (4*q^5) hsum)
    apply (not_lt.mpr hbound)
    calc
      _ = (4*q^5*(q^3+q^2)*n)*t := by ring
      _ < (q^11*n)*t := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hgap hn) hp
      _ = t*t := by rw [ht]
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hL
  exact ⟨K, hK.trans (filter_subset _ _), hc, fun S hS => (mem_filter.mp (hK hS)).2⟩

/-- Apply the difference criterion to the exclusive part of each class.
Within a class the selected translates are pairwise disjoint. -/
lemma from_classes {G : Type*} [AddCommGroup G] [DecidableEq G]
    {ι : Type*} (S A B : ι → Finset G) (R D : Finset G)
    (hA : ∀ i, A i ⊆ S i)
    (hsep : ∀ i j, i ≠ j → Disjoint (A i) (S j))
    (hR : ∀ i, S i ⊆ R)
    (hB : ∀ i, ∀ b ∈ B i, R.filter (fun x => x - b ∈ D) = S i)
    (hinj : ∀ i, (↑(B i) : Set G).PairwiseDisjoint
      (fun b => (S i).image (fun x => x - b))) :
    Green36.SimultaneousDoubleProduct A B := by
  have hi (i : ι) {a b} (ha : a ∈ A i) (hb : b ∈ B i) :
      a ∈ R ∧ a - b ∈ D := mem_filter.mp ((hB i b hb).symm ▸ hA i ha)
  apply diff_criterion A B (fun d => d ∈ D)
  · intro i a ha b hb x hx y hy he
    by_cases h : b = y
    · subst y
      exact sub_left_inj.mp he
    · have hd := hinj i hb hy h
      exact (disjoint_left.mp hd (mem_image.mpr ⟨a, hA i ha, rfl⟩)
        (mem_image.mpr ⟨x, hA i hx, he.symm⟩)).elim
  · exact fun i _ ha _ hb => (hi i ha hb).2
  · intro i j hij a ha b hb he
    have har : a ∈ R := hR i (hA i ha)
    apply disjoint_left.mp (hsep i j hij) ha
    rw [← hB j b hb]
    exact mem_filter.mpr ⟨har,he⟩

/-- A profile is the intersection of a translate of D with a fixed row set R.
Count the distinct popular profiles and pack columns separately in each. -/
lemma capacities {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hG : Fintype.card G ≤ q^3 * (t*t))
    (R D : Finset G) (C : Finset G → Finset G) (I : Finset (Finset G))
    (hpop : ∀ S ∈ I, t*q ≤ (C S).card)
    (hprof : ∀ S ∈ I, ∀ b ∈ C S, R.filter (fun a => a - b ∈ D) = S)
    (hdeg : ∀ S ∈ I, ∀ b ∈ C S,
      #{c ∈ C S | ¬ Disjoint (S.image (fun x => x-b)) (S.image (fun x => x-c))} ≤ q) :
    I.card ≤ q^2*t ∧ (∀ S ∈ I, S.card ≤ q^3*t ∧ S ⊆ R) ∧
    ∃ B : Finset G → Finset G, ∀ S ∈ I,
      B S ⊆ C S ∧ t ≤ (B S).card ∧ (↑(B S) : Set G).PairwiseDisjoint
        (fun b => S.image (fun x => x-b)) := by
  classical
  have hd : (↑I : Set (Finset G)).PairwiseDisjoint C := by
    intro S hS T hT hne
    change Disjoint (C S) (C T)
    rw [disjoint_left]
    intro b hb hb'
    exact hne ((hprof S hS b hb).symm.trans (hprof T hT b hb'))
  have hI : I.card ≤ q^2*t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht hq)
    calc
      _ = ∑ _S ∈ I, t*q := by simp
      _ ≤ ∑ S ∈ I, (C S).card := sum_le_sum hpop
      _ = (I.biUnion C).card := (card_biUnion hd).symm
      _ ≤ Fintype.card G := card_le_univ _
      _ ≤ q^3 * (t*t) := hG
      _ = q^2*t * (t*q) := by ring
  have hx : ∀ S : Finset G, ∃ B : Finset G, S ∈ I →
      B ⊆ C S ∧ t ≤ B.card ∧ (↑B : Set G).PairwiseDisjoint
        (fun b => S.image (fun x => x-b)) := by
    intro S
    by_cases hs : S ∈ I
    · obtain ⟨B,hb,hh⟩ := pack (fun b => S.image fun x => x-b) hq (hpop S hs) (hdeg S hs)
      exact ⟨B, fun _ => ⟨hb, hh⟩⟩
    · exact ⟨∅, fun h => (hs h).elim⟩
  choose B hB using hx
  refine ⟨hI, ?_, B, hB⟩
  intro S hS
  obtain ⟨hsub,hc,hpair⟩ := hB S hS
  obtain ⟨b,hb⟩ := card_pos.mp (ht.trans_le hc)
  refine ⟨?_, by rw [← hprof S hS b (hsub hb)]; exact filter_subset _ _⟩
  let P (c : G) := S.image fun x => x - c
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t*S.card ≤ (B S).card*S.card := Nat.mul_le_mul_right _ hc
    _ = ∑ c ∈ B S, (P c).card := by
      symm
      exact sum_const_nat fun _ _ => card_image_of_injective S sub_left_injective
    _ = ((B S).biUnion P).card := (card_biUnion hpair).symm
    _ ≤ Fintype.card G := card_le_univ _
    _ ≤ q^3 * (t*t) := hG
    _ = t * (q^3*t) := by ring

/-- A near-square group, many covered rows and many low-conflict columns
per profile suffice. There are no hypotheses relating distinct profiles. -/
lemma extract {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q t n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (ht : q ^ 11 * n = t)
    (hG : Fintype.card G ≤ q^3 * (t*t))
    (R D : Finset G) (C : Finset G → Finset G) (I : Finset (Finset G))
    (hpop : ∀ S ∈ I, t*q ≤ (C S).card)
    (hprof : ∀ S ∈ I, ∀ b ∈ C S, R.filter (fun a => a - b ∈ D) = S)
    (hdeg : ∀ S ∈ I, ∀ b ∈ C S,
      #{c ∈ C S | ¬ Disjoint (S.image (fun x => x-b)) (S.image (fun x => x-c))} ≤ q)
    (hcov : t*t ≤ (I.biUnion id).card) :
    ∃ A B : Fin n → Finset G, (∀ i, n ≤ (A i).card ∧ n ≤ (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B := by
  classical
  have hq' : 0 < q := by omega
  have hnt : n ≤ t := by rw [← ht]; exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hI, hsize, B, hB⟩ := capacities hq' (hn.trans_le hnt) hG R D C I hpop hprof hdeg
  have htotal : ∑ S ∈ I, S.card ≤ q^5 * (t*t) := by
    calc
      _ ≤ ∑ _S ∈ I, q^3*t := sum_le_sum fun S hS => (hsize S hS).1
      _ = I.card * (q^3*t) := by simp
      _ ≤ q^2*t * (q^3*t) := Nat.mul_le_mul_right _ hI
      _ = _ := by ring
  obtain ⟨J,hJ,A,hsum,hA,hsep⟩ := exclusive I (show 0 < q^5 by positivity) hcov htotal
  obtain ⟨K,hK,hc,hlarge⟩ := prune hq hn ht J (fun S => (A S).card)
    ((card_le_card hJ).trans hI)
    (fun S hS => (card_le_card (hA S hS)).trans (hsize S (hJ hS)).1) hsum
  let e : Fin n ≃ K := (Fintype.equivFinOfCardEq ((Fintype.card_coe K).trans hc)).symm
  let S (i : Fin n) := (e i).val
  have hSJ (i : Fin n) : S i ∈ J := hK (e i).property
  have hSI (i : Fin n) : S i ∈ I := hJ (hSJ i)
  refine ⟨fun i => A (S i), fun i => B (S i), ?_, ?_⟩
  · exact fun i => ⟨hlarge _ (e i).property, hnt.trans (hB _ (hSI i)).2.1⟩
  · apply from_classes S _ _ R D
    · exact fun i => hA _ (hSJ i)
    · intro i j hne
      exact hsep _ (hSJ i) _ (hSJ j) fun heq => hne (e.injective (Subtype.ext heq))
    · exact fun i => (hsize _ (hSI i)).2
    · exact fun i b hb => hprof _ (hSI i) b ((hB _ (hSI i)).1 hb)
    · exact fun i => (hB _ (hSI i)).2.2

/-- A row has t*q columns, each with at most q exceptional rows.
One subset of rows retains t columns at every surviving row, without
any exceptions inside that subset. -/
lemma thin {G : Type*} [Fintype G] [DecidableEq G]
    (U : Finset G) (L : G → Finset G) (W : G → G → Finset G)
    {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t)
    (hL : ∀ a ∈ U, (L a).card = t*q)
    (hW : ∀ a ∈ U, ∀ b ∈ L a, a ∉ W a b ∧ (W a b).card ≤ q) :
    ∃ V ⊆ U, U.card ≤ 8*q*V.card ∧
      ∀ a ∈ V, t ≤ #{b ∈ L a | Disjoint V (W a b)} := by
  classical
  let E : Finset (Σ _ : G, G) := U.sigma L
  let w (e : Σ _ : G, G) := W e.1 e.2
  have hw (e) (he : e ∈ E) : e.1 ∉ w e ∧ (w e).card ≤ q :=
    hW e.1 (mem_sigma.mp he).1 e.2 (mem_sigma.mp he).2
  have he : E.card = U.card * (t*q) := by
    rw [show E = U.sigma L from rfl, card_sigma, sum_const_nat hL]
  let : NeZero (4*q) := ⟨by omega⟩
  obtain ⟨f,hf⟩ := avoid E Sigma.fst w (fun e h => (hw e h).1) (4*q)
  let bad (a b : G) := ∃ j ∈ W a b, f a = f j
  let loss (a : G) := ((L a).filter (bad a)).card
  have hcost : 4 * (∑ a ∈ U, loss a) ≤ U.card * (t*q) := by
    have hc : ∑ e ∈ E, (w e).card ≤ E.card * q := by
      simpa using sum_le_card_nsmul E (fun e => (w e).card) q (fun e h => (hw e h).2)
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < q by omega)
    rw [← he, mul_right_comm]
    change 4*q * (∑ a ∈ U, loss a) ≤ E.card * q
    rw [card_filter] at hf
    unfold E at hf
    rw [sum_sigma] at hf
    simp only [loss, card_filter]
    exact hf.trans hc
  let A (a : G) := (L a).filter (fun b => ¬bad a b)
  let Z := U.filter fun a => t ≤ (A a).card
  let X := U.filter fun a => ¬ t ≤ (A a).card
  have hkeep : U.card ≤ 2 * Z.card := by
    have hhalf : X.card * (t*q) ≤ 2 * ∑ a ∈ U, loss a := by
      calc
        _ = ∑ _a ∈ X, t*q := by simp
        _ ≤ ∑ a ∈ X, 2 * loss a := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨hau,hal⟩ := mem_filter.mp ha
          have hpart : loss a + (A a).card = t*q :=
            (card_filter_add_card_filter_not (s := L a) (bad a)).trans (hL a hau)
          have h2 : t*2 ≤ t*q := Nat.mul_le_mul_left _ hq
          omega
        _ ≤ ∑ a ∈ U, 2 * loss a := sum_le_sum_of_subset (filter_subset _ _)
        _ = _ := (mul_sum _ _ _).symm
    have hx : 2 * X.card ≤ U.card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t*q from Nat.mul_pos ht (by omega))
      rw [mul_assoc]
      omega
    have hp : Z.card + X.card = U.card := card_filter_add_card_filter_not _
    omega
  let F (z : ZMod (4*q)) := Z.filter fun a => f a = z
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun z => (F z).card) univ_nonempty
  have hZ : Z.card ≤ 4*q*(F z).card := by
    calc
      _ = ∑ y, (F y).card := by simpa [F] using (sum_fiberwise Z f (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _y : ZMod (4*q), (F z).card := sum_le_sum hz
      _ = _ := by simp [ZMod.card]
  refine ⟨F z, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · refine hkeep.trans ((Nat.mul_le_mul_left 2 hZ).trans (le_of_eq ?_))
    ring
  · intro a ha
    obtain ⟨haZ,hfa⟩ := mem_filter.mp ha
    refine (mem_filter.mp haZ).2.trans (card_le_card ?_)
    intro b hb
    obtain ⟨hL',hgood⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨hL',disjoint_left.mpr ?_⟩
    intro j hj hjW
    exact hgood ⟨j,hjW,hfa.trans (mem_filter.mp hj).2.symm⟩

/-- Consolidate only after sampling the rows. The original certificates for
different rows need not agree, even when the rows are in the same class. -/
lemma consolidate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (R D U : Finset G) (hu : U ⊆ R) (S L : G → Finset G)
    {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t)
    (hS : ∀ a ∈ U, a ∈ S a)
    (hL : ∀ a ∈ U, (L a).card = t*q)
    (hclose : ∀ a ∈ U, ∀ b ∈ L a, a - b ∈ D ∧
      ((S a \ (R.filter fun x => x-b ∈ D)) ∪ ((R.filter fun x => x-b ∈ D) \ S a)).card ≤ q)
    (hdeg : ∀ a ∈ U, ∀ b ∈ L a, #{c ∈ L a |
      ¬ Disjoint (((R.filter fun x => x-b ∈ D)).image fun x => x-b)
        (((R.filter fun x => x-c ∈ D)).image fun x => x-c)} ≤ q) :
    ∃ (V : Finset G) (C : Finset G → Finset G) (I : Finset (Finset G)),
      (∀ F ∈ I, t ≤ (C F).card) ∧
      (∀ F ∈ I, ∀ b ∈ C F, V.filter (fun x => x-b ∈ D) = F) ∧
      (∀ F ∈ I, ∀ b ∈ C F, #{c ∈ C F |
        ¬Disjoint (F.image (fun x => x-b)) (F.image (fun x => x-c))} ≤ q) ∧
      U.card ≤ 8*q*(I.biUnion id).card := by
  classical
  let T (b : G) := R.filter fun x => x-b ∈ D
  let W (a b : G) := (S a \ T b) ∪ (T b \ S a)
  have hw (a) (ha : a ∈ U) (b) (hb : b ∈ L a) :
      a ∉ W a b ∧ (W a b).card ≤ q := by
    have hat : a ∈ T b := mem_filter.mpr ⟨hu ha,(hclose a ha b hb).1⟩
    exact ⟨by simp [W,hat,hS a ha],(hclose a ha b hb).2⟩
  obtain ⟨V,hv,hvc,hkeep⟩ := thin U L W hq ht hL hw
  let f (a : G) := V ∩ S a
  let I := V.image f
  have hcov : V ⊆ I.biUnion id := by
    intro a ha
    exact mem_biUnion.mpr ⟨f a, mem_image_of_mem f ha, mem_inter.mpr ⟨ha,hS a (hv ha)⟩⟩
  have hchoice : ∀ F : Finset G, ∃ a : G, F ∈ I → a ∈ V ∧ f a = F := by
    intro F
    by_cases h : F ∈ I
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      exact ⟨a,fun _ => ⟨ha,he⟩⟩
    · exact ⟨0,fun hx => (h hx).elim⟩
  choose g hg using hchoice
  let C (F : Finset G) := (L (g F)).filter fun b => Disjoint V (W (g F) b)
  have hprof (F : Finset G) (hF : F ∈ I) (b) (hb : b ∈ C F) :
      V.filter (fun x => x-b ∈ D) = F := by
    have he := (hg F hF).2
    have hd : Disjoint V (W (g F) b) := (mem_filter.mp hb).2
    ext x
    rw [mem_filter]
    conv_rhs => rw [← he, show f (g F) = V ∩ S (g F) from rfl, mem_inter]
    refine and_congr_right fun hx => ?_
    have hn := disjoint_left.mp hd hx
    have hr := hu (hv hx)
    constructor
    · intro hxd
      by_contra hneg
      exact hn (mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,hxd⟩,hneg⟩)))
    · intro hs
      by_contra hneg
      exact hn (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hs,fun h => hneg (mem_filter.mp h).2⟩)))
  have hsub (F : Finset G) (hF : F ∈ I) (b) (hb : b ∈ C F) :
      F.image (fun x => x-b) ⊆ (T b).image (fun x => x-b) := by
    apply image_mono
    rw [← hprof F hF b hb]
    exact filter_subset_filter _ (hv.trans hu)
  refine ⟨V,C,I, fun F hF => hkeep _ (hg F hF).1, hprof, ?_,
    hvc.trans (Nat.mul_le_mul_left _ (card_le_card hcov))⟩
  intro F hF b hb
  refine (card_le_card ?_).trans (hdeg _ (hv (hg F hF).1) b (mem_filter.mp hb).1)
  intro c hc
  obtain ⟨hc',hbad⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨(mem_filter.mp hc').1, fun h =>
    hbad (h.mono (hsub F hF b hb) (hsub F hF c hc'))⟩

/-- Convert local bounds to the exact covering conditions. -/
lemma from_count (h : H1) (h₂ : H2) :
    ∃ d : ℕ, ∀ N : ℕ,
    ∃ k : ℕ, N ≤ k ∧
    ∃ q : ℕ, 2 ≤ q ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G)
      (A B : Fin (q^k) → Finset G),
      Fintype.card G ≤ q^(2*k+d) ∧
      (∀ i, q^k ≤ (A i).card ∧ q^k ≤ (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B := by
  obtain ⟨c,hc8,hp⟩ := profiles_from_integer h h₂
  refine ⟨25*c,fun N => ?_⟩
  obtain ⟨m, hm, hex⟩ := hp (N+12*c)
  obtain ⟨k,hk⟩ : ∃ k, m = k + 12*c := ⟨m-12*c,by omega⟩
  subst m
  obtain ⟨q, hq, G, hg, hf, hd, R, D, hG, hR, hlocal⟩ := hex
  let Q := q^c
  let u := q^(k+11*c)
  let t := q^(k+12*c)
  let T (b : G) := R.filter fun x => x - b ∈ D
  let P (b : G) := (T b).image fun x => x - b
  have hlocal' : ∀ a : G, ∃ S L : Finset G, a ∈ R → a ∈ S ∧ L.card = t*q ∧
      ∀ b ∈ L, a - b ∈ D ∧ ((S \ T b) ∪ (T b \ S)).card ≤ q ∧
        (L.filter fun c => ¬Disjoint (P b) (P c)).card ≤ q := by
    intro a
    by_cases ha : a ∈ R
    · obtain ⟨S,L,hsa,hl,hw⟩ := hlocal a ha
      obtain ⟨K,hkl,hk⟩ := exists_subset_card_eq hl
      refine ⟨S,K,fun _ => ⟨hsa,hk,?_⟩⟩
      intro b hb
      obtain ⟨hd',hc,he⟩ := hw b (hkl hb)
      exact ⟨hd',hc,(card_le_card (filter_subset_filter _ hkl)).trans he⟩
    · exact ⟨∅,∅,fun h' => (ha h').elim⟩
  choose S L hSL using hlocal'
  have hq0 : 0 < q := by omega
  have ht : 0 < t := pow_pos hq0 _
  obtain ⟨V,C,I,hpop,hprof,hdeg,hc⟩ :=
    consolidate R D R (Subset.refl R) S L hq ht (fun a ha => (hSL a ha).1)
      (fun a ha => (hSL a ha).2.1)
      (fun a ha b hb => ⟨((hSL a ha).2.2 b hb).1, ((hSL a ha).2.2 b hb).2.1⟩)
      (fun a ha b hb => ((hSL a ha).2.2 b hb).2.2)
  have htq : u*Q = t := by
    unfold u Q t
    rw [← pow_add]
    congr 1
    omega
  have hu : Q^11 * q^k = u := by
    unfold Q u
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hqQ : q ≤ Q := Nat.le_self_pow (by omega : c ≠ 0) q
  have hh : Fintype.card G ≤ Q^3*(u*u) := by
    refine hG.trans (le_of_eq ?_)
    change Q * (t*t) = _
    rw [← htq]
    ring
  have hcov : u*u ≤ (I.biUnion id).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Q * (8*q) by unfold Q; positivity)
    have h8 : 8*q ≤ Q := by
      calc
        _ ≤ q^3*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 3)
        _ = q^4 := (pow_succ _ _).symm
        _ ≤ Q := Nat.pow_le_pow_right hq0 (by omega : 4 ≤ c)
    calc
      _ ≤ (Q*Q)*(u*u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
      _ = t*t := by rw [← htq]; ring
      _ ≤ Q * R.card := hR.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq0 hc8))
      _ ≤ Q * (8 * q * (I.biUnion id).card) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  obtain ⟨A,B,hs,hp⟩ :=
    extract (hq.trans hqQ) (pow_pos hq0 _) hu hh V D C I
      (fun F hF => htq ▸ hpop F hF) hprof
      (fun F hF b hb => (hdeg F hF b hb).trans hqQ) hcov
  refine ⟨k,by omega,q,hq,G,hg,hf,A,B, le_trans hG (le_of_eq ?_),hs,hp⟩
  rw [← pow_add, ← pow_add]
  congr 1
  omega

open Real
lemma lg2 : logb 2 2 = 1 := by
  rw [logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma lg4 : logb 2 4 = 2 := by
  rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,logb_pow,lg2]
  norm_num

/-- A and B here are costs in bits of using 4 and 5, respectively. -/
lemma log_weights {a b : ℝ} (ha : a = 2 - logb 2 3) (hb : b = logb 2 5 - 2) :
    0 < a ∧ 0 < b ∧ a*b/(a+b) < 2/11 := by
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hle : x ≤ y) :
      logb 2 x ≤ logb 2 y := (logb_le_logb (by norm_num) hx hy).mpr hle
  have ha0 : 0 < a := by
    linarith [lg4, logb_lt_logb (b:=2) (by norm_num)
      (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ)<4)]
  have hb0 : 0 < b := by
    linarith [lg4, logb_lt_logb (b:=2) (by norm_num)
      (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ)<5)]
  have ha1 : a ≤ 66/159 := by
    have h1 := h (4^159) (2^66*3^159) (by positivity) (by positivity)
      (by exact_mod_cast (show (4:ℕ)^159 ≤ 2^66*3^159 by decide +kernel))
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,lg4,lg2] at h1
    push_cast at h1
    linarith
  have hb1 : b ≤ 19/59 := by
    have h2 := h (5^59) (2^19*4^59) (by positivity) (by positivity)
      (by exact_mod_cast (show (5:ℕ)^59 ≤ 2^19*4^59 by decide +kernel))
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,lg4,lg2] at h2
    push_cast at h2
    linarith
  refine ⟨ha0,hb0,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith only [ha0, hb0, mul_le_mul_of_nonneg_right ha1 hb0.le,
    mul_le_mul_of_nonneg_left hb1 ha0.le]

/-- A level of the Boolean lattice within a factor d+1 of the full family. -/
lemma large_level (ι : Type) [Fintype ι] :
    ∃ n : ℕ, ∃ e : Fin n ↪ Finset ι,
      n ≤ 2 ^ Fintype.card ι ∧ 2 ^ Fintype.card ι ≤ (Fintype.card ι + 1) * n ∧
      ∀ j k, (e j).card = (e k).card := by
  classical
  let d := Fintype.card ι
  let f (S : Finset ι) : Fin (d+1) := ⟨S.card, Nat.lt_succ_of_le (card_le_univ _)⟩
  let U (r) := univ.filter fun S => f S = r
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun r => (U r).card) univ_nonempty
  let n := (U s).card
  let h : Fin n ≃ U s := (Fintype.equivFinOfCardEq (Fintype.card_coe (U s))).symm
  let e : Fin n ↪ Finset ι := ⟨fun j => (h j).val,fun _ _ he => h.injective (Subtype.ext he)⟩
  have he (j) : f (e j) = s := (mem_filter.mp (h j).property).2
  refine ⟨n,e,?_,?_,fun j k => congrArg Fin.val ((he j).trans (he k).symm)⟩
  · simpa using card_le_univ (U s)
  · calc
      _ = ∑ r, (U r).card := by
        simpa [U] using (sum_fiberwise univ f (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _r : Fin (d+1), (U s).card := sum_le_sum hs
      _ = _ := by simp [n,d]

/-- Equal cardinality now rules out strict inclusion with no extra tag.
This is the support argument of CKSU05 Proposition 4.5 and the parent
reduction by @emirhanbakir, allowing arbitrary coordinate sizes. -/
lemma level_seed {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    [∀ i, NeZero (m i)] :
    ∃ (n : ℕ) (A B : Fin n → Finset ((i : ι) → ZMod (m i))) (S : Fin n → Finset ι),
      n ≤ 2 ^ Fintype.card ι ∧ 2 ^ Fintype.card ι ≤ (Fintype.card ι + 1)*n ∧
      (∀ j, (A j).card * (B j).card = ∏ i, (m i - 1)) ∧
      (∀ j, ∀ x ∈ A j, ∀ i, x i ≠ 0 ↔ i ∈ S j) ∧
      (∀ j, ∀ x ∈ B j, ∀ i, x i = 0 ↔ i ∈ S j) ∧
      Green36.SimultaneousDoubleProduct A B := by
  classical
  obtain ⟨n,e,hu,hl,heq⟩ := large_level ι
  let F := (i : ι) → ZMod (m i)
  let A (j) := Fintype.piFinset (fun i =>
    if i ∈ e j then (univ : Finset (ZMod (m i))).erase 0 else {0})
  let B (j) := Fintype.piFinset (fun i =>
    if i ∈ e j then ({0} : Finset (ZMod (m i))) else univ.erase 0)
  have ha (j) (a : F) (h : a ∈ A j) (i) : a i ≠ 0 ↔ i ∈ e j := by
    have hi := Fintype.mem_piFinset.mp h i
    by_cases hmem : i ∈ e j <;> simp [hmem] at hi ⊢ <;> exact hi
  have hb (j) (b : F) (h : b ∈ B j) (i) : b i = 0 ↔ i ∈ e j := by
    have hi := Fintype.mem_piFinset.mp h i
    by_cases hmem : i ∈ e j <;> simp [hmem] at hi ⊢ <;> exact hi
  refine ⟨n, A, B, e, hu, hl, ?_, ha, hb, ?_⟩
  · intro j
    simp only [A,B,Fintype.card_piFinset, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ e j <;> simp [h, ZMod.card]
  apply diff_criterion A B (fun z => ∀ i, z i ≠ 0)
  · intro j a h1 b h2 x h3 y h4 he
    funext i
    by_cases h : i ∈ e j
    · have hi : a i - b i = x i - y i := congrFun he i
      simpa [(hb j b h2 i).mpr h, (hb j y h4 i).mpr h] using hi
    · have hz := not_ne_iff.mp (mt (ha j a h1 i).mp h)
      exact hz.trans (not_ne_iff.mp (mt (ha j x h3 i).mp h)).symm
  · intro j a h1 b h2 i
    change a i - b i ≠ 0
    by_cases h : i ∈ e j
    · rw [(hb j b h2 i).mpr h, sub_zero]
      exact (ha j a h1 i).mpr h
    · rw [not_ne_iff.mp (mt (ha j a h1 i).mp h), zero_sub]
      exact neg_ne_zero.mpr (mt (hb j b h2 i).mp h)
  · intro j k hjk a h1 b h2 hD
    apply hjk
    apply e.injective
    apply Eq.symm
    refine eq_of_subset_of_card_le ?_ (heq j k).le
    intro i hi
    by_contra h
    have hz := not_ne_iff.mp (mt (ha j a h1 i).mp h)
    exact hD i (sub_eq_zero.mpr (hz.trans ((hb k b h2 i).mpr hi).symm))

/-- Round the optimal frequency down. The right logarithmic slack pays
for one extra coordinate of cost b. -/
lemma mixing {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a*b/(a+b) < ε) :
    ∃ p r : ℕ, 0 < p+r ∧ a*p ≤ ε*((p:ℝ)+r) ∧ b*r < ε*((p:ℝ)+r) := by
  let c := a*b/(a+b)
  obtain ⟨D,hD⟩ := exists_nat_gt (b/(ε-c))
  have hd0 : 0 < ε-c := sub_pos.mpr he
  have hd : 0 < (D:ℝ) := (div_pos hb hd0).trans hD
  have hs := (div_lt_iff₀ hd0).mp hD
  let f := b/(a+b)
  have hf : 0 ≤ f := (div_pos hb (by positivity)).le
  have hf1 : f ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hfa : a * f = c := by unfold f c; rw [← mul_div_assoc]
  have hfb : b * (1-f) = c := by
    unfold f c
    field_simp
    ring
  let p := ⌊f*D⌋₊
  have hp : (p:ℝ) ≤ f*D := Nat.floor_le (by positivity)
  have hp' : f*D < p+1 := Nat.lt_floor_add_one _
  have hle : (p:ℝ) ≤ D := hp.trans (mul_le_of_le_one_left hd.le hf1)
  have hle' : p ≤ D := by exact_mod_cast hle
  have hdN : 0 < D := by exact_mod_cast hd
  refine ⟨p,D-p,by omega,?_⟩
  rw [Nat.cast_sub hle', show (p:ℝ)+((D:ℝ)-p)=D by ring]
  constructor
  · linarith only [hs,hb,mul_le_mul_of_nonneg_left hp ha.le, congrArg (· * (D:ℝ)) hfa]
  · linarith only [hs,mul_lt_mul_of_pos_left hp' hb,congrArg (· * (D:ℝ)) hfb]

lemma mixing_base {a b ε : ℝ} (ha : a = 2 - logb 2 3) (hb : b = logb 2 5 - 2)
    (he : a*b/(a+b) < ε) :
    ∃ p r : ℕ, 0 < p+r ∧
      ((2:ℝ)^(p+r)) ^ (2-ε) ≤ 3^p * 4^r ∧
      4^p * 5^r < ((2:ℝ)^(p+r)) ^ (2+ε) := by
  obtain ⟨ha0,hb0,_⟩ := log_weights ha hb
  obtain ⟨p,r,hD,hp,hr⟩ := mixing ha0 hb0 he
  refine ⟨p,r,hD,?_,?_⟩
  · apply (logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mp
    rw [logb_rpow_eq_mul_logb_of_pos (by positivity),logb_mul (by positivity)
      (by positivity),logb_pow,logb_pow,logb_pow,lg2,lg4,Nat.cast_add]
    linarith only [hp,congrArg (· * (p:ℝ)) ha]
  · apply (logb_lt_logb_iff (b:=2) (by norm_num) (by positivity) (by positivity)).mp
    rw [logb_rpow_eq_mul_logb_of_pos (by positivity),logb_mul (by positivity)
      (by positivity),logb_pow,logb_pow,logb_pow,lg2,lg4,Nat.cast_add]
    linarith only [hr,congrArg (· * (r:ℝ)) hb]

lemma absorb_level {x y : ℝ} (hx : 0 < x) (h : x < y) (D : ℕ) :
    ∃ t : ℕ, 0 < t ∧ (D*(t:ℝ)+1)^3 * x^t ≤ y^t := by
  have hr : 1 < y/x := (one_lt_div hx).mpr h
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/((D:ℝ)+1)^3 by positivity))
  obtain ⟨t₀,ht⟩ := Filter.eventually_atTop.mp hev
  let t := max t₀ 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have hlt := ht t (le_max_left _ _)
  rw [div_lt_div_iff₀ (pow_pos (zero_lt_one.trans hr) t) (by positivity)] at hlt
  have ht1' : (1:ℝ) ≤ t := by exact_mod_cast ht1
  refine ⟨t, ht1, ?_⟩
  rw [← le_div_iff₀ (pow_pos hx _), ← div_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (show D*(t:ℝ)+1 ≤ t*((D:ℝ)+1) by linarith) 3) ?_
  rw [mul_pow]
  exact hlt.le.trans_eq (one_mul _)

lemma level_rates {ε : ℝ} {D n t : ℕ} {m v : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hl : ((2:ℝ)^D)^(2-ε) ≤ v) (hm : 1 < m) (ht : 0 < t)
    (hu : (D*(t:ℝ)+1)^3 * m^t ≤ (((2:ℝ)^D) ^ (2+ε))^t)
    (hn₁ : n ≤ 2^(D*t)) (hn₂ : 2^(D*t) ≤ (D*t+1)*n) :
    2 ≤ n ∧ m^t ≤ (n:ℝ)^(2+ε) ∧ (n:ℝ)^(2-ε) ≤ v^t := by
  have hlow : (2:ℝ)^(D*t) ≤ (D*(t:ℝ)+1)*(n:ℝ) := by exact_mod_cast hn₂
  have hs : (1:ℝ) ≤ D*(t:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hw : m^t ≤ (n:ℝ)^(2+ε) := by
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos (zero_lt_one.trans_le hs) (2+ε))
    calc
      _ ≤ (D*(t:ℝ)+1)^3 * m^t := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hs (by norm_num;linarith)
      _ ≤ ((2:ℝ)^(D*t))^(2+ε) := by rw [pow_mul,← rpow_pow_comm (by positivity)]; exact hu
      _ ≤ ((D*(t:ℝ)+1)*(n:ℝ))^(2+ε) := rpow_le_rpow (by positivity) hlow (by linarith)
      _ = _ := mul_rpow (by positivity) (by positivity)
  refine ⟨?_,hw,?_⟩
  · by_contra h
    have hn : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have hle := rpow_le_rpow (Nat.cast_nonneg n) hn (show 0 ≤ 2+ε by linarith)
    rw [one_rpow] at hle
    exact (not_le.mpr (one_lt_pow₀ hm ht.ne')) (hw.trans hle)
  · have hn : (n:ℝ) ≤ 2^(D*t) := by exact_mod_cast hn₁
    refine (rpow_le_rpow (Nat.cast_nonneg n) hn (show 0 ≤ 2-ε by linarith)).trans ?_
    rw [pow_mul, ← rpow_pow_comm (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hl t

/-- Every error strictly above the mixed support threshold up to one is attained by equal-level supports on 4s and 5s. -/
lemma sharp_seed {a b ε : ℝ} (ha : a = 2 - logb 2 3) (hb : b = logb 2 5 - 2)
    (he : a*b/(a+b) < ε) (he' : ε ≤ 1) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (ι : Type) (_ : Fintype ι)
      (m : ι → ℕ) (_ : ∀ i, NeZero (m i))
      (A B : Fin n → Finset ((i : ι) → ZMod (m i))) (S : Fin n → Finset ι),
      Nat.card ((i : ι) → ZMod (m i)) ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      (∀ j, ∀ x ∈ A j, ∀ i, x i ≠ 0 ↔ i ∈ S j) ∧
      (∀ j, ∀ x ∈ B j, ∀ i, x i = 0 ↔ i ∈ S j) ∧
      Green36.SimultaneousDoubleProduct A B := by
  classical
  obtain ⟨ha0,hb0,_⟩ := log_weights ha hb
  have he0 : 0 < ε := lt_trans (by positivity) he
  obtain ⟨p,r,hpr,hl,hu⟩ := mixing_base ha hb he
  obtain ⟨t,ht,htb⟩ := absorb_level (by positivity) hu (p+r)
  let ι := Fin (p*t) ⊕ Fin (r*t)
  let m : ι → ℕ := Sum.elim (fun _ => 4) (fun _ => 5)
  let : ∀ i, NeZero (m i) := by
    intro i
    cases i <;> simp only [m, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hd : Fintype.card ι = (p+r)*t := by simp [ι,add_mul]
  have hm : ∏ i, m i = (4^p * 5^r)^t := by
    rw [Fintype.prod_sum_type, mul_pow, ← pow_mul, ← pow_mul]
    simp [m]
  have hm' : ∏ i, (m i - 1) = (3^p * 4^r)^t := by
    rw [Fintype.prod_sum_type, mul_pow, ← pow_mul, ← pow_mul]
    simp [m]
  have hbig : (1:ℝ) < 4^p*5^r := by
    calc
      _ < (4:ℝ)^(p+r) := one_lt_pow₀ (by norm_num) hpr.ne'
      _ ≤ _ := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity)
  obtain ⟨n,A,B,S,hn,hn',hAB,hA,hB,hP⟩ := level_seed m
  rw [hd] at hn hn'
  obtain ⟨hn2,hord,hsize⟩ := level_rates he0 he' hl hbig ht htb hn hn'
  refine ⟨n,hn2,ι,inferInstance,m,inferInstance,A,B,S,?_,?_,hA,hB,hP⟩
  · simp only [Nat.card_eq_fintype_card,Fintype.card_pi,ZMod.card,hm]
    exact_mod_cast hord
  · intro i
    rw [← Nat.cast_mul,hAB,hm']
    push_cast
    exact hsize

lemma sharp_range {a b ε : ℝ} (ha : a = 2 - logb 2 3) (hb : b = logb 2 5 - 2)
    (he : a*b/(a+b) < ε) (he' : ε ≤ 1) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
        (A B : Fin n → Finset G),
      Nat.card G ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B := by
  obtain ⟨n,hn,ι,hι,m,hm,A,B,S,hg,hsize,_,_,hP⟩ := sharp_seed ha hb he he'
  exact ⟨n,hn,_,inferInstance,inferInstance,A,B,hg,hsize,hP⟩

theorem main : H1 → H2 → OMA.R_Green36_green_36_variants_cks05_R2_H2_R1.H2 := by
  intro h h₂ ε hε hε'
  let a := 2 - logb 2 3
  let b := logb 2 5 - 2
  by_cases he : a*b/(a+b) < ε
  · exact sharp_range (a:=a) (b:=b) rfl rfl he (by linarith)
  obtain ⟨d,hw⟩ := from_count h h₂
  obtain ⟨N, hN⟩ := exists_nat_gt ((d:ℝ) / ε)
  obtain ⟨k, hNk, q,hq,G,hg,hf,A,B,hd,hs,hp⟩ := hw N
  have hk := hN.trans_le (Nat.cast_le.mpr hNk)
  have hk' : (d:ℝ) < (k:ℝ)*ε := (div_lt_iff₀ hε).mp hk
  have hk0 : 0 < k := by
    have hp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
    exact_mod_cast hp
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hn : 2 ≤ q^k := hq.trans (Nat.le_self_pow (by omega) q)
  have hnR : (1:ℝ) ≤ ((q^k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q^k by omega)
  refine ⟨q^k, hn, G, hg, inferInstance, A, B, ?_, ?_, hp⟩
  · rw [Nat.card_eq_fintype_card]
    calc
      _ ≤ (q:ℝ) ^ (2*k+d : ℕ) := by exact_mod_cast hd
      _ ≤ (q:ℝ) ^ ((k:ℝ) * (2+ε)) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hqR ?_
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_natCast_mul (by positivity), Nat.cast_pow]
  · intro i
    calc
      _ ≤ ((q^k : ℕ) : ℝ) ^ (2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      _ = ((q^k : ℕ) : ℝ) * ((q^k : ℕ) : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul (hs i).1 (hs i).2

end OMA.R_Green36_green_36_variants_cks05_R2_H2_R1_H2_R1
