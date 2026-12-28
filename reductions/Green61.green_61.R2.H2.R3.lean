import OMAReductions.R_Green61_green_61_R2
import Mathlib

-- Credit: @kumagi
/-!
Peel large pieces with small difference sets. Pairs of peeled pieces
contribute few squares by a divisor argument. What remains is a mixed
estimate and a dense coverage problem for a set with hereditary expansion.
-/

namespace OMA.R_Green61_green_61_R2_H2_R3

open Finset Filter
open scoped Pointwise Classical

private theorem eventual_pow (b : ℕ) : ∃ L : ℕ, ∀ n ≥ L, n^b ≤ 2^n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) b
    (show (1:ℝ) < 2 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  refine ⟨L, fun n hn => ?_⟩
  have hh := hL n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^b),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n), one_mul] at hh
  exact_mod_cast hh

/-- Small primes cost one constant each, independent of the integer. -/
private theorem divisor_power (b : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 →
    n.divisors.card ^ b ≤ C * n := by
  obtain ⟨L,hL⟩ := eventual_pow (b+1)
  let c := (L+2)^b
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c^(2^b), fun n hn => ?_⟩
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^b ≤ (if p < 2^b then c else 1) * p ^ n.factorization p := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    generalize n.factorization p = e
    split_ifs with h
    · by_cases he : L+1 ≤ e
      · have aux := hL (e+1) (by omega)
        rw [pow_succ, pow_succ] at aux
        have small : (e+1)^b ≤ 2^e :=
          Nat.le_of_mul_le_mul_right (le_trans
            (Nat.mul_le_mul_left _ (show 2 ≤ e+1 by omega)) aux) (by decide)
        exact small.trans ((Nat.pow_le_pow_left h2 _).trans (Nat.le_mul_of_pos_left _ hc))
      · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ L+2) b).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [one_mul]
      apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) b).trans
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) _
  rw [Nat.card_divisors hn, ← prod_pow]
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) localBound).trans
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, ← prod_filter, prod_const]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hc
  exact (card_le_card (show {p ∈ n.primeFactors | p < 2^b} ⊆ range (2^b) from
    fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)

private theorem divisor_budget (B : ℕ) : ∃ K : ℕ, ∀ k ≥ K, ∀ d : ℕ,
    d ≠ 0 → d ≤ (k^B)^2 → d.divisors.card ≤ k := by
  obtain ⟨C,hC⟩ := divisor_power (B*2+1)
  refine ⟨C, fun k hk d hd h => ?_⟩
  apply (Nat.pow_le_pow_iff_left (show B*2+1 ≠ 0 by omega)).mp
  apply (hC d hd).trans
  rw [pow_succ, pow_mul, mul_comm _ k]
  exact Nat.mul_le_mul hk h

/-- Exact differences in both summands determine a nonzero difference of
squares. Its divisor given by the root gap then determines both roots. -/
private theorem structured {k N m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (tau : ∀ d : ℕ, d ≠ 0 → d ≤ N^2 → d.divisors.card ≤ k)
    (P Q : Finset ℕ)
    (hP : #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) ≤ k*m)
    (hQ : #(Q.image (Nat.cast : ℕ → ℤ) - Q.image (Nat.cast : ℕ → ℤ)) ≤ k*m) :
    #{i ∈ Icc 1 N | i^2 ∈ P+Q} ≤ k^2*m := by
  let S := {i ∈ Icc 1 N | i^2 ∈ P+Q}
  have reps : ∀ i ∈ S, ∃ a b, a ∈ P ∧ b ∈ Q ∧ a+b = i^2 := by
    intro i hi
    obtain ⟨a,ha,b,hb,h⟩ := mem_add.mp (mem_filter.mp hi).2
    exact ⟨a,b,ha,hb,h⟩
  choose! a b hab using reps
  let D := fun R : Finset ℕ => R.image (Nat.cast : ℕ → ℤ) - R.image (Nat.cast : ℕ → ℤ)
  let f := fun z : ℕ × ℕ => ((a z.1 : ℤ) - a z.2, (b z.1 : ℤ) - b z.2)
  have maps : ∀ z ∈ S.offDiag, f z ∈ D P ×ˢ D Q := by
    intro z hz
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hz
    exact mem_product.mpr ⟨mem_sub.mpr ⟨_,mem_image_of_mem _ (hab _ hi).1,
      _,mem_image_of_mem _ (hab _ hj).1,rfl⟩, mem_sub.mpr ⟨_,mem_image_of_mem _ (hab _ hi).2.1,
      _,mem_image_of_mem _ (hab _ hj).2.1,rfl⟩⟩
  have fibres : ∀ u ∈ D P ×ˢ D Q, #{z ∈ S.offDiag | f z = u} ≤ k := by
    intro u _
    let F := {z ∈ S.offDiag | f z = u}
    let d := u.1 + u.2
    have eq (z) (hz : z ∈ F) :
        d = ((z.1 : ℤ) - z.2) * (z.1 + (z.2 : ℤ)) := by
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hs
      have lift (i) (hi : i ∈ S) : (a i : ℤ) + b i = (i : ℤ)^2 := by
        exact_mod_cast (hab i hi).2.2
      unfold d
      rw [← he]
      dsimp [f]
      linarith [lift _ hi, lift _ hj]
    have basic (z) (hz : z ∈ F) : (z.1:ℤ) - z.2 ≠ 0 ∧ 0 < (z.1:ℤ) + z.2 ∧
        d.natAbs ≤ N^2 := by
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp (mem_filter.mp hz).1
      obtain ⟨il,ih⟩ := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨jl,jh⟩ := mem_Icc.mp (mem_filter.mp hj).1
      have e : d = (z.1:ℤ)^2 - (z.2:ℤ)^2 := by rw [eq z hz]; ring
      have i2 := Nat.pow_le_pow_left ih 2
      have j2 := Nat.pow_le_pow_left jh 2
      rw [e, ← Nat.cast_pow, ← Nat.cast_pow]
      omega
    by_cases ne : F.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have hd : d.natAbs ≠ 0 := by
        rw [Int.natAbs_ne_zero,eq z hz]
        exact mul_ne_zero (basic z hz).1 (basic z hz).2.1.ne'
      refine le_trans ?_ (tau _ hd (basic z hz).2.2)
      apply card_le_card_of_injOn (fun w => ((w.1:ℤ)-w.2).natAbs)
      · intro w hw
        exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_,eq w hw⟩,hd⟩
      · intro v hv w hw h
        have e := (eq v hv).symm.trans (eq w hw)
        obtain ⟨hn,hv',_⟩ := basic v hv
        have hw' := (basic w hw).2.1
        rcases Int.natAbs_eq_natAbs_iff.mp h with he | he
        · rw [← he] at e
          have := mul_left_cancel₀ hn e
          exact Prod.ext (by omega) (by omega)
        · rw [he,neg_mul,← mul_neg] at e
          have := mul_left_cancel₀ (basic w hw).1 e
          omega
    · change #F ≤ k
      rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
      exact Nat.zero_le _
  have bound := card_le_mul_card_image_of_maps_to maps k fibres
  rw [offDiag_card,card_product] at bound
  have big : #S * #S ≤ k * ((k*m)*(k*m)) + #S :=
    Nat.sub_le_iff_le_add.mp (bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hQ)))
  change #S ≤ _
  by_contra! h
  have h1 : k^2*m+1 ≤ #S := h
  have h2 := Nat.mul_le_mul h1 (show k^2*m ≤ #S-1 by omega)
  have h3 := Nat.mul_le_mul_right (k^3*m^2) hk
  rw [Nat.mul_sub, mul_one] at h2
  have h4 := h2.trans (Nat.sub_le_iff_le_add.mpr big)
  have h5 : 0 < k^2*m := by positivity
  nlinarith only [h3,h4,h5]

/-- At each round either expansion holds, or k removals suffice to halve
the size. The potential (k+i)|R| does not increase within a round. -/
private theorem peel {k : ℕ} (hk : 2 ≤ k) (A : Finset ℕ) (size : #A < 2^k) :
    ∃ (U : Finset (Finset ℕ)) (R : Finset ℕ), #U ≤ k^2 ∧ R ⊆ A ∧
      A ⊆ R ∪ U.biUnion id ∧
      (∀ P ∈ U, P ⊆ A ∧
        #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) ≤ k*#P) ∧
      ∀ P ⊆ R, P.Nonempty → #R ≤ k*#P →
        k*#P < #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) := by
  let good := fun P : Finset ℕ =>
    #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) ≤ k*#P
  let stops := fun R : Finset ℕ => ∀ P ⊆ R, P.Nonempty → #R ≤ k*#P → ¬ good P
  let inv := fun (n : ℕ) (U : Finset (Finset ℕ)) (R : Finset ℕ) =>
    #U ≤ n ∧ R ⊆ A ∧ A ⊆ R ∪ U.biUnion id ∧ ∀ P ∈ U, P ⊆ A ∧ good P
  have round (n : ℕ) (U R) (h : inv n U R) (i : ℕ) :
      ∃ V T, inv (n+i) V T ∧ (stops T ∨ (k+i)*#T ≤ k*#R) := by
    induction i with
    | zero => exact ⟨U,R,h,Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨V,T,⟨hv,ht,hcov,hv'⟩,hs⟩ := ih
      by_cases hstop : stops T
      · exact ⟨V,T,⟨by omega,ht,hcov,hv'⟩,Or.inl hstop⟩
      unfold stops at hstop
      push Not at hstop
      obtain ⟨P,hpt,hne,hbig,hgood⟩ := hstop
      have hpot := hs.resolve_left (fun h => h P hpt hne hbig hgood)
      refine ⟨insert P V,T \ P,⟨?_,sdiff_subset.trans ht,?_,?_⟩,Or.inr ?_⟩
      · have := card_insert_le P V
        omega
      · intro a ha
        rcases mem_union.mp (hcov ha) with hT | hV
        · by_cases hp : a ∈ P
          · exact mem_union_right _ (mem_biUnion.mpr ⟨P,mem_insert_self _ _,hp⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hT,hp⟩)
        · obtain ⟨Q,hq,haq⟩ := mem_biUnion.mp hV
          exact mem_union_right _ (mem_biUnion.mpr ⟨Q,mem_insert_of_mem hq,haq⟩)
      · intro Q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨hpt.trans ht,hgood⟩
        · exact hv' Q hq
      · have eq : #(T \ P) + #P = #T := card_sdiff_add_card_eq_card hpt
        rw [← eq] at hbig hpot
        nlinarith
  have rounds (l : ℕ) : ∃ V T, inv (l*k) V T ∧ (stops T ∨ 2^l * #T ≤ #A) := by
    induction l with
    | zero =>
      exact ⟨∅,A,⟨by simp,Subset.rfl,subset_union_left,by simp⟩,Or.inr (by simp)⟩
    | succ l ih =>
      obtain ⟨V,T,hv,hs⟩ := ih
      rw [Nat.succ_mul]
      rcases hs with hs | hs
      · exact ⟨V,T,⟨hv.1.trans (Nat.le_add_right _ _),hv.2⟩,Or.inl hs⟩
      obtain ⟨W,S,hw,he⟩ := round _ V T hv k
      refine ⟨W,S,hw,he.imp_right fun h => ?_⟩
      have hhalf : 2 * #S ≤ #T := Nat.le_of_mul_le_mul_left (by nlinarith : k*(2*#S) ≤ k*#T)
        (by omega)
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ hhalf).trans hs
  obtain ⟨U,R,⟨hu,hr,hc,hg⟩,he⟩ := rounds k
  refine ⟨U,R,by rwa [sq],hr,hc,hg,?_⟩
  intro P hp hne hb
  rcases he with he | he
  · exact lt_of_not_ge (he P hp hne hb)
  · have pos := (card_pos.mpr hne).trans_le (card_le_card hp)
    exact (size.not_ge ((Nat.le_mul_of_pos_right _ pos).trans he)).elim

/-- Mixed incidence input: small difference set on the first side and
hereditary difference expansion on the second. -/
def H1 : Prop := ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ P R : Finset ℕ,
    k^8 * #P ≤ k^B → k^8 * #R ≤ k^B →
    #(P.image (Nat.cast : ℕ → ℤ) - P.image (Nat.cast : ℕ → ℤ)) ≤ k*#P →
    (∀ T ⊆ R, T.Nonempty → #R ≤ k*#T →
      k*#T < #(T.image (Nat.cast : ℕ → ℤ) - T.image (Nat.cast : ℕ → ℤ))) →
    #{i ∈ Icc 1 (k^B) | i^2 ∈ P+R} ≤ k^2*(#P+#R)

/-- Expansion input: even half the roots suffice as the upper bound here. -/
def H2 : Prop := ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ R : Finset ℕ,
    k^8 * #R ≤ k^B →
    (∀ T ⊆ R, T.Nonempty → #R ≤ k*#T →
      k*#T < #(T.image (Nat.cast : ℕ → ℤ) - T.image (Nat.cast : ℕ → ℤ))) →
    2 * #{i ∈ Icc 1 (k^B) | i^2 ∈ R+R} ≤ k^B

theorem main : H1 → H2 → OMA.R_Green61_green_61_R2.H2 := by
  intro mix expands j
  have scale_bound : ∀ B : ℕ,
      ∃ K : ℕ, ∀ k ≥ K, ∀ A : Finset ℕ,
      (Icc 1 (k^B)).image (· ^ 2) ⊆ A+A → k^B < k^8 * #A  := by
    intro B
    obtain ⟨L,hL⟩ := eventual_pow B
    obtain ⟨D,hD⟩ := divisor_budget B
    obtain ⟨E,hE⟩ := mix B
    obtain ⟨F,hF⟩ := expands B
    refine ⟨4+L+D+E+F, fun k hk A cov => ?_⟩
    have k4 : 4 ≤ k := by omega
    have kp : 0 < k := by omega
    have npos : 1 ≤ k^B := Nat.one_le_pow _ _ kp
    have ha : 1 ≤ #A := by
      obtain ⟨a,ha,_⟩ := mem_add.mp (cov (mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,npos⟩)))
      exact card_pos.mpr ⟨a,ha⟩
    by_contra! small
    have size : #A < 2^k := by
      have h : #A < k^8 * #A := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (show 1 < k^8 from lt_of_lt_of_le (by omega : 1 < k) (Nat.le_self_pow (by decide) _)) ha
      exact (h.trans_le small).trans_le (hL k (by omega))
    obtain ⟨U,R,hu,hr,hcover,hgood,hexp⟩ := peel (by omega) A size
    have sub (P) (hp : P ⊆ A) := (Nat.mul_le_mul_left _ (card_le_card hp)).trans small
    let roots (P Q : Finset ℕ) := {i ∈ Icc 1 (k^B) | i^2 ∈ P+Q}
    let pairs := (U ×ˢ U).biUnion (fun z => roots z.1 z.2)
    let mixed := U.biUnion (fun P => roots P R)
    have cost : #pairs ≤ (k^2*k^2)*(k^2*#A) := by
      refine (card_biUnion_le_card_mul _ _ (k^2*#A) ?_).trans (Nat.mul_le_mul_right _ ?_)
      · intro z hz
        obtain ⟨hp,hq⟩ := mem_product.mp hz
        apply structured (by omega) ha (hD k (by omega))
        · exact (hgood _ hp).2.trans (Nat.mul_le_mul_left _ (card_le_card (hgood _ hp).1))
        · exact (hgood _ hq).2.trans (Nat.mul_le_mul_left _ (card_le_card (hgood _ hq).1))
      · rw [card_product]
        exact Nat.mul_le_mul hu hu
    have cross : #mixed ≤ k^2 * (k^2 * (#A+#A)) := by
      refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hu)
      intro P hp
      obtain ⟨hs,hp'⟩ := hgood P hp
      exact (hE k (by omega) P R (sub _ hs) (sub _ hr) hp' hexp).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_card hs) (card_le_card hr)))
    have rest : 2 * #(roots R R) ≤ k^B := hF k (by omega) R (sub _ hr) hexp
    have all : Icc 1 (k^B) ⊆ (pairs ∪ mixed) ∪ roots R R := by
      intro i hi
      obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp (cov (mem_image_of_mem _ hi))
      rcases mem_union.mp (hcover ha) with ar | ax <;>
        rcases mem_union.mp (hcover hb) with br | bx
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_add.mpr ⟨a,ar,b,br,he⟩⟩)
      · obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp bx
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨Q,hq,mem_filter.mpr ⟨hi,mem_add.mpr ⟨b,bq,a,ar,(add_comm _ _).trans he⟩⟩⟩))
      · obtain ⟨P,hp,ap⟩ := mem_biUnion.mp ax
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨P,hp,mem_filter.mpr ⟨hi,mem_add.mpr ⟨a,ap,b,br,he⟩⟩⟩))
      · obtain ⟨P,hp,ap⟩ := mem_biUnion.mp ax
        obtain ⟨Q,hq,bq⟩ := mem_biUnion.mp bx
        exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
          ⟨(P,Q),mem_product.mpr ⟨hp,hq⟩,mem_filter.mpr ⟨hi,mem_add.mpr ⟨a,ap,b,bq,he⟩⟩⟩))
    have total := (card_le_card all).trans (card_union_le _ _)
    rw [Nat.card_Icc] at total
    have union := card_union_le pairs mixed
    have negligible : 2 * ((k^2*k^2)*(k^2*#A) + k^2 * (k^2 * (#A+#A))) < k^8 * #A := by
      have h1 := Nat.mul_le_mul_right (k^6*#A) (Nat.pow_le_pow_left k4 2)
      have h2 := Nat.mul_le_mul_right #A (Nat.pow_le_pow_right kp (by decide : 4 ≤ 6))
      have h3 : 0 < k^6*#A := by positivity
      nlinarith only [h1,h2,h3]
    omega
  let B := 10*(j+1)
  have bp : B ≠ 0 := by unfold B; omega
  obtain ⟨K,hK⟩ := scale_bound B
  refine ⟨(K + 2^B + 1)^B, fun n hn A cover => ?_⟩
  have ex : ∃ r : ℕ, n < r^B := ⟨n+1, (Nat.lt_succ_self n).trans_le (Nat.le_self_pow bp _)⟩
  let k := Nat.find ex - 1
  have gt : K + 2^B + 1 < Nat.find ex := by
    by_contra! h
    exact (Nat.find_spec ex).not_ge ((Nat.pow_le_pow_left h B).trans hn)
  have hKk : K ≤ k := by unfold k; generalize 2^B = r at gt; omega
  have h2 : 2^B ≤ k := by unfold k; omega
  have kp : 0 < k := lt_of_lt_of_le (by positivity) h2
  have lo : k^B ≤ n := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by unfold k; omega))
  have hi : n ≤ k^(B+1) := by
    calc
      n ≤ (k+1)^B := by rw [show k+1 = Nat.find ex by unfold k; omega]; exact (Nat.find_spec ex).le
      _ ≤ (2*k)^B := Nat.pow_le_pow_left (by omega) _
      _ ≤ k^(B+1) := by
        rw [mul_pow,pow_succ,mul_comm (k^B)]
        exact Nat.mul_le_mul_right _ h2
  have h := hK k hKk A ((image_mono _ (Icc_subset_Icc_right lo)).trans cover)
  have hA : k^(B-8) ≤ #A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k^8 by positivity)
    rw [← pow_add, show 8 + (B-8) = B by unfold B; omega]
    exact h.le
  refine (Nat.pow_le_pow_left hi j).trans (le_trans ?_ (Nat.pow_le_pow_left hA (j+1)))
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right kp
  rw [show B-8 = 10*j+2 by unfold B; omega]
  unfold B
  nlinarith

end OMA.R_Green61_green_61_R2_H2_R3
