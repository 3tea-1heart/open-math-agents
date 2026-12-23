import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1

section

/-!
# A positive test for the degree-two Lefschetz pairing

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati, and R1.H2.R1
by @jimmyvosika. I wrote the two subsequent reductions on this path.

There are four remaining inputs. H1 asks for a closed representative B
and a closed conjugate dual C in Kähler frames. In the normalization
W(e_i,I e_i) = I the desired C has the trace of the conjugate of B
times the real Kähler form minus (d-1) times the conjugate of the
simultaneous rotation of B by I. Harmonic representatives and Kähler
identities motivate this condition. H1 is the main analytic difficulty.
H2 is a one-step compatibility of the product with equality of periods.
H3 is a multilinear identity, stated without closedness, smoothness
or cycles. H4 asks for detection of a nonnegative top form in projective
charts, with one common phase and every smooth top period zero.

The proof implements the representative change through a finite
dependent sequence of products. In the paired frame formula, I prove
that the trace correction cancels the indefinite trace square. What
survives is (d-1) times a sum of squared moduli with multiplicities
1, 1 and 2 for the real, imaginary and mixed blocks of a complex-valued
two-form. Its zero set forces all three blocks to vanish. The proof then
uses H4 to get the original period conclusion.

For background see Griffiths and Harris, Principles of Algebraic
Geometry, Chapter 0, and Chao Li's notes on hard Lefschetz.
https://www.math.columbia.edu/~chaoli/docs/PerverseSheaves.html
https://github.com/William7743/open-math-agents/commit/b5d76f1434c721c48829938a86f2a9ddd936641a
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-- A simultaneous closed representative and its conjugate Weil dual. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) → Z W →
    ∀ A : AmbientForm (HSpace n) 2, Z A →
    ∃ B C : AmbientForm (HSpace n) 2, Z B ∧ Z C ∧
      (∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period A z = period B z) ∧
      ∀ x ∈ X, ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
        let D := fderiv ℝ (fun s => projPt (g s)) t
        let e := fun i : Fin d => D ((Pi.single i (1 : ℂ) : HChartSpace d))
        let f := fun i : Fin d => D (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
        let a := (d:ℂ)-1
        let b := ∑ i, B x ![e i,f i]
        projPt (g t) = x ∧ Injective D ∧
        (∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
          W x ![e i,f j] = if i = j then Complex.I else 0) ∧
        ∀ i j, C x ![e i,e j] = -a * star (B x ![f i,f j]) ∧
          C x ![f i,f j] = -a * star (B x ![e i,e j]) ∧
          C x ![e i,f j] = (if i = j then star b else 0) - a * star (B x ![e j,f i])

/-- Multiplication by a closed two-form respects equality of all smooth periods. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ q (A B : AmbientForm (HSpace n) q), Z A → Z B →
    (∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period A z = period B z) →
    ∀ W : AmbientForm (HSpace n) 2, Z W →
    ∃ S : AmbientForm (HSpace n) (q+2), Z S ∧
      (∀ x v, S x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * B x (j.removeNth (i.castSucc.removeNth v)))) ∧
      ∀ R : AmbientForm (HSpace n) (q+2), (∀ x v, R x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) →
        ∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u → period R u = period S u

/-- Paired-frame expansion of the top wedge, with the two exterior factors distinguished. -/
def H3 : Prop :=
  ∀ (n r : ℕ) (W C : AmbientForm (HSpace n) 2)
    (T : ∀ m, AmbientForm (HSpace n) (2*(m+1))),
    (∀ m < r, let q := 2*(m+1)
              let A := T m
              let B := T (m+1)
              (∀ x v, B x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (W x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v))))) →
    let q := 2*(r+1)
    let A := T r
    ∀ G : AmbientForm (HSpace n) (q+2), (∀ x v, G x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (C x ![v i.castSucc,v j.succ] * A x (j.removeNth (i.castSucc.removeNth v)))) →
    let d := r+2
    ∀ (x : HSpace n) (e f : Fin d → HSpace n),
        (∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
          W x ![e i,f j] = if i = j then Complex.I else 0) →
      let v := fun i : Fin (2*d) => if i.val % 2 = 0 then
          e ⟨i.val/2,by omega⟩ else f ⟨i.val/2,by omega⟩
      let B := T 0 x
      let L := C x
      2 * G x v = (Complex.I^r * (Nat.factorial r : ℂ)) *
        (2 * (∑ i, B ![e i,f i]) * (∑ i, L ![e i,f i]) -
         ∑ i, ∑ j, (2 * B ![e i,f j] * L ![e j,f i] +
           B ![e i,e j] * L ![f i,f j] + B ![f i,f j] * L ![e i,e j]))

/-- Top-degree positivity in oriented projective charts detects two-forms. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 2 ≤ d →
    ∀ (B : AmbientForm (HSpace n) 2) (G : AmbientForm (HSpace n) (2*d)),
    ContDiff ℝ ∞ B → ContDiff ℝ ∞ G →
    ∀ c : ℂ, c ≠ 0 →
    (∀ x ∈ X, ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
        let D := fderiv ℝ (fun s => projPt (g s)) t
        let e := fun i : Fin d => D ((Pi.single i (1 : ℂ) : HChartSpace d))
        let f := fun i : Fin d => D (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
        let v := fun i : Fin (2*d) => if i.val % 2 = 0 then
          e ⟨i.val/2,by omega⟩ else f ⟨i.val/2,by omega⟩
        projPt (g t) = x ∧ Injective D ∧
        ∃ a : ℝ, 0 ≤ a ∧ 2 * G x v = c * a ∧
          (a = 0 → ∀ i j, B x ![e i,e j] = 0 ∧ B x ![f i,f j] = 0 ∧ B x ![e i,f j] = 0)) →
    (∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period G z = 0) →
    ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period B z = 0

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-- The trace correction makes every real coefficient enter with the same sign. -/
lemma positive_matrix {d : ℕ} (hd : 2 ≤ d)
    (P Q R S T U : Fin d → Fin d → ℂ)
    (h : ∀ i j, S i j = -((d:ℂ)-1) * star (Q i j) ∧
      T i j = -((d:ℂ)-1) * star (P i j) ∧
      U i j = (if i = j then star (∑ k, R k k) else 0) - ((d:ℂ)-1) * star (R j i)) :
    ∃ a : ℝ, 0 ≤ a ∧
      (2 * (∑ i, R i i) * (∑ i, U i i) -
        ∑ i, ∑ j, (2 * R i j * U j i + P i j * T i j + Q i j * S i j)) = (a:ℂ) ∧
      (a = 0 → ∀ i j, P i j = 0 ∧ Q i j = 0 ∧ R i j = 0) := by
  let b := ∑ i, R i i
  let A i j := 2 * Complex.normSq (R i j) + Complex.normSq (P i j) + Complex.normSq (Q i j)
  have nn (i j) : 0 ≤ A i j := by
    dsimp [A]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have pos : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  refine ⟨((d:ℝ)-1) * ∑ i, ∑ j, A i j, mul_nonneg pos.le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _),?_,?_⟩
  · have tr : ∑ i, U i i = star b := by
      simp only [fun i => (h i i).2.2, if_true, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← star_sum, b]
      ring
    have term (i j) :
        2 * R i j * U j i + P i j * T i j + Q i j * S i j =
        (if j = i then 2 * R i i * star b else 0) - ((d:ℂ)-1)*(A i j : ℂ) := by
      rw [(h j i).2.2,(h i j).2.1,(h i j).1]
      simp only [A,b, Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
        ← Complex.mul_conj,Complex.star_def]
      by_cases hij : j = i
      · subst j
        simp only [if_true]
        ring
      · simp only [if_neg hij]
        ring
    rw [tr]
    simp only [term,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,← Finset.mul_sum,← Finset.sum_mul, Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_sum,b]
    ring
  · intro h0 i j
    have h1 := (mul_eq_zero.mp h0).resolve_left pos.ne'
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => nn i j))).mp h1 i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp h2 j
      (Finset.mem_univ _)
    dsimp [A] at h3
    have hp := Complex.normSq_nonneg (P i j)
    have hq := Complex.normSq_nonneg (Q i j)
    have hr := Complex.normSq_nonneg (R i j)
    exact ⟨Complex.normSq_eq_zero.mp (by linarith),Complex.normSq_eq_zero.mp (by linarith),
      Complex.normSq_eq_zero.mp (by linarith)⟩

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-- Change a representative once and propagate along all prescribed multiplications. -/
lemma propagate {D : ℕ → Type} [∀ m, Inhabited (D m)] (r : ℕ)
    (Z : ∀ m, D m → Prop) (F : ∀ m, D m → D (m+1) → Prop)
    (B : D 0) (h : Z 0 B)
    (s : ∀ m < r, ∀ U, Z m U → ∃ V, Z (m+1) V ∧ F m U V) :
    ∃ T : ∀ m, D m, T 0 = B ∧ (∀ m < r, F m (T m) (T (m+1))) ∧ Z r (T r) := by
  induction r with
  | zero =>
    refine ⟨update (fun _ => default) 0 B,update_self _ _ _,by simp,?_⟩
    rw [update_self]
    exact h
  | succ r ih =>
    obtain ⟨T,t0,w,z⟩ := ih fun m hm => s m (by omega)
    obtain ⟨V,hv,we⟩ := s r (by omega) _ z
    refine ⟨update T (r+1) V,?_,?_,?_⟩
    · rw [update_of_ne (by omega : 0 ≠ r+1),t0]
    · intro m hm
      rw [update_of_ne (by omega : m ≠ r+1)]
      by_cases he : m = r
      · subst m
        rw [update_self]
        exact we
      · rw [update_of_ne (by omega : m+1 ≠ r+1)]
        exact w _ (by omega)
    · rw [update_self]
      exact hv

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped ContDiff Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro harmonic congr expand test n r X hx hr d Z0 W form hw T ht prod q A rad c hc
  let Z := fun {m : ℕ} (A : AmbientForm (HSpace n) m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
  obtain ⟨B,C,hb,hc',p,point⟩ := harmonic n r X hx hr W form hw (T 0) (ht 0 (Nat.zero_le _))
  let D := fun m : ℕ => AmbientForm (HSpace n) (2*(m+1))
  let S (m : ℕ) (U : D m) := Z U ∧
    ∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u → period (T m) u = period U u
  let F (m : ℕ) (U : D m) (V : D (m+1)) :=
    ∀ x v, V x v = ∑ i : Fin (2*(m+1)+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
      (W x ![v i.castSucc,v j.succ] * U x (j.removeNth (i.castSucc.removeNth v)))
  have step (m) (hm : m < r) (U) (hu : S m U) : ∃ V, S (m+1) V ∧ F m U V := by
    obtain ⟨V,hv,w,e⟩ := congr n d X hx _ (T m) U (ht m hm.le) hu.1 hu.2 W hw
    exact ⟨V,⟨hv,e (T (m+1)) (prod m hm)⟩,w⟩
  obtain ⟨M,m0,power,last⟩ := propagate (D:=D) r S F B ⟨hb,p⟩ step
  obtain ⟨G,hg,ge,eq⟩ := congr n d X hx q A (M r) (ht r le_rfl) last.1 last.2 C hc'
  obtain ⟨L,pl,zl⟩ := rad C hc'
  have vanish : ∀ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u → period G u = 0 :=
    fun u hu => (eq L pl u hu).symm.trans (zl u hu)
  rw [p c hc]
  have hd : 2 ≤ d := by dsimp [d]; omega
  refine test n d X hx hd B G hb.1 hg.1 (Complex.I^r * (Nat.factorial r : ℂ))
    (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by exact_mod_cast (Nat.factorial_ne_zero r)))
    ?_ vanish c hc
  intro x ix
  obtain ⟨U,g,gg,t,it,pt,inj,normal,dual⟩ := point x ix
  refine ⟨U,g,gg,t,it,pt,inj,?_⟩
  let Dt := fderiv ℝ (fun s => projPt (g s)) t
  let e := fun i : Fin d => Dt ((Pi.single i (1 : ℂ) : HChartSpace d))
  let f := fun i : Fin d => Dt (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
  obtain ⟨a,pa,ea,zero⟩ := positive_matrix hd
    (fun i j => B x ![e i,e j]) (fun i j => B x ![f i,f j])
    (fun i j => B x ![e i,f j]) (fun i j => C x ![e i,e j])
    (fun i j => C x ![f i,f j]) (fun i j => C x ![e i,f j]) dual
  have ex := expand n r W C M power G ge x e f normal
  dsimp only at ex
  rw [m0] at ex
  exact ⟨a,pa,ex.trans (congrArg _ ea),zero⟩

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

end
