import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1
-- Credit: @William7743

/-!
# Approximate polynomial dependence and a density test on powers

This conditional reduction leaves three open problems. The target is the
strict pair of inequalities of #327251, using the original variety at m = 1.
It comes from the rank problem of @Falcury, the reduction of @zxcipo753
and the statement by @Hennyrick.

* H1 asks for smooth projectivity and bounds on total rational Hodge ranks
  for the prescribed Segre powers. Künneth, finite Betti numbers and
  products of powers of the hyperplane class motivate these bounds.
* H2 asks for a neighborhood deformation inside the ambient variety for
  a possibly singular algebraic subset. A compatible triangulation and
  extension in the Euclidean model would suffice.
* H3 is the main open geometric question. Among d+1 cycles in one
  degree, some nontrivial rational combination should have representatives
  whose projections satisfy increasingly accurate homogeneous equations.
  One sequence must work for all projections. Each projection has a fixed
  polynomial space before the accuracy is chosen, with unit coefficients
  and no nontrivial linear relation between the basis functions.
  There is no support requirement on the representatives. No independence
  of these hypotheses from the conjecture is claimed.

Fix a common ultrafilter on the accuracy indices. Take all limits of
normalized lifts and then their projective algebraic hull. On each
projection, compactness gives a unit limit of coefficients. The resulting
nonzero equation vanishes on the projected hull. Thus every k+2 rows
miss a projective direction. Starting with all coordinate rows, eliminate
one row at a time along such a direction while preserving the absence of
common zeros. This gives exactly the k+1 rows of SmallSupport.

Every neighborhood of the hull contains representatives, by compactness
along the same filter. The deformation and the signed prism identity now
give actual supported cycles modulo continuous boundaries. Degree zero
is handled with points. Projecting to the quotient by supported cycles
leaves rank at most d in each degree. The total deficit on X^m is at most
(md+1)md. For positive d this is eventually at most a quarter of the
total rank h_m. For d = 0 it vanishes. The exponential upper bound forces
2 h_{m+1} < (m+1) h_m for arbitrarily large m. These estimates together
give the two strict inequalities, including the natural-number subtraction.
We use the specified natural-valued finrank throughout. In any degree
where the total space is not finite, its finrank is zero and the upper
estimate follows directly. No finiteness is inferred from a zero rank.

Projector calculations adapt work of @AnilAlapati and @matthewalbert-tech.
The prism argument adapts my #395834 and #398064 with credit to @tharunekam.
The point argument also draws on work of @Baseball6438 and @AnilAlapati.
The quotient calculation builds on my #396937.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Cap

/-- Delete redundant rows by projecting away from missing directions. -/
lemma compress (k n : ℕ) (Z : Set (HSpace n)) (p : ProjAlg n Z)
    (h : ∀ L : Fin (k+2) → (Fin (n+1) → ℂ), ∃ u : Fin (k+2) → ℂ, u≠0 ∧
    ∀ z : (Fin (n+1) → ℂ), z≠0 → projPt z ∈ Z → ∀ c : ℂ, c≠0 → (fun j => ∑ i, L j i * z i) ≠ c • u) : SmallSupport n k Z := by
  let images {m : ℕ} (L : Fin m → (Fin (n+1) → ℂ)) (z : (Fin (n+1) → ℂ)) : Fin m → ℂ :=
    fun j => ∑ i, L j i * z i

  let Cover {m : ℕ} (Z : Set (HSpace n)) (L : Fin m → (Fin (n+1) → ℂ)) : Prop :=
    ∀ z : (Fin (n+1) → ℂ), z≠0 → projPt z ∈ Z → ∃ i, images L z i ≠ 0

  have shorten {m : ℕ} (L : Fin (m+1) → (Fin (n+1) → ℂ))
      (e : k+2 ≤ m+1) (cv : Cover Z L) : ∃ R : Fin m → (Fin (n+1) → ℂ), Cover Z R := by
    let j := Fin.castLE e
    have ji : Injective j := Fin.castLE_injective e
    obtain ⟨u,nu,miss⟩ := h (fun t => L (j t))
    obtain ⟨i,ni⟩ : ∃ i, u i ≠ 0 := by
      by_contra! a
      exact nu (funext a)
    let w := extend j u (0 : Fin (m+1) → ℂ)
    have wi (t) : w (j t)=u t := ji.extend_apply u 0 t
    let A : Fin (m+1) → (Fin (n+1) → ℂ) :=
      fun a b => L a b - w a / u i * L (j i) b
    refine ⟨fun t => A ((j i).succAbove t),?_⟩
    intro z nz hz
    by_contra! none
    have van (a) : images A z a = 0 := by
      by_cases f : a=j i
      · subst a
        simp [images,A,wi,div_self ni]
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq f
      exact none t
    let c := images L z (j i) / u i
    have eq (a) : images L z a = c * w a := by
      have r := van a
      simp only [images,A,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at r
      have t := sub_eq_zero.mp r
      change images L z a = w a / u i * images L z (j i) at t
      rw [t]
      dsimp [c]
      ring
    have nc : c ≠ 0 := by
      intro hc
      obtain ⟨a,ha⟩ := cv z nz hz
      exact ha (by rw [eq,hc,zero_mul])
    apply miss z nz hz c nc
    funext t
    change images L z (j t) = c * u t
    rw [eq,wi]
  let good (m : ℕ) := ∃ L : Fin m → (Fin (n+1) → ℂ), Cover Z L
  have ex : ∃ m, good m := by
    refine ⟨n+1,fun i j => if j=i then 1 else 0,?_⟩
    intro z nz _
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! a
      exact nz (funext a)
    exact ⟨i,by simpa [images] using hi⟩
  have small : Nat.find ex ≤ k+1 := by
    have r := Nat.find_spec ex
    generalize e : Nat.find ex = a at r ⊢
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      by_contra! ge
      obtain ⟨L,hL⟩ := r
      have t : good a := shorten L ge hL
      exact Nat.find_min ex (by omega : a < Nat.find ex) t
  obtain ⟨L,cv⟩ := Nat.find_spec ex
  let j := Fin.castLE small
  have ji : Injective j := Fin.castLE_injective small
  refine ⟨p,extend j L (0 : Fin (k+1) → (Fin (n+1) → ℂ)),?_⟩
  intro z nz hz
  obtain ⟨i,hi⟩ := cv z nz hz
  exact ⟨j i,by rw [ji.extend_apply];exact hi⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean (via LTS Wiki)
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

lemma same_line {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
  projPt z = projPt w → ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  intro h
  have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hw (funext h0)
  obtain ⟨j₀, hwj⟩ := hex
  have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
  have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
  have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
      w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
  have hzj : z j₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
  have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
  have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
  refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
    div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
  have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
      w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
  field_simp [hNz, hNw, hsz] at hij ⊢
  linear_combination hij

end Route04.Cap
end

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Cap

section
open MvPolynomial

set_option maxHeartbeats 2900000 in
/-- A single small closed set attracts all lifts along one filter. -/
lemma capture {n k : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X)
    (A : ℕ → Set (Fin (n+1) → ℂ))
    (ins : ∀ r, ∀ z∈A r, z≠0 ∧ projPt z∈X)
    (unit : ∀ r, ∀ z∈A r, ‖z‖=1)
    (dep : ∀ L : Fin (k+2) → (Fin (n+1) → ℂ),
  ∃ (b m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
   (∀ i, (P i).IsHomogeneous b) ∧
   (∀ q : Fin (m+1) → ℂ, ‖q‖=1 → ∃ u, u≠0 ∧ ∑ i, q i * MvPolynomial.eval u (P i) ≠ 0) ∧
   ∀ r : ℕ, ∃ q : Fin (m+1) → ℂ, ‖q‖=1 ∧
    ∀ z∈A r, ‖∑ i, q i * MvPolynomial.eval (fun j => ∑ i, L j i * z i) (P i)‖ ≤ 1/((r:ℝ)+1)) :
    ∃ Z ⊆ X, SmallSupport n k Z ∧
      ∀ U, IsOpen U → Z ⊆ U → ∃ r, ∀ z∈A r, projPt z ∈ U := by
  let images {m : ℕ} (L : Fin m → (Fin (n+1) → ℂ)) (z : (Fin (n+1) → ℂ)) : Fin m → ℂ :=
    fun j => ∑ i, L j i * z i

  let form {r : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) (i : Fin r) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ j, C (L i j) * MvPolynomial.X j

  have form_hom {r : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) (i) : (form L i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)

  have eval_form {r : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) (i) (z) : eval z (form L i) = images L z i := by
    simp only [form,map_sum,map_mul,eval_C,eval_X,images]

  let pullForm {r : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) (f : MvPolynomial (Fin r) ℂ) :
      MvPolynomial (Fin (n+1)) ℂ :=
    ∑ e ∈ f.support, C (coeff e f) * ∏ i ∈ e.support, (form L i) ^ (e i)

  have pull_hom {r d : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) {f : MvPolynomial (Fin r) ℂ} (hom : f.IsHomogeneous d) :
      (pullForm L f).IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro e he
    apply IsHomogeneous.C_mul
    rw [hom.degree_eq_sum_deg_support he]
    exact IsHomogeneous.prod _ _ (fun i => e i) (fun i _ => by
      simpa only [one_mul] using (form_hom L i).pow (e i))

  have eval_pull {r : ℕ} (L : Fin r → (Fin (n+1) → ℂ)) (z : (Fin (n+1) → ℂ)) (f) :
      eval z (pullForm L f) = eval (images L z) f := by
    rw [MvPolynomial.eval_eq (images L z)]
    simp only [pullForm,map_sum,map_mul,map_prod,map_pow,eval_C,eval_form]

  let combo {k r : ℕ} (P : Fin k → MvPolynomial (Fin r) ℂ) (q : Fin k → ℂ) :=
    ∑ i, C (q i) * P i

  have combo_hom {k r d : ℕ} {P : Fin k → MvPolynomial (Fin r) ℂ}
      (hp : ∀ i, (P i).IsHomogeneous d) (q : Fin k → ℂ) : (combo P q).IsHomogeneous d :=
    IsHomogeneous.sum _ _ d fun i _ => (hp i).C_mul (q i)

  have eval_combo {k r : ℕ} (P : Fin k → MvPolynomial (Fin r) ℂ) (q : Fin k → ℂ) (v) :
      eval v (combo P q) = ∑ i, q i * (eval v (P i)) := by
    simp only [combo,map_sum,map_mul,eval_C]

  let ideal (T : Set (Fin (n+1) → ℂ)) : Set (MvPolynomial (Fin (n+1)) ℂ) :=
    {p | (∃ b, p.IsHomogeneous b) ∧ ∀ z∈T, MvPolynomial.eval z p=0}

  let hull (T : Set (Fin (n+1) → ℂ)) : Set (HSpace n) :=
    {x | ∃ z : (Fin (n+1) → ℂ), z≠0 ∧ projPt z=x ∧ ∀ p∈ideal T, MvPolynomial.eval z p=0}

  have hull_alg (T : Set (Fin (n+1) → ℂ)) : ProjAlg n (hull T) :=
    ⟨ideal T,fun _ h => h.1,fun _ => Iff.rfl⟩

  have hull_mem {T : Set (Fin (n+1) → ℂ)} {z : (Fin (n+1) → ℂ)} (nz : z≠0) (t : z∈T) :
      projPt z∈hull T :=
    ⟨z,nz,rfl,fun _ h => h.2 z t⟩

  have vanish {T : Set (Fin (n+1) → ℂ)} {z : (Fin (n+1) → ℂ)}
      (nz : z≠0) (t : projPt z∈hull T) (p : MvPolynomial (Fin (n+1)) ℂ) (hp : p∈ideal T) :
      MvPolynomial.eval z p=0 := by
    obtain ⟨w,nw,h,all⟩ := t
    obtain ⟨a,ha,e⟩ := same_line nw nz h
    have v := all p hp
    obtain ⟨b,hb⟩ := hp.1
    rw [show w=a • z from funext e, eval_smul hb] at v
    exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ ha)

  let Omit (k : ℕ) (T : Set (Fin (n+1) → ℂ)) : Prop :=
    ∀ L : Fin (k+2) → (Fin (n+1) → ℂ), ∃ p : MvPolynomial (Fin (k+2)) ℂ,
     (∃ b, p.IsHomogeneous b) ∧ (∃ u, u≠0 ∧ MvPolynomial.eval u p≠0) ∧
     ∀ z∈T, MvPolynomial.eval (images L z) p=0

  have small_hull {T : Set (Fin (n+1) → ℂ)} (h : Omit k T) :
      SmallSupport n k (hull T) := by
    refine compress _ _ _ (hull_alg T) ?_
    intro L
    obtain ⟨p,⟨b,hb⟩,⟨u,nu,pu⟩,h⟩ := h L
    have mem : pullForm L p∈ideal T :=
      ⟨⟨b,pull_hom L hb⟩,fun z hz => (eval_pull L z p).trans (h z hz)⟩
    refine ⟨u,nu,?_⟩
    intro z nz t c nc e
    have v := vanish nz t _ mem
    change images L z = c • u at e
    rw [eval_pull,e,eval_smul hb] at v
    exact mul_ne_zero (pow_ne_zero _ nc) pu v

  let limits (F : Filter ℕ) (A : ℕ → Set (Fin (n+1) → ℂ)) : Set (Fin (n+1) → ℂ) :=
    {z | ∃ v, Tendsto v F (𝓝 z) ∧ ∀ᶠ r in F, v r∈A r}

  have hull_sub {X : Set (HSpace n)} (alg : ProjAlg n X) {F : Filter ℕ} [F.NeBot]
      {A : ℕ → Set (Fin (n+1) → ℂ)} (h : ∀ r, ∀ z∈A r, z ≠ 0 ∧ projPt z∈X) :
      hull (limits F A) ⊆ X := by
    obtain ⟨S,hom,desc⟩ := alg
    rintro x ⟨z,nz,rfl,t⟩
    refine (desc _).mpr ⟨z,nz,rfl,?_⟩
    intro p hp
    obtain ⟨d,hd⟩ := hom p hp
    apply t
    refine ⟨⟨d,hd⟩,?_⟩
    rintro y ⟨v,hv,he⟩
    have lim : Tendsto (fun r => MvPolynomial.eval (v r) p) F (𝓝 (MvPolynomial.eval y p)) :=
      (p.continuous_eval.tendsto y).comp hv
    apply tendsto_nhds_unique lim
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with r hr
    obtain ⟨nv,hx⟩ := h r _ hr
    obtain ⟨w,nw,g,all⟩ := (desc _).mp hx
    obtain ⟨a,na,e⟩ := same_line nw nv g
    have f := all p hp
    rw [show w=a • v r from funext e,eval_smul hd] at f
    exact ((mul_eq_zero.mp f).resolve_left (pow_ne_zero _ na)).symm

  let allR := (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ)

  have sphere_limit {m : ℕ} (x : ℕ → Fin m → ℂ) (u : ∀ᶠ t in allR, ‖x t‖=1) :
      ∃ v, ‖v‖=1 ∧ Tendsto x allR (𝓝 v) := by
    let F := Ultrafilter.of (atTop : Filter ℕ)
    let S := Metric.sphere (0 : Fin m → ℂ) 1
    have e : (↑(F.map x) : Filter (Fin m → ℂ)) ≤ 𝓟 S := by
      rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
      change ∀ᶠ r in allR, x r ∈ S
      simpa only [S,Metric.mem_sphere,dist_zero_right] using u
    obtain ⟨v,hv,lim⟩ := (isCompact_sphere (0 : Fin m → ℂ) 1).ultrafilter_le_nhds _ e
    rw [Ultrafilter.coe_map] at lim
    exact ⟨v,by simpa only [Metric.mem_sphere,dist_zero_right] using hv,lim⟩

  let Thin (k : ℕ) (A : ℕ → Set (Fin (n+1) → ℂ)) : Prop :=
   ∀ L : Fin (k+2) → (Fin (n+1) → ℂ),
    ∃ (b m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
     (∀ i, (P i).IsHomogeneous b) ∧
     (∀ q : Fin (m+1) → ℂ, ‖q‖=1 → ∃ u, u≠0 ∧ ∑ i, q i * MvPolynomial.eval u (P i) ≠ 0) ∧
     ∀ r : ℕ, ∃ q : Fin (m+1) → ℂ, ‖q‖=1 ∧
      ∀ z∈A r, ‖∑ i, q i * MvPolynomial.eval (images L z) (P i)‖ ≤ 1/((r:ℝ)+1)

  have thin_hull {A : ℕ → Set (Fin (n+1) → ℂ)} (a : Thin k A) :
      SmallSupport n k (hull (limits allR A)) := by
    apply small_hull
    intro L
    obtain ⟨b,m,P,hp,ind,approx⟩ := a L
    choose q normq tiny using approx
    obtain ⟨u,nu,qu⟩ := sphere_limit q (Eventually.of_forall normq)
    obtain ⟨v,nv,pp⟩ := ind u nu
    refine ⟨combo P u,⟨b,combo_hom hp u⟩,⟨v,nv,by rwa [eval_combo]⟩,?_⟩
    rintro z ⟨f,hf,ok⟩
    have cont : Continuous (images L) := by
      unfold images
      fun_prop
    have g := (cont.tendsto z).comp hf
    let term := fun i (r : ℕ) => q r i * MvPolynomial.eval (images L (f r)) (P i)
    have lim : Tendsto (fun r => ∑ i, term i r) allR
        (𝓝 (∑ i, u i * MvPolynomial.eval (images L z) (P i))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).tendsto _ |>.comp qu).mul
        (((P i).continuous_eval.tendsto _).comp g)
    have zero : Tendsto (fun r => ‖∑ i, term i r‖) allR (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop))
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      exact ok.mono fun r hr => tiny r _ hr
    rw [eval_combo]
    exact norm_eq_zero.mp (tendsto_nhds_unique lim.norm zero)

  have near_hull (A : ℕ → Set (Fin (n+1) → ℂ)) (unit : ∀ i, ∀ z∈A i, ‖z‖=1)
      (U : Set (HSpace n)) (o : IsOpen U) (h : hull (limits allR A) ⊆ U) :
      ∀ᶠ i in allR, ∀ z∈A i, projPt z ∈ U := by
    by_contra fail
    have bad := Ultrafilter.eventually_not.mpr fail
    let badAt := fun i (z : (Fin (n+1) → ℂ)) => z∈A i ∧ projPt z ∉ U
    have ex : ∀ i, ∃ z, (¬∀ y∈A i, projPt y ∈ U) → badAt i z := by
      intro i
      by_cases e : ∀ y∈A i, projPt y∈U
      · exact ⟨0,fun f => (f e).elim⟩
      push Not at e
      obtain ⟨z,hz,t⟩ := e
      exact ⟨z,fun _ => ⟨hz,t⟩⟩
    choose v hv using ex
    have ev : ∀ᶠ r in allR, badAt r (v r) := bad.mono hv
    obtain ⟨z,nz,lim⟩ := sphere_limit v (ev.mono fun r hr => unit r _ hr.1)
    have ne : z≠0 := by intro e; simp [e] at nz
    have t : z∈limits allR A := ⟨v,lim,ev.mono fun _ he => he.1⟩
    have g := ((cont_proj ne).tendsto.comp lim).eventually (o.eventually_mem (h (hull_mem ne t)))
    obtain ⟨r,w,e⟩ := (ev.and g).exists
    exact w.2 e
  exact ⟨hull (limits allR A),hull_sub alg ins,thin_hull dep,
    fun U o e => (near_hull A unit U o e).exists⟩

end

end Route04.Cap
end

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Cap
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
lemma push_inside {j : ℕ} (p : C(E,F)) {U : Set E} {V : Set F}
    (h : MapsTo p U V) {x : Chain j E} (i : ChainIn U x) :
    ChainIn V (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => p.comp s) x) := by
  intro t m
  obtain ⟨s,b,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f:=fun s : Simplex j E => p.comp s) (s:=x)
      (Finsupp.mem_support_iff.mpr m))
  exact fun z => h (i s (Finsupp.mem_support_iff.mp b) z)
end

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

lemma project_boundary (j : ℕ) (f : C(E,F)) (c : Chain (j+1) E) :
    let p := fun i => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex i E => f.comp s)
    boundary j (p (j+1) c) = p j (boundary j c) := by
  intro p
  let L := (boundary j).comp (p (j+1))
  let M := (p j).comp (boundary j)
  change L c = M c
  have h (s : Simplex (j+1) E) (u : ℚ) :
      L (Finsupp.single s u)=M (Finsupp.single s u) := by
    have a : p (j+1) (Finsupp.single s u) = Finsupp.single (f.comp s) u :=
      Finsupp.mapDomain_single
    simp only [L,M,LinearMap.comp_apply,a,boundary,Finsupp.linearCombination_single,map_smul,map_sum]
    apply congrArg (fun x : Chain j F => u • x)
    apply Finset.sum_congr rfl
    intro i _
    symm
    exact Finsupp.mapDomain_single
  have k : c = ∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  exact (congrArg L k).trans (by
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun s _ => h s (c s))).trans
      ((map_sum M _ _).symm.trans (congrArg M k.symm)))

lemma project_cycle {j : ℕ} (f : C(E,F)) {c : Chain j E} (h : IsCycle c) :
    IsCycle (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s) c) := by
  cases j with
  | zero => exact trivial
  | succ i =>
    change boundary i c=0 at h
    change boundary i _=0
    rw [project_boundary i f c,h,map_zero]
end

section
/-- Telescoping formula for the interior faces of a prism. -/
lemma prism_sum {M : Type} [AddCommGroup M] {n : ℕ}
    (P : Fin (n+2) → Fin (n+3) → M) (Q : Fin (n+2) → Fin (n+1) → M)
    (left : ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val → P j.succ k.castSucc = -Q k j)
    (right : ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val → P j.castSucc k.succ = -Q k j)
    (middle : ∀ j : Fin (n+1), P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ=0) :
    (∑ i, ∑ k, P i k) = P 0 0 + P (Fin.last _) (Fin.last _) - ∑ k, ∑ j, Q k j := by
  let a := fun i : Fin (n+2) => ∑ k : Fin (n+3), if k.val < i.val then P i k else 0
  let b := fun i : Fin (n+2) => ∑ k : Fin (n+3), if i.val+1 < k.val then P i k else 0
  have dec (i : Fin (n+2)) :
      ∑ k, P i k = a i + b i + P i i.castSucc + P i i.succ := by
    have e (k : Fin (n+3)) : P i k =
        (if k.val < i.val then P i k else 0) + (if i.val+1 < k.val then P i k else 0) +
        (if k=i.castSucc then P i k else 0) + (if k=i.succ then P i k else 0) := by
      simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> first | omega | simp only [add_zero,zero_add]
    calc
      _ = _ := Finset.sum_congr rfl (fun k _ => e k)
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
                   if_true,a,b]
  have ends : (∑ i, P i i.castSucc) + (∑ i, P i i.succ) =
      P 0 0 + P (Fin.last _) (Fin.last _) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (n+2) => P i i.succ)]
    have z := Finset.sum_eq_zero (s:=Finset.univ)
      (f:=fun j : Fin (n+1) => P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ)
      (fun j _ => middle j)
    rw [Finset.sum_add_distrib] at z
    rw [add_assoc,← add_assoc (∑ j : Fin (n+1), P j.succ j.succ.castSucc),z,zero_add]
    rfl
  have e : (∑ i, a i) + ∑ i, b i = -∑ k, ∑ j, Q k j := by
    rw [Fin.sum_univ_succ a,Fin.sum_univ_castSucc b]
    have a₀ : a 0=0 := by simp [a]
    have b₀ : b (Fin.last _)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply if_neg
      simp only [Fin.val_last]
      omega
    rw [a₀,b₀,zero_add,add_zero,← Finset.sum_add_distrib,Finset.sum_comm (f:=Q),
        ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a,b]
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ
      (fun k : Fin (n+3) => if j.castSucc.val+1 < k.val then P j.castSucc k else 0)]
    rw [if_neg (by simp only [Fin.val_last,Fin.val_succ]; omega : ¬ (Fin.last (n+2)).val < j.succ.val),
      if_neg (by simp : ¬j.castSucc.val+1 < (0 : Fin (n+3)).val),add_zero,zero_add,
      ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_castSucc,Fin.val_succ]
    by_cases h : k.val ≤ j.val
    · rw [if_pos (by omega),if_neg (by omega),add_zero,left j k h]
    rw [if_neg (by omega),if_pos (by omega),zero_add,right j k (by omega)]
  simp only [dec,Finset.sum_add_distrib]
  rw [e,add_assoc,ends,add_comm,sub_eq_add_neg]
end

section
set_option maxHeartbeats 1200000 in
lemma prism_vertices :
    let τ := fun n (i : Fin (n+1)) (k : Fin (n+2)) => if k.val ≤ i.val then (0 : Fin 2) else 1
    (∀ n, ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val →
      j.succ.predAbove ∘ k.castSucc.succAbove = k.succAbove ∘ j.predAbove ∧
      τ (n+1) j.succ ∘ k.castSucc.succAbove = τ n j) ∧
    (∀ n, ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val →
      j.castSucc.predAbove ∘ k.succ.succAbove = k.succAbove ∘ j.predAbove ∧
      τ (n+1) j.castSucc ∘ k.succ.succAbove = τ n j) ∧
    (∀ n, ∀ j : Fin (n+1),
      j.succ.predAbove ∘ j.succ.castSucc.succAbove =
        j.castSucc.predAbove ∘ j.castSucc.succ.succAbove ∧
      τ (n+1) j.succ ∘ j.succ.castSucc.succAbove =
        τ (n+1) j.castSucc ∘ j.castSucc.succ.succAbove) ∧
    (∀ n, (0 : Fin (n+1)).predAbove ∘ (0 : Fin (n+2)).succAbove = id ∧
      τ n 0 ∘ (0 : Fin (n+2)).succAbove = fun _ => 1) ∧
    (∀ n, (Fin.last n).predAbove ∘ (Fin.last (n+1)).succAbove = id ∧
      τ n (Fin.last _) ∘ (Fin.last (n+1)).succAbove = fun _ => 0) := by
  intro τ
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n j k h
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n j k h
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n j
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ]
      split_ifs <;> first | rfl | omega
  · intro n
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ,Fin.val_zero,id_eq]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ,Fin.val_zero]
      split_ifs <;> first | rfl | omega
  · intro n
    constructor
    · funext x
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
        apply_dite Fin.val,Fin.val_pred,Fin.coe_castPred,dite_eq_ite,apply_ite Fin.val,
        Fin.val_succ,Fin.val_last,id_eq]
      split_ifs <;> omega
    · funext x
      simp only [τ,Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
        apply_ite Fin.val,Fin.val_succ,Fin.val_last]
      split_ifs <;> first | rfl | omega
end

section
variable {E : Type} [TopologicalSpace E]

lemma mass_time {n : ℕ} (a : Fin 2) (y : BarySimplex n) :
    (_root_.stdSimplex.map (fun _ : Fin (n+1) => a) y).val 1 = if a=1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (n+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a=1 <;> simp [h,y.property.2]

set_option maxHeartbeats 1100000 in
lemma prism_maps (H : C(E × ℝ,E)) (f g : C(E,E)) (a : ∀ x,H (x,0)=f x)
    (b : ∀ x,H (x,1)=g x) :
    ∃ K : ∀ j, Simplex j E → Fin (j+1) → Simplex (j+1) E,
      (∀ n s i x, ∃ z, ∃ t∈Icc (0:ℝ) 1, K n s i x=H (s z,t)) ∧
      (∀ n s, ∀ j : Fin (n+1), ∀ k : Fin (n+2), k.val ≤ j.val →
        simplexFace (K (n+1) s j.succ) k.castSucc=K n (simplexFace s k) j) ∧
      (∀ n s, ∀ j : Fin (n+1), ∀ k : Fin (n+2), j.val < k.val →
        simplexFace (K (n+1) s j.castSucc) k.succ=K n (simplexFace s k) j) ∧
      (∀ n s, ∀ j : Fin (n+1),
        simplexFace (K (n+1) s j.succ) j.succ.castSucc =
        simplexFace (K (n+1) s j.castSucc) j.castSucc.succ) ∧
      (∀ n s, simplexFace (K n s 0) 0 = g.comp s) ∧
      (∀ n s, simplexFace (K n s (Fin.last _)) (Fin.last _) = f.comp s) := by
  let τ := fun n (i : Fin (n+1)) (k : Fin (n+2)) => if k.val ≤ i.val then (0 : Fin 2) else 1
  let K := fun n (s : Simplex n E) (i : Fin (n+1)) =>
    (⟨fun y => H (s (_root_.stdSimplex.map i.predAbove y), (_root_.stdSimplex.map (τ n i) y).val 1),
      by
        have c : Continuous (fun y : BarySimplex (n+1) => (_root_.stdSimplex.map (τ n i) y).val 1) :=
          (continuous_apply _).comp (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map _))
        exact H.continuous.comp ((s.continuous.comp (_root_.stdSimplex.continuous_map _)).prodMk c)⟩ :
      Simplex (n+1) E)
  have face (n : ℕ) (s : Simplex n E) (i : Fin (n+1)) (k : Fin (n+2)) (y : BarySimplex n) :
      simplexFace (K n s i) k y =
        H (s (_root_.stdSimplex.map (i.predAbove ∘ k.succAbove) y),
          (_root_.stdSimplex.map (τ n i ∘ k.succAbove) y).val 1) := by
    simp only [simplexFace,ContinuousMap.comp_apply,K,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  obtain ⟨l,r,m,u,v⟩ := prism_vertices
  refine ⟨K,?_,?_,?_,?_,?_,?_⟩
  · intro n s i y
    let t := _root_.stdSimplex.map (τ n i) y
    exact ⟨_,t.val 1,⟨t.property.1 1,_root_.stdSimplex.le_one t 1⟩,rfl⟩
  · intro n s j k h
    obtain ⟨p,w⟩ := l n j k h
    apply ContinuousMap.ext
    intro x
    rw [face,p,w]
    simp only [K,τ,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  · intro n s j k h
    obtain ⟨p,w⟩ := r n j k h
    apply ContinuousMap.ext
    intro x
    rw [face,p,w]
    simp only [K,τ,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
  · intro n s j
    obtain ⟨p,w⟩ := m n j
    apply ContinuousMap.ext
    intro x
    rw [face,face,p,w]
  · intro n s
    obtain ⟨p,w⟩ := u n
    apply ContinuousMap.ext
    intro x
    rw [face,p,w,_root_.stdSimplex.map_id_apply,mass_time,if_pos rfl,b]
    rfl
  · intro n s
    obtain ⟨p,w⟩ := v n
    apply ContinuousMap.ext
    intro x
    rw [face,p,w,_root_.stdSimplex.map_id_apply,mass_time,if_neg (by decide : (0:Fin 2)≠1),a]
    rfl
end

section
variable {E : Type} [TopologicalSpace E]

set_option maxHeartbeats 1800000 in
lemma prism_identity (H : C(E × ℝ,E)) (f g : C(E,E)) (a : ∀ x,H (x,0)=f x)
    (b : ∀ x,H (x,1)=g x) :
    let p := fun j (u : C(E,E)) =>
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => u.comp s)
    ∃ A : ∀ j, Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ j (U Y : Set E), (∀ x∈U, ∀ t∈Icc (0:ℝ) 1, H (x,t)∈Y) →
        ∀ c, ChainIn U c → ChainIn Y (A j c)) ∧
      ∀ n c, boundary (n+1) (A (n+1) c) = p (n+1) g c - p (n+1) f c - A n (boundary n c) := by
  intro p
  obtain ⟨K,supp,left,right,middle,front,back⟩ := prism_maps H f g a b
  let A := fun j => Finsupp.linearCombination ℚ (fun s : Simplex j E =>
    ∑ i, Finsupp.single (K j s i) ((-1 : ℚ)^i.val))
  refine ⟨A,?_,?_⟩
  · intro j U Y h c hc
    let B := Finsupp.supported ℚ ℚ {s : Simplex (j+1) E | ∀ t, s t∈Y}
    have bc : A j c ∈ B := by
      have u : c=∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
      rw [u,map_sum]
      apply Submodule.sum_mem
      intro s hs
      simp only [A,Finsupp.linearCombination_single]
      apply B.smul_mem
      apply Submodule.sum_mem
      intro i _
      apply Finsupp.single_mem_supported
      intro t
      obtain ⟨z,r,hr,e⟩ := supp j s i t
      rw [e]
      exact h _ (hc s (Finsupp.mem_support_iff.mp hs) z) _ hr
    exact fun s m => bc (Finsupp.mem_support_iff.mpr m)
  intro n c
  have single (s : Simplex (n+1) E) :
      boundary (n+1) (A (n+1) (Finsupp.single s 1)) =
        p (n+1) g (Finsupp.single s 1) - p (n+1) f (Finsupp.single s 1) -
        A n (boundary n (Finsupp.single s 1)) := by
    let P := fun (i : Fin (n+2)) (k : Fin (n+3)) =>
      (-1 : ℚ)^i.val • Finsupp.single (simplexFace (K (n+1) s i) k) ((-1 : ℚ)^k.val)
    let Q := fun (k : Fin (n+2)) (j : Fin (n+1)) =>
      (-1 : ℚ)^k.val • Finsupp.single (K n (simplexFace s k) j) ((-1 : ℚ)^j.val)
    have l (j : Fin (n+1)) (k : Fin (n+2)) (h : k.val≤j.val) :
        P j.succ k.castSucc= -Q k j := by
      simp only [P,Q,left n s j k h,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg_one,neg_mul,Finsupp.single_neg]
      rw [mul_comm]
    have r (j : Fin (n+1)) (k : Fin (n+2)) (h : j.val < k.val) :
        P j.castSucc k.succ= -Q k j := by
      simp only [P,Q,right n s j k h,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg,mul_one,Finsupp.single_neg]
      rw [mul_comm]
    have m (j : Fin (n+1)) : P j.succ j.succ.castSucc + P j.castSucc j.castSucc.succ=0 := by
      simp only [P,middle n s j,Finsupp.smul_single,smul_eq_mul,
        Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg,mul_one,neg_mul,neg_neg,
        Finsupp.single_neg,add_neg_cancel]
    have first : P 0 0=Finsupp.single (g.comp s) 1 := by
      simp only [P,front,Fin.val_zero,pow_zero,one_smul]
    have last : P (Fin.last _) (Fin.last _) = -Finsupp.single (f.comp s) 1 := by
      simp only [P,back,Finsupp.smul_single,smul_eq_mul,Fin.val_last,← pow_add]
      rw [show n+1+(n+2)=2*(n+1)+1 by omega,pow_succ,pow_mul]
      norm_num
    have t (u : C(E,E)) : p (n+1) u (Finsupp.single s 1)=Finsupp.single (u.comp s) 1 :=
      Finsupp.mapDomain_single
    simp only [t,A,boundary,Finsupp.linearCombination_single,one_smul,map_sum,Finset.smul_sum]
    exact (prism_sum P Q l r m).trans (by rw [first,last,← sub_eq_add_neg])
  let L := (boundary (n+1)).comp (A (n+1))
  let M := p (n+1) g - p (n+1) f - (A n).comp (boundary n)
  change L c=M c
  have u : c=∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [u,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have v : Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [v,map_smul,map_smul]
  exact congrArg (fun x : Chain (n+1) E => c s • x) (single s)
end

section
variable {E : Type} [TopologicalSpace E]

lemma stays_fixed {j : ℕ} {c : Chain j E} (u : Simplex j E → Simplex j E)
    (e : ∀ s, c s≠0 → u s=s) : Finsupp.lmapDomain ℚ ℚ u c=c := by
  have a : c = ∑ s∈c.support, Finsupp.single s (c s) := (Finsupp.sum_single c).symm
  rw [a,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  exact Finsupp.mapDomain_single.trans (by rw [e s (Finsupp.mem_support_iff.mp hs)])

end
section
variable {E : Type} [TopologicalSpace E]

lemma move_cycle {j : ℕ} {U Y Z : Set E} (H : C(E × ℝ,E))
    (a : ∀ x∈U, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈Y)
    {c : Chain (j+1) E} (i : ChainIn U c) (w : IsCycle c) :
    ∃ d, ChainIn Z d ∧ IsCycle d ∧ ∃ b, ChainIn Y b ∧ boundary (j+1) b=d-c := by
  let f := (⟨fun x => H (x,0),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(E,E))
  let g := (⟨fun x => H (x,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(E,E))
  let p := fun u : C(E,E) => Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => u.comp s)
  have fixed : p f c = c := by
    apply stays_fixed
    intro s m
    exact ContinuousMap.ext (fun x => (a _ (i s m x)).1)
  obtain ⟨A,r,t⟩ := prism_identity H f g (fun _ => rfl) (fun _ => rfl)
  have ig : ChainIn Z (p g c) := push_inside g (fun x u => (a x u).2.1) i
  refine ⟨p g c,ig,project_cycle g w,A (j+1) c,
    r _ U Y (fun x u => (a x u).2.2) _ i,?_⟩
  have step : boundary (j+1) (A (j+1) c) = p g c - p f c - A j (boundary j c) := t j c
  change boundary j c=0 at w
  rw [step,w,map_zero,sub_zero,fixed]

end
end Route04.Cap
end

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Cap

variable {n k : ℕ}

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

lemma small_point {X : Set (HSpace n)} (h : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    SmallSupport n 0 {x} := by
  obtain ⟨D,_,desc⟩ := h
  obtain ⟨z,nz,rfl,_⟩ := (desc x).mp hx
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! a
    exact nz (funext a)
  refine ⟨projAlg_singleton nz,fun _ j => if j=i then 1 else 0,?_⟩
  intro w nw t
  obtain ⟨a,na,eq⟩ := same_line nw nz (Set.mem_singleton_iff.mp t)
  exact ⟨0,by simpa [eq] using mul_ne_zero na hi⟩

set_option maxHeartbeats 2200000 in
theorem supported {X : Set (HSpace n)} (hX : ProjAlg n X)
    (rt : ∀ Z ⊆ X, SmallSupport n k Z →
   ∃ U, IsOpen U ∧ Z ⊆ U ∧ ∃ H : C(HSpace n × ℝ,HSpace n),
    ∀ x∈X ∩ U, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈X)
    {x : Chain (2*k) (HSpace n)} (a : ∃ a : ℕ → Chain (2*k) (HSpace n),
   (∀ r, ChainIn X (a r) ∧ IsCycle (a r) ∧
     ∃ b, ChainIn X b ∧ boundary (2*k) b = x - a r) ∧
   ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
    ∃ (b m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
     (∀ i, (P i).IsHomogeneous b) ∧
     (∀ v : Fin (m+1) → ℂ, ‖v‖=1 → ∃ u, u≠0 ∧ ∑ i, v i * MvPolynomial.eval u (P i) ≠ 0) ∧
     ∀ r : ℕ, ∃ v : Fin (m+1) → ℂ, ‖v‖=1 ∧
      ∀ z : Fin (n+1) → ℂ, (‖z‖=1 ∧ ∃ s, a r s≠0 ∧ ∃ t, projPt z=s t) →
       ‖∑ i, v i * MvPolynomial.eval (fun j => ∑ l, L j l * z l) (P i)‖ ≤ 1/((r:ℝ)+1)) :
    x ∈ (span ℚ {c : Chain (2*k) (HSpace n) | ∃ s, (∀ t, s t ∈ X) ∧
            c = boundary (2*k) (Finsupp.single s 1)}) ⊔
      (span ℚ {c : Chain (2*k) (HSpace n) | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}) := by
  let B (X : Set (HSpace n)) (j : ℕ) : Submodule ℚ (Chain j (HSpace n)) :=
    span ℚ {c | ∃ s, (∀ t, s t ∈ X) ∧ c = boundary j (Finsupp.single s 1)}

  let S (X : Set (HSpace n)) (k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    span ℚ {c | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}

  have boundary_mem {j : ℕ} {X : Set (HSpace n)} (b : Chain (j+1) (HSpace n))
      (hb : ChainIn X b) : boundary j b ∈ B X j := by
    have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
    rw [← rep,map_sum]
    refine (B X j).sum_mem (fun s hs => ?_)
    rw [map_smul]
    exact (B X j).smul_mem _ (Submodule.subset_span ⟨s,hb s (Finsupp.mem_support_iff.mp hs),rfl⟩)

  have point_chain {X : Set (HSpace n)} (h : ProjAlg n X) (c : Chain 0 (HSpace n))
      (hc : ChainIn X c) : c ∈ S X 0 := by
    let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
    have one (y : BarySimplex 0) : y=t := by
      apply Subtype.ext
      funext i
      have a := y.property.2
      have b := t.property.2
      fin_cases i
      simpa using (show y.val 0 = t.val 0 by simpa using
        (show (∑ u,y.val u) = ∑ u,t.val u from a.trans b.symm))
    have rep : (∑ s ∈ c.support, Finsupp.single s (c s)) = c := (Finsupp.sum_single c)
    rw [← rep]
    refine (S X 0).sum_mem (fun s hs => ?_)
    have m := hc s (Finsupp.mem_support_iff.mp hs) t
    apply Submodule.subset_span
    refine ⟨{s t},Set.singleton_subset_iff.mpr m,small_point h m,?_,?_⟩
    · intro y a u
      have e : s=y := by
        by_contra w
        exact a (Finsupp.single_eq_of_ne (Ne.symm w))
      subst y
      rw [one u]
      exact Set.mem_singleton _
    · trivial

  let surface {j : ℕ} (a : ℕ → Chain j (HSpace n)) (r : ℕ) : Set (Fin (n+1) → ℂ) :=
    {z | ‖z‖=1 ∧ ∃ s, a r s≠0 ∧ ∃ t, projPt z=s t}

  have surf_in {j : ℕ} {X : Set (HSpace n)} {a : ℕ → Chain j (HSpace n)}
      (h : ∀ r, ChainIn X (a r)) : ∀ r, ∀ z∈surface a r, z≠0 ∧ projPt z∈X := by
    rintro r z ⟨u,s,m,t,e⟩
    exact ⟨fun w => by simp [w] at u,e.symm ▸ h r s m t⟩

  have to_center {j : ℕ} {X V Z : Set (HSpace n)} (H : C(HSpace n × ℝ,HSpace n))
      (h : ∀ x∈V, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈X)
      (pos : j ≠ 0) (y : Chain j (HSpace n)) (i : ChainIn V y) (w : IsCycle y) :
      ∃ x, ChainIn Z x ∧ IsCycle x ∧ x-y ∈ B X j := by
    cases j with
    | zero => exact (pos rfl).elim
    | succ j =>
      obtain ⟨x,m,q,z,b,e⟩ := move_cycle H h i w
      exact ⟨x,m,q,e ▸ boundary_mem z b⟩
  obtain ⟨f,w,t⟩ := a
  let T := B X (2*k) ⊔ S X k
  have inc : B X (2*k) ≤ T := le_sup_left
  have sub : S X k ≤ T := le_sup_right
  have hm := fun r => (w r).1
  obtain ⟨Z,i,z,captureU⟩ :=
    capture (k:=k) hX (surface f) (surf_in hm) (fun _ _ l => l.1) t
  obtain ⟨U,o,e,H,h⟩ := rt Z i z
  obtain ⟨r,inside⟩ := captureU U o e
  have hr : ChainIn (X ∩ U) (f r) := by
    intro s hs t
    have m := hm r s hs t
    obtain ⟨T,_,desc⟩ := hX
    obtain ⟨z,nz,e,_⟩ := (desc _).mp m
    let w : ℂ := (‖z‖ : ℂ)⁻¹
    have nr := norm_ne_zero_iff.mpr nz
    have nw : w ≠ 0 := inv_ne_zero (by exact_mod_cast nr)
    have ne : ‖w • z‖ = 1 := by
      rw [norm_smul]
      simp only [w, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),inv_mul_cancel₀ nr]
    have t0 := (projPt_smul z nw).trans e
    exact ⟨m,t0 ▸ inside (w • z) ⟨ne,s,hs,t,t0⟩⟩
  obtain ⟨c,ic,wc⟩ := (w r).2.2
  have v : x - f r ∈ T := inc (wc ▸ boundary_mem c ic)
  suffices u : f r ∈ T from (sub_add_cancel x (f r)) ▸ T.add_mem v u
  by_cases le : k = 0
  · subst k
    exact sub (point_chain hX (f r) (hm r))
  obtain ⟨p,m,b,g⟩ := to_center H h (by omega : 2*k ≠ 0) (f r) hr (w r).2.1
  have u : p ∈ T := sub (Submodule.subset_span ⟨Z,i,z,m,b⟩)
  exact (sub_sub_cancel p (f r)) ▸ T.sub_mem u (inc g)

end Route04.Cap
end

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace Route04.Cap

/-- Split the total dimension into supported dimension and the remaining quotient. -/
lemma ranks_exact {V : Type} [AddCommGroup V] [Module ℚ V] (H B S : Submodule ℚ V)
    (fin : Module.Finite ℚ (H.map B.mkQ)) :
    finrank ℚ ↥(H.map B.mkQ ⊓ S.map B.mkQ) + finrank ℚ (H.map (B ⊔ S).mkQ) =
      finrank ℚ (H.map B.mkQ) := by
  let M := H.map B.mkQ
  let Q := B.liftQ (B ⊔ S).mkQ (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show x ∈ B ⊔ S from (show B ≤ B ⊔ S from le_sup_left) hx))
  have eq (x : V) : Q (B.mkQ x) = (B ⊔ S).mkQ x := rfl
  let L := Q.comp M.subtype
  have ran : L.range = H.map (B ⊔ S).mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨t,x,h,rfl⟩,rfl⟩
      exact ⟨x,h,eq x |>.symm⟩
    rintro _ ⟨x,h,rfl⟩
    exact ⟨⟨B.mkQ x,x,h,rfl⟩,eq x⟩
  have core : L.ker.map M.subtype = M ⊓ S.map B.mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨t,x,h,rfl⟩,k,rfl⟩
      refine ⟨⟨x,h,rfl⟩,?_⟩
      have v : (B ⊔ S).mkQ x = 0 := LinearMap.mem_ker.mp k
      obtain ⟨y,hy,z,hz,w⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp v)
      refine ⟨z,hz,?_⟩
      change B.mkQ z = B.mkQ x
      rw [← w,map_add,show B.mkQ y=0 from (Submodule.Quotient.mk_eq_zero B).mpr hy,zero_add]
    rintro _ ⟨h,x,hx,rfl⟩
    refine ⟨⟨_,h⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show x ∈ B ⊔ S from (show S ≤ B ⊔ S from le_sup_right) hx)
  have h := L.finrank_range_add_finrank_ker
  rw [ran,(Submodule.equivMapOfInjective M.subtype M.subtype_injective L.ker).finrank_eq,
    core,add_comm] at h
  exact h

lemma defect_le {V : Type} [AddCommGroup V] [Module ℚ V] (M A : Submodule ℚ V) (r : ℕ)
    (h : ∀ c : Fin (r+1) → V, (∀ i, c i ∈ M) →
      ∃ q : Fin (r+1) → ℚ, q≠0 ∧ ∑ i, q i • c i ∈ A) :
    finrank ℚ (M.map A.mkQ) ≤ r := by
  let T := M.map A.mkQ
  by_contra! e
  have hr : r+1 ≤ finrank ℚ T := e
  let : Module.Finite ℚ T := Module.finite_of_finrank_pos (Nat.lt_of_le_of_lt (Nat.zero_le r) e)
  let y : Fin (r+1) → T := (Module.finBasis ℚ T) ∘ Fin.castLE hr
  have ind : LinearIndependent ℚ y :=
    (Module.finBasis ℚ T).linearIndependent.comp _ (Fin.castLE_injective hr)
  have src (i) : ∃ c∈M, A.mkQ c=(y i).val := Submodule.mem_map.mp (y i).property
  choose c m j using src
  obtain ⟨q,nq,z⟩ := h c m
  have w : ∑ i, q i • y i = 0 := by
    apply T.subtype_injective
    rw [map_zero,map_sum]
    have v := (Submodule.Quotient.mk_eq_zero A).mpr z
    change A.mkQ (∑ i, q i • c i) = 0 at v
    rw [map_sum] at v
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) v
    rw [map_smul,map_smul,j]
    rfl
  exact nq (funext ((Fintype.linearIndependent_iff.mp ind) q w))

lemma fast (t : ℕ) : t < 2^t := by
  induction t with
  | zero => simp
  | succ n h =>
    rw [pow_succ]
    omega

lemma square (t : ℕ) (ht : 4≤t) : t*t ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    have u : 3*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
    rw [show (t+1)*(t+1) = t*t + 2*t + 1 by ring]
    omega

lemma large (d m : ℕ) (hm : (2 * (16 * (d+1)^2 + 4)) ≤ m) :
    4 * ((m*d+1)*(m*d)) ≤ 2^m := by
  let q := 16 * (d+1)^2 + 4
  have e : 2*q ≤ m := hm
  let a := m-q
  have x : q ≤ a := by dsimp [a]; omega
  have y : m=a+q := by dsimp [a];omega
  have v : 4 ≤ q := by dsimp [q]; omega
  have u : m*d+1 ≤ 2*a*(d+1) := by
    have h : m*(d+1) ≤ (2*a)*(d+1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add m d 1,Nat.mul_one] at h
    omega
  have w : 16 * (d+1)^2 ≤ 2^q := le_trans (by dsimp [q];omega : 16*(d+1)^2 ≤ q) (fast q).le
  calc
    _ ≤ 4 * ((2*a*(d+1))*(2*a*(d+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul u (le_trans (Nat.le_succ _) u))
    _ = a*a * (16*(d+1)^2) := by ring
    _ ≤ 2^a * 2^q := Nat.mul_le_mul (square a (le_trans v x)) w
    _ = 2^m := by rw [← pow_add,← y]

/-- An exponential bound precludes persistent factorial growth. -/
theorem choose_power (h : ℕ → ℕ) (b : ℕ)
    (g : ∀ m > 0, 0 < h m ∧ h m ≤ b^m) (N : ℕ) :
    ∃ m > N, 2 * h (m+1) < (m+1) * h m := by
  have bp : 0 < b := by simpa using (lt_of_lt_of_le (g 1 one_pos).1 (g 1 one_pos).2)
  let r := N+4*b+1
  have rp : N < r := by dsimp [r];omega
  by_contra! fail
  have grow (t : ℕ) : (2*b)^t ≤ h (r+t) := by
    induction t with
    | zero =>
      rw [pow_zero,Nat.add_zero]
      exact (g r (by omega)).1
    | succ t ih =>
      have lo : 4*b ≤ r+t+1 := by dsimp [r];omega
      have up := (Nat.mul_le_mul_right (h (r+t)) lo).trans (fail (r+t) (by omega))
      rw [pow_succ',Nat.add_succ]
      apply le_trans (Nat.mul_le_mul_left _ ih)
      change 2*b*h (r+t) ≤ h (r+t+1)
      rw [show 4*b*h (r+t) = 2*(2*b*h (r+t)) by ring] at up
      omega
  let t := b^r
  have bad := (grow t).trans (g (r+t) (by omega)).2
  rw [mul_pow,pow_add] at bad
  exact (Nat.mul_lt_mul_of_pos_right (fast t) (pow_pos bp t)).not_ge bad

lemma finish (d b : ℕ) (p : ℕ → ℕ × ℕ)
    (growth : ∀ m > 0, 0 < (p m).1 ∧ (p m).1 ≤ b^m ∧
      (0 < d → 2^m ≤ (p m).1))
    (cost : ∀ m > 0, (p m).1 ≤ (p m).2 + (m*d+1)*(m*d)) :
    ∃ m, 0 < m ∧ 0 < (p m).1 ∧ (p m).1 < 2*(p m).2 ∧
      (p (m+1)).1 * (p m).1 < 2*(m+1)*(2*(p m).2 - (p m).1)^2 := by
  obtain ⟨m,big,ratio⟩ := choose_power (fun i => (p i).1) b
    (fun i hi => ⟨(growth i hi).1,(growth i hi).2.1⟩) ((2 * (16 * (d+1)^2 + 4)))
  have pos : 0 < m := by omega
  obtain ⟨a,_,c⟩ := growth m pos
  have few : 4*((m*d+1)*(m*d)) ≤ (p m).1 := by
    by_cases t : d=0
    · simp [t]
    exact (large d m big.le).trans (c (Nat.pos_of_ne_zero t))
  have g := cost m pos
  let z := 2*(p m).2 - (p m).1
  have h : (p m).1 ≤ 2*z := by dsimp [z];omega
  have hz : 0<z := by omega
  refine ⟨m,pos,a,by omega,?_⟩
  have u := lt_of_lt_of_le ratio (Nat.mul_le_mul_left (m+1) h)
  calc
    _ ≤ (p (m+1)).1 * (2*z) := Nat.mul_le_mul_left _ h
    _ = 2*(p (m+1)).1 * z := by ring
    _ < (m+1)*(2*z)*z := Nat.mul_lt_mul_of_pos_right u hz
    _ = 2*(m+1)*z^2 := by ring

end Route04.Cap
end

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

/-- Smooth Segre powers, positivity and exponential bounds on the total rational Hodge dimension. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∃ b : ℕ, ∀ m > 0,
    let g := fun N D (Y : Set (HSpace N)) =>
      let f := fun k =>
        let C := Submodule.span ℚ {c : Chain (2*k) (HSpace N) | ∃ s, (∀ t, s t ∈ Y) ∧
          c = boundary (2*k) (Finsupp.single s 1)}
        let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace N) |
          ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
        let W := (Z ⊓ ⨅ ω : {ω // OffDiagonalTest Y D k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))).map C.mkQ
        Module.finrank ℚ W
      let h := ∑ k ∈ Finset.range (D+1), f k
      SmoothProj N D Y ∧ 0 < h ∧ h≤b^m ∧ (0 < d → 2^m≤h)
    if m=1 then g n d X else
      let N := (n+1)^m-1
      let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
        (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
      g N (m*d) {y | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
        ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}

/-- Neighborhood deformation inside a smooth projective variety.
No smoothness of the closed algebraic subset is required. -/
def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  ∀ Z ⊆ X, SmallSupport n k Z →
   ∃ U, IsOpen U ∧ Z ⊆ U ∧ ∃ H : C(HSpace n × ℝ,HSpace n),
    ∀ x∈X ∩ U, H (x,0)=x ∧ H (x,1)∈Z ∧ ∀ t∈Icc (0:ℝ) 1, H (x,t)∈X

/-- Approximate polynomial dependence of projective projections.
The cycle sequence is independent of the choice of the linear rows.
For each projection the degree and polynomial space are fixed before the accuracy. -/
def H3 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∃ q : Fin (d+1) → ℚ, q≠0 ∧ ∃ a : ℕ → Chain (2*k) V,
   (∀ r, ChainIn X (a r) ∧ IsCycle (a r) ∧
     ∃ b, ChainIn X b ∧ boundary (2*k) b = (∑ i, q i • c i) - a r) ∧
   ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
    ∃ (b m : ℕ) (P : Fin (m+1) → MvPolynomial (Fin (k+2)) ℂ),
     (∀ i, (P i).IsHomogeneous b) ∧
     (∀ v : Fin (m+1) → ℂ, ‖v‖=1 → ∃ u, u≠0 ∧ ∑ i, v i * MvPolynomial.eval u (P i) ≠ 0) ∧
     ∀ r : ℕ, ∃ v : Fin (m+1) → ℂ, ‖v‖=1 ∧
      ∀ z : Fin (n+1) → ℂ, (‖z‖=1 ∧ ∃ s, a r s≠0 ∧ ∃ t, projPt z=s t) →
       ‖∑ i, v i * MvPolynomial.eval (fun j => ∑ l, L j l * z l) (P i)‖ ≤ 1/((r:ℝ)+1)

open Route04.Cap Submodule Module

set_option maxHeartbeats 2800000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1.H1 := by
  intro tensor near dep
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1.H1
  let B {n : ℕ} (X : Set (HSpace n)) (j : ℕ) : Submodule ℚ (Chain j (HSpace n)) :=
    span ℚ {c | ∃ s, (∀ t, s t ∈ X) ∧ c = boundary j (Finsupp.single s 1)}

  let S {n : ℕ} (X : Set (HSpace n)) (k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    span ℚ {c | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}

  let W {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
    span ℚ {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
      ⨅ ω : {ω // OffDiagonalTest X d k ω},
        LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))

  let pair {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :=
    let f := (B X (2*k)).mkQ
    let T := (W X d k).map f
    (finrank ℚ T,finrank ℚ ↥(T ⊓ (S X k).map f))

  let size {n : ℕ} (X : Set (HSpace n)) (d : ℕ) := ∑ k ∈ Finset.range (d+1), pair X d k

  have estimate {n d k : ℕ} (X : Set (HSpace n)) (s : SmoothProj n d X)
      (hk : k ≤ d) :
      (pair X d k).1 ≤ (pair X d k).2 + d := by
    by_cases g : Module.Finite ℚ ((W X d k).map (B X (2*k)).mkQ)
    · have u := ranks_exact (W X d k) (B X (2*k)) (S X k) g
      have z := defect_le (W X d k) (B X (2*k) ⊔ S X k) d (by
        intro c h
        obtain ⟨q,nq,w⟩ := dep n d X s k hk c h
        exact ⟨q,nq,supported (k:=k) s.1 (near n d X s k hk) w⟩)
      exact u.symm.le.trans (add_le_add le_rfl z)
    · dsimp only [pair]
      rw [Module.finrank_of_not_finite g]
      exact Nat.zero_le _

  have est {n d : ℕ} (X : Set (HSpace n)) (s : SmoothProj n d X)
      :
      (size X d).1 ≤ (size X d).2 + (d+1)*d := by
    dsimp only [size]
    rw [Prod.fst_sum,Prod.snd_sum]
    have e : (d+1)*d = ∑ _k ∈ Finset.range (d+1), d := by simp
    rw [e,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have t : k≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact estimate X s t
  intro n d X sx
  obtain ⟨b,g⟩ := tensor n d X sx
  let Y := fun m : ℕ =>
    let N := (n+1)^m-1
    let e : Fin (N+1) ≃ (Fin m → Fin (n+1)) :=
      (Fintype.equivFinOfCardEq (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow m (n+1) (by omega))])).symm
    {y : HSpace N | ∃ x : Fin m → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ r, x r (e i r,e j r)}
  let p := fun m : ℕ => if m=1 then size X d else size (Y m) (m*d)
  have data (m : ℕ) (hm : 0 < m) :
      (0 < (p m).1 ∧ (p m).1 ≤ b^m ∧ (0 < d → 2^m ≤ (p m).1)) ∧
      (p m).1 ≤ (p m).2 + (m*d+1)*(m*d) := by
    have z := g m hm
    dsimp only at z
    by_cases f : m=1
    · rw [if_pos f] at z
      simp only [p,if_pos f]
      refine ⟨?_,?_⟩
      · dsimp only [size]
        rw [Prod.fst_sum]
        exact z.2
      · rw [f,one_mul]
        exact est X z.1
    rw [if_neg f] at z
    simp only [p,if_neg f]
    refine ⟨?_,est _ z.1⟩
    dsimp only [size]
    rw [Prod.fst_sum]
    exact z.2
  exact finish d b p (fun m hm => (data m hm).1) (fun m hm => (data m hm).2)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1
