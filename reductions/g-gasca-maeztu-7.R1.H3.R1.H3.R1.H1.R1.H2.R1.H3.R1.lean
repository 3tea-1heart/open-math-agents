import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Finite centres and the support of the exterior graphs

Each of the twelve targets has a permutation meeting every graph except
its own. A target in the first group cannot share a cell with another
permutation unless that cell hits a first-group graph.

To see this, use the slope and intercept as coordinates in the parameter
plane. The two groups lie on two lines, with no marked point on both.
Remove the shared cell from each permutation and subtract the products
of the six remaining cell forms. The identical row sets cancel the terms
of degree six. The identical column sets give a factor of the slope, so
the quotient has degree at most four. It is nonzero at the first target.

If the cell misses the whole first group and the second omission is
outside that group, the quartic has five zeros on the first line. If
both omissions are in the first group, it has four zeros there and at
least five on the second line. In either case it vanishes at the first
target, a contradiction.

A first-group graph hit by a shared cell cannot also be hit by a
second shared cell of the same pair. Thus k shared cells exclude
k different omissions in the first group. At most 6 − k of the
six first-group permutations contain all k cells.

Consequently each exterior graph has at least two cells used by each
group. If the whole grid offers it only two cells, each must hit graphs
of both groups. Separate this case from the case where all ten exterior
graphs have at least three cells.

The original degree-seven statement was adapted by @thatoneguy006.
The polynomial restriction lemmas adapt @drdedge's #354602 (Apache-2.0).
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
open Finset MvPolynomial OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section


/- A line with more zeros than the degree divides a bivariate polynomial.
The restriction bound and substitution argument adapt the corresponding
lemmas from proofs/g-gasca-maeztu-7.R1.H2.lean by @drdedge, #354602. -/

theorem lower_degree {L f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (line : L.totalDegree = 1) (dvd : L ∣ f) (bound : f.totalDegree ≤ d + 1) :
    ∃ g, f = L * g ∧ g.totalDegree ≤ d := by
  obtain ⟨g,rfl⟩ := dvd
  refine ⟨g,rfl,?_⟩
  by_cases z : g = 0
  · simp [z]
  have ln : L ≠ 0 := by intro e; simp [e] at line
  rw [totalDegree_mul_of_isDomain ln z,line] at bound
  omega

theorem substitution {L : MvPolynomial (Fin 2) ℝ}
    (g : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
    (gen : ∀ i, L ∣ X i - g (X i)) (p : MvPolynomial (Fin 2) ℝ) :
    L ∣ p - g p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show g (C a) = C a from g.commutes a, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,show p * X i - g p * g (X i) = (p-g p)*X i + g p*(X i-g (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (gen i) _)

theorem divide_on {ι : Type} {S : Finset ι} {u v : ι → ℝ}
    (inj : Set.InjOn u ↑S) {m b : ℝ}
    (line : ∀ y ∈ S, v y = m*u y + b) {d : ℕ} (size : d < S.card)
    {f : MvPolynomial (Fin 2) ℝ} (deg : f.totalDegree ≤ d)
    (zero : ∀ y ∈ S, aeval ![u y,v y] f = (0 : ℝ)) :
    X 1 - (C m * X 0 + C b) ∣ f := by
  let x : Fin 2 → Polynomial ℝ := ![Polynomial.X, Polynomial.C m * Polynomial.X + Polynomial.C b]
  have dx (i : Fin 2) : (x i).natDegree ≤ 1 := by
    fin_cases i
    · exact le_of_eq Polynomial.natDegree_X
    · change (Polynomial.C m * Polynomial.X + Polynomial.C b).natDegree ≤ 1
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  have small : (aeval x f).natDegree ≤ d := by
    rw [f.as_sum,map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [aeval_monomial]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.algebraMap_apply,Polynomial.natDegree_C,zero_add]
    unfold Finsupp.prod
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine le_trans ?_ ((le_totalDegree hi).trans deg)
    apply sum_le_sum
    intro j _
    simpa using Polynomial.natDegree_pow_le_of_le (i j) (dx j)
  have van : aeval x f = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun y : ↥S => u y.val) (fun i j e => Subtype.ext (inj i.2 j.2 e))
    · intro y
      have h : (Polynomial.aeval (u y.val)).comp (aeval x) =
          (aeval ![u y.val,v y.val] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ) := by
        apply MvPolynomial.algHom_ext
        intro j
        fin_cases j <;> simp [x,line y.val y.property]
      have a := DFunLike.congr_fun h f
      rw [AlgHom.comp_apply,zero _ y.property] at a
      simpa [Polynomial.aeval_def,Polynomial.eval₂_at_apply] using a
    · rw [Fintype.card_coe]
      exact small.trans_lt size
  let g : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    (Polynomial.aeval (R := ℝ) (X 0 : MvPolynomial (Fin 2) ℝ)).comp (aeval x)
  have diff := substitution (L := X 1 - (C m * X 0 + C b)) g (by
    intro i
    fin_cases i <;> simp [g,x,algebraMap_eq]) f
  have z : g f = 0 := by simp only [g, AlgHom.comp_apply,van,map_zero]
  rwa [z,sub_zero] at diff

theorem lineDegree (m b : ℝ) :
    (X 1 - (C m * X 0 + C b) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := by
  have h : (X 1 - (C m * X 0 + C b) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))))
  by_contra ne
  have e := (totalDegree_eq_zero_iff_eq_C (p :=
    (X 1 - (C m * X 0 + C b) : MvPolynomial (Fin 2) ℝ))).mp (by omega)
  have a := congrArg (aeval ![(0:ℝ),b]) e
  have c := congrArg (aeval ![(0:ℝ),b+1]) e
  simp at a c
  linarith


/-- Cancelling the highest degree terms saves one degree. -/
theorem diff_deg {ι : Type} [DecidableEq ι] (S : Finset ι)
    (p q : ι → MvPolynomial (Fin 2) ℝ)
    (dp : ∀ i, (p i).totalDegree ≤ 1)
    (dq : ∀ i, (q i).totalDegree ≤ 1)
    (lo : ∀ i, (p i - q i).totalDegree = 0) :
    ((∏ i ∈ S, p i) - ∏ i ∈ S, q i).totalDegree ≤ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    by_cases e : S = ∅
    · simp [e,lo]
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha, Nat.add_sub_cancel]
    rw [show p a * (∏ i ∈ S, p i) - q a * (∏ i ∈ S, q i) =
         p a * ((∏ i ∈ S, p i) - ∏ i ∈ S, q i) +
         (p a - q a) * (∏ i ∈ S, q i) by ring]
    refine (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add (dp a) ih).trans (by omega))
    · refine (totalDegree_mul ..).trans ?_
      rw [lo,zero_add]
      refine (totalDegree_finsetProd ..).trans ?_
      simpa using sum_le_sum (s := S) (fun i _ => dq i)


/-- On the same six rows and columns, the difference of the products
is the slope variable times a quartic. -/
theorem diff_poly {ι : Type} [DecidableEq ι] (S : Finset ι)
    (size : S.card = 6) (s f g : ι → ℝ)
    (fi : Set.InjOn f ↑S) (gi : Set.InjOn g ↑S) (perm : S.image f = S.image g) :
    ∃ R : MvPolynomial (Fin 2) ℝ, R.totalDegree ≤ 4 ∧ ∀ u v : ℝ,
      (∏ p ∈ S, (u * s p + v - f p)) - (∏ p ∈ S, (u * s p + v - g p)) =
        u * aeval ![u,v] R := by
  let F (k : ι → ℝ) (p : ι) : MvPolynomial (Fin 2) ℝ := X 0 * C (s p) + X 1 - C (k p)
  have low (k : ι → ℝ) (p : ι) : (F k p).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans
      (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))) (by simp))
  let P := (∏ p ∈ S, F f p) - ∏ p ∈ S, F g p
  have small : P.totalDegree ≤ 5 := by
    apply (diff_deg S _ _ (low f) (low g) ?_).trans (by omega)
    intro i
    rw [show F f i - F g i = C (g i - f i) by unfold F; rw [map_sub]; ring]
    simp only [totalDegree_C]
  let π : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := aeval ![0,X 1]
  have z : π P = 0 := by
    have proj (k : ι → ℝ) (hk : Set.InjOn k ↑S) :
        π (∏ p ∈ S, F k p) = ∏ z ∈ S.image k, (X 1 - C z : MvPolynomial (Fin 2) ℝ) := by
      rw [map_prod,prod_image hk]
      apply prod_congr rfl
      intro p _
      simp [π,F,algebraMap_eq]
    unfold P
    rw [map_sub,proj _ fi,proj _ gi,perm,sub_self]
  have dv := substitution (L := X 0) π (by intro i; fin_cases i <;> simp [π]) P
  rw [z,sub_zero] at dv
  obtain ⟨R,r,deg⟩ := lower_degree (d := 4) (totalDegree_X _) dv small
  refine ⟨R,deg,fun u v => ?_⟩
  have e := congrArg (aeval ![u,v]) r
  simpa [P,F] using e


/-- Erasing a common cell of two permutations leaves a common column set. -/
theorem erase_perm {ι : Type} [DecidableEq ι] {A : Finset ι} {f g : ι → ℝ}
    (fi : Set.InjOn f ↑A) (gi : Set.InjOn g ↑A) (perm : A.image f = A.image g)
    {p : ι} (hp : p ∈ A) (same : f p = g p) :
    (A.erase p).image f = (A.erase p).image g := by
  have e (k : ι → ℝ) (ki : Set.InjOn k ↑A) :
      (A.erase p).image k = (A.image k).erase (k p) := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨n,t⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun e => n (ki t hp e),mem_image_of_mem k t⟩
    intro h
    obtain ⟨n,t⟩ := mem_erase.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    exact mem_image_of_mem k (mem_erase.mpr ⟨fun e => n (congrArg k e),hx⟩)
  rw [e f fi,e g gi,perm,same]

theorem vanish_on_line {ι : Type} {u v : ι → ℝ} {S : Finset ι}
    {m b : ℝ} {d : ℕ} {R : MvPolynomial (Fin 2) ℝ}
    (inj : Set.InjOn u ↑S) (line : ∀ y ∈ S, v y = m*u y + b)
    (deg : R.totalDegree ≤ d) (size : d < S.card)
    (zero : ∀ y ∈ S, aeval ![u y,v y] R = (0 : ℝ))
    {x : ι} (on : v x = m*u x + b) :
    aeval ![u x,v x] R = (0 : ℝ) := by
  obtain ⟨q,e⟩ := divide_on inj line size deg zero
  rw [e,map_mul]
  simp [on]


set_option maxHeartbeats 1200000 in
/-- If two omissions are different and the first target is in c, a shared
cell must hit c. It hits a graph that no other shared cell hits.
Otherwise the quartic vanishes at five c-points, or at four c-points
and at least five d-points. -/
theorem shared_unique {ι : Type} [DecidableEq ι]
    {A c d : Finset ι} {s f g u v : ι → ℝ}
    (ca : A.card = 7) (cc : c.card = 6) (cd : d.card = 6)
    (se : Disjoint c d)
    (nz : ∀ y ∈ c ∪ d, u y ≠ 0)
    (inj : Set.InjOn (fun y => (u y,v y)) ↑(c ∪ d))
    {r w R W : ℝ}
    (lc : ∀ y ∈ c, w = u y*r + v y)
    (ld : ∀ y ∈ c ∪ d, y ∈ d ↔ W = u y*R + v y)
    {x y : ι} (xc : x ∈ c) (ne : x ≠ y)
    (fi : Set.InjOn f ↑A) (gi : Set.InjOn g ↑A) (perm : A.image f = A.image g)
    (skipAt : ∀ z ∈ c ∪ d, (∃ i ∈ A, f i = u z*s i + v z) ↔ z ≠ x)
    (skipAt' : ∀ z ∈ c ∪ d, (∃ i ∈ A, g i = u z*s i + v z) ↔ z ≠ y)
    {p : ι} (hp : p ∈ A) (same : f p = g p) (avoid : s p ≠ R) :
    ∃ z ∈ c, f p = u z*s p + v z ∧
      ∀ q ∈ A, f q = g q → f q = u z*s q + v z → q = p := by
  by_contra! miss
  have ic : Set.InjOn u ↑c := by
    intro j hj k hk e
    apply inj (mem_union_left _ hj) (mem_union_left _ hk)
    exact Prod.ext e (by have := lc j hj; rw [e] at this; linarith [lc k hk])
  have dc (z) (hz : z ∈ c) : v z = (-r)*u z + w := by linarith [lc z hz]
  have dd (z) (hz : z ∈ d) : v z = (-R)*u z + W := by
    linarith [(ld z (mem_union_right _ hz)).mp hz]
  have di : Set.InjOn u ↑d := by
    intro j hj k hk e
    apply inj (mem_union_right _ hj) (mem_union_right _ hk)
    exact Prod.ext e (by change v j = v k; rw [dd j hj,dd k hk,e])
  have sz : (A.erase p).card = 6 := by rw [card_erase_of_mem hp,ca]
  obtain ⟨P,degP,identity⟩ := diff_poly _ sz s f g
    (fi.mono (erase_subset _ _)) (gi.mono (erase_subset _ _)) (erase_perm fi gi perm hp same)
  have vanish (k : ι → ℝ) (z : ι) (hit : ∃ i ∈ A, k i = u z*s i + v z)
      (out : k p ≠ u z*s p + v z) : (∏ i ∈ A.erase p, (u z*s i + v z - k i)) = 0 := by
    obtain ⟨i,h,e⟩ := hit
    have ip : i ≠ p := by intro eq; exact out (eq ▸ e)
    exact prod_eq_zero (mem_erase.mpr ⟨ip,h⟩) (sub_eq_zero.mpr e.symm)
  have zeroOff (z : ι) (hz : z ∈ c ∪ d) (zx : z ≠ x) (zy : z ≠ y)
      (out : f p ≠ u z*s p + v z) : aeval ![u z,v z] P = (0 : ℝ) := by
    have e := identity (u z) (v z)
    rw [vanish f z ((skipAt z hz).mpr zx) out,
      vanish g z ((skipAt' z hz).mpr zy) (same ▸ out),sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (nz z hz)
  have zeroC (z : ι) (hz : z ∈ c) (zx : z ≠ x) (zy : z ≠ y) :
      aeval ![u z,v z] P = (0 : ℝ) := by
    by_cases eq : f p = u z*s p + v z
    · obtain ⟨q,hq,qg,hit,qp⟩ := miss z hz eq
      have e := identity (u z) (v z)
      have hf : (∏ i ∈ A.erase p, (u z*s i + v z - f i)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨qp,hq⟩) (sub_eq_zero.mpr hit.symm)
      have hg : (∏ i ∈ A.erase p, (u z*s i + v z - g i)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨qp,hq⟩) (sub_eq_zero.mpr (hit.symm.trans qg))
      rw [hf,hg,sub_self] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (nz z (mem_union_left _ hz))
    exact zeroOff z (mem_union_left _ hz) zx zy eq
  have missX : f p ≠ u x*s p + v x :=
    fun e => (skipAt _ (mem_union_left _ xc)).mp ⟨p,hp,e⟩ rfl
  have nonzero : aeval ![u x,v x] P ≠ (0 : ℝ) := by
    intro bad
    have e := identity (u x) (v x)
    rw [vanish g x ((skipAt' x (mem_union_left _ xc)).mpr ne) (same ▸ missX),
      sub_zero,bad,mul_zero] at e
    have a : (∏ i ∈ A.erase p, (u x*s i + v x - f i)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i hi eq
      exact (skipAt _ (mem_union_left _ xc)).mp
        ⟨i,mem_of_mem_erase hi,(sub_eq_zero.mp eq).symm⟩ rfl
    exact a e
  apply nonzero
  by_cases yc : y ∈ c
  · let D := d.filter fun z => ¬ f p = u z*s p + v z
    have ds : D ⊆ d := filter_subset _ _
    have large : 4 < D.card := by
      have one : (d.filter fun z => f p = u z*s p + v z).card ≤ 1 := by
        apply card_le_one.mpr
        intro j hj k hk
        obtain ⟨aj,bj⟩ := mem_filter.mp hj
        obtain ⟨ak,bk⟩ := mem_filter.mp hk
        apply di aj ak
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (s p - R)*(u j - u k) = 0 by
          rw [dd j aj] at bj
          rw [dd k ak] at bk
          linear_combination bk - bj)).resolve_left (sub_ne_zero.mpr avoid)
      have := card_filter_add_card_filter_not (s := d) (fun z => f p = u z*s p + v z)
      unfold D
      omega
    have dZero (z) (hz : z ∈ D) : aeval ![u z,v z] P = (0 : ℝ) := by
      obtain ⟨hd,m⟩ := mem_filter.mp hz
      exact zeroOff z (mem_union_right _ hd)
        (fun e => disjoint_left.mp se xc (e ▸ hd))
        (fun e => disjoint_left.mp se yc (e ▸ hd)) m
    obtain ⟨Q,eq,dq⟩ := lower_degree (d := 3) (lineDegree (-R) W)
      (divide_on (di.mono ds) (fun z hz => dd z (ds hz)) large degP dZero) degP
    have sub : (c.erase x).erase y ⊆ c := (erase_subset ..).trans (erase_subset ..)
    have n : 3 < ((c.erase x).erase y).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,yc⟩),card_erase_of_mem xc,cc]
      decide
    have zQ (z) (hz : z ∈ (c.erase x).erase y) : aeval ![u z,v z] Q = (0 : ℝ) := by
      have mc := sub hz
      obtain ⟨zy,h⟩ := mem_erase.mp hz
      have ez := zeroC z mc (mem_erase.mp h).1 zy
      rw [eq,map_mul] at ez
      refine (mul_eq_zero.mp ez).resolve_left ?_
      intro e
      have notd := disjoint_left.mp se mc
      apply notd
      apply (ld z (mem_union_left _ mc)).mpr
      simp at e
      linarith
    rw [eq,map_mul,vanish_on_line (ic.mono sub) (fun z hz => dc z (sub hz)) dq n zQ (dc x xc),
      mul_zero]
  · have n : 4 < (c.erase x).card := by rw [card_erase_of_mem xc,cc]; decide
    refine vanish_on_line (ic.mono (erase_subset _ _))
      (fun z hz => dc z (mem_of_mem_erase hz)) degP n ?_ (dc x xc)
    intro z hz
    obtain ⟨zx,h⟩ := mem_erase.mp hz
    exact zeroC z h zx (fun e => yc (e ▸ h))


/-- No cell serves the whole group. A cell shared by two witnesses
hits a graph of the group and hence cannot serve its omission. -/
theorem not_universal {ι κ : Type} {a U : Finset ι} {F T : ι → Finset κ}
    (size : a.card = 6) (sub : a ⊆ U)
    (avoid : ∀ x ∈ U, Disjoint (F x) (T x))
    (share : ∀ x ∈ a, ∀ y ∈ U, x ≠ y → ∀ e ∈ F x, e ∈ F y → ∃ i ∈ a, e ∈ T i)
    (e : κ) : ¬ ∀ x ∈ a, e ∈ F x := by
  intro all
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < a.card by omega)
  obtain ⟨z,hz,mz⟩ := share x hx y (sub hy) ne e (all x hx) (all y hy)
  exact disjoint_left.mp (avoid z (sub hz)) (all z hz) mz

/-- At least two cells on each graph are used by permutations from
the opposite group. For an exterior graph this applies to both groups. -/
theorem two_used {ι κ : Type} [DecidableEq κ] {a : Finset ι} {F : ι → Finset κ} {T : Finset κ}
    (size : a.card = 6)
    (rare : ∀ e, ¬ ∀ x ∈ a, e ∈ F x)
    (hits : ∀ x ∈ a, ∃ e ∈ F x, e ∈ T) :
    2 ≤ (T ∩ a.biUnion F).card := by
  by_contra! small
  have one := card_le_one.mp (show (T ∩ a.biUnion F).card ≤ 1 by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < a.card by omega)
  obtain ⟨e,he,ee⟩ := hits x hx
  apply rare e
  intro y hy
  obtain ⟨g,hg,eg⟩ := hits y hy
  rw [one e (mem_inter.mpr ⟨ee,mem_biUnion.mpr ⟨x,hx,he⟩⟩) g
    (mem_inter.mpr ⟨eg,mem_biUnion.mpr ⟨y,hy,hg⟩⟩)]
  exact hg

/-- A graph with only two supporting cells and no omitted target of its
own has both cells hit by both groups. -/
theorem double_support {ι κ : Type} [DecidableEq κ] {a b : Finset ι} {F T : ι → Finset κ}
    (share : ∀ x ∈ a, ∀ y ∈ b, ∀ e ∈ F x, e ∈ F y → ∃ i ∈ a, e ∈ T i)
    (share' : ∀ x ∈ b, ∀ y ∈ a, ∀ e ∈ F x, e ∈ F y → ∃ i ∈ b, e ∈ T i)
    {z : ι} (size : (T z).card = 2)
    (ha : 2 ≤ (T z ∩ a.biUnion F).card)
    (hb : 2 ≤ (T z ∩ b.biUnion F).card) :
    T z ⊆ a.biUnion T ∩ b.biUnion T := by
  intro e he
  have c : T z ∩ a.biUnion F = T z :=
    eq_of_subset_of_card_le inter_subset_left (size.symm ▸ ha)
  have d : T z ∩ b.biUnion F = T z :=
    eq_of_subset_of_card_le inter_subset_left (size.symm ▸ hb)
  obtain ⟨x,hx,ex⟩ := mem_biUnion.mp (mem_inter.mp (show e ∈ T z ∩ a.biUnion F by rw [c]; exact he)).2
  obtain ⟨y,hy,ey⟩ := mem_biUnion.mp (mem_inter.mp (show e ∈ T z ∩ b.biUnion F by rw [d]; exact he)).2
  exact mem_inter.mpr ⟨mem_biUnion.mpr (share x hx y hy e ex ey),
    mem_biUnion.mpr (share' y hy x hx e ey ex)⟩


theorem common_unique {ι : Type} [DecidableEq ι]
    {a b c d U : Finset ι} {s t u v : ι → ℝ} {f : ι → ι → ι}
    {F T : ι → Finset (ι × ι)}
    (ca : a.card = 7) (cb : b.card = 7) (cc : c.card = 6) (cd : d.card = 6)
    (se : Disjoint c d) (sub : c ∪ d ⊆ U)
    (bi : Set.InjOn t ↑b) (nz : ∀ y ∈ U, u y ≠ 0)
    (inj : Set.InjOn (fun y => (u y,v y)) ↑U)
    {r w R W : ℝ} (avoid : ∀ p ∈ a, s p ≠ R)
    (lc : ∀ y ∈ U, y ∈ c ↔ w = u y*r + v y)
    (ld : ∀ y ∈ U, y ∈ d ↔ W = u y*R + v y)
    (images : ∀ x ∈ c ∪ d, a.image (f x) = b)
    (matching : ∀ x ∈ c ∪ d, ∀ z ∈ U, (∃ i ∈ a, t (f x i) = u z*s i + v z) ↔ z ≠ x)
    (cells : ∀ z, T z = (a ×ˢ b).filter fun e => t e.2 = u z*s e.1 + v z)
    (chosen : ∀ x, F x = a.image fun p => (p,f x p)) :
    ∀ x ∈ c, ∀ y ∈ c ∪ d, x ≠ y → ∀ e ∈ F x, e ∈ F y → ∃ i ∈ c, e ∈ T i ∧
      ∀ g ∈ F x ∩ F y, g ∈ T i → g = e := by
  intro x xc y ym ne e ex ey
  have xm : x ∈ c ∪ d := mem_union_left _ xc
  rw [chosen] at ex ey
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ex
  obtain ⟨q,hq,eq⟩ := mem_image.mp ey
  have qp : q = p := congrArg Prod.fst eq
  subst q
  have same : f x p = f y p := (congrArg Prod.snd eq).symm
  have per (z) (hz : z ∈ c ∪ d) : a.image (fun p => t (f z p)) = b.image t := by
    rw [← images z hz,image_image]
    rfl
  have fi (z) (hz : z ∈ c ∪ d) : Set.InjOn (fun p => t (f z p)) ↑a := by
    apply card_image_iff.mp
    rw [per _ hz,card_image_iff.mpr bi,cb,ca]
  obtain ⟨i,hi,eqn,uq⟩ := shared_unique ca cc cd se
    (fun z hz => nz z (sub hz)) (inj.mono sub)
    (fun z hz => (lc z (sub (mem_union_left _ hz))).mp hz)
    (fun z hz => ld z (sub hz)) xc ne (fi _ xm) (fi _ ym)
    ((per _ xm).trans (per _ ym).symm)
    (fun z hz => matching x xm z (sub hz)) (fun z hz => matching y ym z (sub hz))
    hp (congrArg t same) (avoid p hp)
  have fp : f x p ∈ b := by rw [← images _ xm]; exact mem_image_of_mem _ hp
  refine ⟨i,hi,by rw [cells]; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,fp⟩,eqn⟩,?_⟩
  intro g hg gt
  rw [chosen,chosen] at hg
  rw [cells] at gt
  obtain ⟨gx,gy⟩ := mem_inter.mp hg
  obtain ⟨j,hj,rfl⟩ := mem_image.mp gx
  obtain ⟨k,_,ek⟩ := mem_image.mp gy
  have kj : k = j := congrArg Prod.fst ek
  subst k
  have ej : f x j = f y j := (congrArg Prod.snd ek).symm
  have jp := uq j hj (congrArg t ej) (mem_filter.mp gt).2
  rw [jp]


/-- Common cells consume distinct labels, none of which can be omitted
by a permutation using all those cells. -/
theorem common_bound {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {F T : ι → Finset κ} {a U : Finset ι} (ca : a.card = 6) (sub : a ⊆ U)
    (avoid : ∀ z ∈ U, Disjoint (F z) (T z))
    (labels : ∀ x ∈ a, ∀ y ∈ U, x ≠ y → ∀ e ∈ F x, e ∈ F y →
      ∃ i ∈ a, e ∈ T i ∧ ∀ g ∈ F x ∩ F y, g ∈ T i → g = e)
    {x y : ι} (hx : x ∈ a) (hy : y ∈ U) (ne : x ≠ y)
    {S : Finset κ} (both : S ⊆ F x ∩ F y) :
    S.card + (a.filter fun z => S ⊆ F z).card ≤ 6 := by
  let _ : Nonempty ι := ⟨x⟩
  choose! r hr using fun e (he : e ∈ S) =>
    labels x hx y hy ne e (mem_inter.mp (both he)).1 (mem_inter.mp (both he)).2
  have inj : Set.InjOn r ↑S := by
    intro e he g hg eq
    apply (hr g hg).2.2 e (both he)
    rw [← eq]
    exact (hr e he).2.1
  have included : S.image r ⊆ a.filter (fun z => ¬ S ⊆ F z) := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨m,h,_⟩ := hr e he
    exact mem_filter.mpr ⟨m,fun cov => disjoint_left.mp (avoid _ (sub m)) (cov he) h⟩
  have le := card_le_card included
  rw [card_image_iff.mpr inj] at le
  have t := card_filter_add_card_filter_not (s := a) (fun z => S ⊆ F z)
  omega

/-- A two-cell exterior graph. Its two cells each hit both groups. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let P := ℝ × ℝ
    let line := fun l : Finset P => ∃ z : ℝ × ℝ × ℝ,
      (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l = X.filter (fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0)
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
    a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
    Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
    let U := X \ (a ∪ b)
    ∀ s t u v : P → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
    Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
    (∀ p ∈ a, ∀ q ∈ b, let W := U.filter fun y => t q = u y * s p + v y
      W.card ≤ 5 ∧ line (insert p (insert q W))) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧
      (∀ q ∈ b, t q ≠ w) ∧ ∀ y ∈ U, y ∈ l ↔ w = u y*r + v y) →
    let T := fun y => (a ×ˢ b).filter fun e => t e.2 = u y*s e.1 + v y
    ∀ F : P → Finset (P × P),
    (∀ x ∈ c ∪ d, (∃ f : P → P, a.image f = b ∧ F x = a.image fun p => (p,f p)) ∧
      ∀ z ∈ U, (∃ e ∈ F x, e ∈ T z) ↔ z ≠ x) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      F x ∩ F y ⊆ l.biUnion T) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ z ∈ U \ l, 2 ≤ (T z ∩ l.biUnion F).card) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      ∀ S ⊆ F x ∩ F y, S.card + (l.filter fun z => S ⊆ F z).card ≤ 6) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∃ k m : ℝ, ∀ f : P → P, a.image f = b →
      (∀ y ∈ l, ∃ p ∈ a, t (f p) = u y*s p + v y) →
      ∃ e ∈ a, t (f e) = k * s e + m ∧
        ∀ p ∈ a, p ≠ e → ∃ y ∈ l, t (f p) = u y*s p + v y) →
    (∃ z ∈ U \ (c ∪ d), (T z).card = 2 ∧ T z ⊆ c.biUnion T ∩ d.biUnion T) → False

/-- Every exterior graph has at least three supporting cells. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let P := ℝ × ℝ
    let line := fun l : Finset P => ∃ z : ℝ × ℝ × ℝ,
      (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l = X.filter (fun p => z.1*p.1 + z.2.1*p.2 + z.2.2 = 0)
    (∀ l, line l → l.card ≤ 7) →
    (∀ l m n, line l → line m → line n → l.card = 7 → m.card = 7 → n.card = 7 →
      Disjoint l m → Disjoint l n → m = n) →
    ∀ a b c d, line a → line b → line c → line d →
    a.card = 7 → b.card = 7 → c.card = 6 → d.card = 6 →
    Disjoint a b → Disjoint (a ∪ b) (c ∪ d) → Disjoint c d →
    let U := X \ (a ∪ b)
    ∀ s t u v : P → ℝ, Set.InjOn s ↑a → Set.InjOn t ↑b →
    Set.InjOn (fun y => (u y,v y)) ↑U → (∀ y ∈ U, u y ≠ 0) →
    (∀ p ∈ a, ∀ q ∈ b, let W := U.filter fun y => t q = u y * s p + v y
      W.card ≤ 5 ∧ line (insert p (insert q W))) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∃ r w : ℝ, (∀ p ∈ a, s p ≠ r) ∧
      (∀ q ∈ b, t q ≠ w) ∧ ∀ y ∈ U, y ∈ l ↔ w = u y*r + v y) →
    let T := fun y => (a ×ˢ b).filter fun e => t e.2 = u y*s e.1 + v y
    ∀ F : P → Finset (P × P),
    (∀ x ∈ c ∪ d, (∃ f : P → P, a.image f = b ∧ F x = a.image fun p => (p,f p)) ∧
      ∀ z ∈ U, (∃ e ∈ F x, e ∈ T z) ↔ z ≠ x) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      F x ∩ F y ⊆ l.biUnion T) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ z ∈ U \ l, 2 ≤ (T z ∩ l.biUnion F).card) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      ∀ S ⊆ F x ∩ F y, S.card + (l.filter fun z => S ⊆ F z).card ≤ 6) →
    (∀ l ∈ ({c,d} : Finset (Finset P)), ∃ k m : ℝ, ∀ f : P → P, a.image f = b →
      (∀ y ∈ l, ∃ p ∈ a, t (f p) = u y*s p + v y) →
      ∃ e ∈ a, t (f e) = k * s e + m ∧
        ∀ p ∈ a, p ≠ e → ∃ y ∈ l, t (f p) = u y*s p + v y) →
    (∀ z ∈ U \ (c ∪ d), 3 ≤ (T z).card) → False

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro sparse dense X gc cap line unique a b c d la lb lc ld ca cb cc cd ab both se
    U s t u v ai bi inj nz cell fc fd witnesses centreC centreD
  have bound : ∀ l, line l → l.card ≤ 7 := by
    rintro l ⟨z,good,rfl⟩
    exact cap _ _ _ good
  have inside : ∀ l, line l → l ⊆ X := by
    rintro l ⟨z,_,rfl⟩
    exact filter_subset _ _
  have sub : c ∪ d ⊆ U := fun _ h =>
    mem_sdiff.mpr ⟨union_subset (inside _ lc) (inside _ ld) h,disjoint_right.mp both h⟩
  have centre : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))), ∃ r w : ℝ,
      (∀ p ∈ a, s p ≠ r) ∧ (∀ q ∈ b, t q ≠ w) ∧
      ∀ y ∈ U, y ∈ l ↔ w = u y*r + v y := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact centreC
    · exact centreD
  have forced : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))), ∃ k m : ℝ,
      ∀ f : (ℝ × ℝ) → (ℝ × ℝ), a.image f = b →
      (∀ y ∈ l, ∃ p ∈ a, t (f p) = u y*s p + v y) →
      ∃ e ∈ a, t (f e) = k * s e + m ∧
        ∀ p ∈ a, p ≠ e → ∃ y ∈ l, t (f p) = u y*s p + v y := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact fc
    · exact fd
  obtain ⟨r,w,ar,_,cr⟩ := centreC
  obtain ⟨R,W,aR,_,dR⟩ := centreD
  choose! f images matching using witnesses
  let F := fun x => a.image fun p => (p,f x p)
  let T := fun z => (a ×ˢ b).filter fun e => t e.2 = u z*s e.1 + v z
  have picked : ∀ x ∈ c ∪ d, (∃ g : ℝ × ℝ → ℝ × ℝ,
      a.image g = b ∧ F x = a.image fun p => (p,g p)) ∧
      ∀ z ∈ U, (∃ e ∈ F x, e ∈ T z) ↔ z ≠ x := by
    intro x hx
    refine ⟨⟨f x,images _ hx,rfl⟩,?_⟩
    intro z hz
    rw [← matching x hx z hz]
    constructor
    · rintro ⟨e,he,ze⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      exact ⟨p,hp,(mem_filter.mp ze).2⟩
    · rintro ⟨p,hp,h⟩
      have q : f x p ∈ b := by rw [← images _ hx]; exact mem_image_of_mem _ hp
      exact ⟨_,mem_image_of_mem (fun p => (p,f x p)) hp,mem_filter.mpr ⟨mem_product.mpr ⟨hp,q⟩,h⟩⟩
  have labels : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      ∀ e ∈ F x, e ∈ F y → ∃ i ∈ l, e ∈ T i ∧
        ∀ g ∈ F x ∩ F y, g ∈ T i → g = e := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with e | e
    · subst l
      exact common_unique ca cb cc cd se sub bi nz inj aR cr dR images matching
        (fun _ => rfl) (fun _ => rfl)
    · subst l
      rw [union_comm c d] at sub images matching ⊢
      exact common_unique ca cb cd cc se.symm sub bi nz inj ar dR cr images matching
        (fun _ => rfl) (fun _ => rfl)
  have share : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      ∀ e ∈ F x, e ∈ F y → ∃ i ∈ l, e ∈ T i := by
    intro l hl x hx y hy ne e ex ey
    obtain ⟨i,hi,he,_⟩ := labels l hl x hx y hy ne e ex ey
    exact ⟨i,hi,he⟩
  have shared : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))),
      ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y → F x ∩ F y ⊆ l.biUnion T := by
    intro l hl x hx y hy ne e he
    obtain ⟨ex,ey⟩ := mem_inter.mp he
    exact mem_biUnion.mpr (share l hl x hx y hy ne e ex ey)
  have avoid : ∀ x ∈ c ∪ d, Disjoint (F x) (T x) := by
    intro x hx
    apply disjoint_left.mpr
    exact fun e ex et => ((picked x hx).2 x (sub hx)).mp ⟨e,ex,et⟩ rfl
  have counts : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))), ∀ x ∈ l, ∀ y ∈ c ∪ d, x ≠ y →
      ∀ S ⊆ F x ∩ F y, S.card + (l.filter fun z => S ⊆ F z).card ≤ 6 := by
    intro l hl x hx y hy ne S src
    have both' : l.card = 6 ∧ l ⊆ c ∪ d := by
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with e | e
      · subst l; exact ⟨cc,subset_union_left⟩
      · subst l; exact ⟨cd,subset_union_right⟩
    exact common_bound both'.1 both'.2 avoid (labels l hl) hx hy ne src
  have two : ∀ l ∈ ({c,d} : Finset (Finset (ℝ × ℝ))),
      ∀ z ∈ U \ l, 2 ≤ (T z ∩ l.biUnion F).card := by
    intro l hl z hz
    obtain ⟨zu,notl⟩ := mem_sdiff.mp hz
    have both' : l.card = 6 ∧ l ⊆ c ∪ d := by
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with e | e
      · subst l; exact ⟨cc,subset_union_left⟩
      · subst l; exact ⟨cd,subset_union_right⟩
    obtain ⟨cl,sl⟩ := both'
    apply two_used cl (not_universal cl sl avoid (share _ hl))
    intro x hx
    exact ((picked x (sl hx)).2 z zu).mpr (fun e => notl (e.symm ▸ hx))
  by_cases large : ∀ z ∈ U \ (c ∪ d), 3 ≤ (T z).card
  · exact dense X gc bound unique a b c d la lb lc ld ca cb cc cd ab both se
      s t u v ai bi inj nz cell centre F picked shared two counts forced large
  push Not at large
  obtain ⟨z,hz,small⟩ := large
  obtain ⟨zu,out⟩ := mem_sdiff.mp hz
  have tc := two c (by simp) z (mem_sdiff.mpr ⟨zu,fun h => out (mem_union_left _ h)⟩)
  have td := two d (by simp) z (mem_sdiff.mpr ⟨zu,fun h => out (mem_union_right _ h)⟩)
  have cnt : (T z).card = 2 := le_antisymm (by omega)
    (tc.trans (card_le_card inter_subset_left))
  have bothHits : T z ⊆ c.biUnion T ∩ d.biUnion T := by
    apply double_support _ _ cnt tc td
    · intro x hx y hy
      exact share c (by simp) x hx y (mem_union_right _ hy)
        (fun e => disjoint_left.mp se hx (e.symm ▸ hy))
    intro x hx y hy
    exact share d (by simp) x hx y (mem_union_left _ hy)
      (fun e => disjoint_left.mp se hy (e ▸ hx))
  exact sparse X gc bound unique a b c d la lb lc ld ca cb cc cd ab both se
    s t u v ai bi inj nz cell centre F picked shared two counts forced
    ⟨z,mem_sdiff.mpr ⟨zu,out⟩,cnt,bothHits⟩

end
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
