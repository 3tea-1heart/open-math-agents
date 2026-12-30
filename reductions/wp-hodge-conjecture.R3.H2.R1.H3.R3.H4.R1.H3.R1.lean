import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3
-- Credit: @William7743

/-!
# Top intersections detecting complementary cohomology classes

A conditional reduction of the ordered incidence step of #397531.
The conjecture and the four inputs below remain open here.

The original problem is by @Hennyrick, with reductions by @zxcipo753,
@Falcury and @William7743. The face calculation reuses my cap argument
in R3.H2.R1.H3.R1.H2.R1.H2 (#398122), based on the singular chain
constructions of @tharunekam in R2.H2. The support sum is adapted from
W863. All chains, including the chains on singular incidences, are the
continuous chains of the registered statement.

* The first input is ordinary rational Poincare duality. A closed
  cochain v on X of complementary degree represents a given class x
  against every closed cochain f of degree 2k.
* The second is compatibility with Hodge type for a top algebraic
  correspondence. If x has Hodge type and f kills Hodge classes on Y,
  the two pullbacks pair to zero on each top cycle of the correspondence.
  The dimension bound is on the Segre image of the full ordered set.
* The third is the topology and support comparison for an algebraic
  ordered incidence. The projection to Y is finite. A potential proof
  uses triangulation of the algebraic sets, pullback through a finite
  morphism and projection to each factor of X.
* The fourth is the main geometric input. It asks for a nonzero ordinary
  intersection on one top chain. Fix a class e of degree 2k in homology
  and a covector l with l(e) nonzero, for example from a polarization.
  Two complementary classes v and f with nonzero product require a test
  only when v pairs trivially with l and f kills e, or when both pairings
  are nonzero. The incidence and the number of slots may depend on the
  two classes. There is no prescribed intersection number, no uniform
  operator and no requirement of a Hodge lift on that incidence.

One motivation for the last input is to cut an unordered Albanese sum
fibre and use one marked slot against the sum over the other mark.
In the expected expansion with r slots and Albanese dimension g, the
same-slot contribution has leading order r^g times the original pairing.
Distinct slots have a term of order r^(g+1) from the two scalar parts.
If both scalar parts vanish, both marks must use positive even degrees,
so the distinct-slot contribution should have order at most r^(g-1).
The mixed case can have cancellation at order r^g. These growth claims,
the construction and simple connectedness are not assumed as facts.

Here is the argument proved below. Cap a top chain using the first
mark. The explicit boundary calculation is local to its carrier.
The second input and separation by linear functionals put the base
projection of the cap in the required Hodge space modulo boundaries.
The sum of the slot projections is detected by the second mark.
Testing an annihilator first at e forces it to kill e. Now replace x
by x - (l(x)/l(e)) e. Both scalar parts vanish and the second test
forces the annihilator to kill x. This avoids the mixed case entirely.
Separation now produces all the requested witnesses with coefficient
algebra Q, zero ideal and exponent zero.
-/

noncomputable section
namespace Route04.Marks
open Set Module Submodule Function OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {p q m : ℕ} {T : Set E}

lemma by_support {V : Type} [AddCommGroup V] [Module ℚ V]
    (L : Chain m E →ₗ[ℚ] V) (c : Chain m E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

/- The cap uses the initial face for the cochain, leaving the final face.
Only closedness on the carrier of the chain is required. -/
set_option maxHeartbeats 2600000 in
lemma cut_cycle {p₀ q₀ : ℕ} (v : Dual ℚ (Chain p₀ E))
    (closed : ∀ c, ChainIn T c → v (boundary p₀ c)=0)
    (z : Chain (p₀+q₀) E) (inside : ChainIn T z) (coc : IsCycle z) :
    let i := (⟨_root_.stdSimplex.map (fun u : Fin (p₀+1) =>
        (⟨u.val,by omega⟩ : Fin (p₀+q₀+1))),_root_.stdSimplex.continuous_map _⟩ :
        C(BarySimplex p₀,BarySimplex (p₀+q₀)))
    let j := (⟨_root_.stdSimplex.map (fun u : Fin (q₀+1) =>
        (⟨p₀+u.val,by omega⟩ : Fin (p₀+q₀+1))),_root_.stdSimplex.continuous_map _⟩ :
        C(BarySimplex q₀,BarySimplex (p₀+q₀)))
    let a := Finsupp.linearCombination ℚ (fun s : Simplex (p₀+q₀) E =>
      v (Finsupp.single (s.comp i) 1) • Finsupp.single (s.comp j) (1:ℚ)) z
    ChainIn T a ∧ IsCycle a := by
  let startInc {m p q : ℕ} (e : m=p+q) : Fin (p+1) → Fin (m+1) :=
    fun i => ⟨i.val,by omega⟩

  let endInc {m p q : ℕ} (e : m=p+q) : Fin (q+1) → Fin (m+1) :=
    fun i => ⟨p+i.val,by omega⟩

  let along {m p : ℕ} (s : Simplex m E) (u : Fin (p+1) → Fin (m+1)) : Simplex p E :=
    s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩

  have along_comp {m p q : ℕ} (s : Simplex m E) (u : Fin (p+1) → Fin (m+1)) (v : Fin (q+1) → Fin (p+1)) :
      along (along s u) v = along s (u ∘ v) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_comp_apply v u x)

  let lside {m p q : ℕ} (e : m=p+q) (s : Simplex m E) := along s (startInc e)
  let rside {m p q : ℕ} (e : m=p+q) (s : Simplex m E) := along s (endInc e)

  let cell {m : ℕ} (s : Simplex m E) : Chain m E := Finsupp.single s 1

  have cell_lin {m : ℕ} (s : Simplex m E) (r : ℚ) :
      Finsupp.single s r = r • cell s := by simp only [cell,Finsupp.smul_single_one]

  have face_cell {m : ℕ} (s : Simplex (m+1) E) :
      boundary m (cell s) =
      ∑ i : Fin (m+2), (-1 : ℚ)^i.val • cell (simplexFace s i) := by
    simp only [cell,boundary,Finsupp.linearCombination_single,one_smul]
    exact Finset.sum_congr rfl (fun _ _ => cell_lin _ _)

  let early {m p q : ℕ} (e : m=p+q) (i : Fin (p+1)) : Fin (m+2) := ⟨i.val,by omega⟩
  let late {m p q : ℕ} (e : m=p+q) (i : Fin (q+1)) : Fin (m+2) := ⟨p+1+i.val,by omega⟩

  have sum_parts {m p q : ℕ} {M : Type} [AddCommMonoid M] (e : m=p+q) (g : Fin (m+2) → M) :
      ∑ i, g i = (∑ i, g (early e i)) + ∑ i, g (late e i) := by
    have h : (p+1)+(q+1) = m+2 := by omega
    rw [← Equiv.sum_comp (finCongr h) g,Fin.sum_univ_add] <;> rfl

  have along_face {m : ℕ} (t : Simplex (m+1) E) (i : Fin (m+2)) :
      simplexFace t i = along t i.succAbove := rfl

  have front_edge {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
      (s : Simplex (m+1) E) : simplexFace (lside h s) (Fin.last _) = lside k s := by
    simp only [along_face,lside,along_comp]
    apply congrArg (along s)
    funext i
    apply Fin.ext
    simp [startInc]

  have back_edge {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
      (s : Simplex (m+1) E) : simplexFace (rside k s) 0 = rside h s := by
    simp only [along_face,rside,along_comp]
    apply congrArg (along s)
    funext i
    apply Fin.ext
    simp [endInc] <;> omega
  have early_front {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (s : Simplex (m+1) E) (i : Fin (p+1)) :
      lside e (simplexFace s (early e i)) = simplexFace (lside h s) i.castSucc := by
    simp only [along_face,lside,along_comp]
    apply congrArg (along s)
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,early,startInc,Fin.succAbove]
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

  have early_back {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (s : Simplex (m+1) E) (i : Fin (p+1)) :
      rside e (simplexFace s (early e i)) = rside h s := by
    simp only [along_face,rside,along_comp]
    apply congrArg (along s)
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,early,endInc,Fin.succAbove]
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

  have late_front {m p q : ℕ} (e : m=p+q) (k : m+1=p+(q+1)) (s : Simplex (m+1) E) (i : Fin (q+1)) :
      lside e (simplexFace s (late e i)) = lside k s := by
    simp only [along_face,lside,along_comp]
    apply congrArg (along s)
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,late,startInc,Fin.succAbove]
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

  have late_back {m p q : ℕ} (e : m=p+q) (k : m+1=p+(q+1)) (s : Simplex (m+1) E) (i : Fin (q+1)) :
      rside e (simplexFace s (late e i)) = simplexFace (rside k s) i.succ := by
    simp only [along_face,rside,along_comp]
    apply congrArg (along s)
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,late,endInc,Fin.succAbove]
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  let piece {m p q : ℕ} (e : m=p+q) (a : Dual ℚ (Chain p E)) (s : Simplex m E) :=
    a (cell (lside e s)) • cell (rside e s)

  let cap {m p q : ℕ} (e : m=p+q) (a : Dual ℚ (Chain p E)) : Chain m E →ₗ[ℚ] Chain q E :=
    Finsupp.linearCombination ℚ (piece e a)

  have cap_cell {m p q : ℕ} (e : m=p+q) (a : Dual ℚ (Chain p E)) (s : Simplex m E) :
      cap e a (cell s) = a (cell (lside e s)) • cell (rside e s) := by
    simp only [cell,cap,piece,Finsupp.linearCombination_single,one_smul]

  let mid {m p q : ℕ} (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
      (s : Simplex (m+1) E) (a : Dual ℚ (Chain p E)) :=
    a (cell (lside k s)) • cell (rside h s)

  have early_sum {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1)) (s : Simplex (m+1) E) (a : Dual ℚ (Chain p E)) :
      (∑ i, (-1:ℚ)^(early e i).val • cap e a (cell (simplexFace s (early e i)))) +
        (-1:ℚ)^(p+1) • mid h k s a = cap h (a.comp (boundary p)) (cell s) := by
    rw [cap_cell h,LinearMap.comp_apply,face_cell,Fin.sum_univ_castSucc (n:=p+1),
      map_add,add_smul,map_sum,Finset.sum_smul]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      rw [cap_cell e,early_front e h,early_back e h,map_smul,smul_smul,smul_eq_mul]
      <;> rfl
    unfold mid
    rw [map_smul,front_edge e h k,smul_eq_mul,smul_smul] <;> rfl
  have late_sum {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1)) (s : Simplex (m+1) E) (a : Dual ℚ (Chain p E)) :
      (-1:ℚ)^p • mid h k s a +
        (∑ i, (-1:ℚ)^(late e i).val • cap e a (cell (simplexFace s (late e i)))) =
        (-1:ℚ)^p • boundary q (cap k a (cell s)) := by
    rw [cap_cell k,map_smul,face_cell,Fin.sum_univ_succ (n:=q+1),smul_add,smul_add,
      Finset.smul_sum,Finset.smul_sum]
    apply congrArg₂ (· + ·)
    · unfold mid
      rw [back_edge e h k,Fin.val_zero,pow_zero,one_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cap_cell e,late_front e k,late_back e k,show (late e i).val=p+i.succ.val by
      unfold late; simp; omega,pow_add,mul_smul]
    exact congrArg (fun b : Chain q E => (-1:ℚ)^p • b)
      (smul_comm _ _ _)

  have leibniz_cell {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1)) (s : Simplex (m+1) E) (a : Dual ℚ (Chain p E)) :
      cap e a (boundary m (cell s)) =
        cap h (a.comp (boundary p)) (cell s) +
          (-1:ℚ)^p • boundary q (cap k a (cell s)) := by
    rw [face_cell,map_sum]
    simp only [map_smul]
    rw [sum_parts e,← early_sum e h k s a,← late_sum e h k s a,pow_succ,mul_neg_one,neg_smul]
    abel

  have leibniz {m p q : ℕ} (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1)) (a : Dual ℚ (Chain p E)) (c : Chain (m+1) E) :
      cap e a (boundary m c) =
        cap h (a.comp (boundary p)) c + (-1:ℚ)^p • boundary q (cap k a c) := by
    have l : (cap e a).comp (boundary m) =
        cap h (a.comp (boundary p)) + (-1:ℚ)^p • (boundary q).comp (cap k a) := by
      apply Finsupp.lhom_ext
      intro t r
      have y : ((cap e a).comp (boundary m)) (cell t) =
          (cap h (a.comp (boundary p)) + (-1:ℚ)^p • (boundary q).comp (cap k a)) (cell t) :=
        leibniz_cell e h k t a
      rw [cell_lin,map_smul,map_smul,y]
    exact LinearMap.congr_fun l c
  have result {m p q : ℕ} (e : m=p+q) (u : Dual ℚ (Chain p E))
      (hu : ∀ c, ChainIn T c → u (boundary p c)=0)
      (x : Chain m E) (hx : ChainIn T x) (zx : IsCycle x) :
      ChainIn T (cap e u x) ∧ IsCycle (cap e u x) := by
    constructor
    · intro y hy t
      by_contra g
      apply hy
      rw [by_support,Finsupp.finset_sum_apply]
      apply Finset.sum_eq_zero
      intro s hs
      have a : y ≠ rside e s := by
        intro a
        apply g
        rw [a]
        exact hx _ (Finsupp.mem_support_iff.mp hs) _
      rw [cell_lin,map_smul,cap_cell e,Finsupp.smul_apply,Finsupp.smul_apply]
      simp only [cell,Finsupp.single_eq_of_ne a,smul_zero]
    cases q with
    | zero => trivial
    | succ q =>
      subst m
      have h : p+q+1=(p+1)+q := by omega
      have k : p+q+1=p+(q+1) := rfl
      have zero : cap h (u.comp (boundary p)) x=0 := by
        rw [by_support]
        apply Finset.sum_eq_zero
        intro s hs
        have j : ChainIn T (cell (lside h s)) := by
          intro y hy
          have g : y=lside h s := by
            by_contra g
            exact hy (Finsupp.single_eq_of_ne g)
          rw [g]
          exact fun t => hx s (Finsupp.mem_support_iff.mp hs) _
        rw [cell_lin,map_smul,cap_cell h,LinearMap.comp_apply,hu _ j,zero_smul,smul_zero]
      change boundary (p+q) x=0 at zx
      change boundary q (cap k u x)=0
      have z' := leibniz (p:=p) (q:=q) rfl h k u x
      rw [zx,map_zero,zero,zero_add] at z'
      exact (smul_eq_zero.mp z'.symm).resolve_left (by simp)
  exact result (p:=p₀) (q:=q₀) rfl v closed z inside coc

set_option maxHeartbeats 850000 in
lemma mark {n : ℕ} (p q : ℕ) {X : Set (HSpace n)} (F : C(E,HSpace n))
    (maps : MapsTo F T X) (v : Dual ℚ (Chain p (HSpace n)))
    (closed : ∀ c, ChainIn X c → v (boundary p c)=0)
    (w : Chain (p+q) E) (iw : ChainIn T w) (cw : IsCycle w) :
    let m := p+q
    let face := fun j (h : Fin (j+1) → Fin (m+1)) =>
      (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex m))
    let i := face p (fun u => ⟨u.val,by omega⟩)
    let j := face q (fun u => ⟨p+u.val,by omega⟩)
    ∃ a : Chain q E, ChainIn T a ∧ IsCycle a ∧
      ∀ N (G : C(E,HSpace N)) (f : Dual ℚ (Chain q (HSpace N))),
      f (Finsupp.lmapDomain ℚ ℚ (fun t : Simplex q E => G.comp t) a) =
        Finsupp.linearCombination ℚ (fun s : Simplex m E =>
          v (Finsupp.single (F.comp (s.comp i)) 1) * f (Finsupp.single (G.comp (s.comp j)) 1)) w := by
  let m := p+q
  let face := fun j (h : Fin (j+1) → Fin (m+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex m))
  let i := face p (fun u => ⟨u.val,by omega⟩)
  let j := face q (fun u => ⟨p+u.val,by omega⟩)
  let move := fun N l (G : C(E,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex l E => G.comp s)
  let u := v.comp (move n p F)
  have shut : ∀ c, ChainIn T c → u (boundary p c)=0 := by
    intro c t
    change v (move n p F (boundary p c))=0
    unfold move
    rw [← Orbit.move_edge]
    exact closed _ (Orbit.moves maps t)
  let L := Finsupp.linearCombination ℚ (fun s : Simplex m E =>
    u (Finsupp.single (s.comp i) 1) • Finsupp.single (s.comp j) (1:ℚ))
  have b : ChainIn T (L w) ∧ IsCycle (L w) := cut_cycle u shut w iw cw
  refine ⟨L w,b.1,b.2,?_⟩
  intro N G f
  have e : f.comp ((move N q G).comp L) =
      Finsupp.linearCombination ℚ (fun s : Simplex m E =>
        v (Finsupp.single (F.comp (s.comp i)) 1) * f (Finsupp.single (G.comp (s.comp j)) 1)) := by
    have single (N l : ℕ) (G : C(E,HSpace N)) (s : Simplex l E) (b : ℚ) :
        move N l G (Finsupp.single s b)=Finsupp.single (G.comp s) b :=
      Finsupp.mapDomain_single
    apply Finsupp.lhom_ext
    intro s r
    simp only [LinearMap.comp_apply,L,u,Finsupp.linearCombination_single,map_smul,single,smul_eq_mul]
  exact LinearMap.congr_fun e w

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Annihilators need only be tested in two cases. First test the
distinguished direction itself. Once it is killed, subtract it to
put both marks in the two specified kernels. -/
lemma two_tests (B Z W D : Submodule ℚ V) (h : W ≤ Z)
    (x : V) (hx : x ∈ Z) (e : V) (he : e ∈ W)
    (l : Dual ℚ V) (hl : l e ≠ 0)
    (t : ∀ y ∈ Z, (x ∈ W → y ∈ W) → ∀ f : Dual ℚ V, B ≤ f.ker →
      f y ≠ 0 → (l y=0 ↔ f e=0) → ∃ a ∈ D, f a ≠ 0)
    (r : ℚ) :
    ∃ a ∈ D, ∀ f : Dual ℚ V, B ≤ f.ker → f a = f x + r*(l x*f e) := by
  have v : x + r • (l x • e) ∈ B ⊔ D := by
    apply Orbit.separate_span
    intro f bf df
    have block (y : V) (hy : y∈Z) (w : x∈W → y∈W) (c : l y=0 ↔ f e=0) :
        f y=0 := by
      by_contra no
      obtain ⟨a,ha,na⟩ := t y hy w f bf no c
      exact na (LinearMap.mem_ker.mp (df ha))
    have kill : f e=0 := by
      by_contra ne
      exact ne (block e (h he) (fun _ => he) ⟨fun a => (hl a).elim,fun a => (ne a).elim⟩)
    let c := l x/l e
    have null : l (x-c • e)=0 := by
      rw [map_sub,map_smul,smul_eq_mul,show c=l x/l e from rfl,div_mul_cancel₀ _ hl,sub_self]
    have u := block (x-c • e) (Z.sub_mem hx (Z.smul_mem c (h he)))
      (fun a => W.sub_mem a (W.smul_mem c he)) ⟨fun _ => kill,fun _ => null⟩
    rw [map_sub,map_smul,kill,smul_zero,sub_zero] at u
    rw [map_add,map_smul,map_smul,u,kill,smul_zero,smul_zero,add_zero]
  obtain ⟨b,hb,a,ha,u⟩ := Submodule.mem_sup.mp v
  refine ⟨a,ha,fun f bf => ?_⟩
  have w := congrArg f u
  rwa [map_add,map_add,LinearMap.mem_ker.mp (bf hb),zero_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at w

end
end Route04.Marks
end

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule Function Route04
open scoped BigOperators Classical

/-- Poincare duality expressed through the two faces of a simplex. -/
def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let a := 2*(d-k)
  let b := 2*k
  let m := a+b
  let closed := fun N (Y : Set (HSpace N)) j (v : Dual ℚ (Chain j (HSpace N))) =>
    ∀ c, ChainIn Y c → v (boundary j c)=0
  let face := fun j (h : Fin (j+1) → Fin (m+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex m))
  let i := face a (fun u => ⟨u.val,by omega⟩)
  let j := face b (fun u => ⟨a+u.val,by omega⟩)
  let P := fun (E : Type) [TopologicalSpace E] (N : ℕ) (F : C(E,HSpace n)) (G : C(E,HSpace N))
      (v : Dual ℚ (Chain a (HSpace n))) (f : Dual ℚ (Chain b (HSpace N))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex m E =>
      v (Finsupp.single (F.comp (s.comp i)) 1) * f (Finsupp.single (G.comp (s.comp j)) 1))
  let p := P _ n (ContinuousMap.id _) (ContinuousMap.id _)
  ∀ u : Chain m (HSpace n), ChainIn X u → IsCycle u → (¬∃ c, ChainIn X c ∧ boundary m c=u) →
  ∀ x ∈ span ℚ {c : Chain b (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c},
    ∃ v, closed n X a v ∧ ∀ f, closed n X b f → p v f u=f x

/-- Vanishing of a complementary pairing on top algebraic correspondences. -/
def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let a := 2*(d-k)
  let b := 2*k
  let m := a+b
  let closed := fun N (Y : Set (HSpace N)) j (v : Dual ℚ (Chain j (HSpace N))) =>
    ∀ c, ChainIn Y c → v (boundary j c)=0
  let W := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain b (HSpace N) | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ η, OffDiagonalTest Y d k η → period η c=0}
  let face := fun j (h : Fin (j+1) → Fin (m+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex m))
  let i := face a (fun u => ⟨u.val,by omega⟩)
  let j := face b (fun u => ⟨a+u.val,by omega⟩)
  let P := fun (E : Type) [TopologicalSpace E] (N : ℕ) (F : C(E,HSpace n)) (G : C(E,HSpace N))
      (v : Dual ℚ (Chain a (HSpace n))) (f : Dual ℚ (Chain b (HSpace N))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex m E =>
      v (Finsupp.single (F.comp (s.comp i)) 1) * f (Finsupp.single (G.comp (s.comp j)) 1))
  let p := P _ n (ContinuousMap.id _) (ContinuousMap.id _)
  ∀ u : Chain m (HSpace n), ChainIn X u → IsCycle u → (¬∃ c, ChainIn X c ∧ boundary m c=u) →
  ∀ x∈W n X, ∀ v, closed n X a v → (∀ f, closed n X b f → p v f u=f x) →
  ∀ N r Y, SmoothProj N d Y →
  let E := HSpace N × (Fin r → HSpace n)
  ∀ T : Set E, (∀ z∈T, z.1∈Y ∧ ∀ i, z.2 i∈X) →
  (∃ (M : ℕ) (h : Fin (M+1) ≃ Fin (N+1) × (Fin r → Fin (n+1))),
        SmallSupport M d ((fun z : E => fun ij =>
          z.1 ((h ij.1).1,(h ij.2).1) * ∏ i, z.2 i ((h ij.1).2 i,(h ij.2).2 i)) '' T)) →
  ∀ w : Chain m E, ChainIn T w → IsCycle w →
  ∀ f, closed N Y b f → W N Y ≤ f.ker →
  ∀ i : Fin r, P E N ⟨fun z => z.2 i,(continuous_apply i).comp continuous_snd⟩
    ⟨Prod.fst,continuous_fst⟩ v f w=0

/-- Neighborhood and dimension control for the finite projection. -/
def H3 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let near := fun (E : Type) [TopologicalSpace E] (D : Set E) =>
    IsCompact D ∧ ∃ O, IsOpen O ∧ D ⊆ O ∧ ∃ r : E → E,
      ContinuousOn r O ∧ MapsTo r O D ∧ ∀ x ∈ D, r x=x
  ∀ N r Y, 0 < r → SmoothProj N d Y →
  let E := HSpace N × (Fin r → HSpace n)
  ∀ T : Set E, (∀ z∈T, z.1∈Y ∧ ∀ i, z.2 i∈X) →
  (∀ y∈Y, ∃ z : Fin r → HSpace n, ∀ a, (y,a)∈T ↔ ∃ h : Equiv.Perm (Fin r), a=z ∘ h) →
  (∃ (M : ℕ) (h : Fin (M+1) ≃ Fin (N+1) × (Fin r → Fin (n+1))),
        SmallSupport M d ((fun z : E => fun ij =>
          z.1 ((h ij.1).1,(h ij.2).1) * ∏ i, z.2 i ((h ij.1).2 i,(h ij.2).2 i)) '' T)) →
  near _ Y ∧ near _ T ∧ ∀ U ⊆ Y, SmallSupport N k U →
    near _ U ∧ near _ {a ∈ T | a.1 ∈ U} ∧
      ∃ V ⊆ X, SmallSupport n k V ∧ ∀ a ∈ T, a.1 ∈ U → ∀ i, a.2 i ∈ V

/-- Detection by one ordinary two-mark intersection in either of the two indicated cases. -/
def H4 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let a := 2*(d-k)
  let b := 2*k
  let m := a+b
  let D := fun j => Dual ℚ (Chain j (HSpace n))
  let closed := fun j (v : D j) => ∀ c, ChainIn X c → v (boundary j c)=0
  let face := fun j (h : Fin (j+1) → Fin (m+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex m))
  let i := face a (fun u => ⟨u.val,by omega⟩)
  let j := face b (fun u => ⟨a+u.val,by omega⟩)
  let P := fun (E : Type) [TopologicalSpace E] (F G : C(E,HSpace n)) (v : D a) (f : D b) =>
    Finsupp.linearCombination ℚ (fun s : Simplex m E =>
      v (Finsupp.single (F.comp (s.comp i)) 1) * f (Finsupp.single (G.comp (s.comp j)) 1))
  let p := P _ (ContinuousMap.id _) (ContinuousMap.id _)
  ∃ u : Chain m (HSpace n), ChainIn X u ∧ IsCycle u ∧ (¬∃ c, ChainIn X c ∧ boundary m c=u) ∧
    ∃ e ∈ span ℚ {x : Chain b (HSpace n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}, ∃ l : D b, closed b l ∧ l e ≠ 0 ∧
    ∀ v f, closed a v → closed b f → p v f u ≠ 0 → (p v l u=0 ↔ f e=0) →
    ∃ N r Y, 0 < r ∧ SmoothProj N d Y ∧ SimplyConnectedSpace (↥Y) ∧
    let E := HSpace N × (Fin r → HSpace n)
    let F := fun i : Fin r => (⟨fun z => z.2 i,(continuous_apply i).comp continuous_snd⟩ : C(E,HSpace n))
    ∃ T : Set E, (∀ z∈T, z.1∈Y ∧ ∀ i, z.2 i∈X) ∧
      (∀ y∈Y, ∃ z : Fin r → HSpace n, ∀ a, (y,a)∈T ↔ ∃ h : Equiv.Perm (Fin r), a=z ∘ h) ∧
      (∃ (M : ℕ) (h : Fin (M+1) ≃ Fin (N+1) × (Fin r → Fin (n+1))),
        SmallSupport M d ((fun z : E => fun ij =>
          z.1 ((h ij.1).1,(h ij.2).1) * ∏ i, z.2 i ((h ij.1).2 i,(h ij.2).2 i)) '' T)) ∧
      ∃ w : Chain m E, ChainIn T w ∧ IsCycle w ∧ ∃ c : Fin r, ∑ i, P E (F c) (F i) v f w ≠ 0

section
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1.H3 := by
  intro dual preserve finite detect
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1.H3
  intro n d X smooth k kd
  let L := Chain (2*k) (HSpace n)
  let B := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b=c}
  let near := fun (E : Type) [TopologicalSpace E] (D : Set E) =>
    IsCompact D ∧ ∃ O, IsOpen O ∧ D ⊆ O ∧ ∃ r : E → E,
      ContinuousOn r O ∧ MapsTo r O D ∧ ∀ x ∈ D, r x=x
  let W := fun N (Y : Set (HSpace N)) =>
    span ℚ {c : Chain (2*k) (HSpace N) | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ η, OffDiagonalTest Y d k η → period η c=0}
  let Z := span ℚ {c : L | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let inc := fun x : L => {v : L | ∃ (N r : ℕ) (Y : Set (HSpace N)),
    let E := HSpace N × (Fin r → HSpace n)
    let push := fun m (f : C(E,HSpace m)) =>
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) E => f.comp s)
    ∃ T : Set E, 0 < r ∧ SmoothProj N d Y ∧ SimplyConnectedSpace (↥Y) ∧
      near _ Y ∧ near _ T ∧ ((∀ a ∈ T, a.1 ∈ Y) ∧ ∀ y ∈ Y, ∃ z : Fin r → HSpace n, ∀ u,
        (y,u) ∈ T ↔ ∃ e : Equiv.Perm (Fin r), u=z ∘ e) ∧
      (∀ a ∈ T, ∀ i, a.2 i ∈ X) ∧ (∀ U ⊆ Y, SmallSupport N k U →
        near _ U ∧ near _ {a ∈ T | a.1 ∈ U} ∧
        ∃ V ⊆ X, SmallSupport n k V ∧ ∀ a ∈ T, a.1 ∈ U → ∀ i, a.2 i ∈ V) ∧
      ∃ a, ChainIn T a ∧ IsCycle a ∧
        (x ∈ W n X → ∃ b ∈ W N Y, push N ⟨Prod.fst,continuous_fst⟩ a-b ∈ B N Y) ∧
        (∑ i : Fin r, push n ⟨fun u => u.2 i,(continuous_apply i).comp continuous_snd⟩) a=v}
  let a := 2*(d-k)
  let b := 2*k
  have sub : W n X ≤ Z := by
    apply span_le.mpr
    rintro x ⟨i,s,c,_⟩
    exact subset_span ⟨i,s,c⟩
  have closed {N : ℕ} {Y : Set (HSpace N)} {f : Dual ℚ (Chain b (HSpace N))}
      (g : B N Y ≤ f.ker) : ∀ c, ChainIn Y c → f (boundary b c)=0 :=
    fun c hc => LinearMap.mem_ker.mp (g (subset_span ⟨c,hc,rfl⟩))
  obtain ⟨u,iu,cu,nu,e,he,l,cl,nl,hits⟩ := detect n d X smooth k kd
  have lift (x : L) (_hx : x∈Z) (y : L) (hy : y∈Z) (wy : x ∈ W n X → y ∈ W n X)
      (f : Dual ℚ L) (bf : B n X ≤ f.ker) (fy : f y ≠ 0) (g : l y=0 ↔ f e=0) :
      ∃ o ∈ span ℚ (inc x), f o ≠ 0 := by
    obtain ⟨v,cv,pair⟩ := dual n d X smooth k kd u iu cu nu y hy
    obtain ⟨N,r,Y,hr,sy,sc,T,onT,perm,alg,w,iw,cw,c,value⟩ :=
      hits v f cv (closed bf) (by rw [pair f (closed bf)]; exact fy)
        (by rw [pair l cl]; exact g)
    obtain ⟨ny,nt,small⟩ := finite n d X smooth k kd N r Y hr sy T onT perm alg
    let E := HSpace N × (Fin r → HSpace n)
    let F := fun i : Fin r => (⟨fun z => z.2 i,(continuous_apply i).comp continuous_snd⟩ : C(E,HSpace n))
    let G : C(E,HSpace N) := ⟨Prod.fst,continuous_fst⟩
    let push := fun m (U : C(E,HSpace m)) =>
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex b E => U.comp s)
    have mc : MapsTo (F c) T X := fun z hz => (onT z hz).2 c
    obtain ⟨z,iz,cz,mark⟩ := Marks.mark a b (F c) mc v cv w iw cw
    have diagonal : x ∈ W n X → ∃ b' ∈ W N Y, push N G z-b' ∈ B N Y := by
      intro h
      have r' : push N G z ∈ B N Y ⊔ W N Y := by
        apply Orbit.separate_span
        intro q bq wq
        exact (mark N G q).trans
          (preserve n d X smooth k kd u iu cu nu y (wy h) v cv pair
            N r Y sy T onT alg w iw cw q (closed bq) wq c)
      obtain ⟨j,hj,b',hb',z'⟩ := Submodule.mem_sup.mp r'
      exact ⟨b',hb',by rw [← z',add_sub_cancel_right]; exact hj⟩
    let A := ∑ i : Fin r, push n (F i)
    have cover : A z ∈ inc x :=
      ⟨N,r,Y,T,hr,sy,sc,ny,nt,⟨fun a h => (onT a h).1,perm⟩,
        fun a h => (onT a h).2,small,z,iz,cz,diagonal,rfl⟩
    refine ⟨A z,subset_span cover,?_⟩
    unfold A
    rw [LinearMap.sum_apply,map_sum]
    intro h
    apply value
    exact (Finset.sum_congr rfl (fun i _ => (mark n (F i) f).symm)).trans h
  let J : Ideal ℚ := ⊥
  refine ⟨0,0,ℚ,inferInstance,inferInstance,J,0,LinearMap.id,e,l,0,0,he,nl,
    J.zero_mem,by simp [J],by simp,?_⟩
  intro x hx t _
  obtain ⟨z,hz,eq⟩ := Marks.two_tests (B n X) Z (W n X) (span ℚ (inc x)) sub
    x hx e he l nl (lift x hx) ((t:ℚ)+1)
  refine ⟨z,hz,fun f bf => ?_⟩
  simpa using eq f bf

end
end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1
end
