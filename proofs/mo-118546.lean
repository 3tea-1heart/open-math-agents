import OMAStatements.S_mo_118546

open OMA.S_mo_118546 Filter Hyperreal Polynomial
open scoped Topology SchwartzMap LineDeriv ContDiff
noncomputable section
namespace Division118546

/-!
对非零多项式 p，先证明若 p fᵢ 在 Schwartz 空间趋于零，则 fᵢ 也趋于零。
因此乘法映射在像上有连续逆，Hahn–Banach 延拓给出缓增分布的除法。
最后在测试函数一侧作 Fourier 变换，并逐项计算原算子的转置。

核心估计用实数序列的超积表述。对取值点序列 x，取由 2 + ‖x‖ 的各次幂控制的
凸子环 B。B.Tiny 表示乘以 B 中任何元素后仍为无穷小。若估计在 x 处失败，
就按 x 满足的多项式等式构成的理想取极大反例。代表元构造在保留这些等式的
同时，使另一个很小的多项式值变为零。由极大性，新点处的各阶导数都满足估计，
沿两点间的线段作 Taylor 展开即可回到原来的点序列。
-/

abbrev U : Filter ℕ := hyperfilter ℕ

theorem seq_eq {f g : ℕ → ℝ} : ofSeq f = ofSeq g ↔ f =ᶠ[U] g :=
  Germ.coe_eq

theorem ivt (p : ℝ*[X]) {a b : ℝ*} (h : p.eval a * p.eval b < 0) :
    ∃ c ∈ Set.uIcc a b, p.eval c = 0 := by
  have lift : ∃ F : ℕ → ℝ → ℝ, (∀ i, Continuous (F i)) ∧
      ∀ u : ℕ → ℝ, p.eval (ofSeq u) = ofSeq (fun i => F i (u i)) := by
    clear h
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨f,hf,ef⟩ := hp
      obtain ⟨g,hg,eg⟩ := hq
      refine ⟨fun i x => f i x + g i x, fun i => (hf i).add (hg i), fun u => ?_⟩
      rw [eval_add, ef, eg]
      rfl
    | monomial n r =>
      obtain ⟨t,rfl⟩ := ofSeq_surjective r
      refine ⟨fun i x => t i * x^n, fun i => by fun_prop, fun u => ?_⟩
      rw [eval_monomial]
      rfl
  obtain ⟨F, hc, he⟩ := lift
  obtain ⟨s,rfl⟩ := ofSeq_surjective a
  obtain ⟨t,rfl⟩ := ofSeq_surjective b
  rw [he, he] at h
  have e : ∀ᶠ i in U, ∃ c ∈ Set.uIcc (s i) (t i), F i c = 0 := by
    filter_upwards [ofSeq_lt_ofSeq.mp
      (show ofSeq (fun i => F i (s i) * F i (t i)) < ofSeq (fun _ => 0) from h)] with i hi
    apply intermediate_value_uIcc (f := F i) (a := s i) (b := t i) (hc i).continuousOn
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp hi with h|h <;> grind
  obtain ⟨u,hum,hu⟩ := eventually_iff_exists_mem.mp e
  choose! c hc' using hu
  refine ⟨ofSeq c, ?_, ?_⟩
  · rw [Set.uIcc, Set.mem_Icc]
    exact ⟨ofSeq_le_ofSeq.mpr (show ∀ᶠ i in U, min (s i) (t i) ≤ c i from
      (show ∀ᶠ i in U, i ∈ u from hum).mono fun i hi => (hc' i hi).1.1),
      ofSeq_le_ofSeq.mpr (show ∀ᶠ i in U, c i ≤ max (s i) (t i) from
      (show ∀ᶠ i in U, i ∈ u from hum).mono fun i hi => (hc' i hi).1.2)⟩
  · rw [he]
    exact seq_eq.mpr (show (fun i => F i (c i)) =ᶠ[U] fun _ => 0 from
      (show ∀ᶠ i in U, i ∈ u from hum).mono fun i hi => (hc' i hi).2)

structure Cut where
  O : Subring ℝ*
  real : ∀ c : ℝ, ofReal c ∈ O
  down : ∀ {a b : ℝ*}, |a| ≤ |b| → b ∈ O → a ∈ O

namespace Cut
variable (B : Cut)

def Tiny (a : ℝ*) := ∀ b ∈ B.O, |a*b| < 1

variable {B} {x y z : ℝ*}

lemma Tiny.mono (h : B.Tiny y) (e : |x| ≤ |y|) : B.Tiny x := by
  intro b hb
  refine lt_of_le_of_lt ?_ (h b hb)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right e (abs_nonneg _)

lemma Tiny.mul (h : B.Tiny x) (e : y ∈ B.O) : B.Tiny (x*y) := by
  intro b hb
  rw [mul_assoc]
  exact h _ (B.O.mul_mem e hb)

lemma Tiny.lt (h : B.Tiny x) : |x| < 1 := by simpa using h 1 B.O.one_mem

lemma Tiny.mem (h : B.Tiny x) : x ∈ B.O :=
  B.down (by simpa using h.lt.le) B.O.one_mem

lemma Tiny.neg (h : B.Tiny x) : B.Tiny (-x) := h.mono (by rw [abs_neg])

lemma Tiny.add (h : B.Tiny x) (g : B.Tiny y) : B.Tiny (x+y) := by
  have hh := B.O.add_mem B.O.one_mem B.O.one_mem
  rcases le_total |x| |y| with e|e
  · apply (g.mul hh).mono
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ*) < 1 + 1)]
    exact (abs_add_le _ _).trans (by linarith)
  · apply (h.mul hh).mono
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ*) < 1 + 1)]
    exact (abs_add_le _ _).trans (by linarith)

lemma Tiny.sub (h : B.Tiny x) (g : B.Tiny y) : B.Tiny (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma tiny_zero (B : Cut) : B.Tiny 0 := by intro b _; simp

lemma Tiny.ne_one (h : B.Tiny x) : x ≠ 1 := by
  rintro rfl; simpa using h.lt

lemma not_tiny (h : ¬ B.Tiny x) : x ≠ 0 ∧ x⁻¹ ∈ B.O := by
  have hx : x ≠ 0 := by rintro rfl; exact h B.tiny_zero
  unfold Tiny at h
  push Not at h
  obtain ⟨b,hb,he⟩ := h
  rw [abs_mul] at he
  exact ⟨hx,B.down (by rw [abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr hx), mul_comm]; exact he) hb⟩

lemma Tiny.abs (h : B.Tiny x) : B.Tiny |x| := h.mono (by rw [abs_abs])

lemma Tiny.abs_le (h : B.Tiny y) (e : |x| ≤ y) : B.Tiny x :=
  h.mono (e.trans (le_abs_self _))

lemma abs_mem (h : x ∈ B.O) : |x| ∈ B.O :=
  B.down (by rw [abs_abs]) h

lemma le_mem (e : |x| ≤ y) (h : y ∈ B.O) : x ∈ B.O :=
  B.down (e.trans (le_abs_self _)) h

end Cut

namespace Cut
variable {B : Cut} {K : Subfield ℝ*} (hK : ∀ a ∈ K, a ∈ B.O)
  {x d : ℝ*}

include hK in
lemma ev_mem (hx : x ∈ B.O) (p : K[X]) : aeval x p ∈ B.O := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hK _ a.property
  | add _ _ u v => rw [map_add]; exact B.O.add_mem u v
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact B.O.mul_mem ih hx

include hK in
lemma expansion (hx : x ∈ B.O) (hd : d ∈ B.O) (p : K[X]) :
    ∃ r ∈ B.O, aeval (x+d) p = aeval x p + aeval x (derivative p)*d + r*d^2 := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, B.O.zero_mem, by simp⟩
  | add _ _ u v =>
    obtain ⟨r,hr,er⟩ := u
    obtain ⟨s,hs,es⟩ := v
    refine ⟨r+s,B.O.add_mem hr hs,?_⟩
    simp only [map_add, er, es]
    ring
  | monomial n a ih =>
    obtain ⟨r,hr,er⟩ := ih
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X]
    refine ⟨aeval x (derivative (C a * X ^ n)) + r*(x+d),
      B.O.add_mem (ev_mem hK hx _) (B.O.mul_mem hr (B.O.add_mem hx hd)), ?_⟩
    rw [map_mul, er]
    simp only [map_mul, map_add, map_one, aeval_X]
    ring

include hK in
lemma near_root (hx : x ∈ B.O) (p : K[X]) (hp : B.Tiny (aeval x p))
    (hd : ¬ B.Tiny (aeval x (derivative p))) :
    ∃ y : ℝ*, B.Tiny (x-y) ∧ aeval y p = 0 := by
  by_cases h : aeval x p = 0
  · exact ⟨x,by rw [sub_self]; exact B.tiny_zero,h⟩
  obtain ⟨hne, hi⟩ := not_tiny hd
  let b := -(1+1 : ℝ*) * (aeval x (derivative p))⁻¹
  have hb := B.O.mul_mem (B.O.neg_mem (B.O.add_mem B.O.one_mem B.O.one_mem)) hi
  have ht : B.Tiny (aeval x p*b) := hp.mul hb
  obtain ⟨r,hr,er⟩ := expansion hK hx ht.mem p
  have hneg : aeval x p * aeval (x + aeval x p*b) p < 0 := by
    have hv : aeval x (derivative p) * b = -(1+1) := by
      dsimp [b]; rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
    rw [er, mul_left_comm (aeval x (derivative p)), hv]
    have hlt := lt_of_le_of_lt (le_abs_self _) (hp.mul (B.O.mul_mem hr (B.O.pow_mem hb 2))).lt
    convert mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) (sub_neg.mpr hlt) using 1
    ring
  simp only [← eval_map_algebraMap] at hneg
  obtain ⟨y,hy,ey⟩ := ivt _ hneg
  refine ⟨y, ht.mono ?_, by rwa [eval_map_algebraMap] at ey⟩
  rw [Set.mem_uIcc, eval_map_algebraMap] at hy
  rw [abs_le]; constructor <;> rcases hy with h' | h' <;>
    linarith [le_abs_self (aeval x p*b), neg_le_abs (aeval x p*b)]

/- 取使函数值为无穷小的最低次非零多项式。其导数值可逆，故附近有根。
对该多项式取余后，极小性保证添入此根得到的子域仍包含在凸子环中。 -/
include hK in
lemma lift_point (maxK : ∀ L : Subfield ℝ*, (∀ a ∈ L, a ∈ B.O) → K ≤ L → L ≤ K)
    (hx : x ∈ B.O) : ∃ y ∈ K, B.Tiny (x-y) := by
  classical
  have finish (y : ℝ*) (hy : B.Tiny (x-y))
      (he : ∀ p : K[X], aeval y p ≠ 0 → ¬ B.Tiny (aeval y p)) :
      ∃ y ∈ K, B.Tiny (x-y) := by
    let L := IntermediateField.adjoin K ({y} : Set ℝ*)
    have hm : y ∈ L.toSubfield := IntermediateField.mem_adjoin_simple_self K y
    refine ⟨y, maxK L.toSubfield ?_ ?_ hm, hy⟩
    · intro a ha
      obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := y) a).mp ha
      by_cases e : aeval y q = 0
      · simp [e]
      have ym : y ∈ B.O := by simpa using B.O.sub_mem hx hy.mem
      rw [div_eq_mul_inv]
      exact B.O.mul_mem (ev_mem hK ym p) (not_tiny (he q e)).2
    · intro a ha
      exact L.algebraMap_mem (⟨a,ha⟩ : K)
  by_cases ex : ∃ p : K[X], p ≠ 0 ∧ B.Tiny (aeval x p)
  · obtain ⟨p,⟨hp,ht⟩,minp⟩ := WellFounded.has_min (measure (fun q : K[X] => q.natDegree)).wf
      {p | p ≠ 0 ∧ B.Tiny (aeval x p)} ex
    have small (q : K[X]) (hq : q.natDegree < p.natDegree) (hn : q ≠ 0) :
        ¬ B.Tiny (aeval x q) := fun h => minp q ⟨hn,h⟩ hq
    have hd : p.natDegree ≠ 0 := by
      intro h
      have ep := eq_C_of_natDegree_eq_zero h
      have hc : p.coeff 0 ≠ 0 := by intro hc; rw [hc,map_zero] at ep; contradiction
      rw [ep,aeval_C] at ht
      apply (ht.mul (hK _ (K.inv_mem (p.coeff 0).property))).ne_one
      exact mul_inv_cancel₀ (show (p.coeff 0 : ℝ*) ≠ 0 from fun he => hc (Subtype.ext he))
    obtain ⟨y,hy,ey⟩ := near_root hK hx p ht
      (small _ (natDegree_derivative_lt hd) (derivative_ne_zero.mpr hd))
    apply finish y hy
    intro q hq htq
    have er : aeval y (q % p) = aeval y q := by
      simpa only [map_add,map_mul,ey,zero_mul,add_zero] using
        congrArg (aeval y) (EuclideanDomain.mod_add_div q p)
    have hn : q % p ≠ 0 := by intro e; rw [e,map_zero] at er; exact hq er.symm
    apply small _ (natDegree_mod_lt q hd) hn
    have ym : y ∈ B.O := by simpa using B.O.sub_mem hx hy.mem
    obtain ⟨r,hr,e⟩ := expansion hK ym hy.mem (q % p)
    rw [show y + (x-y) = x by ring, er] at e
    rw [e, sq, mul_comm r, mul_comm (aeval y (derivative _))]
    exact (htq.add (hy.mul (ev_mem hK ym _))).add ((hy.mul hy.mem).mul hr)
  · exact finish x (by rw [sub_self]; exact B.tiny_zero)
      fun p hp ht => ex ⟨p,by intro e; rw [e,map_zero] at hp; contradiction,ht⟩

lemma representatives (B : Cut) : ∃ K : Subfield ℝ*, (∀ a ∈ K, a ∈ B.O) ∧
    (∀ r : ℝ, ofReal r ∈ K) ∧ ∀ x ∈ B.O, ∃ y ∈ K, B.Tiny (x-y) := by
  let f := Hyperreal.coeRingHom.toRingHom
  have hs : ∀ a ∈ f.fieldRange, a ∈ B.O := by rintro _ ⟨x,rfl⟩; exact B.real x
  obtain ⟨K,hf,hK,hm⟩ := zorn_le_nonempty₀ {L : Subfield ℝ* | ∀ a ∈ L, a ∈ B.O}
    (by
      intro c hc hchain L hL
      refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
      intro a ha
      obtain ⟨M,hM,ha⟩ := (Subfield.mem_sSup_of_directedOn ⟨L,hL⟩ hchain.directedOn).mp ha
      exact hc hM a ha) _ hs
  exact ⟨K,hK,fun r => hf (RingHom.mem_fieldRange_self f r),
    fun _ hx => lift_point hK (fun L h => hm (y := L) h) hx⟩

end Cut

namespace Cut
variable {B : Cut} {q : ℝ*}

/-- 在原有数量级和给定的无穷小量之间再取一层凸子环。 -/
def fine (h : B.Tiny q) : Cut where
  O := {
    carrier := {r | ∀ m : ℕ, B.Tiny (q*r^m)}
    one_mem' := fun m => by simpa using h
    zero_mem' := fun m => h.mul (B.O.pow_mem B.O.zero_mem m)
    add_mem' := by
      intro x y hx hy m
      have hh := B.O.pow_mem (B.O.add_mem B.O.one_mem B.O.one_mem) m
      rcases le_total |x| |y| with e|e
      · apply ((hy m).mul hh).mono
        rw [mul_assoc, ← mul_pow, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ*) < 1+1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (by linarith)) _) (abs_nonneg _)
      · apply ((hx m).mul hh).mono
        rw [mul_assoc, ← mul_pow, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ*) < 1+1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (by linarith)) _) (abs_nonneg _)
    mul_mem' := by
      intro x y hx hy m
      rcases le_total |x| |y| with e|e
      · apply (hy (2*m)).mono
        rw [pow_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, sq]
        gcongr
      · apply (hx (2*m)).mono
        rw [pow_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_pow, sq]
        gcongr
    neg_mem' := by
      intro x hx m
      apply (hx m).mono
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg]
  }
  real := fun c m => h.mul (B.O.pow_mem (B.real c) m)
  down := by
    intro x y e hy m
    apply (hy m).mono
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    gcongr

lemma mem_fine (h : B.Tiny q) {a} (ha : a ∈ B.O) : a ∈ (fine h).O :=
  fun m => h.mul (B.O.pow_mem ha m)

lemma tiny_fine (h : B.Tiny q) : (fine h).Tiny q :=
  fun a ha => by simpa using (ha 1).lt

lemma pow_ratio (h : B.Tiny q) {d : ℝ*} (hd : (fine h).Tiny d) :
    ∃ m : ℕ, d^m*q⁻¹ ∈ B.O := by
  by_cases e : d = 0
  · exact ⟨1,by simp [e]⟩
  have hn : ¬ ∀ m : ℕ, B.Tiny (q*d⁻¹^m) :=
    fun he => (hd.mul (show d⁻¹ ∈ (fine h).O from he)).ne_one (mul_inv_cancel₀ e)
  obtain ⟨m,hm⟩ := not_forall.mp hn
  exact ⟨m,by simpa [mul_inv_rev] using (not_tiny hm).2⟩

end Cut

variable {n : ℕ}

def sz {F : Type} [Norm F] (u : ℕ → F) : ℝ* := ofSeq fun i => ‖u i‖

section Size
variable {F : Type} [NormedAddCommGroup F] {u v : ℕ → F} {a b : ℕ → ℂ}
lemma sz_nn (u : ℕ → F) : 0 ≤ sz u :=
  ofSeq_le_ofSeq.mpr (Eventually.of_forall fun _ => norm_nonneg _)
lemma sz_le (u v : ℕ → F) : sz (u+v) ≤ sz u + sz v :=
  ofSeq_le_ofSeq.mpr (Eventually.of_forall fun _ => norm_add_le _ _)
lemma sz_sub (u v : ℕ → F) : sz (u-v) ≤ sz u + sz v :=
  ofSeq_le_ofSeq.mpr (Eventually.of_forall fun _ => norm_sub_le _ _)
lemma sz_mul (a b : ℕ → ℂ) : sz (a*b) = sz a * sz b :=
  seq_eq.mpr (Eventually.of_forall fun i => norm_mul (a i) (b i))
lemma sz_real (u : ℕ → ℝ) : sz u = |ofSeq u| :=
  seq_eq.mpr (Eventually.of_forall fun _ => Real.norm_eq_abs _)
lemma sz_zero : sz u = 0 ↔ ∀ᶠ i in U, u i = 0 := by
  change ofSeq (fun i => ‖u i‖) = ofSeq (fun _ => 0) ↔ _
  rw [seq_eq]; simp [EventuallyEq]
lemma sz_add_mem {B : Cut} (h : sz u ∈ B.O) (g : sz v ∈ B.O) : sz (u+v) ∈ B.O :=
  Cut.le_mem (by rw [abs_of_nonneg (sz_nn _)]; exact sz_le _ _) (B.O.add_mem h g)
lemma sz_tiny {B : Cut} {z} (h : B.Tiny z) (e : sz u ≤ z) : B.Tiny (sz u) :=
  h.abs_le (by rw [abs_of_nonneg (sz_nn _)]; exact e)
lemma sz_tiny_add {B : Cut} (h : B.Tiny (sz u)) (g : B.Tiny (sz v)) : B.Tiny (sz (u+v)) :=
  sz_tiny (h.add g) (sz_le _ _)
end Size

def ev (x : ℕ → E n) : MvPolynomial (Fin n) ℝ →+* ℝ* where
  toFun p := ofSeq (fun i => MvPolynomial.eval (x i) p)
  map_zero' := seq_eq.mpr (Eventually.of_forall fun _ => map_zero _)
  map_one' := seq_eq.mpr (Eventually.of_forall fun _ => map_one _)
  map_mul' p q := seq_eq.mpr (Eventually.of_forall fun _ => map_mul _ p q)
  map_add' p q := seq_eq.mpr (Eventually.of_forall fun _ => map_add _ p q)

lemma ev_C (x : ℕ → E n) (r : ℝ) : ev x (MvPolynomial.C r) = ofReal r :=
  seq_eq.mpr (Eventually.of_forall fun i => MvPolynomial.eval_C (f := x i) r)
lemma ev_X (x : ℕ → E n) (j : Fin n) :
    ev x (MvPolynomial.X j) = ofSeq fun i => x i j :=
  seq_eq.mpr (Eventually.of_forall fun i => MvPolynomial.eval_X (f := x i) j)

lemma coord_mem {B : Cut} {x : ℕ → E n} (h : sz x ∈ B.O) (j : Fin n) :
    ofSeq (fun i => x i j) ∈ B.O :=
  Cut.le_mem (by rw [← sz_real]; exact ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i => norm_le_pi_norm (x i) j)) h

/-- 逐坐标选取同一个代表域中的代表元，因而能同时保留所有实多项式关系。 -/
lemma perturb {B : Cut} {x : ℕ → E n} (hx : sz x ∈ B.O) :
    ∃ y : ℕ → E n, B.Tiny (sz (x-y)) ∧
      ∀ p : MvPolynomial (Fin n) ℝ, B.Tiny (ev x p) → ev y p = 0 := by
  classical
  obtain ⟨K,hK,hr,hl⟩ := B.representatives
  choose z hz he using fun j => hl _ (coord_mem hx j)
  choose t ht using fun j => ofSeq_surjective (z j)
  let y : ℕ → E n := fun i j => t j i
  have hdel (j : Fin n) : B.Tiny (ofSeq fun i => x i j - y i j) := by
    change B.Tiny (ofSeq (fun i => x i j) - ofSeq (t j))
    rw [ht]; exact he j
  refine ⟨y,?_,?_⟩
  · have s : B.Tiny (∑ j, sz (fun i => x i j - y i j)) := by
      generalize (Finset.univ : Finset (Fin n)) = l
      induction l using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact B.tiny_zero
      | @insert j l hj ih =>
        rw [Finset.sum_insert hj, sz_real]; exact (hdel j).abs.add ih
    apply sz_tiny s
    have eq : ∑ j, sz (fun i => x i j - y i j) =
        ofSeq (fun i => ∑ j, ‖x i j - y i j‖) := by
      generalize (Finset.univ : Finset (Fin n)) = l
      induction l using Finset.induction_on with
      | empty => simp; rfl
      | @insert j l hj ih =>
        simp only [Finset.sum_insert hj,ih]; rfl
    rw [eq]
    apply ofSeq_le_ofSeq.mpr
    refine Eventually.of_forall fun i => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro j
    exact Finset.single_le_sum (f := fun k => ‖x i k - y i k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · have aux (p : MvPolynomial (Fin n) ℝ) : ev y p ∈ K ∧ B.Tiny (ev x p - ev y p) := by
      induction p using MvPolynomial.induction_on with
      | C r => rw [ev_C,ev_C,sub_self]; exact ⟨hr r,B.tiny_zero⟩
      | add p q hp hq =>
        rw [map_add,map_add,add_sub_add_comm]
        exact ⟨K.add_mem hp.1 hq.1,hp.2.add hq.2⟩
      | mul_X p j hp =>
        have hj : ev y (MvPolynomial.X j) ∈ K := by
          rw [ev_X]; change ofSeq (t j) ∈ K; rw [ht]; exact hz j
        rw [map_mul,map_mul]
        refine ⟨K.mul_mem hp.1 hj,?_⟩
        rw [ev_X,ev_X,show ∀ a b c d : ℝ*, a*b-c*d = (a-c)*b+(b-d)*c by intros;ring]
        exact (hp.2.mul (coord_mem hx j)).add ((hdel j).mul (hK _ hp.1))
    intro p hp
    obtain ⟨hk,hd⟩ := aux p
    have hs : B.Tiny (ev y p) := by simpa using hp.sub hd
    by_contra h
    exact (hs.mul (hK _ (K.inv_mem hk))).ne_one (mul_inv_cancel₀ h)

def coord (j : Fin n) : E n → ℂ := fun x => x j
def diff (v : E n) (p : E n → ℂ) := fun x => fderiv ℝ p x v

inductive Pol : (E n → ℂ) → Prop
| const (c : ℂ) : Pol (fun _ => c)
| add {p q} : Pol p → Pol q → Pol (p+q)
| step {p} (j : Fin n) : Pol p → Pol (p*coord j)

namespace Pol
variable {p q : E n → ℂ}

lemma mul (h : Pol p) (g : Pol q) : Pol (p*q) := by
  induction g with
  | const c =>
    induction h with
    | const a => exact .const (a*c)
    | add _ _ ha hb => rw [add_mul]; exact ha.add hb
    | step j _ ha => rw [mul_right_comm]; exact .step j ha
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | step j _ ha => rw [← mul_assoc]; exact .step j ha

lemma var (j : Fin n) : Pol (coord j) := by
  simpa only [one_mul] using (Pol.step j (show Pol (1 : E n → ℂ) from .const 1))

lemma pow (h : Pol p) (k : ℕ) : Pol (p^k) := by
  induction k with
  | zero => rw [pow_zero]; exact .const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma temp (h : Pol p) : p.HasTemperateGrowth := by
  induction h with
  | const c => exact Function.HasTemperateGrowth.const _
  | add _ _ a b => exact a.add b
  | step j _ a =>
    exact a.mul (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ)).hasTemperateGrowth

lemma df (h : Pol p) : Differentiable ℝ p := h.temp.1.differentiable (by simp)

lemma diff_const (v : E n) (c : ℂ) : diff v (fun _ => c) = 0 := by
  ext1 x; simp [diff]

lemma diff_add (h : Pol p) (g : Pol q) (v : E n) :
    diff v (p+q) = diff v p + diff v q := by
  ext1 x; simp only [diff, fderiv_add (h.df x) (g.df x), add_apply,Pi.add_apply]

lemma diff_step (h : Pol p) (j : Fin n) (v : E n) :
    diff v (p*coord j) = diff v p * coord j + p * (fun _ => coord j v) := by
  have e : fderiv ℝ (coord j) = fun _ =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ) := by
    ext1 x
    exact (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ)).hasFDerivAt.fderiv
  ext1 x
  simp only [diff, fderiv_mul (h.df x) ((var j).df x),e,
    add_apply, smul_apply, Pi.add_apply,Pi.mul_apply,
    smul_eq_mul]
  change p x * coord j v + coord j x * _ = _
  ring

lemma der (h : Pol p) (v : E n) : Pol (diff v p) := by
  induction h with
  | const c => rw [diff_const]; exact .const 0
  | add a b ha hb => rw [diff_add a b]; exact ha.add hb
  | step j a ha => rw [diff_step a]; exact (ha.step j).add (a.mul (.const _))

lemma rep (h : Pol p) : ∃ a b : MvPolynomial (Fin n) ℝ,
    ∀ z, (p z).re = MvPolynomial.eval z a ∧ (p z).im = MvPolynomial.eval z b := by
  induction h with
  | const c => exact ⟨MvPolynomial.C c.re,MvPolynomial.C c.im,fun _ => by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a,b,he⟩ := ha
    obtain ⟨c,d,hf⟩ := hb
    exact ⟨a+c,b+d,fun z => by simp [(he z).1,(he z).2,(hf z).1,(hf z).2]⟩
  | step j _ ha =>
    obtain ⟨a,b,he⟩ := ha
    exact ⟨a*MvPolynomial.X j,b*MvPolynomial.X j,fun z => by
      simp [coord, (he z).1,(he z).2]⟩

lemma at_mem {B : Cut} {x : ℕ → E n} (hx : sz x ∈ B.O) (h : Pol p) :
    sz (fun i => p (x i)) ∈ B.O := by
  induction h with
  | const c => exact B.real ‖c‖
  | add _ _ a b => exact sz_add_mem a b
  | @step p j _ a =>
    have e : sz (fun i => coord j (x i)) = |ofSeq (fun i => x i j)| := by
      rw [← sz_real]; exact seq_eq.mpr (Eventually.of_forall fun i => Complex.norm_real _)
    rw [show (fun i => (p*coord j) (x i)) = (fun i => p (x i)) * (fun i => coord j (x i)) from rfl,
      sz_mul,e]
    exact B.O.mul_mem a (Cut.abs_mem (coord_mem hx j))

end Pol

abbrev S (n : ℕ) := 𝓢(E n, ℂ)
abbrev Fam (n : ℕ) := ℕ → S n

def val (x : ℕ → E n) (f : Fam n) : ℕ → ℂ := fun i => f i (x i)
def M (p : E n → ℂ) (f : Fam n) : Fam n := fun i => SchwartzMap.smulLeftCLM ℂ p (f i)
def D (v : E n) (f : Fam n) : Fam n := fun i => ∂_{v} (f i)
def Null (f : Fam n) := Tendsto f atTop (𝓝 0)
/-- 存在一个固定非零多项式，使乘积序列趋于零。对方向导数可取原多项式的平方。 -/
def Adm (f : Fam n) := ∃ p : E n → ℂ, Pol p ∧ p ≠ 0 ∧ Null (M p f)

variable {p q : E n → ℂ} {f g : Fam n} {x y : ℕ → E n} {B : Cut}

lemma Mapp (hp : Pol p) (f : Fam n) (i : ℕ) (z : E n) :
    M p f i z = p z * f i z := SchwartzMap.smulLeftCLM_apply_apply hp.temp _ _

lemma Mmul (hp : Pol p) (hq : Pol q) (f : Fam n) :
    M (p*q) f = M p (M q f) := by
  funext i
  ext1 z
  rw [Mapp (hp.mul hq),Mapp hp,Mapp hq,Pi.mul_apply,mul_assoc]

lemma DM (hp : Pol p) (f : Fam n) (v : E n) :
    D v (M p f) = M (diff v p) f + M p (D v f) := by
  funext i
  ext1 z
  have e : (M p f i : E n → ℂ) = p * (f i : E n → ℂ) := funext (Mapp hp f i)
  simp only [Pi.add_apply,add_apply,Mapp (hp.der v),Mapp hp,D,
    SchwartzMap.lineDerivOp_apply_eq_fderiv,e,fderiv_mul (hp.df z) ((f i).differentiableAt),
    diff, smul_apply,smul_eq_mul]
  ring

lemma Null.der (h : Null f) (v : E n) : Null (D v f) := by
  let L := LineDeriv.lineDerivOpCLM ℂ (S n) v
  exact (show Tendsto (fun i => L (f i)) atTop (𝓝 0) by
    simpa only [map_zero] using! (L.continuous.tendsto 0).comp h)

lemma Null.mul (h : Null f) (p : E n → ℂ) : Null (M p f) := by
  let L := SchwartzMap.smulLeftCLM ℂ p
  exact (show Tendsto (fun i => L (f i)) atTop (𝓝 0) by
    simpa only [map_zero] using! (L.continuous.tendsto 0).comp h)

lemma Adm.der (h : Adm f) (v : E n) : Adm (D v f) := by
  obtain ⟨p,hp,hn,h⟩ := h
  refine ⟨p*p,hp.mul hp,?_,?_⟩
  · intro he
    apply hn
    ext1 z
    simpa using congrFun he z
  · have e : M (p*p) (D v f) = M p (D v (M p f)) - M (diff v p) (M p f) := by
      rw [DM hp]
      funext i
      ext1 z
      simp only [Pi.sub_apply,sub_apply,Mapp hp,Mapp (hp.mul hp),
        Pi.add_apply,add_apply,Mapp (hp.der v),Pi.mul_apply]
      ring
    rw [e]
    unfold Null at *
    simpa only [sub_zero] using! Tendsto.sub ((Null.der h v).mul p) (Null.mul h (diff v p))

lemma Adm.mul (h : Adm f) (hq : Pol q) : Adm (M q f) := by
  obtain ⟨p,hp,hn,h⟩ := h
  exact ⟨p,hp,hn,by rw [← Mmul hp hq,mul_comm,Mmul hq hp]; exact h.mul q⟩

def Good (B : Cut) (x : ℕ → E n) := ∀ f : Fam n, Adm f → B.Tiny (sz (val x f))

def jet (k : ℕ) (f : Fam n) (x : ℕ → E n) :=
  fun i => iteratedFDeriv ℝ k (f i) (x i)

lemma sz_sum {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ) :
    ofSeq (fun i => ∑ j ∈ s, a j i) = ∑ j ∈ s, ofSeq (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih]; rfl

lemma jet_tiny (hg : Good B x) (hf : Adm f) (k : ℕ) : B.Tiny (sz (jet k f x)) := by
  let b (j : Fin n) : E n := Pi.single j 1
  let a (r : Fin k → Fin n) (i : ℕ) := jet k f x i (fun m => b (r m))
  have he (r : Fin k → Fin n) : B.Tiny (sz (a r)) := by
    have hi (l : ℕ) (u : Fin l → E n) : Adm (fun i => ∂^{u} (f i)) := by
      induction l with
      | zero => exact hf
      | succ l ih => exact (ih (Fin.tail u)).der (u 0)
    have eq : a r = val x (fun i => ∂^{fun m => b (r m)} (f i)) := by
      funext i; exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv.symm
    rw [eq]; exact hg _ (hi _ _)
  have hs : B.Tiny (∑ r, sz (a r)) := by
    generalize (Finset.univ : Finset (Fin k → Fin n)) = l
    induction l using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact B.tiny_zero
    | insert r l hr ih => rw [Finset.sum_insert hr]; exact (he r).add ih
  apply sz_tiny hs
  unfold sz
  rw [← sz_sum _ (fun r i => ‖a r i‖)]
  apply ofSeq_le_ofSeq.mpr
  refine Eventually.of_forall fun i => ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro m
  let F := (jet k f x i).toMultilinearMap
  have eq : (fun t => ∑ j, m t j • b j) = m := by
    ext t u
    simp [b, Pi.single_apply]
  change ‖F m‖ ≤ _
  rw [← eq, MultilinearMap.map_sum,eq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [MultilinearMap.map_smul_univ,norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => norm_le_pi_norm (m t) (r t))
      (norm_nonneg _)

def Based (B : Cut) (x : ℕ → E n) := sz x ∈ B.O ∧ ∀ a ∈ B.O, ∃ m : ℕ, |a| ≤ (2+sz x)^m

lemma base_exists (x : ℕ → E n) : ∃ B, Based B x := by
  let w := 2 + sz x
  have hw : 2 ≤ w := le_add_of_nonneg_right (sz_nn _)
  have ho : 1 ≤ w := by linarith
  have ho' : 0 ≤ w := by linarith
  let R : Subring ℝ* := {
    carrier := {a | ∃ m : ℕ, |a| ≤ w^m}
    zero_mem' := ⟨0,by simp⟩
    one_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro a b ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨max i j + 1, (abs_add_le _ _).trans ?_⟩
      rw [pow_succ]
      have ha := hi.trans (pow_le_pow_right₀ ho (le_max_left i j))
      have hb := hj.trans (pow_le_pow_right₀ ho (le_max_right i j))
      nlinarith [pow_nonneg ho' (max i j)]
    neg_mem' := by rintro a ⟨i,hi⟩; exact ⟨i,by rwa [abs_neg]⟩
    mul_mem' := by
      rintro a b ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨i+j,by rw [abs_mul,pow_add]; gcongr⟩
  }
  have hc (c : ℝ) : ofReal c ∈ R := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt |c| (by norm_num : (1:ℝ) < 2)
    refine ⟨m,le_trans ?_ (pow_le_pow_left₀ (by norm_num) hw m)⟩
    have e : Hyperreal.coeRingHom |c| ≤ Hyperreal.coeRingHom (2^m) := Hyperreal.coe_le_coe.mpr hm.le
    rw [map_pow,map_ofNat] at e
    rw [← Hyperreal.coe_abs]; exact e
  have hdown : ∀ {a b : ℝ*}, |a| ≤ |b| → b ∈ R → a ∈ R := by
    rintro a b h ⟨m,hm⟩; exact ⟨m,h.trans hm⟩
  exact ⟨⟨R,hc,hdown⟩,⟨1,by rw [pow_one,abs_of_nonneg (sz_nn _)]; dsimp [w]; linarith⟩,fun _ h => h⟩

lemma Based.near (h : Based B x) (hd : B.Tiny (sz (x-y))) : Based B y := by
  have hy : sz y ∈ B.O := by
    have e := sz_sub x (x-y)
    rw [sub_sub_cancel] at e
    exact Cut.le_mem (by rw [abs_of_nonneg (sz_nn _)]; exact e) (B.O.add_mem h.1 hd.mem)
  refine ⟨hy,fun a ha => ?_⟩
  obtain ⟨m,hm⟩ := h.2 _ ha
  refine ⟨2*m,hm.trans ?_⟩
  rw [pow_mul]
  apply pow_le_pow_left₀ (by linarith [sz_nn x])
  have he := sz_le (x-y) y
  rw [sub_add_cancel] at he
  nlinarith [sz_nn y,(le_abs_self _).trans_lt hd.lt]

lemma Null.tiny (hf : Null f) (hx : Based B x) (k : ℕ) : B.Tiny (sz (jet k f x)) := by
  intro a ha
  obtain ⟨m,hm⟩ := hx.2 a ha
  rw [abs_mul,abs_of_nonneg (sz_nn _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (sz_nn _)) ?_
  let eps : ℝ := (3^m : ℝ)⁻¹
  have he (j : ℕ) : ∀ᶠ i in U, SchwartzMap.seminorm ℂ j k (f i) < eps := by
    have h := ((schwartz_withSeminorms ℂ (E n) ℂ).tendsto_nhds f 0).mp hf
      (j,k) eps (by unfold eps; positivity)
    simpa only [sub_zero] using! h.filter_mono Nat.hyperfilter_le_atTop
  change ofSeq (fun i => ‖jet k f x i‖ * (2+‖x i‖)^m) < ofSeq (fun _ => 1)
  apply ofSeq_lt_ofSeq.mpr
  filter_upwards [he 0,he m] with i h0 hm
  have ha (j : ℕ) (hj : SchwartzMap.seminorm ℂ j k (f i) < eps) :
      ‖x i‖^j * ‖jet k f x i‖ * 3^m < 1 := by
    rw [← lt_div_iff₀ (by positivity),one_div]
    exact (SchwartzMap.le_seminorm ℂ j k (f i) (x i)).trans_lt hj
  rcases le_total ‖x i‖ 1 with e|e
  · have h := ha 0 h0
    rw [pow_zero,one_mul] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 2 + ‖x i‖ ≤ 3) _) (norm_nonneg _)) h
  · have h := ha m hm
    rw [mul_comm (‖x i‖^m),mul_assoc,← mul_pow] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 2 + ‖x i‖ ≤ ‖x i‖ * 3) _) (norm_nonneg _)) h

open LineDeriv

def J (k : ℕ) (v : E n) (u : S n) : S n := ∂^{fun _ : Fin k => v} u

lemma Jsucc (k : ℕ) (v : E n) (u : S n) : J (k+1) v u = ∂_{v} (J k v u) := rfl

lemma along (u : S n) (z v : E n) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => u (z+t • v)) = fun t => J k v u (z+t • v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have h : HasDerivAt (fun s : ℝ => z+s • v) v t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add z)
    exact (((J k v u).hasFDerivAt _).comp_hasDerivAt t h).deriv

lemma Jbound (u : S n) (z v : E n) (k : ℕ) :
    ‖J k v u z‖ ≤ ‖iteratedFDeriv ℝ k u z‖ * ‖v‖^k := by
  unfold J
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  simpa using (iteratedFDeriv ℝ k u z).le_opNorm (fun _ => v)

def piece (k : ℕ) (x y : ℕ → E n) (f : Fam n) : ℕ → ℂ :=
  fun i => (k.factorial : ℂ)⁻¹ * J k (x i-y i) (f i) (y i)

def T (k : ℕ) (x y : ℕ → E n) (f : Fam n) : ℕ → ℂ :=
  ∑ j ∈ Finset.range k, piece j x y f

lemma Tsucc (k : ℕ) : T (k+1) x y f = T k x y f + piece k x y f :=
  Finset.sum_range_succ _ _

lemma Terr (k : ℕ) (i : ℕ) :
    ∃ z : E n, ‖x i-z‖ ≤ ‖x i-y i‖ ∧
      ‖val x f i - T (k+1) x y f i‖ ≤ ‖iteratedFDeriv ℝ (k+1) (f i) z‖ * ‖x i-y i‖^(k+1) := by
  let v := x i - y i
  let l := fun t : ℝ => y i + t • v
  let F := fun t : ℝ => f i (l t)
  have hf : ContDiff ℝ ∞ F := (f i).smooth' |>.comp (by unfold l; fun_prop)
  have hs (r : ℕ) : ContDiff ℝ r F := hf.of_le (mod_cast le_top)
  have ha (r : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      iteratedDerivWithin r F (Set.Icc (0:ℝ) 1) t = J r v (f i) (l t) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hs r).contDiffAt ht]
    exact congrFun (along (f i) (y i) v r) t
  have hc : Continuous (fun t => ‖iteratedFDeriv ℝ (k+1) (f i) (l t)‖) :=
    (((f i).smooth (k+1)).continuous_iteratedFDeriv (m := k+1) (by simp) |>.comp
      (show Continuous l by unfold l; fun_prop)).norm
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn
  refine ⟨l t,?_,?_⟩
  · have e : x i - l t = (1-t) • v := by dsimp [l,v]; module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)
  · have h := taylor_mean_remainder_bound (n := k) (a := 0) (b := 1) zero_le_one
      (hs (k+1)).contDiffOn (Set.right_mem_Icc.mpr zero_le_one)
      (C := ‖iteratedFDeriv ℝ (k+1) (f i) (l t)‖ * ‖v‖^(k+1)) (by
        intro r hr
        rw [ha _ _ hr]
        exact (Jbound _ _ _ _).trans
          (mul_le_mul_of_nonneg_right (hm hr) (by positivity)))
    have he : taylorWithinEval F k (Set.Icc (0:ℝ) 1) 0 1 = T (k+1) x y f i := by
      rw [taylor_within_apply, T, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ha _ _ (Set.left_mem_Icc.mpr zero_le_one)]
      simp [l,v,piece,Complex.real_smul]
    have e1 : F 1 = val x f i := by simp [F,l,v,val]
    rw [he,e1,sub_zero,one_pow,mul_one] at h
    exact h.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))

/-- 将误差除以两点距离的 k 次幂后，仍在 B 的极大理想内。 -/
def Err (B : Cut) (d : ℝ*) (k : ℕ) (u : ℕ → ℂ) : Prop :=
  B.Tiny (sz u * (d^k)⁻¹)

variable {d : ℝ*} {k : ℕ} {u w : ℕ → ℂ}

lemma Err.plus (hu : Err B d k u) (hw : Err B d k w) : Err B d k (u+w) := by
  apply (Cut.Tiny.add hu hw).mono
  rw [← add_mul,abs_mul,abs_mul,abs_of_nonneg (sz_nn _)]
  exact mul_le_mul_of_nonneg_right ((sz_le _ _).trans (le_abs_self _)) (abs_nonneg _)

lemma Err.minus (hu : Err B d k u) (hw : Err B d k w) : Err B d k (u-w) := by
  apply (Cut.Tiny.add hu hw).mono
  rw [← add_mul,abs_mul,abs_mul,abs_of_nonneg (sz_nn _)]
  exact mul_le_mul_of_nonneg_right ((sz_sub _ _).trans (le_abs_self _)) (abs_nonneg _)

lemma Err.times (hu : Err B d k u) (hw : sz w ∈ B.O) : Err B d k (w*u) := by
  unfold Err at *
  rw [sz_mul,mul_assoc,mul_comm]
  exact hu.mul hw

lemma err0 (B : Cut) (d : ℝ*) (k : ℕ) : Err B d k 0 := by
  unfold Err
  rw [(sz_zero (u := (0 : ℕ → ℂ))).mpr (Eventually.of_forall fun _ => rfl),zero_mul]
  exact B.tiny_zero

lemma err_bound {a : ℝ*} (ha : B.Tiny a) (hd : 0 < d) (he : sz u ≤ a*d^k) :
    Err B d k u := by
  apply ha.abs_le
  rw [abs_of_nonneg (mul_nonneg (sz_nn _) (by positivity)),← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  exact he

lemma null_T (hf : Null f) (hx : Based B x) (ht : B.Tiny (sz (x-y))) (hd : 0 < sz (x-y))
    (k : ℕ) : Err B (sz (x-y)) (k+1) (val x f - T (k+1) x y f) := by
  choose z hz he using fun i => Terr (f := f) (x := x) (y := y) k i
  have hn := hx.near (sz_tiny ht (show sz (x-z) ≤ sz (x-y) from
    ofSeq_le_ofSeq.mpr (Eventually.of_forall hz)))
  exact err_bound (hf.tiny hn (k+1)) hd (ofSeq_le_ofSeq.mpr (Eventually.of_forall he))

lemma piece_est (hy : Good B y) (hf : Adm f) (x : ℕ → E n) (k : ℕ) :
    ∃ a, B.Tiny a ∧ sz (piece k x y f) ≤ a * sz (x-y)^k := by
  let c := (k.factorial : ℂ)⁻¹
  refine ⟨sz (jet k f y) * ofReal ‖c‖,(jet_tiny hy hf k).mul (B.real _),?_⟩
  apply ofSeq_le_ofSeq.mpr
  refine Eventually.of_forall fun i => ?_
  change ‖c * J k (x i - y i) (f i) (y i)‖ ≤ ‖jet k f y i‖ * ‖c‖ * ‖x i-y i‖^k
  rw [norm_mul,mul_comm _ ‖c‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Jbound _ _ _ _) (norm_nonneg _)

lemma Ttiny (hy : Good B y) (hf : Adm f) (hd : B.Tiny (sz (x-y))) (k : ℕ) :
    B.Tiny (sz (T k x y f)) := by
  induction k with
  | zero => simp only [T,Finset.range_zero,Finset.sum_empty]
            rw [(sz_zero (u := (0 : ℕ → ℂ))).mpr (Eventually.of_forall fun _ => rfl)]; exact B.tiny_zero
  | succ k ih =>
    rw [Tsucc]
    obtain ⟨a,ha,he⟩ := piece_est hy hf x k
    exact sz_tiny_add ih (sz_tiny (ha.mul (B.O.pow_mem hd.mem k)) he)

def atP (p : E n → ℂ) (x : ℕ → E n) : ℕ → ℂ := fun i => p (x i)

lemma Tadd (k : ℕ) : T k x y (f+g) = T k x y f + T k x y g := by
  funext i
  simp only [T,Finset.sum_apply,piece,J,Pi.add_apply,iteratedLineDerivOp_add,
    add_apply,mul_add,Finset.sum_add_distrib]

lemma Jcoord (j : Fin n) (v : E n) (a : S n) (k : ℕ) :
    J (k+1) v (SchwartzMap.smulLeftCLM ℂ (coord j) a) =
      SchwartzMap.smulLeftCLM ℂ (coord j) (J (k+1) v a) +
        (((k:ℂ)+1) * coord j v) • J k v a := by
  have h (u : S n) :
      ∂_{v} (SchwartzMap.smulLeftCLM ℂ (coord j) u) =
        SchwartzMap.smulLeftCLM ℂ (coord j) (∂_{v} u) + coord j v • u := by
    have e : diff v (coord j) = fun _ => coord j v := by
      funext z
      exact congrArg (fun L : E n →L[ℝ] ℂ => L v)
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : E n →L[ℝ] ℝ)).hasFDerivAt.fderiv
    have r := congrFun (DM (Pol.var j) (fun _ => u) v) 0
    rw [e] at r
    simpa only [D,M,Pi.add_apply,SchwartzMap.smulLeftCLM_const,
      smul_apply,ContinuousLinearMap.id_apply,add_comm] using! r
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using! h a
  | succ k ih =>
    rw [Jsucc,ih,lineDerivOp_add,lineDerivOp_smul,h,← Jsucc,← Jsucc,add_assoc,← add_smul]
    push_cast
    ring_nf

lemma piece_coord (j : Fin n) (k : ℕ) :
    piece (k+1) x y (M (coord j) f) =
      atP (coord j) y * piece (k+1) x y f + atP (coord j) (x-y) * piece k x y f := by
  funext i
  simp only [piece,M,Jcoord,add_apply,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (Pol.var j).temp,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,
    smul_eq_mul,atP,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

lemma Tcoord (j : Fin n) (k : ℕ) :
    T (k+1) x y (M (coord j) f) - atP (coord j) x * T (k+1) x y f =
    -(atP (coord j) (x-y) * piece k x y f) := by
  have e : atP (coord j) (x-y) = atP (coord j) x - atP (coord j) y := by
    ext1 i; simp [atP,coord]
  induction k with
  | zero =>
    funext i
    simp [T,piece,atP,coord,M,J,SchwartzMap.smulLeftCLM_apply_apply (Pol.var j).temp]
    ring
  | succ k ih =>
    rw [Tsucc (f := M _ _),Tsucc (f := f) (k := k+1),piece_coord]
    rw [e] at ih ⊢
    linear_combination ih

lemma Tprod (hy : Good B y) (hx : Based B x) (hd : 0 < sz (x-y))
    (hp : Pol p) (hf : Adm f) (k : ℕ) :
    Err B (sz (x-y)) (k+1) (T (k+1) x y (M p f) - atP p x * T (k+1) x y f) := by
  induction hp with
  | const c =>
    have eq : T (k+1) x y (M (fun _ => c) f) = atP (fun _ => c) x * T (k+1) x y f := by
      funext i
      simp only [T,Finset.sum_apply,Pi.mul_apply,atP,Finset.mul_sum,piece,M,J,
        SchwartzMap.smulLeftCLM_const,smul_apply,ContinuousLinearMap.id_apply,
        iteratedLineDerivOp_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq,sub_self]; exact err0 _ _ _
  | @add p q hp hq ha hb =>
    have e : M (p+q) f = M p f + M q f := by
      funext i; simp only [M,SchwartzMap.smulLeftCLM_add hp.temp hq.temp,
        add_apply,Pi.add_apply]
    rw [e,Tadd,show atP (p+q) x = atP p x + atP q x from rfl,add_mul,add_sub_add_comm]
    exact ha.plus hb
  | @step p j hp ih =>
    have Tcoord_eq_aux :
          T (k+1) x y (M (coord j) (M p f)) - atP (coord j*p) x * T (k+1) x y f =
            atP (coord j) x * (T (k+1) x y (M p f) - atP p x * T (k+1) x y f) -
            atP (coord j) (x-y) * piece k x y (M p f) := by
        rw [show atP (coord j*p) x = atP (coord j) x * atP p x from rfl]
        linear_combination Tcoord (x := x) (y := y) (f := M p f) j k

    rw [mul_comm,Mmul (Pol.var j) hp,Tcoord_eq_aux]
    apply (ih.times (Pol.at_mem hx.1 (Pol.var j))).minus
    obtain ⟨a,ha,he⟩ := piece_est hy (hf.mul hp) x k
    apply err_bound ha hd
    rw [sz_mul,pow_succ,← mul_assoc,mul_comm (sz _)]
    exact mul_le_mul he (ofSeq_le_ofSeq.mpr (Eventually.of_forall (fun i => by
      change ‖((x i-y i) j : ℂ)‖ ≤ ‖x i-y i‖
      rw [Complex.norm_real]; exact norm_le_pi_norm _ _))) (sz_nn _) ((sz_nn _).trans he)

def Van (x : ℕ → E n) : ℕ → (E n → ℂ) → Prop
| 0, p => sz (atP p x) = 0
| k+1, p => sz (atP p x) = 0 ∧ ∀ v, Van x k (diff v p)

lemma Van.low (h : Van x (k+1) p) : Van x k p := by
  induction k generalizing p with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

/-- Leibniz 展开中的余项。每项的多项式因子在 x 处直到 k 阶的导数均为零。 -/
inductive Rest (x : ℕ → E n) (k : ℕ) : Fam n → Prop
| zero : Rest x k 0
| plus {f g : Fam n} : Rest x k f → Rest x k g → Rest x k (f+g)
| term {p : E n → ℂ} {f : Fam n} : Pol p → Van x k p → Adm f → Rest x k (M p f)

lemma Rest.low (h : Rest x (k+1) f) : Rest x k f := by
  induction h with
  | zero => exact .zero
  | plus _ _ a b => exact .plus a b
  | term a b c => exact .term a b.low c

lemma Rest.der (h : Rest x (k+1) f) (v : E n) : Rest x k (D v f) := by
  induction h with
  | zero => have e : D v (0 : Fam n) = 0 := by ext1; simp [D]
            rw [e]; exact .zero
  | @plus f g _ _ a b =>
    have e : D v (f+g) = D v f + D v g := by funext i; simp [D,lineDerivOp_add]
    rw [e]; exact .plus a b
  | term a b c =>
    rw [DM a]
    exact .plus (.term (a.der v) (b.2 v) c) (.term a b.low (c.der v))

lemma sz_congr {a b : ℕ → ℂ} (he : a =ᶠ[U] b) : sz a = sz b :=
  seq_eq.mpr (he.mono fun _ h => congrArg norm h)

lemma val_M (hp : Pol p) : val x (M p f) = atP p x * val x f :=
  funext fun i => Mapp hp f i (x i)

lemma val_add : val x (f+g) = val x f + val x g := rfl

lemma Rest.vanish (h : Rest x 0 f) : val x f =ᶠ[U] 0 := by
  induction h with
  | zero => exact EventuallyEq.rfl
  | plus _ _ a b => rw [val_add]; simpa using a.add b
  | @term p f a b c =>
    rw [val_M a]
    apply sz_zero.mp
    rw [sz_mul, show sz (atP p x) = 0 from b,zero_mul]

lemma Rest.Tvanish (h : Rest x 0 f) (hy : Good B y) (hx : Based B x)
    (hd : 0 < sz (x-y)) (k : ℕ) : Err B (sz (x-y)) (k+1) (T (k+1) x y f) := by
  induction h with
  | zero =>
    have he : T (k+1) x y (0 : Fam n) = 0 := by funext i; simp [T,piece,J]
    rw [he]; exact err0 _ _ _
  | plus _ _ a b => rw [Tadd]; exact a.plus b
  | @term p f a b c =>
    have he : atP p x * T (k+1) x y f =ᶠ[U] 0 := by
      apply sz_zero.mp
      rw [sz_mul, show sz (atP p x) = 0 from b,zero_mul]
    have r := Tprod hy hx hd a c k
    unfold Err at r ⊢
    rwa [sz_congr (EventuallyEq.rfl.sub he),sub_zero] at r

lemma Null.value (h : Null f) (hx : Based B x) : B.Tiny (sz (val x f)) := by
  have e : sz (val x f) = sz (jet 0 f x) := by
    apply seq_eq.mpr
    exact Eventually.of_forall fun i => by simp [val,jet]
  rw [e]; exact h.tiny hx 0

/-- 增大消失理想，并保证新旧点距离的某个正整数次幂可由原多项式值控制。 -/
lemma increase (hp : Pol p) (hx : Based B x) (hn : sz (atP p x) ≠ 0)
    (ht : B.Tiny (sz (atP p x))) :
    ∃ y : ℕ → E n, B.Tiny (sz (x-y)) ∧ 0 < sz (x-y) ∧
      RingHom.ker (ev x) < RingHom.ker (ev y) ∧
      ∃ k : ℕ, sz (x-y)^(k+1) * (sz (atP p x))⁻¹ ∈ B.O := by
  obtain ⟨y,hy,he⟩ := perturb (Cut.mem_fine ht hx.1)
  have hd : B.Tiny (sz (x-y)) := fun a ha => hy a (Cut.mem_fine ht ha)
  have hlt : RingHom.ker (ev x) < RingHom.ker (ev y) := by
    apply lt_of_le_not_ge
    · intro r hr
      exact he r (by rw [RingHom.mem_ker.mp hr]; exact Cut.tiny_zero _)
    intro hle
    obtain ⟨a,b,hab⟩ := hp.rep
    apply hn
    apply sz_zero.mpr
    have hr : ev x a = 0 := by
      apply RingHom.mem_ker.mp
      apply hle
      apply RingHom.mem_ker.mpr
      apply he
      apply (Cut.tiny_fine ht).abs_le
      change |ofSeq (fun i => MvPolynomial.eval (x i) a)| ≤ _
      rw [← sz_real]
      apply ofSeq_le_ofSeq.mpr
      exact Eventually.of_forall fun i => by
        dsimp only
        rw [← (hab (x i)).1, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have hi : ev x b = 0 := by
      apply RingHom.mem_ker.mp
      apply hle
      apply RingHom.mem_ker.mpr
      apply he
      apply (Cut.tiny_fine ht).abs_le
      change |ofSeq (fun i => MvPolynomial.eval (x i) b)| ≤ _
      rw [← sz_real]
      apply ofSeq_le_ofSeq.mpr
      exact Eventually.of_forall fun i => by
        dsimp only
        rw [← (hab (x i)).2, Real.norm_eq_abs]; exact Complex.abs_im_le_norm _
    change ofSeq (fun i => MvPolynomial.eval (x i) a) = ofSeq (fun _ => 0) at hr
    change ofSeq (fun i => MvPolynomial.eval (x i) b) = ofSeq (fun _ => 0) at hi
    filter_upwards [seq_eq.mp hr,seq_eq.mp hi] with i h1 h2
    exact Complex.ext ((hab (x i)).1.trans h1) ((hab (x i)).2.trans h2)
  have hne : 0 < sz (x-y) := by
    refine lt_of_le_of_ne (sz_nn _) fun e => hlt.not_ge ?_
    intro r hr
    have a : ev x r = ev y r := by
      apply seq_eq.mpr
      filter_upwards [sz_zero.mp e.symm] with i hi
      rw [show x i = y i from sub_eq_zero.mp hi]
    exact RingHom.mem_ker.mpr (a.trans (RingHom.mem_ker.mp hr))
  obtain ⟨k,hk⟩ := Cut.pow_ratio ht hy
  refine ⟨y,hd,hne,hlt,k,?_⟩
  rw [pow_succ,mul_right_comm]
  exact B.O.mul_mem hk hd.mem

def Above (B : Cut) (x : ℕ → E n) :=
  ∀ y : ℕ → E n, Based B y → RingHom.ker (ev x) < RingHom.ker (ev y) → Good B y

lemma cancel_small {a b : ℕ → ℂ} (hne : sz a ≠ 0)
    (hs : B.Tiny (sz (a*b) * (sz a)⁻¹)) : B.Tiny (sz b) := by
  rwa [sz_mul,mul_comm (sz a),mul_assoc,mul_inv_cancel₀ hne,mul_one] at hs

/-- 在极大反例处，若 p f 加上余项后趋于零，则 p 必须在此处精确消失。 -/
lemma van0 (hx : Based B x) (hi : Above B x) (hf : Adm f)
    (hb : ¬ B.Tiny (sz (val x f))) (hp : Pol p) (hg : Rest x 0 g)
    (hn : Null (M p f + g)) : Van x 0 p := by
  change sz (atP p x) = 0
  by_contra hq
  have he : val x (M p f + g) =ᶠ[U] atP p x * val x f := by
    rw [val_add,val_M hp]; simpa using (EventuallyEq.rfl.add hg.vanish :
      atP p x * val x f + val x g =ᶠ[U] atP p x * val x f + 0)
  by_cases ht : B.Tiny (sz (atP p x))
  · obtain ⟨y,hy,hd,hlt,k,hk⟩ := increase hp hx hq ht
    have good := hi y (hx.near hy) hlt
    have r := ((null_T hn hx hy hd k).plus (hg.Tvanish good hx hd k)).plus
      (Tprod good hx hd hp hf k)
    have e : Err B (sz (x-y)) (k+1)
        (atP p x * (val x f - T (k+1) x y f)) := by
      unfold Err at r ⊢
      rw [Tadd] at r
      have hh := he.sub (EventuallyEq.rfl (f := T (k+1) x y (M p f) + T (k+1) x y g))
      rw [sz_congr ((hh.add (EventuallyEq.rfl (f := T (k+1) x y g))).add
        (EventuallyEq.rfl (f := T (k+1) x y (M p f) - atP p x * T (k+1) x y f)))] at r
      convert r using 3
      ring
    have hs : B.Tiny (sz (val x f - T (k+1) x y f)) := by
      apply cancel_small hq
      have h := Cut.Tiny.mul e hk
      rwa [← mul_assoc, mul_assoc _ (_ ^ _)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hd.ne'),mul_one] at h
    apply hb
    simpa using sz_tiny_add hs (Ttiny good hf hy (k+1))
  · apply hb
    have h := hn.value hx
    rw [sz_congr he] at h
    exact cancel_small hq (h.mul (Cut.not_tiny ht).2)

lemma van_all (hx : Based B x) (hi : Above B x) (hf : Adm f)
    (hb : ¬ B.Tiny (sz (val x f))) (k : ℕ) (hp : Pol p) (hg : Rest x k g)
    (hn : Null (M p f + g)) : Van x k p := by
  induction k generalizing p g with
  | zero => exact van0 hx hi hf hb hp hg hn
  | succ k ih =>
    have h := ih hp hg.low hn
    have h0 : ∀ j, Van x j p → sz (atP p x) = 0 := by
      rintro (_|j) h
      · exact h
      · exact h.1
    refine ⟨h0 _ h,fun v => ih (hp.der v) ((Rest.term hp h (hf.der v)).plus (hg.der v)) ?_⟩
    have e : D v (M p f + g) = D v (M p f) + D v g := by
      funext i; simp [D,lineDerivOp_add]
    have r := hn.der v
    rwa [e,DM hp,add_assoc] at r

inductive Stops : (E n → ℂ) → Prop
| zero : Stops 0
| step {p : E n → ℂ} : Pol p → (∀ v, Stops (diff v p)) → Stops p

namespace Stops

lemma pol (h : Stops p) : Pol p := by cases h with
  | zero => exact .const 0
  | step hp _ => exact hp

lemma der (h : Stops p) (v : E n) : Stops (diff v p) := by
  cases h with
  | zero => rw [show diff v (0 : E n → ℂ) = 0 from Pol.diff_const v 0]; exact .zero
  | step _ d => exact d v

lemma add (h : Stops p) (g : Stops q) : Stops (p+q) := by
  induction h generalizing q with
  | zero => rw [zero_add]; exact g
  | step hp _ ih =>
    refine .step (hp.add g.pol) fun v => ?_
    rw [Pol.diff_add hp g.pol]; exact ih v (g.der v)

lemma scale (h : Stops p) (c : ℂ) : Stops (p * fun _ => c) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | @step p hp _ ih =>
    refine .step (hp.mul (.const _)) fun v => ?_
    have e : diff v (p * fun _ => c) = diff v p * (fun _ => c) := by
      ext1 z
      simp [diff,fderiv_mul (hp.df z) (differentiableAt_const c),mul_comm]
    rw [e]; exact ih v

lemma coord_mul (h : Stops p) (j : Fin n) : Stops (p * coord j) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | step hp d ih =>
    refine .step (hp.step j) fun v => ?_
    rw [Pol.diff_step hp]
    exact (ih v).add ((Stops.step hp d).scale _)

lemma of_pol (hp : Pol p) : Stops p := by
  induction hp with
  | const c => exact .step (.const c) (fun v => by rw [Pol.diff_const]; exact .zero)
  | add _ _ ha hb => exact ha.add hb
  | step j _ ha => exact ha.coord_mul j

lemma flat (h : Stops p) (he : ∀ k, Van x k p) : p = 0 := by
  induction h with
  | zero => rfl
  | @step p hp _ ih =>
    have e (v : E n) : diff v p = 0 := ih v fun k => (he (k+1)).2 v
    have d (z : E n) : fderiv ℝ p z = 0 := by
      ext1 v; exact congrFun (e v) z
    obtain ⟨i,hi⟩ := (sz_zero.mp (show sz (atP p x) = 0 from he 0)).exists
    exact funext fun z => (is_const_of_fderiv_eq_zero hp.df d z (x i)).trans hi
end Stops

/-- Noetherian 性给出极大反例，但反复微分将迫使非零多项式的所有阶导数消失。 -/
theorem good (hx : Based B x) : Good B x := by
  classical
  by_contra h
  let A := {I : Ideal (MvPolynomial (Fin n) ℝ) |
    ∃ z : ℕ → E n, Based B z ∧ ¬ Good B z ∧ RingHom.ker (ev z) = I}
  obtain ⟨I,⟨z,hz,hbad,rfl⟩,hm⟩ := wellFounded_gt.has_min A ⟨_,x,hx,h,rfl⟩
  have hi : Above B z := fun y hy hlt => by
    by_contra hb
    exact hm _ ⟨y,hy,hb,rfl⟩ hlt
  apply hbad
  intro f hf
  by_contra hb
  obtain ⟨p,hp,hne,hn⟩ := hf
  exact hne ((Stops.of_pol hp).flat (x := z) (fun k =>
    van_all hz hi ⟨p,hp,hne,hn⟩ hb k hp .zero (by rwa [add_zero])))

/-- 多项式乘法在像上的逆映射保持零收敛。 -/
theorem Adm.null (hf : Adm f) : Null f := by
  unfold Null
  rw [(schwartz_withSeminorms ℂ (E n) ℂ).tendsto_nhds_atTop]
  by_contra! h
  obtain ⟨⟨k,j⟩,eps,he,h⟩ := h
  choose r hr hbad using h
  have hl (m : ℕ) : ∃ z : E n,
      eps/2 < ‖z‖^k * ‖iteratedFDeriv ℝ j (f (r m)) z‖ := by
    by_contra! hn
    have a := hbad m
    rw [sub_zero] at a
    have hh := a.trans (SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity : 0 ≤ eps/2) hn)
    linarith
  choose z hz using hl
  obtain ⟨B,hzB⟩ := base_exists z
  have had : Adm (f ∘ r) := by
    obtain ⟨p,hp,hn,hf⟩ := hf
    have ht : Tendsto r atTop atTop := tendsto_atTop_mono (f := id) hr tendsto_id
    unfold Null at hf
    exact ⟨p,hp,hn,hf.comp ht⟩
  have hs := (jet_tiny (good hzB) had j).mul (B.O.pow_mem hzB.1 k)
  have hu : ofReal (eps/2) ≤ sz (jet j (f ∘ r) z) * sz z ^ k := by
    apply ofSeq_le_ofSeq.mpr
    exact Eventually.of_forall fun i => by
      change eps / 2 ≤ ‖jet j (f ∘ r) z i‖ * ‖z i‖ ^ k
      rw [mul_comm]; exact (hz i).le
  have ht : B.Tiny (ofReal (eps/2)) :=
    hs.abs_le (by rw [abs_of_pos (Hyperreal.coe_pos.mpr (by positivity))]; exact hu)
  exact (ht.mul (B.real (eps/2)⁻¹)).ne_one
    (mul_inv_cancel₀ (Hyperreal.coe_ne_zero.mpr (by positivity)))

theorem division (hp : Pol p) (hn : p ≠ 0) (l : S n →L[ℂ] ℂ) :
    ∃ g : S n →L[ℂ] ℂ, ∀ u : S n, g (SchwartzMap.smulLeftCLM ℂ p u) = l u := by
  let L := (SchwartzMap.smulLeftCLM ℂ p).toLinearMap
  have hinj : Function.Injective L := by
    intro a b h
    have h0 : L (a-b) = 0 := by rw [map_sub,h,sub_self]
    have h1 : Adm (fun _ => a-b) :=
      ⟨p,hp,hn,show Tendsto (fun _ : ℕ => L (a-b)) atTop (𝓝 0) by
        rw [h0]; exact tendsto_const_nhds⟩
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1.null)
  let e := LinearEquiv.ofInjective L hinj
  let : FirstCountableTopology (LinearMap.range L) :=
    TopologicalSpace.Subtype.firstCountableTopology (LinearMap.range L : Set (S n))
  have hc : Continuous e.symm := by
    apply continuous_of_tendsto_nhds_zero
    apply tendsto_iff_seq_tendsto.mpr
    intro s hs
    apply Adm.null
    refine ⟨p,hp,hn,?_⟩
    have eq : M p (e.symm ∘ s) = fun i => (s i).val := by
      funext i
      exact congrArg Subtype.val (e.apply_symm_apply (s i))
    rw [eq]
    exact (continuous_subtype_val.tendsto _).comp hs
  let d : LinearMap.range L →L[ℂ] S n := ⟨e.symm.toLinearMap,hc⟩
  let : PolynormableSpace ℂ (S n) := (schwartz_withSeminorms ℂ (E n) ℂ).toPolynormableSpace
  obtain ⟨g,hg⟩ := StrongDual.exists_extension (LinearMap.range L) (l.comp d)
  refine ⟨g,fun u => ?_⟩
  exact (hg (e u)).trans (congrArg l (e.symm_apply_apply u))

open FourierTransform
open scoped FourierTransform

/- 声明使用上确界范数。通过连续线性等价在 EuclideanSpace 上使用 Fourier 变换。 -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
def flatMap (n : ℕ) : V n ≃L[ℝ] E n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

def push (n : ℕ) : S n →L[ℂ] 𝓢(V n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatMap n)
def pull (n : ℕ) : 𝓢(V n, ℂ) →L[ℂ] S n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatMap n).symm

def Fwd (n : ℕ) : S n →L[ℂ] S n :=
  (pull n).comp ((fourierCLM ℂ 𝓢(V n, ℂ)).comp (push n))
def Bwd (n : ℕ) : S n →L[ℂ] S n :=
  (pull n).comp ((fourierInvCLM ℂ 𝓢(V n, ℂ)).comp (push n))

lemma left_inv (a : S n) : Bwd n (Fwd n a) = a := by
  have e (f : 𝓢(V n, ℂ)) : push n (pull n f) = f := by
    ext1 z
    change f ((flatMap n).symm (flatMap n z)) = f z
    rw [ContinuousLinearEquiv.symm_apply_apply]
  change pull n (𝓕⁻ (push n (pull n (𝓕 (push n a))))) = a
  rw [e,fourierInv_fourier_eq]
  ext1 z
  change a (flatMap n ((flatMap n).symm z)) = a z
  rw [ContinuousLinearEquiv.apply_symm_apply]

def unitVec (j : Fin n) : E n := fun i => if j = i then 1 else 0
def freq (t : ℝ) : ℂ := -(2 * Real.pi * Complex.I) * t

lemma Fwd_der (a : S n) (j : Fin n) (z : E n) :
    Fwd n (- ∂_{unitVec j} a) z = freq (z j) * Fwd n a z := by
  let b : V n := EuclideanSpace.single j 1
  have eb : flatMap n b = unitVec j := by
    ext1 i
    change (EuclideanSpace.single j (1:ℝ)) i = _
    simp [unitVec,PiLp.single_apply,eq_comm]
  have e : push n (∂_{unitVec j} a) = ∂_{b} (push n a) := by
    unfold push
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,eb]
  have h : (fun t : V n => inner ℝ t b).HasTemperateGrowth :=
    ((innerSL ℝ).flip b).hasTemperateGrowth
  rw [map_neg]
  change -(𝓕 (push n (∂_{unitVec j} a)) ((flatMap n).symm z)) =
    freq (z j) * 𝓕 (push n a) ((flatMap n).symm z)
  rw [e,SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h]
  have hinner : inner ℝ ((flatMap n).symm z) b = z j := by
    rw [EuclideanSpace.inner_single_right]
    simp [flatMap]
  rw [hinner,Complex.real_smul,smul_eq_mul]
  unfold freq
  ring

def symb (P : MvPolynomial (Fin n) ℂ) : E n → ℂ :=
  fun z => MvPolynomial.eval (fun j => freq (z j)) P

lemma symb_pol (P : MvPolynomial (Fin n) ℂ) : Pol (symb P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show symb (MvPolynomial.C a : MvPolynomial (Fin n) ℂ) = fun _ => a from
      funext fun _ => MvPolynomial.eval_C _]
    exact .const _
  | add p q a b =>
    rw [show symb (p+q) = symb p + symb q from funext fun _ => map_add _ _ _]
    exact a.add b
  | mul_X p j a =>
    rw [show symb (p*MvPolynomial.X j) = symb p * (fun z => freq (z j)) by
      funext z; simp [symb]]
    exact a.mul ((Pol.const (-(2 * Real.pi * Complex.I))).step j)

lemma symb_ne {P : MvPolynomial (Fin n) ℂ} (hn : P ≠ 0) : symb P ≠ 0 := by
  intro h
  have inj : Function.Injective freq := by
    intro a b he
    have hne : -(2 * Real.pi * Complex.I) ≠ 0 := by
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    exact Complex.ofReal_injective (mul_left_cancel₀ hne he)
  apply hn
  apply MvPolynomial.funext_set (fun _ => Set.range freq) (fun _ => Set.infinite_range_of_injective inj)
  intro a ha
  choose z hz using fun i => ha i (Set.mem_univ i)
  rw [map_zero,show a = fun i => freq (z i) from (funext hz).symm]
  exact congrFun h z

lemma pull_iter (j : Fin n) (m : ℕ) (a : S n) :
    ∃ b : S n, (∀ u : TD n, (partialOp j)^[m] u a = u b) ∧
      ∀ z : E n, Fwd n b z = freq (z j)^m * Fwd n a z := by
  induction m generalizing a with
  | zero => exact ⟨a, fun _ => rfl, fun z => by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,he⟩ := ih (- ∂_{unitVec j} a)
    refine ⟨b,fun u => ?_,fun z => ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hb u
    · rw [he,Fwd_der,pow_succ,mul_assoc]

lemma pull_list (l : List (Fin n)) (m : Fin n →₀ ℕ) (a : S n) :
    ∃ b : S n, (∀ u : TD n, l.foldl (fun v i => (partialOp i)^[m i] v) u a = u b) ∧
      ∀ z : E n, Fwd n b z = (l.map (fun i => freq (z i) ^ m i)).prod * Fwd n a z := by
  induction l with
  | nil => exact ⟨a,fun u => rfl,fun z => by simp⟩
  | cons j l ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨c,hc,hf⟩ := pull_iter j (m j) b
    refine ⟨c,fun u => ?_,fun z => ?_⟩
    · rw [List.foldl_cons,hb,hc]
    · rw [hf,he,List.map_cons,List.prod_cons,mul_assoc]

lemma symbol_pull (P : MvPolynomial (Fin n) ℂ) (a : S n) :
    ∃ b : S n, (∀ u : TD n, applySymbol P u a = u b) ∧
      Fwd n b = SchwartzMap.smulLeftCLM ℂ (symb P) (Fwd n a) := by
  choose b hb he using fun m => pull_list (List.finRange n) m a
  refine ⟨∑ m ∈ P.support, P.coeff m • b m,fun u => ?_,?_⟩
  · unfold applySymbol
    rw [sum_apply,map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_apply,hb,map_smul]
  · ext1 z
    rw [SchwartzMap.smulLeftCLM_apply_apply (symb_pol P).temp,smul_eq_mul,
      symb,MvPolynomial.eval_eq',Finset.sum_mul,map_sum,sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,smul_apply,smul_eq_mul,he,Fin.prod_univ_def,mul_assoc]

end Division118546

open Division118546

theorem OMA.solution : type_of% @OMA.S_mo_118546.main := by
  intro n P hP l
  let l' : S n →L[ℂ] ℂ := l
  obtain ⟨g,hg⟩ := division (symb_pol P) (symb_ne hP) (l'.comp (Bwd n))
  let u : TD n := g.comp (Fwd n)
  refine ⟨u,?_⟩
  ext1 a
  obtain ⟨b,hb,he⟩ := symbol_pull P a
  rw [hb]
  change g (Fwd n b) = l' a
  rw [he,hg,ContinuousLinearMap.comp_apply,left_inv]

