import OMAStatements.S_mo_341865

open Filter Finset Polynomial Matrix Module
open scoped Pointwise
namespace D341865
noncomputable section
variable {n : ℕ}
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev U (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

private lemma unit_sum (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
    -(s.card : ℝ) ≤ s.sum.re ∧ s.sum.re ≤ s.card ∧
    (s.sum.re = s.card → ∀ z ∈ s, z = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    obtain ⟨l,u,e⟩ := ih fun z hz => h z (by simp [hz])
    obtain ⟨l',u'⟩ := abs_le.mp ((Complex.abs_re_le_norm a).trans_eq ha)
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons,
      Complex.add_re, Multiset.mem_cons]
    refine ⟨by linarith, by linarith, ?_⟩
    intro he z hz
    rcases hz with rfl | hz
    · have hr : z.re = 1 := by linarith
      have hs := Complex.sq_norm z
      rw [ha, Complex.normSq_apply, hr] at hs
      exact Complex.ext hr (by simp; nlinarith)
    · exact e (by linarith) z hz

-- 有限阶有理矩阵的迹是整数。迹达到 n 时，最小多项式无重根且只能有根 1。
private lemma trace_info [NeZero n] (A : Mat n ℚ) {m : ℕ} (hm : 0 < m) (hp : A^m = 1) :
    ∃ j : ℕ, j ≤ 2*n ∧ A.trace + n = (j : ℚ) ∧ (j = 2*n → A = 1) := by
  let f := algebraMap ℚ ℂ
  let B := A.map f
  have hb : B ^ m = 1 := by simp [B, ← Matrix.map_pow, hp]
  have htr : f A.trace = B.charpoly.roots.sum := by
    rw [← Matrix.trace_eq_sum_roots_charpoly]
    exact AddMonoidHom.map_trace f A
  have hz : ∀ z ∈ B.charpoly.roots, z^m = 1 := by
    intro z h
    have h' := spectrum.pow_mem_pow B m
      (B.mem_spectrum_of_isRoot_charpoly (isRoot_of_mem_roots h))
    simpa [hb, spectrum.one_eq] using h'
  have hi : IsIntegral ℤ (f A.trace) := by
    rw [htr]
    exact IsIntegral.multiset_sum fun z h => IsIntegral.of_pow hm (by rw [hz z h]; exact isIntegral_one)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hi : IsIntegral ℤ A.trace)
  have ha' : (a : ℚ) = A.trace := by simpa using ha
  have hsum : B.charpoly.roots.sum.re = a := by
    rw [← htr, ← ha']
    simp [f]
  have hc : B.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := unit_sum B.charpoly.roots fun z h =>
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (by rw [← norm_pow, hz z h]; simp)
  rw [hc, hsum] at h
  have hl : -(n : ℤ) ≤ a := by exact_mod_cast h.1
  have hu : a ≤ (n : ℤ) := by exact_mod_cast h.2.1
  refine ⟨(a+n).toNat, by omega, ?_, ?_⟩
  · rw [← ha']; exact_mod_cast (show a + (n : ℤ) = ↑(a+n).toNat by omega)
  intro he
  have eq := h.2.2 (by exact_mod_cast (show a = (n : ℤ) by omega))
  have hd : minpoly ℂ B ∣ X^m - C 1 := minpoly.dvd _ _ (by simp [hb])
  have hs := nodup_roots (Separable.of_dvd
    (separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero) hd)
  have hd' : minpoly ℂ B ∣ X - C 1 := by
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (minpoly.ne_zero B.isIntegral)
    apply (Multiset.le_iff_subset hs).mpr
    intro z h
    have := eq z (Multiset.subset_of_le (roots.le_of_dvd B.charpoly_monic.ne_zero
      B.minpoly_dvd_charpoly) h)
    rw [roots_X_sub_C]; simpa using this
  have hB : B = 1 := by
    obtain ⟨p,hp'⟩ := hd'
    have heval := congrArg (aeval B) hp'
    simpa [minpoly.aeval, sub_eq_zero] using heval
  apply Matrix.ext
  intro i j
  apply f.injective
  change B i j = (Matrix.map (1 : Mat n ℚ) f) i j
  simp [hB, Matrix.one_apply]

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
private lemma powers_span {ι : Type} [Fintype ι] (f : ι → G → ℚ) (k : ℕ)
    (h : (Submodule.span ℚ (Set.range f)) ^ k = ⊤) :
    Fintype.card G ≤ (Fintype.card ι + k - 1).choose k := by
  classical
  let u : Sym ι k → G → ℚ := fun t => (t.1.map f).prod
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply top_unique
    rw [← h, Submodule.span_pow]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨g,hg,rfl⟩ := Set.mem_pow_iff_prod.mp hx
    choose a ha using hg
    refine ⟨Sym.mk (univ.val.map a) (by simp), ?_⟩
    change ((univ.val.map a).map f).prod = _
    rw [Multiset.map_map, prod_map_val]
    simp [ha]
  have hh : finrank ℚ (Submodule.span ℚ (Set.range u)) ≤ Fintype.card (Sym ι k) :=
    finrank_range_le_card u
  rw [hu, finrank_top, finrank_pi, Sym.card_sym_eq_choose] at hh
  exact hh

-- 在 V 上用 2n 个仿射函数的乘积构造每个群元素的指示函数，再数单项式。
-- 对整个群可取所有矩阵构成的空间，对循环子群只需取生成元各次幂的张成空间。
private lemma count [NeZero n] (e : G →* U n) (he : Function.Injective e)
    (V : Submodule ℚ (Mat n ℚ)) (hV : ∀ g, (e g).val ∈ V) :
    Fintype.card G ≤ (finrank ℚ V + 2*n).choose (2*n) := by
  classical
  let b := Module.finBasis ℚ V
  let A (g : G) : V := ⟨(e g).val, hV g⟩
  let f : Option (Fin (finrank ℚ V)) → G → ℚ
    | none => 1
    | some i => fun g => b.repr (A g) i
  let W := Submodule.span ℚ (Set.range f)
  have hw (L : Mat n ℚ →ₗ[ℚ] ℚ) : (fun g => L (e g).val) ∈ W := by
    have heq : (fun g => L (e g).val) =
        ∑ i, L (b i).val • f (some i) := by
      funext g
      have h := congrArg (L.comp V.subtype) (b.sum_repr (A g))
      simp only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
        smul_eq_mul] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
      simp_rw [mul_comm (L _)]
      exact h.symm
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => W.smul_mem _ (Submodule.subset_span ⟨some i, rfl⟩)
  have ht : W^(2*n) = ⊤ := by
    rw [Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℚ G)]
    intro g
    let L := (Matrix.traceLinearMap (Fin n) ℚ ℚ).comp (LinearMap.mulLeft ℚ (e g⁻¹).val)
    let w (i : ℕ) : G → ℚ := (fun y => L (e y).val) + ((n : ℚ) - i) • f none
    have hw' (k : ℕ) : (∏ i ∈ range k, w i) ∈ W^k := by
      induction k with
      | zero => rw [prod_range_zero, pow_zero]; exact Submodule.one_le.mp le_rfl
      | succ k ih =>
        rw [prod_range_succ, pow_succ]
        exact Submodule.mul_mem_mul ih (W.add_mem (hw L)
          (W.smul_mem _ (Submodule.subset_span ⟨none, rfl⟩)))
    have weq (y : G) (i : ℕ) :
        w i y = (e (g⁻¹ * y)).val.trace + n - i := by
      rw [map_mul]
      change _ + ((n : ℚ) - i) * 1 = L (e y).val + n - i
      ring
    let c := ∏ i ∈ range (2*n), w i g
    have hc : c ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i hi
      have hi' : (i : ℚ) < 2*n := by exact_mod_cast mem_range.mp hi
      rw [weq, inv_mul_cancel, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin]
      linarith
    have eq : (Pi.basisFun ℚ G) g = c⁻¹ • ∏ i ∈ range (2*n), w i := by
      funext y
      rw [Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, prod_apply]
      split
      · subst y; exact (inv_mul_cancel₀ hc).symm
      next hy =>
        have hh : (e (g⁻¹*y)).val ^ orderOf (g⁻¹*y) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
        obtain ⟨i,hi,ht',hi'⟩ := trace_info _ (orderOf_pos _) hh
        have hlt : i < 2*n := by
          refine lt_of_le_of_ne hi fun h => hy ?_
          have eq1 : e (g⁻¹*y) = e 1 := by rw [map_one]; exact Units.ext (hi' h)
          exact (inv_mul_eq_one.mp (he eq1)).symm
        rw [prod_eq_zero (mem_range.mpr hlt) (by rw [weq, ht', sub_self]), mul_zero]
    rw [eq]
    exact Submodule.smul_mem _ _ (hw' _)
  simpa [Nat.add_right_comm] using powers_span f (2*n) ht

private lemma limits [NeZero n] (e : G →* U n) (he : Function.Injective e) :
    Fintype.card G ≤ (n*n + 2*n)^(2*n) ∧ ∀ g : G, orderOf g ≤ 2^(3*n) := by
  constructor
  · have h := count e he ⊤ (by simp)
    simpa [Mat, finrank_top, finrank_matrix] using h.trans (Nat.choose_le_pow _ _)
  intro g
  let A := (e g).val
  let V := Submodule.span ℚ (Set.range fun i : Fin (minpoly ℚ A).natDegree => A ^ (i : ℕ))
  have hd : finrank ℚ V ≤ n := by
    have h : finrank ℚ V ≤ Fintype.card (Fin (minpoly ℚ A).natDegree) :=
      finrank_range_le_card _
    rw [Fintype.card_fin] at h
    exact h.trans (by simpa using natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero)
  let H := Subgroup.zpowers g
  have hv (a : H) : ((e.comp H.subtype) a).val ∈ V := by
    obtain ⟨j,hj⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr a.property
    change (e a.val).val ∈ V
    rw [← hj, map_pow, Units.val_pow_eq_pow_val]
    exact A.isIntegral.mem_span_pow ⟨X^j, by simp [A]⟩
  have h := count (e.comp H.subtype) (he.comp Subtype.val_injective) V hv
  rw [show Fintype.card H = orderOf g from Fintype.card_zpowers] at h
  refine (h.trans (Nat.choose_le_two_pow _ _)).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.add_le_add_right hd _).trans (by omega)

structure Gauge (G : Type) [Group G] where
  d : G → ℕ
  one : d 1 = 0
  inv (x) : d x⁻¹ = d x
  mul (x y) : d (x*y) ≤ d x + d y
  step (x) : x ≠ 1 → ∃ y, d x = d y + 1 ∧ d (y⁻¹*x) ≤ 1

namespace Gauge
variable (l : Gauge G)

def ball (r : ℕ) : Finset G := univ.filter fun x => l.d x ≤ r

@[simp] lemma mem {r : ℕ} {x : G} : x ∈ l.ball r ↔ l.d x ≤ r := by simp [ball]

lemma pos (r : ℕ) : 0 < (l.ball r).card :=
  card_pos.mpr ⟨1, by simp [l.one]⟩

omit [Fintype G] in
lemma rev (x y : G) : l.d (x*y⁻¹) = l.d (y*x⁻¹) := by
  rw [← l.inv (x*y⁻¹), _root_.mul_inv_rev, inv_inv]

omit [Fintype G] in
lemma via (x y z : G) : l.d (x*z⁻¹) ≤ l.d (x*y⁻¹) + l.d (y*z⁻¹) := by
  simpa [mul_assoc] using l.mul (x*y⁻¹) (y*z⁻¹)

omit [Fintype G] in
lemma power (x : G) (j : ℕ) : l.d (x^j) ≤ j*l.d x := by
  induction j with
  | zero => simp [l.one]
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (l.mul _ _).trans (Nat.add_le_add_right ih _)

lemma net (r t : ℕ) : ∃ C : Finset G, C ⊆ l.ball r ∧
    C.card * (l.ball t).card ≤ (l.ball (r+t)).card ∧
    ∀ x ∈ l.ball r, ∃ y ∈ C, l.d (x*y⁻¹) ≤ 2*t := by
  classical
  let P (C : Finset G) := C ⊆ l.ball r ∧
    ∀ x ∈ C, ∀ y ∈ C, l.d (x*y⁻¹) ≤ 2*t → x = y
  let S := univ.filter P
  obtain ⟨C,hC,hm⟩ := exists_max_image S card ⟨∅, by simp [S,P]⟩
  obtain ⟨hs,hsep⟩ := (mem_filter.mp hC).2
  refine ⟨C,hs,?_,?_⟩
  · rw [← card_product]
    apply card_le_card_of_injOn (fun p : G × G => p.2 * p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact l.mem.mpr ((l.mul y x).trans (by
        have : l.d x ≤ r := l.mem.mp (hs hx)
        have : l.d y ≤ t := l.mem.mp hy
        omega))
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq heq
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp hq
      change y*x = v*u at heq
      have hh : x*u⁻¹ = y⁻¹*v := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← heq, inv_mul_cancel_left]
      have ex : x = u := hsep x hx u hu (by
        rw [hh]
        have h := l.mul y⁻¹ v
        rw [l.inv] at h
        have : l.d y ≤ t := l.mem.mp hy
        have : l.d v ≤ t := l.mem.mp hv
        omega)
      subst u
      exact Prod.ext rfl (mul_right_cancel heq)
  · intro x hx
    by_contra! hn
    have hnot : x ∉ C := fun h => by simpa [l.one] using hn x h
    have hi : insert x C ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,insert_subset hx hs,?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with hax | hac
      · subst a
        rcases mem_insert.mp hb with hbx | hbc
        · exact hbx.symm
        · exact ((hn _ hbc).not_ge hab).elim
      rcases mem_insert.mp hb with hbx | hbc
      · subst b; rw [l.rev] at hab; exact ((hn _ hac).not_ge hab).elim
      · exact hsep _ hac _ hbc hab
    have := hm (insert x C) hi
    rw [card_insert_of_notMem hnot] at this
    omega

-- 用右不变距离 d(x y⁻¹) 选择两张网。颜色记录粗网在右乘后落在哪些细网球内。
-- 同色时，商的全部幂在粗网点处的位移都很小，因为只需考虑小于元素阶的幂。
lemma coloring {R T r E M N : ℕ} (ho : ∀ x : G, orderOf x ≤ E)
    (her : E*r ≤ T) (ht : T ≤ R)
    (hc : (l.ball (16*R)).card ≤ M * (l.ball T).card)
    (hd : (l.ball (16*R)).card ≤ N * (l.ball r).card) :
    ∃ c : G → Fin (N^M), ∀ p q, l.d p ≤ 8*R → l.d q ≤ 8*R → c p = c q →
      ∀ z ∈ l.ball (2*R), ∀ j : ℕ, l.d (z * (p*q⁻¹)^j * z⁻¹) ≤ 8*T := by
  classical
  have hr : r ≤ T := (Nat.le_mul_of_pos_left _ ((orderOf_pos (1 : G)).trans_le (ho _))).trans her
  obtain ⟨C,hC,cs,cn⟩ := l.net (2*R) T
  obtain ⟨D,_,ds,dn⟩ := l.net (10*R) r
  have cb : C.card ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ (l.pos T)
    exact cs.trans ((card_le_card (show l.ball (2*R+T) ⊆ l.ball (16*R) by
      intro x hx; rw [l.mem] at *; omega)).trans hc)
  have db : D.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (l.pos r)
    exact ds.trans ((card_le_card (show l.ball (10*R+r) ⊆ l.ball (16*R) by
      intro x hx; rw [l.mem] at *; omega)).trans hd)
  have hn : 0 < N := by
    have := (l.pos _).trans_le hd
    exact Nat.pos_of_mul_pos_right this
  have hex (x : G) : ∃ y : D, l.d x ≤ 10*R → l.d (x*y.val⁻¹) ≤ 2*r := by
    by_cases h : l.d x ≤ 10*R
    · obtain ⟨y,hy,hy'⟩ := dn _ (l.mem.mpr h)
      exact ⟨⟨y,hy⟩,fun _ => hy'⟩
    obtain ⟨y,hy,_⟩ := dn 1 (by simp [l.one])
    exact ⟨⟨y,hy⟩,fun hx => (h hx).elim⟩
  choose f hf using hex
  have hcard : Fintype.card (C → D) ≤ Fintype.card (Fin (N^M)) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
    exact (Nat.pow_le_pow_left db _).trans (Nat.pow_le_pow_right hn cb)
  let a := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  refine ⟨fun p => a (fun x : C => f (x.val*p)), ?_⟩
  intro p q hp hq heq z hz j
  obtain ⟨x,hx,hzx⟩ := cn z hz
  have hxx := l.mem.mp (hC hx)
  have he : f (x*p) = f (x*q) := congrFun (a.injective heq) ⟨x,hx⟩
  have hp' := hf (x*p) ((l.mul _ _).trans (by omega))
  have hq' := hf (x*q) ((l.mul _ _).trans (by omega))
  rw [he] at hp'
  have h1 : l.d (x * (p*q⁻¹) * x⁻¹) ≤ 4*r := by
    rw [show x * (p*q⁻¹) * x⁻¹ = x*p*(x*q)⁻¹ by group]
    have h := l.via (x*p) (f (x*q)).val (x*q)
    rw [l.rev (f _).val] at h
    omega
  have h2 : l.d (x * (p*q⁻¹)^j * x⁻¹) ≤ 4*T := by
    rw [← conj_pow, ← pow_mod_orderOf]
    refine (l.power _ _).trans ((Nat.mul_le_mul
      ((Nat.mod_lt _ (orderOf_pos _)).le.trans (ho _)) h1).trans ?_)
    nlinarith
  rw [show z * (p*q⁻¹)^j * z⁻¹ =
    z*x⁻¹ * (x * (p*q⁻¹)^j * x⁻¹) * (x*z⁻¹) by group]
  refine (l.mul _ _).trans ((Nat.add_le_add (l.mul _ _) (l.rev x z).le).trans ?_)
  omega

-- 沿最短路径回溯。若终点颜色出现过，就直接跳到该点，否则仅付一次单步代价。
omit [Fintype G] in
lemma path {A B L : ℕ} {α : Type} (c : G → α) (F : G → ℕ)
    (h1 : ∀ x y, l.d (y⁻¹*x) ≤ 1 → F x ≤ F y + B)
    (h2 : ∀ x y, l.d x ≤ L → l.d y ≤ L → c x = c y →
      F x ≤ F y + A * l.d (y⁻¹*x))
    (x : G) (hx : l.d x ≤ L) (C : Finset α)
    (hc : ∀ z, l.d z + l.d (z⁻¹*x) ≤ l.d x → c z ∈ C) :
    F x ≤ F 1 + A * l.d x + B * C.card := by
  classical
  induction x using (measure l.d).wf.induction generalizing C with
  | h x ih =>
    by_cases h : x = 1
    · rw [h]; omega
    obtain ⟨y,hy,hy'⟩ := l.step x h
    have trans (z u : G) (hu : l.d u + l.d (u⁻¹*x) ≤ l.d x)
        (hz : l.d z + l.d (z⁻¹*u) ≤ l.d u) : l.d z + l.d (z⁻¹*x) ≤ l.d x := by
      have hl := l.mul (z⁻¹*u) (u⁻¹*x)
      rw [mul_assoc, mul_inv_cancel_left] at hl
      omega
    by_cases he : ∃ z, l.d z < l.d x ∧ l.d z + l.d (z⁻¹*x) ≤ l.d x ∧ c x = c z
    · obtain ⟨z,hz,hz',he⟩ := he
      have hi := ih z hz (hz.le.trans hx) C fun w hw => hc w (trans w z hz' hw)
      have hf := h2 x z hx (hz.le.trans hx) he
      have hm := Nat.mul_le_mul_left A hz'
      rw [Nat.mul_add] at hm
      omega
    · have hi := ih y (show l.d y < l.d x by omega) (by omega) (C.erase (c x)) (by
        intro z hz
        have hh := trans z y (by omega) hz
        exact mem_erase.mpr ⟨fun heq => he ⟨z, by omega, hh, heq.symm⟩, hc z hh⟩)
      have hcx : c x ∈ C := hc x (by simp [l.one])
      have heq : C.card = (C.erase (c x)).card + 1 := (card_erase_add_one hcx).symm
      rw [heq, Nat.mul_add B, Nat.mul_one, hy, Nat.mul_add A, Nat.mul_one]
      have := h1 x y hy'
      omega

private def weight (R : ℕ) (z : G) : ℕ := 2*R - l.d z
private def score (R : ℕ) (p : G) : ℕ :=
  ∑ z ∈ l.ball (2*R), l.weight R z * l.d (z*p)

private lemma score_le {R b : ℕ} (p q : G) (v : G → ℕ)
    (hv : ∀ z, v z ≤ l.weight R z)
    (hw : ∀ z ∈ l.ball (2*R), l.weight R z ≤ v z + b)
    (he : ∀ z, v (z * (p*q⁻¹)) = v z) :
    l.score R p ≤ l.score R q + (l.ball (2*R)).card * b * l.d (q⁻¹*p) := by
  have eq (x : G) : ∑ z ∈ l.ball (2*R), v z * l.d (z*x) = ∑ z, v z * l.d (z*x) := by
    refine sum_subset (subset_univ _) ?_
    intro z _ hz
    rw [l.mem] at hz
    have hh := hv z
    unfold weight at hh
    rw [show v z = 0 by omega, zero_mul]
  have e : ∑ z ∈ l.ball (2*R), v z * l.d (z*p) = ∑ z ∈ l.ball (2*R), v z * l.d (z*q) := by
    rw [eq, eq, ← Equiv.sum_comp (Equiv.mulRight (p*q⁻¹)) (fun z => v z * l.d (z*q))]
    simp [he, mul_assoc]
  have h : ∑ z ∈ l.ball (2*R), (l.weight R z * l.d (z*p) + v z * l.d (z*q)) ≤
      ∑ z ∈ l.ball (2*R), (l.weight R z * l.d (z*q) + v z * l.d (z*p) + b * l.d (q⁻¹*p)) := by
    refine sum_le_sum fun z hz => ?_
    have hl := l.mul (z*q) (q⁻¹*p)
    rw [mul_assoc, mul_inv_cancel_left] at hl
    have ha := hv z
    have hb := hw z hz
    obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le ha
    rw [ha'] at hb ⊢
    have : a ≤ b := by omega
    nlinarith [Nat.mul_le_mul_left a hl, Nat.mul_le_mul_right (l.d (q⁻¹*p)) this]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, e] at h
  unfold score
  rw [mul_assoc]
  omega

-- 在右乘 p q⁻¹ 的每条轨道上取权重的最小值。这个不变部分求和后抵消，
-- 剩下的权重由轨道的位移控制。
private lemma score_close {R b : ℕ} (p q : G)
    (h : ∀ z ∈ l.ball (2*R), ∀ j : ℕ, l.d (z * (p*q⁻¹)^j * z⁻¹) ≤ b) :
    l.score R p ≤ l.score R q + (l.ball (2*R)).card * b * l.d (q⁻¹*p) := by
  classical
  let a := p*q⁻¹
  let H := Subgroup.zpowers a
  let u : H := ⟨a, Subgroup.mem_zpowers a⟩
  have hm (z : G) : ∃ g : H, ∀ y : H, l.weight R (z*g.val) ≤ l.weight R (z*y.val) := by
    obtain ⟨g,_,hg⟩ := exists_min_image univ (fun y : H => l.weight R (z*y.val)) univ_nonempty
    exact ⟨g,fun y => hg y (mem_univ _)⟩
  choose g hg using hm
  refine l.score_le p q (fun z => l.weight R (z * (g z).val)) ?_ ?_ ?_
  · intro z
    simpa using hg z 1
  · intro z hz
    obtain ⟨j,hj⟩ := (isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr (g z).property
    change (p*q⁻¹)^j = (g z).val at hj
    have hh := h z hz j
    rw [hj] at hh
    have hi := l.mul (z*(g z).val*z⁻¹) z
    rw [inv_mul_cancel_right] at hi
    unfold weight
    omega
  · intro z
    apply le_antisymm
    · simpa [u,a,mul_assoc] using hg (z*a) (u⁻¹ * g z)
    · simpa [u,a,mul_assoc] using hg z (u * g (z*a))

private lemma score_far {R : ℕ} (x : G) (hx : l.d x = 8*R) :
    l.score R 1 + (l.ball R).card * (R * (4*R)) ≤ l.score R x := by
  let w := l.weight R
  have h : (l.ball R).card * (R * (4*R)) ≤ ∑ z ∈ l.ball (2*R), w z * (4*R) := by
    calc
      _ = ∑ _z ∈ l.ball R, R * (4*R) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ l.ball R, w z * (4*R) := by
        refine sum_le_sum fun z hz => Nat.mul_le_mul_right _ ?_
        rw [l.mem] at hz
        unfold w weight
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun z hz => l.mem.mpr ((l.mem.mp hz).trans (by omega))) (by intros; omega)
  refine (Nat.add_le_add_left h _).trans ?_
  unfold score
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have hl := l.mul z⁻¹ (z*x)
  rw [inv_mul_cancel_left, l.inv] at hl
  rw [l.mem] at hz
  unfold w
  rw [mul_one, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma bound {R T r E M N : ℕ} (ho : ∀ x : G, orderOf x ≤ E)
    (her : E*r ≤ T) (ht : T ≤ R) (hr : 0 < R)
    (hc : (l.ball (16*R)).card ≤ M * (l.ball T).card)
    (hd : (l.ball (16*R)).card ≤ N * (l.ball r).card)
    (hs : N^M ≤ T)
    (hv : (l.ball (2*R)).card * (128*T) ≤ (l.ball R).card * R) :
    ∀ x, l.d x < 8*R := by
  obtain ⟨c,hc'⟩ := l.coloring ho her ht hc hd
  have no (x : G) (hx : l.d x = 8*R) : False := by
    have h := l.path (A := (l.ball (2*R)).card * (8*T))
      (B := (l.ball (2*R)).card * (2*R)) c (l.score R) (fun p q hq => by
        have hh := l.score_le (R := R) (b := 2*R) p q (fun _ => 0)
          (by intros; omega) (by intros; unfold weight; omega) (by intros; rfl)
        exact hh.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ hq).trans_eq (Nat.mul_one _)) _))
      (fun p q hp hq he => l.score_close p q (hc' p q hp hq he)) x hx.le univ
      (fun _ _ => mem_univ _)
    rw [hx, card_univ, Fintype.card_fin] at h
    have hf := l.score_far x hx
    have hp : 0 < (l.ball R).card * R * R := by have := l.pos R; positivity
    nlinarith only [hf,h,hp,Nat.mul_le_mul_left ((l.ball (2*R)).card * (2*R)) hs,
      Nat.mul_le_mul_right R hv]
  intro x
  induction x using (measure l.d).wf.induction with
  | h x ih =>
    by_cases h : x = 1
    · rw [h,l.one]; omega
    obtain ⟨y,hy,_⟩ := l.step x h
    have := ih y (show l.d y < l.d x by omega)
    exact lt_of_le_of_ne (by omega) (no x)

-- 使 |B(2^j)| / 2^(k j) 最小，从而同时控制从任意更小尺度到 j 的增长。
private lemma scale (k J : ℕ) (hc : Fintype.card G < 2^(k*J)) :
    ∃ j, J < j ∧ j ≤ 2*J ∧ ∀ i ≤ j,
      (l.ball (2^j)).card ≤ 2^(k*(j-i)) * (l.ball (2^i)).card := by
  let f (i : ℕ) := (l.ball (2^i)).card * 2^(k*(2*J-i))
  obtain ⟨j,hj,hm⟩ := exists_min_image (range (2*J+1)) f ⟨0,by simp⟩
  rw [mem_range] at hj
  have hj' : J < j := by
    by_contra! hn
    have h := hm (2*J) (mem_range.mpr (by omega))
    unfold f at h
    simp only [tsub_self, mul_zero, pow_zero, mul_one] at h
    have he : 2^(k*J) ≤ (l.ball (2^j)).card * 2^(k*(2*J-j)) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_left k (show J ≤ 2*J-j by omega))).trans (Nat.le_mul_of_pos_left _ (l.pos _))
    exact hc.not_ge ((he.trans h).trans (card_le_univ _))
  refine ⟨j,hj',by omega,?_⟩
  intro i hi
  have h := hm i (mem_range.mpr (by omega))
  unfold f at h
  rw [show 2*J-i = (j-i)+(2*J-j) by omega, Nat.mul_add, pow_add, ← mul_assoc] at h
  rw [mul_comm]
  exact Nat.le_of_mul_le_mul_right h (by positivity)

def threshold (k : ℕ) :=
  let b := 4*k+7
  k*(b+7)*2^(k*(b+4)) + b + 8

lemma diameter {k J : ℕ} (hn : 0 < n) (hc : Fintype.card G < 2^(k*J))
    (ho : ∀ x : G, orderOf x ≤ 2^(3*n)) (hm : threshold k * n ≤ J) :
    ∀ x, l.d x ≤ 2^(2*J) := by
  obtain ⟨j,hj,hj',h⟩ := l.scale k J hc
  let b := 4*k+7
  let M := 2^(k*(b+4))
  let N := 2^(k*(b+4+3*n))
  let t := j-4
  change (k*(b+7)*M + b + 8) * n ≤ J at hm
  have ha : k*(b+7)*M*n + b + 4 + 3*n ≤ J := by
    nlinarith [Nat.le_mul_of_pos_right b hn]
  have ht : b + 3*n ≤ t := by omega
  let R := 2^t
  let T := 2^(t-b)
  let r := 2^(t-b-3*n)
  have hR : 16*R = 2^j := by
    change 2^4 * 2^t = (2:ℕ)^j
    rw [← pow_add, show 4+t=j by omega]
  have hc' : (l.ball (16*R)).card ≤ M * (l.ball T).card := by
    rw [hR]
    simpa only [show j-(t-b) = b+4 by omega] using h (t-b) (by omega)
  have hd' : (l.ball (16*R)).card ≤ N * (l.ball r).card := by
    rw [hR]
    simpa only [show j-(t-b-3*n) = b+4+3*n by omega] using h (t-b-3*n) (by omega)
  have hv : (l.ball (2*R)).card * (128*T) ≤ (l.ball R).card * R := by
    have hsub : l.ball (2*R) ⊆ l.ball (16*R) := by
      intro x hx
      rw [l.mem] at *
      omega
    have hh : (l.ball (16*R)).card ≤ 2^(k*4) * (l.ball R).card := by
      rw [hR]
      simpa only [show j-t = 4 by omega] using h t (by omega)
    refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans hh)).trans_eq ?_
    have eq : 2^(k*4) * (128*T) = R := by
      change 2^(k*4) * (2^7 * 2^(t-b)) = (2:ℕ)^t
      rw [← pow_add, ← pow_add, show k*4+(7+(t-b))=t by unfold b at *; omega]
    rw [mul_comm _ (l.ball R).card, mul_assoc, eq]
  have he : 2^(3*n) * r ≤ T := by
    unfold r T
    rw [← pow_add, show 3*n+(t-b-3*n)=t-b by omega]
  have hs : N^M ≤ T := by
    unfold N T
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hab : b+4+3*n ≤ (b+7)*n := by nlinarith [Nat.le_mul_of_pos_right b hn]
    have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left k hab)
    rw [← mul_assoc, mul_right_comm _ n M] at this
    omega
  intro x
  have hh := l.bound ho he (Nat.pow_le_pow_right (by decide) (Nat.sub_le t b))
    (by positivity) hc' hd' hs hv x
  apply hh.le.trans
  change 2^3 * 2^t ≤ (2:ℕ)^(2*J)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Gauge

-- 先在对称生成集上定义词长，再把每个逆元替换成对应生成元的非负次幂。
omit [Fintype G] in
private lemma words (S : Set G) [Finite (Subgroup.closure S)] :
    ∃ l : Gauge (Subgroup.closure S), ∀ E : ℕ, (∀ x : Subgroup.closure S, orderOf x ≤ E) →
      ∀ x : Subgroup.closure S, ∃ j ≤ l.d x * E, x.val ∈ S ^ j := by
  classical
  let H := Subgroup.closure S
  let W : Set H := {x | x.val ∈ S ∨ x.val⁻¹ ∈ S}
  have hi (x : H) (k : ℕ) (hx : x ∈ W^k) : x⁻¹ ∈ W^k := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero, Set.mem_one] at *
      rw [hx,inv_one]
    | succ k ih =>
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨y,hy,z,hz,rfl⟩ := hx
      have hin : z⁻¹ ∈ W := by
        change z.val⁻¹ ∈ S ∨ (z.val⁻¹)⁻¹ ∈ S
        rw [inv_inv]
        exact Or.symm hz
      rw [pow_succ', _root_.mul_inv_rev]
      exact Set.mul_mem_mul hin (ih _ hy)
  have hex (x : H) : ∃ k : ℕ, x ∈ W^k := by
    obtain ⟨x,hx⟩ := x
    change x ∈ Subgroup.closure S at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, by rw [pow_one]; exact Or.inl hx⟩
    | one => exact ⟨0, by rw [pow_zero, Set.mem_one]; rfl⟩
    | mul x y hx hy ix iy =>
      obtain ⟨i,hi⟩ := ix
      obtain ⟨j,hj⟩ := iy
      exact ⟨i+j, by rw [pow_add]; exact Set.mul_mem_mul hi hj⟩
    | inv x hx ih =>
      obtain ⟨i,h⟩ := ih
      exact ⟨i, hi _ _ h⟩
  let d (x : H) := Nat.find (hex x)
  have spec (x : H) : x ∈ W^(d x) := Nat.find_spec (hex x)
  have mn (x : H) {k : ℕ} (hx : x ∈ W^k) : d x ≤ k := Nat.find_min' (hex x) hx
  have hmul (x y : H) : d (x*y) ≤ d x + d y :=
    mn _ (by rw [pow_add]; exact Set.mul_mem_mul (spec x) (spec y))
  have hinv (x : H) : d x⁻¹ = d x := by
    apply le_antisymm (mn _ (hi _ _ (spec x)))
    exact mn _ (by simpa using hi _ _ (spec x⁻¹))
  have hstep (x : H) (hx : x ≠ 1) : ∃ y, d x = d y + 1 ∧ d (y⁻¹*x) ≤ 1 := by
    have h := spec x
    cases he : d x with
    | zero => rw [he,pow_zero,Set.mem_one] at h; contradiction
    | succ j =>
      rw [he,pow_succ,Set.mem_mul] at h
      obtain ⟨y,hy,z,hz,hx'⟩ := h
      have hy' := mn y hy
      have hz' : d z ≤ 1 := mn _ (by rwa [pow_one])
      have hh := hmul y z
      rw [hx'] at hh
      exact ⟨y, by omega, by rw [← hx',inv_mul_cancel_left]; exact hz'⟩
  refine ⟨⟨d, Nat.eq_zero_of_le_zero (mn _ (by simp)), hinv, hmul, hstep⟩,?_⟩
  intro E ho
  have hE := (orderOf_pos (1 : H)).trans_le (ho _)
  have hW (x : H) (hx : x ∈ W) : ∃ j ≤ E, x.val ∈ S^j := by
    rcases hx with h | h
    · exact ⟨1,hE,by rwa [pow_one]⟩
    refine ⟨orderOf x⁻¹ - 1, by have := ho x⁻¹; omega, ?_⟩
    have he : (x⁻¹)^(orderOf x⁻¹ - 1) = x := by
      apply mul_right_cancel (b := x⁻¹)
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x⁻¹), pow_orderOf_eq_one, mul_inv_cancel]
    have hev := congrArg H.subtype he
    rw [map_pow] at hev
    change (x.val⁻¹)^(orderOf x⁻¹-1) = x.val at hev
    rw [← hev]
    exact Set.pow_mem_pow h
  have hp (k : ℕ) (x : H) (hx : x ∈ W^k) : ∃ j ≤ k*E, x.val ∈ S^j := by
    induction k generalizing x with
    | zero =>
      rw [pow_zero,Set.mem_one] at hx
      exact ⟨0, by omega, by rw [hx,pow_zero,Set.mem_one]; rfl⟩
    | succ k ih =>
      rw [pow_succ,Set.mem_mul] at hx
      obtain ⟨y,hy,z,hz,rfl⟩ := hx
      obtain ⟨i,hi,hi'⟩ := ih _ hy
      obtain ⟨j,hj,hj'⟩ := hW _ hz
      exact ⟨i+j,by rw [Nat.succ_mul]; omega, by rw [pow_add]; exact Set.mul_mem_mul hi' hj'⟩
  exact fun x => hp _ x (spec x)

open OMA.S_mo_341865

private lemma direct {J k : ℕ} [NeZero n] (hJ : Gauge.threshold k * n ≤ J)
    (hc : (n*n + 2*n)^(2*n) < 2^(k*J))
    (S : Set (U n)) (hS : (Subgroup.closure S : Set (U n)).Finite) :
    directedDiameter S ≤ 2^(2*J+3*n) := by
  let H := Subgroup.closure S
  let : Fintype H := hS.fintype
  obtain ⟨ha,hb⟩ := limits H.subtype (fun _ _ => Subtype.ext)
  obtain ⟨l,hl⟩ := words S
  have hd := l.diameter (NeZero.pos n) (ha.trans_lt hc) hb hJ
  apply Nat.sInf_le
  change (⋃ i ∈ Set.Iic (2^(2*J+3*n)), S^i) = (H : Set (U n))
  ext x
  simp only [Set.mem_iUnion,Set.mem_Iic,SetLike.mem_coe]
  constructor
  · rintro ⟨i,hidx,hi⟩
    clear hidx
    induction i generalizing x with
    | zero => rw [pow_zero,Set.mem_one] at hi; rw [hi]; exact H.one_mem
    | succ i ih =>
      rw [pow_succ,Set.mem_mul] at hi
      obtain ⟨a,ha,b,hb,rfl⟩ := hi
      exact H.mul_mem (ih _ ha) (Subgroup.subset_closure hb)
  · intro hx
    let y : H := ⟨x,hx⟩
    obtain ⟨j,hj,hj'⟩ := hl _ hb y
    exact ⟨j,hj.trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ (hd y)),hj'⟩

private lemma rational {J k : ℕ} [NeZero n] (hJ : Gauge.threshold k * n ≤ J)
    (hc : (n*n + 2*n)^(2*n) < 2^(k*J)) :
    rationalDiameter n ≤ 2^(2*J+3*n) := by
  let D := {d : ℕ | ∃ S : Set (U n),
    (Subgroup.closure S : Set (U n)).Finite ∧ d = directedDiameter S}
  have hu : ∀ d ∈ D, d ≤ 2^(2*J+3*n) := by
    rintro _ ⟨S,hS,rfl⟩
    exact direct hJ hc S hS
  change sSup D ≤ _
  by_cases h : D.Nonempty
  · exact csSup_le h hu
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  simp

private lemma big {a m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (ha : Nat.log 2 n < (m+1)*a) :
    (n*n + 2*n)^(2*n) < 2^((12*a+1)*(m*n)) := by
  have h : n*n + 2*n ≤ n^3 := by
    nlinarith [Nat.mul_le_mul_right n (show n+2 ≤ n*n by nlinarith)]
  have he : (Nat.log 2 n + 1)*3*(2*n) < (12*a+1)*(m*n) := by
    have hu : Nat.log 2 n + 1 ≤ 2*m*a :=
      (show Nat.log 2 n + 1 ≤ (m+1)*a from ha).trans (Nat.mul_le_mul_right _ (by omega))
    nlinarith [Nat.mul_le_mul_right n hu, Nat.mul_pos (show 0 < m from hm) (show 0 < n by omega)]
  refine (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 3)) (2*n)).trans_lt ?_
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by simpa only [Nat.succ_eq_add_one, mul_assoc] using he)

private lemma upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (rationalDiameter n : ℝ) ≤ Real.exp (ε*n*Real.log n) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (5/ε)
  have ha' : 5 ≤ ε * a := by linarith [(div_lt_iff₀ hε).mp ha]
  have hapos : 0 < a := by exact_mod_cast (show (0 : ℝ) < a from (by positivity : (0 : ℝ) < 5/ε).trans ha)
  let k := 12*a+1
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (2^((Gauge.threshold k + 1)*a) : ℕ)] with n hn hn'
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  let m := Nat.log 2 n / a
  have hm : Gauge.threshold k + 1 ≤ m := (Nat.le_div_iff_mul_le hapos).mpr
    ((Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mpr hn')
  have hm1 : 1 ≤ m := by omega
  have hu : Nat.log 2 n < (m+1)*a := by
    by_contra! h
    have : m+1 ≤ m := (Nat.le_div_iff_mul_le hapos).mpr h
    omega
  have hd := rational (k := k) (Nat.mul_le_mul_right n (show Gauge.threshold k ≤ m by omega))
    (big hn hm1 hu)
  have hl : ((m : ℝ)*a)*Real.log 2 ≤ Real.log n := by
    have he : (2 : ℕ)^(m*a) ≤ n :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self (Nat.log 2 n) a)).trans
        (Nat.pow_log_le_self 2 hn0)
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^(m*a))
      (show (2:ℝ)^(m*a) ≤ n by exact_mod_cast he)
    rw [Real.log_pow, Nat.cast_mul] at hh
    exact hh
  refine (show (rationalDiameter n : ℝ) ≤ (2:ℝ)^(2*(m*n)+3*n) by exact_mod_cast hd).trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have ht : (2*(m*n)+3*n : ℕ) ≤ 5*(m*n) := by nlinarith
  have ht' : ((2*(m*n)+3*n : ℕ) : ℝ) ≤ 5*((m:ℝ)*n) := by exact_mod_cast ht
  have hp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ 5*((m:ℝ)*n)*Real.log 2 := mul_le_mul_of_nonneg_right ht' hp
    _ ≤ (ε*a)*((m:ℝ)*n)*Real.log 2 := by gcongr
    _ = ε*n*((m:ℝ)*a*Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end
end D341865

theorem OMA.solution : type_of% @OMA.S_mo_341865.main := by
  exact Or.inl D341865.upper

