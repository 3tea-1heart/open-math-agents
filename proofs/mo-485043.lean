import OMAStatements.S_mo_485043

open OMA.S_mo_485043
open Matrix MvPolynomial
open scoped BigOperators
namespace CentralizerClosure

variable {k : Type} [Field k] {d : ℕ} {A : Submonoid (Mat k d)}

lemma unitMatrix_inj : Function.Injective (unitMatrix A) := by
  intro g h e
  exact Units.ext (Subtype.ext e)

noncomputable section

abbrev Closed (A : Submonoid (Mat k d)) :=
  ∀ a : Mat k d, InClosure (A : Set (Mat k d)) a → a ∈ A

def coord (a : Mat k d) (ij : Fin d × Fin d) := a ij.1 ij.2

lemma inv_mem (hA : Closed A) {a : Mat k d} (ha : a ∈ A) (hd : IsUnit a.det) :
    a⁻¹ ∈ A := by
  let S (n : ℕ) := Set.range fun m : ℕ => coord (a ^ (n + m))
  let I : ℕ →o Ideal (Poly k d) :=
    { toFun := fun n => vanishingIdeal k (S n)
      monotone' := by
        intro i j hij
        apply vanishingIdeal_anti_mono
        rintro _ ⟨m, rfl⟩
        exact ⟨j - i + m, by dsimp only; rw [show i + (j - i + m) = j + m by omega]⟩ }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Poly k d) (Poly k d)) I
  let b := a⁻¹ ^ (n + 1)
  have hb : b * a ^ (n + 1) = 1 := by
    have hc : Commute a⁻¹ a := by
      show a⁻¹ * a = a * a⁻¹
      rw [a.nonsing_inv_mul hd, a.mul_nonsing_inv hd]
    rw [show b = _ from rfl, ← hc.mul_pow, a.nonsing_inv_mul hd, one_pow]
  let f : Fin d × Fin d → Poly k d := fun ij =>
    ∑ j, C (b ij.1 j) * X (j, ij.2)
  have ev (c : Mat k d) (p : Poly k d) :
      aeval (coord c) (bind₁ f p) = value p (b * c) := by
    rw [aeval_bind₁]
    have eq : (fun i => aeval (coord c) (f i)) = coord (b * c) := by
      funext i
      simp [f, coord, Matrix.mul_apply]
    rw [eq]
    rfl
  apply hA
  intro p hp
  have h : bind₁ f p ∈ I (n + 1) := by
    rintro _ ⟨m, rfl⟩
    rw [ev, pow_add _ (n + 1), ← mul_assoc, hb, one_mul]
    exact hp _ (A.pow_mem ha _)
  rw [← hn (n+1) (by omega)] at h
  have h' := (show bind₁ f p ∈ vanishingIdeal k (S n) from h) _ ⟨0, rfl⟩
  have he : b * a ^ n = a⁻¹ := by
    calc
      _ = b * a ^ n * (a * a⁻¹) := by rw [a.mul_nonsing_inv hd, mul_one]
      _ = _ := by rw [← mul_assoc, mul_assoc b, ← pow_succ, hb, one_mul]
  rwa [ev, add_zero, he] at h'

lemma dense (hA : Closed A) (hi : IrreducibleSet (A : Set (Mat k d)))
    {a : Mat k d} (ha : a ∈ A) : InClosure (Set.range (unitMatrix A)) a := by
  intro p hp
  let D : Matrix (Fin d) (Fin d) (Poly k d) := Matrix.of fun i j => X (i,j)
  have he (b : Mat k d) : value D.det b = b.det := by
    unfold value
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [D]
  have hz (b : Mat k d) (hb : b ∈ A) : value D.det b * value p b = 0 := by
    rw [he]
    by_cases h : b.det = 0
    · rw [h, zero_mul]
    have hd := isUnit_iff_ne_zero.mpr h
    let u : Aˣ := ⟨⟨b,hb⟩, ⟨_, inv_mem hA hb hd⟩,
      Subtype.ext (b.mul_nonsing_inv hd), Subtype.ext (b.nonsing_inv_mul hd)⟩
    exact mul_eq_zero_of_right _ (hp b ⟨u, rfl⟩)
  rcases hi.2 D.det p hz with h | h
  · have := h 1 A.one_mem
    rw [he, det_one] at this
    exact (one_ne_zero this).elim
  · exact h a ha

lemma mat_mul (g h : Aˣ) :
    unitMatrix A (g * h) = unitMatrix A g * unitMatrix A h := rfl

@[simp] lemma mat_one : unitMatrix A 1 = 1 := rfl

lemma mat_inv_mul (g : Aˣ) : unitMatrix A g⁻¹ * unitMatrix A g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

lemma mat_mul_inv (g : Aˣ) : unitMatrix A g * unitMatrix A g⁻¹ = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

lemma closure_central {x : Aˣ} {a : Mat k d} (hA : Closed A)
    (hi : IrreducibleSet (A : Set (Mat k d))) (ha : a ∈ A)
    (hc : ∀ g : Aˣ, Commute g x) :
    InClosure (unitMatrix A '' {g : Aˣ | Commute g x}) a := by
  intro p hp
  apply dense hA hi ha p
  rintro _ ⟨g,rfl⟩
  exact hp _ ⟨g,hc g,rfl⟩

lemma exists_noncentral (hA : Closed A) (hi : IrreducibleSet (A : Set (Mat k d)))
    {x : Aˣ} {a : Mat k d} (ha : a ∈ A)
    (hn : ¬ InClosure (unitMatrix A '' {g : Aˣ | Commute g x}) a) :
    ∃ g : Aˣ, ¬ Commute g x := by
  by_contra! h
  exact hn (closure_central hA hi ha h)

-- 对单位中心化子上消失的多项式，零点定理给出含交换子坐标的恒等式。
-- 平移这个恒等式所得的函数张成有限维空间。用极大非零子式消去平移参数，
-- 就能把三元组 (x, x, a) 的闭包条件 LiftAt 转回 a 的闭包条件。
abbrev Ix (d : ℕ) := Fin d × Fin d

def universal (k : Type) [Field k] (d : ℕ) : Mat (Poly k d) d :=
  Matrix.of fun i j => X (i,j)

lemma vanishing_certificate [IsAlgClosed k]
    (hA : Closed A) (x : Aˣ) {p : Poly k d}
    (hp : ∀ b ∈ unitMatrix A '' {g : Aˣ | Commute g x}, value p b = 0) :
    ∃ (n : ℕ) (q : Ix d → Poly k d), ∀ g : Aˣ,
      value p (unitMatrix A g) ^ n =
        (unitMatrix A g).det⁻¹ ^ n *
        ∑ i : Ix d, value (q i) (unitMatrix A g) *
          coord (unitMatrix A x * unitMatrix A g - unitMatrix A g * unitMatrix A x) i := by
  let Y := universal k d
  let z := (unitMatrix A x).map (C : k →+* Poly k d)
  let w : Ix d → Poly k d := fun i => (z * Y - Y * z) i.1 i.2
  have hw (b : Mat k d) (i : Ix d) :
      aeval (coord b) (w i) = coord (unitMatrix A x * b - b * unitMatrix A x) i := by
    simp [coord, w, z, Y, universal, Matrix.mul_apply]
  have hd (b : Mat k d) : aeval (coord b) Y.det = b.det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [Y, universal, coord]
  let J := vanishingIdeal k (coord '' (A : Set (Mat k d)))
  let I := J ⊔ Ideal.span (Set.range w)
  have hv : Y.det * p ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro c hc
    let b : Mat k d := Matrix.of fun i j => c (i,j)
    have hb : coord b = c := by ext; rfl
    rw [← hb] at hc ⊢
    rw [map_mul, hd]
    by_cases he : b.det = 0
    · exact mul_eq_zero_of_left he _
    have hm : b ∈ A := by
      apply hA
      intro f hf
      apply hc
      apply (show J ≤ I from le_sup_left)
      rintro _ ⟨a,ha,rfl⟩
      exact hf a ha
    have hu := isUnit_iff_ne_zero.mpr he
    let g : Aˣ := ⟨⟨b,hm⟩, ⟨_, inv_mem hA hm hu⟩,
      Subtype.ext (b.mul_nonsing_inv hu), Subtype.ext (b.nonsing_inv_mul hu)⟩
    have hg : Commute g x := by
      apply unitMatrix_inj
      change b * unitMatrix A x = unitMatrix A x * b
      symm
      apply sub_eq_zero.mp
      ext i j
      change coord _ (i,j) = 0
      rw [← hw]
      exact hc _ ((show Ideal.span (Set.range w) ≤ I from le_sup_right)
        (Ideal.subset_span (Set.mem_range_self (i,j))))
    exact mul_eq_zero_of_right _ (hp _ ⟨g,hg,rfl⟩)
  obtain ⟨n,hn⟩ := hv
  obtain ⟨r, hr, s, hs, he⟩ := Submodule.mem_sup.mp hn
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  refine ⟨n, q, fun g => ?_⟩
  have hb := hr _ ⟨unitMatrix A g, g.val.property, rfl⟩
  have h := congrArg (aeval (coord (unitMatrix A g)) (R := k)) he
  simp only [map_add, hb, zero_add, map_sum, map_mul, hw, map_pow, hd] at h
  have hg : (unitMatrix A g).det ≠ 0 := by
    have gg := congrArg Matrix.det (mat_mul_inv g)
    rw [Matrix.det_mul, Matrix.det_one] at gg
    exact left_ne_zero_of_mul_eq_one gg
  change aeval (coord (unitMatrix A g)) p ^ n = (unitMatrix A g).det⁻¹ ^ n *
    ∑ i : Ix d, aeval (coord (unitMatrix A g)) (q i) * _
  rw [h, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul]

section Functions
variable {I J T : Type}

def sep (k I J : Type) [Field k] : Subalgebra k (J → I → k) where
  carrier := {f | ∃ V : Submodule k (I → k), V.FG ∧ ∀ j, f j ∈ V}
  mul_mem' := by
    rintro f g ⟨V,hV,hf⟩ ⟨W,hW,hg⟩
    exact ⟨_, hV.mul hW, fun j => Submodule.mul_mem_mul (hf j) (hg j)⟩
  add_mem' := by
    rintro f g ⟨V,hV,hf⟩ ⟨W,hW,hg⟩
    exact ⟨_, hV.sup hW, fun j => Submodule.add_mem_sup (hf j) (hg j)⟩
  algebraMap_mem' := fun a => ⟨_, Submodule.fg_span_singleton (R := k) (fun _ => a),
    fun _ => Submodule.mem_span_singleton_self _⟩

lemma sep_left (f : I → k) : (fun _ : J => f) ∈ sep k I J :=
  ⟨_, Submodule.fg_span_singleton (R := k) f, fun _ => Submodule.mem_span_singleton_self _⟩

lemma sep_right (f : J → k) : (fun j => fun _ : I => f j) ∈ sep k I J := by
  refine ⟨_, Submodule.fg_span_singleton (R := k) (1 : I → k), fun j =>
    Submodule.mem_span_singleton.mpr ⟨f j, ?_⟩⟩
  ext
  simp

def minorMat (f : J → I → k) {n : ℕ} (u : Fin n → I) (v : Fin n → J) :=
  Matrix.of fun i j => f (v j) (u i)

lemma max_minor {f : J → I → k} (hf : f ∈ sep k I J) :
    ∃ (n : ℕ) (u : Fin n → I) (v : Fin n → J),
      (minorMat f u v).det ≠ 0 ∧
      ∀ (u : Fin (n+1) → I) (v : Fin (n+1) → J), (minorMat f u v).det = 0 := by
  classical
  obtain ⟨V, hV, h⟩ := hf
  have := (Submodule.fg_iff_finiteDimensional V).mp hV
  let S := {n : ℕ | ∃ (u : Fin n → I) (v : Fin n → J), (minorMat f u v).det ≠ 0}
  have hb : BddAbove S := by
    refine ⟨Module.finrank k V, ?_⟩
    rintro n ⟨u,v,huv⟩
    let L : (I → k) →ₗ[k] (Fin n → k) :=
      ⟨⟨fun z => z ∘ u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hs : Submodule.span k (Set.range (minorMat f u v).col) ≤ V.map L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_, h (v i), rfl⟩
    have hx := (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le L V)
    rwa [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_of_det_ne_zero huv,
      Fintype.card_fin] at hx
  obtain ⟨n, ⟨u,v,hv⟩,hn⟩ := hb.exists_isGreatest_of_nonempty
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  exact ⟨n,u,v,hv,fun i j => by_contra fun h => (Nat.not_succ_le_self n) (hn ⟨i,j,h⟩)⟩

def PFun (S : Subalgebra k (I → k)) (f : I → k) : Prop := f ∈ S

variable {S : Subalgebra k (I → k)} {f g : I → k}

lemma pc (c : k) : PFun S (fun _ => c) := S.algebraMap_mem c
lemma PFun.mul (a : PFun S f) (b : PFun S g) : PFun S (fun i => f i * g i) :=
  S.mul_mem a b
lemma PFun.add (a : PFun S f) (b : PFun S g) : PFun S (fun i => f i + g i) :=
  S.add_mem a b
lemma PFun.sub (a : PFun S f) (b : PFun S g) : PFun S (fun i => f i - g i) :=
  S.sub_mem a b
lemma PFun.pow (a : PFun S f) (n : ℕ) : PFun S (fun i => f i ^ n) :=
  S.pow_mem a n
lemma psum [Fintype T] {a : I → T → k} (h : ∀ j, PFun S (fun i => a i j)) :
    PFun S (fun i => ∑ j, a i j) := by
  have hh := S.sum_mem (t := Finset.univ) (f := fun j i => a i j) (fun j _ => h j)
  unfold PFun
  convert hh using 2
  simp
lemma pprod [Fintype T] {a : I → T → k} (h : ∀ j, PFun S (fun i => a i j)) :
    PFun S (fun i => ∏ j, a i j) := by
  have hh := S.prod_mem (t := Finset.univ) (f := fun j i => a i j) (fun j _ => h j)
  unfold PFun
  convert hh using 2
  simp

def PMat (S : Subalgebra k (I → k)) (b : I → Mat k d) :=
  ∀ i j, PFun S (fun t => b t i j)

variable {b c : I → Mat k d}

lemma pmc (x : Mat k d) : PMat S (fun _ => x) := fun i j => pc (x i j)
lemma PMat.mul (a : PMat S b) (h : PMat S c) : PMat S (fun t => b t * c t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact psum fun r => (a i r).mul (h r j)

lemma PMat.sub (a : PMat S b) (h : PMat S c) : PMat S (fun t => b t - c t) :=
  fun i j => (a i j).sub (h i j)

lemma PMat.det (a : PMat S b) : PFun S (fun t => (b t).det) := by
  classical
  simp only [Matrix.det_apply']
  exact psum fun σ => (pc _).mul (pprod fun i => a (σ i) i)

lemma PMat.eval (a : PMat S b) (p : Poly k d) : PFun S (fun t => value p (b t)) := by
  induction p using MvPolynomial.induction_on with
  | C z => simpa [value] using (pc (S := S) z)
  | add p q h g => simpa only [value, map_add] using h.add g
  | mul_X p i h => simpa only [value, map_mul, eval_X] using h.mul (a i.1 i.2)

end Functions

def flatSep (k I J : Type) [Field k] : Subalgebra k (J × I → k) :=
  (sep k I J).comap {
    toFun := fun f j i => f (j,i)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

abbrev Shift (A : Submonoid (Mat k d)) := Aˣ × Aˣ

def move (s : Shift A) (a : Mat k d) := unitMatrix A s.1 * a * unitMatrix A s.2

def testFn (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d)
    (y z : Mat k d) (s : Shift A) (g : Aˣ) :=
  value p (move s (unitMatrix A g)) ^ n -
  (move s (unitMatrix A g)).det⁻¹ ^ n *
  ∑ i : Ix d, value (q i) (move s (unitMatrix A g)) *
    coord (move s (y * unitMatrix A g - unitMatrix A g * z)) i

lemma test_sep (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d) (y z : Mat k d) :
    testFn (A := A) p n q y z ∈ sep k Aˣ (Shift A) := by
  let S := flatSep k Aˣ (Shift A)
  let B := Shift A × Aˣ
  have l : PMat S (fun t : B => unitMatrix A t.1.1) :=
    fun i j => sep_right (fun s : Shift A => unitMatrix A s.1 i j)
  have r : PMat S (fun t : B => unitMatrix A t.1.2) :=
    fun i j => sep_right (fun s : Shift A => unitMatrix A s.2 i j)
  have u : PMat S (fun t : B => unitMatrix A t.2) :=
    fun i j => sep_left (fun g : Aˣ => unitMatrix A g i j)
  have hd : PFun S (fun t : B => (move t.1 (unitMatrix A t.2)).det⁻¹) := by
    simp only [move, Matrix.det_mul, mul_inv]
    have h₁ : PFun S (fun t : B => (unitMatrix A t.1.1).det⁻¹) :=
      sep_right (fun s : Shift A => (unitMatrix A s.1).det⁻¹)
    have h₂ : PFun S (fun t : B => (unitMatrix A t.2).det⁻¹) :=
      sep_left (fun g : Aˣ => (unitMatrix A g).det⁻¹)
    have h₃ : PFun S (fun t : B => (unitMatrix A t.1.2).det⁻¹) :=
      sep_right (fun s : Shift A => (unitMatrix A s.2).det⁻¹)
    exact (h₁.mul h₂).mul h₃
  have b := (l.mul u).mul r
  have c := (l.mul (((pmc y).mul u).sub (u.mul (pmc z)))).mul r
  change PFun S (fun t : B => testFn p n q y z t.1 t.2)
  exact ((b.eval p).pow n).sub ((hd.pow n).mul
    (psum fun i : Ix d => (b.eval (q i)).mul (c i.1 i.2)))

lemma test_moving (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d)
    (x r s g : Aˣ) (b : Shift A) :
    testFn p n q (unitMatrix A (r*x*r⁻¹)) (unitMatrix A (s*x*s⁻¹)) b g =
      testFn p n q (unitMatrix A x) (unitMatrix A x) (b.1 * r,s⁻¹ * b.2) (r⁻¹*g*s) := by
  have h : move (b.1 * r,s⁻¹ * b.2) (unitMatrix A (r⁻¹*g*s)) = move b (unitMatrix A g) := by
    unfold move
    rw [← mat_mul, ← mat_mul, ← mat_mul, ← mat_mul]
    congr 1
    group
  unfold testFn
  rw [h]
  have he : move b (unitMatrix A (r*x*r⁻¹)*unitMatrix A g -
      unitMatrix A g*unitMatrix A (s*x*s⁻¹)) =
      move (b.1 * r,s⁻¹ * b.2) (unitMatrix A x * unitMatrix A (r⁻¹*g*s) -
        unitMatrix A (r⁻¹*g*s) * unitMatrix A x) := by
    simp only [move, mul_sub, sub_mul, ← mat_mul]
    congr 2 <;> group
  rw [he]

lemma test_diag (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d)
    (y z : Mat k d) (b : Shift A) (g : Aˣ)
    (hg : y * unitMatrix A g = unitMatrix A g * z) :
    testFn p n q y z b g = value p (move b (unitMatrix A g)) ^ n := by
  simp [testFn, hg, move, coord]

def PolyTriple (f : Mat k d → Mat k d → Mat k d → k) :=
  ∀ (I : Type) (S : Subalgebra k (I → k)) (y z b : I → Mat k d),
    PMat S y → PMat S z → PMat S b → PFun S (fun i => f (y i) (z i) (b i))

def LiftAt (x : Aˣ) (a : Mat k d) : Prop :=
  ∀ f : Mat k d → Mat k d → Mat k d → k, PolyTriple f →
    (∀ (r s g : Aˣ), unitMatrix A (r*x*r⁻¹) * unitMatrix A g =
        unitMatrix A g * unitMatrix A (s*x*s⁻¹) →
      f (unitMatrix A (r*x*r⁻¹)) (unitMatrix A (s*x*s⁻¹)) (unitMatrix A g) = 0) →
    f (unitMatrix A x) (unitMatrix A x) a = 0

def augment (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d)
    {m : ℕ} (u : Fin m → Aˣ) (v : Fin m → Shift A) (y z a : Mat k d) :
    Mat k (m+1) :=
  Matrix.of fun i j =>
    let s : Shift A := (Fin.cons (1,1) v : Fin (m+1) → Shift A) j
    Fin.cases (value p (move s a) ^ n)
      (fun l => testFn p n q y z s (u l)) i

lemma poly_augment (p : Poly k d) (n : ℕ) (q : Ix d → Poly k d)
    {m : ℕ} (u : Fin m → Aˣ) (v : Fin m → Shift A) :
    PolyTriple (fun y z a => (augment p n q u v y z a).det) := by
  intro I S y z a hy hz ha
  apply PMat.det
  intro i j
  let b : Shift A := (Fin.cons (1,1) v : Fin (m+1) → Shift A) j
  cases i using Fin.cases with
  | zero =>
    exact ((((pmc (unitMatrix A b.1)).mul ha).mul (pmc (unitMatrix A b.2))).eval p).pow n
  | succ l =>
    let g := unitMatrix A (u l)
    have c := ((pmc (unitMatrix A b.1)).mul
      ((hy.mul (pmc g)).sub ((pmc g).mul hz))).mul (pmc (unitMatrix A b.2))
    exact (pc (value p (move b g) ^ n)).sub ((pc ((move b g).det⁻¹ ^ n)).mul
      (psum fun t : Ix d => (pc (value (q t) (move b g))).mul (c t.1 t.2)))

theorem lift_closure [IsAlgClosed k] (hA : Closed A)
    {x : Aˣ} {a : Mat k d} (hl : LiftAt x a) :
    InClosure (unitMatrix A '' {g : Aˣ | Commute g x}) a := by
  intro p hp
  obtain ⟨n,q,hq⟩ := vanishing_certificate hA x hp
  let F := testFn (A := A) p n q (unitMatrix A x) (unitMatrix A x)
  obtain ⟨m,u,v,huv,hm⟩ := max_minor (f := F) (test_sep p n q _ _)
  have h0 : ∀ g, F (1,1) g = 0 := by
    intro g
    simpa [F, testFn, move] using sub_eq_zero.mpr (hq g)
  have h := hl (fun y z a => (augment p n q u v y z a).det) (poly_augment p n q u v) (by
    intro r s g hg
    let U : Fin (m+1) → Aˣ := Fin.cons g u
    let V : Fin (m+1) → Shift A := Fin.cons (1,1) v
    have he : augment p n q u v (unitMatrix A (r*x*r⁻¹)) (unitMatrix A (s*x*s⁻¹))
        (unitMatrix A g) = minorMat F
          (fun i => r⁻¹ * U i * s) (fun j => ((V j).1 * r, s⁻¹ * (V j).2)) := by
      ext i j
      change _ = F ((V j).1 * r, s⁻¹ * (V j).2) (r⁻¹ * U i * s)
      unfold F
      rw [← test_moving]
      cases i using Fin.cases with
      | zero => rw [show U 0 = g from rfl, test_diag _ _ _ _ _ _ _ hg]; rfl
      | succ l => rfl
    rw [he]
    exact hm _ _)
  let B := augment p n q u v (unitMatrix A x) (unitMatrix A x) a
  have ht : ∀ i : Fin m, B i.succ 0 = 0 := fun i => h0 (u i)
  have hb : B 0 0 = value p a ^ n := by
    change value p (move (A := A) (1,1) a) ^ n = _
    simp [move]
  have he : B.submatrix (0 : Fin (m+1)).succAbove Fin.succ = minorMat F u v := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero]
    rfl
  change B.det = 0 at h
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, he, hb] at h
  simp only [ht, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul] at h
  by_contra hne
  exact mul_ne_zero (pow_ne_zero n hne) huv h

section Specialization

variable {I J : Type}

-- 用 Option I 的 none 表示特殊点，some i 表示一般点。
-- Limit 要求所选函数代数上的恒等式能延伸到特殊点。projective 在扩大
-- 函数代数的同时为一族射影点选取代表元，使特殊点的坐标不全为零。
def Limit (S : Subalgebra k (Option I → k)) : Prop :=
  ∀ {f}, PFun S f → (∀ i, f (some i) = 0) → f none = 0

def tailMap (k I : Type) [Field k] : (Option I → k) →+* (I → k) where
  toFun f i := f (some i)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def startMap (k I : Type) [Field k] : (Option I → k) →+* k where
  toFun f := f none
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma dominate_place {R K : Type} [CommRing R] [Field K] (u : R →+* K)
    (P : Ideal R) [hP : P.IsPrime] (hk : RingHom.ker u ≤ P) :
    ∃ V : ValuationSubring K, (∀ f, u f ∈ V) ∧ ∀ f ∈ P, u f ∈ V.nonunits := by
  have he : Ideal.comap u.rangeRestrict ⊥ ≤ P := by
    intro x hx
    have h : u.rangeRestrict x = 0 := hx
    exact hk (show u x = 0 from congrArg Subtype.val h)
  have hne : P.map u.rangeRestrict ≠ ⊤ := by
    intro e
    have eq := Ideal.comap_map_of_surjective u.rangeRestrict u.rangeRestrict_surjective P
    rw [e, Ideal.comap_top, sup_eq_left.mpr he] at eq
    exact hP.ne_top eq.symm
  obtain ⟨V,hB,hm⟩ := Ideal.image_subset_nonunits_valuationSubring (A := u.range) _ hne
  exact ⟨V,fun f => hB ⟨f,rfl⟩,fun f hf => hm ⟨u.rangeRestrict f,Ideal.mem_map_of_mem _ hf,rfl⟩⟩

lemma choose_place {S : Subalgebra k (Option I → k)} (hS : Limit S) :
    ∃ (K : Type) (_ : Field K) (φ : (I → k) →+* K) (V : ValuationSubring K),
      (∀ f ∈ S, φ (tailMap k I f) ∈ V) ∧
      ∀ f ∈ S, f none = 0 → φ (tailMap k I f) ∈ V.nonunits := by
  let r := (tailMap k I).comp S.val.toRingHom
  let o := (startMap k I).comp S.val.toRingHom
  let P := RingHom.ker o
  have hP : P.IsPrime := RingHom.ker_isPrime o
  obtain ⟨Q, _, hQ, hqp⟩ := Ideal.exists_ideal_comap_le_prime (f := r) P ⊥
    (by
      intro x hx
      have he : r x = 0 := hx
      exact hS x.property fun i => congrFun he i)
  let K := FractionRing ((I → k) ⧸ Q)
  let φ := (algebraMap ((I → k) ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  have hk : RingHom.ker (φ.comp r) ≤ P := by
    intro x hx
    have he : φ (r x) = 0 := hx
    exact hqp (show r x ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective ((I → k) ⧸ Q) K) (he.trans (map_zero _).symm)))
  obtain ⟨V,hB,hm⟩ := dominate_place (φ.comp r) P hk
  exact ⟨K, inferInstance, φ, V, fun f hf => hB ⟨f,hf⟩, fun f hf he => hm ⟨f,hf⟩ he⟩

lemma algPoint [IsAlgClosed k] (B : Type) [CommRing B] [Nontrivial B]
    [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

open IsLocalRing

lemma refine_place [IsAlgClosed k] [Finite J] {S : Subalgebra k (Option I → k)}
    {K : Type} [Field K] (φ : (I → k) →+* K) (V : ValuationSubring K)
    (hV : ∀ f ∈ S, φ (tailMap k I f) ∈ V)
    (h0 : ∀ f ∈ S, f none = 0 → φ (tailMap k I f) ∈ V.nonunits)
    (z : J → I → k) (hz : ∀ j, φ (z j) ∈ V) :
    ∃ T : Subalgebra k (Option I → k), S ≤ T ∧ Limit T ∧
      ∃ b : J → k, (∀ j, PFun T (fun t => t.elim (b j) (z j))) ∧
      ∀ j, φ (z j) = 1 → b j = 1 := by
  let ψ := φ.comp (tailMap k I)
  let c : k →+* V := (ψ.comp (algebraMap k (Option I → k))).codRestrict V.toSubring
    (fun x => hV _ (S.algebraMap_mem x))
  let := c.toAlgebra
  let u (j : J) : V := ⟨φ (z j),hz j⟩
  let w (j : J) := residue V (u j)
  let B := Algebra.adjoin k (Set.range w)
  have : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨e⟩ := algPoint (k := k) B
  let T : Subalgebra k (Option I → k) :=
    { carrier := {f | ∃ v : V, ∃ b : B, (v : K) = ψ f ∧ (b : ResidueField V) = residue V v ∧
          e b = f none}
      mul_mem' := by
        rintro f g ⟨v,b,hv,hb,he⟩ ⟨u,a,hu,ha,hd⟩
        exact ⟨v*u,b*a,by simp [hv,hu],by simp [hb,ha],by simp [he,hd]⟩
      add_mem' := by
        rintro f g ⟨v,b,hv,hb,he⟩ ⟨u,a,hu,ha,hd⟩
        exact ⟨v+u,b+a,by simp [hv,hu],by simp [hb,ha],by simp [he,hd]⟩
      algebraMap_mem' := fun x =>
        ⟨c x,algebraMap k B x,rfl,rfl,e.commutes x⟩ }
  refine ⟨T, ?_, ?_, fun j => e ⟨w j, Algebra.subset_adjoin (Set.mem_range_self _)⟩, ?_, ?_⟩
  · intro f hf
    let v : V := ⟨ψ f,hV _ hf⟩
    refine ⟨v,algebraMap k B (f none),rfl,?_,e.commutes _⟩
    change residue V (c (f none)) = residue V v
    apply sub_eq_zero.mp
    rw [← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff, ← V.mem_nonunits_iff]
    have hm := h0 _ (S.sub_mem (S.algebraMap_mem (f none)) hf) (sub_self (f none))
    change ψ (_ - f) ∈ V.nonunits at hm
    rw [map_sub] at hm
    exact hm
  · rintro f ⟨v,b,hv,hb,he⟩ hf
    have h : tailMap k I f = 0 := funext hf
    have hv' : v = 0 := Subtype.ext (hv.trans (by change φ (tailMap k I f) = 0; rw [h,map_zero]))
    have hb' : b = 0 := Subtype.ext (hb.trans (by rw [hv',map_zero]; rfl))
    rw [← he, hb', map_zero]
  · exact fun j => ⟨u j,⟨w j,Algebra.subset_adjoin (Set.mem_range_self _)⟩,rfl,rfl,rfl⟩
  · intro j hj
    have hu : u j = 1 := Subtype.ext hj
    have hw : (⟨w j, Algebra.subset_adjoin (Set.mem_range_self _)⟩ : B) = 1 :=
      Subtype.ext (show residue V (u j) = 1 by rw [hu,map_one])
    exact (congrArg e hw).trans (map_one e)

lemma projective [IsAlgClosed k] [Fintype J] {S : Subalgebra k (Option I → k)}
    (hS : Limit S) (x : J → I → k) (hx : ∀ i, ∃ j, x j i ≠ 0) :
    ∃ (T : Subalgebra k (Option I → k)) (b : Option I → J → k),
      S ≤ T ∧ Limit T ∧ (∀ j, PFun T (fun t => b t j)) ∧
      (∃ j, b none j ≠ 0) ∧ ∀ i, ∃ c : k, ∀ j, b (some i) j = c * x j i := by
  classical
  obtain ⟨K,hK,φ,V,hV,h0⟩ := choose_place hS
  choose f hf using hx
  let w (j : J) (i : I) := if f i = j then (x j i)⁻¹ else 0
  have he : ∑ j, w j * x j = 1 := by
    ext i
    simp only [Finset.sum_apply, Pi.mul_apply, w, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, inv_mul_cancel₀ (hf i), Pi.one_apply]
  have hn : ∃ j, φ (x j) ≠ 0 := by
    by_contra! h
    have h' := congrArg φ he
    simp [h] at h'
  obtain ⟨l,hl⟩ := hn
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image (fun j => V.valuation (φ (x j)))
    ⟨l,Finset.mem_univ _⟩
  have hne : φ (x r) ≠ 0 := by
    intro e
    have := hr l (Finset.mem_univ l)
    simp [e,hl] at this
  let a := fun i => (x r i)⁻¹
  have ha : φ a = (φ (x r))⁻¹ := by
    have h : x r * a * x r = x r := by
      ext i
      simp [a]
    have hh := congrArg φ h
    rw [map_mul,map_mul] at hh
    exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hne (hh.trans (one_mul _).symm))
  let z (j : J) := a * x j
  have hz (j : J) : φ (z j) ∈ V := by
    obtain ⟨t,ht⟩ := (V.valuation_le_iff _ _).mp (hr j (Finset.mem_univ _))
    rw [show z j = a * x j from rfl, map_mul, ha, ← ht, mul_left_comm,
      inv_mul_cancel₀ hne, mul_one]
    exact t.property
  obtain ⟨T,hT,hL,b,hb,hb1⟩ := refine_place φ V hV h0 z hz
  refine ⟨T,fun t j => t.elim (b j) (z j), hT,hL,hb,⟨r,?_⟩,fun i => ⟨a i,fun _ => rfl⟩⟩
  exact (hb1 r (by simp [z,ha,hne])).trans_ne one_ne_zero

lemma Limit.transfer {S : Subalgebra k (Option I → k)} (h : Limit S)
    {f g : Option I → k} (hf : PFun S f) (hg : PFun S g)
    (he : ∀ i, f (some i) = g (some i)) : f none = g none :=
  sub_eq_zero.mp (h (hf.sub hg) fun i => sub_eq_zero.mpr (he i))

lemma Limit.mats {S : Subalgebra k (Option I → k)} (h : Limit S)
    {f g : Option I → Mat k d} (hf : PMat S f) (hg : PMat S g)
    (he : ∀ i, f (some i) = g (some i)) : f none = g none := by
  ext a b
  exact h.transfer (hf a b) (hg a b) fun i => congrArg (fun z : Mat k d => z a b) (he i)

def affineFamily (a : Mat k d) (b : I → Mat k d) (t : Option I) := t.elim a b

lemma family_limit {a : Mat k d} {b : I → Mat k d} (ha : InClosure (Set.range b) a) :
    ∃ S : Subalgebra k (Option I → k), Limit S ∧ PMat S (affineFamily a b) := by
  let f (i : Ix d) (t : Option I) := coord (affineFamily a b t) i
  let e : Poly k d →ₐ[k] (Option I → k) := aeval f
  have he (p : Poly k d) (t) : e p t = value p (affineFamily a b t) := by
    induction p using MvPolynomial.induction_on with
    | C z => simp [e,value]
    | add p q hp hq => simp only [map_add, Pi.add_apply,hp,hq,value]
    | mul_X p i h =>
      rw [map_mul, Pi.mul_apply, h]
      simp [e,f,coord,value]
  refine ⟨e.range, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩ hp
    change e p none = 0
    rw [he]
    apply ha p
    rintro _ ⟨i,rfl⟩
    exact (he p (some i)).symm.trans (hp i)
  · intro i j
    exact ⟨X (i,j),by simp [e,f,coord]⟩

end Specialization

section Subspaces
open Module
variable {I V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

def PVec (S : Subalgebra k (I → k)) (x : I → V) :=
  ∀ l : V →ₗ[k] k, PFun S (fun i => l (x i))

variable {S : Subalgebra k (I → k)} {x y : I → V}

lemma pvc (v : V) : PVec S (fun _ => v) := fun l => pc (l v)
lemma PVec.lin (h : PVec S x) (l : V →ₗ[k] W) : PVec S (fun i => l (x i)) :=
  fun f => h (f.comp l)
lemma PVec.add (h : PVec S x) (g : PVec S y) : PVec S (fun i => x i + y i) := by
  intro l
  simp only [map_add]
  exact (h l).add (g l)
lemma PVec.sub (h : PVec S x) (g : PVec S y) : PVec S (fun i => x i - y i) := by
  intro l
  simp only [map_sub]
  exact (h l).sub (g l)
lemma PVec.smul {f : I → k} (h : PVec S x) (g : PFun S f) :
    PVec S (fun i => f i • x i) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact g.mul (h l)
lemma pvsum {J : Type} [Fintype J] {v : I → J → V} (h : ∀ j, PVec S (fun i => v i j)) :
    PVec S (fun i => ∑ j, v i j) := by
  intro l
  simp only [map_sum]
  exact psum fun j => h j l

lemma PVec.matrix {b : I → Mat k d} (h : PVec S b) : PMat S b :=
  fun i j => h ⟨⟨fun b => b i j, fun _ _ => rfl⟩,fun _ _ => rfl⟩

lemma PMat.vec {b : I → Mat k d} (h : PMat S b) : PVec S b := by
  have he : b = fun t => ∑ i, ∑ j, b t i j • (Matrix.single i j (1 : k)) := by
    funext t
    simpa [Matrix.smul_single] using matrix_eq_sum_single (b t)
  rw [he]
  exact pvsum fun i => pvsum fun j => (pvc _).smul (h i j)

lemma PVec.pair (h : PVec S x) {z : I → W} (g : PVec S z) :
    PVec S (fun i => (x i, z i)) := by
  intro l
  have e (v : V) (w : W) : l (v,w) =
      l (LinearMap.inl k V W v) + l (LinearMap.inr k V W w) := by
    rw [← map_add]
    simp
  rw [show (fun i => l (x i,z i)) = _ from funext (fun i => e (x i) (z i))]
  exact (h (l.comp (LinearMap.inl k V W))).add (g (l.comp (LinearMap.inr k V W)))

lemma PVec.fst {z : I → V × W} (g : PVec S z) : PVec S (fun i => (z i).1) :=
  g.lin (LinearMap.fst k V W)
lemma PVec.snd {z : I → V × W} (g : PVec S z) : PVec S (fun i => (z i).2) :=
  g.lin (LinearMap.snd k V W)

variable {U : Subalgebra k (Option I → k)}

lemma Limit.subspace (hu : Limit U) {f : Option I → V} (hf : PVec U f)
    {D : Submodule k V} (h : ∀ i, f (some i) ∈ D) : f none ∈ D := by
  by_contra hn
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hl
  apply hu (hf l)
  intro i
  have : l (f (some i)) ∈ D.map l := ⟨_,h i,rfl⟩
  rwa [he, Submodule.mem_bot] at this

def limSpace (U : Subalgebra k (Option I → k)) (D : I → Submodule k V) : Submodule k V where
  carrier := {v | ∃ f : Option I → V, PVec U f ∧ (∀ i, f (some i) ∈ D i) ∧ f none = v}
  zero_mem' := ⟨_,pvc 0,fun i => (D i).zero_mem,rfl⟩
  add_mem' := by
    rintro a b ⟨x,hx,h,rfl⟩ ⟨y,hy,g,rfl⟩
    exact ⟨_, hx.add hy, fun i => (D i).add_mem (h i) (g i),rfl⟩
  smul_mem' := by
    rintro c a ⟨x,hx,h,rfl⟩
    exact ⟨_, hx.smul (pc c),fun i => (D i).smul_mem _ (h i),rfl⟩

lemma limSpace_mono {T : Subalgebra k (Option I → k)} (h : U ≤ T)
    (D : I → Submodule k V) : limSpace U D ≤ limSpace T D := by
  rintro _ ⟨x,hx,g,rfl⟩
  exact ⟨x,fun l => h (hx l),g,rfl⟩

variable [FiniteDimensional k V]

lemma project_vec [IsAlgClosed k] (hu : Limit U) (v : I → V) (hv : ∀ i, v i ≠ 0) :
    ∃ (T : Subalgebra k (Option I → k)) (b : Option I → V),
      U ≤ T ∧ Limit T ∧ PVec T b ∧ b none ≠ 0 ∧ ∀ i, ∃ c : k, b (some i) = c • v i := by
  let e := finBasis k V
  obtain ⟨T,b,ht,hL,hb,⟨j,hj⟩,he⟩ :=
    projective hu (fun j i => e.repr (v i) j) (by
      intro i
      by_contra! h
      exact hv i (e.repr.injective (by ext j; simpa using h j)))
  refine ⟨T,fun t => ∑ j, b t j • e j,ht,hL,
    pvsum fun i => (pvc _).smul (hb i), ?_, ?_⟩
  · intro h
    have hf := congrArg (e.coord j) h
    apply hj; simpa [map_sum,Module.Basis.coord_apply,Finsupp.single_apply] using hf
  · intro i
    obtain ⟨c,hc⟩ := he i
    exact ⟨c, by simp only [hc,mul_smul, ← Finset.smul_sum, e.sum_repr]⟩

theorem big_limit [IsAlgClosed k] (hu : Limit U) (D : I → Submodule k V) :
    ∃ T : Subalgebra k (Option I → k), U ≤ T ∧ Limit T ∧
        ∃ j, finrank k (D j) ≤ finrank k (limSpace T D) := by
  let s := {n : ℕ | ∃ T : Subalgebra k (Option I → k), U ≤ T ∧ Limit T ∧
    finrank k (limSpace T D) = n}
  have hb : BddAbove s := by
    refine ⟨finrank k V, ?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨_,⟨T,hT,hL,rfl⟩,hm⟩ := hb.exists_isGreatest_of_nonempty
    ⟨_,U,le_rfl,hu,rfl⟩
  refine ⟨T,hT,hL,?_⟩
  by_contra! h
  obtain ⟨W,hW⟩ := (limSpace T D).exists_isCompl
  have hw := Submodule.finrank_add_eq_of_isCompl hW
  have hne (i) : D i ⊓ W ≠ ⊥ := by
    intro he
    have hh := Submodule.finrank_add_finrank_le_of_disjoint
      (show Disjoint (D i) W from disjoint_iff.mpr he)
    exact (h i).not_ge (Nat.le_of_add_le_add_right (hh.trans hw.ge))
  choose v hv hn using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hne i)
  obtain ⟨R,b,hR,hL',hp,hb',hc⟩ := project_vec hL v hn
  have hg : b none ∈ limSpace R D := by
    refine ⟨b,hp,?_,rfl⟩
    intro j
    obtain ⟨c,e⟩ := hc j
    rw [e]
    exact (D j).smul_mem _ (hv j).1
  have hle : limSpace R D ≤ limSpace T D := by
    exact le_of_eq (Submodule.eq_of_le_of_finrank_le (limSpace_mono hR D)
      (hm ⟨R,hT.trans hR,hL',rfl⟩)).symm
  have hw' : b none ∈ W := by
    apply hL'.subspace hp
    intro j
    obtain ⟨c,e⟩ := hc j
    rw [e]
    exact W.smul_mem _ (hv j).2
  exact hb' (Submodule.disjoint_def.mp hW.disjoint _ (hle hg) hw')

end Subspaces

section Exponential
open IsNilpotent
variable [CharZero k]

lemma nil_exp_comm {B : Type} [Ring B] [Module ℚ B] {x y : B} (hc : Commute x y)
    (hy : IsNilpotent y) : Commute x (exp y) := by
  obtain ⟨n,hn⟩ := hy
  rw [exp_eq_sum hn]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

lemma exp_second {B : Type} [Ring B] [Module ℚ B] {x : B} (hx : IsNilpotent x) :
    ∃ b, Commute x b ∧ exp x = 1 + x + x^2 * b := by
  obtain ⟨n,hn⟩ := hx
  let f (i : ℕ) := ((i.factorial : ℚ)⁻¹)
  refine ⟨∑ i ∈ Finset.range n, f (i+2) • x^i,
    Commute.sum_right _ _ _ (fun i _ => ((Commute.refl x).pow_right i).smul_right _),?_⟩
  rw [exp_eq_sum (pow_eq_zero_of_le (show n ≤ n + 2 by omega) hn),
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    pow_one, mul_smul_comm, ← pow_add]
  rw [add_comm _ (1 : B), add_assoc, add_comm _ x]
  simp [f, Nat.add_comm 2]

lemma nil_log {B : Type} [Ring B] [Module ℚ B] {z : B} (hz : IsNilpotent z) :
    ∃ y : B, IsNilpotent y ∧ exp y = 1 + z ∧ ∀ b, Commute b z → Commute b y := by
  obtain ⟨n,hn⟩ := hz
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hh : n ≤ 1
    · have he : z = 0 := by simpa using pow_eq_zero_of_le hh hn
      exact ⟨0, ⟨1,pow_one 0⟩, by simp [he],fun _ _ => Commute.zero_right _⟩
    have hz : IsNilpotent z := ⟨n,hn⟩
    let w := (1 + z) * exp (-z) - 1
    have hw (b) (hb : Commute b z) : Commute b w :=
      (((Commute.one_right b).add_right hb).mul_right
        (nil_exp_comm hb.neg_right hz.neg)).sub_right (Commute.one_right b)
    have hw' : w ^ (n-1) = 0 := by
      obtain ⟨t,ht,he⟩ := exp_second hz.neg
      have e : w = z ^ 2 * (t + z * t - 1) := by
        unfold w
        rw [he]
        noncomm_ring
      have c : Commute z t := by simpa [Commute,SemiconjBy] using ht
      have h : Commute (z^2) (t + z * t - 1) :=
        ((c.add_right ((Commute.refl z).mul_right c)).sub_right (Commute.one_right _)).pow_left 2
      rw [e,h.mul_pow,← pow_mul, pow_eq_zero_of_le (show n ≤ 2 * (n-1) by omega) hn, zero_mul]
    obtain ⟨v,hv,he,hc⟩ := ih (n-1) (by omega) hw'
    have h := hc z (hw z (Commute.refl z))
    refine ⟨v+z,h.symm.isNilpotent_add hv hz,?_,fun b hb =>
      (hc b (hw b hb)).add_right hb⟩
    rw [exp_add_of_commute h.symm hv hz, he, show 1 + w = (1+z)*exp (-z) by
      unfold w; abel, mul_assoc, exp_neg_mul_exp_self hz, mul_one]

omit [CharZero k] in
lemma nil_bound {x : Mat k d} (hx : IsNilpotent x) : x^d = 0 := by
  have e := (hx.map Matrix.toLinAlgEquiv').charpoly_eq_X_pow_finrank
  apply Matrix.toLinAlgEquiv'.injective
  simpa only [e, Module.finrank_pi,Fintype.card_fin,Polynomial.aeval_X,map_pow,map_zero]
    using (Matrix.toLinAlgEquiv' x).aeval_self_charpoly

omit [CharZero k] in
lemma PMat.pow {I : Type} {S : Subalgebra k (I → k)} {x : I → Mat k d}
    (h : PMat S x) (n : ℕ) : PMat S (fun t => x t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact pmc _
  | succ n ih => simp only [_root_.pow_succ]; exact ih.mul h

lemma PMat.exp {I : Type} {S : Subalgebra k (I → k)} {x : I → Mat k d}
    (h : PMat S x) (hn : ∀ t, IsNilpotent (x t)) : PMat S (fun t => exp (x t)) := by
  have he (t) : IsNilpotent.exp (x t) =
      ∑ i : Fin d, (((i.val.factorial : ℚ)⁻¹ : ℚ) : k) • x t ^ i.val := by
    rw [exp_eq_sum (nil_bound (hn t)), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_smul_eq_qsmul]
  simp_rw [he]
  exact (pvsum fun i : Fin d => (h.pow i.val).vec.smul (pc (((i.val.factorial : ℚ)⁻¹ : ℚ) : k))).matrix

def polyLine (k : Type) [Field k] : Subalgebra k (k → k) where
  carrier := {f | ∃ p : Polynomial k, ∀ t, p.eval t = f t}
  add_mem' := by
    rintro _ _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun t => by simp [hp,hq]⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun t => by simp [hp,hq]⟩
  algebraMap_mem' := fun c => ⟨Polynomial.C c,fun _ => Polynomial.eval_C⟩

lemma line_ext {f g : k → k} (hf : PFun (polyLine k) f) (hg : PFun (polyLine k) g)
    (h : ∀ n : ℕ, f n = g n) : f = g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n,rfl⟩
    exact (hp _).trans ((h n).trans (hq _).symm)
  exact funext (fun t => (hp _).symm.trans (he ▸ hq t))

omit [CharZero k] in
lemma pt : PFun (polyLine k) (fun t => t) :=
  ⟨Polynomial.X,fun _ => Polynomial.eval_X⟩

lemma exp_nat {x : Mat k d} (h : IsNilpotent x) (n : ℕ) :
    exp ((n : k) • x) = exp x ^ n := by
  induction n with
  | zero => simp [exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul,exp_add_of_commute ((Commute.refl x).smul_left _)
      (h.smul _) h, ih, _root_.pow_succ]

lemma exp_unit_line (hA : Closed A) {x : Mat k d} (hn : IsNilpotent x)
    (hx : exp x ∈ A) (t : k) : exp (t • x) ∈ A := by
  apply hA
  intro p hp
  have h : PFun (polyLine k) (fun s => value p (exp (s • x))) :=
    ((PVec.matrix ((pvc x).smul pt)).exp (fun s => hn.smul s)).eval p
  exact congrFun (line_ext h (pc 0) fun n => hp _ (by
    rw [exp_nat hn n]
    exact A.pow_mem hx n)) t

lemma exp_unit (hA : Closed A) {x : Mat k d} (hn : IsNilpotent x)
    (hx : exp x ∈ A) : ∃ g : Aˣ, unitMatrix A g = exp x := by
  have h : exp (-x) ∈ A := by simpa using exp_unit_line hA hn hx (-1)
  exact ⟨⟨⟨_,hx⟩,⟨_,h⟩,Subtype.ext (exp_mul_exp_neg_self hn),
    Subtype.ext (exp_neg_mul_exp_self hn)⟩,rfl⟩

omit [CharZero k] in
lemma extend_unipotent {x : Aˣ} (hx : RegularUnipotent A x)
    {f : Mat k d → Mat k d → Mat k d → k} (hf : PolyTriple f)
    (h : ∀ (r s g : Aˣ), unitMatrix A (r*x*r⁻¹) * unitMatrix A g =
        unitMatrix A g * unitMatrix A (s*x*s⁻¹) →
      f (unitMatrix A (r*x*r⁻¹)) (unitMatrix A (s*x*s⁻¹)) (unitMatrix A g) = 0)
    (u g : Aˣ) (hu : IsNilpotent (unitMatrix A u - 1)) :
    f (unitMatrix A u) (unitMatrix A g⁻¹ * unitMatrix A u * unitMatrix A g)
      (unitMatrix A g) = 0 := by
  obtain ⟨S,hS,hy⟩ := family_limit (hx.2 u hu)
  apply hS (hf _ S _ _ _ hy (((pmc (unitMatrix A g⁻¹)).mul hy).mul
    (pmc (unitMatrix A g))) (pmc (unitMatrix A g)))
  intro r
  have he : unitMatrix A g⁻¹ * unitMatrix A (r*x*r⁻¹) * unitMatrix A g =
      unitMatrix A ((g⁻¹*r)*x*(g⁻¹*r)⁻¹) := by
    rw [← mat_mul,← mat_mul]
    congr 1
    group
  have ht := h r (g⁻¹*r) g (by rw [← he,← mul_assoc,← mul_assoc,mat_mul_inv,one_mul])
  rw [← he] at ht
  exact ht

lemma intertwine_exp {y z b : Mat k d} (hy : IsNilpotent y) (hz : IsNilpotent z)
    (h : y * b = b * z) : exp y * b = b * exp z := by
  rw [exp_eq_sum (nil_bound hy), exp_eq_sum (nil_bound hz),
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc, mul_smul_comm,
      (show SemiconjBy b z y from h.symm).pow_right i |>.eq]

lemma transfer_nil {x : Aˣ} {a : Mat k d} (hx : RegularUnipotent A x)
    (hA : Closed A) {e : Mat k d} (he : IsNilpotent e) (hexp : exp e = unitMatrix A x)
    (h : ∀ f : Mat k d → Mat k d → Mat k d → k, PolyTriple f →
      (∀ (g : Aˣ) (y z : Mat k d), IsNilpotent y → IsNilpotent z →
        exp y ∈ A → y * unitMatrix A g = unitMatrix A g * z →
        f y z (unitMatrix A g) = 0) → f e e a = 0) : LiftAt x a := by
  intro f hf hf0
  let E (u : Mat k d) := ∑ i ∈ Finset.range d, (i.factorial : ℚ)⁻¹ • (u ^ i)
  have heq (u : Mat k d) (hu : IsNilpotent u) : E u = exp u :=
    (exp_eq_sum (nil_bound hu)).symm
  have hE {I : Type} {S : Subalgebra k (I → k)} {b : I → Mat k d} (hb : PMat S b) :
      PMat S (fun i => E (b i)) := by
    have ee (i) : E (b i) = ∑ j : Fin d, (((j.val.factorial : ℚ)⁻¹ : ℚ) : k) • b i ^ j.val := by
      unfold E
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by rw [Rat.cast_smul_eq_qsmul]
    simp_rw [ee]
    exact (pvsum fun j : Fin d => (hb.pow j.val).vec.smul
      (pc (((j.val.factorial : ℚ)⁻¹ : ℚ) : k))).matrix
  rw [← hexp, ← heq e he]
  apply h (fun y z b => f (E y) (E z) b) (fun _ _ _ _ _ h1 h2 h3 =>
    hf _ _ _ _ _ (hE h1) (hE h2) h3)
  intro g y z hy hz hm hyz
  obtain ⟨u,hu⟩ := exp_unit hA hy hm
  have h' := extend_unipotent hx hf hf0 u g (hu.symm ▸ hy.isNilpotent_exp_sub_one)
  rw [hu, mul_assoc,intertwine_exp hy hz hyz,← mul_assoc,mat_inv_mul,one_mul] at h'
  simpa only [heq y hy,heq z hz] using h'

end Exponential

section Fixed
open Module IsNilpotent

variable {I J V : Type} [AddCommGroup V] [Module k V]

def cascade (U : Subalgebra k (Option I → k)) (T : Subalgebra k (Option J → k)) :
    Subalgebra k (Option (J × I) → k) where
  carrier := {f | ∃ g : Option J → k, PFun T g ∧ g none = f none ∧
    ∀ j, PFun U (fun t => t.elim (g (some j)) fun i => f (some (j,i)))}
  algebraMap_mem' := fun c => ⟨_, pc c, rfl, fun _ => by
    convert (pc (S := U) c) using 1; ext t; cases t <;> rfl⟩
  add_mem' := by
    rintro a b ⟨g,hg,eg,hg'⟩ ⟨h,hh,eh,hh'⟩
    refine ⟨_,hg.add hh,by simp [eg,eh], fun j => ?_⟩
    convert (hg' j).add (hh' j) using 1
    ext t
    cases t <;> rfl
  mul_mem' := by
    rintro a b ⟨g,hg,eg,hg'⟩ ⟨h,hh,eh,hh'⟩
    refine ⟨_,hg.mul hh,by simp [eg,eh], fun j => ?_⟩
    convert (hg' j).mul (hh' j) using 1
    ext t
    cases t <;> rfl

lemma Limit.cascade_lim {U : Subalgebra k (Option I → k)}
    {T : Subalgebra k (Option J → k)} (hu : Limit U) (ht : Limit T) :
    Limit (cascade U T) := by
  rintro f ⟨g,hg,eg,hg'⟩ hf
  rw [← eg]
  exact ht hg fun j => hu (hg' j) fun i => hf (j,i)

lemma cascade_vec {U : Subalgebra k (Option I → k)} {T : Subalgebra k (Option J → k)}
    {x : Option (J × I) → V} {y : Option J → V} (hy : PVec T y)
    (he : y none = x none)
    (h : ∀ j, PVec U (fun t => t.elim (y (some j)) fun i => x (some (j,i)))) :
    PVec (cascade U T) x := by
  intro l
  refine ⟨_,hy l,congrArg l he,fun j => ?_⟩
  convert h j l using 1
  ext t
  cases t <;> rfl

variable [CharZero k]

def atZero (k : Type) [Field k] : Subalgebra k (Option kˣ → k) :=
  (polyLine k).map {
    toFun := fun f i => f (i.elim 0 Units.val)
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }

lemma zero_limit : Limit (atZero k) := by
  rintro _ ⟨f,⟨p,hp⟩,rfl⟩ h
  change f 0 = 0
  have he : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ (α := k) |>.sdiff (Set.finite_singleton 0)).mono
    intro x hx
    exact (hp _).trans (h (Units.mk0 x hx.2))
  rw [← hp, he, Polynomial.eval_zero]

omit [CharZero k] in
lemma pzero : PFun (atZero k) (fun t => t.elim 0 Units.val) :=
  ⟨_, pt,rfl⟩

variable [Module ℚ V] [IsScalarTower ℚ k V]

def flow (D : Module.End k V) (a : k) (v : V) := (exp (a • D)) v

lemma flow_sum {D : Module.End k V} {n : ℕ} (hn : D^n = 0) (a : k) (v : V) :
    flow D a v = ∑ i ∈ Finset.range n, (a^i * (i.factorial : k)⁻¹) • (D^i) v := by
  unfold flow
  rw [exp_eq_sum (show (a • D)^n = 0 by rw [smul_pow,hn,smul_zero]),
    LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_pow,LinearMap.smul_apply,LinearMap.smul_apply,
    ← Rat.cast_smul_eq_qsmul k, Rat.cast_inv, Rat.cast_natCast, smul_comm, mul_smul]

def Stable (D : Module.End k V) (W : Submodule k V) : Prop :=
  ∀ v ∈ W, D v ∈ W

omit [CharZero k] [Module ℚ V] [IsScalarTower ℚ k V] in
lemma Stable.pow {D : Module.End k V} {W : Submodule k V} (h : Stable D W)
    {v} (hv : v ∈ W) (n : ℕ) : (D^n) v ∈ W := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [_root_.pow_succ']; exact h _ ih

lemma Stable.flow_mem {D : Module.End k V} {W : Submodule k V} (h : Stable D W)
    (hd : IsNilpotent D) (a : k) {v} (hv : v ∈ W) : flow D a v ∈ W := by
  obtain ⟨n,hn⟩ := hd
  rw [flow_sum hn]
  exact W.sum_mem fun i _ => W.smul_mem _ (h.pow hv i)

omit [CharZero k] [IsScalarTower ℚ k V] in
lemma flow_neg {D : Module.End k V} (hd : IsNilpotent D) (a : k) (v : V) :
    flow D a (flow D (-a) v) = v := by
  unfold flow
  rw [neg_smul, ← Module.End.mul_apply, exp_mul_exp_neg_self (hd.smul a)]
  rfl

lemma rescale_flow {D : Module.End k V} (hd : IsNilpotent D)
    {W : Submodule k V} (_hw : Stable D W) {v : V} (hv : v ∉ W) :
    ∃ (f : Option kˣ → V), PVec (atZero k) f ∧ f none ∉ W ∧ D (f none) ∈ W ∧
      ∀ a : kˣ, ∃ w ∈ W, ∃ c : k, f (some a) = w + c • flow D a.val⁻¹ v := by
  classical
  obtain ⟨n,hn⟩ := hd
  let s := {j : ℕ | (D ^ j) v ∉ W}
  have hb : BddAbove s := by
    refine ⟨n,fun j hj => ?_⟩
    by_contra! h
    exact hj (by rw [pow_eq_zero_of_le h.le hn]; exact W.zero_mem)
  obtain ⟨m,hm,hm'⟩ := hb.exists_isGreatest_of_nonempty ⟨0,by simpa [s]⟩
  have high (i : ℕ) (h : m < i) : (D ^ i) v ∈ W := by
    by_contra he
    exact h.not_ge (hm' he)
  have hmn : m < n := by
    by_contra! h
    exact hm (by rw [pow_eq_zero_of_le h hn]; exact W.zero_mem)
  let f (t : Option kˣ) := ∑ i : Fin (m+1),
    ((t.elim (0:k) Units.val)^(m-i.val) * (i.val.factorial : k)⁻¹) • (D^i.val) v
  have fe (a : k) (t : Option kˣ) (ht : t.elim 0 Units.val = a) :
      f t = ∑ i ∈ Finset.range (m+1),
        (a^(m-i) * (i.factorial : k)⁻¹) • (D^i) v := by
    unfold f
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [ht]
  have h0 : f none = (m.factorial : k)⁻¹ • (D^m) v := by
    rw [fe 0 _ rfl, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i hi he
      have := Finset.mem_range.mp hi
      rw [zero_pow (show m-i ≠ 0 by omega),zero_mul,zero_smul]
  refine ⟨f,pvsum (fun i : Fin (m+1) =>
    (pvc _).smul ((pzero.pow (m-i.val)).mul (pc _))), ?_, ?_, ?_⟩
  · rw [h0]
    have hne : (m.factorial : k)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    exact fun h => hm ((W.smul_mem_iff hne).mp h)
  · rw [h0,map_smul]
    exact W.smul_mem _ (by simpa only [_root_.pow_succ',Module.End.mul_apply] using high (m+1) (by omega))
  · intro a
    let p (i : ℕ) := ((a.val⁻¹)^i * (i.factorial : k)⁻¹) • (D^i) v
    let y := ∑ i ∈ Finset.Ico (m+1) n, p i
    have hy : y ∈ W := W.sum_mem fun i hi => W.smul_mem _ (high _ (Finset.mem_Ico.mp hi).1)
    refine ⟨-(a.val ^ m • y), W.neg_mem (W.smul_mem _ hy),a.val ^ m,?_⟩
    have e : flow D a.val⁻¹ v = (∑ i ∈ Finset.range (m+1), p i) + y := by
      rw [flow_sum hn]
      exact (Finset.sum_range_add_sum_Ico p hmn).symm
    rw [e,smul_add,add_comm _ (_ • y),neg_add_cancel_left,fe a.val _ rfl,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    unfold p
    rw [← mul_smul,← mul_assoc,inv_pow,← pow_sub₀ _ a.ne_zero hil]

variable [FiniteDimensional k V] [IsAlgClosed k]

def Realizable {G : Type} (b : G → Mat k d) (a : Mat k d)
    (H : G → Submodule k V) (W : Submodule k V) : Prop :=
  ∃ (I : Type) (U : Subalgebra k (Option I → k)) (g : I → G),
    Limit U ∧ PMat U (affineFamily a (b ∘ g)) ∧ W ≤ limSpace U (H ∘ g)

omit [IsAlgClosed k] [FiniteDimensional k V] [CharZero k] [Module ℚ V] [IsScalarTower ℚ k V] in
lemma Realizable.cascade {G : Type} {b : G → Mat k d} {a : Mat k d}
    {H : G → Submodule k V} {W : Submodule k V} (h : Realizable b a H W)
    {T : Subalgebra k (Option J → k)} (ht : Limit T)
    (σ : J → G → G) (L : J → V →ₗ[k] V) (B : J → Mat k d →ₗ[k] Mat k d)
    (ha : ∀ j, B j a = a) (hb : ∀ j g, B j (b g) = b (σ j g))
    (hL : ∀ j g v, v ∈ H g → L j v ∈ H (σ j g)) :
    Realizable b a H (limSpace T (fun j => W.map (L j))) := by
  obtain ⟨I,U,g,hu,hp,hle⟩ := h
  refine ⟨J × I, CentralizerClosure.cascade U T,fun p => σ p.1 (g p.2),
    hu.cascade_lim ht, ?_, ?_⟩
  · apply PVec.matrix
    refine cascade_vec (pvc a) rfl (fun j => ?_)
    convert hp.vec.lin (B j) using 1
    ext t : 1
    cases t with
    | none => exact (ha j).symm
    | some i => exact (hb j (g i)).symm
  · rintro _ ⟨y,hy,he,rfl⟩
    choose u hm heq using fun j => (show ∃ v ∈ W, L j v = y (some j) from he j)
    choose f hf hfi hf0 using fun j => (show ∃ f, PVec U f ∧
      (∀ i, f (some i) ∈ H (g i)) ∧ f none = u j from hle (hm j))
    let z (t : Option (J × I)) := t.elim (y none) (fun p => L p.1 (f p.1 (some p.2)))
    refine ⟨z,cascade_vec hy rfl ?_,fun p => hL _ _ _ (hfi p.1 p.2),rfl⟩
    intro j
    convert (hf j).lin (L j) using 1
    ext t : 1
    cases t with
    | none => exact ((congrArg (L j) (hf0 j)).trans (heq j)).symm
    | some i => rfl

lemma stable_limit {G : Type} {b : G → Mat k d} {a : Mat k d}
    (ha : InClosure (Set.range b) a)
    (H : G → Submodule k V) {D : Module.End k V} (hd : IsNilpotent D)
    (σ : k → G → G) (B : k → Mat k d →ₗ[k] Mat k d)
    (hb : ∀ t, B t a = a) (hB : ∀ t g, B t (b g) = b (σ t g))
    (hL : ∀ t g v, v ∈ H g → flow D t v ∈ H (σ t g)) :
    ∃ (I : Type) (U : Subalgebra k (Option I → k)) (g : I → G),
      Limit U ∧ PMat U (affineFamily a (b ∘ g)) ∧ Stable D (limSpace U (H ∘ g)) ∧
      ∃ i, finrank k (H (g i)) ≤ finrank k (limSpace U (H ∘ g)) := by
  let s := {n : ℕ | ∃ W, Realizable b a H W ∧ Stable D W ∧ finrank k W = n}
  have hbd : BddAbove s := by
    refine ⟨finrank k V,?_⟩
    rintro _ ⟨W,_,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨S,hS,hp⟩ := family_limit ha
  have hs : s.Nonempty := by
    refine ⟨_,⊥,⟨G,S,id,hS,hp,bot_le⟩,?_,rfl⟩
    intro x hx
    simp_all only [Submodule.mem_bot,map_zero]
  obtain ⟨_,⟨W,⟨I,T,g,ht,hg,hw⟩,hD,rfl⟩,hmax⟩ := hbd.exists_isGreatest_of_nonempty hs
  obtain ⟨U,hu,hU,i,hi⟩ := big_limit ht (H ∘ g)
  have hU' : PMat U (affineFamily a (b ∘ g)) := fun r s => hu (hg r s)
  let M := limSpace U (H ∘ g)
  have he : W ≤ M := hw.trans (limSpace_mono hu _)
  have hm : M ≤ W := by
    intro v hv
    by_contra hv'
    obtain ⟨f,hf,hf',hdf,hc⟩ := rescale_flow hd hD hv'
    let L (t : kˣ) := exp (t.val⁻¹ • D)
    let Y := limSpace (atZero k) fun t => M.map (L t)
    have hR : Realizable b a H M := ⟨I,U,g,hU,hU',le_rfl⟩
    have hy : Realizable b a H Y := hR.cascade zero_limit
      (fun t => σ t.val⁻¹) L (fun t => B t.val⁻¹) (fun _ => hb _) (fun _ => hB _)
      (fun _ => hL _)
    have hyw (t : kˣ) (w : V) (h : w ∈ W) : w ∈ M.map (L t) :=
      ⟨_,he (hD.flow_mem hd (-t.val⁻¹) h),flow_neg hd _ _⟩
    let Z := W ⊔ Submodule.span k {f none}
    have hzy : Z ≤ Y := by
      refine sup_le (fun w h => ⟨_,pvc w,fun t => hyw t w h,rfl⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      refine ⟨f,hf,?_,rfl⟩
      intro t
      obtain ⟨w,hw',c,eq⟩ := hc t
      rw [eq]
      exact (M.map (L t)).add_mem (hyw t _ hw') ((M.map (L t)).smul_mem c ⟨v,hv,rfl⟩)
    have hz : Stable D Z := by
      intro z h
      obtain ⟨w,hw',u,hu',rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu'
      rw [map_add,map_smul]
      exact (show W ≤ Z from le_sup_left) (W.add_mem (hD _ hw') (W.smul_mem _ hdf))
    have hRz : Realizable b a H Z := by
      obtain ⟨J,T',g',ht',hp',hl'⟩ := hy
      exact ⟨J,T',g',ht',hp',hzy.trans hl'⟩
    have hle : finrank k Z ≤ finrank k W := hmax ⟨Z,hRz,hz,rfl⟩
    have hz' := Submodule.eq_of_le_of_finrank_le (show W ≤ Z from le_sup_left) hle
    apply hf'
    rw [hz']
    exact (show Submodule.span k {f none} ≤ Z from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  exact ⟨I,U,g,hU,hU',fun _ h => he (hD _ (hm h)),i,hi⟩

end Fixed

section Brackets
open IsNilpotent Module

variable {B : Type} [Ring B] [Algebra k B]

def bracket (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B] (x : B) :
    Module.End k B := LinearMap.mulLeft k x - LinearMap.mulRight k x

lemma bracket_apply (x y : B) : bracket k x y = x*y - y*x := rfl

lemma bracket_nil {x : B} (h : IsNilpotent x) : IsNilpotent (bracket k x) :=
  LieAlgebra.ad_nilpotent_of_nilpotent h

lemma left_pow (x y : B) (n : ℕ) : (LinearMap.mulLeft k x ^ n) y = x^n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ', Module.End.mul_apply, ih, _root_.pow_succ',
      LinearMap.mulLeft_apply, mul_assoc]

lemma right_pow (x y : B) (n : ℕ) : (LinearMap.mulRight k x ^ n) y = y * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ', Module.End.mul_apply, ih, _root_.pow_succ,
      LinearMap.mulRight_apply, mul_assoc]

variable [CharZero k] [Module ℚ B] [IsScalarTower ℚ k B]

omit [CharZero k] [IsScalarTower ℚ k B] in
lemma flow_bracket {x : B} (hx : IsNilpotent x) (a : k) (y : B) :
    flow (bracket k x) a y = exp (a • x) * y * exp (-(a • x)) := by
  have eq : a • bracket k x = LinearMap.mulRight k (-(a • x)) + LinearMap.mulLeft k (a • x) := by
    ext z
    simp [bracket_apply, sub_eq_add_neg,add_comm]
  unfold flow
  rw [eq]
  obtain ⟨n,hn⟩ := hx.smul a
  have hl : LinearMap.mulLeft k (a • x) ^ n = 0 := by ext z; rw [left_pow, hn, zero_mul]; rfl
  have hr : LinearMap.mulRight k (-(a • x)) ^ n = 0 := by ext z; rw [right_pow,neg_pow,hn,mul_zero,mul_zero]; rfl
  have hc : Commute (LinearMap.mulRight k (-(a • x))) (LinearMap.mulLeft k (a • x)) := by
    show _ * _ = _ * _
    ext z
    simp [mul_assoc]
  rw [exp_add_of_commute hc ⟨n,hr⟩ ⟨n,hl⟩,Module.End.mul_apply]
  have e (z : B) : exp (LinearMap.mulRight k (-(a • x))) z = z * exp (-(a • x)) := by
    rw [exp_eq_sum hr, exp_eq_sum (show (-(a • x))^n = 0 by rw [neg_pow,hn,mul_zero])]
    simp only [Finset.mul_sum,LinearMap.sum_apply,LinearMap.smul_apply,right_pow,mul_smul_comm]
  rw [e,exp_eq_sum hl,exp_eq_sum hn]
  simp only [Finset.sum_mul,LinearMap.sum_apply,LinearMap.smul_apply,left_pow,smul_mul_assoc]

end Brackets

section Graph
open Module IsNilpotent

abbrev Pair (k : Type) (d : ℕ) := Mat k d × Mat k d

def graphSpace (g : Aˣ) : Submodule k (Pair k d) where
  carrier := {p | p.1 * unitMatrix A g = unitMatrix A g * p.2}
  add_mem' := by
    intro p q hp hq
    change p.1 * _ = _ * p.2 at hp
    change q.1 * _ = _ * q.2 at hq
    change (p.1 + q.1) * _ = _ * (p.2 + q.2)
    rw [add_mul, mul_add, hp,hq]
  zero_mem' := by simp
  smul_mem' := by
    intro c p h
    change p.1 * _ = _ * p.2 at h
    change (c • p.1) * _ = _ * (c • p.2)
    rw [smul_mul_assoc, mul_smul_comm,h]

lemma graph_dim (g : Aˣ) : finrank k (Mat k d) ≤ finrank k (graphSpace g) := by
  let L := (LinearMap.mulRight k (unitMatrix A g)).comp
    (LinearMap.mulLeft k (unitMatrix A g⁻¹))
  let f := (LinearMap.id (R := k) (M := Mat k d)).prod L
  have hf : LinearMap.range f ≤ graphSpace g := by
    rintro _ ⟨x,rfl⟩
    change x * unitMatrix A g = unitMatrix A g * (unitMatrix A g⁻¹ * x * unitMatrix A g)
    rw [← mul_assoc, ← mul_assoc, mat_mul_inv,one_mul]
  have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans (Submodule.finrank_mono hf)

-- 令 e = log x。对趋于 a 的单位 g 考察关系 y g = g z 的图。
-- 由于 exp(t e) 的共轭作用固定 a，可以选一个在 ad(e,e) 下稳定的极限图。
lemma spec_graph [CharZero k] [IsAlgClosed k] (hA : Closed A)
    (hi : IrreducibleSet (A : Set (Mat k d)))
    {a e : Mat k d} (ha : a ∈ A) (he : IsNilpotent e) (hex : exp e ∈ A) (hc : Commute a e) :
    ∃ (I : Type) (U : Subalgebra k (Option I → k)) (g : I → Aˣ),
      Limit U ∧ PMat U (affineFamily a (unitMatrix A ∘ g)) ∧
      Stable (bracket k (e,e)) (limSpace U (graphSpace ∘ g)) ∧
      finrank k (Mat k d) ≤ finrank k (limSpace U (graphSpace ∘ g)) := by
  choose r hr using fun t : k => exp_unit hA (he.smul t) (exp_unit_line hA he hex t)
  have hin (t : k) : unitMatrix A (r t)⁻¹ = exp (-(t • e)) := by
    apply left_inv_eq_right_inv (mat_inv_mul (r t))
    rw [hr,exp_mul_exp_neg_self (he.smul t)]
  let σ (t : k) (g : Aˣ) := r t * g * (r t)⁻¹
  let B (t : k) := (LinearMap.mulRight k (unitMatrix A (r t)⁻¹)).comp
    (LinearMap.mulLeft k (unitMatrix A (r t)))
  have hn : IsNilpotent (e,e) := by
    obtain ⟨n,hn⟩ := he
    exact ⟨n,Prod.ext hn hn⟩
  obtain ⟨I,U,g,hU,hp,hs,i,hd⟩ := stable_limit (dense hA hi ha) graphSpace
    (bracket_nil (k := k) hn) σ B (by
      intro t
      change unitMatrix A (r t) * a * unitMatrix A (r t)⁻¹ = _
      have c : Commute a (unitMatrix A (r t)) := by
        rw [hr]
        exact nil_exp_comm (hc.smul_right t) (he.smul t)
      rw [← c.eq,mul_assoc,mat_mul_inv,mul_one]) (fun _ _ => rfl) (by
      intro t y p h
      rw [flow_bracket hn]
      let x := unitMatrix A (r t)
      let z := unitMatrix A (r t)⁻¹
      have h1 : exp (t • (e,e)) = (x,x) := by
        apply Prod.ext
        · exact ((hn.smul t).map_exp (RingHom.fst _ _)).trans (hr t).symm
        · exact ((hn.smul t).map_exp (RingHom.snd _ _)).trans (hr t).symm
      have h2 : exp (-(t • (e,e))) = (z,z) := by
        apply Prod.ext
        · exact ((hn.smul t).neg.map_exp (RingHom.fst _ _)).trans (hin t).symm
        · exact ((hn.smul t).neg.map_exp (RingHom.snd _ _)).trans (hin t).symm
      rw [h1,h2]
      have hzx : z*x = 1 := mat_inv_mul _
      change p.1 * unitMatrix A y = unitMatrix A y * p.2 at h
      change (x * p.1 * z) * (x * unitMatrix A y * z) =
        (x * unitMatrix A y * z) * (x * p.2 * z)
      simp only [mul_assoc]
      rw [← mul_assoc z x, hzx, one_mul, ← mul_assoc z x,hzx,one_mul,
        ← mul_assoc p.1,h,mul_assoc])
  exact ⟨I,U,g,hU,hp,hs,(graph_dim (g i)).trans hd⟩

lemma graph_mul {g : Aˣ} {x y : Pair k d} (hx : x ∈ graphSpace g)
    (hy : y ∈ graphSpace g) : x*y ∈ graphSpace g := by
  change x.1 * unitMatrix A g = _ at hx
  change y.1 * unitMatrix A g = _ at hy
  change x.1 * y.1 * unitMatrix A g = unitMatrix A g * (x.2 * y.2)
  rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]

lemma graph_conj {g : Aˣ} {x : Pair k d} (hx : x ∈ graphSpace g) :
    x.1 = unitMatrix A g * x.2 * unitMatrix A g⁻¹ := by
  change x.1 * unitMatrix A g = _ at hx
  rw [← hx, mul_assoc,mat_mul_inv,mul_one]

lemma graph_tr {g : Aˣ} {x : Pair k d} (hx : x ∈ graphSpace g) :
    x.1.trace = x.2.trace := by
  rw [graph_conj hx, Matrix.trace_mul_cycle,mat_inv_mul,one_mul]

lemma graph_det {g : Aˣ} {x : Pair k d} (hx : x ∈ graphSpace g) :
    x.1.det = x.2.det := by
  rw [graph_conj hx, det_mul,det_mul,mul_right_comm,← det_mul,mat_mul_inv,det_one,one_mul]

variable {I : Type} {U : Subalgebra k (Option I → k)} {g : I → Aˣ}

abbrev GraphLimit (U : Subalgebra k (Option I → k)) (g : I → Aˣ) :=
  limSpace U (graphSpace ∘ g)

lemma lim_mul {x y : Pair k d} (hx : x ∈ GraphLimit U g) (hy : y ∈ GraphLimit U g) :
    x*y ∈ GraphLimit U g := by
  obtain ⟨u,hu,hui,rfl⟩ := hx
  obtain ⟨v,hv,hvi,rfl⟩ := hy
  refine ⟨fun t => u t * v t,?_,fun i => graph_mul (hui i) (hvi i),rfl⟩
  exact (hu.fst.matrix.mul hv.fst.matrix).vec.pair (hu.snd.matrix.mul hv.snd.matrix).vec

lemma lim_tr (hl : Limit U) {x : Pair k d} (hx : x ∈ GraphLimit U g) :
    x.1.trace = x.2.trace := by
  obtain ⟨u,hu,hui,rfl⟩ := hx
  exact hl.transfer (hu.fst (Matrix.traceLinearMap _ k k)) (hu.snd (Matrix.traceLinearMap _ k k))
    (fun i => graph_tr (hui i))

lemma lim_char [Infinite k] (hl : Limit U) {x : Pair k d} (hx : x ∈ GraphLimit U g) :
    x.1.charpoly = x.2.charpoly := by
  obtain ⟨u,hu,hui,rfl⟩ := hx
  apply Polynomial.funext
  intro c
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly]
  let a := Matrix.scalar (Fin d) c
  refine hl.transfer ((pmc a).sub hu.fst.matrix).det ((pmc a).sub hu.snd.matrix).det ?_
  intro i
  have he : (a,a) ∈ graphSpace (g i) := by
    change a * _ = _ * a
    exact (Matrix.scalar_commute c (fun _ => Commute.all _ _) _).eq
  exact graph_det ((graphSpace (g i)).sub_mem he (hui i))

lemma nil_char {x : Mat k d} : IsNilpotent x ↔ x.charpoly = Polynomial.X ^ d := by
  constructor
  · intro h
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
    simpa using sub_eq_zero.mp this
  · intro h
    refine ⟨d,?_⟩
    simpa [h] using x.aeval_self_charpoly

end Graph

section Orthogonal
open LinearMap Module

def traceB (k : Type) [Field k] (d : ℕ) : LinearMap.BilinForm k (Mat k d) where
  toFun x := (Matrix.traceLinearMap _ k k).comp (LinearMap.mulLeft k x)
  map_add' x y := by ext z; exact by change ( (x+y)*z).trace = _; rw [add_mul, trace_add]; rfl
  map_smul' c x := by ext z; exact by change ( (c • x)*z).trace = _; rw [smul_mul_assoc, trace_smul]; rfl

def pairB (k : Type) [Field k] (d : ℕ) : LinearMap.BilinForm k (Pair k d) where
  toFun x := ((traceB k d x.1).comp (LinearMap.fst k _ _)) -
    ((traceB k d x.2).comp (LinearMap.snd k _ _))
  map_add' x y := by apply LinearMap.ext; intro z; simp; abel
  map_smul' c x := by apply LinearMap.ext; intro z; simp [mul_sub]

lemma traceB_apply (x y : Mat k d) : traceB k d x y = (x*y).trace := rfl
lemma pairB_apply (x y : Pair k d) :
    pairB k d x y = (x.1*y.1).trace - (x.2*y.2).trace := rfl

lemma tr_sep {x : Mat k d} (h : ∀ y, (x * y).trace = 0) : x = 0 := by
  ext i j
  have he := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul] at he
  exact he

lemma trace_refl : (traceB k d).IsRefl := by
  intro x y h
  exact (Matrix.trace_mul_comm y x).trans h

lemma pair_sym (x y : Pair k d) : pairB k d x y = pairB k d y x := by
  rw [pairB_apply,pairB_apply,trace_mul_comm x.1,trace_mul_comm x.2]

lemma pair_sep {x : Pair k d} (h : ∀ y, pairB k d x y = 0) : x = 0 := by
  exact Prod.ext (tr_sep (fun z => by simpa [pairB_apply] using h (z,0)))
    (tr_sep (fun z => by simpa [pairB_apply] using h (0,z)))

lemma pair_nd : (pairB k d).Nondegenerate :=
  ⟨fun _ => pair_sep, fun x h => pair_sep (fun y => (pair_sym x y).trans (h y))⟩

lemma graph_self {I : Type} {U : Subalgebra k (Option I → k)} {g : I → Aˣ}
    (hl : Limit U) (hd : finrank k (Mat k d) ≤ finrank k (GraphLimit U g)) :
    (pairB k d).orthogonal (GraphLimit U g) = GraphLimit U g := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    rw [BilinForm.mem_orthogonal_iff]
    intro y hy
    exact sub_eq_zero.mpr (lim_tr hl (lim_mul hy hx))
  · rw [BilinForm.finrank_orthogonal pair_nd, Module.finrank_prod]
    omega

end Orthogonal

section Engel
open Module
variable {B : Type} [Ring B] [Algebra k B]

def BrClosed (D : Submodule k B) := ∀ x ∈ D, Stable (bracket k x) D

def NilSpace (D : Submodule k B) := ∀ x ∈ D, IsNilpotent x

lemma BrClosed.image {C : Type} [Ring C] [Algebra k C] {D : Submodule k B}
    (h : BrClosed D) (f : B →ₐ[k] C) : BrClosed (D.map f.toLinearMap) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,h x hx y hy, by simp [bracket_apply]⟩

lemma NilSpace.image {C : Type} [Ring C] [Algebra k C] {D : Submodule k B}
    (h : NilSpace D) (f : B →ₐ[k] C) : NilSpace (D.map f.toLinearMap) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (h x hx).map f

lemma engel_chain {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {D : Submodule k (Module.End k V)} (h : BrClosed D) (hn : NilSpace D) :
    ∃ (F : ℕ → Submodule k V), F 0 = ⊤ ∧ (∃ n, F n = ⊥) ∧
      ∀ n x, x ∈ D → ∀ v ∈ F n, x v ∈ F (n+1) := by
  let : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (Module.End k V) := { D with lie_mem' := fun hx hy => h _ hx _ hy }
  have hL : LieModule.IsNilpotent L V :=
    (LieModule.isNilpotent_iff_forall (R := k) (L := L) (M := V)).mpr (fun x => hn x x.property)
  obtain ⟨n,he⟩ := LieModule.IsNilpotent.nilpotent k L V
  refine ⟨fun m => (LieModule.lowerCentralSeries k L V m).toSubmodule,?_,⟨n,?_⟩,?_⟩
  · dsimp only; rw [LieModule.lowerCentralSeries_zero]
    rfl
  · dsimp only; rw [he]
    rfl
  · intro m x hx v hv
    dsimp only; rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (R := k) (⟨x,hx⟩ : L)) hv

lemma nil_power [FiniteDimensional k B] {D : Submodule k B} (h : BrClosed D)
    (hn : NilSpace D) : IsNilpotent D := by
  obtain ⟨F,h0,⟨n,he⟩,hF⟩ := engel_chain (h.image (Algebra.lmul k B)) (hn.image _)
  have hall (m : ℕ) (y : B) (hy : y ∈ D^m) (v : B) : y*v ∈ F m := by
    induction m generalizing y with
    | zero => rw [h0]; exact Submodule.mem_top
    | succ m ih =>
      rw [_root_.pow_succ'] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        rw [mul_assoc]
        exact hF _ _ ⟨a,ha,rfl⟩ _ (ih b hb)
      · intro a b ha hb
        rw [add_mul]; exact (F _).add_mem ha hb
  refine ⟨n,eq_bot_iff.mpr fun x hx => ?_⟩
  simpa [he] using hall n x hx 1

variable {D : Submodule k B} {x y : B}

def flag (D : Submodule k B) (n : ℕ) := D^n * ⊤

lemma flag_zero : flag D 0 = ⊤ := by simp [flag]

lemma flag_succ (D : Submodule k B) (n : ℕ) : flag D (n+1) = D * flag D n := by
  rw [flag,flag,_root_.pow_succ',mul_assoc]

lemma flag_step (hy : y ∈ D) (n : ℕ) {v : B} (hv : v ∈ flag D n) :
    y * v ∈ flag D (n+1) := by
  rw [flag_succ]
  exact Submodule.mul_mem_mul hy hv

lemma flag_keep (h : Stable (bracket k x) D) (n : ℕ) {v : B} (hv : v ∈ flag D n) :
    x * v ∈ flag D n := by
  induction n generalizing v with
  | zero => rw [flag_zero]; exact Submodule.mem_top
  | succ n ih =>
    rw [flag_succ] at hv
    refine Submodule.mul_induction_on hv ?_ (fun u v hu hv => by
      rw [mul_add]; exact (flag D _).add_mem hu hv)
    intro a ha b hb
    rw [show x * (a*b) = bracket k x a * b + a * (x*b) by rw [bracket_apply]; noncomm_ring]
    exact (flag D _).add_mem (flag_step (h a ha) _ hb) (flag_step ha _ (ih hb))

lemma flag_kill (hn : IsNilpotent D) (h : ∀ n, ∀ v ∈ flag D n, x * v ∈ flag D (n+1)) :
    IsNilpotent x := by
  obtain ⟨m,hm⟩ := hn
  have hh (n : ℕ) : x^n ∈ flag D n := by
    induction n with
    | zero => rw [flag_zero]; exact Submodule.mem_top
    | succ n ih => rw [_root_.pow_succ']; exact h n _ ih
  exact ⟨m,by simpa [flag,hm] using hh m⟩

lemma normal_mul (hn : IsNilpotent D) (h : Stable (bracket k x) D) (hy : y ∈ D) :
    IsNilpotent (x*y) := by
  apply flag_kill hn
  intro n v hv
  rw [mul_assoc]
  exact flag_keep h _ (flag_step hy n hv)

lemma normal_sum (hn : IsNilpotent D) (h : Stable (bracket k x) D)
    (hx : IsNilpotent x) (hy : y ∈ D) : IsNilpotent (x+y) := by
  obtain ⟨m,hm⟩ := hx
  suffices IsNilpotent ((x+y)^m) by
    obtain ⟨n,he⟩ := this
    exact ⟨m*n,by rw [pow_mul,he]⟩
  apply flag_kill hn
  intro n v hv
  have hk (i : ℕ) : (x+y)^i * v ∈ flag D n := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [_root_.pow_succ',mul_assoc,add_mul]
      apply (flag D _).add_mem (flag_keep h _ ih)
      have hl (j : ℕ) : flag D (j+1) ≤ flag D j := by
        induction j with
        | zero => rw [flag_zero]; exact le_top
        | succ j hj =>
          rw [flag_succ _ (j+1)]
          exact (mul_le_mul_right hj D).trans_eq (flag_succ D j).symm
      exact hl n (flag_step hy n ih)
  have hs (i : ℕ) : (x+y)^i * v - x^i * v ∈ flag D (n+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [_root_.pow_succ',_root_.pow_succ' x, mul_assoc, mul_assoc x,
        add_mul, add_sub_right_comm, ← mul_sub]
      exact (flag D _).add_mem (flag_keep h _ ih) (flag_step hy n (hk i))
  simpa [hm] using hs m

lemma span_normal (h : BrClosed D) (hx : Stable (bracket k x) D) :
    BrClosed (D ⊔ Submodule.span k {x}) := by
  intro a ha b hb
  obtain ⟨u,hu,_,hz,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,_,hw,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.mp hw
  apply (show D ≤ D ⊔ Submodule.span k {x} from le_sup_left)
  have he : bracket k (u+c • x) (v+e • x) =
      bracket k u v + c • bracket k x v - e • bracket k x u := by
    simp only [bracket_apply, add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_sub,smul_comm c e]
    abel
  rw [he]
  exact D.sub_mem (D.add_mem (h _ hu _ hv) (D.smul_mem _ (hx _ hv))) (D.smul_mem _ (hx _ hu))

lemma span_nil (hn : IsNilpotent D) (hx : Stable (bracket k x) D) (h : IsNilpotent x) :
    NilSpace (D ⊔ Submodule.span k {x}) := by
  intro a ha
  obtain ⟨u,hu,_,hz,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [add_comm]
  refine normal_sum hn ?_ (h.smul c) hu
  intro v hv
  simpa only [bracket_apply,smul_mul_assoc,mul_smul_comm,smul_sub] using D.smul_mem c (hx v hv)

end Engel

section Relation
open LinearMap Module

structure Relation (H : Submodule k (Pair k d)) : Prop where
  self : (pairB k d).orthogonal H = H
  mul : ∀ x ∈ H, ∀ y ∈ H, x*y ∈ H
  nil : ∀ x ∈ H, IsNilpotent x.1 ↔ IsNilpotent x.2

def first (H : Submodule k (Pair k d)) := H.map (LinearMap.fst k _ _)

def leftKer (H : Submodule k (Pair k d)) := H.comap (LinearMap.inl k _ _)

def flipped (H : Submodule k (Pair k d)) := H.comap (LinearEquiv.prodComm k _ _).toLinearMap

variable {H : Submodule k (Pair k d)} {p q x y e : Mat k d}

lemma mem_first : x ∈ first H ↔ ∃ y, (x,y) ∈ H := by
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩; exact ⟨b,h⟩
  · rintro ⟨b,h⟩; exact ⟨(x,b),h,rfl⟩

lemma mem_leftKer : x ∈ leftKer H ↔ (x,0) ∈ H := Iff.rfl

lemma mem_flipped : (x,y) ∈ flipped H ↔ (y,x) ∈ H := Iff.rfl

lemma Relation.flip (h : Relation H) : Relation (flipped H) where
  self := by
    ext ⟨a,b⟩
    rw [mem_flipped,← show (b,a) ∈ (pairB k d).orthogonal H ↔ (b,a) ∈ H from by rw [h.self]]
    constructor
    · intro ha
      rintro ⟨x,y⟩ he
      exact sub_eq_zero.mpr (sub_eq_zero.mp
        (show (y*a).trace - (x*b).trace = 0 from ha (y,x) he)).symm
    · intro ha
      rintro ⟨x,y⟩ he
      exact sub_eq_zero.mpr (sub_eq_zero.mp
        (show (y*b).trace - (x*a).trace = 0 from ha (y,x) he)).symm
  mul := fun x hx y hy => h.mul x.swap hx y.swap hy
  nil := fun x hx => (h.nil x.swap hx).symm

lemma Relation.left_orth (h : Relation H) :
    leftKer H = (traceB k d).orthogonal (first H) := by
  ext x
  rw [mem_leftKer,← show (x,0) ∈ (pairB k d).orthogonal H ↔ (x,0) ∈ H from by rw [h.self]]
  constructor
  · intro hx y hy
    obtain ⟨z,hz⟩ := mem_first.mp hy
    simpa [pairB_apply,traceB_apply] using hx (y,z) hz
  · intro hx
    rintro ⟨y,z⟩ hy
    simpa [pairB_apply,traceB_apply] using hx y (mem_first.mpr ⟨z,hy⟩)

lemma trace_nd : (traceB k d).Nondegenerate :=
  ⟨fun _ => tr_sep,fun x h => tr_sep (fun y => (trace_mul_comm x y).trans (h y))⟩

lemma Relation.orth_left (h : Relation H) :
    (traceB k d).orthogonal (leftKer H) = first H := by
  rw [h.left_orth, BilinForm.orthogonal_orthogonal trace_nd trace_refl]

lemma Relation.br (h : Relation H) : BrClosed H :=
  fun _ hx _ hy => H.sub_mem (h.mul _ hx _ hy) (h.mul _ hy _ hx)

lemma Relation.acts (h : Relation H) (hp : p ∈ first H) :
    Stable (bracket k p) (leftKer H) := by
  obtain ⟨q,hq⟩ := mem_first.mp hp
  intro z hz
  rw [mem_leftKer]
  have hm := h.br (p,q) hq (z,0) (mem_leftKer.mp hz)
  change (bracket k p z, q*0-0*q) ∈ H at hm
  simpa using hm

lemma Relation.ker_br (h : Relation H) : BrClosed (leftKer H) :=
  fun _ hx => h.acts (mem_first.mpr ⟨0,mem_leftKer.mp hx⟩)

lemma Relation.ker_nil (h : Relation H) : NilSpace (leftKer H) :=
  fun x hx => (h.nil (x,0) (mem_leftKer.mp hx)).mpr ⟨1,pow_one 0⟩

lemma Relation.ker_pow (h : Relation H) : IsNilpotent (leftKer H) :=
  nil_power h.ker_br h.ker_nil

lemma Relation.normalize_first (h : Relation H) (hs : Stable (bracket k (e,e)) H) :
    e ∈ first H := by
  have hn : Stable (bracket k e) (leftKer H) := by
    intro x hx
    have hm := hs (x,0) (mem_leftKer.mp hx)
    change (bracket k e x,e*0-0*e) ∈ H at hm
    rw [mem_leftKer]
    simpa using hm
  rw [← h.orth_left]
  intro x hx
  change (x*e).trace = 0
  rw [Matrix.trace_mul_comm]
  exact (Matrix.isNilpotent_trace_of_isNilpotent (normal_mul h.ker_pow hn hx)).eq_zero

lemma stable_span {B : Type} [Ring B] [Algebra k B] {D : Submodule k B} {x y : B}
    (h : Stable (bracket k x) D) (hy : bracket k x y ∈ D) :
    Stable (bracket k x) (D ⊔ Submodule.span k {y}) := by
  intro a ha
  obtain ⟨u,hu,_,hz,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_add,map_smul]
  exact (show D ≤ D ⊔ Submodule.span k {y} from le_sup_left) (D.add_mem (h _ hu) (D.smul_mem _ hy))

-- 极限图在两份迹配对之差下自正交。利用左右核的幂零性，
-- 将 ad(e,e) 对极限图的稳定性加强为 (e,e) 本身属于极限图。
lemma Relation.diag (h : Relation H) (hs : Stable (bracket k (e,e)) H) (he : IsNilpotent e) :
    (e,e) ∈ H := by
  have hsf : Stable (bracket k (e,e)) (flipped H) := fun v hv => hs v.swap hv
  obtain ⟨y,hy⟩ := mem_first.mp (h.flip.normalize_first hsf)
  replace hy : (y,e) ∈ H := hy
  have hye : y ∈ first H := mem_first.mpr ⟨e,hy⟩
  have hy' : IsNilpotent y := (h.nil _ hy).mpr he
  have hnorm := h.acts (h.normalize_first hs)
  have hxy : bracket k e y ∈ leftKer H := by
    have ht := hs (y,e) hy
    change (bracket k e y,e*e-e*e) ∈ H at ht
    simpa [mem_leftKer] using ht
  have hnil : IsNilpotent (e-y) := by
    have hyb := span_normal h.ker_br (h.acts hye)
    have hyN := span_nil h.ker_pow (h.acts hye) hy'
    rw [sub_eq_add_neg]
    exact normal_sum (nil_power hyb hyN) (stable_span hnorm hxy) he
      ((show Submodule.span k {y} ≤ leftKer H ⊔ Submodule.span k {y} from le_sup_right)
        (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)))
  have hd : Stable (bracket k (e-y)) (leftKer H) := h.acts ((first H).sub_mem
    (h.normalize_first hs) hye)
  have hD := nil_power (span_normal h.ker_br hd) (span_nil h.ker_pow hd hnil)
  have hm : e-y ∈ leftKer H := by
    rw [h.left_orth]
    intro p hp
    obtain ⟨q,hq⟩ := mem_first.mp hp
    have hf : bracket k p (e-y) ∈ leftKer H := by
      rw [mem_leftKer]
      have ht := H.sub_mem (h.br _ hy _ hq) (hs _ hq)
      change (y*p-p*y-(e*p-p*e),e*q-q*e-(e*q-q*e)) ∈ H at ht
      rw [sub_self,show y*p-p*y-(e*p-p*e) = bracket k p (e-y) by
        rw [bracket_apply]; noncomm_ring] at ht
      exact ht
    exact (Matrix.isNilpotent_trace_of_isNilpotent (normal_mul hD
      (stable_span (h.acts hp) hf)
      (show e-y ∈ leftKer H ⊔ Submodule.span k {e-y} from
        (show Submodule.span k {e-y} ≤ _ from le_sup_right)
        (Submodule.mem_span_singleton_self _)))).eq_zero
  simpa using H.add_mem (mem_leftKer.mp hm) hy

end Relation

section Projection
open Module

def perp (L : Submodule k (Mat k d)) := (traceB k d).orthogonal L

def AdStable (A : Submonoid (Mat k d)) (L : Submodule k (Mat k d)) : Prop :=
  ∀ (g : Aˣ) (x : Mat k d), x ∈ L → unitMatrix A g * x * unitMatrix A g⁻¹ ∈ L

def RegularSpace (L : Submodule k (Mat k d)) : Prop := IsCompl L (perp L)

variable {L : Submodule k (Mat k d)}

def pr (h : RegularSpace L) := L.projection (perp L) h

lemma pr_mem (hr : RegularSpace L) (x) : pr hr x ∈ L :=
  L.projection_apply_mem hr x

lemma pr_eq (hr : RegularSpace L) {x} (hx : x ∈ L) : pr hr x = x :=
  L.projection_apply_of_mem_left hr hx

lemma sub_pr (hr : RegularSpace L) (x) : x - pr hr x ∈ perp L :=
  L.sub_projection_mem hr x

lemma pr_unique (hr : RegularSpace L) {x y} (hy : y ∈ L) (h : x-y ∈ perp L) :
    pr hr x = y := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hr.disjoint
  · exact L.sub_mem (pr_mem _ _) hy
  · simpa using (perp L).sub_mem h (sub_pr hr x)

lemma AdStable.perp_stable (h : AdStable A L) : AdStable A (perp L) := by
  intro g x hx y hy
  change (y * (unitMatrix A g * x * unitMatrix A g⁻¹)).trace = 0
  have he := hx _ (h g⁻¹ _ hy)
  rw [traceB_apply, inv_inv] at he
  rw [← mul_assoc, Matrix.trace_mul_cycle,← mul_assoc]
  exact he

lemma pr_conj (hr : RegularSpace L) (hs : AdStable A L) (g : Aˣ) (x : Mat k d) :
    pr hr (unitMatrix A g * x * unitMatrix A g⁻¹) =
      unitMatrix A g * pr hr x * unitMatrix A g⁻¹ := by
  apply pr_unique hr (hs _ _ (pr_mem hr x))
  simpa only [mul_sub,sub_mul] using hs.perp_stable g _ (sub_pr hr x)

lemma pr_graph (hr : RegularSpace L) (hs : AdStable A L) {g : Aˣ}
    {p : Pair k d} (h : p ∈ graphSpace g) : (pr hr p.1,pr hr p.2) ∈ graphSpace g := by
  change pr hr p.1 * unitMatrix A g = unitMatrix A g * pr hr p.2
  rw [graph_conj h,pr_conj hr hs,mul_assoc,mat_inv_mul,mul_one]

lemma pr_lim {I : Type} {U : Subalgebra k (Option I → k)} {g : I → Aˣ}
    (hr : RegularSpace L) (hs : AdStable A L) {p : Pair k d} (h : p ∈ GraphLimit U g) :
    (pr hr p.1,pr hr p.2) ∈ GraphLimit U g := by
  obtain ⟨u,hu,hui,rfl⟩ := h
  exact ⟨_,(hu.fst.lin (pr hr)).pair (hu.snd.lin (pr hr)),fun i => pr_graph hr hs (hui i),rfl⟩

lemma in_first {I : Type} {U : Subalgebra k (Option I → k)} {g : I → Aˣ}
    (hr : RegularSpace L) (hs : AdStable A L) (h : Relation (GraphLimit U g))
    {x} (hx : x ∈ L) (ho : x ∈ perp (leftKer (GraphLimit U g) ⊓ L)) :
    x ∈ first (GraphLimit U g) := by
  rw [← h.orth_left]
  intro y hy
  have hm : pr hr y ∈ leftKer (GraphLimit U g) := by
    have he := pr_lim hr hs (mem_leftKer.mp hy)
    change (pr hr y,pr hr 0) ∈ GraphLimit U g at he
    rwa [map_zero,← mem_leftKer] at he
  have e := ho (pr hr y) ⟨hm,pr_mem _ _⟩
  have f := trace_refl _ _ (sub_pr hr y x hx)
  rw [map_sub,LinearMap.sub_apply,e,sub_zero] at f
  exact f

def CutsNil (L : Submodule k (Mat k d)) : Prop :=
  ∀ D : Submodule k (Mat k d), D ≤ L → BrClosed D → NilSpace D →
    ∃ (r : ℕ) (v : Fin r → Mat k d),
      (∀ j, v j ∈ L ⊓ perp D) ∧
      (∀ (t : Fin r → k) (x : Mat k d), x ∈ D →
        IsNilpotent (x + ∑ j, t j • v j) → ∀ j, t j = 0) ∧
      ∀ (b : Fin (r+1) → Mat k d), (∀ i, b i ∈ L) →
        ∃ t : Fin (r+1) → k, (∃ j, t j ≠ 0) ∧ IsNilpotent (∑ j, t j • b j)

-- 将图投影到切空间 L，再用 CutsNil 选出通过 e 的线性切片。
-- 一般点的切片里选取幂零元，射影特化后辅助向量的系数全为零，归一化得到 (e,e)。
lemma combined_nil [IsAlgClosed k] {I : Type} {U : Subalgebra k (Option I → k)}
    {g : I → Aˣ} (hU : Limit U) (hr : RegularSpace L) (hs : AdStable A L)
    (h : Relation (GraphLimit U g)) (hb : BrClosed L) (hc : CutsNil L)
    {e : Mat k d} (he : IsNilpotent e) (hl : e ∈ L) (hm : (e,e) ∈ GraphLimit U g) :
    ∃ (T : Subalgebra k (Option I → k)) (p : Option I → Pair k d), U ≤ T ∧ Limit T ∧
      PVec T p ∧ p none = (e,e) ∧ (∀ i, p (some i) ∈ graphSpace (g i)) ∧
      ∀ i, (p (some i)).1 ∈ L ∧ IsNilpotent (p (some i)).1 := by
  let K := leftKer (GraphLimit U g) ⊓ L
  have hK : BrClosed K := fun x hx y hy =>
    ⟨h.ker_br x hx.1 y hy.1,hb x hx.2 y hy.2⟩
  have hKN : NilSpace K := fun x hx => h.ker_nil x hx.1
  have hke : Stable (bracket k e) K := fun x hx =>
    ⟨h.acts (mem_first.mpr ⟨e,hm⟩) _ hx.1,hb _ hl _ hx.2⟩
  let D := K ⊔ Submodule.span k {e}
  have hD : D ≤ L := sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hl)
  obtain ⟨r,v,hv,hind,hh⟩ := hc D hD (span_normal hK hke)
    (span_nil (nil_power hK hKN) hke he)
  have hp (j) : v j ∈ first (GraphLimit U g) := in_first hr hs h (hv j).1
    (fun x hx => (hv j).2 x ((show K ≤ D from le_sup_left) hx))
  let b : Fin (r+1) → Mat k d := Fin.cons e v
  have hbl (j) : b j ∈ L := by
    cases j using Fin.cases with
    | zero => exact hl
    | succ i => exact (hv i).1
  have hbw (j) : ∃ w, (b j,w) ∈ GraphLimit U g ∧ (j = 0 → w = e) := by
    cases j using Fin.cases with
    | zero => exact ⟨e,hm,fun _ => rfl⟩
    | succ i => exact (mem_first.mp (hp i)).imp fun _ h' => ⟨h',by simp⟩
  choose w hw hw0 using hbw
  choose f hf hfg hf0 using fun j => (show ∃ f, PVec U f ∧
    (∀ i, f (some i) ∈ graphSpace (g i)) ∧ f none = (b j,w j) from hw j)
  let F (j) (t) := (pr hr (f j t).1,pr hr (f j t).2)
  have hF (j) : PVec U (F j) := ((hf j).fst.lin _).pair ((hf j).snd.lin _)
  have hFg (j i) : F j (some i) ∈ graphSpace (g i) := pr_graph hr hs (hfg j i)
  have hF0 (j) : (F j none).1 = b j := by simp [F,hf0,pr_eq hr (hbl j)]
  have hFz : F 0 none = (e,e) := by simp [F,hf0,hw0 0 rfl,b,pr_eq hr hl]
  choose t ht htn using fun i => hh (fun j => (F j (some i)).1) (fun j => pr_mem hr _)
  obtain ⟨T,c,hT,ht',hcp,⟨l,hl'⟩,hs'⟩ := projective hU (fun j i => t i j) ht
  let q (u) := ∑ j, c u j • F j u
  have hq : PVec T q := pvsum fun j => (show PVec T (F j) from
    fun l => hT (hF j l)).smul (hcp j)
  have hqg (i) : q (some i) ∈ graphSpace (g i) :=
    (graphSpace _).sum_mem fun j _ => (graphSpace _).smul_mem _ (hFg _ _)
  have hql (i) : (q (some i)).1 ∈ L := by
    simp only [q,Prod.fst_sum,Prod.smul_fst]
    exact L.sum_mem fun j _ => L.smul_mem _ (pr_mem _ _)
  have hqn (i) : IsNilpotent (q (some i)).1 := by
    obtain ⟨a,ha⟩ := hs' i
    simpa only [q,Prod.fst_sum,Prod.smul_fst,ha,mul_smul,Finset.smul_sum] using
      (htn i).smul a
  have hn : IsNilpotent (q none).1 :=
    ⟨d,ht'.mats (hq.fst.matrix.pow d) (pmc 0) fun i => nil_bound (hqn i)⟩
  have hzero : ∀ j : Fin r, c none j.succ = 0 := by
    apply hind (fun j => c none j.succ) (c none 0 • e)
      (D.smul_mem _ ((show Submodule.span k {e} ≤ D from le_sup_right)
        (Submodule.mem_span_singleton_self _)))
    simpa only [q,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,hF0,Fin.sum_univ_succ,b,Fin.cons_zero,
      Fin.cons_succ] using hn
  have hne : c none 0 ≠ 0 := by
    cases l using Fin.cases with
    | zero => exact hl'
    | succ i => exact (hl' (hzero i)).elim
  refine ⟨T,_,hT,ht',hq.smul (pc (c none 0)⁻¹),?_,
    fun i => (graphSpace _).smul_mem _ (hqg i),fun i => ⟨L.smul_mem _ (hql i),(hqn i).smul _⟩⟩
  simp [q,Fin.sum_univ_succ,hzero,hFz,inv_smul_smul₀ hne]

end Projection

open IsNilpotent in
theorem centralizer_closure [CharZero k] [IsAlgClosed k] (hA : Closed A)
    (hi : IrreducibleSet (A : Set (Mat k d))) {x : Aˣ} (hx : RegularUnipotent A x)
    {a : Mat k d} (ha : a ∈ A) (hc : Commute a (unitMatrix A x))
    (L : Submodule k (Mat k d)) (hr : RegularSpace L) (hs : AdStable A L)
    (hb : BrClosed L) (hcut : CutsNil L)
    (hLie : ∀ y : Mat k d, IsNilpotent y → (y ∈ L ↔ exp y ∈ A)) :
    InClosure (unitMatrix A '' {g : Aˣ | Commute g x}) a := by
  obtain ⟨e,he,he',hce⟩ := nil_log hx.1
  rw [add_comm,sub_add_cancel] at he'
  have hm : exp e ∈ A := he'.symm ▸ x.val.property
  have hco := hce a (hc.sub_right (Commute.one_right _))
  obtain ⟨I,U,g,hU,hp,hst,hd⟩ := spec_graph hA hi ha he hm hco
  have h : Relation (GraphLimit U g) :=
    ⟨graph_self hU hd,fun _ hx _ hy => lim_mul hx hy,fun p hp => by
      rw [nil_char,nil_char,lim_char hU hp]⟩
  obtain ⟨T,p,hT,ht,hpv,hp0,hpg,hpn⟩ :=
    combined_nil hU hr hs h hb hcut he ((hLie _ he).mpr hm) (h.diag hst he)
  apply lift_closure hA
  apply transfer_nil hx hA he he'
  intro f hf hf0
  have h0 := ht (hf _ T _ _ _ hpv.fst.matrix hpv.snd.matrix
    (show PMat T (affineFamily a (unitMatrix A ∘ g)) from fun i j => hT (hp i j))) (by
    intro i
    have hy := (hpn i).2
    have hz : IsNilpotent (p (some i)).2 := by
      have ep := graph_conj (hpg i)
      rw [nil_char] at hy ⊢
      rw [ep,Matrix.charpoly_mul_comm,← mul_assoc,mat_inv_mul,one_mul] at hy
      exact hy
    exact hf0 _ _ _ hy hz ((hLie _ hy).mp (hpn i).1) (hpg i))
  simpa only [hp0, affineFamily,Option.elim_none] using h0

-- 以下为 centralizer_closure 构造所需的 L。以右乘诱导的导子
-- 保持消失理想来定义切空间。约化性将迹配对的根所产生的正规幺幂子群消去。
section Tangent

def tangentD (x : Mat k d) : Derivation k (Poly k d) (Poly k d) :=
  mkDerivation k fun ij => ∑ j, C (x j ij.2) * X (ij.1,j)

lemma tdX (x : Mat k d) (i : Ix d) :
    tangentD x (X i) = ∑ j, C (x j i.2) * X (i.1,j) :=
  mkDerivation_X _ _ _

lemma tdprod (x y : Mat k d) (i : Ix d) :
    tangentD x (tangentD y (X i)) = tangentD (x*y) (X i) := by
  simp only [tdX,map_sum,Derivation.leibniz,smul_eq_mul,derivation_C,mul_zero,add_zero,Finset.mul_sum,Matrix.mul_apply,Finset.sum_mul,
    map_mul,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [mul_comm (C _)]

lemma tdsub (x y : Mat k d) : tangentD (x-y) = tangentD x - tangentD y := by
  apply derivation_ext
  intro i
  simp [tdX, sub_mul,Finset.sum_sub_distrib]

lemma tdsmul (c : k) (x : Mat k d) : tangentD (c • x) = c • tangentD x := by
  apply derivation_ext
  intro i
  simp [tdX,smul_eq_mul, MvPolynomial.smul_eq_C_mul,Finset.mul_sum,mul_assoc]

lemma tdbr (x y : Mat k d) : tangentD (bracket k x y) = ⁅tangentD x,tangentD y⁆ := by
  rw [bracket_apply,tdsub]
  apply derivation_ext
  intro i
  rw [Derivation.commutator_apply, tdprod, tdprod]
  rfl

def vanish (A : Submonoid (Mat k d)) : Ideal (Poly k d) :=
  vanishingIdeal k (coord '' (A : Set (Mat k d)))

lemma van_iff {p : Poly k d} : p ∈ vanish A ↔ ∀ a ∈ A, value p a = 0 := by
  constructor
  · exact fun hp a ha => hp _ ⟨a,ha,rfl⟩
  · rintro h _ ⟨a,ha,rfl⟩
    exact h a ha

def tangent (A : Submonoid (Mat k d)) : Submodule k (Mat k d) where
  carrier := {x | ∀ p ∈ vanish A, tangentD x p ∈ vanish A}
  zero_mem' := by
    intro p _
    have hz : tangentD (0 : Mat k d) = 0 := by
      simpa using tdsub (0 : Mat k d) 0
    simp [hz]
  add_mem' := by
    intro x y hx hy p hp
    have he : tangentD (x+y) = tangentD x + tangentD y := by
      have := tdsub (x+y) y
      rw [add_sub_cancel_right] at this
      exact (eq_sub_iff_add_eq.mp this).symm
    rw [he]
    exact (vanish A).add_mem (hx p hp) (hy p hp)
  smul_mem' := by
    intro c x hx p hp
    rw [tdsmul]
    exact (vanish A).smul_of_tower_mem c (hx p hp)

lemma tangent_br : BrClosed (tangent A) := by
  intro x hx y hy p hp
  rw [tdbr,Derivation.commutator_apply]
  exact (vanish A).sub_mem (hx _ (hy _ hp)) (hy _ (hx _ hp))

def shift (b : Mat k d) : Poly k d →ₐ[k] Poly k d :=
  bind₁ fun i => ∑ j, C (b j i.2) * X (i.1,j)

lemma shift_X (b : Mat k d) (i : Ix d) : shift b (X i) = tangentD b (X i) := by
  simp [shift,tdX]

lemma eval_shift (b a : Mat k d) (p : Poly k d) :
    value (shift b p) a = value p (a*b) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [shift,value]
  | add p q h g => simp only [map_add,value] at *; rw [h,g]
  | mul_X p i h =>
    have he : value (shift b (X i)) a = value (X i) (a*b) := by
      simp [value,shift,Matrix.mul_apply,mul_comm]
    simp only [map_mul,value] at *
    rw [h,he]

lemma td_shift {b x y : Mat k d} (h : x*b = b*y) (p : Poly k d) :
    tangentD x (shift b p) = shift b (tangentD y p) := by
  have he (i : Ix d) : tangentD x (shift b (X i)) = shift b (tangentD y (X i)) := by
    rw [shift_X,tdprod,h,← tdprod]
    rw [tdX y]
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,derivation_C,mul_zero,add_zero,map_mul,shift_X]
    simp [shift]
  induction p using MvPolynomial.induction_on with
  | C z => simp [shift]
  | add p q h g => simp only [map_add,h,g]
  | mul_X p i ih => rw [map_mul,Derivation.leibniz, Derivation.leibniz]
                    simp only [smul_eq_mul,map_add,map_mul,he,ih]

lemma tangent_stable : AdStable A (tangent A) := by
  intro g x hx p hp
  apply van_iff.mpr
  intro a ha
  have hv : shift (unitMatrix A g⁻¹) p ∈ vanish A := by
    apply van_iff.mpr
    intro b hb
    rw [eval_shift]
    exact van_iff.mp hp _ (A.mul_mem hb (g⁻¹).val.property)
  have hh := van_iff.mp (hx _ hv) _ (A.mul_mem ha g.val.property)
  rw [td_shift (y := unitMatrix A g * x * unitMatrix A g⁻¹)
    (by rw [← mul_assoc,← mul_assoc,mat_inv_mul,one_mul]), eval_shift,
    show a * (g.val : Mat k d) * unitMatrix A g⁻¹ = a by
      change a * unitMatrix A g * _ = a
      rw [mul_assoc,mat_mul_inv,mul_one]] at hh
  exact hh

variable [CharZero k]

def curveEntry (a x : Mat k d) (i : Ix d) (n : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.range n,
    Polynomial.C ((a*x^j) i.1 i.2 / (j.factorial : k)) * Polynomial.X^j

lemma eval_curveEntry {x : Mat k d} {n : ℕ} (hn : x^n = 0) (a : Mat k d) (i : Ix d) (t : k) :
    (curveEntry a x i n).eval t = (a * IsNilpotent.exp (t • x)) i.1 i.2 := by
  rw [IsNilpotent.exp_eq_sum (show (t • x)^n = 0 by rw [smul_pow,hn,smul_zero]),
    Finset.mul_sum,Matrix.sum_apply,curveEntry,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul k, Rat.cast_inv, Rat.cast_natCast,
    mul_smul_comm, mul_smul_comm, Matrix.smul_apply,Matrix.smul_apply]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    smul_eq_mul,div_eq_mul_inv]
  ring

lemma deriv_curveEntry (a x : Mat k d) (i : Ix d) (n : ℕ) :
    Polynomial.derivative (curveEntry a x i (n+1)) = curveEntry (a*x) x i n := by
  unfold curveEntry
  rw [Finset.sum_range_succ',map_add,Polynomial.derivative_sum]
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, _root_.pow_succ' x,
    ← mul_assoc a, Nat.factorial_succ, Nat.cast_mul]
  congr 2
  have h : (↑(j+1) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

def curve (a x : Mat k d) : Poly k d →+* Polynomial k :=
  eval₂Hom Polynomial.C (fun i => curveEntry a x i (d+1))

lemma eval_curve {x : Mat k d} (hx : IsNilpotent x) (a : Mat k d) (p : Poly k d) (t : k) :
    (curve a x p).eval t = value p (a * IsNilpotent.exp (t • x)) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [curve,value]
  | add p q h g => rw [map_add,Polynomial.eval_add,h,g]; simp [value]
  | mul_X p i h =>
    rw [map_mul,Polynomial.eval_mul,h]
    simp [curve,value,eval_curveEntry (pow_eq_zero_of_le (Nat.le_succ d) (nil_bound hx))]

lemma deriv_curve {x : Mat k d} (hx : IsNilpotent x) (a : Mat k d) (p : Poly k d) :
    Polynomial.derivative (curve a x p) = curve a x (tangentD x p) := by
  have he (i : Ix d) : Polynomial.derivative (curve a x (X i)) =
      curve a x (tangentD x (X i)) := by
    apply Polynomial.funext
    intro t
    rw [eval_curve hx, ← shift_X, eval_shift, curve, eval₂Hom_X',deriv_curveEntry,
      eval_curveEntry (nil_bound hx)]
    have hc := nil_exp_comm ((Commute.refl x).smul_right t) (hx.smul t)
    simp only [value,eval_X,mul_assoc,hc.eq]
  induction p using MvPolynomial.induction_on with
  | C z => simp [curve]
  | add p q h g => simp only [map_add,h,g]
  | mul_X p i h =>
    rw [map_mul,Polynomial.derivative_mul,h,he,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]
    ring

lemma tangent_exp (hA : Closed A) {x : Mat k d} (hx : IsNilpotent x) :
    x ∈ tangent A ↔ IsNilpotent.exp x ∈ A := by
  constructor
  · intro h
    apply hA
    intro p hp
    have h0 (n : ℕ) :
        ∃ q ∈ vanish A, Polynomial.derivative^[n] (curve 1 x p) = curve 1 x q := by
      induction n with
      | zero => exact ⟨p,van_iff.mpr hp,rfl⟩
      | succ n ih =>
        obtain ⟨q,hq,he⟩ := ih
        exact ⟨_,h q hq,by rw [Function.iterate_succ_apply',he,deriv_curve hx]⟩
    have he : curve 1 x p = 0 := by
      ext n
      obtain ⟨q,hq,e⟩ := h0 n
      have eq := congrArg (fun f : Polynomial k => f.coeff 0) e
      rw [Polynomial.coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul,
        Polynomial.coeff_zero_eq_eval_zero (curve 1 x q),eval_curve hx,zero_smul,
        IsNilpotent.exp_zero,mul_one,van_iff.mp hq 1 A.one_mem] at eq
      exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr n.factorial_ne_zero) |>.trans
        (Polynomial.coeff_zero _).symm
    simpa only [eval_curve hx,one_smul,one_mul,Polynomial.eval_zero] using
      congrArg (Polynomial.eval (1:k)) he
  · intro hm p hp
    apply van_iff.mpr
    intro a ha
    have e : curve a x p = 0 := Polynomial.funext fun t => by
      rw [eval_curve hx,Polynomial.eval_zero]
      exact van_iff.mp hp _ (A.mul_mem ha (exp_unit_line hA hx hm t))
    have he := deriv_curve hx a p
    rw [e,map_zero] at he
    simpa only [eval_curve hx,zero_smul,IsNilpotent.exp_zero,mul_one,Polynomial.eval_zero] using
      congrArg (Polynomial.eval (0:k)) he.symm

end Tangent

section UnipotentNormal
open IsNilpotent
variable [CharZero k]

lemma cyclic_zero {u : Mat k d} (hu : IsNilpotent (u-1)) (p : Poly k d)
    (h : ∀ n : ℕ, value p (u^n) = 0) {v : Mat k d} (hv : u*v = 1) :
    value p v = 0 := by
  obtain ⟨z,hz,he,_⟩ := nil_log hu
  rw [add_comm,sub_add_cancel] at he
  have f := (((pvc z).smul (pt (k := k))).matrix.exp fun t => hz.smul t).eval p
  have ev := congrFun (line_ext f (pc 0) (by
    intro n
    rw [exp_nat hz,he]
    exact h n)) (-1)
  have h' : exp (-z) = v := left_inv_eq_right_inv (he ▸ exp_neg_mul_exp_self hz) hv
  simpa only [neg_one_smul,h'] using ev

lemma cyclic_prime {u v : Mat k d} (hu : IsNilpotent (u-1)) (p q : Poly k d)
    (h : ∀ n : ℕ, value p (v * u^n) * value q (v * u^n) = 0)
    (hp : value p v ≠ 0) : value q (v*u) = 0 := by
  obtain ⟨z,hz,he,_⟩ := nil_log hu
  rw [add_comm,sub_add_cancel] at he
  have f := (pmc v).mul (((pvc z).smul (pt (k := k))).matrix.exp fun t => hz.smul t)
  obtain ⟨r,hr⟩ := f.eval p
  obtain ⟨s,hs⟩ := f.eval q
  have e : r*s = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n,rfl⟩
    change (r*s).eval (n:k) = 0
    rw [Polynomial.eval_mul,hr,hs]
    dsimp only
    rw [exp_nat hz,he]
    exact h n
  have hr' : r ≠ 0 := by
    intro h
    exact hp (by simpa [h,exp_zero] using (hr 0).symm)
  simpa [he,(mul_eq_zero.mp e).resolve_left hr'] using (hs 1).symm

def Raises (D : Submodule k (Mat k d)) : Submodule k (Mat k d) where
  carrier := {x | ∀ n, ∀ v ∈ flag D n, x * v ∈ flag D (n+1)}
  zero_mem' := fun n v _ => by simp
  add_mem' := by
    intro x y hx hy n v hv
    rw [add_mul]
    exact (flag D _).add_mem (hx n v hv) (hy n v hv)
  smul_mem' := by
    intro c x hx n v hv
    rw [smul_mul_assoc]
    exact (flag D _).smul_mem _ (hx n v hv)

omit [CharZero k] in
lemma raises_mul {D : Submodule k (Mat k d)} {x y : Mat k d} (h : x ∈ Raises D)
    (g : y ∈ Raises D) : x * y ∈ Raises D := by
  have hle (j : ℕ) : flag D (j+1) ≤ flag D j := by
    induction j with
    | zero => rw [flag_zero]; exact le_top
    | succ j hj =>
      rw [flag_succ _ (j+1)]
      exact (mul_le_mul_right hj D).trans_eq (flag_succ D j).symm
  intro n v hv
  rw [mul_assoc]
  exact h n _ (hle n (g _ v hv))

def raisesConj (A : Submonoid (Mat k d)) (D : Submodule k (Mat k d)) :
    Submodule k (Mat k d) where
  carrier := {x | ∀ g : Aˣ, unitMatrix A g * x * unitMatrix A g⁻¹ ∈ Raises D}
  zero_mem' := fun g => by simp
  add_mem' := by
    intro x y hx hy g
    rw [mul_add,add_mul]
    exact (Raises D).add_mem (hx g) (hy g)
  smul_mem' := by
    intro c x hx g
    rw [mul_smul_comm,smul_mul_assoc]
    exact (Raises D).smul_mem _ (hx g)

variable {D : Submodule k (Mat k d)}

omit [CharZero k] in
lemma rc_mul {x y : Mat k d} (hx : x ∈ raisesConj A D) (hy : y ∈ raisesConj A D) :
    x*y ∈ raisesConj A D := by
  intro g
  have h := raises_mul (hx g) (hy g)
  rw [mul_assoc,← mul_assoc (unitMatrix A g⁻¹),← mul_assoc (unitMatrix A g⁻¹),mat_inv_mul,
    one_mul] at h
  simpa only [mul_assoc] using h

omit [CharZero k] in
lemma rc_closure {S : Set (Mat k d)} {x : Mat k d} (hx : InClosure S x)
    (h : ∀ y ∈ S, y-1 ∈ raisesConj A D) : x-1 ∈ raisesConj A D := by
  have he : Set.range (fun b : S => b.val) = S := Subtype.range_coe
  obtain ⟨T,ht,hb⟩ := family_limit (b := fun b : S => b.val) (a := x) (by rw [he]; exact hx)
  exact ht.subspace (hb.sub (pmc 1)).vec (fun i => h _ i.property)

omit [CharZero k] in
def unipMonoid (A : Submonoid (Mat k d)) (D : Submodule k (Mat k d)) : Submonoid Aˣ where
  carrier := {g | unitMatrix A g - 1 ∈ raisesConj A D}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change unitMatrix A (g*h)-1 ∈ raisesConj A D
    rw [mat_mul,show unitMatrix A g * unitMatrix A h - 1 =
        (unitMatrix A g-1)*(unitMatrix A h-1)+(unitMatrix A g-1)+(unitMatrix A h-1)
        by noncomm_ring]
    exact (raisesConj A D).add_mem ((raisesConj A D).add_mem (rc_mul hg hh) hg) hh

omit [CharZero k] in
lemma unip_nil (hn : IsNilpotent D) {g : Aˣ} (h : g ∈ unipMonoid A D) :
    IsNilpotent (unitMatrix A g - 1) := by
  have he : unitMatrix A g - 1 ∈ raisesConj A D := h
  apply flag_kill hn
  have ht := he 1
  rw [inv_one,mat_one,one_mul,mul_one] at ht
  exact ht

def unipGroup (A : Submonoid (Mat k d)) (hn : IsNilpotent D) : Subgroup Aˣ where
  toSubmonoid := unipMonoid A D
  inv_mem' := by
    intro g hg
    change unitMatrix A g⁻¹ - 1 ∈ raisesConj A D
    apply rc_closure (S := Set.range fun n : ℕ => unitMatrix A g ^ n)
    · intro p hp
      exact cyclic_zero (unip_nil hn hg) p (fun n => hp _ ⟨n,rfl⟩) (mat_mul_inv g)
    · rintro _ ⟨n,rfl⟩
      have he : unitMatrix A g ^ n = unitMatrix A (g^n) := by
        induction n with
        | zero => simp
        | succ n ih => rw [_root_.pow_succ,_root_.pow_succ g,ih,mat_mul]
      dsimp only
      rw [he]
      exact (unipMonoid A D).pow_mem hg _

lemma unip_trivial (hA : ReductiveUnits A) (hn : IsNilpotent D) :
    unipGroup A hn = ⊥ := by
  let H := unipGroup A hn
  refine hA H ⟨?_⟩ (fun g hg => unip_nil hn hg) ⟨⟨_,1,H.one_mem,rfl⟩,?_⟩ ?_
  · intro x hx y g
    have hh : unitMatrix A x - 1 ∈ raisesConj A D := hx
    have he := hh (g*y)
    simp only [mul_sub,sub_mul,mul_one,← mat_mul] at he ⊢
    simpa [mul_assoc] using he
  · intro p q h
    by_cases hp : ∀ a ∈ unitMatrix A '' (H : Set Aˣ), value p a = 0
    · exact Or.inl hp
    push Not at hp
    obtain ⟨_,⟨u,hu,rfl⟩,hpu⟩ := hp
    right
    rintro _ ⟨v,hv,rfl⟩
    have hv' := H.mul_mem (H.inv_mem hu) hv
    have hz := cyclic_prime (unip_nil hn hv') p q (v := unitMatrix A u) (by
      intro n
      have he : unitMatrix A (u⁻¹*v)^n = unitMatrix A ((u⁻¹*v)^n) := by
        induction n with
        | zero => simp
        | succ n ih => rw [_root_.pow_succ,_root_.pow_succ (u⁻¹*v),ih,← mat_mul]
      rw [he,←mat_mul]
      exact h _ ⟨_,H.mul_mem hu (H.pow_mem hv' _),rfl⟩) hpu
    rwa [← mat_mul,mul_inv_cancel_left] at hz
  · intro g hg
    exact rc_closure hg (by rintro _ ⟨y,hy,rfl⟩; exact hy)

end UnipotentNormal

section Radical
open IsNilpotent

lemma radical_zero [CharZero k] (hA : Closed A) (hR : ReductiveUnits A)
    {D : Submodule k (Mat k d)} (hs : AdStable A D) (hn : IsNilpotent D)
    {x : Mat k d} (hx : x ∈ D) (he : exp x ∈ A) : x = 0 := by
  have hr : x ∈ raisesConj A D := fun g n v hv => flag_step (hs g _ hx) n hv
  have hnil : IsNilpotent x := by
    obtain ⟨n,h⟩ := hn
    exact ⟨n,by simpa [h] using D.pow_mem_pow hx n⟩
  obtain ⟨u,hu⟩ := exp_unit hA hnil he
  have hpow (j : ℕ) : x^(j+1) ∈ raisesConj A D := by
    induction j with
    | zero => simpa
    | succ j ih => rw [_root_.pow_succ]; exact rc_mul ih hr
  have hh : u ∈ unipGroup A hn := by
    change unitMatrix A u - 1 ∈ raisesConj A D
    rw [hu,exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ d) (nil_bound hnil)),
      Finset.sum_range_succ']
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,add_sub_cancel_right]
    exact (raisesConj A D).sum_mem fun j _ => by
      rw [← Rat.cast_smul_eq_qsmul k]
      exact (raisesConj A D).smul_mem _ (hpow j)
  rw [unip_trivial hR hn,Subgroup.mem_bot] at hh
  rw [hh,mat_one] at hu
  obtain ⟨b,hb,h⟩ := exp_second hnil
  have hc : x*(1+x*b) = 0 := by
    rw [mul_add,mul_one,← mul_assoc,← sq]
    exact add_left_cancel (a := (1:Mat k d)) (by rw [← add_assoc,← h,← hu,add_zero])
  exact (hb.isNilpotent_mul_right hnil).isUnit_one_add.mul_left_inj.mp (hc.trans (zero_mul _).symm)

end Radical

section NilCut
open Module

def Detects (L : Submodule k (Mat k d)) : Prop :=
  ∀ x ∈ L, ¬IsNilpotent x →
    ∃ y ∈ L, (x*y).trace ≠ 0 ∧
      ∀ D : Submodule k (Mat k d), Stable (bracket k x) D → Stable (bracket k y) D

def ManyNil (L : Submodule k (Mat k d)) : Prop :=
  ∀ U : Submodule k (Mat k d), U ≤ L → BrClosed U → NilSpace U →
    ∀ (s : ℕ), finrank k L < 2 * finrank k U + s →
    ∀ (b : Fin s → Mat k d), (∀ i, b i ∈ L) →
      ∃ t : Fin s → k, (∃ j, t j ≠ 0) ∧ IsNilpotent (∑ j, t j • b j)

lemma bracket_cycle (x y z : Mat k d) :
    (bracket k x y * z).trace = (y * bracket k z x).trace := by
  simp only [bracket_apply, sub_mul, mul_sub,trace_sub]
  rw [Matrix.trace_mul_cycle x y z,Matrix.trace_mul_cycle z x y,mul_assoc,mul_assoc]

lemma bracket_swap (x y : Mat k d) : bracket k x y = -(bracket k y x) := by
  simp [bracket_apply]

variable {L U : Submodule k (Mat k d)}

lemma perp_closed (h : BrClosed L) : BrClosed (L ⊓ perp L) := by
  intro x hx y hy
  refine ⟨h _ hx.1 _ hy.1,?_⟩
  intro z hz
  rw [traceB_apply,trace_mul_comm,bracket_cycle,trace_mul_comm]
  exact hy.2 _ (h _ hz _ hx.1)

lemma tangent_regular [CharZero k] (hA : Closed A) (hR : ReductiveUnits A)
    (hd : Detects (tangent A)) : RegularSpace (tangent A) := by
  let L := tangent A
  let D := L ⊓ perp L
  have hn : NilSpace D := by
    intro x hx
    by_contra h
    obtain ⟨y,hy,ht,_⟩ := hd x hx.1 h
    exact ht ((trace_mul_comm x y).trans (hx.2 y hy))
  have hs : AdStable A D := fun g x hx =>
    ⟨tangent_stable _ _ hx.1,tangent_stable.perp_stable _ _ hx.2⟩
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint trace_refl).mpr
  rw [disjoint_iff]
  exact eq_bot_iff.mpr fun x hx => radical_zero hA hR hs
    (nil_power (perp_closed tangent_br) hn) hx ((tangent_exp hA (hn x hx)).mp hx.1)

def adSpace (U : Submodule k (Mat k d)) : Submodule k (Module.End k (Mat k d)) :=
  U.map ({toFun := bracket k
          map_add' := fun a b => by
            apply LinearMap.ext
            intro v
            simp [bracket_apply,add_mul,mul_add]
            abel
          map_smul' := fun c a => by
            apply LinearMap.ext
            intro v
            simp [bracket_apply,smul_sub] } : Mat k d →ₗ[k] Module.End k (Mat k d))

lemma ad_closed (h : BrClosed U) : BrClosed (adSpace U) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨_,h _ hx _ hy,?_⟩
  change bracket k (bracket k x y) = bracket k (bracket k x) (bracket k y)
  apply LinearMap.ext
  intro z
  simp only [bracket_apply, LinearMap.sub_apply,Module.End.mul_apply]
  noncomm_ring

lemma ad_nil (hn : NilSpace U) : NilSpace (adSpace U) := by
  rintro _ ⟨x,hx,rfl⟩
  exact bracket_nil (hn x hx)

lemma nil_pairing (hp : IsNilpotent U) (x : Mat k d) (h : Stable (bracket k x) U) :
    x ∈ perp U := by
  intro y hy
  exact (trace_mul_comm y x).trans
    (Matrix.isNilpotent_trace_of_isNilpotent (normal_mul hp h hy)).eq_zero

lemma maximal_nil_orth (hl : BrClosed L) (hd : Detects L) (hu : U ≤ L)
    (hb : BrClosed U) (hn : NilSpace U)
    (hm : ∀ W : Submodule k (Mat k d), U ≤ W → W ≤ L → BrClosed W → NilSpace W → W ≤ U)
    (x : Mat k d) (hx : x ∈ L ⊓ perp U) (hx' : IsNilpotent x) : x ∈ U := by
  have hp := nil_power hb hn
  have maxN (v) (hv : v ∈ L) (h : Stable (bracket k v) U) (h' : IsNilpotent v) :
      v ∈ U :=
    hm _ le_sup_left (sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
      (span_normal hb h) (span_nil hp h h')
      ((show Submodule.span k {v} ≤ _ from le_sup_right) (Submodule.mem_span_singleton_self _))
  obtain ⟨F,hF,⟨N,hN⟩,hf⟩ := engel_chain (ad_closed hb) (ad_nil hn)
  have H (j : ℕ) (hj : j ≤ N) (v : Mat k d) (hv : v ∈ L ⊓ perp U)
      (hf' : v ∈ F j) : Stable (bracket k v) U := by
    induction hj using Nat.decreasingInduction generalizing v with
    | self =>
      rw [hN,Submodule.mem_bot] at hf'
      intro y _
      simp [hf',bracket_apply]
    | of_succ j hj ih =>
      intro y hy
      rw [bracket_swap]
      apply U.neg_mem
      have hh : bracket k y v ∈ L := hl _ (hu hy) _ hv.1
      have h₁ (z : Mat k d) (hz : Stable (bracket k z) U) :
          (bracket k y v * z).trace = 0 := by
        rw [bracket_cycle, trace_mul_comm]
        exact hv.2 _ (hz y hy)
      have h₂ : bracket k y v ∈ perp U :=
        fun z hz => (trace_mul_comm z _).trans (h₁ z (hb z hz))
      have h₃ := ih (bracket k y v) ⟨hh,h₂⟩ (hf j _ ⟨y,hy,rfl⟩ v hf')
      apply maxN _ hh h₃
      by_contra hne
      obtain ⟨z,_,hz,hz'⟩ := hd _ hh hne
      exact hz (h₁ z (hz' U h₃))
  exact maxN x hx.1 (H 0 (Nat.zero_le _) x hx (by rw [hF]; exact Submodule.mem_top)) hx'

lemma dim_perp (W : Submodule k (Mat k d)) :
    finrank k (perp W) + finrank k W = finrank k (Mat k d) := by
  rw [perp,LinearMap.BilinForm.finrank_orthogonal trace_nd,
    Nat.sub_add_cancel (Submodule.finrank_le _)]

lemma regular_dim (hr : RegularSpace L) (hu : U ≤ L) :
    finrank k (L ⊓ perp U : Submodule k (Mat k d)) + finrank k U = finrank k L := by
  have h : L ⊔ perp U = ⊤ := top_unique (hr.sup_eq_top.ge.trans
    (sup_le_sup_left (show perp L ≤ perp U from fun x hx y hy => hx y (hu hy)) _))
  have e := Submodule.finrank_sup_add_finrank_inf_eq L (perp U)
  rw [h,finrank_top] at e
  have := dim_perp U
  omega

lemma cuts_of_many (hr : RegularSpace L) (hl : BrClosed L) (hd : Detects L)
    (hm : ManyNil L) : CutsNil L := by
  intro D hD hb hn
  let s := {n : ℕ | ∃ U, D ≤ U ∧ U ≤ L ∧ BrClosed U ∧ NilSpace U ∧ finrank k U = n}
  have hbd : BddAbove s := by
    refine ⟨finrank k L,?_⟩
    rintro _ ⟨U,_,h,_,_,rfl⟩
    exact Submodule.finrank_mono h
  obtain ⟨_,⟨U,hdu,hu,hb',hn',rfl⟩,hmax⟩ :=
    hbd.exists_isGreatest_of_nonempty ⟨_,D,le_rfl,hD,hb,hn,rfl⟩
  have hma (W : Submodule k (Mat k d)) (h : U ≤ W) (hw : W ≤ L) (h1 : BrClosed W)
      (h2 : NilSpace W) : W ≤ U :=
    (Submodule.eq_of_le_of_finrank_le h (hmax ⟨W,hdu.trans h,hw,h1,h2,rfl⟩)).ge
  let B := L ⊓ perp U
  have hub : U ≤ B := le_inf hu (fun x hx => nil_pairing (nil_power hb' hn') x (hb' x hx))
  obtain ⟨T,ht⟩ := U.exists_isCompl
  let W := B ⊓ T
  have he : U ⊔ W = B := by
    unfold W
    rw [inf_comm, ← sup_inf_assoc_of_le _ hub,ht.sup_eq_top,top_inf_eq]
  have hw : Disjoint U W := ht.disjoint.mono_right inf_le_right
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [he,hw.eq_bot,finrank_bot,add_zero] at eq
  let e := finBasis k W
  refine ⟨_,fun i => (e i).val,?_,?_,hm U hu hb' hn' _ ?_⟩
  · intro j
    exact ⟨(e j).property.1.1,fun y hy => (e j).property.1.2 y (hdu hy)⟩
  · intro t x hx h
    let w := ∑ j, t j • e j
    have hew : (w : Mat k d) = ∑ j, t j • (e j).val := by
      simp [w]
    rw [← hew] at h
    have hy := maximal_nil_orth hl hd hu hb' hn' hma _ (B.add_mem (hub (hdu hx)) w.property.1) h
    have hz : (w : Mat k d) = 0 := Submodule.disjoint_def.mp hw _
      (by simpa using U.sub_mem hy (hdu hx)) w.property
    exact Fintype.linearIndependent_iff.mp e.linearIndependent t (Subtype.ext hz)
  · have hdim := regular_dim hr hu
    change finrank k B + _ = _ at hdim
    omega

end NilCut

-- 两个剩余条件是 Detects 和 ManyNil。先将定义理想的有限组生成元
-- 分解到广义权空间。权的重合关系给出有限族线性空间，覆盖 L 中矩阵的谱。
section Generalized
open Module

variable {V : Type} [AddCommGroup V] [Module k V]

def delta (D : Module.End k V) (c : k) := D - c • LinearMap.id

lemma delta_apply (D : Module.End k V) (c : k) (v : V) :
    delta D c v = D v - c • v := rfl

def belongs (D : Module.End k V) (c : k) (v : V) :=
  ∃ n : ℕ, (delta D c ^ n) v = 0

lemma belongs_sum {J : Type} [Fintype J] {D : Module.End k V} (P : Submodule k V)
    (hP : Stable D P) (a b : J → k) (v : J → V)
    (hv : ∀ i, belongs D (a i) (v i))
    (h : ∀ i j, a i = a j → b i = b j)
    (hs : (∑ i, v i) ∈ P) : (∑ i, b i • v i) ∈ P := by
  classical
  let Q := P.mkQ
  let E : Module.End k (V ⧸ P) := P.mapQ P D (fun x hx => hP x hx)
  have hE (i) : Q (v i) ∈ E.maxGenEigenspace (a i) := by
    obtain ⟨n,hn⟩ := hv i
    have H (m : ℕ) :
        (delta E (a i) ^ m) (Q (v i)) = Q ((delta D (a i) ^ m) (v i)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [_root_.pow_succ',_root_.pow_succ' (delta D _),Module.End.mul_apply,
          Module.End.mul_apply,ih,delta_apply,delta_apply,map_sub,map_smul]
        rfl
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨n,(H n).trans (by rw [hn,map_zero])⟩
  let t := Finset.univ.image a
  let f (c : k) := ∑ i ∈ Finset.univ with a i = c, Q (v i)
  have H : ∀ i ∈ Finset.univ, a i ∈ t := fun i hi => Finset.mem_image_of_mem a hi
  have he : ∑ c ∈ t, f c = 0 := by
    unfold f
    rw [Finset.sum_fiberwise_of_maps_to H,← map_sum]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hs
  have hm (c) (_ : c ∈ t) : f c ∈ E.maxGenEigenspace c := by
    refine (E.maxGenEigenspace c).sum_mem fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
    exact hE i
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    E.independent_maxGenEigenspace t f hm he
  obtain ⟨p,hp⟩ := (Polynomial.exists_eval_eq_iff a b).mpr h
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply, map_sum,
    ← Finset.sum_fiberwise_of_maps_to H]
  refine Finset.sum_eq_zero fun c hc => ?_
  have ec := congrArg (fun z => p.eval c • z) (hz c hc)
  simp only [f,Finset.smul_sum,smul_zero] at ec
  refine (Finset.sum_congr rfl ?_).trans ec
  intro i hi
  rw [map_smul,← (Finset.mem_filter.mp hi).2,hp]

lemma belongs_of_commute {D N : Module.End k V} {v : V} {a : k}
    (h : Commute D N) (hn : IsNilpotent N) (he : D v = a • v) :
    belongs (N + D) a v := by
  have H (i : ℕ) : (delta (N+D) a ^ i) v = (N^i) v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [_root_.pow_succ', Module.End.mul_apply, ih, delta_apply, LinearMap.add_apply,
        ← Module.End.mul_apply D, (h.pow_right i).eq, Module.End.mul_apply, he, map_smul,
        add_sub_cancel_right, _root_.pow_succ' N, Module.End.mul_apply]
  obtain ⟨n,e⟩ := hn
  exact ⟨n,by rw [H,e];rfl⟩

lemma belongs_mul {R : Type} [CommRing R] [Algebra k R]
    {D : Derivation k R R} {a b : k} {p q : R}
    (hp : belongs D.toLinearMap a p) (hq : belongs D.toLinearMap b q) :
    belongs D.toLinearMap (a+b) (p*q) := by
  let d := D.toLinearMap
  have eq (u v : R) : delta d (a+b) (u*v) = (delta d a u)*v + u*(delta d b v) := by
    simp only [delta_apply,d,Derivation.coeFn_coe,Derivation.leibniz,smul_eq_mul,
      add_smul]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
    ring
  have aux (m n : ℕ) (u v : R) (hu : (delta d a ^ m) u = 0)
      (hv : (delta d b ^ n) v = 0) : (delta d (a+b) ^ (m+n)) (u*v) = 0 := by
    induction m generalizing n u v with
    | zero =>
      have : u = 0 := hu
      simp [this]
    | succ m ih =>
      induction n generalizing u v with
      | zero =>
        have : v = 0 := hv
        simp [this]
      | succ n jh =>
        rw [← Nat.add_assoc,_root_.pow_succ,Module.End.mul_apply,eq,map_add]
        rw [_root_.pow_succ,Module.End.mul_apply] at hu hv
        rw [show m+1+n = m+(n+1) by omega,ih _ _ _ hu (by
          rw [_root_.pow_succ,Module.End.mul_apply]
          exact hv), zero_add,show m+(n+1) = m+1+n by omega]
        exact jh _ _ (by rw [_root_.pow_succ,Module.End.mul_apply];exact hu) hv
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  exact ⟨m+n,aux m n p q hm hn⟩

end Generalized

section Spectrum
open Module

structure Spectral (x : Mat k d) where
  changeBasis : Mat k d ≃ₐ[k] Mat k d
  diag : Fin d → k
  nil : Mat k d
  nilpotent : IsNilpotent nil
  comm : Commute nil (Matrix.diagonal diag)
  split : changeBasis x = nil + Matrix.diagonal diag
  trace : ∀ z, (changeBasis z).trace = z.trace
  char : ∀ z, (changeBasis z).charpoly = z.charpoly

set_option maxHeartbeats 1200000 in
lemma spectral_exists [IsAlgClosed k] [CharZero k] (x : Mat k d) : Nonempty (Spectral x) := by
  classical
  let f : Module.End k (Fin d → k) := Matrix.toLinAlgEquiv' x
  obtain ⟨n,hn,s,hs,hN,hS,h⟩ := f.exists_isNilpotent_isSemisimple
  have hns : Commute n s :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hs
      (Algebra.commute_of_mem_adjoin_self hn).symm
  let E := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hS.iSup_eigenspace_eq_top
  let J := (c : k) × Fin (finrank k (s.eigenspace c))
  let b : Basis J k (Fin d → k) := E.collectedBasis fun c => finBasis k (s.eigenspace c)
  have : Fintype J := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (show Fintype.card J = d by
    rw [← finrank_eq_card_basis b, finrank_pi,Fintype.card_fin])
  have hb (i : J) : s (b i) = i.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (E.collectedBasis_mem _ i)
  let u := b.reindex e
  let v : Fin d → k := fun i => (e.symm i).1
  let T := LinearMap.toMatrixAlgEquiv u
  have hd : T s = Matrix.diagonal v := by
    apply T.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply u.ext
    intro i
    have h1 : s (u i) = v i • u i := by
      simp only [u,Basis.reindex_apply,v,hb]
    exact h1.trans (Module.End.mem_eigenspace_iff.mp
      (hasEigenvector_toLin_diagonal v i u).1).symm
  refine ⟨⟨Matrix.toLinAlgEquiv'.trans T,v,T n,hN.map T,?_,?_,?_,?_⟩⟩
  · rw [← hd]
    exact hns.map T
  · change T f = _
    rw [h,map_add,hd]
  · intro z
    change (LinearMap.toMatrix u u (Matrix.toLin' z)).trace = z.trace
    rw [← LinearMap.trace_eq_matrix_trace k u,Matrix.trace_toLin'_eq]
  · intro z
    change (LinearMap.toMatrix u u (Matrix.toLin' z)).charpoly = z.charpoly
    rw [LinearMap.charpoly_toMatrix, Matrix.charpoly_toLin']

namespace Spectral
variable {x : Mat k d} (R : Spectral x)

def tor : (Fin d → k) →ₐ[k] Mat k d :=
  R.changeBasis.symm.toAlgHom.comp (Matrix.diagonalAlgHom k)

lemma tor_eq (a : Fin d → k) : R.changeBasis (R.tor a) = diagonal a :=
  R.changeBasis.apply_symm_apply _

lemma inj : Function.Injective R.tor := by
  intro a b h
  have H := congrArg R.changeBasis h
  rw [tor_eq,tor_eq] at H
  exact funext fun i => by simpa using congrArg (fun z : Mat k d => z i i) H

def part (i : Fin d) := R.tor (Pi.single i 1)

lemma part_sum : ∑ i, R.part i = 1 := by
  unfold part
  rw [← map_sum, show (∑ i : Fin d, Pi.single i (1 : k)) = 1 by
    ext i
    simp [Finset.sum_apply,Pi.single_apply],map_one]

lemma tor_part (a : Fin d → k) (i : Fin d) : R.tor a * R.part i = a i • R.part i := by
  unfold part
  rw [← map_mul,← map_smul]
  congr 1
  ext j
  by_cases h : j = i <;> simp [h]

lemma part_tor (a : Fin d → k) (i : Fin d) : R.part i * R.tor a = a i • R.part i := by
  rw [← tor_part]
  exact (Commute.all _ _).map R.tor

def N := R.changeBasis.symm R.nil

lemma n_nil : IsNilpotent R.N := R.nilpotent.map R.changeBasis.symm

lemma decomp : x = R.N + R.tor R.diag := by
  apply R.changeBasis.injective
  rw [map_add,tor_eq,N,AlgEquiv.apply_symm_apply,R.split]

lemma n_comm : Commute R.N (R.tor R.diag) := R.comm.map R.changeBasis.symm

lemma change_comm (a : Fin d → k) (h : ∀ i j, R.diag i = R.diag j → a i = a j) :
    Commute R.nil (diagonal a) := by
  show _ * _ = _ * _
  ext i j
  have e := congrArg (fun M : Mat k d => M i j) R.comm.eq
  simp only [mul_diagonal,diagonal_mul] at e ⊢
  by_cases h0 : R.nil i j = 0
  · simp [h0]
  rw [h i j (mul_left_cancel₀ h0 ((mul_comm _ _).trans e.symm)),mul_comm]

lemma trace_tor (a : Fin d → k) (h : ∀ i j, R.diag i = R.diag j → a i = a j) :
    (x * R.tor a).trace = ∑ i, R.diag i * a i := by
  rw [← R.trace, map_mul,tor_eq,R.split,add_mul,trace_add,diagonal_mul_diagonal,trace_diagonal]
  have hn : IsNilpotent (R.nil * diagonal a) :=
    (R.change_comm a h).isNilpotent_mul_right R.nilpotent
  rw [(Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero,zero_add]

lemma char_diag [Infinite k] : x.charpoly = (diagonal R.diag).charpoly := by
  rw [← R.char x,R.split]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic
    (diagonal R.diag)).ne_zero).infinite_compl.mono ?_
  intro t ht
  change Polynomial.eval t _ = Polynomial.eval t _
  change Polynomial.eval t (diagonal R.diag).charpoly ≠ 0 at ht
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,add_comm,← sub_sub]
  rw [Matrix.eval_charpoly] at ht
  have h := ((Matrix.scalar_commute t (fun _ => Commute.all _ _) R.nil).sub_left R.comm.symm)
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  rw [← hu] at h ⊢
  have hn := h.units_inv_left.isNilpotent_mul_left R.nilpotent
  have e := congrArg (Polynomial.eval (1 : k)) (nil_char.mp hn)
  rw [Matrix.eval_charpoly,map_one,Polynomial.eval_pow,Polynomial.eval_X,one_pow] at e
  rw [show (u : Mat k d) - R.nil = u.val * (1 - ↑(u⁻¹) * R.nil) by
    rw [mul_sub,mul_one,← mul_assoc,Units.mul_inv,one_mul],det_mul,e,mul_one]

lemma coord_gen (ij : Ix d) (i : Fin d) :
    belongs (tangentD x).toLinearMap (R.diag i) (tangentD (R.part i) (X ij)) := by
  have H (m : ℕ) : (delta (tangentD x).toLinearMap (R.diag i) ^ m)
      (tangentD (R.part i) (X ij)) = tangentD (R.N^m * R.part i) (X ij) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : x * (R.N^m * R.part i) - R.diag i • (R.N^m * R.part i) =
          R.N^(m+1) * R.part i := by
        conv_lhs => lhs; lhs; rw [R.decomp]
        rw [add_mul,← mul_assoc (R.tor _), (R.n_comm.symm.pow_right m).eq,
          mul_assoc (R.N^m),R.tor_part,mul_smul_comm,add_sub_cancel_right,
          ← mul_assoc,_root_.pow_succ']
      rw [_root_.pow_succ', Module.End.mul_apply, ih, delta_apply, Derivation.coeFn_coe,
        tdprod,← h,tdsub,tdsmul]
      rfl
  obtain ⟨n,hn⟩ := R.n_nil
  exact ⟨n,by rw [H,hn,zero_mul,tdX];simp⟩

lemma coord_sum (ij : Ix d) : ∑ i, tangentD (R.part i) (X ij) = X ij := by
  have h (j l) : (∑ i, R.part i j l) = (1 : Mat k d) j l := by
    rw [← Matrix.sum_apply, R.part_sum]
  simp only [tdX]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← map_sum,h]
  simp [Matrix.one_apply,ite_mul]

def block (z : Mat k d) (ij : Ix d) := R.part ij.1 * z * R.part ij.2

lemma block_sum (z : Mat k d) : ∑ ij, R.block z ij = z := by
  simp only [block, Fintype.sum_prod_type,← Finset.mul_sum, R.part_sum,mul_one,
    ← Finset.sum_mul,one_mul]

lemma block_br (z : Mat k d) (ij : Ix d) (a : Fin d → k) :
    bracket k (R.tor a) (R.block z ij) = (a ij.1 - a ij.2) • R.block z ij := by
  rw [bracket_apply,block,← mul_assoc,← mul_assoc,R.tor_part,smul_mul_assoc,smul_mul_assoc,
    mul_assoc (_ * z),R.part_tor,mul_smul_comm,sub_smul]

lemma block_gen (z : Mat k d) (ij : Ix d) :
    belongs (bracket k x) (R.diag ij.1 - R.diag ij.2) (R.block z ij) := by
  have e : bracket k x = bracket k R.N + bracket k (R.tor R.diag) := by
    ext1 y
    rw [LinearMap.add_apply,bracket_apply,bracket_apply,bracket_apply]
    conv_lhs => rw [R.decomp]
    noncomm_ring
  have h : Commute (bracket k (R.tor R.diag)) (bracket k R.N) := by
    show _ * _ = _ * _
    ext1 y
    simp only [Module.End.mul_apply,bracket_apply,mul_sub,sub_mul,← mul_assoc]
    rw [R.n_comm.eq, mul_assoc y R.N, R.n_comm.eq, ← mul_assoc]
    abel
  rw [e]
  exact belongs_of_commute h (bracket_nil R.n_nil) (R.block_br _ _ _)

lemma mask_mem {D : Submodule k (Mat k d)} (h : Stable (bracket k x) D)
    {z : Mat k d} (hz : z ∈ D) (b : Ix d → k)
    (hb : ∀ i j : Ix d, R.diag i.1 - R.diag i.2 = R.diag j.1 - R.diag j.2 → b i = b j) :
    ∑ ij, b ij • R.block z ij ∈ D :=
  belongs_sum D h _ b _ (R.block_gen z) hb (by rw [R.block_sum];exact hz)

lemma stable_tor {D : Submodule k (Mat k d)} (h : Stable (bracket k x) D)
    (f : k →+ k) : Stable (bracket k (R.tor (f ∘ R.diag))) D := by
  intro z hz
  rw [← R.block_sum z]
  rw [map_sum]
  simp only [R.block_br]
  apply R.mask_mem h hz
  intro i j hij
  simp only [Function.comp_apply,← map_sub,hij]

end Spectral
end Spectrum

section Weights
open Module

abbrev Form (k : Type) [Field k] (d : ℕ) := Dual k (Fin d → k)

def Compatible (w : Form k d) : Prop :=
  ∀ (f : k →+ k) a, w (f ∘ a) = f (w a)

def projection (k : Type) [Field k] {d : ℕ} (i : Fin d) : Form k d :=
  LinearMap.proj i

lemma weight_decomp (p : Poly k d) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Form k d), (∀ j, Compatible (w j)) ∧
    ∀ {x : Mat k d} (R : Spectral x), ∃ v : J → Poly k d, (∑ j, v j) = p ∧
      (∀ j, belongs (tangentD x).toLinearMap (w j R.diag) (v j)) ∧
      ∀ a j, tangentD (R.tor a) (v j) = w j a • v j := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Unit,inferInstance,fun _ => 0, fun _ f a => by simp,?_⟩
    intro x R
    refine ⟨fun _ => C c,by simp,fun _ => ⟨1,?_⟩,?_⟩
    · simp [delta_apply,derivation_C]
    · intros; simp [derivation_C]
  | add p q hp hq =>
    obtain ⟨J,hJ,w,hw,H⟩ := hp
    obtain ⟨K,hK,u,hu,G⟩ := hq
    refine ⟨J ⊕ K,inferInstance,Sum.elim w u, ?_,?_⟩
    · rintro (i|i)
      · exact hw i
      · exact hu i
    intro x R
    obtain ⟨v,hv,hv1,hv2⟩ := H R
    obtain ⟨z,hz,hz1,hz2⟩ := G R
    refine ⟨Sum.elim v z,by simp [Fintype.sum_sum_type,hv,hz],?_,?_⟩
    · rintro (i|i)
      · exact hv1 i
      · exact hz1 i
    · rintro a (i|i)
      · exact hv2 a i
      · exact hz2 a i
  | mul_X p ij hp =>
    obtain ⟨J,hJ,w,hw,H⟩ := hp
    refine ⟨J × Fin d,inferInstance,fun ji => w ji.1 + projection k ji.2,?_,?_⟩
    · intro ji f a
      rw [LinearMap.add_apply,hw,LinearMap.add_apply,map_add]
      rfl
    intro x R
    obtain ⟨v,hv,hv1,hv2⟩ := H R
    let u (i : Fin d) := tangentD (R.part i) (X ij)
    have hu (a i) : tangentD (R.tor a) (u i) = a i • u i := by
      unfold u
      rw [tdprod,R.tor_part,tdsmul]
      rfl
    refine ⟨fun ji => v ji.1 * u ji.2,?_,?_,?_⟩
    · rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,hv]
      exact congrArg (p * ·) (R.coord_sum ij)
    · exact fun ji => belongs_mul (hv1 _) (R.coord_gen ij ji.2)
    · rintro a ⟨j,i⟩
      change tangentD _ (v j * u i) = (w j a + a i) • (v j * u i)
      rw [Derivation.leibniz,hu,hv2,smul_eq_mul,smul_eq_mul,
        mul_smul_comm,mul_smul_comm,mul_comm (u i),add_smul,add_comm]

lemma poly_forms (A : Submonoid (Mat k d)) (p : Poly k d) :
    ∃ F : Set (Form k d), F.Finite ∧ (∀ w ∈ F, Compatible w) ∧
    ∀ {x : Mat k d} (R : Spectral x), x ∈ tangent A → p ∈ vanish A →
      ∀ a, (∀ w ∈ F, w R.diag = 0 → w a = 0) → tangentD (R.tor a) p ∈ vanish A := by
  obtain ⟨J,hJ,w,hw,H⟩ := weight_decomp p
  refine ⟨Set.range (fun ij : J × J => w ij.1 - w ij.2),Set.finite_range _,?_,?_⟩
  · rintro _ ⟨ij,rfl⟩ f a
    rw [LinearMap.sub_apply,hw,hw,LinearMap.sub_apply,map_sub]
  intro x R hx hp a ha
  obtain ⟨v,hv,hv1,hv2⟩ := H R
  rw [← hv,map_sum]
  simp only [hv2]
  refine belongs_sum ((vanish A).restrictScalars k) (D := (tangentD x).toLinearMap)
    (fun p hp => hx p hp) _ _ v hv1 ?_ (hv.symm ▸ hp)
  intro i j h
  exact sub_eq_zero.mp (ha (w i - w j) ⟨(i,j),rfl⟩ (sub_eq_zero.mpr h))

def equations (F : Set (Form k d)) : Submodule k (Fin d → k) :=
  ⨅ w ∈ F, LinearMap.ker w

lemma mem_eqns {F : Set (Form k d)} {a : Fin d → k} :
    a ∈ equations F ↔ ∀ w ∈ F, w a = 0 := by
  simp [equations,Submodule.mem_iInf]

def Fits {x : Mat k d} (R : Spectral x) (L : Submodule k (Mat k d))
    (T : Submodule k (Fin d → k)) :=
  (∀ a ∈ T, R.tor a ∈ L) ∧ ∀ a ∈ T, ∀ i j, R.diag i = R.diag j → a i = a j

lemma tangent_spaces (A : Submonoid (Mat k d)) :
    ∃ S : Set (Submodule k (Fin d → k)), S.Finite ∧
    ∀ {x : Mat k d} (R : Spectral x), x ∈ tangent A →
      ∃ T ∈ S, Fits R (tangent A) T ∧ ∀ f : k →+ k, f ∘ R.diag ∈ T := by
  classical
  obtain ⟨G,hG⟩ := Ideal.fg_of_isNoetherianRing (vanish A)
  choose F hf hc ht using poly_forms A
  let B := (⋃ p ∈ G, F p) ∪ Set.range (fun ij : Ix d =>
    projection k ij.1 - projection k ij.2)
  have hB : B.Finite := (G.finite_toSet.biUnion (fun p _ => hf p)).union (Set.finite_range _)
  refine ⟨equations '' (𝒫 B), hB.powerset.image _,?_⟩
  intro x R hx
  let C := {w ∈ B | w R.diag = 0}
  refine ⟨equations C,⟨C,fun w hw => hw.1,rfl⟩,⟨?_,?_⟩,?_⟩
  · intro a ha p hp
    rw [← hG] at hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      have h : p ∈ vanish A := hG ▸ Submodule.subset_span hp
      exact ht p R hx h a fun w hw he =>
        mem_eqns.mp ha w ⟨Or.inl (Set.mem_iUnion₂.mpr ⟨p,hp,hw⟩),he⟩
    | zero => simp
    | add p q _ _ ip iq => rw [map_add];exact (vanish A).add_mem ip iq
    | smul c p hp ih =>
      rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact (vanish A).add_mem ((vanish A).mul_mem_left c ih)
        ((vanish A).mul_mem_right _ (hG ▸ hp))
  · intro a ha i j h
    exact sub_eq_zero.mp (mem_eqns.mp ha (projection k i - projection k j)
      ⟨Or.inr ⟨(i,j),rfl⟩,sub_eq_zero.mpr h⟩)
  · intro f
    apply mem_eqns.mpr
    rintro w ⟨hw,h⟩
    have e : Compatible w := by
      rcases hw with hw|⟨ij,rfl⟩
      · obtain ⟨p,_,hw⟩ := Set.mem_iUnion₂.mp hw
        exact hc p _ hw
      · intro g a
        rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
        rfl
    rw [e,h,map_zero]

lemma trace_form_sep [CharZero k] {a : Fin d → k} (h : a ≠ 0) :
    ∃ f : k →+ k, ∑ i, a i * f (a i) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (show a i ≠ 0 from hi)
  let g := (Algebra.linearMap ℚ k).comp f
  refine ⟨g.toAddMonoidHom,fun e => hf ?_⟩
  have E : ∑ j, f (a j) • a j = 0 := by
    simpa only [Algebra.smul_def,g,LinearMap.toAddMonoidHom_coe,LinearMap.comp_apply,
      Algebra.linearMap_apply,mul_comm] using e
  have H : ∑ j, f (a j)^2 = 0 := by
    simpa only [map_sum,map_zero,map_smul,smul_eq_mul,sq] using congrArg f E
  exact eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f (a j)))).mp H i (Finset.mem_univ _))

lemma tangent_detects [CharZero k] [IsAlgClosed k] : Detects (tangent A) := by
  intro x hx hn
  obtain ⟨R⟩ := spectral_exists x
  have h : R.diag ≠ 0 := by
    intro he
    apply hn
    have e := R.decomp
    rw [he,map_zero,add_zero] at e
    exact e.symm ▸ R.n_nil
  obtain ⟨f,hf⟩ := trace_form_sep h
  obtain ⟨_,_,H⟩ := tangent_spaces A
  obtain ⟨T,_,ht,hfT⟩ := H R hx
  refine ⟨R.tor (f ∘ R.diag),ht.1 _ (hfT f),?_,fun D hD => R.stable_tor hD f⟩
  rw [R.trace_tor (f ∘ R.diag) (fun _ _ e => congrArg f e)]
  exact hf

end Weights

section Upper
open Module

def same (a : Fin d → ℚ) (M : Mat k d) : Mat k d :=
  Matrix.of fun i j => if a i = a j then M i j else 0

lemma same_mul {a : Fin d → ℚ} {M N : Mat k d} (hm : M.BlockTriangular a)
    (hn : N.BlockTriangular a) : same a (M*N) = same a M * same a N := by
  ext i j
  simp only [same,Matrix.of_apply,Matrix.mul_apply]
  split_ifs with hij
  · apply Finset.sum_congr rfl
    intro l _
    rcases lt_trichotomy (a l) (a i) with h|h|h
    · simp [hm h]
    · simp [h,hij]
    · simp [hn (hij ▸ h : a j < a l)]
  · symm
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : a i = a l
    · simp [← h,hij]
    · simp [h]

lemma same_nil {a : Fin d → ℚ} {M : Mat k d} (hm : M.BlockTriangular a)
    (hn : IsNilpotent M) : IsNilpotent (same a M) := by
  have h (n : ℕ) : same a (M^n) = same a M ^ n := by
    induction n with
    | zero =>
      ext i j
      by_cases he : i = j <;> simp [same,Matrix.one_apply,he]
    | succ n ih =>
      rw [_root_.pow_succ,_root_.pow_succ,same_mul (hm.pow n) hm,ih]
  obtain ⟨n,e⟩ := hn
  refine ⟨n,?_⟩
  rw [← h,e]
  ext; simp [same]

lemma upper_trace {a : Fin d → ℚ} {M : Mat k d} (hm : M.BlockTriangular a)
    (hn : IsNilpotent M) {b : Fin d → k} (hb : ∀ i j, a i = a j → b i = b j) :
    (M * diagonal b).trace = 0 := by
  have h : Commute (same a M) (diagonal b) := by
    show _ * _ = _ * _
    ext i j
    by_cases e : a i = a j
    · simp [same,e,hb i j e,mul_comm]
    · simp [same,e]
  have he := (Matrix.isNilpotent_trace_of_isNilpotent
    (h.isNilpotent_mul_right (same_nil hm hn))).eq_zero
  simpa [Matrix.trace,same] using he

lemma upper_diag {M : Mat k d} {a : Fin d → ℚ} {b : Fin d → k}
    (h : ∀ i j, a j ≤ a i → M i j = diagonal b i j) (hn : IsNilpotent M) :
    b = 0 := by
  have hm : M.BlockTriangular a := by
    intro i j e
    rw [h i j e.le,diagonal_apply_ne _ (fun hij => by subst j; exact lt_irrefl _ e)]
  have he : same a M = diagonal b := by
    ext i j
    by_cases hij : a i = a j
    · simp [same,hij,h _ _ hij.ge]
    · have hne : i ≠ j := fun e => hij (congrArg a e)
      simp [same,hij,hne]
  have hp := same_nil hm hn
  rw [he] at hp
  obtain ⟨n,hn⟩ := hp
  rw [diagonal_pow] at hn
  ext i
  exact eq_zero_of_pow_eq_zero (n := n)
    (by simpa using congrArg (fun M : Mat k d => M i i) hn)

namespace Spectral
variable {x : Mat k d} (R : Spectral x)

def mask (b : Ix d → k) (z : Mat k d) := ∑ ij, b ij • R.block z ij

lemma mask_entry (b : Ix d → k) (z : Mat k d) (i j : Fin d) :
    R.changeBasis (R.mask b z) i j = b (i,j) * R.changeBasis z i j := by
  simp only [mask,block,part, map_sum,map_smul,map_mul,tor_eq,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Fintype.sum_prod_type]
  simp [Pi.single_apply,ite_mul,mul_ite,smul_eq_mul]

lemma mask_pair (b : Ix d → k) (u z : Mat k d) :
    (u * R.mask b z).trace = (R.mask (fun ij => b ij.swap) u * z).trace := by
  rw [← R.trace,← R.trace (R.mask _ u * z),map_mul,map_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,R.mask_entry,Prod.swap_prod_mk]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def pos (a : Fin d → ℚ) (L : Submodule k (Mat k d)) : Submodule k (Mat k d) where
  carrier := {z | z ∈ L ∧ ∀ i j, a j ≤ a i → R.changeBasis z i j = 0}
  zero_mem' := ⟨L.zero_mem,by simp⟩
  add_mem' := by
    rintro z y ⟨hz,hz'⟩ ⟨hy,hy'⟩
    refine ⟨L.add_mem hz hy, fun i j h => ?_⟩
    simp [hz' i j h,hy' i j h]
  smul_mem' := by
    rintro c z ⟨hz,hz'⟩
    refine ⟨L.smul_mem c hz,fun i j h => ?_⟩
    simp [hz' i j h]

variable {L U : Submodule k (Mat k d)}

lemma orth_pos (f : k →+ ℚ) (hr : RegularSpace L) (hs : Stable (bracket k x) L)
    {u : Mat k d} (hu : u ∈ L) (hp : u ∈ perp (R.pos (f ∘ R.diag) L)) :
    (R.changeBasis u).BlockTriangular (f ∘ R.diag) := by
  let b (ij : Ix d) : k := if f (R.diag ij.1 - R.diag ij.2) < 0 then 1 else 0
  have hb : R.mask (fun ij => b ij.swap) u ∈ L := by
    apply R.mask_mem hs hu
    intro i j he
    simp only [b,Prod.fst_swap,Prod.snd_swap]
    have h := congrArg Neg.neg he
    simp only [neg_sub] at h
    simp only [h]
  have he : R.mask (fun ij => b ij.swap) u ∈ perp L := by
    intro y hy
    have h : R.mask b y ∈ R.pos (f ∘ R.diag) L := by
      refine ⟨R.mask_mem hs hy b (fun i j e => by simp only [b,e]),?_⟩
      intro i j e
      rw [R.mask_entry]
      simp [b,map_sub,sub_neg,not_lt.mpr (show f (R.diag j) ≤ f (R.diag i) from e)]
    rw [traceB_apply,Matrix.trace_mul_comm,← R.mask_pair,Matrix.trace_mul_comm]
    exact hp _ h
  have eq := Submodule.disjoint_def.mp hr.disjoint _ hb he
  intro i j e
  have H := R.mask_entry (fun ij => b ij.swap) u i j
  rw [eq,map_zero,Matrix.zero_apply] at H
  simpa [b,map_sub,sub_neg,show f (R.diag j) < f (R.diag i) from e] using H.symm

end Spectral

lemma separate_values [CharZero k] (a : Fin d → k) :
    ∃ f : k →+ ℚ, ∀ i j, f (a i) = f (a j) → a i = a j := by
  let I := {ij : Ix d // a ij.1 ≠ a ij.2}
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun ij : I => a ij.val.1 - a ij.val.2) (fun ij => sub_ne_zero.mpr ij.property)
  refine ⟨f.toAddMonoidHom,fun i j he => ?_⟩
  by_contra h
  exact hf ⟨(i,j),h⟩ (by dsimp;rw [map_sub,sub_eq_zero];exact he)

variable {L U : Submodule k (Mat k d)}

lemma perp_twice (W : Submodule k (Mat k d)) : perp (perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal trace_nd trace_refl W

lemma sup_dim_bound (E V U P : Submodule k (Mat k d))
    (huv : U ≤ V) (he : E ≤ V ⊔ P) (hd : Disjoint E (U ⊔ P)) :
    finrank k E + finrank k U ≤ finrank k V := by
  have hle : E ⊔ (U ⊔ P) ≤ V ⊔ P := sup_le he (sup_le_sup huv le_rfl)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_mono (inf_le_inf_left P huv)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq E (U ⊔ P)
  rw [hd.eq_bot,finrank_bot,add_zero] at h3
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq U P
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq V P
  rw [inf_comm P U,inf_comm P V] at h2
  omega

lemma fits_sup {x : Mat k d} {R : Spectral x} {T : Submodule k (Fin d → k)}
    (ht : Fits R L T) (hr : RegularSpace L) (hx : Stable (bracket k x) L)
    (hu : U ≤ L) (hn : NilSpace U) (f : k →+ ℚ)
    (hf : ∀ i j, f (R.diag i) = f (R.diag j) → R.diag i = R.diag j) :
    T.map R.tor.toLinearMap ≤ (L ⊓ perp U) ⊔ R.pos (f ∘ R.diag) L := by
  let P := R.pos (f ∘ R.diag) L
  rintro _ ⟨a,ha,rfl⟩
  have h : R.tor a ∈ perp U ⊔ P := by
    rw [← perp_twice (perp U ⊔ P)]
    intro u hp
    have hu' : u ∈ U := by
      rw [← perp_twice U]
      exact fun y hy => hp y (Submodule.mem_sup_left hy)
    have hp' : u ∈ perp P := fun y hy => hp y (Submodule.mem_sup_right hy)
    rw [traceB_apply,← R.trace,map_mul,R.tor_eq]
    exact upper_trace (R.orth_pos f hr hx (hu hu') hp') ((hn u hu').map R.changeBasis)
      (fun i j e => ht.2 a ha i j (hf i j e))
  obtain ⟨u,hu',v,hv,e⟩ := Submodule.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨u,⟨by
    simpa using L.sub_mem (show u + v ∈ L from e.symm ▸ ht.1 a ha) hv.1,hu'⟩,v,hv,e⟩

lemma fits_disjoint {x : Mat k d} (R : Spectral x) (T : Submodule k (Fin d → k))
    (L : Submodule k (Mat k d)) (hn : NilSpace U) (a' : Fin d → ℚ) :
    Disjoint (T.map R.tor.toLinearMap) (U ⊔ R.pos a' L) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨a,ha,rfl⟩ h
  obtain ⟨u,hu',p,hp,e⟩ := Submodule.mem_sup.mp h
  change u + p = R.tor a at e
  have h : a = 0 := by
    refine upper_diag (a := a') (M := R.changeBasis u) ?_ ((hn u hu').map R.changeBasis)
    intro i j hij
    rw [← R.tor_eq,← e,map_add,Matrix.add_apply,hp.2 i j hij,add_zero]
  rw [h,map_zero]

-- T 为允许的对角变化空间，U 为幂零 Lie 子代数。加上严格分块上三角
-- 空间 P 后，T 的像落在 (L ∩ U^⊥) + P，且与 U + P 相交为零。
lemma fits_dim [CharZero k] {x : Mat k d} {R : Spectral x}
    {T : Submodule k (Fin d → k)} (ht : Fits R L T)
    (hr : RegularSpace L) (hx : Stable (bracket k x) L)
    (hu : U ≤ L) (hb : BrClosed U) (hn : NilSpace U) :
    finrank k T + 2 * finrank k U ≤ finrank k L := by
  obtain ⟨f,hf⟩ := separate_values R.diag
  let P := R.pos (f ∘ R.diag) L
  let V := L ⊓ perp U
  let E := T.map R.tor.toLinearMap
  have huv : U ≤ V := fun u hu' => ⟨hu hu', nil_pairing (nil_power hb hn) u (hb u hu')⟩
  have h6 : finrank k T = finrank k E :=
    (Submodule.equivMapOfInjective R.tor.toLinearMap R.inj T).finrank_eq
  have h7 : finrank k V + finrank k U = finrank k L := regular_dim hr hu
  have h8 := sup_dim_bound E V U P huv (fits_sup ht hr hx hu hn f hf)
    (fits_disjoint R T L hn (f ∘ R.diag))
  omega

end Upper

section Avoid
open Module
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

lemma avoid [Infinite k] (r : ℕ) (S : Set (Submodule k V)) (hs : S.Finite)
    (h : ∀ T ∈ S, finrank k T ≤ r) :
    ∃ q : Fin r → Dual k V, ∀ T ∈ S, ∀ z ∈ T, (∀ i, q i z = 0) → z = 0 := by
  classical
  induction r generalizing S with
  | zero =>
    refine ⟨fun _ => 0, fun T ht z hz _ => ?_⟩
    have he : T = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h _ ht))
    exact Submodule.mem_bot k |>.mp (he ▸ hz)
  | succ r ih =>
    let B := {T ∈ S | T ≠ ⊥}
    have hB : B.Finite := hs.subset fun _ h => h.1
    let _ := hB.fintype
    have he (T : B) : ∃ z ∈ T.val, z ≠ (0 : V) :=
      Submodule.exists_mem_ne_zero_of_ne_bot T.property.2
    choose z hz hn using he
    obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := k) z hn
    let F (T : Submodule k V) := T ⊓ LinearMap.ker f
    have hd : ∀ P ∈ F '' S, finrank k P ≤ r := by
      rintro _ ⟨T,hT,rfl⟩
      by_cases e : T = ⊥
      · have eF : F T = ⊥ := bot_unique (le_trans inf_le_left e.le)
        rw [eF,finrank_bot]
        exact Nat.zero_le _
      let t : B := ⟨T,hT,e⟩
      have hlt : F T < T := lt_of_le_not_ge inf_le_left
        (fun h' => hf t (h' (hz t)).2)
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (h T hT))
    obtain ⟨q,hq⟩ := ih _ (hs.image F) hd
    refine ⟨Fin.cons f q, fun T hT x hx he => ?_⟩
    refine hq (F T) ⟨T,hT,rfl⟩ x ⟨hx,?_⟩ (fun i => ?_)
    · exact LinearMap.mem_ker.mpr (by simpa using he 0)
    · simpa using he i.succ

def pre (g : Fin d → Fin d) : (Fin d → k) →ₗ[k] (Fin d → k) :=
  { toFun := fun a => a ∘ g
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma diag_values {a b : Fin d → k} (h : (diagonal a).charpoly = (diagonal b).charpoly) :
    ∃ g : Fin d → Fin d, a = b ∘ g := by
  classical
  have H (i : Fin d) : ∃ j, a i = b j := by
    have e := congrArg (Polynomial.eval (a i)) h
    simp only [charpoly_diagonal,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C] at e
    have he : ∏ j, (a i - a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [he,eq_comm,Finset.prod_eq_zero_iff] at e
    obtain ⟨j,_,hj⟩ := e
    exact ⟨j,sub_eq_zero.mp hj⟩
  choose g hg using H
  exact ⟨g,funext hg⟩

lemma spectral_tests [CharZero k] [IsAlgClosed k] {U : Submodule k (Mat k d)}
    (hr : RegularSpace (tangent A)) (hu : U ≤ tangent A) (hb : BrClosed U)
    (hn : NilSpace U) (r : ℕ) (hd : finrank k (tangent A) < 2 * finrank k U + (r+1)) :
    ∃ q : Fin r → Form k d, ∀ x ∈ tangent A, ∀ a : Fin d → k,
    (diagonal a).charpoly = x.charpoly → (∀ i, q i a = 0) → a = 0 := by
  obtain ⟨S,hs,H⟩ := tangent_spaces A
  let B := {T ∈ S | finrank k T ≤ r}
  have hB : B.Finite := hs.subset fun _ h => h.1
  let F := ⋃ g : Fin d → Fin d, (fun T : Submodule k (Fin d → k) => T.map (pre g)) '' B
  have hf : F.Finite := Set.finite_iUnion fun _ => hB.image _
  have he : ∀ P ∈ F, finrank k P ≤ r := by
    intro P hp
    obtain ⟨g,T,hT,rfl⟩ := Set.mem_iUnion.mp hp
    exact (Submodule.finrank_map_le _ _).trans hT.2
  obtain ⟨q,hq⟩ := avoid r F hf he
  refine ⟨q,?_⟩
  intro x hx a ha hv
  obtain ⟨R⟩ := spectral_exists x
  obtain ⟨T,hT,ht,hf⟩ := H R hx
  have hdim := fits_dim ht hr (tangent_br x hx) hu hb hn
  have h : T ∈ B := ⟨hT,by omega⟩
  obtain ⟨g,hg⟩ := diag_values (ha.trans R.char_diag)
  exact hq (T.map (pre g)) (Set.mem_iUnion.mpr ⟨g,T,h,rfl⟩) a
    ⟨R.diag,hf (AddMonoidHom.id k),hg.symm⟩ hv

end Avoid

section Intersection

variable {ι J : Type} [Fintype ι] [Fintype J]

lemma origin_height (k : Type) [Field k] (ι : Type) [Fintype ι] :
    (Fintype.card ι : ℕ∞) ≤ (vanishingIdeal k {(0 : ι → k)}).height := by
  classical
  let z (s : Finset ι) (i : ι) : MvPolynomial ι k := if i ∈ s then 0 else X i
  let P (s : Finset ι) := RingHom.ker (bind₁ (z s))
  have hp (s : Finset ι) : (P s).IsPrime := RingHom.ker_isPrime _
  have mem (s : Finset ι) (p : MvPolynomial ι k) : p ∈ P s ↔ bind₁ (z s) p = 0 :=
    Iff.rfl
  have aux (s : Finset ι) : (s.card : ℕ∞) ≤ (P s).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have h : P s < P (insert i s) := by
        apply lt_of_le_not_ge
        · intro p h
          have e := congrArg (bind₁ (z (insert i s))) ((mem s p).mp h)
          rw [bind₁_bind₁,map_zero] at e
          have he : (fun j => bind₁ (z (insert i s)) (z s j)) = z (insert i s) := by
            ext1 j
            by_cases hj : j ∈ s <;> simp [z,hj]
          rw [he] at e
          exact (mem _ _).mpr e
        · intro h
          have e := (mem s (X i)).mp (h ((mem (insert i s) (X i)).mpr (by simp [z])))
          simp [z,hi] at e
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have := hp s
      have := hp (insert i s)
      exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime h)
  apply (aux Finset.univ).trans
  apply Ideal.height_mono
  intro p h
  have e := congrArg (aeval (R := k) (0 : ι → k)) ((mem Finset.univ p).mp h)
  rw [aeval_bind₁,map_zero] at e
  apply (mem_vanishingIdeal_singleton_iff _ _).mpr
  simpa [z,Pi.zero_def] using e

lemma intersection [IsAlgClosed k] (p : J → MvPolynomial ι k)
    (h : ∀ j, eval 0 (p j) = 0) (hc : Fintype.card J < Fintype.card ι) :
    ∃ x : ι → k, x ≠ 0 ∧ ∀ j, eval x (p j) = 0 := by
  classical
  by_contra! H
  let s := Finset.univ.image p
  let I := Ideal.span (s : Set (MvPolynomial ι k))
  have he : zeroLocus k I = {(0 : ι → k)} := by
    unfold I
    rw [zeroLocus_span]
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨j,hj⟩ := H x hn
      exact hj (hx _ (Finset.mem_image_of_mem p (Finset.mem_univ j)))
    · rintro (rfl : x = 0) q hq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact h j
  have he' : I.radical = vanishingIdeal k {(0 : ι → k)} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k),he]
  have hp : vanishingIdeal k {(0 : ι → k)} ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes,he',Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hle := (origin_height k ι).trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp)
  have h' : Fintype.card ι ≤ s.card := by exact_mod_cast hle
  exact hc.not_ge (h'.trans Finset.card_image_le)

end Intersection

section Dependence
open Module
variable {s r : ℕ}

lemma char_coeff_eq {M N : Mat k d} (h : ∀ i : Fin d,
    M.charpoly.coeff i.val = N.charpoly.coeff i.val) : M.charpoly = N.charpoly := by
  ext n
  rcases lt_trichotomy n d with hn|rfl|hn
  · exact h ⟨n,hn⟩
  · have hm := M.charpoly_monic.coeff_natDegree
    have hn := N.charpoly_monic.coeff_natDegree
    simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at hm hn
    rw [hm,hn]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn)]

abbrev Params (s d : ℕ) := Fin s ⊕ Fin d

def linMat (b : Fin s → Mat k d) : Mat (MvPolynomial (Params s d) k) d :=
  Matrix.of fun i j => ∑ l, X (Sum.inl l) * C (b l i j)

def diagMat (s : ℕ) : Mat (MvPolynomial (Params s d) k) d :=
  diagonal fun j => X (Sum.inr j)

lemma lin_eval (b : Fin s → Mat k d) (v : Params s d → k) :
    (linMat b).map (eval v) = ∑ l, v (Sum.inl l) • b l := by
  ext i j
  simp [linMat,Matrix.sum_apply]

lemma diag_eval (v : Params s d → k) :
    (diagMat s).map (eval v) = diagonal (v ∘ Sum.inr) := by
  ext i j
  by_cases he : i = j <;> simp [diagMat,he]

def linEq (s : ℕ) (q : Form k d) : MvPolynomial (Params s d) k :=
  ∑ j, X (Sum.inr j) * C (q (Pi.single j 1))

lemma linEq_eval (q : Form k d) (v : Params s d → k) :
    eval v (linEq s q) = q (v ∘ Sum.inr) := by
  have he : ∑ j, v (Sum.inr j) • (Pi.single j 1 : Fin d → k) = v ∘ Sum.inr := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← he]
  simp [linEq]

def charEq (b : Fin s → Mat k d) (i : Fin d) : MvPolynomial (Params s d) k :=
  (diagMat s).charpoly.coeff i.val - (linMat b).charpoly.coeff i.val

lemma charEq_eval (b : Fin s → Mat k d) (i : Fin d) (v : Params s d → k) :
    eval v (charEq b i) = (diagonal (v ∘ Sum.inr)).charpoly.coeff i.val -
      (∑ j, v (Sum.inl j) • b j).charpoly.coeff i.val := by
  rw [charEq,map_sub,← Polynomial.coeff_map,← Polynomial.coeff_map,← Matrix.charpoly_map,
    ← Matrix.charpoly_map,lin_eval,diag_eval]

-- r+1 个线性组合系数和 d 个特征值满足 r+d 个方程。
-- 原点的高度迫使零点集中还有别的点。特征多项式相等保证系数不全为零。
lemma meet [IsAlgClosed k] (b : Fin (r+1) → Mat k d) (q : Fin r → Form k d) :
    ∃ (t : Fin (r+1) → k) (a : Fin d → k), (∃ i, t i ≠ 0) ∧
    (diagonal a).charpoly = (∑ j, t j • b j).charpoly ∧ ∀ i, q i a = 0 := by
  let p : Fin r ⊕ Fin d → MvPolynomial (Params (r+1) d) k :=
    Sum.elim (fun i => linEq _ (q i)) (charEq b)
  have h (j) : eval 0 (p j) = 0 := by
    rcases j with i|i
    · change eval _ (linEq _ _) = _
      rw [linEq_eval]
      exact map_zero _
    · change eval _ (charEq _ _) = _
      rw [charEq_eval]
      simp [Function.comp_def]
  obtain ⟨v,hv,hp⟩ := intersection p h (by simp [Params])
  let t := v ∘ Sum.inl
  let a := v ∘ Sum.inr
  have he : (diagonal a).charpoly = (∑ j, t j • b j).charpoly := by
    apply char_coeff_eq
    intro i
    have e : eval v (charEq b i) = 0 := hp (.inr i)
    rw [charEq_eval,sub_eq_zero] at e
    exact e
  refine ⟨t,a,?_,he,?_⟩
  · by_contra! e
    have hn : IsNilpotent (diagonal a) := by
      rw [nil_char,he]
      simp [e]
    have ha := upper_diag (a := 0) (b := a) (fun i j _ => rfl) hn
    apply hv
    ext j
    rcases j with i|i
    · exact e i
    · exact congrFun ha i
  · intro i
    exact (linEq_eval (q i) v).symm.trans (hp (.inl i))

lemma tangent_many [CharZero k] [IsAlgClosed k] (hr : RegularSpace (tangent A)) :
    ManyNil (tangent A) := by
  intro U hu hb hn s hd b hB
  cases s with
  | zero =>
    have hle : U ≤ tangent A ⊓ perp U :=
      fun u h => ⟨hu h,nil_pairing (nil_power hb hn) u (hb u h)⟩
    have e := Submodule.finrank_mono hle
    have e' := regular_dim hr hu
    omega
  | succ r =>
    obtain ⟨q,hq⟩ := spectral_tests hr hu hb hn r hd
    obtain ⟨t,a,ht,he,ha⟩ := meet b q
    have h : ∑ j, t j • b j ∈ tangent A :=
      (tangent A).sum_mem fun j _ => (tangent A).smul_mem _ (hB j)
    have hz := hq _ h _ he ha
    refine ⟨t,ht,nil_char.mpr ?_⟩
    rw [← he,hz]
    change (diagonal (fun _ : Fin d => (0 : k))).charpoly = _
    rw [diagonal_zero,Matrix.charpoly_zero,Fintype.card_fin]

end Dependence

end
end CentralizerClosure

open CentralizerClosure

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485043.main) := by
  rintro ⟨k,hk,hc,hac,d,A,hA,hi,hR,x,hx,a,ha,he,hn⟩
  have hd := tangent_detects (A := A)
  have hr := tangent_regular hA hR hd
  exact hn (centralizer_closure hA hi hx ha he (tangent A) hr tangent_stable tangent_br
    (cuts_of_many hr tangent_br hd (tangent_many hr)) (fun _ => tangent_exp hA))

