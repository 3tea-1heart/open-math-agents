import OMAStatements.S_mo_212117_c2
import Mathlib

namespace OMA.P_mo_212117_c2

theorem dep (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (σ : Type) [Fintype σ]
    (h : Fintype.card σ < m) (G : Fin m → MvPolynomial σ R) :
    ∃ P : MvPolynomial (Fin m) R, P ≠ 0 ∧ MvPolynomial.aeval G P = 0 := by
  by_contra hc
  push Not at hc
  have hi : AlgebraicIndependent R G := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra h0
    exact hc P h0 hP
  have := hi.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at this
  simp at this
  omega

theorem coeff_scale {R : Type} [CommRing R] {m : ℕ} (a : Fin m → R)
    (P : MvPolynomial (Fin m) R) (s : Fin m →₀ ℕ) :
    (MvPolynomial.aeval (fun n => MvPolynomial.C (a n) * MvPolynomial.X n) P :
      MvPolynomial (Fin m) R).coeff s = P.coeff s * ∏ n, a n ^ s n := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u r =>
    have : (MvPolynomial.aeval (fun n => MvPolynomial.C (a n) * MvPolynomial.X n)
        (MvPolynomial.monomial u r) : MvPolynomial (Fin m) R)
        = MvPolynomial.monomial u (r * ∏ n, a n ^ u n) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        Finsupp.prod_fintype _ _ (by simp)]
      simp only [mul_pow, Finset.prod_mul_distrib, MvPolynomial.algebraMap_eq, map_mul, map_prod,
        map_pow, mul_assoc]
    rw [this, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, add_mul]

section
variable {R W : Type} [CommRing R] [CommRing W] (φ : R →+* W) (d : W →+ W)
  (leib : ∀ x y, d (x * y) = x * d y + y * d x)

include leib in
theorem d_pow (x : W) (n : ℕ) : x * d (x ^ n) = n * d x * x ^ n := by
  induction n with
  | zero =>
    have := leib 1 1
    simp at this
    simp [this]
  | succ n ih =>
    rw [pow_succ, leib, mul_add, mul_left_comm x x, ih]
    push_cast; ring

/-- all quotients up to the top order, times the leading coefficient, stay in `Z` -/
theorem top {N : ℕ} (r : Fin (N + 1) → R) (y b' : W) (Z : Subring W) (hφ : ∀ t, φ t ∈ Z)
    (hs : ∑ i : Fin (N + 1), φ (r i) * d^[(i : ℕ)] y = 0)
    (h : ∀ i < N, d^[i] y * b' ∈ Z) (c' : R) (i : ℕ) (hi : i ≤ N) :
    φ (r (Fin.last N) * c') * (d^[i] y * b') ∈ Z := by
  rcases hi.lt_or_eq with hi | rfl
  · exact Z.mul_mem (hφ _) (h i hi)
  · rw [Fin.sum_univ_castSucc] at hs
    have e : φ (r (Fin.last i) * c') * (d^[i] y * b') =
        φ c' * -∑ j : Fin i, φ (r j.castSucc) * (d^[(j : ℕ)] y * b') := by
      have : ∑ j : Fin i, φ (r j.castSucc) * (d^[(j : ℕ)] y * b') =
          (∑ j : Fin i, φ (r j.castSucc) * d^[(j : ℕ)] y) * b' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, map_mul]
      simp only [Fin.val_castSucc, Fin.val_last] at hs
      linear_combination φ c' * b' * hs
    rw [e]
    exact Z.mul_mem (hφ _) (Z.neg_mem (Z.sum_mem fun j _ => Z.mul_mem (hφ _) (h j j.2)))

include leib in
theorem core [IsDomain R] (hD : ∀ r, ∃ r', φ r' = d (φ r)) (K l : ℕ) (hK : 1 ≤ K)
    (p : Fin (K + 1) → R) (q : Fin (l + 1 + 1) → R)
    (hp : p (Fin.last K) ≠ 0) (hq : q (Fin.last (l + 1)) ≠ 0) (a b b' : W) (hb : b * b' = 1)
    (ha : ∑ i : Fin (K + 1), φ (p i) * d^[(i : ℕ)] a = 0)
    (hbs : ∑ i : Fin (l + 1 + 1), φ (q i) * d^[(i : ℕ)] b = 0) :
    ∃ P : MvPolynomial (Fin (K + (l + 1))) R, P ≠ 0 ∧
      MvPolynomial.eval₂ φ (fun n : Fin (K + (l + 1)) => d^[(n : ℕ)] (a * b')) P = 0 := by
  let g : Fin K ⊕ Fin l → W :=
    Sum.elim (fun i => d^[(i : ℕ)] a * b') (fun j => d^[(j : ℕ) + 1] b * b')
  let ev := MvPolynomial.eval₂Hom φ g
  let Z : Subring W := ev.range
  have hφ : ∀ t, φ t ∈ Z := fun t => ⟨MvPolynomial.C t, by simp [ev]⟩
  have hg : ∀ s, g s ∈ Z := fun s => ⟨MvPolynomial.X s, by simp [ev]⟩
  have hA : ∀ i < K, d^[i] a * b' ∈ Z := fun i hi => hg (Sum.inl ⟨i, hi⟩)
  have hB : ∀ i < l + 1, d^[i] b * b' ∈ Z := by
    intro i hi
    rcases i with _ | i
    · simp [hb]
    · exact hg (Sum.inr ⟨i, by omega⟩)
  set c := p (Fin.last K) * q (Fin.last (l + 1)) with hc
  have hc0 : c ≠ 0 := mul_ne_zero hp hq
  have tA := fun i hi => top φ d p a b' Z hφ ha hA (q (Fin.last (l + 1))) i hi
  have tB := fun i hi => top φ d q b b' Z hφ hbs hB (p (Fin.last K)) i hi
  rw [← hc] at tA
  rw [mul_comm, ← hc] at tB
  have hd1 : d 1 = 0 := by
    have := leib 1 1
    simpa using this
  have hb' : d b' = -(b' * b' * d b) := by
    have h1 := leib b b'
    rw [hb, hd1] at h1
    linear_combination (-b') * h1 - (d b') * hb
  have quot : ∀ y : W, ∀ i, d (d^[i] y * b') =
      d^[i + 1] y * b' - (d^[i] y * b') * (d^[1] b * b') := by
    intro y i
    rw [leib, hb', Function.iterate_succ_apply', Function.iterate_one]
    ring
  have step : ∀ y : W, ∀ i, d^[i] y * b' ∈ Z → φ c * (d^[i + 1] y * b') ∈ Z →
      φ c * d (d^[i] y * b') ∈ Z := by
    intro y i h1 h2
    have : φ c * d (d^[i] y * b') = φ c * (d^[i + 1] y * b') -
        (d^[i] y * b') * (φ c * (d^[1] b * b')) := by rw [quot]; ring
    rw [this]
    exact Z.sub_mem h2 (Z.mul_mem h1 (tB 1 (by omega)))
  have lemD : ∀ G, φ c * d (ev G) ∈ Z := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨r', h⟩ := hD r
      have : ev (MvPolynomial.C r) = φ r := by simp [ev]
      rw [this, ← h]
      exact Z.mul_mem (hφ _) (hφ _)
    | add G H h1 h2 =>
      rw [map_add, map_add, mul_add]; exact Z.add_mem h1 h2
    | mul_X G s h1 =>
      have hs : φ c * d (g s) ∈ Z := by
        rcases s with i | j
        · exact step a i (hA i i.2) (tA (i + 1) i.2)
        · exact step b (j + 1) (hB _ (by omega)) (tB _ (by omega))
      have : ev (MvPolynomial.X s) = g s := by simp [ev]
      rw [map_mul ev, leib, this]
      have e : φ c * (ev G * d (g s) + g s * d (ev G)) =
        ev G * (φ c * d (g s)) + g s * (φ c * d (ev G)) := by ring
      rw [e]
      exact Z.add_mem (Z.mul_mem ⟨G, rfl⟩ hs) (Z.mul_mem (hg s) h1)
  have lemF : ∀ n : ℕ, φ c ^ n * d^[n] (a * b') ∈ Z := by
    intro n
    induction n with
    | zero => simpa using hA 0 hK
    | succ n ih =>
      obtain ⟨G, hG⟩ := id ih
      obtain ⟨c', hc'⟩ := hD c
      have h1 := lemD G
      rw [hG, leib] at h1
      have h2 := d_pow d leib (φ c) n
      have e : φ c ^ (n + 1) * d^[n + 1] (a * b') =
          φ c * (φ c ^ n * d (d^[n] (a * b')) + d^[n] (a * b') * d (φ c ^ n)) -
          n * φ c' * (φ c ^ n * d^[n] (a * b')) := by
        rw [Function.iterate_succ_apply', hc']
        linear_combination (-d^[n] (a * b')) * h2
      rw [e]
      exact Z.sub_mem h1 (Z.mul_mem (Z.mul_mem (natCast_mem Z n) (hφ _)) ih)
  choose G hG using lemF
  obtain ⟨P0, hP0, h0⟩ := dep R (K + (l + 1)) (Fin K ⊕ Fin l) (by simp) (fun n => G n)
  refine ⟨MvPolynomial.aeval (fun n : Fin (K + (l + 1)) =>
    MvPolynomial.C (c ^ (n : ℕ)) * MvPolynomial.X n) P0, ?_, ?_⟩
  · intro hz
    apply hP0
    ext s
    have := coeff_scale (fun n : Fin (K + (l + 1)) => c ^ (n : ℕ)) P0 s
    rw [hz, MvPolynomial.coeff_zero] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · simpa using h
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun n _ => pow_ne_zero _ (pow_ne_zero _ hc0))
  · have h1 : (MvPolynomial.eval₂Hom φ (fun n : Fin (K + (l + 1)) => d^[(n : ℕ)] (a * b'))).comp
        (MvPolynomial.aeval (fun n : Fin (K + (l + 1)) =>
          MvPolynomial.C (c ^ (n : ℕ)) * MvPolynomial.X n) :
            MvPolynomial (Fin (K + (l + 1))) R →ₐ[R] MvPolynomial (Fin (K + (l + 1))) R).toRingHom
        = ev.comp (MvPolynomial.aeval (fun n : Fin (K + (l + 1)) => G n)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ev]
      · intro n; simp [hG]
    have h2 := congrArg (fun f => f P0) h1
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [h0, map_zero] at h2
    exact h2

end

open Polynomial PowerSeries OMA.S_mo_212117_c2

theorem derivative_mem {k : Type} [Field k] {K L : ℕ} (p : Fin (K + 1) → k[X])
    (q : Fin (L + 1) → k[X]) (f : k[X]) (hf : f ∈ coeffRing p q) :
    Polynomial.derivative f ∈ coeffRing p q := by
  unfold coeffRing at hf ⊢
  induction hf using Subring.closure_induction with
  | mem x hx =>
    apply Subring.subset_closure
    rcases hx with ⟨i, n, rfl⟩ | ⟨i, n, rfl⟩
    · exact Or.inl ⟨i, n + 1, (Function.iterate_succ_apply' _ _ _).symm⟩
    · exact Or.inr ⟨i, n + 1, (Function.iterate_succ_apply' _ _ _).symm⟩
  | zero => simp
  | one => simp
  | add x y _ _ h1 h2 => rw [Polynomial.derivative_add]; exact Subring.add_mem _ h1 h2
  | neg x _ h => rw [Polynomial.derivative_neg]; exact Subring.neg_mem _ h
  | mul x y hx hy h1 h2 =>
    rw [Polynomial.derivative_mul]
    exact Subring.add_mem _ (Subring.mul_mem _ h1 hy) (Subring.mul_mem _ hx h2)

end OMA.P_mo_212117_c2

open Polynomial PowerSeries OMA.S_mo_212117_c2 OMA.P_mo_212117_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_212117_c2.main := by
  intro k _ K L hK hL p q hp hq
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  let T := {t : PowerSeries k × PowerSeries k //
    IsSolution p t.1 ∧ IsSolution q t.2 ∧ PowerSeries.constantCoeff t.2 ≠ 0}
  let φ : coeffRing p q →+* (T → PowerSeries k) :=
    (RingHom.pi fun _ : T => Polynomial.coeToPowerSeries.ringHom (R := k)).comp
      (coeffRing p q).subtype
  have hφt : ∀ r t, φ r t = ((r : k[X]) : PowerSeries k) := fun _ _ => rfl
  let d : (T → PowerSeries k) →+ (T → PowerSeries k) :=
    { toFun := fun f t => PowerSeries.derivative k (f t)
      map_zero' := by ext1 t; simp
      map_add' := fun f g => by ext1 t; simp }
  have hdi : ∀ (n : ℕ) (f : T → PowerSeries k) (t : T),
      (d^[n] f) t = (PowerSeries.derivative k)^[n] (f t) := by
    intro n
    induction n with
    | zero => intro f t; rfl
    | succ n ih => intro f t; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  have memp : ∀ i, p i ∈ coeffRing p q := fun i => Subring.subset_closure (Or.inl ⟨i, 0, rfl⟩)
  have memq : ∀ i, q i ∈ coeffRing p q := fun i => Subring.subset_closure (Or.inr ⟨i, 0, rfl⟩)
  obtain ⟨P, hP, h⟩ := core φ d
    (by intro x y; ext1 t; simp [d, Derivation.leibniz])
    (by
      intro r
      refine ⟨⟨_, derivative_mem p q r r.2⟩, ?_⟩
      ext1 t
      change ((Polynomial.derivative (r : k[X]) : k[X]) : PowerSeries k) =
        PowerSeries.derivative k ((r : k[X]) : PowerSeries k)
      rw [PowerSeries.derivative_coe])
    K l hK (fun i => ⟨p i, memp i⟩) (fun i => ⟨q i, memq i⟩)
    (fun h => hp (congrArg Subtype.val h)) (fun h => hq (congrArg Subtype.val h))
    (fun t => t.1.1) (fun t => t.1.2) (fun t => (t.1.2)⁻¹)
    (by ext1 t; exact PowerSeries.mul_inv_cancel _ t.2.2.2)
    (by
      ext1 t
      have := t.2.1
      unfold IsSolution at this
      simpa [Finset.sum_apply, hdi, hφt] using this)
    (by
      ext1 t
      have := t.2.2.1
      unfold IsSolution at this
      simpa [Finset.sum_apply, hdi, hφt] using this)
  refine ⟨MvPolynomial.map (coeffRing p q).subtype P, ?_, ?_, ?_⟩
  · intro h0
    exact hP (MvPolynomial.map_injective _ Subtype.val_injective (by rw [h0, map_zero]))
  · intro m
    rw [MvPolynomial.coeff_map]
    exact (P.coeff m).2
  · intro A B hA hB hB0
    have h1 := congrFun h ⟨(A, B), hA, hB, hB0⟩
    rw [MvPolynomial.eval₂_map]
    have h2 := MvPolynomial.eval₂_comp_left
      (Pi.evalRingHom (fun _ : T => PowerSeries k) ⟨(A, B), hA, hB, hB0⟩) φ
      (fun n : Fin (K + (l + 1)) => d^[(n : ℕ)]
        ((fun t : T => t.1.1) * (fun t : T => (t.1.2)⁻¹))) P
    simp only [Pi.evalRingHom_apply] at h2
    rw [h1] at h2
    refine Eq.trans ?_ h2.symm
    congr 1
    funext n
    simp [hdi]
