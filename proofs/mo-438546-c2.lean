import OMAStatements.S_mo_438546_c2
import Mathlib

namespace OMA.P_mo_438546_c2

open OMA.S_mo_438546_c2 LaurentPolynomial

section general

variable {n d : ℕ} {M : Fin n → Matrix (Fin d) (Fin d) ℂ}

lemma id_nil : IsIdentity M [] := by simp [IsIdentity]

lemma id_append {u v : List (Fin n)} (hu : IsIdentity M u) (hv : IsIdentity M v) :
    IsIdentity M (u ++ v) := by
  unfold IsIdentity at *
  rw [List.map_append, List.prod_append, hu, hv, one_mul]

lemma id_insert {x a y : List (Fin n)} (ha : IsIdentity M a) :
    IsIdentity M (x ++ a ++ y) ↔ IsIdentity M (x ++ y) := by
  unfold IsIdentity at *
  simp only [List.map_append, List.prod_append, ha, mul_one]

lemma id_right {u v : List (Fin n)} (hu : IsIdentity M u) (h : IsIdentity M (u ++ v)) :
    IsIdentity M v := by
  unfold IsIdentity at *
  rwa [List.map_append, List.prod_append, hu, one_mul] at h

lemma gen_id {F : Set (List (Fin n))} (hF : ∀ w ∈ F, IsIdentity M w) {w : List (Fin n)}
    (h : InsertionGenerated F w) : IsIdentity M w := by
  induction h with
  | empty => exact id_nil
  | base w hw => exact hF w hw
  | concat u v _ _ hu hv => exact id_append hu hv
  | insert x a y _ _ h1 h2 => exact (id_insert h2).2 h1

lemma gen_primes : ∀ (k : ℕ) (w : List (Fin n)), w.length ≤ k → IsIdentity M w →
    InsertionGenerated {z | IsPrime M z} w := by
  intro k
  induction k with
  | zero =>
    intro w hw _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact .empty
  | succ k ih =>
    intro w hw hid
    by_cases h0 : w = []
    · rw [h0]; exact .empty
    by_cases hp : IsPrime M w
    · exact .base w hp
    have : ∃ x a y : List (Fin n), w = x ++ a ++ y ∧ IsIdentity M a ∧ a ≠ [] ∧
        a.length < w.length := by
      by_contra hc
      exact hp ⟨hid, h0, hc⟩
    obtain ⟨x, a, y, rfl, ha, ha0, hl⟩ := this
    have hpos := List.length_pos_iff.2 ha0
    simp only [List.length_append] at hw hl
    refine .insert x a y (ih _ ?_ ((id_insert ha).1 hid)) (ih _ ?_ ha)
    · simp only [List.length_append]; omega
    · omega

lemma prime_mem {F : Set (List (Fin n))} (hF : ∀ w ∈ F, IsIdentity M w) {w : List (Fin n)}
    (h : InsertionGenerated F w) (hp : IsPrime M w) : w ∈ F := by
  induction h with
  | empty => exact absurd rfl hp.2.1
  | base w hw => exact hw
  | concat u v hu hv ihu ihv =>
    by_cases hu0 : u = []
    · subst hu0; exact ihv hp
    by_cases hv0 : v = []
    · subst hv0; rw [List.append_nil] at hp ⊢; exact ihu hp
    have := List.length_pos_iff.2 hv0
    exact absurd ⟨[], u, v, by simp, gen_id hF hu, hu0, by simp; omega⟩ hp.2.2
  | insert x a y hxy ha ih1 ih2 =>
    by_cases ha0 : a = []
    · subst ha0; rw [List.append_nil] at hp ⊢; exact ih1 hp
    by_cases h0 : x ++ y = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
      simp only [List.nil_append, List.append_nil] at hp ⊢
      exact ih2 hp
    have := List.length_pos_iff.2 h0
    rw [List.length_append] at this
    exact absurd ⟨x, a, y, rfl, gen_id hF ha, ha0, by simp only [List.length_append]; omega⟩ hp.2.2

end general

section example4

/-- The four matrices. -/
noncomputable def mat (x : ℂˣ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(x : ℂ), 0; 0, 1], !![((x⁻¹ : ℂˣ) : ℂ), 0; 0, 1], !![1, 1; 0, 1], !![1, -1; 0, 1]]

/-- Exponent of `x` and the Laurent polynomial in the corner. -/
noncomputable def st : List (Fin 4) → ℤ × ℤ[T;T⁻¹]
  | [] => (0, 0)
  | s :: w => ![((st w).1 + 1, T 1 * (st w).2), ((st w).1 - 1, T (-1) * (st w).2),
      ((st w).1, (st w).2 + 1), ((st w).1, (st w).2 - 1)] s

noncomputable def ev (x : ℂˣ) : ℤ[T;T⁻¹] →+* ℂ := eval₂ (Int.castRingHom ℂ) x

lemma ev_T (x : ℂˣ) (m : ℤ) : ev x (T m) = ((x ^ m : ℂˣ) : ℂ) := eval₂_T _ _ _

lemma val (x : ℂˣ) (w : List (Fin 4)) :
    (w.map (mat x)).prod = !![((x ^ (st w).1 : ℂˣ) : ℂ), ev x (st w).2; 0, 1] := by
  induction w with
  | nil => simp [st, Matrix.one_fin_two]
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    fin_cases s
    · change mat x 0 * _ = !![((x ^ ((st w).1 + 1) : ℂˣ) : ℂ), ev x (T 1 * (st w).2); 0, 1]
      rw [map_mul, ev_T, add_comm, zpow_add]
      simp [mat]
    · change mat x 1 * _ = !![((x ^ ((st w).1 - 1) : ℂˣ) : ℂ), ev x (T (-1) * (st w).2); 0, 1]
      rw [map_mul, ev_T, sub_eq_neg_add, zpow_add]
      simp [mat]
    · simp [mat, st]
    · simp [mat, st, sub_eq_add_neg]

lemma ev_inj {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) {f : ℤ[T;T⁻¹]} (h : ev x f = 0) :
    f = 0 := by
  obtain ⟨m, p, hp⟩ := f.exists_T_pow
  have h1 : Polynomial.aeval (x : ℂ) p = 0 := by
    have : ev x (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, h, zero_mul]
    rw [ev, eval₂_toLaurent] at this
    rw [Polynomial.aeval_def]
    exact this
  have h2 : p = 0 := by
    by_contra hc
    exact hx ⟨p, hc, h1⟩
  rw [h2, map_zero] at hp
  have h3 : f * T m * T (-m) = 0 := by rw [← hp, zero_mul]
  rwa [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one] at h3

lemma id_iff {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) (w : List (Fin 4)) :
    IsIdentity (mat x) w ↔ st w = (0, 0) := by
  rw [IsIdentity, val]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h1 h2
    have h4 : (T (st w).1 - 1 : ℤ[T;T⁻¹]) = 0 :=
      ev_inj hx (by rw [map_sub, ev_T, h1, map_one, sub_self])
    have h5 := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h4)
    rw [← T_zero, degree_T, degree_T] at h5
    refine Prod.ext (by exact_mod_cast h5) (ev_inj hx (by simpa using h2))
  · intro h
    simp [h, Matrix.one_fin_two]

/-- Action of a letter on `ℤ × S₃`; `h q` is the action of the third matrix on the fibre `q`. -/
def act (h : ℤ → Equiv.Perm (Fin 3)) (s : Fin 4) (p : ℤ × Equiv.Perm (Fin 3)) :
    ℤ × Equiv.Perm (Fin 3) :=
  ![(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, h p.1 * p.2), (p.1, (h p.1)⁻¹ * p.2)] s

def run (h : ℤ → Equiv.Perm (Fin 3)) (w : List (Fin 4)) (p : ℤ × Equiv.Perm (Fin 3)) :
    ℤ × Equiv.Perm (Fin 3) := w.foldr (act h) p

lemma run_append (h : ℤ → Equiv.Perm (Fin 3)) (u v : List (Fin 4)) (p) :
    run h (u ++ v) p = run h u (run h v p) := by simp [run]

lemma gen_run {h : ℤ → Equiv.Perm (Fin 3)} {F : Set (List (Fin 4))}
    (hF : ∀ w ∈ F, ∀ p, run h w p = p) {w : List (Fin 4)} (hw : Generated F w) :
    ∀ p, run h w p = p := by
  induction hw with
  | empty => intro p; rfl
  | base w hw => exact hF w hw
  | concat u v _ _ hu hv => intro p; rw [run_append, hv, hu]
  | insert x a y _ _ h1 h2 =>
    intro p
    rw [run_append, run_append, h2, ← run_append, h1]
  | eliminate x a y _ _ h1 h2 =>
    intro p
    have := h1 p
    rw [run_append, run_append, h2] at this
    rw [run_append, this]

lemma T_mul_apply (m k : ℤ) (f : ℤ[T;T⁻¹]) : (T m * f).coeff k = f.coeff (k - m) := by
  have := AddMonoidAlgebra.coeff_single_mul_add f (1 : ℤ) m (k - m)
  rwa [add_sub_cancel, one_mul] at this

lemma one_apply (k : ℤ) : (1 : ℤ[T;T⁻¹]).coeff k = if k = 0 then 1 else 0 := by
  rw [← T_zero, T_apply]
  simp [eq_comm]

/-- A word that only meets one active fibre. -/
lemma run_local (h : ℤ → Equiv.Perm (Fin 3)) (κ : Equiv.Perm (Fin 3)) (q0 r : ℤ)
    (g : Equiv.Perm (Fin 3)) (w : List (Fin 4))
    (hh : ∀ q, |q - r| ≤ w.length → h q = if q = q0 then κ else 1) :
    |(st w).1| ≤ w.length ∧
    run h w (r, g) = (r + (st w).1, κ ^ ((st w).2.coeff (r + (st w).1 - q0)) * g) := by
  induction w with
  | nil => simp [run, st]
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => hh q (by rw [List.length_cons]; push_cast; omega)
    have h3 := hh (r + (st w).1) (by rw [List.length_cons]; push_cast; simpa using by omega)
    have h4 : run h (s :: w) (r, g) = act h s (run h w (r, g)) := rfl
    rw [h4, h2, List.length_cons]
    push_cast
    rw [abs_le] at h1 ⊢
    fin_cases s
    · refine ⟨by simp [st]; omega, ?_⟩
      simp only [act, st, Fin.zero_eta, Matrix.cons_val_zero, T_mul_apply]
      refine Prod.ext (by simp; ring) ?_
      simp only
      congr 3; ring
    · refine ⟨by simp [st]; omega, ?_⟩
      simp only [act, st, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, T_mul_apply]
      refine Prod.ext (by simp; ring) ?_
      simp only
      congr 3; ring
    · refine ⟨by simp [st]; omega, ?_⟩
      have e : ((st w).2 + 1).coeff (r + (st w).1 - q0) =
        (st w).2.coeff (r + (st w).1 - q0) + (1 : ℤ[T;T⁻¹]).coeff (r + (st w).1 - q0) := rfl
      simp only [act, st, Fin.reduceFinMk, Matrix.cons_val, e, one_apply, h3, sub_eq_zero]
      split_ifs
      · rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, mul_assoc]
      · simp
    · refine ⟨by simp [st]; omega, ?_⟩
      have e : ((st w).2 - 1).coeff (r + (st w).1 - q0) =
        (st w).2.coeff (r + (st w).1 - q0) - (1 : ℤ[T;T⁻¹]).coeff (r + (st w).1 - q0) := rfl
      simp only [act, st, Fin.reduceFinMk, Matrix.cons_val, e, one_apply, h3, sub_eq_zero]
      split_ifs
      · rw [show ∀ m : ℤ, κ ^ (m - 1) = κ⁻¹ * κ ^ m from fun m => by
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one], mul_assoc]
      · simp

/-- Two active fibres, `0` and `K`, with non-commuting permutations. -/
def lamp (K : ℤ) (q : ℤ) : Equiv.Perm (Fin 3) :=
  if q = 0 then Equiv.swap 0 1 else if q = K then Equiv.swap 1 2 else 1

lemma short_trivial (N : ℕ) (w : List (Fin 4)) (hw : w.length ≤ N) (h0 : st w = (0, 0))
    (p : ℤ × Equiv.Perm (Fin 3)) : run (lamp (2 * N + 1)) w p = p := by
  obtain ⟨r, g⟩ := p
  by_cases hr : |r| ≤ N
  · have := (run_local (lamp (2 * N + 1)) (Equiv.swap 0 1) 0 r g w fun q hq => by
      have : q ≠ 2 * N + 1 := by rw [abs_le] at *; omega
      simp [lamp, this]).2
    rw [this, h0]
    simp
  · have := (run_local (lamp (2 * N + 1)) (Equiv.swap 1 2) (2 * N + 1) r g w fun q hq => by
      have : q ≠ 0 := by rintro rfl; apply hr; rw [zero_sub, abs_neg] at hq; omega
      simp [lamp, this]).2
    rw [this, h0]
    simp

lemma st_up (k : ℕ) (w : List (Fin 4)) :
    st (List.replicate k 0 ++ w) = ((st w).1 + k, T k * (st w).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, st, ih]
    simp only [Matrix.cons_val_zero, ← mul_assoc, ← T_add]
    refine Prod.ext (by push_cast; ring) ?_
    simp only
    congr 2; push_cast; ring

lemma st_down (k : ℕ) (w : List (Fin 4)) :
    st (List.replicate k 1 ++ w) = ((st w).1 - k, T (-k) * (st w).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, st, ih]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc, ← T_add]
    refine Prod.ext (by push_cast; ring) ?_
    simp only
    congr 2; push_cast; ring

lemma run_up (h) (k : ℕ) (p) : run h (List.replicate k 0) p = (p.1 + k, p.2) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have : run h (List.replicate (k + 1) 0) p = act h 0 (run h (List.replicate k 0) p) := rfl
    rw [this, ih]
    simp [act, add_assoc]

lemma run_down (h) (k : ℕ) (p) : run h (List.replicate k 1) p = (p.1 - k, p.2) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have : run h (List.replicate (k + 1) 1) p = act h 1 (run h (List.replicate k 1) p) := rfl
    rw [this, ih]
    simp [act, sub_sub]

/-- The commutator of the third matrix with its conjugate by the `k`-th power of the first. -/
def comm (k : ℕ) : List (Fin 4) :=
  [2] ++ (List.replicate k 0 ++ ([2] ++ (List.replicate k 1 ++
    ([3] ++ (List.replicate k 0 ++ ([3] ++ List.replicate k 1))))))

lemma st_comm (k : ℕ) : st (comm k) = (0, 0) := by
  have h : st (List.replicate k 1) = (-(k : ℤ), 0) := by
    have := st_down k []
    simpa [st] using this
  simp only [comm, List.singleton_append, st, st_up, st_down, h, Matrix.cons_val]
  refine Prod.ext (by simp) ?_
  simp only [zero_sub, mul_sub, mul_add, mul_neg, mul_one, ← T_add]
  simp
  ring

lemma run_comm (N : ℕ) : run (lamp (2 * N + 1)) (comm (2 * N + 1)) ((2 * N + 1 : ℤ), 1) ≠
    ((2 * N + 1 : ℤ), 1) := by
  have s2 : ∀ h p, run h [2] p = (p.1, h p.1 * p.2) := fun _ _ => rfl
  have s3 : ∀ h p, run h [3] p = (p.1, (h p.1)⁻¹ * p.2) := fun _ _ => rfl
  have l0 : lamp (2 * N + 1) 0 = Equiv.swap 0 1 := by simp [lamp]
  have l1 : lamp (2 * N + 1) (2 * N + 1) = Equiv.swap 1 2 := by
    have : (2 * N + 1 : ℤ) ≠ 0 := by omega
    simp [lamp, this]
  intro h
  have h2 := congrArg Prod.snd h
  simp only [comm, run_append, run_up, run_down, s2, s3] at h2
  push_cast at h2
  simp only [sub_self, zero_add, l0, l1] at h2
  revert h2
  decide

theorem not_generated {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) (F : Set (List (Fin 4)))
    (hf : F.Finite) (hF : ∀ w ∈ F, IsIdentity (mat x) w) :
    ∃ w, IsIdentity (mat x) w ∧ ¬ Generated F w := by
  obtain ⟨N, hN⟩ := (hf.image List.length).bddAbove
  refine ⟨comm (2 * N + 1), (id_iff hx _).2 (st_comm _), fun hg => ?_⟩
  refine run_comm N (gen_run (fun w hw => ?_) hg _)
  exact short_trivial N w (hN ⟨w, hw, rfl⟩) ((id_iff hx _).1 (hF w hw))

lemma to_generated {F : Set (List (Fin 4))} {w : List (Fin 4)} (h : InsertionGenerated F w) :
    Generated F w := by
  induction h with
  | empty => exact .empty
  | base w hw => exact .base w hw
  | concat u v _ _ hu hv => exact .concat u v hu hv
  | insert x a y _ _ h1 h2 => exact .insert x a y h1 h2

theorem not_regular {x : ℂˣ} (hx : Transcendental ℤ (x : ℂ)) :
    ¬ Language.IsRegular ({w | IsIdentity (mat x) w} : Language (Fin 4)) := by
  intro h
  have hfin := h.finite_range_leftQuotient
  have key : ∀ j k : ℕ, IsIdentity (mat x) (List.replicate j 0 ++ List.replicate k 1) ↔
      j = k := by
    intro j k
    have h1 : st (List.replicate k 1) = (-(k : ℤ), 0) := by
      have := st_down k []
      simpa [st] using this
    rw [id_iff hx, st_up, h1, Prod.ext_iff]
    simp only [mul_zero, and_true]
    omega
  refine Set.infinite_range_of_injective (f := fun j : ℕ =>
    Language.leftQuotient ({w | IsIdentity (mat x) w} : Language (Fin 4))
      (List.replicate j 0)) ?_ (hfin.subset ?_)
  · intro j k hjk
    have h2 : List.replicate k 1 ∈ Language.leftQuotient
        ({w | IsIdentity (mat x) w} : Language (Fin 4)) (List.replicate k 0) := (key k k).2 rfl
    have h3 : List.replicate k 1 ∈ Language.leftQuotient
        ({w | IsIdentity (mat x) w} : Language (Fin 4)) (List.replicate j 0) := by
      have e := hjk
      simp only at e
      rw [e]; exact h2
    exact (key j k).1 h3
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩

lemma exists_transcendental : ∃ x : ℂˣ, Transcendental ℤ (x : ℂ) := by
  have h := transcendental_liouvilleNumber (le_refl 2)
  have h2 : Transcendental ℤ (algebraMap ℝ ℂ (liouvilleNumber 2)) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).2 (by exact_mod_cast h)
  refine ⟨Units.mk0 _ (fun h0 => h2 ?_), h2⟩
  rw [h0]
  exact isAlgebraic_zero

end example4

end OMA.P_mo_438546_c2

open OMA.S_mo_438546_c2 OMA.P_mo_438546_c2

theorem OMA.solution : type_of% @OMA.S_mo_438546_c2.main := by
  refine ⟨fun n d M => ⟨fun w => ⟨gen_primes _ w le_rfl, gen_id fun w hw => hw.1⟩,
    fun F hF h z hz => prime_mem hF (h z hz.1) hz⟩, ?_⟩
  · obtain ⟨x, hx⟩ := exists_transcendental
    refine ⟨mat x, fun hfin => ?_, not_generated hx, not_regular hx⟩
    obtain ⟨w, hw, hn⟩ := not_generated hx _ hfin fun w hw => hw.1
    exact hn (to_generated (gen_primes _ w le_rfl hw))
