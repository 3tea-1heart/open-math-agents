import OMAStatements.S_mo_442763

namespace OMA.P_mo_442763

noncomputable section

open OMA.S_mo_442763

lemma mat_ext {m n : Mat} (hl : m.lo = n.lo) (hh : m.hi = n.hi) : m = n := by
  cases m; cases n; congr

lemma det_act (t : ℂˣ) (u : ℂ) (m : Mat) : det (act t u m) = (t : ℂ) ^ 2 * det m := by
  simp only [det, act]
  ring

lemma det_slice (i : Bool) (x : Bool → ℂ) (h : x i ≠ 0) (w : ℂˣ) :
    det (slice i x h w) = w := by
  cases i <;> simp [slice, det, h]

lemma row_nonzero (m : Mat) : ∃ i : Bool, m.lo i ≠ 0 := by
  by_contra! h
  exact m.nz (by simp [h])

lemma eq_slice (m : Mat) (i : Bool) (x : Bool → ℂ) (hx : x i ≠ 0) (w : ℂˣ) (hl : m.lo = x)
    (hd : det m = w) (hh : m.hi i = 0) : m = slice i x hx w := by
  subst hl
  refine mat_ext rfl (funext fun j => ?_)
  cases i <;> cases j <;> simp [slice, det, hh, ← hd, hx]

lemma normalize_unique (m : Mat) (i : Bool) (h : m.lo i ≠ 0) :
    ∃! g : ℂˣ × ℂ, act g.1 g.2 m = chartSection i (chartPoint i m h) := by
  refine ⟨((Units.mk0 (m.lo i) h)⁻¹, -m.hi i / m.lo i), eq_slice _ _ _ _ _ ?_ ?_ (by simp [act, h]),
    fun g hg => ?_⟩
  · ext j; cases i <;> cases j <;> simp [act, chartPoint, h, div_eq_inv_mul]
  · simp [det_act, chartPoint, div_eq_inv_mul, inv_pow]
  · have h1 := congrArg (fun z => z.lo i) hg
    have h2 := congrArg (fun z => z.hi i) hg
    simp [act, chartSection, slice] at h1 h2
    ext
    · exact eq_inv_of_mul_eq_one_left h1
    · rw [eq_div_iff h]
      linear_combination h2

lemma reg_coord (k : Fin 5) : coords k ∈ coordRing :=
  Algebra.subset_adjoin (Set.mem_range_self k)

lemma reg_lo (i : Bool) : (fun m : Mat => m.lo i) ∈ coordRing := by
  cases i
  exacts [reg_coord 0, reg_coord 1]

def minor (i j : Bool) : HInv :=
  ⟨fun m => m.lo i * m.lo j * (det m)⁻¹,
    coordRing.mul_mem (coordRing.mul_mem (reg_lo i) (reg_lo j)) (reg_coord 4),
    fun t _ u m => by
      simp only [det_act]
      simp only [act]
      field_simp⟩

def precomp {A B : Type} (s : B → A) : (A → ℂ) →ₐ[ℂ] (B → ℂ) :=
  AlgHom.pi fun b => Pi.evalAlgHom ℂ _ (s b)

lemma chart_coord_mem (k : Fin 3) : chartCoords k ∈ Chart :=
  Algebra.subset_adjoin (Set.mem_range_self k)

lemma chart_pull_coord (i : Bool) (k : Fin 5) :
    coords k ∘ chartSection i ∈ Chart := by
  rw [show coords k ∘ chartSection i =
      (bif i then ![chartCoords 0, 1, chartCoords 1, 0, chartCoords 2]
      else ![1, chartCoords 0, 0, -chartCoords 1, chartCoords 2]) k by
    funext z
    cases i <;> fin_cases k <;> simp [coords, chartCoords, chartSection, slice, det]]
  cases i <;> fin_cases k <;> simp [chart_coord_mem, one_mem, zero_mem]

def chartRes (i : Bool) : HInv →ₐ[ℂ] Chart :=
  ((precomp (chartSection i)).comp HInv.val).codRestrict Chart fun f =>
    Algebra.adjoin_le (S := Chart.comap (precomp (chartSection i)))
      (Set.range_subset_iff.2 (chart_pull_coord i)) f.2.1

lemma chartRes_minor (i j : Bool) (z : ChartPoint) :
    (chartRes i (minor i j) : ChartPoint → ℂ) z = (if j = i then 1 else z.1) * (z.2 : ℂ)⁻¹ := by
  change (if i = i then 1 else z.1) * (if j = i then 1 else z.1) * (det (chartSection i z))⁻¹ = _
  rw [if_pos rfl, one_mul, chartSection, det_slice]

lemma chart_fraction (i : Bool) (x : Chart) :
    ∃ n : ℕ, ∃ a : HInv, x * chartRes i (minor i i) ^ n = chartRes i a := by
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine ⟨1, ![minor i (!i), 1, minor i i ^ 2] k, ?_⟩
      ext z
      fin_cases k <;> simp [chartRes_minor, chartCoords, sq]
  | algebraMap c =>
      exact ⟨0, algebraMap ℂ HInv c, by rw [pow_zero, mul_one, AlgHom.commutes]; rfl⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨n, a, ha⟩ := ihx
      obtain ⟨k, b, hb⟩ := ihy
      refine ⟨n + k, a * minor i i ^ k + b * minor i i ^ n, ?_⟩
      change ((⟨x,hx⟩ : Chart) + ⟨y,hy⟩) * _ = _
      simp only [pow_add, map_add, map_mul, map_pow, ← ha, ← hb]
      ring
  | mul x y hx hy ihx ihy =>
      obtain ⟨n, a, ha⟩ := ihx
      obtain ⟨k, b, hb⟩ := ihy
      refine ⟨n + k, a * b, ?_⟩
      change ((⟨x,hx⟩ : Chart) * ⟨y,hy⟩) * _ = _
      simp only [pow_add, map_mul, ← ha, ← hb]
      ring

lemma chart_localization (i : Bool) :
    (Submonoid.powers (minor i i)).IsLocalizationMap (chartRes i) := by
  have u : IsUnit (chartRes i (minor i i)) :=
    .of_mul_eq_one ⟨chartCoords 1, chart_coord_mem 1⟩ (by
      ext z
      change _ * (z.2 : ℂ) = 1
      simp [chartRes_minor])
  refine ⟨?_, fun x => ?_, fun {f g} he => ⟨⟨_, 1, pow_one _⟩, Subtype.ext (funext fun m => ?_)⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa only [map_pow] using u.pow n
  · obtain ⟨n, a, ha⟩ := chart_fraction i x
    exact ⟨(a, ⟨_, n, rfl⟩), by simpa only [map_pow] using ha⟩
  · change _ * f.1 m = _ * g.1 m
    by_cases hm : m.lo i = 0
    · simp [minor, hm]
    · obtain ⟨t, ht, -⟩ := normalize_unique m i hm
      rw [← f.2.2 _ (Set.mem_univ t.1) t.2 m, ← g.2.2 _ (Set.mem_univ t.1) t.2 m, ht]
      exact congrArg _ (congrFun (congrArg Subtype.val he) _)

lemma open_quotient : OpenHomogeneousQuotient :=
  ⟨row_nonzero, fun i => ⟨minor i i, chartRes i, fun _ => by rw [sq]; rfl, fun _ _ => rfl,
    chart_localization i, fun m => normalize_unique m i⟩⟩

open MvPolynomial

abbrev RowPoly := MvPolynomial Bool ℂ

lemma clear_slice (i : Bool) (f : Mat → ℂ) (hf : f ∈ coordRing) :
    ∃ (n : ℕ) (p : RowPoly), ∀ (x : Bool → ℂ) (h : x i ≠ 0),
      x i ^ n * f (slice i x h 1) = eval x p := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      refine ⟨1, ![X i * X false, X i * X true, if i then 1 else 0, if i then 0 else -1, X i] k,
        fun x h => ?_⟩
      cases i <;> fin_cases k <;> simp [coords, det, slice, div_eq_mul_inv, h, mul_comm]
  | algebraMap c => exact ⟨0, C c, fun _ _ => by simp⟩
  | add f g _ _ ihf ihg =>
      obtain ⟨n, p, hp⟩ := ihf
      obtain ⟨k, q, hq⟩ := ihg
      refine ⟨n + k, p * X i ^ k + q * X i ^ n, fun x h => ?_⟩
      simp only [Pi.add_apply, pow_add, map_add, map_mul, map_pow, eval_X, ← hp x h, ← hq x h]
      ring
  | mul f g _ _ ihf ihg =>
      obtain ⟨n, p, hp⟩ := ihf
      obtain ⟨k, q, hq⟩ := ihg
      refine ⟨n + k, p * q, fun x h => ?_⟩
      simp only [Pi.mul_apply, pow_add, map_mul, ← hp x h, ← hq x h]
      ring

lemma clear_inv (i : Bool) (f : UInv) :
    ∃ (n : ℕ) (p : RowPoly), ∀ m : Mat, det m = 1 → m.lo i ≠ 0 →
      m.lo i ^ n * (f : Mat → ℂ) m = eval m.lo p := by
  obtain ⟨n, p, hp⟩ := clear_slice i f f.2.1
  refine ⟨n, p, fun m hd hi => ?_⟩
  have e : act 1 (-m.hi i / m.lo i) m = slice i m.lo hi 1 :=
    eq_slice _ _ _ _ _ (by ext; simp [act]) (by simp [det_act, hd]) (by simp [act, hi])
  rw [← f.2.2 1 rfl (-m.hi i / m.lo i), e]
  exact hp _ hi

lemma row_poly_ext {p q : RowPoly}
    (h : ∀ x : Bool → ℂ, x false ≠ 0 → x true ≠ 0 → eval x p = eval x q) : p = q :=
  funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl)
    fun x hx => h x (hx false trivial) (hx true trivial)

lemma exists_extension (f : UInv) :
    ∃ p : RowPoly, ∀ m : Mat, det m = 1 → (f : Mat → ℂ) m = eval m.lo p := by
  obtain ⟨n, p, hp⟩ := clear_inv false f
  obtain ⟨k, q, hq⟩ := clear_inv true f
  have hpq : X true ^ k * p = X false ^ n * q := row_poly_ext fun x hx hy => by
    have hm := det_slice false x hx 1
    have h1 : x false ^ n * _ = eval x p := hp _ hm hx
    have h2 : x true ^ k * _ = eval x q := hq _ hm hy
    simp only [map_mul, map_pow, eval_X, ← h1, ← h2]
    ring
  obtain ⟨r, hr⟩ : X false ^ n ∣ p :=
    (X_prime (i := false)).pow_dvd_of_dvd_mul_left n
      (fun h => Bool.false_ne_true (X_dvd_X.mp (X_prime.dvd_of_dvd_pow h))) ⟨q, hpq⟩
  have hqr : q = X true ^ k * r :=
    mul_left_cancel₀ (pow_ne_zero n (X_ne_zero false)) (by rw [← hpq, hr]; ring)
  refine ⟨r, fun m hm => ?_⟩
  obtain ⟨j, hj⟩ := row_nonzero m
  cases j
  · exact mul_left_cancel₀ (pow_ne_zero n hj) (by simpa [hr] using hp m hm hj)
  · exact mul_left_cancel₀ (pow_ne_zero k hj) (by simpa [hqr] using hq m hm hj)

def ev : RowPoly →ₐ[ℂ] ({m : Mat // det m = 1} → ℂ) :=
  AlgHom.pi fun m => aeval m.1.lo

lemma ev_inj : Function.Injective ev := fun _ _ h =>
  row_poly_ext fun x hx _ => congrFun h ⟨_, det_slice false x hx 1⟩

def extensionHom : UInv →ₐ[ℂ] RowPoly :=
  (AlgEquiv.ofInjective ev ev_inj).symm.toAlgHom.comp <|
    ((precomp Subtype.val).comp UInv.val).codRestrict ev.range fun f =>
      let ⟨p, hp⟩ := exists_extension f
      ev.mem_range.2 ⟨p, funext fun m => (hp _ m.2).symm⟩

lemma ev_extension (f : UInv) (m) : ev (extensionHom f) m = f.1 m.1 :=
  congrFun (congrArg Subtype.val ((AlgEquiv.ofInjective ev ev_inj).apply_symm_apply _)) m

def boundary : UInv →ₐ[ℂ] ℂ :=
  (aeval fun _ => 0).comp extensionHom

lemma neg_preserves_coord (k : Fin 5) : coords k ∘ act (-1 : ℂˣ) 0 ∈ coordRing := by
  rw [show coords k ∘ act (-1 : ℂˣ) 0 = (![-1, -1, -1, -1, 1] : Fin 5 → ℂ) k • coords k by
    funext m; fin_cases k <;> simp [coords, ↓det_act, act]]
  exact coordRing.smul_mem (reg_coord k) _

def pullNeg (f : UInv) : UInv :=
  ⟨(f : Mat → ℂ) ∘ act (-1 : ℂˣ) 0,
    Algebra.adjoin_le (S := coordRing.comap (precomp (act (-1 : ℂˣ) 0)))
      (Set.range_subset_iff.2 neg_preserves_coord) f.2.1,
    fun t ht u m => by
      obtain rfl : t = 1 := ht
      refine (congrArg f.1 (mat_ext ?_ ?_)).trans (f.2.2 1 rfl u _) <;> ext <;> simp [act]
      ring⟩

lemma boundary_fixed (f : UInv) : boundary (pullNeg f) = boundary f := by
  have h : extensionHom (pullNeg f) = aeval (fun i => -X i) (extensionHom f) := ev_inj <| funext fun m => by
    rw [ev_extension]
    refine (ev_extension f ⟨act (-1) 0 m.1, by simp [det_act, m.2]⟩).symm.trans ?_
    change _ = aeval m.1.lo (aeval (fun i => -X i) (extensionHom f))
    rw [comp_aeval_apply]
    simp [ev, act]
  change aeval _ (extensionHom (pullNeg f)) = aeval _ (extensionHom f)
  rw [h, comp_aeval_apply]
  simp

end
end OMA.P_mo_442763

open OMA.P_mo_442763 in
theorem OMA.solution : type_of% @OMA.S_mo_442763.main := by
  exact ⟨open_quotient, -1, boundary, by norm_num [Units.ext_iff],
    fun f => ⟨pullNeg f, fun _ => rfl, boundary_fixed f⟩⟩
