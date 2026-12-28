import OMAReductions.R_mo_327948_R1

-- Proof of Selmer's cubic (3x^3 + 4y^3 + 5z^3 = 0 has no nontrivial rational solution)
-- for mo-327948.R1.H4, via elementary PID + unit-group proof in ℤ[∛6].
-- Credit: @rterzini

namespace OMA_mo_327948_R1_H4

structure Z6 where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace Z6

lemma eq_of_coords {x y : Z6} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

def zero : Z6 := ⟨0, 0, 0⟩
def one : Z6 := ⟨1, 0, 0⟩
def add (x y : Z6) : Z6 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def neg (x : Z6) : Z6 := ⟨-x.a, -x.b, -x.c⟩
def mul (x y : Z6) : Z6 :=
  ⟨x.a * y.a + 6 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 6 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩

instance : Zero Z6 := ⟨zero⟩
instance : One Z6 := ⟨one⟩
instance : Add Z6 := ⟨add⟩
instance : Neg Z6 := ⟨neg⟩
instance : Mul Z6 := ⟨mul⟩
instance : Sub Z6 := ⟨fun x y => add x (neg y)⟩

@[simp] lemma zero_a : (0 : Z6).a = 0 := rfl
@[simp] lemma zero_b : (0 : Z6).b = 0 := rfl
@[simp] lemma zero_c : (0 : Z6).c = 0 := rfl
@[simp] lemma one_a : (1 : Z6).a = 1 := rfl
@[simp] lemma one_b : (1 : Z6).b = 0 := rfl
@[simp] lemma one_c : (1 : Z6).c = 0 := rfl
@[simp] lemma add_a (x y : Z6) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Z6) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : Z6) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : Z6) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Z6) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : Z6) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : Z6) : (x - y).a = x.a - y.a := sub_eq_add_neg _ _
@[simp] lemma sub_b (x y : Z6) : (x - y).b = x.b - y.b := sub_eq_add_neg _ _
@[simp] lemma sub_c (x y : Z6) : (x - y).c = x.c - y.c := sub_eq_add_neg _ _
@[simp] lemma mul_a (x y : Z6) : (x * y).a = x.a * y.a + 6 * (x.b * y.c + x.c * y.b) := rfl
@[simp] lemma mul_b (x y : Z6) : (x * y).b = x.a * y.b + x.b * y.a + 6 * x.c * y.c := rfl
@[simp] lemma mul_c (x y : Z6) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

instance : CommRing Z6 where
  add_assoc x y z := by apply eq_of_coords <;> simp <;> ring
  zero_add x := by apply eq_of_coords <;> simp
  add_zero x := by apply eq_of_coords <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply eq_of_coords <;> simp
  add_comm x y := by apply eq_of_coords <;> simp <;> ring
  mul_assoc x y z := by apply eq_of_coords <;> simp <;> ring
  one_mul x := by apply eq_of_coords <;> simp
  mul_one x := by apply eq_of_coords <;> simp
  left_distrib x y z := by apply eq_of_coords <;> simp <;> ring
  right_distrib x y z := by apply eq_of_coords <;> simp <;> ring
  zero_mul x := by apply eq_of_coords <;> simp
  mul_zero x := by apply eq_of_coords <;> simp
  mul_comm x y := by apply eq_of_coords <;> simp <;> ring
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := rfl
  natCast_succ n := by apply eq_of_coords <;> simp
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply eq_of_coords
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega
    · rfl
    · rfl

@[simp] lemma intCast_a (n : ℤ) : ((n : Z6)).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : ((n : Z6)).b = 0 := rfl
@[simp] lemma intCast_c (n : ℤ) : ((n : Z6)).c = 0 := rfl
@[simp] lemma natCast_a (n : ℕ) : ((n : Z6)).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : ((n : Z6)).b = 0 := rfl
@[simp] lemma natCast_c (n : ℕ) : ((n : Z6)).c = 0 := rfl

lemma smul_a (k : ℤ) (x : Z6) : (k • x).a = k * x.a := by
  rw [zsmul_eq_mul]; simp
lemma smul_b (k : ℤ) (x : Z6) : (k • x).b = k * x.b := by
  rw [zsmul_eq_mul]; simp
lemma smul_c (k : ℤ) (x : Z6) : (k • x).c = k * x.c := by
  rw [zsmul_eq_mul]; simp

def norm (x : Z6) : ℤ :=
  x.a ^ 3 + 6 * x.b ^ 3 + 36 * x.c ^ 3 - 18 * x.a * x.b * x.c

def adj (x : Z6) : Z6 :=
  ⟨x.a ^ 2 - 6 * x.b * x.c, 6 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

lemma mul_adj (x : Z6) : x * adj x = (norm x : Z6) := by
  apply eq_of_coords <;> simp only [mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c, adj, norm] <;> ring

lemma norm_mul (x y : Z6) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]; ring

lemma norm_one : norm 1 = 1 := by decide
lemma norm_intCast (n : ℤ) : norm (n : Z6) = n ^ 3 := by simp [norm]
lemma norm_natCast (n : ℕ) : norm (n : Z6) = (n : ℤ) ^ 3 := by simp [norm]

private lemma norm_eq_zero_aux : ∀ s : ℕ, ∀ x : Z6,
    x.a.natAbs + x.b.natAbs + x.c.natAbs ≤ s → norm x = 0 → x = 0 := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x hs h0
    unfold norm at h0
    by_cases hsum : x.a.natAbs + x.b.natAbs + x.c.natAbs = 0
    · apply eq_of_coords <;> simp <;> omega
    have ha2 : 2 ∣ x.a := by
      have : (2 : ℤ) ∣ x.a ^ 3 := ⟨-(3 * x.b ^ 3 + 18 * x.c ^ 3 - 9 * x.a * x.b * x.c), by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨a', ha'⟩ := ha2
    have hb2 : 2 ∣ x.b := by
      have h1 : 4 * a' ^ 3 + 3 * x.b ^ 3 + 18 * x.c ^ 3 - 18 * a' * x.b * x.c = 0 := by
        rw [ha'] at h0; linarith
      have : (2 : ℤ) ∣ 3 * x.b ^ 3 := ⟨-(2 * a' ^ 3 + 9 * x.c ^ 3 - 9 * a' * x.b * x.c), by linarith⟩
      have h2b3 : (2 : ℤ) ∣ x.b ^ 3 := by
        rcases Int.prime_two.dvd_or_dvd this with h | h
        · omega
        · exact h
      exact Int.prime_two.dvd_of_dvd_pow h2b3
    obtain ⟨b', hb'⟩ := hb2
    have hc2 : 2 ∣ x.c := by
      have h1 : 2 * a' ^ 3 + 12 * b' ^ 3 + 9 * x.c ^ 3 - 18 * a' * b' * x.c = 0 := by
        rw [ha', hb'] at h0; linarith
      have : (2 : ℤ) ∣ 9 * x.c ^ 3 := ⟨-(a' ^ 3 + 6 * b' ^ 3 - 9 * a' * b' * x.c), by linarith⟩
      have h2c3 : (2 : ℤ) ∣ x.c ^ 3 := by
        rcases Int.prime_two.dvd_or_dvd this with h | h
        · omega
        · exact h
      exact Int.prime_two.dvd_of_dvd_pow h2c3
    obtain ⟨c', hc'⟩ := hc2
    have h0' : norm ⟨a', b', c'⟩ = 0 := by
      unfold norm; rw [ha', hb', hc'] at h0; linarith
    have hs' : a'.natAbs + b'.natAbs + c'.natAbs < s := by omega
    have hzero := ih (a'.natAbs + b'.natAbs + c'.natAbs) hs' ⟨a', b', c'⟩ le_rfl h0'
    have ha0 : a' = 0 := congrArg Z6.a hzero
    have hb0 : b' = 0 := congrArg Z6.b hzero
    have hc0 : c' = 0 := congrArg Z6.c hzero
    apply eq_of_coords <;> simp <;> omega

lemma norm_eq_zero_iff (x : Z6) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact norm_eq_zero_aux _ x le_rfl h
  · rintro rfl; simp [norm]

instance : Nontrivial Z6 := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors Z6 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h := congrArg norm hxy
    rw [norm_mul, (norm_eq_zero_iff 0).2 rfl, mul_eq_zero] at h
    rcases h with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).1 hx)
    · exact Or.inr ((norm_eq_zero_iff y).1 hy)

instance : IsDomain Z6 := NoZeroDivisors.to_isDomain Z6

lemma isUnit_iff_norm_natAbs_eq_one (x : Z6) : IsUnit x ↔ (norm x).natAbs = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h := congrArg (fun t => (norm t).natAbs) huv
    rw [norm_mul, Int.natAbs_mul, norm_one] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    have h1 : norm x = 1 ∨ norm x = -1 := Int.natAbs_eq_iff.1 h
    rcases h1 with h1 | h1
    · refine isUnit_iff_exists_inv.2 ⟨adj x, ?_⟩
      rw [mul_adj, h1]; rfl
    · refine isUnit_iff_exists_inv.2 ⟨-adj x, ?_⟩
      rw [mul_neg, mul_adj, h1]; apply eq_of_coords <;> simp

-- Standard ℤ-basis of Z6
def stdEquiv : Z6 ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x.a, x.b, x.c]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by apply eq_of_coords <;> simp
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' k x := by ext i; fin_cases i <;> simp

noncomputable def stdBasis : Module.Basis (Fin 3) ℤ Z6 :=
  Module.Basis.ofEquivFun stdEquiv

instance : Module.Free ℤ Z6 := Module.Free.of_basis stdBasis
instance : Module.Finite ℤ Z6 := Module.Finite.of_basis stdBasis

lemma card_quot_span (α : Z6) (hα : α ≠ 0) :
    Nat.card (Z6 ⧸ Ideal.span ({α} : Set Z6)) = (norm α).natAbs := by
  let I : Submodule ℤ Z6 := (Ideal.span ({α} : Set Z6)).restrictScalars ℤ
  have hmem : ∀ x : Z6, α * x ∈ I := fun x => Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
  let mulL : Z6 →ₗ[ℤ] Z6 :=
    { toFun := fun x => α * x
      map_add' := fun x y => mul_add α x y
      map_smul' := fun k x => by simp [zsmul_eq_mul, mul_left_comm] }
  let e : Z6 ≃ₗ[ℤ] I :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨α * x, hmem x⟩
        map_add' := fun x y => by ext; simp [mul_add]
        map_smul' := fun k x => by ext; simp [zsmul_eq_mul, mul_left_comm] }
      ⟨fun x y h => mul_left_cancel₀ hα (congrArg Subtype.val h), by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hy
        exact ⟨x, rfl⟩⟩
  have hdet := Submodule.natAbs_det_equiv I e
  have hcomp : I.subtype ∘ₗ e.toLinearMap = mulL := by
    ext x; rfl
  change (LinearMap.det (I.subtype ∘ₗ e.toLinearMap)).natAbs = _ at hdet
  rw [hcomp] at hdet
  have hmat : LinearMap.det mulL = norm α := by
    rw [← LinearMap.det_toMatrix stdBasis]
    rw [Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, mulL, stdBasis, stdEquiv, norm]
    ring
  rw [hmat] at hdet
  exact hdet.symm

lemma finite_quot_of_ne_bot {I : Ideal Z6} (hI : I ≠ ⊥) : Finite (Z6 ⧸ I) := by
  obtain ⟨α, hαI, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hle : Ideal.span ({α} : Set Z6) ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hαI
  have hcard : Nat.card (Z6 ⧸ Ideal.span ({α} : Set Z6)) ≠ 0 := by
    rw [card_quot_span α hα0]
    exact Int.natAbs_ne_zero.2 (mt (norm_eq_zero_iff α).1 hα0)
  haveI : Finite (Z6 ⧸ Ideal.span ({α} : Set Z6)) := Nat.finite_of_card_ne_zero hcard
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

lemma card_quot_pos_of_ne_bot {I : Ideal Z6} (hI : I ≠ ⊥) : 0 < Nat.card (Z6 ⧸ I) := by
  haveI := finite_quot_of_ne_bot hI
  exact Nat.card_pos

lemma card_quot_dvd_of_le {I J : Ideal Z6} (hI : I ≠ ⊥) (hle : I ≤ J) :
    Nat.card (Z6 ⧸ J) ∣ Nat.card (Z6 ⧸ I) := by
  haveI := finite_quot_of_ne_bot hI
  let f : (Z6 ⧸ I) →+ (Z6 ⧸ J) := (Ideal.Quotient.factor hle).toAddMonoidHom
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  rw [← Nat.card_congr e.toEquiv]
  exact AddSubgroup.card_quotient_dvd_card f.ker

lemma eq_of_le_of_card_eq {I J : Ideal Z6} (hI : I ≠ ⊥) (hle : I ≤ J)
    (heq : Nat.card (Z6 ⧸ I) = Nat.card (Z6 ⧸ J)) : I = J := by
  haveI := finite_quot_of_ne_bot hI
  haveI := finite_quot_of_ne_bot (ne_bot_of_le_ne_bot hI hle)
  have hsurj : Function.Surjective (Ideal.Quotient.factor hle) := Ideal.Quotient.factor_surjective hle
  have hinj : Function.Injective (Ideal.Quotient.factor hle) :=
    (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.1 heq).some).2 hsurj
  apply le_antisymm hle
  intro x hx
  have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk I x) = 0 := by
    change Ideal.Quotient.mk J x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have h1 : Ideal.Quotient.mk I x = 0 := hinj (by simpa using h0)
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

-- Pure integer pigeonhole: every nonzero ideal I of index M ≥ 2 contains α ≠ 0 with |norm α| ≤ 36 * M
private lemma exists_cube_floor (K : ℕ) : ∃ n : ℕ, n ^ 3 ≤ K ∧ K < (n + 1) ^ 3 := by
  have hex : ∃ m : ℕ, K < m ^ 3 := ⟨K + 1, lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_self_pow (by decide) _)⟩
  classical
  let m := Nat.find hex
  have hm : K < m ^ 3 := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this] at hm; simp at hm
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hgt
    exact Nat.find_min hex (by omega : m - 1 < m) (by omega)
  · rwa [Nat.sub_add_cancel hmpos]

private lemma exists_six_cube_floor (K : ℕ) : ∃ n : ℕ, 6 * n ^ 3 ≤ K ∧ K < 6 * (n + 1) ^ 3 := by
  have hex : ∃ m : ℕ, K < 6 * m ^ 3 := ⟨K + 1, by have h1 : K < (K + 1) ^ 3 := lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_self_pow (by decide) _); omega⟩
  classical
  let m := Nat.find hex
  have hm : K < 6 * m ^ 3 := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this] at hm; simp at hm
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hgt
    exact Nat.find_min hex (by omega : m - 1 < m) (by omega)
  · rwa [Nat.sub_add_cancel hmpos]

lemma exists_small_mem_ideal {I : Ideal Z6} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ (norm α).natAbs ≤ 36 * Nat.card (Z6 ⧸ I) := by
  set M := Nat.card (Z6 ⧸ I) with hM_def
  have hMpos : 0 < M := card_quot_pos_of_ne_bot hI
  haveI : Finite (Z6 ⧸ I) := finite_quot_of_ne_bot hI
  haveI : Fintype (Z6 ⧸ I) := Fintype.ofFinite _
  obtain ⟨A, hA1, hA2⟩ := exists_cube_floor (6 * M)
  obtain ⟨B, hB1, hB2⟩ := exists_cube_floor M
  obtain ⟨C, hC1, hC2⟩ := exists_six_cube_floor M
  have hprod_gt : M < (A + 1) * (B + 1) * (C + 1) := by
    have h1 : 6 * M ^ 3 < 6 * ((A + 1) * (B + 1) * (C + 1)) ^ 3 := by
      calc 6 * M ^ 3 = (6 * M) * M * M := by ring
        _ < (A + 1) ^ 3 * (B + 1) ^ 3 * (6 * (C + 1) ^ 3) := by
          have hAB : (6 * M) * M < (A + 1) ^ 3 * (B + 1) ^ 3 :=
            Nat.mul_lt_mul_of_lt_of_lt hA2 hB2
          exact Nat.mul_lt_mul_of_lt_of_lt hAB hC2
        _ = 6 * ((A + 1) * (B + 1) * (C + 1)) ^ 3 := by ring
    have h2 : M ^ 3 < ((A + 1) * (B + 1) * (C + 1)) ^ 3 := by omega
    by_contra hle
    have : ((A + 1) * (B + 1) * (C + 1)) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  let box : Finset (Fin (A + 1) × Fin (B + 1) × Fin (C + 1)) := Finset.univ
  have hcard : Fintype.card (Z6 ⧸ I) < box.card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← hM_def, ← mul_assoc]
    exact hprod_gt
  let φ : Fin (A + 1) × Fin (B + 1) × Fin (C + 1) → Z6 ⧸ I :=
    fun p => Ideal.Quotient.mk I ⟨p.1.val, p.2.1.val, p.2.2.val⟩
  obtain ⟨p, _, q, _, hpq, hφ⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := box) (t := Finset.univ) (f := φ)
      (by simpa [Finset.card_univ] using hcard) (fun _ _ => Finset.mem_univ _)
  let α : Z6 := ⟨(p.1.val : ℤ) - q.1.val, (p.2.1.val : ℤ) - q.2.1.val, (p.2.2.val : ℤ) - q.2.2.val⟩
  have hαI : α ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : Ideal.Quotient.mk I α = φ p - φ q := by
      have hsub : α = ⟨p.1.val, p.2.1.val, p.2.2.val⟩ - ⟨q.1.val, q.2.1.val, q.2.2.val⟩ := by
        apply eq_of_coords <;> simp [α]
      rw [hsub, map_sub]
    rw [this, hφ, sub_self]
  have hα0 : α ≠ 0 := by
    intro h0
    apply hpq
    have ha := congrArg Z6.a h0
    have hb := congrArg Z6.b h0
    have hc := congrArg Z6.c h0
    simp only [α, zero_a, zero_b, zero_c, sub_eq_zero, Nat.cast_inj] at ha hb hc
    exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))
  have ha_le : α.a.natAbs ≤ A := by
    have hp1 := p.1.isLt; have hq1 := q.1.isLt; dsimp [α]; omega
  have hb_le : α.b.natAbs ≤ B := by
    have hp2 := p.2.1.isLt; have hq2 := q.2.1.isLt; dsimp [α]; omega
  have hc_le : α.c.natAbs ≤ C := by
    have hp3 := p.2.2.isLt; have hq3 := q.2.2.isLt; dsimp [α]; omega
  have hABC : A * B * C ≤ M := by
    have h1 : 6 * (A * B * C) ^ 3 ≤ 6 * M ^ 3 := by
      calc 6 * (A * B * C) ^ 3 = A ^ 3 * B ^ 3 * (6 * C ^ 3) := by ring
        _ ≤ (6 * M) * M * M := by
          exact Nat.mul_le_mul (Nat.mul_le_mul hA1 hB1) hC1
        _ = 6 * M ^ 3 := by ring
    have h2 : (A * B * C) ^ 3 ≤ M ^ 3 := by omega
    by_contra hgt
    have : M ^ 3 < (A * B * C) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hnorm_le : (norm α).natAbs ≤ 36 * M := by
    have htri : |norm α| ≤ |α.a| ^ 3 + 6 * |α.b| ^ 3 + 36 * |α.c| ^ 3 + 18 * |α.a| * |α.b| * |α.c| := by
      unfold norm
      have h1 := abs_sub (α.a ^ 3 + 6 * α.b ^ 3 + 36 * α.c ^ 3) (18 * α.a * α.b * α.c)
      have h2 := abs_add_le (α.a ^ 3 + 6 * α.b ^ 3) (36 * α.c ^ 3)
      have h3 := abs_add_le (α.a ^ 3) (6 * α.b ^ 3)
      have ha3 : |α.a ^ 3| = |α.a| ^ 3 := abs_pow α.a 3
      have hb3 : |6 * α.b ^ 3| = 6 * |α.b| ^ 3 := by rw [abs_mul, abs_pow]; norm_num
      have hc3 : |36 * α.c ^ 3| = 36 * |α.c| ^ 3 := by rw [abs_mul, abs_pow]; norm_num
      have habc : |18 * α.a * α.b * α.c| = 18 * |α.a| * |α.b| * |α.c| := by
        rw [abs_mul, abs_mul, abs_mul]; norm_num
      linarith
    have hnat : (norm α).natAbs ≤
        α.a.natAbs ^ 3 + 6 * α.b.natAbs ^ 3 + 36 * α.c.natAbs ^ 3 +
        18 * α.a.natAbs * α.b.natAbs * α.c.natAbs := by
      zify; simpa [abs_of_nonneg] using htri
    have ha3 : α.a.natAbs ^ 3 ≤ 6 * M := le_trans (Nat.pow_le_pow_left ha_le 3) hA1
    have hb3 : 6 * α.b.natAbs ^ 3 ≤ 6 * M :=
      Nat.mul_le_mul_left 6 (le_trans (Nat.pow_le_pow_left hb_le 3) hB1)
    have hc3 : 36 * α.c.natAbs ^ 3 ≤ 6 * M := by
      have : 6 * α.c.natAbs ^ 3 ≤ M := le_trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hc_le 3)) hC1
      omega
    have habc : α.a.natAbs * α.b.natAbs * α.c.natAbs ≤ M :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul ha_le hb_le) hc_le) hABC
    have h18 : 18 * α.a.natAbs * α.b.natAbs * α.c.natAbs ≤ 18 * M := by
      calc 18 * α.a.natAbs * α.b.natAbs * α.c.natAbs
          = 18 * (α.a.natAbs * α.b.natAbs * α.c.natAbs) := by ring
        _ ≤ 18 * M := Nat.mul_le_mul_left 18 habc
    omega
  exact ⟨α, hαI, hα0, hnorm_le⟩

-- Maximality criteria for principal ideals in Z6
lemma card_quot_top : Nat.card (Z6 ⧸ (⊤ : Ideal Z6)) = 1 := by
  haveI : Subsingleton (Z6 ⧸ (⊤ : Ideal Z6)) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0⟩⟩

private lemma charP_of_prime_eq_zero {R : Type*} [Ring R] [Nontrivial R] {p : ℕ}
    (hp : p.Prime) (h0 : (p : R) = 0) : CharP R p := by
  refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => by rw [hk, Nat.cast_mul, h0, zero_mul]⟩⟩
  by_contra hndvd
  have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.2 hndvd
  have h1 : (1 : R) = 0 := by
    have hbez := Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one] at hbez
    have hcast := congrArg (Int.cast (R := R)) hbez
    simp only [Int.cast_one, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, h0, hn, zero_mul, add_zero] at hcast
    exact hcast
  exact one_ne_zero h1

lemma isMaximal_span_of_norm_prime {π : Z6} {p : ℕ} (hp : p.Prime)
    (hn : (norm π).natAbs = p) : (Ideal.span ({π} : Set Z6)).IsMaximal := by
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, (norm_eq_zero_iff 0).2 rfl] at hn; exact hp.ne_zero hn.symm
  have hI0 : Ideal.span ({π} : Set Z6) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hπ0
  have hcard : Nat.card (Z6 ⧸ Ideal.span ({π} : Set Z6)) = p := by
    rw [card_quot_span π hπ0, hn]
  refine ⟨⟨?_, ?_⟩⟩
  · intro htop
    have : Nat.card (Z6 ⧸ Ideal.span ({π} : Set Z6)) = 1 := by
      rw [htop]
      exact card_quot_top
    have := hp.one_lt; omega
  · intro J hlt
    have hdvd : Nat.card (Z6 ⧸ J) ∣ p := by
      rw [← hcard]; exact card_quot_dvd_of_le hI0 hlt.le
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | hp'
    · exact eq_of_le_of_card_eq (ne_bot_of_le_ne_bot hI0 hlt.le) le_top (by
        rw [h1]
        symm
        exact card_quot_top)
    · exact False.elim (hlt.ne (eq_of_le_of_card_eq hI0 hlt.le (by omega)))

lemma isMaximal_span_of_norm_prime_sq {q : Z6} {p : ℕ} (hp : p.Prime)
    (hn : (norm q).natAbs = p ^ 2)
    (hno : ∀ r : ZMod p, r ^ 3 = 6 → (q.a : ZMod p) + (q.b : ZMod p) * r + (q.c : ZMod p) * r ^ 2 ≠ 0) :
    (Ideal.span ({q} : Set Z6)).IsMaximal := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hq0 : q ≠ 0 := by
    intro h; rw [h, (norm_eq_zero_iff 0).2 rfl] at hn
    simp at hn; exact hp.ne_zero (eq_zero_of_pow_eq_zero hn.symm)
  have hI0 : Ideal.span ({q} : Set Z6) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hq0
  have hcard : Nat.card (Z6 ⧸ Ideal.span ({q} : Set Z6)) = p ^ 2 := by
    rw [card_quot_span q hq0, hn]
  refine ⟨⟨?_, ?_⟩⟩
  · intro htop
    have : Nat.card (Z6 ⧸ Ideal.span ({q} : Set Z6)) = 1 := by
      rw [htop]; exact card_quot_top
    have := hp.two_le; nlinarith
  · intro J hlt
    have hJ0 : J ≠ ⊥ := ne_bot_of_le_ne_bot hI0 hlt.le
    haveI : Finite (Z6 ⧸ J) := finite_quot_of_ne_bot hJ0
    haveI : Fintype (Z6 ⧸ J) := Fintype.ofFinite _
    have hdvd : Nat.card (Z6 ⧸ J) ∣ p ^ 2 := by
      rw [← hcard]; exact card_quot_dvd_of_le hI0 hlt.le
    rcases (Nat.dvd_prime_pow hp).1 hdvd with ⟨k, hk2, hcardJ⟩
    have hk_ne2 : k ≠ 2 := by
      intro h2; subst h2
      exact hlt.ne (eq_of_le_of_card_eq hI0 hlt.le (by rw [hcard, hcardJ]))
    by_cases hk0 : k = 0
    · subst hk0
      exact eq_of_le_of_card_eq hJ0 le_top (by
        rw [hcardJ, pow_zero]
        symm
        exact card_quot_top)
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hcardJ
      have hJtop : J ≠ ⊤ := by
        intro htop
        have : Nat.card (Z6 ⧸ J) = 1 := by
          rw [htop]; exact card_quot_top
        have := hp.one_lt; omega
      haveI : Nontrivial (Z6 ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
      have hp0 : (p : Z6 ⧸ J) = 0 := by
        have hord := addOrderOf_dvd_natCard (1 : Z6 ⧸ J)
        rw [hcardJ] at hord
        obtain ⟨k, hk⟩ := hord
        have hsmul : p • (1 : Z6 ⧸ J) = 0 := by
          rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
        simpa [nsmul_eq_mul] using hsmul
      haveI : CharP (Z6 ⧸ J) p := charP_of_prime_eq_zero hp hp0
      let f : ZMod p →+* Z6 ⧸ J := ZMod.castHom dvd_rfl (Z6 ⧸ J)
      have hbij : Function.Bijective f := by
        have hinj : Function.Injective f := f.injective
        have heq : Nonempty (ZMod p ≃ Z6 ⧸ J) := Finite.card_eq.1 (by rw [Nat.card_zmod, hcardJ])
        refine ⟨hinj, (Finite.injective_iff_surjective_of_equiv heq.some).1 hinj⟩
      let e : ZMod p ≃+* Z6 ⧸ J := RingEquiv.ofBijective f hbij
      let r : ZMod p := e.symm (Ideal.Quotient.mk J ⟨0, 1, 0⟩)
      have hr_eq : e r = Ideal.Quotient.mk J ⟨0, 1, 0⟩ := e.apply_symm_apply _
      have hr3 : r ^ 3 = 6 := by
        apply e.injective
        rw [map_pow, hr_eq, ← map_pow, map_ofNat]
        have hth3 : (⟨0, 1, 0⟩ : Z6) ^ 3 = (6 : Z6) := by decide
        rw [hth3, map_ofNat]
      have hq_eq : q = (q.a : Z6) + (q.b : Z6) * ⟨0, 1, 0⟩ + (q.c : Z6) * ⟨0, 1, 0⟩ ^ 2 := by
        apply eq_of_coords <;> simp [pow_two]
      have hqr0 : (q.a : ZMod p) + (q.b : ZMod p) * r + (q.c : ZMod p) * r ^ 2 = 0 := by
        apply e.injective
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_intCast, map_intCast, map_intCast,
          hr_eq, map_zero]
        have hmk : Ideal.Quotient.mk J q = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hlt.le (Ideal.subset_span rfl))
        conv_rhs => rw [← hmk, hq_eq]
        simp only [map_add, map_mul, map_pow, map_intCast]
      exact False.elim (hno r hr3 hqr0)

lemma isMaximal_span_inert {p : ℕ} (hp : p.Prime)
    (hno : ∀ r : ZMod p, r ^ 3 ≠ 6) :
    (Ideal.span ({(p : Z6)} : Set Z6)).IsMaximal := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : Z6) ≠ 0 := by
    intro h; have := congrArg Z6.a h; simp at this; exact hp.ne_zero this
  have hI0 : Ideal.span ({(p : Z6)} : Set Z6) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hp0
  have hcard : Nat.card (Z6 ⧸ Ideal.span ({(p : Z6)} : Set Z6)) = p ^ 3 := by
    rw [card_quot_span (p : Z6) hp0, norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
  refine ⟨⟨?_, ?_⟩⟩
  · intro htop
    have : Nat.card (Z6 ⧸ Ideal.span ({(p : Z6)} : Set Z6)) = 1 := by
      rw [htop]; exact card_quot_top
    have := hp.two_le; nlinarith [pow_le_pow_left' hp.two_le 3]
  · intro J hlt
    have hJ0 : J ≠ ⊥ := ne_bot_of_le_ne_bot hI0 hlt.le
    haveI : Finite (Z6 ⧸ J) := finite_quot_of_ne_bot hJ0
    haveI : Fintype (Z6 ⧸ J) := Fintype.ofFinite _
    have hdvd : Nat.card (Z6 ⧸ J) ∣ p ^ 3 := by
      rw [← hcard]; exact card_quot_dvd_of_le hI0 hlt.le
    rcases (Nat.dvd_prime_pow hp).1 hdvd with ⟨k, hk3, hcardJ⟩
    have hk_ne3 : k ≠ 3 := by
      intro h3; subst h3
      exact hlt.ne (eq_of_le_of_card_eq hI0 hlt.le (by rw [hcard, hcardJ]))
    by_cases hk0 : k = 0
    · subst hk0
      exact eq_of_le_of_card_eq hJ0 le_top (by
        rw [hcardJ, pow_zero]
        symm
        exact card_quot_top)
    · exfalso
      have hk_le2 : k ≤ 2 := by omega
      have hJtop : J ≠ ⊤ := by
        intro htop
        have : Nat.card (Z6 ⧸ J) = 1 := by
          rw [htop]; exact card_quot_top
        have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk0
        omega
      haveI : Nontrivial (Z6 ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
      have hpJ : ((p : ℕ) : Z6 ⧸ J) = 0 := by
        change Ideal.Quotient.mk J (p : Z6) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hlt.le (Ideal.subset_span rfl))
      haveI : CharP (Z6 ⧸ J) p := charP_of_prime_eq_zero hp hpJ
      letI : Algebra (ZMod p) (Z6 ⧸ J) := (ZMod.castHom dvd_rfl (Z6 ⧸ J)).toAlgebra
      have hinj : Function.Injective (algebraMap (ZMod p) (Z6 ⧸ J)) :=
        RingHom.injective _
      have hdim : Module.finrank (ZMod p) (Z6 ⧸ J) ≤ 2 := by
        have hfc := Module.card_eq_pow_finrank (K := ZMod p) (V := Z6 ⧸ J)
        rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardJ] at hfc
        have := Nat.pow_right_injective hp.two_le hfc.symm
        omega
      let α : Z6 ⧸ J := Ideal.Quotient.mk J ⟨0, 1, 0⟩
      have hα3 : α ^ 3 = algebraMap (ZMod p) (Z6 ⧸ J) 6 := by
        have hth3 : (⟨0, 1, 0⟩ : Z6) ^ 3 = (6 : Z6) := by decide
        rw [map_ofNat]
        change (Ideal.Quotient.mk J ⟨0, 1, 0⟩) ^ 3 = (6 : Z6 ⧸ J)
        rw [← map_pow, hth3, map_ofNat]
      have hnotlin : ¬ LinearIndependent (ZMod p) (![1, α, α ^ 2] : Fin 3 → Z6 ⧸ J) := by
        intro hli
        have h3 := hli.fintype_card_le_finrank
        rw [Fintype.card_fin] at h3
        omega
      rw [Fintype.linearIndependent_iff] at hnotlin
      push_neg at hnotlin
      obtain ⟨g, hsum, i0, hi0⟩ := hnotlin
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one] at hsum
      set c0 := g 0; set c1 := g 1; set c2 := g 2
      by_cases hc2 : c2 = 0
      · rw [hc2, map_zero, zero_mul, add_zero] at hsum
        by_cases hc1 : c1 = 0
        · rw [hc1, map_zero, zero_mul, add_zero] at hsum
          have hc0 : c0 = 0 := hinj (by simpa using hsum)
          fin_cases i0
          · exact hi0 hc0
          · exact hi0 hc1
          · exact hi0 hc2
        · have hα_eq : α = algebraMap (ZMod p) (Z6 ⧸ J) (-c0 / c1) := by
            have h1 : algebraMap (ZMod p) (Z6 ⧸ J) c1 * α =
                algebraMap (ZMod p) (Z6 ⧸ J) (-c0) := by
              rw [map_neg]; exact eq_neg_of_add_eq_zero_right hsum
            have h2 := congrArg (fun t => algebraMap (ZMod p) (Z6 ⧸ J) c1⁻¹ * t) h1
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul] at h2
            rw [div_eq_inv_mul]; exact h2
          have h6 : (-c0 / c1) ^ 3 = 6 := by
            apply hinj; rw [map_pow, ← hα_eq, hα3]
          exact hno (-c0 / c1) h6
      · let b := c1 / c2
        let d := c0 / c2
        have hquad : α ^ 2 = -(algebraMap (ZMod p) (Z6 ⧸ J) b * α +
            algebraMap (ZMod p) (Z6 ⧸ J) d) := by
          have h1 : algebraMap (ZMod p) (Z6 ⧸ J) c2 * α ^ 2 =
              -(algebraMap (ZMod p) (Z6 ⧸ J) c1 * α + algebraMap (ZMod p) (Z6 ⧸ J) c0) :=
            eq_neg_of_add_eq_zero_left (by linear_combination hsum)
          have h2 := congrArg (fun t => algebraMap (ZMod p) (Z6 ⧸ J) c2⁻¹ * t) h1
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2, map_one, one_mul,
            mul_neg, mul_add] at h2
          rw [h2]; simp only [b, d, div_eq_inv_mul, map_mul, mul_assoc]
        have hlin : algebraMap (ZMod p) (Z6 ⧸ J) (b ^ 2 - d) * α +
            algebraMap (ZMod p) (Z6 ⧸ J) (b * d - 6) = 0 := by
          have h3 : α ^ 3 = α * α ^ 2 := by ring
          rw [h3, hquad] at hα3
          have h4 : α * -(algebraMap (ZMod p) (Z6 ⧸ J) b * α + algebraMap (ZMod p) (Z6 ⧸ J) d) =
              -(algebraMap (ZMod p) (Z6 ⧸ J) b * α ^ 2) - algebraMap (ZMod p) (Z6 ⧸ J) d * α := by
            ring
          rw [h4, hquad] at hα3
          simp only [map_sub, map_pow, map_mul]
          linear_combination hα3
        by_cases hbd : b ^ 2 - d = 0
        · rw [hbd, map_zero, zero_mul, zero_add] at hlin
          have hbd6 : b * d - 6 = 0 := hinj (by simpa using hlin)
          have hd_eq : d = b ^ 2 := by linear_combination -hbd
          have hb3 : b ^ 3 = 6 := by rw [hd_eq] at hbd6; linear_combination hbd6
          exact hno b hb3
        · have hα_eq : α = algebraMap (ZMod p) (Z6 ⧸ J) (-(b * d - 6) / (b ^ 2 - d)) := by
            have h1 : algebraMap (ZMod p) (Z6 ⧸ J) (b ^ 2 - d) * α =
                algebraMap (ZMod p) (Z6 ⧸ J) (-(b * d - 6)) := by
              rw [map_neg]; exact eq_neg_of_add_eq_zero_left hlin
            have h2 := congrArg (fun t => algebraMap (ZMod p) (Z6 ⧸ J) (b ^ 2 - d)⁻¹ * t) h1
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hbd, map_one, one_mul] at h2
            rw [div_eq_inv_mul]; exact h2
          have h6 : (-(b * d - 6) / (b ^ 2 - d)) ^ 3 = 6 := by
            apply hinj; rw [map_pow, ← hα_eq, hα3]
          exact hno _ h6

-- Explicit prime factorizations of all primes p ≤ 36 in Z6
def eps : Z6 := ⟨1, -6, 3⟩
def epsInv : Z6 := ⟨109, 60, 33⟩
def pi2 : Z6 := ⟨-2, 1, 0⟩
def pi3 : Z6 := ⟨-3, -2, -1⟩
def pi5 : Z6 := ⟨-1, 1, 0⟩
def q5 : Z6 := ⟨1, 1, 1⟩

lemma eps_mul_inv : eps * epsInv = 1 := by decide
lemma isUnit_eps : IsUnit eps := isUnit_iff_exists_inv.2 ⟨epsInv, eps_mul_inv⟩
lemma isUnit_epsInv : IsUnit epsInv := isUnit_iff_exists_inv.2 ⟨eps, by rw [mul_comm, eps_mul_inv]⟩

lemma prime_factor_list (p : ℕ) (hp : p.Prime) (hple : p ≤ 36) :
    ∃ (u : Z6) (L : List Z6), IsUnit u ∧ (p : Z6) = u * L.prod ∧
      ∀ π ∈ L, (Ideal.span ({π} : Set Z6)).IsMaximal ∧ 1 < (norm π).natAbs := by
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    have : p ∈ (List.range 37).filter Nat.Prime := by
      rw [List.mem_filter, List.mem_range]; exact ⟨by omega, decide_eq_true hp⟩
    have hlist : (List.range 37).filter Nat.Prime = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
      decide
    rw [hlist] at this
    simpa using this
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨-epsInv, [pi2, pi2, pi2], isUnit_epsInv.neg, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl | rfl <;>
      exact ⟨isMaximal_span_of_norm_prime (p := 2) (by decide) (by decide), by decide⟩
  · refine ⟨-eps, [pi3, pi3, pi3], isUnit_eps.neg, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl | rfl <;>
      exact ⟨isMaximal_span_of_norm_prime (p := 3) (by decide) (by decide), by decide⟩
  · refine ⟨1, [pi5, q5], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl
    · exact ⟨isMaximal_span_of_norm_prime (p := 5) (by decide) (by decide), by decide⟩
    · exact ⟨isMaximal_span_of_norm_prime_sq (p := 5) (by decide) (by decide) (by decide), by decide⟩
  · refine ⟨epsInv, [⟨-5, 1, 1⟩, ⟨-7, 2, 1⟩, ⟨-1, -1, 0⟩], isUnit_epsInv, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl | rfl <;>
      exact ⟨isMaximal_span_of_norm_prime (p := 7) (by decide) (by decide), by decide⟩
  · refine ⟨1, [⟨-1, -1, 1⟩, ⟨7, 5, 2⟩], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl
    · exact ⟨isMaximal_span_of_norm_prime (p := 11) (by decide) (by decide), by decide⟩
    · exact ⟨isMaximal_span_of_norm_prime_sq (p := 11) (by decide) (by decide) (by decide), by decide⟩
  · refine ⟨1, [(13 : Z6)], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_singleton] at hπ; subst hπ
    exact ⟨isMaximal_span_inert (by decide) (by decide), by decide⟩
  · refine ⟨1, [⟨-1, -3, 2⟩, ⟨37, 21, 11⟩], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl
    · exact ⟨isMaximal_span_of_norm_prime (p := 17) (by decide) (by decide), by decide⟩
    · exact ⟨isMaximal_span_of_norm_prime_sq (p := 17) (by decide) (by decide) (by decide), by decide⟩
  · refine ⟨1, [(19 : Z6)], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_singleton] at hπ; subst hπ
    exact ⟨isMaximal_span_inert (by decide) (by decide), by decide⟩
  · refine ⟨1, [⟨-5, -1, 2⟩, ⟨-37, -19, -11⟩], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl
    · exact ⟨isMaximal_span_of_norm_prime (p := 23) (by decide) (by decide), by decide⟩
    · exact ⟨isMaximal_span_of_norm_prime_sq (p := 23) (by decide) (by decide) (by decide), by decide⟩
  · refine ⟨1, [⟨-5, -2, -1⟩, ⟨-13, 4, 1⟩], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hπ
    rcases hπ with rfl | rfl
    · exact ⟨isMaximal_span_of_norm_prime (p := 29) (by decide) (by decide), by decide⟩
    · exact ⟨isMaximal_span_of_norm_prime_sq (p := 29) (by decide) (by decide) (by decide), by decide⟩
  · refine ⟨1, [(31 : Z6)], isUnit_one, by decide, ?_⟩
    intro π hπ; simp only [List.mem_singleton] at hπ; subst hπ
    exact ⟨isMaximal_span_inert (by decide) (by decide), by decide⟩

private lemma exists_step_factor {I : Ideal Z6} {α : Z6} (L : List Z6) :
    ∀ β ∈ I, β ∉ Ideal.span ({α} : Set Z6) → L.prod * β ∈ Ideal.span ({α} : Set Z6) →
      ∃ π ∈ L, ∃ γ ∈ I, γ ∉ Ideal.span ({α} : Set Z6) ∧ π * γ ∈ Ideal.span ({α} : Set Z6) := by
  induction L with
  | nil =>
    intro β _ hnot hmem
    simp at hmem
    exact False.elim (hnot hmem)
  | cons π rest ih =>
    intro β hβI hnot hmem
    by_cases hrest : rest.prod * β ∈ Ideal.span ({α} : Set Z6)
    · obtain ⟨π', hπ', γ, hγI, hγnot, hγmem⟩ := ih β hβI hnot hrest
      exact ⟨π', List.mem_cons_of_mem π hπ', γ, hγI, hγnot, hγmem⟩
    · refine ⟨π, List.mem_cons_self, rest.prod * β, Ideal.mul_mem_left I _ hβI, hrest, ?_⟩
      simpa [List.prod_cons, mul_assoc] using hmem

-- Every nonzero ideal in Z6 is principal!
lemma isPrincipal_of_ne_bot : ∀ M : ℕ, ∀ I : Ideal Z6, I ≠ ⊥ → Nat.card (Z6 ⧸ I) = M →
    I.IsPrincipal := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ihM =>
    intro I hI hM
    have hMpos : 0 < M := hM ▸ card_quot_pos_of_ne_bot hI
    by_cases hM1 : M = 1
    · have htop : I = ⊤ := eq_of_le_of_card_eq hI le_top (by
        rw [hM, hM1]; symm
        exact card_quot_top)
      rw [htop]; exact ⟨⟨1, by simp⟩⟩
    obtain ⟨α, hαI, hα0, hαle⟩ := exists_small_mem_ideal hI
    rw [hM] at hαle
    -- Inner strong induction on (norm α).natAbs
    suffices hinner : ∀ N : ℕ, ∀ α ∈ I, α ≠ 0 → (norm α).natAbs = N → N ≤ 36 * M → I.IsPrincipal from
      hinner (norm α).natAbs α hαI hα0 rfl hαle
    intro N
    induction N using Nat.strongRecOn with
    | ind N ihN =>
      intro α hαI hα0 hN hNle
      have hspan_le : Ideal.span ({α} : Set Z6) ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hαI
      have hspan0 : Ideal.span ({α} : Set Z6) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα0
      have hcardα : Nat.card (Z6 ⧸ Ideal.span ({α} : Set Z6)) = N := by
        rw [card_quot_span α hα0, hN]
      have hMdvd : M ∣ N := by
        rw [← hM, ← hcardα]; exact card_quot_dvd_of_le hspan0 hspan_le
      set k := N / M with hk_def
      have hkM : M * k = N := Nat.mul_div_cancel' hMdvd
      have hk_le36 : k ≤ 36 := Nat.le_of_mul_le_mul_left (by rw [hkM, mul_comm]; exact hNle) hMpos
      by_cases hk1 : k = 1
      · have hNeqM : N = M := by nlinarith
        have heq : Ideal.span ({α} : Set Z6) = I :=
          eq_of_le_of_card_eq hspan0 hspan_le (by rw [hcardα, hM, hNeqM])
        exact ⟨⟨α, heq.symm⟩⟩
      have hNpos : 0 < N := by
        rw [← hN]; exact Int.natAbs_pos.2 (mt (norm_eq_zero_iff α).1 hα0)
      have hk2 : 2 ≤ k := by
        have hk0 : k ≠ 0 := fun h => by rw [h, mul_zero] at hkM; omega
        rcases k with _ | _ | k'
        · exact absurd rfl hk0
        · exact absurd rfl hk1
        · exact Nat.le_add_left 2 k'
      set p := k.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hple : p ≤ 36 := le_trans (Nat.le_of_dvd (by omega) hpk) hk_le36
      -- Find β ∈ I \ (α) with p * β ∈ (α) via Cauchy's theorem on ker(Z6/(α) → Z6/I)
      haveI : Finite (Z6 ⧸ Ideal.span ({α} : Set Z6)) := finite_quot_of_ne_bot hspan0
      let f : (Z6 ⧸ Ideal.span ({α} : Set Z6)) →+ (Z6 ⧸ I) :=
        (Ideal.Quotient.factor hspan_le).toAddMonoidHom
      have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hspan_le
      have hcard_ker : Nat.card f.ker = k := by
        have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
          hcardα, hM] at h1
        exact Nat.eq_of_mul_eq_mul_left hMpos (by linarith)
      have hp_dvd_ker : p ∣ Nat.card f.ker := by rw [hcard_ker]; exact hpk
      haveI : Finite f.ker := Subtype.finite
      haveI : Fintype f.ker := Fintype.ofFinite _
      have hp_dvd_ker' : p ∣ Fintype.card f.ker := by rwa [← Nat.card_eq_fintype_card]
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨⟨qβ, hqβ_ker⟩, hord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd_ker'
      obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective qβ
      have hβI : β ∈ I := by
        have : Ideal.Quotient.mk I β = 0 := hqβ_ker
        exact Ideal.Quotient.eq_zero_iff_mem.1 this
      have hβ_not : β ∉ Ideal.span ({α} : Set Z6) := by
        intro hmem
        have hq0 : (⟨Ideal.Quotient.mk (Ideal.span ({α} : Set Z6)) β, hqβ_ker⟩ : f.ker) = 0 := by
          ext; exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
        rw [hq0, addOrderOf_zero] at hord
        exact hp.ne_one hord.symm
      have hpβ : (p : Z6) * β ∈ Ideal.span ({α} : Set Z6) := by
        have h0 : p • (⟨Ideal.Quotient.mk (Ideal.span ({α} : Set Z6)) β, hqβ_ker⟩ : f.ker) = 0 := by
          rw [← hord, addOrderOf_nsmul_eq_zero]
        have h0' : p • Ideal.Quotient.mk (Ideal.span ({α} : Set Z6)) β = 0 := congrArg Subtype.val h0
        rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul] at h0'
        exact Ideal.Quotient.eq_zero_iff_mem.1 h0'
      obtain ⟨u, L, hu, hp_eq, hL⟩ := prime_factor_list p hp hple
      have hLβ : L.prod * β ∈ Ideal.span ({α} : Set Z6) := by
        obtain ⟨u', hu'⟩ := isUnit_iff_exists_inv.1 hu
        have h1 : u' * ((p : Z6) * β) ∈ Ideal.span ({α} : Set Z6) := Ideal.mul_mem_left _ u' hpβ
        rw [hp_eq, ← mul_assoc, ← mul_assoc, mul_comm u' u, hu', one_mul] at h1
        exact h1
      obtain ⟨π, hπL, γ, hγI, hγ_not, hπγ⟩ := exists_step_factor L β hβI hβ_not hLβ
      obtain ⟨hπ_max, hπ_norm_gt1⟩ := hL π hπL
      have hπ_prime : (Ideal.span ({π} : Set Z6)).IsPrime := hπ_max.isPrime
      have hπ_dvd_α : π ∣ α := by
        rw [Ideal.mem_span_singleton] at hπγ
        obtain ⟨δ, hδ⟩ := hπγ
        have hmem : α * δ ∈ Ideal.span ({π} : Set Z6) := by
          rw [← hδ]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        rcases hπ_prime.mem_or_mem hmem with hα_mem | hδ_mem
        · exact Ideal.mem_span_singleton.1 hα_mem
        · exfalso
          obtain ⟨δ', rfl⟩ := Ideal.mem_span_singleton.1 hδ_mem
          have hπ0 : π ≠ 0 := by
            intro h; rw [h, (norm_eq_zero_iff 0).2 rfl] at hπ_norm_gt1; omega
          have hγeq : γ = α * δ' := mul_left_cancel₀ hπ0 (by linear_combination hδ)
          exact hγ_not (Ideal.mem_span_singleton.2 ⟨δ', hγeq⟩)
      obtain ⟨α₁, hα₁⟩ := hπ_dvd_α
      have hα₁0 : α₁ ≠ 0 := fun h => hα0 (by rw [hα₁, h, mul_zero])
      have hN₁_lt : (norm α₁).natAbs < N := by
        have hmul : N = (norm π).natAbs * (norm α₁).natAbs := by
          rw [← hN, hα₁, norm_mul, Int.natAbs_mul]
        have hpos1 : 0 < (norm α₁).natAbs := Int.natAbs_pos.2 (mt (norm_eq_zero_iff α₁).1 hα₁0)
        nlinarith
      -- Split on whether I ⊆ (π) or I + (π) = ⊤
      by_cases hIπ : I ≤ Ideal.span ({π} : Set Z6)
      · -- Case 1: I = π * I' where I' has index M / |norm π| < M
        let I' : Ideal Z6 :=
          { carrier := {x | π * x ∈ I}
            add_mem' := fun hx hy => by simpa [mul_add] using I.add_mem hx hy
            zero_mem' := by simpa using I.zero_mem
            smul_mem' := fun r x hx => by
              change π * (r * x) ∈ I
              rw [mul_left_comm]
              exact I.mul_mem_left r hx }
        have hI_eq : I = Ideal.span ({π} : Set Z6) * I' := by
          apply le_antisymm
          · intro x hx
            obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (hIπ hx)
            have hy : y ∈ I' := hx
            exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy
          · rw [Ideal.mul_le]
            intro r hr y hy
            obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hr
            have hy' : π * y ∈ I := hy
            rw [mul_assoc, mul_comm t y, ← mul_assoc]
            exact Ideal.mul_mem_right t I hy'
        have hI'0 : I' ≠ ⊥ := by
          intro hbot; rw [hbot, Ideal.mul_bot] at hI_eq; exact hI hI_eq
        have hπ0 : π ≠ 0 := fun h => by rw [h, (norm_eq_zero_iff 0).2 rfl] at hπ_norm_gt1; omega
        have hcard_I' : Nat.card (Z6 ⧸ I') < M := by
          -- Map Z6/I' → Z6/I by multiplication by π; its image is (π)/I of size M / |norm π|
          haveI : Finite (Z6 ⧸ I) := finite_quot_of_ne_bot hI
          haveI : Finite (Z6 ⧸ I') := finite_quot_of_ne_bot hI'0
          let g : (Z6 ⧸ I') →+ (Z6 ⧸ I) :=
            QuotientAddGroup.lift I'.toAddSubgroup
              ((Ideal.Quotient.mk I).toAddMonoidHom.comp (AddMonoidHom.mulLeft π))
              (fun x hx => by
                change Ideal.Quotient.mk I (π * x) = 0
                exact Ideal.Quotient.eq_zero_iff_mem.2 hx)
          have hginj : Function.Injective g := by
            rw [injective_iff_map_eq_zero]
            intro qx hqx
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
            change Ideal.Quotient.mk I (π * x) = 0 at hqx
            have hπx : π * x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hqx
            exact Ideal.Quotient.eq_zero_iff_mem.2 (show x ∈ I' from hπx)
          let qf : (Z6 ⧸ I) →+ (Z6 ⧸ Ideal.span ({π} : Set Z6)) :=
            (Ideal.Quotient.factor hIπ).toAddMonoidHom
          have hker : qf.ker = g.range := by
            ext qy
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective qy
            simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
            constructor
            · intro hq
              have hyπ : y ∈ Ideal.span ({π} : Set Z6) := Ideal.Quotient.eq_zero_iff_mem.1 hq
              obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hyπ
              exact ⟨Ideal.Quotient.mk I' x, rfl⟩
            · rintro ⟨qx, hqx⟩
              obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
              have hxy : y - π * x ∈ I := Ideal.Quotient.eq.1 hqx.symm
              have hmem : y ∈ Ideal.span ({π} : Set Z6) := by
                have := hIπ hxy
                have hπx : π * x ∈ Ideal.span ({π} : Set Z6) := Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
                simpa using Submodule.add_mem _ this hπx
              exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
          let e' : (Z6 ⧸ I') ≃ g.range :=
            Equiv.ofBijective (fun x => ⟨g x, x, rfl⟩)
              ⟨fun _ _ h => hginj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
          have hprod := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup qf.ker
          rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qf
              (Ideal.Quotient.factor_surjective hIπ)).toEquiv,
            card_quot_span π hπ0, hker, Nat.card_congr e'.symm, hM] at hprod
          have hpos' : 0 < Nat.card (Z6 ⧸ I') := card_quot_pos_of_ne_bot hI'0
          nlinarith
        obtain ⟨⟨g, hg⟩⟩ := ihM (Nat.card (Z6 ⧸ I')) hcard_I' I' hI'0 rfl
        refine ⟨⟨π * g, ?_⟩⟩
        rw [hI_eq, hg, Ideal.span_singleton_mul_span_singleton]
      · -- Case 2: I + (π) = ⊤, so α₁ ∈ I with strictly smaller norm!
        have hsup : Ideal.span ({π} : Set Z6) ⊔ I = ⊤ :=
          hπ_max.1.2 _ (lt_of_le_of_ne le_sup_left (fun h => hIπ (le_trans le_sup_right h.symm.le)))
        have h1 : (1 : Z6) ∈ Ideal.span ({π} : Set Z6) ⊔ I := hsup.symm ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1
        obtain ⟨x, hxπ, y, hyI, hxy⟩ := h1
        obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 hxπ
        have hα₁I : α₁ ∈ I := by
          have heq : α₁ = v * α + y * α₁ := by
            calc α₁ = 1 * α₁ := (one_mul α₁).symm
              _ = (π * v + y) * α₁ := by rw [hxy]
              _ = v * (π * α₁) + y * α₁ := by ring
              _ = v * α + y * α₁ := by rw [hα₁]
          rw [heq]
          exact I.add_mem (I.mul_mem_left v hαI) (I.mul_mem_right α₁ hyI)
        exact ihN (norm α₁).natAbs hN₁_lt α₁ hα₁I hα₁0 rfl (le_trans hN₁_lt.le hNle)

instance : IsPrincipalIdealRing Z6 where
  principal I := by
    by_cases hI : I = ⊥
    · subst hI; exact ⟨⟨0, by simp⟩⟩
    · exact isPrincipal_of_ne_bot _ I hI rfl

-- Unit group characterization: every unit of Z6 has b % 3 = 0 and c % 3 = 0!
noncomputable def cbrt6 : ℝ := (6 : ℝ) ^ ((1 : ℝ) / 3)

lemma cbrt6_pos : 0 < cbrt6 := Real.rpow_pos_of_pos (by norm_num) _

lemma cbrt6_cube : cbrt6 ^ 3 = 6 := by
  unfold cbrt6
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

lemma cbrt6_bounds : (1817 : ℝ) / 1000 < cbrt6 ∧ cbrt6 < (1818 : ℝ) / 1000 := by
  constructor
  · by_contra h; push_neg at h
    have h3 : cbrt6 ^ 3 ≤ ((1817 : ℝ) / 1000) ^ 3 :=
      pow_le_pow_left₀ cbrt6_pos.le h 3
    rw [cbrt6_cube] at h3; norm_num at h3
  · by_contra h; push_neg at h
    have h3 : ((1818 : ℝ) / 1000) ^ 3 ≤ cbrt6 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    rw [cbrt6_cube] at h3; norm_num at h3

noncomputable def sigma (x : Z6) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * cbrt6 + (x.c : ℝ) * cbrt6 ^ 2

noncomputable def tauSq (x : Z6) : ℝ :=
  ((x.a : ℝ) - (x.b : ℝ) * cbrt6 / 2 - (x.c : ℝ) * cbrt6 ^ 2 / 2) ^ 2 +
  (3 / 4 : ℝ) * ((x.b : ℝ) * cbrt6 - (x.c : ℝ) * cbrt6 ^ 2) ^ 2

lemma sigma_mul (x y : Z6) : sigma (x * y) = sigma x * sigma y := by
  unfold sigma; simp only [mul_a, mul_b, mul_c]; push_cast
  linear_combination (-(x.b : ℝ) * y.c - x.c * y.b - x.c * y.c * cbrt6) * cbrt6_cube

lemma sigma_one : sigma 1 = 1 := by simp [sigma]
lemma sigma_neg (x : Z6) : sigma (-x) = -sigma x := by simp [sigma]; ring

lemma sigma_mul_tauSq (x : Z6) : sigma x * tauSq x = (norm x : ℝ) := by
  unfold sigma tauSq norm; push_cast
  have hc6 : cbrt6 ^ 6 = 36 := by
    calc cbrt6 ^ 6 = (cbrt6 ^ 3) ^ 2 := by ring
      _ = 36 := by rw [cbrt6_cube]; norm_num
  linear_combination (x.b : ℝ) ^ 3 * cbrt6_cube + (x.c : ℝ) ^ 3 * hc6 -
    3 * x.a * x.b * x.c * cbrt6_cube

lemma tauSq_nonneg (x : Z6) : 0 ≤ tauSq x := by unfold tauSq; positivity

lemma sigma_epsInv_gt_one : 1 < sigma epsInv := by
  have ⟨hlo, _⟩ := cbrt6_bounds
  unfold sigma epsInv; norm_num
  nlinarith

lemma sigma_epsInv_lt : sigma epsInv < 328 := by
  have ⟨hlo, hhi⟩ := cbrt6_bounds
  unfold sigma epsInv; norm_num
  nlinarith

lemma sigma_eps_mul_inv : sigma eps * sigma epsInv = 1 := by
  rw [← sigma_mul, eps_mul_inv, sigma_one]

lemma sigma_eps_pos : 0 < sigma eps := by
  have h1 := sigma_eps_mul_inv
  have h2 := sigma_epsInv_gt_one
  nlinarith

private def checkUnitBox : Bool :=
  (List.range 34).all fun cn =>
    let c : ℤ := cn
    let aLo : ℤ := (3 * c * 3301 - 4000) / 3000 - 1
    let aHi : ℤ := (3 * c * 3306 + 4000) / 3000 + 2
    let bLo : ℤ := (3 * c * 3301 - 4000) / 5454 - 1
    let bHi : ℤ := (3 * c * 3306 + 4000) / 5451 + 2
    (List.range (aHi - aLo + 1).toNat).all fun ia =>
      let a : ℤ := aLo + ia
      (List.range (bHi - bLo + 1).toNat).all fun ib =>
        let b : ℤ := bLo + ib
        if 3 * c * 3301 - 4000 ≤ 3000 * a && 3000 * a ≤ 3 * c * 3306 + 4000 &&
           3 * c * 3301 - 4000 ≤ 5454 * b && 5451 * b ≤ 3 * c * 3306 + 4000 &&
           decide ((norm ⟨a, b, c⟩).natAbs = 1) then
          decide ((a = -1 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 109 ∧ b = 60 ∧ c = 33))
        else true

set_option maxRecDepth 10000 in
private lemma checkUnitBox_ok : checkUnitBox = true := by decide +kernel

private lemma unit_in_fundamental_interval {v : Z6} (hv : (norm v).natAbs = 1)
    (h1 : 1 ≤ sigma v) (h2 : sigma v < sigma epsInv) : v = 1 := by
  have ⟨htlo, hthi⟩ := cbrt6_bounds
  set t := cbrt6
  have ht2lo : (3301 : ℝ) / 1000 < t ^ 2 := by nlinarith
  have ht2hi : t ^ 2 < (3306 : ℝ) / 1000 := by nlinarith
  set sv := sigma v with hsv_def
  have hsig_lt : sv < 328 := lt_trans h2 sigma_epsInv_lt
  have htau_le : tauSq v ≤ 1 := by
    have hmul := sigma_mul_tauSq v
    have habs : |(norm v : ℝ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, hv]; simp
    have hle1 : (norm v : ℝ) ≤ 1 := (abs_le.1 habs.le).2
    nlinarith [tauSq_nonneg v]
  set u := (v.a : ℝ) - (v.b : ℝ) * t / 2 - (v.c : ℝ) * t ^ 2 / 2
  set w := (v.b : ℝ) * t - (v.c : ℝ) * t ^ 2
  have huw : u ^ 2 + (3 / 4 : ℝ) * w ^ 2 ≤ 1 := htau_le
  have h3a : (3 * (v.a : ℝ) - sv) ^ 2 ≤ 4 := by
    have : 3 * (v.a : ℝ) - sv = 2 * u := by rw [hsv_def]; unfold sigma u; ring
    rw [this]; nlinarith
  have h3b : (3 * (v.b : ℝ) * t - sv) ^ 2 ≤ 4 := by
    have : 3 * (v.b : ℝ) * t - sv = -u + (3 / 2 : ℝ) * w := by rw [hsv_def]; unfold sigma u w; ring
    rw [this]; nlinarith [sq_nonneg (u + (1 / 2 : ℝ) * w)]
  have h3c : (3 * (v.c : ℝ) * t ^ 2 - sv) ^ 2 ≤ 4 := by
    have : 3 * (v.c : ℝ) * t ^ 2 - sv = -u - (3 / 2 : ℝ) * w := by rw [hsv_def]; unfold sigma u w; ring
    rw [this]; nlinarith [sq_nonneg (u - (1 / 2 : ℝ) * w)]
  have h3a_b : -2 ≤ 3 * (v.a : ℝ) - sv ∧ 3 * (v.a : ℝ) - sv ≤ 2 := by
    constructor <;> nlinarith
  have h3b_b : -2 ≤ 3 * (v.b : ℝ) * t - sv ∧ 3 * (v.b : ℝ) * t - sv ≤ 2 := by
    constructor <;> nlinarith
  have h3c_b : -2 ≤ 3 * (v.c : ℝ) * t ^ 2 - sv ∧ 3 * (v.c : ℝ) * t ^ 2 - sv ≤ 2 := by
    constructor <;> nlinarith
  have hc_ge0 : 0 ≤ v.c := by
    by_contra hlt; push_neg at hlt
    have hcle : (v.c : ℝ) ≤ -1 := by exact_mod_cast (show v.c ≤ -1 by omega)
    nlinarith only [h1, h3c_b.1, hcle, ht2lo]
  have hc_lt34 : v.c < 34 := by
    by_contra hge; push_neg at hge
    have hcge : (34 : ℝ) ≤ (v.c : ℝ) := by exact_mod_cast hge
    nlinarith only [hsig_lt, h3c_b.2, hcge, ht2lo]
  have hc0 : (0 : ℝ) ≤ v.c := by exact_mod_cast hc_ge0
  have ha_lo : 3 * v.c * 3301 - 4000 ≤ 3000 * v.a := by
    have hr : (3 * (v.c : ℝ) * 3301 - 4000) ≤ 3000 * (v.a : ℝ) := by
      nlinarith only [h3a_b.1, h3c_b.2, ht2lo, hc0]
    exact_mod_cast hr
  have ha_hi : 3000 * v.a ≤ 3 * v.c * 3306 + 4000 := by
    have hr : 3000 * (v.a : ℝ) ≤ 3 * (v.c : ℝ) * 3306 + 4000 := by
      nlinarith only [h3a_b.2, h3c_b.1, ht2hi, hc0]
    exact_mod_cast hr
  have hb_ge0 : 0 ≤ v.b := by
    by_contra hlt; push_neg at hlt
    have hble : (v.b : ℝ) ≤ -1 := by exact_mod_cast (show v.b ≤ -1 by omega)
    nlinarith only [h1, h3b_b.1, hble, htlo]
  have hb0 : (0 : ℝ) ≤ v.b := by exact_mod_cast hb_ge0
  have hb_lo : 3 * v.c * 3301 - 4000 ≤ 5454 * v.b := by
    have hr : (3 * (v.c : ℝ) * 3301 - 4000) ≤ 5454 * (v.b : ℝ) := by
      nlinarith only [h3b_b.1, h3c_b.2, ht2lo, hthi, hc0, hb0]
    exact_mod_cast hr
  have hb_hi : 5451 * v.b ≤ 3 * v.c * 3306 + 4000 := by
    have hr : 5451 * (v.b : ℝ) ≤ 3 * (v.c : ℝ) * 3306 + 4000 := by
      nlinarith only [h3b_b.2, h3c_b.1, ht2hi, htlo, hc0, hb0]
    exact_mod_cast hr
  -- Read off the 3 candidates from checkUnitBox_ok
  have hcn : v.c.toNat ∈ List.range 34 := List.mem_range.2 (by omega)
  have h1c := List.all_eq_true.1 checkUnitBox_ok v.c.toNat hcn
  have hce : (v.c.toNat : ℤ) = v.c := Int.toNat_of_nonneg hc_ge0
  dsimp only at h1c
  rw [hce] at h1c
  set aLo : ℤ := (3 * v.c * 3301 - 4000) / 3000 - 1
  set aHi : ℤ := (3 * v.c * 3306 + 4000) / 3000 + 2
  set bLo : ℤ := (3 * v.c * 3301 - 4000) / 5454 - 1
  set bHi : ℤ := (3 * v.c * 3306 + 4000) / 5451 + 2
  have ha_mem : (v.a - aLo).toNat ∈ List.range (aHi - aLo + 1).toNat := by
    rw [List.mem_range]; omega
  have h1a := List.all_eq_true.1 h1c (v.a - aLo).toNat ha_mem
  have hae : aLo + ((v.a - aLo).toNat : ℤ) = v.a := by omega
  rw [hae] at h1a
  have hb_mem : (v.b - bLo).toNat ∈ List.range (bHi - bLo + 1).toNat := by
    rw [List.mem_range]; omega
  have h1b := List.all_eq_true.1 h1a (v.b - bLo).toNat hb_mem
  have hbe : bLo + ((v.b - bLo).toNat : ℤ) = v.b := by omega
  rw [hbe] at h1b
  have hcond : (3 * v.c * 3301 - 4000 ≤ 3000 * v.a && 3000 * v.a ≤ 3 * v.c * 3306 + 4000 &&
      3 * v.c * 3301 - 4000 ≤ 5454 * v.b && 5451 * v.b ≤ 3 * v.c * 3306 + 4000 &&
      decide ((norm ⟨v.a, v.b, v.c⟩).natAbs = 1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ha_lo, ha_hi⟩, hb_lo⟩, hb_hi⟩, hv⟩
  rw [if_pos hcond, decide_eq_true_eq] at h1b
  rcases h1b with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exfalso
    have : v = -1 := by apply eq_of_coords <;> simp [ha, hb, hc]
    rw [hsv_def, this, sigma_neg, sigma_one] at h1; linarith
  · apply eq_of_coords <;> simp [ha, hb, hc]
  · exfalso
    have : v = epsInv := by apply eq_of_coords <;> simp [epsInv, ha, hb, hc]
    rw [hsv_def, this] at h2; linarith

lemma unit_mod3_zero {u : Z6} (hu : IsUnit u) : u.b % 3 = 0 ∧ u.c % 3 = 0 := by
  have hnu : (norm u).natAbs = 1 := (isUnit_iff_norm_natAbs_eq_one u).1 hu
  have hsig_ne : sigma u ≠ 0 := by
    intro h0
    have hmul := sigma_mul_tauSq u
    rw [h0, zero_mul] at hmul
    have hn0 : norm u = 0 := by exact_mod_cast hmul.symm
    rw [hn0] at hnu; simp at hnu
  -- Replace u by u or -u so sigma > 0
  suffices hpos : ∀ w : Z6, (norm w).natAbs = 1 → 0 < sigma w → w.b % 3 = 0 ∧ w.c % 3 = 0 by
    rcases lt_or_gt_of_ne hsig_ne with hneg | hpos'
    · have hnneg : norm (-u) = -norm u := by unfold norm; simp; ring
      have h1 := hpos (-u) (by rw [hnneg, Int.natAbs_neg]; exact hnu)
        (by rw [sigma_neg]; linarith)
      simp only [neg_b, neg_c] at h1; omega
    · exact hpos u hnu hpos'
  intro w hnw hwsig
  -- Scale w by eps^k (k : ℤ) into [1, sigma epsInv)
  have hlog : 0 < Real.log (sigma epsInv) := Real.log_pos sigma_epsInv_gt_one
  let k : ℤ := ⌊Real.log (sigma w) / Real.log (sigma epsInv)⌋
  have hk_le : (k : ℝ) ≤ Real.log (sigma w) / Real.log (sigma epsInv) := Int.floor_le _
  have hk_lt : Real.log (sigma w) / Real.log (sigma epsInv) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let powEps : ℤ → Z6 := fun m => if 0 ≤ m then eps ^ m.toNat else epsInv ^ (-m).toNat
  have hpow_sig : ∀ m : ℤ, sigma (powEps m) = (sigma epsInv) ^ (-m) := by
    intro m
    dsimp only [powEps]
    split_ifs with hm
    · have hσ : ∀ n : ℕ, sigma (eps ^ n) = (sigma eps) ^ n := by
        intro n; induction n with
        | zero => simp [sigma_one]
        | succ n ih => rw [pow_succ, sigma_mul, ih, pow_succ]
      rw [hσ]
      have hinv : sigma eps = (sigma epsInv)⁻¹ := eq_inv_of_mul_eq_one_left sigma_eps_mul_inv
      rw [hinv, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg hm]
    · have hσ : ∀ n : ℕ, sigma (epsInv ^ n) = (sigma epsInv) ^ n := by
        intro n; induction n with
        | zero => simp [sigma_one]
        | succ n ih => rw [pow_succ, sigma_mul, ih, pow_succ]
      rw [hσ, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hpow_norm : ∀ m : ℤ, (norm (powEps m)).natAbs = 1 := by
    intro m; dsimp only [powEps]
    split_ifs
    · have : ∀ n : ℕ, norm (eps ^ n) = 1 := fun n => by
        induction n with | zero => exact norm_one | succ n ih => rw [pow_succ, norm_mul, ih]; decide
      rw [this]; decide
    · have : ∀ n : ℕ, norm (epsInv ^ n) = 1 := fun n => by
        induction n with | zero => exact norm_one | succ n ih => rw [pow_succ, norm_mul, ih]; decide
      rw [this]; decide
  have hpow_inv : ∀ m : ℤ, powEps m * powEps (-m) = 1 := by
    intro m; dsimp only [powEps]
    split_ifs with h1 h2
    · have : m = 0 := by omega
      subst this; simp
    · have hmn : m.toNat = (- -m).toNat := by omega
      rw [← hmn, ← mul_pow, eps_mul_inv, one_pow]
    · have hmn : (-m).toNat = (-m).toNat := rfl
      rw [← mul_pow, mul_comm, eps_mul_inv, one_pow]
    · omega
  let v := w * powEps k
  have hv_norm : (norm v).natAbs = 1 := by
    rw [norm_mul, Int.natAbs_mul, hnw, hpow_norm k, one_mul]
  have hv_sig : sigma v = sigma w * (sigma epsInv) ^ (-k) := by
    rw [sigma_mul, hpow_sig]
  have hv1 : 1 ≤ sigma v := by
    rw [hv_sig]
    have hlog_ge : (k : ℝ) * Real.log (sigma epsInv) ≤ Real.log (sigma w) :=
      (le_div_iff₀ hlog).1 hk_le
    have hpow_le : (sigma epsInv) ^ k ≤ sigma w := by
      rw [← Real.exp_log hwsig, ← Real.rpow_intCast,
        Real.rpow_def_of_pos (lt_trans zero_lt_one sigma_epsInv_gt_one)]
      exact Real.exp_le_exp.2 (by linarith)
    have hpos_p : 0 < (sigma epsInv) ^ k := zpow_pos (lt_trans zero_lt_one sigma_epsInv_gt_one) k
    rw [zpow_neg]
    exact (le_mul_inv_iff₀ hpos_p).2 (by simpa using hpow_le)
  have hv2 : sigma v < sigma epsInv := by
    rw [hv_sig]
    have hlog_lt : Real.log (sigma w) < ((k : ℝ) + 1) * Real.log (sigma epsInv) :=
      (div_lt_iff₀ hlog).1 hk_lt
    have hpow_gt : sigma w < (sigma epsInv) ^ (k + 1) := by
      rw [← Real.exp_log hwsig, ← Real.rpow_intCast,
        Real.rpow_def_of_pos (lt_trans zero_lt_one sigma_epsInv_gt_one)]
      push_cast
      exact Real.exp_lt_exp.2 (by linarith)
    have hpos_p : 0 < (sigma epsInv) ^ k := zpow_pos (lt_trans zero_lt_one sigma_epsInv_gt_one) k
    rw [zpow_neg]
    have hkp1 : (sigma epsInv) ^ (k + 1) = sigma epsInv * (sigma epsInv) ^ k := by
      rw [zpow_add_one₀ (ne_of_gt (lt_trans zero_lt_one sigma_epsInv_gt_one)), mul_comm]
    rw [hkp1] at hpow_gt
    exact (mul_inv_lt_iff₀ hpos_p).2 hpow_gt
  have hv_one : v = 1 := unit_in_fundamental_interval hv_norm hv1 hv2
  have hw_eq : w = powEps (-k) := by
    calc w = w * (powEps k * powEps (-k)) := by rw [hpow_inv, mul_one]
      _ = v * powEps (-k) := by rw [← mul_assoc]
      _ = powEps (-k) := by rw [hv_one, one_mul]
  have hmod3 : ∀ z : Z6, z.b % 3 = 0 ∧ z.c % 3 = 0 → ∀ n : ℕ, (z ^ n).b % 3 = 0 ∧ (z ^ n).c % 3 = 0 := by
    intro z ⟨hb, hc⟩ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; simp only [mul_b, mul_c]
      obtain ⟨ihb, ihc⟩ := ih
      obtain ⟨b1, hb1⟩ := Int.dvd_of_emod_eq_zero hb
      obtain ⟨c1, hc1⟩ := Int.dvd_of_emod_eq_zero hc
      obtain ⟨b2, hb2⟩ := Int.dvd_of_emod_eq_zero ihb
      obtain ⟨c2, hc2⟩ := Int.dvd_of_emod_eq_zero ihc
      rw [hb1, hc1, hb2, hc2]
      constructor
      · exact Int.emod_eq_zero_of_dvd ⟨(z ^ n).a * b1 + b2 * z.a + 18 * c2 * c1, by ring⟩
      · exact Int.emod_eq_zero_of_dvd ⟨(z ^ n).a * c1 + 3 * b2 * b1 + c2 * z.a, by ring⟩
  rw [hw_eq]; dsimp only [powEps]
  split_ifs
  · exact hmod3 eps (by decide) _
  · exact hmod3 epsInv (by decide) _

-- Now the Selmer cubic proof!
private lemma norm_mod_prime_dvd {α : Z6} {p : ℕ} (hp : p.Prime)
    (hdiv : (p : ℤ) ∣ norm α) : Ideal.span ({α, (p : Z6)} : Set Z6) ≠ ⊤ := by
  intro htop
  have h1 : (1 : Z6) ∈ Ideal.span ({α, (p : Z6)} : Set Z6) := htop.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨u, v, huv⟩ := h1
  have hmod : ∀ x y : Z6, (p : ℤ) ∣ norm (x + (p : Z6) * y) - norm x := by
    intro x y
    refine ⟨(3 * x.a ^ 2 * y.a + 3 * p * x.a * y.a ^ 2 + p ^ 2 * y.a ^ 3) +
        6 * (3 * x.b ^ 2 * y.b + 3 * p * x.b * y.b ^ 2 + p ^ 2 * y.b ^ 3) +
        36 * (3 * x.c ^ 2 * y.c + 3 * p * x.c * y.c ^ 2 + p ^ 2 * y.c ^ 3) -
        18 * (x.a * x.b * y.c + x.a * y.b * x.c + y.a * x.b * x.c +
          p * (x.a * y.b * y.c + y.a * x.b * y.c + y.a * y.b * x.c) +
          p ^ 2 * y.a * y.b * y.c), ?_⟩
    unfold norm; simp only [add_a, add_b, add_c, mul_a, mul_b, mul_c, natCast_a, natCast_b, natCast_c]
    ring
  have hdiff := hmod (u * α) v
  have heq : u * α + (p : Z6) * v = 1 := by
    rw [mul_comm (p : Z6) v]; exact huv
  rw [heq, norm_one] at hdiff
  have hdvd1 : (p : ℤ) ∣ 1 := by
    have hnu : (p : ℤ) ∣ norm (u * α) := by
      rw [norm_mul]; exact dvd_mul_of_dvd_right hdiv _
    have := dvd_add hdiff hnu
    simpa using this
  have : p ∣ 1 := Int.natCast_dvd_natCast.1 hdvd1
  exact hp.not_dvd_one this

private lemma span_linear_prime_isMaximal {x y : ℤ} {p : ℕ} (hp : p.Prime)
    (hpx : ¬ (p : ℤ) ∣ x) (hpnorm : (p : ℤ) ∣ norm ⟨2 * y, x, 0⟩) :
    ∃ q : Z6, Ideal.span ({⟨2 * y, x, 0⟩, (p : Z6)} : Set Z6) = Ideal.span ({q} : Set Z6) ∧
      (norm q).natAbs = p ∧ (Ideal.span ({q} : Set Z6)).IsMaximal := by
  haveI : Fact p.Prime := ⟨hp⟩
  set α : Z6 := ⟨2 * y, x, 0⟩
  set M : Ideal Z6 := Ideal.span ({α, (p : Z6)} : Set Z6)
  have hMne : M ≠ ⊤ := norm_mod_prime_dvd hp hpnorm
  have hM0 : M ≠ ⊥ := by
    intro hbot
    have hpM : (p : Z6) ∈ M := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hpM
    have := congrArg Z6.a hpM; simp at this; exact hp.ne_zero this
  -- Pick s : ℤ with x * s ≡ 1 (mod p), so α * s ≡ ⟨2*y*s, 1, 0⟩ (mod p), hence Z6/M ≃ ZMod p!
  have hx0 : (x : ZMod p) ≠ 0 := fun h => hpx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 h)
  let r : ZMod p := -((2 * y : ℤ) : ZMod p) / (x : ZMod p)
  have hr_eq : ((2 * y : ℤ) : ZMod p) + (x : ZMod p) * r = 0 := by
    dsimp [r]; rw [mul_div_cancel₀ _ hx0]; ring
  have hr3 : r ^ 3 = 6 := by
    have hn0 : ((norm α : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpnorm
    have hcalc : (x : ZMod p) ^ 3 * (r ^ 3 - 6) = 0 := by
      have : (x : ZMod p) * r = -((2 * y : ℤ) : ZMod p) := eq_neg_of_add_eq_zero_right hr_eq
      calc (x : ZMod p) ^ 3 * (r ^ 3 - 6)
          = ((x : ZMod p) * r) ^ 3 - 6 * (x : ZMod p) ^ 3 := by ring
        _ = (-((2 * y : ℤ) : ZMod p)) ^ 3 - 6 * (x : ZMod p) ^ 3 := by rw [this]
        _ = -((norm α : ℤ) : ZMod p) := by simp [α, norm]; ring
        _ = 0 := by rw [hn0, neg_zero]
    rcases mul_eq_zero.1 hcalc with hx3 | hr6
    · exact False.elim (hx0 (eq_zero_of_pow_eq_zero hx3))
    · exact sub_eq_zero.1 hr6
  let φ : Z6 →+* ZMod p :=
    { toFun := fun z => (z.a : ZMod p) + (z.b : ZMod p) * r + (z.c : ZMod p) * r ^ 2
      map_one' := by simp
      map_mul' := fun u v => by
        simp only [mul_a, mul_b, mul_c]; push_cast
        linear_combination ((u.b : ZMod p) * v.c + u.c * v.b + u.c * v.c * r) * (-hr3)
      map_zero' := by simp
      map_add' := fun u v => by simp only [add_a, add_b, add_c]; push_cast; ring }
  have hsurj : Function.Surjective φ := fun c => ⟨⟨c.val, 0, 0⟩, by simp [φ]⟩
  have hMle : M ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · simpa [φ, α] using hr_eq
    · simp [φ]
  have hker_max : (RingHom.ker φ).IsMaximal := by
    have e := RingHom.quotientKerEquivOfSurjective hsurj
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.2
      (e.toMulEquiv.isField (Field.toIsField (ZMod p)))
  -- Prove M = ker φ by showing every z ∈ Z6 is congruent mod M to an integer!
  have hMeq : M = RingHom.ker φ := by
    apply le_antisymm hMle
    intro z hz
    -- Find integer s with p | x * s - 1
    have hcop : IsCoprime x (p : ℤ) :=
      (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hpx |>.symm
    obtain ⟨s, t, hst⟩ := hcop
    -- Notice θ + 2*y*s = s*α + t*p*θ ∈ M!
    let θ : Z6 := ⟨0, 1, 0⟩
    have hθ_congr : θ + ((2 * y * s : ℤ) : Z6) ∈ M := by
      have heq : θ + ((2 * y * s : ℤ) : Z6) = (s : Z6) * α + (t : Z6) * θ * (p : Z6) := by
        apply eq_of_coords
        · simp only [add_a, mul_a, intCast_a, intCast_b, intCast_c, natCast_a, natCast_b, natCast_c, θ, α]; ring
        · simp only [add_b, mul_b, intCast_a, intCast_b, intCast_c, natCast_a, natCast_b, natCast_c, θ, α]; linear_combination -hst
        · simp only [add_c, mul_c, intCast_a, intCast_b, intCast_c, natCast_a, natCast_b, natCast_c, θ, α]; ring
      rw [heq]
      exact M.add_mem (M.mul_mem_left _ (Ideal.subset_span (by simp)))
        (M.mul_mem_left _ (Ideal.subset_span (by simp)))
    let k : ℤ := -(2 * y * s)
    have hθk : θ - (k : Z6) ∈ M := by
      simpa [k, sub_neg_eq_add] using hθ_congr
    have hθ2k : θ ^ 2 - (k ^ 2 : Z6) ∈ M := by
      have : θ ^ 2 - (k ^ 2 : Z6) = (θ + (k : Z6)) * (θ - (k : Z6)) := by ring
      rw [this]; exact M.mul_mem_left _ hθk
    let m : ℤ := z.a + z.b * k + z.c * k ^ 2
    have hzm : z - (m : Z6) ∈ M := by
      have hz_eq : z = (z.a : Z6) + (z.b : Z6) * θ + (z.c : Z6) * θ ^ 2 := by
        apply eq_of_coords <;> simp only [add_a, add_b, add_c, mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c, θ, pow_two] <;> ring
      have hdiff : z - (m : Z6) = (z.b : Z6) * (θ - (k : Z6)) + (z.c : Z6) * (θ ^ 2 - (k ^ 2 : Z6)) := by
        conv_lhs => rw [hz_eq]
        dsimp only [m]; push_cast; ring
      rw [hdiff]
      exact M.add_mem (M.mul_mem_left _ hθk) (M.mul_mem_left _ hθ2k)
    have hm0 : φ (m : Z6) = 0 := by
      have h1 : φ (z - (m : Z6)) = 0 := hMle hzm
      rw [map_sub, hz, zero_sub, neg_eq_zero] at h1
      exact h1
    have hpm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [φ] using hm0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    obtain ⟨m', hm'⟩ := hpm
    have hmM : (m : Z6) ∈ M := by
      rw [hm', Int.cast_mul, Int.cast_natCast]
      exact M.mul_mem_right _ (Ideal.subset_span (by simp))
    simpa using M.add_mem hzm hmM
  obtain ⟨q, hq'⟩ := IsPrincipalIdealRing.principal M
  have hq : M = Ideal.span ({q} : Set Z6) := hq'
  have hq0 : q ≠ 0 := fun h => hM0 (by rw [hq, h, Ideal.span_singleton_zero])
  have hcardM : Nat.card (Z6 ⧸ M) = p := by
    rw [hMeq, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv, Nat.card_zmod]
  refine ⟨q, hq, ?_, by rw [← hq, hMeq]; exact hker_max⟩
  rw [← card_quot_span q hq0, ← hq, hcardM]

private lemma cube_of_divides_alpha {x y : ℤ} (h2x : ¬ (2 : ℤ) ∣ x) (h3y : ¬ (3 : ℤ) ∣ y)
    (hcop : IsCoprime (2 * y) x) :
    ∀ k : ℕ, ∀ β : Z6, β ∣ ⟨2 * y, x, 0⟩ → (norm β).natAbs = k ^ 3 → ¬ (2 : ℤ) ∣ (k : ℤ) →
      ¬ (3 : ℤ) ∣ (k : ℤ) → ∃ u γ : Z6, IsUnit u ∧ β = u * γ ^ 3 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro β hβα hnb h2k h3k
    by_cases hk0 : k = 0
    · subst hk0; simp at h2k
    by_cases hk1 : k = 1
    · subst hk1
      rw [one_pow] at hnb
      exact ⟨β, 1, (isUnit_iff_norm_natAbs_eq_one β).2 hnb, by simp⟩
    set p := k.minFac with hp_def
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hp_ne2 : p ≠ 2 := fun h => h2k (Int.natCast_dvd_natCast.2 (by rw [h] at hpk; exact hpk))
    have hpx : ¬ (p : ℤ) ∣ x := by
      intro hdiv
      have hnbp : (p : ℤ) ∣ norm ⟨2 * y, x, 0⟩ := by
        obtain ⟨δ, hδ⟩ := hβα
        rw [hδ, norm_mul]
        have : (p : ℤ) ∣ norm β := by
          rw [Int.natCast_dvd, hnb]
          exact dvd_pow hpk (by decide)
        exact dvd_mul_of_dvd_left this _
      have h2y3 : (p : ℤ) ∣ (2 * y) ^ 3 := by
        have : norm ⟨2 * y, x, 0⟩ = (2 * y) ^ 3 + 6 * x ^ 3 := by unfold norm; ring
        rw [this] at hnbp
        have hx3 : (p : ℤ) ∣ 6 * x ^ 3 := dvd_mul_of_dvd_right (dvd_pow hdiv (by decide)) 6
        have := dvd_sub hnbp hx3
        simpa using this
      have h2y : (p : ℤ) ∣ 2 * y := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h2y3
      have h1 : (p : ℤ) ∣ 1 := hcop.isUnit_of_dvd' h2y hdiv |>.dvd
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 h1)
    have hpnormα : (p : ℤ) ∣ norm ⟨2 * y, x, 0⟩ := by
      obtain ⟨δ, hδ⟩ := hβα
      rw [hδ, norm_mul]
      have : (p : ℤ) ∣ norm β := by
        rw [Int.natCast_dvd, hnb]; exact dvd_pow hpk (by decide)
      exact dvd_mul_of_dvd_left this _
    obtain ⟨q, hq_span, hq_norm, hq_max⟩ := span_linear_prime_isMaximal hp hpx hpnormα
    -- Any divisor γ of ⟨2*y, x, 0⟩ with p | norm γ is divisible by q!
    have hstep : ∀ γ : Z6, γ ∣ ⟨2 * y, x, 0⟩ → (p : ℤ) ∣ norm γ → q ∣ γ := by
      intro γ hγα hpg
      have hne : Ideal.span ({γ, (p : Z6)} : Set Z6) ≠ ⊤ := norm_mod_prime_dvd hp hpg
      have hle : Ideal.span ({q} : Set Z6) ≤ Ideal.span ({γ, (p : Z6)} : Set Z6) := by
        rw [← hq_span, Ideal.span_le]
        rintro z (rfl | rfl)
        · obtain ⟨δ, hδ⟩ := hγα
          rw [hδ]; exact Ideal.mul_mem_right δ _ (Ideal.subset_span (by simp))
        · exact Ideal.subset_span (by simp)
      have heq : Ideal.span ({q} : Set Z6) = Ideal.span ({γ, (p : Z6)} : Set Z6) :=
        hq_max.eq_of_le hne hle
      exact Ideal.mem_span_singleton.1 (heq ▸ Ideal.subset_span (by simp))
    have hp_dvd_β : (p : ℤ) ∣ norm β := by
      rw [Int.natCast_dvd, hnb]; exact dvd_pow hpk (by decide)
    obtain ⟨β₁, hβ₁⟩ := hstep β hβα hp_dvd_β
    have hβ₁α : β₁ ∣ ⟨2 * y, x, 0⟩ := dvd_trans ⟨q, by rw [mul_comm]; exact hβ₁⟩ hβα
    have hnb₁ : (norm β₁).natAbs = (k / p) ^ 3 * p ^ 2 := by
      have h1 : p * (norm β₁).natAbs = k ^ 3 := by
        rw [← hq_norm, ← Int.natAbs_mul, ← norm_mul, ← hβ₁, hnb]
      have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' hpk).symm
      rw [hk_eq, mul_pow] at h1
      have : p * (norm β₁).natAbs = p * ((k / p) ^ 3 * p ^ 2) := by
        calc p * (norm β₁).natAbs = p ^ 3 * (k / p) ^ 3 := h1
          _ = p * ((k / p) ^ 3 * p ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hp_dvd_β₁ : (p : ℤ) ∣ norm β₁ := by
      rw [Int.natCast_dvd, hnb₁]
      exact ⟨(k / p) ^ 3 * p, by ring⟩
    obtain ⟨β₂, hβ₂⟩ := hstep β₁ hβ₁α hp_dvd_β₁
    have hβ₂α : β₂ ∣ ⟨2 * y, x, 0⟩ := dvd_trans ⟨q, by rw [mul_comm]; exact hβ₂⟩ hβ₁α
    have hnb₂ : (norm β₂).natAbs = (k / p) ^ 3 * p := by
      have h1 : p * (norm β₂).natAbs = (k / p) ^ 3 * p ^ 2 := by
        calc p * (norm β₂).natAbs = (norm q).natAbs * (norm β₂).natAbs := by rw [hq_norm]
          _ = (norm (q * β₂)).natAbs := by rw [norm_mul, Int.natAbs_mul]
          _ = (norm β₁).natAbs := by rw [← hβ₂]
          _ = (k / p) ^ 3 * p ^ 2 := hnb₁
      have : p * (norm β₂).natAbs = p * ((k / p) ^ 3 * p) := by
        calc p * (norm β₂).natAbs = (k / p) ^ 3 * p ^ 2 := h1
          _ = p * ((k / p) ^ 3 * p) := by ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hp_dvd_β₂ : (p : ℤ) ∣ norm β₂ := by
      rw [Int.natCast_dvd, hnb₂]
      exact dvd_mul_left p _
    obtain ⟨β₃, hβ₃⟩ := hstep β₂ hβ₂α hp_dvd_β₂
    have hβ₃α : β₃ ∣ ⟨2 * y, x, 0⟩ := dvd_trans ⟨q, by rw [mul_comm]; exact hβ₃⟩ hβ₂α
    have hnb₃ : (norm β₃).natAbs = (k / p) ^ 3 := by
      have h1 : p * (norm β₃).natAbs = (k / p) ^ 3 * p := by
        calc p * (norm β₃).natAbs = (norm q).natAbs * (norm β₃).natAbs := by rw [hq_norm]
          _ = (norm (q * β₃)).natAbs := by rw [norm_mul, Int.natAbs_mul]
          _ = (norm β₂).natAbs := by rw [← hβ₃]
          _ = (k / p) ^ 3 * p := hnb₂
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h1, mul_comm])
    have hlt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
    have h2kp : ¬ (2 : ℤ) ∣ ((k / p : ℕ) : ℤ) := fun h =>
      h2k (dvd_trans h (Int.natCast_dvd_natCast.2 (Nat.div_dvd_of_dvd hpk)))
    have h3kp : ¬ (3 : ℤ) ∣ ((k / p : ℕ) : ℤ) := fun h =>
      h3k (dvd_trans h (Int.natCast_dvd_natCast.2 (Nat.div_dvd_of_dvd hpk)))
    obtain ⟨u, γ, hu, hγ⟩ := ih (k / p) hlt β₃ hβ₃α hnb₃ h2kp h3kp
    refine ⟨u, q * γ, hu, ?_⟩
    rw [hβ₁, hβ₂, hβ₃, hγ]; ring

lemma selmer_int {x y z : ℤ} (h : 3 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 = 0)
    (hgcd : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1) : False := by
  -- 1. 2 ∤ x and 2 ∤ z
  have hxz_par : x % 2 = z % 2 := by
    have hmod2 : (3 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3) % 2 = 0 := by rw [h]; rfl
    have hpow2 : ∀ t : ℤ, t ^ 3 % 2 = t % 2 := fun t => by
      have h1 : t = t % 2 + 2 * (t / 2) := (Int.emod_add_mul_ediv t 2).symm
      rcases Int.emod_two_eq_zero_or_one t with ht | ht <;> rw [h1, ht] <;> ring_nf <;> omega
    have hx3 := hpow2 x; have hz3 := hpow2 z
    omega
  have h2x : ¬ (2 : ℤ) ∣ x := by
    intro h2
    obtain ⟨x', rfl⟩ := h2
    have h2z : (2 : ℤ) ∣ z := by omega
    obtain ⟨z', rfl⟩ := h2z
    have h2y : (2 : ℤ) ∣ y := by
      have : (2 : ℤ) ∣ y ^ 3 := ⟨-(3 * x' ^ 3 + 5 * z' ^ 3), by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    have hd : 2 ∣ Nat.gcd (Nat.gcd (2 * x').natAbs y.natAbs) (2 * z').natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.1 ⟨x', rfl⟩) (Int.natCast_dvd.1 h2y))
        (Int.natCast_dvd.1 ⟨z', rfl⟩)
    rw [hgcd] at hd; omega
  have h2z : ¬ (2 : ℤ) ∣ z := by omega
  -- 2. 3 ∤ y and 3 ∤ z
  have h3y : ¬ (3 : ℤ) ∣ y := by
    intro h3
    obtain ⟨y', rfl⟩ := h3
    have h3z : (3 : ℤ) ∣ z := by
      have : (3 : ℤ) ∣ 5 * z ^ 3 := ⟨-(x ^ 3 + 36 * y' ^ 3), by linarith⟩
      have h3z3 : (3 : ℤ) ∣ z ^ 3 := by
        rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_or_dvd this with h' | h'
        · omega
        · exact h'
      exact (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3z3
    obtain ⟨z', rfl⟩ := h3z
    have h3x : (3 : ℤ) ∣ x := by
      have : (3 : ℤ) ∣ x ^ 3 := ⟨-(12 * y' ^ 3 + 15 * z' ^ 3), by linarith⟩
      exact (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_of_dvd_pow this
    have hd : 3 ∣ Nat.gcd (Nat.gcd x.natAbs (3 * y').natAbs) (3 * z').natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.1 h3x) (Int.natCast_dvd.1 ⟨y', rfl⟩))
        (Int.natCast_dvd.1 ⟨z', rfl⟩)
    rw [hgcd] at hd; omega
  have h3z : ¬ (3 : ℤ) ∣ z := by
    intro h3
    obtain ⟨z', rfl⟩ := h3
    have h3y3 : (3 : ℤ) ∣ y ^ 3 := by
      have : (3 : ℤ) ∣ 4 * y ^ 3 := ⟨-(x ^ 3 + 45 * z' ^ 3), by linarith⟩
      rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_or_dvd this with h' | h'
      · omega
      · exact h'
    exact h3y ((Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_of_dvd_pow h3y3)
  -- 3. IsCoprime (2 * y) x
  have hcop : IsCoprime (2 * y) x := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd (2 * y).natAbs x.natAbs).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpg : p ∣ Nat.gcd (2 * y).natAbs x.natAbs := Nat.minFac_dvd _
    have hp2y : (p : ℤ) ∣ 2 * y := Int.natCast_dvd.2 (dvd_trans hpg (Nat.gcd_dvd_left _ _))
    have hpx : (p : ℤ) ∣ x := Int.natCast_dvd.2 (dvd_trans hpg (Nat.gcd_dvd_right _ _))
    have hpne2 : p ≠ 2 := fun h2 => h2x (by rw [h2] at hpx; exact hpx)
    have hpy : (p : ℤ) ∣ y := by
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hp2y with h2 | hy
      · exact False.elim (hpne2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1 (Int.natCast_dvd_natCast.1 h2)))
      · exact hy
    obtain ⟨x', hx'⟩ := hpx
    obtain ⟨y', hy'⟩ := hpy
    have hpz : (p : ℤ) ∣ z := by
      by_cases hp5 : p = 5
      · rw [hp5] at hx' hy'
        have h' : 3 * (5 * x') ^ 3 + 4 * (5 * y') ^ 3 + 5 * z ^ 3 = 0 := by
          have hx5 : x = 5 * x' := by simpa using hx'
          have hy5 : y = 5 * y' := by simpa using hy'
          rw [← hx5, ← hy5]; exact h
        have : (5 : ℤ) ∣ z ^ 3 := ⟨-(15 * x' ^ 3 + 20 * y' ^ 3), by linarith⟩
        rw [hp5]
        exact (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 5)).dvd_of_dvd_pow this
      · have h' : 3 * ((p : ℤ) * x') ^ 3 + 4 * ((p : ℤ) * y') ^ 3 + 5 * z ^ 3 = 0 := by rw [← hx', ← hy']; exact h
        have : (p : ℤ) ∣ 5 * z ^ 3 := ⟨-(3 * (p : ℤ) ^ 2 * x' ^ 3 + 4 * (p : ℤ) ^ 2 * y' ^ 3), by linarith⟩
        rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this with h5 | hz3
        · exact False.elim (hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1 (Int.natCast_dvd_natCast.1 h5)))
        · exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow hz3
    have hd : p ∣ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.1 ⟨x', hx'⟩) (Int.natCast_dvd.1 ⟨y', hy'⟩))
        (Int.natCast_dvd.1 hpz)
    rw [hgcd] at hd
    exact hp.not_dvd_one hd
  -- 4. Factor α = ⟨2*y, x, 0⟩ = pi2 * pi5 * β with |norm β| = |z|^3
  set α : Z6 := ⟨2 * y, x, 0⟩
  have hnormα : norm α = -10 * z ^ 3 := by
    unfold α norm; linarith
  -- pi2 | α (explicitly: α = (2y + 2x) + x*pi2 and 2 | 2y + 2x and pi2 | 2!)
  have hpi2_dvd : pi2 ∣ α := by
    have h2yx : (2 : ℤ) ∣ 2 * y + 2 * x := ⟨y + x, by ring⟩
    have hpi2_2 : pi2 ∣ (2 : Z6) := ⟨-epsInv * pi2 ^ 2, by decide⟩
    have h2eq : (2 : Z6) = ((2 : ℤ) : Z6) := rfl
    have hα_eq : α = (((y + x : ℤ) : Z6) * (2 : Z6)) + (x : Z6) * pi2 := by
      rw [h2eq]
      apply eq_of_coords <;> simp only [add_a, add_b, add_c, mul_a, mul_b, mul_c, intCast_a, intCast_b, intCast_c, α, pi2] <;> ring
    rw [hα_eq]
    exact dvd_add (dvd_mul_of_dvd_right hpi2_2 _) (dvd_mul_left pi2 _)
  obtain ⟨α₁, hα₁⟩ := hpi2_dvd
  have hnormα₁ : norm α₁ = 5 * z ^ 3 := by
    have h1 := congrArg norm hα₁
    rw [hnormα, norm_mul] at h1
    have h2 : norm pi2 = -2 := by decide
    rw [h2] at h1; linarith
  -- pi5 | α₁ (since 5 | norm α₁ and (α, 5) = (pi5)!)
  have hpi5_dvd : pi5 ∣ α₁ := by
    have h5x : ¬ (5 : ℤ) ∣ x := by
      intro h5
      have h5y : (5 : ℤ) ∣ y := by
        have : (5 : ℤ) ∣ 4 * y ^ 3 := by
          obtain ⟨x', rfl⟩ := h5
          exact ⟨-(75 * x' ^ 3 + z ^ 3), by linarith⟩
        rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 5)).dvd_or_dvd this with h4 | hy3
        · omega
        · exact (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 5)).dvd_of_dvd_pow hy3
      have h1 : (5 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' (dvd_mul_of_dvd_right h5y 2) h5 |>.dvd
      omega
    obtain ⟨q, hq_span, _, hq_max⟩ :=
      span_linear_prime_isMaximal (by decide : Nat.Prime 5) h5x (by rw [hnormα]; exact ⟨-2 * z ^ 3, by ring⟩)
    -- Show α ∈ (pi5): 3x^3 + 4y^3 ≡ 0 (mod 5) with 5 ∤ x => 2y + x ≡ 0 (mod 5)!
    have h5_2yx : (5 : ℤ) ∣ 2 * y + x := by
      have hmod5 : (3 * x ^ 3 + 4 * y ^ 3) % 5 = 0 := by omega
      have hcheck : ∀ a b : ZMod 5, a ≠ 0 → 3 * a ^ 3 + 4 * b ^ 3 = 0 → 2 * b + a = 0 := by decide
      have ha0 : (x : ZMod 5) ≠ 0 := fun h0 => h5x ((ZMod.intCast_zmod_eq_zero_iff_dvd x 5).1 h0)
      have hab0 : 3 * (x : ZMod 5) ^ 3 + 4 * (y : ZMod 5) ^ 3 = 0 := by
        have : ((3 * x ^ 3 + 4 * y ^ 3 : ℤ) : ZMod 5) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 (Int.dvd_of_emod_eq_zero hmod5)
        simpa using this
      have h2b := hcheck (x : ZMod 5) (y : ZMod 5) ha0 hab0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y + x) 5).1 (by simpa using h2b)
    have hpi5_α : pi5 ∣ α := by
      obtain ⟨t, ht⟩ := h5_2yx
      have hpi5_5 : pi5 ∣ (5 : Z6) := ⟨q5, by decide⟩
      have h5eq : (5 : Z6) = ((5 : ℤ) : Z6) := rfl
      have hα_eq : α = (t : Z6) * (5 : Z6) + (x : Z6) * pi5 := by
        rw [h5eq]
        apply eq_of_coords
        · simp only [add_a, mul_a, intCast_a, intCast_b, intCast_c, α, pi5]; linarith
        · simp only [add_b, mul_b, intCast_a, intCast_b, intCast_c, α, pi5]; ring
        · simp only [add_c, mul_c, intCast_a, intCast_b, intCast_c, α, pi5]; ring
      rw [hα_eq]
      exact dvd_add (dvd_mul_of_dvd_right hpi5_5 _) (dvd_mul_left pi5 _)
    have hle5 : Ideal.span ({q} : Set Z6) ≤ Ideal.span ({pi5} : Set Z6) := by
      rw [← hq_span, Ideal.span_le]
      rintro w (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 hpi5_α
      · exact Ideal.mem_span_singleton.2 ⟨q5, by decide⟩
    have hpi5_ne : Ideal.span ({pi5} : Set Z6) ≠ ⊤ :=
      (isMaximal_span_of_norm_prime (by decide : Nat.Prime 5) (by decide : (norm pi5).natAbs = 5)).ne_top
    have hq_eq_pi5 : Ideal.span ({q} : Set Z6) = Ideal.span ({pi5} : Set Z6) :=
      hq_max.eq_of_le hpi5_ne hle5
    -- Now (q) ⊆ (α₁, 5) ≠ ⊤ => (pi5) = (q) = (α₁, 5) => pi5 | α₁!
    have hne : Ideal.span ({α₁, (5 : Z6)} : Set Z6) ≠ ⊤ :=
      norm_mod_prime_dvd (by decide : Nat.Prime 5) (by rw [hnormα₁]; exact dvd_mul_right 5 _)
    have hle : Ideal.span ({q} : Set Z6) ≤ Ideal.span ({α₁, (5 : Z6)} : Set Z6) := by
      rw [← hq_span, Ideal.span_le]
      rintro w (rfl | rfl)
      · change α ∈ Ideal.span ({α₁, (5 : Z6)} : Set Z6)
        rw [hα₁]; exact Ideal.mul_mem_left _ pi2 (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
    have heq := hq_max.eq_of_le hne hle
    rw [hq_eq_pi5] at heq
    exact Ideal.mem_span_singleton.1 (heq ▸ Ideal.subset_span (by simp))
  obtain ⟨β, hβ⟩ := hpi5_dvd
  have hnormβ : norm β = z ^ 3 := by
    have h1 := congrArg norm hβ
    rw [hnormα₁, norm_mul] at h1
    have h5 : norm pi5 = 5 := by decide
    rw [h5] at h1; linarith
  have hβα : β ∣ α := ⟨pi2 * pi5, by rw [hα₁, hβ]; ring⟩
  have hnb : (norm β).natAbs = z.natAbs ^ 3 := by
    rw [hnormβ, Int.natAbs_pow]
  have h2zn : ¬ (2 : ℤ) ∣ (z.natAbs : ℤ) := fun h => h2z (Int.natCast_dvd.2 (Int.natCast_dvd_natCast.1 h))
  have h3zn : ¬ (3 : ℤ) ∣ (z.natAbs : ℤ) := fun h => h3z (Int.natCast_dvd.2 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨u, γ, hu, hβu⟩ := cube_of_divides_alpha h2x h3y hcop z.natAbs β hβα hnb h2zn h3zn
  obtain ⟨hub, huc⟩ := unit_mod3_zero hu
  have hα_final : α = u * (pi2 * pi5) * γ ^ 3 := by
    rw [hα₁, hβ, hβu]; ring
  -- Reduce α = u * (2 - 3θ + θ^2) * γ^3 modulo 3!
  have hγ3_b : (γ ^ 3).b % 3 = 0 := by
    have : γ ^ 3 = γ * (γ * γ) := by ring
    rw [this]; simp only [mul_a, mul_b, mul_c]
    exact Int.emod_eq_zero_of_dvd ⟨γ.a ^ 2 * γ.b + 6 * γ.a * γ.c ^ 2 + 6 * γ.b ^ 2 * γ.c, by ring⟩
  have hγ3_c : (γ ^ 3).c % 3 = 0 := by
    have : γ ^ 3 = γ * (γ * γ) := by ring
    rw [this]; simp only [mul_a, mul_b, mul_c]
    exact Int.emod_eq_zero_of_dvd ⟨γ.a ^ 2 * γ.c + γ.a * γ.b ^ 2 + 6 * γ.b * γ.c ^ 2, by ring⟩
  have hp25 : pi2 * pi5 = ⟨2, -3, 1⟩ := by decide
  rw [hp25] at hα_final
  have ha_eq := congrArg Z6.a hα_final
  have hc_eq := congrArg Z6.c hα_final
  simp only [α, mul_a, mul_b, mul_c] at ha_eq hc_eq
  -- c-component mod 3: 0 ≡ u.a * (γ^3).a (mod 3), while a-component mod 3: 2*y ≡ 2 * u.a * (γ^3).a (mod 3)!
  have hu3 : 3 ∣ u.a * (γ ^ 3).a := by
    have : (u.a * 1 + u.b * (-3) + u.c * 2) * (γ ^ 3).a +
        (u.a * (-3) + u.b * 2 + 6 * u.c * 1) * (γ ^ 3).b +
        (u.a * 2 + 6 * (u.b * 1 + u.c * (-3))) * (γ ^ 3).c = 0 := by linarith
    obtain ⟨b', hb'⟩ := Int.dvd_of_emod_eq_zero hub
    obtain ⟨c', hc'⟩ := Int.dvd_of_emod_eq_zero huc
    obtain ⟨gb', hgb'⟩ := Int.dvd_of_emod_eq_zero hγ3_b
    obtain ⟨gc', hgc'⟩ := Int.dvd_of_emod_eq_zero hγ3_c
    rw [hb', hc', hgb', hgc'] at this
    exact ⟨3 * b' * (γ ^ 3).a - 2 * c' * (γ ^ 3).a -
      (u.a * (-3) + 3 * b' * 2 + 6 * (3 * c') * 1) * gb' -
      (u.a * 2 + 6 * (3 * b' * 1 + 3 * c' * (-3))) * gc', by linarith⟩
  have h3_2y : (3 : ℤ) ∣ 2 * y := by
    obtain ⟨b', hb'⟩ := Int.dvd_of_emod_eq_zero hub
    obtain ⟨c', hc'⟩ := Int.dvd_of_emod_eq_zero huc
    obtain ⟨gb', hgb'⟩ := Int.dvd_of_emod_eq_zero hγ3_b
    obtain ⟨gc', hgc'⟩ := Int.dvd_of_emod_eq_zero hγ3_c
    obtain ⟨k, hk⟩ := hu3
    rw [hb', hc', hgb', hgc'] at ha_eq
    refine ⟨2 * k + 6 * (b' * 1 + c' * (-3)) * (γ ^ 3).a +
      2 * ((u.a * (-3) + 3 * b' * 2 + 6 * (3 * c') * 1) * (3 * gc') +
        (u.a * 1 + 3 * b' * (-3) + 3 * c' * 2) * (3 * gb')), ?_⟩
    linarith
  exact h3y (by omega)

end Z6

end OMA_mo_327948_R1_H4

theorem OMA.solution : OMA.R_mo_327948_R1.H4 := by
  intro x y z h
  by_contra hne
  -- Clear denominators into primitive integer solution
  let D : ℕ := x.den * y.den * z.den
  have hD : (0 : ℚ) < D := by positivity
  let X : ℤ := x.num * y.den * z.den
  let Y : ℤ := y.num * x.den * z.den
  let Z : ℤ := z.num * x.den * y.den
  have hX : (X : ℚ) = x * D := by
    dsimp [X, D]; push_cast
    rw [show x * ((x.den : ℚ) * y.den * z.den) = (x * x.den) * y.den * z.den by ring,
      Rat.mul_den_eq_num]
  have hY : (Y : ℚ) = y * D := by
    dsimp [Y, D]; push_cast
    rw [show y * ((x.den : ℚ) * y.den * z.den) = (y * y.den) * x.den * z.den by ring,
      Rat.mul_den_eq_num]
  have hZ : (Z : ℚ) = z * D := by
    dsimp [Z, D]; push_cast
    rw [show z * ((x.den : ℚ) * y.den * z.den) = (z * z.den) * x.den * y.den by ring,
      Rat.mul_den_eq_num]
  have hXYZ : 3 * X ^ 3 + 4 * Y ^ 3 + 5 * Z ^ 3 = 0 := by
    have hq : ((3 * X ^ 3 + 4 * Y ^ 3 + 5 * Z ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast; rw [hX, hY, hZ]
      calc 3 * (x * D) ^ 3 + 4 * (y * D) ^ 3 + 5 * (z * D) ^ 3
          = (3 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3) * (D : ℚ) ^ 3 := by ring
        _ = 0 := by rw [h, zero_mul]
    exact_mod_cast hq
  let g : ℕ := Nat.gcd (Nat.gcd X.natAbs Y.natAbs) Z.natAbs
  have hgpos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hZ0 : Z = 0 := Int.natAbs_eq_zero.1 (Nat.eq_zero_of_gcd_eq_zero_right hg0)
    have hXY0 : Nat.gcd X.natAbs Y.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
    have hX0 : X = 0 := Int.natAbs_eq_zero.1 (Nat.eq_zero_of_gcd_eq_zero_left hXY0)
    have hY0 : Y = 0 := Int.natAbs_eq_zero.1 (Nat.eq_zero_of_gcd_eq_zero_right hXY0)
    apply hne
    have hDne : (D : ℚ) ≠ 0 := ne_of_gt hD
    have hx0 : x = 0 := by rw [hX0, Int.cast_zero] at hX; exact (mul_eq_zero.1 hX.symm).resolve_right hDne
    have hy0 : y = 0 := by rw [hY0, Int.cast_zero] at hY; exact (mul_eq_zero.1 hY.symm).resolve_right hDne
    have hz0 : z = 0 := by rw [hZ0, Int.cast_zero] at hZ; exact (mul_eq_zero.1 hZ.symm).resolve_right hDne
    exact ⟨hx0, hy0, hz0⟩
  have hgX : (g : ℤ) ∣ X := Int.natCast_dvd.2 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hgY : (g : ℤ) ∣ Y := Int.natCast_dvd.2 (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hgZ : (g : ℤ) ∣ Z := Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
  obtain ⟨x', hx'⟩ := hgX
  obtain ⟨y', hy'⟩ := hgY
  obtain ⟨z', hz'⟩ := hgZ
  have hprim_eq : 3 * x' ^ 3 + 4 * y' ^ 3 + 5 * z' ^ 3 = 0 := by
    have h1 : (g : ℤ) ^ 3 * (3 * x' ^ 3 + 4 * y' ^ 3 + 5 * z' ^ 3) = 0 := by
      rw [hx', hy', hz'] at hXYZ; linarith
    rcases mul_eq_zero.1 h1 with hg3 | heq
    · have : (g : ℤ) = 0 := eq_zero_of_pow_eq_zero hg3
      omega
    · exact heq
  have hprim_gcd : Nat.gcd (Nat.gcd x'.natAbs y'.natAbs) z'.natAbs = 1 := by
    have h1 : g * Nat.gcd (Nat.gcd x'.natAbs y'.natAbs) z'.natAbs = g := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      have ha : g * x'.natAbs = X.natAbs := by rw [hx', Int.natAbs_mul, Int.natAbs_natCast]
      have hb : g * y'.natAbs = Y.natAbs := by rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
      have hc : g * z'.natAbs = Z.natAbs := by rw [hz', Int.natAbs_mul, Int.natAbs_natCast]
      rw [ha, hb, hc]
    exact Nat.eq_of_mul_eq_mul_left hgpos (by simpa using h1)
  exact OMA_mo_327948_R1_H4.Z6.selmer_int hprim_eq hprim_gcd
