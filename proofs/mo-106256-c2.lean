import OMAStatements.S_mo_106256_c2

namespace OMA.P_mo_106256_c2

open MvPolynomial OMA.S_mo_106256_c2

/-- A finite set of points is Zariski closed. -/
lemma zcl_finite {ι : Type} {F : Set (ι → ℂ)} (hF : F.Finite) : zcl F = F := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hzF
    have h1 : ∀ f : ι → ℂ, ∃ i, f ∈ F → f i ≠ z i := by
      intro f
      by_cases hf : f ∈ F
      · have : f ≠ z := fun h => hzF (h ▸ hf)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp this
        exact ⟨i, fun _ => hi⟩
      · by_contra h
        push Not at h
        have : f ≠ z ∨ f = z := (em _).symm
        by_cases hι : Nonempty ι
        · exact hf (h hι.some).1
        · exact hzF (by
            have : IsEmpty ι := not_nonempty_iff.mp hι
            have h0 := hz 1 (fun s _ => by
              exfalso
              exact hzF (by rwa [Subsingleton.elim z s]))
            simp at h0)
    choose i hi using h1
    have h2 := hz (∏ f ∈ hF.toFinset, (X (i f) - C (f (i f)))) (by
      intro s hs
      rw [map_prod]
      apply Finset.prod_eq_zero (hF.mem_toFinset.mpr hs)
      simp)
    rw [map_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨f, hf, h3⟩ := h2
    apply hi f (hF.mem_toFinset.mp hf)
    simp only [map_sub, eval_X, eval_C] at h3
    exact (sub_eq_zero.mp h3).symm
  · intro z hz p hp
    exact hp z hz

lemma finite_algebraic {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) [Finite G] : IsAlgebraicGroup G := by
  let c : GL (Fin n) ℂ → (Fin n × Fin n → ℂ) :=
    fun g ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2
  have hc : Function.Injective c := by
    intro g h hgh
    apply Units.ext
    ext i j
    exact congrFun hgh (i, j)
  have hfin : (c '' (G : Set (GL (Fin n) ℂ))).Finite := (Set.toFinite _).image c
  refine ⟨{p | ∀ s ∈ c '' (G : Set (GL (Fin n) ℂ)), eval s p = 0}, fun g => ?_⟩
  have h := Set.ext_iff.mp (zcl_finite hfin) (c g)
  rw [hc.mem_set_image] at h
  exact h.symm

lemma act_one {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (v : Fin m → ℂ) :
    act ρ 1 v = v := by
  simp [act]

lemma act_mul {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (g h : G)
    (v : Fin m → ℂ) : act ρ (g * h) v = act ρ g (act ρ h v) := by
  simp [act]

/-- `act` as a linear map. -/
noncomputable def actL {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (g : G) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := (ρ g : Matrix (Fin m) (Fin m) ℂ).mulVecLin

lemma actL_apply {n m : ℕ} {G : Subgroup (GL (Fin n) ℂ)} (ρ : G →* GL (Fin m) ℂ) (g : G)
    (v : Fin m → ℂ) : actL ρ g v = act ρ g v := rfl

/-- Maschke. -/
lemma finite_reductive {n : ℕ} (G : Subgroup (GL (Fin n) ℂ)) [Finite G] : IsReductive G := by
  intro m ρ _ W hW
  have := Fintype.ofFinite G
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (by simp)
  let q : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, actL ρ g ∘ₗ W.subtype ∘ₗ p ∘ₗ actL ρ g⁻¹
  have hq : ∀ v, q v = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, act ρ g (p (act ρ g⁻¹ v)).1 := by
    intro v
    simp [q, actL_apply]
  have hqW : ∀ v, q v ∈ W := by
    intro v
    rw [hq]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (p _).2)
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hid : ∀ w ∈ W, q w = w := by
    intro w hw
    rw [hq]
    have : ∀ g : G, act ρ g (p (act ρ g⁻¹ w)).1 = w := by
      intro g
      have h1 : p (act ρ g⁻¹ w) = ⟨_, hW g⁻¹ w hw⟩ := LinearMap.congr_fun hp ⟨_, hW g⁻¹ w hw⟩
      rw [h1, ← act_mul, mul_inv_cancel, act_one]
    simp only [this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have heq : ∀ (h : G) v, q (act ρ h v) = act ρ h (q v) := by
    intro h v
    rw [hq, hq, ← actL_apply ρ h (_ • _), map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, actL_apply]
    rw [← act_mul, ← act_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv]
  refine ⟨LinearMap.ker (q.codRestrict W hqW), ?_, ?_⟩
  · intro g w hw
    have hw' : q w = 0 := by simpa [Subtype.ext_iff] using hw
    have : q (act ρ g w) = 0 := by
      rw [heq, hw']
      simp [act]
    simpa [Subtype.ext_iff] using this
  · exact LinearMap.isCompl_of_proj fun x => Subtype.ext (hid x.1 x.2)

/-! ### The Fano plane -/

/-- incidence: `0..6` are points, `7..13` are lines -/
def R (i j : Fin 14) : Bool :=
  decide (i.val < 7) && decide (7 ≤ j.val) &&
    (decide ((i.val + 14 - j.val) % 7 = 0) || decide ((i.val + 14 - j.val) % 7 = 1) ||
      decide ((i.val + 14 - j.val) % 7 = 3))

def A : Subgroup (Equiv.Perm (Fin 14)) where
  carrier := {π | ∀ i j, R (π i) (π j) = R i j}
  mul_mem' := by
    intro a b ha hb i j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, hb]
  one_mem' := fun i j => rfl
  inv_mem' := by
    intro a ha i j
    have := ha (a⁻¹ i) (a⁻¹ j)
    simpa using this.symm

def s : Equiv.Perm (Fin 14) where
  toFun := ![1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13, 7]
  invFun := ![6, 0, 1, 2, 3, 4, 5, 13, 7, 8, 9, 10, 11, 12]
  left_inv := by decide
  right_inv := by decide

def a1 : Equiv.Perm (Fin 14) where
  toFun := ![0, 2, 3, 6, 5, 4, 1, 13, 9, 10, 12, 11, 8, 7]
  invFun := ![0, 6, 1, 2, 5, 4, 3, 13, 12, 8, 9, 11, 10, 7]
  left_inv := by decide
  right_inv := by decide

def a2 : Equiv.Perm (Fin 14) where
  toFun := ![0, 1, 4, 3, 2, 6, 5, 7, 8, 10, 9, 13, 12, 11]
  invFun := ![0, 1, 4, 3, 2, 6, 5, 7, 8, 10, 9, 13, 12, 11]
  left_inv := by decide
  right_inv := by decide

def b1 : Equiv.Perm (Fin 14) where
  toFun := ![0, 3, 4, 1, 6, 2, 5, 7, 10, 8, 12, 13, 9, 11]
  invFun := ![0, 3, 5, 1, 2, 6, 4, 7, 9, 12, 8, 13, 10, 11]
  left_inv := by decide
  right_inv := by decide

def b2 : Equiv.Perm (Fin 14) where
  toFun := ![1, 0, 2, 3, 6, 5, 4, 7, 13, 9, 10, 12, 11, 8]
  invFun := ![1, 0, 2, 3, 6, 5, 4, 7, 13, 9, 10, 12, 11, 8]
  left_inv := by decide
  right_inv := by decide

lemma hs : s ∈ A := by
  change ∀ i j, R (s i) (s j) = R i j
  decide +kernel
lemma ha1 : a1 ∈ A := by
  change ∀ i j, R (a1 i) (a1 j) = R i j
  decide +kernel
lemma ha2 : a2 ∈ A := by
  change ∀ i j, R (a2 i) (a2 j) = R i j
  decide +kernel
lemma hb1 : b1 ∈ A := by
  change ∀ i j, R (b1 i) (b1 j) = R i j
  decide +kernel
lemma hb2 : b2 ∈ A := by
  change ∀ i j, R (b2 i) (b2 j) = R i j
  decide +kernel

lemma sep0 : ∀ j : Fin 14, j ≠ 0 → ∃ π ∈ A, π 0 = 0 ∧ π j ≠ j := by
  have h : ∀ j : Fin 14, j ≠ 0 → (a1 0 = 0 ∧ a1 j ≠ j) ∨ (a2 0 = 0 ∧ a2 j ≠ j) := by
    decide +kernel
  intro j hj
  rcases h j hj with h | h
  exacts [⟨a1, ha1, h⟩, ⟨a2, ha2, h⟩]

lemma sep7 : ∀ j : Fin 14, j ≠ 7 → ∃ π ∈ A, π 7 = 7 ∧ π j ≠ j := by
  have h : ∀ j : Fin 14, j ≠ 7 → (b1 7 = 7 ∧ b1 j ≠ j) ∨ (b2 7 = 7 ∧ b2 j ≠ j) := by
    decide +kernel
  intro j hj
  rcases h j hj with h | h
  exacts [⟨b1, hb1, h⟩, ⟨b2, hb2, h⟩]

lemma trans0 : ∀ j : Fin 14, j.val < 7 → ∃ π ∈ A, π 0 = j := by
  have h : ∀ j : Fin 14, j.val < 7 → (s ^ j.val) 0 = j := by decide +kernel
  exact fun j hj => ⟨_, A.pow_mem hs _, h j hj⟩

lemma trans7 : ∀ j : Fin 14, 7 ≤ j.val → ∃ π ∈ A, π 7 = j := by
  have h : ∀ j : Fin 14, 7 ≤ j.val → (s ^ (j.val - 7)) 7 = j := by decide +kernel
  exact fun j hj => ⟨_, A.pow_mem hs _, h j hj⟩

lemma point_iff : ∀ i : Fin 14, i.val < 7 ↔ ∃ j, R i j = true := by decide +kernel

lemma pres {π : Equiv.Perm (Fin 14)} (h : π ∈ A) (i : Fin 14) : (π i).val < 7 ↔ i.val < 7 := by
  rw [point_iff, point_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨π⁻¹ j, ?_⟩
    rw [← h i (π⁻¹ j)]
    simpa using hj
  · rintro ⟨j, hj⟩
    exact ⟨π j, by rw [h i j]; exact hj⟩

/-- Injectivity of the point-line transform. -/
lemma radon {a : Fin 14 → ℂ} (h1 : ∀ i : Fin 14, 7 ≤ i.val → a i = 0)
    (h2 : ∀ l : Fin 14, 7 ≤ l.val → ∑ i, (if R i l then a i else 0) = 0) : a = 0 := by
  have e0 := h2 7 (by decide)
  have e1 := h2 8 (by decide)
  have e2 := h2 9 (by decide)
  have e3 := h2 10 (by decide)
  have e4 := h2 11 (by decide)
  have e5 := h2 12 (by decide)
  have e6 := h2 13 (by decide)
  simp [Fin.sum_univ_succ, R, Fin.succ, -Fin.val_eq_zero_iff] at e0 e1 e2 e3 e4 e5 e6
  funext i
  simp only [Pi.zero_apply]
  by_cases hi : 7 ≤ i.val
  · exact h1 i hi
  · fin_cases i
    · change a 0 = 0
      linear_combination (1 / 3) * e0 + (-1 / 6) * e1 + (-1 / 6) * e2 + (-1 / 6) * e3 + (1 / 3) * e4 + (-1 / 6) * e5 + (1 / 3) * e6
    · change a 1 = 0
      linear_combination (1 / 3) * e0 + (1 / 3) * e1 + (-1 / 6) * e2 + (-1 / 6) * e3 + (-1 / 6) * e4 + (1 / 3) * e5 + (-1 / 6) * e6
    · change a 2 = 0
      linear_combination (-1 / 6) * e0 + (1 / 3) * e1 + (1 / 3) * e2 + (-1 / 6) * e3 + (-1 / 6) * e4 + (-1 / 6) * e5 + (1 / 3) * e6
    · change a 3 = 0
      linear_combination (1 / 3) * e0 + (-1 / 6) * e1 + (1 / 3) * e2 + (1 / 3) * e3 + (-1 / 6) * e4 + (-1 / 6) * e5 + (-1 / 6) * e6
    · change a 4 = 0
      linear_combination (-1 / 6) * e0 + (1 / 3) * e1 + (-1 / 6) * e2 + (1 / 3) * e3 + (1 / 3) * e4 + (-1 / 6) * e5 + (-1 / 6) * e6
    · change a 5 = 0
      linear_combination (-1 / 6) * e0 + (-1 / 6) * e1 + (1 / 3) * e2 + (-1 / 6) * e3 + (1 / 3) * e4 + (1 / 3) * e5 + (-1 / 6) * e6
    · change a 6 = 0
      linear_combination (-1 / 6) * e0 + (-1 / 6) * e1 + (-1 / 6) * e2 + (1 / 3) * e3 + (-1 / 6) * e4 + (1 / 3) * e5 + (1 / 3) * e6
    all_goals exact absurd (by decide) hi

/-! ### The group -/

/-- permutation matrices -/
noncomputable def P : Equiv.Perm (Fin 14) →* Matrix (Fin 14) (Fin 14) ℂ where
  toFun π := Matrix.of fun i j => if i = π j then 1 else 0
  map_one' := by
    ext i j
    simp only [Matrix.one_apply, Matrix.of_apply, Equiv.Perm.one_apply]
    congr
  map_mul' π τ := by
    ext i j
    simp [Matrix.mul_apply]
    congr

/-- the basis vectors -/
noncomputable def e (i : Fin 14) : Fin 14 → ℂ := Pi.single i 1

lemma e_inj : Function.Injective e := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [e, hij] at this

lemma P_e (π : Equiv.Perm (Fin 14)) (j : Fin 14) : (P π).mulVec (e j) = e (π j) := by
  ext i
  simp [P, e, Pi.single_apply]

noncomputable def G : Subgroup (GL (Fin 14) ℂ) := A.map P.toHomUnits

instance : Finite G := by
  have : Finite A := inferInstance
  exact Set.Finite.to_subtype ((Set.toFinite (A : Set (Equiv.Perm (Fin 14)))).image P.toHomUnits)

noncomputable def ρ : G →* GL (Fin 14) ℂ := G.subtype

lemma act_of_mem {π : Equiv.Perm (Fin 14)} (h : π ∈ A) :
    ∃ g : G, ∀ j, act ρ g (e j) = e (π j) :=
  ⟨⟨P.toHomUnits π, π, h, rfl⟩, fun j => P_e π j⟩

lemma act_e (g : G) : ∃ π ∈ A, ∀ j, act ρ g (e j) = e (π j) := by
  obtain ⟨g, π, h, rfl⟩ := g
  exact ⟨π, h, fun j => P_e π j⟩

lemma orbit_finite (x : Fin 14 → ℂ) : (orbit ρ x).Finite := Set.finite_range _

lemma mem0 (z : Fin 14 → ℂ) : z ∈ zcl (orbit ρ (e 0)) ↔ ∃ i : Fin 14, i.val < 7 ∧ z = e i := by
  rw [zcl_finite (orbit_finite _)]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨π, h, h'⟩ := act_e g
    exact ⟨π 0, (pres h 0).mpr (by decide), h' 0⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨π, h, h'⟩ := trans0 i hi
    obtain ⟨g, hg⟩ := act_of_mem h
    exact ⟨g, by simp only [hg, h']⟩

lemma mem7 (z : Fin 14 → ℂ) : z ∈ zcl (orbit ρ (e 7)) ↔ ∃ i : Fin 14, 7 ≤ i.val ∧ z = e i := by
  rw [zcl_finite (orbit_finite _)]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨π, h, h'⟩ := act_e g
    exact ⟨π 7, not_lt.mp fun h7 => absurd ((pres h 7).mp h7) (by decide), h' 7⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨π, h, h'⟩ := trans7 i hi
    obtain ⟨g, hg⟩ := act_of_mem h
    exact ⟨g, by simp only [hg, h']⟩

lemma e_mem0 {i : Fin 14} : e i ∈ zcl (orbit ρ (e 0)) ↔ i.val < 7 := by
  rw [mem0]
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [e_inj h]
  · exact fun h => ⟨i, h, rfl⟩

lemma charac {k : Fin 14} (hk : ∀ j : Fin 14, j ≠ k → ∃ π ∈ A, π k = k ∧ π j ≠ j) :
    Characterized ρ (Set.range e) (e k) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, rfl⟩, h⟩
    by_contra hne
    obtain ⟨π, hπ, h1, h2⟩ := hk j (fun h => hne (h ▸ rfl))
    obtain ⟨g, hg⟩ := act_of_mem hπ
    have := h g (by rw [hg, h1])
    rw [hg] at this
    exact h2 (e_inj this)
  · rintro rfl
    exact ⟨⟨k, rfl⟩, fun g h => h⟩

/-- extension by zero of a function on the points -/
noncomputable def ext0 (f : zcl (orbit ρ (e 0)) → ℂ) (i : Fin 14) : ℂ :=
  if h : i.val < 7 then f ⟨e i, e_mem0.mpr h⟩ else 0

/-- the point-line transform -/
noncomputable def T : (zcl (orbit ρ (e 0)) → ℂ) →ₗ[ℂ] (zcl (orbit ρ (e 7)) → ℂ) where
  toFun f z := ∑ l, z.1 l * ∑ i, (if R i l then ext0 f i else 0)
  map_add' f g := by
    ext z
    have : ∀ i, ext0 (f + g) i = ext0 f i + ext0 g i := by
      intro i
      unfold ext0
      split_ifs <;> simp
    simp only [this, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' c f := by
    ext z
    have : ∀ i, ext0 (c • f) i = c * ext0 f i := by
      intro i
      unfold ext0
      split_ifs <;> simp
    simp only [this, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · simp

lemma T_e (f : zcl (orbit ρ (e 0)) → ℂ) (z : zcl (orbit ρ (e 7))) (l : Fin 14) (h : z.1 = e l) :
    T f z = ∑ i, (if R i l then ext0 f i else 0) := by
  change ∑ l, z.1 l * ∑ i, (if R i l then ext0 f i else 0) = _
  rw [h, Finset.sum_eq_single l]
  · simp [e]
  · intro b _ hb
    simp [e, hb]
  · simp

lemma T_inj {f : zcl (orbit ρ (e 0)) → ℂ} (h : T f = 0) : f = 0 := by
  have h1 : ext0 f = 0 := by
    apply radon
    · intro i hi
      exact dif_neg (not_lt.mpr hi)
    · intro l hl
      rw [← T_e f ⟨e l, (mem7 _).mpr ⟨l, hl, rfl⟩⟩ l rfl, h]
      rfl
  ext z
  obtain ⟨i, hi, hz⟩ := (mem0 z.1).mp z.2
  have h2 := congrFun h1 i
  rw [ext0, dif_pos hi] at h2
  have : z = ⟨e i, e_mem0.mpr hi⟩ := Subtype.ext hz
  rw [this, h2]
  rfl

lemma T_mem {d : ℕ} (σ : G →* GL (Fin d) ℂ) (φ : (Fin d → ℂ) →ₗ[ℂ] (zcl (orbit ρ (e 0)) → ℂ))
    (hφ : φ ∈ homs σ ρ (e 0)) : T ∘ₗ φ ∈ homs σ ρ (e 7) := by
  obtain ⟨-, h2⟩ := hφ
  refine ⟨fun v => ?_, fun g v z z' h => ?_⟩
  · refine ⟨∑ l, X l * C (∑ i, (if R i l then ext0 (φ v) i else 0)), fun z => ?_⟩
    simp only [map_sum, map_mul, eval_X, eval_C]
    rfl
  · obtain ⟨π, hπ, hg⟩ := act_e g
    obtain ⟨l, hl, hz⟩ := (mem7 z.1).mp z.2
    have hz' : z'.1 = e (π l) := by rw [h, hz, hg]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, T_e _ z l hz, T_e _ z' _ hz']
    symm
    refine Fintype.sum_equiv π _ _ fun i => ?_
    rw [hπ i l]
    have : ext0 (φ (act σ g v)) (π i) = ext0 (φ v) i := by
      by_cases hi : i.val < 7
      · rw [ext0, ext0, dif_pos hi, dif_pos ((pres hπ i).mpr hi)]
        exact h2 g v _ _ (hg i).symm
      · rw [ext0, ext0, dif_neg hi, dif_neg (fun h => hi ((pres hπ i).mp h))]
    rw [this]

lemma mult_le {d : ℕ} (σ : G →* GL (Fin d) ℂ) : mult σ ρ (e 0) ≤ mult σ ρ (e 7) := by
  let H : homs σ ρ (e 0) →ₗ[ℂ] homs σ ρ (e 7) :=
    { toFun := fun φ => ⟨T ∘ₗ φ.1, T_mem σ φ.1 φ.2⟩
      map_add' := fun φ ψ => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c φ => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine LinearMap.rank_le_of_injective H ?_
  rw [injective_iff_map_eq_zero]
  intro φ h
  apply Subtype.ext
  refine LinearMap.ext fun v => ?_
  exact T_inj (LinearMap.congr_fun (congrArg Subtype.val h) v)

end OMA.P_mo_106256_c2

open OMA.P_mo_106256_c2 OMA.S_mo_106256_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106256_c2.main) := by
  intro H
  have h := H 14 G (finite_algebraic G) (finite_reductive G) 14 ρ
    (fun i j => ⟨MvPolynomial.X (Sum.inl (i, j)), fun g => by simp [ρ]⟩)
    (Set.range e) (zcl_finite (Set.finite_range _))
    (by
      rintro g _ ⟨j, rfl⟩
      obtain ⟨π, -, hg⟩ := act_e g
      exact ⟨π j, (hg j).symm⟩)
    (e 0) ⟨0, rfl⟩ (e 7) ⟨7, rfl⟩ (charac sep0) (charac sep7) (fun d σ _ _ => mult_le σ)
  obtain ⟨i, hi, h0⟩ := (mem7 _).mp h
  rw [← e_inj h0] at hi
  exact absurd hi (by decide)
