import OMAStatements.S_mo_57310_c2

namespace OMA.P_mo_57310_c2
open OMA.S_mo_57310_c2

abbrev D := TriangleGroup 2 4 4

lemma ha : (a : D) * a = 1 := by
  rw [← pow_two]
  exact PresentedGroup.one_of_mem (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2)))) (by simp)
lemma hb4 : (b : D) ^ 4 = 1 :=
  PresentedGroup.one_of_mem (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2)))) (by simp)
lemma hab4 : (a * b : D) ^ 4 = 1 :=
  PresentedGroup.one_of_mem (rels := ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2)))) (by simp)

lemma ainv : (a : D)⁻¹ = a := inv_eq_of_mul_eq_one_left ha
lemma binv : (b : D)⁻¹ = b ^ 3 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hb4])

/-- homs out of D -/
def lift {G : Type*} [Group G] (u v : G) (h1 : u ^ 2 = 1) (h2 : v ^ 4 = 1)
    (h3 : (u * v) ^ 4 = 1) : D →* G :=
  PresentedGroup.toGroup (f := ![u, v]) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simpa)

section
variable {G : Type*} [Group G] (u v : G) (h1 : u ^ 2 = 1) (h2 : v ^ 4 = 1) (h3 : (u * v) ^ 4 = 1)
lemma lift_a : lift u v h1 h2 h3 a = u := by simp [lift, a]
lemma lift_b : lift u v h1 h2 h3 b = v := by simp [lift, b]
end

lemma gen_ind (P : D → Prop) (h1 : P 1) (hA : ∀ g, P g → P (a * g)) (hB : ∀ g, P g → P (b * g))
    (g : D) : P g := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels :=
    ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 4,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 4} : Set (FreeGroup (Fin 2)))))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact hA _ ih
    · exact hB _ ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · change P (a⁻¹ * y)
      rw [ainv]; exact hA _ ih
    · change P (b⁻¹ * y)
      rw [binv]
      have := hB _ (hB _ (hB _ ih))
      simpa [pow_succ, mul_assoc] using this

def x : D := a * b ^ 2
def y : D := b * a * b
def J : GaussianInt := ⟨0, 1⟩

lemma word {G : Type*} [Group G] (u v : G) (h1 : u * u = 1) (h2 : v * v * v * v = 1)
    (h3 : u * v * u * v * u * v * u * v = 1) :
    (u * v ^ 2) * (v * u * v) = (v * u * v) * (u * v ^ 2) := by
  have h : v * u * v * u * v = u * v * v * v * u := by
    calc _ = (u * u) * (v * u * v * u * v) * (u * (v * v * v * v) * u) := by rw [h2]; simp [h1]
      _ = u * (u * v * u * v * u * v * u * v) * (v * v * v * u) := by simp only [mul_assoc]
      _ = _ := by rw [h3]; simp [mul_assoc]
  calc _ = (u * v * v * v * u) * v := by simp only [pow_two, mul_assoc]
    _ = _ := by rw [← h]; simp only [pow_two, mul_assoc]

lemma comm_xy : Commute x y := by
  refine word a b ha ?_ ?_
  · simpa [pow_succ, mul_assoc] using hb4
  · simpa [pow_succ, mul_assoc] using hab4

def t (z : GaussianInt) : D := x ^ z.re * y ^ z.im

lemma t_add (z w : GaussianInt) : t (z + w) = t z * t w := by
  have h : y ^ z.im * x ^ w.re = x ^ w.re * y ^ z.im := (comm_xy.symm.zpow_zpow _ _)
  simp only [t, Zsqrtd.re_add, Zsqrtd.im_add, zpow_add]
  calc _ = x ^ z.re * (x ^ w.re * y ^ z.im) * y ^ w.im := by simp only [mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

lemma t_zero : t 0 = 1 := by simp [t]
lemma t_neg (z : GaussianInt) : t (-z) = (t z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← t_add]; simp [t_zero]
lemma t_one : t 1 = a * b ^ 2 := by simp [t, x]
lemma t_J : t J = b * a * b := by simp [t, y, J]
lemma t_sub (z w : GaussianInt) : t (z - w) = t z * (t w)⁻¹ := by
  rw [sub_eq_add_neg, t_add, t_neg]

lemma bxb : b * x * b⁻¹ = y := by simp [x, y, pow_two, mul_assoc]
lemma b2inv : (b ^ 2 : D)⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact hb4)
lemma byb : b * y * b⁻¹ = x⁻¹ := by
  rw [x, mul_inv_rev, b2inv, ainv]; simp [y, pow_two, mul_assoc]

lemma conj_b (z : GaussianInt) : b * t z * b⁻¹ = t (J * z) := by
  have : b * t z * b⁻¹ = (b * x * b⁻¹) ^ z.re * (b * y * b⁻¹) ^ z.im := by
    rw [conj_zpow, conj_zpow, t]; group
  rw [this, bxb, byb, t]
  have e1 : (J * z).re = - z.im := by simp [J]
  have e2 : (J * z).im = z.re := by simp [J]
  rw [e1, e2, inv_zpow', (comm_xy.zpow_zpow _ _).eq]

lemma conj_bk (k : ℕ) (z : GaussianInt) : b ^ k * t z * (b ^ k)⁻¹ = t (J ^ k * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' b k, pow_succ' J k, mul_assoc J, ← conj_b, ← ih]; group

lemma bk_t (k : ℕ) (z : GaussianInt) : b ^ k * t z = t (J ^ k * z) * b ^ k := by
  rw [← conj_bk]; group

lemma a_eq : a = t 1 * b ^ 2 := by
  rw [t_one, mul_assoc, ← pow_add, hb4, mul_one]

lemma normal_form (g : D) : ∃ z, ∃ k : ℕ, g = t z * b ^ k := by
  refine gen_ind (fun g => ∃ z, ∃ k : ℕ, g = t z * b ^ k) ⟨0, 0, by simp [t_zero]⟩ ?_ ?_ g
  · rintro _ ⟨z, k, rfl⟩
    refine ⟨1 + J ^ 2 * z, 2 + k, ?_⟩
    rw [t_add, pow_add]
    nth_rw 1 [a_eq]
    rw [mul_assoc (t 1), ← mul_assoc (b ^ 2), bk_t]; simp only [mul_assoc]
  · rintro _ ⟨z, k, rfl⟩
    refine ⟨J * z, 1 + k, ?_⟩
    have := bk_t 1 z
    rw [pow_one, pow_one] at this
    rw [← mul_assoc, this, pow_add, pow_one, mul_assoc]

/-- the action on the Gaussian integers -/
def B : Equiv.Perm GaussianInt where
  toFun w := J * w
  invFun w := -J * w
  left_inv w := by ext <;> simp [J]
  right_inv w := by ext <;> simp [J]

lemma JJ : J * J = -1 := by ext <;> simp [J]
lemma J2 : J ^ 2 = -1 := by rw [pow_two, JJ]
lemma J4 : J ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, J2]; norm_num

lemma Bpow (k : ℕ) (w : GaussianInt) : (B ^ k) w = J ^ k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ']; simp [B, mul_assoc]

def phi : D →* Equiv.Perm GaussianInt :=
  lift (Equiv.subLeft 1) B (by ext1 w; simp [pow_two])
    (by ext1 w; rw [Bpow, J4]; simp)
    (by
      ext1 w
      have h : ∀ w, ((Equiv.subLeft (1 : GaussianInt)) * B) w = 1 - J * w := fun w => by simp [B]
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply (_ * _) , h, Equiv.Perm.coe_one, id]
      linear_combination (1 - J + J * J * w - w) * JJ)

lemma phi_x : phi x = Equiv.addLeft 1 := by
  ext1 w
  rw [x, map_mul, map_pow, phi, lift_a, lift_b, Equiv.Perm.mul_apply, Bpow, J2]; simp
lemma phi_y : phi y = Equiv.addLeft J := by
  ext1 w
  rw [y, map_mul, map_mul, phi, lift_a, lift_b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [B, Equiv.coe_fn_mk, Equiv.subLeft_apply, Equiv.coe_addLeft]
  linear_combination (-w) * JJ

lemma addLeft_zpow (u w : GaussianInt) (n : ℤ) : ((Equiv.addLeft u) ^ n) w = n * u + w := by
  have hn : ∀ (n : ℕ) (w : GaussianInt), ((Equiv.addLeft u) ^ n) w = n * u + w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ, Equiv.Perm.mul_apply, ih]; simp; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hn]; simp
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, hn]; push_cast; ring

lemma phi_b : phi b = B := lift_b _ _ _ _ _

lemma phi_t (z w : GaussianInt) : phi (t z) w = z + w := by
  rw [t, map_mul, map_zpow, map_zpow, phi_x, phi_y, Equiv.Perm.mul_apply,
    addLeft_zpow, addLeft_zpow]
  ext <;> simp [J]

lemma phi_tb (z w : GaussianInt) (k : ℕ) : phi (t z * b ^ k) w = z + J ^ k * w := by
  rw [map_mul, Equiv.Perm.mul_apply, phi_t, map_pow, phi_b, Bpow]

lemma Jk {k : ℕ} (h : J ^ k = 1) : b ^ k = 1 := by
  have h4 : J ^ (k % 4) = 1 := by
    rw [← h]; nth_rw 2 [← Nat.div_add_mod k 4]; rw [pow_add, pow_mul, J4]; simp
  have : k % 4 = 0 := by
    have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize k % 4 = r at *
    interval_cases r
    · rfl
    all_goals exact absurd h4 (by decide)
  rw [← Nat.div_add_mod k 4, this, pow_add, pow_mul, hb4]; simp

lemma t_eq {z w : GaussianInt} {k : ℕ} (h : t z * b ^ k = t w) : z = w ∧ b ^ k = 1 := by
  have h0 := congrArg (fun f => phi f 0) h
  have h1 := congrArg (fun f => phi f 1) h
  simp only [phi_tb, phi_t] at h0 h1
  have e : z = w := by simpa using h0
  refine ⟨e, Jk ?_⟩
  subst e; simpa using h1

lemma t_inj {z w : GaussianInt} (h : t z = t w) : z = w :=
  (t_eq (k := 0) (by simpa using h)).1

section N
variable (N : Subgroup D) [hN : N.Normal]

/-- the ideal of translations in N -/
def I : Ideal GaussianInt where
  carrier := {z | t z ∈ N}
  zero_mem' := by simp [t_zero, N.one_mem]
  add_mem' {z w} hz hw := by
    simp only [Set.mem_ofPred_eq] at *; rw [t_add]; exact N.mul_mem hz hw
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq] at *
    have key : ∀ (n : ℤ) (w : GaussianInt), t w ∈ N → t (n * w) ∈ N := by
      intro n w hw
      have : t (n * w) = t w ^ n := by
        rw [t, t, (comm_xy.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul]
        simp [mul_comm]
      rw [this]; exact N.zpow_mem hw n
    have e : c • z = (c.re : GaussianInt) * z + (c.im : GaussianInt) * (J * z) := by
      ext <;> simp [J]
    rw [e, t_add]
    refine N.mul_mem (key _ _ hz) (key _ _ ?_)
    rw [← conj_b]; exact hN.conj_mem _ hz _

variable {N}
lemma mem_I {z : GaussianInt} : z ∈ I N ↔ t z ∈ N := Iff.rfl

lemma comm_mem {z : GaussianInt} {k : ℕ} (h : t z * b ^ k ∈ N) (w : GaussianInt) :
    (J ^ k - 1) * w ∈ I N := by
  rw [mem_I]
  have h2 := N.mul_mem h (hN.conj_mem _ (N.inv_mem h) (t w))
  convert h2 using 1
  have : t z * b ^ k * (t w * (t z * b ^ k)⁻¹ * (t w)⁻¹)
      = t z * (b ^ k * t w) * (b ^ k)⁻¹ * (t z)⁻¹ * (t w)⁻¹ := by group
  rw [this, bk_t]
  have : t z * (t (J ^ k * w) * b ^ k) * (b ^ k)⁻¹ * (t z)⁻¹ * (t w)⁻¹
      = t z * t (J ^ k * w) * (t z)⁻¹ * (t w)⁻¹ := by group
  rw [this, ← t_add, ← t_sub, ← t_sub]; congr 1; ring

lemma I_ne (h : N ≠ ⊥) : ∃ z ∈ I N, z ≠ 0 := by
  obtain ⟨g, hg, h1⟩ := N.bot_or_exists_ne_one.resolve_left h
  obtain ⟨z, k, rfl⟩ := normal_form g
  by_cases hk : J ^ k = 1
  · rw [Jk hk, mul_one] at hg h1
    exact ⟨z, hg, fun h => h1 (by rw [h, t_zero])⟩
  · exact ⟨_, comm_mem hg 1, by rw [mul_one]; exact sub_ne_zero.2 hk⟩

lemma finite_of_ne (h : N ≠ ⊥) : Finite (D ⧸ N) := by
  obtain ⟨z, hz, h0⟩ := I_ne h
  have hn : z.norm ≠ 0 := by
    rw [Ne, Zsqrtd.norm_eq_zero_iff (by norm_num) z]; exact h0
  have hnI : (z.norm : GaussianInt) ∈ I N := by
    rw [Zsqrtd.norm_eq_mul_conj]; exact Ideal.mul_mem_right _ _ hz
  set n := z.norm.natAbs with hndef
  have hnpos : NeZero n := ⟨by simpa [hndef] using hn⟩
  let f : Fin n × Fin n × Fin 4 → D ⧸ N := fun p =>
    ((t ⟨(p.1 : ℕ), (p.2.1 : ℕ)⟩ * b ^ (p.2.2 : ℕ) : D) : D ⧸ N)
  refine Finite.of_surjective f ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨w, k, rfl⟩ := normal_form g
  have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hnpos.1
  have hr := Int.emod_nonneg w.re hn0.ne'
  have hr' := Int.emod_lt_of_pos w.re hn0
  have hi := Int.emod_nonneg w.im hn0.ne'
  have hi' := Int.emod_lt_of_pos w.im hn0
  refine ⟨⟨⟨(w.re % n).toNat, by omega⟩, ⟨(w.im % n).toNat, by omega⟩, ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩⟩, ?_⟩
  have hk : b ^ (k % 4) = b ^ k := by
    nth_rw 2 [← Nat.div_add_mod k 4]; rw [pow_add, pow_mul, hb4]; simp
  simp only [f, hk, QuotientGroup.mk_mul]
  congr 1
  symm
  rw [QuotientGroup.eq, ← t_neg, ← t_add, ← mem_I]
  have hnI' : ((n : ℤ) : GaussianInt) ∈ I N := by
    rcases Int.natAbs_eq z.norm with h | h
    · rw [hndef, ← h]; exact hnI
    · have : ((z.norm.natAbs : ℤ)) = - z.norm := by omega
      rw [hndef, this]; push_cast; exact (I N).neg_mem hnI
  have : -w + (⟨((w.re % n).toNat : ℕ), ((w.im % n).toNat : ℕ)⟩ : GaussianInt)
      = (⟨-(w.re / n), -(w.im / n)⟩ : GaussianInt) * ((n : ℤ) : GaussianInt) := by
    have e1 := Int.emod_add_mul_ediv w.re n
    have e2 := Int.emod_add_mul_ediv w.im n
    ext
    · simp [Int.toNat_of_nonneg hr]; linarith
    · simp [Int.toNat_of_nonneg hi]; linarith
  rw [this]; exact (I N).mul_mem_left _ hnI'

end N

lemma infinite_D : Infinite D := Infinite.of_injective t (fun _ _ h => t_inj h)

lemma part1 (N : Subgroup D) [N.Normal] : Infinite (D ⧸ N) ↔ N = ⊥ := by
  constructor
  · intro h
    by_contra hne
    exact not_finite_iff_infinite.2 h (finite_of_ne hne)
  · rintro rfl
    haveI := infinite_D
    exact Infinite.of_injective (QuotientGroup.quotientBot (G := D)).symm (MulEquiv.injective _)

section words
lemma aL (g : D) : a * (a * g) = g := by rw [← mul_assoc, ha, one_mul]
lemma b4' : (b : D) * (b * (b * b)) = 1 := by simpa [pow_succ, mul_assoc] using hb4
lemma bL (g : D) : b * (b * (b * (b * g))) = g := by
  have := congrArg (· * g) b4'
  simpa [mul_assoc] using this
lemma binv' : (b : D)⁻¹ = b * (b * b) := by rw [binv]; simp [pow_succ, mul_assoc]
end words

/-- the subgroup of translations by elements of an ideal -/
def tS (I : Ideal GaussianInt) : Subgroup D where
  carrier := {g | ∃ z ∈ I, g = t z}
  one_mem' := ⟨0, I.zero_mem, t_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, I.add_mem hz hw, (t_add _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, I.neg_mem hz, (t_neg _).symm⟩

lemma mem_tS {I : Ideal GaussianInt} {g : D} : g ∈ tS I ↔ ∃ z ∈ I, g = t z := Iff.rfl

instance (I : Ideal GaussianInt) : (tS I).Normal := by
  constructor
  rintro _ ⟨z, hz, rfl⟩ g
  obtain ⟨w, k, rfl⟩ := normal_form g
  refine ⟨J ^ k * z, I.mul_mem_left _ hz, ?_⟩
  have : t w * b ^ k * t z * (t w * b ^ k)⁻¹ = t w * (b ^ k * t z * (b ^ k)⁻¹) * (t w)⁻¹ := by group
  rw [this, conj_bk, ← t_add, ← t_sub]; congr 1; ring

lemma nc_inl (I : Ideal GaussianInt) : Subgroup.normalClosure (relators (.inl I)) = tS I := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨z, hz, h⟩
    exact ⟨z, hz, h⟩
  · rintro g ⟨z, hz, h⟩
    exact Subgroup.subset_normalClosure ⟨z, hz, h⟩

section Q
variable (K : Subgroup D) [K.Normal]

lemma rep (S : Set (D ⧸ K)) (h1 : 1 ∈ S) (hA : ∀ q ∈ S, (a : D ⧸ K) * q ∈ S)
    (hB : ∀ q ∈ S, (b : D ⧸ K) * q ∈ S) (g : D) : (g : D ⧸ K) ∈ S :=
  gen_ind (fun g => (g : D ⧸ K) ∈ S) h1 (fun _ h => hA _ h) (fun _ h => hB _ h) g

lemma qa : (a : D ⧸ K) * (a : D ⧸ K) = 1 := by
  rw [← QuotientGroup.mk_mul, ha]; rfl
lemma qb : (b : D ⧸ K) * ((b : D ⧸ K) * ((b : D ⧸ K) * (b : D ⧸ K))) = 1 := by
  simp only [← QuotientGroup.mk_mul, b4']; rfl
variable {K}
lemma q1 {g : D} (h : g ∈ K) : (g : D ⧸ K) = 1 := (QuotientGroup.eq_one_iff g).2 h

lemma back {N : Subgroup D} (hK : K ≤ N) {g : D} (hg : g ∈ N) (r : D)
    (h : (g : D ⧸ K) = (r : D ⧸ K)) : r ∈ N := by
  have := N.mul_mem hg (hK (QuotientGroup.eq.1 h))
  simpa using this
end Q

lemma mulL {G : Type*} [Group G] {u v : G} (h : u * v = 1) (g : G) : u * (v * g) = g := by
  rw [← mul_assoc, h, one_mul]

/-- dihedral representatives -/
lemma dih {G : Type*} [Group G] (u v : G) (hu : u * u = 1) (hv : v * v = 1)
    (h : (u * v) ^ 4 = 1) (S : Set G)
    (hS : S = {1, u, v, u * v, v * u, u * (v * u), v * (u * v), u * (v * (u * v))}) :
    1 ∈ S ∧ (∀ q ∈ S, u * q ∈ S) ∧ (∀ q ∈ S, v * q ∈ S) := by
  have e : v * (u * (v * u)) = u * (v * (u * v)) := by
    have h' : (u * (v * (u * v))) * (u * (v * (u * v))) = 1 := by
      simpa [pow_succ, mul_assoc] using h
    have h2 : (u * (v * (u * v))) * (v * (u * (v * u))) = 1 := by
      simp only [mul_assoc, mulL hu, mulL hv, hu]
    exact (mul_left_cancel (h2.trans h'.symm))
  subst hS
  refine ⟨by simp, ?_, ?_⟩
  · rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [mulL hu, hu]
  · rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp [hv]
    · simp
    · simp [mulL hv]
    · simp [e]
    · simp [mulL hv]
    · rw [← e]; simp [mulL hv]

abbrev X (j : Fin 8) : Subgroup D := Subgroup.normalClosure (extraRelators j)

lemma X_le {N : Subgroup D} [N.Normal] {j : Fin 8} (h : extraRelators j ⊆ N) : X j ≤ N :=
  Subgroup.normalClosure_le_normal h

section exist
variable {N : Subgroup D} [hN : N.Normal]

lemma cj {g : D} (h : g ∈ N) (u v : D) (e : u * g * u⁻¹ = v) : v ∈ N := e ▸ hN.conj_mem _ h u

lemma pow_red (k : ℕ) : b ^ k = b ^ (k % 4) := by
  nth_rw 1 [← Nat.div_add_mod k 4]; rw [pow_add, pow_mul, hb4]; simp
lemma J_red (k : ℕ) : J ^ k = J ^ (k % 4) := by
  nth_rw 1 [← Nat.div_add_mod k 4]; rw [pow_add, pow_mul, J4]; simp

lemma shift {z w c : GaussianInt} {k : ℕ} (h : t z * b ^ k ∈ N) (hc : c ∈ I N) (e : w = c + z) :
    t w * b ^ k ∈ N := by
  rw [e, t_add, mul_assoc]; exact N.mul_mem hc h

lemma odd_case {z : GaussianInt} {k : ℕ} (h : t z * b ^ k ∈ N) (hk : k = 1 ∨ k = 3) :
    b ∈ N ∨ a * b ∈ N := by
  have hI : ∀ w, (1 + J) * w ∈ I N := by
    intro w
    rcases hk with rfl | rfl
    · have := comm_mem h (-J * w)
      convert this using 1
      linear_combination w * JJ
    · have := comm_mem h (-w)
      convert this using 1
      linear_combination J * w * JJ
  have hz : ∃ e : GaussianInt, (e = 0 ∨ e = 1) ∧ t e * b ^ k ∈ N := by
    have h2 := Int.emod_add_mul_ediv (z.re + z.im) 2
    rcases Int.emod_two_eq_zero_or_one (z.re + z.im) with h0 | h0
    · refine ⟨0, .inl rfl, shift h (hI (-⟨(z.re + z.im) / 2, (z.re + z.im) / 2 - z.re⟩)) ?_⟩
      ext <;> simp [J] <;> omega
    · refine ⟨1, .inr rfl, shift h (hI (-⟨(z.re + z.im) / 2, (z.re + z.im) / 2 + 1 - z.re⟩)) ?_⟩
      ext <;> simp [J] <;> omega
  obtain ⟨e, he, h⟩ := hz
  rcases he with rfl | rfl
  · left
    rw [t_zero, one_mul] at h
    rcases hk with rfl | rfl
    · simpa using h
    · have := N.inv_mem h
      rwa [← binv, inv_inv] at this
  · right
    rw [t_one] at h
    rcases hk with rfl | rfl
    · refine cj (N.inv_mem h) a _ ?_
      simp [pow_succ, mul_assoc, ainv, binv', aL, bL, ha, b4']
    · convert h using 1
      simp [pow_succ, mul_assoc, bL]

lemma even_case {z : GaussianInt} (h : t z * b ^ 2 ∈ N) :
    b ^ 2 ∈ N ∨ a ∈ N ∨ (a * b) ^ 2 ∈ N := by
  have hI : ∀ w, 2 * w ∈ I N := by
    intro w
    have := comm_mem h (-w)
    convert this using 1
    rw [J2]; ring
  have h2 := Int.emod_add_mul_ediv z.re 2
  have h3 := Int.emod_add_mul_ediv z.im 2
  rcases Int.emod_two_eq_zero_or_one z.re with h0 | h0 <;>
  rcases Int.emod_two_eq_zero_or_one z.im with h1 | h1
  · left
    have := shift (w := 0) h (hI (-⟨z.re / 2, z.im / 2⟩)) (by ext <;> simp <;> omega)
    simpa [t_zero] using this
  · right; left
    have := shift (w := J) h (hI (-⟨z.re / 2, z.im / 2⟩)) (by ext <;> simp [J] <;> omega)
    rw [t_J] at this
    refine cj this b⁻¹ _ ?_
    simp [pow_succ, mul_assoc, ainv, binv', aL, bL, ha, b4']
  · right; left
    have := shift (w := 1) h (hI (-⟨z.re / 2, z.im / 2⟩)) (by ext <;> simp <;> omega)
    rwa [← a_eq] at this
  · right; right
    have := shift (w := 1 - J) h (hI (-⟨z.re / 2, z.im / 2 + 1⟩)) (by ext <;> simp [J] <;> omega)
    convert this using 1
    rw [t_sub, t_one, t_J]
    simp [pow_succ, mul_assoc, ainv, binv', bL]

lemma odd_ex (h : b ∈ N ∨ a * b ∈ N) : ∃ j, N = X j := by
  by_cases hA : a ∈ N
  · have hB : b ∈ N := h.elim id (fun h => by simpa [aL] using N.mul_mem hA h)
    refine ⟨7, le_antisymm ?_ (X_le (by
      rintro g (rfl | rfl)
      · exact hA
      · exact hB))⟩
    intro g _
    have h1 : a ∈ X 7 := Subgroup.subset_normalClosure (Or.inl rfl)
    have h2 : b ∈ X 7 := Subgroup.subset_normalClosure (Or.inr rfl)
    exact gen_ind (fun g => g ∈ X 7) (X 7).one_mem (fun _ h => (X 7).mul_mem h1 h)
      (fun _ h => (X 7).mul_mem h2 h) g
  rcases h with hB | hB
  · have hK : X 5 ≤ N := X_le (by rintro g rfl; exact hB)
    refine ⟨5, le_antisymm ?_ hK⟩
    intro g hg
    have h2 : (b : D ⧸ X 5) = 1 := q1 (Subgroup.subset_normalClosure rfl)
    have := rep (X 5) {1, (a : D ⧸ X 5)} (by simp)
      (by rintro q (rfl | rfl) <;> simp [qa]) (by rintro q (rfl | rfl) <;> simp [h2]) g
    rcases this with h | h
    · exact (QuotientGroup.eq_one_iff g).1 h
    · exact absurd (back hK hg a h) hA
  · have hK : X 6 ≤ N := X_le (by rintro g rfl; exact hB)
    refine ⟨6, le_antisymm ?_ hK⟩
    intro g hg
    have h2 : ((a : D) : D ⧸ X 6) * (b : D ⧸ X 6) = 1 := q1 (Subgroup.subset_normalClosure rfl)
    have h3 : (b : D ⧸ X 6) = (a : D ⧸ X 6) := mul_left_cancel (h2.trans (qa (X 6)).symm)
    have := rep (X 6) {1, (a : D ⧸ X 6)} (by simp)
      (by rintro q (rfl | rfl) <;> simp [qa]) (by rintro q (rfl | rfl) <;> simp [h3, qa]) g
    rcases this with h | h
    · exact (QuotientGroup.eq_one_iff g).1 h
    · exact absurd (back hK hg a h) hA

lemma even_ex (hb : b ∉ N) (hab : a * b ∉ N) (h : b ^ 2 ∈ N ∨ a ∈ N ∨ (a * b) ^ 2 ∈ N) :
    ∃ j, N = X j := by
  by_cases hA : a ∈ N
  · by_cases hB : b ^ 2 ∈ N
    · have hK : X 4 ≤ N := X_le (by
        rintro g (rfl | rfl)
        · exact hA
        · exact hB)
      refine ⟨4, le_antisymm ?_ hK⟩
      intro g hg
      have h1 : (a : D ⧸ X 4) = 1 := q1 (Subgroup.subset_normalClosure (Or.inl rfl))
      have h2 : (b : D ⧸ X 4) * (b : D ⧸ X 4) = 1 := by
        rw [← pow_two]; exact q1 (Subgroup.subset_normalClosure (Or.inr rfl))
      have := rep (X 4) {1, (b : D ⧸ X 4)} (by simp)
        (by rintro q (rfl | rfl) <;> simp [h1]) (by rintro q (rfl | rfl) <;> simp [h2]) g
      rcases this with h | h
      · exact (QuotientGroup.eq_one_iff g).1 h
      · exact absurd (back hK hg b h) hb
    · have hK : X 2 ≤ N := X_le (by rintro g rfl; exact hA)
      refine ⟨2, le_antisymm ?_ hK⟩
      intro g hg
      have h1 : (a : D ⧸ X 2) = 1 := q1 (Subgroup.subset_normalClosure rfl)
      have := rep (X 2) {1, (b : D ⧸ X 2), (b : D ⧸ X 2) * b, (b : D ⧸ X 2) * (b * b)} (by simp)
        (by rintro q (rfl | rfl | rfl | rfl) <;> simp [h1])
        (by rintro q (rfl | rfl | rfl | rfl) <;> simp [qb]) g
      rcases this with h | h | h | h
      · exact (QuotientGroup.eq_one_iff g).1 h
      · exact absurd (back hK hg b h) hb
      · exact absurd (back hK hg (b * b) h) (by rwa [← pow_two])
      · have := N.inv_mem (back hK hg (b * (b * b)) h)
        rw [← binv', inv_inv] at this
        exact absurd this hb
  have hx : a * b ^ 2 ∉ N ∨ b ^ 2 ∈ N := by
    by_cases hB : b ^ 2 ∈ N
    · exact .inr hB
    left; intro hx
    have hC : (a * b) ^ 2 ∈ N := by tauto
    have hy : b * a * b ∈ N := cj hx b _ (by simp [pow_succ, mul_assoc])
    apply hA
    have := N.mul_mem hC (N.inv_mem hy)
    convert this using 1
    simp [pow_succ, mul_assoc]
  by_cases hB : b ^ 2 ∈ N
  · by_cases hC : (a * b) ^ 2 ∈ N
    · have hK : X 3 ≤ N := X_le (by
        rintro g (rfl | rfl)
        · exact hB
        · have := N.mul_mem hC (N.inv_mem hB)
          convert this using 1
          simp [pow_succ, mul_assoc, ainv])
      refine ⟨3, le_antisymm ?_ hK⟩
      intro g hg
      have h2 : (b : D ⧸ X 3) * (b : D ⧸ X 3) = 1 := by
        rw [← pow_two]; exact q1 (Subgroup.subset_normalClosure (Or.inl rfl))
      have h3 : (a : D ⧸ X 3) * (b : D ⧸ X 3) * (a : D ⧸ X 3)⁻¹ * (b : D ⧸ X 3)⁻¹ = 1 :=
        q1 (Subgroup.subset_normalClosure (Or.inr rfl))
      have h4 : (b : D ⧸ X 3) * (a : D ⧸ X 3) = (a : D ⧸ X 3) * (b : D ⧸ X 3) := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h3; exact h3.symm
      have h5 : ∀ q, (b : D ⧸ X 3) * ((a : D ⧸ X 3) * q) = (a : D ⧸ X 3) * ((b : D ⧸ X 3) * q) := by
        intro q; rw [← mul_assoc, h4, mul_assoc]
      have := rep (X 3) {1, (a : D ⧸ X 3), (b : D ⧸ X 3), (a : D ⧸ X 3) * b} (by simp)
        (by rintro q (rfl | rfl | rfl | rfl) <;> simp [qa, mulL (qa (X 3))])
        (by rintro q (rfl | rfl | rfl | rfl) <;> simp [h2, h4, h5]) g
      rcases this with h | h | h | h
      · exact (QuotientGroup.eq_one_iff g).1 h
      · exact absurd (back hK hg a h) hA
      · exact absurd (back hK hg b h) hb
      · exact absurd (back hK hg (a * b) h) hab
    · have hK : X 0 ≤ N := X_le (by rintro g rfl; exact hB)
      refine ⟨0, le_antisymm ?_ hK⟩
      intro g hg
      have h2 : (b : D ⧸ X 0) * (b : D ⧸ X 0) = 1 := by
        rw [← pow_two]; exact q1 (Subgroup.subset_normalClosure rfl)
      obtain ⟨s1, s2, s3⟩ := dih (a : D ⧸ X 0) (b : D ⧸ X 0) (qa _) h2
        (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, hab4]; rfl) _ rfl
      have := rep (X 0) _ s1 s2 s3 g
      rcases this with h | h | h | h | h | h | h | h
      · exact (QuotientGroup.eq_one_iff g).1 h
      · exact absurd (back hK hg a h) hA
      · exact absurd (back hK hg b h) hb
      · exact absurd (back hK hg (a * b) h) hab
      · exact absurd (cj (back hK hg (b * a) h) a _ (by simp [mul_assoc])) hab
      · exact absurd (cj (back hK hg (a * (b * a)) h) a _ (by simp [mul_assoc, ainv, aL, ha])) hb
      · have h6 := cj (back hK hg (b * (a * b)) h) b⁻¹ (a * b ^ 2) (by simp [mul_assoc, pow_two])
        have := N.mul_mem h6 (N.inv_mem hB)
        rw [mul_inv_cancel_right] at this
        exact absurd this hA
      · exact absurd (back hK hg (a * (b * (a * b))) h) (by
          convert hC using 2; simp [pow_two, mul_assoc])
  · have hC : (a * b) ^ 2 ∈ N := by tauto
    have hx := hx.resolve_right hB
    have hK : X 1 ≤ N := X_le (by rintro g rfl; exact hC)
    refine ⟨1, le_antisymm ?_ hK⟩
    intro g hg
    have h2 : ((a * b : D) : D ⧸ X 1) * ((a * b : D) : D ⧸ X 1) = 1 := by
      rw [← pow_two]; exact q1 (Subgroup.subset_normalClosure rfl)
    have eb : (b : D ⧸ X 1) = (a : D ⧸ X 1) * ((a * b : D) : D ⧸ X 1) := by
      rw [← QuotientGroup.mk_mul, aL]
    obtain ⟨s1, s2, s3⟩ := dih (a : D ⧸ X 1) ((a * b : D) : D ⧸ X 1) (qa _) h2
      (by rw [← eb, ← QuotientGroup.mk_pow, hb4]; rfl) _ rfl
    have := rep (X 1) _ s1 s2 (fun q hq => by rw [eb, mul_assoc]; exact s2 _ (s3 _ hq)) g
    rcases this with h | h | h | h | h | h | h | h
    · exact (QuotientGroup.eq_one_iff g).1 h
    · exact absurd (back hK hg a h) hA
    · exact absurd (back hK hg (a * b) h) hab
    · exact absurd (back hK hg (a * (a * b)) h) (by rwa [aL])
    · exact absurd (cj (back hK hg (a * b * a) h) a _ (by simp [mul_assoc, ainv, aL, ha])) hb
    · exact absurd (cj (back hK hg (a * (a * b * a)) h) a _ (by simp [mul_assoc, aL])) hab
    · exact absurd (back hK hg (a * b * (a * (a * b))) h) (by
        convert hx using 2; simp [pow_two, mul_assoc, aL])
    · exact absurd (back hK hg (a * (a * b * (a * (a * b)))) h) (by
        convert hB using 2; simp [pow_two, mul_assoc, aL])

lemma existence (N : Subgroup D) [N.Normal] : ∃ k, N = Subgroup.normalClosure (relators k) := by
  by_cases hT : ∀ z k, t z * b ^ k ∈ N → b ^ k = 1
  · refine ⟨.inl (I N), ?_⟩
    rw [nc_inl]
    ext g
    constructor
    · intro hg
      obtain ⟨z, k, rfl⟩ := normal_form g
      have := hT z k hg
      rw [this, mul_one] at hg ⊢
      exact ⟨z, hg, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  · push Not at hT
    obtain ⟨z, k, h, h1⟩ := hT
    suffices ∃ j, N = X j by
      obtain ⟨j, hj⟩ := this; exact ⟨.inr j, hj⟩
    by_cases ho : b ∈ N ∨ a * b ∈ N
    · exact odd_ex ho
    · have h' := h
      rw [pow_red] at h' h1
      have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize k % 4 = r at *
      push Not at ho
      interval_cases r
      · simp at h1
      · exact absurd (odd_case h' (.inl rfl)) (by tauto)
      · exact even_ex ho.1 ho.2 (even_case h')
      · exact absurd (odd_case h' (.inr rfl)) (by tauto)
end exist

section uniq
abbrev E := DihedralGroup 4
open DihedralGroup in
def U : Fin 8 → E := ![sr 0, sr 0, 1, sr 0, 1, sr 0, sr 0, 1]
open DihedralGroup in
def V : Fin 8 → E := ![sr 1, r 1, r 1, sr 2, sr 0, 1, sr 0, 1]

def f (j : Fin 8) : D →* E := lift (U j) (V j) (by revert j; decide) (by revert j; decide)
  (by revert j; decide)
lemma fa (j) : f j a = U j := lift_a _ _ _ _ _
lemma fb (j) : f j b = V j := lift_b _ _ _ _ _

/-- the relators of index i hold for u, v -/
def hold (i : Fin 8) (u v : E) : Bool :=
  (![decide (v ^ 2 = 1), decide ((u * v) ^ 2 = 1), decide (u = 1),
    decide (v ^ 2 = 1 ∧ u * v * u⁻¹ * v⁻¹ = 1), decide (u = 1 ∧ v ^ 2 = 1), decide (v = 1),
    decide (u * v = 1), decide (u = 1 ∧ v = 1)] : Fin 8 → Bool) i

lemma hold_iff (i j : Fin 8) : hold i (U j) (V j) = true ↔ ∀ g ∈ extraRelators i, f j g = 1 := by
  fin_cases i <;> simp [hold, extraRelators, fa, fb]

lemma kill (j : Fin 8) : X j ≤ (f j).ker := by
  apply Subgroup.normalClosure_le_normal
  intro g hg
  have hj : ∀ j, hold j (U j) (V j) = true := by decide
  exact (hold_iff j j).1 (hj j) g hg

lemma X_inj {i j : Fin 8} (h : X i = X j) : i = j := by
  have h1 : hold i (U j) (V j) = true := (hold_iff i j).2 fun g hg =>
    kill j (h ▸ Subgroup.subset_normalClosure hg)
  have h2 : hold j (U i) (V i) = true := (hold_iff j i).2 fun g hg =>
    kill i (h ▸ Subgroup.subset_normalClosure hg)
  revert i j
  have : ∀ i j, hold i (U j) (V j) = true → hold j (U i) (V i) = true → i = j := by decide
  intro i j _ h1 h2; exact this i j h1 h2

lemma bk_ne {k : ℕ} (hk : J ^ k ≠ 1) : b ^ k ≠ 1 := by
  intro h
  have := phi_tb 0 1 k
  rw [h, t_zero] at this
  apply hk; simpa using this.symm

lemma notT (j : Fin 8) : ∃ g ∈ extraRelators j, ∃ z, ∃ k : ℕ, g = t z * b ^ k ∧ J ^ k ≠ 1 := by
  have e1 : b ^ 2 = t 0 * b ^ 2 := by simp [t_zero]
  have e2 : (a * b) ^ 2 = t (1 - J) * b ^ 2 := by
    rw [t_sub, t_one, t_J]; simp [pow_succ, mul_assoc, ainv, binv', bL]
  have e3 : b = t 0 * b ^ 1 := by simp [t_zero]
  have e4 : a * b = t 1 * b ^ 3 := by rw [t_one]; simp [pow_succ, mul_assoc, bL]
  have n2 : J ^ 2 ≠ 1 := by decide
  have n1 : J ^ 1 ≠ 1 := by decide
  have n3 : J ^ 3 ≠ 1 := by decide
  fin_cases j
  · exact ⟨_, rfl, _, _, e1, n2⟩
  · exact ⟨_, rfl, _, _, e2, n2⟩
  · exact ⟨_, rfl, _, _, a_eq, n2⟩
  · exact ⟨_, Or.inl rfl, _, _, e1, n2⟩
  · exact ⟨_, Or.inl rfl, _, _, a_eq, n2⟩
  · exact ⟨_, rfl, _, _, e3, n1⟩
  · exact ⟨_, rfl, _, _, e4, n3⟩
  · exact ⟨_, Or.inl rfl, _, _, a_eq, n2⟩

lemma tS_ne (I : Ideal GaussianInt) (j : Fin 8) : tS I ≠ X j := by
  intro h
  obtain ⟨g, hg, z, k, e, hk⟩ := notT j
  have : g ∈ tS I := h ▸ Subgroup.subset_normalClosure hg
  obtain ⟨w, _, hw⟩ := this
  exact bk_ne hk (t_eq (e.symm.trans hw)).2

lemma tS_inj {I I' : Ideal GaussianInt} (h : tS I = tS I') : I = I' := by
  have key : ∀ {I I' : Ideal GaussianInt}, tS I = tS I' → I ≤ I' := by
    intro I I' h z hz
    have : t z ∈ tS I' := h ▸ (⟨z, hz, rfl⟩ : t z ∈ tS I)
    obtain ⟨w, hw, e⟩ := this
    rwa [t_inj e]
  exact le_antisymm (key h) (key h.symm)

lemma inj : Function.Injective (fun k => Subgroup.normalClosure (relators k)) := by
  rintro (I | i) (I' | j) h
  · simp only [nc_inl] at h; rw [tS_inj h]
  · simp only [nc_inl] at h; exact absurd h (tS_ne I j)
  · simp only [nc_inl] at h; exact absurd h.symm (tS_ne I' i)
  · rw [X_inj h]
end uniq

end OMA.P_mo_57310_c2

theorem OMA.solution : type_of% @OMA.S_mo_57310_c2.main := by
  refine ⟨fun N _ => OMA.P_mo_57310_c2.part1 N, fun N _ => ?_⟩
  obtain ⟨k, hk⟩ := OMA.P_mo_57310_c2.existence N
  exact ⟨k, hk, fun k' hk' => OMA.P_mo_57310_c2.inj (hk'.symm.trans hk)⟩
