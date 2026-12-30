import OMAStatements.S_mo_359456_c2

namespace OMA.P_mo_359456_c2
open OMA.S_mo_359456_c2 CategoryTheory

/-- the support of the staircase -/
abbrev Supp (p q : ℤ) : Prop := 1 ≤ q ∧ (p + q = 1 ∨ p + q = 0)

def Sq (p q : ℤ) : Submodule ℤ ℤ where
  carrier := {x | ¬ Supp p q → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun hx hy h => by simp [hx h, hy h]
  smul_mem' := fun r x hx h => by simp [hx h]

def phi (p q p' q' : ℤ) (c : Prop) [Decidable c] (a : ℤ) : Sq p q →ₗ[ℤ] Sq p' q' where
  toFun x := ⟨if Supp p' q' ∧ c then a * x.1 else 0, fun h => by rw [if_neg (fun h' => h h'.1)]⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    split_ifs <;> ring
  map_smul' r x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma phi_val (p q p' q' : ℤ) (c : Prop) [Decidable c] (a : ℤ) (x : Sq p q) :
    (phi p q p' q' c a x).1 = if Supp p' q' ∧ c then a * x.1 else 0 := rfl

lemma phi_zero (p q p' q' : ℤ) (c : Prop) [Decidable c] (a : ℤ) (h : ¬ c) :
    phi p q p' q' c a = 0 := by
  ext x
  rw [phi_val, if_neg (fun h' => h h'.2)]; rfl

lemma phi_comp (p q p' q' p'' q'' : ℤ) (c c' : Prop) [Decidable c] [Decidable c'] (a a' : ℤ)
    (h : ¬ (c ∧ c')) : (phi p' q' p'' q'' c' a') ∘ₗ (phi p q p' q' c a) = 0 := by
  ext x
  rw [LinearMap.comp_apply, phi_val, phi_val]
  by_cases h1 : c
  · rw [if_neg (fun h' => h ⟨h1, h'.2⟩)]; rfl
  · rw [if_neg (show ¬ (Supp p' q' ∧ c) from fun h' => h1 h'.2)]; simp

lemma phi_comp' (p q p' q' p'' q'' : ℤ) (c c' : Prop) [Decidable c] [Decidable c'] (a a' : ℤ)
    (h : ¬ (c ∧ c')) : ModuleCat.ofHom (phi p q p' q' c a) ≫
      ModuleCat.ofHom (phi p' q' p'' q'' c' a') = 0 := by
  rw [← ModuleCat.ofHom_comp, phi_comp _ _ _ _ _ _ _ _ _ _ h]; rfl

def col (p : ℤ) : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) where
  X q := ModuleCat.of ℤ (Sq p q)
  d q q' := ModuleCat.ofHom (phi p q p q' (q' + 1 = q ∧ p + q = 1) (-(p.negOnePow : ℤ) * 3))
  shape q q' h := by
    rw [phi_zero _ _ _ _ _ _ (fun h' => h h'.1)]; rfl
  d_comp_d' i j k _ _ := by
    rw [← ModuleCat.ofHom_comp, phi_comp _ _ _ _ _ _ _ _ _ _ (by omega)]; rfl

def Cx : DoubleComplex ℤ where
  X p := col p
  d p p' :=
    { f := fun q => ModuleCat.ofHom (phi p q p' q (p' + 1 = p ∧ p + q = 1) 1)
      comm' := fun i j _ => by
        dsimp only [col]
        rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, phi_comp _ _ _ _ _ _ _ _ _ _ (by omega),
          phi_comp _ _ _ _ _ _ _ _ _ _ (by omega)] }
  shape p p' h := by
    ext q : 1
    dsimp only
    rw [phi_zero _ _ _ _ _ _ (fun h' => h h'.1)]; rfl
  d_comp_d' i j k _ _ := by
    ext q : 1
    rw [HomologicalComplex.comp_f]
    exact phi_comp' i q j q k q (j + 1 = i ∧ i + q = 1) (k + 1 = j ∧ j + q = 1) 1 1 (by omega)

/-- the integer at a place -/
def v (x : Fam Cx) (p q : ℤ) : ℤ := Subtype.val (p := fun y => y ∈ Sq p q) (x p q)

lemma v_ext {x y : Fam Cx} (h : ∀ p q, v x p q = v y p q) : x = y := by
  funext p q; exact Subtype.ext (h p q)

lemma v_supp (x : Fam Cx) (p q : ℤ) (h : ¬ Supp p q) : v x p q = 0 :=
  (show v x p q ∈ Sq p q from Subtype.property (p := fun y => y ∈ Sq p q) (x p q)) h

lemma v_zero_iff (x : Fam Cx) (p q : ℤ) : x p q = 0 ↔ v x p q = 0 :=
  ⟨fun h => by rw [v, h]; rfl, fun h => Subtype.ext h⟩

lemma v_add (x y : Fam Cx) (p q : ℤ) : v (x + y) p q = v x p q + v y p q := rfl
lemma v_sub (x y : Fam Cx) (p q : ℤ) : v (x - y) p q = v x p q - v y p q := rfl

lemma v_D (x : Fam Cx) (p q : ℤ) : v (totD Cx x) p q =
    if 1 ≤ q ∧ p + q = 0 then v x (p + 1) q - 3 * v x p (q + 1) else 0 := by
  have h : v (totD Cx x) p q =
      (if Supp p q ∧ (p + 1 = p + 1 ∧ p + 1 + q = 1) then 1 * v x (p + 1) q else 0) +
      (p.negOnePow : ℤ) * (if Supp p q ∧ (q + 1 = q + 1 ∧ p + (q + 1) = 1) then
        (-(p.negOnePow : ℤ) * 3) * v x p (q + 1) else 0) := rfl
  rw [h]
  have hs : (p.negOnePow : ℤ) * (p.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  by_cases hc : 1 ≤ q ∧ p + q = 0
  · rw [if_pos hc, if_pos (by omega), if_pos (by omega)]
    linear_combination (-3 * v x p (q + 1)) * hs
  · rw [if_neg hc, if_neg (by omega), if_neg (by omega)]; simp

/-- build a family from integers -/
def mk (f : ℤ → ℤ → ℤ) : Fam Cx := fun p q =>
  (⟨if Supp p q then f p q else 0, fun h => if_neg h⟩ : Sq p q)

lemma v_mk (f : ℤ → ℤ → ℤ) (p q : ℤ) : v (mk f) p q = if Supp p q then f p q else 0 := rfl

lemma mem_tot (n : ℤ) (x : Fam Cx) : x ∈ tot Cx n ↔ ∀ p q, p + q ≠ n → v x p q = 0 :=
  forall_congr' fun p => forall_congr' fun q => imp_congr_right fun _ => v_zero_iff x p q

lemma mem_col (k : ℤ) (x : Fam Cx) : x ∈ columnsLE Cx k ↔ ∀ p q, k < p → v x p q = 0 :=
  forall_congr' fun p => forall_congr' fun q => imp_congr_right fun _ => v_zero_iff x p q

lemma mem_fil (n k : ℤ) (x : Fam Cx) : x ∈ totFil Cx n k ↔ x ∈ tot Cx n ∧ x ∈ columnsLE Cx k :=
  Iff.rfl

/-- everything lives in columns `≤ 0` -/
lemma col_all (k : ℤ) (hk : 0 ≤ k) (x : Fam Cx) : x ∈ columnsLE Cx k := by
  rw [mem_col]; intro p q h; exact v_supp x p q (by omega)

lemma D_tot (n : ℤ) (x : Fam Cx) (hx : x ∈ tot Cx (n + 1)) : totD Cx x ∈ tot Cx n := by
  rw [mem_tot] at *
  intro p q h
  rw [v_D, hx _ _ (by omega), hx _ _ (by omega)]; simp

lemma tot_triv (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) (x : Fam Cx) (hx : x ∈ tot Cx n) : x = 0 := by
  apply v_ext
  intro p q
  by_cases h : p + q = n
  · rw [v_supp x p q (by omega)]; rfl
  · rw [(mem_tot n x).1 hx p q h]; rfl

/-- the solution of `y (j+1) = 3 y j + x j` that vanishes at `k+1` and below -/
def sol (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => 3 * sol g m + g m

lemma approx (k : ℤ) (x : Fam Cx) (hx : x ∈ tot Cx 0) :
    ∃ y ∈ tot Cx 1, x - totD Cx y ∈ totFil Cx 0 k := by
  let g : ℕ → ℤ := fun m => v x (k + 1 + m) (-(k + 1 + m))
  let y : Fam Cx := mk fun p q => if p + q = 1 then sol g (p - (k + 1)).toNat else 0
  have hy : y ∈ tot Cx 1 := by
    rw [mem_tot]; intro p q h
    rw [v_mk, if_neg h]; simp
  refine ⟨y, hy, ?_, ?_⟩
  · exact Submodule.sub_mem _ hx (D_tot 0 y hy)
  · change _ ∈ columnsLE Cx k
    rw [mem_col]
    intro p q hp
    rw [v_sub, v_D]
    by_cases hc : 1 ≤ q ∧ p + q = 0
    · rw [if_pos hc, v_mk, v_mk, if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = k + 1 + m := ⟨(p - (k + 1)).toNat, by omega⟩
      obtain rfl : q = -(k + 1 + m) := by omega
      have e1 : (k + 1 + (m : ℤ) + 1 - (k + 1)).toNat = m + 1 := by omega
      have e2 : (k + 1 + (m : ℤ) - (k + 1)).toNat = m := by omega
      rw [e1, e2]
      simp only [sol, g]; ring
    · rw [if_neg hc]
      by_cases h : p + q = 0
      · rw [v_supp x p q (by omega)]; rfl
      · rw [(mem_tot 0 x).1 hx p q h]; rfl

/-- divisibility along the first diagonal -/
lemma dvd_of_D (x : Fam Cx) (p : ℤ) (hp : p ≤ 0) (r : ℕ)
    (h : ∀ j, p - r ≤ j → j < p → v (totD Cx x) j (-j) = 0) :
    v x p (1 - p) = 3 ^ r * v x (p - r) (1 - (p - r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih (fun j h1 h2 => h j (by push_cast; omega) h2)]
    have := h (p - (r + 1 : ℕ)) (by omega) (by push_cast; omega)
    rw [v_D, if_pos (by push_cast; omega)] at this
    have e1 : p - ((r + 1 : ℕ) : ℤ) + 1 = p - r := by push_cast; ring
    have e2 : -(p - ((r + 1 : ℕ) : ℤ)) = 1 - (p - r) := by push_cast; ring
    have e3 : -(p - ((r + 1 : ℕ) : ℤ)) + 1 = 1 - (p - ((r + 1 : ℕ) : ℤ)) := by ring
    rw [e1, e3, e2] at this
    rw [pow_succ]
    linear_combination 3 ^ r * this

lemma zero_of_dvd (a : ℤ) (h : ∀ r : ℕ, (3 : ℤ) ^ r ∣ a) : a = 0 := by
  by_contra ha
  have h1 := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 (h a.natAbs))
  have h2 : a.natAbs < 3 ^ a.natAbs := Nat.lt_pow_self (by norm_num)
  have h3 : (a.natAbs : ℤ) < 3 ^ a.natAbs := by exact_mod_cast h2
  rw [Int.abs_eq_natAbs] at h1
  omega

lemma z_le_b (n p : ℤ) : zInf Cx n p ≤ bInf Cx n p := by
  intro x hx
  rw [zInf, Submodule.mem_iInf] at hx
  have hxp : x ∈ totFil Cx n p := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hx 0)
    refine Submodule.add_mem _ ha.1 ⟨hb.1, ?_⟩
    change b ∈ columnsLE Cx p
    rw [mem_col]
    exact fun i j h => (mem_col _ _).1 hb.2 i j (by omega)
  by_cases hp : 0 < p
  · exact Submodule.mem_sup_right ⟨hxp.1, col_all _ (by omega) x⟩
  by_cases h0 : n = 0
  · subst h0
    obtain ⟨y, hy, hf⟩ := approx (p - 1) x hxp.1
    have hD : totD Cx y ∈ totFil Cx 0 p := by
      have : totD Cx y = x - (x - totD Cx y) := by abel
      rw [this]
      refine Submodule.sub_mem _ hxp ⟨hf.1, ?_⟩
      change _ ∈ columnsLE Cx p
      rw [mem_col]
      exact fun i j h => (mem_col _ _).1 hf.2 i j (by omega)
    have : x = totD Cx y + (x - totD Cx y) := by abel
    rw [this]
    refine Submodule.add_mem_sup ?_ hf
    refine Submodule.mem_iSup_of_mem (-p).toNat (Submodule.mem_map_of_mem ⟨⟨hy, ?_⟩, ?_⟩)
    · exact col_all _ (by omega) y
    · change totD Cx y ∈ totFil Cx _ _
      convert hD using 1
      ring
  by_cases h1 : n = 1
  · subst h1
    refine Submodule.mem_sup_right ⟨hxp.1, ?_⟩
    change x ∈ columnsLE Cx (p - 1)
    rw [mem_col]
    intro i j hij
    by_cases hi : p < i
    · exact (mem_col _ _).1 hxp.2 i j hi
    obtain rfl : i = p := by omega
    by_cases hs : i + j = 1
    · obtain rfl : j = 1 - i := by omega
      apply zero_of_dvd
      intro r
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hx (r + 1))
      have hb0 : v b i (1 - i) = 0 := (mem_col _ _).1 hb.2 _ _ (by omega)
      rw [← hab, v_add, hb0, add_zero]
      refine ⟨_, dvd_of_D a i (by omega) r fun l h1 h2 => ?_⟩
      exact (mem_col _ _).1 ha.2.2 _ _ (by push_cast; omega)
    · exact (mem_tot 1 x).1 hxp.1 _ _ hs
  · rw [tot_triv n h0 h1 x hxp.1]; exact Submodule.zero_mem _

lemma subs_E (n p : ℤ) : Subsingleton (EInf Cx n p) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]
  exact z_le_b n p

lemma cycles_one (x : Fam Cx) (hx : x ∈ cycles Cx 1) : x = 0 := by
  apply v_ext
  intro p q
  change v x p q = 0
  by_cases h : p + q = 1
  · by_cases hp : p ≤ 0
    · obtain rfl : q = 1 - p := by omega
      apply zero_of_dvd
      intro r
      refine ⟨_, dvd_of_D x p hp r fun l _ _ => ?_⟩
      rw [LinearMap.mem_ker.1 hx.2]; rfl
    · exact v_supp x p q (by omega)
  · exact (mem_tot 1 x).1 hx.1 p q h

lemma induced_top (n k : ℤ) : inducedFil Cx n k = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  by_cases h0 : n = 0
  · subst h0
    obtain ⟨y, hy, hf⟩ := approx k x hx.1
    have hb : totD Cx y ∈ boundaries Cx 0 := Submodule.mem_map_of_mem hy
    have hDc : totD Cx y ∈ cycles Cx 0 := by
      refine ⟨D_tot 0 y hy, LinearMap.mem_ker.2 (v_ext fun p q => ?_)⟩
      rw [v_D]
      split_ifs with h
      · rw [v_D, v_D, if_neg (by omega), if_neg (by omega)]; rfl
      · rfl
    refine ⟨⟨x, hx⟩ - ⟨_, hDc⟩, hf, ?_⟩
    rw [map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero _).2 hb
  · have : x = 0 := by
      by_cases h1 : n = 1
      · subst h1; exact cycles_one x hx
      · exact tot_triv n h0 h1 x hx.1
    subst this
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rfl

lemma weak : WeaklyConverges Cx (inducedFil Cx) := by
  refine ⟨fun n a b _ => by rw [induced_top, induced_top], fun p q => ?_⟩
  have h1 := subs_E (p + q) p
  have h2 : Subsingleton (Gr (inducedFil Cx (p + q)) p) := by
    rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top,
      induced_top, induced_top]
  exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

lemma H_ne : ∃ z : H Cx 0, z ≠ 0 := by
  let x : Fam Cx := mk fun p q => if p + q = 0 then 1 else 0
  have hx : x ∈ cycles Cx 0 := by
    refine ⟨(mem_tot _ _).2 fun p q h => ?_, LinearMap.mem_ker.2 (v_ext fun p q => ?_)⟩
    · rw [v_mk, if_neg h]; simp
    · rw [v_D]
      split_ifs with h
      · rw [v_mk, v_mk, if_neg (show ¬ (p + 1 + q = 0) by omega),
          if_neg (show ¬ (p + (q + 1) = 0) by omega)]; simp; rfl
      · rfl
  refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, fun h => ?_⟩
  obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  replace hy : totD Cx y = x := hy
  have key : ∀ m : ℕ, 2 * v y 0 1 + 1 = 3 ^ m * (2 * v y (-m) (m + 1) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : v (totD Cx y) (-(m + 1)) (m + 1) = 1 := by
        rw [hy, v_mk, if_pos (by omega), if_pos (by omega)]
      rw [v_D, if_pos (by omega)] at h1
      have e : -((m : ℤ) + 1) + 1 = -m := by ring
      rw [e] at h1
      push_cast
      rw [ih, pow_succ]
      linear_combination 2 * 3 ^ m * h1
  have := zero_of_dvd _ fun r => ⟨_, key r⟩
  omega

lemma not_approaches : ¬ Approaches Cx := by
  rintro ⟨F, ⟨hm, hiso⟩, hF⟩
  obtain ⟨z, hz⟩ := H_ne
  have step : ∀ p, F 0 p ≤ F 0 (p - 1) := by
    intro p
    obtain ⟨e⟩ := hiso p (-p)
    have h1 := subs_E (p + -p) p
    have h2 : Subsingleton (Gr (F (p + -p)) p) := e.symm.injective.subsingleton
    rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top] at h2
    have e0 : p + -p = 0 := by ring
    rwa [e0] at h2
  have mono : Monotone (F 0) := hm 0
  obtain ⟨hU, hI⟩ := hF 0
  have hzU : z ∈ ⋃ k, (F 0 k : Set (H Cx 0)) := hU ▸ Set.mem_univ z
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hzU
  have down : ∀ m : ℕ, z ∈ F 0 (k - m) := by
    intro m
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      have := step _ ih
      rwa [show k - (m : ℤ) - 1 = k - ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hzI : z ∈ ⋂ k, (F 0 k : Set (H Cx 0)) := by
    refine Set.mem_iInter.2 fun j => ?_
    exact mono (show k - ((k - j).toNat : ℤ) ≤ j by omega) (down (k - j).toNat)
  rw [hI] at hzI
  exact hz hzI

end OMA.P_mo_359456_c2

open OMA.S_mo_359456_c2 OMA.P_mo_359456_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359456_c2.main) := by
  intro h
  refine not_approaches (h ℤ Cx (fun p q hp hq => ?_) weak)
  have : Subsingleton (Sq p q) := ⟨fun a b => Subtype.ext
    ((a.2 (by omega)).trans (b.2 (by omega)).symm)⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Sq p q))
