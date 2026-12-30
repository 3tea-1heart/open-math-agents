import OMAStatements.S_arxiv_2304_09747_c2

namespace OMA.P_arxiv_2304_09747_c2

open OMA.S_arxiv_2304_09747_c2
open scoped Quandles

/-- The Takasaki quandle of an abelian group: `x ◃ y = 2 x - y`. -/
abbrev tak (A : Type) [AddCommGroup A] : Quandle A where
  act x y := x + x - y
  self_distrib := by intro x y z; abel
  invAct x y := x + x - y
  left_inv := by intro x y; simp
  right_inv := by intro x y; simp
  fix := by intro x; simp

/-- A subgroup with nontrivial divisible quotient has no complement in the Takasaki quandle. -/
theorem core {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (hdiv : ∀ n : ℤ, n ≠ 0 → ∀ a : A, ∃ b : A, ∃ h ∈ H, a = n • b + h)
    (C : Set A) (hC : ∀ x ∈ C, ∀ y ∈ C, x + x - y ∈ C) (hd : ∀ x ∈ C, x ∉ H)
    (hgen : ∀ B : AddSubgroup A, H ≤ B → C ⊆ B → ∀ a, a ∈ B) (a₀ : A) (ha₀ : a₀ ∉ H) : False := by
  obtain ⟨c, hc⟩ : C.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ha₀ (hgen H le_rfl (by simp [hne]) a₀)
  set E : AddSubgroup A := AddSubgroup.closure {d | ∃ x ∈ C, ∃ y ∈ C, d = x - y} with hE
  have key : ∀ e ∈ E, ∀ x ∈ C, x + (e + e) ∈ C ∧ x - (e + e) ∈ C := by
    intro e he
    induction he using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hd
      intro x hx
      constructor
      · have := hC u hu _ (hC v hv x hx)
        convert this using 1; abel
      · have := hC v hv _ (hC u hu x hx)
        convert this using 1; abel
    | zero => intro x hx; simpa using hx
    | add d e _ _ h1 h2 =>
      intro x hx
      constructor
      · have := (h2 _ (h1 x hx).1).1
        convert this using 1; abel
      · have := (h2 _ (h1 x hx).2).2
        convert this using 1; abel
    | neg d _ h1 =>
      intro x hx
      constructor
      · have := (h1 x hx).2
        convert this using 1; abel
      · have := (h1 x hx).1
        convert this using 1; abel
  have hCE : ∀ x ∈ C, x - c ∈ E := fun x hx => AddSubgroup.subset_closure ⟨x, hx, c, hc, rfl⟩
  have all1 : ∀ a, ∃ h ∈ H, ∃ e ∈ E, ∃ k : ℤ, a = h + e + k • c := by
    intro a
    have := hgen ((H ⊔ E) ⊔ AddSubgroup.zmultiples c) (le_sup_left.trans le_sup_left) (by
      intro x hx
      have h1 : x - c ∈ (H ⊔ E) ⊔ AddSubgroup.zmultiples c :=
        (le_sup_right.trans le_sup_left : E ≤ _) (hCE x hx)
      have h2 : c ∈ (H ⊔ E) ⊔ AddSubgroup.zmultiples c :=
        (le_sup_right : AddSubgroup.zmultiples c ≤ _) (AddSubgroup.mem_zmultiples c)
      simpa using add_mem h1 h2) a
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 this
    obtain ⟨h, hh, e, he, rfl⟩ := AddSubgroup.mem_sup.1 hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨h, hh, e, he, k, rfl⟩
  have hc1 : ∃ n : ℤ, n ≠ 0 ∧ n • c ∈ H ⊔ E := by
    obtain ⟨b, h, hh, hb⟩ := hdiv 2 two_ne_zero c
    obtain ⟨h', hh', e, he, k, hk⟩ := all1 b
    refine ⟨1 - 2 * k, by omega, ?_⟩
    have : (1 - 2 * k) • c = ((2 : ℤ) • h' + h) + (2 : ℤ) • e := by
      have h3 : c = (2 : ℤ) • (h' + e + k • c) + h := by rw [← hk]; exact hb
      calc (1 - 2 * k) • c = c - (2 * k) • c := by rw [sub_smul, one_smul]
        _ = ((2 : ℤ) • (h' + e + k • c) + h) - (2 * k) • c := by rw [← h3]
        _ = _ := by module
    rw [this]
    exact AddSubgroup.add_mem_sup (add_mem (zsmul_mem hh' _) hh) (zsmul_mem he _)
  have hc2 : c ∈ H ⊔ E := by
    obtain ⟨n, hn, hnc⟩ := hc1
    obtain ⟨b, h, hh, hb⟩ := hdiv n hn c
    obtain ⟨h', hh', e, he, k, hk⟩ := all1 b
    have : c = (n • h' + h + n • e) + k • (n • c) := by
      calc c = n • (h' + e + k • c) + h := by rw [← hk]; exact hb
        _ = _ := by module
    rw [this]
    exact add_mem (AddSubgroup.add_mem_sup (add_mem (zsmul_mem hh' _) hh) (zsmul_mem he _))
      (zsmul_mem hnc _)
  obtain ⟨b, h, hh, hb⟩ := hdiv 2 two_ne_zero c
  have hbm : b ∈ H ⊔ E := hgen _ le_sup_left (by
    intro x hx
    have h1 : x - c ∈ H ⊔ E := (le_sup_right : E ≤ _) (hCE x hx)
    simpa using add_mem h1 hc2) b
  obtain ⟨h', hh', e, he, rfl⟩ := AddSubgroup.mem_sup.1 hbm
  apply hd _ (key e he c hc).2
  have : c - (e + e) = (2 : ℤ) • h' + h := by
    rw [sub_eq_iff_eq_add]
    calc c = (2 : ℤ) • (h' + e) + h := hb
      _ = _ := by module
  rw [this]
  exact add_mem (zsmul_mem hh' _) hh

/-- The reduction maps `ℤ/3^j → ℤ/3^i`. -/
def red (i j : ℕ) (h : i ≤ j) : ZMod (3 ^ j) →+* ZMod (3 ^ i) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ i))

/-- The inverse system of the Takasaki quandles of `ℤ/3^i`. -/
def sys : InverseSystem ℕ where
  Q i := ZMod (3 ^ i)
  quandle i := tak (ZMod (3 ^ i))
  finite i := by
    haveI : NeZero (3 ^ i) := ⟨by positivity⟩
    infer_instance
  map i j h :=
    letI := tak (ZMod (3 ^ i))
    letI := tak (ZMod (3 ^ j))
    { toFun := red i j h
      map_act' := by
        intro x y
        change red i j h (x + x - y) = red i j h x + red i j h x - red i j h y
        simp }
  map_id i x := by
    change red i i le_rfl x = x
    exact congrArg (fun g : ZMod (3 ^ i) →+* ZMod (3 ^ i) => g x) (Subsingleton.elim _ (RingHom.id _))
  map_comp i j k hij hjk x := by
    change red i j hij (red j k hjk x) = red i k (hij.trans hjk) x
    exact congrArg (fun g : ZMod (3 ^ k) →+* ZMod (3 ^ i) => g x)
      (Subsingleton.elim ((red i j hij).comp (red j k hjk)) _)

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The ring of compatible families. -/
def R : Subring (∀ i : ℕ, ZMod (3 ^ i)) where
  carrier := {x | ∀ i j (h : i ≤ j), red i j h (x j) = x i}
  mul_mem' := by intro a b ha hb i j h; simp [ha i j h, hb i j h]
  one_mem' := by intro i j h; simp
  add_mem' := by intro a b ha hb i j h; simp [ha i j h, hb i j h]
  zero_mem' := by intro i j h; simp
  neg_mem' := by intro a ha i j h; simp [ha i j h]

theorem red_toZModPow (i j : ℕ) (h : i ≤ j) (x : ℤ_[3]) :
    red i j h (PadicInt.toZModPow j x) = PadicInt.toZModPow i x := by
  have := PadicInt.zmod_cast_comp_toZModPow (p := 3) i j h
  exact congrArg (fun g : ℤ_[3] →+* ZMod (3 ^ i) => g x) this

theorem surj (y : ∀ i : ℕ, ZMod (3 ^ i)) (hy : ∀ i j (h : i ≤ j), red i j h (y j) = y i) :
    ∃ x : ℤ_[3], ∀ i, PadicInt.toZModPow i x = y i := by
  let f : ∀ k : ℕ, R →+* ZMod (3 ^ k) := fun k => (Pi.evalRingHom _ k).comp R.subtype
  have hf : ∀ (k1 k2 : ℕ) (hk : k1 ≤ k2),
      (ZMod.castHom (pow_dvd_pow 3 hk) (ZMod (3 ^ k1))).comp (f k2) = f k1 := by
    intro k1 k2 hk
    ext a
    exact a.2 k1 k2 hk
  refine ⟨PadicInt.lift hf ⟨y, hy⟩, fun i => ?_⟩
  exact congrArg (fun g : R →+* ZMod (3 ^ i) => g ⟨y, hy⟩) (PadicInt.lift_spec hf i)

theorem prof : @IsProfinite ℤ_[3] (tak ℤ_[3]) := by
  letI := tak ℤ_[3]
  let g : ℤ_[3] → sys.Limit := fun x =>
    ⟨fun i => PadicInt.toZModPow i x, fun i j h => red_toZModPow i j h x⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      apply PadicInt.ext_of_toZModPow.1
      intro n
      exact congrFun (congrArg Subtype.val h) n
    · intro y
      obtain ⟨x, hx⟩ := surj y.1 y.2
      exact ⟨x, Subtype.ext (funext hx)⟩
  refine ⟨ℕ, inferInstance, inferInstance, sys, Equiv.ofBijective g hg, ?_⟩
  intro x y i
  change PadicInt.toZModPow i (x + x - y) = PadicInt.toZModPow i x + PadicInt.toZModPow i x
    - PadicInt.toZModPow i y
  simp

theorem divis (n : ℤ) (hn : n ≠ 0) (a : ℤ_[3]) :
    ∃ b : ℤ_[3], ∃ h ∈ (Int.castAddHom ℤ_[3]).range, a = n • b + h := by
  have hn' : (n : ℤ_[3]) ≠ 0 := by exact_mod_cast hn
  have hpos : 0 < ‖(n : ℤ_[3])‖ := norm_pos_iff.2 hn'
  obtain ⟨m, hm⟩ := (PadicInt.denseRange_intCast (p := 3)).exists_dist_lt a hpos
  rw [dist_eq_norm] at hm
  have hq : ((n : ℤ_[3]) : ℚ_[3]) ≠ 0 := fun h => hn' (Subtype.ext h)
  obtain ⟨b, hb⟩ : ∃ b : ℤ_[3], (b : ℚ_[3]) = ((a - m : ℤ_[3]) : ℚ_[3]) / ((n : ℤ_[3]) : ℚ_[3]) := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [norm_div]
    exact div_le_one_of_le₀ hm.le (norm_nonneg _)
  have hnb : (n : ℤ_[3]) * b = a - m := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, hb]
    exact mul_div_cancel₀ _ hq
  refine ⟨b, (m : ℤ_[3]), ⟨m, rfl⟩, ?_⟩
  rw [zsmul_eq_mul, hnb, sub_add_cancel]

theorem half : ∃ a : ℤ_[3], a ∉ (Int.castAddHom ℤ_[3]).range := by
  have hu : IsUnit ((2 : ℕ) : ℤ_[3]) := by
    rw [PadicInt.isUnit_iff]
    by_contra hne
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) 2).1
      (lt_of_le_of_ne (PadicInt.norm_le_one _) (by exact_mod_cast hne))
    omega
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  refine ⟨u, ?_⟩
  rintro ⟨k, rfl⟩
  have : ((2 * k : ℤ) : ℤ_[3]) = ((1 : ℤ) : ℤ_[3]) := by push_cast; exact_mod_cast hu
  have := Int.cast_injective this
  omega

end OMA.P_arxiv_2304_09747_c2

open OMA.S_arxiv_2304_09747_c2 OMA.P_arxiv_2304_09747_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_09747_c2.main) := by
  intro H
  letI := tak ℤ_[3]
  haveI := H ℤ_[3] prof
  have mk : ∀ B : AddSubgroup ℤ_[3], ∀ x ∈ (B : Set ℤ_[3]), ∀ y ∈ (B : Set ℤ_[3]),
      x + x - y ∈ (B : Set ℤ_[3]) := fun B x hx y hy => sub_mem (add_mem hx hx) hy
  let s : AddSubgroup ℤ_[3] → Subquandle ℤ_[3] := fun B => ⟨B, mk B, mk B⟩
  obtain ⟨T, hT⟩ := exists_isCompl (s (Int.castAddHom ℤ_[3]).range)
  obtain ⟨a₀, ha₀⟩ := half
  refine core _ divis T.carrier T.act_mem ?_ ?_ a₀ ha₀
  · intro x hx hxH
    let I : Subquandle ℤ_[3] :=
      ⟨{x}, 
        by intro a ha b hb; rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb]; exact Quandle.fix,
        by intro a ha b hb; rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb]; exact Quandle.fix_inv⟩
    let O : Subquandle ℤ_[3] := ⟨∅, by simp, by simp⟩
    have h1 : I ≤ ⊥ := hT.disjoint 
      (fun y (hy : y = x) => by rw [hy]; exact hxH) (fun y (hy : y = x) => by rw [hy]; exact hx)
    have h2 : I ≤ O := h1.trans bot_le
    exact h2 (rfl : x ∈ ({x} : Set ℤ_[3]))
  · intro B hB hTB a
    have h1 : (⊤ : Subquandle ℤ_[3]) ≤ s B := hT.codisjoint (fun x hx => hB hx) hTB
    let F : Subquandle ℤ_[3] := ⟨Set.univ, by simp, by simp⟩
    have h2 : F ≤ s B := le_top.trans h1
    exact h2 (Set.mem_univ a)
