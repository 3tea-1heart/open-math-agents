import OMAStatements.S_mo_292341_c2

namespace OMA.P_mo_292341_c2
open OMA.S_mo_292341_c2

variable {p : ℕ} [hp : Fact p.Prime]

lemma pne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma mem_iff (x : ℚ_[p]) : x ∈ (PadicInt.subring p).toAddSubgroup ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma exists_pow (x : ℚ_[p]) : ∃ n : ℕ, ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (y := (p : ℝ)) (by exact_mod_cast hp.out.one_lt)
  refine ⟨n, ?_⟩
  have h0 : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ h0]
  linarith

lemma approx (x : ℚ_[p]) : ∃ n : ℕ, ∃ c : ℤ, ‖x - c / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow x
  refine ⟨n, ((PadicInt.appr ⟨_, hn⟩ n : ℕ) : ℤ), ?_⟩
  have h := PadicInt.appr_spec n (⟨_, hn⟩ : ℤ_[p])
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have hz' : (p : ℚ_[p]) ^ n * x - ((PadicInt.appr ⟨_, hn⟩ n : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ n * z := by
    have h1 := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz
    have h2 := PadicInt.coe_sub (⟨_, hn⟩ : ℤ_[p]) ((PadicInt.appr ⟨_, hn⟩ n : ℕ) : ℤ_[p])
    rw [PadicInt.coe_natCast] at h2
    refine h2.symm.trans (h1.trans ?_)
    simp
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ pne
  have : x - (((PadicInt.appr ⟨_, hn⟩ n : ℕ) : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ n = z := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hp0]
    push_cast
    linear_combination hz'
  rw [this]
  exact z.2

lemma dvd_of (k : ℤ) (n : ℕ) (h : ‖(k : ℚ_[p]) / (p : ℚ_[p]) ^ n‖ ≤ 1) : (p : ℤ) ^ n ∣ k := by
  have h0 : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) k n).1 (by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
    rw [zpow_neg, zpow_natCast]
    rwa [← one_div, le_div_iff₀ h0])
  exact_mod_cast this

lemma add_le {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

lemma sub_le {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact add_le hx (by rwa [norm_neg])

section build
variable {A : Type} [AddCommGroup A] (y : ℕ → A)

lemma y_shift (hy : ∀ n, p • y (n + 1) = y n) (n m : ℕ) : (p ^ m) • y (n + m) = y n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, ← add_assoc, hy, ih]

lemma y_kill (hy : ∀ n, p • y (n + 1) = y n) (h0 : y 0 = 0) (n : ℕ) : (p ^ n) • y n = 0 := by
  have := y_shift y hy 0 n
  rwa [zero_add, h0] at this

lemma key (hy : ∀ n, p • y (n + 1) = y n) (h0 : y 0 = 0) (n m : ℕ) (c d : ℤ)
    (h : ‖(c : ℚ_[p]) / (p : ℚ_[p]) ^ n - d / (p : ℚ_[p]) ^ m‖ ≤ 1) : c • y n = d • y m := by
  have hpn : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ pne
  have hpm : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ pne
  have e : (c : ℚ_[p]) / (p : ℚ_[p]) ^ n - d / (p : ℚ_[p]) ^ m
      = ((c * (p : ℤ) ^ m - d * (p : ℤ) ^ n : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ (n + m) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e] at h
  obtain ⟨k, hk⟩ := dvd_of _ _ h
  have e1 : y n = ((p : ℤ) ^ m) • y (n + m) := by
    rw [← y_shift y hy n m, ← natCast_zsmul]; push_cast; rfl
  have e2 : y m = ((p : ℤ) ^ n) • y (n + m) := by
    conv_lhs => rw [← y_shift y hy m n, ← natCast_zsmul, add_comm m n]
    push_cast; rfl
  have e3 : ((p : ℤ) ^ (n + m)) • y (n + m) = 0 := by
    have := y_kill y hy h0 (n + m)
    rw [← natCast_zsmul] at this
    exact_mod_cast this
  rw [← sub_eq_zero]
  conv_lhs => rw [e1, e2]
  rw [smul_smul, smul_smul, ← sub_smul, hk, mul_comm, mul_smul, e3, smul_zero]

lemma build (hy : ∀ n, p • y (n + 1) = y n) (h0 : y 0 = 0) :
    ∃ f : Tate p A, f (QuotientAddGroup.mk ((1 : ℚ_[p]) / p)) = y 1 := by
  choose N C hC using approx (p := p)
  have uniq : ∀ (x : ℚ_[p]) (n : ℕ) (c : ℤ), ‖x - c / (p : ℚ_[p]) ^ n‖ ≤ 1 →
      C x • y (N x) = c • y n := by
    intro x n c h
    apply key y hy h0
    have := sub_le h (hC x)
    convert this using 2
    ring
  let g : ℚ_[p] →+ A := AddMonoidHom.mk' (fun x => C x • y (N x)) (by
    intro a b
    have hpn : (p : ℚ_[p]) ^ (N a) ≠ 0 := pow_ne_zero _ pne
    have hpm : (p : ℚ_[p]) ^ (N b) ≠ 0 := pow_ne_zero _ pne
    have h1 := uniq (a + b) (N a + N b) (C a * (p : ℤ) ^ (N b) + C b * (p : ℤ) ^ (N a)) (by
      have := add_le (hC a) (hC b)
      convert this using 2
      push_cast
      rw [pow_add]
      field_simp
      ring)
    have h2 := uniq a (N a + N b) (C a * (p : ℤ) ^ (N b)) (by
      have := hC a
      convert this using 3
      push_cast
      rw [pow_add]
      field_simp)
    have h3 := uniq b (N a + N b) (C b * (p : ℤ) ^ (N a)) (by
      have := hC b
      convert this using 3
      push_cast
      rw [pow_add]
      field_simp)
    show C (a + b) • y (N (a + b)) = C a • y (N a) + C b • y (N b)
    rw [h1, h2, h3, add_smul])
  refine ⟨QuotientAddGroup.lift _ g ?_, ?_⟩
  · intro x hx
    have := uniq x 0 0 (by simpa using hx)
    show C x • y (N x) = 0
    rw [this, zero_smul]
  · show C _ • y (N _) = y 1
    rw [uniq _ 1 1 (by simp), one_smul]

end build

lemma maxPDiv_div (A : Type) [AddCommGroup A] :
    ∀ x ∈ maxPDiv p A, ∃ y ∈ maxPDiv p A, p • y = x := by
  intro x hx
  have hle : maxPDiv p A ≤ (maxPDiv p A).map (nsmulAddMonoidHom (α := A) p) := by
    conv_lhs => unfold maxPDiv
    apply sSup_le
    intro D hD x hx
    obtain ⟨y, hy, e⟩ := hD x hx
    exact ⟨y, (le_sSup (a := D) hD : D ≤ maxPDiv p A) hy, e⟩
  obtain ⟨y, hy, e⟩ := hle hx
  exact ⟨y, hy, e⟩

lemma Q_div (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) : ∃ r, p • r = q := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨QuotientAddGroup.mk (x / p), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ pne]

lemma Q_div_pow (n : ℕ) (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) :
    ∃ r, p ^ n • r = q := by
  induction n generalizing q with
  | zero => exact ⟨q, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih q
    obtain ⟨s, hs⟩ := Q_div r
    exact ⟨s, by rw [pow_succ, mul_smul, hs, hr]⟩

lemma Q_tors (q : ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) : ∃ n : ℕ, p ^ n • q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    obtain ⟨n, hn⟩ := exists_pow x
    refine ⟨n, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem_iff, nsmul_eq_mul]
    exact_mod_cast hn

lemma part1_rl (A : Type) [AddCommGroup A] (h : PTorsionFree p (maxPDiv p A)) (f : Tate p A) :
    f = 0 := by
  have hD : f.range ≤ maxPDiv p A := by
    apply le_sSup
    rintro _ ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := Q_div q
    exact ⟨f r, ⟨r, rfl⟩, by rw [map_nsmul]⟩
  have key : ∀ (n : ℕ) (q), p ^ n • f q = 0 → f q = 0 := by
    intro n
    induction n with
    | zero => intro q hq; simpa using hq
    | succ n ih =>
      intro q hq
      apply ih
      apply h
      · rw [← map_nsmul]; exact hD ⟨_, rfl⟩
      · rw [← mul_smul, ← pow_succ']; exact hq
  refine DFunLike.ext _ _ fun q => ?_
  obtain ⟨n, hn⟩ := Q_tors q
  exact key n q (by rw [← map_nsmul, hn, map_zero])

lemma part1_lr (A : Type) [AddCommGroup A] (h : ∀ f : Tate p A, f = 0) :
    PTorsionFree p (maxPDiv p A) := by
  intro x hx hpx
  choose! s hs hs' using maxPDiv_div (p := p) A
  let y : ℕ → A := fun n => Nat.casesOn n 0 (fun k => s^[k] x)
  have hmem : ∀ k, s^[k] x ∈ maxPDiv p A := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih
  obtain ⟨f, hf⟩ := build (p := p) y (by
    intro n
    cases n with
    | zero => exact hpx
    | succ k =>
      show p • s^[k+1] x = s^[k] x
      rw [Function.iterate_succ_apply']; exact hs' _ (hmem k)) rfl
  rw [h f] at hf
  exact hf.symm

lemma max_le_elems (A : Type) [AddCommGroup A] : maxPDiv p A ≤ pDivElems p A := by
  apply sSup_le
  intro D hD
  apply le_iInf
  intro n
  have : ∀ x ∈ D, ∃ y ∈ D, p ^ n • y = x := by
    induction n with
    | zero => intro x hx; exact ⟨x, hx, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := ih x hx
      obtain ⟨z, hz, rfl⟩ := hD y hy
      exact ⟨z, hz, by rw [pow_succ, mul_smul]⟩
  intro x hx
  obtain ⟨y, _, e⟩ := this x hx
  exact ⟨y, e⟩

/-! The counterexample. -/
open Finsupp in
noncomputable def rel (p : ℕ) : AddSubgroup (ℕ →₀ ℤ) :=
  AddSubgroup.closure ({single 0 (p : ℤ)} ∪
    Set.range (fun n : ℕ => single n ((p : ℤ) ^ n) - single 0 1))

abbrev B (p : ℕ) : Type := (ℕ →₀ ℤ) ⧸ rel p

noncomputable def e (p n : ℕ) : B p := QuotientAddGroup.mk (Finsupp.single n 1)

lemma pow_e (n : ℕ) : p ^ n • e p n = e p 0 := by
  have : (Finsupp.single n ((p : ℤ) ^ n) - Finsupp.single 0 1 : ℕ →₀ ℤ) ∈ rel p :=
    AddSubgroup.subset_closure (Or.inr ⟨n, rfl⟩)
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero] at this
  unfold e
  rw [← this, ← QuotientAddGroup.mk_nsmul]
  congr 1
  simp

lemma p_e0 : p • e p 0 = 0 := by
  have : (Finsupp.single 0 (p : ℤ) : ℕ →₀ ℤ) ∈ rel p :=
    AddSubgroup.subset_closure (Or.inl rfl)
  rw [← QuotientAddGroup.eq_zero_iff] at this
  unfold e
  rw [← this, ← QuotientAddGroup.mk_nsmul]
  congr 1
  simp

lemma e0_ne : e p 0 ≠ 0 := by
  intro h
  unfold e at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let φ : (ℕ →₀ ℤ) →+ ℚ :=
    Finsupp.liftAddHom (fun n => (AddMonoidHom.mulRight ((1 : ℚ) / p ^ (n + 1))).comp
      (Int.castAddHom ℚ))
  have hφ : ∀ n a, φ (Finsupp.single n a) = a / (p : ℚ) ^ (n + 1) := by
    intro n a
    simp [φ, div_eq_mul_inv]
  have hle : rel p ≤ (Int.castAddHom ℚ).range.comap φ := by
    unfold rel
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | ⟨n, rfl⟩)
    · refine ⟨1, ?_⟩
      rw [hφ]; simp [p0]
    · refine ⟨0, ?_⟩
      show _ = φ (_ - _)
      rw [map_sub, hφ, hφ, pow_succ]
      push_cast
      field_simp
      simp
  obtain ⟨k, hk⟩ := hle h
  rw [hφ] at hk
  simp at hk
  have h1 : (k * p : ℚ) = 1 := by rw [hk]; field_simp
  have h2 : k * (p : ℤ) = 1 := by exact_mod_cast h1
  have h3 : (p : ℤ) ∣ 1 := ⟨k, by rw [← h2, mul_comm]⟩
  exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

lemma coord (n : ℕ) (hn : 1 ≤ n) (v : ℕ →₀ ℤ) (hv : ∃ r : B p, p ^ n • r = QuotientAddGroup.mk v) :
    (p : ℤ) ^ n ∣ v n := by
  let ψ : (ℕ →₀ ℤ) →+ ZMod (p ^ n) := (Int.castAddHom _).comp (Finsupp.applyAddHom n)
  have hψ : ∀ v, ψ v = ((v n : ℤ) : ZMod (p ^ n)) := fun _ => rfl
  have hle : ∀ x ∈ rel p, ψ x = 0 := by
    intro x hx
    have : rel p ≤ ψ.ker := by
      unfold rel
      rw [AddSubgroup.closure_le]
      rintro _ (rfl | ⟨m, rfl⟩)
      · show ψ _ = 0
        rw [hψ, Finsupp.single_apply, if_neg (by omega)]; simp
      · show ψ _ = 0
        rw [hψ, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply,
          if_neg (show ¬ 0 = n by omega)]
        split_ifs with hm
        · subst hm
          have := ZMod.natCast_self (p ^ m)
          push_cast at this ⊢
          simp [this]
        · simp
    exact this hx
  let π : B p →+ ZMod (p ^ n) := QuotientAddGroup.lift _ ψ hle
  obtain ⟨r, hr⟩ := hv
  have h1 : π (QuotientAddGroup.mk v) = 0 := by
    rw [← hr, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h2 : ((v n : ℤ) : ZMod (p ^ n)) = 0 := h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  exact_mod_cast h2

lemma mult_e0 (v : ℕ →₀ ℤ) (hv : ∀ n, 1 ≤ n → (p : ℤ) ^ n ∣ v n) :
    (QuotientAddGroup.mk v : B p) ∈ AddSubgroup.zmultiples (e p 0) := by
  have : (QuotientAddGroup.mk v : B p) = v.sum (fun n a => a • e p n) := by
    conv_lhs => rw [← Finsupp.sum_single v]
    show QuotientAddGroup.mk' (rel p) _ = _
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold e
    rw [← QuotientAddGroup.mk_zsmul]
    show QuotientAddGroup.mk _ = _
    congr 1
    simp
  rw [this]
  refine AddSubgroup.sum_mem _ fun n _ => ?_
  have hd : (p : ℤ) ^ n ∣ v n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact hv n h
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  show k • e p 0 = v n • e p n
  rw [hk, mul_comm, mul_smul, ← pow_e n, ← natCast_zsmul]
  push_cast; rfl

lemma B_tate (f : Tate p (B p)) : f = 0 := by
  have h : ∀ q, p • f q = 0 := by
    intro q
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (f q)
    have hm := mult_e0 (p := p) v (fun n hn => coord n hn v (by
      obtain ⟨r, hr⟩ := Q_div_pow n q
      exact ⟨f r, by rw [← map_nsmul, hr, hv]⟩))
    rw [hv] at hm
    obtain ⟨k, hk⟩ := hm
    have hk' : k • e p 0 = f q := hk
    rw [← hk', smul_comm, p_e0, smul_zero]
  refine DFunLike.ext _ _ fun q => ?_
  obtain ⟨r, rfl⟩ := Q_div q
  rw [map_nsmul, h]; rfl

end OMA.P_mo_292341_c2

open OMA.S_mo_292341_c2 OMA.P_mo_292341_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292341_c2.main := by
  intro p hp
  refine ⟨fun A _ => ⟨part1_lr A, part1_rl A⟩, fun A _ h => part1_rl A ?_, B p, inferInstance,
    B_tate, fun h => e0_ne (p := p) (h _ ?_ p_e0)⟩
  · exact fun x hx => h x (max_le_elems A hx)
  · unfold pDivElems
    rw [AddSubgroup.mem_iInf]
    exact fun n => ⟨e p n, pow_e n⟩
