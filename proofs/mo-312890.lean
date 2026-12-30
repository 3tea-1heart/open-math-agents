import OMAStatements.S_mo_312890
import Mathlib

-- Problem: mo-312890
-- Upstream: https://mathoverflow.net/questions/312890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.P312890
open OMA.S_mo_312890

instance (A : AbGroup) : AddCommGroup A.G :=
  { @AddGroup.ofLeftAxioms A.G ⟨A.add⟩ ⟨A.neg⟩ ⟨A.zero⟩ A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

theorem ns (A : AbGroup) (n : ℕ) (x : A.G) : nsmul A n x = n • x := by
  induction n with
  | zero => exact (zero_nsmul x).symm
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

instance (m : ℕ) : Fintype (zmodAbGroup m).G := inferInstanceAs (Fintype (Fin (m + 1)))

instance fin : ∀ ms, Finite (TorsTuple ms)
  | [] => inferInstanceAs (Finite Unit)
  | m :: rest =>
    have := fin rest
    inferInstanceAs (Finite (Fin (m + 1) × TorsTuple rest))

theorem kill (m n : ℕ) (x : (zmodAbGroup m).G) (h : (m + 1) ∣ n) : n • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_card.trans ((Fintype.card_fin _).dvd.trans h))

theorem sub : ∀ ms, (∀ s t : TorsTuple ms, s = t) ↔ ¬HasNontrivialTorsion ms
  | [] => iff_of_true (fun _ _ => rfl) id
  | m :: rest => by
    refine Iff.trans ⟨fun h => ⟨fun h1 => ?_, (sub rest).1 fun s t => congrArg Prod.snd (h (0, s) (0, t))⟩,
      fun ⟨h1, h2⟩ s t => Prod.ext (Fin.ext (by have := s.1.isLt; have := t.1.isLt; omega))
        ((sub rest).2 h2 _ _)⟩ not_or.symm
    exact Nat.one_ne_zero (congrArg (fun t : Fin (m + 1) × TorsTuple rest => t.1.val)
      (h (⟨1, by omega⟩, torsZero rest) (0, torsZero rest)))

def val (x : QFrac) : AddCircle (1 : ℚ) := (x.1 / (x.2 + 1) : ℚ)

theorem rel (x y : QFrac) : qModZRel x y ↔ val x = val y := by
  rw [val, val, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun q => ?_
  rw [zsmul_one, div_sub_div _ _ (by positivity) (by positivity), eq_div_iff (by positivity),
    mul_comm (x.2 + 1 : ℚ) y.1]
  norm_cast
  exact eq_comm

theorem bock (m : ℕ) : Nonempty (ExactModKSeq (zmodAbGroup m)
    (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1)) := by
  have hk (y : (zmodAbGroup m).G) : nsmul (zmodAbGroup m) (m + 1) y = 0 :=
    (ns _ _ _).trans (kill m _ y dvd_rfl)
  exact ⟨⟨⟨fun x => (x, 0), fun x y => Prod.ext rfl (zero_add _).symm⟩, ⟨Prod.snd, fun _ _ => rfl⟩,
    fun x => ⟨fun h => ⟨x, (hk x).trans (congrArg Prod.fst h).symm⟩,
      fun ⟨y, h⟩ => Prod.ext (h.symm.trans (hk y)) rfl⟩,
    fun c => ⟨fun h => ⟨c.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩,
    fun x => iff_of_true (hk x) ⟨(x, x), rfl⟩⟩⟩

end OMA.P312890

open OMA.S_mo_312890 OMA.P312890 in
theorem OMA.solution : type_of% @OMA.S_mo_312890.main := by
  have fst (r ms) (n : ℕ) (x : (fgAbGroup r ms).G) : (n • x).1 = n • x.1 :=
    map_nsmul (AddMonoidHom.mk' (M := (fgAbGroup r ms).G) (G := Fin r → ℤ) (fun x => x.1) fun _ _ => rfl) n x
  refine ⟨⟨fun A B ch hB x ⟨n, hn, h⟩ => hB n _ hn ?_, fun r ms x => ?_, fun r ms =>
      ⟨fun h => (sub ms).1 fun s t => congrArg Prod.snd (h (0, s) (0, t) rfl),
        fun h x y c => Prod.ext c ((sub ms).2 h _ _)⟩⟩,
    ⟨fun G M k E => ⟨fun x => (E.im_beta_eq_kTors x).1, fun x => (E.ker_rho_eq_kG x).1⟩, bock⟩, ?_,
    fun m k => ⟨fun x h hk => (ns _ _ _).trans ?_, fun x h => (ns _ _ _).trans (kill m k x h)⟩⟩
  · rw [ns] at h ⊢
    let f := AddMonoidHom.mk' _ ch.map_add
    exact (map_nsmul f n x).symm.trans ((congrArg f h).trans (map_zero f))
  · simp only [IsTorsion, ns]
    refine ⟨fun (h : x.1 = 0) => isOfFinAddOrder_iff_nsmul_eq_zero.1 (finite_multiples.1 ((Set.finite_range
      fun t : TorsTuple ms => ((0, t) : (fgAbGroup r ms).G)).subset ?_)), fun ⟨n, hn, h⟩ =>
      (smul_eq_zero.1 ((fst r ms n x).symm.trans (congrArg Prod.fst h))).resolve_left (by omega)⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨(n • x).2, Prod.ext ((fst r ms n x).trans ((congrArg (n • ·) h).trans (smul_zero n))).symm rfl⟩
  · let E : QModZ ≃ AddCircle (1 : ℚ) := Equiv.ofBijective (Quot.lift val fun a b => (rel a b).1)
      ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact Quot.sound ((rel a b).2 h), fun y => by
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
        refine ⟨qModZMk q.num (q.den - 1), congrArg QuotientAddGroup.mk ?_⟩
        simp [Nat.cast_pred q.den_pos, Rat.num_div_den]⟩
    let := E.addCommGroup
    have det (A : AbGroup) (x : A.G) (hx : x ≠ 0) : ∃ φ : A.G →+ QModZ, φ x ≠ 0 := by
      obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
      exact ⟨E.addEquiv.symm.toAddMonoidHom.comp c, fun h =>
        hc (E.addEquiv.symm.injective (h.trans (map_zero _).symm))⟩
    refine ⟨⟨QModZ, 0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel, add_comm⟩,
      ⟨rfl, fun _ => E.symm_apply_eq.2 (show 0 = val (0, 0) by simp [val]),
        fun _ x y => E.symm_apply_eq.2 ?_, fun _ x => E.symm_apply_eq.2 ?_⟩,
      fun r ms x _ h0 => let ⟨φ, h⟩ := det _ x h0; ⟨⟨φ, map_add φ⟩, h⟩,
      fun r ms x y => ⟨fun h => h ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨_, h⟩ => by_contra fun ne =>
        let ⟨φ, hφ⟩ := det _ (x - y) (sub_ne_zero.2 ne)
        hφ ((map_sub φ x y).trans (sub_eq_zero.2 (h ⟨φ, map_add φ⟩)))⟩,
      fun m => ?_⟩
    · show val x + val y = val (qFracAdd x y)
      rw [val, val, val, ← AddCircle.coe_add, div_add_div _ _ (by positivity) (by positivity), qFracAdd,
        Nat.cast_sub (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
      push_cast
      ring_nf
    · show -val x = val (qFracNeg x)
      simp [val, qFracNeg, neg_div]
    · intro K y
      have hy : y ≠ K.zero := fun h =>
        Nat.one_ne_zero (congrArg (fun t : (Fin 1 → ℤ) × Fin (m + 2) × Unit => t.2.1.val) h)
      refine ⟨hy, (ns _ _ _).trans (Prod.ext ((fst _ _ _ _).trans (smul_zero _)) (Prod.ext ?_ rfl)), rfl,
        let ⟨φ, h⟩ := det _ y hy; ⟨⟨φ, map_add φ⟩, h⟩⟩
      exact (map_nsmul (AddMonoidHom.mk' (M := K.G) (G := (zmodAbGroup (m + 1)).G) (fun x => x.2.1)
        fun _ _ => rfl) _ _).trans (kill _ _ _ dvd_rfl)
  · rw [← Nat.sub_add_cancel hk, succ_nsmul, kill m _ x h, zero_add]
