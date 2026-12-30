import OMAStatements.S_mo_381450
import Mathlib

-- Problem: mo-381450
-- Upstream: https://mathoverflow.net/questions/381450
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_381450
open OMA.S_mo_381450 Matrix

theorem blocks {R : Type} [CommRing R] {k r s : ℕ}
    (g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R)
    (g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R) (l : Rˣ) :
    (g * JBlock R k r s * g'.transpose = (l : R) • JBlock R k r s) ↔
      (g.toBlocks₂₁ = 0 ∧ g'.toBlocks₂₁ = 0 ∧
       g.toBlocks₁₁ * g'.toBlocks₁₁.transpose = (l : R) • (1 : Matrix (Fin k) (Fin k) R)) := by
  conv_lhs => rw [← fromBlocks_toBlocks g, ← fromBlocks_toBlocks g']
  simp [JBlock, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  refine ⟨fun ⟨hA,hB,hC,_⟩ => ?_, fun ⟨h1,h2,h3⟩ => by simp [h1,h2,h3]⟩
  have hdet : IsUnit (g.toBlocks₁₁.det * g'.toBlocks₁₁.transpose.det) := by
    rw [← det_mul, hA, det_smul]
    simpa using l.isUnit.pow k
  rw [IsUnit.mul_iff] at hdet
  refine ⟨?_,?_,hA⟩
  · rw [← mul_nonsing_inv_cancel_right _ g.toBlocks₂₁ hdet.2, hC, Matrix.zero_mul]
  · apply transpose_eq_zero.1
    rw [← nonsing_inv_mul_cancel_left _ g'.toBlocks₂₁.transpose hdet.1, hB, Matrix.mul_zero]

theorem detrel {R : Type} [CommRing R] {k r s : ℕ} (h : StabH R k r s) :
    h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 ∧
    h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 ∧
    h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k ∧
    (r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1) ∧
    (s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1) ∧
    (r = 0 → s = 0 → (h.lam : R) ^ k = 1) := by
  have key : ∀ (n : ℕ) (g : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) R), g.toBlocks₂₁ = 0 → g.det = 1 →
      g.toBlocks₁₁.det * g.toBlocks₂₂.det = 1 ∧ (n = 0 → g.toBlocks₂₂.det = 1 ∧ g.toBlocks₁₁.det = 1) := by
    intro n g hc hd
    have h1 : g.toBlocks₁₁.det * g.toBlocks₂₂.det = 1 := by
      rw [← det_fromBlocks_zero₂₁ _ g.toBlocks₁₂, ← hc, fromBlocks_toBlocks, hd]
    refine ⟨h1, ?_⟩
    rintro rfl
    rw [det_isEmpty (A := g.toBlocks₂₂), mul_one] at h1
    exact ⟨det_isEmpty, h1⟩
  obtain ⟨hc,hc',ha⟩ := (blocks h.g h.g' h.lam).mp h.stab_eq
  obtain ⟨h1,h4⟩ := key r h.g hc h.det_g
  obtain ⟨h2,h5⟩ := key s h.g' hc' h.det_g'
  have h3 : h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R)^k := by
    simpa [det_mul, det_transpose, det_smul] using congrArg det ha
  exact ⟨h1,h2,h3,h4,h5,fun hr hs => by rw [← h3, (h4 hr).2, (h5 hs).2, mul_one]⟩

def dm {R : Type} [CommRing R] (n : ℕ) (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  diagonal (fun i => if i.val = 0 then (u : R) else 1)

theorem det_dm {R : Type} [CommRing R] {n : ℕ} (u : Rˣ) (hn : n = 0 → u = 1) :
    (dm n u).det = (u : R) := by
  cases n <;> simp_all [dm]

theorem hits {k r s : ℕ} (hk : 1 ≤ k) {R : Type} [CommRing R]
    (a b l d e : Rˣ) (h1 : a*d = 1) (h2 : b*e = 1) (h3 : a*b = l^k)
    (hd : r = 0 → d = 1) (he : s = 0 → e = 1) :
    ∃ h : StabH R k r s, h.lam = l ∧
      h.g.toBlocks₁₁.det = (a : R) ∧ h.g'.toBlocks₁₁.det = (b : R) ∧
      h.g.toBlocks₂₂.det = (d : R) ∧ h.g'.toBlocks₂₂.det = (e : R) := by
  have ha : (dm k a).det = (a : R) := det_dm a (by omega)
  have hb : ((l : R) • dm k a⁻¹).det = (b : R) := by
    have h : b = l^k * a⁻¹ := by rw [← h3, mul_inv_cancel_comm]
    simp [det_dm _ (by omega : k = 0 → a⁻¹ = 1), h]
  have key : ∀ (n : ℕ) (M : Matrix (Fin k) (Fin k) R) (x y : Rˣ), M.det = x → x * y = 1 → (n = 0 → y = 1) →
      (fromBlocks M 0 0 (dm n y)).det = 1 := fun n M x y hM h hy => by
    rw [det_fromBlocks_zero₂₁, hM, det_dm y hy, ← Units.val_mul, h, Units.val_one]
  refine ⟨⟨fromBlocks (dm k a) 0 0 (dm r d), fromBlocks ((l : R) • dm k a⁻¹) 0 0 (dm s e), l,
    key _ _ _ _ ha h1 hd, key _ _ _ _ hb h2 he, (blocks _ _ l).2 ?_⟩, rfl, ha, hb, det_dm d hd, det_dm e he⟩
  simp [dm, diagonal_mul_diagonal, ite_mul_ite, -mul_ite, -ite_mul]

def p (w : CharWeight) : ℤ := w.1 - w.2.1 - w.2.2.2.1 + w.2.2.2.2
def q (k : ℕ) (w : CharWeight) : ℤ := (k : ℤ) * (w.2.1 - w.2.2.2.2) + w.2.2.1

theorem norm {G : Type} [AddCommGroup G] {k : ℕ} {a b l d e : G} (h1 : a + d = 0) (h2 : b + e = 0)
    (h3 : a + b = k • l) (w : CharWeight) :
    w.1 • a + w.2.1 • b + w.2.2.1 • l + w.2.2.2.1 • d + w.2.2.2.2 • e = p w • a + q k w • l := by
  rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2, eq_sub_of_add_eq' h3]
  unfold p q
  module

theorem rel_iff {k r s : ℕ} (hk : 1 ≤ k) (w v : CharWeight) :
    CharEvalEq k r s w v ↔ ∀ (G : Type) [AddCommGroup G] (a l : G),
      (r = 0 → a = 0) → (s = 0 → a = k • l) → p w • a + q k w • l = p v • a + q k v • l := by
  constructor
  · intro h G _ a l hr hs
    let U := (AddMonoidAlgebra.of ℤ G).toHomUnits.toAdditiveRight
    have hf : Function.Injective U := fun x y h => AddMonoidAlgebra.of_injective (R := ℤ) (congrArg Units.val h)
    have h1 : U a + U (-a) = 0 := by simp
    have h2 : U (k • l - a) + U (a - k • l) = 0 := by simp
    have h3 : U a + U (k • l - a) = k • U l := by simp
    obtain ⟨x,hx,ha,hb,hd,he⟩ := hits hk (U a) (U (k • l - a)) (U l) (U (-a)) (U (a - k • l)) h1 h2 h3
      (fun h => show U (-a) = 0 by simp [hr h]) (fun h => show U (a - k • l) = 0 by simp [hs h])
    have H := h _ x _ _ _ _ ha.symm hb.symm hd.symm he.symm
    rw [hx] at H
    exact hf (by simpa using (norm h1 h2 h3 w).symm.trans (H.trans (norm h1 h2 h3 v)))
  · intro h R _ x a b d e ha hb hd he
    obtain ⟨h1,h2,h3,h4,h5,-⟩ := detrel x
    have h6 : a * b = x.lam ^ k := Units.ext (by simpa [ha,hb] using h3)
    have n := norm (G := Additive Rˣ) (a := a) (b := b) (l := x.lam) (d := d) (e := e)
      (Units.ext (by simpa [ha,hd] using h1) : a * d = 1) (Units.ext (by simpa [hb,he] using h2) : b * e = 1) h6
    refine (n w).trans ((h (Additive Rˣ) a x.lam (fun hr => Units.ext (ha.trans (h4 hr).2)) fun hs => ?_).trans (n v).symm)
    show a = x.lam ^ k
    rw [← h6, show b = 1 from Units.ext (hb.trans (h5 hs).2), mul_one]

theorem rel_add {k r s : ℕ} {w v w' v' : CharWeight} (h : CharEvalEq k r s w v)
    (h' : CharEvalEq k r s w' v') : CharEvalEq k r s (cwAdd w w') (cwAdd v v') := by
  intro R _ x a b d e ha hb hd he
  simp only [cwAdd, _root_.zpow_add]
  convert congrArg₂ (·*·) (h R x a b d e ha hb hd he) (h' R x a b d e ha hb hd he) using 1 <;> ac_rfl

def ca {k r s : ℕ} : CharGroup k r s → CharGroup k r s → CharGroup k r s :=
  Quot.map₂ cwAdd (fun _ _ _ h => rel_add (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) h)
    (fun _ _ _ h => rel_add h (fun _ _ _ _ _ _ _ _ _ _ _ => rfl))

theorem ce {k r s : ℕ} {T : Type} [Add T] {f : CharWeight → T}
    (H : ∀ w v, CharEvalEq k r s w v ↔ f w = f v) (hs : Function.Surjective f)
    (ha : ∀ w v, f (cwAdd w v) = f w + f v) :
    ∃ E : CharGroup k r s ≃ T, (∀ w, E (chiOf w) = f w) ∧ ∀ x y, E (ca x y) = E x + E y :=
  ⟨(Quot.congrRight H).trans (Setoid.quotientKerEquivOfSurjective f hs), fun _ => rfl,
    fun x y => Quot.induction_on₂ x y ha⟩

end OMA.Aux_mo_381450

theorem OMA.solution : type_of% @OMA.S_mo_381450.main := by
  open OMA.Aux_mo_381450 OMA.S_mo_381450 in
  intro k r s hk
  refine ⟨fun R _ => ⟨blocks, detrel, hits hk⟩, ca, fun m => Quot.map (cwSmul m) ?_, fun _ _ => rfl,
    fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h R _ x uA uA' uD uD' ha hb hd he
    simp only [cwSmul, zpow_mul', ← mul_zpow, h R x uA uA' uD uD' ha hb hd he]
  iterate 3 exact Quot.sound ((rel_iff hk _ _).2 fun _ _ _ _ _ _ => by simp [p,q,cwAdd,cwSmul,cwDA,cwDA',cwDD,cwDD',cwLam,cwZero])
  · intro hr hs
    have H : ∀ w v, CharEvalEq k r s w v ↔ (p w, q k w) = (p v, q k v) := fun w v => by
      rw [rel_iff hk, Prod.mk.injEq]
      refine ⟨fun H => ?_, fun h _ _ _ _ _ _ => by rw [h.1, h.2]⟩
      simpa using H (ℤ × ℤ) (1,0) (0,1) (absurd · hr.ne') (absurd · hs.ne')
    obtain ⟨E,hE,hA⟩ := ce H (fun ⟨a,b⟩ => ⟨(a,0,b,0,0), by simp [p,q]⟩)
      (fun w v => by simp [p,q,cwAdd]; constructor <;> ring)
    exact ⟨E, hA, hE _, hE _⟩
  · rintro rfl hs
    have H : ∀ w v, CharEvalEq k 0 s w v ↔ q k w = q k v := fun w v => by
      rw [rel_iff hk]
      refine ⟨fun H => ?_, fun h _ _ _ _ hr _ => by simp [hr rfl, h]⟩
      simpa using H ℤ 0 1 (fun _ => rfl) (absurd · hs.ne')
    obtain ⟨E,hE,hA⟩ := ce H (fun b => ⟨(0,0,b,0,0), by simp [q]⟩) (fun w v => by simp [q,cwAdd]; ring)
    exact ⟨Quot.sound ((H _ _).2 rfl), Quot.sound ((H _ _).2 rfl), E, hA, hE _⟩
  · rintro hr rfl
    have H : ∀ w v, CharEvalEq k r 0 w v ↔ p w * k + q k w = p v * k + q k v := fun w v => by
      rw [rel_iff hk]
      refine ⟨fun H => ?_, fun h _ _ _ _ _ hs => by simp only [hs rfl, ← natCast_zsmul, smul_smul, ← add_zsmul, h]⟩
      simpa using H ℤ k 1 (absurd · hr.ne') (fun _ => by simp)
    obtain ⟨E,hE,hA⟩ := ce H (fun b => ⟨(0,0,b,0,0), by simp [p,q]⟩) (fun w v => by simp [p,q,cwAdd]; ring)
    exact ⟨Quot.sound ((H _ _).2 (by simp [p,q,cwDD',cwZero])), Quot.sound ((H _ _).2 (by simp [p,q,cwDA',cwZero])), E, hA,
      (hE _).trans (by simp [p,q,cwLam])⟩
  · rintro rfl rfl
    have H : ∀ w v, CharEvalEq k 0 0 w v ↔ (q k w : ZMod k) = q k v := fun w v => by
      rw [rel_iff hk]
      refine ⟨fun H => by simpa using H (ZMod k) 0 1 (fun _ => rfl) (by simp), fun h G _ a l hr hs => ?_⟩
      have hl : k • l = 0 := (hs rfl).symm.trans (hr rfl)
      simpa [hr rfl] using congrArg (ZMod.lift k ⟨zmultiplesHom G l, by simpa using hl⟩) h
    obtain ⟨E,hE,hA⟩ := ce H (fun z => let ⟨i,h⟩ := ZMod.intCast_surjective z
      ⟨(0,0,i,0,0), by simpa [q] using h⟩) (fun w v => by simp [q,cwAdd])
    refine ⟨?_,?_,?_,?_,?_,fun _ h => ?_,?_⟩
    iterate 5 exact Quot.sound ((H _ _).2 (by simp [q,cwSmul,cwDD,cwDD',cwDA,cwDA',cwLam,cwZero]))
    · have := congrArg E h
      simp [chiLam,chiZero,hE,q,cwLam,cwZero,ZMod.one_eq_zero_iff] at this
      omega
    · obtain _ | n := k
      · omega
      exact ⟨E,hA,hE _⟩
