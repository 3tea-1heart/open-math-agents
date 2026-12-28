import OMAStatements.S_mo_491404
import Mathlib

section
open OMA.S_mo_491404

namespace OMA.P_mo_491404

variable (K : FinField)

abbrev F : Type := Fin K.q

instance : Zero (F K) := ⟨K.zero⟩
instance : One (F K) := ⟨K.one⟩
instance : Add (F K) := ⟨K.add⟩
instance : Mul (F K) := ⟨K.mul⟩
instance : Neg (F K) := ⟨K.neg⟩

instance : CommRing (F K) := .ofMinimalAxioms K.add_assoc K.zero_add
  (fun a => (K.add_comm _ a).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul K.left_distrib

noncomputable instance : Field (F K) := IsField.toField
  ⟨⟨0, 1, K.one_ne_zero.symm⟩, mul_comm, fun h => ⟨_, K.mul_inv _ h⟩⟩

abbrev S : Type := (F K × F K) ⊕ (F K ⊕ Unit)

def emb : S K → F K × F K × F K
  | .inl p => (1, p.1, p.2)
  | .inr (.inl b) => (0, 1, b)
  | .inr (.inr _) => (0, 0, 1)

theorem emb_norm : ∀ s : S K, IsNormVec3 K (emb K s)
  | .inl _ => .inl rfl
  | .inr (.inl _) => .inr (.inl ⟨rfl, rfl⟩)
  | .inr (.inr _) => .inr (.inr ⟨rfl, rfl, rfl⟩)

noncomputable def normEquiv : S K ≃ Line3 K :=
  .ofBijective (fun s => ⟨emb K s, emb_norm K s⟩)
    ⟨fun s t h => by
      have h : emb K s = emb K t := congrArg (·.1) h
      rcases s with ⟨a, b⟩ | a | ⟨⟩ <;> rcases t with ⟨c, d⟩ | c | ⟨⟩ <;> simp_all [emb],
    fun ⟨(x, y, z), h⟩ => by
      simp only [IsNormVec3] at h
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h
      exacts [⟨.inl (y, z), rfl⟩, ⟨.inr (.inl z), rfl⟩, ⟨.inr (.inr ()), rfl⟩]⟩

theorem card_sub {α : Type} [Fintype α] (R : α → Prop) [DecidablePred R] :
    Fintype.card {x // R x} = ∑ x, if R x then 1 else 0 :=
  (Fintype.card_subtype R).trans (Finset.card_filter _ _)

theorem equivFin_of {α β : Type} (e : α ≃ β) [Fintype β] {N : ℕ} (h : Fintype.card β = N) :
    EquivFin α N :=
  let f := e.trans (Fintype.equivFinOfCardEq h)
  ⟨f, f.symm, f.left_inv, f.right_inv⟩

noncomputable def lineEquiv (P : Vec3 K → Prop) : {l : Line3 K // P l.1} ≃ {s : S K // P (emb K s)} :=
  (normEquiv K).subtypeEquivOfSubtype.symm

noncomputable def flagEquiv (P : Vec3 K → Vec3 K → Prop) :
    {fl : Flag3 K // P fl.1.1.1 fl.1.2.1} ≃
      {st : S K × S K // dot3 K (emb K st.2) (emb K st.1) = K.zero ∧ P (emb K st.1) (emb K st.2)} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Line3 K × Plane3 K => dot3 K p.2.1 p.1.1 = K.zero) (fun p => P p.1.1 p.2.1)).trans
    ((normEquiv K).prodCongr (normEquiv K) : S K × S K ≃ Line3 K × Plane3 K).subtypeEquivOfSubtype.symm

theorem sumS (f : S K → ℕ) :
    ∑ s, f s = ∑ a : F K, ∑ b : F K, f (.inl (a, b)) + ∑ b : F K, f (.inr (.inl b)) + f (.inr (.inr ())) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

theorem dot_iff (x y z a b c : F K) :
    dot3 K (x, y, z) (a, b, c) = K.zero ↔ x * a + y * b + z * c = 0 := Iff.rfl

theorem smul_iff (a b d x y z c : F K) :
    (a, b, d) = smul3 K c (x, y, z) ↔ a = c * x ∧ b = c * y ∧ d = c * z :=
  Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)

theorem lineInv_p111 (v : F K × F K × F K) : LineInv K .p111 v :=
  ⟨(0 : F K), (smul_iff K 0 0 0 v.1 v.2.1 v.2.2 0).2 (by simp)⟩

theorem planeInv_p111 (w : F K × F K × F K) : PlaneInv K .p111 w := fun _ _ =>
  (dot_iff K w.1 w.2.1 w.2.2 0 0 0).2 (by simp)

theorem lineInv_p21 (x y z : F K) : LineInv K .p21 (x, y, z) ↔ y = 0 := by
  refine (exists_congr (smul_iff K y 0 0 x y z)).trans
    ⟨fun ⟨c, h1, h2, _⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  exact (mul_eq_zero.1 h2.symm).elim (fun hc => by simp [h1, hc]) id

theorem lineInv_p3 (x y z : F K) : LineInv K .p3 (x, y, z) ↔ y = 0 ∧ z = 0 := by
  refine (exists_congr (smul_iff K y z 0 x y z)).trans
    ⟨fun ⟨c, h1, h2, h3⟩ => ?_, fun h => ⟨0, by simp [h]⟩⟩
  by_cases hc : c = 0
  · simp [h1, h2, hc]
  have hz := (mul_eq_zero.1 h3.symm).resolve_left hc
  exact ⟨(mul_eq_zero.1 (h2.symm.trans hz)).resolve_left hc, hz⟩

theorem quotZero_p21 (x y z : F K) : QuotZero K .p21 (x, y, z) ↔ (y = 0 ∧ z = 0) ∧ x ≠ 0 := by
  refine (forall_congr' fun w : F K × F K × F K => exists_congr (smul_iff K w.2.1 0 0 x y z)).trans
    ⟨fun h => ?_, fun ⟨⟨hy, hz⟩, hx⟩ w => ⟨w.2.1 * x⁻¹, by simp [hy, hz, hx]⟩⟩
  obtain ⟨c, h1, h2, h3⟩ := h (0, 1, 0)
  have hc := left_ne_zero_of_mul_eq_one h1.symm
  exact ⟨⟨(mul_eq_zero.1 h2.symm).resolve_left hc, (mul_eq_zero.1 h3.symm).resolve_left hc⟩,
    right_ne_zero_of_mul_eq_one h1.symm⟩

theorem planeInv_p21 (x y z : F K) : PlaneInv K .p21 (x, y, z) ↔ x = 0 := by
  refine ⟨fun h => ?_, fun hx v _ => (dot_iff K x y z v.2.1 0 0).2 (by simp [hx])⟩
  have h2 : x * -x + y * 0 + z * 0 = 0 :=
    h (y, -x, 0) (show x * y + y * -x + z * 0 = 0 by ring)
  simpa using h2

theorem planeInv_p3 (x y z : F K) : PlaneInv K .p3 (x, y, z) ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h => ?_, fun ⟨hx, hy⟩ v _ => (dot_iff K x y z v.2.1 v.2.2 0).2 (by simp [hx, hy])⟩
  have hx : x * -x + y * 0 + z * 0 = 0 :=
    h (y, -x, 0) (show x * y + y * -x + z * 0 = 0 by ring)
  simp at hx
  have hy : x * z + y * -y + z * 0 = 0 :=
    h (0, z, -y) (show x * 0 + y * z + z * -y = 0 by ring)
  simp_all

theorem lin_iff (u b d : F K) (hb : b ≠ 0) : u + d * b = 0 ↔ d = -u * b⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff hb, add_eq_zero_iff_neg_eq, eq_comm]

theorem dot_count (v : F K × F K × F K) (h : IsNormVec3 K v) :
    (∑ t : S K, if dot3 K (emb K t) v = K.zero then 1 else 0) = K.q + 1 := by
  obtain ⟨x, y, z⟩ := v
  simp only [sumS, emb, dot_iff, one_mul, zero_mul, zero_add]
  by_cases hz : z = 0
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rintro rfl
        rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
        exacts [K.one_ne_zero h.symm, K.one_ne_zero (h.symm.trans hy), K.one_ne_zero (h.symm.trans hz)]
      simp [hy, hz, hx]
    · simp [hz, hy, lin_iff K _ y _ hy]
  · simp [hz, lin_iff K _ z _ hz]

theorem invLine_card (μ : Partition3) : EquivFin (InvLine3 K μ) (spalt12Count μ K.q) := by
  classical
  refine equivFin_of (lineEquiv K (LineInv K μ)) ?_
  rw [card_sub, sumS]
  cases μ <;> simp [emb, lineInv_p3, lineInv_p21, lineInv_p111, ite_and, spalt12Count, kfTilde] <;> ring

noncomputable def hallEquiv (Q : Vec3 K → Prop) :
    {l : InvLine3 K .p21 // Q l.1.1} ≃ {s : S K // LineInv K .p21 (emb K s) ∧ Q (emb K s)} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ fun l : Line3 K => Q l.1).trans
    (lineEquiv K fun v => LineInv K .p21 v ∧ Q v)

theorem hall11_card : EquivFin (HallSub21To11 K) 1 := by
  classical
  refine equivFin_of (hallEquiv K (QuotZero K .p21)) ?_
  rw [card_sub, sumS]
  simp [emb, lineInv_p21, quotZero_p21, ite_and]

theorem hall2_card : EquivFin (HallSub21To2 K) K.q := by
  classical
  refine equivFin_of (hallEquiv K (¬QuotZero K .p21 ·)) ?_
  rw [card_sub, sumS]
  simp [emb, lineInv_p21, quotZero_p21, ite_and, Finset.filter_ne']
  have := K.hq
  omega

theorem springer_card (μ : Partition3) : EquivFin (SpringerFiber3 K μ) (springerCount μ K.q) := by
  classical
  refine equivFin_of (flagEquiv K (fun v w => LineInv K μ v ∧ PlaneInv K μ w)) ?_
  rw [card_sub, Fintype.sum_prod_type]
  cases μ
  case p111 =>
    simp only [lineInv_p111, planeInv_p111, and_true, dot_count K _ (emb_norm K _)]
    simp [springerCount, kfTilde, fDeg3]
    ring
  all_goals
    simp only [sumS, emb, dot_iff, lineInv_p3, planeInv_p3, lineInv_p21, planeInv_p21]
    simp [-mul_eq_zero, ite_and, springerCount, kfTilde, fDeg3]
  have hg : ∀ b : F K, ((∑ d : F K, if d * b = 0 then 1 else 0) + if b = 0 then 1 else 0)
      = 1 + if b = 0 then K.q else 0 := fun b => by split <;> simp [*, add_comm]
  rw [Fintype.sum_eq_single (0 : F K) fun a ha => by simp [ha]]
  simp only [zero_add, if_true, hg]
  simp [Finset.sum_add_distrib]
  omega

theorem qInt_add (q a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction a with
  | zero => simp [qInt]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [qInt, ih, pow_succ]
    ring

theorem qBinom_lt (q : ℕ) : ∀ n k, n < k → qBinom q n k = 0
  | _, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp [qBinom, qBinom_lt q n (k + 1) (by omega), qBinom_lt q n k (by omega)]

theorem qBinom_self (q : ℕ) : ∀ n, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by simp [qBinom, qBinom_lt q n (n + 1), qBinom_self q n]

theorem qBinom_add (q : ℕ) : ∀ a b, qBinom q (a + b) a * qFact q a * qFact q b = qFact q (a + b)
  | 0, b => by simp [qBinom, qFact]
  | a + 1, 0 => by simp [qBinom_self, qFact]
  | a + 1, b + 1 => by
    have h1 := qBinom_add q (a + 1) b
    have h2 := qBinom_add q a (b + 1)
    have h3 := qInt_add q (a + 1) (b + 1)
    rw [Nat.add_right_comm] at h1
    rw [← add_assoc] at h2
    rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega] at h3 ⊢
    rw [qBinom, qFact.eq_2 q (a + b + 1), h3]
    calc _ = q ^ (a + 1) * qInt q (b + 1) * (qBinom q (a + b + 1) (a + 1) * qFact q (a + 1) * qFact q b)
          + qInt q (a + 1) * (qBinom q (a + b + 1) a * qFact q a * qFact q (b + 1)) := by
          simp only [qFact]; ring
      _ = _ := by rw [h1, h2]; ring

theorem geom (p : ℕ) : ∀ l, p * qInt (p + 1) l + 1 = (p + 1) ^ l
  | 0 => by simp [qInt]
  | l + 1 => by rw [pow_succ, ← geom p l, qInt]; ring

theorem glAux (p m : ℕ) : ∀ j r, m = j + r → glOrderAux (p + 1) m j * qFact (p + 1) r
    = (p + 1) ^ (∑ i ∈ Finset.range j, i) * p ^ j * qFact (p + 1) m
  | 0, r, h => by simp [glOrderAux, h]
  | j + 1, r, h => by
    have ih := glAux p m j (r + 1) (by omega)
    have hs : (p + 1) ^ m - (p + 1) ^ j = (p + 1) ^ j * (p * qInt (p + 1) (r + 1)) := by
      rw [show m = j + (r + 1) by omega, pow_add, ← geom p (r + 1), mul_add_one, Nat.add_sub_cancel]
    rw [glOrderAux, hs, Finset.sum_range_succ, pow_add]
    calc _ = (p + 1) ^ j * p * (glOrderAux (p + 1) m j * qFact (p + 1) (r + 1)) := by rw [qFact]; ring
      _ = _ := by rw [ih]; ring

theorem glOrder_eq (q n : ℕ) (hq : 1 ≤ q) :
    glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h := glAux p n n 0 rfl
  simp only [qFact, mul_one, Finset.sum_range_id] at h
  rw [glOrder, h, Nat.add_sub_cancel]
  ring

end OMA.P_mo_491404

theorem OMA.solution : type_of% @OMA.S_mo_491404.main := by
  refine ⟨fun lam t x0 x1 x2 => ?_, fun lam μ q => ?_, fun t x0 x1 x2 => ?_,
    fun K μ => ⟨OMA.P_mo_491404.springer_card K μ, OMA.P_mo_491404.invLine_card K μ⟩,
    fun K => ⟨OMA.P_mo_491404.hall11_card K, OMA.P_mo_491404.hall2_card K⟩,
    fun q n k => ⟨fun h => ?_, OMA.P_mo_491404.glOrder_eq q n⟩, rfl, rfl⟩
  on_goal 4 => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h; simpa using OMA.P_mo_491404.qBinom_add q k m
  on_goal 2 => cases lam <;> cases μ <;> refine ⟨?_, fun s => ?_⟩ <;> simp [kfHomog, kfTilde, nPart3] <;> ring
  cases lam
  all_goals
    simp only [hlAlternant, hlTerm, vLam3, vdm3, hlP3, monSym3, schur3, kfHomog, hlP2, hlP11, hlP1, part3Tuple]
    and_intros <;> first | trivial | ring

end
