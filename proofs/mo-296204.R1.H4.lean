import OMAReductions.R_mo_296204_R1

-- Step mo-296204.R1.H4: hypothesis H4 of reduction mo-296204.R1
-- Proof via exact rational line-arrangement decomposition of `region p`
-- and compactness-based grid refutation on `(Circle × closedBall 0 R)^m`.

namespace OMA.Proof_mo_296204_R1_H4

open OMA.S_mo_296204 Set Metric

section PrimrecHelpers

private lemma rePred_exists_nat {α : Type*} [Primcodable α]
    {R : α → ℕ → Prop} [DecidableRel R] (hR : PrimrecRel R) :
    REPred (fun a => ∃ k : ℕ, R a k) := by
  have hcomp : Computable₂ (fun a k => decide (R a k)) := hR.decide.to_comp
  let f : α → ℕ →. Bool := fun a k => Part.some (decide (R a k))
  have hp : Partrec (fun a => Nat.rfind (f a)) :=
    Partrec.rfind hcomp.partrec
  refine hp.dom_re.of_eq fun a => ?_
  change (Nat.rfind (f a)).Dom ↔ ∃ k : ℕ, R a k
  rw [Nat.rfind_dom]
  simp [f]

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} [DecidableRel R] (hR : PrimrecRel R) :
    REPred (fun a => ∃ b : β, R a b) := by
  let Q : α → ℕ → Prop := fun a n =>
    match Encodable.decode₂ β n with
    | some b => R a b
    | none => False
  letI : DecidableRel Q := fun a n => by
    dsimp [Q]
    cases Encodable.decode₂ β n with
    | none => exact isFalse id
    | some b => exact inferInstance
  have hQ : PrimrecRel Q := by
    have hdec : Primrec (fun p : α × ℕ => Encodable.decode₂ β p.2) :=
      Primrec.decode₂.comp Primrec.snd
    have hbool : Primrec (fun p : α × ℕ =>
        Option.casesOn (motive := fun _ => Bool) (Encodable.decode₂ β p.2) false (fun b => decide (R p.1 b))) :=
      Primrec.option_casesOn hdec (Primrec.const false)
        (show Primrec₂ (fun (p : α × ℕ) (b : β) => decide (R p.1 b)) from
          hR.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    refine Primrec₂.primrecRel (hbool.of_eq fun p => ?_)
    cases h : Encodable.decode₂ β p.2 <;> simp [Q, h]
  refine (rePred_exists_nat hQ).of_eq fun a => ?_
  constructor
  · rintro ⟨n, hn⟩
    cases hd : Encodable.decode₂ β n with
    | none => simp [Q, hd] at hn
    | some b =>
      simp only [Q, hd] at hn
      exact ⟨b, hn⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, ?_⟩
    simp [Q, Encodable.encodek₂, hb]

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * p.1) p.2) :=
    Primrec.nat_rec' Primrec.snd (Primrec.const 1)
      (show Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * p.1) from
        Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  refine h.of_eq fun ⟨a, b⟩ => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp [Nat.pow_succ, ih]

private lemma primrecPred_exists_lt {α : Type*} [Primcodable α]
    {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred (fun a => ∃ i < b a, R a i) := by
  have h := (PrimrecRel.exists_mem_list (R := fun (i : ℕ) (a : α) => R a i) hR.swap).comp
    (Primrec.list_range.comp hb) Primrec.id
  exact h.of_eq fun a => by simp [List.mem_range]

private lemma primrecPred_exists_lt' {α : Type*} [Primcodable α]
    {b : α → ℕ} {P : α × ℕ → Prop}
    (hb : Primrec b) (hP : PrimrecPred P) :
    PrimrecPred (fun a => ∃ i < b a, P (a, i)) :=
  primrecPred_exists_lt hb (show PrimrecRel (fun a i => P (a, i)) from hP)

private lemma primrecPred_forall_lt {α : Type*} [Primcodable α]
    {b : α → ℕ} {R : α → ℕ → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) :
    PrimrecPred (fun a => ∀ i < b a, R a i) := by
  have h := (PrimrecRel.forall_mem_list (R := fun (i : ℕ) (a : α) => R a i) hR.swap).comp
    (Primrec.list_range.comp hb) Primrec.id
  exact h.of_eq fun a => by simp [List.mem_range]

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun a => by classical exact imp_iff_not_or.symm

private def countLt {α : Type*} (p : α → ℕ → Bool) (a : α) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countLt p a m + if p a m then 1 else 0

private lemma primrec_countLt {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Primrec₂ p) : Primrec₂ (countLt p) := by
  have h : Primrec (fun x : α × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0
        (fun i acc => acc + bif p x.1 i then 1 else 0) x.2) :=
    Primrec.nat_rec' Primrec.snd (Primrec.const 0)
      (show Primrec₂ (fun (x : α × ℕ) (q : ℕ × ℕ) => q.2 + bif p x.1 q.1 then 1 else 0) from
        Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.cond (hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 1) (Primrec.const 0)))
  refine h.of_eq fun ⟨a, m⟩ => ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countLt, ih]
    cases p a m <;> rfl

private lemma countLt_eq_card_filter {α : Type*} (p : α → ℕ → Bool) (a : α) (m : ℕ) :
    countLt p a m = ((Finset.range m).filter (fun i => p a i = true)).card := by
  induction m with
  | zero => simp [countLt]
  | succ m ih =>
    rw [countLt, Finset.range_add_one, Finset.filter_insert]
    by_cases hm : p a m = true
    · rw [if_pos hm, if_pos hm, Finset.card_insert_of_notMem (by simp), ih]
    · have hf : p a m = false := Bool.eq_false_iff.mpr hm
      rw [if_neg hm, hf]
      simp [ih]

/-- Signed integers represented as pairs `(pos, neg) : ℕ × ℕ` denoting `(pos : ℤ) - (neg : ℤ)`. -/
private abbrev SInt := ℕ × ℕ

private def sval (x : SInt) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)

private def sOfNat (k : ℕ) : SInt := (k, 0)
private def sneg (x : SInt) : SInt := (x.2, x.1)
private def sadd (x y : SInt) : SInt := (x.1 + y.1, x.2 + y.2)
private def ssub (x y : SInt) : SInt := (x.1 + y.2, x.2 + y.1)
private def smul (x y : SInt) : SInt := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def sabs (x : SInt) : ℕ := (x.1 - x.2) + (x.2 - x.1)
private def slt (x y : SInt) : Prop := x.1 + y.2 < y.1 + x.2
private def sle (x y : SInt) : Prop := x.1 + y.2 ≤ y.1 + x.2
private def seq (x y : SInt) : Prop := x.1 + y.2 = y.1 + x.2

private instance : DecidableRel slt := fun x y => Nat.decLt _ _
private instance : DecidableRel sle := fun x y => Nat.decLe _ _
private instance : DecidableRel seq := fun x y => Nat.decEq _ _

private lemma sval_ofNat (k : ℕ) : sval (sOfNat k) = (k : ℤ) := by simp [sval, sOfNat]
private lemma sval_neg (x : SInt) : sval (sneg x) = -sval x := by simp [sval, sneg]
private lemma sval_add (x y : SInt) : sval (sadd x y) = sval x + sval y := by
  simp only [sval, sadd, Nat.cast_add]; ring
private lemma sval_sub (x y : SInt) : sval (ssub x y) = sval x - sval y := by
  simp only [sval, ssub, Nat.cast_add]; ring
private lemma sval_mul (x y : SInt) : sval (smul x y) = sval x * sval y := by
  simp only [sval, smul, Nat.cast_add, Nat.cast_mul]; ring
private lemma sabs_eq (x : SInt) : (sabs x : ℤ) = |sval x| := by
  unfold sabs sval
  by_cases h : x.2 ≤ x.1
  · have h0 : x.2 - x.1 = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, add_zero, Nat.cast_sub h, abs_of_nonneg (by omega)]
  · have h1 : x.1 ≤ x.2 := by omega
    have h0 : x.1 - x.2 = 0 := Nat.sub_eq_zero_of_le h1
    rw [h0, zero_add, Nat.cast_sub h1, abs_of_nonpos (by omega)]
    ring
private lemma slt_iff (x y : SInt) : slt x y ↔ sval x < sval y := by
  unfold slt sval; omega
private lemma sle_iff (x y : SInt) : sle x y ↔ sval x ≤ sval y := by
  unfold sle sval; omega
private lemma seq_iff (x y : SInt) : seq x y ↔ sval x = sval y := by
  unfold seq sval; omega

private lemma primrec_sOfNat : Primrec sOfNat := Primrec.pair Primrec.id (Primrec.const 0)
private lemma primrec_sneg : Primrec sneg := Primrec.pair Primrec.snd Primrec.fst
private lemma primrec_sadd : Primrec₂ sadd :=
  Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
private lemma primrec_ssub : Primrec₂ ssub :=
  Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
private lemma primrec_smul : Primrec₂ smul :=
  Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
private lemma primrec_sabs : Primrec sabs :=
  Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
    (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
private lemma primrecRel_slt : PrimrecRel slt :=
  Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
private lemma primrecRel_sle : PrimrecRel sle :=
  Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
private lemma primrecRel_seq : PrimrecRel seq :=
  Primrec.eq.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

/-- Flip sign of numerator when denominator is negative, returning `(signed_num, |den|)`. -/
private def normFrac (num den : SInt) : SInt × ℕ :=
  (if slt (0, 0) den then num else sneg num, sabs den)

private lemma primrec_normFrac : Primrec₂ normFrac :=
  Primrec.pair
    (Primrec.ite (primrecRel_slt.comp (Primrec.const (0, 0)) Primrec.snd)
      Primrec.fst (primrec_sneg.comp Primrec.fst))
    (primrec_sabs.comp Primrec.snd)

private lemma normFrac_val (num den : SInt) (hd : sval den ≠ 0) :
    0 < (normFrac num den).2 ∧
    (sval (normFrac num den).1 : ℝ) / ((normFrac num den).2 : ℝ) =
      (sval num : ℝ) / (sval den : ℝ) := by
  have habs : (sabs den : ℤ) = |sval den| := sabs_eq den
  have hpos : 0 < sabs den := by
    have : (0 : ℤ) < (sabs den : ℤ) := habs ▸ abs_pos.mpr hd
    exact_mod_cast this
  refine ⟨hpos, ?_⟩
  unfold normFrac
  dsimp only
  by_cases h : slt (0, 0) den
  · rw [if_pos h]
    have hgt : 0 < sval den := (slt_iff _ _).mp h
    have heq : (sabs den : ℤ) = sval den := by rw [habs, abs_of_pos hgt]
    have hreal : (sabs den : ℝ) = (sval den : ℝ) := by exact_mod_cast heq
    rw [hreal]
  · rw [if_neg h, sval_neg]
    have hlt : sval den < 0 := by
      have hle : sval den ≤ 0 :=
        not_lt.mp (by simpa [sval] using (slt_iff (0, 0) den).not.mp h)
      exact lt_of_le_of_ne hle hd
    have heq : (sabs den : ℤ) = -sval den := by rw [habs, abs_of_neg hlt]
    have hreal : (sabs den : ℝ) = -(sval den : ℝ) := by exact_mod_cast heq
    rw [Int.cast_neg, hreal, neg_div_neg_eq]

end PrimrecHelpers

section PolygonGeometry

variable {n : ℕ}

private def polyOf (v : Fin n → ℕ × ℕ) : Polygon ℂ n :=
  ⟨fun i => (v i).1 + (v i).2 * Complex.I⟩

private def vx (v : Fin n → ℕ × ℕ) (i : ℕ) : ℕ :=
  (List.ofFn (fun j : Fin n => (v j).1)).getD i 0

private def vy (v : Fin n → ℕ × ℕ) (i : ℕ) : ℕ :=
  (List.ofFn (fun j : Fin n => (v j).2)).getD i 0

private lemma vx_eq (v : Fin n → ℕ × ℕ) (i : Fin n) : vx v i.1 = (v i).1 := by
  simp [vx, List.getD_eq_getElem]

private lemma vy_eq (v : Fin n → ℕ × ℕ) (i : Fin n) : vy v i.1 = (v i).2 := by
  simp [vy, List.getD_eq_getElem]

private lemma primrec_vx : Primrec₂ (vx (n := n)) := by
  have hl : Primrec (fun v : Fin n → ℕ × ℕ => List.ofFn (fun j : Fin n => (v j).1)) :=
    Primrec.list_ofFn fun j => Primrec.fst.comp (Primrec.fin_app.comp Primrec.id (Primrec.const j))
  exact (Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd

private lemma primrec_vy : Primrec₂ (vy (n := n)) := by
  have hl : Primrec (fun v : Fin n → ℕ × ℕ => List.ofFn (fun j : Fin n => (v j).2)) :=
    Primrec.list_ofFn fun j => Primrec.snd.comp (Primrec.fin_app.comp Primrec.id (Primrec.const j))
  exact (Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd

/-- Coordinate upper bound `B_p`: strictly above every coordinate of every vertex. -/
private def coordBoundAux (v : Fin n → ℕ × ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => coordBoundAux v m + vx v m + vy v m

private def coordBound (v : Fin n → ℕ × ℕ) : ℕ := coordBoundAux v n

private lemma primrec_coordBound : Primrec (coordBound (n := n)) := by
  have h : Primrec₂ (coordBoundAux (n := n)) := by
    have hrec : Primrec (fun p : (Fin n → ℕ × ℕ) × ℕ =>
        Nat.rec (motive := fun _ => ℕ) 1
          (fun m acc => acc + vx p.1 m + vy p.1 m) p.2) :=
      Primrec.nat_rec' Primrec.snd (Primrec.const 1)
        (show Primrec₂ (fun (p : (Fin n → ℕ × ℕ) × ℕ) (q : ℕ × ℕ) =>
            q.2 + vx p.1 q.1 + vy p.1 q.1) from
          Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
              (primrec_vx.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
            (primrec_vy.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
    refine hrec.of_eq fun ⟨v, m⟩ => ?_
    induction m with
    | zero => rfl
    | succ m ih => simp [coordBoundAux, ih]
  exact h.comp Primrec.id (Primrec.const n)

private lemma coordBound_pos (v : Fin n → ℕ × ℕ) : 1 ≤ coordBound v := by
  unfold coordBound
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    have : ∀ k, 1 ≤ coordBoundAux v k := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ihk => simp only [coordBoundAux]; omega
    exact this (m + 1)

private lemma vx_lt_coordBound (v : Fin n → ℕ × ℕ) (i : Fin n) :
    (v i).1 < coordBound v := by
  have haux : ∀ k, i.1 < k → vx v i.1 < coordBoundAux v k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [coordBoundAux]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · have : 1 ≤ coordBoundAux v i.1 := by
          clear hk ih
          induction i.1 with
          | zero => exact le_rfl
          | succ m ihm => simp only [coordBoundAux]; omega
        omega
      · have := ih hlt; omega
  rw [← vx_eq]
  exact haux n i.2

private lemma vy_lt_coordBound (v : Fin n → ℕ × ℕ) (i : Fin n) :
    (v i).2 < coordBound v := by
  have haux : ∀ k, i.1 < k → vy v i.1 < coordBoundAux v k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [coordBoundAux]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · have : 1 ≤ coordBoundAux v i.1 := by
          clear hk ih
          induction i.1 with
          | zero => exact le_rfl
          | succ m ihm => simp only [coordBoundAux]; omega
        omega
      · have := ih hlt; omega
  rw [← vy_eq]
  exact haux n i.2

/-- Decidable collinearity predicate via pairwise cross products in `ℕ`. -/
private def IsCollinearV (v : Fin n → ℕ × ℕ) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n,
    vx v j * vy v k + vx v i * vy v j + vx v k * vy v i =
      vy v j * vx v k + vy v i * vx v j + vy v k * vx v i

private instance (v : Fin n → ℕ × ℕ) : Decidable (IsCollinearV v) := by
  unfold IsCollinearV; infer_instance

private lemma primrecPred_isCollinearV : PrimrecPred (IsCollinearV (n := n)) := by
  have hinner : PrimrecRel (fun (p : ((Fin n → ℕ × ℕ) × ℕ) × ℕ) (k : ℕ) =>
      vx p.1.1 p.2 * vy p.1.1 k + vx p.1.1 p.1.2 * vy p.1.1 p.2 + vx p.1.1 k * vy p.1.1 p.1.2 =
        vy p.1.1 p.2 * vx p.1.1 k + vy p.1.1 p.1.2 * vx p.1.1 p.2 + vy p.1.1 k * vx p.1.1 p.1.2) := by
    let gv : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ → (Fin n → ℕ × ℕ) := fun q => q.1.1.1
    let gi : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ → ℕ := fun q => q.1.1.2
    let gj : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ → ℕ := fun q => q.1.2
    let gk : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ → ℕ := fun q => q.2
    have hgv : Primrec gv := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hgi : Primrec gi := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hgj : Primrec gj := Primrec.snd.comp Primrec.fst
    have hgk : Primrec gk := Primrec.snd
    have hxi := primrec_vx.comp hgv hgi
    have hyi := primrec_vy.comp hgv hgi
    have hxj := primrec_vx.comp hgv hgj
    have hyj := primrec_vy.comp hgv hgj
    have hxk := primrec_vx.comp hgv hgk
    have hyk := primrec_vy.comp hgv hgk
    exact Primrec.eq.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hxj hyk)
        (Primrec.nat_mul.comp hxi hyj)) (Primrec.nat_mul.comp hxk hyi))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hyj hxk)
        (Primrec.nat_mul.comp hyi hxj)) (Primrec.nat_mul.comp hyk hxi))
  have hk : PrimrecRel (fun (p : (Fin n → ℕ × ℕ) × ℕ) (j : ℕ) =>
      ∀ k < n, vx p.1 j * vy p.1 k + vx p.1 p.2 * vy p.1 j + vx p.1 k * vy p.1 p.2 =
        vy p.1 j * vx p.1 k + vy p.1 p.2 * vx p.1 j + vy p.1 k * vx p.1 p.2) :=
    primrecPred_forall_lt (Primrec.const n) hinner
  have hj : PrimrecRel (fun (v : Fin n → ℕ × ℕ) (i : ℕ) =>
      ∀ j < n, ∀ k < n, vx v j * vy v k + vx v i * vy v j + vx v k * vy v i =
        vy v j * vx v k + vy v i * vx v j + vy v k * vx v i) :=
    primrecPred_forall_lt (Primrec.const n) hk
  exact primrecPred_forall_lt (Primrec.const n) hj

private lemma collinear_iff_isCollinearV (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    Collinear ℝ (Set.range (polyOf v).vertices) ↔ IsCollinearV v := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, w, hw⟩ i hi j hj k hk
    obtain ⟨ri, hri⟩ := hw ((polyOf v).vertices ⟨i, hi⟩) ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨rj, hrj⟩ := hw ((polyOf v).vertices ⟨j, hj⟩) ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨rk, hrk⟩ := hw ((polyOf v).vertices ⟨k, hk⟩) ⟨⟨k, hk⟩, rfl⟩
    have hre (idx : Fin n) (r : ℝ) (hr : (polyOf v).vertices idx = r • w +ᵥ p₀) :
        ((v idx).1 : ℝ) = r * w.re + p₀.re := by
      have := congrArg Complex.re hr
      simpa [polyOf] using this
    have him (idx : Fin n) (r : ℝ) (hr : (polyOf v).vertices idx = r • w +ᵥ p₀) :
        ((v idx).2 : ℝ) = r * w.im + p₀.im := by
      have := congrArg Complex.im hr
      simpa [polyOf] using this
    have hxi := hre ⟨i, hi⟩ ri hri
    have hyi := him ⟨i, hi⟩ ri hri
    have hxj := hre ⟨j, hj⟩ rj hrj
    have hyj := him ⟨j, hj⟩ rj hrj
    have hxk := hre ⟨k, hk⟩ rk hrk
    have hyk := him ⟨k, hk⟩ rk hrk
    have heqR : ((v ⟨j, hj⟩).1 : ℝ) * (v ⟨k, hk⟩).2 + (v ⟨i, hi⟩).1 * (v ⟨j, hj⟩).2 +
        (v ⟨k, hk⟩).1 * (v ⟨i, hi⟩).2 =
        (v ⟨j, hj⟩).2 * (v ⟨k, hk⟩).1 + (v ⟨i, hi⟩).2 * (v ⟨j, hj⟩).1 +
        (v ⟨k, hk⟩).2 * (v ⟨i, hi⟩).1 := by
      rw [hxi, hyi, hxj, hyj, hxk, hyk]; ring
    rw [vx_eq v ⟨i, hi⟩, vy_eq v ⟨i, hi⟩, vx_eq v ⟨j, hj⟩, vy_eq v ⟨j, hj⟩,
      vx_eq v ⟨k, hk⟩, vy_eq v ⟨k, hk⟩]
    exact_mod_cast heqR
  · intro hcol
    let i0 : Fin n := ⟨0, hn⟩
    by_cases hall : ∀ j : Fin n, (polyOf v).vertices j = (polyOf v).vertices i0
    · refine ⟨(polyOf v).vertices i0, 0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact ⟨0, by simp [hall j]⟩
    · push Not at hall
      obtain ⟨j0, hj0⟩ := hall
      let p0 := (polyOf v).vertices i0
      let w := (polyOf v).vertices j0 - p0
      have hwne : w ≠ 0 := sub_ne_zero.mpr hj0
      refine ⟨p0, w, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hcrossN := hcol i0.1 i0.2 j0.1 j0.2 k.1 k.2
      rw [vx_eq, vy_eq, vx_eq, vy_eq, vx_eq, vy_eq] at hcrossN
      have hcrossR : ((v j0).1 : ℝ) * (v k).2 + (v i0).1 * (v j0).2 + (v k).1 * (v i0).2 =
          (v j0).2 * (v k).1 + (v i0).2 * (v j0).1 + (v k).2 * (v i0).1 := by
        exact_mod_cast hcrossN
      have hdet : w.re * ((polyOf v).vertices k - p0).im =
          w.im * ((polyOf v).vertices k - p0).re := by
        simp only [w, p0, polyOf, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        linarith
      by_cases hre : w.re ≠ 0
      · refine ⟨((polyOf v).vertices k - p0).re / w.re, ?_⟩
        apply Complex.ext
        · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have := div_mul_cancel₀ ((polyOf v).vertices k - p0).re hre
          simp only [Complex.sub_re] at this ⊢
          linarith
        · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          have h1 : (((polyOf v).vertices k - p0).re / w.re) * w.im =
              ((polyOf v).vertices k - p0).im := by
            rw [div_mul_eq_mul_div, mul_comm, ← hdet, mul_div_cancel_left₀ _ hre]
          simp only [Complex.sub_im] at h1 ⊢
          linarith
      · push Not at hre
        have him : w.im ≠ 0 := by
          intro him0
          exact hwne (Complex.ext (by simp [hre]) (by simp [him0]))
        refine ⟨((polyOf v).vertices k - p0).im / w.im, ?_⟩
        apply Complex.ext
        · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre, mul_zero, zero_add]
          have : w.im * ((polyOf v).vertices k - p0).re = 0 := by rw [← hdet, hre, zero_mul]
          have h0 : ((polyOf v).vertices k - p0).re = 0 := (mul_eq_zero.mp this).resolve_left him
          simp only [Complex.sub_re] at h0
          linarith
        · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          have := div_mul_cancel₀ ((polyOf v).vertices k - p0).im him
          simp only [Complex.sub_im] at this ⊢
          linarith

/-- The `2*n + 4` integer lines `(A, B, C)` defining the arrangement of `polyOf v`:
- `0 ≤ j < n`: edge line through `v j` and `v ((j + 1) % n)`
- `n ≤ j < 2*n`: horizontal line `y - vy (j - n) = 0`
- `2*n`: `y + 1 = 0`
- `2*n + 1`: `y - (coordBound v + 1) = 0`
- `2*n + 2`: `x + 1 = 0`
- `2*n + 3`: `x - (coordBound v + 1) = 0` -/
private def lineA (v : Fin n → ℕ × ℕ) (j : ℕ) : SInt :=
  if j < n then (vy v j, vy v ((j + 1) % n))
  else if j = 2 * n + 2 then (1, 0)
  else if j = 2 * n + 3 then (1, 0)
  else (0, 0)

private def lineB (v : Fin n → ℕ × ℕ) (j : ℕ) : SInt :=
  if j < n then (vx v ((j + 1) % n), vx v j)
  else if j < 2 * n + 2 then (1, 0)
  else (0, 0)

private def lineC (v : Fin n → ℕ × ℕ) (j : ℕ) : SInt :=
  if j < n then (vx v j * vy v ((j + 1) % n), vx v ((j + 1) % n) * vy v j)
  else if j < 2 * n then (0, vy v (j - n))
  else if j = 2 * n then (1, 0)
  else if j = 2 * n + 1 then (0, coordBound v + 1)
  else if j = 2 * n + 2 then (1, 0)
  else (0, coordBound v + 1)

private def lineNonTriv (v : Fin n → ℕ × ℕ) (j : ℕ) : Prop :=
  ¬ seq (lineA v j) (0, 0) ∨ ¬ seq (lineB v j) (0, 0)

private instance (v : Fin n → ℕ × ℕ) (j : ℕ) : Decidable (lineNonTriv v j) := by
  unfold lineNonTriv; infer_instance

private lemma primrec_lineA : Primrec₂ (lineA (n := n)) := by
  have hnext : Primrec (fun p : (Fin n → ℕ × ℕ) × ℕ => (p.2 + 1) % n) :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const n)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const n))
    (Primrec.pair (primrec_vy.comp Primrec.fst Primrec.snd) (primrec_vy.comp Primrec.fst hnext))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (2 * n + 2)))
      (Primrec.const (1, 0))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (2 * n + 3)))
        (Primrec.const (1, 0)) (Primrec.const (0, 0))))

private lemma primrec_lineB : Primrec₂ (lineB (n := n)) := by
  have hnext : Primrec (fun p : (Fin n → ℕ × ℕ) × ℕ => (p.2 + 1) % n) :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const n)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const n))
    (Primrec.pair (primrec_vx.comp Primrec.fst hnext) (primrec_vx.comp Primrec.fst Primrec.snd))
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const (2 * n + 2)))
      (Primrec.const (1, 0)) (Primrec.const (0, 0)))

private lemma primrec_lineC : Primrec₂ (lineC (n := n)) := by
  have hnext : Primrec (fun p : (Fin n → ℕ × ℕ) × ℕ => (p.2 + 1) % n) :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const n)
  have hcb1 : Primrec (fun p : (Fin n → ℕ × ℕ) × ℕ => coordBound p.1 + 1) :=
    Primrec.succ.comp (primrec_coordBound.comp Primrec.fst)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const n))
    (Primrec.pair
      (Primrec.nat_mul.comp (primrec_vx.comp Primrec.fst Primrec.snd)
        (primrec_vy.comp Primrec.fst hnext))
      (Primrec.nat_mul.comp (primrec_vx.comp Primrec.fst hnext)
        (primrec_vy.comp Primrec.fst Primrec.snd)))
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const (2 * n)))
      (Primrec.pair (Primrec.const 0)
        (primrec_vy.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const n))))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (2 * n)))
        (Primrec.const (1, 0))
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (2 * n + 1)))
          (Primrec.pair (Primrec.const 0) hcb1)
          (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (2 * n + 2)))
            (Primrec.const (1, 0))
            (Primrec.pair (Primrec.const 0) hcb1)))))

private lemma primrecRel_lineNonTriv : PrimrecRel (lineNonTriv (n := n)) :=
  (primrecRel_seq.comp primrec_lineA (Primrec.const (0, 0))).not.or
    (primrecRel_seq.comp primrec_lineB (Primrec.const (0, 0))).not

private def evalLine (v : Fin n → ℕ × ℕ) (j : ℕ) (z : ℂ) : ℝ :=
  (sval (lineA v j) : ℝ) * z.re + (sval (lineB v j) : ℝ) * z.im + (sval (lineC v j) : ℝ)

private lemma coe_finRotate_mod (hn : 0 < n) (i : Fin n) :
    (finRotate n i : ℕ) = (i.1 + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coe_finRotate]
  split_ifs with h
  · have : i.1 = m := congrArg Fin.val h
    rw [this, Nat.mod_self]
  · have hlt : i.1 < m := by
      have hne : i.1 ≠ m := fun heq => h (Fin.ext heq)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]

private lemma evalLine_edge_zero (hn : 0 < n) (v : Fin n → ℕ × ℕ) (i : Fin n)
    {w : ℂ} (hw : w ∈ (polyOf v).edgeSet ℝ i) :
    evalLine v i.1 w = 0 := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hw
  obtain ⟨t, -, rfl⟩ := hw
  simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, evalLine, lineA, lineB,
    lineC, if_pos i.2, sval]
  have hrot := coe_finRotate_mod hn i
  have hx1 : vx v i.1 = (v i).1 := vx_eq v i
  have hy1 : vy v i.1 = (v i).2 := vy_eq v i
  have hx2 : vx v ((i.1 + 1) % n) = (v (finRotate n i)).1 := by rw [← hrot, vx_eq]
  have hy2 : vy v ((i.1 + 1) % n) = (v (finRotate n i)).2 := by rw [← hrot, vy_eq]
  rw [hx1, hy1, hx2, hy2]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  push_cast
  ring

private lemma crosses_iff_evalLine (hn : 0 < n) (v : Fin n → ℕ × ℕ) (z : ℂ) (i : Fin n) :
    Crosses (polyOf v) z i ↔
      (((v i).2 : ℝ) ≤ z.im ∧ z.im < ((v (finRotate n i)).2 : ℝ) ∧ 0 < evalLine v i.1 z) ∨
      (((v (finRotate n i)).2 : ℝ) ≤ z.im ∧ z.im < ((v i).2 : ℝ) ∧ evalLine v i.1 z < 0) := by
  unfold Crosses
  have him1 : ((polyOf v) i).im = ((v i).2 : ℝ) := by simp [polyOf]
  have him2 : ((polyOf v) (finRotate n i)).im = ((v (finRotate n i)).2 : ℝ) := by simp [polyOf]
  have hre1 : ((polyOf v) i).re = ((v i).1 : ℝ) := by simp [polyOf]
  have hre2 : ((polyOf v) (finRotate n i)).re = ((v (finRotate n i)).1 : ℝ) := by simp [polyOf]
  have hrot := coe_finRotate_mod hn i
  have heval : evalLine v i.1 z =
      (((v i).2 : ℝ) - (v (finRotate n i)).2) * z.re +
      (((v (finRotate n i)).1 : ℝ) - (v i).1) * z.im +
      (((v i).1 : ℝ) * (v (finRotate n i)).2 - (v (finRotate n i)).1 * (v i).2) := by
    simp only [evalLine, lineA, lineB, lineC, if_pos i.2, sval, vx_eq, vy_eq, ← hrot]
    push_cast
    ring
  rw [him1, him2, heval]
  set x1 : ℝ := ((v i).1 : ℝ)
  set y1 : ℝ := ((v i).2 : ℝ)
  set x2 : ℝ := ((v (finRotate n i)).1 : ℝ)
  set y2 : ℝ := ((v (finRotate n i)).2 : ℝ)
  have hedge : ∀ w, w ∈ (polyOf v).edgeSet ℝ i ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        w.re = (1 - t) * x1 + t * x2 ∧ w.im = (1 - t) * y1 + t * y2 := by
    intro w
    rw [Polygon.edgeSet_eq_image_edgePath]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_, ?_⟩ <;>
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, x1, y1, x2, y2]
    · rintro ⟨t, ht, hwr, hwi⟩
      refine ⟨t, ht, ?_⟩
      apply Complex.ext
      · simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, x1, y1, x2, y2] using hwr.symm
      · simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, x1, y1, x2, y2] using hwi.symm
  constructor
  · rintro ⟨hmin, hmax, w, hw, hwim, hre⟩
    obtain ⟨t, ht, hwr, hwi⟩ := (hedge w).mp hw
    have hne : y1 ≠ y2 := by
      intro heq; simp only [heq, min_self, max_self] at hmin hmax; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [min_eq_left hlt.le] at hmin
      rw [max_eq_right hlt.le] at hmax
      refine ⟨hmin, hmax, ?_⟩
      have hdy : 0 < y2 - y1 := by linarith
      have ht_eq : t = (z.im - y1) / (y2 - y1) := by
        apply eq_div_of_mul_eq hdy.ne'
        linarith
      rw [ht_eq] at hwr
      have hmul : z.re * (y2 - y1) < w.re * (y2 - y1) := mul_lt_mul_of_pos_right hre hdy
      have hwmul : w.re * (y2 - y1) = (y2 - z.im) * x1 + (z.im - y1) * x2 := by
        rw [hwr]; field_simp [hdy.ne']; ring
      nlinarith
    · right
      rw [min_eq_right hgt.le] at hmin
      rw [max_eq_left hgt.le] at hmax
      refine ⟨hmin, hmax, ?_⟩
      have hdy : y2 - y1 < 0 := by linarith
      have ht_eq : t = (z.im - y1) / (y2 - y1) := by
        apply eq_div_of_mul_eq hdy.ne
        linarith
      rw [ht_eq] at hwr
      have hmul : w.re * (y2 - y1) < z.re * (y2 - y1) := mul_lt_mul_of_neg_right hre hdy
      have hwmul : w.re * (y2 - y1) = (y2 - z.im) * x1 + (z.im - y1) * x2 := by
        rw [hwr]; field_simp [hdy.ne]; ring
      nlinarith
  · rintro (⟨h1, h2, hpos⟩ | ⟨h1, h2, hneg⟩)
    · have hlt : y1 < y2 := lt_of_le_of_lt h1 h2
      have hdy : 0 < y2 - y1 := by linarith
      let t : ℝ := (z.im - y1) / (y2 - y1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hdy.le
      have ht1 : t ≤ 1 := (div_le_one hdy).mpr (by linarith)
      let w : ℂ := (((1 - t) * x1 + t * x2 : ℝ) : ℂ) + (((1 - t) * y1 + t * y2 : ℝ) : ℂ) * Complex.I
      refine ⟨by rw [min_eq_left hlt.le]; exact h1, by rw [max_eq_right hlt.le]; exact h2, w, ?_, ?_, ?_⟩
      · exact (hedge w).mpr ⟨t, ⟨ht0, ht1⟩, by simp [w], by simp [w]⟩
      · simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_zero, mul_one, zero_add]
        dsimp [t]; field_simp [hdy.ne']; ring
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero]
        apply lt_of_mul_lt_mul_right _ hdy.le
        have : ((1 - t) * x1 + t * x2) * (y2 - y1) = (y2 - z.im) * x1 + (z.im - y1) * x2 := by
          dsimp [t]; field_simp [hdy.ne']; ring
        nlinarith
    · have hgt : y2 < y1 := lt_of_le_of_lt h1 h2
      have hdy : 0 < y1 - y2 := by linarith
      let t : ℝ := (y1 - z.im) / (y1 - y2)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hdy.le
      have ht1 : t ≤ 1 := (div_le_one hdy).mpr (by linarith)
      let w : ℂ := (((1 - t) * x1 + t * x2 : ℝ) : ℂ) + (((1 - t) * y1 + t * y2 : ℝ) : ℂ) * Complex.I
      refine ⟨by rw [min_eq_right hgt.le]; exact h1, by rw [max_eq_left hgt.le]; exact h2, w, ?_, ?_, ?_⟩
      · exact (hedge w).mpr ⟨t, ⟨ht0, ht1⟩, by simp [w], by simp [w]⟩
      · simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_zero, mul_one, zero_add]
        dsimp [t]; field_simp [hdy.ne']; ring
      · simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero]
        apply lt_of_mul_lt_mul_right _ hdy.le
        have : ((1 - t) * x1 + t * x2) * (y1 - y2) = (z.im - y2) * x1 + (y1 - z.im) * x2 := by
          dsimp [t]; field_simp [hdy.ne']; ring
        nlinarith

/-- Parity of a cycle indicator: the number of edges crossing any horizontal line `y` is even. -/
private lemma even_cycle_crossings (hn : 0 < n) (f : Fin n → ℝ) (y : ℝ) :
    Even (Finset.univ.filter fun i : Fin n =>
      min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i))).card := by
  let b : Fin n → ZMod 2 := fun i => if f i ≤ y then 1 else 0
  have hterm (i : Fin n) :
      ((if min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i)) then 1 else 0 : ℕ) : ZMod 2) =
        b i + b (finRotate n i) := by
    by_cases h1 : f i ≤ y <;> by_cases h2 : f (finRotate n i) ≤ y
    · have : ¬ (min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i))) := by
        intro h; exact (max_le h1 h2).not_gt h.2
      rw [if_neg this]; simp only [b, if_pos h1, if_pos h2, Nat.cast_zero, CharTwo.add_self_eq_zero]
    · push Not at h2
      have : min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i)) :=
        ⟨(min_le_left _ _).trans h1, h2.trans_le (le_max_right _ _)⟩
      rw [if_pos this]; simp only [b, if_pos h1, if_neg (not_le.mpr h2), Nat.cast_one, add_zero]
    · push Not at h1
      have : min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i)) :=
        ⟨(min_le_right _ _).trans h2, h1.trans_le (le_max_left _ _)⟩
      rw [if_pos this]; simp only [b, if_neg (not_le.mpr h1), if_pos h2, Nat.cast_one, zero_add]
    · push Not at h1 h2
      have : ¬ (min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i))) := by
        intro h; exact (lt_min h1 h2).not_ge h.1
      rw [if_neg this]; simp only [b, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), Nat.cast_zero, add_zero]
  have hsum : ((Finset.univ.filter fun i : Fin n =>
      min (f i) (f (finRotate n i)) ≤ y ∧ y < max (f i) (f (finRotate n i))).card : ZMod 2) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hrot : ∑ i : Fin n, b (finRotate n i) = ∑ i : Fin n, b i :=
      Equiv.sum_comp (finRotate n) b
    rw [hrot, CharTwo.add_self_eq_zero]
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

private def oddFill (v : Fin n → ℕ × ℕ) : Set ℂ :=
  {z | z ∉ (polyOf v).boundary ℝ ∧ Odd {i : Fin n | Crosses (polyOf v) z i}.ncard}

private lemma oddFill_subset_box (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    oddFill v ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ coordBound v ∧ 0 ≤ z.im ∧ z.im ≤ coordBound v} := by
  classical
  rintro z ⟨-, hodd⟩
  have hcard_eq : {i : Fin n | Crosses (polyOf v) z i}.ncard =
      (Finset.univ.filter fun i : Fin n => Crosses (polyOf v) z i).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext i; simp
  rw [hcard_eq] at hodd
  have hne : (Finset.univ.filter fun i : Fin n => Crosses (polyOf v) z i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd
  have hy0 : 0 ≤ z.im := by
    obtain ⟨i, hi⟩ := hne
    have hc := (Finset.mem_filter.mp hi).2
    have h1 : (0 : ℝ) ≤ ((polyOf v) i).im := by simp [polyOf]
    have h2 : (0 : ℝ) ≤ ((polyOf v) (finRotate n i)).im := by simp [polyOf]
    exact (le_min h1 h2).trans hc.1
  have hy1 : z.im ≤ coordBound v := by
    obtain ⟨i, hi⟩ := hne
    have hc := (Finset.mem_filter.mp hi).2
    have h1 : ((polyOf v) i).im ≤ coordBound v := by
      simp only [polyOf, Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add]
      exact_mod_cast (vy_lt_coordBound v i).le
    have h2 : ((polyOf v) (finRotate n i)).im ≤ coordBound v := by
      simp only [polyOf, Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_add]
      exact_mod_cast (vy_lt_coordBound v (finRotate n i)).le
    exact hc.2.1.le.trans (max_le h1 h2)
  have hx1 : z.re ≤ coordBound v := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨-, -, w, hw, -, hlt⟩ := (Finset.mem_filter.mp hi).2
    rw [Polygon.edgeSet_eq_image_edgePath] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
    have h1 : ((v i).1 : ℝ) ≤ coordBound v := by exact_mod_cast (vx_lt_coordBound v i).le
    have h2 : ((v (finRotate n i)).1 : ℝ) ≤ coordBound v := by
      exact_mod_cast (vx_lt_coordBound v (finRotate n i)).le
    have hwr : ((polyOf v).edgePath ℝ i t).re =
        (1 - t) * (v i).1 + t * (v (finRotate n i)).1 := by
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf]
    rw [hwr] at hlt
    nlinarith
  have hx0 : 0 ≤ z.re := by
    by_contra hneg
    push Not at hneg
    have hfilt : (Finset.univ.filter fun i : Fin n => Crosses (polyOf v) z i) =
        Finset.univ.filter fun i : Fin n =>
          min ((polyOf v i).im) ((polyOf v (finRotate n i)).im) ≤ z.im ∧
            z.im < max ((polyOf v i).im) ((polyOf v (finRotate n i)).im) := by
      refine Finset.filter_congr fun i _ => ?_
      unfold Crosses
      dsimp only
      constructor
      · intro h; exact ⟨h.1, h.2.1⟩
      · rintro ⟨h1, h2⟩
        have hne_im : (polyOf v i).im ≠ (polyOf v (finRotate n i)).im := by
          intro heq; simp only [heq, min_self, max_self] at h1 h2; linarith
        let t : ℝ := (z.im - (polyOf v i).im) / ((polyOf v (finRotate n i)).im - (polyOf v i).im)
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hne_im with hlt | hgt
          · rw [min_eq_left hlt.le] at h1; rw [max_eq_right hlt.le] at h2
            exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          · rw [min_eq_right hgt.le] at h1; rw [max_eq_left hgt.le] at h2
            refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
            rw [div_le_one_of_neg (by linarith)]; linarith
        refine ⟨h1, h2, (polyOf v).edgePath ℝ i t,
          by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨t, ht, rfl⟩, ?_, ?_⟩
        · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, Complex.add_im,
            Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero]
          dsimp [t]; field_simp [sub_ne_zero.mpr hne_im.symm]; ring
        · have hre_nn : 0 ≤ ((polyOf v).edgePath ℝ i t).re := by
            simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, Complex.add_re,
              Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
              mul_zero, zero_mul, sub_zero, add_zero]
            have h1' : (0 : ℝ) ≤ (v i).1 := Nat.cast_nonneg _
            have h2' : (0 : ℝ) ≤ (v (finRotate n i)).1 := Nat.cast_nonneg _
            nlinarith [ht.1, ht.2]
          linarith
    rw [hfilt] at hodd
    have heven := even_cycle_crossings hn (fun i => (polyOf v i).im) z.im
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  exact ⟨hx0, hx1, hy0, hy1⟩

private lemma region_subset_box (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    region (polyOf v) ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ coordBound v ∧ 0 ≤ z.im ∧ z.im ≤ coordBound v} := by
  have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.re ≤ coordBound v ∧ 0 ≤ z.im ∧ z.im ≤ coordBound v} := by
    have h1 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (coordBound v : ℝ)} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h4 : IsClosed {z : ℂ | z.im ≤ (coordBound v : ℝ)} := isClosed_le Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  exact closure_minimal (oddFill_subset_box hn v) hcl

private lemma region_norm_le (hn : 0 < n) (v : Fin n → ℕ × ℕ) {z : ℂ} (hz : z ∈ region (polyOf v)) :
    ‖z‖ ≤ 2 * (coordBound v : ℝ) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := region_subset_box hn v hz
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ = z.re + z.im := by rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
    _ ≤ 2 * (coordBound v : ℝ) := by linarith

end PolygonGeometry

section ArrangementCells

variable {n : ℕ}

private def bitOn (σ j : ℕ) : Bool := decide ((σ / 2 ^ j) % 2 = 1)

private lemma primrec_bitOn : Primrec₂ bitOn :=
  (Primrec.eq.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
    (Primrec.const 1)).decide

private def OpenCell (v : Fin n → ℕ × ℕ) (σ : ℕ) : Set ℂ :=
  {z : ℂ | ∀ j < 2 * n, lineNonTriv v j →
    if bitOn σ j then 0 < evalLine v j z else evalLine v j z < 0}

private def ClosedCell (v : Fin n → ℕ × ℕ) (σ : ℕ) : Set ℂ :=
  {z : ℂ | ∀ j < 2 * n, lineNonTriv v j →
    if bitOn σ j then 0 ≤ evalLine v j z else evalLine v j z ≤ 0}

private lemma isOpen_openCell (v : Fin n → ℕ × ℕ) (σ : ℕ) : IsOpen (OpenCell v σ) := by
  have heq : OpenCell v σ = ⋂ j : Fin (2 * n),
      {z : ℂ | lineNonTriv v j.1 →
        if bitOn σ j.1 then 0 < evalLine v j.1 z else evalLine v j.1 z < 0} := by
    ext z
    simp only [OpenCell, mem_iInter, mem_setOf_eq]
    exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hnt : lineNonTriv v j.1
  · have hcont : Continuous (evalLine v j.1) := by
      unfold evalLine
      exact ((continuous_const.mul Complex.continuous_re).add
        (continuous_const.mul Complex.continuous_im)).add continuous_const
    by_cases hb : bitOn σ j.1 = true
    · simpa only [hnt, hb, true_imp_iff, ↓reduceIte] using isOpen_lt continuous_const hcont
    · have hf : bitOn σ j.1 = false := Bool.eq_false_iff.mpr hb
      simpa only [hnt, hf, true_imp_iff, Bool.false_eq_true, ↓reduceIte] using
        isOpen_lt hcont continuous_const
  · simp [hnt]

private lemma isClosed_closedCell (v : Fin n → ℕ × ℕ) (σ : ℕ) : IsClosed (ClosedCell v σ) := by
  have heq : ClosedCell v σ = ⋂ j : Fin (2 * n),
      {z : ℂ | lineNonTriv v j.1 →
        if bitOn σ j.1 then 0 ≤ evalLine v j.1 z else evalLine v j.1 z ≤ 0} := by
    ext z
    simp only [ClosedCell, mem_iInter, mem_setOf_eq]
    exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
  rw [heq]
  refine isClosed_iInter fun j => ?_
  by_cases hnt : lineNonTriv v j.1
  · have hcont : Continuous (evalLine v j.1) := by
      unfold evalLine
      exact ((continuous_const.mul Complex.continuous_re).add
        (continuous_const.mul Complex.continuous_im)).add continuous_const
    by_cases hb : bitOn σ j.1 = true
    · simpa only [hnt, hb, true_imp_iff, ↓reduceIte] using isClosed_le continuous_const hcont
    · have hf : bitOn σ j.1 = false := Bool.eq_false_iff.mpr hb
      simpa only [hnt, hf, true_imp_iff, Bool.false_eq_true, ↓reduceIte] using
        isClosed_le hcont continuous_const
  · simp [hnt]

private lemma openCell_subset_closedCell (v : Fin n → ℕ × ℕ) (σ : ℕ) :
    OpenCell v σ ⊆ ClosedCell v σ := by
  intro z hz j hj hnt
  have h := hz j hj hnt
  cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> exact h.le

private lemma closedCell_subset_closure_openCell (v : Fin n → ℕ × ℕ) (σ : ℕ)
    (hne : (OpenCell v σ).Nonempty) :
    ClosedCell v σ ⊆ closure (OpenCell v σ) := by
  obtain ⟨z0, hz0⟩ := hne
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (‖z0 - z‖ + 1)))
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 := min_le_left _ _
  let w : ℂ := ((1 - δ : ℝ) : ℂ) * z + (δ : ℂ) * z0
  refine ⟨w, ?_, ?_⟩
  · intro j hj hnt
    have hlin : evalLine v j w = (1 - δ) * evalLine v j z + δ * evalLine v j z0 := by
      simp only [evalLine, w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hlin]
    have h1 := hz j hj hnt
    have h0 := hz0 j hj hnt
    cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h1 h0 ⊢
    · nlinarith
    · nlinarith
  · have hsub : z - w = (δ : ℂ) * (z - z0) := by dsimp [w]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδpos.le,
      norm_sub_rev]
    have hle : δ * ‖z0 - z‖ ≤ (ε / (2 * (‖z0 - z‖ + 1))) * ‖z0 - z‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have hlt : (ε / (2 * (‖z0 - z‖ + 1))) * ‖z0 - z‖ < ε := by
      have hd : 0 < 2 * (‖z0 - z‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith [norm_nonneg (z0 - z)]
    exact hle.trans_lt hlt

/-- Crossing predicate determined purely by the sign mask `σ`. -/
private def crossesSig (v : Fin n → ℕ × ℕ) (σ i : ℕ) : Bool :=
  let i' := (i + 1) % n
  (decide (vy v i < vy v i') && bitOn σ (n + i) && !bitOn σ (n + i') && bitOn σ i) ||
  (decide (vy v i' < vy v i) && bitOn σ (n + i') && !bitOn σ (n + i) && !bitOn σ i)

private def oddSig (v : Fin n → ℕ × ℕ) (σ : ℕ) : Prop :=
  countLt (fun p i => crossesSig p.1 p.2 i) (v, σ) n % 2 = 1

private instance (v : Fin n → ℕ × ℕ) (σ : ℕ) : Decidable (oddSig v σ) := by
  unfold oddSig; infer_instance

private lemma primrecRel_oddSig : PrimrecRel (oddSig (n := n)) := by
  have hnext : Primrec (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => (q.2 + 1) % n) :=
    Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (Primrec.const n)
  have hvy1 : Primrec (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => vy q.1.1 q.2) :=
    primrec_vy.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hvy2 : Primrec (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => vy q.1.1 ((q.2 + 1) % n)) :=
    primrec_vy.comp (Primrec.fst.comp Primrec.fst) hnext
  have hσ : Primrec (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hb1 := primrec_bitOn.comp hσ (Primrec.nat_add.comp (Primrec.const n) Primrec.snd)
  have hb2 := primrec_bitOn.comp hσ (Primrec.nat_add.comp (Primrec.const n) hnext)
  have hbe := primrec_bitOn.comp hσ Primrec.snd
  have hcs : Primrec₂ (fun (p : (Fin n → ℕ × ℕ) × ℕ) (i : ℕ) => crossesSig p.1 p.2 i) :=
    Primrec.or.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.nat_lt.decide.comp hvy1 hvy2) hb1) (Primrec.not.comp hb2)) hbe)
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.nat_lt.decide.comp hvy2 hvy1) hb2) (Primrec.not.comp hb1))
        (Primrec.not.comp hbe))
  have hcnt := (primrec_countLt hcs).comp Primrec.id (Primrec.const n)
  exact Primrec.eq.comp (Primrec.nat_mod.comp hcnt (Primrec.const 2)) (Primrec.const 1)

private lemma openCell_crosses_iff (hn : 0 < n) (v : Fin n → ℕ × ℕ) (σ : ℕ)
    {z : ℂ} (hz : z ∈ OpenCell v σ) (i : Fin n) :
    Crosses (polyOf v) z i ↔ crossesSig v σ i.1 = true := by
  have hrot := coe_finRotate_mod hn i
  have hy1_nt : lineNonTriv v (n + i.1) := by
    right; simp [lineB, seq, show ¬ (n + i.1 < n) by omega, show n + i.1 < 2 * n + 2 by omega]
  have hy2_nt : lineNonTriv v (n + (i.1 + 1) % n) := by
    have hmod : (i.1 + 1) % n < n := Nat.mod_lt _ hn
    right; simp [lineB, seq, show ¬ (n + (i.1 + 1) % n < n) by omega,
      show n + (i.1 + 1) % n < 2 * n + 2 by omega]
  have hev1 : evalLine v (n + i.1) z = z.im - ((v i).2 : ℝ) := by
    simp only [evalLine, lineA, lineB, lineC, show ¬ (n + i.1 < n) by omega,
      show n + i.1 < 2 * n by omega, show n + i.1 < 2 * n + 2 by omega,
      show ¬ (n + i.1 = 2 * n + 2) by omega, show ¬ (n + i.1 = 2 * n + 3) by omega,
      ↓reduceIte, sval, Nat.add_sub_cancel_left, vy_eq]
    push_cast; ring
  have hev2 : evalLine v (n + (i.1 + 1) % n) z = z.im - ((v (finRotate n i)).2 : ℝ) := by
    have hmod : (i.1 + 1) % n < n := Nat.mod_lt _ hn
    simp only [evalLine, lineA, lineB, lineC, show ¬ (n + (i.1 + 1) % n < n) by omega,
      show n + (i.1 + 1) % n < 2 * n by omega, show n + (i.1 + 1) % n < 2 * n + 2 by omega,
      show ¬ (n + (i.1 + 1) % n = 2 * n + 2) by omega,
      show ¬ (n + (i.1 + 1) % n = 2 * n + 3) by omega,
      ↓reduceIte, sval, Nat.add_sub_cancel_left]
    rw [← hrot, vy_eq]
    push_cast; ring
  have hzh1 := hz (n + i.1) (by omega) hy1_nt
  have hzh2 := hz (n + (i.1 + 1) % n) (by have := Nat.mod_lt (i.1 + 1) hn; omega) hy2_nt
  rw [hev1] at hzh1
  rw [hev2] at hzh2
  rw [← hrot] at hzh2
  rw [crosses_iff_evalLine hn v z i]
  dsimp only [crossesSig]
  rw [vy_eq v i, ← hrot, vy_eq v (finRotate n i)]
  have hnt_of_ne : (v i).2 ≠ (v (finRotate n i)).2 → lineNonTriv v i.1 := by
    intro hne
    left
    simp only [lineA, if_pos i.2, seq, ← hrot, vy_eq]
    omega
  constructor
  · rintro (⟨h1, h2, he⟩ | ⟨h1, h2, he⟩)
    · have hlt : (v i).2 < (v (finRotate n i)).2 := by exact_mod_cast lt_of_le_of_lt h1 h2
      have hnt := hnt_of_ne hlt.ne
      have hze := hz i.1 (by omega) hnt
      have hb1 : bitOn σ (n + i.1) = true := by
        cases h : bitOn σ (n + i.1) with
        | true => rfl
        | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hzh1; linarith
      have hb2 : bitOn σ (n + (finRotate n i).1) = false := by
        cases h : bitOn σ (n + (finRotate n i).1) with
        | false => rfl
        | true => simp only [h, ↓reduceIte] at hzh2; linarith
      have hbe : bitOn σ i.1 = true := by
        cases h : bitOn σ i.1 with
        | true => rfl
        | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hze; linarith
      simp only [hlt, decide_true, hb1, hb2, Bool.not_false, hbe, Bool.and_self, Bool.true_or]
    · have hlt : (v (finRotate n i)).2 < (v i).2 := by exact_mod_cast lt_of_le_of_lt h1 h2
      have hnt := hnt_of_ne hlt.ne'
      have hze := hz i.1 (by omega) hnt
      have hb2 : bitOn σ (n + (finRotate n i).1) = true := by
        cases h : bitOn σ (n + (finRotate n i).1) with
        | true => rfl
        | false => simp only [h, Bool.false_eq_true, ↓reduceIte] at hzh2; linarith
      have hb1 : bitOn σ (n + i.1) = false := by
        cases h : bitOn σ (n + i.1) with
        | false => rfl
        | true => simp only [h, ↓reduceIte] at hzh1; linarith
      have hbe : bitOn σ i.1 = false := by
        cases h : bitOn σ i.1 with
        | false => rfl
        | true => simp only [h, ↓reduceIte] at hze; linarith
      simp only [hlt, decide_true, hb2, hb1, Bool.not_false, hbe, Bool.and_self, Bool.or_true]
  · intro hcs
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcs
    rcases hcs with ⟨⟨⟨hlt, hb1⟩, hb2⟩, hbe⟩ | ⟨⟨⟨hlt, hb2⟩, hb1⟩, hbe⟩
    · left
      have hze := hz i.1 (by omega) (hnt_of_ne hlt.ne)
      simp only [hb1, ↓reduceIte] at hzh1
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hzh2
      simp only [hbe, ↓reduceIte] at hze
      exact ⟨by linarith, by linarith, hze⟩
    · right
      have hze := hz i.1 (by omega) (hnt_of_ne hlt.ne')
      simp only [hb2, ↓reduceIte] at hzh2
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hzh1
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hze
      exact ⟨by linarith, by linarith, hze⟩

private lemma openCell_disjoint_boundary (hn : 0 < n) (v : Fin n → ℕ × ℕ) (σ : ℕ)
    {z : ℂ} (hz : z ∈ OpenCell v σ) : z ∉ (polyOf v).boundary ℝ := by
  intro hmem
  rw [Polygon.boundary, Set.mem_iUnion] at hmem
  obtain ⟨i, hi⟩ := hmem
  by_cases hnt : lineNonTriv v i.1
  · have h0 := evalLine_edge_zero hn v i hi
    have hne := hz i.1 (by omega) hnt
    cases hb : bitOn σ i.1 <;> simp [hb, h0] at hne
  · -- Degenerate edge `v i = v (finRotate n i)`, so `w = polyOf v i` lies on horizontal line `n + i`.
    have hrot := coe_finRotate_mod hn i
    have hA0 : sval (lineA v i.1) = 0 := by
      simpa [sval] using (seq_iff (lineA v i.1) (0, 0)).mp (not_not.mp fun h => hnt (Or.inl h))
    have hB0 : sval (lineB v i.1) = 0 := by
      simpa [sval] using (seq_iff (lineB v i.1) (0, 0)).mp (not_not.mp fun h => hnt (Or.inr h))
    have hvy : (v i).2 = (v (finRotate n i)).2 := by
      simp only [lineA, if_pos i.2, sval, ← hrot, vy_eq] at hA0; omega
    rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨t, -, rfl⟩ := hi
    have hzim : ((polyOf v).edgePath ℝ i t).im = ((v i).2 : ℝ) := by
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, Complex.add_im,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, zero_add, add_zero, hvy]
      ring
    have hy_nt : lineNonTriv v (n + i.1) := by
      right; simp [lineB, seq, show ¬ (n + i.1 < n) by omega, show n + i.1 < 2 * n + 2 by omega]
    have hzh := hz (n + i.1) (by omega) hy_nt
    have hev : evalLine v (n + i.1) ((polyOf v).edgePath ℝ i t) = 0 := by
      simp only [evalLine, lineA, lineB, lineC, show ¬ (n + i.1 < n) by omega,
        show n + i.1 < 2 * n by omega, show n + i.1 < 2 * n + 2 by omega,
        show ¬ (n + i.1 = 2 * n + 2) by omega, show ¬ (n + i.1 = 2 * n + 3) by omega,
        ↓reduceIte, sval, Nat.add_sub_cancel_left, vy_eq, hzim]
      push_cast; ring
    cases hb : bitOn σ (n + i.1) <;> simp [hb, hev] at hzh

private lemma openCell_subset_oddFill (hn : 0 < n) (v : Fin n → ℕ × ℕ) (σ : ℕ)
    (hodd : oddSig v σ) : OpenCell v σ ⊆ oddFill v := by
  intro z hz
  refine ⟨openCell_disjoint_boundary hn v σ hz, ?_⟩
  have hcard : {i : Fin n | Crosses (polyOf v) z i}.ncard =
      countLt (fun p i => crossesSig p.1 p.2 i) (v, σ) n := by
    classical
    rw [countLt_eq_card_filter, Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun (i : Fin n) _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Set.mem_toFinset, mem_setOf_eq] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (openCell_crosses_iff hn v σ hz i).mp hi⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro k hk
      obtain ⟨hkr, hkc⟩ := Finset.mem_filter.mp hk
      refine ⟨⟨k, Finset.mem_range.mp hkr⟩, ?_, rfl⟩
      simp only [Set.mem_toFinset, mem_setOf_eq]
      exact (openCell_crosses_iff hn v σ hz ⟨k, Finset.mem_range.mp hkr⟩).mpr hkc
  rw [hcard]
  exact Nat.odd_iff.mpr hodd

private lemma ioo_mem_nhdsGT {b : ℝ} (hb : 0 < b) :
    Set.Ioo (0 : ℝ) b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))

/-- Nudge lemma: any point in `oddFill v` is in the closure of `⋃_{σ < 2^(2n), oddSig v σ} OpenCell v σ`. -/
private lemma oddFill_subset_closure_openCells (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    oddFill v ⊆ closure (⋃ σ ∈ {σ : ℕ | σ < 2 ^ (2 * n) ∧ oddSig v σ}, OpenCell v σ) := by
  intro z0 ⟨hnb, hodd⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Find a small radius `r > 0` avoiding `boundary` and all strictly separated values.
  have hbd_closed : IsClosed ((polyOf v).boundary ℝ) := by
    rw [Polygon.boundary]
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact isCompact_Icc.image (by
      change Continuous fun t : ℝ => AffineMap.lineMap (polyOf v i) (polyOf v (finRotate n i)) t
      simp only [AffineMap.lineMap_apply_module]
      fun_prop) |>.isClosed
  obtain ⟨r1, hr1, hball1⟩ := Metric.isOpen_iff.mp hbd_closed.isOpen_compl z0 hnb
  -- Pick `η > 0` small enough so shifting `z0.im` up by `η` avoids all vertex y-coords
  -- and keeps every strict inequality in `crosses_iff_evalLine` intact.
  have hex_y : ∃ η > 0, η < min (ε / 4) (r1 / 4) ∧
      (∀ i : Fin n, z0.im + η ≠ ((v i).2 : ℝ)) ∧
      (∀ i : Fin n, ((v i).2 : ℝ) < z0.im → ((v i).2 : ℝ) < z0.im + η) ∧
      (∀ i : Fin n, z0.im < ((v i).2 : ℝ) → z0.im + η < ((v i).2 : ℝ)) ∧
      (∀ i : Fin n, Crosses (polyOf v) z0 i →
        (if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
          0 < evalLine v i.1 (z0 + (η : ℂ) * Complex.I)
        else evalLine v i.1 (z0 + (η : ℂ) * Complex.I) < 0)) ∧
      (∀ i : Fin n, ¬ Crosses (polyOf v) z0 i →
        min ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) ≤ z0.im →
        z0.im < max ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) →
        (if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
          evalLine v i.1 (z0 + (η : ℂ) * Complex.I) < 0
        else 0 < evalLine v i.1 (z0 + (η : ℂ) * Complex.I))) := by
    have hcont (i : Fin n) : Continuous (fun t : ℝ => evalLine v i.1 (z0 + (t : ℂ) * Complex.I)) := by
      unfold evalLine
      exact ((continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)))).add
        (continuous_const.mul (Complex.continuous_im.comp
          (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const))))).add
        continuous_const
    have hev0 (i : Fin n) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (z0.im + t ≠ ((v i).2 : ℝ)) ∧
        (((v i).2 : ℝ) < z0.im → ((v i).2 : ℝ) < z0.im + t) ∧
        (z0.im < ((v i).2 : ℝ) → z0.im + t < ((v i).2 : ℝ)) ∧
        (Crosses (polyOf v) z0 i →
          if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
            0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I)
          else evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0) ∧
        (¬ Crosses (polyOf v) z0 i →
          min ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) ≤ z0.im →
          z0.im < max ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) →
          if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
            evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0
          else 0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I)) := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ ?_)))
      · by_cases hlt : z0.im < ((v i).2 : ℝ)
        · filter_upwards [ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht; linarith [ht.2]
        · filter_upwards [self_mem_nhdsWithin] with t ht; linarith [Set.mem_Ioi.mp ht]
      · filter_upwards [self_mem_nhdsWithin] with t ht h; linarith [Set.mem_Ioi.mp ht]
      · by_cases hlt : z0.im < ((v i).2 : ℝ)
        · filter_upwards [ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht _; linarith [ht.2]
        · filter_upwards [self_mem_nhdsWithin] with t _ h; exact (hlt h).elim
      · by_cases hc : Crosses (polyOf v) z0 i
        · rcases (crosses_iff_evalLine hn v z0 i).mp hc with ⟨h1, h2, hp⟩ | ⟨h1, h2, hng⟩
          · have hlt : ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) := lt_of_le_of_lt h1 h2
            have hmem : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), 0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I) :=
              ((hcont i).tendsto (0 : ℝ)).eventually (Ioi_mem_nhds (by simpa using hp))
            filter_upwards [nhdsWithin_le_nhds hmem] with t ht _
            rwa [if_pos hlt]
          · have hgt : ¬ ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) := not_lt.mpr (lt_of_le_of_lt h1 h2).le
            have hmem : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0 :=
              ((hcont i).tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simpa using hng))
            filter_upwards [nhdsWithin_le_nhds hmem] with t ht _
            rwa [if_neg hgt]
        · filter_upwards [self_mem_nhdsWithin] with t _ h; exact (hc h).elim
      · by_cases hnc : ¬ Crosses (polyOf v) z0 i ∧
            min ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) ≤ z0.im ∧
            z0.im < max ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ)
        · obtain ⟨hnc', hmin, hmax⟩ := hnc
          have hne_im : ((v i).2 : ℝ) ≠ ((v (finRotate n i)).2 : ℝ) := by
            intro heq; simp only [heq, min_self, max_self] at hmin hmax; linarith
          have hne0 : evalLine v i.1 z0 ≠ 0 := by
            intro hz0
            apply hnb
            rw [Polygon.boundary, Set.mem_iUnion]
            refine ⟨i, ?_⟩
            rw [Polygon.edgeSet_eq_image_edgePath]
            let y1 : ℝ := (v i).2; let y2 : ℝ := (v (finRotate n i)).2
            let x1 : ℝ := (v i).1; let x2 : ℝ := (v (finRotate n i)).1
            let t : ℝ := (z0.im - y1) / (y2 - y1)
            have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
              rcases lt_or_gt_of_ne hne_im with hlt | hgt
              · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
                exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
              · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
                refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
                rw [div_le_one_of_neg (by linarith)]; linarith
            refine ⟨t, ht, ?_⟩
            have hrot := coe_finRotate_mod hn i
            have hev_eq : evalLine v i.1 z0 =
                (y1 - y2) * z0.re + (x2 - x1) * z0.im + (x1 * y2 - x2 * y1) := by
              simp only [evalLine, lineA, lineB, lineC, if_pos i.2, sval, ← hrot, vx_eq, vy_eq]
              push_cast; ring
            rw [hev_eq] at hz0
            have hdy_ne : y2 - y1 ≠ 0 := sub_ne_zero.mpr hne_im.symm
            apply Complex.ext
            · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, Complex.add_re,
                Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
                mul_zero, zero_mul, sub_zero, add_zero]
              change (1 - t) * x1 + t * x2 = z0.re
              dsimp only [t]
              field_simp [hdy_ne]
              linear_combination hz0
            · simp only [Polygon.edgePath, AffineMap.lineMap_apply_module, polyOf, Complex.add_im,
                Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
                mul_zero, zero_mul, mul_one, zero_add, add_zero]
              change (1 - t) * y1 + t * y2 = z0.im
              dsimp only [t]
              field_simp [hdy_ne]
              ring
          rcases lt_or_gt_of_ne hne_im with hlt | hgt
          · have hneg : evalLine v i.1 z0 < 0 := by
              rcases lt_or_gt_of_ne hne0 with h | h
              · exact h
              · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
                exact (hnc' ((crosses_iff_evalLine hn v z0 i).mpr (Or.inl ⟨hmin, hmax, h⟩))).elim
            have hmem : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0 :=
              ((hcont i).tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simpa using hneg))
            filter_upwards [nhdsWithin_le_nhds hmem] with t ht _ _ _
            rwa [if_pos hlt]
          · have hpos : 0 < evalLine v i.1 z0 := by
              rcases lt_or_gt_of_ne hne0 with h | h
              · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
                exact (hnc' ((crosses_iff_evalLine hn v z0 i).mpr (Or.inr ⟨hmin, hmax, h⟩))).elim
              · exact h
            have hmem : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), 0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I) :=
              ((hcont i).tendsto (0 : ℝ)).eventually (Ioi_mem_nhds (by simpa using hpos))
            filter_upwards [nhdsWithin_le_nhds hmem] with t ht _ _ _
            rwa [if_neg (not_lt.mpr hgt.le)]
        · filter_upwards [self_mem_nhdsWithin] with t _ h1 h2 h3
          exact (hnc ⟨h1, h2, h3⟩).elim
    have hall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < t ∧ t < min (ε / 4) (r1 / 4) ∧
        ∀ i : Fin n,
          (z0.im + t ≠ ((v i).2 : ℝ)) ∧
          (((v i).2 : ℝ) < z0.im → ((v i).2 : ℝ) < z0.im + t) ∧
          (z0.im < ((v i).2 : ℝ) → z0.im + t < ((v i).2 : ℝ)) ∧
          (Crosses (polyOf v) z0 i →
            if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
              0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I)
            else evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0) ∧
          (¬ Crosses (polyOf v) z0 i →
            min ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) ≤ z0.im →
            z0.im < max ((v i).2 : ℝ) ((v (finRotate n i)).2 : ℝ) →
            if ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) then
              evalLine v i.1 (z0 + (t : ℂ) * Complex.I) < 0
            else 0 < evalLine v i.1 (z0 + (t : ℂ) * Complex.I)) := by
      filter_upwards [self_mem_nhdsWithin, ioo_mem_nhdsGT (show (0 : ℝ) < min (ε / 4) (r1 / 4) by positivity),
        Filter.eventually_all.mpr hev0] with t ht1 ht2 ht3
      exact ⟨Set.mem_Ioi.mp ht1, ht2.2, ht3⟩
    obtain ⟨η, hη⟩ := hall.exists
    exact ⟨η, hη.1, hη.2.1, fun i => (hη.2.2 i).1, fun i => (hη.2.2 i).2.1,
      fun i => (hη.2.2 i).2.2.1, fun i => (hη.2.2 i).2.2.2.1, fun i => (hη.2.2 i).2.2.2.2⟩
  obtain ⟨η, hη0, hηlt, hne_y, hlt_y, hgt_y, hcr_pos, hcr_neg⟩ := hex_y
  let z1 : ℂ := z0 + (η : ℂ) * Complex.I
  -- Verify `z1` has the exact same crossing set as `z0`, and avoids every horizontal line `n + i`.
  have hsame : ∀ i : Fin n, Crosses (polyOf v) z1 i ↔ Crosses (polyOf v) z0 i := by
    intro i
    rw [crosses_iff_evalLine hn v z1 i]
    have hz1im : z1.im = z0.im + η := by simp [z1]
    rw [hz1im]
    constructor
    · intro h1
      by_contra hnc
      rcases h1 with ⟨ha, hb, hp⟩ | ⟨ha, hb, hng⟩
      · have hlt : ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) := lt_of_le_of_lt ha hb
        have ha0 : ((v i).2 : ℝ) ≤ z0.im := by
          by_contra h; push Not at h; have := hgt_y i h; linarith
        have hb0 : z0.im < ((v (finRotate n i)).2 : ℝ) := by linarith
        have hbad := hcr_neg i hnc (by rw [min_eq_left hlt.le]; exact ha0)
          (by rw [max_eq_right hlt.le]; exact hb0)
        simp only [hlt, ↓reduceIte] at hbad
        linarith
      · have hgt : ((v (finRotate n i)).2 : ℝ) < ((v i).2 : ℝ) := lt_of_le_of_lt ha hb
        have ha0 : ((v (finRotate n i)).2 : ℝ) ≤ z0.im := by
          by_contra h; push Not at h; have := hgt_y (finRotate n i) h; linarith
        have hb0 : z0.im < ((v i).2 : ℝ) := by linarith
        have hbad := hcr_neg i hnc (by rw [min_eq_right hgt.le]; exact ha0)
          (by rw [max_eq_left hgt.le]; exact hb0)
        simp only [not_lt.mpr hgt.le, ↓reduceIte] at hbad
        linarith
    · intro hc
      rcases (crosses_iff_evalLine hn v z0 i).mp hc with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
      · have hlt : ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) := lt_of_le_of_lt ha hb
        have hgood := hcr_pos i hc
        simp only [hlt, ↓reduceIte] at hgood
        exact Or.inl ⟨by linarith, hgt_y (finRotate n i) hb, hgood⟩
      · have hgt : ((v (finRotate n i)).2 : ℝ) < ((v i).2 : ℝ) := lt_of_le_of_lt ha hb
        have hgood := hcr_pos i hc
        simp only [not_lt.mpr hgt.le, ↓reduceIte] at hgood
        exact Or.inr ⟨by linarith, hgt_y i hb, hgood⟩
  -- Perturb `z1` horizontally by a tiny `δ > 0` to avoid all nontrivial lines `j < 2*n` as well.
  have hhor_ne (i : Fin n) : evalLine v (n + i.1) z1 ≠ 0 := by
    have hz1im : z1.im = z0.im + η := by simp [z1]
    have : evalLine v (n + i.1) z1 = z0.im + η - ((v i).2 : ℝ) := by
      simp only [evalLine, lineA, lineB, lineC, show ¬ (n + i.1 < n) by omega,
        show n + i.1 < 2 * n by omega, show n + i.1 < 2 * n + 2 by omega,
        show ¬ (n + i.1 = 2 * n + 2) by omega, show ¬ (n + i.1 = 2 * n + 3) by omega,
        ↓reduceIte, sval, Nat.add_sub_cancel_left, vy_eq, hz1im]
      push_cast; ring
    rw [this]; exact sub_ne_zero.mpr (hne_y i)
  -- For `j < 2*n` nontrivial, `t ↦ evalLine v j (z1 + t)` is either constant nonzero (if `lineA = 0`)
  -- or affine with nonzero slope `lineA ≠ 0` (so vanishes at most once).
  have hline_ev (j : Fin (2 * n)) :
      ∀ᶠ (t : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        (lineNonTriv v j.1 → evalLine v j.1 (z1 + (t : ℂ)) ≠ 0) ∧
        (evalLine v j.1 z1 ≠ 0 →
          (0 < evalLine v j.1 z1 → 0 < evalLine v j.1 (z1 + (t : ℂ))) ∧
          (evalLine v j.1 z1 < 0 → evalLine v j.1 (z1 + (t : ℂ)) < 0)) := by
    have haff (t : ℝ) : evalLine v j.1 (z1 + (t : ℂ)) =
        evalLine v j.1 z1 + (sval (lineA v j.1) : ℝ) * t := by
      simp only [evalLine, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        add_zero]
      ring
    refine Filter.Eventually.and ?_ ?_
    · by_cases hnt : lineNonTriv v j.1
      · by_cases hA : sval (lineA v j.1) = 0
        · have hne0 : evalLine v j.1 z1 ≠ 0 := by
            by_cases hjn : j.1 < n
            · -- Horizontal edge: `vy j = vy ((j+1)%n)`, so `evalLine v j z1 = (x2-x1)*(z1.im - y1)`.
              have hrot := coe_finRotate_mod hn ⟨j.1, hjn⟩
              have hvy : vy v j.1 = vy v ((j.1 + 1) % n) := by
                simp only [lineA, if_pos hjn, sval] at hA; omega
              have hBne : sval (lineB v j.1) ≠ 0 := by
                rcases hnt with h | h
                · exact (h ((seq_iff _ _).mpr hA)).elim
                · exact fun hb => h ((seq_iff _ _).mpr hb)
              have hev : evalLine v j.1 z1 =
                  (sval (lineB v j.1) : ℝ) * (z0.im + η - ((v ⟨j.1, hjn⟩).2 : ℝ)) := by
                have hz1im : z1.im = z0.im + η := by simp [z1]
                simp only [evalLine, lineA, lineB, lineC, if_pos hjn, sval, hz1im, ← hvy,
                  vy_eq v ⟨j.1, hjn⟩]
                push_cast; ring
              rw [hev]
              exact mul_ne_zero (by exact_mod_cast hBne) (sub_ne_zero.mpr (hne_y ⟨j.1, hjn⟩))
            · have hj2 : j.1 - n < n := by omega
              have hj_eq : j.1 = n + (j.1 - n) := by omega
              rw [hj_eq]; exact hhor_ne ⟨j.1 - n, hj2⟩
          filter_upwards [self_mem_nhdsWithin] with t _ _
          rw [haff, hA]; simpa using hne0
        · have hAr : (sval (lineA v j.1) : ℝ) ≠ 0 := by exact_mod_cast hA
          let r0 : ℝ := -(evalLine v j.1 z1) / (sval (lineA v j.1) : ℝ)
          by_cases hr0 : 0 < r0
          · filter_upwards [ioo_mem_nhdsGT hr0] with t ht _
            intro hzero
            have : t = r0 := by
              rw [haff] at hzero
              dsimp [r0]
              apply eq_div_of_mul_eq hAr
              linarith
            linarith [ht.2]
          · filter_upwards [self_mem_nhdsWithin] with t ht _
            intro hzero
            have : t = r0 := by
              rw [haff] at hzero
              dsimp [r0]
              apply eq_div_of_mul_eq hAr
              linarith
            linarith [Set.mem_Ioi.mp ht]
      · filter_upwards [self_mem_nhdsWithin] with _ _ h; exact (hnt h).elim
    · have hcont : Continuous (fun t : ℝ => evalLine v j.1 (z1 + (t : ℂ))) := by
        simp_rw [haff]; exact continuous_const.add (continuous_const.mul continuous_id)
      by_cases hne0 : evalLine v j.1 z1 ≠ 0
      · rcases lt_or_gt_of_ne hne0 with hng | hp
        · have hm : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), evalLine v j.1 (z1 + (t : ℂ)) < 0 :=
            (hcont.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simpa using hng))
          filter_upwards [nhdsWithin_le_nhds hm] with t ht _
          exact ⟨fun h => (not_lt.mpr hng.le h).elim, fun _ => ht⟩
        · have hm : ∀ᶠ (t : ℝ) in nhds (0 : ℝ), 0 < evalLine v j.1 (z1 + (t : ℂ)) :=
            (hcont.tendsto (0 : ℝ)).eventually (Ioi_mem_nhds (by simpa using hp))
          filter_upwards [nhdsWithin_le_nhds hm] with t ht _
          exact ⟨fun _ => ht, fun h => (not_lt.mpr hp.le h).elim⟩
      · filter_upwards [self_mem_nhdsWithin] with _ _ h; exact (hne0 h).elim
  have hall2 : ∀ᶠ (t : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      0 < t ∧ t < min (ε / 4) (r1 / 4) ∧
      ∀ j : Fin (2 * n),
        (lineNonTriv v j.1 → evalLine v j.1 (z1 + (t : ℂ)) ≠ 0) ∧
        (evalLine v j.1 z1 ≠ 0 →
          (0 < evalLine v j.1 z1 → 0 < evalLine v j.1 (z1 + (t : ℂ))) ∧
          (evalLine v j.1 z1 < 0 → evalLine v j.1 (z1 + (t : ℂ)) < 0)) := by
    filter_upwards [self_mem_nhdsWithin, ioo_mem_nhdsGT (show (0 : ℝ) < min (ε / 4) (r1 / 4) by positivity),
      Filter.eventually_all.mpr hline_ev] with t ht1 ht2 ht3
    exact ⟨Set.mem_Ioi.mp ht1, ht2.2, ht3⟩
  obtain ⟨δ, hδ0, hδlt, hlines⟩ := hall2.exists
  let z2 : ℂ := z1 + (δ : ℂ)
  -- Build sign mask `σ < 2^(2*n)` from the signs of `evalLine v j z2`.
  let σ : ℕ := ∑ j ∈ Finset.range (2 * n), if 0 < evalLine v j z2 then 2 ^ j else 0
  have hσ_lt : σ < 2 ^ (2 * n) := by
    have hle : σ ≤ ∑ j ∈ Finset.range (2 * n), 2 ^ j :=
      Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    have hgeom : ∑ j ∈ Finset.range (2 * n), 2 ^ j + 1 = 2 ^ (2 * n) := by
      have := geom_sum_mul_add (1 : ℕ) (2 * n)
      simp only [Nat.reduceAdd, mul_one] at this
      exact this
    omega
  have hbit : ∀ j < 2 * n, bitOn σ j = decide (0 < evalLine v j z2) := by
    intro j hj
    have hsum_split : ∀ m, ∀ k < m,
        ((∑ r ∈ Finset.range m, if 0 < evalLine v r z2 then 2 ^ r else 0) / 2 ^ k) % 2 =
          if 0 < evalLine v k z2 then 1 else 0 := by
      intro m
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
        intro k hk
        rw [Finset.sum_range_succ]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · have hlow : (∑ r ∈ Finset.range k, if 0 < evalLine v r z2 then 2 ^ r else 0) < 2 ^ k := by
            have hle : (∑ r ∈ Finset.range k, if 0 < evalLine v r z2 then 2 ^ r else 0) ≤
                ∑ r ∈ Finset.range k, 2 ^ r :=
              Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
            have hgeom : ∑ r ∈ Finset.range k, 2 ^ r + 1 = 2 ^ k := by
              have := geom_sum_mul_add (1 : ℕ) k
              simp only [Nat.reduceAdd, mul_one] at this
              exact this
            omega
          by_cases hp : 0 < evalLine v k z2
          · rw [if_pos hp, if_pos hp, Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_eq_of_lt hlow,
              Nat.div_self (Nat.two_pow_pos k), zero_add]
          · rw [if_neg hp, if_neg hp, add_zero, Nat.div_eq_of_lt hlow]
        · have hdvd : 2 ^ (k + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hlt
          have hpow : 2 ^ m = 2 ^ k * (2 * (2 ^ (m - (k + 1)))) := by
            rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_cancel' hlt]
          by_cases hp : 0 < evalLine v m z2
          · rw [if_pos hp, hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
              Nat.add_mul_mod_self_left]
            exact ih k hlt
          · rw [if_neg hp, add_zero]; exact ih k hlt
    simp only [bitOn, σ, hsum_split (2 * n) j hj]
    by_cases hp : 0 < evalLine v j z2 <;> simp [hp]
  have hz2_cell : z2 ∈ OpenCell v σ := by
    intro j hj hnt
    rw [hbit j hj]
    have hne := (hlines ⟨j, hj⟩).1 hnt
    rcases lt_or_gt_of_ne hne with hng | hp
    · simp only [decide_eq_true_eq]; rw [if_neg (not_lt.mpr hng.le)]; exact hng
    · simp only [decide_eq_true_eq]; rw [if_pos hp]; exact hp
  -- Check `z2` has the exact same crossings as `z1` (and hence `z0`), so `oddSig v σ`.
  have hsame2 : ∀ i : Fin n, Crosses (polyOf v) z2 i ↔ Crosses (polyOf v) z0 i := by
    intro i
    rw [← hsame i, crosses_iff_evalLine hn v z2 i, crosses_iff_evalLine hn v z1 i]
    have hz2im : z2.im = z1.im := by simp [z2]
    rw [hz2im]
    have h_imp_lt (h : ((v i).2 : ℝ) ≤ z1.im ∧ z1.im < ((v (finRotate n i)).2 : ℝ)) :
        0 < evalLine v i.1 z2 ↔ 0 < evalLine v i.1 z1 := by
      have hlt : ((v i).2 : ℝ) < ((v (finRotate n i)).2 : ℝ) := lt_of_le_of_lt h.1 h.2
      have hnt : lineNonTriv v i.1 := by
        left
        have hrot := coe_finRotate_mod hn i
        simp only [lineA, if_pos i.2, seq, ← hrot, vy_eq]
        have : (v i).2 < (v (finRotate n i)).2 := by exact_mod_cast hlt
        omega
      have hne1 : evalLine v i.1 z1 ≠ 0 := by
        by_cases hc : Crosses (polyOf v) z0 i
        · have hg := hcr_pos i hc; simp only [hlt, ↓reduceIte] at hg; exact hg.ne'
        · have ha0 : ((v i).2 : ℝ) ≤ z0.im := by
            by_contra hlt0; push Not at hlt0
            have := hgt_y i hlt0
            have hz1im : z1.im = z0.im + η := by simp [z1]
            linarith
          have hb0 : z0.im < ((v (finRotate n i)).2 : ℝ) := by
            have hz1im : z1.im = z0.im + η := by simp [z1]
            linarith [h.2]
          have hb := hcr_neg i hc (by rw [min_eq_left hlt.le]; exact ha0)
            (by rw [max_eq_right hlt.le]; exact hb0)
          simp only [hlt, ↓reduceIte] at hb; exact hb.ne
      have hpres := (hlines ⟨i.1, by omega⟩).2 hne1
      constructor
      · intro hp2
        rcases lt_or_gt_of_ne hne1 with hng1 | hp1
        · exact (not_lt.mpr (hpres.2 hng1).le hp2).elim
        · exact hp1
      · exact hpres.1
    have h_imp_gt (h : ((v (finRotate n i)).2 : ℝ) ≤ z1.im ∧ z1.im < ((v i).2 : ℝ)) :
        evalLine v i.1 z2 < 0 ↔ evalLine v i.1 z1 < 0 := by
      have hgt : ((v (finRotate n i)).2 : ℝ) < ((v i).2 : ℝ) := lt_of_le_of_lt h.1 h.2
      have hne1 : evalLine v i.1 z1 ≠ 0 := by
        by_cases hc : Crosses (polyOf v) z0 i
        · have hg := hcr_pos i hc; simp only [not_lt.mpr hgt.le, ↓reduceIte] at hg; exact hg.ne
        · have ha0 : ((v (finRotate n i)).2 : ℝ) ≤ z0.im := by
            by_contra hlt0; push Not at hlt0
            have := hgt_y (finRotate n i) hlt0
            have hz1im : z1.im = z0.im + η := by simp [z1]
            linarith
          have hb0 : z0.im < ((v i).2 : ℝ) := by
            have hz1im : z1.im = z0.im + η := by simp [z1]
            linarith [h.2]
          have hb := hcr_neg i hc (by rw [min_eq_right hgt.le]; exact ha0)
            (by rw [max_eq_left hgt.le]; exact hb0)
          simp only [not_lt.mpr hgt.le, ↓reduceIte] at hb; exact hb.ne'
      have hpres := (hlines ⟨i.1, by omega⟩).2 hne1
      constructor
      · intro hng2
        rcases lt_or_gt_of_ne hne1 with hng1 | hp1
        · exact hng1
        · exact (not_lt.mpr (hpres.1 hp1).le hng2).elim
      · exact hpres.2
    constructor
    · rintro (⟨h1, h2, hp⟩ | ⟨h1, h2, hng⟩)
      · exact Or.inl ⟨h1, h2, (h_imp_lt ⟨h1, h2⟩).mp hp⟩
      · exact Or.inr ⟨h1, h2, (h_imp_gt ⟨h1, h2⟩).mp hng⟩
    · rintro (⟨h1, h2, hp⟩ | ⟨h1, h2, hng⟩)
      · exact Or.inl ⟨h1, h2, (h_imp_lt ⟨h1, h2⟩).mpr hp⟩
      · exact Or.inr ⟨h1, h2, (h_imp_gt ⟨h1, h2⟩).mpr hng⟩
  have hodd_sig : oddSig v σ := by
    have hcard : countLt (fun p i => crossesSig p.1 p.2 i) (v, σ) n =
        {i : Fin n | Crosses (polyOf v) z0 i}.ncard := by
      classical
      rw [countLt_eq_card_filter, Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkr, hkc⟩ := Finset.mem_filter.mp hk
        simp only [Set.mem_toFinset, mem_setOf_eq]
        exact (hsame2 ⟨k, Finset.mem_range.mp hkr⟩).mp
          ((openCell_crosses_iff hn v σ hz2_cell ⟨k, Finset.mem_range.mp hkr⟩).mpr hkc)
      · intro a _ b _ hab; exact congrArg Fin.val hab
      · intro i hi
        simp only [Set.mem_toFinset, mem_setOf_eq] at hi
        refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ?_⟩, Fin.ext rfl⟩
        exact (openCell_crosses_iff hn v σ hz2_cell i).mp ((hsame2 i).mpr hi)
    unfold oddSig
    rw [hcard]
    exact Nat.odd_iff.mp hodd
  refine ⟨z2, Set.mem_biUnion ⟨hσ_lt, hodd_sig⟩ hz2_cell, ?_⟩
  have hdist : dist z2 z0 < ε := by
    have hsub : z2 - z0 = (δ : ℂ) + (η : ℂ) * Complex.I := by dsimp [z2, z1]; ring
    rw [dist_eq_norm, hsub]
    calc ‖(δ : ℂ) + (η : ℂ) * Complex.I‖
        ≤ ‖(δ : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ + η := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le, Real.norm_of_nonneg hη0.le]
      _ < ε := by linarith [lt_min_iff.mp hηlt, lt_min_iff.mp hδlt]
  exact dist_comm z2 z0 ▸ hdist

private lemma region_eq_biUnion_closedCell (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    region (polyOf v) =
      ⋃ σ ∈ {σ : ℕ | σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ (OpenCell v σ).Nonempty},
        ClosedCell v σ := by
  apply Subset.antisymm
  · have hclosed : IsClosed
        (⋃ σ ∈ {σ : ℕ | σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ (OpenCell v σ).Nonempty},
          ClosedCell v σ) := by
      have hfin : {σ : ℕ | σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ (OpenCell v σ).Nonempty}.Finite :=
        (Set.finite_lt_nat (2 ^ (2 * n))).subset fun _ h => h.1
      exact hfin.isClosed_biUnion fun σ _ => isClosed_closedCell v σ
    refine closure_minimal ((oddFill_subset_closure_openCells hn v).trans ?_) hclosed
    refine closure_minimal ?_ hclosed
    intro z hz
    obtain ⟨σ, ⟨hσlt, hodd⟩, hzσ⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_biUnion ⟨hσlt, hodd, ⟨z, hzσ⟩⟩ (openCell_subset_closedCell v σ hzσ)
  · intro z hz
    obtain ⟨σ, ⟨_, hodd, hne⟩, hzσ⟩ := Set.mem_iUnion₂.mp hz
    exact closure_mono (openCell_subset_oddFill hn v σ hodd)
      (closedCell_subset_closure_openCell v σ hne hzσ)

private lemma openCell_subset_interior_region (hn : 0 < n) (v : Fin n → ℕ × ℕ) (σ : ℕ)
    (hodd : oddSig v σ) :
    OpenCell v σ ⊆ interior (region (polyOf v)) :=
  interior_maximal ((openCell_subset_oddFill hn v σ hodd).trans subset_closure)
    (isOpen_openCell v σ)

end ArrangementCells

section RationalTestPoints

variable {n : ℕ}

/-- Exact rational `y`-coordinate of the intersection of lines `j1` and `j2` (if non-parallel).
Returns `(valid, y_num, y_den)` with `0 < y_den` whenever `valid` holds. -/
private def interYDet (v : Fin n → ℕ × ℕ) (j1 j2 : ℕ) : SInt :=
  ssub (smul (lineA v j1) (lineB v j2)) (smul (lineA v j2) (lineB v j1))

private def interYNum (v : Fin n → ℕ × ℕ) (j1 j2 : ℕ) : SInt :=
  ssub (smul (lineC v j1) (lineA v j2)) (smul (lineC v j2) (lineA v j1))

private def interY (v : Fin n → ℕ × ℕ) (j1 j2 : ℕ) : SInt × ℕ :=
  normFrac (interYNum v j1 j2) (interYDet v j1 j2)

/-- Midpoint `y`-coordinate between intersections `(j1, j2)` and `(j3, j4)`. -/
private def midY (v : Fin n → ℕ × ℕ) (j1 j2 j3 j4 : ℕ) : SInt × ℕ :=
  let p1 := interY v j1 j2
  let p2 := interY v j3 j4
  (sadd (smul p1.1 (sOfNat p2.2)) (smul p2.1 (sOfNat p1.2)), 2 * p1.2 * p2.2)

/-- `x`-intercept of line `j5` at `y = ynum / yden` (when `lineA v j5 ≠ 0`). -/
private def xIntercept (v : Fin n → ℕ × ℕ) (j5 : ℕ) (ynum : SInt) (yden : ℕ) : SInt × ℕ :=
  normFrac (sneg (sadd (smul (lineB v j5) ynum) (smul (lineC v j5) (sOfNat yden))))
    (smul (lineA v j5) (sOfNat yden))

/-- Midpoint `x`-coordinate between `x`-intercepts of `j5` and `j6` at `y`. -/
private def midX (v : Fin n → ℕ × ℕ) (j5 j6 : ℕ) (ynum : SInt) (yden : ℕ) : SInt × ℕ :=
  let q1 := xIntercept v j5 ynum yden
  let q2 := xIntercept v j6 ynum yden
  (sadd (smul q1.1 (sOfNat q2.2)) (smul q2.1 (sOfNat q1.2)), 2 * q1.2 * q2.2)

/-- Full test point indexed by `(j1, j2, j3, j4, j5, j6)` encoded in `idx < (2*n + 4)^6`. -/
private def unpack6 (base idx : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let j1 := idx % base
  let r1 := idx / base
  let j2 := r1 % base
  let r2 := r1 / base
  let j3 := r2 % base
  let r3 := r2 / base
  let j4 := r3 % base
  let r4 := r3 / base
  let j5 := r4 % base
  let j6 := (r4 / base) % base
  (j1, j2, j3, j4, j5, j6)

private def testPtValid (v : Fin n → ℕ × ℕ) (idx : ℕ) : Prop :=
  let (j1, j2, j3, j4, j5, j6) := unpack6 (2 * n + 4) idx
  ¬ seq (interYDet v j1 j2) (0, 0) ∧
  ¬ seq (interYDet v j3 j4) (0, 0) ∧
  ¬ seq (lineA v j5) (0, 0) ∧
  ¬ seq (lineA v j6) (0, 0)

private instance (v : Fin n → ℕ × ℕ) (idx : ℕ) : Decidable (testPtValid v idx) := by
  unfold testPtValid; infer_instance

private def testPtCoords (v : Fin n → ℕ × ℕ) (idx : ℕ) : (SInt × ℕ) × (SInt × ℕ) :=
  let (j1, j2, j3, j4, j5, j6) := unpack6 (2 * n + 4) idx
  let y := midY v j1 j2 j3 j4
  (midX v j5 j6 y.1 y.2, y)

private def evalLineRatNum (v : Fin n → ℕ × ℕ) (j : ℕ) (pt : (SInt × ℕ) × (SInt × ℕ)) : SInt :=
  let xn := pt.1.1; let xd := pt.1.2
  let yn := pt.2.1; let yd := pt.2.2
  sadd (sadd (smul (lineA v j) (smul xn (sOfNat yd)))
    (smul (lineB v j) (smul yn (sOfNat xd))))
    (smul (lineC v j) (sOfNat (xd * yd)))

private def ptInOpenCell (v : Fin n → ℕ × ℕ) (σ idx : ℕ) : Prop :=
  testPtValid v idx ∧
  ∀ j < 2 * n, lineNonTriv v j →
    if bitOn σ j then slt (0, 0) (evalLineRatNum v j (testPtCoords v idx))
    else slt (evalLineRatNum v j (testPtCoords v idx)) (0, 0)

private instance (v : Fin n → ℕ × ℕ) (σ idx : ℕ) : Decidable (ptInOpenCell v σ idx) := by
  unfold ptInOpenCell; infer_instance

private def isOddNonempty (v : Fin n → ℕ × ℕ) (σ : ℕ) : Prop :=
  σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ ∃ idx < (2 * n + 4) ^ 6, ptInOpenCell v σ idx

private instance (v : Fin n → ℕ × ℕ) (σ : ℕ) : Decidable (isOddNonempty v σ) := by
  unfold isOddNonempty; infer_instance

private lemma primrec_unpack6 (base : ℕ) : Primrec (unpack6 base) := by
  have h1 : Primrec (fun idx : ℕ => idx % base) := Primrec.nat_mod.comp Primrec.id (Primrec.const base)
  have r1 : Primrec (fun idx : ℕ => idx / base) := Primrec.nat_div.comp Primrec.id (Primrec.const base)
  have h2 := Primrec.nat_mod.comp r1 (Primrec.const base)
  have r2 := Primrec.nat_div.comp r1 (Primrec.const base)
  have h3 := Primrec.nat_mod.comp r2 (Primrec.const base)
  have r3 := Primrec.nat_div.comp r2 (Primrec.const base)
  have h4 := Primrec.nat_mod.comp r3 (Primrec.const base)
  have r4 := Primrec.nat_div.comp r3 (Primrec.const base)
  have h5 := Primrec.nat_mod.comp r4 (Primrec.const base)
  have h6 := Primrec.nat_mod.comp (Primrec.nat_div.comp r4 (Primrec.const base)) (Primrec.const base)
  exact Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 (Primrec.pair h4 (Primrec.pair h5 h6))))

private lemma primrec_testPtCoords : Primrec₂ (testPtCoords (n := n)) := by
  let P := (Fin n → ℕ × ℕ) × ℕ
  have hu : Primrec (fun p : P => unpack6 (2 * n + 4) p.2) :=
    (primrec_unpack6 (2 * n + 4)).comp Primrec.snd
  have hj1 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).1) := Primrec.fst.comp hu
  have hj2 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hu)
  have hj3 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hu))
  have hj4 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu)))
  have hj5 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu))))
  have hj6 : Primrec (fun p : P => (unpack6 (2 * n + 4) p.2).2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu))))
  have hiy (ga gb : P → ℕ) (ha : Primrec ga) (hb : Primrec gb) :
      Primrec (fun p : P => interY p.1 (ga p) (gb p)) := by
    have hnum := primrec_ssub.comp
      (primrec_smul.comp (primrec_lineC.comp Primrec.fst ha) (primrec_lineA.comp Primrec.fst hb))
      (primrec_smul.comp (primrec_lineC.comp Primrec.fst hb) (primrec_lineA.comp Primrec.fst ha))
    have hden := primrec_ssub.comp
      (primrec_smul.comp (primrec_lineA.comp Primrec.fst ha) (primrec_lineB.comp Primrec.fst hb))
      (primrec_smul.comp (primrec_lineA.comp Primrec.fst hb) (primrec_lineB.comp Primrec.fst ha))
    exact primrec_normFrac.comp hnum hden
  have hp1 := hiy _ _ hj1 hj2
  have hp2 := hiy _ _ hj3 hj4
  let fy (p : P) : SInt × ℕ :=
    midY p.1 (unpack6 (2 * n + 4) p.2).1 (unpack6 (2 * n + 4) p.2).2.1
      (unpack6 (2 * n + 4) p.2).2.2.1 (unpack6 (2 * n + 4) p.2).2.2.2.1
  have hy : Primrec fy :=
    Primrec.pair
      (primrec_sadd.comp
        (primrec_smul.comp (Primrec.fst.comp hp1) (primrec_sOfNat.comp (Primrec.snd.comp hp2)))
        (primrec_smul.comp (Primrec.fst.comp hp2) (primrec_sOfNat.comp (Primrec.snd.comp hp1))))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp hp1))
        (Primrec.snd.comp hp2))
  have hxi (ga : P → ℕ) (ha : Primrec ga) :
      Primrec (fun p : P => xIntercept p.1 (ga p) (fy p).1 (fy p).2) := by
    have hnum := primrec_sneg.comp (primrec_sadd.comp
      (primrec_smul.comp (primrec_lineB.comp Primrec.fst ha) (Primrec.fst.comp hy))
      (primrec_smul.comp (primrec_lineC.comp Primrec.fst ha)
        (primrec_sOfNat.comp (Primrec.snd.comp hy))))
    have hden := primrec_smul.comp (primrec_lineA.comp Primrec.fst ha)
      (primrec_sOfNat.comp (Primrec.snd.comp hy))
    exact primrec_normFrac.comp hnum hden
  have hq1 := hxi _ hj5
  have hq2 := hxi _ hj6
  have hx := Primrec.pair
    (primrec_sadd.comp
      (primrec_smul.comp (Primrec.fst.comp hq1) (primrec_sOfNat.comp (Primrec.snd.comp hq2)))
      (primrec_smul.comp (Primrec.fst.comp hq2) (primrec_sOfNat.comp (Primrec.snd.comp hq1))))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp hq1))
      (Primrec.snd.comp hq2))
  exact Primrec.pair hx hy

private lemma primrecRel_testPtValid : PrimrecRel (testPtValid (n := n)) := by
  let P := (Fin n → ℕ × ℕ) × ℕ
  have hu : Primrec (fun p : P => unpack6 (2 * n + 4) p.2) :=
    (primrec_unpack6 (2 * n + 4)).comp Primrec.snd
  have hj1 := Primrec.fst.comp hu
  have hj2 := Primrec.fst.comp (Primrec.snd.comp hu)
  have hj3 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hu))
  have hj4 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu)))
  have hj5 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu))))
  have hj6 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hu))))
  have hdet (ga gb : P → ℕ) (ha : Primrec ga) (hb : Primrec gb) :=
    primrec_ssub.comp
      (primrec_smul.comp (primrec_lineA.comp Primrec.fst ha) (primrec_lineB.comp Primrec.fst hb))
      (primrec_smul.comp (primrec_lineA.comp Primrec.fst hb) (primrec_lineB.comp Primrec.fst ha))
  exact (primrecRel_seq.comp (hdet _ _ hj1 hj2) (Primrec.const (0, 0))).not.and <|
    (primrecRel_seq.comp (hdet _ _ hj3 hj4) (Primrec.const (0, 0))).not.and <|
    (primrecRel_seq.comp (primrec_lineA.comp Primrec.fst hj5) (Primrec.const (0, 0))).not.and
    (primrecRel_seq.comp (primrec_lineA.comp Primrec.fst hj6) (Primrec.const (0, 0))).not

private lemma primrec_evalLineRatNum :
    Primrec (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ((SInt × ℕ) × (SInt × ℕ)) =>
      evalLineRatNum q.1.1 q.1.2 q.2) := by
  let Q := ((Fin n → ℕ × ℕ) × ℕ) × ((SInt × ℕ) × (SInt × ℕ))
  have hv : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hj : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hxn : Primrec (fun q : Q => q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hxd : Primrec (fun q : Q => q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hyn : Primrec (fun q : Q => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hyd : Primrec (fun q : Q => q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_sadd.comp
    (primrec_sadd.comp
      (primrec_smul.comp (primrec_lineA.comp hv hj) (primrec_smul.comp hxn (primrec_sOfNat.comp hyd)))
      (primrec_smul.comp (primrec_lineB.comp hv hj) (primrec_smul.comp hyn (primrec_sOfNat.comp hxd))))
    (primrec_smul.comp (primrec_lineC.comp hv hj) (primrec_sOfNat.comp (Primrec.nat_mul.comp hxd hyd)))

private lemma primrecPred_ptInOpenCell :
    PrimrecPred (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => ptInOpenCell q.1.1 q.1.2 q.2) := by
  have hval : PrimrecPred (fun q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ => testPtValid q.1.1 q.2) :=
    primrecRel_testPtValid.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hinner : PrimrecRel (fun (q : ((Fin n → ℕ × ℕ) × ℕ) × ℕ) (j : ℕ) =>
      lineNonTriv q.1.1 j →
        if bitOn q.1.2 j then slt (0, 0) (evalLineRatNum q.1.1 j (testPtCoords q.1.1 q.2))
        else slt (evalLineRatNum q.1.1 j (testPtCoords q.1.1 q.2)) (0, 0)) := by
    have hv : Primrec (fun r : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hσ : Primrec (fun r : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hidx : Primrec (fun r : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun r : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
    have hpt := primrec_testPtCoords.comp hv hidx
    have hev := primrec_evalLineRatNum.comp (Primrec.pair (Primrec.pair hv hj) hpt)
    have hb := primrec_bitOn.comp hσ hj
    have hcond : PrimrecPred (fun r : (((Fin n → ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        if bitOn r.1.1.2 r.2 then slt (0, 0) (evalLineRatNum r.1.1.1 r.2 (testPtCoords r.1.1.1 r.1.2))
        else slt (evalLineRatNum r.1.1.1 r.2 (testPtCoords r.1.1.1 r.1.2)) (0, 0)) := by
      have hpos := (primrecRel_slt.comp (Primrec.const (0, 0)) hev).decide
      have hneg := (primrecRel_slt.comp hev (Primrec.const (0, 0))).decide
      refine Primrec.primrecPred ((Primrec.cond hb hpos hneg).of_eq fun r => ?_)
      cases bitOn r.1.1.2 r.2 <;> simp
    exact primrecPred_imp (primrecRel_lineNonTriv.comp hv hj) hcond
  exact hval.and (primrecPred_forall_lt (Primrec.const (2 * n)) hinner)

private lemma primrecRel_isOddNonempty : PrimrecRel (isOddNonempty (n := n)) :=
  (Primrec.nat_lt.comp Primrec.snd (Primrec.const (2 ^ (2 * n)))).and <|
    primrecRel_oddSig.and <|
    primrecPred_exists_lt (Primrec.const ((2 * n + 4) ^ 6)) primrecPred_ptInOpenCell

private noncomputable def testPtComplex (v : Fin n → ℕ × ℕ) (idx : ℕ) : ℂ :=
  let pt := testPtCoords v idx
  (((sval pt.1.1 : ℝ) / (pt.1.2 : ℝ) : ℝ) : ℂ) +
    (((sval pt.2.1 : ℝ) / (pt.2.2 : ℝ) : ℝ) : ℂ) * Complex.I

private lemma testPtCoords_den_pos (v : Fin n → ℕ × ℕ) (idx : ℕ) (hv : testPtValid v idx) :
    0 < (testPtCoords v idx).1.2 ∧ 0 < (testPtCoords v idx).2.2 := by
  rcases hv with ⟨hd1, hd2, ha5, ha6⟩
  let u := unpack6 (2 * n + 4) idx
  have h1 : 0 < sabs (interYDet v u.1 u.2.1) :=
    (normFrac_val (0, 0) (interYDet v u.1 u.2.1) (fun h => hd1 ((seq_iff _ _).mpr h))).1
  have h2 : 0 < sabs (interYDet v u.2.2.1 u.2.2.2.1) :=
    (normFrac_val (0, 0) (interYDet v u.2.2.1 u.2.2.2.1) (fun h => hd2 ((seq_iff _ _).mpr h))).1
  have hy_pos : 0 < (testPtCoords v idx).2.2 := by
    simp only [testPtCoords, midY, normFrac]
    dsimp only [u] at h1 h2
    positivity
  have h5_ne : sval (smul (lineA v u.2.2.2.2.1)
      (sOfNat (testPtCoords v idx).2.2)) ≠ 0 := by
    rw [sval_mul, sval_ofNat]
    exact mul_ne_zero (fun h => ha5 ((seq_iff _ _).mpr h)) (by omega)
  have h6_ne : sval (smul (lineA v u.2.2.2.2.2)
      (sOfNat (testPtCoords v idx).2.2)) ≠ 0 := by
    rw [sval_mul, sval_ofNat]
    exact mul_ne_zero (fun h => ha6 ((seq_iff _ _).mpr h)) (by omega)
  have hq1 : 0 < sabs (smul (lineA v u.2.2.2.2.1) (sOfNat (testPtCoords v idx).2.2)) :=
    (normFrac_val (0, 0) _ h5_ne).1
  have hq2 : 0 < sabs (smul (lineA v u.2.2.2.2.2) (sOfNat (testPtCoords v idx).2.2)) :=
    (normFrac_val (0, 0) _ h6_ne).1
  refine ⟨?_, hy_pos⟩
  simp only [testPtCoords, midX, xIntercept, normFrac]
  dsimp only [u] at hq1 hq2
  positivity

private lemma evalLine_testPtComplex (v : Fin n → ℕ × ℕ) (idx : ℕ)
    (hv : testPtValid v idx) (j : ℕ) :
    evalLine v j (testPtComplex v idx) =
      (sval (evalLineRatNum v j (testPtCoords v idx)) : ℝ) /
        (((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ)) := by
  obtain ⟨hxd, hyd⟩ := testPtCoords_den_pos v idx hv
  have hxdr : ((testPtCoords v idx).1.2 : ℝ) ≠ 0 := by positivity
  have hydr : ((testPtCoords v idx).2.2 : ℝ) ≠ 0 := by positivity
  simp only [evalLine, testPtComplex, evalLineRatNum, sval_add, sval_mul, sval_ofNat,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  push_cast
  field_simp [hxdr, hydr]

private lemma ptInOpenCell_mem (v : Fin n → ℕ × ℕ) (σ idx : ℕ) (h : ptInOpenCell v σ idx) :
    testPtComplex v idx ∈ OpenCell v σ := by
  obtain ⟨hv, hlines⟩ := h
  obtain ⟨hxd, hyd⟩ := testPtCoords_den_pos v idx hv
  have hden : 0 < ((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ) := by positivity
  intro j hj hnt
  rw [evalLine_testPtComplex v idx hv j]
  have hlj := hlines j hj hnt
  cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hlj ⊢
  · have hlt : (sval (evalLineRatNum v j (testPtCoords v idx)) : ℝ) < 0 := by
      exact_mod_cast (slt_iff _ _).mp hlj
    exact div_neg_of_neg_of_pos hlt hden
  · have hgt : 0 < (sval (evalLineRatNum v j (testPtCoords v idx)) : ℝ) := by
      exact_mod_cast (slt_iff _ _).mp hlj
    exact div_pos hgt hden

private lemma ptInOpenCell_of_mem (v : Fin n → ℕ × ℕ) (σ idx : ℕ)
    (hvalid : testPtValid v idx) (hmem : testPtComplex v idx ∈ OpenCell v σ) :
    ptInOpenCell v σ idx := by
  refine ⟨hvalid, fun j hj hnt => ?_⟩
  obtain ⟨hxd, hyd⟩ := testPtCoords_den_pos v idx hvalid
  have hden : 0 < ((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ) := by positivity
  have h := hmem j hj hnt
  rw [evalLine_testPtComplex v idx hvalid j] at h
  cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · have hlt : (sval (evalLineRatNum v j (testPtCoords v idx)) : ℝ) < 0 := by
      by_contra hge; push Not at hge; exact h.not_ge (div_nonneg hge hden.le)
    exact (slt_iff _ _).mpr (by simpa [sval] using (by exact_mod_cast hlt :
      sval (evalLineRatNum v j (testPtCoords v idx)) < 0))
  · have hgt : 0 < (sval (evalLineRatNum v j (testPtCoords v idx)) : ℝ) := by
      by_contra hle; push Not at hle; exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hle hden.le)
    exact (slt_iff _ _).mpr (by simpa [sval] using (by exact_mod_cast hgt :
      0 < sval (evalLineRatNum v j (testPtCoords v idx))))

private lemma pack6_lt_and_unpack {M a1 a2 a3 a4 a5 a6 : ℕ}
    (h1 : a1 < M) (h2 : a2 < M) (h3 : a3 < M) (h4 : a4 < M) (h5 : a5 < M) (h6 : a6 < M) :
    let idx := a1 + M * (a2 + M * (a3 + M * (a4 + M * (a5 + M * a6))))
    idx < M ^ 6 ∧ unpack6 M idx = (a1, a2, a3, a4, a5, a6) := by
  have hM : 0 < M := by omega
  refine ⟨?_, ?_⟩
  · have b1 : a5 + M * a6 < M ^ 2 := by nlinarith
    have b2 : a4 + M * (a5 + M * a6) < M ^ 3 := by nlinarith
    have b3 : a3 + M * (a4 + M * (a5 + M * a6)) < M ^ 4 := by nlinarith
    have b4 : a2 + M * (a3 + M * (a4 + M * (a5 + M * a6))) < M ^ 5 := by nlinarith
    nlinarith
  · simp only [unpack6]
    have s1 : (a1 + M * (a2 + M * (a3 + M * (a4 + M * (a5 + M * a6))))) % M = a1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have d1 : (a1 + M * (a2 + M * (a3 + M * (a4 + M * (a5 + M * a6))))) / M =
        a2 + M * (a3 + M * (a4 + M * (a5 + M * a6))) := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h1, zero_add]
    have s2 : (a2 + M * (a3 + M * (a4 + M * (a5 + M * a6)))) % M = a2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have d2 : (a2 + M * (a3 + M * (a4 + M * (a5 + M * a6)))) / M =
        a3 + M * (a4 + M * (a5 + M * a6)) := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h2, zero_add]
    have s3 : (a3 + M * (a4 + M * (a5 + M * a6))) % M = a3 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
    have d3 : (a3 + M * (a4 + M * (a5 + M * a6))) / M = a4 + M * (a5 + M * a6) := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h3, zero_add]
    have s4 : (a4 + M * (a5 + M * a6)) % M = a4 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
    have d4 : (a4 + M * (a5 + M * a6)) / M = a5 + M * a6 := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h4, zero_add]
    have s5 : (a5 + M * a6) % M = a5 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]
    have d5 : (a5 + M * a6) / M = a6 := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h5, zero_add]
    rw [s1, d1, s2, d2, s3, d3, s4, d4, s5, d5, Nat.mod_eq_of_lt h6]

private lemma testPtComplex_eq_mid (v : Fin n → ℕ × ℕ) (idx j1 j2 j3 j4 j5 j6 : ℕ)
    (hunpack : unpack6 (2 * n + 4) idx = (j1, j2, j3, j4, j5, j6))
    (hd1 : ¬ seq (interYDet v j1 j2) (0, 0))
    (hd2 : ¬ seq (interYDet v j3 j4) (0, 0))
    (ha5 : ¬ seq (lineA v j5) (0, 0))
    (ha6 : ¬ seq (lineA v j6) (0, 0)) :
    let y1 : ℝ := (sval (interYNum v j1 j2) : ℝ) / (sval (interYDet v j1 j2) : ℝ)
    let y2 : ℝ := (sval (interYNum v j3 j4) : ℝ) / (sval (interYDet v j3 j4) : ℝ)
    let ym : ℝ := (y1 + y2) / 2
    let x5 : ℝ := -((sval (lineB v j5) : ℝ) * ym + (sval (lineC v j5) : ℝ)) / (sval (lineA v j5) : ℝ)
    let x6 : ℝ := -((sval (lineB v j6) : ℝ) * ym + (sval (lineC v j6) : ℝ)) / (sval (lineA v j6) : ℝ)
    let xm : ℝ := (x5 + x6) / 2
    testPtComplex v idx = (xm : ℂ) + (ym : ℂ) * Complex.I := by
  intro y1 y2 ym x5 x6 xm
  have hvalid : testPtValid v idx := by
    unfold testPtValid; rw [hunpack]; exact ⟨hd1, hd2, ha5, ha6⟩
  have h1 := normFrac_val (interYNum v j1 j2) (interYDet v j1 j2) (fun h => hd1 ((seq_iff _ _).mpr h))
  have h2 := normFrac_val (interYNum v j3 j4) (interYDet v j3 j4) (fun h => hd2 ((seq_iff _ _).mpr h))
  have hym_eq : (sval (testPtCoords v idx).2.1 : ℝ) / ((testPtCoords v idx).2.2 : ℝ) = ym := by
    have htc2 : (testPtCoords v idx).2 = midY v j1 j2 j3 j4 := by
      simp only [testPtCoords, hunpack]
    rw [htc2]
    simp only [midY, interY, sval_add, sval_mul, sval_ofNat]
    have hd1r : ((normFrac (interYNum v j1 j2) (interYDet v j1 j2)).2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr h1.1.ne'
    have hd2r : ((normFrac (interYNum v j3 j4) (interYDet v j3 j4)).2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr h2.1.ne'
    push_cast
    dsimp only [ym, y1, y2]
    rw [← h1.2, ← h2.2]
    field_simp [hd1r, hd2r]
  have hyd_pos : 0 < (testPtCoords v idx).2.2 := (testPtCoords_den_pos v idx hvalid).2
  obtain ⟨ynum, hynum⟩ : ∃ a, a = (testPtCoords v idx).2.1 := ⟨_, rfl⟩
  obtain ⟨yden, hyden⟩ : ∃ a, a = (testPtCoords v idx).2.2 := ⟨_, rfl⟩
  have hyd_pos' : 0 < yden := hyden ▸ hyd_pos
  have hyd_r : (yden : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hyd_pos'.ne'
  have hym_eq' : (sval ynum : ℝ) / (yden : ℝ) = ym := by rw [hynum, hyden]; exact hym_eq
  have hx_eq (j : ℕ) (hA : ¬ seq (lineA v j) (0, 0)) :
      0 < (xIntercept v j ynum yden).2 ∧
      (sval (xIntercept v j ynum yden).1 : ℝ) / ((xIntercept v j ynum yden).2 : ℝ) =
        -((sval (lineB v j) : ℝ) * ym + (sval (lineC v j) : ℝ)) / (sval (lineA v j) : ℝ) := by
    have hne : sval (smul (lineA v j) (sOfNat yden)) ≠ 0 := by
      rw [sval_mul, sval_ofNat]
      exact mul_ne_zero (fun h => hA ((seq_iff _ _).mpr h)) (by omega)
    obtain ⟨hpos, heq⟩ := normFrac_val _ _ hne
    refine ⟨hpos, ?_⟩
    rw [xIntercept, heq, sval_neg, sval_add, sval_mul, sval_mul, sval_mul, sval_ofNat]
    push_cast
    rw [← hym_eq']
    have hAr : (sval (lineA v j) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hA ((seq_iff _ _).mpr h))
    field_simp [hAr, hyd_r]
  obtain ⟨hq5_pos, hq5_eq⟩ := hx_eq j5 ha5
  obtain ⟨hq6_pos, hq6_eq⟩ := hx_eq j6 ha6
  have hxm_eq : (sval (testPtCoords v idx).1.1 : ℝ) / ((testPtCoords v idx).1.2 : ℝ) = xm := by
    have hq5r : ((xIntercept v j5 ynum yden).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq5_pos.ne'
    have hq6r : ((xIntercept v j6 ynum yden).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq6_pos.ne'
    have htc1 : (testPtCoords v idx).1 = midX v j5 j6 ynum yden := by
      rw [hynum, hyden]; simp only [testPtCoords, hunpack]
    rw [htc1]
    simp only [midX, sval_add, sval_mul, sval_ofNat]
    push_cast
    dsimp only [xm, x5, x6]
    rw [← hq5_eq, ← hq6_eq]
    field_simp [hq5r, hq6r]
  dsimp only [testPtComplex]
  rw [hxm_eq, hym_eq]

private lemma interYDet_horiz (v : Fin n → ℕ × ℕ) (j : ℕ) (hA0 : sval (lineA v j) = 0) :
    sval (interYDet v j (2 * n + 2)) = -sval (lineB v j) := by
  simp only [interYDet, sval_sub, sval_mul, hA0, lineA, lineB,
    show ¬ (2 * n + 2 < n) by omega, show ¬ (2 * n + 2 < 2 * n + 2) by omega, ↓reduceIte]
  have h1 : sval (1, 0) = 1 := rfl
  have h0 : sval (0, 0) = 0 := rfl
  rw [h1, h0]
  ring

private lemma interYNum_horiz (v : Fin n → ℕ × ℕ) (j : ℕ) (hA0 : sval (lineA v j) = 0) :
    sval (interYNum v j (2 * n + 2)) = sval (lineC v j) := by
  simp only [interYNum, sval_sub, sval_mul, hA0]
  simp only [lineA, show ¬ (2 * n + 2 < n) by omega, show ¬ (2 * n + 2 < 2 * n + 2) by omega, ↓reduceIte]
  have h1 : sval (1, 0) = 1 := rfl
  rw [h1]
  ring

private lemma midpoint_mem_openCell {v : Fin n → ℕ × ℕ} {σ : ℕ}
    {z : ℂ} (hz : z ∈ OpenCell v σ)
    {y1 y2 ym x5 x6 xm : ℝ} (hym_lo : y1 < ym) (hym_hi : ym < y2)
    (hy1_lt : y1 < z.im) (hy2_gt : z.im < y2)
    (hlt56 : x5 < x6) (hxm : xm = (x5 + x6) / 2)
    (hy_max : ∀ j < 2 * n, sval (lineA v j) = 0 → sval (lineB v j) ≠ 0 →
      let yr : ℝ := -(sval (lineC v j) : ℝ) / (sval (lineB v j) : ℝ)
      yr ≠ z.im ∧ (yr < z.im → yr ≤ y1) ∧ (z.im < yr → y2 ≤ yr))
    (hx_ext : ∀ j < 2 * n, ¬ seq (lineA v j) (0, 0) →
      let xi (y : ℝ) : ℝ := -((sval (lineB v j) : ℝ) * y + (sval (lineC v j) : ℝ)) / (sval (lineA v j) : ℝ)
      (xi z.im < z.re → xi ym ≤ x5) ∧ (z.re < xi z.im → x6 ≤ xi ym)) :
    (xm : ℂ) + (ym : ℂ) * Complex.I ∈ OpenCell v σ := by
  intro j hj hnt
  have hzj := hz j hj hnt
  by_cases hA : seq (lineA v j) (0, 0)
  · have hA0 : sval (lineA v j) = 0 := (seq_iff _ _).mp hA
    have hBne : sval (lineB v j) ≠ 0 := by
      rcases hnt with h | h
      · exact (h hA).elim
      · exact fun hb => h ((seq_iff _ _).mpr hb)
    have hBr : (sval (lineB v j) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hBne
    let yr : ℝ := -(sval (lineC v j) : ℝ) / (sval (lineB v j) : ℝ)
    have ⟨hne_z, hle_y1, hge_y2⟩ := hy_max j hj hA0 hBne
    have hev_fn (w : ℂ) : evalLine v j w = (sval (lineB v j) : ℝ) * (w.im - yr) := by
      rw [evalLine, hA0]
      dsimp only [yr]; push_cast; field_simp [hBr]; ring
    have hsame_side : (z.im - yr) * (ym - yr) > 0 := by
      rcases lt_or_gt_of_ne hne_z with hlt | hgt
      · have hle := hle_y1 hlt
        exact mul_pos (sub_pos.mpr (lt_of_le_of_lt hle hy1_lt)) (sub_pos.mpr (lt_of_le_of_lt hle hym_lo))
      · have hge := hge_y2 hgt
        exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_lt_of_le hy2_gt hge)) (sub_neg.mpr (lt_of_lt_of_le hym_hi hge))
    have hprod : ((sval (lineB v j) : ℝ) * (z.im - yr)) * ((sval (lineB v j) : ℝ) * (ym - yr)) > 0 := by
      have heq : ((sval (lineB v j) : ℝ) * (z.im - yr)) * ((sval (lineB v j) : ℝ) * (ym - yr)) =
          (sval (lineB v j) : ℝ) ^ 2 * ((z.im - yr) * (ym - yr)) := by ring
      rw [heq]; exact mul_pos (sq_pos_of_ne_zero hBr) hsame_side
    rw [hev_fn] at hzj ⊢
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
    cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hzj ⊢
    · exact neg_of_mul_pos_right hprod hzj.le
    · exact pos_of_mul_pos_right hprod hzj.le
  · let xi (y : ℝ) : ℝ := -((sval (lineB v j) : ℝ) * y + (sval (lineC v j) : ℝ)) / (sval (lineA v j) : ℝ)
    have ⟨hle_x5, hge_x6⟩ := hx_ext j hj hA
    have hAr : (sval (lineA v j) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hA ((seq_iff _ _).mpr h))
    have hev_fn (w : ℂ) : evalLine v j w = (sval (lineA v j) : ℝ) * (w.re - xi w.im) := by
      dsimp only [evalLine, xi]; field_simp [hAr]; ring
    rw [hev_fn] at hzj ⊢
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    have hne_x : xi z.im ≠ z.re := by
      intro heq
      rw [heq, sub_self, mul_zero] at hzj
      cases hb : bitOn σ j <;> simp [hb] at hzj
    have hsame_side : (z.re - xi z.im) * (xm - xi ym) > 0 := by
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · have hle := hle_x5 hlt
        exact mul_pos (sub_pos.mpr hlt) (by linarith only [hxm, hle, hlt56])
      · have hge := hge_x6 hgt
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt) (by linarith only [hxm, hge, hlt56])
    have hprod : ((sval (lineA v j) : ℝ) * (z.re - xi z.im)) * ((sval (lineA v j) : ℝ) * (xm - xi ym)) > 0 := by
      have heq : ((sval (lineA v j) : ℝ) * (z.re - xi z.im)) * ((sval (lineA v j) : ℝ) * (xm - xi ym)) =
          (sval (lineA v j) : ℝ) ^ 2 * ((z.re - xi z.im) * (xm - xi ym)) := by ring
      rw [heq]; exact mul_pos (sq_pos_of_ne_zero hAr) hsame_side
    cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hzj ⊢
    · exact neg_of_mul_pos_right hprod hzj.le
    · exact pos_of_mul_pos_right hprod hzj.le

private lemma xInt_order_pres {v : Fin n → ℕ × ℕ}
    {y1 y2 zy ym : ℝ} (h1 : y1 < zy) (h2 : zy < y2) (hym_lo : y1 < ym) (hym_hi : ym < y2)
    {a b : ℕ} (haA_ne : ¬ seq (lineA v a) (0, 0)) (hbA_ne : ¬ seq (lineA v b) (0, 0))
    (hno_crit : sval (interYDet v a b) ≠ 0 →
      let yv : ℝ := (sval (interYNum v a b) : ℝ) / (sval (interYDet v a b) : ℝ)
      ¬ (y1 < yv ∧ yv < y2)) :
    let xInt (j : ℕ) (y : ℝ) : ℝ :=
      -((sval (lineB v j) : ℝ) * y + (sval (lineC v j) : ℝ)) / (sval (lineA v j) : ℝ)
    xInt a zy < xInt b zy → xInt a ym < xInt b ym := by
  intro xInt hlt
  have haA : (sval (lineA v a) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => haA_ne ((seq_iff _ _).mpr h))
  have hbA : (sval (lineA v b) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hbA_ne ((seq_iff _ _).mpr h))
  by_contra hge
  push Not at hge
  have hdet_ne : sval (interYDet v a b) ≠ 0 := by
    intro h0
    have hrel : (sval (lineA v a) : ℝ) * (sval (lineB v b) : ℝ) =
        (sval (lineA v b) : ℝ) * (sval (lineB v a) : ℝ) := by
      have : sval (lineA v a) * sval (lineB v b) - sval (lineA v b) * sval (lineB v a) = 0 := by
        simpa [interYDet, sval_sub, sval_mul] using h0
      exact_mod_cast sub_eq_zero.mp this
    have hconst : xInt b ym - xInt a ym = xInt b zy - xInt a zy := by
      dsimp only [xInt]
      field_simp [haA, hbA]
      linear_combination -(ym - zy) * hrel
    linarith only [hlt, hge, hconst]
  let yv : ℝ := (sval (interYNum v a b) : ℝ) / (sval (interYDet v a b) : ℝ)
  have hlin (y : ℝ) : xInt b y - xInt a y =
      -((sval (interYDet v a b) : ℝ) / ((sval (lineA v a) : ℝ) * (sval (lineA v b) : ℝ))) *
        (y - yv) := by
    dsimp only [xInt, yv]
    have hdetr : (sval (interYDet v a b) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet_ne
    have hnum_eq : (sval (interYNum v a b) : ℝ) =
        (sval (lineC v a) : ℝ) * (sval (lineA v b) : ℝ) -
        (sval (lineC v b) : ℝ) * (sval (lineA v a) : ℝ) := by
      simp [interYNum, sval_sub, sval_mul]
    have hdet_eq : (sval (interYDet v a b) : ℝ) =
        (sval (lineA v a) : ℝ) * (sval (lineB v b) : ℝ) -
        (sval (lineA v b) : ℝ) * (sval (lineB v a) : ℝ) := by
      simp [interYDet, sval_sub, sval_mul]
    rw [hnum_eq]
    field_simp [haA, hbA, hdetr]
    rw [hdet_eq]; ring
  let s_coef : ℝ := -((sval (interYDet v a b) : ℝ) / ((sval (lineA v a) : ℝ) * (sval (lineA v b) : ℝ)))
  have hs1 : 0 < s_coef * (zy - yv) := by
    have := hlin zy; dsimp only [s_coef]; linarith only [hlt, this]
  have hs2 : s_coef * (ym - yv) ≤ 0 := by
    have := hlin ym; dsimp only [s_coef]; linarith only [hge, this]
  have hbetween : y1 < yv ∧ yv < y2 := by
    rcases lt_or_gt_of_ne (show s_coef ≠ 0 by
      dsimp only [s_coef]
      exact neg_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hdet_ne) (mul_ne_zero haA hbA))) with hs | hs
    · have hz_lt : zy < yv := by nlinarith only [hs, hs1]
      have hym_ge : yv ≤ ym := by nlinarith only [hs, hs2]
      exact ⟨lt_trans h1 hz_lt, lt_of_le_of_lt hym_ge hym_hi⟩
    · have hz_gt : yv < zy := by nlinarith only [hs, hs1]
      have hym_le : ym ≤ yv := by nlinarith only [hs, hs2]
      exact ⟨lt_of_lt_of_le hym_lo hym_le, lt_trans hz_gt h2⟩
  exact hno_crit hdet_ne hbetween

/-- Every nonempty odd cell is witnessed by one of our `(2*n + 4)^6` rational test points. -/
private lemma isOddNonempty_iff (hn : 0 < n) (v : Fin n → ℕ × ℕ) (σ : ℕ) :
    isOddNonempty v σ ↔ σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ (OpenCell v σ).Nonempty := by
  constructor
  · rintro ⟨hσ, hodd, idx, -, hpt⟩
    exact ⟨hσ, hodd, testPtComplex v idx, ptInOpenCell_mem v σ idx hpt⟩
  · rintro ⟨hσ, hodd, z0, hz0⟩
    refine ⟨hσ, hodd, ?_⟩
    -- Since `z0 ∈ OpenCell v σ ⊆ oddFill v`, `z0 ∈ [0, B_p] × [0, B_p] ⊆ (-1, B_p + 1)²`.
    obtain ⟨hx0, hx1, hy0, hy1⟩ := oddFill_subset_box hn v (openCell_subset_oddFill hn v σ hodd hz0)
    -- Finite set of all pairwise intersection y-coordinates among the `2*n + 4` lines.
    let M := 2 * n + 4
    let Ypairs : Finset (ℕ × ℕ) :=
      ((Finset.range M) ×ˢ (Finset.range M)).filter fun p => ¬ seq (interYDet v p.1 p.2) (0, 0)
    let yVal (p : ℕ × ℕ) : ℝ := (sval (interYNum v p.1 p.2) : ℝ) / (sval (interYDet v p.1 p.2) : ℝ)
    -- Verify `-1` and `coordBound v + 1` appear in `Ypairs` (via line `2*n` / `2*n+1` with `2*n+2`).
    have hp_lo : (2 * n, 2 * n + 2) ∈ Ypairs ∧ yVal (2 * n, 2 * n + 2) = -1 := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩, ?_⟩
      · simp [interYDet, lineA, lineB, smul, ssub, seq, show ¬ (2 * n < n) by omega,
          show ¬ (2 * n + 2 < n) by omega, show ¬ (2 * n = 2 * n + 2) by omega,
          show ¬ (2 * n = 2 * n + 3) by omega, show 2 * n < 2 * n + 2 by omega]
      · simp [yVal, interYNum, interYDet, lineA, lineB, lineC, sval_sub, sval_mul, sval,
          sOfNat, sneg, smul, ssub, sadd,
          show ¬ (2 * n < n) by omega, show ¬ (2 * n + 2 < n) by omega,
          show ¬ (2 * n < 2 * n) by omega,
          show ¬ (2 * n = 2 * n + 2) by omega, show ¬ (2 * n = 2 * n + 3) by omega,
          show 2 * n < 2 * n + 2 by omega]
    have hp_hi : (2 * n + 1, 2 * n + 2) ∈ Ypairs ∧
        yVal (2 * n + 1, 2 * n + 2) = (coordBound v : ℝ) + 1 := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩, ?_⟩
      · simp [interYDet, lineA, lineB, smul, ssub, seq, show ¬ (2 * n + 1 < n) by omega,
          show ¬ (2 * n + 2 < n) by omega, show ¬ (2 * n + 1 = 2 * n + 2) by omega,
          show ¬ (2 * n + 1 = 2 * n + 3) by omega, show 2 * n + 1 < 2 * n + 2 by omega]
      · simp [yVal, interYNum, interYDet, lineA, lineB, lineC, sval_sub, sval_mul, sval,
          sOfNat, sneg, smul, ssub, sadd,
          show ¬ (2 * n + 1 < n) by omega, show ¬ (2 * n + 2 < n) by omega,
          show ¬ (2 * n + 1 = 2 * n + 2) by omega, show ¬ (2 * n + 1 = 2 * n + 3) by omega,
          show ¬ (2 * n + 1 = 2 * n) by omega, show ¬ (2 * n + 1 < 2 * n) by omega,
          show 2 * n + 1 < 2 * n + 2 by omega]
        push_cast; ring
    -- Slightly nudge `z0` inside the open set `OpenCell v σ ∩ (-1, B_p+1)²` so `z.im ∉ yVal '' Ypairs`.
    have hopen : IsOpen (OpenCell v σ ∩
        {z : ℂ | (-1 : ℝ) < z.re ∧ z.re < (coordBound v : ℝ) + 1 ∧
          (-1 : ℝ) < z.im ∧ z.im < (coordBound v : ℝ) + 1}) :=
      (isOpen_openCell v σ).inter <|
        (isOpen_lt continuous_const Complex.continuous_re).inter <|
        (isOpen_lt Complex.continuous_re continuous_const).inter <|
        (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen z0 ⟨hz0, by linarith, by linarith, by linarith, by linarith⟩
    have havoid : ∃ t ∈ Set.Ioo (0 : ℝ) r, z0.im + t ∉ (Ypairs.image yVal : Set ℝ) := by
      have hinf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hrpos
      have hfin : ((fun t : ℝ => z0.im + t) ⁻¹' (Ypairs.image yVal : Set ℝ)).Finite :=
        (Ypairs.image yVal).finite_toSet.preimage
          (fun a _ b _ hab => by simpa using hab)
      obtain ⟨t, ht1, ht2⟩ := (hinf.diff hfin).nonempty
      exact ⟨t, ht1, ht2⟩
    obtain ⟨t, ht, ht_not⟩ := havoid
    let z : ℂ := z0 + (t : ℂ) * Complex.I
    have hz_in : z ∈ OpenCell v σ ∧ (-1 : ℝ) < z.re ∧ z.re < (coordBound v : ℝ) + 1 ∧
        (-1 : ℝ) < z.im ∧ z.im < (coordBound v : ℝ) + 1 := by
      have hdist : dist z z0 < r := by
        rw [dist_eq_norm, show z - z0 = (t : ℂ) * Complex.I by dsimp [z]; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2
      exact hrball hdist
    have hzim_not : ∀ p ∈ Ypairs, yVal p ≠ z.im := by
      intro p hp heq
      apply ht_not
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨p, hp, by simpa [z] using heq⟩
    -- Choose the closest critical y-values below and above `z.im`.
    let Ylo := Ypairs.filter fun p => yVal p < z.im
    let Yhi := Ypairs.filter fun p => z.im < yVal p
    have hYlo_ne : Ylo.Nonempty := ⟨(2 * n, 2 * n + 2),
      Finset.mem_filter.mpr ⟨hp_lo.1, by rw [hp_lo.2]; exact hz_in.2.2.2.1⟩⟩
    have hYhi_ne : Yhi.Nonempty := ⟨(2 * n + 1, 2 * n + 2),
      Finset.mem_filter.mpr ⟨hp_hi.1, by rw [hp_hi.2]; exact hz_in.2.2.2.2⟩⟩
    obtain ⟨p1, hp1, hp1_max⟩ := Finset.exists_max_image Ylo yVal hYlo_ne
    obtain ⟨p2, hp2, hp2_min⟩ := Finset.exists_min_image Yhi yVal hYhi_ne
    have hp1_mem := (Finset.mem_filter.mp hp1).1
    have hp1_lt : yVal p1 < z.im := (Finset.mem_filter.mp hp1).2
    have hp2_mem := (Finset.mem_filter.mp hp2).1
    have hp2_gt : z.im < yVal p2 := (Finset.mem_filter.mp hp2).2
    -- No critical y-value lies strictly between `yVal p1` and `yVal p2`.
    have hno_crit : ∀ p ∈ Ypairs, ¬ (yVal p1 < yVal p ∧ yVal p < yVal p2) := by
      intro p hp ⟨h1, h2⟩
      rcases lt_trichotomy (yVal p) z.im with hlt | heq | hgt
      · exact (hp1_max p (Finset.mem_filter.mpr ⟨hp, hlt⟩)).not_gt h1
      · exact hzim_not p hp heq
      · exact (hp2_min p (Finset.mem_filter.mpr ⟨hp, hgt⟩)).not_gt h2
    -- Let `ym = (yVal p1 + yVal p2) / 2`.
    let ym : ℝ := (yVal p1 + yVal p2) / 2
    have hym_lo : yVal p1 < ym := by dsimp [ym]; linarith
    have hym_hi : ym < yVal p2 := by dsimp [ym]; linarith
    -- For any line `j < M` with `lineA ≠ 0`, its x-intercept at height `y` is `xInt j y`.
    let Xlines := (Finset.range M).filter fun j => ¬ seq (lineA v j) (0, 0)
    let xInt (j : ℕ) (y : ℝ) : ℝ :=
      -((sval (lineB v j) : ℝ) * y + (sval (lineC v j) : ℝ)) / (sval (lineA v j) : ℝ)
    -- Two lines in `Xlines` cannot cross or swap order between `z.im` and `ym`.
    have horder_pres : ∀ a ∈ Xlines, ∀ b ∈ Xlines,
        xInt a z.im < xInt b z.im → xInt a ym < xInt b ym := fun a ha b hb =>
      xInt_order_pres hp1_lt hp2_gt hym_lo hym_hi
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 fun hdet_ne =>
        hno_crit (a, b) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩,
            fun h => hdet_ne ((seq_iff _ _).mp h)⟩)
    -- Partition `Xlines` into those strictly left of `z.re` and strictly right of `z.re` at `z.im`.
    have hX_lo_mem : 2 * n + 2 ∈ Xlines ∧ xInt (2 * n + 2) z.im = -1 := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simp [lineA, seq, show ¬ (2 * n + 2 < n) by omega]
      · simp [xInt, lineA, lineB, lineC, sval, show ¬ (2 * n + 2 < n) by omega,
          show ¬ (2 * n + 2 < 2 * n + 2) by omega, show ¬ (2 * n + 2 < 2 * n) by omega,
          show ¬ (2 * n + 2 = 2 * n) by omega, show ¬ (2 * n + 2 = 2 * n + 1) by omega]
    have hX_hi_mem : 2 * n + 3 ∈ Xlines ∧ xInt (2 * n + 3) z.im = (coordBound v : ℝ) + 1 := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simp [lineA, seq, show ¬ (2 * n + 3 < n) by omega, show ¬ (2 * n + 3 = 2 * n + 2) by omega]
      · simp [xInt, lineA, lineB, lineC, sval, show ¬ (2 * n + 3 < n) by omega,
          show ¬ (2 * n + 3 < 2 * n + 2) by omega, show ¬ (2 * n + 3 < 2 * n) by omega,
          show ¬ (2 * n + 3 = 2 * n) by omega, show ¬ (2 * n + 3 = 2 * n + 1) by omega,
          show ¬ (2 * n + 3 = 2 * n + 2) by omega]
    let Xlo := Xlines.filter fun j => xInt j z.im < z.re
    let Xhi := Xlines.filter fun j => z.re < xInt j z.im
    have hXlo_ne : Xlo.Nonempty := ⟨2 * n + 2,
      Finset.mem_filter.mpr ⟨hX_lo_mem.1, by rw [hX_lo_mem.2]; exact hz_in.2.1⟩⟩
    have hXhi_ne : Xhi.Nonempty := ⟨2 * n + 3,
      Finset.mem_filter.mpr ⟨hX_hi_mem.1, by rw [hX_hi_mem.2]; exact hz_in.2.2.1⟩⟩
    obtain ⟨j5, hj5, hj5_max⟩ := Finset.exists_max_image Xlo (fun j => xInt j ym) hXlo_ne
    obtain ⟨j6, hj6, hj6_min⟩ := Finset.exists_min_image Xhi (fun j => xInt j ym) hXhi_ne
    have hj5_X := (Finset.mem_filter.mp hj5).1
    have hj6_X := (Finset.mem_filter.mp hj6).1
    have hlt56 : xInt j5 ym < xInt j6 ym :=
      horder_pres j5 hj5_X j6 hj6_X ((Finset.mem_filter.mp hj5).2.trans (Finset.mem_filter.mp hj6).2)
    -- Encode `(p1.1, p1.2, p2.1, p2.2, j5, j6)` into `idx < M^6`.
    have hp1a : p1.1 < M := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1_mem).1).1
    have hp1b : p1.2 < M := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1_mem).1).2
    have hp2a : p2.1 < M := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2_mem).1).1
    have hp2b : p2.2 < M := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2_mem).1).2
    have hj5_lt : j5 < M := Finset.mem_range.mp (Finset.mem_filter.mp hj5_X).1
    have hj6_lt : j6 < M := Finset.mem_range.mp (Finset.mem_filter.mp hj6_X).1
    let idx : ℕ := p1.1 + M * (p1.2 + M * (p2.1 + M * (p2.2 + M * (j5 + M * j6))))
    obtain ⟨hidx_lt, hunpack⟩ := pack6_lt_and_unpack hp1a hp1b hp2a hp2b hj5_lt hj6_lt
    have hvalid : testPtValid v idx := by
      unfold testPtValid
      rw [hunpack]
      exact ⟨(Finset.mem_filter.mp hp1_mem).2, (Finset.mem_filter.mp hp2_mem).2,
        (Finset.mem_filter.mp hj5_X).2, (Finset.mem_filter.mp hj6_X).2⟩
    -- Identify `testPtComplex v idx` with `((xInt j5 ym + xInt j6 ym) / 2, ym)`.
    let xm : ℝ := (xInt j5 ym + xInt j6 ym) / 2
    have hpt_eq : testPtComplex v idx = (xm : ℂ) + (ym : ℂ) * Complex.I :=
      testPtComplex_eq_mid v idx p1.1 p1.2 p2.1 p2.2 j5 j6 hunpack
        (Finset.mem_filter.mp hp1_mem).2 (Finset.mem_filter.mp hp2_mem).2
        (Finset.mem_filter.mp hj5_X).2 (Finset.mem_filter.mp hj6_X).2
    -- Show every nontrivial line `j < 2*n` has the same strict sign at `(xm, ym)` as at `z`.
    have hmem_cell : testPtComplex v idx ∈ OpenCell v σ := by
      rw [hpt_eq]
      refine midpoint_mem_openCell hz_in.1 hym_lo hym_hi hp1_lt hp2_gt hlt56 rfl ?_ ?_
      · intro j hj hA0 hBne
        have hp_mem : (j, 2 * n + 2) ∈ Ypairs := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
          have hdet := interYDet_horiz v j hA0
          intro hs
          have h0 : sval (interYDet v j (2 * n + 2)) = 0 := (seq_iff _ _).mp hs
          omega
        have hy_root : yVal (j, 2 * n + 2) = -(sval (lineC v j) : ℝ) / (sval (lineB v j) : ℝ) := by
          dsimp only [yVal]
          rw [interYDet_horiz v j hA0, interYNum_horiz v j hA0]
          push_cast
          rw [div_neg, neg_div]
        refine ⟨by rw [← hy_root]; exact hzim_not _ hp_mem, fun hlt => ?_, fun hgt => ?_⟩
        · rw [← hy_root] at hlt ⊢
          exact hp1_max _ (Finset.mem_filter.mpr ⟨hp_mem, hlt⟩)
        · rw [← hy_root] at hgt ⊢
          exact hp2_min _ (Finset.mem_filter.mpr ⟨hp_mem, hgt⟩)
      · intro j hj hA
        have hjX : j ∈ Xlines := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩
        exact ⟨fun hlt => hj5_max j (Finset.mem_filter.mpr ⟨hjX, hlt⟩),
          fun hgt => hj6_min j (Finset.mem_filter.mpr ⟨hjX, hgt⟩)⟩
    exact ⟨idx, hidx_lt, ptInOpenCell_of_mem v σ idx hvalid hmem_cell⟩

private def RegionEmptyV (v : Fin n → ℕ × ℕ) : Prop :=
  ∀ σ < 2 ^ (2 * n), ¬ isOddNonempty v σ

private instance (v : Fin n → ℕ × ℕ) : Decidable (RegionEmptyV v) := by
  unfold RegionEmptyV; infer_instance

private lemma primrecPred_regionEmptyV : PrimrecPred (RegionEmptyV (n := n)) :=
  primrecPred_forall_lt (Primrec.const (2 ^ (2 * n))) primrecRel_isOddNonempty.not

private lemma region_empty_iff (hn : 0 < n) (v : Fin n → ℕ × ℕ) :
    region (polyOf v) = ∅ ↔ RegionEmptyV v := by
  rw [region_eq_biUnion_closedCell hn v]
  constructor
  · intro hemp σ hσ hne
    obtain ⟨_, hodd, z0, hz0⟩ := (isOddNonempty_iff hn v σ).mp hne
    have hmem : z0 ∈ ⋃ τ ∈ {τ : ℕ | τ < 2 ^ (2 * n) ∧ oddSig v τ ∧ (OpenCell v τ).Nonempty},
        ClosedCell v τ :=
      Set.mem_biUnion ⟨hσ, hodd, ⟨z0, hz0⟩⟩ (openCell_subset_closedCell v σ hz0)
    rw [hemp] at hmem
    exact hmem
  · intro hno
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨σ, ⟨hσ, hodd, hne⟩, _⟩ := Set.mem_iUnion₂.mp hz
    exact hno σ hσ ((isOddNonempty_iff hn v σ).mpr ⟨hσ, hodd, hne⟩)

end RationalTestPoints

section GridRefutation

variable {n : ℕ}

/-- Witness that `ball (testPtComplex v idx) (1 / (2 * rden)) ⊆ OpenCell v σ`. -/
private def ballWitnessOk (v : Fin n → ℕ × ℕ) (σ idx rden : ℕ) : Prop :=
  σ < 2 ^ (2 * n) ∧ oddSig v σ ∧ idx < (2 * n + 4) ^ 6 ∧ 0 < rden ∧
  ptInOpenCell v σ idx ∧
  ∀ j < 2 * n, lineNonTriv v j →
    (sabs (lineA v j) + sabs (lineB v j)) * (testPtCoords v idx).1.2 * (testPtCoords v idx).2.2 <
      sabs (evalLineRatNum v j (testPtCoords v idx)) * rden

private instance (v : Fin n → ℕ × ℕ) (σ idx rden : ℕ) : Decidable (ballWitnessOk v σ idx rden) := by
  unfold ballWitnessOk; infer_instance

private lemma ballWitnessOk_subset (hn : 0 < n) (v : Fin n → ℕ × ℕ) {σ idx rden : ℕ}
    (hw : ballWitnessOk v σ idx rden) :
    Metric.ball (testPtComplex v idx) (1 / (2 * (rden : ℝ))) ⊆ interior (region (polyOf v)) := by
  obtain ⟨_, hodd, _, hrpos, hpt, hmargin⟩ := hw
  refine Subset.trans ?_ (openCell_subset_interior_region hn v σ hodd)
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨hxd, hyd⟩ := testPtCoords_den_pos v idx hpt.1
  have hden : 0 < ((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ) := by positivity
  have hmem0 := ptInOpenCell_mem v σ idx hpt
  intro j hj hnt
  have h0 := hmem0 j hj hnt
  have hdiff : |evalLine v j z - evalLine v j (testPtComplex v idx)| ≤
      ((sabs (lineA v j) : ℝ) + (sabs (lineB v j) : ℝ)) * (2 * ‖z - testPtComplex v idx‖) := by
    have heq : evalLine v j z - evalLine v j (testPtComplex v idx) =
        (sval (lineA v j) : ℝ) * (z - testPtComplex v idx).re +
        (sval (lineB v j) : ℝ) * (z - testPtComplex v idx).im := by
      simp only [evalLine, Complex.sub_re, Complex.sub_im]; ring
    rw [heq]
    have hA : |(sval (lineA v j) : ℝ)| = (sabs (lineA v j) : ℝ) := by
      exact_mod_cast (sabs_eq (lineA v j)).symm
    have hB : |(sval (lineB v j) : ℝ)| = (sabs (lineB v j) : ℝ) := by
      exact_mod_cast (sabs_eq (lineB v j)).symm
    calc |(sval (lineA v j) : ℝ) * (z - testPtComplex v idx).re +
            (sval (lineB v j) : ℝ) * (z - testPtComplex v idx).im|
        ≤ |(sval (lineA v j) : ℝ) * (z - testPtComplex v idx).re| +
            |(sval (lineB v j) : ℝ) * (z - testPtComplex v idx).im| := abs_add_le _ _
      _ = (sabs (lineA v j) : ℝ) * |(z - testPtComplex v idx).re| +
            (sabs (lineB v j) : ℝ) * |(z - testPtComplex v idx).im| := by rw [abs_mul, abs_mul, hA, hB]
      _ ≤ (sabs (lineA v j) : ℝ) * ‖z - testPtComplex v idx‖ +
            (sabs (lineB v j) : ℝ) * ‖z - testPtComplex v idx‖ := by
          gcongr
          · exact Complex.abs_re_le_norm _
          · exact Complex.abs_im_le_norm _
      _ ≤ ((sabs (lineA v j) : ℝ) + (sabs (lineB v j) : ℝ)) * (2 * ‖z - testPtComplex v idx‖) := by
          nlinarith [norm_nonneg (z - testPtComplex v idx)]
  have hstrict : |evalLine v j z - evalLine v j (testPtComplex v idx)| <
      |evalLine v j (testPtComplex v idx)| := by
    have hmR : ((sabs (lineA v j) : ℝ) + (sabs (lineB v j) : ℝ)) *
        ((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ) <
        (sabs (evalLineRatNum v j (testPtCoords v idx)) : ℝ) * (rden : ℝ) := by
      exact_mod_cast hmargin j hj hnt
    have habs_ev : |evalLine v j (testPtComplex v idx)| =
        (sabs (evalLineRatNum v j (testPtCoords v idx)) : ℝ) /
          (((testPtCoords v idx).1.2 : ℝ) * ((testPtCoords v idx).2.2 : ℝ)) := by
      rw [evalLine_testPtComplex v idx hpt.1 j, abs_div, abs_of_pos hden]
      congr 1
      exact_mod_cast (sabs_eq (evalLineRatNum v j (testPtCoords v idx))).symm
    have h2n : 2 * ‖z - testPtComplex v idx‖ < 1 / (rden : ℝ) := by
      have : 0 < (rden : ℝ) := by exact_mod_cast hrpos
      rw [lt_div_iff₀ this]
      have hz' := (lt_div_iff₀ (by positivity : 0 < 2 * (rden : ℝ))).mp hz
      linarith
    have hstep : ((sabs (lineA v j) : ℝ) + (sabs (lineB v j) : ℝ)) * (1 / (rden : ℝ)) <
        |evalLine v j (testPtComplex v idx)| := by
      rw [habs_ev, mul_one_div, div_lt_div_iff₀ (by exact_mod_cast hrpos) hden]
      linarith
    have hnn : 0 ≤ (sabs (lineA v j) : ℝ) + (sabs (lineB v j) : ℝ) := by positivity
    rcases eq_or_lt_of_le hnn with h0' | hpos'
    · rw [← h0', zero_mul] at hdiff hstep
      exact hdiff.trans_lt hstep
    · exact hdiff.trans_lt ((mul_lt_mul_of_pos_left h2n hpos').trans hstep)
  cases hb : bitOn σ j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h0 ⊢
  · rw [abs_of_neg h0] at hstrict
    linarith [(abs_lt.mp hstrict).2]
  · rw [abs_of_pos h0] at hstrict
    linarith [(abs_lt.mp hstrict).1]

/-- Explicit upper bound `maxTiles` on the number of pairwise-interior-disjoint placements
intersecting `closedBall 0 k`, via integer grid pigeonhole. -/
private def transBound (v : Fin n → ℕ × ℕ) (k : ℕ) : ℕ := k + 2 * coordBound v + 1
private def wBound (v : Fin n → ℕ × ℕ) (k : ℕ) : ℕ := 3 * transBound v k + 2
private def maxTiles (v : Fin n → ℕ × ℕ) (k rden : ℕ) : ℕ :=
  (8 * (k + 4 * coordBound v + 2) * rden + 4) ^ 2

private lemma packing_card_le (hn : 0 < n) (v : Fin n → ℕ × ℕ) {k σ idx rden : ℕ}
    (hw : ballWitnessOk v σ idx rden)
    {G : Set (Circle × ℂ)} (hfin : G.Finite)
    (hdisj : G.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)))
    (hmeet : ∀ g ∈ G, (place (region (polyOf v)) g ∩ closedBall (0 : ℂ) (k : ℝ)).Nonempty) :
    hfin.toFinset.card ≤ maxTiles v k rden := by
  let r0 : ℝ := 1 / (2 * (rden : ℝ))
  have hrpos : 0 < (rden : ℝ) := by exact_mod_cast hw.2.2.2.1
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  let q0 : ℂ := testPtComplex v idx
  have hball : Metric.ball q0 r0 ⊆ interior (region (polyOf v)) := ballWitnessOk_subset hn v hw
  have hq0_mem : q0 ∈ region (polyOf v) := interior_subset (hball (Metric.mem_ball_self hr0))
  have hq0_norm : ‖q0‖ ≤ 2 * (coordBound v : ℝ) := region_norm_le hn v hq0_mem
  let center (g : Circle × ℂ) : ℂ := (g.1 : ℂ) * q0 + g.2
  -- For any `g ∈ G`, `ball (center g) r0 ⊆ interior (place (region p) g)`.
  have hball_g : ∀ g : Circle × ℂ,
      Metric.ball (center g) r0 ⊆ interior (place (region (polyOf v)) g) := by
    intro g
    refine interior_maximal ?_ Metric.isOpen_ball
    intro w hw'
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    let x : ℂ := (g.1 : ℂ)⁻¹ * (w - g.2)
    have hx_dist : ‖x - q0‖ < r0 := by
      have h1 : x - q0 = (g.1 : ℂ)⁻¹ * (w - center g) := by
        dsimp [x, center]
        have hu : (g.1 : ℂ) ≠ 0 := by intro hz; have := Circle.norm_coe g.1; rw [hz, norm_zero] at this; norm_num at this
        field_simp [hu]; ring
      rw [h1, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
      exact hw'
    have hx_mem : x ∈ region (polyOf v) := interior_subset (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
    refine ⟨x, hx_mem, ?_⟩
    dsimp [x]
    have hu : (g.1 : ℂ) ≠ 0 := by intro hz; have := Circle.norm_coe g.1; rw [hz, norm_zero] at this; norm_num at this
    rw [mul_inv_cancel_left₀ hu, sub_add_cancel]
  -- Centers of distinct `g1, g2 ∈ G` are at distance `≥ 2 * r0` (actually `≥ r0`).
  have hsep : ∀ g1 ∈ G, ∀ g2 ∈ G, g1 ≠ g2 → r0 ≤ ‖center g1 - center g2‖ := by
    intro g1 hg1 g2 hg2 hne
    by_contra hlt
    push Not at hlt
    have hmem1 : center g1 ∈ interior (place (region (polyOf v)) g1) :=
      hball_g g1 (Metric.mem_ball_self hr0)
    have hmem2 : center g1 ∈ interior (place (region (polyOf v)) g2) :=
      hball_g g2 (by rwa [Metric.mem_ball, dist_eq_norm])
    exact Set.disjoint_left.mp (hdisj hg1 hg2 hne) hmem1 hmem2
  -- Bound `‖center g‖` for `g ∈ G`.
  let R : ℕ := k + 4 * coordBound v + 2
  have hbound : ∀ g ∈ G, ‖center g‖ ≤ (R : ℝ) := by
    intro g hg
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := hmeet g hg
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hxn := region_norm_le hn v hx
    have hg2 : ‖g.2‖ ≤ (k : ℝ) + 2 * (coordBound v : ℝ) := by
      have h1 : g.2 = ((g.1 : ℂ) * x + g.2) - (g.1 : ℂ) * x := by ring
      calc ‖g.2‖ = ‖((g.1 : ℂ) * x + g.2) - (g.1 : ℂ) * x‖ := congrArg norm h1
        _ ≤ ‖(g.1 : ℂ) * x + g.2‖ + ‖(g.1 : ℂ) * x‖ := norm_sub_le _ _
        _ = ‖(g.1 : ℂ) * x + g.2‖ + ‖x‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
        _ ≤ (k : ℝ) + 2 * (coordBound v : ℝ) := add_le_add hz hxn
    calc ‖center g‖ ≤ ‖(g.1 : ℂ) * q0‖ + ‖g.2‖ := norm_add_le _ _
      _ = ‖q0‖ + ‖g.2‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
      _ ≤ (R : ℝ) := by dsimp [R]; push_cast; linarith
  -- Map each `g ∈ G` into a grid box of side `1 / (4 * rden) = r0 / 2`.
  let scale : ℝ := 4 * (rden : ℝ)
  let M_g : ℕ := 8 * R * rden + 4
  let boxMap (g : Circle × ℂ) : ℕ × ℕ :=
    (⌊((center g).re + (R : ℝ)) * scale⌋₊, ⌊((center g).im + (R : ℝ)) * scale⌋₊)
  have hmaps : Set.MapsTo boxMap (hfin.toFinset : Set (Circle × ℂ))
      ((Finset.range M_g ×ˢ Finset.range M_g : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro g hg
    have hg' : g ∈ G := hfin.mem_toFinset.mp hg
    have hcn := hbound g hg'
    have hre1 : (center g).re ≤ (R : ℝ) := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hcn)
    have him1 : (center g).im ≤ (R : ℝ) := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hcn)
    have hre_lt : ((center g).re + (R : ℝ)) * scale < (M_g : ℝ) := by
      dsimp [scale, M_g]; push_cast; nlinarith
    have him_lt : ((center g).im + (R : ℝ)) * scale < (M_g : ℝ) := by
      dsimp [scale, M_g]; push_cast; nlinarith
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, boxMap]
    exact ⟨Nat.floor_lt' (by dsimp [M_g]; omega) |>.mpr hre_lt,
      Nat.floor_lt' (by dsimp [M_g]; omega) |>.mpr him_lt⟩
  have hinj : Set.InjOn boxMap (hfin.toFinset : Set (Circle × ℂ)) := by
    intro g1 hg1 g2 hg2 heq
    by_contra hne
    have h1 := hbound g1 (hfin.mem_toFinset.mp hg1)
    have h2 := hbound g2 (hfin.mem_toFinset.mp hg2)
    have hnn1 : 0 ≤ ((center g1).re + (R : ℝ)) * scale := by
      have : -(R : ℝ) ≤ (center g1).re := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h1)
      dsimp [scale]; nlinarith
    have hnn2 : 0 ≤ ((center g2).re + (R : ℝ)) * scale := by
      have : -(R : ℝ) ≤ (center g2).re := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h2)
      dsimp [scale]; nlinarith
    have hnn3 : 0 ≤ ((center g1).im + (R : ℝ)) * scale := by
      have : -(R : ℝ) ≤ (center g1).im := neg_le_of_abs_le ((Complex.abs_im_le_norm _).trans h1)
      dsimp [scale]; nlinarith
    have hnn4 : 0 ≤ ((center g2).im + (R : ℝ)) * scale := by
      have : -(R : ℝ) ≤ (center g2).im := neg_le_of_abs_le ((Complex.abs_im_le_norm _).trans h2)
      dsimp [scale]; nlinarith
    have hre_eq : ⌊((center g1).re + (R : ℝ)) * scale⌋₊ = ⌊((center g2).re + (R : ℝ)) * scale⌋₊ :=
      congrArg Prod.fst heq
    have him_eq : ⌊((center g1).im + (R : ℝ)) * scale⌋₊ = ⌊((center g2).im + (R : ℝ)) * scale⌋₊ :=
      congrArg Prod.snd heq
    have hre_diff : |(center g1 - center g2).re| < 1 / scale := by
      have hs : 0 < scale := by dsimp [scale]; positivity
      have ha1 := Nat.floor_le hnn1; have ha2 := Nat.lt_floor_add_one (((center g1).re + (R : ℝ)) * scale)
      have hb1 := Nat.floor_le hnn2; have hb2 := Nat.lt_floor_add_one (((center g2).re + (R : ℝ)) * scale)
      rw [hre_eq] at ha1 ha2
      rw [abs_lt, Complex.sub_re]
      constructor
      · rw [← neg_div, div_lt_iff₀ hs]; linarith
      · rw [lt_div_iff₀ hs]; linarith
    have him_diff : |(center g1 - center g2).im| < 1 / scale := by
      have hs : 0 < scale := by dsimp [scale]; positivity
      have ha1 := Nat.floor_le hnn3; have ha2 := Nat.lt_floor_add_one (((center g1).im + (R : ℝ)) * scale)
      have hb1 := Nat.floor_le hnn4; have hb2 := Nat.lt_floor_add_one (((center g2).im + (R : ℝ)) * scale)
      rw [him_eq] at ha1 ha2
      rw [abs_lt, Complex.sub_im]
      constructor
      · rw [← neg_div, div_lt_iff₀ hs]; linarith
      · rw [lt_div_iff₀ hs]; linarith
    have hnorm : ‖center g1 - center g2‖ < r0 := by
      calc ‖center g1 - center g2‖
          ≤ |(center g1 - center g2).re| + |(center g1 - center g2).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ < 1 / scale + 1 / scale := add_lt_add hre_diff him_diff
        _ = r0 := by dsimp [scale, r0]; field_simp [hrpos.ne']; ring
    exact (hsep g1 (hfin.mem_toFinset.mp hg1) g2 (hfin.mem_toFinset.mp hg2) hne).not_gt hnorm
  have hle := Finset.card_le_card_of_injOn boxMap hmaps hinj
  simpa [Finset.card_product, Finset.card_range, maxTiles, M_g, R, sq] using hle

/-- Single-box encoding in `Grid(m, R_t, D)`:
`ic, is < 2*D`, `ix, iy < 2*R_t*D`, packed into `0 .. cellBase - 1`. -/
private def cellBase (R_t D : ℕ) : ℕ := (2 * D) * (2 * D) * (2 * R_t * D) * (2 * R_t * D)

private def unpackBox (R_t D box : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let d1 := 2 * D
  let d2 := 2 * R_t * D
  let ic := box % d1
  let r1 := box / d1
  let is' := r1 % d1
  let r2 := r1 / d1
  let ix := r2 % d2
  let iy := (r2 / d2) % d2
  (ic, is', ix, iy)

private def getBox (R_t D code i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  unpackBox R_t D ((code / (cellBase R_t D) ^ i) % cellBase R_t D)

/-- Off-circle test on a single box `(ic, is, ix, iy)` of width `1/D`. -/
private def boxOffCircle (D ic is' : ℕ) : Prop :=
  let clo := if ic < D then D - (ic + 1) else ic - D
  let chi := if ic < D then D - ic else ic + 1 - D
  let slo := if is' < D then D - (is' + 1) else is' - D
  let shi := if is' < D then D - is' else is' + 1 - D
  chi * chi + shi * shi < D * D ∨ D * D < clo * clo + slo * slo

private instance (D ic is' : ℕ) : Decidable (boxOffCircle D ic is') := by
  unfold boxOffCircle; infer_instance

/-- Integer numerator of `evalLine v a ((g^0)⁻¹(w))` multiplied by `D^2 * S`, where
`g^0 = ((-D+ic)/D, (-D+is)/D, (-R_t*D+ix)/D, (-R_t*D+iy)/D)` and `w = (wx_num/S, wy_num/S)`. -/
private def boxLineEvalNum (v : Fin n → ℕ × ℕ) (a R_t D S : ℕ)
    (box : ℕ × ℕ × ℕ × ℕ) (wx wy : SInt) : SInt :=
  let cnum : SInt := (box.1, D)
  let snum : SInt := (box.2.1, D)
  let txnum : SInt := (box.2.2.1, R_t * D)
  let tynum : SInt := (box.2.2.2, R_t * D)
  let dx := ssub (smul (sOfNat D) wx) (smul (sOfNat S) txnum)
  let dy := ssub (smul (sOfNat D) wy) (smul (sOfNat S) tynum)
  let rx := sadd (smul cnum dx) (smul snum dy)
  let ry := ssub (smul cnum dy) (smul snum dx)
  sadd (sadd (smul (lineA v a) rx) (smul (lineB v a) ry))
    (smul (lineC v a) (sOfNat (D * D * S)))

private def boxLineErr (v : Fin n → ℕ × ℕ) (a R_w D S : ℕ) : ℕ :=
  (sabs (lineA v a) + sabs (lineB v a)) * (4 * R_w + 2) * D * S

/-- Certifies `g⁻¹(w) ∈ OpenCell v σ` for all `g` in `box`. -/
private def boxInsideCell (v : Fin n → ℕ × ℕ) (k D S : ℕ) (box : ℕ × ℕ × ℕ × ℕ)
    (wx wy : SInt) (σ : ℕ) : Prop :=
  let R_t := transBound v k
  let R_w := wBound v k
  ∀ a < 2 * n, lineNonTriv v a →
    let ev := boxLineEvalNum v a R_t D S box wx wy
    let err := boxLineErr v a R_w D S
    if bitOn σ a then slt (err, 0) ev else slt ev (0, err)

private instance (v : Fin n → ℕ × ℕ) (k D S : ℕ) (box : ℕ × ℕ × ℕ × ℕ)
    (wx wy : SInt) (σ : ℕ) : Decidable (boxInsideCell v k D S box wx wy σ) := by
  unfold boxInsideCell; infer_instance

/-- Certifies `g⁻¹(z) ∉ ClosedCell v σ` for all `g` in `box`. -/
private def boxOutsideCell (v : Fin n → ℕ × ℕ) (k D S : ℕ) (box : ℕ × ℕ × ℕ × ℕ)
    (zx zy : SInt) (σ : ℕ) : Prop :=
  let R_t := transBound v k
  let R_w := wBound v k
  ∃ a < 2 * n, lineNonTriv v a ∧
    let ev := boxLineEvalNum v a R_t D S box zx zy
    let err := boxLineErr v a R_w D S
    if bitOn σ a then slt ev (0, err) else slt (err, 0) ev

private instance (v : Fin n → ℕ × ℕ) (k D S : ℕ) (box : ℕ × ℕ × ℕ × ℕ)
    (zx zy : SInt) (σ : ℕ) : Decidable (boxOutsideCell v k D S box zx zy σ) := by
  unfold boxOutsideCell; infer_instance

/-- Full grid-cell refutation predicate for an `m`-tuple encoded as `code`. -/
private def isBadCell (v : Fin n → ℕ × ℕ) (k D S m code : ℕ) : Prop :=
  let R_t := transBound v k
  let R_w := wBound v k
  (∃ i < m, let b := getBox R_t D code i; boxOffCircle D b.1 b.2.1) ∨
  (∃ i < m, ∃ j < m, i < j ∧
    ∃ wx < 2 * S * R_w + 1, ∃ wy < 2 * S * R_w + 1,
      let wxs : SInt := (wx, S * R_w)
      let wys : SInt := (wy, S * R_w)
      ∃ σ1 < 2 ^ (2 * n), isOddNonempty v σ1 ∧
        boxInsideCell v k D S (getBox R_t D code i) wxs wys σ1 ∧
      ∃ σ2 < 2 ^ (2 * n), isOddNonempty v σ2 ∧
        boxInsideCell v k D S (getBox R_t D code j) wxs wys σ2) ∨
  (∃ zx < 2 * S * k + 1, ∃ zy < 2 * S * k + 1,
    let zxs : SInt := (zx, S * k)
    let zys : SInt := (zy, S * k)
    sabs zxs * sabs zxs + sabs zys * sabs zys ≤ (S * k) * (S * k) ∧
    ∀ i < m, ∀ σ < 2 ^ (2 * n), isOddNonempty v σ →
      boxOutsideCell v k D S (getBox R_t D code i) zxs zys σ)

private instance (v : Fin n → ℕ × ℕ) (k D S m code : ℕ) : Decidable (isBadCell v k D S m code) := by
  unfold isBadCell; infer_instance

/-- Certificate predicate: either collinear, empty region, or a finite grid refutation for some `k`. -/
private abbrev Cert := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def RefutationCert (v : Fin n → ℕ × ℕ) (c : Cert) : Prop :=
  IsCollinearV v ∨ RegionEmptyV v ∨
  let k := c.1
  let D := c.2.1
  let S := c.2.2.1
  let σ0 := c.2.2.2.1
  let idx0 := c.2.2.2.2.1
  let rden := c.2.2.2.2.2
  0 < D ∧ 0 < S ∧ ballWitnessOk v σ0 idx0 rden ∧
  ∀ m < maxTiles v k rden + 1,
    ∀ code < (cellBase (transBound v k) D) ^ m, isBadCell v k D S m code

private instance (v : Fin n → ℕ × ℕ) (c : Cert) : Decidable (RefutationCert v c) := by
  unfold RefutationCert; infer_instance

/-- Exact geometric meaning of membership of `g : Circle × ℂ` in a grid box. -/
private def inBox (R_t D : ℕ) (box : ℕ × ℕ × ℕ × ℕ) (u t : ℂ) : Prop :=
  (-1 : ℝ) + (box.1 : ℝ) / D ≤ u.re ∧ u.re ≤ (-1 : ℝ) + ((box.1 : ℝ) + 1) / D ∧
  (-1 : ℝ) + (box.2.1 : ℝ) / D ≤ u.im ∧ u.im ≤ (-1 : ℝ) + ((box.2.1 : ℝ) + 1) / D ∧
  (-(R_t : ℝ)) + (box.2.2.1 : ℝ) / D ≤ t.re ∧ t.re ≤ (-(R_t : ℝ)) + ((box.2.2.1 : ℝ) + 1) / D ∧
  (-(R_t : ℝ)) + (box.2.2.2 : ℝ) / D ≤ t.im ∧ t.im ≤ (-(R_t : ℝ)) + ((box.2.2.2 : ℝ) + 1) / D

private lemma not_boxOffCircle_of_unit {R_t D : ℕ} (hD : 0 < D) {box : ℕ × ℕ × ℕ × ℕ}
    {u t : ℂ} (hunit : u.re ^ 2 + u.im ^ 2 = 1) (hb : inBox R_t D box u t) :
    ¬ boxOffCircle D box.1 box.2.1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hcoord (idx : ℕ) (x : ℝ)
      (hlo : (-1 : ℝ) + (idx : ℝ) / D ≤ x) (hhi : x ≤ (-1 : ℝ) + ((idx : ℝ) + 1) / D) :
      ((if idx < D then D - (idx + 1) else idx - D : ℕ) : ℝ) / D ≤ |x| ∧
      |x| ≤ ((if idx < D then D - idx else idx + 1 - D : ℕ) : ℝ) / D := by
    by_cases hlt : idx < D
    · simp only [if_pos hlt]
      have hle1 : idx + 1 ≤ D := hlt
      have hle2 : idx ≤ D := by omega
      rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_one]
      have hx0 : x ≤ 0 := by
        have : ((idx : ℝ) + 1) / D ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hle1)
        linarith
      rw [abs_of_nonpos hx0]
      constructor <;> rw [sub_div, div_self hDr.ne'] <;> linarith
    · simp only [if_neg hlt]
      have hge : D ≤ idx := by omega
      have hge1 : D ≤ idx + 1 := by omega
      rw [Nat.cast_sub hge, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
      have hx0 : 0 ≤ x := by
        have : (1 : ℝ) ≤ (idx : ℝ) / D := (one_le_div hDr).mpr (by exact_mod_cast hge)
        linarith
      rw [abs_of_nonneg hx0]
      constructor <;> rw [sub_div, div_self hDr.ne'] <;> linarith
  obtain ⟨hcl, hch⟩ := hcoord box.1 u.re hb.1 hb.2.1
  obtain ⟨hsl, hsh⟩ := hcoord box.2.1 u.im hb.2.2.1 hb.2.2.2.1
  set clo := if box.1 < D then D - (box.1 + 1) else box.1 - D
  set chi := if box.1 < D then D - box.1 else box.1 + 1 - D
  set slo := if box.2.1 < D then D - (box.2.1 + 1) else box.2.1 - D
  set shi := if box.2.1 < D then D - box.2.1 else box.2.1 + 1 - D
  have h1 : (clo : ℝ) ^ 2 + (slo : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have hcl' : (clo : ℝ) ≤ |u.re| * D := (div_le_iff₀ hDr).mp hcl
    have hsl' : (slo : ℝ) ≤ |u.im| * D := (div_le_iff₀ hDr).mp hsl
    have hsq1 : (clo : ℝ) ^ 2 ≤ (|u.re| * D) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) clo]
    have hsq2 : (slo : ℝ) ^ 2 ≤ (|u.im| * D) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) slo]
    calc (clo : ℝ) ^ 2 + (slo : ℝ) ^ 2
        ≤ (|u.re| * D) ^ 2 + (|u.im| * D) ^ 2 := add_le_add hsq1 hsq2
      _ = (u.re ^ 2 + u.im ^ 2) * (D : ℝ) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      _ = (D : ℝ) ^ 2 := by rw [hunit, one_mul]
  have h2 : (D : ℝ) ^ 2 ≤ (chi : ℝ) ^ 2 + (shi : ℝ) ^ 2 := by
    have hch' : |u.re| * D ≤ (chi : ℝ) := (le_div_iff₀ hDr).mp hch
    have hsh' : |u.im| * D ≤ (shi : ℝ) := (le_div_iff₀ hDr).mp hsh
    have hsq1 : (|u.re| * D) ^ 2 ≤ (chi : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hDr.le) hch' 2
    have hsq2 : (|u.im| * D) ^ 2 ≤ (shi : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hDr.le) hsh' 2
    calc (D : ℝ) ^ 2 = (u.re ^ 2 + u.im ^ 2) * (D : ℝ) ^ 2 := by rw [hunit, one_mul]
      _ = (|u.re| * D) ^ 2 + (|u.im| * D) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      _ ≤ (chi : ℝ) ^ 2 + (shi : ℝ) ^ 2 := add_le_add hsq1 hsq2
  rintro (hbad | hbad)
  · have hbadR : (chi : ℝ) ^ 2 + (shi : ℝ) ^ 2 < (D : ℝ) ^ 2 := by
      have : (chi * chi + shi * shi : ℝ) < (D * D : ℝ) := by exact_mod_cast hbad
      linarith [sq (chi : ℝ), sq (shi : ℝ), sq (D : ℝ)]
    linarith
  · have hbadR : (D : ℝ) ^ 2 < (clo : ℝ) ^ 2 + (slo : ℝ) ^ 2 := by
      have : (D * D : ℝ) < (clo * clo + slo * slo : ℝ) := by exact_mod_cast hbad
      linarith [sq (clo : ℝ), sq (slo : ℝ), sq (D : ℝ)]
    linarith

/-- Core Lipschitz bound: `evalLine v a ((u, t)⁻¹(w))` vs its box-corner rational evaluation. -/
private lemma evalLine_inBox_diff {v : Fin n → ℕ × ℕ} {k D S a : ℕ}
    (hD : 0 < D) (hS : 0 < S) {box : ℕ × ℕ × ℕ × ℕ}
    (hbox : box.1 < 2 * D ∧ box.2.1 < 2 * D ∧
      box.2.2.1 < 2 * transBound v k * D ∧ box.2.2.2 < 2 * transBound v k * D)
    {u t : ℂ} (hb : inBox (transBound v k) D box u t)
    {wx wy : SInt} (hw : |(sval wx : ℝ) / S| ≤ wBound v k ∧ |(sval wy : ℝ) / S| ≤ wBound v k) :
    let w : ℂ := (((sval wx : ℝ) / S : ℝ) : ℂ) + (((sval wy : ℝ) / S : ℝ) : ℂ) * Complex.I
    let invw : ℂ := starRingEnd ℂ u * (w - t)
    |evalLine v a invw -
      (sval (boxLineEvalNum v a (transBound v k) D S box wx wy) : ℝ) / ((D : ℝ) ^ 2 * S)| ≤
      (boxLineErr v a (wBound v k) D S : ℝ) / ((D : ℝ) ^ 2 * S) := by
  intro w invw
  set R_t := transBound v k
  set R_w := wBound v k
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  let c0 : ℝ := (-1 : ℝ) + (box.1 : ℝ) / D
  let s0 : ℝ := (-1 : ℝ) + (box.2.1 : ℝ) / D
  let tx0 : ℝ := -(R_t : ℝ) + (box.2.2.1 : ℝ) / D
  let ty0 : ℝ := -(R_t : ℝ) + (box.2.2.2 : ℝ) / D
  let u0 : ℂ := (c0 : ℂ) + (s0 : ℂ) * Complex.I
  let t0 : ℂ := (tx0 : ℂ) + (ty0 : ℂ) * Complex.I
  let invw0 : ℂ := starRingEnd ℂ u0 * (w - t0)
  have hcorner : evalLine v a invw0 =
      (sval (boxLineEvalNum v a R_t D S box wx wy) : ℝ) / ((D : ℝ) ^ 2 * S) := by
    have hre0 : invw0.re = c0 * ((sval wx : ℝ) / S - tx0) + s0 * ((sval wy : ℝ) / S - ty0) := by
      simp only [invw0, u0, w, t0, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him0 : invw0.im = c0 * ((sval wy : ℝ) / S - ty0) - s0 * ((sval wx : ℝ) / S - tx0) := by
      simp only [invw0, u0, w, t0, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [evalLine, hre0, him0]
    simp only [boxLineEvalNum, sval_add, sval_sub, sval_mul, sval_ofNat]
    simp only [sval]
    push_cast
    dsimp [c0, s0, tx0, ty0]
    field_simp [hDr.ne', hSr.ne']
    ring
  rw [← hcorner]
  have hc0_abs : |c0| ≤ 1 := by
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ (box.1 : ℝ) / D := by positivity
    have h2 : (box.1 : ℝ) / D ≤ 2 := (div_le_iff₀ hDr).mpr (by exact_mod_cast hbox.1.le)
    dsimp [c0]; constructor <;> linarith
  have hs0_abs : |s0| ≤ 1 := by
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ (box.2.1 : ℝ) / D := by positivity
    have h2 : (box.2.1 : ℝ) / D ≤ 2 := (div_le_iff₀ hDr).mpr (by exact_mod_cast hbox.2.1.le)
    dsimp [s0]; constructor <;> linarith
  have ht_re_abs : |t.re| ≤ (R_t : ℝ) := by
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ (box.2.2.1 : ℝ) / D := by positivity
    have h2 : ((box.2.2.1 : ℝ) + 1) / D ≤ 2 * (R_t : ℝ) := by
      have hlt : box.2.2.1 + 1 ≤ 2 * R_t * D := hbox.2.2.1
      have hltR : ((box.2.2.1 + 1 : ℕ) : ℝ) ≤ ((2 * R_t * D : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      exact (div_le_iff₀ hDr).mpr (by linarith)
    constructor <;> linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have ht_im_abs : |t.im| ≤ (R_t : ℝ) := by
    rw [abs_le]
    have h1 : (0 : ℝ) ≤ (box.2.2.2 : ℝ) / D := by positivity
    have h2 : ((box.2.2.2 : ℝ) + 1) / D ≤ 2 * (R_t : ℝ) := by
      have hlt : box.2.2.2 + 1 ≤ 2 * R_t * D := hbox.2.2.2
      have hltR : ((box.2.2.2 + 1 : ℕ) : ℝ) ≤ ((2 * R_t * D : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hltR
      exact (div_le_iff₀ hDr).mpr (by linarith)
    constructor <;> linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  have hRt_le_Rw : (R_t : ℝ) ≤ (R_w : ℝ) := by
    dsimp [R_w, wBound, R_t]; push_cast; linarith
  have hdx_bound : |(sval wx : ℝ) / S - t.re| ≤ 2 * (R_w : ℝ) := by
    calc |(sval wx : ℝ) / S - t.re| ≤ |(sval wx : ℝ) / S| + |t.re| := abs_sub _ _
      _ ≤ (R_w : ℝ) + (R_t : ℝ) := add_le_add hw.1 ht_re_abs
      _ ≤ 2 * (R_w : ℝ) := by linarith
  have hdy_bound : |(sval wy : ℝ) / S - t.im| ≤ 2 * (R_w : ℝ) := by
    calc |(sval wy : ℝ) / S - t.im| ≤ |(sval wy : ℝ) / S| + |t.im| := abs_sub _ _
      _ ≤ (R_w : ℝ) + (R_t : ℝ) := add_le_add hw.2 ht_im_abs
      _ ≤ 2 * (R_w : ℝ) := by linarith
  have hcu : |u.re - c0| ≤ 1 / D := by
    rw [abs_le]; dsimp [c0]; constructor <;>
      linarith [hb.1, hb.2.1, add_div (box.1 : ℝ) 1 (D : ℝ)]
  have hsu : |u.im - s0| ≤ 1 / D := by
    rw [abs_le]; dsimp [s0]; constructor <;>
      linarith [hb.2.2.1, hb.2.2.2.1, add_div (box.2.1 : ℝ) 1 (D : ℝ)]
  have htx : |tx0 - t.re| ≤ 1 / D := by
    rw [abs_le]; dsimp [tx0]; constructor <;>
      linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1, add_div (box.2.2.1 : ℝ) 1 (D : ℝ)]
  have hty : |ty0 - t.im| ≤ 1 / D := by
    rw [abs_le]; dsimp [ty0]; constructor <;>
      linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, add_div (box.2.2.2 : ℝ) 1 (D : ℝ)]
  have hpair (a1 a0 b1 b0 : ℝ) (ha : |a1 - a0| ≤ 1 / D) (hb' : |b1| ≤ 2 * (R_w : ℝ))
      (ha0 : |a0| ≤ 1) (hd : |b1 - b0| ≤ 1 / D) :
      |a1 * b1 - a0 * b0| ≤ (2 * (R_w : ℝ) + 1) / D := by
    have hsplit : a1 * b1 - a0 * b0 = (a1 - a0) * b1 + a0 * (b1 - b0) := by ring
    rw [hsplit]
    calc |(a1 - a0) * b1 + a0 * (b1 - b0)|
        ≤ |(a1 - a0) * b1| + |a0 * (b1 - b0)| := abs_add_le _ _
      _ = |a1 - a0| * |b1| + |a0| * |b1 - b0| := by rw [abs_mul, abs_mul]
      _ ≤ (1 / D) * (2 * (R_w : ℝ)) + 1 * (1 / D) :=
          add_le_add (mul_le_mul ha hb' (abs_nonneg _) (by positivity))
            (mul_le_mul ha0 hd (abs_nonneg _) zero_le_one)
      _ = (2 * (R_w : ℝ) + 1) / D := by ring
  have hre_diff : |invw.re - invw0.re| ≤ (4 * (R_w : ℝ) + 2) / D := by
    have h1 : invw.re - invw0.re =
        (u.re * ((sval wx : ℝ) / S - t.re) - c0 * ((sval wx : ℝ) / S - tx0)) +
        (u.im * ((sval wy : ℝ) / S - t.im) - s0 * ((sval wy : ℝ) / S - ty0)) := by
      simp [invw, invw0, u0, w, t0]; ring
    rw [h1]
    have hp1 := hpair u.re c0 ((sval wx : ℝ) / S - t.re) ((sval wx : ℝ) / S - tx0)
      hcu hdx_bound hc0_abs (by rw [show ((sval wx : ℝ) / S - t.re) - ((sval wx : ℝ) / S - tx0) = tx0 - t.re by ring]; exact htx)
    have hp2 := hpair u.im s0 ((sval wy : ℝ) / S - t.im) ((sval wy : ℝ) / S - ty0)
      hsu hdy_bound hs0_abs (by rw [show ((sval wy : ℝ) / S - t.im) - ((sval wy : ℝ) / S - ty0) = ty0 - t.im by ring]; exact hty)
    exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have him_diff : |invw.im - invw0.im| ≤ (4 * (R_w : ℝ) + 2) / D := by
    have h1 : invw.im - invw0.im =
        (u.re * ((sval wy : ℝ) / S - t.im) - c0 * ((sval wy : ℝ) / S - ty0)) -
        (u.im * ((sval wx : ℝ) / S - t.re) - s0 * ((sval wx : ℝ) / S - tx0)) := by
      simp [invw, invw0, u0, w, t0]; ring
    rw [h1]
    have hp1 := hpair u.re c0 ((sval wy : ℝ) / S - t.im) ((sval wy : ℝ) / S - ty0)
      hcu hdy_bound hc0_abs (by rw [show ((sval wy : ℝ) / S - t.im) - ((sval wy : ℝ) / S - ty0) = ty0 - t.im by ring]; exact hty)
    have hp2 := hpair u.im s0 ((sval wx : ℝ) / S - t.re) ((sval wx : ℝ) / S - tx0)
      hsu hdx_bound hs0_abs (by rw [show ((sval wx : ℝ) / S - t.re) - ((sval wx : ℝ) / S - tx0) = tx0 - t.re by ring]; exact htx)
    exact (abs_sub _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have hA : |(sval (lineA v a) : ℝ)| = (sabs (lineA v a) : ℝ) := by
    exact_mod_cast (sabs_eq (lineA v a)).symm
  have hB : |(sval (lineB v a) : ℝ)| = (sabs (lineB v a) : ℝ) := by
    exact_mod_cast (sabs_eq (lineB v a)).symm
  have hlin : evalLine v a invw - evalLine v a invw0 =
      (sval (lineA v a) : ℝ) * (invw.re - invw0.re) +
      (sval (lineB v a) : ℝ) * (invw.im - invw0.im) := by
    simp only [evalLine]; ring
  rw [hlin]
  calc |(sval (lineA v a) : ℝ) * (invw.re - invw0.re) +
          (sval (lineB v a) : ℝ) * (invw.im - invw0.im)|
      ≤ |(sval (lineA v a) : ℝ) * (invw.re - invw0.re)| +
          |(sval (lineB v a) : ℝ) * (invw.im - invw0.im)| := abs_add_le _ _
    _ = (sabs (lineA v a) : ℝ) * |invw.re - invw0.re| +
          (sabs (lineB v a) : ℝ) * |invw.im - invw0.im| := by rw [abs_mul, abs_mul, hA, hB]
    _ ≤ (sabs (lineA v a) : ℝ) * ((4 * (R_w : ℝ) + 2) / D) +
          (sabs (lineB v a) : ℝ) * ((4 * (R_w : ℝ) + 2) / D) :=
        add_le_add (mul_le_mul_of_nonneg_left hre_diff (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left him_diff (Nat.cast_nonneg _))
    _ = (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) := by
        simp only [boxLineErr, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        field_simp [hDr.ne', hSr.ne']

private lemma boxInsideCell_sound {v : Fin n → ℕ × ℕ} {k D S σ : ℕ}
    (hD : 0 < D) (hS : 0 < S) {box : ℕ × ℕ × ℕ × ℕ}
    (hbox : box.1 < 2 * D ∧ box.2.1 < 2 * D ∧
      box.2.2.1 < 2 * transBound v k * D ∧ box.2.2.2 < 2 * transBound v k * D)
    {u t : ℂ} (hb : inBox (transBound v k) D box u t)
    {wx wy : SInt} (hw : |(sval wx : ℝ) / S| ≤ wBound v k ∧ |(sval wy : ℝ) / S| ≤ wBound v k)
    (hin : boxInsideCell v k D S box wx wy σ) :
    let w : ℂ := (((sval wx : ℝ) / S : ℝ) : ℂ) + (((sval wy : ℝ) / S : ℝ) : ℂ) * Complex.I
    starRingEnd ℂ u * (w - t) ∈ OpenCell v σ := by
  intro w a ha hnt
  have hdiff := evalLine_inBox_diff (a := a) hD hS hbox hb hw
  dsimp only at hdiff
  have hden : 0 < (D : ℝ) ^ 2 * S := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have : (0 : ℝ) < S := by exact_mod_cast hS
    positivity
  have hcond := hin a ha hnt
  dsimp only at hcond
  cases hbit : bitOn σ a <;> simp only [hbit, ↓reduceIte, Bool.false_eq_true] at hcond ⊢
  · have hlt : (sval (boxLineEvalNum v a (transBound v k) D S box wx wy) : ℝ) <
        -(boxLineErr v a (wBound v k) D S : ℝ) := by
      have h1 := (slt_iff _ _).mp hcond
      have h2 : sval (0, boxLineErr v a (wBound v k) D S) = -(boxLineErr v a (wBound v k) D S : ℤ) := by
        simp [sval]
      rw [h2] at h1
      exact_mod_cast h1
    have hdiv : (sval (boxLineEvalNum v a (transBound v k) D S box wx wy) : ℝ) / ((D : ℝ) ^ 2 * S) <
        -((boxLineErr v a (wBound v k) D S : ℝ) / ((D : ℝ) ^ 2 * S)) := by
      rw [← neg_div]; exact div_lt_div_of_pos_right hlt hden
    linarith [(abs_le.mp hdiff).2]
  · have hgt : (boxLineErr v a (wBound v k) D S : ℝ) <
        (sval (boxLineEvalNum v a (transBound v k) D S box wx wy) : ℝ) := by
      have h1 := (slt_iff _ _).mp hcond
      have h2 : sval (boxLineErr v a (wBound v k) D S, 0) = (boxLineErr v a (wBound v k) D S : ℤ) := by
        simp [sval]
      rw [h2] at h1
      exact_mod_cast h1
    have hdiv : (boxLineErr v a (wBound v k) D S : ℝ) / ((D : ℝ) ^ 2 * S) <
        (sval (boxLineEvalNum v a (transBound v k) D S box wx wy) : ℝ) / ((D : ℝ) ^ 2 * S) :=
      div_lt_div_of_pos_right hgt hden
    linarith [(abs_le.mp hdiff).1]

private lemma boxOutsideCell_sound {v : Fin n → ℕ × ℕ} {k D S σ : ℕ}
    (hD : 0 < D) (hS : 0 < S) {box : ℕ × ℕ × ℕ × ℕ}
    (hbox : box.1 < 2 * D ∧ box.2.1 < 2 * D ∧
      box.2.2.1 < 2 * transBound v k * D ∧ box.2.2.2 < 2 * transBound v k * D)
    {u t : ℂ} (hb : inBox (transBound v k) D box u t)
    {zx zy : SInt} (hz : |(sval zx : ℝ) / S| ≤ wBound v k ∧ |(sval zy : ℝ) / S| ≤ wBound v k)
    (hout : boxOutsideCell v k D S box zx zy σ) :
    let z : ℂ := (((sval zx : ℝ) / S : ℝ) : ℂ) + (((sval zy : ℝ) / S : ℝ) : ℂ) * Complex.I
    starRingEnd ℂ u * (z - t) ∉ ClosedCell v σ := by
  intro z hmem
  obtain ⟨a, ha, hnt, hcond⟩ := hout
  dsimp only at hcond
  have hdiff := evalLine_inBox_diff (a := a) hD hS hbox hb hz
  dsimp only at hdiff
  have hden : 0 < (D : ℝ) ^ 2 * S := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have : (0 : ℝ) < S := by exact_mod_cast hS
    positivity
  have hcl := hmem a ha hnt
  cases hbit : bitOn σ a <;> simp only [hbit, ↓reduceIte, Bool.false_eq_true] at hcond hcl
  · have hgt : (boxLineErr v a (wBound v k) D S : ℝ) <
        (sval (boxLineEvalNum v a (transBound v k) D S box zx zy) : ℝ) := by
      have h1 := (slt_iff _ _).mp hcond
      have h2 : sval (boxLineErr v a (wBound v k) D S, 0) = (boxLineErr v a (wBound v k) D S : ℤ) := by
        simp [sval]
      rw [h2] at h1
      exact_mod_cast h1
    have hdiv : (boxLineErr v a (wBound v k) D S : ℝ) / ((D : ℝ) ^ 2 * S) <
        (sval (boxLineEvalNum v a (transBound v k) D S box zx zy) : ℝ) / ((D : ℝ) ^ 2 * S) :=
      div_lt_div_of_pos_right hgt hden
    linarith [(abs_le.mp hdiff).1]
  · have hlt : (sval (boxLineEvalNum v a (transBound v k) D S box zx zy) : ℝ) <
        -(boxLineErr v a (wBound v k) D S : ℝ) := by
      have h1 := (slt_iff _ _).mp hcond
      have h2 : sval (0, boxLineErr v a (wBound v k) D S) = -(boxLineErr v a (wBound v k) D S : ℤ) := by
        simp [sval]
      rw [h2] at h1
      exact_mod_cast h1
    have hdiv : (sval (boxLineEvalNum v a (transBound v k) D S box zx zy) : ℝ) / ((D : ℝ) ^ 2 * S) <
        -((boxLineErr v a (wBound v k) D S : ℝ) / ((D : ℝ) ^ 2 * S)) := by
      rw [← neg_div]; exact div_lt_div_of_pos_right hlt hden
    linarith [(abs_le.mp hdiff).2]

/-- Soundness of `RefutationCert`. -/
private lemma refutationCert_sound (hn : 0 < n) (v : Fin n → ℕ × ℕ) (c : Cert)
    (hc : RefutationCert v c) :
    ¬ (¬ Collinear ℝ (Set.range (polyOf v).vertices) ∧
      ∀ k : ℕ, ∃ G : Set (Circle × ℂ), G.Finite ∧
        G.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)) ∧
        ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region (polyOf v)) g) := by
  rintro ⟨hnc, hall⟩
  rcases hc with hcol | hemp | ⟨hD, hS, hw, hgrid⟩
  · exact hnc ((collinear_iff_isCollinearV hn v).mpr hcol)
  · obtain ⟨G, -, -, hcov⟩ := hall 0
    have h0 := hcov 0 (by simp)
    rw [(region_empty_iff hn v).mpr hemp] at h0
    simp [place] at h0
  · set k := c.1
    set D := c.2.1
    set S := c.2.2.1
    set σ0 := c.2.2.2.1
    set idx0 := c.2.2.2.2.1
    set rden := c.2.2.2.2.2
    obtain ⟨G, hfin, hdisj, hcov⟩ := hall k
    let G' : Set (Circle × ℂ) :=
      {g ∈ G | (place (region (polyOf v)) g ∩ closedBall (0 : ℂ) (k : ℝ)).Nonempty}
    have hfin' : G'.Finite := hfin.subset fun _ h => h.1
    have hdisj' : G'.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)) :=
      hdisj.subset fun _ h => h.1
    have hcov' : ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G', place (region (polyOf v)) g := by
      intro z hz
      obtain ⟨g, hg, hzg⟩ := Set.mem_iUnion₂.mp (hcov z hz)
      exact Set.mem_biUnion ⟨hg, z, hzg, by simpa [Metric.mem_closedBall] using hz⟩ hzg
    have hm_le : hfin'.toFinset.card ≤ maxTiles v k rden :=
      packing_card_le hn v hw hfin' hdisj' (fun g hg => hg.2)
    set m := hfin'.toFinset.card
    let eG : Fin m ≃ hfin'.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let gseq (i : Fin m) : Circle × ℂ := (eG i).1
    have hg_mem (i : Fin m) : gseq i ∈ G' := hfin'.mem_toFinset.mp (eG i).2
    have hg_inj : Function.Injective gseq := fun i j hij => eG.injective (Subtype.ext hij)
    -- Map each `gseq i` into its grid box `(ic, is, ix, iy)`.
    set R_t := transBound v k
    have hRt_pos : 0 < R_t := by dsimp [R_t, transBound]; omega
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hgridIdx (x : ℝ) (R : ℕ) (hR : 0 < R) (hx : |x| ≤ (R : ℝ)) :
        ∃ q < 2 * R * D, -(R : ℝ) + (q : ℝ) / D ≤ x ∧ x ≤ -(R : ℝ) + ((q : ℝ) + 1) / D := by
      have hx0 : 0 ≤ (x + R) * D := by
        have := (abs_le.mp hx).1; nlinarith
      let q : ℕ := min (2 * R * D - 1) ⌊(x + R) * D⌋₊
      have hq_lt : q < 2 * R * D := by
        have hpos : 0 < 2 * R * D := by positivity
        exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hpos one_pos)
      refine ⟨q, hq_lt, ?_, ?_⟩
      · have hle : (q : ℝ) ≤ (x + R) * D :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx0)
        have := (div_le_iff₀ hDr).mpr hle
        linarith
      · by_cases hcap : ⌊(x + R) * D⌋₊ ≤ 2 * R * D - 1
        · have hqeq : q = ⌊(x + R) * D⌋₊ := min_eq_right hcap
          rw [hqeq]
          have hlt := Nat.lt_floor_add_one ((x + R) * D)
          have := (le_div_iff₀ hDr).mpr hlt.le
          linarith
        · have hqeq : q = 2 * R * D - 1 := min_eq_left (by omega)
          have hpos : 1 ≤ 2 * R * D := Nat.succ_le_of_lt (by positivity)
          rw [hqeq, Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
          have htop : ((2 * R * D : ℕ) : ℝ) / D = 2 * (R : ℝ) := by
            push_cast; field_simp [hDr.ne']
          rw [htop]
          linarith [(abs_le.mp hx).2]
    have hbox_ex (i : Fin m) :
        ∃ ic < 2 * D, ∃ is' < 2 * D, ∃ ix < 2 * R_t * D, ∃ iy < 2 * R_t * D,
          inBox R_t D (ic, is', ix, iy) (gseq i).1 (gseq i).2 := by
      have hu_norm : ‖((gseq i).1 : ℂ)‖ = 1 := Circle.norm_coe _
      have hu_re : |((gseq i).1 : ℂ).re| ≤ (1 : ℕ) := by
        simpa [hu_norm] using Complex.abs_re_le_norm ((gseq i).1 : ℂ)
      have hu_im : |((gseq i).1 : ℂ).im| ≤ (1 : ℕ) := by
        simpa [hu_norm] using Complex.abs_im_le_norm ((gseq i).1 : ℂ)
      have ht_norm : ‖(gseq i).2‖ ≤ (R_t : ℝ) := by
        obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := (hg_mem i).2
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hxn := region_norm_le hn v hx
        have h1 : (gseq i).2 = (((gseq i).1 : ℂ) * x + (gseq i).2) - ((gseq i).1 : ℂ) * x := by ring
        calc ‖(gseq i).2‖
            = ‖(((gseq i).1 : ℂ) * x + (gseq i).2) - ((gseq i).1 : ℂ) * x‖ := congrArg norm h1
          _ ≤ ‖((gseq i).1 : ℂ) * x + (gseq i).2‖ + ‖((gseq i).1 : ℂ) * x‖ := norm_sub_le _ _
          _ = ‖((gseq i).1 : ℂ) * x + (gseq i).2‖ + ‖x‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
          _ ≤ (R_t : ℝ) := by dsimp [R_t, transBound]; push_cast; linarith
      have ht_re : |(gseq i).2.re| ≤ (R_t : ℝ) := (Complex.abs_re_le_norm _).trans ht_norm
      have ht_im : |(gseq i).2.im| ≤ (R_t : ℝ) := (Complex.abs_im_le_norm _).trans ht_norm
      obtain ⟨ic, hic, hic1, hic2⟩ := hgridIdx ((gseq i).1 : ℂ).re 1 one_pos hu_re
      obtain ⟨is', his, his1, his2⟩ := hgridIdx ((gseq i).1 : ℂ).im 1 one_pos hu_im
      obtain ⟨ix, hix, hix1, hix2⟩ := hgridIdx (gseq i).2.re R_t hRt_pos ht_re
      obtain ⟨iy, hiy, hiy1, hiy2⟩ := hgridIdx (gseq i).2.im R_t hRt_pos ht_im
      refine ⟨ic, by simpa using hic, is', by simpa using his, ix, hix, iy, hiy, ?_⟩
      exact ⟨by simpa using hic1, by simpa using hic2, by simpa using his1, by simpa using his2,
        hix1, hix2, hiy1, hiy2⟩
    choose ic hic is' his ix hix iy hiy hinbox using hbox_ex
    let d1 := 2 * D
    let d2 := 2 * R_t * D
    let boxCode (i : Fin m) : ℕ := ic i + d1 * (is' i + d1 * (ix i + d2 * iy i))
    have hboxCode_lt (i : Fin m) : boxCode i < cellBase R_t D := by
      have hd1 : 0 < d1 := by dsimp [d1]; omega
      have hd2 : 0 < d2 := by dsimp [d2]; positivity
      have h1 : ix i + d2 * iy i < d2 * d2 :=
        calc ix i + d2 * iy i < d2 + d2 * iy i := Nat.add_lt_add_right (hix i) _
          _ = d2 * (iy i + 1) := by ring
          _ ≤ d2 * d2 := Nat.mul_le_mul_left d2 (hiy i)
      have h2 : is' i + d1 * (ix i + d2 * iy i) < d1 * (d2 * d2) :=
        calc is' i + d1 * (ix i + d2 * iy i) < d1 + d1 * (ix i + d2 * iy i) :=
              Nat.add_lt_add_right (his i) _
          _ = d1 * (ix i + d2 * iy i + 1) := by ring
          _ ≤ d1 * (d2 * d2) := Nat.mul_le_mul_left d1 h1
      have h3 : ic i + d1 * (is' i + d1 * (ix i + d2 * iy i)) < d1 * (d1 * (d2 * d2)) :=
        calc ic i + d1 * (is' i + d1 * (ix i + d2 * iy i))
              < d1 + d1 * (is' i + d1 * (ix i + d2 * iy i)) := Nat.add_lt_add_right (hic i) _
          _ = d1 * (is' i + d1 * (ix i + d2 * iy i) + 1) := by ring
          _ ≤ d1 * (d1 * (d2 * d2)) := Nat.mul_le_mul_left d1 h2
      have heq : cellBase R_t D = d1 * (d1 * (d2 * d2)) := by dsimp [cellBase, d1, d2]; ring
      rw [heq]; exact h3
    have hunpack_box (i : Fin m) : unpackBox R_t D (boxCode i) = (ic i, is' i, ix i, iy i) := by
      have hd1 : 0 < d1 := by dsimp [d1]; omega
      have hd2 : 0 < d2 := by dsimp [d2]; positivity
      simp only [unpackBox, boxCode]
      have s1 : (ic i + d1 * (is' i + d1 * (ix i + d2 * iy i))) % d1 = ic i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hic i)]
      have q1 : (ic i + d1 * (is' i + d1 * (ix i + d2 * iy i))) / d1 =
          is' i + d1 * (ix i + d2 * iy i) := by
        rw [Nat.add_mul_div_left _ _ hd1, Nat.div_eq_of_lt (hic i), zero_add]
      have s2 : (is' i + d1 * (ix i + d2 * iy i)) % d1 = is' i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (his i)]
      have q2 : (is' i + d1 * (ix i + d2 * iy i)) / d1 = ix i + d2 * iy i := by
        rw [Nat.add_mul_div_left _ _ hd1, Nat.div_eq_of_lt (his i), zero_add]
      have s3 : (ix i + d2 * iy i) % d2 = ix i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hix i)]
      have q3 : (ix i + d2 * iy i) / d2 = iy i := by
        rw [Nat.add_mul_div_left _ _ hd2, Nat.div_eq_of_lt (hix i), zero_add]
      dsimp only [d1, d2] at s1 q1 s2 q2 s3 q3 ⊢
      rw [s1, q1, s2, q2, s3, q3, Nat.mod_eq_of_lt (hiy i)]
    -- Pack all `m` box codes in base `B = cellBase R_t D`.
    let B := cellBase R_t D
    have hBpos : 0 < B := by dsimp [B, cellBase]; positivity
    let code : ℕ := ∑ i : Fin m, boxCode i * B ^ i.1
    have hcode_lt : code < B ^ m := by
      have haux : ∀ r (f : ℕ → ℕ), (∀ j < r, f j < B) → (∑ j ∈ Finset.range r, f j * B ^ j) < B ^ r := by
        intro r
        induction r with
        | zero => intro _ _; simp
        | succ r ih =>
          intro f hf
          rw [Finset.sum_range_succ, pow_succ]
          have h1 := ih f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
          have h2 := hf r (Nat.lt_succ_self r)
          have hpow : 0 < B ^ r := pow_pos hBpos r
          nlinarith
      have hsum_eq : code = ∑ j ∈ Finset.range m, (if h : j < m then boxCode ⟨j, h⟩ else 0) * B ^ j := by
        dsimp [code]
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hsum_eq]
      exact haux m _ fun j hj => by simpa [hj] using hboxCode_lt ⟨j, hj⟩
    have hgetBox (i : Fin m) : getBox R_t D code i.1 = (ic i, is' i, ix i, iy i) := by
      have hdigit : (code / B ^ i.1) % B = boxCode i := by
        have hsplit : code =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), boxCode j * B ^ j.1) +
            boxCode i * B ^ i.1 +
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 < j.1), boxCode j * B ^ j.1) := by
          dsimp [code]
          have huniv : (Finset.univ : Finset (Fin m)) =
              (Finset.univ.filter fun j : Fin m => j.1 < i.1) ∪
              ({i} ∪ Finset.univ.filter fun j : Fin m => i.1 < j.1) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            rcases lt_trichotomy j.1 i.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr h)
          have hd1 : Disjoint (Finset.univ.filter fun j : Fin m => j.1 < i.1)
              ({i} ∪ Finset.univ.filter fun j : Fin m => i.1 < j.1) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            have h1 := (Finset.mem_filter.mp hj1).2
            rcases Finset.mem_union.mp hj2 with h2 | h2
            · rw [Finset.mem_singleton.mp h2] at h1; exact lt_irrefl _ h1
            · exact lt_asymm h1 (Finset.mem_filter.mp h2).2
          have hd2 : Disjoint ({i} : Finset (Fin m))
              (Finset.univ.filter fun j : Fin m => i.1 < j.1) := by
            rw [Finset.disjoint_singleton_left]; simp
          conv_lhs => rw [huniv]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
        have hlow : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), boxCode j * B ^ j.1) < B ^ i.1 := by
          have haux : ∀ r (f : ℕ → ℕ), (∀ j < r, f j < B) → (∑ j ∈ Finset.range r, f j * B ^ j) < B ^ r := by
            intro r
            induction r with
            | zero => intro _ _; simp
            | succ r ih =>
              intro f hf
              rw [Finset.sum_range_succ, pow_succ]
              have h1 := ih f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
              have h2 := hf r (Nat.lt_succ_self r)
              have hpow : 0 < B ^ r := pow_pos hBpos r
              nlinarith
          have heq : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), boxCode j * B ^ j.1) =
              ∑ k ∈ Finset.range i.1, (if h : k < m then boxCode ⟨k, h⟩ else 0) * B ^ k := by
            refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              have hkm : k < m := (Finset.mem_range.mp hk).trans i.2
              exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
            · intro j _; simp [j.2]
          rw [heq]
          exact haux i.1 _ fun k hk => by simpa [hk.trans i.2, B] using hboxCode_lt ⟨k, hk.trans i.2⟩
        have hhigh : B ^ (i.1 + 1) ∣
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 < j.1), boxCode j * B ^ j.1 := by
          refine Finset.dvd_sum fun j hj => ?_
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (Finset.mem_filter.mp hj).2) _
        obtain ⟨q, hq⟩ := hhigh
        rw [hsplit, hq, pow_succ]
        have hre : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), boxCode j * B ^ j.1) +
            boxCode i * B ^ i.1 + B ^ i.1 * B * q =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), boxCode j * B ^ j.1) +
            B ^ i.1 * (boxCode i + B * q) := by ring
        rw [hre, Nat.add_mul_div_left _ _ (pow_pos hBpos i.1), Nat.div_eq_of_lt hlow, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hboxCode_lt i)]
      unfold getBox
      change unpackBox R_t D ((code / B ^ i.1) % B) = _
      rw [hdigit]
      exact hunpack_box i
    -- Apply the verified grid refutation at `(m, code)`.
    have hbad := hgrid m (Nat.lt_succ_of_le hm_le) code hcode_lt
    rcases hbad with ⟨i, hi, hoff⟩ | ⟨i, hi, j, hj, hij, wx, hwx, wy, hwy, σ1, hσ1, ho1, hin1,
        σ2, hσ2, ho2, hin2⟩ | ⟨zx, hzx, zy, hzy, hnorm_z, hall_out⟩
    · -- Off-circle contradicts `‖(gseq i).1‖ = 1`.
      rw [hgetBox ⟨i, hi⟩] at hoff
      have hunit : ((gseq ⟨i, hi⟩).1 : ℂ).re ^ 2 + ((gseq ⟨i, hi⟩).1 : ℂ).im ^ 2 = 1 := by
        have h1 : ‖((gseq ⟨i, hi⟩).1 : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe]; norm_num
        rw [Complex.sq_norm, Complex.normSq_apply] at h1
        linarith [sq ((gseq ⟨i, hi⟩).1 : ℂ).re, sq ((gseq ⟨i, hi⟩).1 : ℂ).im]
      exact not_boxOffCircle_of_unit hD hunit (hinbox ⟨i, hi⟩) hoff
    · -- Overlap contradicts `hdisj'`.
      let wxs : SInt := (wx, S * wBound v k)
      let wys : SInt := (wy, S * wBound v k)
      have hSr : (0 : ℝ) < S := by exact_mod_cast hS
      have hw_bnd : |(sval wxs : ℝ) / S| ≤ wBound v k ∧ |(sval wys : ℝ) / S| ≤ wBound v k := by
        constructor <;> rw [abs_le]
        · constructor
          · rw [le_div_iff₀ hSr]; simp only [wxs, sval]; push_cast
            linarith [Nat.cast_nonneg (α := ℝ) wx]
          · rw [div_le_iff₀ hSr]; simp only [wxs, sval]; push_cast
            have : (wx : ℝ) ≤ 2 * (S : ℝ) * (wBound v k : ℝ) := by
              have : wx ≤ 2 * S * wBound v k := by omega
              exact_mod_cast this
            linarith
        · constructor
          · rw [le_div_iff₀ hSr]; simp only [wys, sval]; push_cast
            linarith [Nat.cast_nonneg (α := ℝ) wy]
          · rw [div_le_iff₀ hSr]; simp only [wys, sval]; push_cast
            have : (wy : ℝ) ≤ 2 * (S : ℝ) * (wBound v k : ℝ) := by
              have : wy ≤ 2 * S * wBound v k := by omega
              exact_mod_cast this
            linarith
      rw [hgetBox ⟨i, hi⟩] at hin1
      rw [hgetBox ⟨j, hj⟩] at hin2
      have hm1 := boxInsideCell_sound hD hS ⟨hic _, his _, hix _, hiy _⟩ (hinbox ⟨i, hi⟩) hw_bnd hin1
      have hm2 := boxInsideCell_sound hD hS ⟨hic _, his _, hix _, hiy _⟩ (hinbox ⟨j, hj⟩) hw_bnd hin2
      let w : ℂ := (((sval wxs : ℝ) / S : ℝ) : ℂ) + (((sval wys : ℝ) / S : ℝ) : ℂ) * Complex.I
      have hmem_int (idx : Fin m) (σ : ℕ) (hodd : oddSig v σ)
          (hcell : starRingEnd ℂ ((gseq idx).1 : ℂ) * (w - (gseq idx).2) ∈ OpenCell v σ) :
          w ∈ interior (place (region (polyOf v)) (gseq idx)) := by
        have hhomeo : IsOpen ((fun z : ℂ => ((gseq idx).1 : ℂ) * z + (gseq idx).2) '' OpenCell v σ) := by
          have heq : ((fun z : ℂ => ((gseq idx).1 : ℂ) * z + (gseq idx).2) '' OpenCell v σ) =
              (fun y : ℂ => starRingEnd ℂ ((gseq idx).1 : ℂ) * (y - (gseq idx).2)) ⁻¹' OpenCell v σ := by
            ext y
            have hconj : starRingEnd ℂ ((gseq idx).1 : ℂ) * ((gseq idx).1 : ℂ) = 1 := by
              rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
              exact inv_mul_cancel₀ (by intro hz; have := Circle.norm_coe (gseq idx).1; rw [hz, norm_zero] at this; norm_num at this)
            have hconj2 : ((gseq idx).1 : ℂ) * starRingEnd ℂ ((gseq idx).1 : ℂ) = 1 := by
              rw [mul_comm]; exact hconj
            constructor
            · rintro ⟨z, hz, rfl⟩
              simpa [add_sub_cancel_right, ← mul_assoc, hconj] using hz
            · intro hy
              refine ⟨starRingEnd ℂ ((gseq idx).1 : ℂ) * (y - (gseq idx).2), hy, ?_⟩
              dsimp only
              rw [← mul_assoc, hconj2, one_mul, sub_add_cancel]
          rw [heq]
          exact (isOpen_openCell v σ).preimage (continuous_const.mul (continuous_id.sub continuous_const))
        have hsub : ((fun z : ℂ => ((gseq idx).1 : ℂ) * z + (gseq idx).2) '' OpenCell v σ) ⊆
            place (region (polyOf v)) (gseq idx) :=
          Set.image_mono ((openCell_subset_oddFill hn v σ hodd).trans subset_closure)
        refine interior_maximal hsub hhomeo ?_
        have hconj2 : ((gseq idx).1 : ℂ) * starRingEnd ℂ ((gseq idx).1 : ℂ) = 1 := by
          rw [mul_comm, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
          exact inv_mul_cancel₀ (by intro hz; have := Circle.norm_coe (gseq idx).1; rw [hz, norm_zero] at this; norm_num at this)
        refine ⟨starRingEnd ℂ ((gseq idx).1 : ℂ) * (w - (gseq idx).2), hcell, ?_⟩
        dsimp only
        rw [← mul_assoc, hconj2, one_mul, sub_add_cancel]
      have hw1 := hmem_int ⟨i, hi⟩ σ1 ho1.2.1 hm1
      have hw2 := hmem_int ⟨j, hj⟩ σ2 ho2.2.1 hm2
      have hne_g : gseq ⟨i, hi⟩ ≠ gseq ⟨j, hj⟩ := fun heq => by
        have := congrArg Fin.val (hg_inj heq); dsimp only at this; omega
      exact Set.disjoint_left.mp (hdisj' (hg_mem ⟨i, hi⟩) (hg_mem ⟨j, hj⟩) hne_g) hw1 hw2
    · -- Uncovered contradicts `hcov'`.
      let zxs : SInt := (zx, S * k)
      let zys : SInt := (zy, S * k)
      let z : ℂ := (((sval zxs : ℝ) / S : ℝ) : ℂ) + (((sval zys : ℝ) / S : ℝ) : ℂ) * Complex.I
      have hSr : (0 : ℝ) < S := by exact_mod_cast hS
      have hz_norm : ‖z‖ ≤ (k : ℝ) := by
        have hsq : ‖z‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hzre : z.re = (sval zxs : ℝ) / S := by simp [z]
          have hzim : z.im = (sval zys : ℝ) / S := by simp [z]
          rw [hzre, hzim]
          have hleR : ((sabs zxs : ℝ) ^ 2 + (sabs zys : ℝ) ^ 2) ≤ ((S : ℝ) * (k : ℝ)) ^ 2 := by
            have h1 : (sabs zxs * sabs zxs + sabs zys * sabs zys : ℝ) ≤ ((S * k) * (S * k) : ℝ) := by
              exact_mod_cast hnorm_z
            push_cast at h1
            linarith [sq (sabs zxs : ℝ), sq (sabs zys : ℝ), sq ((S : ℝ) * (k : ℝ))]
          have h1 : |(sval zxs : ℝ)| = (sabs zxs : ℝ) := by exact_mod_cast (sabs_eq zxs).symm
          have h2 : |(sval zys : ℝ)| = (sabs zys : ℝ) := by exact_mod_cast (sabs_eq zys).symm
          have hnum : (sval zxs : ℝ) ^ 2 + (sval zys : ℝ) ^ 2 ≤ ((S : ℝ) * (k : ℝ)) ^ 2 := by
            rwa [← sq_abs (sval zxs : ℝ), ← sq_abs (sval zys : ℝ), h1, h2]
          have hdiv : ((sval zxs : ℝ) ^ 2 + (sval zys : ℝ) ^ 2) / (S : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hSr)]
            linarith [mul_pow (S : ℝ) (k : ℝ) 2]
          linarith [show (sval zxs : ℝ) / S * ((sval zxs : ℝ) / S) +
              (sval zys : ℝ) / S * ((sval zys : ℝ) / S) =
              ((sval zxs : ℝ) ^ 2 + (sval zys : ℝ) ^ 2) / (S : ℝ) ^ 2 by ring]
        nlinarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) k]
      have hz_bnd : |(sval zxs : ℝ) / S| ≤ wBound v k ∧ |(sval zys : ℝ) / S| ≤ wBound v k := by
        have hk_le : (k : ℝ) ≤ wBound v k := by
          dsimp [wBound, transBound]; push_cast; linarith
        have hre : |(sval zxs : ℝ) / S| ≤ (k : ℝ) := by
          simpa [z] using (Complex.abs_re_le_norm z).trans hz_norm
        have him : |(sval zys : ℝ) / S| ≤ (k : ℝ) := by
          simpa [z] using (Complex.abs_im_le_norm z).trans hz_norm
        exact ⟨hre.trans hk_le, him.trans hk_le⟩
      obtain ⟨g, hg', hzg⟩ := Set.mem_iUnion₂.mp (hcov' z hz_norm)
      let i : Fin m := eG.symm ⟨g, hfin'.mem_toFinset.mpr hg'⟩
      have hgi : gseq i = g := by simp [gseq, i]
      rw [← hgi] at hzg
      obtain ⟨x, hx_reg, hgx⟩ := hzg
      rw [region_eq_biUnion_closedCell hn v] at hx_reg
      obtain ⟨σ, ⟨hσ_lt, hodd, hne⟩, hx_cl⟩ := Set.mem_iUnion₂.mp hx_reg
      have hσ_ok : isOddNonempty v σ := (isOddNonempty_iff hn v σ).mpr ⟨hσ_lt, hodd, hne⟩
      have hout := hall_out i.1 i.2 σ hσ_lt hσ_ok
      rw [hgetBox i] at hout
      have hnot := boxOutsideCell_sound hD hS ⟨hic i, his i, hix i, hiy i⟩ (hinbox i) hz_bnd hout
      have hx_eq : starRingEnd ℂ ((gseq i).1 : ℂ) * (z - (gseq i).2) = x := by
        rw [← hgx, add_sub_cancel_right, ← mul_assoc]
        have hconj : starRingEnd ℂ ((gseq i).1 : ℂ) * ((gseq i).1 : ℂ) = 1 := by
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
          exact inv_mul_cancel₀ (by intro hz0; have := Circle.norm_coe (gseq i).1; rw [hz0, norm_zero] at this; norm_num at this)
        rw [hconj, one_mul]
      exact hnot (hx_eq.symm ▸ hx_cl)

private def toCircleCfg {m : ℕ} (g : Fin m → ℂ × ℂ)
    (hall_unit : ∀ i : Fin m, (g i).1.re ^ 2 + (g i).1.im ^ 2 = 1) (i : Fin m) : Circle × ℂ :=
  (⟨(g i).1, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖(g i).1‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linarith [hall_unit i, sq (g i).1.re, sq (g i).1.im]
    nlinarith [norm_nonneg (g i).1])⟩, (g i).2)

private lemma refutation_local_overlap (hn : 0 < n) (v : Fin n → ℕ × ℕ) (k m : ℕ)
    (g : Fin m → ℂ × ℂ)
    (hg : g ∈ Set.univ.pi (fun _ : Fin m =>
      {p : ℂ × ℂ | p.1.re ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1.im ∈ Set.Icc (-1 : ℝ) 1 ∧
        p.2.re ∈ Set.Icc (-(transBound v k : ℝ)) (transBound v k) ∧
        p.2.im ∈ Set.Icc (-(transBound v k : ℝ)) (transBound v k)}))
    (hall_unit : ∀ i : Fin m, (g i).1.re ^ 2 + (g i).1.im ^ 2 = 1)
    (hov : ∃ i j : Fin m, i < j ∧
      (interior (place (region (polyOf v)) (toCircleCfg g hall_unit i)) ∩
        interior (place (region (polyOf v)) (toCircleCfg g hall_unit j))).Nonempty) :
    ∃ r > (0 : ℝ), ∃ D_g > 0, ∃ S_g > 0,
      ∀ D ≥ D_g, ∀ S : ℕ, S_g ∣ S → 0 < S →
        ∀ code < (cellBase (transBound v k) D) ^ m,
          (∃ g' ∈ Metric.ball g r, ∀ i : Fin m,
            inBox (transBound v k) D (getBox (transBound v k) D code i.1) (g' i).1 (g' i).2) →
          isBadCell v k D S m code := by
  set R_t := transBound v k
  set R_w := wBound v k
  have hRt_pos : 0 < R_t := by dsimp [R_t, transBound]; omega
  let gC := toCircleCfg g hall_unit
  obtain ⟨i, j, hij, W_pt, hW1, hW2⟩ := hov
  let W := interior (place (region (polyOf v)) (gC i)) ∩
    interior (place (region (polyOf v)) (gC j))
  have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior
  -- `W` cannot be covered by the finitely many lines pulled back by `gC i` and `gC j`.
  let badLines : Set ℂ :=
    (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
      {w : ℂ | evalLine v a (starRingEnd ℂ (g i).1 * (w - (g i).2)) = 0}) ∪
    (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
      {w : ℂ | evalLine v a (starRingEnd ℂ (g j).1 * (w - (g j).2)) = 0})
  have hline_empty_int (u t : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (a : ℕ) (hnt : lineNonTriv v a) :
      interior {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w0 hw0
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w0 hw0
    have hA_or_B : (sval (lineA v a) : ℝ) ≠ 0 ∨ (sval (lineB v a) : ℝ) ≠ 0 := by
      rcases hnt with h | h
      · left; exact_mod_cast fun h0 => h ((seq_iff _ _).mpr h0)
      · right; exact_mod_cast fun h0 => h ((seq_iff _ _).mpr h0)
    let dir : ℂ := u * (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I)
    have hdir_pos : 0 < ‖dir‖ := by
      have h1 : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          linarith [hu, sq u.re, sq u.im]
        nlinarith [norm_nonneg u]
      have h2 : (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro hz
        rcases hA_or_B with hA | hB
        · exact hA (by simpa using congrArg Complex.re hz)
        · exact hB (by simpa using congrArg Complex.im hz)
      rw [norm_mul, h1, one_mul]; exact norm_pos_iff.mpr h2
    let w1 : ℂ := w0 + (((ρ / (2 * ‖dir‖) : ℝ)) : ℂ) * dir
    have hw1_in : w1 ∈ Metric.ball w0 ρ := by
      rw [Metric.mem_ball, dist_eq_norm, show w1 - w0 = (((ρ / (2 * ‖dir‖) : ℝ)) : ℂ) * dir by dsimp [w1]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : ρ / (2 * ‖dir‖) * ‖dir‖ = ρ / 2 := by field_simp [hdir_pos.ne']
      linarith
    have h0 : evalLine v a (starRingEnd ℂ u * (w0 - t)) = 0 :=
      show w0 ∈ {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} from interior_subset hw0
    have h1 : evalLine v a (starRingEnd ℂ u * (w1 - t)) = 0 :=
      show w1 ∈ {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} from interior_subset (hball hw1_in)
    have hcu : starRingEnd ℂ u * u = 1 := by
      apply Complex.ext
      · simp [hu, ← sq]
      · simp; ring
    have hdiff : evalLine v a (starRingEnd ℂ u * (w1 - t)) -
        evalLine v a (starRingEnd ℂ u * (w0 - t)) =
        (ρ / (2 * ‖dir‖)) * ((sval (lineA v a) : ℝ) ^ 2 + (sval (lineB v a) : ℝ) ^ 2) := by
      have harg : starRingEnd ℂ u * (w1 - t) =
          starRingEnd ℂ u * (w0 - t) + (((ρ / (2 * ‖dir‖) : ℝ)) : ℂ) *
            (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I) := by
        let c : ℂ := (((ρ / (2 * ‖dir‖) : ℝ)) : ℂ)
        have hw1_eq : w1 = w0 + c *
            (u * (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I)) := rfl
        change starRingEnd ℂ u * (w1 - t) = starRingEnd ℂ u * (w0 - t) +
          c * (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I)
        rw [hw1_eq]
        calc starRingEnd ℂ u * (w0 + c *
                (u * (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I)) - t)
            = starRingEnd ℂ u * (w0 - t) + c *
                ((starRingEnd ℂ u * u) *
                  (((sval (lineA v a) : ℝ) : ℂ) + ((sval (lineB v a) : ℝ) : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [hcu, one_mul]
      rw [harg]
      simp only [evalLine, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
      ring
    rw [h0, h1, sub_self] at hdiff
    have hsq_pos : 0 < (sval (lineA v a) : ℝ) ^ 2 + (sval (lineB v a) : ℝ) ^ 2 := by
      rcases hA_or_B with hA | hB
      · positivity
      · positivity
    have hprod_pos : 0 < (ρ / (2 * ‖dir‖)) *
        ((sval (lineA v a) : ℝ) ^ 2 + (sval (lineB v a) : ℝ) ^ 2) := by positivity
    linarith
  have hbad_closed : IsClosed badLines := by
    have hfin : {a : ℕ | a < 2 * n ∧ lineNonTriv v a}.Finite :=
      (Set.finite_lt_nat (2 * n)).subset fun _ h => h.1
    have hcl1 (u t : ℂ) : IsClosed (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
        {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0}) :=
      hfin.isClosed_biUnion fun a _ => isClosed_eq
        (by unfold evalLine; fun_prop) continuous_const
    exact (hcl1 _ _).union (hcl1 _ _)
  have hbad_nowhere : interior badLines = ∅ := by
    -- Baire / finite union of closed sets with empty interior has empty interior.
    have hfin : {a : ℕ | a < 2 * n ∧ lineNonTriv v a}.Finite :=
      (Set.finite_lt_nat (2 * n)).subset fun _ h => h.1
    have hbiUnion (u t : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) :
        interior (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
          {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0}) = ∅ := by
      have hsub : ∀ s : Set ℕ, s.Finite → (∀ a ∈ s, lineNonTriv v a) →
          interior (⋃ a ∈ s, {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0}) = ∅ := by
        intro s hs
        refine Set.Finite.induction_on s hs ?_ ?_
        · intro _; simp
        · intro a s _ _ ih hnt
          rw [Set.biUnion_insert]
          have hcl_a : IsClosed {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} :=
            isClosed_eq (by unfold evalLine; fun_prop) continuous_const
          have hint_a := hline_empty_int u t hu a (hnt a (Set.mem_insert _ _))
          have hint_s := ih fun b hb => hnt b (Set.mem_insert_of_mem _ hb)
          rw [Set.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
          have hnot_sub : ¬ Metric.ball w ρ ⊆ {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} := by
            intro hsub'
            have : w ∈ interior {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} :=
              interior_maximal hsub' Metric.isOpen_ball (Metric.mem_ball_self hρ)
            rw [hint_a] at this; exact this
          rw [Set.not_subset] at hnot_sub
          obtain ⟨w', hw'b, hw'na⟩ := hnot_sub
          have hopen_diff : IsOpen (Metric.ball w ρ \ {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0}) :=
            Metric.isOpen_ball.sdiff hcl_a
          have hsub_s : Metric.ball w ρ \ {w : ℂ | evalLine v a (starRingEnd ℂ u * (w - t)) = 0} ⊆
              ⋃ b ∈ s, {w : ℂ | evalLine v b (starRingEnd ℂ u * (w - t)) = 0} := by
            intro y ⟨hyb, hyna⟩
            exact (interior_subset (hball hyb)).resolve_left hyna
          have : w' ∈ interior (⋃ b ∈ s, {w : ℂ | evalLine v b (starRingEnd ℂ u * (w - t)) = 0}) :=
            interior_maximal hsub_s hopen_diff ⟨hw'b, hw'na⟩
          rw [hint_s] at this; exact this
      exact hsub _ hfin fun a ha => ha.2
    have hcl1 : IsClosed (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
        {w : ℂ | evalLine v a (starRingEnd ℂ (g i).1 * (w - (g i).2)) = 0}) :=
      hfin.isClosed_biUnion fun a _ => isClosed_eq (by unfold evalLine; fun_prop) continuous_const
    have hi1 := hbiUnion (g i).1 (g i).2 (hall_unit i)
    have hi2 := hbiUnion (g j).1 (g j).2 (hall_unit j)
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hnot1 : ¬ Metric.ball w ρ ⊆ ⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
        {w : ℂ | evalLine v a (starRingEnd ℂ (g i).1 * (w - (g i).2)) = 0} := by
      intro hsub'; have := interior_maximal hsub' Metric.isOpen_ball (Metric.mem_ball_self hρ)
      rw [hi1] at this; exact this
    obtain ⟨w', hw'b, hw'n1⟩ := Set.not_subset.mp hnot1
    have hsub2 : Metric.ball w ρ \ (⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
        {w : ℂ | evalLine v a (starRingEnd ℂ (g i).1 * (w - (g i).2)) = 0}) ⊆
        ⋃ a ∈ {a : ℕ | a < 2 * n ∧ lineNonTriv v a},
          {w : ℂ | evalLine v a (starRingEnd ℂ (g j).1 * (w - (g j).2)) = 0} :=
      fun y ⟨hyb, hyn1⟩ => (interior_subset (hball hyb)).resolve_left hyn1
    have := interior_maximal hsub2 (Metric.isOpen_ball.sdiff hcl1) ⟨hw'b, hw'n1⟩
    rw [hi2] at this; exact this
  have hW_diff_ne : (W \ badLines).Nonempty := by
    by_contra hemp'
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp'
    have : W_pt ∈ interior badLines := interior_maximal hemp' hW_open ⟨hW1, hW2⟩
    rw [hbad_nowhere] at this; exact this
  obtain ⟨w0, ⟨hw0_1, hw0_2⟩, hw0_nb⟩ := hW_diff_ne
  -- Extract `σ1, σ2` with `isOddNonempty` containing `g_i⁻¹(w0)` and `g_j⁻¹(w0)`.
  have hpull_cell (idx : Fin m) (hw_in : w0 ∈ interior (place (region (polyOf v)) (gC idx)))
      (hw_nline : ∀ a < 2 * n, lineNonTriv v a →
        evalLine v a (starRingEnd ℂ (g idx).1 * (w0 - (g idx).2)) ≠ 0) :
      ∃ σ < 2 ^ (2 * n), isOddNonempty v σ ∧
        starRingEnd ℂ (g idx).1 * (w0 - (g idx).2) ∈ OpenCell v σ := by
    obtain ⟨x, hx_reg, hgx⟩ := interior_subset hw_in
    rw [region_eq_biUnion_closedCell hn v] at hx_reg
    obtain ⟨σ, ⟨hσlt, hodd, hne⟩, hx_cl⟩ := Set.mem_iUnion₂.mp hx_reg
    have hx_eq : starRingEnd ℂ (g idx).1 * (w0 - (g idx).2) = x := by
      have hconj : starRingEnd ℂ (g idx).1 * (g idx).1 = 1 := by
        apply Complex.ext
        · simp [hall_unit idx, ← sq]
        · simp; ring
      have : (gC idx).1 = (g idx).1 := rfl
      rw [← hgx]; change starRingEnd ℂ (g idx).1 * ((g idx).1 * x + (g idx).2 - (g idx).2) = x
      rw [add_sub_cancel_right, ← mul_assoc, hconj, one_mul]
    refine ⟨σ, hσlt, (isOddNonempty_iff hn v σ).mpr ⟨hσlt, hodd, hne⟩, ?_⟩
    intro a ha hnt
    have hcl := hx_eq ▸ hx_cl a ha hnt
    have hne0 := hw_nline a ha hnt
    cases hb : bitOn σ a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hcl ⊢
    · exact lt_of_le_of_ne hcl hne0
    · exact lt_of_le_of_ne hcl hne0.symm
  have hw0_n1 : ∀ a < 2 * n, lineNonTriv v a →
      evalLine v a (starRingEnd ℂ (g i).1 * (w0 - (g i).2)) ≠ 0 :=
    fun a ha hnt h0 => hw0_nb (Or.inl (Set.mem_biUnion ⟨ha, hnt⟩ h0))
  have hw0_n2 : ∀ a < 2 * n, lineNonTriv v a →
      evalLine v a (starRingEnd ℂ (g j).1 * (w0 - (g j).2)) ≠ 0 :=
    fun a ha hnt h0 => hw0_nb (Or.inr (Set.mem_biUnion ⟨ha, hnt⟩ h0))
  obtain ⟨σ1, hσ1, ho1, hc1⟩ := hpull_cell i hw0_1 hw0_n1
  obtain ⟨σ2, hσ2, ho2, hc2⟩ := hpull_cell j hw0_2 hw0_n2
  -- Note `w0` lies strictly inside `(-R_w, R_w)²`.
  have hw0_bnd : |w0.re| < (R_w : ℝ) ∧ |w0.im| < (R_w : ℝ) := by
    obtain ⟨x, hx, hgx⟩ := interior_subset hw0_1
    have hxn := region_norm_le hn v hx
    have hgi_t : ‖(g i).2‖ ≤ 2 * (R_t : ℝ) := by
      have h1 := (hg i (Set.mem_univ _)).2.2.1
      have h2 := (hg i (Set.mem_univ _)).2.2.2
      calc ‖(g i).2‖ ≤ |(g i).2.re| + |(g i).2.im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (R_t : ℝ) + (R_t : ℝ) := add_le_add (abs_le.mpr h1) (abs_le.mpr h2)
        _ = 2 * (R_t : ℝ) := by ring
    have hnorm_w0 : ‖w0‖ < (R_w : ℝ) := by
      rw [← hgx]
      calc ‖((gC i).1 : ℂ) * x + (gC i).2‖
          ≤ ‖((gC i).1 : ℂ) * x‖ + ‖(gC i).2‖ := norm_add_le _ _
        _ = ‖x‖ + ‖(g i).2‖ := by rw [norm_mul, Circle.norm_coe, one_mul]; rfl
        _ ≤ 2 * (coordBound v : ℝ) + 2 * (R_t : ℝ) := add_le_add hxn hgi_t
        _ < (R_w : ℝ) := by dsimp [R_w, wBound, R_t, transBound]; push_cast; linarith
    exact ⟨(Complex.abs_re_le_norm w0).trans_lt hnorm_w0,
      (Complex.abs_im_le_norm w0).trans_lt hnorm_w0⟩
  -- Pick a rational point `w_rat = (-R_w + wx0/S_g, -R_w + wy0/S_g)` close to `w0`
  -- still inside the open set `{w | g_i⁻¹(w) ∈ OpenCell v σ1 ∧ g_j⁻¹(w) ∈ OpenCell v σ2}`.
  have hopen_w : IsOpen ({w : ℂ | starRingEnd ℂ (g i).1 * (w - (g i).2) ∈ OpenCell v σ1 ∧
      starRingEnd ℂ (g j).1 * (w - (g j).2) ∈ OpenCell v σ2 ∧
      |w.re| < (R_w : ℝ) ∧ |w.im| < (R_w : ℝ)}) := by
    have h1 : IsOpen {w : ℂ | starRingEnd ℂ (g i).1 * (w - (g i).2) ∈ OpenCell v σ1} :=
      (isOpen_openCell v σ1).preimage (continuous_const.mul (continuous_id.sub continuous_const))
    have h2 : IsOpen {w : ℂ | starRingEnd ℂ (g j).1 * (w - (g j).2) ∈ OpenCell v σ2} :=
      (isOpen_openCell v σ2).preimage (continuous_const.mul (continuous_id.sub continuous_const))
    have h3 : IsOpen {w : ℂ | |w.re| < (R_w : ℝ)} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    have h4 : IsOpen {w : ℂ | |w.im| < (R_w : ℝ)} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  obtain ⟨ρw, hρw, hballw⟩ := Metric.isOpen_iff.mp hopen_w w0 ⟨hc1, hc2, hw0_bnd⟩
  obtain ⟨S_g, hSg_gt⟩ := exists_nat_gt (4 / ρw)
  have hSg_pos : 0 < S_g := by
    have : (0 : ℝ) < S_g := lt_trans (by positivity) hSg_gt
    exact_mod_cast this
  have hSg_r : (0 : ℝ) < S_g := by exact_mod_cast hSg_pos
  let wx0 : ℕ := ⌊(w0.re + R_w) * S_g⌋₊
  let wy0 : ℕ := ⌊(w0.im + R_w) * S_g⌋₊
  have hwx0_lt : wx0 < 2 * S_g * R_w + 1 := by
    have hlt : (w0.re + R_w) * S_g < (2 * S_g * R_w + 1 : ℕ) := by
      push_cast; nlinarith [(abs_lt.mp hw0_bnd.1).2]
    exact (Nat.floor_lt' (by omega)).mpr hlt
  have hwy0_lt : wy0 < 2 * S_g * R_w + 1 := by
    have hlt : (w0.im + R_w) * S_g < (2 * S_g * R_w + 1 : ℕ) := by
      push_cast; nlinarith [(abs_lt.mp hw0_bnd.2).2]
    exact (Nat.floor_lt' (by omega)).mpr hlt
  let wrat : ℂ :=
    ((((wx0 : ℝ) - (S_g * R_w : ℕ)) / S_g : ℝ) : ℂ) +
    ((((wy0 : ℝ) - (S_g * R_w : ℕ)) / S_g : ℝ) : ℂ) * Complex.I
  have hwrat_in : starRingEnd ℂ (g i).1 * (wrat - (g i).2) ∈ OpenCell v σ1 ∧
      starRingEnd ℂ (g j).1 * (wrat - (g j).2) ∈ OpenCell v σ2 := by
    have hdist : dist wrat w0 < ρw := by
      have hnnx : 0 ≤ (w0.re + R_w) * S_g := by nlinarith [(abs_lt.mp hw0_bnd.1).1]
      have hnny : 0 ≤ (w0.im + R_w) * S_g := by nlinarith [(abs_lt.mp hw0_bnd.2).1]
      have hdx : |(wrat - w0).re| < 1 / (S_g : ℝ) := by
        have h1 := Nat.floor_le hnnx
        have h2 := Nat.lt_floor_add_one ((w0.re + R_w) * S_g)
        rw [abs_lt, Complex.sub_re]
        have hre : wrat.re = (wx0 : ℝ) / S_g - R_w := by
          simp only [wrat, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Nat.cast_mul]
          rw [sub_div, mul_div_cancel_left₀ (R_w : ℝ) hSg_r.ne']; ring
        rw [hre]
        constructor
        · rw [← neg_div, div_lt_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (wx0 : ℝ) hSg_r.ne']
        · rw [lt_div_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (wx0 : ℝ) hSg_r.ne']
      have hdy : |(wrat - w0).im| < 1 / (S_g : ℝ) := by
        have h1 := Nat.floor_le hnny
        have h2 := Nat.lt_floor_add_one ((w0.im + R_w) * S_g)
        rw [abs_lt, Complex.sub_im]
        have him : wrat.im = (wy0 : ℝ) / S_g - R_w := by
          simp only [wrat, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, Nat.cast_mul]
          rw [sub_div, mul_div_cancel_left₀ (R_w : ℝ) hSg_r.ne']; ring
        rw [him]
        constructor
        · rw [← neg_div, div_lt_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (wy0 : ℝ) hSg_r.ne']
        · rw [lt_div_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (wy0 : ℝ) hSg_r.ne']
      have h2s : 2 / (S_g : ℝ) < ρw := by
        rw [div_lt_iff₀ hSg_r]
        have := (div_lt_iff₀ hρw).mp hSg_gt
        linarith
      rw [dist_eq_norm]
      calc ‖wrat - w0‖ ≤ |(wrat - w0).re| + |(wrat - w0).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ < 1 / S_g + 1 / S_g := add_lt_add hdx hdy
        _ = 2 / S_g := by ring
        _ < ρw := h2s
    exact ⟨(hballw hdist).1, (hballw hdist).2.1⟩
  -- Compute strict positive slack `η > 0` across all nontrivial lines for both `g i` and `g j`.
  have hη_ex : ∃ η > (0 : ℝ),
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ1 a then η < evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))
        else evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2)) < -η) ∧
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ2 a then η < evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))
        else evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2)) < -η) := by
    let vals : Finset ℝ :=
      ((Finset.range (2 * n)).filter (lineNonTriv v)).image
        (fun a => min |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))|
                      |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))|)
    by_cases hve : vals.Nonempty
    · obtain ⟨mval, hmval, hmin⟩ := Finset.exists_min_image vals id hve
      have hmpos : 0 < mval := by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmval
        obtain ⟨har, hant⟩ := Finset.mem_filter.mp ha
        have h1 := hwrat_in.1 a (Finset.mem_range.mp har) hant
        have h2 := hwrat_in.2 a (Finset.mem_range.mp har) hant
        have hp1 : 0 < |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))| := by
          cases hb : bitOn σ1 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h1
          · exact abs_pos.mpr h1.ne
          · exact abs_pos.mpr h1.ne'
        have hp2 : 0 < |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| := by
          cases hb : bitOn σ2 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h2
          · exact abs_pos.mpr h2.ne
          · exact abs_pos.mpr h2.ne'
        exact lt_min hp1 hp2
      refine ⟨mval / 2, by positivity, ?_, ?_⟩
      · intro a ha hnt
        have hle : mval ≤ min |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))|
            |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| :=
          hmin _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hnt⟩, rfl⟩)
        have h1 := hwrat_in.1 a ha hnt
        have habs : mval / 2 < |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))| :=
          lt_of_lt_of_le (by linarith) (hle.trans (min_le_left _ _))
        cases hb : bitOn σ1 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · rw [abs_of_neg h1] at habs; linarith
        · rw [abs_of_pos h1] at habs; linarith
      · intro a ha hnt
        have hle : mval ≤ min |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))|
            |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| :=
          hmin _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hnt⟩, rfl⟩)
        have h2 := hwrat_in.2 a ha hnt
        have habs : mval / 2 < |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| :=
          lt_of_lt_of_le (by linarith) (hle.trans (min_le_right _ _))
        cases hb : bitOn σ2 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h2 ⊢
        · rw [abs_of_neg h2] at habs; linarith
        · rw [abs_of_pos h2] at habs; linarith
    · refine ⟨1, one_pos, ?_, ?_⟩ <;> intro a ha hnt
      · have hmem : min |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))|
            |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| ∈ vals :=
          Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hnt⟩, rfl⟩
        exact False.elim (hve ⟨_, hmem⟩)
      · have hmem : min |evalLine v a (starRingEnd ℂ (g i).1 * (wrat - (g i).2))|
            |evalLine v a (starRingEnd ℂ (g j).1 * (wrat - (g j).2))| ∈ vals :=
          Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hnt⟩, rfl⟩
        exact False.elim (hve ⟨_, hmem⟩)
  obtain ⟨η, hηpos, hη1, hη2⟩ := hη_ex
  -- Choose neighborhood `r_g > 0` around `g` so `evalLine` stays > η/2, and `D_g` so `2 * err < η/2`.
  have hopen_g : IsOpen ({g' : Fin m → ℂ × ℂ |
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ1 a then η / 2 < evalLine v a (starRingEnd ℂ (g' i).1 * (wrat - (g' i).2))
        else evalLine v a (starRingEnd ℂ (g' i).1 * (wrat - (g' i).2)) < -(η / 2)) ∧
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ2 a then η / 2 < evalLine v a (starRingEnd ℂ (g' j).1 * (wrat - (g' j).2))
        else evalLine v a (starRingEnd ℂ (g' j).1 * (wrat - (g' j).2)) < -(η / 2))}) := by
    have hpart (idx : Fin m) (σ : ℕ) :
        IsOpen {g' : Fin m → ℂ × ℂ | ∀ a < 2 * n, lineNonTriv v a →
          if bitOn σ a then η / 2 < evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2))
          else evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2)) < -(η / 2)} := by
      have heq : {g' : Fin m → ℂ × ℂ | ∀ a < 2 * n, lineNonTriv v a →
          if bitOn σ a then η / 2 < evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2))
          else evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2)) < -(η / 2)} =
          ⋂ a : Fin (2 * n), {g' : Fin m → ℂ × ℂ | lineNonTriv v a.1 →
            if bitOn σ a.1 then η / 2 < evalLine v a.1 (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2))
            else evalLine v a.1 (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2)) < -(η / 2)} := by
        ext g'; simp only [mem_iInter, mem_setOf_eq]
        exact ⟨fun h a => h a.1 a.2, fun h a ha => h ⟨a, ha⟩⟩
      rw [heq]
      refine isOpen_iInter_of_finite fun a => ?_
      by_cases hnt : lineNonTriv v a.1
      · have hcont : Continuous (fun g' : Fin m → ℂ × ℂ =>
            evalLine v a.1 (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2))) := by
          unfold evalLine; fun_prop
        cases hb : bitOn σ a.1
        · simpa [hnt, hb] using isOpen_lt hcont continuous_const
        · simpa [hnt, hb] using isOpen_lt continuous_const hcont
      · simp [hnt]
    exact (hpart i σ1).inter (hpart j σ2)
  have hg_in_open : g ∈ {g' : Fin m → ℂ × ℂ |
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ1 a then η / 2 < evalLine v a (starRingEnd ℂ (g' i).1 * (wrat - (g' i).2))
        else evalLine v a (starRingEnd ℂ (g' i).1 * (wrat - (g' i).2)) < -(η / 2)) ∧
      (∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ2 a then η / 2 < evalLine v a (starRingEnd ℂ (g' j).1 * (wrat - (g' j).2))
        else evalLine v a (starRingEnd ℂ (g' j).1 * (wrat - (g' j).2)) < -(η / 2))} := by
    constructor <;> intro a ha hnt
    · have h := hη1 a ha hnt
      cases hb : bitOn σ1 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> linarith
    · have h := hη2 a ha hnt
      cases hb : bitOn σ2 a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> linarith
  obtain ⟨r_g, hr_g, hball_g⟩ := Metric.isOpen_iff.mp hopen_g g hg_in_open
  let maxAB : ℕ := (Finset.range (2 * n)).sup (fun a => sabs (lineA v a) + sabs (lineB v a)) + 1
  obtain ⟨D_g, hDg_gt⟩ := exists_nat_gt (4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) / η)
  have hDg_pos : 0 < D_g := by
    have : (0 : ℝ) < D_g := lt_trans (by positivity) hDg_gt
    exact_mod_cast this
  refine ⟨r_g, hr_g, D_g, hDg_pos, S_g, hSg_pos, ?_⟩
  intro D hD S hSdvd hSpos code hcode ⟨g', hg'b, hg'box⟩
  have hDpos : 0 < D := lt_of_lt_of_le hDg_pos hD
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hSpos
  obtain ⟨qS, hqS⟩ := hSdvd
  have hqS_pos : 0 < qS := by
    rcases Nat.eq_zero_or_pos qS with rfl | hp
    · simp at hqS; omega
    · exact hp
  -- Represent `wrat` with denominator `S = S_g * qS`.
  let wxS : ℕ := wx0 * qS
  let wyS : ℕ := wy0 * qS
  have hwxS_lt : wxS < 2 * S * R_w + 1 := by
    have h1 : wx0 ≤ 2 * S_g * R_w := by omega
    have h2 : wx0 * qS ≤ 2 * (S_g * qS) * R_w := by nlinarith
    rw [← hqS] at h2; omega
  have hwyS_lt : wyS < 2 * S * R_w + 1 := by
    have h1 : wy0 ≤ 2 * S_g * R_w := by omega
    have h2 : wy0 * qS ≤ 2 * (S_g * qS) * R_w := by nlinarith
    rw [← hqS] at h2; omega
  have hwrat_eq : wrat =
      ((((sval (wxS, S * R_w) : ℝ) / S : ℝ) : ℂ) + (((sval (wyS, S * R_w) : ℝ) / S : ℝ) : ℂ) * Complex.I) := by
    have hqSr : (qS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqS_pos.ne'
    have hre_eq : ((wx0 : ℝ) - (S_g * R_w : ℕ)) / S_g = (sval (wxS, S * R_w) : ℝ) / S := by
      simp only [sval, wxS, hqS]; push_cast; field_simp [hSg_r.ne', hqSr]
    have him_eq : ((wy0 : ℝ) - (S_g * R_w : ℕ)) / S_g = (sval (wyS, S * R_w) : ℝ) / S := by
      simp only [sval, wyS, hqS]; push_cast; field_simp [hSg_r.ne', hqSr]
    simp only [wrat, hre_eq, him_eq]
  have hw_abs : |(sval (wxS, S * R_w) : ℝ) / S| ≤ R_w ∧
      |(sval (wyS, S * R_w) : ℝ) / S| ≤ R_w := by
    constructor <;> rw [abs_le]
    · constructor
      · rw [le_div_iff₀ hSr]; simp only [sval]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) wxS]
      · rw [div_le_iff₀ hSr]; simp only [sval]; push_cast
        have : (wxS : ℝ) ≤ 2 * (S : ℝ) * (R_w : ℝ) := by exact_mod_cast (show wxS ≤ 2 * S * R_w by omega)
        linarith
    · constructor
      · rw [le_div_iff₀ hSr]; simp only [sval]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) wyS]
      · rw [div_le_iff₀ hSr]; simp only [sval]; push_cast
        have : (wyS : ℝ) ≤ 2 * (S : ℝ) * (R_w : ℝ) := by exact_mod_cast (show wyS ≤ 2 * S * R_w by omega)
        linarith
  have hbox_lt (idx : Fin m) :
      (getBox R_t D code idx.1).1 < 2 * D ∧ (getBox R_t D code idx.1).2.1 < 2 * D ∧
      (getBox R_t D code idx.1).2.2.1 < 2 * R_t * D ∧
      (getBox R_t D code idx.1).2.2.2 < 2 * R_t * D := by
    unfold getBox unpackBox
    exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  have hcert_in (idx : Fin m) (σ : ℕ)
      (hs : ∀ a < 2 * n, lineNonTriv v a →
        if bitOn σ a then η / 2 < evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2))
        else evalLine v a (starRingEnd ℂ (g' idx).1 * (wrat - (g' idx).2)) < -(η / 2)) :
      boxInsideCell v k D S (getBox R_t D code idx.1) (wxS, S * R_w) (wyS, S * R_w) σ := by
    intro a ha hnt
    have hdiff := evalLine_inBox_diff (a := a) hDpos hSpos (hbox_lt idx) (hg'box idx) hw_abs
    dsimp only at hdiff
    rw [← hwrat_eq] at hdiff
    have hden : 0 < (D : ℝ) ^ 2 * S := by positivity
    have herr_small : 2 * ((boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S)) < η / 2 := by
      have hAB : (sabs (lineA v a) + sabs (lineB v a) : ℝ) < (maxAB : ℝ) := by
        have := Finset.le_sup (f := fun b => sabs (lineA v b) + sabs (lineB v b)) (Finset.mem_range.mpr ha)
        exact_mod_cast (show sabs (lineA v a) + sabs (lineB v a) < maxAB by omega)
      have hDr_ge : (D_g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD_big : 4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) / η < D := lt_of_lt_of_le hDg_gt hDr_ge
      have hstep : 2 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2) / D) < η / 2 := by
        have h1 : 4 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2)) < η * D := by
          have hlt1 : 4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) < D * η := (div_lt_iff₀ hηpos).mp hD_big
          have hle1 : (sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (4 * (R_w : ℝ) + 2)) ≤
              (maxAB : ℝ) * (4 * (4 * (R_w : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right hAB.le (by positivity)
          linarith only [hle1, hlt1, mul_comm (D : ℝ) η]
        rw [show 2 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2) / D) =
            (4 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2))) / (2 * D) by ring]
        rw [div_lt_iff₀ (by positivity)]
        linarith only [h1]
      have heq_err : (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) =
          ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2)) / D := by
        simp only [boxLineErr, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        field_simp [hDr.ne', hSr.ne']
      rw [heq_err]; exact hstep
    have hs_a := hs a ha hnt
    cases hb : bitOn σ a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hs_a ⊢
    · have hlt : (sval (boxLineEvalNum v a R_t D S (getBox R_t D code idx.1) (wxS, S * R_w) (wyS, S * R_w)) : ℝ) /
          ((D : ℝ) ^ 2 * S) < -((boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S)) := by
        linarith only [(abs_le.mp hdiff).1, hs_a, herr_small]
      rw [← neg_div, div_lt_div_iff_of_pos_right hden] at hlt
      refine (slt_iff _ _).mpr ?_
      have h2 : sval (0, boxLineErr v a R_w D S) = -(boxLineErr v a R_w D S : ℤ) := by simp [sval]
      rw [h2]; exact_mod_cast hlt
    · have hgt : (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) <
          (sval (boxLineEvalNum v a R_t D S (getBox R_t D code idx.1) (wxS, S * R_w) (wyS, S * R_w)) : ℝ) /
          ((D : ℝ) ^ 2 * S) := by
        linarith only [(abs_le.mp hdiff).2, hs_a, herr_small]
      rw [div_lt_div_iff_of_pos_right hden] at hgt
      refine (slt_iff _ _).mpr ?_
      have h2 : sval (boxLineErr v a R_w D S, 0) = (boxLineErr v a R_w D S : ℤ) := by simp [sval]
      rw [h2]; exact_mod_cast hgt
  refine Or.inr (Or.inl ⟨i.1, i.2, j.1, j.2, hij, wxS, hwxS_lt, wyS, hwyS_lt,
    σ1, hσ1, ho1, hcert_in i σ1 (hball_g hg'b).1,
    σ2, hσ2, ho2, hcert_in j σ2 (hball_g hg'b).2⟩)

private lemma refutation_local_uncovered (hn : 0 < n) (v : Fin n → ℕ × ℕ) (k m : ℕ)
    (hk_fail : ¬ ∃ G : Set (Circle × ℂ), G.Finite ∧
      G.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)) ∧
      ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region (polyOf v)) g)
    (g : Fin m → ℂ × ℂ)
    (hall_unit : ∀ i : Fin m, (g i).1.re ^ 2 + (g i).1.im ^ 2 = 1)
    (hov : ¬ ∃ i j : Fin m, i < j ∧
      (interior (place (region (polyOf v)) (toCircleCfg g hall_unit i)) ∩
        interior (place (region (polyOf v)) (toCircleCfg g hall_unit j))).Nonempty) :
    ∃ r > (0 : ℝ), ∃ D_g > 0, ∃ S_g > 0,
      ∀ D ≥ D_g, ∀ S : ℕ, S_g ∣ S → 0 < S →
        ∀ code < (cellBase (transBound v k) D) ^ m,
          (∃ g' ∈ Metric.ball g r, ∀ i : Fin m,
            inBox (transBound v k) D (getBox (transBound v k) D code i.1) (g' i).1 (g' i).2) →
          isBadCell v k D S m code := by
  set R_t := transBound v k
  set R_w := wBound v k
  have hRt_pos : 0 < R_t := by dsimp [R_t, transBound]; omega
  let gC := toCircleCfg g hall_unit
  push Not at hov
  have hdisj_gC : (Set.range gC).PairwiseDisjoint (fun x => interior (place (region (polyOf v)) x)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    change Disjoint (interior (place (region (polyOf v)) (gC i)))
      (interior (place (region (polyOf v)) (gC j)))
    rcases lt_or_gt_of_ne (fun hij => hne (congrArg gC hij)) with hlt | hgt
    · exact Set.disjoint_iff_inter_eq_empty.mpr (hov i j hlt)
    · rw [disjoint_comm]
      exact Set.disjoint_iff_inter_eq_empty.mpr (hov j i hgt)
  have huncov : ∃ z0 : ℂ, ‖z0‖ ≤ (k : ℝ) ∧ ∀ i : Fin m, z0 ∉ place (region (polyOf v)) (gC i) := by
    by_contra hcov_all
    push Not at hcov_all
    refine hk_fail ⟨Set.range gC, Set.finite_range gC, hdisj_gC, fun z hz => ?_⟩
    obtain ⟨i, hi⟩ := hcov_all z hz
    exact Set.mem_biUnion ⟨i, rfl⟩ hi
  obtain ⟨z0, hz0_norm, hz0_out⟩ := huncov
  -- The union `⋃ i, place (region (polyOf v)) (gC i)` is closed, so we can approximate `z0` by a rational `zrat ∈ closedBall 0 k`.
  have hplace_closed (i : Fin m) : IsClosed (place (region (polyOf v)) (gC i)) := by
    have hcomp : IsCompact (region (polyOf v)) := by
      have hbox_comp : IsCompact {z : ℂ | 0 ≤ z.re ∧ z.re ≤ coordBound v ∧ 0 ≤ z.im ∧ z.im ≤ coordBound v} := by
        let ψ : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
        have hψ : Continuous ψ :=
          (Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
        have heq : {z : ℂ | 0 ≤ z.re ∧ z.re ≤ coordBound v ∧ 0 ≤ z.im ∧ z.im ≤ coordBound v} =
            ψ '' (Set.Icc (0 : ℝ) (coordBound v) ×ˢ Set.Icc (0 : ℝ) (coordBound v)) := by
          ext z
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.re_add_im z⟩
          · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩; rw [← heq]; simp [ψ, h1, h2, h3, h4]
        rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image hψ
      exact hbox_comp.of_isClosed_subset isClosed_closure (region_subset_box hn v)
    exact (hcomp.image (continuous_const.mul continuous_id |>.add continuous_const)).isClosed
  have hunion_closed : IsClosed (⋃ i : Fin m, place (region (polyOf v)) (gC i)) :=
    isClosed_iUnion_of_finite hplace_closed
  have hz0_nmem : z0 ∉ ⋃ i : Fin m, place (region (polyOf v)) (gC i) := by
    simp only [Set.mem_iUnion, not_exists]; exact hz0_out
  obtain ⟨ρz, hρz, hballz⟩ := Metric.isOpen_iff.mp hunion_closed.isOpen_compl z0 hz0_nmem
  -- Pick a rational point `zrat` with `‖zrat‖ ≤ k` and `zrat ∈ Metric.ball z0 ρz`.
  have hzrat_ex : ∃ S_g > 0, ∃ zx0 < 2 * S_g * k + 1, ∃ zy0 < 2 * S_g * k + 1,
      sabs (zx0, S_g * k) * sabs (zx0, S_g * k) + sabs (zy0, S_g * k) * sabs (zy0, S_g * k) ≤
        (S_g * k) * (S_g * k) ∧
      let zrat : ℂ := (((sval (zx0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) +
        (((sval (zy0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) * Complex.I
      ∀ i : Fin m, zrat ∉ place (region (polyOf v)) (gC i) := by
    by_cases hk0 : k = 0
    · subst hk0
      have hz0_eq : z0 = 0 := norm_le_zero_iff.mp (by simpa using hz0_norm)
      refine ⟨1, one_pos, 0, by omega, 0, by omega, by simp [sabs], ?_⟩
      dsimp only
      intro i
      have h0 : (((sval (0, 1 * 0) : ℝ) / (1 : ℕ) : ℝ) : ℂ) +
          (((sval (0, 1 * 0) : ℝ) / (1 : ℕ) : ℝ) : ℂ) * Complex.I = z0 := by
        rw [hz0_eq]; simp [sval]
      rw [h0]; exact hz0_out i
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      let t : ℝ := min (1 / 2) (ρz / (2 * (k : ℝ)))
      have htpos : 0 < t := by dsimp [t]; positivity
      let z1 : ℂ := ((1 - t : ℝ) : ℂ) * z0
      have hz1_norm : ‖z1‖ ≤ (1 - t) * (k : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [t]; linarith [min_le_left (1 / 2 : ℝ) (ρz / (2 * k))])]
        exact mul_le_mul_of_nonneg_left hz0_norm (by dsimp [t]; linarith [min_le_left (1 / 2 : ℝ) (ρz / (2 * k))])
      have hz1_dist : dist z1 z0 ≤ ρz / 2 := by
        rw [dist_eq_norm, show z1 - z0 = (((-t : ℝ)) : ℂ) * z0 by dsimp [z1]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith only [htpos]), neg_neg]
        have ht_le : t ≤ ρz / (2 * (k : ℝ)) := min_le_right _ _
        calc t * ‖z0‖ ≤ (ρz / (2 * (k : ℝ))) * (k : ℝ) :=
              mul_le_mul ht_le hz0_norm (norm_nonneg _) (by positivity)
          _ = ρz / 2 := by field_simp [hkpos.ne']
      let margin : ℝ := min (ρz / 4) (t * (k : ℝ) / 2)
      have hmpos : 0 < margin := by dsimp [margin]; positivity
      obtain ⟨S_g, hSg_gt⟩ := exists_nat_gt (4 / margin)
      have hSg_pos : 0 < S_g := by
        have : (0 : ℝ) < S_g := lt_trans (by positivity) hSg_gt
        exact_mod_cast this
      have hSg_r : (0 : ℝ) < S_g := by exact_mod_cast hSg_pos
      let zx0 : ℕ := ⌊(z1.re + k) * S_g⌋₊
      let zy0 : ℕ := ⌊(z1.im + k) * S_g⌋₊
      have hz1_re : |z1.re| ≤ (1 - t) * (k : ℝ) := (Complex.abs_re_le_norm z1).trans hz1_norm
      have hz1_im : |z1.im| ≤ (1 - t) * (k : ℝ) := (Complex.abs_im_le_norm z1).trans hz1_norm
      have htk : 0 ≤ t * (k : ℝ) := mul_nonneg htpos.le hkpos.le
      have hnnx : 0 ≤ (z1.re + k) * S_g :=
        mul_nonneg (by linarith only [(abs_le.mp hz1_re).1, htk]) hSg_r.le
      have hnny : 0 ≤ (z1.im + k) * S_g :=
        mul_nonneg (by linarith only [(abs_le.mp hz1_im).1, htk]) hSg_r.le
      have hzx0_lt : zx0 < 2 * S_g * k + 1 := by
        have hhi : z1.re + (k : ℝ) ≤ 2 * (k : ℝ) := by linarith only [(abs_le.mp hz1_re).2, htk]
        have hmul : (z1.re + (k : ℝ)) * S_g ≤ 2 * (k : ℝ) * S_g :=
          mul_le_mul_of_nonneg_right hhi hSg_r.le
        have hlt : (z1.re + k) * S_g < (2 * S_g * k + 1 : ℕ) := by
          push_cast; linarith only [hmul, mul_comm (S_g : ℝ) (k : ℝ)]
        exact (Nat.floor_lt' (by omega)).mpr hlt
      have hzy0_lt : zy0 < 2 * S_g * k + 1 := by
        have hhi : z1.im + (k : ℝ) ≤ 2 * (k : ℝ) := by linarith only [(abs_le.mp hz1_im).2, htk]
        have hmul : (z1.im + (k : ℝ)) * S_g ≤ 2 * (k : ℝ) * S_g :=
          mul_le_mul_of_nonneg_right hhi hSg_r.le
        have hlt : (z1.im + k) * S_g < (2 * S_g * k + 1 : ℕ) := by
          push_cast; linarith only [hmul, mul_comm (S_g : ℝ) (k : ℝ)]
        exact (Nat.floor_lt' (by omega)).mpr hlt
      let zrat : ℂ := (((sval (zx0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) +
        (((sval (zy0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) * Complex.I
      have hzrat_dist1 : ‖zrat - z1‖ < margin := by
        have hdx : |(zrat - z1).re| < 1 / (S_g : ℝ) := by
          have h1 := Nat.floor_le hnnx
          have h2 := Nat.lt_floor_add_one ((z1.re + k) * S_g)
          rw [abs_lt, Complex.sub_re]
          have hre : zrat.re = (zx0 : ℝ) / S_g - k := by
            simp only [zrat, sval, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
              add_zero]
            push_cast
            rw [sub_div, mul_div_cancel_left₀ (k : ℝ) hSg_r.ne']
          rw [hre]
          constructor
          · rw [← neg_div, div_lt_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (zx0 : ℝ) hSg_r.ne']
          · rw [lt_div_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (zx0 : ℝ) hSg_r.ne']
        have hdy : |(zrat - z1).im| < 1 / (S_g : ℝ) := by
          have h1 := Nat.floor_le hnny
          have h2 := Nat.lt_floor_add_one ((z1.im + k) * S_g)
          rw [abs_lt, Complex.sub_im]
          have him : zrat.im = (zy0 : ℝ) / S_g - k := by
            simp only [zrat, sval, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, zero_mul, mul_one,
              zero_add, add_zero]
            push_cast
            rw [sub_div, mul_div_cancel_left₀ (k : ℝ) hSg_r.ne']
          rw [him]
          constructor
          · rw [← neg_div, div_lt_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (zy0 : ℝ) hSg_r.ne']
          · rw [lt_div_iff₀ hSg_r]; nlinarith only [h1, h2, hSg_r, div_mul_cancel₀ (zy0 : ℝ) hSg_r.ne']
        have h2s : 2 / (S_g : ℝ) < margin := by
          rw [div_lt_iff₀ hSg_r]
          have := (div_lt_iff₀ hmpos).mp hSg_gt
          linarith
        calc ‖zrat - z1‖ ≤ |(zrat - z1).re| + |(zrat - z1).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ < 1 / S_g + 1 / S_g := add_lt_add hdx hdy
          _ = 2 / S_g := by ring
          _ < margin := h2s
      have hzrat_norm : ‖zrat‖ ≤ (k : ℝ) := by
        calc ‖zrat‖ = ‖(zrat - z1) + z1‖ := by ring_nf
          _ ≤ ‖zrat - z1‖ + ‖z1‖ := norm_add_le _ _
          _ ≤ margin + (1 - t) * (k : ℝ) := add_le_add hzrat_dist1.le hz1_norm
          _ ≤ t * (k : ℝ) / 2 + (1 - t) * (k : ℝ) := by linarith only [show margin ≤ t * (k : ℝ) / 2 from min_le_right _ _]
          _ ≤ (k : ℝ) := by linarith only [htk]
      have hzrat_sq : sabs (zx0, S_g * k) * sabs (zx0, S_g * k) +
          sabs (zy0, S_g * k) * sabs (zy0, S_g * k) ≤ (S_g * k) * (S_g * k) := by
        have hsqR : ‖zrat‖ ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg zrat) hzrat_norm 2
        rw [Complex.sq_norm, Complex.normSq_apply] at hsqR
        have hre : zrat.re = (sval (zx0, S_g * k) : ℝ) / S_g := by simp [zrat]
        have him : zrat.im = (sval (zy0, S_g * k) : ℝ) / S_g := by simp [zrat]
        rw [hre, him] at hsqR
        have h1 : |(sval (zx0, S_g * k) : ℝ)| = (sabs (zx0, S_g * k) : ℝ) := by
          exact_mod_cast (sabs_eq (zx0, S_g * k)).symm
        have h2 : |(sval (zy0, S_g * k) : ℝ)| = (sabs (zy0, S_g * k) : ℝ) := by
          exact_mod_cast (sabs_eq (zy0, S_g * k)).symm
        have hmul : (sval (zx0, S_g * k) : ℝ) ^ 2 + (sval (zy0, S_g * k) : ℝ) ^ 2 ≤
            ((S_g : ℝ) * (k : ℝ)) ^ 2 := by
          have h3 : ((sval (zx0, S_g * k) : ℝ) ^ 2 + (sval (zy0, S_g * k) : ℝ) ^ 2) / (S_g : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
            linarith [show (sval (zx0, S_g * k) : ℝ) / S_g * ((sval (zx0, S_g * k) : ℝ) / S_g) +
                (sval (zy0, S_g * k) : ℝ) / S_g * ((sval (zy0, S_g * k) : ℝ) / S_g) =
                ((sval (zx0, S_g * k) : ℝ) ^ 2 + (sval (zy0, S_g * k) : ℝ) ^ 2) / (S_g : ℝ) ^ 2 by ring]
          have := (div_le_iff₀ (sq_pos_of_pos hSg_r)).mp h3
          linarith [mul_pow (S_g : ℝ) (k : ℝ) 2]
        rw [← sq_abs (sval (zx0, S_g * k) : ℝ), ← sq_abs (sval (zy0, S_g * k) : ℝ), h1, h2] at hmul
        have hR' : ((sabs (zx0, S_g * k) * sabs (zx0, S_g * k) +
            sabs (zy0, S_g * k) * sabs (zy0, S_g * k) : ℕ) : ℝ) ≤
            (((S_g * k) * (S_g * k) : ℕ) : ℝ) := by
          push_cast; linarith [sq (sabs (zx0, S_g * k) : ℝ), sq (sabs (zy0, S_g * k) : ℝ),
            sq ((S_g : ℝ) * (k : ℝ))]
        exact_mod_cast hR'
      have hzrat_out : ∀ i : Fin m, zrat ∉ place (region (polyOf v)) (gC i) := by
        have hdist0 : dist zrat z0 < ρz := by
          calc dist zrat z0 ≤ dist zrat z1 + dist z1 z0 := dist_triangle _ _ _
            _ < margin + ρz / 2 := add_lt_add_of_lt_of_le (by rwa [dist_eq_norm]) hz1_dist
            _ ≤ ρz / 4 + ρz / 2 := by linarith [min_le_left (ρz / 4) (t * k / 2)]
            _ < ρz := by linarith
        have hnot := hballz hdist0
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hnot
        exact hnot
      exact ⟨S_g, hSg_pos, zx0, hzx0_lt, zy0, hzy0_lt, hzrat_sq, hzrat_out⟩
  obtain ⟨S_g, hSg_pos, zx0, hzx0_lt, zy0, hzy0_lt, hsq0, hzrat_out⟩ := hzrat_ex
  have hSg_r : (0 : ℝ) < S_g := by exact_mod_cast hSg_pos
  let zrat : ℂ := (((sval (zx0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) +
    (((sval (zy0, S_g * k) : ℝ) / S_g : ℝ) : ℂ) * Complex.I
  -- For every `i : Fin m` and every odd nonempty `σ`, `g_i⁻¹(zrat) ∉ ClosedCell v σ`,
  -- so some nontrivial line `a_w i σ < 2*n` separates strictly!
  have hsep_ex : ∀ (i : Fin m) (σ : ℕ), isOddNonempty v σ →
      ∃ a < 2 * n, lineNonTriv v a ∧
        if bitOn σ a then evalLine v a (starRingEnd ℂ (g i).1 * (zrat - (g i).2)) < 0
        else 0 < evalLine v a (starRingEnd ℂ (g i).1 * (zrat - (g i).2)) := by
    intro i σ hσ
    have hnot_cl : starRingEnd ℂ (g i).1 * (zrat - (g i).2) ∉ ClosedCell v σ := by
      intro hcl
      apply hzrat_out i
      have hmem_reg : starRingEnd ℂ (g i).1 * (zrat - (g i).2) ∈ region (polyOf v) := by
        rw [region_eq_biUnion_closedCell hn v]
        obtain ⟨h1, h2, h3⟩ := (isOddNonempty_iff hn v σ).mp hσ
        exact Set.mem_biUnion ⟨h1, h2, h3⟩ hcl
      refine ⟨starRingEnd ℂ (g i).1 * (zrat - (g i).2), hmem_reg, ?_⟩
      have hconj : ((g i).1 : ℂ) * starRingEnd ℂ (g i).1 = 1 := by
        apply Complex.ext
        · simp [hall_unit i, ← sq]
        · simp; ring
      change (g i).1 * (starRingEnd ℂ (g i).1 * (zrat - (g i).2)) + (g i).2 = zrat
      rw [← mul_assoc, hconj, one_mul, sub_add_cancel]
    unfold ClosedCell at hnot_cl
    simp only [mem_setOf_eq, not_forall] at hnot_cl
    obtain ⟨a, ha, hnt, hbad⟩ := hnot_cl
    refine ⟨a, ha, hnt, ?_⟩
    cases hb : bitOn σ a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, not_le] at hbad ⊢ <;> exact hbad
  choose aw haw_lt haw_nt haw_sign using hsep_ex
  -- Compute uniform positive slack `η > 0` across all `(i, σ)`.
  have hη_ex : ∃ η > (0 : ℝ), ∀ (i : Fin m) (σ : ℕ) (hσ : isOddNonempty v σ),
      if bitOn σ (aw i σ hσ) then
        evalLine v (aw i σ hσ) (starRingEnd ℂ (g i).1 * (zrat - (g i).2)) < -η
      else
        η < evalLine v (aw i σ hσ) (starRingEnd ℂ (g i).1 * (zrat - (g i).2)) := by
    let S_idx : Finset (Fin m × ℕ) :=
      (Finset.univ ×ˢ Finset.range (2 ^ (2 * n))).filter fun p => isOddNonempty v p.2
    by_cases hSne : S_idx.Nonempty
    · let mag (p : Fin m × ℕ) : ℝ :=
        if hσ : isOddNonempty v p.2 then
          |evalLine v (aw p.1 p.2 hσ) (starRingEnd ℂ (g p.1).1 * (zrat - (g p.1).2))|
        else 1
      obtain ⟨pmin, hpmin, hle_min⟩ := Finset.exists_min_image S_idx mag hSne
      have hp_pos : 0 < mag pmin := by
        have hσ := (Finset.mem_filter.mp hpmin).2
        simp only [mag, dif_pos hσ]
        have hs := haw_sign pmin.1 pmin.2 hσ
        cases hb : bitOn pmin.2 (aw pmin.1 pmin.2 hσ) <;>
          simp only [hb, ↓reduceIte, Bool.false_eq_true] at hs
        · exact abs_pos.mpr hs.ne'
        · exact abs_pos.mpr hs.ne
      refine ⟨mag pmin / 2, by positivity, fun i σ hσ => ?_⟩
      have hmem : (i, σ) ∈ S_idx := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hσ.1⟩, hσ⟩
      have hle := hle_min (i, σ) hmem
      simp only [mag, dif_pos hσ] at hle
      have hs := haw_sign i σ hσ
      cases hb : bitOn σ (aw i σ hσ) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      · rw [abs_of_pos hs] at hle; linarith
      · rw [abs_of_neg hs] at hle; linarith
    · refine ⟨1, one_pos, fun i σ hσ => ?_⟩
      have hmem : (i, σ) ∈ S_idx := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hσ.1⟩, hσ⟩
      exact False.elim (hSne ⟨_, hmem⟩)
  obtain ⟨η, hηpos, hη⟩ := hη_ex
  -- Open neighborhood around `g` keeping slack `> η / 2`.
  have hopen_g : IsOpen {g' : Fin m → ℂ × ℂ |
      ∀ (i : Fin m) (σ : ℕ) (hσ : isOddNonempty v σ),
        if bitOn σ (aw i σ hσ) then
          evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2)) < -(η / 2)
        else
          η / 2 < evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2))} := by
    have heq : {g' : Fin m → ℂ × ℂ |
        ∀ (i : Fin m) (σ : ℕ) (hσ : isOddNonempty v σ),
          if bitOn σ (aw i σ hσ) then
            evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2)) < -(η / 2)
          else
            η / 2 < evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2))} =
        ⋂ (p : Fin m × Fin (2 ^ (2 * n))),
          {g' : Fin m → ℂ × ℂ | ∀ hσ : isOddNonempty v p.2.1,
            if bitOn p.2.1 (aw p.1 p.2.1 hσ) then
              evalLine v (aw p.1 p.2.1 hσ) (starRingEnd ℂ (g' p.1).1 * (zrat - (g' p.1).2)) < -(η / 2)
            else
              η / 2 < evalLine v (aw p.1 p.2.1 hσ) (starRingEnd ℂ (g' p.1).1 * (zrat - (g' p.1).2))} := by
      ext g'; simp only [mem_iInter, mem_setOf_eq]
      exact ⟨fun h p hσ => h p.1 p.2.1 hσ, fun h i σ hσ => h (i, ⟨σ, hσ.1⟩) hσ⟩
    rw [heq]
    refine isOpen_iInter_of_finite fun p => ?_
    by_cases hσ : isOddNonempty v p.2.1
    · have hcont : Continuous (fun g' : Fin m → ℂ × ℂ =>
          evalLine v (aw p.1 p.2.1 hσ) (starRingEnd ℂ (g' p.1).1 * (zrat - (g' p.1).2))) := by
        unfold evalLine; fun_prop
      cases hb : bitOn p.2.1 (aw p.1 p.2.1 hσ)
      · simpa [hσ, hb] using isOpen_lt continuous_const hcont
      · simpa [hσ, hb] using isOpen_lt hcont continuous_const
    · simp [hσ]
  have hg_in_open : g ∈ {g' : Fin m → ℂ × ℂ |
      ∀ (i : Fin m) (σ : ℕ) (hσ : isOddNonempty v σ),
        if bitOn σ (aw i σ hσ) then
          evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2)) < -(η / 2)
        else
          η / 2 < evalLine v (aw i σ hσ) (starRingEnd ℂ (g' i).1 * (zrat - (g' i).2))} := by
    intro i σ hσ
    have h := hη i σ hσ
    cases hb : bitOn σ (aw i σ hσ) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> linarith
  obtain ⟨r_g, hr_g, hball_g⟩ := Metric.isOpen_iff.mp hopen_g g hg_in_open
  let maxAB : ℕ := (Finset.range (2 * n)).sup (fun a => sabs (lineA v a) + sabs (lineB v a)) + 1
  obtain ⟨D_g, hDg_gt⟩ := exists_nat_gt (4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) / η)
  have hDg_pos : 0 < D_g := by
    have : (0 : ℝ) < D_g := lt_trans (by positivity) hDg_gt
    exact_mod_cast this
  refine ⟨r_g, hr_g, D_g, hDg_pos, S_g, hSg_pos, ?_⟩
  intro D hD S hSdvd hSpos code hcode ⟨g', hg'b, hg'box⟩
  have hDpos : 0 < D := lt_of_lt_of_le hDg_pos hD
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hSpos
  obtain ⟨qS, hqS⟩ := hSdvd
  have hqS_pos : 0 < qS := by
    rcases Nat.eq_zero_or_pos qS with rfl | hp
    · simp at hqS; omega
    · exact hp
  let zxS : ℕ := zx0 * qS
  let zyS : ℕ := zy0 * qS
  have hzxS_lt : zxS < 2 * S * k + 1 := by
    have h1 : zx0 ≤ 2 * S_g * k := by omega
    have h2 : zx0 * qS ≤ (2 * S_g * k) * qS := Nat.mul_le_mul_right qS h1
    have h3 : (2 * S_g * k) * qS = 2 * S * k := by rw [hqS]; ring
    omega
  have hzyS_lt : zyS < 2 * S * k + 1 := by
    have h1 : zy0 ≤ 2 * S_g * k := by omega
    have h2 : zy0 * qS ≤ (2 * S_g * k) * qS := Nat.mul_le_mul_right qS h1
    have h3 : (2 * S_g * k) * qS = 2 * S * k := by rw [hqS]; ring
    omega
  have hsqS : sabs (zxS, S * k) * sabs (zxS, S * k) +
      sabs (zyS, S * k) * sabs (zyS, S * k) ≤ (S * k) * (S * k) := by
    have hscale (a b : ℕ) : sabs (a * qS, b * qS) = sabs (a, b) * qS := by
      simp only [sabs, ← Nat.sub_mul, ← Nat.add_mul]
    have h1 : (zxS, S * k) = (zx0 * qS, (S_g * k) * qS) := by
      rw [hqS]; congr 1; ring
    have h2 : (zyS, S * k) = (zy0 * qS, (S_g * k) * qS) := by
      rw [hqS]; congr 1; ring
    rw [h1, h2, hscale, hscale, hqS]
    calc sabs (zx0, S_g * k) * qS * (sabs (zx0, S_g * k) * qS) +
            sabs (zy0, S_g * k) * qS * (sabs (zy0, S_g * k) * qS)
        = (sabs (zx0, S_g * k) * sabs (zx0, S_g * k) +
            sabs (zy0, S_g * k) * sabs (zy0, S_g * k)) * (qS * qS) := by ring
      _ ≤ (S_g * k) * (S_g * k) * (qS * qS) := Nat.mul_le_mul_right _ hsq0
      _ = (S_g * qS * k) * (S_g * qS * k) := by ring
  have hzrat_eq : zrat = (((sval (zxS, S * k) : ℝ) / S : ℝ) : ℂ) +
      (((sval (zyS, S * k) : ℝ) / S : ℝ) : ℂ) * Complex.I := by
    have hqSr : (qS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqS_pos.ne'
    have hre_eq : (sval (zx0, S_g * k) : ℝ) / S_g = (sval (zxS, S * k) : ℝ) / S := by
      simp only [sval, zxS, hqS]; push_cast; field_simp [hSg_r.ne', hqSr]
    have him_eq : (sval (zy0, S_g * k) : ℝ) / S_g = (sval (zyS, S * k) : ℝ) / S := by
      simp only [sval, zyS, hqS]; push_cast; field_simp [hSg_r.ne', hqSr]
    simp only [zrat, hre_eq, him_eq]
  have hz_abs : |(sval (zxS, S * k) : ℝ) / S| ≤ R_w ∧
      |(sval (zyS, S * k) : ℝ) / S| ≤ R_w := by
    have hk_le : (k : ℝ) ≤ R_w := by dsimp [R_w, wBound, R_t, transBound]; push_cast; linarith
    have hkS_le : (k : ℝ) * S ≤ R_w * S := mul_le_mul_of_nonneg_right hk_le hSr.le
    have hcomm : (S : ℝ) * k = (k : ℝ) * S := mul_comm _ _
    constructor <;> rw [abs_le]
    · constructor
      · rw [le_div_iff₀ hSr]; simp only [sval]; push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) zxS, hkS_le, hcomm]
      · rw [div_le_iff₀ hSr]; simp only [sval]; push_cast
        have hzx : (zxS : ℝ) ≤ 2 * (S : ℝ) * (k : ℝ) := by exact_mod_cast (show zxS ≤ 2 * S * k by omega)
        linarith only [hzx, hkS_le, hcomm]
    · constructor
      · rw [le_div_iff₀ hSr]; simp only [sval]; push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) zyS, hkS_le, hcomm]
      · rw [div_le_iff₀ hSr]; simp only [sval]; push_cast
        have hzy : (zyS : ℝ) ≤ 2 * (S : ℝ) * (k : ℝ) := by exact_mod_cast (show zyS ≤ 2 * S * k by omega)
        linarith only [hzy, hkS_le, hcomm]
  have hbox_lt (idx : Fin m) :
      (getBox R_t D code idx.1).1 < 2 * D ∧ (getBox R_t D code idx.1).2.1 < 2 * D ∧
      (getBox R_t D code idx.1).2.2.1 < 2 * R_t * D ∧
      (getBox R_t D code idx.1).2.2.2 < 2 * R_t * D := by
    unfold getBox unpackBox
    exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  refine Or.inr (Or.inr ⟨zxS, hzxS_lt, zyS, hzyS_lt, hsqS, fun i hi σ hσlt hσ => ?_⟩)
  let idx : Fin m := ⟨i, hi⟩
  let a := aw idx σ hσ
  refine ⟨a, haw_lt idx σ hσ, haw_nt idx σ hσ, ?_⟩
  have hdiff := evalLine_inBox_diff (a := a) hDpos hSpos (hbox_lt idx) (hg'box idx) hz_abs
  dsimp only at hdiff
  rw [← hzrat_eq] at hdiff
  have hden : 0 < (D : ℝ) ^ 2 * S := by positivity
  have herr_small : 2 * ((boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S)) < η / 2 := by
    have hAB : (sabs (lineA v a) + sabs (lineB v a) : ℝ) < (maxAB : ℝ) := by
      have hle := Finset.le_sup (f := fun b => sabs (lineA v b) + sabs (lineB v b))
        (Finset.mem_range.mpr (haw_lt idx σ hσ))
      exact_mod_cast Nat.lt_succ_of_le hle
    have hDr_ge : (D_g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hD_big : 4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) / η < D := lt_of_lt_of_le hDg_gt hDr_ge
    have h1 : 4 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2)) < η * D := by
      have hlt1 : 4 * (maxAB : ℝ) * (4 * (R_w : ℝ) + 2) < D * η := (div_lt_iff₀ hηpos).mp hD_big
      have hle1 : (sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (4 * (R_w : ℝ) + 2)) ≤
          (maxAB : ℝ) * (4 * (4 * (R_w : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right hAB.le (by positivity)
      linarith only [hle1, hlt1, mul_comm (D : ℝ) η]
    have heq_err : (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) =
        ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2)) / D := by
      simp only [boxLineErr, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      field_simp [hDr.ne', hSr.ne']
    rw [heq_err, show 2 * (((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2)) / D) =
        (4 * ((sabs (lineA v a) + sabs (lineB v a) : ℝ) * (4 * (R_w : ℝ) + 2))) / (2 * D) by ring]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [h1]
  have hs_a : if bitOn σ a then
      evalLine v a (starRingEnd ℂ (g' idx).1 * (zrat - (g' idx).2)) < -(η / 2)
    else η / 2 < evalLine v a (starRingEnd ℂ (g' idx).1 * (zrat - (g' idx).2)) :=
    hball_g hg'b idx σ hσ
  change |evalLine v a (starRingEnd ℂ (g' idx).1 * (zrat - (g' idx).2)) -
      (sval (boxLineEvalNum v a R_t D S (getBox R_t D code i) (zxS, S * k) (zyS, S * k)) : ℝ) /
        ((D : ℝ) ^ 2 * S)| ≤
      (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) at hdiff
  cases hb : bitOn σ a <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hs_a ⊢
  · have hgt : (boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S) <
        (sval (boxLineEvalNum v a R_t D S (getBox R_t D code i) (zxS, S * k) (zyS, S * k)) : ℝ) /
        ((D : ℝ) ^ 2 * S) := by
      linarith only [(abs_le.mp hdiff).2, hs_a, herr_small]
    rw [div_lt_div_iff_of_pos_right hden] at hgt
    refine (slt_iff _ _).mpr ?_
    have h2 : sval (boxLineErr v a R_w D S, 0) = (boxLineErr v a R_w D S : ℤ) := by simp [sval]
    rw [h2]; exact_mod_cast hgt
  · have hlt : (sval (boxLineEvalNum v a R_t D S (getBox R_t D code i) (zxS, S * k) (zyS, S * k)) : ℝ) /
        ((D : ℝ) ^ 2 * S) < -((boxLineErr v a R_w D S : ℝ) / ((D : ℝ) ^ 2 * S)) := by
      linarith only [(abs_le.mp hdiff).1, hs_a, herr_small]
    rw [← neg_div, div_lt_div_iff_of_pos_right hden] at hlt
    refine (slt_iff _ _).mpr ?_
    have h2 : sval (0, boxLineErr v a R_w D S) = -(boxLineErr v a R_w D S : ℤ) := by simp [sval]
    rw [h2]; exact_mod_cast hlt

private lemma refutation_local_offCircle (v : Fin n → ℕ × ℕ) (k m : ℕ)
    (g : Fin m → ℂ × ℂ)
    (hall_unit : ¬ ∀ i : Fin m, (g i).1.re ^ 2 + (g i).1.im ^ 2 = 1) :
    ∃ r > (0 : ℝ), ∃ D_g > 0, ∃ S_g > 0,
      ∀ D ≥ D_g, ∀ S : ℕ, S_g ∣ S → 0 < S →
        ∀ code < (cellBase (transBound v k) D) ^ m,
          (∃ g' ∈ Metric.ball g r, ∀ i : Fin m,
            inBox (transBound v k) D (getBox (transBound v k) D code i.1) (g' i).1 (g' i).2) →
          isBadCell v k D S m code := by
  set R_t := transBound v k
  have hRt_pos : 0 < R_t := by dsimp [R_t, transBound]; omega
  push Not at hall_unit
  obtain ⟨i, hi_ne⟩ := hall_unit
  let η : ℝ := |(g i).1.re ^ 2 + (g i).1.im ^ 2 - 1|
  have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hi_ne)
  have hopen_u : IsOpen {g' : Fin m → ℂ × ℂ |
      η / 2 < |(g' i).1.re ^ 2 + (g' i).1.im ^ 2 - 1|} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨r_g, hr_g, hball_g⟩ := Metric.isOpen_iff.mp hopen_u g (by dsimp [η]; linarith)
  obtain ⟨D_g, hDg_gt⟩ := exists_nat_gt (16 / η)
  have hDg_pos : 0 < D_g := by
    have : (0 : ℝ) < D_g := lt_trans (by positivity) hDg_gt
    exact_mod_cast this
  refine ⟨r_g, hr_g, D_g, hDg_pos, 1, one_pos, ?_⟩
  intro D hD S _ _ code _ ⟨g', hg'b, hg'box⟩
  have hDpos : 0 < D := lt_of_lt_of_le hDg_pos hD
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  refine Or.inl ⟨i.1, i.2, ?_⟩
  set box := getBox R_t D code i.1
  have hbi := hg'box i
  have hcoord (idx : ℕ) (x : ℝ)
      (hlo : (-1 : ℝ) + (idx : ℝ) / D ≤ x) (hhi : x ≤ (-1 : ℝ) + ((idx : ℝ) + 1) / D)
      (hidx : idx < 2 * D) :
      let lo := if idx < D then D - (idx + 1) else idx - D
      let hi := if idx < D then D - idx else idx + 1 - D
      (lo : ℝ) / D ≤ |x| ∧ |x| ≤ (hi : ℝ) / D ∧ hi = lo + 1 ∧ hi ≤ D := by
    by_cases hlt : idx < D
    · simp only [if_pos hlt]
      have hle1 : idx + 1 ≤ D := hlt
      have hle2 : idx ≤ D := by omega
      have hx0 : x ≤ 0 := by
        have : ((idx : ℝ) + 1) / D ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hle1)
        linarith
      rw [abs_of_nonpos hx0, Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, by omega, by omega⟩ <;> rw [sub_div, div_self hDr.ne'] <;> linarith
    · simp only [if_neg hlt]
      have hge : D ≤ idx := by omega
      have hge1 : D ≤ idx + 1 := by omega
      have hx0 : 0 ≤ x := by
        have : (1 : ℝ) ≤ (idx : ℝ) / D := (one_le_div hDr).mpr (by exact_mod_cast hge)
        linarith
      rw [abs_of_nonneg hx0, Nat.cast_sub hge, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, by omega, by omega⟩ <;> rw [sub_div, div_self hDr.ne'] <;> linarith
  have hbox1 : box.1 < 2 * D := by dsimp only [box, getBox, unpackBox]; exact Nat.mod_lt _ (by omega)
  have hbox2 : box.2.1 < 2 * D := by dsimp only [box, getBox, unpackBox]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hcl, hch, hceq, hcle⟩ := hcoord box.1 (g' i).1.re hbi.1 hbi.2.1 hbox1
  obtain ⟨hsl, hsh, hseq, hsle⟩ := hcoord box.2.1 (g' i).1.im hbi.2.2.1 hbi.2.2.2.1 hbox2
  set clo := if box.1 < D then D - (box.1 + 1) else box.1 - D
  set chi := if box.1 < D then D - box.1 else box.1 + 1 - D
  set slo := if box.2.1 < D then D - (box.2.1 + 1) else box.2.1 - D
  set shi := if box.2.1 < D then D - box.2.1 else box.2.1 + 1 - D
  have hgap : ((chi : ℝ) ^ 2 + (shi : ℝ) ^ 2) / (D : ℝ) ^ 2 -
      ((clo : ℝ) ^ 2 + (slo : ℝ) ^ 2) / (D : ℝ) ^ 2 ≤ 4 / (D : ℝ) := by
    have h1 : (chi : ℝ) ^ 2 - (clo : ℝ) ^ 2 ≤ 2 * (D : ℝ) := by
      have : (chi : ℝ) = (clo : ℝ) + 1 := by exact_mod_cast hceq
      have : (chi : ℝ) ≤ D := by exact_mod_cast hcle
      nlinarith [Nat.cast_nonneg (α := ℝ) clo]
    have h2 : (shi : ℝ) ^ 2 - (slo : ℝ) ^ 2 ≤ 2 * (D : ℝ) := by
      have : (shi : ℝ) = (slo : ℝ) + 1 := by exact_mod_cast hseq
      have : (shi : ℝ) ≤ D := by exact_mod_cast hsle
      nlinarith [Nat.cast_nonneg (α := ℝ) slo]
    rw [← sub_div, div_le_iff₀ (sq_pos_of_pos hDr)]
    have : 4 / (D : ℝ) * (D : ℝ) ^ 2 = 4 * (D : ℝ) := by field_simp [hDr.ne']
    linarith
  have hsand1 : ((clo : ℝ) ^ 2 + (slo : ℝ) ^ 2) / (D : ℝ) ^ 2 ≤
      (g' i).1.re ^ 2 + (g' i).1.im ^ 2 := by
    have h1 : ((clo : ℝ) / D) ^ 2 ≤ (g' i).1.re ^ 2 := by
      rw [← sq_abs (g' i).1.re]; exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (α := ℝ) clo) hDr.le) hcl 2
    have h2 : ((slo : ℝ) / D) ^ 2 ≤ (g' i).1.im ^ 2 := by
      rw [← sq_abs (g' i).1.im]; exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg (α := ℝ) slo) hDr.le) hsl 2
    linarith [div_pow (clo : ℝ) (D : ℝ) 2, div_pow (slo : ℝ) (D : ℝ) 2,
      add_div ((clo : ℝ) ^ 2) ((slo : ℝ) ^ 2) ((D : ℝ) ^ 2)]
  have hsand2 : (g' i).1.re ^ 2 + (g' i).1.im ^ 2 ≤
      ((chi : ℝ) ^ 2 + (shi : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
    have h1 : (g' i).1.re ^ 2 ≤ ((chi : ℝ) / D) ^ 2 := by
      rw [← sq_abs (g' i).1.re]; exact pow_le_pow_left₀ (abs_nonneg _) hch 2
    have h2 : (g' i).1.im ^ 2 ≤ ((shi : ℝ) / D) ^ 2 := by
      rw [← sq_abs (g' i).1.im]; exact pow_le_pow_left₀ (abs_nonneg _) hsh 2
    linarith [div_pow (chi : ℝ) (D : ℝ) 2, div_pow (shi : ℝ) (D : ℝ) 2,
      add_div ((chi : ℝ) ^ 2) ((shi : ℝ) ^ 2) ((D : ℝ) ^ 2)]
  have h4D : 4 / (D : ℝ) < η / 2 := by
    have hDr_ge : (D_g : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hDg_gt hDr_ge)
    rw [div_lt_iff₀ hDr]; linarith
  have hfar : η / 2 < |(g' i).1.re ^ 2 + (g' i).1.im ^ 2 - 1| := hball_g hg'b
  unfold boxOffCircle
  dsimp only
  rcases lt_or_ge ((g' i).1.re ^ 2 + (g' i).1.im ^ 2) 1 with hlt | hge
  · left
    rw [abs_of_neg (by linarith)] at hfar
    have hchi_lt : ((chi : ℝ) ^ 2 + (shi : ℝ) ^ 2) / (D : ℝ) ^ 2 < 1 := by linarith
    have hR : (chi * chi + shi * shi : ℝ) < (D * D : ℝ) := by
      have := (div_lt_one (sq_pos_of_pos hDr)).mp hchi_lt
      linarith [sq (chi : ℝ), sq (shi : ℝ), sq (D : ℝ)]
    exact_mod_cast hR
  · right
    rw [abs_of_nonneg (by linarith)] at hfar
    have hclo_gt : 1 < ((clo : ℝ) ^ 2 + (slo : ℝ) ^ 2) / (D : ℝ) ^ 2 := by linarith
    have hR : (D * D : ℝ) < (clo * clo + slo * slo : ℝ) := by
      have := (one_lt_div (sq_pos_of_pos hDr)).mp hclo_gt
      linarith [sq (clo : ℝ), sq (slo : ℝ), sq (D : ℝ)]
    exact_mod_cast hR

/-- Completeness of `RefutationCert` via compactness of `([-1, 1]² × [-R_t, R_t]²)^m`. -/
private lemma refutationCert_complete (hn : 0 < n) (v : Fin n → ℕ × ℕ)
    (hfail : ¬ (¬ Collinear ℝ (Set.range (polyOf v).vertices) ∧
      ∀ k : ℕ, ∃ G : Set (Circle × ℂ), G.Finite ∧
        G.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)) ∧
        ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region (polyOf v)) g)) :
    ∃ c : Cert, RefutationCert v c := by
  by_cases hcol : IsCollinearV v
  · exact ⟨(0, 0, 0, 0, 0, 0), Or.inl hcol⟩
  by_cases hemp : RegionEmptyV v
  · exact ⟨(0, 0, 0, 0, 0, 0), Or.inr (Or.inl hemp)⟩
  -- Non-collinear and nonempty region: pick a failed radius `k` and a ball witness.
  have hnc : ¬ Collinear ℝ (Set.range (polyOf v).vertices) :=
    fun h => hcol ((collinear_iff_isCollinearV hn v).mp h)
  have hex_k : ∃ k : ℕ, ¬ ∃ G : Set (Circle × ℂ), G.Finite ∧
      G.PairwiseDisjoint (fun g => interior (place (region (polyOf v)) g)) ∧
      ∀ z : ℂ, ‖z‖ ≤ (k : ℝ) → z ∈ ⋃ g ∈ G, place (region (polyOf v)) g := by
    by_contra hall
    push Not at hall
    exact hfail ⟨hnc, hall⟩
  obtain ⟨k, hk_fail⟩ := hex_k
  -- Extract a ball witness `(σ0, idx0, rden)` from `¬ RegionEmptyV v`.
  have hball_ex : ∃ σ0 idx0 rden, ballWitnessOk v σ0 idx0 rden := by
    unfold RegionEmptyV at hemp
    push Not at hemp
    obtain ⟨σ0, hσ0, hne⟩ := hemp
    obtain ⟨_, hodd, idx0, hidx0, hpt⟩ := hne
    let needed : ℕ :=
      (Finset.range (2 * n)).sup (fun j =>
        (sabs (lineA v j) + sabs (lineB v j)) * (testPtCoords v idx0).1.2 *
          (testPtCoords v idx0).2.2) + 1
    refine ⟨σ0, idx0, needed, hσ0, hodd, hidx0, by omega, hpt, ?_⟩
    intro j hj hnt
    have hev_ne : sval (evalLineRatNum v j (testPtCoords v idx0)) ≠ 0 := by
      have hlj := hpt.2 j hj hnt
      cases hb : bitOn σ0 j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hlj
      · exact ((slt_iff _ _).mp hlj).ne
      · exact ((slt_iff _ _).mp hlj).ne'
    have hge1 : 1 ≤ sabs (evalLineRatNum v j (testPtCoords v idx0)) := by
      have := sabs_eq (evalLineRatNum v j (testPtCoords v idx0))
      have : 0 < |sval (evalLineRatNum v j (testPtCoords v idx0))| := abs_pos.mpr hev_ne
      omega
    have hsup : (sabs (lineA v j) + sabs (lineB v j)) * (testPtCoords v idx0).1.2 *
        (testPtCoords v idx0).2.2 < needed := by
      have := Finset.le_sup (f := fun j =>
        (sabs (lineA v j) + sabs (lineB v j)) * (testPtCoords v idx0).1.2 *
          (testPtCoords v idx0).2.2) (Finset.mem_range.mpr hj)
      omega
    exact lt_of_lt_of_le hsup (Nat.le_mul_of_pos_left needed hge1)
  obtain ⟨σ0, idx0, rden, hbw⟩ := hball_ex
  set R_t := transBound v k
  set R_w := wBound v k
  have hRt_pos : 0 < R_t := by dsimp [R_t, transBound]; omega
  -- For each `m ≤ maxTiles v k rden`, compactness of `Q_m` yields `D_m, S_m` certifying all cells.
  have hcomp_m : ∀ m ≤ maxTiles v k rden, ∃ D_m > 0, ∃ S_m > 0,
      ∀ D ≥ D_m, ∀ S : ℕ, S_m ∣ S → 0 < S →
        ∀ code < (cellBase R_t D) ^ m, isBadCell v k D S m code := by
    intro m _
    let Q1 : Set (ℂ × ℂ) :=
      {p | p.1.re ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1.im ∈ Set.Icc (-1 : ℝ) 1 ∧
        p.2.re ∈ Set.Icc (-(R_t : ℝ)) (R_t : ℝ) ∧ p.2.im ∈ Set.Icc (-(R_t : ℝ)) (R_t : ℝ)}
    have hQ1_comp : IsCompact Q1 := by
      let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ × ℂ :=
        fun q => ((q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I, (q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I)
      have hφ_cont : Continuous φ :=
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul continuous_const)).prodMk
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const))
      have hQ1_eq : Q1 = φ '' ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ
          (Set.Icc (-(R_t : ℝ)) (R_t : ℝ) ×ˢ Set.Icc (-(R_t : ℝ)) (R_t : ℝ))) := by
        ext ⟨u, t⟩
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨((u.re, u.im), (t.re, t.im)), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
          exact Prod.ext (Complex.re_add_im u) (Complex.re_add_im t)
        · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩
          rw [← heq]
          simp only [Q1, φ, mem_setOf_eq, mem_Icc, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
          exact ⟨h1, h2, h3, h4⟩
      rw [hQ1_eq]
      exact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).image hφ_cont
    let Qm : Set (Fin m → ℂ × ℂ) := Set.univ.pi (fun _ => Q1)
    have hQm_comp : IsCompact Qm := isCompact_univ_pi (fun _ => hQ1_comp)
    -- For every configuration `g ∈ Qm`, find an open neighborhood and thresholds `(δ, D_g, S_g)`
    -- such that any box of resolution `D ≥ D_g` meeting that neighborhood is certified bad.
    have hlocal : ∀ g ∈ Qm, ∃ r > (0 : ℝ), ∃ D_g > 0, ∃ S_g > 0,
        ∀ D ≥ D_g, ∀ S : ℕ, S_g ∣ S → 0 < S →
          ∀ code < (cellBase R_t D) ^ m,
            (∃ g' ∈ Metric.ball g r, ∀ i : Fin m, inBox R_t D (getBox R_t D code i.1) (g' i).1 (g' i).2) →
            isBadCell v k D S m code := by
      intro g hg
      by_cases hall_unit : ∀ i : Fin m, (g i).1.re ^ 2 + (g i).1.im ^ 2 = 1
      · by_cases hov : ∃ i j : Fin m, i < j ∧
            (interior (place (region (polyOf v)) (toCircleCfg g hall_unit i)) ∩
              interior (place (region (polyOf v)) (toCircleCfg g hall_unit j))).Nonempty
        · exact refutation_local_overlap hn v k m g hg hall_unit hov
        · exact refutation_local_uncovered hn v k m hk_fail g hall_unit hov
      · exact refutation_local_offCircle v k m g hall_unit
    -- Extract a finite subcover of `Qm` via `IsCompact.elim_nhds_subcover`.
    classical
    choose r_loc hr_loc D_loc hD_loc S_loc hS_loc hcert_loc using hlocal
    let U_cov (g : Fin m → ℂ × ℂ) : Set (Fin m → ℂ × ℂ) :=
      if hg : g ∈ Qm then Metric.ball g (r_loc g hg / 2) else Set.univ
    have hU_nhds : ∀ g ∈ Qm, U_cov g ∈ nhds g := fun g hg => by
      simp only [U_cov, dif_pos hg]
      exact Metric.ball_mem_nhds g (half_pos (hr_loc g hg))
    obtain ⟨t_fin, ht_sub, ht_cov⟩ := hQm_comp.elim_nhds_subcover U_cov hU_nhds
    let D_m : ℕ :=
      max 1 (t_fin.sup fun g => if hg : g ∈ Qm then D_loc g hg else 1)
    let S_m : ℕ := ∏ g ∈ t_fin, if hg : g ∈ Qm then S_loc g hg else 1
    have hDm_pos : 0 < D_m := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hSm_pos : 0 < S_m := Finset.prod_pos fun g _ => by
      split_ifs with hg
      · exact hS_loc g hg
      · exact one_pos
    refine ⟨D_m, hDm_pos, S_m, hSm_pos, ?_⟩
    intro D hD S hSdvd hSpos code hcode
    -- Pick the corner `g0 ∈ Qm` of `code`; it lies in `Metric.ball g (r_loc g / 2)` for some `g ∈ t_fin`.
    let g0 : Fin m → ℂ × ℂ := fun i =>
      let b := getBox R_t D code i.1
      (((((-1 : ℝ) + (b.1 : ℝ) / D) : ℝ) : ℂ) + ((((-1 : ℝ) + (b.2.1 : ℝ) / D) : ℝ) : ℂ) * Complex.I,
       ((((-(R_t : ℝ)) + (b.2.2.1 : ℝ) / D) : ℝ) : ℂ) + ((((-(R_t : ℝ)) + (b.2.2.2 : ℝ) / D) : ℝ) : ℂ) * Complex.I)
    have hDpos : 0 < D := lt_of_lt_of_le hDm_pos hD
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hg0_in_Qm : g0 ∈ Qm := by
      intro i _
      have hb1 : (getBox R_t D code i.1).1 < 2 * D := by unfold getBox unpackBox; exact Nat.mod_lt _ (by omega)
      have hb2 : (getBox R_t D code i.1).2.1 < 2 * D := by unfold getBox unpackBox; exact Nat.mod_lt _ (by omega)
      have hb3 : (getBox R_t D code i.1).2.2.1 < 2 * R_t * D := by unfold getBox unpackBox; exact Nat.mod_lt _ (by positivity)
      have hb4 : (getBox R_t D code i.1).2.2.2 < 2 * R_t * D := by unfold getBox unpackBox; exact Nat.mod_lt _ (by positivity)
      have h1 : ((getBox R_t D code i.1).1 : ℝ) / D ≤ 2 := (div_le_iff₀ hDr).mpr (by exact_mod_cast hb1.le)
      have h2 : ((getBox R_t D code i.1).2.1 : ℝ) / D ≤ 2 := (div_le_iff₀ hDr).mpr (by exact_mod_cast hb2.le)
      have h3 : ((getBox R_t D code i.1).2.2.1 : ℝ) / D ≤ 2 * (R_t : ℝ) := (div_le_iff₀ hDr).mpr (by exact_mod_cast hb3.le)
      have h4 : ((getBox R_t D code i.1).2.2.2 : ℝ) / D ≤ 2 * (R_t : ℝ) := (div_le_iff₀ hDr).mpr (by exact_mod_cast hb4.le)
      simp only [Q1, g0, mem_setOf_eq, mem_Icc, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      refine ⟨⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (getBox R_t D code i.1).1) hDr.le], by linarith⟩,
        ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (getBox R_t D code i.1).2.1) hDr.le], by linarith⟩,
        ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (getBox R_t D code i.1).2.2.1) hDr.le], by linarith⟩,
        ⟨by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (getBox R_t D code i.1).2.2.2) hDr.le], by linarith⟩⟩
    have hg0_inBox (i : Fin m) : inBox R_t D (getBox R_t D code i.1) (g0 i).1 (g0 i).2 := by
      simp only [inBox, g0, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        add_zero, zero_add]
      refine ⟨le_rfl, ?_, le_rfl, ?_, le_rfl, ?_, le_rfl, ?_⟩ <;>
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hDr.le)
    obtain ⟨g, hgt, hg0_u⟩ := Set.mem_iUnion₂.mp (ht_cov hg0_in_Qm)
    have hgm : g ∈ Qm := ht_sub g hgt
    simp only [U_cov, dif_pos hgm] at hg0_u
    have hD_ge : D_loc g hgm ≤ D := by
      have h1 : D_loc g hgm ≤ t_fin.sup (fun x => if hx : x ∈ Qm then D_loc x hx else 1) := by
        simpa [hgm] using Finset.le_sup (f := fun x => if hx : x ∈ Qm then D_loc x hx else 1) hgt
      exact h1.trans ((le_max_right _ _).trans hD)
    have hS_dvd : S_loc g hgm ∣ S := by
      have h1 : S_loc g hgm ∣ S_m := by
        simpa [hgm] using Finset.dvd_prod_of_mem (fun x => if hx : x ∈ Qm then S_loc x hx else 1) hgt
      exact h1.trans hSdvd
    have hg0_ball : g0 ∈ Metric.ball g (r_loc g hgm) :=
      Metric.ball_subset_ball (by linarith [hr_loc g hgm]) hg0_u
    exact hcert_loc g hgm D hD_ge S hS_dvd hSpos code hcode ⟨g0, hg0_ball, hg0_inBox⟩
  -- Combine `(D_m, S_m)` across all `m ≤ maxTiles v k rden`.
  choose D_f hDf_pos S_f hSf_pos hDf_cert using hcomp_m
  let D_all : ℕ := max 1 ((Finset.range (maxTiles v k rden + 1)).sup
    fun m => if hm : m ≤ maxTiles v k rden then D_f m hm else 1)
  let S_all : ℕ := ∏ m ∈ Finset.range (maxTiles v k rden + 1),
    if hm : m ≤ maxTiles v k rden then S_f m hm else 1
  have hDall_pos : 0 < D_all := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hSall_pos : 0 < S_all := Finset.prod_pos fun m _ => by
    split_ifs with hm
    · exact hSf_pos m hm
    · exact one_pos
  refine ⟨(k, D_all, S_all, σ0, idx0, rden), Or.inr (Or.inr ⟨hDall_pos, hSall_pos, hbw, ?_⟩)⟩
  intro m hm code hcode
  have hm' : m ≤ maxTiles v k rden := Nat.lt_succ_iff.mp hm
  have hDge : D_f m hm' ≤ D_all := by
    have h1 : D_f m hm' ≤ (Finset.range (maxTiles v k rden + 1)).sup
        (fun j => if hj : j ≤ maxTiles v k rden then D_f j hj else 1) := by
      simpa [hm'] using Finset.le_sup
        (f := fun j => if hj : j ≤ maxTiles v k rden then D_f j hj else 1)
        (Finset.mem_range.mpr hm)
    exact h1.trans (le_max_right _ _)
  have hSdvd : S_f m hm' ∣ S_all := by
    simpa [hm'] using Finset.dvd_prod_of_mem
      (fun j => if hj : j ≤ maxTiles v k rden then S_f j hj else 1)
      (Finset.mem_range.mpr hm)
  exact hDf_cert m hm' D_all hDge S_all hSdvd hSall_pos code hcode

private lemma primrec_transBound : Primrec₂ (transBound (n := n)) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_coordBound.comp Primrec.fst)))
    (Primrec.const 1)

private lemma primrec_wBound : Primrec₂ (wBound (n := n)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) primrec_transBound) (Primrec.const 2)

private lemma primrec_cellBase : Primrec₂ cellBase := by
  have hd1 : Primrec (fun p : ℕ × ℕ => 2 * p.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have hd2 : Primrec (fun p : ℕ × ℕ => 2 * p.1 * p.2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hd1 hd1) hd2) hd2

private lemma primrec_unpackBox :
    Primrec (fun q : (ℕ × ℕ) × ℕ => unpackBox q.1.1 q.1.2 q.2) := by
  have hRt : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
  have hD : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hbox : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  have hd1 := Primrec.nat_mul.comp (Primrec.const 2) hD
  have hd2 := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hRt) hD
  have hic := Primrec.nat_mod.comp hbox hd1
  have hr1 := Primrec.nat_div.comp hbox hd1
  have his := Primrec.nat_mod.comp hr1 hd1
  have hr2 := Primrec.nat_div.comp hr1 hd1
  have hix := Primrec.nat_mod.comp hr2 hd2
  have hiy := Primrec.nat_mod.comp (Primrec.nat_div.comp hr2 hd2) hd2
  exact Primrec.pair hic (Primrec.pair his (Primrec.pair hix hiy))

private lemma primrec_getBox {α : Type*} [Primcodable α]
    {fRt fD fcode fi : α → ℕ}
    (hRt : Primrec fRt) (hD : Primrec fD) (hcode : Primrec fcode) (hi : Primrec fi) :
    Primrec (fun q : α => getBox (fRt q) (fD q) (fcode q) (fi q)) := by
  have hB := primrec_cellBase.comp hRt hD
  have hval := Primrec.nat_mod.comp (Primrec.nat_div.comp hcode (primrec_nat_pow.comp hB hi)) hB
  exact primrec_unpackBox.comp (Primrec.pair (Primrec.pair hRt hD) hval)

private lemma primrecPred_boxOffCircle {α : Type*} [Primcodable α]
    {fD fic fis : α → ℕ}
    (hD : Primrec fD) (hic : Primrec fic) (his : Primrec fis) :
    PrimrecPred (fun q : α => boxOffCircle (fD q) (fic q) (fis q)) := by
  have hclo := Primrec.ite (Primrec.nat_lt.comp hic hD)
    (Primrec.nat_sub.comp hD (Primrec.succ.comp hic)) (Primrec.nat_sub.comp hic hD)
  have hchi := Primrec.ite (Primrec.nat_lt.comp hic hD)
    (Primrec.nat_sub.comp hD hic) (Primrec.nat_sub.comp (Primrec.succ.comp hic) hD)
  have hslo := Primrec.ite (Primrec.nat_lt.comp his hD)
    (Primrec.nat_sub.comp hD (Primrec.succ.comp his)) (Primrec.nat_sub.comp his hD)
  have hshi := Primrec.ite (Primrec.nat_lt.comp his hD)
    (Primrec.nat_sub.comp hD his) (Primrec.nat_sub.comp (Primrec.succ.comp his) hD)
  have hD2 := Primrec.nat_mul.comp hD hD
  exact (Primrec.nat_lt.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hchi hchi)
      (Primrec.nat_mul.comp hshi hshi)) hD2).or
    (Primrec.nat_lt.comp hD2 (Primrec.nat_add.comp (Primrec.nat_mul.comp hclo hclo)
      (Primrec.nat_mul.comp hslo hslo)))

private lemma primrec_boxLineEvalNum {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fa fRt fD fS : α → ℕ}
    {fbox : α → ℕ × ℕ × ℕ × ℕ} {fwx fwy : α → SInt}
    (hv : Primrec fv) (ha : Primrec fa) (hRt : Primrec fRt) (hD : Primrec fD) (hS : Primrec fS)
    (hbox : Primrec fbox) (hwx : Primrec fwx) (hwy : Primrec fwy) :
    Primrec (fun q : α =>
      boxLineEvalNum (fv q) (fa q) (fRt q) (fD q) (fS q) (fbox q) (fwx q) (fwy q)) := by
  have hcnum := Primrec.pair (Primrec.fst.comp hbox) hD
  have hsnum := Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hbox)) hD
  have hRtD := Primrec.nat_mul.comp hRt hD
  have htxnum := Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hbox))) hRtD
  have htynum := Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbox))) hRtD
  have hdx := primrec_ssub.comp (primrec_smul.comp (primrec_sOfNat.comp hD) hwx)
    (primrec_smul.comp (primrec_sOfNat.comp hS) htxnum)
  have hdy := primrec_ssub.comp (primrec_smul.comp (primrec_sOfNat.comp hD) hwy)
    (primrec_smul.comp (primrec_sOfNat.comp hS) htynum)
  have hrx := primrec_sadd.comp (primrec_smul.comp hcnum hdx) (primrec_smul.comp hsnum hdy)
  have hry := primrec_ssub.comp (primrec_smul.comp hcnum hdy) (primrec_smul.comp hsnum hdx)
  exact primrec_sadd.comp
    (primrec_sadd.comp (primrec_smul.comp (primrec_lineA.comp hv ha) hrx)
      (primrec_smul.comp (primrec_lineB.comp hv ha) hry))
    (primrec_smul.comp (primrec_lineC.comp hv ha)
      (primrec_sOfNat.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hD hD) hS)))

private lemma primrec_boxLineErr {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fa fRw fD fS : α → ℕ}
    (hv : Primrec fv) (ha : Primrec fa) (hRw : Primrec fRw) (hD : Primrec fD) (hS : Primrec fS) :
    Primrec (fun q : α => boxLineErr (fv q) (fa q) (fRw q) (fD q) (fS q)) :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (primrec_sabs.comp (primrec_lineA.comp hv ha))
          (primrec_sabs.comp (primrec_lineB.comp hv ha)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hRw) (Primrec.const 2)))
      hD)
    hS

private lemma primrecPred_boxInsideCell {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fk fD fS : α → ℕ}
    {fbox : α → ℕ × ℕ × ℕ × ℕ} {fwx fwy : α → SInt} {fσ : α → ℕ}
    (hv : Primrec fv) (hk : Primrec fk) (hD : Primrec fD) (hS : Primrec fS)
    (hbox : Primrec fbox) (hwx : Primrec fwx) (hwy : Primrec fwy) (hσ : Primrec fσ) :
    PrimrecPred (fun q : α =>
      boxInsideCell (fv q) (fk q) (fD q) (fS q) (fbox q) (fwx q) (fwy q) (fσ q)) := by
  have hinner : PrimrecRel (fun (q : α) (a : ℕ) =>
      lineNonTriv (fv q) a →
        let ev := boxLineEvalNum (fv q) a (transBound (fv q) (fk q))
          (fD q) (fS q) (fbox q) (fwx q) (fwy q)
        let err := boxLineErr (fv q) a (wBound (fv q) (fk q)) (fD q) (fS q)
        if bitOn (fσ q) a then slt (err, 0) ev else slt ev (0, err)) := by
    have hgv := hv.comp (Primrec.fst (α := α) (β := ℕ))
    have hgk := hk.comp (Primrec.fst (α := α) (β := ℕ))
    have hgD := hD.comp (Primrec.fst (α := α) (β := ℕ))
    have hgS := hS.comp (Primrec.fst (α := α) (β := ℕ))
    have hgbox := hbox.comp (Primrec.fst (α := α) (β := ℕ))
    have hgwx := hwx.comp (Primrec.fst (α := α) (β := ℕ))
    have hgwy := hwy.comp (Primrec.fst (α := α) (β := ℕ))
    have hgσ := hσ.comp (Primrec.fst (α := α) (β := ℕ))
    have hga : Primrec (fun r : α × ℕ => r.2) := Primrec.snd
    have hgRt := primrec_transBound.comp hgv hgk
    have hgRw := primrec_wBound.comp hgv hgk
    have hgev := primrec_boxLineEvalNum hgv hga hgRt hgD hgS hgbox hgwx hgwy
    have hgerr := primrec_boxLineErr hgv hga hgRw hgD hgS
    have hpos := (primrecRel_slt.comp (Primrec.pair hgerr (Primrec.const 0)) hgev).decide
    have hneg := (primrecRel_slt.comp hgev (Primrec.pair (Primrec.const 0) hgerr)).decide
    have hcond : PrimrecPred (fun r : α × ℕ =>
        let ev := boxLineEvalNum (fv r.1) r.2 (transBound (fv r.1) (fk r.1))
          (fD r.1) (fS r.1) (fbox r.1) (fwx r.1) (fwy r.1)
        let err := boxLineErr (fv r.1) r.2 (wBound (fv r.1) (fk r.1)) (fD r.1) (fS r.1)
        if bitOn (fσ r.1) r.2 then slt (err, 0) ev else slt ev (0, err)) := by
      refine Primrec.primrecPred ((Primrec.cond (primrec_bitOn.comp hgσ hga) hpos hneg).of_eq fun r => ?_)
      cases bitOn (fσ r.1) r.2 <;> simp
    exact primrecPred_imp (primrecRel_lineNonTriv.comp hgv hga) hcond
  exact primrecPred_forall_lt (Primrec.const (2 * n)) hinner

private lemma primrecPred_boxOutsideCell {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fk fD fS : α → ℕ}
    {fbox : α → ℕ × ℕ × ℕ × ℕ} {fzx fzy : α → SInt} {fσ : α → ℕ}
    (hv : Primrec fv) (hk : Primrec fk) (hD : Primrec fD) (hS : Primrec fS)
    (hbox : Primrec fbox) (hzx : Primrec fzx) (hzy : Primrec fzy) (hσ : Primrec fσ) :
    PrimrecPred (fun q : α =>
      boxOutsideCell (fv q) (fk q) (fD q) (fS q) (fbox q) (fzx q) (fzy q) (fσ q)) := by
  have hinner : PrimrecRel (fun (q : α) (a : ℕ) =>
      lineNonTriv (fv q) a ∧
        let ev := boxLineEvalNum (fv q) a (transBound (fv q) (fk q))
          (fD q) (fS q) (fbox q) (fzx q) (fzy q)
        let err := boxLineErr (fv q) a (wBound (fv q) (fk q)) (fD q) (fS q)
        if bitOn (fσ q) a then slt ev (0, err) else slt (err, 0) ev) := by
    have hgv := hv.comp (Primrec.fst (α := α) (β := ℕ))
    have hgk := hk.comp (Primrec.fst (α := α) (β := ℕ))
    have hgD := hD.comp (Primrec.fst (α := α) (β := ℕ))
    have hgS := hS.comp (Primrec.fst (α := α) (β := ℕ))
    have hgbox := hbox.comp (Primrec.fst (α := α) (β := ℕ))
    have hgzx := hzx.comp (Primrec.fst (α := α) (β := ℕ))
    have hgzy := hzy.comp (Primrec.fst (α := α) (β := ℕ))
    have hgσ := hσ.comp (Primrec.fst (α := α) (β := ℕ))
    have hga : Primrec (fun r : α × ℕ => r.2) := Primrec.snd
    have hgRt := primrec_transBound.comp hgv hgk
    have hgRw := primrec_wBound.comp hgv hgk
    have hgev := primrec_boxLineEvalNum hgv hga hgRt hgD hgS hgbox hgzx hgzy
    have hgerr := primrec_boxLineErr hgv hga hgRw hgD hgS
    have hpos := (primrecRel_slt.comp hgev (Primrec.pair (Primrec.const 0) hgerr)).decide
    have hneg := (primrecRel_slt.comp (Primrec.pair hgerr (Primrec.const 0)) hgev).decide
    have hcond : PrimrecPred (fun r : α × ℕ =>
        let ev := boxLineEvalNum (fv r.1) r.2 (transBound (fv r.1) (fk r.1))
          (fD r.1) (fS r.1) (fbox r.1) (fzx r.1) (fzy r.1)
        let err := boxLineErr (fv r.1) r.2 (wBound (fv r.1) (fk r.1)) (fD r.1) (fS r.1)
        if bitOn (fσ r.1) r.2 then slt ev (0, err) else slt (err, 0) ev) := by
      refine Primrec.primrecPred ((Primrec.cond (primrec_bitOn.comp hgσ hga) hpos hneg).of_eq fun r => ?_)
      cases bitOn (fσ r.1) r.2 <;> simp
    exact (primrecRel_lineNonTriv.comp hgv hga).and hcond
  exact primrecPred_exists_lt (Primrec.const (2 * n)) hinner

private lemma primrecPred_isBadCell_overlap {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fk fD fS fm fcode : α → ℕ}
    (sv : Primrec fv) (sk : Primrec fk) (sD : Primrec fD) (sS : Primrec fS)
    (sm : Primrec fm) (scode : Primrec fcode) :
    PrimrecPred (fun s : α =>
      ∃ i < fm s, ∃ j < fm s, i < j ∧
        ∃ wx < 2 * fS s * wBound (fv s) (fk s) + 1,
        ∃ wy < 2 * fS s * wBound (fv s) (fk s) + 1,
          let wxs : SInt := (wx, fS s * wBound (fv s) (fk s))
          let wys : SInt := (wy, fS s * wBound (fv s) (fk s))
          ∃ σ1 < 2 ^ (2 * n), isOddNonempty (fv s) σ1 ∧
            boxInsideCell (fv s) (fk s) (fD s) (fS s)
              (getBox (transBound (fv s) (fk s)) (fD s) (fcode s) i) wxs wys σ1 ∧
          ∃ σ2 < 2 ^ (2 * n), isOddNonempty (fv s) σ2 ∧
            boxInsideCell (fv s) (fk s) (fD s) (fS s)
              (getBox (transBound (fv s) (fk s)) (fD s) (fcode s) j) wxs wys σ2) := by
  let A1 := α × ℕ
  let A2 := A1 × ℕ
  let A3 := A2 × ℕ
  let A4 := A3 × ℕ
  have sRt := primrec_transBound.comp sv sk
  have sRw := primrec_wBound.comp sv sk
  have hp0 : Primrec (fun r : A4 => r.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hpi : Primrec (fun r : A4 => r.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hpj : Primrec (fun r : A4 => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hpwx : Primrec (fun r : A4 => r.1.2) := Primrec.snd.comp Primrec.fst
  have hpwy : Primrec (fun r : A4 => r.2) := Primrec.snd
  have hSRw := Primrec.nat_mul.comp (sS.comp hp0) (sRw.comp hp0)
  have hhwxs := Primrec.pair hpwx hSRw
  have hhwys := Primrec.pair hpwy hSRw
  have hbi := primrec_getBox (sRt.comp hp0) (sD.comp hp0) (scode.comp hp0) hpi
  have hbj := primrec_getBox (sRt.comp hp0) (sD.comp hp0) (scode.comp hp0) hpj
  have hσ2_pred :=
    primrecPred_exists_lt' (Primrec.const (2 ^ (2 * n))) <|
      (primrecRel_isOddNonempty.comp ((sv.comp hp0).comp Primrec.fst) Primrec.snd).and <|
      primrecPred_boxInsideCell ((sv.comp hp0).comp Primrec.fst) ((sk.comp hp0).comp Primrec.fst)
        ((sD.comp hp0).comp Primrec.fst) ((sS.comp hp0).comp Primrec.fst)
        (hbj.comp Primrec.fst) (hhwxs.comp Primrec.fst) (hhwys.comp Primrec.fst) Primrec.snd
  have hσ1_pred :=
    primrecPred_exists_lt' (Primrec.const (2 ^ (2 * n))) <|
      (primrecRel_isOddNonempty.comp ((sv.comp hp0).comp Primrec.fst) Primrec.snd).and <|
      (primrecPred_boxInsideCell ((sv.comp hp0).comp Primrec.fst) ((sk.comp hp0).comp Primrec.fst)
        ((sD.comp hp0).comp Primrec.fst) ((sS.comp hp0).comp Primrec.fst)
        (hbi.comp Primrec.fst) (hhwxs.comp Primrec.fst) (hhwys.comp Primrec.fst) Primrec.snd).and <|
      hσ2_pred.comp Primrec.fst
  have hwy_pred :=
    primrecPred_exists_lt'
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (sS.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (sRw.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))) hσ1_pred
  have hwx_pred :=
    primrecPred_exists_lt'
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (sS.comp (Primrec.fst.comp Primrec.fst)))
        (sRw.comp (Primrec.fst.comp Primrec.fst)))) hwy_pred
  have hj_pred :=
    primrecPred_exists_lt' (sm.comp Primrec.fst) <|
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).and hwx_pred
  exact primrecPred_exists_lt' sm hj_pred

private lemma primrecPred_isBadCell_uncovered {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fk fD fS fm fcode : α → ℕ}
    (sv : Primrec fv) (sk : Primrec fk) (sD : Primrec fD) (sS : Primrec fS)
    (sm : Primrec fm) (scode : Primrec fcode) :
    PrimrecPred (fun s : α =>
      ∃ zx < 2 * fS s * fk s + 1, ∃ zy < 2 * fS s * fk s + 1,
        let zxs : SInt := (zx, fS s * fk s)
        let zys : SInt := (zy, fS s * fk s)
        sabs zxs * sabs zxs + sabs zys * sabs zys ≤ (fS s * fk s) * (fS s * fk s) ∧
        ∀ i < fm s, ∀ σ < 2 ^ (2 * n), isOddNonempty (fv s) σ →
          boxOutsideCell (fv s) (fk s) (fD s) (fS s)
            (getBox (transBound (fv s) (fk s)) (fD s) (fcode s) i) zxs zys σ) := by
  let A1 := α × ℕ
  let A2 := A1 × ℕ
  have sRt := primrec_transBound.comp sv sk
  have hp0 : Primrec (fun r : A2 => r.1.1) := Primrec.fst.comp Primrec.fst
  have hpzx : Primrec (fun r : A2 => r.1.2) := Primrec.snd.comp Primrec.fst
  have hpzy : Primrec (fun r : A2 => r.2) := Primrec.snd
  have hhSk := Primrec.nat_mul.comp (sS.comp hp0) (sk.comp hp0)
  have hhzxs := Primrec.pair hpzx hhSk
  have hhzys := Primrec.pair hpzy hhSk
  have hnorm : PrimrecPred (fun r : A2 =>
      let zxs : SInt := (r.1.2, fS r.1.1 * fk r.1.1)
      let zys : SInt := (r.2, fS r.1.1 * fk r.1.1)
      sabs zxs * sabs zxs + sabs zys * sabs zys ≤ (fS r.1.1 * fk r.1.1) * (fS r.1.1 * fk r.1.1)) :=
    Primrec.nat_le.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_sabs.comp hhzxs) (primrec_sabs.comp hhzxs))
        (Primrec.nat_mul.comp (primrec_sabs.comp hhzys) (primrec_sabs.comp hhzys)))
      (Primrec.nat_mul.comp hhSk hhSk)
  have hσ_all : PrimrecRel (fun (r : A2) (i : ℕ) =>
      ∀ σ < 2 ^ (2 * n), isOddNonempty (fv r.1.1) σ →
        boxOutsideCell (fv r.1.1) (fk r.1.1) (fD r.1.1) (fS r.1.1)
          (getBox (transBound (fv r.1.1) (fk r.1.1)) (fD r.1.1) (fcode r.1.1) i)
          (r.1.2, fS r.1.1 * fk r.1.1) (r.2, fS r.1.1 * fk r.1.1) σ) := by
    have hbox_i := primrec_getBox ((sRt.comp hp0).comp Primrec.fst) ((sD.comp hp0).comp Primrec.fst)
      ((scode.comp hp0).comp Primrec.fst) Primrec.snd
    exact primrecPred_forall_lt (Primrec.const (2 ^ (2 * n))) <|
      show PrimrecRel (fun (q : A2 × ℕ) (σ : ℕ) => _) from
        primrecPred_imp
          (primrecRel_isOddNonempty.comp (((sv.comp hp0).comp Primrec.fst).comp Primrec.fst) Primrec.snd)
          (primrecPred_boxOutsideCell
            (((sv.comp hp0).comp Primrec.fst).comp Primrec.fst)
            (((sk.comp hp0).comp Primrec.fst).comp Primrec.fst)
            (((sD.comp hp0).comp Primrec.fst).comp Primrec.fst)
            (((sS.comp hp0).comp Primrec.fst).comp Primrec.fst)
            (hbox_i.comp Primrec.fst)
            ((hhzxs.comp Primrec.fst).comp Primrec.fst)
            ((hhzys.comp Primrec.fst).comp Primrec.fst)
            Primrec.snd)
  have hall_i := primrecPred_forall_lt (sm.comp hp0) hσ_all
  have hzx_ex :=
    primrecPred_exists_lt'
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (sS.comp Primrec.fst)) (sk.comp Primrec.fst))) (hnorm.and hall_i)
  exact primrecPred_exists_lt'
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) sS) sk)) hzx_ex

private lemma primrecPred_isBadCell {α : Type*} [Primcodable α]
    {fv : α → Fin n → ℕ × ℕ} {fk fD fS fm fcode : α → ℕ}
    (sv : Primrec fv) (sk : Primrec fk) (sD : Primrec fD) (sS : Primrec fS)
    (sm : Primrec fm) (scode : Primrec fcode) :
    PrimrecPred (fun s : α => isBadCell (fv s) (fk s) (fD s) (fS s) (fm s) (fcode s)) := by
  have sRt := primrec_transBound.comp sv sk
  have hp1 : PrimrecPred (fun s : α =>
      ∃ i < fm s, let b := getBox (transBound (fv s) (fk s)) (fD s) (fcode s) i
        boxOffCircle (fD s) b.1 b.2.1) := by
    have hgb := primrec_getBox (sRt.comp Primrec.fst) (sD.comp Primrec.fst)
      (scode.comp Primrec.fst) Primrec.snd
    exact primrecPred_exists_lt sm <|
      show PrimrecRel (fun (s : α) (i : ℕ) => _) from
        primrecPred_boxOffCircle (sD.comp Primrec.fst) (Primrec.fst.comp hgb)
          (Primrec.fst.comp (Primrec.snd.comp hgb))
  have hp2 := primrecPred_isBadCell_overlap sv sk sD sS sm scode
  have hp3 := primrecPred_isBadCell_uncovered sv sk sD sS sm scode
  exact hp1.or (hp2.or hp3)

/-- Primitive recursiveness of `RefutationCert`. -/
private lemma primrecRel_refutationCert : PrimrecRel (RefutationCert (n := n)) := by
  let fv : (Fin n → ℕ × ℕ) × Cert → (Fin n → ℕ × ℕ) := fun p => p.1
  let fk : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.1
  let fD : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.2.1
  let fS : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.2.2.1
  let fσ0 : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.2.2.2.1
  let fidx0 : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.2.2.2.2.1
  let frden : (Fin n → ℕ × ℕ) × Cert → ℕ := fun p => p.2.2.2.2.2.2
  have hfv : Primrec fv := Primrec.fst
  have hfk : Primrec fk := Primrec.fst.comp Primrec.snd
  have hfD : Primrec fD := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hfS : Primrec fS := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hfσ0 : Primrec fσ0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfidx0 : Primrec fidx0 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hfrden : Primrec frden := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hbw_prim : PrimrecPred (fun p : (Fin n → ℕ × ℕ) × Cert =>
      ballWitnessOk (fv p) (fσ0 p) (fidx0 p) (frden p)) := by
    have hmargin : PrimrecRel (fun (p : (Fin n → ℕ × ℕ) × Cert) (j : ℕ) =>
        lineNonTriv (fv p) j →
          (sabs (lineA (fv p) j) + sabs (lineB (fv p) j)) *
            (testPtCoords (fv p) (fidx0 p)).1.2 * (testPtCoords (fv p) (fidx0 p)).2.2 <
          sabs (evalLineRatNum (fv p) j (testPtCoords (fv p) (fidx0 p))) * frden p) := by
      have hgv := hfv.comp (Primrec.fst (α := (Fin n → ℕ × ℕ) × Cert) (β := ℕ))
      have hgidx := hfidx0.comp (Primrec.fst (α := (Fin n → ℕ × ℕ) × Cert) (β := ℕ))
      have hgrden := hfrden.comp (Primrec.fst (α := (Fin n → ℕ × ℕ) × Cert) (β := ℕ))
      have hgj : Primrec (fun q : ((Fin n → ℕ × ℕ) × Cert) × ℕ => q.2) := Primrec.snd
      have hpt := primrec_testPtCoords.comp hgv hgidx
      have hlhs := Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp (primrec_sabs.comp (primrec_lineA.comp hgv hgj))
            (primrec_sabs.comp (primrec_lineB.comp hgv hgj)))
          (Primrec.snd.comp (Primrec.fst.comp hpt)))
        (Primrec.snd.comp (Primrec.snd.comp hpt))
      have hrhs := Primrec.nat_mul.comp
        (primrec_sabs.comp (primrec_evalLineRatNum.comp (Primrec.pair (Primrec.pair hgv hgj) hpt)))
        hgrden
      exact primrecPred_imp (primrecRel_lineNonTriv.comp hgv hgj) (Primrec.nat_lt.comp hlhs hrhs)
    exact (Primrec.nat_lt.comp hfσ0 (Primrec.const (2 ^ (2 * n)))).and <|
      (primrecRel_oddSig.comp hfv hfσ0).and <|
      (Primrec.nat_lt.comp hfidx0 (Primrec.const ((2 * n + 4) ^ 6))).and <|
      (Primrec.nat_lt.comp (Primrec.const 0) hfrden).and <|
      (primrecPred_ptInOpenCell.comp (Primrec.pair (Primrec.pair hfv hfσ0) hfidx0)).and <|
      primrecPred_forall_lt (Primrec.const (2 * n)) hmargin
  have hmaxTiles : Primrec (fun p : (Fin n → ℕ × ℕ) × Cert => maxTiles (fv p) (fk p) (frden p)) := by
    have hbase := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (Primrec.nat_add.comp (Primrec.nat_add.comp hfk
            (Primrec.nat_mul.comp (Primrec.const 4) (primrec_coordBound.comp hfv)))
            (Primrec.const 2)))
        hfrden)
      (Primrec.const 4)
    exact primrec_nat_pow.comp hbase (Primrec.const 2)
  let St := (((Fin n → ℕ × ℕ) × Cert) × ℕ) × ℕ
  have hisBad : PrimrecRel (fun (q : ((Fin n → ℕ × ℕ) × Cert) × ℕ) (code : ℕ) =>
      isBadCell (fv q.1) (fk q.1) (fD q.1) (fS q.1) q.2 code) :=
    primrecPred_isBadCell
      (hfv.comp (Primrec.fst.comp Primrec.fst))
      (hfk.comp (Primrec.fst.comp Primrec.fst))
      (hfD.comp (Primrec.fst.comp Primrec.fst))
      (hfS.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      Primrec.snd
  have hcode_all : PrimrecRel (fun (p : (Fin n → ℕ × ℕ) × Cert) (m : ℕ) =>
      ∀ code < (cellBase (transBound (fv p) (fk p)) (fD p)) ^ m,
        isBadCell (fv p) (fk p) (fD p) (fS p) m code) :=
    primrecPred_forall_lt
      (primrec_nat_pow.comp (primrec_cellBase.comp (primrec_transBound.comp (hfv.comp Primrec.fst)
        (hfk.comp Primrec.fst)) (hfD.comp Primrec.fst)) Primrec.snd)
      hisBad
  have hm_all := primrecPred_forall_lt (Primrec.succ.comp hmaxTiles) hcode_all
  exact (primrecPred_isCollinearV.comp hfv).or <|
    (primrecPred_regionEmptyV.comp hfv).or <|
    (Primrec.nat_lt.comp (Primrec.const 0) hfD).and <|
    (Primrec.nat_lt.comp (Primrec.const 0) hfS).and <|
    hbw_prim.and hm_all

end GridRefutation

end OMA.Proof_mo_296204_R1_H4

theorem OMA.solution : OMA.R_mo_296204_R1.H4 := by
  intro n hn
  have hpos : 0 < n := by omega
  refine (OMA.Proof_mo_296204_R1_H4.rePred_exists
    (OMA.Proof_mo_296204_R1_H4.primrecRel_refutationCert (n := n))).of_eq fun v => ?_
  constructor
  · rintro ⟨c, hc⟩
    exact OMA.Proof_mo_296204_R1_H4.refutationCert_sound hpos v c hc
  · intro hfail
    exact OMA.Proof_mo_296204_R1_H4.refutationCert_complete hpos v hfail
