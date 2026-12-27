import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1.H1:
Linear-time TM2 machine handling all 5x5 bipartite matching instances via exact
permanent evaluation and a uniform 6x6 lookup table for permanents in
{1..97} union {121}, while tagging all non-5x5 instances with true :: s.
-/

open OMA.S_mo_403860

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1

section PermanentRec

def finDrop {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

lemma finDrop_ne {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : finDrop k i ≠ k := by
  unfold finDrop
  split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

def finDropEquiv {m : ℕ} (k : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ k} where
  toFun i := ⟨finDrop k i, finDrop_ne k i⟩
  invFun x :=
    if _ : x.1.1 < k.1 then ⟨x.1.1, by omega⟩
    else ⟨x.1.1 - 1, by
      have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
      omega⟩
  left_inv i := by
    apply Fin.ext
    unfold finDrop
    by_cases h : i.1 < k.1
    · simp [h]
    · have h2 : ¬ i.1 + 1 < k.1 := by omega
      simp [h, h2]
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
    unfold finDrop
    by_cases h : x.1.1 < k.1
    · simp [h]
    · have h2 : ¬ x.1.1 - 1 < k.1 := by omega
      simp only [h, dite_false, h2]
      omega

def minor1 {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m - 1) → Fin (m - 1) → Bool :=
  fun i j => A (finDrop r i) (finDrop c j)

lemma matchings_minor1_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (minor1 A r c) =
      Nat.card {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).symm.trans (e.trans (finDropEquiv c)), fun x => by
          have h := he ((finDropEquiv r).symm x)
          unfold minor1 at h
          have hx : finDrop r ((finDropEquiv r).symm x) = x.1 :=
            congrArg Subtype.val ((finDropEquiv r).apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).trans (e.trans (finDropEquiv c).symm), fun i => by
          have h := he (finDropEquiv r i)
          have hy : finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i))) = (e (finDropEquiv r i)).1 :=
            congrArg Subtype.val ((finDropEquiv c).apply_symm_apply _)
          change A (finDrop r i) (finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i)))) = true
          rw [hy]
          exact h⟩
      left_inv := by rintro ⟨e, he⟩; ext i; simp
      right_inv := by rintro ⟨e, he⟩; ext x; simp }

def sumFin : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

lemma sumFin_eq_sum {m : ℕ} (f : Fin m → ℕ) : sumFin f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    rw [Fin.sum_univ_succ, sumFin, ih]

def permRec : ∀ {n : ℕ}, (Fin n → Fin n → Bool) → ℕ
  | 0, _ => 1
  | _ + 1, A =>
    sumFin (fun j => if A 0 j then permRec (minor1 A 0 j) else 0)

lemma permRec_mono {n : ℕ} {A B : Fin n → Fin n → Bool}
    (h : ∀ i j, A i j = true → B i j = true) : permRec A ≤ permRec B := by
  induction n with
  | zero => simp [permRec]
  | succ n ih =>
    rw [permRec, permRec, sumFin_eq_sum, sumFin_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hA : A 0 j = true
    · have hB : B 0 j = true := h 0 j hA
      simp only [hA, hB, ↓reduceIte]
      exact ih (fun i l hi => h (finDrop 0 i) (finDrop j l) hi)
    · simp only [hA, ↓reduceIte]
      exact Nat.zero_le _

private theorem permRec_J5 :
    permRec (fun (_ _ : Fin 5) => true) = 120 := by
  decide +kernel

private theorem permRec_J5_minus_one :
    ∀ r c : Fin 5, permRec (fun (i j : Fin 5) => if i = r ∧ j = c then false else true) = 96 := by
  decide +kernel

lemma permRec_fin5_range (A : Fin 5 → Fin 5 → Bool) :
    permRec A ≤ 96 ∨ permRec A = 120 := by
  by_cases hall : ∀ i j : Fin 5, A i j = true
  · right
    have hEq : A = fun _ _ => true := by funext i j; exact hall i j
    rw [hEq, permRec_J5]
  · left
    push_neg at hall
    rcases hall with ⟨r, c, hrc⟩
    have hle : permRec A ≤ permRec (fun (i j : Fin 5) => if i = r ∧ j = c then false else true) := by
      refine permRec_mono fun i j hij => ?_
      split_ifs with h1
      · exfalso
        rcases h1 with ⟨rfl, rfl⟩
        exact hrc hij
      · rfl
    rw [permRec_J5_minus_one r c] at hle
    exact hle

lemma matchings_zero (A : Fin 0 → Fin 0 → Bool) : matchings A = 1 := by
  unfold matchings
  haveI : Unique {e : Fin 0 ≃ Fin 0 // ∀ i, A i (e i) = true} :=
    { default := ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
      uniq := fun ⟨e, _⟩ => by apply Subtype.ext; ext i; exact Fin.elim0 i }
  exact Nat.card_unique

def succDecompTo {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool)
    (x : {e : Fin (n + 1) ≃ Fin (n + 1) // ∀ i, A i (e i) = true}) :
    Σ j : Fin (n + 1),
      {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true} :=
  let ⟨e, he⟩ := x
  ⟨e 0, ⟨{
    toFun := fun i => ⟨e i.1, fun h => i.2 (e.injective h)⟩
    invFun := fun k => ⟨e.symm k.1, fun h => k.2 (by
      have h1 : k.1 = e (e.symm k.1) := (e.apply_symm_apply k.1).symm
      rw [h] at h1; exact h1)⟩
    left_inv := fun i => by ext; simp
    right_inv := fun k => by ext; simp
  }, ⟨he 0, fun i => he i.1⟩⟩⟩

def succDecompFrom {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool)
    (y : Σ j : Fin (n + 1),
      {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true}) :
    {e : Fin (n + 1) ≃ Fin (n + 1) // ∀ i, A i (e i) = true} :=
  ⟨{
    toFun := fun i => if hi : i = 0 then y.1 else (y.2.1 ⟨i, hi⟩).1
    invFun := fun k => if hk : k = y.1 then 0 else (y.2.1.symm ⟨k, hk⟩).1
    left_inv := fun i => by
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, (y.2.1 ⟨i, hi⟩).2]
    right_inv := fun k => by
      by_cases hk : k = y.1
      · subst hk; simp
      · simp [hk, (y.2.1.symm ⟨k, hk⟩).2]
  }, fun i => by
    by_cases hi : i = 0
    · subst hi; simpa using y.2.2.1
    · simp only [Equiv.coe_fn_mk, hi, dite_false]
      exact y.2.2.2 ⟨i, hi⟩⟩

lemma matchings_succ {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Bool) :
    matchings A = ∑ j : Fin (n + 1), if A 0 j then matchings (minor1 A 0 j) else 0 := by
  classical
  have hcard : matchings A =
      Nat.card (Σ j : Fin (n + 1),
        {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
          A 0 j = true ∧ ∀ i, A i.1 (e i).1 = true}) := by
    unfold matchings
    refine Nat.card_congr
      { toFun := succDecompTo A
        invFun := succDecompFrom A
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨e, he⟩
      apply Subtype.ext; ext i
      dsimp only [succDecompTo, succDecompFrom, Equiv.coe_fn_mk]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · rintro ⟨j, ⟨e, hj, he⟩⟩
      dsimp only [succDecompTo, succDecompFrom]
      refine Sigma.ext (by simp) ?_
      apply heq_of_eq
      apply Subtype.ext; ext i
      dsimp only [Equiv.coe_fn_mk]
      simp [i.2]
      rfl
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.card_eq_fintype_card, matchings_minor1_eq]
  cases hAj : A 0 j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : IsEmpty {e : {i : Fin (n + 1) // i ≠ 0} ≃ {k : Fin (n + 1) // k ≠ j} //
        False ∧ ∀ i, A i.1 (e i).1 = true} :=
      ⟨fun x => x.2.1⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  · simp only [↓reduceIte]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, x.2.2⟩
        invFun := fun y => ⟨y.1, trivial, y.2⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }

theorem matchings_eq_permRec {n : ℕ} (A : Fin n → Fin n → Bool) :
    matchings A = permRec A := by
  induction n with
  | zero => exact matchings_zero A
  | succ n ih =>
    rw [matchings_succ, permRec, sumFin_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact ih (minor1 A 0 j)
    · rfl

end PermanentRec

section Table6

def tableMask : ℕ → ℕ
  | 1 => 34630287489
  | 2 => 26307761097
  | 3 => 49956479067
  | 4 => 21596930716
  | 5 => 41283761744
  | 6 => 1417353774
  | 7 => 46916165889
  | 8 => 7135891246
  | 9 => 48863615747
  | 10 => 3337029244
  | 11 => 14959419877
  | 12 => 46695469308
  | 13 => 12023744271
  | 14 => 32709377992
  | 15 => 26933194164
  | 16 => 16493499946
  | 17 => 34125788478
  | 18 => 62262894369
  | 19 => 33420146950
  | 20 => 61726708885
  | 21 => 40540465007
  | 22 => 18686885875
  | 23 => 28642744903
  | 24 => 21708290735
  | 25 => 16842124171
  | 26 => 18243016655
  | 27 => 32603462655
  | 28 => 68650767034
  | 29 => 56973956029
  | 30 => 61414439162
  | 31 => 42841608927
  | 32 => 28973789607
  | 33 => 41840719389
  | 34 => 41505517552
  | 35 => 9897373620
  | 36 => 29773092061
  | 37 => 63781818365
  | 38 => 66110480290
  | 39 => 30051482446
  | 40 => 24427002198
  | 41 => 50918844174
  | 42 => 58769651822
  | 43 => 63467416463
  | 44 => 33386444479
  | 45 => 16222975225
  | 46 => 30848013015
  | 47 => 61102046893
  | 48 => 31035588072
  | 49 => 59654012524
  | 50 => 68670861310
  | 51 => 33417063845
  | 52 => 30734601981
  | 53 => 57444547032
  | 54 => 64341599227
  | 55 => 63474859983
  | 56 => 66466920282
  | 57 => 25501360473
  | 58 => 63166012603
  | 59 => 47122464754
  | 60 => 42272193534
  | 61 => 33260136175
  | 62 => 57947911604
  | 63 => 68584696369
  | 64 => 36435786740
  | 65 => 41304031224
  | 66 => 44542830975
  | 67 => 51529098319
  | 68 => 51488910681
  | 69 => 56437239039
  | 70 => 31138461839
  | 71 => 57025752030
  | 72 => 37981480893
  | 73 => 47050128759
  | 74 => 63339806621
  | 75 => 68238900728
  | 76 => 21139246462
  | 77 => 25219299062
  | 78 => 51438005629
  | 79 => 68689030764
  | 80 => 30058835359
  | 81 => 21304946413
  | 82 => 28985520107
  | 83 => 12855373807
  | 84 => 58971900654
  | 85 => 55690356669
  | 86 => 21944327927
  | 87 => 8586255837
  | 88 => 50969167706
  | 89 => 68536891318
  | 90 => 51451112415
  | 91 => 32992394395
  | 92 => 47100966855
  | 93 => 64150773175
  | 94 => 16100785406
  | 95 => 55497449151
  | 96 => 33972772735
  | 97 => 57838388095
  | _ => 59716876287

def tableMat (k : ℕ) : Fin 6 → Fin 6 → Bool :=
  fun i j => ((tableMask k) >>> (6 * i.1 + j.1)) % 2 == 1

private theorem tableMat_perm_c1 : ∀ k : Fin 10, permRec (tableMat (k.1 + 1)) = k.1 + 1 := by decide +kernel
private theorem tableMat_perm_c2 : ∀ k : Fin 10, permRec (tableMat (k.1 + 11)) = k.1 + 11 := by decide +kernel
private theorem tableMat_perm_c3 : ∀ k : Fin 10, permRec (tableMat (k.1 + 21)) = k.1 + 21 := by decide +kernel
private theorem tableMat_perm_c4 : ∀ k : Fin 10, permRec (tableMat (k.1 + 31)) = k.1 + 31 := by decide +kernel
private theorem tableMat_perm_c5 : ∀ k : Fin 10, permRec (tableMat (k.1 + 41)) = k.1 + 41 := by decide +kernel
private theorem tableMat_perm_c6 : ∀ k : Fin 10, permRec (tableMat (k.1 + 51)) = k.1 + 51 := by decide +kernel
private theorem tableMat_perm_c7 : ∀ k : Fin 10, permRec (tableMat (k.1 + 61)) = k.1 + 61 := by decide +kernel
private theorem tableMat_perm_c8 : ∀ k : Fin 10, permRec (tableMat (k.1 + 71)) = k.1 + 71 := by decide +kernel
private theorem tableMat_perm_c9 : ∀ k : Fin 10, permRec (tableMat (k.1 + 81)) = k.1 + 81 := by decide +kernel
private theorem tableMat_perm_c10 : ∀ k : Fin 7, permRec (tableMat (k.1 + 91)) = k.1 + 91 := by decide +kernel
private theorem tableMat_perm_121 : permRec (tableMat 121) = 121 := by decide +kernel

theorem matchings_tableMat (k : ℕ) (hk : (1 ≤ k ∧ k ≤ 97) ∨ k = 121) :
    matchings (tableMat k) = k := by
  rw [matchings_eq_permRec]
  rcases hk with ⟨hk1, hk2⟩ | rfl
  · by_cases h1 : k ≤ 10
    · simpa [show k - 1 + 1 = k by omega] using tableMat_perm_c1 ⟨k - 1, by omega⟩
    · by_cases h2 : k ≤ 20
      · simpa [show k - 11 + 11 = k by omega] using tableMat_perm_c2 ⟨k - 11, by omega⟩
      · by_cases h3 : k ≤ 30
        · simpa [show k - 21 + 21 = k by omega] using tableMat_perm_c3 ⟨k - 21, by omega⟩
        · by_cases h4 : k ≤ 40
          · simpa [show k - 31 + 31 = k by omega] using tableMat_perm_c4 ⟨k - 31, by omega⟩
          · by_cases h5 : k ≤ 50
            · simpa [show k - 41 + 41 = k by omega] using tableMat_perm_c5 ⟨k - 41, by omega⟩
            · by_cases h6 : k ≤ 60
              · simpa [show k - 51 + 51 = k by omega] using tableMat_perm_c6 ⟨k - 51, by omega⟩
              · by_cases h7 : k ≤ 70
                · simpa [show k - 61 + 61 = k by omega] using tableMat_perm_c7 ⟨k - 61, by omega⟩
                · by_cases h8 : k ≤ 80
                  · simpa [show k - 71 + 71 = k by omega] using tableMat_perm_c8 ⟨k - 71, by omega⟩
                  · by_cases h9 : k ≤ 90
                    · simpa [show k - 81 + 81 = k by omega] using tableMat_perm_c9 ⟨k - 81, by omega⟩
                    · simpa [show k - 91 + 91 = k by omega] using tableMat_perm_c10 ⟨k - 91, by omega⟩
  · exact tableMat_perm_121

end Table6

section H5Machine

open Turing Turing.TM2 Turing.TM2.Stmt StateTransition

def preBit : Fin 12 → Bool
  | ⟨5, _⟩ => false
  | ⟨11, _⟩ => false
  | _ => true

def preSuffix (k : ℕ) : List Bool :=
  (List.ofFn preBit).drop (12 - k)

lemma preSuffix_zero : preSuffix 0 = [] := by
  simp [preSuffix]

lemma preSuffix_succ (k : ℕ) (hk : k < 12) :
    preSuffix (k + 1) = preBit ⟨12 - (k + 1), by omega⟩ :: preSuffix k := by
  unfold preSuffix
  have h1 : 12 - (k + 1) < (List.ofFn preBit).length := by simp; omega
  have h2 : 12 - (k + 1) + 1 = 12 - k := by omega
  rw [← List.cons_getElem_drop_succ (h := h1), h2, List.getElem_ofFn]

lemma preSuffix_twelve :
    preSuffix 12 = [true, true, true, true, true, false, true, true, true, true, true, false] := by
  decide

def bitsToMat5 (v : Fin 25 → Bool) : Fin 5 → Fin 5 → Bool :=
  fun i j => v ⟨5 * i.1 + j.1, by omega⟩

def outList5 (v : Fin 25 → Bool) : List Bool :=
  false :: encode (tableMat (permRec (bitsToMat5 v) + 1))

lemma outList5_length (v : Fin 25 → Bool) : (outList5 v).length = 51 := by
  simp [outList5, encode, List.ofFn_succ]

def listToBits25 (l : List Bool) : Fin 25 → Bool :=
  fun i => l.getD i.1 false

def h5 (s : List Bool) : List Bool :=
  if s.take 12 == preSuffix 12 && s.length == 37 then
    outList5 (listToBits25 (s.drop 12))
  else
    true :: s

inductive H5Label : Type
  | readPre : Fin 12 → H5Label
  | readBit : Fin 25 → H5Label
  | checkEnd : H5Label
  | clearTmp : H5Label
  | emit : H5Label
  | toTmp : H5Label
  | toOut : H5Label

instance : Fintype H5Label :=
  Fintype.ofEquiv (Fin 12 ⊕ Fin 25 ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
    { toFun := fun
        | Sum.inl i => .readPre i
        | Sum.inr (Sum.inl i) => .readBit i
        | Sum.inr (Sum.inr (Sum.inl ())) => .checkEnd
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .clearTmp
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .emit
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => .toTmp
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => .toOut
      invFun := fun
        | .readPre i => Sum.inl i
        | .readBit i => Sum.inr (Sum.inl i)
        | .checkEnd => Sum.inr (Sum.inr (Sum.inl ()))
        | .clearTmp => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
        | .emit => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
        | .toTmp => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
        | .toOut => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
      left_inv := by rintro (i | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (i | i | _ | _ | _ | _ | _) <;> rfl }

abbrev H5K : Type := Fin 3
abbrev H5Γ : H5K → Type := fun _ => Bool
abbrev H5σ : Type := Option Bool × (Fin 25 → Bool)

def h5Initσ : H5σ := (none, fun _ => false)

def pushRevAux : ℕ → TM2.Stmt H5Γ H5Label H5σ → TM2.Stmt H5Γ H5Label H5σ
  | 0, q => q
  | n + 1, q =>
    push (2 : Fin 3) (fun v => (outList5 v.2).getD n false) (pushRevAux n q)

def nextPreLabel (i : Fin 12) : H5Label :=
  if h : i.1 + 1 < 12 then .readPre ⟨i.1 + 1, h⟩ else .readBit 0

def nextBitLabel (i : Fin 25) : H5Label :=
  if h : i.1 + 1 < 25 then .readBit ⟨i.1 + 1, h⟩ else .checkEnd

def h5Prog : H5Label → TM2.Stmt H5Γ H5Label H5σ
  | .readPre i =>
    pop (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1 == some (preBit i))
        (push (1 : Fin 3) (fun _ => preBit i) (goto (fun _ => nextPreLabel i)))
        (branch (fun v => v.1.isNone)
          (goto (fun _ => .toOut))
          (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toTmp)))))
  | .readBit i =>
    pop (0 : Fin 3) (fun v o => (o, fun j => if j = i then o.getD false else v.2 j))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .toOut))
        (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => nextBitLabel i))))
  | .checkEnd =>
    peek (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .clearTmp))
        (goto (fun _ => .toTmp)))
  | .clearTmp =>
    pop (1 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .emit))
        (goto (fun _ => .clearTmp)))
  | .emit =>
    pushRevAux 51 (load (fun _ => h5Initσ) halt)
  | .toTmp =>
    pop (0 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (goto (fun _ => .toOut))
        (push (1 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toTmp))))
  | .toOut =>
    pop (1 : Fin 3) (fun v o => (o, v.2))
      (branch (fun v => v.1.isNone)
        (push (2 : Fin 3) (fun _ => true) (load (fun _ => h5Initσ) halt))
        (push (2 : Fin 3) (fun v => v.1.getD false) (goto (fun _ => .toOut))))

def h5TM : FinTM2 where
  K := H5K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 2
  Γ := H5Γ
  Λ := H5Label
  main := .readPre 0
  ΛFin := inferInstance
  σ := H5σ
  initialState := h5Initσ
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := h5Prog

def mkStk (s0 s1 s2 : List Bool) : ∀ k : Fin 3, List (H5Γ k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2

lemma mkStk_update_0 (s0 s0' s1 s2 : List Bool) :
    Function.update (mkStk s0 s1 s2) (0 : Fin 3) s0' = mkStk s0' s1 s2 := by
  funext k; fin_cases k <;> rfl

lemma mkStk_update_1 (s0 s1 s1' s2 : List Bool) :
    Function.update (mkStk s0 s1 s2) (1 : Fin 3) s1' = mkStk s0 s1' s2 := by
  funext k; fin_cases k <;> rfl

lemma mkStk_update_2 (s0 s1 s2 s2' : List Bool) :
    Function.update (mkStk s0 s1 s2) (2 : Fin 3) s2' = mkStk s0 s1 s2' := by
  funext k; fin_cases k <;> rfl

lemma initList_h5TM (s : List Bool) :
    initList h5TM s = ⟨some (.readPre 0), h5Initσ, mkStk s [] []⟩ := by
  simp only [initList, h5TM]
  congr 1; funext k; fin_cases k <;> rfl

lemma haltList_h5TM (s : List Bool) :
    haltList h5TM s = ⟨none, h5Initσ, mkStk [] [] s⟩ := by
  simp only [haltList, h5TM]
  congr 1; funext k; fin_cases k <;> rfl

lemma stepAux_pushRevAux_le (n : ℕ) (hn : n ≤ 51) (v : H5σ) (s2 : List Bool)
    (hdrop : (outList5 v.2).drop n = s2) :
    TM2.stepAux (pushRevAux n (load (fun _ => h5Initσ) halt)) v (mkStk [] [] s2) =
      ⟨none, h5Initσ, mkStk [] [] (outList5 v.2)⟩ := by
  induction n generalizing s2 with
  | zero =>
    simp only [List.drop_zero] at hdrop
    subst hdrop
    rfl
  | succ n ih =>
    have hlt : n < (outList5 v.2).length := by rw [outList5_length]; omega
    simp only [pushRevAux, TM2.stepAux]
    rw [mkStk_update_2]
    apply ih (by omega)
    dsimp only [mkStk]
    rw [List.getD_eq_getElem _ _ hlt, ← hdrop, List.cons_getElem_drop_succ]

def readBitLabel (k : ℕ) : H5Label :=
  if h : 25 - k < 25 then .readBit ⟨25 - k, h⟩ else .checkEnd

def readPreLabel (k : ℕ) : H5Label :=
  if h : 12 - k < 12 then .readPre ⟨12 - k, h⟩ else .readBit 0

def clearTmp_loop (v : H5σ) (ys : List Bool) :
    EvalsToInTime h5TM.step
      ⟨some .clearTmp, v, mkStk [] ys []⟩
      (some ⟨some .emit, (none, v.2), mkStk [] [] []⟩)
      (ys.length + 1) := by
  induction ys generalizing v with
  | nil =>
    have hstep : h5TM.step ⟨some .clearTmp, v, mkStk [] [] []⟩ =
        some ⟨some .emit, (none, v.2), mkStk [] [] []⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true]
      erw [mkStk_update_1]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : h5TM.step ⟨some .clearTmp, v, mkStk [] (b :: ys) []⟩ =
        some ⟨some .clearTmp, (some b, v.2), mkStk [] ys []⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false]
      erw [mkStk_update_1]; rfl
    have h1 : EvalsToInTime h5TM.step
        ⟨some .clearTmp, v, mkStk [] (b :: ys) []⟩
        (some ⟨some .clearTmp, (some b, v.2), mkStk [] ys []⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h5TM.step 1 (ys.length + 1) _ _ _ h1 (ih (some b, v.2))
    exact ⟨ht.toEvalsTo, by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toOut_loop (v : H5σ) (ys zs : List Bool) :
    EvalsToInTime h5TM.step
      ⟨some .toOut, v, mkStk [] ys zs⟩
      (some ⟨none, h5Initσ, mkStk [] [] (true :: (ys.reverse ++ zs))⟩)
      (ys.length + 1) := by
  induction ys generalizing v zs with
  | nil =>
    have hstep : h5TM.step ⟨some .toOut, v, mkStk [] [] zs⟩ =
        some ⟨none, h5Initσ, mkStk [] [] (true :: (([] : List Bool).reverse ++ zs))⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      erw [mkStk_update_1, mkStk_update_2]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b ys ih =>
    have hstep : h5TM.step ⟨some .toOut, v, mkStk [] (b :: ys) zs⟩ =
        some ⟨some .toOut, (some b, v.2), mkStk [] ys (b :: zs)⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [mkStk_update_1, mkStk_update_2]; rfl
    have h1 : EvalsToInTime h5TM.step
        ⟨some .toOut, v, mkStk [] (b :: ys) zs⟩
        (some ⟨some .toOut, (some b, v.2), mkStk [] ys (b :: zs)⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h5TM.step 1 (ys.length + 1) _ _ _ h1 (ih (some b, v.2) (b :: zs))
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toTmp_loop (v : H5σ) (xs ys : List Bool) :
    EvalsToInTime h5TM.step
      ⟨some .toTmp, v, mkStk xs ys []⟩
      (some ⟨some .toOut, (none, v.2), mkStk [] (xs.reverse ++ ys) []⟩)
      (xs.length + 1) := by
  induction xs generalizing v ys with
  | nil =>
    have hstep : h5TM.step ⟨some .toTmp, v, mkStk [] ys []⟩ =
        some ⟨some .toOut, (none, v.2), mkStk [] (([] : List Bool).reverse ++ ys) []⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, List.reverse_nil, List.nil_append]
      erw [mkStk_update_0]; rfl
    exact ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
  | cons b xs ih =>
    have hstep : h5TM.step ⟨some .toTmp, v, mkStk (b :: xs) ys []⟩ =
        some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩ := by
      simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
        List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
      erw [mkStk_update_0, mkStk_update_1]; rfl
    have h1 : EvalsToInTime h5TM.step
        ⟨some .toTmp, v, mkStk (b :: xs) ys []⟩
        (some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_refl _⟩
    have ht := EvalsToInTime.trans h5TM.step 1 (xs.length + 1) _ _ _ h1 (ih (some b, v.2) (b :: ys))
    exact ⟨⟨ht.steps, by simpa [List.reverse_cons, List.append_assoc] using ht.evals_in_steps⟩,
      by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩

def toTmp_to_halt (v : H5σ) (xs ys : List Bool) :
    EvalsToInTime h5TM.step
      ⟨some .toTmp, v, mkStk xs ys []⟩
      (some ⟨none, h5Initσ, mkStk [] [] (true :: (ys.reverse ++ xs))⟩)
      (xs.length + (xs.length + ys.length) + 2) := by
  have h1 := toTmp_loop v xs ys
  have h2 := toOut_loop (none, v.2) (xs.reverse ++ ys) []
  have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
  refine ⟨⟨ht.steps, ?_⟩, ?_⟩
  · simpa [List.reverse_append, List.reverse_reverse, List.append_nil] using ht.evals_in_steps
  · dsimp only
    have := ht.steps_le_m
    simp only [List.length_append, List.length_reverse] at this
    omega

def step1 {c c' : h5TM.Cfg} (h : h5TM.step c = some c') :
    EvalsToInTime h5TM.step c (some c') 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩, le_refl _⟩

lemma step_readPre_match (i : Fin 12) (v : H5σ) (xs ys : List Bool) :
    h5TM.step ⟨some (.readPre i), v, mkStk (preBit i :: xs) ys []⟩ =
      some ⟨some (nextPreLabel i), (some (preBit i), v.2), mkStk xs (preBit i :: ys) []⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readPre_nil (i : Fin 12) (v : H5σ) (ys : List Bool) :
    h5TM.step ⟨some (.readPre i), v, mkStk [] ys []⟩ =
      some ⟨some .toOut, (none, v.2), mkStk [] ys []⟩ := by
  have hne : ((none : Option Bool) == some (preBit i)) = false := rfl
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_nil, List.tail_nil, hne, cond_false, Option.isNone_none, cond_true]
  erw [mkStk_update_0]; rfl

lemma step_readPre_mismatch (i : Fin 12) (v : H5σ) (b : Bool) (hb : b ≠ preBit i) (xs ys : List Bool) :
    h5TM.step ⟨some (.readPre i), v, mkStk (b :: xs) ys []⟩ =
      some ⟨some .toTmp, (some b, v.2), mkStk xs (b :: ys) []⟩ := by
  have hbeq : ((some b : Option Bool) == some (preBit i)) = false := by
    simp [hb]
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, hbeq, cond_false, Option.isNone_some, Option.getD_some]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readBit_cons (i : Fin 25) (v : H5σ) (b : Bool) (xs ys : List Bool) :
    h5TM.step ⟨some (.readBit i), v, mkStk (b :: xs) ys []⟩ =
      some ⟨some (nextBitLabel i), (some b, fun j => if j = i then b else v.2 j),
        mkStk xs (b :: ys) []⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_cons, List.tail_cons, Option.isNone_some, cond_false, Option.getD_some]
  erw [mkStk_update_0, mkStk_update_1]; rfl

lemma step_readBit_nil (i : Fin 25) (v : H5σ) (ys : List Bool) :
    h5TM.step ⟨some (.readBit i), v, mkStk [] ys []⟩ =
      some ⟨some .toOut, (none, fun j => if j = i then false else v.2 j), mkStk [] ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_nil, List.tail_nil, Option.isNone_none, cond_true, Option.getD_none]
  erw [mkStk_update_0]; rfl

lemma step_checkEnd_nil (v : H5σ) (ys : List Bool) :
    h5TM.step ⟨some .checkEnd, v, mkStk [] ys []⟩ =
      some ⟨some .clearTmp, (none, v.2), mkStk [] ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_nil, Option.isNone_none, cond_true]
  rfl

lemma step_checkEnd_cons (v : H5σ) (b : Bool) (xs ys : List Bool) :
    h5TM.step ⟨some .checkEnd, v, mkStk (b :: xs) ys []⟩ =
      some ⟨some .toTmp, (some b, v.2), mkStk (b :: xs) ys []⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog, TM2.stepAux, mkStk,
    List.head?_cons, Option.isNone_some, cond_false]
  rfl

lemma step_emit (v : H5σ) :
    h5TM.step ⟨some .emit, v, mkStk [] [] []⟩ =
      some ⟨none, h5Initσ, mkStk [] [] (outList5 v.2)⟩ := by
  simp only [FinTM2.step, TM2.step, h5TM, h5Prog]
  have hdrop : (outList5 v.2).drop 51 = [] := by
    rw [List.drop_eq_nil_of_le (by rw [outList5_length])]
  exact congrArg some (stepAux_pushRevAux_le 51 (le_refl 51) v [] hdrop)

def evalsFromCheckEnd (v : H5σ) (xs ys : List Bool) (hv : ys.length = 37) :
    EvalsToInTime h5TM.step
      ⟨some .checkEnd, v, mkStk xs ys []⟩
      (some ⟨none, h5Initσ, mkStk [] []
        (match xs with | [] => outList5 v.2 | _ :: _ => true :: (ys.reverse ++ xs))⟩)
      (2 * (ys.length + xs.length) + 45) := by
  cases xs with
  | nil =>
    have h1 := step1 (step_checkEnd_nil v ys)
    have h2 := clearTmp_loop (none, v.2) ys
    have h3 := step1 (step_emit (none, v.2))
    have h12 := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
    have h123 := EvalsToInTime.trans h5TM.step _ _ _ _ _ h12 h3
    exact ⟨h123.toEvalsTo, by have := h123.steps_le_m; simp at *; omega⟩
  | cons b xs =>
    have h1 := step1 (step_checkEnd_cons v b xs ys)
    have h2 := toTmp_to_halt (some b, v.2) (b :: xs) ys
    have h12 := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
    exact ⟨h12.toEvalsTo, by have := h12.steps_le_m; simp at *; omega⟩

lemma readBitLabel_zero : readBitLabel 0 = .checkEnd := rfl

lemma readBitLabel_succ (k : ℕ) (hk : k < 25) :
    readBitLabel (k + 1) = .readBit ⟨25 - (k + 1), by omega⟩ := by
  unfold readBitLabel
  have hlt : 25 - (k + 1) < 25 := by omega
  rw [dif_pos hlt]

lemma nextBitLabel_eq (k : ℕ) (hk : k < 25) :
    nextBitLabel ⟨25 - (k + 1), by omega⟩ = readBitLabel k := by
  unfold nextBitLabel readBitLabel
  dsimp only
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

def evalsFromReadBit (k : ℕ) (hk : k ≤ 25) :
    ∀ (v : H5σ) (xs ys : List Bool),
      ys.length = 12 + (25 - k) →
      EvalsToInTime h5TM.step
        ⟨some (readBitLabel k), v, mkStk xs ys []⟩
        (some ⟨none, h5Initσ, mkStk [] []
          (if xs.length = k then
             outList5 (fun j : Fin 25 => if j.1 < 25 - k then v.2 j else xs.getD (j.1 - (25 - k)) false)
           else true :: (ys.reverse ++ xs))⟩)
        (2 * (ys.length + xs.length) + 45 + k) := by
  induction k with
  | zero =>
    intro v xs ys hys
    rw [readBitLabel_zero]
    have he := evalsFromCheckEnd v xs ys (by omega)
    cases xs with
    | nil =>
      refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
      have hfn : (fun j : Fin 25 => if j.1 < 25 - 0 then v.2 j else ([] : List Bool).getD (j.1 - (25 - 0)) false) = v.2 := by
        funext j; simp [j.2]
      have hout : outList5 v.2 =
          (if ([] : List Bool).length = 0 then
            outList5 (fun j : Fin 25 => if j.1 < 25 - 0 then v.2 j else ([] : List Bool).getD (j.1 - (25 - 0)) false)
          else true :: (ys.reverse ++ [])) := by
        rw [if_pos List.length_nil, hfn]
      exact he.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
    | cons b xs =>
      refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
      have hout : true :: (ys.reverse ++ b :: xs) =
          (if (b :: xs).length = 0 then
            outList5 (fun j : Fin 25 => if j.1 < 25 - 0 then v.2 j else (b :: xs).getD (j.1 - (25 - 0)) false)
          else true :: (ys.reverse ++ b :: xs)) := by
        rw [if_neg (by simp)]
      exact he.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
  | succ k ih =>
    intro v xs ys hys
    have hlt : 25 - (k + 1) < 25 := by omega
    let idx : Fin 25 := ⟨25 - (k + 1), hlt⟩
    rw [readBitLabel_succ k (by omega)]
    cases xs with
    | nil =>
      have h1 := step1 (step_readBit_nil idx v ys)
      have h2 := toOut_loop (none, fun j => if j = idx then false else v.2 j) ys []
      have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
      refine ⟨⟨ht.steps, ?_⟩, by have := ht.steps_le_m; simp at *; omega⟩
      have hout : true :: (ys.reverse ++ []) =
          (if ([] : List Bool).length = k + 1 then
            outList5 (fun j : Fin 25 => if j.1 < 25 - (k + 1) then v.2 j else ([] : List Bool).getD (j.1 - (25 - (k + 1))) false)
          else true :: (ys.reverse ++ [])) := by
        rw [if_neg (by simp)]
      exact ht.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
    | cons b xs =>
      have h1 := step1 (step_readBit_cons idx v b xs ys)
      rw [nextBitLabel_eq k (by omega)] at h1
      let v' : H5σ := (some b, fun j => if j = idx then b else v.2 j)
      have h2 := ih (by omega) v' xs (b :: ys) (by simp; omega)
      have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
      refine ⟨⟨ht.steps, ?_⟩, ?_⟩
      · have hfn : (fun j : Fin 25 => if j.1 < 25 - k then v'.2 j else xs.getD (j.1 - (25 - k)) false) =
            (fun j : Fin 25 => if j.1 < 25 - (k + 1) then v.2 j else (b :: xs).getD (j.1 - (25 - (k + 1))) false) := by
          funext j
          by_cases h1j : j.1 < 25 - (k + 1)
          · have h2j : j.1 < 25 - k := by omega
            have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
            rw [if_pos h2j, if_pos h1j]
            dsimp only [v']
            rw [if_neg hne]
          · by_cases h2j : j.1 = 25 - (k + 1)
            · have heq : j = idx := Fin.ext h2j
              have h3j : j.1 < 25 - k := by omega
              have hsub : j.1 - (25 - (k + 1)) = 0 := by omega
              rw [if_pos h3j, if_neg h1j, hsub]
              dsimp only [v']
              rw [if_pos heq]
              rfl
            · have h3j : ¬ j.1 < 25 - k := by omega
              have hsub : j.1 - (25 - (k + 1)) = (j.1 - (25 - k)) + 1 := by omega
              rw [if_neg h3j, if_neg h1j, hsub]
              rfl
        have hout :
            (if xs.length = k then
              outList5 (fun j : Fin 25 => if j.1 < 25 - k then v'.2 j else xs.getD (j.1 - (25 - k)) false)
            else true :: ((b :: ys).reverse ++ xs)) =
            (if (b :: xs).length = k + 1 then
              outList5 (fun j : Fin 25 => if j.1 < 25 - (k + 1) then v.2 j else (b :: xs).getD (j.1 - (25 - (k + 1))) false)
            else true :: (ys.reverse ++ b :: xs)) := by
          have hlen : (b :: xs).length = k + 1 ↔ xs.length = k := by simp
          by_cases hx : xs.length = k
          · rw [if_pos hx, if_pos (hlen.mpr hx), hfn]
          · rw [if_neg hx, if_neg (fun h => hx (hlen.mp h)), List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ht.evals_in_steps.trans
          (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
      · have := ht.steps_le_m
        simp only [List.length_cons] at this ⊢
        omega

lemma readPreLabel_zero : readPreLabel 0 = .readBit 0 := rfl

lemma readPreLabel_succ (k : ℕ) (hk : k < 12) :
    readPreLabel (k + 1) = .readPre ⟨12 - (k + 1), by omega⟩ := by
  unfold readPreLabel
  have hlt : 12 - (k + 1) < 12 := by omega
  rw [dif_pos hlt]

lemma nextPreLabel_eq (k : ℕ) (hk : k < 12) :
    nextPreLabel ⟨12 - (k + 1), by omega⟩ = readPreLabel k := by
  unfold nextPreLabel readPreLabel
  dsimp only
  split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; dsimp only; omega)

def evalsFromReadPre (k : ℕ) (hk : k ≤ 12) :
    ∀ (v : H5σ) (xs ys : List Bool),
      ys.length = 12 - k →
      EvalsToInTime h5TM.step
        ⟨some (readPreLabel k), v, mkStk xs ys []⟩
        (some ⟨none, h5Initσ, mkStk [] []
          (if xs.take k == preSuffix k && xs.length == k + 25 then
             outList5 (listToBits25 (xs.drop k))
           else true :: (ys.reverse ++ xs))⟩)
        (2 * (ys.length + xs.length) + 70 + k) := by
  induction k with
  | zero =>
    intro v xs ys hys
    rw [readPreLabel_zero]
    have he := evalsFromReadBit 25 (le_refl 25) v xs ys (by omega)
    have hlbl : readBitLabel 25 = .readBit 0 := rfl
    rw [hlbl] at he
    refine ⟨⟨he.steps, ?_⟩, by have := he.steps_le_m; omega⟩
    have hcond : (xs.take 0 == preSuffix 0 && xs.length == 0 + 25) = true ↔ xs.length = 25 := by
      simp [preSuffix_zero]
    have hfn : (fun j : Fin 25 => if j.1 < 25 - 25 then v.2 j else xs.getD (j.1 - (25 - 25)) false) =
        listToBits25 (xs.drop 0) := by
      funext j; simp [listToBits25]
    have hout :
        (if xs.length = 25 then
           outList5 (fun j : Fin 25 => if j.1 < 25 - 25 then v.2 j else xs.getD (j.1 - (25 - 25)) false)
         else true :: (ys.reverse ++ xs)) =
        (if xs.take 0 == preSuffix 0 && xs.length == 0 + 25 then
           outList5 (listToBits25 (xs.drop 0))
         else true :: (ys.reverse ++ xs)) := by
      by_cases hx : xs.length = 25
      · rw [if_pos hx, if_pos (hcond.mpr hx), hfn]
      · rw [if_neg hx, if_neg (fun h => hx (hcond.mp h))]
    exact he.evals_in_steps.trans
      (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
  | succ k ih =>
    intro v xs ys hys
    have hlt : 12 - (k + 1) < 12 := by omega
    let idx : Fin 12 := ⟨12 - (k + 1), hlt⟩
    rw [readPreLabel_succ k (by omega)]
    have hps := preSuffix_succ k (by omega)
    cases xs with
    | nil =>
      have h1 := step1 (step_readPre_nil idx v ys)
      have h2 := toOut_loop (none, v.2) ys []
      have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
      have hno : (([] : List Bool).take (k + 1) == preSuffix (k + 1) && ([] : List Bool).length == k + 1 + 25) = false := by
        rw [hps]; simp
      refine ⟨⟨ht.steps, ?_⟩, by have := ht.steps_le_m; simp at *; omega⟩
      have hout : true :: (ys.reverse ++ []) =
          (if ([] : List Bool).take (k + 1) == preSuffix (k + 1) && ([] : List Bool).length == k + 1 + 25 then
             outList5 (listToBits25 (([] : List Bool).drop (k + 1)))
           else true :: (ys.reverse ++ [])) := by
        rw [hno]; rfl
      exact ht.evals_in_steps.trans
        (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
    | cons b xs =>
      by_cases hb : b = preBit idx
      · subst hb
        have h1 := step1 (step_readPre_match idx v xs ys)
        rw [nextPreLabel_eq k (by omega)] at h1
        have h2 := ih (by omega) (some (preBit idx), v.2) xs (preBit idx :: ys) (by simp; omega)
        have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
        refine ⟨⟨ht.steps, ?_⟩, ?_⟩
        · have hcond : ((preBit idx :: xs).take (k + 1) == preSuffix (k + 1) && (preBit idx :: xs).length == k + 1 + 25) =
              (xs.take k == preSuffix k && xs.length == k + 25) := by
            rw [hps]
            simp only [List.take_succ_cons, List.length_cons, idx]
            have hlen : (xs.length + 1 == k + 1 + 25) = (xs.length == k + 25) := by
              by_cases h : xs.length = k + 25
              · rw [h]; simp
              · have h1 : xs.length + 1 ≠ k + 1 + 25 := by omega
                have hb1 : (xs.length + 1 == k + 1 + 25) = false := beq_false_of_ne h1
                have hb2 : (xs.length == k + 25) = false := beq_false_of_ne h
                rw [hb1, hb2]
            simp only [hlen]
            have hhd : ((preBit idx :: List.take k xs) == (preBit idx :: preSuffix k)) =
                (List.take k xs == preSuffix k) := by
              simp
            rw [hhd]
          have hout :
              (if (List.take k xs == preSuffix k && xs.length == k + 25) = true then
                outList5 (listToBits25 (List.drop k xs))
              else true :: ((preBit idx :: ys).reverse ++ xs)) =
              (if (List.take (k + 1) (preBit idx :: xs) == preSuffix (k + 1) && (preBit idx :: xs).length == k + 1 + 25) = true then
                outList5 (listToBits25 (List.drop (k + 1) (preBit idx :: xs)))
              else true :: (ys.reverse ++ preBit idx :: xs)) := by
            rw [hcond, List.drop_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ht.evals_in_steps.trans
            (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
        · have := ht.steps_le_m
          simp only [List.length_cons] at this ⊢
          omega
      · have h1 := step1 (step_readPre_mismatch idx v b hb xs ys)
        have h2 := toTmp_to_halt (some b, v.2) xs (b :: ys)
        have ht := EvalsToInTime.trans h5TM.step _ _ _ _ _ h1 h2
        have hno : ((b :: xs).take (k + 1) == preSuffix (k + 1) && (b :: xs).length == k + 1 + 25) = false := by
          rw [hps, List.take_succ_cons]
          have hne : (b :: xs.take k) ≠ (preBit idx :: preSuffix k) := fun h => by
            injection h with hhead _; exact hb hhead
          have hbf : ((b :: xs.take k) == (preBit idx :: preSuffix k)) = false := beq_false_of_ne hne
          rw [hbf]; rfl
        refine ⟨⟨ht.steps, ?_⟩, ?_⟩
        · have hout : true :: ((b :: ys).reverse ++ xs) =
              (if (List.take (k + 1) (b :: xs) == preSuffix (k + 1) && (b :: xs).length == k + 1 + 25) = true then
                outList5 (listToBits25 (List.drop (k + 1) (b :: xs)))
              else true :: (ys.reverse ++ b :: xs)) := by
            rw [hno]
            simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ht.evals_in_steps.trans
            (congrArg (fun out => some (⟨none, h5Initσ, mkStk [] [] out⟩ : h5TM.Cfg)) hout)
        · have := ht.steps_le_m
          simp only [List.length_cons] at this ⊢
          omega

theorem h5_tm2 : Nonempty (TM2ComputableInPolyTime id id h5) := by
  refine ⟨{
    tm := h5TM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 90
    outputsFun := fun s => ?_
  }⟩
  have he := evalsFromReadPre 12 (le_refl 12) h5Initσ s [] rfl
  have hlbl : readPreLabel 12 = .readPre 0 := rfl
  rw [hlbl] at he
  have hmap1 : List.map (Equiv.refl Bool).invFun s = s := List.map_id' s
  have hmap2 : List.map (Equiv.refl Bool).invFun (h5 s) = h5 s := List.map_id' (h5 s)
  have hinit : initList h5TM (List.map (Equiv.refl Bool).invFun s) =
      ⟨some (.readPre 0), h5Initσ, mkStk s [] []⟩ := by
    erw [hmap1]; exact initList_h5TM s
  have hhalt : haltList h5TM (List.map (Equiv.refl Bool).invFun (h5 s)) =
      ⟨none, h5Initσ, mkStk [] [] (h5 s)⟩ := by
    erw [hmap2]; exact haltList_h5TM (h5 s)
  have hout : (if s.take 12 == preSuffix 12 && s.length == 12 + 25 then
      outList5 (listToBits25 (s.drop 12)) else true :: (([] : List Bool).reverse ++ s)) = h5 s := by
    rfl
  rw [hout] at he
  change EvalsToInTime h5TM.step (initList h5TM (List.map (Equiv.refl Bool).invFun s))
    (some (haltList h5TM (List.map (Equiv.refl Bool).invFun (h5 s)))) _
  rw [hinit, hhalt]
  refine ⟨he.toEvalsTo, ?_⟩
  have := he.steps_le_m
  simp only [id_eq, List.length_nil, zero_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at this ⊢
  omega

end H5Machine

lemma encode_m5 (A : Fin 5 → Fin 5 → Bool) :
    h5 (encode A) = false :: encode (tableMat (permRec A + 1)) := by
  let tail : List Bool :=
    [A 0 0, A 0 1, A 0 2, A 0 3, A 0 4,
     A 1 0, A 1 1, A 1 2, A 1 3, A 1 4,
     A 2 0, A 2 1, A 2 2, A 2 3, A 2 4,
     A 3 0, A 3 1, A 3 2, A 3 3, A 3 4,
     A 4 0, A 4 1, A 4 2, A 4 3, A 4 4]
  have henc : encode A = preSuffix 12 ++ tail := by
    rw [preSuffix_twelve]
    simp [encode, List.ofFn_succ, tail]
  have hplen : (preSuffix 12).length = 12 := by rw [preSuffix_twelve]; rfl
  have htlen : tail.length = 25 := rfl
  have htake : (encode A).take 12 = preSuffix 12 := by
    rw [henc, List.take_left' hplen]
  have hlen : (encode A).length = 37 := by
    rw [henc, List.length_append, hplen, htlen]
  have hdrop : (encode A).drop 12 = tail := by
    rw [henc, List.drop_left' hplen]
  have hmat : bitsToMat5 (listToBits25 tail) = A := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold h5
  rw [htake, hlen, hdrop]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, outList5, hmat]

lemma encode_m6 {m : ℕ} (hm : 6 ≤ m) (A : Fin m → Fin m → Bool) :
    h5 (encode A) = true :: encode A := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  have hrep : List.replicate (k + 6) true =
      true :: true :: true :: true :: true :: true :: List.replicate k true := by
    simp [List.replicate_succ]
  have hne : (encode A).take 12 ≠ preSuffix 12 := by
    intro h
    rw [preSuffix_twelve] at h
    simp [encode, hrep] at h
  unfold h5
  have hbeq : ((encode A).take 12 == preSuffix 12) = false := by
    simp [hne]
  simp [hbeq]

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1.H1 := by
  refine ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.h5,
    OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.h5_tm2, ?_⟩
  intro m A hm5 _hdiag _hm2
  by_cases h5eq : m = 5
  · subst h5eq
    left
    refine ⟨rfl, 6, 6, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.tableMat
      (OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.permRec A + 1), ?_, ?_⟩
    · exact OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.encode_m5 A
    · have hrange := OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.permRec_fin5_range A
      have hk : (1 ≤ OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.permRec A + 1 ∧
          OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.permRec A + 1 ≤ 97) ∨
          OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.permRec A + 1 = 121 := by
        rcases hrange with hle | heq
        · left; omega
        · right; omega
      rw [OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.matchings_tableMat _ hk,
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.matchings_eq_permRec]
  · right
    have hm6 : 6 ≤ m := by omega
    exact ⟨hm6, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H1.encode_m6 hm6 A⟩
