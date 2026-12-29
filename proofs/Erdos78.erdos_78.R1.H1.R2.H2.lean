import OMAReductions.R_Erdos78_erdos_78_R1_H1_R2

/-!
# Proof of `Erdos78.erdos_78.R1.H1.R2.H2`

Given `p : List Bool × List Bool → Bool` with `IsPolyTime p`, we define `buildL p n` iteratively
by `buildL p n 0 = []` and `buildL p n (i + 1) = buildL p n i ++ [p (List.replicate n true, buildL p n i)]`,
and set `a (s, u, v) = if u < s.length ∧ v < s.length ∧ u < v then (buildL p s.length (s.length * s.length)).getD (u * s.length + v) false else false`.

For any `f : Fin 4 → Fin 4 → Bool → Bool → Bool`, we construct an explicit `Turing.FinTM2`
embedding the polynomial-time machine for `p` as a direct subroutine on disjoint stacks and labels,
prove step-by-step functional correctness via `StateTransition.EvalsToInTime`, and bound the total
step count by an explicit `Polynomial ℕ` in `(bitEncode x).length`.
-/

open ComplexityTheory Computability Turing StateTransition BitstringEncoding

namespace Erdos78H2Proof

/- ### Part 1: Specification of `buildL`, `aFn`, and bitstring encoding lemmas -/

def buildL (p : List Bool × List Bool → Bool) (n : ℕ) : ℕ → List Bool
  | 0 => []
  | i + 1 => buildL p n i ++ [p (List.replicate n true, buildL p n i)]

def aFn (p : List Bool × List Bool → Bool) (x : List Bool × ℕ × ℕ) : Bool :=
  let n := x.1.length
  if x.2.1 < n ∧ x.2.2 < n ∧ x.2.1 < x.2.2 then
    (buildL p n (n * n)).getD (x.2.1 * n + x.2.2) false
  else false

lemma buildL_length (p : List Bool × List Bool → Bool) (n k : ℕ) :
    (buildL p n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildL, ih]

lemma buildL_getD (p : List Bool × List Bool → Bool) (n : ℕ) :
    ∀ k i : ℕ, i < k → (buildL p n k).getD i false = p (List.replicate n true, buildL p n i) := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [buildL, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append, buildL_length]
    split_ifs with h
    · simpa [List.getD_eq_getElem?_getD] using ih i h
    · have hik : i = k := by omega
      subst hik
      simp

lemma aFn_lt (p : List Bool × List Bool → Bool) {n u v : ℕ} (hu : u < n) (hv : v < n) (huv : u < v) :
    aFn p (List.replicate n true, u, v) = p (List.replicate n true, buildL p n (u * n + v)) := by
  have hidx : u * n + v < n * n := by
    have h1 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  simp only [aFn, List.length_replicate, hu, hv, huv, and_self, ↓reduceIte]
  exact buildL_getD p n (n * n) (u * n + v) hidx

lemma aFn_false_of_not (p : List Bool × List Bool → Bool) {n u v : ℕ}
    (h : ¬ (u < n ∧ v < n ∧ u < v)) :
    aFn p (List.replicate n true, u, v) = false := by
  simp [aFn, h]

lemma bitEncode_list_bool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_list_bool_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl

lemma bitEncode_list_bool_append (l₁ l₂ : List Bool) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons b t ih =>
    rw [List.cons_append, bitEncode_list_bool_cons, bitEncode_list_bool_cons, ih]
    rfl

lemma delimit_bitEncode_list_bool_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl

lemma delimit_bitEncode_replicate_succ (n : ℕ) :
    delimit (bitEncode (List.replicate (n + 1) true)) =
      true :: true :: true :: true :: true :: false :: delimit (bitEncode (List.replicate n true)) := by
  rw [List.replicate_succ]
  rfl

lemma bitEncode_list_bool_length (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_bool_cons]
    simp [ih]
    omega

lemma num_eq_of_natCast_eq (k : ℕ) (q : Num) (h : (q : ℕ) = k) : (k : Num) = q := by
  rw [← h, Num.of_to_nat]

lemma natCast_posNum_exists (k : ℕ) : ∃ p : PosNum, ((k + 1 : ℕ) : Num) = Num.pos p ∧ (p : ℕ) = k + 1 := by
  cases h : ((k + 1 : ℕ) : Num) with
  | zero =>
    have h0 : ((((k + 1 : ℕ) : Num) : ℕ)) = k + 1 := Num.to_of_nat (k + 1)
    rw [h] at h0
    simp at h0
  | pos p =>
    refine ⟨p, rfl, ?_⟩
    have h0 : ((((k + 1 : ℕ) : Num) : ℕ)) = k + 1 := Num.to_of_nat (k + 1)
    rw [h] at h0
    exact h0

lemma encodeNat_zero : encodeNat 0 = [] := rfl

lemma encodeNat_two_mul_add_one (k : ℕ) :
    encodeNat (2 * k + 1) = true :: encodeNat k := by
  cases k with
  | zero => rfl
  | succ j =>
    obtain ⟨p, hp, hpval⟩ := natCast_posNum_exists j
    have hq : ((2 * (j + 1) + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
      apply num_eq_of_natCast_eq
      change ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (j + 1) + 1
      simp [PosNum.cast_bit1, hpval]
      omega
    change encodeNum ((2 * (j + 1) + 1 : ℕ) : Num) = true :: encodeNum ((j + 1 : ℕ) : Num)
    rw [hq, hp]
    rfl

lemma encodeNat_two_mul_succ (k : ℕ) :
    encodeNat (2 * (k + 1)) = false :: encodeNat (k + 1) := by
  obtain ⟨p, hp, hpval⟩ := natCast_posNum_exists k
  have hq : ((2 * (k + 1) : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
    apply num_eq_of_natCast_eq
    change ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (k + 1)
    simp [PosNum.cast_bit0, hpval]
    omega
  change encodeNum ((2 * (k + 1) : ℕ) : Num) = false :: encodeNum ((k + 1 : ℕ) : Num)
  rw [hq, hp]
  rfl

lemma encodePosNum_mem_true : ∀ p : PosNum, true ∈ encodePosNum p
  | .one => List.mem_singleton_self true
  | .bit0 p => List.mem_cons_of_mem false (encodePosNum_mem_true p)
  | .bit1 _ => List.mem_cons_self

lemma encodeNat_succ_mem_true (k : ℕ) : true ∈ encodeNat (k + 1) := by
  obtain ⟨p, hp, _⟩ := natCast_posNum_exists k
  change true ∈ encodeNum ((k + 1 : ℕ) : Num)
  rw [hp]
  exact encodePosNum_mem_true p

lemma encodeNat_ne_nil_of_pos {k : ℕ} (hk : 0 < k) : encodeNat k ≠ [] := by
  cases k with
  | zero => omega
  | succ m =>
    intro h
    have hm := encodeNat_succ_mem_true m
    rw [h] at hm
    simp at hm

lemma encodeNat_split_bit (k : ℕ) :
    (encodeNat k = [] ∧ k = 0) ∨
    (∃ b : Bool, encodeNat k = b :: encodeNat (k / 2) ∧ k % 2 = if b then 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · cases m with
      | zero => omega
      | succ j =>
        have hk_eq : k = 2 * (j + 1) := by omega
        rw [hk_eq, encodeNat_two_mul_succ]
        refine ⟨false, ?_, ?_⟩
        · simp [show 2 * (j + 1) / 2 = j + 1 by omega]
        · simp
    · have hk_eq : k = 2 * m + 1 := by omega
      rw [hk_eq, encodeNat_two_mul_add_one]
      refine ⟨true, ?_, ?_⟩
      · simp [show (2 * m + 1) / 2 = m by omega]
      · simp

def decBits : List Bool → List Bool
  | [] => []
  | false :: t => true :: decBits t
  | true :: [] => []
  | true :: b :: t => false :: b :: t

lemma decBits_encodeNat_succ : ∀ k : ℕ, decBits (encodeNat (k + 1)) = encodeNat k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · cases m with
        | zero => omega
        | succ j =>
          have h1 : k + 1 = 2 * (j + 1) := by omega
          have h2 : k = 2 * j + 1 := by omega
          rw [h1, encodeNat_two_mul_succ, decBits, ih j (by omega), h2, encodeNat_two_mul_add_one]
      · cases m with
        | zero => omega
        | succ j =>
          have h1 : k + 1 = 2 * (j + 1) + 1 := by omega
          have h2 : k = 2 * (j + 1) := by omega
          have hne : encodeNat (j + 1) ≠ [] := encodeNat_ne_nil_of_pos (by omega)
          cases he : encodeNat (j + 1) with
          | nil => exact (hne he).elim
          | cons b t =>
            rw [h1, encodeNat_two_mul_add_one, he, decBits, h2, encodeNat_two_mul_succ, he]

lemma decBits_length_le : ∀ l : List Bool, (decBits l).length ≤ l.length
  | [] => le_rfl
  | false :: t => by simp [decBits, decBits_length_le t]
  | true :: [] => by simp [decBits]
  | true :: b :: t => by simp [decBits]

lemma encodeNat_length_mono {a b : ℕ} (h : a ≤ b) : (encodeNat a).length ≤ (encodeNat b).length := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · calc (encodeNat a).length ≤ (encodeNat b).length := ih (by omega)
        _ = (decBits (encodeNat (b + 1))).length := by rw [decBits_encodeNat_succ]
        _ ≤ (encodeNat (b + 1)).length := decBits_length_le _

lemma encodeNat_div_four_length_le (k : ℕ) : (encodeNat (k / 4)).length ≤ (encodeNat k).length :=
  encodeNat_length_mono (Nat.div_le_self k 4)

lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/- ### Part 2: Generic `EvalsToInTime` helpers -/

def Evals {σ : Type*} (step : σ → Option σ) (a b : σ) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime step a (some b) t)

lemma evals_refl {σ : Type*} {step : σ → Option σ} (a : σ) : Evals step a a 0 :=
  ⟨EvalsToInTime.refl step a⟩

lemma evals_step {σ : Type*} {step : σ → Option σ} {a b : σ} (h : step a = some b) :
    Evals step a b 1 :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

lemma evals_trans {σ : Type*} {step : σ → Option σ} {a b c : σ} {t₁ t₂ : ℕ}
    (h₁ : Evals step a b t₁) (h₂ : Evals step b c t₂) : Evals step a c (t₁ + t₂) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step t₁ t₂ a b (some c) e₁ e₂⟩

lemma evals_mono {σ : Type*} {step : σ → Option σ} {a b : σ} {t₁ t₂ : ℕ}
    (h : Evals step a b t₁) (hle : t₁ ≤ t₂) : Evals step a b t₂ := by
  obtain ⟨e⟩ := h
  exact ⟨{ e with steps_le_m := le_trans e.steps_le_m hle }⟩

lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) :
    ∀ n : ℕ, (flip bind step)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_bind_none step n

/- ### Part 3: Concrete `FinTM2` construction embedding `compP` -/

inductive AuxK
  | kIn | kOut
  | kN | kNSave
  | kUbin | kVbin | kTmp
  | kUun | kVun | kUunSave | kVunSave
  | kIdx | kL | kLSave
  deriving DecidableEq

def auxKList : List AuxK :=
  [.kIn, .kOut, .kN, .kNSave, .kUbin, .kVbin, .kTmp,
   .kUun, .kVun, .kUunSave, .kVunSave, .kIdx, .kL, .kLSave]

instance : Fintype AuxK where
  elems := ⟨auxKList, by decide⟩
  complete x := by cases x <;> simp [auxKList]

inductive AuxL
  | parseS
  | parseU0 | parseU1 | parseUrest | revU
  | parseV0 | parseV1 | parseVrest | revV
  | convUCheck | decUScan | decUDump | restoreNU
  | convVCheck | decVScan | decVDump | restoreNV
  | cmpUV
  | prepV1 | prepV2 | prepU1 | prepU2 | swapVtoU
  | mulLoop | mulCopyN | mulRestN
  | encL | restL | encN | restN | afterP
  | cl0 | cl1 | cl2 | cl3 | cl4 | cl5 | cl6 | cl7 | cl8 | cl9 | cl10 | cl11 | cl12
  | finish
  deriving DecidableEq

def auxLList : List AuxL :=
  [.parseS,
   .parseU0, .parseU1, .parseUrest, .revU,
   .parseV0, .parseV1, .parseVrest, .revV,
   .convUCheck, .decUScan, .decUDump, .restoreNU,
   .convVCheck, .decVScan, .decVDump, .restoreNV,
   .cmpUV,
   .prepV1, .prepV2, .prepU1, .prepU2, .swapVtoU,
   .mulLoop, .mulCopyN, .mulRestN,
   .encL, .restL, .encN, .restN, .afterP,
   .cl0, .cl1, .cl2, .cl3, .cl4, .cl5, .cl6, .cl7, .cl8, .cl9, .cl10, .cl11, .cl12,
   .finish]

instance : Fintype AuxL where
  elems := ⟨auxLList, by decide⟩
  complete x := by cases x <;> simp [auxLList]

structure AuxState where
  uMod : Fin 4
  vMod : Fin 4
  c4 : Fin 4
  dir : Bool
  cur : Bool
  flag : Bool
  ans : Bool
  deriving DecidableEq

instance : Fintype AuxState :=
  Fintype.ofEquiv (Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨a, b, c, d, e, g, h⟩ => ⟨a, b, c, d, e, g, h⟩
      invFun := fun s => (s.uMod, s.vMod, s.c4, s.dir, s.cur, s.flag, s.ans)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

def AuxState.init : AuxState := ⟨0, 0, 0, false, false, false, false⟩

structure AuxStacks where
  kIn : List Bool := []
  kOut : List Bool := []
  kN : List Bool := []
  kNSave : List Bool := []
  kUbin : List Bool := []
  kVbin : List Bool := []
  kTmp : List Bool := []
  kUun : List Bool := []
  kVun : List Bool := []
  kUunSave : List Bool := []
  kVunSave : List Bool := []
  kIdx : List Bool := []
  kL : List Bool := []
  kLSave : List Bool := []

def AuxStacks.get (A : AuxStacks) : AuxK → List Bool
  | .kIn => A.kIn
  | .kOut => A.kOut
  | .kN => A.kN
  | .kNSave => A.kNSave
  | .kUbin => A.kUbin
  | .kVbin => A.kVbin
  | .kTmp => A.kTmp
  | .kUun => A.kUun
  | .kVun => A.kVun
  | .kUunSave => A.kUunSave
  | .kVunSave => A.kVunSave
  | .kIdx => A.kIdx
  | .kL => A.kL
  | .kLSave => A.kLSave

def AuxStacks.set (A : AuxStacks) : AuxK → List Bool → AuxStacks
  | .kIn, l => { A with kIn := l }
  | .kOut, l => { A with kOut := l }
  | .kN, l => { A with kN := l }
  | .kNSave, l => { A with kNSave := l }
  | .kUbin, l => { A with kUbin := l }
  | .kVbin, l => { A with kVbin := l }
  | .kTmp, l => { A with kTmp := l }
  | .kUun, l => { A with kUun := l }
  | .kVun, l => { A with kVun := l }
  | .kUunSave, l => { A with kUunSave := l }
  | .kVunSave, l => { A with kVunSave := l }
  | .kIdx, l => { A with kIdx := l }
  | .kL, l => { A with kL := l }
  | .kLSave, l => { A with kLSave := l }

lemma AuxStacks.get_set_self (A : AuxStacks) (k : AuxK) (l : List Bool) :
    (A.set k l).get k = l := by
  cases k <;> rfl

lemma AuxStacks.get_set_ne (A : AuxStacks) {k₁ k₂ : AuxK} (h : k₁ ≠ k₂) (l : List Bool) :
    (A.set k₁ l).get k₂ = A.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact (h rfl).elim | rfl

lemma AuxStacks.set_set_self (A : AuxStacks) (k : AuxK) (l₁ l₂ : List Bool) :
    (A.set k l₁).set k l₂ = A.set k l₂ := by
  cases k <;> rfl

lemma AuxStacks.set_set_comm (A : AuxStacks) {k₁ k₂ : AuxK} (h : k₁ ≠ k₂) (l₁ l₂ : List Bool) :
    (A.set k₁ l₁).set k₂ l₂ = (A.set k₂ l₂).set k₁ l₁ := by
  cases k₁ <;> cases k₂ <;> first | exact (h rfl).elim | rfl

lemma AuxStacks.set_get (A : AuxStacks) (k : AuxK) : A.set k (A.get k) = A := by
  cases k <;> rfl

def AuxStacks.auxLenSum (A : AuxStacks) : ℕ :=
  A.kIn.length + A.kN.length + A.kNSave.length + A.kUbin.length + A.kVbin.length +
  A.kTmp.length + A.kUun.length + A.kVun.length + A.kUunSave.length + A.kVunSave.length +
  A.kIdx.length + A.kL.length + A.kLSave.length

section Machine

variable {p : List Bool × List Bool → Bool}
variable (compP : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : Bool → List Bool) p)
variable (f : Fin 4 → Fin 4 → Bool → Bool → Bool)

abbrev BigK := AuxK ⊕ compP.tm.K
abbrev BigL := AuxL ⊕ compP.tm.Λ
abbrev BigS := AuxState × compP.tm.σ
abbrev BigΓ : BigK compP → Type
  | Sum.inl _ => Bool
  | Sum.inr k => compP.tm.Γ k

def combineStk (A : AuxStacks) (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) :
    ∀ k : BigK compP, List (BigΓ compP k)
  | Sum.inl k => A.get k
  | Sum.inr k => B k

lemma update_combineStk_inl (A : AuxStacks) (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (k : AuxK) (l : List Bool) :
    Function.update (combineStk compP A B) (Sum.inl k) l = combineStk compP (A.set k l) B := by
  funext x
  rcases x with x | x
  · by_cases h : x = k
    · subst h
      simp [combineStk, Function.update, AuxStacks.get_set_self]
    · simp [combineStk, Function.update, h, AuxStacks.get_set_ne A (Ne.symm h)]
  · simp [combineStk, Function.update]

lemma update_combineStk_inr (A : AuxStacks) (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (k : compP.tm.K) (l : List (compP.tm.Γ k)) :
    Function.update (combineStk compP A B) (Sum.inr k) l =
      combineStk compP A (Function.update B k l) := by
  funext x
  rcases x with x | x
  · simp [combineStk, Function.update]
  · by_cases h : x = k
    · subst h
      simp [combineStk, Function.update]
    · simp [combineStk, Function.update, h]

def emptySubStk : ∀ k : compP.tm.K, List (compP.tm.Γ k) := fun _ => []

def singleSubStk (k₀ : compP.tm.K) (l : List (compP.tm.Γ k₀)) :
    ∀ k : compP.tm.K, List (compP.tm.Γ k) :=
  Function.update (emptySubStk compP) k₀ l

lemma singleSubStk_self (k₀ : compP.tm.K) (l : List (compP.tm.Γ k₀)) :
    singleSubStk compP k₀ l k₀ = l := by
  simp [singleSubStk, Function.update]

lemma update_singleSubStk (k₀ : compP.tm.K) (l l' : List (compP.tm.Γ k₀)) :
    Function.update (singleSubStk compP k₀ l) k₀ l' = singleSubStk compP k₀ l' := by
  funext x
  by_cases h : x = k₀
  · subst h; simp [singleSubStk, Function.update]
  · simp [singleSubStk, Function.update, h]

lemma singleSubStk_nil (k₀ : compP.tm.K) :
    singleSubStk compP k₀ [] = emptySubStk compP := by
  funext x
  by_cases h : x = k₀
  · subst h; simp [singleSubStk, emptySubStk, Function.update]
  · simp [singleSubStk, emptySubStk, Function.update, h]

lemma initList_sub_stk (l : List (compP.tm.Γ compP.tm.k₀)) :
    (initList compP.tm l).stk = singleSubStk compP compP.tm.k₀ l := by
  funext x
  by_cases h : x = compP.tm.k₀
  · subst h; simp [initList, singleSubStk, Function.update]
  · simp [initList, singleSubStk, emptySubStk, Function.update, h]

lemma haltList_sub_stk (l : List (compP.tm.Γ compP.tm.k₁)) :
    (haltList compP.tm l).stk = singleSubStk compP compP.tm.k₁ l := by
  funext x
  by_cases h : x = compP.tm.k₁
  · subst h; simp [haltList, singleSubStk, Function.update]
  · simp [haltList, singleSubStk, emptySubStk, Function.update, h]

open Turing.TM2.Stmt

def liftSubStmt :
    Turing.TM2.Stmt compP.tm.Γ compP.tm.Λ compP.tm.σ →
    Turing.TM2.Stmt (BigΓ compP) (BigL compP) (BigS compP)
  | push k g q => push (Sum.inr k) (fun v => g v.2) (liftSubStmt q)
  | peek k g q => peek (Sum.inr k) (fun v o => (v.1, g v.2 o)) (liftSubStmt q)
  | pop k g q => pop (Sum.inr k) (fun v o => (v.1, g v.2 o)) (liftSubStmt q)
  | load g q => load (fun v => (v.1, g v.2)) (liftSubStmt q)
  | branch g q₁ q₂ => branch (fun v => g v.2) (liftSubStmt q₁) (liftSubStmt q₂)
  | goto g => goto (fun v => Sum.inr (g v.2))
  | halt => goto (fun _ => Sum.inl .afterP)

def drainStmt (k : AuxK) (self next : AuxL) :
    Turing.TM2.Stmt (BigΓ compP) (BigL compP) (BigS compP) :=
  pop (Sum.inl k) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
    branch (fun v => v.1.cur)
      (goto (fun _ => Sum.inl self))
      (goto (fun _ => Sum.inl next))

def moveStmt (src dst : AuxK) (self next : AuxL) :
    Turing.TM2.Stmt (BigΓ compP) (BigL compP) (BigS compP) :=
  peek (Sum.inl src) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
    branch (fun v => v.1.cur)
      (pop (Sum.inl src) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
        push (Sum.inl dst) (fun v => v.1.cur) <|
          goto (fun _ => Sum.inl self))
      (goto (fun _ => Sum.inl next))

def auxProg : AuxL → Turing.TM2.Stmt (BigΓ compP) (BigL compP) (BigS compP)
  | .parseS =>
    pop (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v _ => v) <|
         pop (Sum.inl .kIn) (fun v _ => v) <|
         pop (Sum.inl .kIn) (fun v _ => v) <|
         pop (Sum.inl .kIn) (fun v _ => v) <|
         pop (Sum.inl .kIn) (fun v _ => v) <|
         branch (fun v => decide (v.1.c4 = 3))
           (load (fun v => ({ v.1 with c4 := 0 }, v.2)) <|
            push (Sum.inl .kN) (fun _ => true) <|
            goto (fun _ => Sum.inl .parseS))
           (load (fun v => ({ v.1 with c4 := v.1.c4 + 1 }, v.2)) <|
            goto (fun _ => Sum.inl .parseS)))
        (goto (fun _ => Sum.inl .parseU0))
  | .parseU0 =>
    pop (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v o =>
          ({ v.1 with uMod := if o.getD false then 1 else 0 }, v.2)) <|
         goto (fun _ => Sum.inl .parseU1))
        (load (fun v => ({ v.1 with uMod := 0 }, v.2)) <|
         goto (fun _ => Sum.inl .parseV0))
  | .parseU1 =>
    pop (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v o =>
          ({ v.1 with uMod := v.1.uMod + if o.getD false then 2 else 0 }, v.2)) <|
         goto (fun _ => Sum.inl .parseUrest))
        (goto (fun _ => Sum.inl .parseV0))
  | .parseUrest =>
    pop (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
         push (Sum.inl .kTmp) (fun v => v.1.cur) <|
         goto (fun _ => Sum.inl .parseUrest))
        (goto (fun _ => Sum.inl .revU))
  | .revU => moveStmt compP .kTmp .kUbin .revU .parseV0
  | .parseV0 =>
    peek (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v o =>
          ({ v.1 with vMod := if o.getD false then 1 else 0 }, v.2)) <|
         goto (fun _ => Sum.inl .parseV1))
        (load (fun v => ({ v.1 with vMod := 0 }, v.2)) <|
         goto (fun _ => Sum.inl .convUCheck))
  | .parseV1 =>
    peek (Sum.inl .kIn) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kIn) (fun v o =>
          ({ v.1 with vMod := v.1.vMod + if o.getD false then 2 else 0 }, v.2)) <|
         goto (fun _ => Sum.inl .parseVrest))
        (goto (fun _ => Sum.inl .convUCheck))
  | .parseVrest => moveStmt compP .kIn .kTmp .parseVrest .revV
  | .revV => moveStmt compP .kTmp .kVbin .revV .convUCheck
  | .convUCheck =>
    peek (Sum.inl .kUbin) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (push (Sum.inl .kNSave) (fun _ => true) <|
             push (Sum.inl .kUun) (fun _ => true) <|
             goto (fun _ => Sum.inl .decUScan))
            (load (fun v => ({ v.1 with ans := f v.1.uMod v.1.vMod false false }, v.2)) <|
             goto (fun _ => Sum.inl .cl0)))
        (peek (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (goto (fun _ => Sum.inl .restoreNU))
            (load (fun v => ({ v.1 with ans := f v.1.uMod v.1.vMod false false }, v.2)) <|
             goto (fun _ => Sum.inl .cl0)))
  | .decUScan =>
    pop (Sum.inl .kUbin) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (peek (Sum.inl .kUbin) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (push (Sum.inl .kUbin) (fun _ => false) <|
             goto (fun _ => Sum.inl .decUDump))
            (goto (fun _ => Sum.inl .decUDump)))
        (push (Sum.inl .kTmp) (fun _ => true) <|
         goto (fun _ => Sum.inl .decUScan))
  | .decUDump => moveStmt compP .kTmp .kUbin .decUDump .convUCheck
  | .restoreNU => moveStmt compP .kNSave .kN .restoreNU .convVCheck
  | .convVCheck =>
    peek (Sum.inl .kVbin) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (push (Sum.inl .kNSave) (fun _ => true) <|
             push (Sum.inl .kVun) (fun _ => true) <|
             goto (fun _ => Sum.inl .decVScan))
            (load (fun v => ({ v.1 with ans := f v.1.uMod v.1.vMod false false }, v.2)) <|
             goto (fun _ => Sum.inl .cl0)))
        (peek (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (goto (fun _ => Sum.inl .restoreNV))
            (load (fun v => ({ v.1 with ans := f v.1.uMod v.1.vMod false false }, v.2)) <|
             goto (fun _ => Sum.inl .cl0)))
  | .decVScan =>
    pop (Sum.inl .kVbin) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
      branch (fun v => v.1.cur)
        (peek (Sum.inl .kVbin) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (push (Sum.inl .kVbin) (fun _ => false) <|
             goto (fun _ => Sum.inl .decVDump))
            (goto (fun _ => Sum.inl .decVDump)))
        (push (Sum.inl .kTmp) (fun _ => true) <|
         goto (fun _ => Sum.inl .decVScan))
  | .decVDump => moveStmt compP .kTmp .kVbin .decVDump .convVCheck
  | .restoreNV => moveStmt compP .kNSave .kN .restoreNV .cmpUV
  | .cmpUV =>
    pop (Sum.inl .kUun) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (push (Sum.inl .kUunSave) (fun _ => true) <|
         pop (Sum.inl .kVun) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (push (Sum.inl .kVunSave) (fun _ => true) <|
             goto (fun _ => Sum.inl .cmpUV))
            (load (fun v => ({ v.1 with dir := false }, v.2)) <|
             goto (fun _ => Sum.inl .prepU1)))
        (peek (Sum.inl .kVun) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
          branch (fun v => v.1.cur)
            (load (fun v => ({ v.1 with dir := true }, v.2)) <|
             goto (fun _ => Sum.inl .prepV1))
            (load (fun v => ({ v.1 with ans := f v.1.uMod v.1.vMod false false }, v.2)) <|
             goto (fun _ => Sum.inl .cl0)))
  | .prepV1 => moveStmt compP .kVun .kIdx .prepV1 .prepV2
  | .prepV2 => moveStmt compP .kVunSave .kIdx .prepV2 .mulLoop
  | .prepU1 => moveStmt compP .kUun .kIdx .prepU1 .prepU2
  | .prepU2 => moveStmt compP .kUunSave .kIdx .prepU2 .swapVtoU
  | .swapVtoU => moveStmt compP .kVunSave .kUunSave .swapVtoU .mulLoop
  | .mulLoop =>
    pop (Sum.inl .kUunSave) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (goto (fun _ => Sum.inl .mulCopyN))
        (goto (fun _ => Sum.inl .encL))
  | .mulCopyN =>
    pop (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (push (Sum.inl .kNSave) (fun _ => true) <|
         push (Sum.inl .kIdx) (fun _ => true) <|
         goto (fun _ => Sum.inl .mulCopyN))
        (goto (fun _ => Sum.inl .mulRestN))
  | .mulRestN => moveStmt compP .kNSave .kN .mulRestN .mulLoop
  | .encL =>
    peek (Sum.inl .kL) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kL) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
         push (Sum.inl .kLSave) (fun v => v.1.cur) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun false) <|
         push (Sum.inr compP.tm.k₀) (fun v => compP.inputAlphabet.invFun v.1.cur) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         goto (fun _ => Sum.inl .encL))
        (goto (fun _ => Sum.inl .restL))
  | .restL =>
    peek (Sum.inl .kLSave) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kLSave) (fun v o => ({ v.1 with cur := o.getD false }, v.2)) <|
         push (Sum.inl .kL) (fun v => v.1.cur) <|
         goto (fun _ => Sum.inl .restL))
        (push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun false) <|
         goto (fun _ => Sum.inl .encN))
  | .encN =>
    pop (Sum.inl .kN) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (push (Sum.inl .kNSave) (fun _ => true) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun false) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         push (Sum.inr compP.tm.k₀) (fun _ => compP.inputAlphabet.invFun true) <|
         goto (fun _ => Sum.inl .encN))
        (goto (fun _ => Sum.inl .restN))
  | .restN =>
    peek (Sum.inl .kNSave) (fun v o => ({ v.1 with cur := o.isSome }, v.2)) <|
      branch (fun v => v.1.cur)
        (pop (Sum.inl .kNSave) (fun v _ => v) <|
         push (Sum.inl .kN) (fun _ => true) <|
         goto (fun _ => Sum.inl .restN))
        (goto (fun _ => Sum.inr compP.tm.main))
  | .afterP =>
    pop (Sum.inr compP.tm.k₁) (fun v o =>
      ({ v.1 with cur := compP.outputAlphabet (o.getD (compP.outputAlphabet.invFun false)) }, v.2)) <|
    pop (Sum.inl .kIdx) (fun v o => ({ v.1 with flag := o.isSome }, v.2)) <|
      branch (fun v => v.1.flag)
        (push (Sum.inl .kL) (fun v => v.1.cur) <|
         goto (fun _ => Sum.inl .encL))
        (load (fun v =>
          ({ v.1 with
            ans := if v.1.dir then f v.1.uMod v.1.vMod v.1.cur false
                   else f v.1.uMod v.1.vMod false v.1.cur }, v.2)) <|
         goto (fun _ => Sum.inl .cl0))
  | .cl0 => drainStmt compP .kIn .cl0 .cl1
  | .cl1 => drainStmt compP .kN .cl1 .cl2
  | .cl2 => drainStmt compP .kNSave .cl2 .cl3
  | .cl3 => drainStmt compP .kUbin .cl3 .cl4
  | .cl4 => drainStmt compP .kVbin .cl4 .cl5
  | .cl5 => drainStmt compP .kTmp .cl5 .cl6
  | .cl6 => drainStmt compP .kUun .cl6 .cl7
  | .cl7 => drainStmt compP .kVun .cl7 .cl8
  | .cl8 => drainStmt compP .kUunSave .cl8 .cl9
  | .cl9 => drainStmt compP .kVunSave .cl9 .cl10
  | .cl10 => drainStmt compP .kIdx .cl10 .cl11
  | .cl11 => drainStmt compP .kL .cl11 .cl12
  | .cl12 => drainStmt compP .kLSave .cl12 .finish
  | .finish =>
    push (Sum.inl .kOut) (fun v => v.1.ans) <|
      load (fun _ => (AuxState.init, compP.tm.initialState)) <|
        halt

abbrev bigM : BigL compP → TM2.Stmt (BigΓ compP) (BigL compP) (BigS compP) :=
  Sum.elim (auxProg compP f) (fun l => liftSubStmt compP (compP.tm.m l))

def bigTM : FinTM2 where
  K := BigK compP
  kDecidableEq := inferInstance
  kFin := letI := compP.tm.kFin; inferInstance
  k₀ := Sum.inl .kIn
  k₁ := Sum.inl .kOut
  Γ := BigΓ compP
  Λ := BigL compP
  main := Sum.inl .parseS
  ΛFin := letI := compP.tm.ΛFin; inferInstance
  σ := BigS compP
  initialState := (AuxState.init, compP.tm.initialState)
  σFin := letI := compP.tm.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := bigM compP f

def initBigCfg (l : List Bool) : TM2.Cfg (BigΓ compP) (BigL compP) (BigS compP) :=
  ⟨some (Sum.inl .parseS), (AuxState.init, compP.tm.initialState),
   combineStk compP { kIn := l } (emptySubStk compP)⟩

def haltBigCfg (l : List Bool) : TM2.Cfg (BigΓ compP) (BigL compP) (BigS compP) :=
  ⟨none, (AuxState.init, compP.tm.initialState),
   combineStk compP { kOut := l } (emptySubStk compP)⟩

/- ### Part 4: Generic subroutine and stack-movement lemmas -/

lemma evals_drain (k : AuxK) (self next : AuxL)
    (hm : auxProg compP f self = drainStmt compP k self next)
    (l : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hk : A.get k = l) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl next), ({ a with cur := false }, v), combineStk compP (A.set k []) B⟩
      (l.length + 1) := by
  induction l generalizing a A with
  | nil =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl next), ({ a with cur := false }, v),
          combineStk compP (A.set k []) B⟩ := by
      simp [hm, drainStmt, TM2.stepAux, combineStk, hk, update_combineStk_inl]
    exact evals_step hstep
  | cons b t ih =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl self), ({ a with cur := true }, v),
          combineStk compP (A.set k t) B⟩ := by
      simp [hm, drainStmt, TM2.stepAux, combineStk, hk, update_combineStk_inl]
    have hrest := ih { a with cur := true } (A.set k t) (AuxStacks.get_set_self A k t)
    rw [AuxStacks.set_set_self] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)

lemma evals_move (src dst : AuxK) (hne : src ≠ dst) (self next : AuxL)
    (hm : auxProg compP f self = moveStmt compP src dst self next)
    (l : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hsrc : A.get src = l) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl next), ({ a with cur := false }, v),
        combineStk compP ((A.set src []).set dst (l.reverse ++ A.get dst)) B⟩
      (l.length + 1) := by
  induction l generalizing a A with
  | nil =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl next), ({ a with cur := false }, v),
          combineStk compP ((A.set src []).set dst (A.get dst)) B⟩ := by
      have hA : (A.set src []).set dst (A.get dst) = A := by
        rw [← hsrc, AuxStacks.set_get, AuxStacks.set_get]
      rw [hA]
      simp [hm, moveStmt, TM2.stepAux, combineStk, hsrc]
    simpa using evals_step hstep
  | cons b t ih =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl self), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl self), ({ a with cur := b }, v),
          combineStk compP ((A.set src t).set dst (b :: A.get dst)) B⟩ := by
      cases a
      simp [hm, moveStmt, TM2.stepAux, combineStk, hsrc, update_combineStk_inl,
        Function.update_of_ne (Ne.symm hne)]
    let A' := (A.set src t).set dst (b :: A.get dst)
    have hsrc' : A'.get src = t := by
      dsimp [A']
      rw [AuxStacks.get_set_ne _ (Ne.symm hne), AuxStacks.get_set_self]
    have hdst' : A'.get dst = b :: A.get dst := AuxStacks.get_set_self _ _ _
    have hrest := ih { a with cur := b } A' hsrc'
    have hAeq : (A'.set src []).set dst (t.reverse ++ A'.get dst) =
        (A.set src []).set dst ((b :: t).reverse ++ A.get dst) := by
      rw [hdst']
      dsimp [A']
      rw [AuxStacks.set_set_comm _ (Ne.symm hne), AuxStacks.set_set_self, AuxStacks.set_set_self]
      simp [List.reverse_cons, List.append_assoc]
    rw [hAeq] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)

def liftCfg (a : AuxState) (A : AuxStacks) (c : compP.tm.Cfg) :
    TM2.Cfg (BigΓ compP) (BigL compP) (BigS compP) :=
  ⟨some (match c.l with | some l => Sum.inr l | none => Sum.inl .afterP),
   (a, c.var), combineStk compP A c.stk⟩

lemma stepAux_liftSubStmt (q : TM2.Stmt compP.tm.Γ compP.tm.Λ compP.tm.σ)
    (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) :
    TM2.stepAux (liftSubStmt compP q) (a, v) (combineStk compP A B) =
      liftCfg compP a A (TM2.stepAux q v B) := by
  induction q generalizing v B with
  | push k g q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk, update_combineStk_inr]
    exact ih v (Function.update B k (g v :: B k))
  | peek k g q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk]
    exact ih (g v (B k).head?) B
  | pop k g q ih =>
    simp only [liftSubStmt, TM2.stepAux, combineStk, update_combineStk_inr]
    exact ih (g v (B k).head?) (Function.update B k (B k).tail)
  | load g q ih =>
    simp only [liftSubStmt, TM2.stepAux]
    exact ih (g v) B
  | branch g q₁ q₂ ih₁ ih₂ =>
    simp only [liftSubStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v B
    · exact ih₁ v B
  | goto g => rfl
  | halt => rfl

lemma iterate_liftCfg (a : AuxState) (A : AuxStacks) :
    ∀ (s : ℕ) (c₀ c₁ : compP.tm.Cfg),
      (flip bind compP.tm.step)^[s] (some c₀) = some c₁ →
      (flip bind (TM2.step (bigM compP f)))^[s] (some (liftCfg compP a A c₀)) =
        some (liftCfg compP a A c₁) := by
  intro s
  induction s with
  | zero =>
    intro c₀ c₁ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | succ s ih =>
    intro c₀ c₁ h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c₀ with ⟨l, v, B⟩
    cases l with
    | none =>
      have hnone : flip bind compP.tm.step (some ⟨none, v, B⟩) = none := rfl
      rw [hnone, iterate_bind_none] at h
      cases h
    | some l =>
      have hsub : flip bind compP.tm.step (some ⟨some l, v, B⟩) =
          some (TM2.stepAux (compP.tm.m l) v B) := rfl
      have hbig : flip bind (TM2.step (bigM compP f)) (some (liftCfg compP a A ⟨some l, v, B⟩)) =
          some (liftCfg compP a A (TM2.stepAux (compP.tm.m l) v B)) := by
        change TM2.step (bigM compP f) ⟨some (Sum.inr l), (a, v), combineStk compP A B⟩ = _
        simp only [bigM, TM2.step, Sum.elim_inr]
        exact congrArg some (stepAux_liftSubStmt compP (compP.tm.m l) a v A B)
      rw [hsub] at h
      rw [hbig]
      exact ih _ _ h

lemma evals_subroutine (inp : List Bool × List Bool) (a : AuxState) (A : AuxStacks) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inr compP.tm.main), (a, compP.tm.initialState),
        combineStk compP A (singleSubStk compP compP.tm.k₀ ((bitEncode inp).map compP.inputAlphabet.invFun))⟩
      ⟨some (Sum.inl .afterP), (a, compP.tm.initialState),
        combineStk compP A (singleSubStk compP compP.tm.k₁ [compP.outputAlphabet.invFun (p inp)])⟩
      (compP.time.eval (bitEncode inp).length) := by
  have hout := compP.outputsFun inp
  have h1 : liftCfg compP a A (initList compP.tm ((bitEncode inp).map compP.inputAlphabet.invFun)) =
      ⟨some (Sum.inr compP.tm.main), (a, compP.tm.initialState),
        combineStk compP A (singleSubStk compP compP.tm.k₀ ((bitEncode inp).map compP.inputAlphabet.invFun))⟩ := by
    simp only [liftCfg, initList_sub_stk]
    rfl
  have h2 : liftCfg compP a A (haltList compP.tm [compP.outputAlphabet.invFun (p inp)]) =
      ⟨some (Sum.inl .afterP), (a, compP.tm.initialState),
        combineStk compP A (singleSubStk compP compP.tm.k₁ [compP.outputAlphabet.invFun (p inp)])⟩ := by
    simp only [liftCfg, haltList_sub_stk]
    rfl
  rw [← h1, ← h2]
  exact ⟨⟨⟨hout.steps, iterate_liftCfg compP f a A hout.steps _ _ hout.evals_in_steps⟩, hout.steps_le_m⟩⟩

/- ### Part 5: Phase-by-phase simulation lemmas -/

lemma evals_parseS (s rest : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) (hIn : A.kIn = delimit (bitEncode s) ++ rest) :
    ∃ a' : AuxState,
      Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .parseS), (a, v), combineStk compP A B⟩
        ⟨some (Sum.inl .parseU0), (a', v),
          combineStk compP { A with kIn := rest, kN := List.replicate ((a.c4.val + s.length) / 4) true ++ A.kN } B⟩
        (s.length + 1) := by
  induction s generalizing a A with
  | nil =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseS), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .parseU0), ({ a with cur := false }, v),
          combineStk compP { A with kIn := rest } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn,
        delimit, bitEncode_list_bool_nil, update_combineStk_inl, AuxStacks.set]
    have hdiv : (a.c4.val + 0) / 4 = 0 := by have := a.c4.isLt; omega
    have hA : { A with kIn := rest, kN := List.replicate ((a.c4.val + 0) / 4) true ++ A.kN } =
        { A with kIn := rest } := by
      rw [hdiv]; cases A; rfl
    refine ⟨{ a with cur := false }, ?_⟩
    simp only [List.length_nil]
    rw [hA]
    exact evals_step hstep
  | cons b t ih =>
    have hIn' : A.kIn = true :: true :: true :: b :: true :: false :: (delimit (bitEncode t) ++ rest) := by
      simpa [delimit_bitEncode_list_bool_cons] using hIn
    by_cases hc : a.c4 = 3
    · have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseS), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .parseS), ({ a with cur := true, c4 := 0 }, v),
            combineStk compP { A with kIn := delimit (bitEncode t) ++ rest, kN := true :: A.kN } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn', hc,
          update_combineStk_inl, AuxStacks.set]
      obtain ⟨a', hrest⟩ := ih { a with cur := true, c4 := 0 }
        { A with kIn := delimit (bitEncode t) ++ rest, kN := true :: A.kN } rfl
      refine ⟨a', ?_⟩
      have hrep : List.replicate ((0 + t.length) / 4) true ++ true :: A.kN =
          List.replicate ((a.c4.val + (b :: t).length) / 4) true ++ A.kN := by
        have hval : a.c4.val = 3 := by rw [hc]; rfl
        have hq : (a.c4.val + (b :: t).length) / 4 = t.length / 4 + 1 := by simp [hval]; omega
        rw [hq, Nat.zero_add, List.replicate_succ', List.append_assoc]
        rfl
      have hA : { ({ A with kIn := delimit (bitEncode t) ++ rest, kN := true :: A.kN } : AuxStacks) with kIn := rest, kN := List.replicate ((0 + t.length) / 4) true ++ true :: A.kN } =
          { A with kIn := rest, kN := List.replicate ((a.c4.val + (b :: t).length) / 4) true ++ A.kN } := by
        cases A; rw [hrep]
      have hrest' : Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .parseS), ({ a with cur := true, c4 := 0 }, v),
            combineStk compP { A with kIn := delimit (bitEncode t) ++ rest, kN := true :: A.kN } B⟩
          ⟨some (Sum.inl .parseU0), (a', v),
            combineStk compP { A with kIn := rest, kN := List.replicate ((a.c4.val + (b :: t).length) / 4) true ++ A.kN } B⟩
          (t.length + 1) := by
        rw [← hA]
        exact hrest
      exact evals_mono (evals_trans (evals_step hstep) hrest') (by simp; omega)
    · have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseS), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .parseS), ({ a with cur := true, c4 := a.c4 + 1 }, v),
            combineStk compP { A with kIn := delimit (bitEncode t) ++ rest } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn', hc,
          update_combineStk_inl, AuxStacks.set]
      obtain ⟨a', hrest⟩ := ih { a with cur := true, c4 := a.c4 + 1 }
        { A with kIn := delimit (bitEncode t) ++ rest } rfl
      have hval : (a.c4 + 1).val = a.c4.val + 1 := by
        have hlt : a.c4.val < 3 := by
          have h4 := a.c4.isLt
          have hne : a.c4.val ≠ 3 := fun h => hc (Fin.ext h)
          omega
        change (a.c4.val + 1) % 4 = a.c4.val + 1
        omega
      have hq : (a.c4 + 1).val + t.length = a.c4.val + (b :: t).length := by
        simp [hval]; omega
      refine ⟨a', ?_⟩
      have hrest' : Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .parseS), ({ a with cur := true, c4 := a.c4 + 1 }, v),
            combineStk compP { A with kIn := delimit (bitEncode t) ++ rest } B⟩
          ⟨some (Sum.inl .parseU0), (a', v),
            combineStk compP { A with kIn := rest, kN := List.replicate ((a.c4.val + (b :: t).length) / 4) true ++ A.kN } B⟩
          (t.length + 1) := by
        simpa [hq] using hrest
      exact evals_mono (evals_trans (evals_step hstep) hrest') (by simp; omega)

lemma evals_parseUrest (l rest : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) (hIn : A.kIn = delimit l ++ rest) :
    ∃ a' : AuxState, a'.uMod = a.uMod ∧
      Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .parseUrest), (a, v), combineStk compP A B⟩
        ⟨some (Sum.inl .revU), (a', v),
          combineStk compP { A with kIn := rest, kTmp := l.reverse ++ A.kTmp } B⟩
        (l.length + 1) := by
  induction l generalizing a A with
  | nil =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseUrest), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .revU), ({ a with cur := false }, v),
          combineStk compP { A with kIn := rest } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn,
        delimit, update_combineStk_inl, AuxStacks.set]
    exact ⟨{ a with cur := false }, rfl, by simpa using evals_step hstep⟩
  | cons b t ih =>
    have hIn' : A.kIn = true :: b :: (delimit t ++ rest) := by simpa [delimit] using hIn
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseUrest), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .parseUrest), ({ a with cur := b }, v),
          combineStk compP { A with kIn := delimit t ++ rest, kTmp := b :: A.kTmp } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn',
        update_combineStk_inl, AuxStacks.set]
    obtain ⟨a', ha', hrest⟩ := ih { a with cur := b }
      { A with kIn := delimit t ++ rest, kTmp := b :: A.kTmp } rfl
    refine ⟨a', ha', ?_⟩
    have hrest' : Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .parseUrest), ({ a with cur := b }, v),
          combineStk compP { A with kIn := delimit t ++ rest, kTmp := b :: A.kTmp } B⟩
        ⟨some (Sum.inl .revU), (a', v),
          combineStk compP { A with kIn := rest, kTmp := (b :: t).reverse ++ A.kTmp } B⟩
        (t.length + 1) := by
      simpa [List.reverse_cons, List.append_assoc] using hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest') (by simp; omega)

lemma evals_parseU (u_raw : ℕ) (rest : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hIn : A.kIn = delimit (encodeNat u_raw) ++ rest) (hTmp : A.kTmp = []) (hU : A.kUbin = []) :
    ∃ a' : AuxState, a'.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ ∧
      Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .parseU0), (a, v), combineStk compP A B⟩
        ⟨some (Sum.inl .parseV0), (a', v),
          combineStk compP { A with kIn := rest, kUbin := encodeNat (u_raw / 4) } B⟩
        (2 * (encodeNat u_raw).length + 4) := by
  rcases encodeNat_split_bit u_raw with ⟨he0, rfl⟩ | ⟨b0, he0, hm0⟩
  · have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseU0), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .parseV0), ({ a with cur := false, uMod := 0 }, v),
          combineStk compP { A with kIn := rest, kUbin := encodeNat 0 } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn, he0, hU,
        delimit, update_combineStk_inl, AuxStacks.set]
    exact ⟨{ a with cur := false, uMod := 0 }, rfl, evals_mono (evals_step hstep) (by omega)⟩
  · have hIn0 : A.kIn = true :: b0 :: (delimit (encodeNat (u_raw / 2)) ++ rest) := by
      simpa [he0, delimit] using hIn
    let a1 : AuxState := { a with cur := true, uMod := if b0 then 1 else 0 }
    let A1 : AuxStacks := { A with kIn := delimit (encodeNat (u_raw / 2)) ++ rest }
    have hstep0 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseU0), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .parseU1), (a1, v), combineStk compP A1 B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn0,
        update_combineStk_inl, AuxStacks.set, a1, A1]
    rcases encodeNat_split_bit (u_raw / 2) with ⟨he1, hdiv1⟩ | ⟨b1, he1, hm1⟩
    · have hdiv4 : u_raw / 4 = 0 := by omega
      have hmod4 : a1.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        cases b0 <;> simp [a1] at hm0 ⊢ <;> omega
      have hstep1 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseU1), (a1, v), combineStk compP A1 B⟩ =
          some ⟨some (Sum.inl .parseV0), ({ a1 with cur := false }, v),
            combineStk compP { A with kIn := rest, kUbin := encodeNat (u_raw / 4) } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, A1, he1, hdiv4,
          hU, delimit, encodeNat_zero, update_combineStk_inl, AuxStacks.set]
      refine ⟨{ a1 with cur := false }, hmod4, evals_mono (evals_trans (evals_step hstep0) (evals_step hstep1)) (by omega)⟩
    · have hdiv4 : u_raw / 2 / 2 = u_raw / 4 := by omega
      rw [hdiv4] at he1
      have hIn1 : A1.kIn = true :: b1 :: (delimit (encodeNat (u_raw / 4)) ++ rest) := by
        simp [A1, he1, delimit]
      let a2 : AuxState := { a1 with cur := true, uMod := a1.uMod + if b1 then 2 else 0 }
      let A2 : AuxStacks := { A with kIn := delimit (encodeNat (u_raw / 4)) ++ rest }
      have hmod4 : a2.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        cases b0 <;> cases b1 <;> simp [a2, a1] at hm0 hm1 ⊢ <;> omega
      have hstep1 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseU1), (a1, v), combineStk compP A1 B⟩ =
          some ⟨some (Sum.inl .parseUrest), (a2, v), combineStk compP A2 B⟩ := by
        simp only [TM2.step, bigM, Sum.elim_inl, auxProg, TM2.stepAux, combineStk, AuxStacks.get,
          hIn1, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
          update_combineStk_inl, AuxStacks.set]
        cases a; cases A; simp [a1, a2, A1, A2]
      obtain ⟨a3, ha3, hrest⟩ := evals_parseUrest compP f (encodeNat (u_raw / 4)) rest a2 v A2 B rfl
      have hrev := evals_move compP f .kTmp .kUbin (by decide) .revU .parseV0 rfl
        (encodeNat (u_raw / 4)).reverse a3 v
        { A2 with kIn := rest, kTmp := (encodeNat (u_raw / 4)).reverse ++ A2.kTmp } B
        (by simp [AuxStacks.get, A2, hTmp])
      have hAeq : (({ A2 with kIn := rest, kTmp := (encodeNat (u_raw / 4)).reverse ++ A2.kTmp }.set .kTmp []).set
          .kUbin ((encodeNat (u_raw / 4)).reverse.reverse ++
            ({ A2 with kIn := rest, kTmp := (encodeNat (u_raw / 4)).reverse ++ A2.kTmp }).get .kUbin)) =
          { A with kIn := rest, kUbin := encodeNat (u_raw / 4) } := by
        simp [A2, AuxStacks.set, AuxStacks.get, hTmp, hU]
      rw [hAeq] at hrev
      have hlen : (encodeNat (u_raw / 4)).length ≤ (encodeNat u_raw).length :=
        encodeNat_div_four_length_le u_raw
      refine ⟨{ a3 with cur := false }, ha3.trans hmod4, ?_⟩
      exact evals_mono
        (evals_trans (evals_trans (evals_step hstep0) (evals_step hstep1)) (evals_trans hrest hrev))
        (by simp; omega)

lemma evals_parseV (v_raw : ℕ) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hIn : A.kIn = encodeNat v_raw) (hTmp : A.kTmp = []) (hV : A.kVbin = []) :
    ∃ a' : AuxState, a'.uMod = a.uMod ∧ a'.vMod = ⟨v_raw % 4, Nat.mod_lt _ (by decide)⟩ ∧
      Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .parseV0), (a, v), combineStk compP A B⟩
        ⟨some (Sum.inl .convUCheck), (a', v),
          combineStk compP { A with kIn := [], kVbin := encodeNat (v_raw / 4) } B⟩
        (2 * (encodeNat v_raw).length + 4) := by
  rcases encodeNat_split_bit v_raw with ⟨he0, rfl⟩ | ⟨b0, he0, hm0⟩
  · have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .parseV0), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .convUCheck), ({ a with cur := false, vMod := 0 }, v),
          combineStk compP { A with kIn := [], kVbin := encodeNat 0 } B⟩ := by
      have hA : { A with kIn := [], kVbin := encodeNat 0 } = A := by
        cases A; simp_all [encodeNat_zero]
      rw [hA]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn, he0]
    exact ⟨{ a with cur := false, vMod := 0 }, rfl, rfl, evals_mono (evals_step hstep) (by omega)⟩
  · have hIn0 : A.kIn = b0 :: encodeNat (v_raw / 2) := by simpa [he0] using hIn
    let a1 : AuxState := { a with cur := true, vMod := if b0 then 1 else 0 }
    let A1 : AuxStacks := { A with kIn := encodeNat (v_raw / 2) }
    have hstep0 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseV0), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .parseV1), (a1, v), combineStk compP A1 B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIn0,
        update_combineStk_inl, AuxStacks.set, a1, A1]
    rcases encodeNat_split_bit (v_raw / 2) with ⟨he1, hdiv1⟩ | ⟨b1, he1, hm1⟩
    · have hdiv4 : v_raw / 4 = 0 := by omega
      have hmod4 : a1.vMod = ⟨v_raw % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        cases b0 <;> simp [a1] at hm0 ⊢ <;> omega
      have hstep1 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseV1), (a1, v), combineStk compP A1 B⟩ =
          some ⟨some (Sum.inl .convUCheck), ({ a1 with cur := false }, v),
            combineStk compP { A with kIn := [], kVbin := encodeNat (v_raw / 4) } B⟩ := by
        have hA : { A with kIn := [], kVbin := encodeNat (v_raw / 4) } = A1 := by
          simp only [A1, he1, hdiv4, encodeNat_zero]
          cases A; simp_all
        rw [hA]
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, A1, he1]
      exact ⟨{ a1 with cur := false }, rfl, hmod4,
        evals_mono (evals_trans (evals_step hstep0) (evals_step hstep1)) (by omega)⟩
    · have hdiv4 : v_raw / 2 / 2 = v_raw / 4 := by omega
      rw [hdiv4] at he1
      let a2 : AuxState := { a1 with cur := true, vMod := a1.vMod + if b1 then 2 else 0 }
      let A2 : AuxStacks := { A with kIn := encodeNat (v_raw / 4) }
      have hmod4 : a2.vMod = ⟨v_raw % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext
        cases b0 <;> cases b1 <;> simp [a2, a1] at hm0 hm1 ⊢ <;> omega
      have hstep1 : TM2.step (bigM compP f) ⟨some (Sum.inl .parseV1), (a1, v), combineStk compP A1 B⟩ =
          some ⟨some (Sum.inl .parseVrest), (a2, v), combineStk compP A2 B⟩ := by
        have hIn1 : A1.kIn = b1 :: encodeNat (v_raw / 4) := by simp [A1, he1]
        simp only [TM2.step, bigM, Sum.elim_inl, auxProg, TM2.stepAux, combineStk, AuxStacks.get,
          hIn1, List.head?_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
          List.tail_cons, update_combineStk_inl, AuxStacks.set]
        cases a; cases A; simp [a1, a2, A1, A2]
      have hm1' := evals_move compP f .kIn .kTmp (by decide) .parseVrest .revV rfl
        (encodeNat (v_raw / 4)) a2 v A2 B rfl
      let A3 : AuxStacks := { A with kIn := [], kTmp := (encodeNat (v_raw / 4)).reverse }
      have hA3 : (A2.set .kIn []).set .kTmp ((encodeNat (v_raw / 4)).reverse ++ A2.get .kTmp) = A3 := by
        simp [A2, A3, AuxStacks.set, AuxStacks.get, hTmp]
      rw [hA3] at hm1'
      have hm2' := evals_move compP f .kTmp .kVbin (by decide) .revV .convUCheck rfl
        (encodeNat (v_raw / 4)).reverse { a2 with cur := false } v A3 B rfl
      have hA4 : (A3.set .kTmp []).set .kVbin ((encodeNat (v_raw / 4)).reverse.reverse ++ A3.get .kVbin) =
          { A with kIn := [], kVbin := encodeNat (v_raw / 4) } := by
        simp [A3, AuxStacks.set, AuxStacks.get, hTmp, hV]
      rw [hA4] at hm2'
      have hlen : (encodeNat (v_raw / 4)).length ≤ (encodeNat v_raw).length :=
        encodeNat_div_four_length_le v_raw
      refine ⟨{ a2 with cur := false }, rfl, hmod4, ?_⟩
      exact evals_mono
        (evals_trans (evals_trans (evals_step hstep0) (evals_step hstep1)) (evals_trans hm1' hm2'))
        (by simp; omega)

lemma evals_decU (l : List Bool) (hl : true ∈ l) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) (hU : A.kUbin = l) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .decUScan), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl .convUCheck), ({ a with cur := false }, v),
        combineStk compP { A with kUbin := A.kTmp.reverse ++ decBits l, kTmp := [] } B⟩
      (2 * l.length + A.kTmp.length + 2) := by
  induction l generalizing a A with
  | nil => simp at hl
  | cons b t ih =>
    cases b with
    | false =>
      have ht : true ∈ t := by simpa using hl
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decUScan), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .decUScan), ({ a with cur := false }, v),
            combineStk compP { A with kUbin := t, kTmp := true :: A.kTmp } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU,
          update_combineStk_inl, AuxStacks.set]
      have hrest := ih ht { a with cur := false } { A with kUbin := t, kTmp := true :: A.kTmp } rfl
      have hAeq : { A with kUbin := (true :: A.kTmp).reverse ++ decBits t, kTmp := [] } =
          { A with kUbin := A.kTmp.reverse ++ decBits (false :: t), kTmp := [] } := by
        simp [decBits, List.reverse_cons, List.append_assoc]
      rw [hAeq] at hrest
      exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)
    | true =>
      cases t with
      | nil =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decUScan), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decUDump), ({ a with cur := false }, v),
              combineStk compP { A with kUbin := [] } B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU,
            update_combineStk_inl, AuxStacks.set]
        have hdump := evals_move compP f .kTmp .kUbin (by decide) .decUDump .convUCheck rfl
          A.kTmp { a with cur := false } v { A with kUbin := [] } B rfl
        have hAeq : (({ A with kUbin := [] }.set .kTmp []).set .kUbin
            (A.kTmp.reverse ++ ({ A with kUbin := [] }).get .kUbin)) =
            { A with kUbin := A.kTmp.reverse ++ decBits [true], kTmp := [] } := by
          simp [AuxStacks.set, AuxStacks.get, decBits]
        rw [hAeq] at hdump
        exact evals_mono (evals_trans (evals_step hstep) hdump) (by simp; omega)
      | cons b' t' =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decUScan), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decUDump), ({ a with cur := true }, v),
              combineStk compP { A with kUbin := false :: b' :: t' } B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU,
            update_combineStk_inl, AuxStacks.set]
        have hdump := evals_move compP f .kTmp .kUbin (by decide) .decUDump .convUCheck rfl
          A.kTmp { a with cur := true } v { A with kUbin := false :: b' :: t' } B rfl
        have hAeq : (({ A with kUbin := false :: b' :: t' }.set .kTmp []).set .kUbin
            (A.kTmp.reverse ++ ({ A with kUbin := false :: b' :: t' }).get .kUbin)) =
            { A with kUbin := A.kTmp.reverse ++ decBits (true :: b' :: t'), kTmp := [] } := by
          simp [AuxStacks.set, AuxStacks.get, decBits]
        rw [hAeq] at hdump
        exact evals_mono (evals_trans (evals_step hstep) hdump) (by simp; omega)

lemma evals_decV (l : List Bool) (hl : true ∈ l) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k)) (hV : A.kVbin = l) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .decVScan), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl .convVCheck), ({ a with cur := false }, v),
        combineStk compP { A with kVbin := A.kTmp.reverse ++ decBits l, kTmp := [] } B⟩
      (2 * l.length + A.kTmp.length + 2) := by
  induction l generalizing a A with
  | nil => simp at hl
  | cons b t ih =>
    cases b with
    | false =>
      have ht : true ∈ t := by simpa using hl
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decVScan), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .decVScan), ({ a with cur := false }, v),
            combineStk compP { A with kVbin := t, kTmp := true :: A.kTmp } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV,
          update_combineStk_inl, AuxStacks.set]
      have hrest := ih ht { a with cur := false } { A with kVbin := t, kTmp := true :: A.kTmp } rfl
      have hAeq : { A with kVbin := (true :: A.kTmp).reverse ++ decBits t, kTmp := [] } =
          { A with kVbin := A.kTmp.reverse ++ decBits (false :: t), kTmp := [] } := by
        simp [decBits, List.reverse_cons, List.append_assoc]
      rw [hAeq] at hrest
      exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)
    | true =>
      cases t with
      | nil =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decVScan), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decVDump), ({ a with cur := false }, v),
              combineStk compP { A with kVbin := [] } B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV,
            update_combineStk_inl, AuxStacks.set]
        have hdump := evals_move compP f .kTmp .kVbin (by decide) .decVDump .convVCheck rfl
          A.kTmp { a with cur := false } v { A with kVbin := [] } B rfl
        have hAeq : (({ A with kVbin := [] }.set .kTmp []).set .kVbin
            (A.kTmp.reverse ++ ({ A with kVbin := [] }).get .kVbin)) =
            { A with kVbin := A.kTmp.reverse ++ decBits [true], kTmp := [] } := by
          simp [AuxStacks.set, AuxStacks.get, decBits]
        rw [hAeq] at hdump
        exact evals_mono (evals_trans (evals_step hstep) hdump) (by simp; omega)
      | cons b' t' =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .decVScan), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decVDump), ({ a with cur := true }, v),
              combineStk compP { A with kVbin := false :: b' :: t' } B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV,
            update_combineStk_inl, AuxStacks.set]
        have hdump := evals_move compP f .kTmp .kVbin (by decide) .decVDump .convVCheck rfl
          A.kTmp { a with cur := true } v { A with kVbin := false :: b' :: t' } B rfl
        have hAeq : (({ A with kVbin := false :: b' :: t' }.set .kTmp []).set .kVbin
            (A.kTmp.reverse ++ ({ A with kVbin := false :: b' :: t' }).get .kVbin)) =
            { A with kVbin := A.kTmp.reverse ++ decBits (true :: b' :: t'), kTmp := [] } := by
          simp [AuxStacks.set, AuxStacks.get, decBits]
        rw [hAeq] at hdump
        exact evals_mono (evals_trans (evals_step hstep) hdump) (by simp; omega)

lemma evals_convU_loop (r m s L : ℕ) (hL : (encodeNat r).length ≤ L)
    (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hU : A.kUbin = encodeNat r) (hN : A.kN = List.replicate m true)
    (hNS : A.kNSave = List.replicate s true) (hUun : A.kUun = List.replicate s true)
    (hTmp : A.kTmp = []) :
    (r < m →
      ∃ a' : AuxState, a'.uMod = a.uMod ∧ a'.vMod = a.vMod ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .convVCheck), (a', v),
            combineStk compP { A with kUbin := [], kN := List.replicate (m + s) true, kNSave := [], kUun := List.replicate (r + s) true } B⟩
          (m * (2 * L + 3) + (m + s) + 3)) ∧
    (¬ r < m →
      ∃ a' : AuxState, ∃ A' : AuxStacks,
        a'.ans = f a.uMod a.vMod false false ∧
        A'.kOut = A.kOut ∧
        A'.auxLenSum ≤ A.auxLenSum + m ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .cl0), (a', v), combineStk compP A' B⟩
          (m * (2 * L + 3) + 1)) := by
  induction m generalizing r s a A with
  | zero =>
    constructor
    · intro hlt; omega
    · intro _
      cases r with
      | zero =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .cl0),
              ({ a with cur := false, ans := f a.uMod a.vMod false false }, v),
              combineStk compP A B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hN, encodeNat_zero]
        exact ⟨{ a with cur := false, ans := f a.uMod a.vMod false false }, A, rfl, rfl, le_rfl, evals_mono (evals_step hstep) (by omega)⟩
      | succ r' =>
        have hne : encodeNat (r' + 1) ≠ [] := encodeNat_ne_nil_of_pos (by omega)
        cases he : encodeNat (r' + 1) with
        | nil => exact (hne he).elim
        | cons b t =>
          have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩ =
              some ⟨some (Sum.inl .cl0),
                ({ a with cur := false, ans := f a.uMod a.vMod false false }, v),
                combineStk compP { A with kN := [] } B⟩ := by
            simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hN, he,
              update_combineStk_inl, AuxStacks.set]
          have hA : { A with kN := [] } = A := by cases A; simp_all
          rw [hA] at hstep
          exact ⟨{ a with cur := false, ans := f a.uMod a.vMod false false }, A, rfl, rfl, le_rfl, evals_mono (evals_step hstep) (by omega)⟩
  | succ m ih =>
    cases r with
    | zero =>
      constructor
      · intro _
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .restoreNU), ({ a with cur := true }, v), combineStk compP A B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hN,
            encodeNat_zero, List.replicate_succ]
        have hrest := evals_move compP f .kNSave .kN (by decide) .restoreNU .convVCheck rfl
          (List.replicate s true) { a with cur := true } v A B (by simp [AuxStacks.get, hNS])
        have hAeq : (A.set .kNSave []).set .kN ((List.replicate s true).reverse ++ A.get .kN) =
            { A with kUbin := [], kN := List.replicate (m + 1 + s) true, kNSave := [], kUun := List.replicate (0 + s) true } := by
          cases A
          simp only [AuxStacks.set, AuxStacks.get, List.reverse_replicate] at hU hN hNS hUun ⊢
          subst hU; subst hN; subst hNS; subst hUun
          simp [encodeNat_zero, List.replicate_add, Nat.add_comm]
        rw [hAeq] at hrest
        refine ⟨{ a with cur := false }, rfl, rfl, evals_mono (evals_trans (evals_step hstep) hrest) ?_⟩
        simp; omega
      · intro hnot; omega
    | succ r' =>
      have hne : encodeNat (r' + 1) ≠ [] := encodeNat_ne_nil_of_pos (by omega)
      cases he : encodeNat (r' + 1) with
      | nil => exact (hne he).elim
      | cons b t =>
        let A1 : AuxStacks := { A with kN := List.replicate m true, kNSave := List.replicate (s + 1) true, kUun := List.replicate (s + 1) true }
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convUCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decUScan), ({ a with cur := true }, v), combineStk compP A1 B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hN, hNS, hUun,
            he, List.replicate_succ, update_combineStk_inl, AuxStacks.set, A1]
        have hdec := evals_decU compP f (encodeNat (r' + 1)) (encodeNat_succ_mem_true r')
          { a with cur := true } v A1 B (by simp [A1, hU])
        let A2 : AuxStacks := { A1 with kUbin := encodeNat r', kTmp := [] }
        have hA2 : { A1 with kUbin := A1.kTmp.reverse ++ decBits (encodeNat (r' + 1)), kTmp := [] } = A2 := by
          simp [A1, A2, hTmp, decBits_encodeNat_succ]
        rw [hA2] at hdec
        have hL' : (encodeNat r').length ≤ L :=
          le_trans (encodeNat_length_mono (Nat.le_succ r')) hL
        have hih := ih r' (s + 1) hL' { a with cur := false } A2 rfl rfl rfl rfl rfl
        have hStepDec : 1 + (2 * (encodeNat (r' + 1)).length + A1.kTmp.length + 2) ≤ 2 * L + 3 := by
          simp [A1, hTmp]; omega
        constructor
        · intro hlt
          obtain ⟨a', hu', hv', hev⟩ := hih.1 (by omega)
          have hAeq : { A2 with kUbin := [], kN := List.replicate (m + (s + 1)) true, kNSave := [], kUun := List.replicate (r' + (s + 1)) true } =
              { A with kUbin := [], kN := List.replicate (m + 1 + s) true, kNSave := [], kUun := List.replicate (r' + 1 + s) true } := by
            cases A
            dsimp at hTmp; subst hTmp
            simp only [A2, A1]
            congr 1 <;> congr 1 <;> omega
          rw [hAeq] at hev
          refine ⟨a', hu', hv', evals_mono (evals_trans (evals_trans (evals_step hstep) hdec) hev) ?_⟩
          nlinarith
        · intro hnot
          obtain ⟨a', A', hans, hout, hsum, hev⟩ := hih.2 (by omega)
          have hsumA2 : A2.auxLenSum ≤ A.auxLenSum + 1 := by
            have hle : (encodeNat r').length ≤ (encodeNat (r' + 1)).length :=
              encodeNat_length_mono (Nat.le_succ r')
            simp only [AuxStacks.auxLenSum, A2, A1, hU, hN, hNS, hUun, hTmp, List.length_replicate,
              List.length_nil]
            omega
          refine ⟨a', A', hans, hout, by omega,
            evals_mono (evals_trans (evals_trans (evals_step hstep) hdec) hev) ?_⟩
          nlinarith

lemma evals_convV_loop (r m s L : ℕ) (hL : (encodeNat r).length ≤ L)
    (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hV : A.kVbin = encodeNat r) (hN : A.kN = List.replicate m true)
    (hNS : A.kNSave = List.replicate s true) (hVun : A.kVun = List.replicate s true)
    (hTmp : A.kTmp = []) :
    (r < m →
      ∃ a' : AuxState, a'.uMod = a.uMod ∧ a'.vMod = a.vMod ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .cmpUV), (a', v),
            combineStk compP { A with kVbin := [], kN := List.replicate (m + s) true, kNSave := [], kVun := List.replicate (r + s) true } B⟩
          (m * (2 * L + 3) + (m + s) + 3)) ∧
    (¬ r < m →
      ∃ a' : AuxState, ∃ A' : AuxStacks,
        a'.ans = f a.uMod a.vMod false false ∧
        A'.kOut = A.kOut ∧
        A'.auxLenSum ≤ A.auxLenSum + m ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .cl0), (a', v), combineStk compP A' B⟩
          (m * (2 * L + 3) + 1)) := by
  induction m generalizing r s a A with
  | zero =>
    constructor
    · intro hlt; omega
    · intro _
      cases r with
      | zero =>
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .cl0),
              ({ a with cur := false, ans := f a.uMod a.vMod false false }, v),
              combineStk compP A B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV, hN, encodeNat_zero]
        exact ⟨{ a with cur := false, ans := f a.uMod a.vMod false false }, A, rfl, rfl, le_rfl, evals_mono (evals_step hstep) (by omega)⟩
      | succ r' =>
        have hne : encodeNat (r' + 1) ≠ [] := encodeNat_ne_nil_of_pos (by omega)
        cases he : encodeNat (r' + 1) with
        | nil => exact (hne he).elim
        | cons b t =>
          have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩ =
              some ⟨some (Sum.inl .cl0),
                ({ a with cur := false, ans := f a.uMod a.vMod false false }, v),
                combineStk compP { A with kN := [] } B⟩ := by
            simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV, hN, he,
              update_combineStk_inl, AuxStacks.set]
          have hA : { A with kN := [] } = A := by cases A; simp_all
          rw [hA] at hstep
          exact ⟨{ a with cur := false, ans := f a.uMod a.vMod false false }, A, rfl, rfl, le_rfl, evals_mono (evals_step hstep) (by omega)⟩
  | succ m ih =>
    cases r with
    | zero =>
      constructor
      · intro _
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .restoreNV), ({ a with cur := true }, v), combineStk compP A B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV, hN,
            encodeNat_zero, List.replicate_succ]
        have hrest := evals_move compP f .kNSave .kN (by decide) .restoreNV .cmpUV rfl
          (List.replicate s true) { a with cur := true } v A B (by simp [AuxStacks.get, hNS])
        have hAeq : (A.set .kNSave []).set .kN ((List.replicate s true).reverse ++ A.get .kN) =
            { A with kVbin := [], kN := List.replicate (m + 1 + s) true, kNSave := [], kVun := List.replicate (0 + s) true } := by
          cases A
          simp only [AuxStacks.set, AuxStacks.get, List.reverse_replicate] at hV hN hNS hVun ⊢
          subst hV; subst hN; subst hNS; subst hVun
          simp [encodeNat_zero, List.replicate_add, Nat.add_comm]
        rw [hAeq] at hrest
        refine ⟨{ a with cur := false }, rfl, rfl, evals_mono (evals_trans (evals_step hstep) hrest) ?_⟩
        simp; omega
      · intro hnot; omega
    | succ r' =>
      have hne : encodeNat (r' + 1) ≠ [] := encodeNat_ne_nil_of_pos (by omega)
      cases he : encodeNat (r' + 1) with
      | nil => exact (hne he).elim
      | cons b t =>
        let A1 : AuxStacks := { A with kN := List.replicate m true, kNSave := List.replicate (s + 1) true, kVun := List.replicate (s + 1) true }
        have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .convVCheck), (a, v), combineStk compP A B⟩ =
            some ⟨some (Sum.inl .decVScan), ({ a with cur := true }, v), combineStk compP A1 B⟩ := by
          simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hV, hN, hNS, hVun,
            he, List.replicate_succ, update_combineStk_inl, AuxStacks.set, A1]
        have hdec := evals_decV compP f (encodeNat (r' + 1)) (encodeNat_succ_mem_true r')
          { a with cur := true } v A1 B (by simp [A1, hV])
        let A2 : AuxStacks := { A1 with kVbin := encodeNat r', kTmp := [] }
        have hA2 : { A1 with kVbin := A1.kTmp.reverse ++ decBits (encodeNat (r' + 1)), kTmp := [] } = A2 := by
          simp [A1, A2, hTmp, decBits_encodeNat_succ]
        rw [hA2] at hdec
        have hL' : (encodeNat r').length ≤ L :=
          le_trans (encodeNat_length_mono (Nat.le_succ r')) hL
        have hih := ih r' (s + 1) hL' { a with cur := false } A2 rfl rfl rfl rfl rfl
        have hStepDec : 1 + (2 * (encodeNat (r' + 1)).length + A1.kTmp.length + 2) ≤ 2 * L + 3 := by
          simp [A1, hTmp]; omega
        constructor
        · intro hlt
          obtain ⟨a', hu', hv', hev⟩ := hih.1 (by omega)
          have hAeq : { A2 with kVbin := [], kN := List.replicate (m + (s + 1)) true, kNSave := [], kVun := List.replicate (r' + (s + 1)) true } =
              { A with kVbin := [], kN := List.replicate (m + 1 + s) true, kNSave := [], kVun := List.replicate (r' + 1 + s) true } := by
            cases A
            dsimp at hTmp; subst hTmp
            simp only [A2, A1]
            congr 1 <;> congr 1 <;> omega
          rw [hAeq] at hev
          refine ⟨a', hu', hv', evals_mono (evals_trans (evals_trans (evals_step hstep) hdec) hev) ?_⟩
          nlinarith
        · intro hnot
          obtain ⟨a', A', hans, hout, hsum, hev⟩ := hih.2 (by omega)
          have hsumA2 : A2.auxLenSum ≤ A.auxLenSum + 1 := by
            have hle : (encodeNat r').length ≤ (encodeNat (r' + 1)).length :=
              encodeNat_length_mono (Nat.le_succ r')
            simp only [AuxStacks.auxLenSum, A2, A1, hV, hN, hNS, hVun, hTmp, List.length_replicate,
              List.length_nil]
            omega
          refine ⟨a', A', hans, hout, by omega,
            evals_mono (evals_trans (evals_trans (evals_step hstep) hdec) hev) ?_⟩
          nlinarith

lemma evals_mulCopyN (m : ℕ) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hN : A.kN = List.replicate m true) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .mulCopyN), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl .mulRestN), ({ a with cur := false }, v),
        combineStk compP { A with kN := [], kNSave := List.replicate m true ++ A.kNSave, kIdx := List.replicate m true ++ A.kIdx } B⟩
      (m + 1) := by
  induction m generalizing a A with
  | zero =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .mulCopyN), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .mulRestN), ({ a with cur := false }, v),
          combineStk compP { A with kN := [] } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hN,
        update_combineStk_inl, AuxStacks.set]
    simpa using evals_step hstep
  | succ m ih =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .mulCopyN), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .mulCopyN), ({ a with cur := true }, v),
          combineStk compP { A with kN := List.replicate m true, kNSave := true :: A.kNSave, kIdx := true :: A.kIdx } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hN,
        List.replicate_succ, update_combineStk_inl, AuxStacks.set]
    have hrest := ih { a with cur := true }
      { A with kN := List.replicate m true, kNSave := true :: A.kNSave, kIdx := true :: A.kIdx } rfl
    have hrep1 : List.replicate m true ++ true :: A.kNSave = List.replicate (m + 1) true ++ A.kNSave := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have hrep2 : List.replicate m true ++ true :: A.kIdx = List.replicate (m + 1) true ++ A.kIdx := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep1, hrep2] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by omega)

lemma evals_mulLoop (q n d : ℕ) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hQ : A.kUunSave = List.replicate q true) (hN : A.kN = List.replicate n true)
    (hNS : A.kNSave = []) (hIdx : A.kIdx = List.replicate d true) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .mulLoop), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inl .encL), ({ a with cur := false }, v),
        combineStk compP { A with kUunSave := [], kIdx := List.replicate (q * n + d) true } B⟩
      (q * (2 * n + 3) + 1) := by
  induction q generalizing d a A with
  | zero =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .mulLoop), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .encL), ({ a with cur := false }, v),
          combineStk compP { A with kUunSave := [], kIdx := List.replicate d true } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hQ, hIdx,
        update_combineStk_inl, AuxStacks.set]
    simpa using evals_step hstep
  | succ q ih =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .mulLoop), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .mulCopyN), ({ a with cur := true }, v),
          combineStk compP { A with kUunSave := List.replicate q true } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hQ,
        List.replicate_succ, update_combineStk_inl, AuxStacks.set]
    have hcopy := evals_mulCopyN compP f n { a with cur := true } v
      { A with kUunSave := List.replicate q true } B hN
    let A1 : AuxStacks := { A with kUunSave := List.replicate q true, kN := [], kNSave := List.replicate n true, kIdx := List.replicate (n + d) true }
    have hA1 : { A with kUunSave := List.replicate q true, kN := [], kNSave := List.replicate n true ++ A.kNSave, kIdx := List.replicate n true ++ A.kIdx } = A1 := by
      simp only [A1, hNS, hIdx, List.append_nil, ← List.replicate_add]
    rw [hA1] at hcopy
    have hrestN := evals_move compP f .kNSave .kN (by decide) .mulRestN .mulLoop rfl
      (List.replicate n true) { a with cur := false } v A1 B rfl
    let A2 : AuxStacks := { A with kUunSave := List.replicate q true, kN := List.replicate n true, kNSave := [], kIdx := List.replicate (n + d) true }
    have hA2 : (A1.set .kNSave []).set .kN ((List.replicate n true).reverse ++ A1.get .kN) = A2 := by
      simp [A1, A2, AuxStacks.set, AuxStacks.get]
    rw [hA2] at hrestN
    have hloop := ih (n + d) { a with cur := false } A2 rfl rfl rfl rfl
    have hAeq : { A2 with kUunSave := [], kIdx := List.replicate (q * n + (n + d)) true } =
        { A with kUunSave := [], kIdx := List.replicate ((q + 1) * n + d) true } := by
      cases A
      simp only [A2] at hN hNS ⊢
      subst hN; subst hNS
      congr 1
      ring
    rw [hAeq] at hloop
    exact evals_mono
      (evals_trans (evals_trans (evals_step hstep) hcopy) (evals_trans hrestN hloop))
      (by simp; ring_nf; omega)

lemma evals_cmpUV_to_mul (u v_val c : ℕ) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hU : A.kUun = List.replicate u true) (hV : A.kVun = List.replicate v_val true)
    (hUS : A.kUunSave = List.replicate c true) (hVS : A.kVunSave = List.replicate c true)
    (hIdx : A.kIdx = []) :
    (u = v_val →
      ∃ a' : AuxState, ∃ A' : AuxStacks,
        a'.ans = f a.uMod a.vMod false false ∧
        A'.kOut = A.kOut ∧
        A'.auxLenSum = A.auxLenSum ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .cl0), (a', v), combineStk compP A' B⟩
          (u + 1)) ∧
    (u < v_val →
      ∃ a' : AuxState, a'.uMod = a.uMod ∧ a'.vMod = a.vMod ∧ a'.dir = true ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .mulLoop), (a', v),
            combineStk compP { A with kUun := [], kVun := [], kUunSave := List.replicate (u + c) true, kVunSave := [], kIdx := List.replicate (v_val + c) true } B⟩
          (u + v_val + c + 3)) ∧
    (v_val < u →
      ∃ a' : AuxState, a'.uMod = a.uMod ∧ a'.vMod = a.vMod ∧ a'.dir = false ∧
        Evals (TM2.step (bigM compP f))
          ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩
          ⟨some (Sum.inl .mulLoop), (a', v),
            combineStk compP { A with kUun := [], kVun := [], kUunSave := List.replicate (v_val + c) true, kVunSave := [], kIdx := List.replicate (u + c) true } B⟩
          (u + 2 * v_val + 2 * c + 4)) := by
  induction u generalizing v_val c a A with
  | zero =>
    cases v_val with
    | zero =>
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .cl0),
            ({ a with cur := false, ans := f a.uMod a.vMod false false }, v),
            combineStk compP { A with kUun := [] } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hV,
          update_combineStk_inl, AuxStacks.set]
      have hA : { A with kUun := [] } = A := by cases A; simp_all
      rw [hA] at hstep
      exact ⟨_, A, rfl, rfl, rfl, evals_step hstep⟩
    | succ v' =>
      refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .prepV1), ({ a with cur := true, dir := true }, v),
            combineStk compP { A with kUun := [] } B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hV,
          List.replicate_succ, update_combineStk_inl, AuxStacks.set]
      have hm1 := evals_move compP f .kVun .kIdx (by decide) .prepV1 .prepV2 rfl
        (List.replicate (v' + 1) true) { a with cur := true, dir := true } v { A with kUun := [] } B
        (by simp [AuxStacks.get, hV])
      let A1 : AuxStacks := { A with kUun := [], kVun := [], kIdx := List.replicate (v' + 1) true }
      have hA1 : (({ A with kUun := [] }).set .kVun []).set .kIdx
          ((List.replicate (v' + 1) true).reverse ++ ({ A with kUun := [] }).get .kIdx) = A1 := by
        simp [A1, AuxStacks.set, AuxStacks.get, hIdx]
      rw [hA1] at hm1
      have hm2 := evals_move compP f .kVunSave .kIdx (by decide) .prepV2 .mulLoop rfl
        (List.replicate c true) { a with cur := false, dir := true } v A1 B
        (by simp [A1, AuxStacks.get, hVS])
      have hA2 : (A1.set .kVunSave []).set .kIdx
          ((List.replicate c true).reverse ++ A1.get .kIdx) =
          { A with kUun := [], kVun := [], kUunSave := List.replicate (0 + c) true, kVunSave := [], kIdx := List.replicate (v' + 1 + c) true } := by
        cases A
        simp only [A1, AuxStacks.set, AuxStacks.get, List.reverse_replicate] at hUS ⊢
        subst hUS
        simp [List.replicate_add, Nat.add_comm]
      rw [hA2] at hm2
      refine ⟨{ a with cur := false, dir := true }, rfl, rfl, rfl, evals_mono (evals_trans (evals_step hstep) (evals_trans hm1 hm2)) ?_⟩
      simp; omega
  | succ u' ih =>
    cases v_val with
    | zero =>
      refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
      let A1 : AuxStacks := { A with kUun := List.replicate u' true, kVun := [], kUunSave := List.replicate (c + 1) true }
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .prepU1), ({ a with cur := false, dir := false }, v),
            combineStk compP A1 B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hV, hUS,
          List.replicate_succ, update_combineStk_inl, AuxStacks.set, A1]
      have hm1 := evals_move compP f .kUun .kIdx (by decide) .prepU1 .prepU2 rfl
        (List.replicate u' true) { a with cur := false, dir := false } v A1 B rfl
      let A2 : AuxStacks := { A with kUun := [], kVun := [], kUunSave := List.replicate (c + 1) true, kIdx := List.replicate u' true }
      have hA2 : (A1.set .kUun []).set .kIdx ((List.replicate u' true).reverse ++ A1.get .kIdx) = A2 := by
        simp [A1, A2, AuxStacks.set, AuxStacks.get, hIdx]
      rw [hA2] at hm1
      have hm2 := evals_move compP f .kUunSave .kIdx (by decide) .prepU2 .swapVtoU rfl
        (List.replicate (c + 1) true) { a with cur := false, dir := false } v A2 B rfl
      let A3 : AuxStacks := { A with kUun := [], kVun := [], kUunSave := [], kIdx := List.replicate (u' + 1 + c) true }
      have hA3 : (A2.set .kUunSave []).set .kIdx
          ((List.replicate (c + 1) true).reverse ++ A2.get .kIdx) = A3 := by
        simp only [A2, A3, AuxStacks.set, AuxStacks.get, List.reverse_replicate, ← List.replicate_add]
        congr 1
        exact congrArg (fun k => List.replicate k true) (by omega)
      rw [hA3] at hm2
      have hm3 := evals_move compP f .kVunSave .kUunSave (by decide) .swapVtoU .mulLoop rfl
        (List.replicate c true) { a with cur := false, dir := false } v A3 B
        (by simp [A3, AuxStacks.get, hVS])
      have hA4 : (A3.set .kVunSave []).set .kUunSave
          ((List.replicate c true).reverse ++ A3.get .kUunSave) =
          { A with kUun := [], kVun := [], kUunSave := List.replicate (0 + c) true, kVunSave := [], kIdx := List.replicate (u' + 1 + c) true } := by
        simp [A3, AuxStacks.set, AuxStacks.get]
      rw [hA4] at hm3
      refine ⟨{ a with cur := false, dir := false }, rfl, rfl, rfl,
        evals_mono (evals_trans (evals_step hstep) (evals_trans (evals_trans hm1 hm2) hm3)) ?_⟩
      simp; omega
    | succ v' =>
      let A1 : AuxStacks := { A with kUun := List.replicate u' true, kVun := List.replicate v' true, kUunSave := List.replicate (c + 1) true, kVunSave := List.replicate (c + 1) true }
      have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .cmpUV), (a, v), combineStk compP A B⟩ =
          some ⟨some (Sum.inl .cmpUV), ({ a with cur := true }, v), combineStk compP A1 B⟩ := by
        simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hU, hV, hUS, hVS,
          List.replicate_succ, update_combineStk_inl, AuxStacks.set, A1]
      have hih := ih v' (c + 1) { a with cur := true } A1 rfl rfl rfl rfl hIdx
      have hsum1 : A1.auxLenSum = A.auxLenSum := by
        simp only [AuxStacks.auxLenSum, A1, hU, hV, hUS, hVS, List.length_replicate]
        omega
      refine ⟨fun heq => ?_, fun hlt => ?_, fun hgt => ?_⟩
      · obtain ⟨a', A', hans, hout, hsum, hev⟩ := hih.1 (by omega)
        exact ⟨a', A', hans, hout, hsum.trans hsum1,
          evals_mono (evals_trans (evals_step hstep) hev) (by omega)⟩
      · obtain ⟨a', hu', hv', hdir, hev⟩ := hih.2.1 (by omega)
        have hAeq : { A1 with kUun := [], kVun := [], kUunSave := List.replicate (u' + (c + 1)) true, kVunSave := [], kIdx := List.replicate (v' + (c + 1)) true } =
            { A with kUun := [], kVun := [], kUunSave := List.replicate (u' + 1 + c) true, kVunSave := [], kIdx := List.replicate (v' + 1 + c) true } := by
          cases A; simp only [A1]; congr 1 <;> congr 1 <;> omega
        rw [hAeq] at hev
        exact ⟨a', hu', hv', hdir, evals_mono (evals_trans (evals_step hstep) hev) (by omega)⟩
      · obtain ⟨a', hu', hv', hdir, hev⟩ := hih.2.2 (by omega)
        have hAeq : { A1 with kUun := [], kVun := [], kUunSave := List.replicate (v' + (c + 1)) true, kVunSave := [], kIdx := List.replicate (u' + (c + 1)) true } =
            { A with kUun := [], kVun := [], kUunSave := List.replicate (v' + 1 + c) true, kVunSave := [], kIdx := List.replicate (u' + 1 + c) true } := by
          cases A; simp only [A1]; congr 1 <;> congr 1 <;> omega
        rw [hAeq] at hev
        exact ⟨a', hu', hv', hdir, evals_mono (evals_trans (evals_step hstep) hev) (by omega)⟩

lemma evals_encL (r acc : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (hL : A.kL = r) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .encL), (a, v),
        combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩
      ⟨some (Sum.inl .restL), ({ a with cur := false }, v),
        combineStk compP { A with kL := [], kLSave := r.reverse ++ A.kLSave }
          (singleSubStk compP compP.tm.k₀ ((bitEncode r.reverse ++ acc).map compP.inputAlphabet.invFun))⟩
      (r.length + 1) := by
  induction r generalizing acc a A with
  | nil =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .encL), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .restL), ({ a with cur := false }, v),
          combineStk compP { A with kL := [] }
            (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ := by
      have hA : { A with kL := [] } = A := by cases A; simp_all
      rw [hA]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hL]
    simpa [bitEncode_list_bool_nil] using evals_step hstep
  | cons b t ih =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .encL), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .encL), ({ a with cur := b }, v),
          combineStk compP { A with kL := t, kLSave := b :: A.kLSave }
            (singleSubStk compP compP.tm.k₀ ((true :: b :: false :: acc).map compP.inputAlphabet.invFun))⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hL,
        update_combineStk_inl, update_combineStk_inr, AuxStacks.set, singleSubStk_self,
        update_singleSubStk]
    have hrest := ih (true :: b :: false :: acc) { a with cur := b }
      { A with kL := t, kLSave := b :: A.kLSave } rfl
    have hAeq : { A with kL := [], kLSave := t.reverse ++ b :: A.kLSave } =
        { A with kL := [], kLSave := (b :: t).reverse ++ A.kLSave } := by
      simp [List.reverse_cons, List.append_assoc]
    have hbeq : bitEncode t.reverse ++ true :: b :: false :: acc =
        bitEncode (b :: t).reverse ++ acc := by
      rw [List.reverse_cons, bitEncode_list_bool_append, List.append_assoc]
      rfl
    rw [hAeq, hbeq] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)

lemma evals_restL (r acc : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (hLS : A.kLSave = r) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .restL), (a, v),
        combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩
      ⟨some (Sum.inl .encN), ({ a with cur := false }, v),
        combineStk compP { A with kLSave := [], kL := r.reverse ++ A.kL }
          (singleSubStk compP compP.tm.k₀ ((false :: acc).map compP.inputAlphabet.invFun))⟩
      (r.length + 1) := by
  induction r generalizing a A with
  | nil =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .restL), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .encN), ({ a with cur := false }, v),
          combineStk compP { A with kLSave := [] }
            (singleSubStk compP compP.tm.k₀ ((false :: acc).map compP.inputAlphabet.invFun))⟩ := by
      have hA : { A with kLSave := [] } = A := by cases A; simp_all
      rw [hA]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hLS,
        update_combineStk_inr, singleSubStk_self, update_singleSubStk]
    simpa using evals_step hstep
  | cons b t ih =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .restL), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .restL), ({ a with cur := b }, v),
          combineStk compP { A with kLSave := t, kL := b :: A.kL }
            (singleSubStk compP compP.tm.k₀ (acc.map compP.inputAlphabet.invFun))⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hLS,
        update_combineStk_inl, AuxStacks.set]
    have hrest := ih { a with cur := b } { A with kLSave := t, kL := b :: A.kL } rfl
    have hAeq : { A with kLSave := [], kL := t.reverse ++ b :: A.kL } =
        { A with kLSave := [], kL := (b :: t).reverse ++ A.kL } := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hAeq] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by simp; omega)

lemma evals_encN (m k : ℕ) (tailBits : List Bool) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (hN : A.kN = List.replicate m true) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .encN), (a, v),
        combineStk compP A (singleSubStk compP compP.tm.k₀
          ((delimit (bitEncode (List.replicate k true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩
      ⟨some (Sum.inl .restN), ({ a with cur := false }, v),
        combineStk compP { A with kN := [], kNSave := List.replicate m true ++ A.kNSave }
          (singleSubStk compP compP.tm.k₀
            ((delimit (bitEncode (List.replicate (m + k) true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩
      (m + 1) := by
  induction m generalizing k a A with
  | zero =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .encN), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀
            ((delimit (bitEncode (List.replicate k true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .restN), ({ a with cur := false }, v),
          combineStk compP { A with kN := [] }
            (singleSubStk compP compP.tm.k₀
              ((delimit (bitEncode (List.replicate k true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hN,
        update_combineStk_inl, AuxStacks.set]
    simpa using evals_step hstep
  | succ m ih =>
    have hstep : TM2.step (bigM compP f)
        ⟨some (Sum.inl .encN), (a, v),
          combineStk compP A (singleSubStk compP compP.tm.k₀
            ((delimit (bitEncode (List.replicate k true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩ =
        some ⟨some (Sum.inl .encN), ({ a with cur := true }, v),
          combineStk compP { A with kN := List.replicate m true, kNSave := true :: A.kNSave }
            (singleSubStk compP compP.tm.k₀
              ((delimit (bitEncode (List.replicate (k + 1) true)) ++ tailBits).map compP.inputAlphabet.invFun))⟩ := by
      rw [delimit_bitEncode_replicate_succ]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hN,
        List.replicate_succ, update_combineStk_inl, update_combineStk_inr, AuxStacks.set,
        singleSubStk_self, update_singleSubStk]
    have hrest := ih (k + 1) { a with cur := true }
      { A with kN := List.replicate m true, kNSave := true :: A.kNSave } rfl
    have hAeq : { A with kN := [], kNSave := List.replicate m true ++ true :: A.kNSave } =
        { A with kN := [], kNSave := List.replicate (m + 1) true ++ A.kNSave } := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have hmk : m + (k + 1) = m + 1 + k := by omega
    rw [hAeq, hmk] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by omega)

lemma evals_restN (m : ℕ) (a : AuxState) (v : compP.tm.σ) (A : AuxStacks)
    (B : ∀ k : compP.tm.K, List (compP.tm.Γ k))
    (hNS : A.kNSave = List.replicate m true) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .restN), (a, v), combineStk compP A B⟩
      ⟨some (Sum.inr compP.tm.main), ({ a with cur := false }, v),
        combineStk compP { A with kNSave := [], kN := List.replicate m true ++ A.kN } B⟩
      (m + 1) := by
  induction m generalizing a A with
  | zero =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .restN), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inr compP.tm.main), ({ a with cur := false }, v),
          combineStk compP { A with kNSave := [] } B⟩ := by
      have hA : { A with kNSave := [] } = A := by cases A; simp_all
      rw [hA]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hNS]
    simpa using evals_step hstep
  | succ m ih =>
    have hstep : TM2.step (bigM compP f) ⟨some (Sum.inl .restN), (a, v), combineStk compP A B⟩ =
        some ⟨some (Sum.inl .restN), ({ a with cur := true }, v),
          combineStk compP { A with kNSave := List.replicate m true, kN := true :: A.kN } B⟩ := by
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hNS,
        List.replicate_succ, update_combineStk_inl, AuxStacks.set]
    have hrest := ih { a with cur := true }
      { A with kNSave := List.replicate m true, kN := true :: A.kN } rfl
    have hrep : List.replicate m true ++ true :: A.kN = List.replicate (m + 1) true ++ A.kN := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep] at hrest
    exact evals_mono (evals_trans (evals_step hstep) hrest) (by omega)

lemma evals_main_loop (n rem i T : ℕ)
    (hT : ∀ j ≤ rem, compP.time.eval (6 * n + 1 + 3 * (i + j)) ≤ T)
    (a : AuxState) (A : AuxStacks)
    (hN : A.kN = List.replicate n true) (hNS : A.kNSave = [])
    (hIdx : A.kIdx = List.replicate rem true) (hL : A.kL = (buildL p n i).reverse)
    (hLS : A.kLSave = []) :
    ∃ a' : AuxState,
      a'.ans = (if a.dir then f a.uMod a.vMod (p (List.replicate n true, buildL p n (i + rem))) false
                else f a.uMod a.vMod false (p (List.replicate n true, buildL p n (i + rem)))) ∧
      Evals (TM2.step (bigM compP f))
        ⟨some (Sum.inl .encL), (a, compP.tm.initialState), combineStk compP A (emptySubStk compP)⟩
        ⟨some (Sum.inl .cl0), (a', compP.tm.initialState),
          combineStk compP { A with kIdx := [], kL := (buildL p n (i + rem)).reverse } (emptySubStk compP)⟩
        ((rem + 1) * (T + 2 * (i + rem) + 2 * n + 5)) := by
  induction rem generalizing i a A with
  | zero =>
    have he1 := evals_encL compP f (buildL p n i).reverse [] a compP.tm.initialState A hL
    rw [List.map_nil, singleSubStk_nil] at he1
    let A1 : AuxStacks := { A with kL := [], kLSave := buildL p n i }
    have hA1 : { A with kL := [], kLSave := (buildL p n i).reverse.reverse ++ A.kLSave } = A1 := by
      simp [A1, hLS]
    have hbit1 : bitEncode (buildL p n i).reverse.reverse ++ [] = bitEncode (buildL p n i) := by
      simp
    rw [hA1, hbit1] at he1
    have he2 := evals_restL compP f (buildL p n i) (bitEncode (buildL p n i))
      { a with cur := false } compP.tm.initialState A1 rfl
    have hA2 : { A1 with kLSave := [], kL := (buildL p n i).reverse ++ A1.kL } = A := by
      cases A; simp_all [A1]
    rw [hA2] at he2
    have hdel0 : false :: bitEncode (buildL p n i) =
        delimit (bitEncode (List.replicate 0 true)) ++ bitEncode (buildL p n i) := rfl
    rw [hdel0] at he2
    have he3 := evals_encN compP f n 0 (bitEncode (buildL p n i))
      { a with cur := false } compP.tm.initialState A hN
    let A3 : AuxStacks := { A with kN := [], kNSave := List.replicate n true }
    have hA3 : { A with kN := [], kNSave := List.replicate n true ++ A.kNSave } = A3 := by
      simp [A3, hNS]
    have hpair : delimit (bitEncode (List.replicate (n + 0) true)) ++ bitEncode (buildL p n i) =
        bitEncode (List.replicate n true, buildL p n i) := rfl
    rw [hA3, hpair] at he3
    have he4 := evals_restN compP f n { a with cur := false } compP.tm.initialState A3
      (singleSubStk compP compP.tm.k₀ ((bitEncode (List.replicate n true, buildL p n i)).map compP.inputAlphabet.invFun))
      rfl
    have hA4 : { A3 with kNSave := [], kN := List.replicate n true ++ A3.kN } = A := by
      cases A; simp_all [A3]
    rw [hA4] at he4
    have hsub := evals_subroutine compP f (List.replicate n true, buildL p n i)
      { a with cur := false } A
    have hlen_inp : (bitEncode (List.replicate n true, buildL p n i)).length = 6 * n + 1 + 3 * i := by
      change (delimit (bitEncode (List.replicate n true)) ++ bitEncode (buildL p n i)).length = _
      rw [List.length_append, length_delimit, bitEncode_list_bool_length, bitEncode_list_bool_length,
        List.length_replicate, buildL_length]
      omega
    have hsub' := evals_mono (t₂ := T) hsub (by rw [hlen_inp]; simpa using hT 0 le_rfl)
    let b := p (List.replicate n true, buildL p n i)
    let aFin : AuxState := { a with cur := b, flag := false, ans := if a.dir then f a.uMod a.vMod b false else f a.uMod a.vMod false b }
    have hafter : TM2.step (bigM compP f)
        ⟨some (Sum.inl .afterP), ({ a with cur := false }, compP.tm.initialState),
          combineStk compP A (singleSubStk compP compP.tm.k₁ [compP.outputAlphabet.invFun b])⟩ =
        some ⟨some (Sum.inl .cl0), (aFin, compP.tm.initialState),
          combineStk compP { A with kIdx := [], kL := (buildL p n (i + 0)).reverse } (emptySubStk compP)⟩ := by
      have hA5 : { A with kIdx := [], kL := (buildL p n (i + 0)).reverse } = A := by
        cases A; simp_all
      rw [hA5]
      have hA6 : A.set .kIdx [] = A := by cases A; simp_all [AuxStacks.set]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIdx,
        update_combineStk_inl, update_combineStk_inr, singleSubStk_self, update_singleSubStk,
        singleSubStk_nil, hA6, aFin, b]
    refine ⟨aFin, rfl, ?_⟩
    have hcomb := evals_trans (evals_trans (evals_trans he1 he2) (evals_trans he3 he4))
      (evals_trans hsub' (evals_step hafter))
    exact evals_mono hcomb (by simp [buildL_length]; omega)
  | succ rem ih =>
    have he1 := evals_encL compP f (buildL p n i).reverse [] a compP.tm.initialState A hL
    rw [List.map_nil, singleSubStk_nil] at he1
    let A1 : AuxStacks := { A with kL := [], kLSave := buildL p n i }
    have hA1 : { A with kL := [], kLSave := (buildL p n i).reverse.reverse ++ A.kLSave } = A1 := by
      simp [A1, hLS]
    have hbit1 : bitEncode (buildL p n i).reverse.reverse ++ [] = bitEncode (buildL p n i) := by
      simp
    rw [hA1, hbit1] at he1
    have he2 := evals_restL compP f (buildL p n i) (bitEncode (buildL p n i))
      { a with cur := false } compP.tm.initialState A1 rfl
    have hA2 : { A1 with kLSave := [], kL := (buildL p n i).reverse ++ A1.kL } = A := by
      cases A; simp_all [A1]
    rw [hA2] at he2
    have hdel0 : false :: bitEncode (buildL p n i) =
        delimit (bitEncode (List.replicate 0 true)) ++ bitEncode (buildL p n i) := rfl
    rw [hdel0] at he2
    have he3 := evals_encN compP f n 0 (bitEncode (buildL p n i))
      { a with cur := false } compP.tm.initialState A hN
    let A3 : AuxStacks := { A with kN := [], kNSave := List.replicate n true }
    have hA3 : { A with kN := [], kNSave := List.replicate n true ++ A.kNSave } = A3 := by
      simp [A3, hNS]
    have hpair : delimit (bitEncode (List.replicate (n + 0) true)) ++ bitEncode (buildL p n i) =
        bitEncode (List.replicate n true, buildL p n i) := rfl
    rw [hA3, hpair] at he3
    have he4 := evals_restN compP f n { a with cur := false } compP.tm.initialState A3
      (singleSubStk compP compP.tm.k₀ ((bitEncode (List.replicate n true, buildL p n i)).map compP.inputAlphabet.invFun))
      rfl
    have hA4 : { A3 with kNSave := [], kN := List.replicate n true ++ A3.kN } = A := by
      cases A; simp_all [A3]
    rw [hA4] at he4
    have hsub := evals_subroutine compP f (List.replicate n true, buildL p n i)
      { a with cur := false } A
    have hlen_inp : (bitEncode (List.replicate n true, buildL p n i)).length = 6 * n + 1 + 3 * i := by
      change (delimit (bitEncode (List.replicate n true)) ++ bitEncode (buildL p n i)).length = _
      rw [List.length_append, length_delimit, bitEncode_list_bool_length, bitEncode_list_bool_length,
        List.length_replicate, buildL_length]
      omega
    have hsub' := evals_mono (t₂ := T) hsub (by rw [hlen_inp]; simpa using hT 0 (Nat.zero_le _))
    let b := p (List.replicate n true, buildL p n i)
    let aNext : AuxState := { a with cur := b, flag := true }
    let ANext : AuxStacks := { A with kIdx := List.replicate rem true, kL := (buildL p n (i + 1)).reverse }
    have hafter : TM2.step (bigM compP f)
        ⟨some (Sum.inl .afterP), ({ a with cur := false }, compP.tm.initialState),
          combineStk compP A (singleSubStk compP compP.tm.k₁ [compP.outputAlphabet.invFun b])⟩ =
        some ⟨some (Sum.inl .encL), (aNext, compP.tm.initialState),
          combineStk compP ANext (emptySubStk compP)⟩ := by
      have hLnext : b :: A.kL = (buildL p n (i + 1)).reverse := by
        simp [buildL, hL, b]
      simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get, hIdx,
        List.replicate_succ, update_combineStk_inl, update_combineStk_inr, AuxStacks.set,
        singleSubStk_self, update_singleSubStk, singleSubStk_nil, hLnext, aNext, ANext, b]
    have hT' : ∀ j ≤ rem, compP.time.eval (6 * n + 1 + 3 * (i + 1 + j)) ≤ T := by
      intro j hj
      have hjj : i + 1 + j = i + (j + 1) := by omega
      rw [hjj]
      exact hT (j + 1) (by omega)
    obtain ⟨a', hans', hrest⟩ := ih (i + 1) hT' aNext ANext hN hNS rfl rfl hLS
    have hidxEq : i + 1 + rem = i + (rem + 1) := by omega
    rw [hidxEq] at hans' hrest
    have hAeq : { ANext with kIdx := [], kL := (buildL p n (i + (rem + 1))).reverse } =
        { A with kIdx := [], kL := (buildL p n (i + (rem + 1))).reverse } := by
      cases A; rfl
    rw [hAeq] at hrest
    refine ⟨a', hans', ?_⟩
    have hcomb := evals_trans
      (evals_trans (evals_trans (evals_trans he1 he2) (evals_trans he3 he4))
        (evals_trans hsub' (evals_step hafter)))
      hrest
    refine evals_mono hcomb ?_
    simp only [List.length_reverse, buildL_length]
    nlinarith

lemma evals_cleanup (a : AuxState) (v : compP.tm.σ) (A : AuxStacks) (hOut : A.kOut = []) :
    Evals (TM2.step (bigM compP f))
      ⟨some (Sum.inl .cl0), (a, v), combineStk compP A (emptySubStk compP)⟩
      (haltBigCfg compP [a.ans])
      (A.auxLenSum + 14) := by
  have h0 := evals_drain compP f .kIn .cl0 .cl1 rfl A.kIn a v A (emptySubStk compP) rfl
  let A1 := A.set .kIn []
  have h1 := evals_drain compP f .kN .cl1 .cl2 rfl A.kN { a with cur := false } v A1 (emptySubStk compP) rfl
  let A2 := A1.set .kN []
  have h2 := evals_drain compP f .kNSave .cl2 .cl3 rfl A.kNSave { a with cur := false } v A2 (emptySubStk compP) rfl
  let A3 := A2.set .kNSave []
  have h3 := evals_drain compP f .kUbin .cl3 .cl4 rfl A.kUbin { a with cur := false } v A3 (emptySubStk compP) rfl
  let A4 := A3.set .kUbin []
  have h4 := evals_drain compP f .kVbin .cl4 .cl5 rfl A.kVbin { a with cur := false } v A4 (emptySubStk compP) rfl
  let A5 := A4.set .kVbin []
  have h5 := evals_drain compP f .kTmp .cl5 .cl6 rfl A.kTmp { a with cur := false } v A5 (emptySubStk compP) rfl
  let A6 := A5.set .kTmp []
  have h6 := evals_drain compP f .kUun .cl6 .cl7 rfl A.kUun { a with cur := false } v A6 (emptySubStk compP) rfl
  let A7 := A6.set .kUun []
  have h7 := evals_drain compP f .kVun .cl7 .cl8 rfl A.kVun { a with cur := false } v A7 (emptySubStk compP) rfl
  let A8 := A7.set .kVun []
  have h8 := evals_drain compP f .kUunSave .cl8 .cl9 rfl A.kUunSave { a with cur := false } v A8 (emptySubStk compP) rfl
  let A9 := A8.set .kUunSave []
  have h9 := evals_drain compP f .kVunSave .cl9 .cl10 rfl A.kVunSave { a with cur := false } v A9 (emptySubStk compP) rfl
  let A10 := A9.set .kVunSave []
  have h10 := evals_drain compP f .kIdx .cl10 .cl11 rfl A.kIdx { a with cur := false } v A10 (emptySubStk compP) rfl
  let A11 := A10.set .kIdx []
  have h11 := evals_drain compP f .kL .cl11 .cl12 rfl A.kL { a with cur := false } v A11 (emptySubStk compP) rfl
  let A12 := A11.set .kL []
  have h12 := evals_drain compP f .kLSave .cl12 .finish rfl A.kLSave { a with cur := false } v A12 (emptySubStk compP) rfl
  let A13 := A12.set .kLSave []
  have hA13 : A13 = {} := by
    cases A
    simp_all [A13, A12, A11, A10, A9, A8, A7, A6, A5, A4, A3, A2, A1, AuxStacks.set]
  have hfin : TM2.step (bigM compP f)
      ⟨some (Sum.inl .finish), ({ a with cur := false }, v), combineStk compP A13 (emptySubStk compP)⟩ =
      some (haltBigCfg compP [a.ans]) := by
    rw [hA13]
    simp [auxProg, TM2.stepAux, combineStk, AuxStacks.get,
      update_combineStk_inl, AuxStacks.set, haltBigCfg]
  have hcomb :=
    evals_trans h0 <| evals_trans h1 <| evals_trans h2 <| evals_trans h3 <|
    evals_trans h4 <| evals_trans h5 <| evals_trans h6 <| evals_trans h7 <|
    evals_trans h8 <| evals_trans h9 <| evals_trans h10 <| evals_trans h11 <|
    evals_trans h12 (evals_step hfin)
  exact evals_mono hcomb (by simp [AuxStacks.auxLenSum]; omega)

/- ### Part 6: End-to-end polynomial-time assembly -/

def targetFn (p : List Bool × List Bool → Bool) (f : Fin 4 → Fin 4 → Bool → Bool → Bool)
    (x : List Bool × ℕ × ℕ) : Bool :=
  let s := List.replicate (x.1.length / 4) true
  let u := x.2.1 / 4
  let v := x.2.2 / 4
  f ⟨x.2.1 % 4, Nat.mod_lt _ (by decide)⟩
    ⟨x.2.2 % 4, Nat.mod_lt _ (by decide)⟩
    (aFn p (s, u, v)) (aFn p (s, v, u))

noncomputable def polyTimeBound : Polynomial ℕ :=
  (Polynomial.X ^ 2 + 1) *
    (compP.time.comp (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + 1) +
      Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 100)

lemma bigTM_outputs (x : List Bool × ℕ × ℕ) :
    Evals (TM2.step (bigM compP f))
      (initBigCfg compP (bitEncode x))
      (haltBigCfg compP [targetFn p f x])
      ((polyTimeBound compP).eval (bitEncode x).length) := by
  rcases x with ⟨s, u_raw, v_raw⟩
  set len := (bitEncode (s, u_raw, v_raw)).length with hlen_def
  set n := s.length / 4 with hn_def
  set u := u_raw / 4 with hu_def
  set v := v_raw / 4 with hv_def
  have hbit : bitEncode (s, u_raw, v_raw) =
      delimit (bitEncode s) ++ (delimit (encodeNat u_raw) ++ encodeNat v_raw) := by
    change delimit (bitEncode s) ++ (delimit (bitEncode u_raw) ++ bitEncode v_raw) = _
    rfl
  have hlen_eq : len = 6 * s.length + 2 * (encodeNat u_raw).length + (encodeNat v_raw).length + 2 := by
    rw [hlen_def, hbit, List.length_append, List.length_append, length_delimit, length_delimit,
      bitEncode_list_bool_length]
    omega
  have hs_le : s.length ≤ len := by omega
  have hn_le : n ≤ len := by omega
  have huLen_le : (encodeNat u_raw).length ≤ len := by omega
  have hvLen_le : (encodeNat v_raw).length ≤ len := by omega
  have huDivLen_le : (encodeNat u).length ≤ len :=
    le_trans (encodeNat_div_four_length_le u_raw) huLen_le
  have hvDivLen_le : (encodeNat v).length ≤ len :=
    le_trans (encodeNat_div_four_length_le v_raw) hvLen_le
  have hpoly_val : (polyTimeBound compP).eval len =
      (len ^ 2 + 1) * (compP.time.eval (3 * len ^ 2 + 6 * len + 1) + 12 * len ^ 2 + 40 * len + 100) := by
    simp [polyTimeBound, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X]
  dsimp only [initBigCfg]
  obtain ⟨a1, h1⟩ := evals_parseS compP f s (delimit (encodeNat u_raw) ++ encodeNat v_raw)
    AuxState.init compP.tm.initialState { kIn := bitEncode (s, u_raw, v_raw) }
    (emptySubStk compP) hbit
  let A1 : AuxStacks := { kIn := delimit (encodeNat u_raw) ++ encodeNat v_raw, kN := List.replicate n true }
  have hA1 : { ({ kIn := bitEncode (s, u_raw, v_raw) } : AuxStacks) with kIn := delimit (encodeNat u_raw) ++ encodeNat v_raw, kN := List.replicate ((AuxState.init.c4.val + s.length) / 4) true ++ [] } = A1 := by
    simp [A1, AuxState.init, hn_def]
  rw [hA1] at h1
  obtain ⟨a2, huMod2, h2⟩ := evals_parseU compP f u_raw (encodeNat v_raw) a1
    compP.tm.initialState A1 (emptySubStk compP) rfl rfl rfl
  let A2 : AuxStacks := { kIn := encodeNat v_raw, kN := List.replicate n true, kUbin := encodeNat u }
  have hA2 : { A1 with kIn := encodeNat v_raw, kUbin := encodeNat u } = A2 := rfl
  rw [hA2] at h2
  obtain ⟨a3, huMod3, hvMod3, h3⟩ := evals_parseV compP f v_raw a2
    compP.tm.initialState A2 (emptySubStk compP) rfl rfl rfl
  let A3 : AuxStacks := { kN := List.replicate n true, kUbin := encodeNat u, kVbin := encodeNat v }
  have hA3 : { A2 with kIn := [], kVbin := encodeNat v } = A3 := rfl
  rw [hA3] at h3
  have huMod3' : a3.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ := huMod3.trans huMod2
  have hparse := evals_trans h1 (evals_trans h2 h3)
  have hA3sum : A3.auxLenSum ≤ 3 * len := by
    simp only [AuxStacks.auxLenSum, A3, List.length_replicate, List.length_nil]
    omega
  have hconvU := evals_convU_loop compP f u n 0 len huDivLen_le a3 compP.tm.initialState A3
    (emptySubStk compP) rfl rfl rfl rfl rfl
  by_cases hun : u < n
  · obtain ⟨a4, huMod4, hvMod4, h4⟩ := hconvU.1 hun
    let A4 : AuxStacks := { kN := List.replicate n true, kVbin := encodeNat v, kUun := List.replicate u true }
    have hA4 : { A3 with kUbin := [], kN := List.replicate (n + 0) true, kNSave := [], kUun := List.replicate (u + 0) true } = A4 := rfl
    rw [hA4] at h4
    have huMod4' : a4.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ := huMod4.trans huMod3'
    have hvMod4' : a4.vMod = ⟨v_raw % 4, Nat.mod_lt _ (by decide)⟩ := hvMod4.trans hvMod3
    have hA4sum : A4.auxLenSum ≤ 3 * len := by
      simp only [AuxStacks.auxLenSum, A4, List.length_replicate, List.length_nil]
      omega
    have hconvV := evals_convV_loop compP f v n 0 len hvDivLen_le a4 compP.tm.initialState A4
      (emptySubStk compP) rfl rfl rfl rfl rfl
    by_cases hvn : v < n
    · obtain ⟨a5, huMod5, hvMod5, h5⟩ := hconvV.1 hvn
      let A5 : AuxStacks := { kN := List.replicate n true, kUun := List.replicate u true, kVun := List.replicate v true }
      have hA5 : { A4 with kVbin := [], kN := List.replicate (n + 0) true, kNSave := [], kVun := List.replicate (v + 0) true } = A5 := rfl
      rw [hA5] at h5
      have huMod5' : a5.uMod = ⟨u_raw % 4, Nat.mod_lt _ (by decide)⟩ := huMod5.trans huMod4'
      have hvMod5' : a5.vMod = ⟨v_raw % 4, Nat.mod_lt _ (by decide)⟩ := hvMod5.trans hvMod4'
      have hA5sum : A5.auxLenSum ≤ 3 * len := by
        simp only [AuxStacks.auxLenSum, A5, List.length_replicate, List.length_nil]
        omega
      have hcmp := evals_cmpUV_to_mul compP f u v 0 a5 compP.tm.initialState A5
        (emptySubStk compP) rfl rfl rfl rfl rfl
      rcases lt_trichotomy u v with huv | huv | hvu
      · obtain ⟨a6, huMod6, hvMod6, hdir6, h6⟩ := hcmp.2.1 huv
        let A6 : AuxStacks := { kN := List.replicate n true, kUunSave := List.replicate u true, kIdx := List.replicate v true }
        have hA6 : { A5 with kUun := [], kVun := [], kUunSave := List.replicate (u + 0) true, kVunSave := [], kIdx := List.replicate (v + 0) true } = A6 := rfl
        rw [hA6] at h6
        have hmul := evals_mulLoop compP f u n v a6 compP.tm.initialState A6
          (emptySubStk compP) rfl rfl rfl rfl
        let A7 : AuxStacks := { kN := List.replicate n true, kIdx := List.replicate (u * n + v) true }
        have hA7 : { A6 with kUunSave := [], kIdx := List.replicate (u * n + v) true } = A7 := rfl
        rw [hA7] at hmul
        set T := compP.time.eval (3 * len ^ 2 + 6 * len + 1)
        have hidx_lt : u * n + v < n * n := by
          have h1' : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          nlinarith only [h1', hun, hvn]
        have hT : ∀ j ≤ u * n + v, compP.time.eval (6 * n + 1 + 3 * (0 + j)) ≤ T := by
          intro j hj
          apply poly_eval_mono
          nlinarith only [hn_le, hidx_lt, hj]
        obtain ⟨a8, hans8, h8⟩ := evals_main_loop compP f n (u * n + v) 0 T hT
          { a6 with cur := false } A7 rfl rfl rfl rfl rfl
        have hcl := evals_cleanup compP f a8 compP.tm.initialState
          { A7 with kIdx := [], kL := (buildL p n (0 + (u * n + v))).reverse } rfl
        have hans_eq : a8.ans = targetFn p f (s, u_raw, v_raw) := by
          rw [hans8, hdir6, huMod6, hvMod6, huMod5', hvMod5']
          simp only [targetFn, Nat.zero_add, ↓reduceIte]
          rw [← hn_def, ← hu_def, ← hv_def, aFn_lt p hun hvn huv, aFn_false_of_not p (by omega)]
        rw [hans_eq] at hcl
        have htotal := evals_trans hparse <| evals_trans h4 <| evals_trans h5 <|
          evals_trans h6 <| evals_trans hmul <| evals_trans h8 hcl
        refine evals_mono htotal ?_
        rw [hpoly_val]
        simp only [AuxStacks.auxLenSum, A7, List.length_replicate, List.length_nil,
          List.length_reverse, buildL_length]
        have hlen2 : n * n ≤ len ^ 2 := by nlinarith only [hn_le]
        have hidx1 : u * n + v + 1 ≤ len ^ 2 := by omega
        have hmulT : (u * n + v + 1) * (T + 2 * (0 + (u * n + v)) + 2 * n + 5) ≤
            len ^ 2 * (T + 2 * len ^ 2 + 2 * len + 5) :=
          Nat.mul_le_mul hidx1 (by nlinarith only [hn_le, hlen2, hidx_lt])
        have hmulU : u * (2 * n + 3) ≤ len * (2 * len + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith only [hs_le, hn_le, huLen_le, hvLen_le, hlen2, hidx_lt, hmulT, hmulU, hun, hvn]
      · obtain ⟨a6, A6, hans6, hout6, hsum6, h6⟩ := hcmp.1 huv
        have hcl := evals_cleanup compP f a6 compP.tm.initialState A6 hout6
        have hans_eq : a6.ans = targetFn p f (s, u_raw, v_raw) := by
          rw [hans6, huMod5', hvMod5']
          simp only [targetFn]
          rw [← hn_def, ← hu_def, ← hv_def, aFn_false_of_not p (by omega), aFn_false_of_not p (by omega)]
        rw [hans_eq] at hcl
        have htotal := evals_trans hparse <| evals_trans h4 <| evals_trans h5 <| evals_trans h6 hcl
        refine evals_mono htotal ?_
        rw [hpoly_val]
        nlinarith only [hs_le, hn_le, huLen_le, hvLen_le, hun, hvn, hA5sum, hsum6]
      · obtain ⟨a6, huMod6, hvMod6, hdir6, h6⟩ := hcmp.2.2 hvu
        let A6 : AuxStacks := { kN := List.replicate n true, kUunSave := List.replicate v true, kIdx := List.replicate u true }
        have hA6 : { A5 with kUun := [], kVun := [], kUunSave := List.replicate (v + 0) true, kVunSave := [], kIdx := List.replicate (u + 0) true } = A6 := rfl
        rw [hA6] at h6
        have hmul := evals_mulLoop compP f v n u a6 compP.tm.initialState A6
          (emptySubStk compP) rfl rfl rfl rfl
        let A7 : AuxStacks := { kN := List.replicate n true, kIdx := List.replicate (v * n + u) true }
        have hA7 : { A6 with kUunSave := [], kIdx := List.replicate (v * n + u) true } = A7 := rfl
        rw [hA7] at hmul
        set T := compP.time.eval (3 * len ^ 2 + 6 * len + 1)
        have hidx_lt : v * n + u < n * n := by
          have h1' : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          nlinarith only [h1', hun, hvn]
        have hT : ∀ j ≤ v * n + u, compP.time.eval (6 * n + 1 + 3 * (0 + j)) ≤ T := by
          intro j hj
          apply poly_eval_mono
          nlinarith only [hn_le, hidx_lt, hj]
        obtain ⟨a8, hans8, h8⟩ := evals_main_loop compP f n (v * n + u) 0 T hT
          { a6 with cur := false } A7 rfl rfl rfl rfl rfl
        have hcl := evals_cleanup compP f a8 compP.tm.initialState
          { A7 with kIdx := [], kL := (buildL p n (0 + (v * n + u))).reverse } rfl
        have hans_eq : a8.ans = targetFn p f (s, u_raw, v_raw) := by
          rw [hans8, hdir6, huMod6, hvMod6, huMod5', hvMod5']
          simp only [targetFn, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
          rw [← hn_def, ← hu_def, ← hv_def, aFn_false_of_not p (by omega), aFn_lt p hvn hun hvu]
        rw [hans_eq] at hcl
        have htotal := evals_trans hparse <| evals_trans h4 <| evals_trans h5 <|
          evals_trans h6 <| evals_trans hmul <| evals_trans h8 hcl
        refine evals_mono htotal ?_
        rw [hpoly_val]
        simp only [AuxStacks.auxLenSum, A7, List.length_replicate, List.length_nil,
          List.length_reverse, buildL_length]
        have hlen2 : n * n ≤ len ^ 2 := by nlinarith only [hn_le]
        have hidx1 : v * n + u + 1 ≤ len ^ 2 := by omega
        have hmulT : (v * n + u + 1) * (T + 2 * (0 + (v * n + u)) + 2 * n + 5) ≤
            len ^ 2 * (T + 2 * len ^ 2 + 2 * len + 5) :=
          Nat.mul_le_mul hidx1 (by nlinarith only [hn_le, hlen2, hidx_lt])
        have hmulV : v * (2 * n + 3) ≤ len * (2 * len + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith only [hs_le, hn_le, huLen_le, hvLen_le, hlen2, hidx_lt, hmulT, hmulV, hun, hvn]
    · obtain ⟨a5, A5, hans5, hout5, hsum5, h5⟩ := hconvV.2 hvn
      have hcl := evals_cleanup compP f a5 compP.tm.initialState A5 hout5
      have hans_eq : a5.ans = targetFn p f (s, u_raw, v_raw) := by
        rw [hans5, huMod4', hvMod4']
        simp only [targetFn]
        rw [← hn_def, ← hu_def, ← hv_def, aFn_false_of_not p (by omega), aFn_false_of_not p (by omega)]
      rw [hans_eq] at hcl
      have htotal := evals_trans hparse <| evals_trans h4 <| evals_trans h5 hcl
      refine evals_mono htotal ?_
      rw [hpoly_val]
      nlinarith only [hs_le, hn_le, huLen_le, hvLen_le, hun, hA4sum, hsum5]
  · obtain ⟨a4, A4, hans4, hout4, hsum4, h4⟩ := hconvU.2 hun
    have hcl := evals_cleanup compP f a4 compP.tm.initialState A4 hout4
    have hans_eq : a4.ans = targetFn p f (s, u_raw, v_raw) := by
      rw [hans4, huMod3', hvMod3]
      simp only [targetFn]
      rw [← hn_def, ← hu_def, ← hv_def, aFn_false_of_not p (by omega), aFn_false_of_not p (by omega)]
    rw [hans_eq] at hcl
    have htotal := evals_trans hparse <| evals_trans h4 hcl
    refine evals_mono htotal ?_
    rw [hpoly_val]
    nlinarith only [hs_le, hn_le, huLen_le, hvLen_le, hA3sum, hsum4]

noncomputable def polyTimeWitness :
    TM2ComputableInPolyTime (bitEncode : List Bool × ℕ × ℕ → List Bool)
      (bitEncode : Bool → List Bool) (targetFn p f) where
  tm := bigTM compP f
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := polyTimeBound compP
  outputsFun x := by
    have h := Classical.choice (bigTM_outputs compP f x)
    have hinit : initList (bigTM compP f) (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
        initBigCfg compP (bitEncode x) := by
      change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1
      funext k
      rcases k with k | k
      · cases k <;> first | exact List.map_id _ | rfl
      · rfl
    have hhalt : haltList (bigTM compP f) (List.map (Equiv.refl Bool).invFun (bitEncode (targetFn p f x))) =
        haltBigCfg compP [targetFn p f x] := by
      change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
      congr 1
      funext k
      rcases k with k | k
      · cases k <;> rfl
      · rfl
    exact ⟨⟨h.steps, by
      change (flip bind (TM2.step (bigM compP f)))^[h.steps] (some (initList (bigTM compP f) _)) =
        some (haltList (bigTM compP f) _)
      rw [hinit, hhalt]
      exact h.evals_in_steps⟩, h.steps_le_m⟩

end Machine

end Erdos78H2Proof

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R1_H1_R2.H2 := by
  intro p hp
  obtain ⟨compP⟩ := hp
  refine ⟨Erdos78H2Proof.aFn p, ?_, ?_⟩
  · intro n
    refine ⟨Erdos78H2Proof.buildL p n, rfl, fun i _ => rfl, ?_⟩
    intro x y
    by_cases hxy : x < y
    · have hlt : x.val < y.val := hxy
      simp only [hxy, ↓reduceIte]
      simp [Erdos78H2Proof.aFn, x.isLt, y.isLt, hlt]
    · have hnot : ¬ (x.val < y.val) := hxy
      simp only [hxy, ↓reduceIte]
      simp [Erdos78H2Proof.aFn, hnot]
  · intro f
    exact ⟨Erdos78H2Proof.polyTimeWitness compP f⟩
