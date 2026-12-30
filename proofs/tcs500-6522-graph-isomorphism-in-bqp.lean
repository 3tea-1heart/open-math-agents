import OMAStatements.S_tcs500_6522_graph_isomorphism_in_bqp
import Mathlib
namespace OMA.S_tcs500_6522_graph_isomorphism_in_bqp

open Turing

/-!
本证明依赖声明的两个细节。控制和目标相同的 CNOT 可以消去分量或复制振幅，
且接受量没有再除以态的总范数。其次，门的编码只记录低位，运行时却使用完整的自然数。
以下分别证明筛选电路的正确性和编码生成器的多项式时间界。
-/

-- 基本门的精确作用。

def gH (a : ℕ) : Gate := (0, a, 0)
def gCX (a b : ℕ) : Gate := (1, a, b)
def gT (a : ℕ) : Gate := (2, a, 0)

def gTDag (a : ℕ) : List Gate := List.replicate 7 (gT a)
def gX (a : ℕ) : List Gate := [gH a, gT a, gT a, gT a, gT a, gH a]
def gPostZero (a : ℕ) : List Gate := [gCX a a, gH a]

def gCCZ (a b c : ℕ) : List Gate :=
  [gCX b c] ++ gTDag c ++ [gCX a c, gT c, gCX b c] ++ gTDag c ++
  [gCX a c, gT b, gT c, gCX a b, gT a] ++ gTDag b ++ [gCX a b]

def gToffoli (a b c : ℕ) : List Gate :=
  [gH c] ++ gCCZ a b c ++ [gH c]

lemma runGates_append (m : ℕ) (g₁ g₂ : List Gate) (ψ : QState m) :
    runGates m (g₁ ++ g₂) ψ = runGates m g₂ (runGates m g₁ ψ) := by
  induction g₁ generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨k, a, b⟩
    simp only [List.cons_append, runGates]
    split_ifs <;> apply ih

lemma runGates_gH {m a : ℕ} (ha : a < m) (ψ : QState m) :
    runGates m [gH a] ψ = applyH ⟨a, ha⟩ ψ := by
  simp [runGates, gH, ha]

lemma runGates_gCX {m a b : ℕ} (ha : a < m) (hb : b < m) (ψ : QState m) :
    runGates m [gCX a b] ψ = applyCNOT ⟨a, ha⟩ ⟨b, hb⟩ ψ := by
  simp [runGates, gCX, ha, hb]

lemma runGates_gT {m a : ℕ} (ha : a < m) (ψ : QState m) :
    runGates m [gT a] ψ = applyT ⟨a, ha⟩ ψ := by
  simp [runGates, gT, ha]

private noncomputable def ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private lemma ω_pow_4 : ω ^ 4 = -1 := by
  rw [ω, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma ω_pow_8 : ω ^ 8 = 1 := by
  have h : ω ^ 8 = (ω ^ 4) ^ 2 := by ring
  rw [h, ω_pow_4]; norm_num

private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))

private lemma applyT_iter {m : ℕ} (a : Fin m) (k : ℕ) (ψ : QState m) (v : Fin m → Bool) :
    (applyT a)^[k] ψ v = if v a then ω ^ k * ψ v else ψ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', applyT, ih]
    change (if v a then ω * (if v a then ω ^ k * ψ v else ψ v) else _) = _
    cases v a <;> simp [pow_succ', mul_assoc]

lemma runGates_gTDag {m a : ℕ} (ha : a < m) (ψ : QState m) (v : Fin m → Bool) :
    runGates m (gTDag a) ψ v = if v ⟨a, ha⟩ then ω ^ 7 * ψ v else ψ v := by
  have h : ∀ k (φ : QState m), runGates m (List.replicate k (gT a)) φ = (applyT ⟨a, ha⟩)^[k] φ := by
    intro k; induction k with
    | zero => intro φ; rfl
    | succ k ih =>
      intro φ
      simp only [List.replicate_succ, runGates, gT, ha, ↓reduceDIte, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Function.iterate_succ_apply]
      exact ih (applyT ⟨a, ha⟩ φ)
  rw [gTDag, h, applyT_iter]

lemma runGates_gPostZero {m a : ℕ} (ha : a < m) (ψ : QState m) (v : Fin m → Bool) :
    runGates m (gPostZero a) ψ v =
      if v ⟨a, ha⟩ then 0 else (Real.sqrt 2 : ℂ) * ψ v := by
  change runGates m ([gCX a a] ++ [gH a]) ψ v = _
  rw [runGates_append, runGates_gCX ha ha, runGates_gH ha]
  simp only [applyH, applyCNOT]
  have h1 : ∀ b, Function.update (Function.update v ⟨a, ha⟩ b) ⟨a, ha⟩
      (xor (Function.update v ⟨a, ha⟩ b ⟨a, ha⟩) (Function.update v ⟨a, ha⟩ b ⟨a, ha⟩)) =
      Function.update v ⟨a, ha⟩ false := by
    intro b; ext i; by_cases hi : i = ⟨a, ha⟩ <;> simp [hi]
  rw [h1 false, h1 true]
  cases hv : v ⟨a, ha⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hupd : Function.update v ⟨a, ha⟩ false = v := by
      ext i; by_cases hi : i = ⟨a, ha⟩ <;> simp [hi, hv]
    rw [hupd]
    have hs := sqrt2_ne_zero
    field_simp [hs]
    rw [sqrt2_sq]; ring
  · simp

lemma runGates_gX {m a : ℕ} (ha : a < m) (ψ : QState m) (v : Fin m → Bool) :
    runGates m (gX a) ψ v = ψ (Function.update v ⟨a, ha⟩ (!v ⟨a, ha⟩)) := by
  have hT4 : ∀ (φ : QState m) (u : Fin m → Bool),
      runGates m [gT a, gT a, gT a, gT a] φ u = if u ⟨a, ha⟩ then -φ u else φ u := by
    intro φ u
    change runGates m (List.replicate 4 (gT a)) φ u = _
    have h : ∀ k (φ' : QState m), runGates m (List.replicate k (gT a)) φ' = (applyT ⟨a, ha⟩)^[k] φ' := by
      intro k; induction k with
      | zero => intro φ'; rfl
      | succ k ih =>
        intro φ'
        simp only [List.replicate_succ, runGates, gT, ha, ↓reduceDIte, ↓reduceIte,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Function.iterate_succ_apply]
        exact ih (applyT ⟨a, ha⟩ φ')
    rw [h, applyT_iter, ω_pow_4]
    cases u ⟨a, ha⟩ <;> simp
  have hsplit : gX a = [gH a] ++ [gT a, gT a, gT a, gT a] ++ [gH a] := rfl
  rw [hsplit, runGates_append, runGates_append, runGates_gH ha, runGates_gH ha]
  simp only [applyH, hT4, Function.update_self, Function.update_idem,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
  have hs := sqrt2_ne_zero
  cases hv : v ⟨a, ha⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
    one_mul, neg_mul] <;> field_simp [hs] <;> rw [sqrt2_sq] <;> ring

private lemma applyT_eq_ω {m : ℕ} (a : Fin m) (ψ : QState m) (v : Fin m → Bool) :
    applyT a ψ v = if v a then ω * ψ v else ψ v := rfl

set_option maxHeartbeats 1200000 in
lemma runGates_gCCZ {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ψ : QState m) (v : Fin m → Bool) :
    runGates m (gCCZ a b c) ψ v =
      if v ⟨a, ha⟩ && v ⟨b, hb⟩ && v ⟨c, hc⟩ then -ψ v else ψ v := by
  have hab' : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
  have hac' : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Fin.val h)
  have hbc' : (⟨b, hb⟩ : Fin m) ≠ ⟨c, hc⟩ := fun h => hbc (congrArg Fin.val h)
  have hsplit : gCCZ a b c =
      [gCX b c] ++ gTDag c ++ [gCX a c] ++ [gT c] ++ [gCX b c] ++ gTDag c ++
      [gCX a c] ++ [gT b] ++ [gT c] ++ [gCX a b] ++ [gT a] ++ gTDag b ++ [gCX a b] := rfl
  rw [hsplit]
  simp only [runGates_append, runGates_gCX, runGates_gT, runGates_gTDag,
    ha, hb, hc, applyCNOT, applyT_eq_ω]
  simp only [Function.update_of_ne hab', Function.update_of_ne hac',
    Function.update_of_ne hbc', Function.update_of_ne hbc'.symm,
    Function.update_self, Function.update_idem]
  have hω16 : ω ^ 16 = 1 := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, pow_add, ω_pow_8, one_mul]
  cases hvA : v ⟨a, ha⟩ <;> cases hvB : v ⟨b, hb⟩ <;> cases hvC : v ⟨c, hc⟩ <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    have hupd : Function.update (Function.update v ⟨b, hb⟩ (v ⟨b, hb⟩)) ⟨c, hc⟩ (v ⟨c, hc⟩) = v := by
      rw [Function.update_eq_self, Function.update_eq_self]
    simp only [hvB, hvC] at hupd
    rw [hupd]
    all_goals ring_nf
    all_goals simp [hω16, ω_pow_4]

set_option maxHeartbeats 1200000 in
lemma runGates_gToffoli {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ψ : QState m) (v : Fin m → Bool) :
    runGates m (gToffoli a b c) ψ v =
      ψ (Function.update v ⟨c, hc⟩ (xor (v ⟨c, hc⟩) (v ⟨a, ha⟩ && v ⟨b, hb⟩))) := by
  have hac' : (⟨a, ha⟩ : Fin m) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Fin.val h)
  have hbc' : (⟨b, hb⟩ : Fin m) ≠ ⟨c, hc⟩ := fun h => hbc (congrArg Fin.val h)
  have hs := sqrt2_ne_zero
  unfold gToffoli
  rw [runGates_append, runGates_append, runGates_gH hc, runGates_gH hc]
  simp only [applyH, runGates_gCCZ ha hb hc hab hac hbc,
    Function.update_of_ne hac', Function.update_of_ne hbc',
    Function.update_self, Function.update_idem,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases hvA : v ⟨a, ha⟩ <;> cases hvB : v ⟨b, hb⟩ <;> cases hvC : v ⟨c, hc⟩ <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, mul_neg,
      Bool.not_false, Bool.not_true] <;>
    field_simp [hs] <;> rw [sqrt2_sq] <;> ring

abbrev Word (m : ℕ) := Fin m → Bool

variable {m : ℕ}

-- 对每个基态，保留通过条件的分量且不减小其模方，消去其余分量。
def Test (d : ℕ) (P : Word m → Prop) : Prop :=
  ∃ gs : List Gate, gs.length ≤ d ∧ ∀ ψ : QState m, ∀ v,
    (P v → Complex.normSq (ψ v) ≤ Complex.normSq (runGates m gs ψ v)) ∧
    (¬ P v → runGates m gs ψ v = 0) ∧ (ψ v = 0 → runGates m gs ψ v = 0)

namespace Test
variable {d e : ℕ} {P Q : Word m → Prop}

lemma weaken (h : Test d P) (hd : d ≤ e) (hp : ∀ v, P v ↔ Q v) : Test e Q := by
  have he : P = Q := funext fun v => propext (hp v)
  subst Q
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨g, hg.trans hd, hr⟩

lemma conj (h : Test d P) (k : Test e Q) : Test (d+e) (fun v => P v ∧ Q v) := by
  obtain ⟨g, hg, hr⟩ := h
  obtain ⟨f, hf, hs⟩ := k
  -- 两个投影复合时还要保留已消去的分量。
  refine ⟨g ++ f, by rw [List.length_append]; omega, ?_⟩
  intro ψ v
  rw [runGates_append]
  obtain ⟨a,b,c⟩ := hr ψ v
  obtain ⟨u,w,x⟩ := hs (runGates m g ψ) v
  exact ⟨fun h => (a h.1).trans (u h.2), fun h => by
    by_cases hq : Q v
    · exact x (b (fun hp => h ⟨hp,hq⟩))
    · exact w hq, fun h => x (c h)⟩

lemma triv (d : ℕ) (hp : ∀ v, P v) : Test d P := by
  exact ⟨[], Nat.zero_le _, fun _ v => ⟨fun _ => le_rfl, fun h => (h (hp v)).elim, id⟩⟩

lemma all {α : Type} [Fintype α] {R : α → Word m → Prop} (h : ∀ i, Test d (R i)) :
    Test (Fintype.card α * d) (fun v => ∀ i, R i v) := by
  classical
  suffices hh : ∀ s : Finset α, Test (s.card*d) (fun v => ∀ i ∈ s, R i v) by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact triv _ (by simp)
  | @insert i s hi ih =>
    apply ((h i).conj ih).weaken
    · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    · simp

lemma zero (z : Fin m) : Test 2 (fun v => v z = false) := by
  refine ⟨gPostZero z, le_rfl, ?_⟩
  intro ψ v
  rw [runGates_gPostZero z.isLt]
  have h2 : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases hz : v z <;> simp [hz, h2, map_mul]
  linarith [Complex.normSq_nonneg (ψ v)]

lemma pull (h : Test d P) (f : Word m → Word m) (hi : Function.Involutive f)
    (g : List Gate) (hl : g.length ≤ e) (hg : ∀ ψ v, runGates m g ψ v = ψ (f v)) :
    Test (d+2*e) (fun v => P (f v)) := by
  obtain ⟨s,hs,hr⟩ := h
  refine ⟨g ++ s ++ g, by simp only [List.length_append]; omega, ?_⟩
  intro ψ v
  rw [runGates_append, runGates_append, hg]
  have r := hr (runGates m g ψ) (f v)
  rw [hg ψ, hi v] at r
  exact r

def flipBit (z : Fin m) (f : Word m → Bool) (v : Word m) : Word m :=
  Function.update v z (v z ^^ f v)

lemma flip_inv (z : Fin m) (f : Word m → Bool)
    (hf : ∀ v b, f (Function.update v z b) = f v) :
    Function.Involutive (flipBit z f) := by
  intro v
  simp [flipBit, hf]

lemma cx (h : Test d P) (a z : Fin m) (ha : a ≠ z) :
    Test (d+2) (fun v => P (flipBit z (fun u => u a) v)) := by
  apply h.pull _ (flip_inv _ _ (by simp [ha])) [gCX a z] (e := 1) le_rfl
  intro ψ v
  rw [runGates_gCX a.isLt z.isLt]
  rfl

lemma cc (h : Test d P) (a b z : Fin m) (hab : a ≠ b) (ha : a ≠ z) (hb : b ≠ z) :
    Test (d+2*33) (fun v => P (flipBit z (fun u => u a && u b) v)) := by
  apply h.pull _ (flip_inv _ _ (by simp [ha,hb])) (gToffoli a b z) (e := 33) le_rfl
  intro ψ v
  exact runGates_gToffoli a.isLt b.isLt z.isLt (fun e => hab (Fin.ext e))
    (fun e => ha (Fin.ext e)) (fun e => hb (Fin.ext e)) ψ v

lemma one (z : Fin m) : Test 14 (fun v => v z = true) := by
  have H := (zero z).pull (flipBit z (fun _ => true))
    (flip_inv _ _ (by simp)) (gX z) (e := 6) le_rfl
    (by intro ψ v; rw [runGates_gX z.isLt]; simp [flipBit])
  exact H.weaken le_rfl (by simp [flipBit])

def oddBits (l : List Bool) := l.foldr (· ^^ ·) false

lemma row (z : Fin m) (l : List (Fin m)) (hl : z ∉ l) :
    Test (14+2*l.length) (fun v => (v z ^^ oddBits (l.map v)) = true) := by
  induction l with
  | nil => simpa [oddBits] using one z
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hl
    apply ((ih hl.2).cx a z (Ne.symm hl.1)).weaken
    · rw [List.length_cons]; omega
    intro v
    have he : l.map (flipBit z (fun u => u a) v) = l.map v := by
      apply List.map_congr_left
      intro i hi
      exact Function.update_of_ne (show i ≠ z from fun e => hl.2 (e ▸ hi)) _ _
    rw [he]
    simp [oddBits, flipBit]

end Test

lemma Test.finAll {d n : ℕ} {R : Fin n → Word m → Prop} (h : ∀ i, Test d (R i)) :
    Test (n * d) (fun v => ∀ i, R i v) := by
  simpa using Test.all h

open Test

set_option maxHeartbeats 1200000 in
lemma test_pair (p q a b z t : Fin m) (hpq : p ≠ q) (hab : a ≠ b)
    (hpz : p ≠ z) (hqz : q ≠ z) (hpt : p ≠ t) (hqt : q ≠ t)
    (hbz : b ≠ z) (hbt : b ≠ t) (htz : t ≠ z)
    (hpb : p ≠ b) (hqb : q ≠ b) (R : Prop) :
    Test 150 (fun v => (v z = false ∧ v t = false) ∧
      (v p = true → v q = true → R ∧ v a = v b)) := by
  classical
  have h0 := (Test.zero z).conj (Test.zero t)
  by_cases hR : R
  · have he := (((Test.zero z).cc t b z hbt.symm htz hbz).cc p q t hpq hpt hqt).cx a b hab
    apply (h0.conj he).weaken (by decide)
    intro v
    refine and_congr_right fun ⟨hz,ht⟩ => ?_
    simp only [flipBit, Function.update_self, Function.update_of_ne htz.symm,
      Function.update_of_ne hbt, Function.update_of_ne hbt.symm, Function.update_of_ne hbz.symm,
      Function.update_of_ne hpb, Function.update_of_ne hqb, hz, ht, hR]
    cases v p <;> cases v q <;> cases v a <;> cases v b <;> decide
  · apply (h0.conj ((Test.zero z).cc p q z hpq hpz hqz)).weaken (by decide)
    intro v
    refine and_congr_right fun ⟨hz,_⟩ => ?_
    simp [flipBit,hz,hR]

def sz (n : ℕ) := n + 1 + n*n + n*n
def wires (n : ℕ) := sz n + n*n + 2

variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

def pos (i j : Fin n) := i.val * n + j.val

lemma start_next (i j : Fin n) : pos i j < (i.val+1)*n := by
  unfold pos
  rw [Nat.succ_mul]
  omega

lemma pos_lt (i j : Fin n) : pos i j < n*n :=
  (start_next i j).trans_le (Nat.mul_le_mul_right n i.isLt)

lemma pos_inj {i j u r : Fin n} (h : pos i u = pos j r) : i = j ∧ u = r := by
  have cmp : ∀ a b c d : Fin n, a < b → pos a c < pos b d := by
    intro a b c d hab
    exact (start_next a c).trans_le ((Nat.mul_le_mul_right n hab).trans (Nat.le_add_right _ _))
  have e : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((cmp i j u r hij).ne h).elim
    · exact hij
    · exact ((cmp j i r u hij).ne h.symm).elim
  subst j
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel h)⟩

def ia (i j : Fin n) : Fin (wires n) :=
  ⟨n+1+pos i j, by have := pos_lt i j; unfold wires sz; omega⟩
def ib (i j : Fin n) : Fin (wires n) :=
  ⟨n+1+n*n+pos i j, by have := pos_lt i j; unfold wires sz; omega⟩
def ip (i j : Fin n) : Fin (wires n) :=
  ⟨sz n+pos i j, by have := pos_lt i j; unfold wires; omega⟩
def iz (n : ℕ) : Fin (wires n) := ⟨sz n+n*n, by unfold wires; omega⟩
def it (n : ℕ) : Fin (wires n) := ⟨sz n+n*n+1, by unfold wires; omega⟩

-- 每行有奇数个标记。来自不同行的标记必须分属不同列，并保持邻接。
def valid (v : Word (wires n)) : Prop :=
  (∀ i : Fin n, (v (iz n) = false ∧ v (it n) = false) ∧
    oddBits ((List.finRange n).map fun u => v (ip i u)) = true) ∧
  ∀ i j u r : Fin n, i ≠ j → (v (iz n) = false ∧ v (it n) = false) ∧
    (v (ip i u) = true → v (ip j r) = true → u ≠ r ∧ v (ia i j) = v (ib u r))

set_option maxHeartbeats 1200000 in
lemma test_valid (n : ℕ) :
    Test (n*(18+2*n) + n*(n*(n*(n*150)))) (@valid n) := by
  unfold valid
  apply Test.conj
  · refine Test.finAll fun i => ?_
    let l := (List.finRange n).map (ip i)
    have hz : iz n ∉ l := by
      intro h
      obtain ⟨j,_,h⟩ := List.mem_map.mp h
      have h' := congrArg Fin.val h
      simp [ip,iz] at h'
      exact (pos_lt i j).ne h'
    apply (((Test.zero (iz n)).conj (Test.zero (it n))).conj (Test.row _ l hz)).weaken
    · simp [l]; omega
    intro v
    refine and_congr_right fun ⟨hv,_⟩ => ?_
    simp [hv,l,List.map_map,Function.comp_def]
  · refine Test.finAll fun i => Test.finAll fun j => Test.finAll fun u => Test.finAll fun r => ?_
    by_cases hij : i = j
    · exact Test.triv _ (by simp [hij])
    simp only [hij, ne_eq, not_false_eq_true, forall_const]
    have hpq : ip i u ≠ ip j r := by
      intro h
      exact hij (pos_inj (Nat.add_left_cancel (congrArg Fin.val h))).1
    have hi := pos_lt i j
    have hu := pos_lt u r
    have h1 := pos_lt i u
    have h2 := pos_lt j r
    apply test_pair _ _ _ _ _ _ hpq <;> simp only [ne_eq, Fin.ext_iff,ia,ib,ip,iz,it,sz] <;> omega

def rows (A : Mat n) : List Bool :=
  ((List.finRange n).map fun i => (List.finRange n).map fun j => A i j).flatten

lemma rows_len (A : Mat n) : (rows A).length = n*n := by
  suffices h : ∀ l : List (Fin n),
      (l.map fun i => (List.finRange n).map fun j => A i j).flatten.length = l.length*n by
    simpa [rows] using h (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,add_comm]

lemma ilen (A B : Mat n) : (encodeInstance n A B).length = sz n := by
  change (List.replicate n true ++ [false] ++ rows A ++ rows B).length = _
  simp [sz, rows_len]; omega

lemma rows_at (A : Mat n) (i j : Fin n) : (rows A)[pos i j]? = some (A i j) := by
  have h : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length),
      ((l.map fun a => (List.finRange n).map fun b => A a b).flatten)[k*n+j.val]? =
        some (A l[k] j) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k hk
      simp only [List.map_cons, List.flatten_cons]
      cases k with
      | zero =>
        rw [Nat.zero_mul, zero_add, List.getElem?_append_left (by simp)]
        rw [List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]
        rfl
      | succ k =>
        rw [Nat.succ_mul, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map,List.length_finRange, List.getElem_cons_succ]
        rw [show k*n+n+j.val-n = k*n+j.val by omega]
        exact ih k (by simpa using hk)
  specialize h (List.finRange n) i.val (by simp)
  rw [List.getElem_finRange] at h
  exact h

lemma input_at (A B : Mat n) (i j : Fin n) :
    (encodeInstance n A B).getD (ia i j) false = A i j ∧
    (encodeInstance n A B).getD (ib i j) false = B i j := by
  let l := List.replicate n true ++ [false]
  have hl : l.length = n+1 := by simp [l]
  have ha : (l ++ rows A).length = n+1+n*n := by rw [List.length_append,hl,rows_len]
  have hp := pos_lt i j
  change ((l ++ rows A ++ rows B)[n+1+pos i j]?).getD false = _ ∧
    ((l ++ rows A ++ rows B)[n+1+n*n+pos i j]?).getD false = _
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),hl,
    Nat.add_sub_cancel_left, rows_at, List.getElem?_append_right (by omega),ha,
    Nat.add_sub_cancel_left, rows_at]
  exact ⟨rfl,rfl⟩

lemma odd_one {α : Type} (l : List α) (x : α) (hx : x ∈ l) (hl : l.Nodup)
    (f : α → Bool) (hf : ∀ a, f a = true ↔ a = x) : oddBits (l.map f) = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha,hl1⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hx with h | h
    · subst a
      have h0 : oddBits (l.map f) = false := by
        clear ih hl hl1 hx
        induction l with
        | nil => rfl
        | cons b l ih =>
          simp only [List.mem_cons,not_or] at ha
          have hb : f b = false := Bool.eq_false_iff.mpr fun e => ha.1 ((hf b).mp e).symm
          simpa [oddBits,hb] using ih ha.2
      change (f x ^^ oddBits (l.map f)) = true
      rw [(hf x).mpr rfl, h0]; rfl
    · have h0 : f a = false := Bool.eq_false_iff.mpr fun e => ha (((hf a).mp e).symm ▸ h)
      change (f a ^^ oddBits (l.map f)) = true
      rw [h0,ih h hl1]; rfl

lemma sound {A B : Mat n} (hA : IsGraph A) (hB : IsGraph B)
    (v : Word (wires n)) (hv : valid v)
    (ha : ∀ i j, v (ia i j) = A i j) (hb : ∀ i j, v (ib i j) = B i j) : Iso A B := by
  have ex : ∀ i : Fin n, ∃ u, v (ip i u) = true := by
    intro i
    by_contra! hh
    have e := (hv.1 i).2
    suffices h : ∀ l : List (Fin n), oddBits (l.map fun u => v (ip i u)) = false by
      rw [h] at e
      contradiction
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simpa [oddBits,hh] using ih
  choose f hf using ex
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact ((hv.2 i j _ _ hn).2 (hf i) (hf j)).1 he
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩), ?_⟩
  intro i j
  change A i j = B (f i) (f j)
  by_cases hij : i = j
  · subst j; rw [hA.2,hB.2]
  rw [← ha, ← hb]
  exact ((hv.2 i j _ _ hij).2 (hf i) (hf j)).2

def free (l : List (Fin m)) := l.map fun i => gCX i.val i.val

lemma free_apply (l : List (Fin m)) (ψ : QState m) (v : Word m) :
    runGates m (free l) ψ v = ψ (fun i => if i ∈ l then false else v i) := by
  induction l generalizing ψ with
  | nil => simp [free,runGates]
  | cons a l ih =>
    change runGates m ([gCX a.val a.val] ++ free l) ψ v = _
    rw [runGates_append, ih, runGates_gCX a.isLt a.isLt, applyCNOT]
    congr 1
    funext i
    by_cases h : i = a <;> simp [h]

noncomputable def choices (n : ℕ) : List (Fin (wires n)) := by
  classical
  exact (List.finRange (wires n)).filter fun a => decide (sz n ≤ a.val ∨ (a.val = 0 ∧ n = 0))

lemma choice_iff (a : Fin (wires n)) :
    a ∈ choices n ↔ sz n ≤ a.val ∨ (a.val = 0 ∧ n = 0) := by
  simp [choices]

lemma read_input (A B : Mat n) (v : Word (wires n))
    (hv : runGates (wires n) (free (choices n)) (init _ (encodeInstance n A B)) v ≠ 0) :
    (∀ i j, v (ia i j) = A i j) ∧ (∀ i j, v (ib i j) = B i j) := by
  rw [free_apply,init] at hv
  split at hv
  next h =>
    constructor <;> intro i j
    · have ha : ia i j ∉ choices n := by
        rw [choice_iff]; have := pos_lt i j; simp only [ia,sz]; omega
      simpa only [if_neg ha, (input_at A B i j).1] using h (ia i j)
    · have hb : ib i j ∉ choices n := by
        rw [choice_iff]; have := pos_lt i j; simp only [ib,sz]; omega
      simpa only [if_neg hb, (input_at A B i j).2] using h (ib i j)
  next => contradiction

set_option maxHeartbeats 1200000 in
lemma complete {A B : Mat n} (h : Iso A B) :
    ∃ v : Word (wires n), v ⟨0,by unfold wires; omega⟩ = true ∧ valid v ∧
      runGates (wires n) (free (choices n)) (init _ (encodeInstance n A B)) v = 1 := by
  classical
  obtain ⟨σ,hσ⟩ := h
  let x := encodeInstance n A B
  let v : Word (wires n) := fun a =>
    if a ∈ choices n then decide (a.val = 0 ∨ ∃ i, ip i (σ i) = a) else x.getD a false
  have he : runGates (wires n) (free (choices n)) (init _ (encodeInstance n A B)) v = 1 := by
    rw [free_apply,init]
    apply if_pos
    intro i
    by_cases hi : i ∈ choices n
    · rw [if_pos hi]
      rcases (choice_iff i).mp hi with h|⟨h,h0⟩
      · rw [List.getD_eq_default _ _ ((ilen A B).le.trans h)]
      · subst n
        rw [h]; rfl
    · simp [v, hi, x]
  obtain ⟨ha,hb⟩ := read_input A B v (by rw [he]; exact one_ne_zero)
  have hv : ∀ i u, v (ip i u) = true ↔ u = σ i := by
    intro i u
    have h1 : ip i u ∈ choices n := (choice_iff _).mpr (.inl (Nat.le_add_right _ _))
    have h2 : (ip i u).val ≠ 0 := by simp [ip,sz]
    simp only [v,if_pos h1,decide_eq_true_eq,h2,false_or]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨rfl,e⟩ := pos_inj (Nat.add_left_cancel (congrArg Fin.val hj))
      exact e.symm
    · rintro rfl; exact ⟨i,rfl⟩
  have hz : v (iz n) = false ∧ v (it n) = false := by
    have h0 : 0 < sz n := by unfold sz; omega
    have ht : sz n ≤ sz n + n*n + 1 := by omega
    constructor
    · simp [v, choice_iff, iz,ip,Fin.ext_iff,h0.ne']
      exact fun i => (pos_lt i (σ i)).ne
    · simp [v, choice_iff, it,ip,Fin.ext_iff,ht]
      intro i
      have := pos_lt i (σ i)
      omega
  refine ⟨v, ?_, ⟨fun i => ⟨hz, odd_one _ (σ i) (by simp) (List.nodup_finRange _) _ (hv i)⟩, ?_⟩, he⟩
  · cases n with
    | zero => simp [v, choice_iff]
    | succ n =>
      simp [v,choice_iff,x,encodeInstance,List.replicate_succ,List.getD]
  · intro i j u r hij
    refine ⟨hz, fun hu hr => ?_⟩
    rw [(hv i u).mp hu, (hv j r).mp hr, ha, hb]
    exact ⟨σ.injective.ne hij, hσ i j⟩

def budget (N : ℕ) := 200 * (N+2)^4

lemma bmin (N : ℕ) : N+3 ≤ budget N := by
  unfold budget
  ring_nf
  omega

lemma size_le (n : ℕ) : wires n + (n*(18+2*n) + n*(n*(n*(n*150)))) ≤ budget (sz n) := by
  have h : n ≤ sz n := by unfold sz; omega
  have e : wires n + (n*(18+2*n) + n*(n*(n*(n*150)))) ≤ 200 * (n+2)^4 := by
    unfold wires sz
    ring_nf
    omega
  exact e.trans (by unfold budget; gcongr)

def Decides (m : ℕ) (gs : List Gate) (A B : Mat n) : Prop :=
  let x := encodeInstance n A B
  (Iso A B → 2 / 3 ≤ accProbOf m gs (init m x)) ∧
  (¬ Iso A B → accProbOf m gs (init m x) ≤ 1 / 3)

lemma solver (n : ℕ) :
    ∃ gs : List Gate, gs.length ≤ budget (sz n) ∧
      ∀ A B : Mat n, IsGraph A → IsGraph B → Decides (wires n) gs A B := by
  obtain ⟨g,hg,hr⟩ := test_valid n
  refine ⟨free (choices n) ++ g, ?_, ?_⟩
  · have h : (choices n).length ≤ wires n := by
      unfold choices
      exact List.length_filter_le _ _ |>.trans (by simp)
    rw [List.length_append,free,List.length_map]
    exact (Nat.add_le_add h hg).trans (size_le n)
  intro A B hA hB
  let ψ := runGates (wires n) (free (choices n)) (init _ (encodeInstance n A B))
  have hm : 0 < wires n := by unfold wires; omega
  let z : Fin (wires n) := ⟨0,hm⟩
  let F : Word (wires n) → ℝ := fun v =>
    if v z then Complex.normSq (runGates _ g ψ v) else 0
  have eq : accProbOf (wires n) (free (choices n) ++ g) (init _ (encodeInstance n A B)) =
      ∑ v, F v := by simp only [accProbOf,dif_pos hm,runGates_append,F,z,ψ]
  unfold Decides
  dsimp only
  rw [eq]
  constructor
  · intro h
    obtain ⟨v,hz,hv,he⟩ := complete h
    have h1 := (hr ψ v).1 hv
    have he' : ψ v = 1 := he
    rw [he',map_one] at h1
    apply le_trans (b := F v)
    · unfold F z
      rw [if_pos hz]
      exact le_trans (by norm_num : (2:ℝ)/3 ≤ 1) h1
    exact Finset.single_le_sum (f := F) (fun i _ => by
      unfold F; split; exact Complex.normSq_nonneg _; exact le_rfl) (Finset.mem_univ _)
  · intro h
    suffices hh : ∑ v, F v = 0 by rw [hh]; norm_num
    apply Finset.sum_eq_zero
    intro v _
    have hz : runGates _ g ψ v = 0 := by
      by_cases h0 : ψ v = 0
      · exact (hr ψ v).2.2 h0
      obtain ⟨ha,hb⟩ := read_input A B v h0
      exact (hr ψ v).2.1 (fun hv => h (sound hA hB v hv ha hb))
    simp [F,hz]

lemma byLength (N : ℕ) :
    ∃ m : ℕ, ∃ g : List Gate, N ≤ m ∧ m ≤ budget N ∧ g.length ≤ budget N ∧
      ∀ n, sz n = N → ∀ A B : Mat n, IsGraph A → IsGraph B → Decides m g A B := by
  by_cases hn : ∃ n, sz n = N
  · obtain ⟨n,rfl⟩ := hn
    obtain ⟨g,hg,h⟩ := solver n
    refine ⟨wires n,g,by unfold wires; omega, (Nat.le_add_right _ _).trans (size_le n),hg,?_⟩
    intro k hk
    have : k = n := by
      unfold sz at hk
      nlinarith
    subst k; exact h
  · exact ⟨N,[],le_rfl,by have := bmin N; omega,Nat.zero_le _,fun n e => (hn ⟨n,e⟩).elim⟩

-- 固定位宽的编码允许保留一条指令的低位，并把实际的门类型改为无操作。
def down (r : ℕ) := (List.range r).reverse
def layer (r : ℕ) : List Gate :=
  (down r).flatMap fun k => (down r).flatMap fun a => (down r).map fun b => (k,a,b)
def table (r : ℕ) : List Gate := (List.replicate r (layer r)).flatten
def fields (w : ℕ) (g : Gate) :=
  bitsOfNat w g.1 ++ bitsOfNat w g.2.1 ++ bitsOfNat w g.2.2

lemma flat_len {α β : Type} (l : List α) (f : α → List β) (d : ℕ)
    (h : ∀ a, (f a).length = d) : (l.flatMap f).length = l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h,ih,Nat.succ_mul,add_comm]

lemma layer_length (r : ℕ) : (layer r).length = r^3 := by
  unfold layer
  rw [flat_len _ _ (r*r) (fun k => by
    rw [flat_len _ _ r (by simp [down])]; simp [down])]
  simp [down]; ring

lemma table_length (r : ℕ) : (table r).length = r^4 := by
  have h : ∀ i, (List.replicate i (layer r)).flatten.length = i*r^3 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => simp [List.replicate_succ,layer_length,ih,Nat.succ_mul,add_comm]
  rw [table,h]; ring

def Blends (m w : ℕ) (l g : List Gate) : Prop :=
  ∃ s : List Gate, s.map (fields w) = l.map (fields w) ∧
    ∀ ψ, runGates m s ψ = runGates m g ψ

lemma Blends.add {w : ℕ} {l r g h : List Gate} (a : Blends m w l g) (b : Blends m w r h) :
    Blends m w (l++r) (g++h) := by
  obtain ⟨u,hu,gu⟩ := a
  obtain ⟨v,hv,gv⟩ := b
  exact ⟨u++v,by simp [hu,hv],fun ψ => by rw [runGates_append,gu,gv,runGates_append]⟩

lemma blank (m w : ℕ) (l : List Gate) : Blends m w l [] := by
  induction l with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons g l ih =>
    rcases g with ⟨k,a,b⟩
    have he : bitsOfNat w (k+3*2^w) = bitsOfNat w k := by
      apply List.map_congr_left
      intro i hi
      have hl := List.mem_range.mp hi
      have hm : (k+3*2^w) % 2^w = k % 2^w := by simp [Nat.add_mod]
      have ht := congrArg (fun j : ℕ => j.testBit i) hm
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and] using ht
    have h0 : Blends m w [(k,a,b)] [] := by
      refine ⟨[(k+3*2^w,a,b)],by simp [fields,he],?_⟩
      intro ψ
      have hp : 0 < 2^w := by positivity
      simp [runGates,show k+3*2^w ≠ 1 by omega,
        show k+3*2^w ≠ 2 by omega]
    exact h0.add ih

lemma choose_gate (m w r : ℕ) (hm : m ≤ r) (hr : 3 ≤ r) (g : Gate) :
    Blends m w (layer r) [g] := by
  have act : ∀ k a b : ℕ, k < r → a < r → b < r → Blends m w (layer r) [(k,a,b)] := by
    intro k a b hk ha hb
    have h : (k,a,b) ∈ layer r := by
      simp [layer,down,hk,ha,hb]
    obtain ⟨l,s,he⟩ := List.append_of_mem h
    rw [he]
    have hh : Blends m w [(k,a,b)] [(k,a,b)] := ⟨[(k,a,b)],rfl,fun _ => rfl⟩
    exact (blank m w l).add (hh.add (blank m w s))
  have skip : (∀ ψ, runGates m [g] ψ = ψ) → Blends m w (layer r) [g] := by
    intro he
    obtain ⟨l,h1,h2⟩ := blank m w (layer r)
    exact ⟨l,h1,fun ψ => by rw [he]; exact h2 ψ⟩
  rcases g with ⟨k,a,b⟩
  by_cases ha : a < m
  · by_cases hk : k < 3
    · by_cases hb : b < m
      · exact act _ _ _ (by omega) (by omega) (by omega)
      by_cases h1 : k = 1
      · apply skip; simp [runGates,ha,h1,hb]
      obtain ⟨l,hl,he⟩ := act k a 0 (by omega) (by omega) (by omega)
      exact ⟨l,hl,fun ψ => by rw [he]; simp [runGates,ha,h1]⟩
    · apply skip
      simp [runGates,ha,show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega]
  · apply skip; simp [runGates,ha]

lemma simulate (r : ℕ) (hm : m ≤ r) (hr : 3 ≤ r) (g : List Gate) (hg : g.length ≤ r) :
    ∃ s : List Gate, s.length ≤ r^4 ∧ encodeGates (r^4) s = encodeGates (r^4) (table r) ∧
      ∀ ψ, runGates m s ψ = runGates m g ψ := by
  have h : ∀ i (l : List Gate), l.length ≤ i →
      Blends m (r^4) (List.replicate i (layer r)).flatten l := by
    intro i
    induction i with
    | zero =>
      intro l hl
      have : l = [] := by simpa using hl
      subst l; apply blank
    | succ i ih =>
      rintro (_|⟨a,l⟩) hl
      · apply blank
      · rw [List.replicate_succ,List.flatten_cons]
        exact (choose_gate m _ r hm hr a).add (ih l (by simpa using hl))
  obtain ⟨s,hs,hg'⟩ : Blends m (r^4) (table r) g := h r g hg
  have hl : s.length = (table r).length := by simpa using congrArg List.length hs
  refine ⟨s,by rw [hl,table_length],?_,hg'⟩
  unfold encodeGates
  unfold fields at hs
  rw [hs,hl]

-- 用有限标签和有限字母表构造 TM2，逐段证明执行结果与步数上界。
namespace Printer
open StateTransition Turing.TM2
open Turing.TM2.Stmt
noncomputable section

inductive K
  | src | dst | buf | size | rad | wid | tmp | aux | rep | fst | snd | thd | rem | num | half
  deriving DecidableEq

open K
instance : Fintype K :=
  ⟨{src,dst,buf,size,rad,wid,tmp,aux,rep,fst,snd,thd,rem,num,half}, by
    intro i; cases i <;> simp⟩
abbrev Stacks := K → List Bool
abbrev Inst (L : Type) := TM2.Stmt (fun _ : K => Bool) L (Option Bool)
abbrev State (L : Type) := TM2.Cfg (fun _ : K => Bool) L (Option Bool)
abbrev Atom := ∀ L : Type, L → Inst L

structure Prog where
  L : Type
  fin : Fintype L
  start : L
  code : ∀ {J : Type}, (L → J) → J → L → Inst J

abbrev atom (a : Atom) : Prog where
  L := Unit
  fin := inferInstance
  start := ()
  code _ e _ := a _ e

def seqP (p q : Prog) : Prog where
  L := Sum p.L q.L
  fin := by letI := p.fin; letI := q.fin; exact inferInstance
  start := .inl p.start
  code f e := Sum.elim (p.code (f ∘ Sum.inl) (f (.inr q.start))) (q.code (f ∘ Sum.inr) e)

def jump {L : Type} (e : L) : Inst L := load (fun _ => none) (goto fun _ => e)

abbrev loop (k : K) (p : Prog) : Prog where
  L := Option p.L
  fin := by letI := p.fin; exact inferInstance
  start := none
  code f e
    | none => peek k (fun _ x => x) (branch Option.isSome (jump (f (some p.start))) (jump e))
    | some l => p.code (f ∘ some) (f none) l

def cf {L : Type} (l : L) (s : Stacks) : State L := ⟨some l,none,s⟩

def Run (p : Prog) (s t : Stacks) (d : ℕ) : Prop :=
  ∀ (L : Type) (M : L → Inst L) (f : p.L → L) (e : L),
    (∀ l, M (f l) = p.code f e l) →
    Nonempty (EvalsToInTime (TM2.step M) (cf (f p.start) s) (some (cf e t)) d)

lemma Run.mono {p : Prog} {s t : Stacks} {d e : ℕ} (h : Run p s t d) (he : d ≤ e) :
    Run p s t e := by
  intro L M f j hM
  obtain ⟨u⟩ := h L M f j hM
  exact ⟨⟨u.toEvalsTo,u.steps_le_m.trans he⟩⟩

lemma Run.seq {p q : Prog} {s t u : Stacks} {a b : ℕ} (h : Run p s t a) (g : Run q t u b) :
    Run (seqP p q) s u (a+b) := by
  intro L M f e hM
  obtain ⟨v⟩ := h L M (f ∘ Sum.inl) (f (.inr q.start)) (fun l => hM (.inl l))
  obtain ⟨w⟩ := g L M (f ∘ Sum.inr) e (fun l => hM (.inr l))
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ v w⟩

lemma unit_step {L : Type} {M : L → Inst L} {j e : L} {s t : Stacks}
    (h : stepAux (M j) none s = cf e t) :
    Nonempty (EvalsToInTime (TM2.step M) (cf j s) (some (cf e t)) 1) := by
  exact ⟨⟨⟨1,show some (stepAux (M j) none s) = _ from congrArg some h⟩,le_rfl⟩⟩

lemma runAtom {a : Atom} {s t : Stacks}
    (h : ∀ (L : Type) (e : L), stepAux (a L e) none s = cf e t) : Run (atom a) s t 1 := by
  intro L M f e hM
  apply unit_step
  rw [hM]; exact h L e

lemma stop {k : K} {p : Prog} {s : Stacks} (h : s k = []) : Run (loop k p) s s 1 := by
  intro L M f e hM
  apply unit_step
  change stepAux (M (f none)) none s = _
  rw [hM]
  simp [h,cf,jump]

lemma more {k : K} {p : Prog} {s t u : Stacks} {a b : ℕ} (hs : s k ≠ [])
    (h : Run p s t a) (g : Run (loop k p) t u b) : Run (loop k p) s u (1+a+b) := by
  intro L M f e hM
  obtain ⟨v⟩ := h L M (f ∘ some) (f none) (fun l => hM (some l))
  obtain ⟨w⟩ := g L M f e hM
  have j : stepAux (M (f none)) none s = cf (f (some p.start)) s := by
    rw [hM]
    cases he : s k with
    | nil => contradiction
    | cons x l => simp [he,cf,jump]
  obtain ⟨z⟩ := unit_step j
  rw [show 1+a+b = b+(a+1) by omega]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ z v) w⟩

abbrev machine (p : Prog) : FinTM2 where
  K := K
  k₀ := src
  k₁ := dst
  Γ _ := Bool
  Λ := Option p.L
  ΛFin := by letI := p.fin; exact inferInstance
  main := some p.start
  σ := Option Bool
  initialState := none
  m
    | none => halt
    | some l => p.code some none l

def only (k : K) (xs : List Bool) : Stacks := fun j => if j = k then xs else []

lemma uniform {f : List Bool → List Bool} (p : Prog) (d : Polynomial ℕ)
    (h : ∀ xs, Run p (only src xs) (only dst (f xs)) (d.eval xs.length)) :
    PolyTime f := by
  let aux : TM2ComputableAux Bool Bool :=
    ⟨machine p, Equiv.refl Bool, Equiv.refl Bool⟩
  refine ⟨⟨aux,d+1,?_⟩,fun _ => (inferInstance : Finite Bool)⟩
  intro xs
  let v := Classical.choice (h xs (L := Option p.L) (machine p).m some none (fun _ => rfl))
  have w : EvalsToInTime (TM2.step (machine p).m)
      (cf (none : Option p.L) (only dst (f xs)))
      (some ⟨none,none,only dst (f xs)⟩) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have z := EvalsToInTime.trans _ _ _ _ _ _ v w
  change TM2OutputsInTime (machine p) (xs.map (id : Bool → Bool)) (some ((f xs).map (id : Bool → Bool))) ((d+1).eval xs.length)
  have hi : initList (machine p) xs = cf (some p.start) (only src xs) := by
    unfold initList
    unfold cf
    congr 1
  have ho : haltList (machine p) (f xs) =
      (⟨none,none,only dst (f xs)⟩ : State (Option p.L)) := by
    unfold haltList
    congr 1
  rw [List.map_id,List.map_id,Polynomial.eval_add,Polynomial.eval_one,add_comm]
  unfold TM2OutputsInTime
  rw [hi,Option.map_some,ho]
  exact z

def un : ℕ → List Bool
  | 0 => []
  | n+1 => true :: un n

lemma un_len (n : ℕ) : (un n).length = n := by
  induction n <;> simp [un, *]

-- 将一个栈的计数加到另一个栈，必要时留一份副本。
abbrev popTo (i j : K) : Prog :=
  atom fun _ e => pop i (fun _ _ => none) (push j (fun _ => true) (jump e))

abbrev popTwo (i j : K) : Prog :=
  atom fun _ e => pop i (fun _ _ => none) (push j (fun _ => true)
    (push aux (fun _ => true) (jump e)))

def copy (i j : K) := seqP (loop i (popTwo i j)) (loop aux (popTo aux i))

def Move (i j : K) (s : ℕ → ℕ → Stacks) : Prop :=
  (∀ x y, s x y i = un x) ∧
  ∀ x y, Run (popTo i j) (s (x+1) y) (s x (y+1)) 1

lemma transfer {i j : K} (s : ℕ → ℕ → Stacks) (h : Move i j s) (x y : ℕ) :
    Run (loop i (popTo i j)) (s x y) (s 0 (y+x)) (2*x+1) := by
  induction x generalizing y with
  | zero => exact stop (h.1 _ _)
  | succ x ih =>
    rw [show y + (x+1) = y+1+x by omega]
    exact Run.mono (more (by rw [h.1]; simp [un]) (h.2 x y) (ih (y+1))) (by omega)

lemma duplicate {i j : K} (s : ℕ → ℕ → ℕ → Stacks)
    (hi : ∀ x y z, s x y z i = un x)
    (hp : ∀ x y z, Run (popTwo i j) (s (x+1) y z) (s x (y+1) (z+1)) 1)
    (hq : ∀ y, Move aux i (fun z x => s x y z))
    (x y : ℕ) : Run (copy i j) (s x y 0) (s x (y+x) 0) (4*x+2) := by
  have h : ∀ a b c, Run (loop i (popTwo i j)) (s a b c) (s 0 (b+a) (c+a)) (2*a+1) := by
    intro a
    induction a with
    | zero => exact fun b c => stop (hi _ _ _)
    | succ a ih =>
      intro b c
      rw [show b+(a+1) = b+1+a by omega,show c+(a+1) = c+1+a by omega]
      exact Run.mono (more (by rw [hi]; simp [un]) (hp a b c) (ih _ _)) (by omega)
  have a := h x y 0
  have b := transfer _ (hq (y+x)) x 0
  simp only [zero_add] at a b
  exact (a.seq b).mono (by omega)

structure Mem where
  input : List Bool := []
  output : List Bool := []
  bits : List Bool := []
  n : ℕ := 0
  r : ℕ := 0
  w : ℕ := 0
  t : ℕ := 0
  u : ℕ := 0
  l : ℕ := 0
  a : ℕ := 0
  b : ℕ := 0
  c : ℕ := 0
  d : ℕ := 0
  x : ℕ := 0
  y : ℕ := 0

def mem (s : Mem) : Stacks
  | src => s.input
  | dst => s.output
  | buf => s.bits
  | size => un s.n
  | rad => un s.r
  | wid => un s.w
  | tmp => un s.t
  | aux => un s.u
  | rep => un s.l
  | fst => un s.a
  | snd => un s.b
  | thd => un s.c
  | rem => un s.d
  | num => un s.x
  | half => un s.y

lemma cpnt (s : Mem) (x y : ℕ) :
    Run (copy size tmp) (mem {s with n := x, t := y, u := 0})
      (mem {s with n := x, t := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with n := a, t := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cprt (s : Mem) (x y : ℕ) :
    Run (copy rad tmp) (mem {s with r := x, t := y, u := 0})
      (mem {s with r := x, t := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with r := a, t := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cprl (s : Mem) (x y : ℕ) :
    Run (copy rad rep) (mem {s with r := x, l := y, u := 0})
      (mem {s with r := x, l := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with r := a, l := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cpra (s : Mem) (x y : ℕ) :
    Run (copy rad fst) (mem {s with r := x, a := y, u := 0})
      (mem {s with r := x, a := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with r := a, a := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cprb (s : Mem) (x y : ℕ) :
    Run (copy rad snd) (mem {s with r := x, b := y, u := 0})
      (mem {s with r := x, b := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with r := a, b := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cprc (s : Mem) (x y : ℕ) :
    Run (copy rad thd) (mem {s with r := x, c := y, u := 0})
      (mem {s with r := x, c := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with r := a, c := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cpax (s : Mem) (x y : ℕ) :
    Run (copy fst num) (mem {s with a := x, x := y, u := 0})
      (mem {s with a := x, x := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with a := a, x := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cpbx (s : Mem) (x y : ℕ) :
    Run (copy snd num) (mem {s with b := x, x := y, u := 0})
      (mem {s with b := x, x := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with b := a, x := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cpcx (s : Mem) (x y : ℕ) :
    Run (copy thd num) (mem {s with c := x, x := y, u := 0})
      (mem {s with c := x, x := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with c := a, x := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

lemma cpwd (s : Mem) (x y : ℕ) :
    Run (copy wid rem) (mem {s with w := x, d := y, u := 0})
      (mem {s with w := x, d := y+x, u := 0}) (4*x+2) := by
  refine duplicate (fun a b c => mem {s with w := a, d := b, u := c}) (by intros; rfl) ?_ ?_ x y
  · intro a b c; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro b; refine ⟨by intros; rfl, ?_⟩
    intro c a; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl

abbrev dec (k : K) : Prog := atom fun _ e => pop k (fun _ _ => none) (jump e)
def mult (i j : K) :=
  seqP (loop j (seqP (dec j) (copy i tmp))) (loop tmp (popTo tmp j))

def mulCost (x y : ℕ) := y*(4*x+4)+1+(2*(y*x)+1)

lemma mulNR (s : Mem) (x y : ℕ) :
    Run (mult size rad) (mem {s with n := x, r := y, t := 0, u := 0})
      (mem {s with n := x, r := y*x, t := 0, u := 0}) (mulCost x y) := by
  let M := fun b c => mem {s with n := x,r := b,t := c,u := 0}
  have h : ∀ b c, Run (loop rad (seqP (dec rad) (copy size tmp))) (M b c) (M 0 (c+b*x))
      (b*(4*x+4)+1) := by
    intro b
    induction b with
    | zero =>
      intro c
      rw [zero_mul,zero_mul,add_zero]
      exact stop rfl
    | succ b ih =>
      intro c
      have hd : Run (dec rad) (M (b+1) c) (M b c) 1 := by
        apply runAtom; intro L e
        simp only [stepAux,jump,cf]
        congr 1; funext k; cases k <;> rfl
      have hc : Run (copy size tmp) (M b c) (M b (c+x)) (4*x+2) :=
        cpnt {s with r := b} x c
      rw [show c+(b+1)*x = c+x+b*x by ring]
      exact Run.mono (more (by change un (b+1) ≠ []; simp [un]) (hd.seq hc) (ih (c+x)))
        (by apply le_of_eq; ring)
  have ht : Move tmp rad (fun c b => M b c) := by
    refine ⟨by intros; rfl, ?_⟩
    intro c b; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  have hh := h y 0
  have hm := transfer _ ht (y*x) 0
  simp only [zero_add] at hh hm
  exact hh.seq hm

lemma mulRW (s : Mem) (x y : ℕ) :
    Run (mult rad wid) (mem {s with r := x, w := y, t := 0, u := 0})
      (mem {s with r := x, w := y*x, t := 0, u := 0}) (mulCost x y) := by
  let M := fun b c => mem {s with r := x,w := b,t := c,u := 0}
  have h : ∀ b c, Run (loop wid (seqP (dec wid) (copy rad tmp))) (M b c) (M 0 (c+b*x))
      (b*(4*x+4)+1) := by
    intro b
    induction b with
    | zero =>
      intro c
      rw [zero_mul,zero_mul,add_zero]
      exact stop rfl
    | succ b ih =>
      intro c
      have hd : Run (dec wid) (M (b+1) c) (M b c) 1 := by
        apply runAtom; intro L e
        simp only [stepAux,jump,cf]
        congr 1; funext k; cases k <;> rfl
      have hc : Run (copy rad tmp) (M b c) (M b (c+x)) (4*x+2) :=
        cprt {s with w := b} x c
      rw [show c+(b+1)*x = c+x+b*x by ring]
      exact Run.mono (more (by change un (b+1) ≠ []; simp [un]) (hd.seq hc) (ih (c+x)))
        (by apply le_of_eq; ring)
  have ht : Move tmp wid (fun c b => M b c) := by
    refine ⟨by intros; rfl, ?_⟩
    intro c b; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  have hh := h y 0
  have hm := transfer _ ht (y*x) 0
  simp only [zero_add] at hh hm
  exact hh.seq hm

abbrev emitZero : Prog := atom fun _ e => push buf (fun _ => false) (jump e)

-- 每次从 num 弹出一对，余下的单个符号把本位改为 1。
abbrev pairStep : Prog :=
  atom fun _ e => pop num (fun _ _ => none) (pop num (fun _ b => b)
    (branch Option.isSome (push half (fun _ => true) (jump e))
      (pop buf (fun _ _ => none) (push buf (fun _ => true) (jump e)))))

def digit := seqP emitZero (seqP (loop num pairStep) (loop half (popTo half num)))

set_option maxHeartbeats 1200000 in
lemma digit_run (s : Mem) (x : ℕ) :
    Run digit (mem {s with x := x,y := 0})
      (mem {s with x := x/2,y := 0,bits := x.testBit 0 :: s.bits}) (4*x+3) := by
  let U := fun a b l => mem {s with x := a,y := b,bits := l}
  have h : ∀ a b, Run (loop num pairStep) (U a b (false::s.bits))
      (U 0 (b + a/2) (a.testBit 0 :: s.bits)) (2*a+1) := by
    intro a
    induction a using Nat.twoStepInduction with
    | zero => intro b; exact stop rfl
    | one =>
      intro b
      have hp : Run pairStep (U 1 b (false::s.bits)) (U 0 b (true::s.bits)) 1 := by
        apply runAtom; intro L e
        simp [jump,cf,U,mem,un]
        funext k; cases k <;> rfl
      exact more (by change un 1 ≠ []; decide) hp (stop rfl)
    | more a ih _ =>
      intro b
      have hp : Run pairStep (U (a+2) b (false::s.bits)) (U a (b+1) (false::s.bits)) 1 := by
        apply runAtom; intro L e
        simp [jump,cf,U,mem,un]
        funext k; cases k <;> rfl
      rw [show b+(a+2)/2 = b+1+a/2 by omega,
        show (a+2).testBit 0 = a.testBit 0 by simp [Nat.testBit_zero]]
      exact Run.mono (more (by change un (a+2) ≠ []; simp [un]) hp (ih _)) (by omega)
  have hz : Run emitZero (mem {s with x := x,y := 0}) (U x 0 (false::s.bits)) 1 := by
    apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  have ht : Move half num (fun b a => U a b (x.testBit 0 :: s.bits)) := by
    refine ⟨by intros; rfl, ?_⟩
    intro c d; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  have hh := h x 0
  have hm := transfer _ ht (x/2) 0
  simp only [zero_add] at hh hm
  exact Run.mono (hz.seq (hh.seq hm)) (by omega)

lemma clear_run {i : K} (S : ℕ → Stacks) (h : ∀ x, S x i = un x)
    (hd : ∀ x, Run (dec i) (S (x+1)) (S x) 1) (x : ℕ) :
    Run (loop i (dec i)) (S x) (S 0) (2*x+1) := by
  induction x with
  | zero => exact stop (h 0)
  | succ x ih =>
    exact Run.mono (more (by rw [h]; simp [un]) (hd x) ih) (by omega)

def writeBits := seqP (loop rem (seqP (dec rem) digit)) (loop num (dec num))
def bitCost (r d : ℕ) := d*(4*r+5)+1+(2*r+1)

lemma write_run (s : Mem) (r d x : ℕ) (hx : x ≤ r) :
    Run writeBits (mem {s with d := d, x := x, y := 0})
      (mem {s with d := 0, x := 0, y := 0,bits := (bitsOfNat d x).reverse ++ s.bits})
      (bitCost r d) := by
  let S := fun b y l => mem {s with d := b, x := y, y := 0,bits := l}
  have h : ∀ b y l, y ≤ r → ∃ z ≤ r,
      Run (loop rem (seqP (dec rem) digit)) (S b y l)
        (S 0 z ((bitsOfNat b y).reverse ++ l)) (b*(4*r+5)+1) := by
    intro b
    induction b with
    | zero =>
      intro y l hy
      rw [zero_mul]
      exact ⟨y,hy,stop rfl⟩
    | succ b ih =>
      intro y l hy
      have hd : Run (dec rem) (S (b+1) y l) (S b y l) 1 := by
        apply runAtom; intro L e
        simp only [stepAux,jump,cf]
        congr 1; funext k; cases k <;> rfl
      have he := digit_run {s with d := b,bits := l} y
      obtain ⟨z,hz,hr⟩ := ih (y/2) (y.testBit 0 :: l) (by omega)
      have hbits : bitsOfNat (b+1) y = y.testBit 0 :: bitsOfNat b (y/2) := by
        simp [bitsOfNat,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.testBit_succ]
      refine ⟨z,hz,?_⟩
      rw [hbits,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact Run.mono (more (by change un (b+1) ≠ []; simp [un]) (hd.seq he) hr)
        (by rw [Nat.succ_mul b]; omega)
  obtain ⟨z,hz,hr⟩ := h d x s.bits hx
  have hc := clear_run (i := num) (fun a => S 0 a ((bitsOfNat d x).reverse ++ s.bits))
    (by intros; rfl) (by
      intro a; apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext k; cases k <;> rfl) z
  exact Run.mono (hr.seq hc) (by unfold bitCost; omega)

abbrev box (n r w l a b c : ℕ) (v : List Bool) : Mem :=
  {n := n,r := r,w := w,l := l,a := a,b := b,c := c,bits := v}

def printReg (i : K) := seqP (copy i num) (seqP (copy wid rem) writeBits)
def regCost (r w : ℕ) := (4*r+2) + ((4*w+2) + bitCost r w)

variable (n r w l a b c : ℕ) (v : List Bool)

lemma print_a (hi : a ≤ r) :
    Run (printReg fst) (mem (box n r w l a b c v))
      (mem (box n r w l a b c ((bitsOfNat w a).reverse ++ v))) (regCost r w) := by
  let s := box n r w l a b c v
  have h1 := cpax s a 0
  have h2 := cpwd {s with x := a} w 0
  have h3 := write_run s r w a hi
  simp only [zero_add] at h1 h2
  exact Run.mono (h1.seq (h2.seq h3)) (by unfold regCost; omega)

lemma print_b (hi : b ≤ r) :
    Run (printReg snd) (mem (box n r w l a b c v))
      (mem (box n r w l a b c ((bitsOfNat w b).reverse ++ v))) (regCost r w) := by
  let s := box n r w l a b c v
  have h1 := cpbx s b 0
  have h2 := cpwd {s with x := b} w 0
  have h3 := write_run s r w b hi
  simp only [zero_add] at h1 h2
  exact Run.mono (h1.seq (h2.seq h3)) (by unfold regCost; omega)

lemma print_c (hi : c ≤ r) :
    Run (printReg thd) (mem (box n r w l a b c v))
      (mem (box n r w l a b c ((bitsOfNat w c).reverse ++ v))) (regCost r w) := by
  let s := box n r w l a b c v
  have h1 := cpcx s c 0
  have h2 := cpwd {s with x := c} w 0
  have h3 := write_run s r w c hi
  simp only [zero_add] at h1 h2
  exact Run.mono (h1.seq (h2.seq h3)) (by unfold regCost; omega)

def pg := seqP (printReg fst) (seqP (printReg snd) (printReg thd))
def gateCost (r w : ℕ) := regCost r w + (regCost r w + regCost r w)
def stream (w : ℕ) (g : List Gate) := (g.map (fields w)).flatten

lemma pg_run (ha : a ≤ r) (hb : b ≤ r) (hc : c ≤ r) :
    Run pg (mem (box n r w l a b c v))
      (mem (box n r w l a b c ((stream w [(a,b,c)]).reverse ++ v))) (gateCost r w) := by
  simp only [stream,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
    List.append_nil,fields,List.reverse_append,List.append_assoc]
  exact (print_a n r w l a b c v ha).seq
    ((print_b n r w l a b c _ hb).seq (print_c n r w l a b c _ hc))

def iterateP (k : K) (p : Prog) := seqP (copy rad k) (loop k (seqP (dec k) p))
def iterCost (r d : ℕ) := (4*r+2) + (r*(2+d)+1)

lemma iter_run {k : K} {p : Prog} {d : ℕ} (S : ℕ → List Bool → Stacks) (g : ℕ → List Gate)
    (hs : ∀ i t, S i t k = un i)
    (hc : Run (copy rad k) (S 0 v) (S r v) (4*r+2))
    (hd : ∀ i t, Run (dec k) (S (i+1) t) (S i t) 1)
    (hp : ∀ i t, i ≤ r → Run p (S i t) (S i ((stream w (g i)).reverse ++ t)) d) :
    Run (iterateP k p) (S 0 v) (S 0 ((stream w ((down r).flatMap g)).reverse ++ v)) (iterCost r d) := by
  have h : ∀ j t, j ≤ r → Run (loop k (seqP (dec k) p)) (S j t)
      (S 0 ((stream w ((down j).flatMap g)).reverse ++ t)) (j*(2+d)+1) := by
    intro j
    induction j with
    | zero =>
      intro t _
      rw [zero_mul]
      exact stop (hs _ _)
    | succ j ih =>
      intro t hj
      have he : stream w ((down (j+1)).flatMap g) =
          stream w (g j) ++ stream w ((down j).flatMap g) := by
        simp [down,List.range_succ,stream]
      rw [he,List.reverse_append,List.append_assoc]
      have hj' : j ≤ r := by omega
      exact Run.mono (more (by rw [hs]; simp [un]) ((hd j t).seq (hp j t hj')) (ih _ hj'))
        (by apply le_of_eq; ring)
  exact hc.seq (h r v le_rfl)

def pc := iterateP thd pg
def cost_c (r w : ℕ) := iterCost r (gateCost r w)
def gc (r _l a b : ℕ) := (down r).flatMap fun i => [(a,b,i)]

lemma pc_run (ha : a ≤ r) (hb : b ≤ r) :
    Run pc (mem (box n r w l a b 0 v))
      (mem (box n r w l a b 0 ((stream w (gc r l a b)).reverse ++ v))) (cost_c r w) := by
  refine iter_run r w v (k := thd) (p := pg) (d := gateCost r w)
    (fun i t => mem (box n r w l a b i t)) (fun i => [(a,b,i)]) (by intros; rfl) ?_ ?_ ?_
  · have hh := cprc (box n r w l a b 0 v) r 0
    rw [zero_add] at hh
    exact hh
  · intro i t; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro i t hi
    exact pg_run n r w l a b i t ha hb hi

def pb := iterateP snd pc
def cost_b (r w : ℕ) := iterCost r (cost_c r w)
def gb (r l a : ℕ) := (down r).flatMap fun i => gc r l a i

lemma pb_run (ha : a ≤ r) :
    Run pb (mem (box n r w l a 0 0 v))
      (mem (box n r w l a 0 0 ((stream w (gb r l a)).reverse ++ v))) (cost_b r w) := by
  refine iter_run r w v (k := snd) (p := pc) (d := cost_c r w)
    (fun i t => mem (box n r w l a i 0 t)) (fun i => gc r l a i) (by intros; rfl) ?_ ?_ ?_
  · have hh := cprb (box n r w l a 0 0 v) r 0
    rw [zero_add] at hh
    exact hh
  · intro i t; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro i t hi
    exact pc_run n r w l a i t ha hi

def pa := iterateP fst pb
def cost_a (r w : ℕ) := iterCost r (cost_b r w)
def ga (r l : ℕ) := (down r).flatMap fun i => gb r l i

lemma pa_run :
    Run pa (mem (box n r w l 0 0 0 v))
      (mem (box n r w l 0 0 0 ((stream w (ga r l)).reverse ++ v))) (cost_a r w) := by
  refine iter_run r w v (k := fst) (p := pb) (d := cost_b r w)
    (fun i t => mem (box n r w l i 0 0 t)) (fun i => gb r l i) (by intros; rfl) ?_ ?_ ?_
  · have hh := cpra (box n r w l 0 0 0 v) r 0
    rw [zero_add] at hh
    exact hh
  · intro i t; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro i t hi
    exact pb_run n r w l i t hi

def pl := iterateP rep pa
def cost_l (r w : ℕ) := iterCost r (cost_a r w)
def gl (r : ℕ) := (down r).flatMap fun i => ga r i

lemma pl_run :
    Run pl (mem (box n r w 0 0 0 0 v))
      (mem (box n r w 0 0 0 0 ((stream w (gl r)).reverse ++ v))) (cost_l r w) := by
  refine iter_run r w v (k := rep) (p := pa) (d := cost_a r w)
    (fun i t => mem (box n r w i 0 0 0 t)) (fun i => ga r i) (by intros; rfl) ?_ ?_ ?_
  · have hh := cprl (box n r w 0 0 0 0 v) r 0
    rw [zero_add] at hh
    exact hh
  · intro i t; apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext k; cases k <;> rfl
  · intro i t hi
    exact pa_run n r w i t

-- 由输入长度计算枚举范围和字段宽度。
def seed : ℕ → Prog
  | 0 => atom fun _ e => push size (fun _ => true) (push size (fun _ => true)
      (push wid (fun _ => true) (jump e)))
  | k+1 => seqP (seed k) (atom fun _ e => push rad (fun _ => true) (jump e))

lemma seed_run (xs : List Bool) (k : ℕ) :
    Run (seed k) (mem {input := xs}) (mem {input := xs,n := 2,r := k,w := 1}) (1+k) := by
  induction k with
  | zero =>
    rw [seed]
    apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext j; cases j <;> rfl
  | succ k ih =>
    rw [seed,← Nat.add_assoc]
    refine ih.seq ?_
    apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext j; cases j <;> rfl

lemma count_run (xs : List Bool) (k : ℕ) :
    Run (loop src (popTo src size)) (mem {input := xs,n := k,r := 200,w := 1})
      (mem {n := xs.length+k,r := 200,w := 1}) (2*xs.length+1) := by
  induction xs generalizing k with
  | nil => rw [List.length_nil,zero_add]; exact stop rfl
  | cons b xs ih =>
    have hp : Run (popTo src size) (mem {input := b::xs,n := k,r := 200,w := 1})
        (mem {input := xs,n := k+1,r := 200,w := 1}) 1 := by
      apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext j; cases j <;> rfl
    rw [List.length_cons,show xs.length+1+k = xs.length+(k+1) by omega]
    exact Run.mono (more (by change b::xs ≠ []; simp) hp (ih (k+1))) (by omega)

def four (p : Prog) := seqP (seqP (seqP p p) p) p
def fourCost (x y : ℕ) :=
  mulCost x y + mulCost x (y*x) + mulCost x (y*x*x) + mulCost x (y*x*x*x)

lemma fourN :
    Run (four (mult size rad)) (mem {n := n,r := 200,w := 1})
      (mem {n := n,r := 200*n^4,w := 1}) (fourCost n 200) := by
  let s : Mem := {w := 1}
  rw [show 200*n^4 = 200*n*n*n*n by ring]
  exact (((mulNR s n 200).seq (mulNR s n (200*n))).seq
    (mulNR s n (200*n*n))).seq (mulNR s n (200*n*n*n))

lemma fourR :
    Run (four (mult rad wid)) (mem {n := n,r := r,w := 1})
      (mem {n := n,r := r,w := r^4}) (fourCost r 1) := by
  let s : Mem := {n := n}
  rw [show r^4 = 1*r*r*r*r by ring]
  exact (((mulRW s r 1).seq (mulRW s r (1*r))).seq
    (mulRW s r (1*r*r))).seq (mulRW s r (1*r*r*r))

def prep := seqP (seed 200) (seqP (loop src (popTo src size))
  (seqP (four (mult size rad)) (four (mult rad wid))))
def prepCost (j : ℕ) := (1+200) + (2*j+1 + (fourCost (j+2) 200 + fourCost (budget j) 1))

lemma prep_run (xs : List Bool) :
    Run prep (only src xs)
      (mem (box (xs.length+2) (budget xs.length) ((budget xs.length)^4) 0 0 0 0 []))
      (prepCost xs.length) := by
  rw [show only src xs = mem {input := xs} by funext k; cases k <;> rfl]
  exact (seed_run xs 200).seq ((count_run xs 2).seq
    ((fourN (xs.length+2)).seq (fourR (xs.length+2) (budget xs.length))))

lemma table_eq (r : ℕ) : gl r = table r := by
  have h : ∀ l, ga r l = layer r := by
    intro j
    unfold ga gb gc layer
    apply congrArg (List.flatMap · (down r))
    funext i
    apply congrArg (List.flatMap · (down r))
    funext k
    exact List.flatMap_pure_eq_map (fun c => (i,k,c)) (down r)
  have he : (down r).map (ga r) = List.replicate r (layer r) := by
    have hh := (List.map_eq_replicate_iff (l := down r) (f := ga r) (b := layer r)).mpr
      (fun j _ => h j)
    simpa [down] using hh
  unfold gl table
  rw [← he]
  generalize down r = t
  induction t with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,List.map_cons,List.flatten_cons,ih]

lemma stream_length (w : ℕ) (g : List Gate) : (stream w g).length = g.length * (3*w) := by
  induction g with
  | nil => simp [stream]
  | cons a g ih =>
    change (fields w a ++ stream w g).length = _
    rw [List.length_append,ih,List.length_cons]
    simp [fields,bitsOfNat]
    ring

abbrev revStep : Prog :=
  atom fun _ e => pop buf (fun _ x => x) (push dst (fun b => b.getD false) (jump e))
abbrev delim : Prog := atom fun _ e => push dst (fun _ => false) (jump e)

lemma reverse_run (s : Mem) (xs ys : List Bool) :
    Run (loop buf revStep) (mem {s with bits := xs,output := ys})
      (mem {s with bits := [],output := xs.reverse ++ ys}) (2*xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact stop rfl
  | cons b xs ih =>
    have hp : Run revStep (mem {s with bits := b::xs,output := ys})
        (mem {s with bits := xs,output := b::ys}) 1 := by
      apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext j; cases j <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact Run.mono (more (by change b::xs ≠ []; simp) hp (ih (b::ys))) (by omega)

lemma header_run (s : Mem) (xs : List Bool) (k : ℕ) :
    Run (loop wid (popTo wid dst)) (mem {s with w := k,output := xs})
      (mem {s with w := 0,output := List.replicate k true ++ xs}) (2*k+1) := by
  induction k generalizing xs with
  | zero => exact stop rfl
  | succ k ih =>
    have hp : Run (popTo wid dst) (mem {s with w := k+1,output := xs})
        (mem {s with w := k,output := true::xs}) 1 := by
      apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext j; cases j <;> rfl
    rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    exact Run.mono (more (by change un (k+1) ≠ []; simp [un]) hp (ih _)) (by omega)

def finishP := seqP (loop buf revStep) (seqP delim (seqP (loop wid (popTo wid dst))
  (seqP (loop size (dec size)) (loop rad (dec rad)))))
def endCost (n r w : ℕ) := 2*(w*(3*w))+1+(1+(2*w+1+(2*n+1+(2*r+1))))

lemma finish_run (g : List Gate) (hg : g.length = w) :
    Run finishP (mem (box n r w 0 0 0 0 (stream w g).reverse))
      (only dst (encodeGates w g)) (endCost n r w) := by
  let s : Mem := {n := n,r := r,w := w}
  let z := stream w g
  have h1 := reverse_run s z.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,show z.length = w*(3*w) by
    unfold z; rw [stream_length,hg]] at h1
  have h2 : Run delim (mem {s with output := z}) (mem {s with output := false::z}) 1 := by
    apply runAtom; intro L e
    simp only [stepAux,jump,cf]
    congr 1; funext j; cases j <;> rfl
  have h3 := header_run s (false::z) w
  let o := List.replicate w true ++ false::z
  have h4 := clear_run (i := size) (fun i => mem {n := i,r := r,output := o})
    (by intros; rfl) (by
      intro i; apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext j; cases j <;> rfl) n
  have h5 := clear_run (i := rad) (fun i => mem {r := i,output := o})
    (by intros; rfl) (by
      intro i; apply runAtom; intro L e
      simp only [stepAux,jump,cf]
      congr 1; funext j; cases j <;> rfl) r
  have he : encodeGates w g = o := by
    unfold encodeGates; rw [hg,List.append_assoc]; rfl
  rw [he,show only dst o = mem {output := o} by funext j; cases j <;> rfl]
  exact h1.seq (h2.seq (h3.seq (h4.seq h5)))

def program := seqP prep (seqP pl finishP)
def total (N : ℕ) := prepCost N + (cost_l (budget N) ((budget N)^4) +
  endCost (N+2) (budget N) ((budget N)^4))
def printer (xs : List Bool) :=
  encodeGates ((budget xs.length)^4) (table (budget xs.length))

set_option maxHeartbeats 1200000 in
lemma program_run (xs : List Bool) :
    Run program (only src xs) (only dst (printer xs)) (total xs.length) := by
  let R := budget xs.length
  have h := pl_run (xs.length+2) R (R^4) []
  rw [table_eq,List.append_nil] at h
  exact (prep_run xs).seq (h.seq (finish_run (xs.length+2) R (R^4) _ (table_length R)))

-- 把各循环的步数界解释为自然数系数多项式。
def clockPoly : Polynomial ℕ :=
  let j : Polynomial ℕ := Polynomial.X
  let s := j+2
  let R := 200*s^4
  let W := R^4
  let M := fun x y : Polynomial ℕ => y*(4*x+4)+1+(2*(y*x)+1)
  let F := fun x y : Polynomial ℕ => M x y + M x (y*x) + M x (y*x*x) + M x (y*x*x*x)
  let initCost := (1+200) + (2*j+1 + (F s 200 + F R 1))
  let cost := (4*R+2) + ((4*W+2) + (W*(4*R+5)+1+(2*R+1)))
  let iter := fun d : Polynomial ℕ => (4*R+2) + (R*(2+d)+1)
  let body := iter (iter (iter (iter (cost+(cost+cost)))))
  let doneCost := 2*(W*(3*W))+1+(1+(2*W+1+(2*s+1+(2*R+1))))
  initCost + (body + doneCost)

set_option maxHeartbeats 1200000 in
lemma eval_clock (N : ℕ) : clockPoly.eval N = total N := by
  simp only [clockPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X]
  rfl

lemma printer_time : PolyTime printer :=
  uniform program clockPoly (by intro xs; rw [eval_clock]; exact program_run xs)

end
end Printer

lemma width_eq (N : ℕ) : 200^4 * (N+2)^16 = (budget N)^4 := by
  rw [budget,mul_pow,← pow_mul]

lemma big_enough (N : ℕ) : budget N ≤ (budget N)^4 := by
  exact Nat.le_self_pow (by decide) _

lemma assembled (N : ℕ) :
    ∃ m : ℕ, ∃ g : List Gate,
      Printer.printer (List.replicate N true) = encodeGates (200^4 * (N+2)^16) g ∧
      (N ≤ m ∧ m ≤ 200^4 * (N+2)^16 ∧ g.length ≤ 200^4 * (N+2)^16) ∧
      (∀ n, sz n = N → ∀ A B : Mat n, IsGraph A → IsGraph B → Decides m g A B) := by
  obtain ⟨m,g,hn,hm,hg,hd⟩ := byLength N
  obtain ⟨s,hs,he,hr⟩ := simulate (budget N) hm (by have := bmin N; omega) g hg
  rw [width_eq]
  refine ⟨m,s,?_,⟨hn,hm.trans (big_enough N),hs⟩,?_⟩
  · rw [Printer.printer,List.length_replicate,he]
  intro n h A B hA hB
  simp only [Decides,accProbOf,hr]
  exact hd n h A B hA hB

end OMA.S_tcs500_6522_graph_isomorphism_in_bqp

open OMA.S_tcs500_6522_graph_isomorphism_in_bqp

theorem OMA.solution : type_of% @OMA.S_tcs500_6522_graph_isomorphism_in_bqp.main := by
  choose m g e b h using assembled
  refine ⟨Printer.printer,m,g,200^4,16,by decide,by decide,Printer.printer_time,e,b,?_⟩
  intro n A B hA hB
  rw [ilen A B]
  exact h (sz n) n rfl A B hA hB
