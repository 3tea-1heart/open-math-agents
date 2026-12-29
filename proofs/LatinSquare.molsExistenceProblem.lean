import FormalConjectures.Paper.LatinSquare
import Mathlib

/-!
用两次取位给出阶数集合的算术判据。公式只涉及单个列号、符号及其二元组。
所有和与积的下标范围均为 n 的多项式量级，但中间整数极大。

* 把 productAt n d 看作关于 d 的多项式。第一组因子给每列分配一个符号，
  第二组因子为每对列独立地分配一对符号。两组在每个位置上的编号之和
  恰好为 n² 时，后一组的选择与前一组一致。取 center 位实现这一筛选。
* 所得整数的 n² 次幂以 base n 为底展开。各项的指数是若干二的幂之和，
  每个幂记录一对列及这两列上的符号。目标指数的二进制展开在所有这些
  位置各有一个 1。因为总项数固定，达到目标等价于没有任何重复。
* 由此前两列可用作行列坐标，其余各列给出两两正交的拉丁方。
  这个判据不预设阶数为素数幂，也不证明素数幂猜想。
-/

open Finset

namespace OrderDigits

/-- 若系数总和小于基数，则第 k 位恰为指数等于 k 的各项系数之和。 -/
private theorem readDigit {X : Type} [Fintype X] (c e : X → ℕ) (b k : ℕ)
    (hb : ∑ x, c x < b) :
    (∑ x, c x * b ^ e x) / b ^ k % b = ∑ x, if e x = k then c x else 0 := by
  have bpos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hb
  let low (x : X) := if e x < k then c x * b ^ e x else 0
  let mid (x : X) := if e x = k then c x else 0
  let high (x : X) := if k < e x then c x * b ^ (e x - (k+1)) else 0
  have split (x : X) :
      c x * b ^ e x = low x + b ^ k * (mid x + b * high x) := by
    rcases lt_trichotomy (e x) k with h|h|h
    · simp [low, mid, high, h, h.ne, not_lt.mpr h.le]
    · simp [low, mid, high, h, mul_comm]
    · simp only [low, mid, high, if_pos h, if_neg h.ne', if_neg (not_lt.mpr h.le),
        zero_add]
      calc
        _ = c x * b ^ (k + 1 + (e x - (k+1))) := by rw [Nat.add_sub_of_le h]
        _ = _ := by rw [pow_add, pow_succ]; ring
  have hl : ∑ x, low x < b ^ k := by
    cases k with
    | zero => simp [low]
    | succ r =>
      calc
        _ ≤ ∑ x, c x * b ^ r := by
          apply sum_le_sum
          intro x _
          unfold low
          split
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bpos (by omega))
          · exact Nat.zero_le _
        _ = (∑ x, c x) * b ^ r := by rw [sum_mul]
        _ < b ^ (r+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  have hm : ∑ x, mid x < b := by
    refine lt_of_le_of_lt (sum_le_sum fun x _ => ?_) hb
    unfold mid
    split <;> simp
  calc
    _ = ((∑ x, low x) + b ^ k * ((∑ x, mid x) + b * ∑ x, high x)) / b ^ k % b := by
      simp only [split, sum_add_distrib, ← mul_sum]
    _ = _ := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- 加入一项二的幂。如发生进位，结果所占的位数严格小于项数。 -/
private theorem addBit (s : Finset ℕ) (i : ℕ) :
    ∃ t : Finset ℕ, (∑ a ∈ t, 2 ^ a) = 2 ^ i + ∑ a ∈ s, 2 ^ a ∧
      t.card ≤ s.card + 1 ∧ (t.card = s.card + 1 → t = insert i s) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    by_cases h : i ∈ s
    · obtain ⟨t, ht, hc, _⟩ := ih (s.erase i) (erase_ssubset h) (i+1)
      have he := card_erase_add_one h
      refine ⟨t, ?_, by omega, by omega⟩
      rw [ht, pow_succ, ← add_sum_erase s (fun a => 2 ^ a) h]
      ring
    · exact ⟨insert i s, sum_insert h, (card_insert_of_notMem h).le, fun _ => rfl⟩

private theorem collectBits {X : Type} (f : X → ℕ) (s : Finset X) :
    ∃ t : Finset ℕ, (∑ a ∈ t, 2 ^ a) = ∑ x ∈ s, 2 ^ f x ∧
      t.card ≤ s.card ∧ (t.card = s.card → t = s.image f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨u, hu, hc, hi⟩ := ih
    obtain ⟨t, ht, hd, hj⟩ := addBit u (f x)
    rw [card_insert_of_notMem hx, sum_insert hx, image_insert]
    refine ⟨t, by rw [ht, hu], by omega, fun h => ?_⟩
    rw [hj (by omega), hi (by omega)]

/-- 当项数等于目标的非零位数时，一次进位也不可能发生。 -/
private theorem exactBits {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → ℕ) (g : Y → ℕ) (hg : Function.Injective g)
    (hcard : Fintype.card X = Fintype.card Y)
    (h : ∑ x, 2 ^ f x = ∑ y, 2 ^ g y) : Function.Injective f := by
  obtain ⟨t, ht, _, hi⟩ := collectBits f univ
  have he : t = univ.image g := by
    apply Finset.geomSum_injective (n := 2) (by decide)
    change ∑ a ∈ t, 2 ^ a = ∑ a ∈ univ.image g, 2 ^ a
    rw [ht, h, sum_image hg.injOn]
  have hc : t.card = (univ : Finset X).card := by
    rw [he, card_image_of_injective _ hg, card_univ, card_univ, hcard]
  have hi' : Set.InjOn f ↑(univ : Finset X) := card_image_iff.mp (by rw [← hi hc, hc])
  exact fun x y hxy => hi' (mem_univ x) (mem_univ y) hxy

/- 算术公式。列号从 0 到 n，符号从 0 到 n-1。 -/

abbrev Col (n : ℕ) := Fin (n+1)
abbrev Pair (n : ℕ) := {p : Col n × Col n // p.1 < p.2}
abbrev Box (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- 二元组按行编号，(i,j) 编为 j + m i。 -/
def number {m : ℕ} (v : Fin m × Fin m) : ℕ := (finProdFinEquiv v).val

def place (x : Pair n × Box n) : ℕ :=
  (finProdFinEquiv (finProdFinEquiv x.1.val, finProdFinEquiv x.2)).val

def target (n : ℕ) : ℕ := ∑ x : Pair n × Box n, 2 ^ place x

def base (n : ℕ) : ℕ := n ^ ((n+1) * (n*n)) + 1

def radix (n : ℕ) : ℕ := (∑ _ : Pair n, n*n) + 1

def weight (p : Pair n) : ℕ := radix n ^ number p.val

def center (n : ℕ) : ℕ := ∑ p : Pair n, n*n * weight p

def shift (i : Col n) (a : Fin n) : ℕ :=
  ∑ p : Pair n, ((if i = p.val.2 then a.val else 0) +
    (if i = p.val.1 then n * a.val else 0)) * weight p

/-- 两个乘积的因子分别只含至多 n、n² 项。 -/
def productAt (n d : ℕ) : ℕ :=
  (∏ i : Col n, ∑ a : Fin n, d ^ shift i a) *
  (∏ p : Pair n, ∑ z : Box n,
    base n ^ (2 ^ place (p,z)) * d ^ ((n*n - number z) * weight p))

def generator (n : ℕ) : ℕ :=
  let d := productAt n 1 + 1
  productAt n d / d ^ center n % d

def testDigit (n : ℕ) : ℕ :=
  (generator n) ^ (n*n) / (base n) ^ target n % base n

/- 第一层取位将不同因子的公共指标同步。 -/

abbrev Word (n : ℕ) := Col n → Fin n
abbrev Assignment (n : ℕ) := Pair n → Box n

private def project (w : Word n) (p : Pair n) : Box n := (w p.val.1, w p.val.2)

private def key (g : Assignment n) : ℕ := ∑ p, number (g p) * weight p

private def gap (g : Assignment n) : ℕ := ∑ p, (n*n - number (g p)) * weight p

private def mask (g : Assignment n) : ℕ := ∑ p, 2 ^ place (p, g p)

private theorem number_injective {m : ℕ} : Function.Injective (@number m) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext h)

private theorem place_injective : Function.Injective (@place n) := by
  intro a b h
  have he : (finProdFinEquiv a.1.val, finProdFinEquiv a.2) =
      (finProdFinEquiv b.1.val, finProdFinEquiv b.2) :=
    finProdFinEquiv.injective (Fin.ext h)
  exact Prod.ext (Subtype.ext (finProdFinEquiv.injective (congrArg Prod.fst he)))
    (finProdFinEquiv.injective (congrArg Prod.snd he))

private theorem key_read (g : Assignment n) (p : Pair n) :
    key g / weight p % radix n = number (g p) := by
  have h : (∑ i, number (g i)) < radix n := by
    apply Nat.lt_succ_of_le
    exact sum_le_sum fun i _ => (finProdFinEquiv (g i)).isLt.le
  have eq (i : Pair n) : number i.val = number p.val ↔ i = p :=
    number_injective.eq_iff.trans Subtype.val_injective.eq_iff
  unfold key weight
  rw [readDigit (fun i => number (g i)) (fun i => number i.val) _ _ h]
  simp [eq]

private theorem at_center (f g : Assignment n) :
    key f + gap g = center n ↔ g = f := by
  have balance : key g + gap g = center n := by
    unfold key gap center
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← add_mul, Nat.add_sub_of_le (show number (g p) ≤ n*n from
      (finProdFinEquiv (g p)).isLt.le)]
  rw [← balance, Nat.add_right_cancel_iff]
  constructor
  · intro h
    funext p
    apply number_injective
    rw [← key_read g p, ← key_read f p, h]
  · rintro rfl
    rfl

private theorem shifts_eq (w : Word n) : ∑ i, shift i (w i) = key (project w) := by
  unfold shift key
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
    if_pos (mem_univ _)]
  rfl

private theorem expand (n d : ℕ) :
    productAt n d = ∑ x : Word n × Assignment n,
      base n ^ mask x.2 * d ^ (key (project x.1) + gap x.2) := by
  unfold productAt
  rw [Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_prod_type]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro g _
  dsimp only [mask, gap]
  rw [shifts_eq w, pow_add]
  ac_rfl

private theorem generator_eq (n : ℕ) :
    generator n = ∑ w : Word n, base n ^ mask (project w) := by
  let d := productAt n 1 + 1
  have hd : (∑ x : Word n × Assignment n, base n ^ mask x.2) < d := by
    unfold d
    rw [expand]
    simp only [one_pow, mul_one]
    exact Nat.lt_succ_self _
  change productAt n d / d ^ center n % d = _
  rw [expand, readDigit (fun x : Word n × Assignment n => base n ^ mask x.2)
    (fun x => key (project x.1) + gap x.2) _ _ hd, Fintype.sum_prod_type]
  simp only [at_center, sum_ite_eq', mem_univ, if_true]

/- 第二层取位。n² 次幂的每一项由 n² 个长度为 n+1 的字给出。 -/

private abbrev Table (n : ℕ) := Box n → Word n

private def total (a : Table n) : ℕ := ∑ r, mask (project (a r))

private theorem digit_eq (n : ℕ) :
    testDigit n = ∑ a : Table n, if total a = target n then 1 else 0 := by
  have hb : (∑ _ : Table n, (1 : ℕ)) < base n := by
    simp [Table, Word, Col, Box, base, ← pow_mul]
  have hp : generator n ^ (n*n) = ∑ a : Table n, 1 * base n ^ total a := by
    calc
      _ = ∏ _ : Box n, ∑ w : Word n, base n ^ mask (project w) := by
        rw [generator_eq, prod_const, card_univ]
        simp [Box]
      _ = _ := by
        rw [Fintype.prod_sum]
        simp only [prod_pow_eq_pow_sum, total, one_mul]
  unfold testDigit
  rw [hp]
  exact readDigit (fun _ => 1) total _ _ hb

private def indexMap (a : Table n) (x : Box n × Pair n) : Pair n × Box n :=
  (x.2, project (a x.1) x.2)

private theorem total_iff (a : Table n) :
    total a = target n ↔ Function.Injective (indexMap a) := by
  have ht : total a = ∑ x : Box n × Pair n, 2 ^ place (indexMap a x) := by
    rw [Fintype.sum_prod_type]
    rfl
  have hc : Fintype.card (Box n × Pair n) = Fintype.card (Pair n × Box n) :=
    Fintype.card_congr (Equiv.prodComm _ _)
  rw [ht]
  constructor
  · intro h
    have hi := exactBits (fun x => place (indexMap a x)) place place_injective hc h
    exact fun _ _ he => hi (congrArg place he)
  · intro h
    let e := Equiv.ofBijective (indexMap a)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, hc⟩)
    exact e.sum_comp (fun x => 2 ^ place x)

private def separates (a : Table n) : Prop :=
  ∀ i j : Col n, i ≠ j → Function.Injective fun r => (a r i, a r j)

private theorem injective_iff (a : Table n) :
    Function.Injective (indexMap a) ↔ separates a := by
  constructor
  · intro hi i j hij r s h
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · let p : Pair n := ⟨(i,j), hlt⟩
      exact congrArg Prod.fst (hi (a₁ := (r,p)) (a₂ := (s,p)) (Prod.ext rfl h))
    · let p : Pair n := ⟨(j,i), hgt⟩
      exact congrArg Prod.fst (hi (a₁ := (r,p)) (a₂ := (s,p))
        (Prod.ext rfl (congrArg Prod.swap h)))
  · rintro h ⟨r,p⟩ ⟨s,q⟩ he
    have hp : p = q := congrArg Prod.fst he
    subst q
    have hr : r = s := h _ _ p.property.ne (congrArg Prod.snd he)
    rw [hr]

private theorem positive_iff (n : ℕ) : 0 < testDigit n ↔ ∃ a : Table n, separates a := by
  rw [digit_eq, sum_pos_iff]
  simp only [mem_univ, true_and]
  refine exists_congr fun a => ?_
  rw [← injective_iff, ← total_iff]
  split <;> simp_all

/- 最后在表与拉丁方族之间双向构造。 -/

private theorem of_squares {k : ℕ} (L : Fin k → LatinSquare (k+1))
    (hL : LatinSquare.MutuallyOrthogonal L) : ∃ a : Table (k+1), separates a := by
  let a : Table (k+1) := fun r =>
    Fin.cases (motive := fun _ => Fin (k+1)) r.1
      (Fin.cases (motive := fun _ => Fin (k+1)) r.2
        (fun i => (L i).mat r.1 r.2))
  refine ⟨a, ?_⟩
  rintro i j hij ⟨x,y⟩ ⟨u,v⟩ he
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  cases i using Fin.cases with
  | zero =>
    change x = u at hi
    subst u
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Prod.ext rfl hj
      | succ j => exact Prod.ext rfl ((L j).row_injective x hj)
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change y = v at hi
      subst v
      cases j using Fin.cases with
      | zero => exact Prod.ext hj rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact Prod.ext ((L j).col_injective y hj) rfl
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change x = u at hj
        subst u
        exact Prod.ext rfl ((L i).row_injective x hi)
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          change y = v at hj
          subst v
          exact Prod.ext ((L i).col_injective y hi) rfl
        | succ j =>
          have hne : i ≠ j := fun h => hij (h ▸ rfl)
          exact hL hne (Prod.ext hi hj)

private theorem to_squares {k : ℕ} (a : Table (k+1)) (ha : separates a) :
    ∃ L : Fin k → LatinSquare (k+1), LatinSquare.MutuallyOrthogonal L := by
  let c := (0 : Fin (k+1)).succ
  let e : Box (k+1) ≃ Box (k+1) := Equiv.ofBijective (fun r => (a r 0, a r c))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨ha _ _ (Fin.succ_ne_zero _).symm, rfl⟩)
  have hx (r : Box (k+1)) : a (e.symm r) 0 = r.1 := congrArg Prod.fst (e.apply_symm_apply r)
  have hy (r : Box (k+1)) : a (e.symm r) c = r.2 := congrArg Prod.snd (e.apply_symm_apply r)
  let L (i : Fin k) : LatinSquare (k+1) := {
    mat := Matrix.of fun x y => a (e.symm (x,y)) i.succ.succ
    row_injective := by
      intro x y z h
      have hr : e.symm (x,y) = e.symm (x,z) := ha 0 i.succ.succ (Fin.succ_ne_zero _).symm
        (Prod.ext ((hx (x,y)).trans (hx (x,z)).symm) h)
      exact congrArg Prod.snd (e.symm.injective hr)
    col_injective := by
      intro y x z h
      have hne : c ≠ i.succ.succ := fun he =>
        Fin.succ_ne_zero i (Fin.succ_injective _ he.symm)
      have hr : e.symm (x,y) = e.symm (z,y) := ha c i.succ.succ hne
        (Prod.ext ((hy (x,y)).trans (hy (z,y)).symm) h)
      exact congrArg Prod.fst (e.symm.injective hr) }
  refine ⟨L, ?_⟩
  intro i j hij r s h
  have hne : i.succ.succ ≠ j.succ.succ := fun he =>
    hij (Fin.succ_injective _ (Fin.succ_injective _ he))
  exact e.symm.injective (ha _ _ hne h)

theorem criterion (n : ℕ) :
    (0 < n ∧ 0 < testDigit n) ↔ LatinSquare.HasCompleteMOLS n := by
  cases n with
  | zero => simp [LatinSquare.HasCompleteMOLS]
  | succ k =>
    rw [positive_iff]
    constructor
    · rintro ⟨h, a, ha⟩
      exact ⟨h, to_squares a ha⟩
    · rintro ⟨h, L, hL⟩
      exact ⟨h, of_squares L hL⟩

end OrderDigits

/-- 只用自然数算术和有界和、积描述阶数集合。 -/
def OMA.answer : Set ℕ := {n | 0 < n ∧ 0 < OrderDigits.testDigit n}

theorem OMA.solution : LatinSquare.molsExistenceProblem.answer = OMA.answer →
    type_of% @LatinSquare.molsExistenceProblem := by
  intro h
  rw [h]
  exact Set.ext OrderDigits.criterion
