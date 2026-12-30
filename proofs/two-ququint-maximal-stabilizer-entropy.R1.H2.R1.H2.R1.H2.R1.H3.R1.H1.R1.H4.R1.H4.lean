import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

-- Credit: PythonProgrammer77 (8点支持に適用した三次のエルミート平方和検証器)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be5ccc6b1a41ea597cfc4e6171d3b39fd29ac69d/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean (PR #387962)
-- Credit: PythonProgrammer77 (15点支持用の平方和検証器)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95f6b96ded34feae8f0fc96bc9132800390f4f41/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (PR #386645)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392555 (15点支持での検証器の構成)
-- Credit: Smart-turtle (15点以下で7841/100000を示した別のPythonによる計算)
-- Source: https://gist.github.com/Smart-turtle/4b0e69a4fc08476f5167f87966df57d0

namespace EightPointCertificate
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private noncomputable def ac (g : F2 -> ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 -> ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 -> ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 -> ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private lemma extraG_nonneg (g : F2 -> ℂ) : 0 <= extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)
private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val
private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)
private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩
private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this
private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5
private lemma subF2Nat_spec (x y : F2) :
    subF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x - y) := by
  have h : ∀ a b c d : ZMod 5,
      subF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a - c).val + (b - d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset
private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  . rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  . intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n
private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi
private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 -> M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat -> M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))
private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup
private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) /\ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 <= p.2 /\ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  . rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0
private lemma evalSp_foldl_shift (xs : List (Nat × Int)) (k : Nat) (init : Int) :
    xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + evalSp xs k := by
  unfold evalSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : a.1 = k
    . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    . have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init
private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  . simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  . have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]
private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      . exact h1.2 p hm
  exact (hgen xs 0).2
private def cIntPQ (pts : List Nat) (p_num q_den : Nat) (p0 p1 q0 q1 : Nat) : Int :=
  let L : Int := 4 * (q_den : Int)
  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  let diag : Int :=
    if p0 == q0 && p1 == q1 then
      if p0 == p1 then (q_den : Int) - 4 * (p_num : Int)
      else -(8 * (p_num : Int))
    else 0
  ex + diag
private lemma sum_4tuple_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> Nat -> M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by

  have h2 : ∀ (G : Nat -> Nat -> M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      . simp
      . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hL : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        (∑ a ∈ Finset.range m, G a a) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      calc ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b
          = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
              ((if a = b then G a a else 0) + (if a < b then G a b else 0) +
               (if b < a then G a b else 0)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb
        _ = (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ a ∈ Finset.range m, G a a) +
            ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
            have hd : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) =
                ∑ a ∈ Finset.range m, G a a := Finset.sum_congr rfl fun a ha => by simp [ha]
            have hsw : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) =
                ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G b a else 0 := by
              rw [Finset.sum_comm]
            rw [hd, hsw, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have hR : (∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1) =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      . simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      . simp
      . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a <= b then (if a = b then G a a else G a b + G b a) else 0) =
        (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplitR a ha b hb
    rw [hR2]
    congr 1
    exact (Finset.sum_congr rfl fun a ha => by simp [ha]).symm

  calc (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
      = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
            = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_comm
    _ = ∑ p ∈ (pairsList m).toFinset,
          if p.1 = p.2 then ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.1
          else (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.2) +
               (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.2 j k p.1) :=
        h2 (fun i l => ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l)
    _ = ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          if p.1 = p.2 then
            if q.1 = q.2 then F p.1 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
          else
            if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        . simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        . simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel
private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι -> ι -> ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| <= R p p)
    (u : ι -> ℂ) :
    0 <= (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
  have hre : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re =
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re := by
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]
  have hterm : ∀ p ∈ s, ∀ q ∈ s,
      (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
        R p q * (u p * star (u q)).re := by
    intro p _ q _
    by_cases hpq : p = q
    . subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    . simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| <= ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| <= ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ <= (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| <= |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
      have h4 := neg_abs_le (R p q * (u p * star (u q)).re)
      linarith
  have hsum_le :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
  have hsplit :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
      ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
    have hinner : ∀ p ∈ s,
        (∑ q ∈ s, if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
        R p p * ‖u p‖ ^ 2 - (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2 := by
      intro p hp
      rw [← Finset.add_sum_erase s _ hp]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ s.erase p,
          (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
          ∑ q ∈ s.erase p, (-(1 / 2 : ℝ) * (|R p q| * ‖u p‖ ^ 2) +
            -(1 / 2 : ℝ) * (|R p q| * ‖u q‖ ^ 2)) :=
        Finset.sum_congr rfl fun q hq => by
          simp only [Ne.symm (Finset.mem_erase.mp hq).1, ↓reduceIte]; ring
      rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsym_sum :
        (∑ p ∈ s, (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ p ∈ s, (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
      have h1 : ∀ p ∈ s, (∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ q ∈ s, if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0 := by
        intro p hp
        rw [← Finset.add_sum_erase s (fun q => if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) hp]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ q ∈ s, ∑ p ∈ s, (if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) =
          ∑ q ∈ s, (∑ p ∈ s.erase q, |R q p|) * ‖u q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.add_sum_erase s _ hq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp => by
          have hne := (Finset.mem_erase.mp hp).1
          simp only [hne, not_false_eq_true, ↓reduceIte]
          rw [hsym p (Finset.mem_erase.mp hp).2 q hq]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsym_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hnn : 0 <= ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hdd p hp)) (sq_nonneg _)
  linarith
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  let E := setOfPts pts
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

  have hex_eq : ((extraG g : ℝ) : ℂ) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
        if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
           subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
        then u (i, l) * star (u (j, k)) else 0 := by
    unfold extraG
    rw [Complex.ofReal_sum]
    have hac_expand : ∀ h : F2,
        ac g h = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h then
            z i * star (z j) else 0 := by
      intro h
      have h1 : ac g h = ∑ x ∈ E, g (x + h) * star (g x) := by
        unfold ac; symm
        exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      have h2 : ∑ x ∈ E, g (x + h) * star (g x) =
          ∑ x ∈ E, ∑ y ∈ E, if y - x = h then g y * star (g x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxh : x + h ∈ E
        . rw [Finset.sum_eq_single (x + h)]
          . rw [if_pos (by abel)]
          . intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
          . intro hn; exact absurd hxh hn
        . rw [hsupp _ hxh, zero_mul]; symm
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : y - x ≠ h := fun heq => hxh (by
            have : x + h = y := by rw [← heq]; abel
            rwa [this])
          rw [if_neg hne]
      rw [h1, h2]
      dsimp only [E]
      rw [sum_setOfPts pts hnd hlt]
      simp_rw [sum_setOfPts pts hnd hlt]
      rw [Finset.sum_comm]
    have hterm_h : ∀ h ∈ Finset.univ.erase (0 : F2),
        ((‖ac g h‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h ∧
               f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
            then u (i, l) * star (u (j, k)) else 0 := by
      intro h _
      rw [hnorm, hac_expand h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h1 : f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h <;>
        by_cases h2 : f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
      . rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
      . rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
      . rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
      . rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
    rw [Finset.sum_congr rfl hterm_h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (Finset.mem_range.mp hi))
    have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (Finset.mem_range.mp hj))
    have hlk : getDNat pts k < 25 := hlt _ (getDNat_mem pts k (Finset.mem_range.mp hk))
    have hll : getDNat pts l < 25 := hlt _ (getDNat_mem pts l (Finset.mem_range.mp hl))
    set d1F := f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j)
    set d2F := f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l)
    have hd1 : natOfF2 d1F = subF2Nat (getDNat pts i) (getDNat pts j) := by
      dsimp only [d1F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj]
    have hd2 : natOfF2 d2F = subF2Nat (getDNat pts k) (getDNat pts l) := by
      dsimp only [d2F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hlk, natOfF2_f2OfNat _ hll]
    have hnat0 : natOfF2 (0 : F2) = 0 := by decide
    have h0eq : d1F = 0 ↔ subF2Nat (getDNat pts i) (getDNat pts j) = 0 := by
      rw [← hd1]; constructor
      . intro h; rw [h, hnat0]
      . intro h; apply natOfF2_inj; rw [h, hnat0]
    have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l) := by
      rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
    by_cases hnz : d1F = 0
    . have hnz' := h0eq.mp hnz
      rw [if_neg (fun hc => hc.1 hnz')]
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne0 := (Finset.mem_erase.mp hh).1
      rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
    . have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
      rw [Finset.sum_eq_single d1F]
      . by_cases he : d1F = d2F
        . have he' := heq12.mp he
          rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
        . have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
              subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
          rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
      . intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
      . intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot

  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  have hex_reg :
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == p.2 then
              if q.1 == q.2 then hit p.1 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.1 + hit p.1 q.2 q.1 p.1
            else
              if q.1 == q.2 then hit p.1 q.1 q.1 p.2 + hit p.2 q.1 q.1 p.1
              else hit p.1 q.1 q.2 p.2 + hit p.1 q.2 q.1 p.2 +
                   hit p.2 q.1 q.2 p.1 + hit p.2 q.2 q.1 p.1 : Int) : ℝ) : ℂ) *
            u p * star (u q) := by
    push_cast; rw [hex_eq, Finset.mul_sum]
    have hmul4 :
        (∑ i ∈ Finset.range m, ((4 : ℂ) * (q_den : ℂ)) *
          ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
               subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
            then u (i, l) * star (u (j, k)) else 0) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((hit i j k l : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [hit]
      by_cases hc : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
          subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
        rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
      . have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
            subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
          simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
          tauto
        rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
    rw [hmul4, sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    . subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
    . subst hp
      rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
      push_cast; rw [hu_comm q1 q0]; ring
    . subst hq
      rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
      push_cast; rw [hu_comm p1 p0]; ring
    . rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
      push_cast; rw [hu_comm p1 p0, hu_comm q1 q0]; ring

  have hdiag_eq :
      (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    have hdiag_sum :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ p ∈ Pset,
          (((if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) : ℂ) *
            ((‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      . simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]
        rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      . intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      . intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
      have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
      have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
        Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub, sum_setOfPts pts hnd hlt]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0 := by
      rw [hA, hB, sq, Finset.sum_mul]
      have hsq_exp : (∑ i ∈ Finset.range m, ‖z i‖ ^ 2 * ∑ j ∈ Finset.range m, ‖z j‖ ^ 2) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq_exp]
      have hA2 : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2) =
          (∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2) +
          2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            ‖z i‖ ^ 2 * ‖z j‖ ^ 2 = (if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
          . simp; ring
          . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2
            = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
              (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              have hd : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i hi => by simp [hi]
              have hsw : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) =
                  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              rw [hd, hsw]; ring
      rw [hA2]
      have hR : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0) =
          (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
            (if i <= j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
            (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
          intro i _ j _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          . simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
            push_cast; ring
          . simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
            push_cast; ring
          . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
        calc _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
                ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                  if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
          _ = _ := by
              congr 1; exact Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [hR, ← Finset.mul_sum]
      have hpull : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) =
          -(8 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hpull]; ring
    rw [hreal]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i <= j <;> by_cases heq : i = j <;> simp [hij, heq]
  have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) + (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, hex_reg, hdiag_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold cIntPQ; dsimp only [hit, L]; push_cast; ring
private noncomputable def AvalOn (E : Finset F2) (g : F2 -> ℂ) : ℝ :=
  ∑ x ∈ E, ‖g x‖ ^ 2
private lemma AvalOn_nonneg (E : Finset F2) (g : F2 -> ℂ) : 0 <= AvalOn E g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma AvalOn_le_Aval (E : Finset F2) (g : F2 -> ℂ) : AvalOn E g <= Aval g :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _
private def pPair (kA : Nat) (nAA nAB nBB : Int) (i j : Nat) : Int :=
  if i < kA then (if j < kA then nAA else nAB)
  else (if j < kA then nAB else nBB)
private lemma pPair_symm (kA : Nat) (nAA nAB nBB : Int) (i j : Nat) :
    pPair kA nAA nAB nBB i j = pPair kA nAA nAB nBB j i := by
  unfold pPair
  by_cases hi : i < kA <;> by_cases hj : j < kA <;> simp [hi, hj]
private def cIntP3 (pts : List Nat) (kA nAA nAB nBB q_den : Nat) (p0 p1 q0 q1 : Nat) : Int :=
  let L : Int := 4 * (q_den : Int)
  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  let diag : Int :=
    if p0 == q0 && p1 == q1 then
      let pp := pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p0 p1
      if p0 == p1 then (q_den : Int) - 4 * pp else -(8 * pp)
    else 0
  ex + diag
private lemma cIntP3_symm (pts : List Nat) (kA nAA nAB nBB q_den : Nat)
    (p0 p1 q0 q1 : Nat) :
    cIntP3 pts kA nAA nAB nBB q_den p0 p1 q0 q1 =
    cIntP3 pts kA nAA nAB nBB q_den q0 q1 p0 p1 := by
  have hhit : ∀ i j k l,
      (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
       subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) =
      (subF2Nat (getDNat pts k) (getDNat pts l) != 0 &&
       subF2Nat (getDNat pts k) (getDNat pts l) == subF2Nat (getDNat pts i) (getDNat pts j)) := by
    intro i j k l
    by_cases h1 : subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l)
    . rw [h1]
    . have h2 : subF2Nat (getDNat pts k) (getDNat pts l) ≠
          subF2Nat (getDNat pts i) (getDNat pts j) := Ne.symm h1
      have hb1 : (subF2Nat (getDNat pts i) (getDNat pts j) ==
          subF2Nat (getDNat pts k) (getDNat pts l)) = false := beq_false_of_ne h1
      have hb2 : (subF2Nat (getDNat pts k) (getDNat pts l) ==
          subF2Nat (getDNat pts i) (getDNat pts j)) = false := beq_false_of_ne h2
      rw [hb1, hb2, Bool.and_false, Bool.and_false]
  unfold cIntP3
  dsimp only
  have hdiag :
      (if (p0 == q0 && p1 == q1) = true then
        if (p0 == p1) = true then (q_den : Int) - 4 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p0 p1
        else -(8 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p0 p1)
       else 0) =
      (if (q0 == p0 && q1 == p1) = true then
        if (q0 == q1) = true then (q_den : Int) - 4 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) q0 q1
        else -(8 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) q0 q1)
       else 0) := by
    by_cases h0 : p0 = q0
    . subst h0
      by_cases h1 : p1 = q1
      . subst h1; rfl
      . have h1' : q1 ≠ p1 := Ne.symm h1; simp [h1, h1']
    . have h0' : q0 ≠ p0 := Ne.symm h0; simp [h0, h0']
  rw [hdiag]
  congr 1
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  . subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; rw [hhit]
  . subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p0, hhit p0 q1 q0 p0]; ring
  . subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte]
    rw [hhit p0 q0 q0 p1, hhit p1 q0 q0 p0]; ring
  . simp only [beq_iff_eq, hp, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p1, hhit p0 q1 q0 p1, hhit p1 q0 q1 p0, hhit p1 q1 q0 p0]; ring
private lemma phi_eq_cIntP3 (pts : List Nat) (kA nAA nAB nBB q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    let A0 := AvalOn (setOfPts (pts.take kA)) g
    let B0 := Aval g - A0
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
      4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntP3 pts kA nAA nAB nBB q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  intro A0 B0
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let E := setOfPts pts
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

  have h0 := phi_eq_cIntPQ pts 0 q_den hvalid g hsupp
  simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] at h0

  have hA_tot : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
    have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt]
  have hA0_eq : A0 = ∑ i ∈ Finset.range m, if i < kA then ‖z i‖ ^ 2 else 0 := by
    have hlt_t : ∀ p ∈ pts.take kA, p < 25 := fun p hp => hlt p (List.mem_of_mem_take hp)
    have hnd_t : (pts.take kA).Nodup := hnd.sublist (List.take_sublist kA pts)
    dsimp only [A0, AvalOn]
    rw [sum_setOfPts (pts.take kA) hnd_t hlt_t, List.length_take]
    have hle : min kA m <= m := Nat.min_le_right kA m
    rw [← Finset.sum_subset (Finset.range_mono hle) (fun i hi hni => by
      simp only [Finset.mem_range] at hi hni
      have : ¬(i < kA) := by omega
      simp [this])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < min kA m := Finset.mem_range.mp hi
    have hik : i < kA := lt_of_lt_of_le him (Nat.min_le_left kA m)
    have hget : getDNat (pts.take kA) i = getDNat pts i := by
      rw [getDNat_eq_getElem (pts.take kA) i (by rw [List.length_take]; exact him),
        List.getElem_take, getDNat_eq_getElem pts i (lt_of_lt_of_le him hle)]
    rw [if_pos hik, hget]
  have hB0_eq : B0 = ∑ i ∈ Finset.range m, if ¬(i < kA) then ‖z i‖ ^ 2 else 0 := by
    dsimp only [B0]; rw [hA_tot, hA0_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by by_cases h : i < kA <;> simp [h]

  have hQ_eq :
      ((-4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              let pp := pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2
              if p.1 == p.2 then -(4 * pp) else -(8 * pp)
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    have hdiag_sum :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          (((if p.1 == q.1 && p.2 == q.2 then
              let pp := pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2
              if p.1 == p.2 then -(4 * pp) else -(8 * pp)
            else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ p ∈ Pset,
          (((let pp := pPair kA (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2
             if p.1 == p.2 then -(4 * pp) else -(8 * pp) : Int) : ℝ) : ℂ) *
            ((‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      . simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
        congr 1; dsimp only [u]; rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
      . intro q _ hqp
        have hne : (p.1 == q.1 && p.2 == q.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
        simp [hne]
      . intro hnot; exact absurd hp hnot
    rw [hdiag_sum]
    have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 <= p.2 := by
      ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product]
    have hreal : -4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i <= j then
            ((if i == j then -(4 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j)
              else -(8 * pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j) : Int) : ℝ) *
              (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
          else 0 := by
      have hquad : (nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2 =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) := by
        let fa : Nat -> ℝ := fun i => if i < kA then ‖z i‖ ^ 2 else 0
        let fb : Nat -> ℝ := fun i => if ¬(i < kA) then ‖z i‖ ^ 2 else 0
        have hmul_sum : ∀ f g : Nat -> ℝ, (∑ i ∈ Finset.range m, f i) * (∑ j ∈ Finset.range m, g j) =
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f i * g j := fun f g => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have h1 : A0 ^ 2 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fa i * fa j := by
          rw [sq, hA0_eq, hmul_sum]
        have h2 : A0 * B0 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fa i * fb j := by
          rw [hA0_eq, hB0_eq, hmul_sum]
        have h2b : A0 * B0 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fb i * fa j := by
          rw [h2, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h3 : B0 ^ 2 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fb i * fb j := by
          rw [sq, hB0_eq, hmul_sum]
        have hcomb : (nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2 =
            (nAA : ℝ) * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fa i * fa j) +
            (nAB : ℝ) * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fa i * fb j) +
            (nAB : ℝ) * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fb i * fa j) +
            (nBB : ℝ) * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, fb i * fb j) := by
          rw [← h1, ← h2, ← h2b, ← h3]; ring
        rw [hcomb]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [fa, fb, pPair]
        by_cases hi : i < kA <;> by_cases hj : j < kA <;> simp [hi, hj] <;> ring
      rw [hquad, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
          (-4 : ℝ) * ((pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2)) =
          (if i = j then (-4 : ℝ) * (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) +
          (if i < j then (-4 : ℝ) * (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) +
          (if j < i then (-4 : ℝ) * (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
        intro i _ j _
        rcases lt_trichotomy i j with hlt | rfl | hgt
        . simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]; ring
        . simp; ring
        . simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]; ring
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if j < i then (-4 : ℝ) * (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then (-4 : ℝ) * (pPair kA (nAA : Int) (nAB : Int) (nBB : Int) i j : ℝ) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [pPair_symm]; split_ifs <;> ring
      rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      . simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]; push_cast; ring
      . simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]; push_cast; ring
      . simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    rw [hreal]; push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i <= j <;> by_cases heq : i = j <;> simp [hij, heq]
  have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
      4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) : ℝ) : ℂ) =
      ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g : ℝ) : ℂ) +
      ((-4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hadd, h0, hQ_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold cIntPQ cIntP3; dsimp only [u, z]
  by_cases h1 : (p.1 == q.1 && p.2 == q.2) = true <;> by_cases h2 : (p.1 == p.2) = true <;>
    simp [h1, h2] <;> push_cast <;> ring
private def get3H (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD k []
private def get3G (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD (k - j) []
private def spSortedFrom (lo : Nat) : List (Nat × Int) -> Bool
  | [] => true
  | (k, _) :: rest => decide (lo <= k) && spSortedFrom (k + 1) rest
private lemma evalSp_eq_zero_of_lt {lo k : Nat} {xs : List (Nat × Int)}
    (hs : spSortedFrom lo xs = true) (hk : k < lo) : evalSp xs k = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [evalSp_cons, if_neg (by omega), zero_add]
    exact ih hs.2 (by omega)
private def addBin (x : Int) : List (Option Int) -> List (Option Int)
  | [] => [some x]
  | none :: bs => some x :: bs
  | some y :: bs => none :: addBin (y + x) bs
private def sumBin : List (Option Int) -> Int
  | [] => 0
  | none :: bs => sumBin bs
  | some y :: bs => y + sumBin bs
private lemma sumBin_addBin (x : Int) (bs : List (Option Int)) :
    sumBin (addBin x bs) = x + sumBin bs := by
  induction bs generalizing x with
  | nil => simp [addBin, sumBin]
  | cons b bs ih =>
    cases b with
    | none => simp [addBin, sumBin]
    | some y => simp only [addBin, sumBin, ih (y + x)]; ring
private def dotSpStep (st : List (Nat × Int) × List (Nat × Int) × List (Option Int)) :
    List (Nat × Int) × List (Nat × Int) × List (Option Int) :=
  match st with
  | ((i, a) :: xs, (j, b) :: ys, acc) =>
    if i == j then (xs, ys, addBin (a * b) acc)
    else if i < j then (xs, (j, b) :: ys, acc)
    else ((i, a) :: xs, ys, acc)
  | s => s
private def dotSpPow : Nat -> (List (Nat × Int) × List (Nat × Int) × List (Option Int)) →
    (List (Nat × Int) × List (Nat × Int) × List (Option Int))
  | 0, s => dotSpStep s
  | k + 1, s =>
    match s.1, s.2.1 with
    | [], _ => s
    | _, [] => s
    | _, _ => dotSpPow k (dotSpPow k s)
private def dotSpFuel : Nat -> List (Nat × Int) -> List (Nat × Int) -> Int -> Int
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | n + 1, (i, a) :: xs, (j, b) :: ys, acc =>
    if i == j then dotSpFuel n xs ys (acc + a * b)
    else if i < j then dotSpFuel n xs ((j, b) :: ys) acc
    else dotSpFuel n ((i, a) :: xs) ys acc
private def dotSpM (xs ys : List (Nat × Int)) : Int :=
  match xs, ys with
  | [], _ => 0
  | _, [] => 0
  | _, _ =>
    let r := dotSpPow 9 (xs, ys, [])
    dotSpFuel (r.1.length + r.2.1.length) r.1 r.2.1 (sumBin r.2.2)
private def dotSpInv (K : Nat) (st : List (Nat × Int) × List (Nat × Int) × List (Option Int)) : Prop :=
  ∃ lo, spSortedFrom lo st.1 = true /\ spSortedFrom lo st.2.1 = true ∧
    (∀ p ∈ st.1, p.1 < K) /\ (∀ p ∈ st.2.1, p.1 < K)
private lemma dotSpStep_spec (K : Nat) (st : List (Nat × Int) × List (Nat × Int) × List (Option Int))
    (hinv : dotSpInv K st) :
    dotSpInv K (dotSpStep st) ∧
    sumBin (dotSpStep st).2.2 + ∑ r ∈ Finset.range K, evalSp (dotSpStep st).1 r * evalSp (dotSpStep st).2.1 r =
    sumBin st.2.2 + ∑ r ∈ Finset.range K, evalSp st.1 r * evalSp st.2.1 r := by
  rcases st with ⟨xs, ys, acc⟩
  rcases hinv with ⟨lo, hxs, hys, hxK, hyK⟩
  cases xs with
  | nil => exact ⟨⟨lo, hxs, hys, hxK, hyK⟩, rfl⟩
  | cons p xs =>
    cases ys with
    | nil => exact ⟨⟨lo, hxs, hys, hxK, hyK⟩, rfl⟩
    | cons q ys =>
      rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
      simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hxs hys
      dsimp only [dotSpStep]
      by_cases hij : i = j
      . subst hij; simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨⟨i + 1, hxs.2, hys.2, fun r hr => hxK r (List.mem_cons_of_mem _ hr),
          fun r hr => hyK r (List.mem_cons_of_mem _ hr)⟩, ?_⟩
        have hiK : i ∈ Finset.range K := Finset.mem_range.mpr (hxK (i, a) (List.mem_cons_self ..))
        have hsplit : ∑ r ∈ Finset.range K, evalSp ((i, a) :: xs) r * evalSp ((i, b) :: ys) r =
            a * b + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
          rw [← Finset.add_sum_erase _ _ hiK, ← Finset.add_sum_erase (Finset.range K) (fun r => evalSp xs r * evalSp ys r) hiK]
          have hxi := evalSp_eq_zero_of_lt hxs.2 (Nat.lt_succ_self i)
          have hyi := evalSp_eq_zero_of_lt hys.2 (Nat.lt_succ_self i)
          rw [evalSp_cons, evalSp_cons, if_pos rfl, if_pos rfl, hxi, hyi, add_zero, add_zero, zero_mul, zero_add]
          congr 1; refine Finset.sum_congr rfl fun r hr => ?_
          have hne : i ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
          rw [evalSp_cons, evalSp_cons, if_neg hne, if_neg hne, zero_add, zero_add]
        rw [sumBin_addBin, hsplit]; ring
      . have hbeq : (i == j) = false := beq_false_of_ne hij
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : i < j
        . simp only [hlt, ↓reduceIte]
          have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
            simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
          refine ⟨⟨i + 1, hxs.2, hys', fun r hr => hxK r (List.mem_cons_of_mem _ hr), hyK⟩, ?_⟩
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [evalSp_cons (i, a) xs r]
          by_cases hri : i = r
          . subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
          . dsimp only; rw [if_neg hri, zero_add]
        . simp only [hlt, ↓reduceIte]
          have hgt : j < i := by omega
          have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
            simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
          refine ⟨⟨j + 1, hxs', hys.2, hxK, fun r hr => hyK r (List.mem_cons_of_mem _ hr)⟩, ?_⟩
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [evalSp_cons (j, b) ys r]
          by_cases hrj : j = r
          . subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
          . dsimp only; rw [if_neg hrj, zero_add]
private lemma dotSpPow_spec (K : Nat) (k : Nat) (st : List (Nat × Int) × List (Nat × Int) × List (Option Int))
    (hinv : dotSpInv K st) :
    dotSpInv K (dotSpPow k st) ∧
    sumBin (dotSpPow k st).2.2 + ∑ r ∈ Finset.range K, evalSp (dotSpPow k st).1 r * evalSp (dotSpPow k st).2.1 r =
    sumBin st.2.2 + ∑ r ∈ Finset.range K, evalSp st.1 r * evalSp st.2.1 r := by
  induction k generalizing st with
  | zero => exact dotSpStep_spec K st hinv
  | succ k ih =>
    rcases st with ⟨xs, ys, acc⟩
    cases xs with
    | nil => exact ⟨hinv, rfl⟩
    | cons p xs =>
      cases ys with
      | nil => exact ⟨hinv, rfl⟩
      | cons q ys =>
        dsimp only [dotSpPow]
        rcases ih (p :: xs, q :: ys, acc) hinv with ⟨hinv1, heq1⟩
        rcases ih (dotSpPow k (p :: xs, q :: ys, acc)) hinv1 with ⟨hinv2, heq2⟩
        exact ⟨hinv2, heq2.trans heq1⟩
private lemma dotSpFuel_eq_sum_range (n : Nat) (xs ys : List (Nat × Int)) (acc : Int)
    (lo K : Nat) (hn : xs.length + ys.length <= n)
    (hxs : spSortedFrom lo xs = true) (hys : spSortedFrom lo ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpFuel n xs ys acc = acc + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction n generalizing xs ys acc lo with
  | zero =>
    have hxl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxl; simp [dotSpFuel, evalSp]
  | succ n ih =>
    cases xs with
    | nil => simp [dotSpFuel, evalSp]
    | cons p xs =>
      cases ys with
      | nil => simp [dotSpFuel, evalSp]
      | cons q ys =>
        rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
        simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hxs hys
        simp only [List.length_cons] at hn
        dsimp only [dotSpFuel]
        by_cases hij : i = j
        . subst hij
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih xs ys (acc + a * b) (i + 1) (by omega) hxs.2 hys.2
            (fun r hr => hxK r (List.mem_cons_of_mem _ hr))
            (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
          have hiK : i ∈ Finset.range K := Finset.mem_range.mpr (hxK (i, a) (List.mem_cons_self ..))
          have hsplit : ∑ r ∈ Finset.range K, evalSp ((i, a) :: xs) r * evalSp ((i, b) :: ys) r =
              a * b + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
            rw [← Finset.add_sum_erase _ _ hiK, ← Finset.add_sum_erase (Finset.range K) (fun r => evalSp xs r * evalSp ys r) hiK]
            have hxi := evalSp_eq_zero_of_lt hxs.2 (Nat.lt_succ_self i)
            have hyi := evalSp_eq_zero_of_lt hys.2 (Nat.lt_succ_self i)
            rw [evalSp_cons, evalSp_cons, if_pos rfl, if_pos rfl, hxi, hyi, add_zero, add_zero, zero_mul, zero_add]
            congr 1; refine Finset.sum_congr rfl fun r hr => ?_
            have hne : i ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
            rw [evalSp_cons, evalSp_cons, if_neg hne, if_neg hne, zero_add, zero_add]
          rw [hsplit]; ring
        . have hbeq : (i == j) = false := beq_false_of_ne hij
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < j
          . simp only [hlt, ↓reduceIte]
            have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
            rw [ih xs ((j, b) :: ys) acc (i + 1) (by simp only [List.length_cons]; omega) hxs.2 hys'
              (fun r hr => hxK r (List.mem_cons_of_mem _ hr)) hyK]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (i, a) xs r]
            by_cases hri : i = r
            . subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
            . dsimp only; rw [if_neg hri, zero_add]
          . simp only [hlt, ↓reduceIte]
            have hgt : j < i := by omega
            have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
            rw [ih ((i, a) :: xs) ys acc (j + 1) (by simp only [List.length_cons]; omega) hxs' hys.2 hxK
              (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (j, b) ys r]
            by_cases hrj : j = r
            . subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
            . dsimp only; rw [if_neg hrj, zero_add]
private lemma dotSpM_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpM xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  cases xs with
  | nil => simp [dotSpM, evalSp]
  | cons p xs =>
    cases ys with
    | nil => simp [dotSpM, evalSp]
    | cons q ys =>
      dsimp only [dotSpM]
      rcases dotSpPow_spec K 9 (p :: xs, q :: ys, []) ⟨0, hxs, hys, hxK, hyK⟩ with ⟨⟨lo, hxs', hys', hxK', hyK'⟩, heq⟩
      rw [dotSpFuel_eq_sum_range _ _ _ _ lo K (le_refl _) hxs' hys' hxK' hyK', heq]
      simp [sumBin]
private lemma dotSpM_comm (xs ys : List (Nat × Int))
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true) :
    dotSpM xs ys = dotSpM ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hxK : ∀ p ∈ xs, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hyK : ∀ p ∈ ys, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSpM_eq_sum_range xs ys K hxs hys hxK hyK, dotSpM_eq_sum_range ys xs K hys hxs hyK hxK]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def sp4Sorted (L : List (List (List (List (Nat × Int))))) : Bool :=
  L.all fun a => a.all fun b => b.all fun c => spSortedFrom 0 c
private def maxKeySp4 (L : List (List (List (List (Nat × Int))))) : Nat :=
  L.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) 0
private lemma getD_mem_or_eq {α : Type} (l : List α) (k : Nat) (d : α) :
    l.getD k d = d \/ l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => left; rfl
  | some x => right; exact List.mem_of_getElem? h
private lemma sp4Sorted_get (L : List (List (List (List (Nat × Int))))) (hs : sp4Sorted L = true)
    (a b c : Nat) : spSortedFrom 0 (((L.getD a []).getD b []).getD c []) = true := by
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; rfl
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; rfl
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; rfl
      . unfold sp4Sorted at hs
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs _ ha) _ hb) _ hc
private lemma maxKeySp4_spec (L : List (List (List (List (Nat × Int))))) (a b c : Nat) :
    ∀ p ∈ (((L.getD a []).getD b []).getD c []), p.1 < maxKeySp4 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init <= l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hr := ih (max init (x.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      . exact hr.2 p hm
  have h2 : ∀ (l : List (List (Nat × Int))) (init : Nat),
      init <= l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ d ∈ l, ∀ p ∈ d, p.1 < l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h1 x init; have hxs := ih (x.foldl (fun a3 q => max a3 (q.1 + 1)) init)
      refine ⟨le_trans hx.1 hxs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 p hp) hxs.1
      . exact hxs.2 d hm p hp
  have h3 : ∀ (l : List (List (List (Nat × Int)))) (init : Nat),
      init <= l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ c ∈ l, ∀ d ∈ c, ∀ p ∈ d, p.1 < l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h2 x init
      have hxs := ih (x.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init)
      refine ⟨le_trans hx.1 hxs.1, fun c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 d hd p hp) hxs.1
      . exact hxs.2 c hm d hd p hp
  have h4 : ∀ (l : List (List (List (List (Nat × Int))))) (init : Nat),
      init <= l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init ∧
      ∀ b ∈ l, ∀ c ∈ b, ∀ d ∈ c, ∀ p ∈ d,
        p.1 < l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h3 x init
      have hxs := ih (x.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init)
      refine ⟨le_trans hx.1 hxs.1, fun b hb c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hm
      . exact Nat.lt_of_lt_of_le (hx.2 c hc d hd p hp) hxs.1
      . exact hxs.2 b hm c hc d hd p hp
  rcases getD_mem_or_eq L a [] with ha | ha
  . rw [ha]; intro p hp; simp at hp
  . rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    . rw [hb]; intro p hp; simp at hp
    . rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      . rw [hc]; intro p hp; simp at hp
      . exact (h4 L 0).2 _ ha _ hb _ hc
private def mkDiffTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => subF2Nat x y
private def getDiff (dt : List (List Nat)) (i j : Nat) : Nat :=
  (dt.getD i []).getD j 0
private lemma getDiff_mkDiffTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    getDiff (mkDiffTbl pts) i j = subF2Nat (getDNat pts i) (getDNat pts j) := by
  unfold getDiff mkDiffTbl
  have hi' : i < (pts.map fun x => pts.map fun y => subF2Nat x y).length := by simp [hi]
  have hj' : j < (pts.map fun y => subF2Nat pts[i] y).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def sumRangeIntLin : Nat -> Nat -> (Nat -> Int) -> Int -> Int
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumRangeIntLin k (i + 1) f (acc + f i)
private def sumRangeTree : Nat -> Nat -> Nat -> (Nat -> Int) -> Int
  | 0, k, i, f => if k == 0 then 0 else f i
  | d + 1, k, i, f =>
    if k == 0 then 0
    else if k == 1 then f i
    else
      let h := k / 2
      sumRangeTree d h i f + sumRangeTree d (k - h) (i + h) f
private def sumRangeInt (k i : Nat) (f : Nat -> Int) (acc : Int) : Int :=
  if k <= 16 then acc + sumRangeTree 4 k i f
  else sumRangeIntLin k i f acc
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (i + 1) f
private lemma sumRangeIntLin_eq (k i : Nat) (f : Nat -> Int) (acc : Int) :
    sumRangeIntLin k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  induction k generalizing i acc with
  | zero => simp [sumRangeIntLin]
  | succ k ih =>
    simp only [sumRangeIntLin, ih (i + 1) (acc + f i), Finset.sum_range_succ']
    have hshift : ∀ d, i + 1 + d = i + (d + 1) := fun d => by omega
    simp_rw [hshift]; simp only [add_zero]; ring
private lemma sumRangeTree_eq (d k i : Nat) (f : Nat -> Int) (hk : k <= 2 ^ d) :
    sumRangeTree d k i f = ∑ j ∈ Finset.range k, f (i + j) := by
  induction d generalizing k i with
  | zero =>
    have h01 : k = 0 \/ k = 1 := by simp at hk; omega
    rcases h01 with rfl | rfl <;> simp [sumRangeTree]
  | succ d ih =>
    unfold sumRangeTree
    by_cases hk0 : k = 0
    . subst hk0; simp
    . rw [if_neg (by rw [beq_false_of_ne hk0]; decide)]
      by_cases hk1 : k = 1
      . subst hk1; simp
      . rw [if_neg (by rw [beq_false_of_ne hk1]; decide)]
        have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have hh1 : k / 2 <= 2 ^ d := by omega
        have hh2 : k - k / 2 <= 2 ^ d := by omega
        dsimp only
        rw [ih (k / 2) i hh1, ih (k - k / 2) (i + k / 2) hh2]
        have hadd : k / 2 + (k - k / 2) = k := by omega
        conv_rhs => rw [← hadd, Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun j _ => by congr 1; omega
private lemma sumRangeInt_eq (k i : Nat) (f : Nat -> Int) (acc : Int) :
    sumRangeInt k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  unfold sumRangeInt
  split_ifs with hk
  . rw [sumRangeTree_eq 4 k i f (by omega)]
  . exact sumRangeIntLin_eq k i f acc
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih (i + 1)]
    constructor
    . rintro ⟨h0, hr⟩ x hge hlt
      by_cases hx : x = i
      . subst hx; exact h0
      . exact hr x (by omega) (by omega)
    . intro h; exact ⟨h i (le_refl _) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
private def cIntP3Fast (dt : List (List Nat)) (kA : Nat) (L q_den nAA nAB nBB : Int)
    (p0 p1 q0 q1 : Nat) : Int :=
  let hit (i j k l : Nat) : Int :=
    let d1 := getDiff dt i j
    if d1 != 0 && d1 == getDiff dt k l then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  if p0 == q0 && p1 == q1 then
    let pp := pPair kA nAA nAB nBB p0 p1
    if p0 == p1 then ex + (q_den - 4 * pp) else ex - 8 * pp
  else ex
private lemma cIntP3Fast_eq_cIntP3 (pts : List Nat) (kA nAA nAB nBB q_den : Nat)
    (p0 p1 q0 q1 : Nat) (hp0 : p0 < pts.length) (hp1 : p1 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) :
    cIntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int)
      p0 p1 q0 q1 = cIntP3 pts kA nAA nAB nBB q_den p0 p1 q0 q1 := by
  unfold cIntP3Fast cIntP3
  have hd : ∀ a b, a < pts.length -> b < pts.length →
      getDiff (mkDiffTbl pts) a b = subF2Nat (getDNat pts a) (getDNat pts b) :=
    fun a b ha hb => getDiff_mkDiffTbl pts a b ha hb
  dsimp only
  simp only [hd p0 q0 hp0 hq0, hd q0 p0 hq0 hp0, hd p0 q1 hp0 hq1, hd q1 p0 hq1 hp0,
    hd p1 q0 hp1 hq0, hd q0 p1 hq0 hp1, hd p1 q1 hp1 hq1, hd q1 p1 hq1 hp1]
  split_ifs <;> ring
private def c3IntP3Fast (dt : List (List Nat)) (kA : Nat) (L q_den nAA nAB nBB : Int)
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (s a0 a1 : Nat) : Int :=
    let r0 := if s == q0 then cIntP3Fast dt kA L q_den nAA nAB nBB a0 a1 q1 q2 else 0
    let r1 := if q1 != q0 && s == q1 then cIntP3Fast dt kA L q_den nAA nAB nBB a0 a1 q0 q2 else 0
    let r2 := if q2 != q1 && s == q2 then cIntP3Fast dt kA L q_den nAA nAB nBB a0 a1 q0 q1 else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spH2Fast (LH : List (List (List (List (Nat × Int)))))
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (k x y : Nat) : Int :=
    let r0 := dotSpM (get3H LH q1 q2 k) (get3H LH x y q0)
    let r1 := if q1 != q0 then dotSpM (get3H LH q0 q2 k) (get3H LH x y q1) else 0
    let r2 := if q2 != q1 then dotSpM (get3H LH q0 q1 k) (get3H LH x y q2) else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spHerm2P3CheckOne (dt : List (List Nat)) (m kA : Nat) (L q_den nAA nAB nBB S2 T2 : Int)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 p2 : Nat) : Bool :=
  let lgp := get3G LG p0 p1 p2
  let rPP : Int := T2 * (S2 * c3IntP3Fast dt kA L q_den nAA nAB nBB p0 p1 p2 p0 p1 p2 - spH2Fast LH p0 p1 p2 p0 p1 p2) - dotSpM lgp lgp
  let offSum : Int :=
    sumRangeInt m 0 (fun q0 =>
      sumRangeInt (m - q0) q0 (fun q1 =>
        sumRangeInt (m - q1) q1 (fun q2 =>
          if p0 == q0 && p1 == q1 && p2 == q2 then 0
          else
            let rPQ : Int := T2 * (S2 * c3IntP3Fast dt kA L q_den nAA nAB nBB p0 p1 p2 q0 q1 q2 - spH2Fast LH p0 p1 p2 q0 q1 q2) - dotSpM lgp (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ) 0) 0) 0
  rPP >= offSum
private def h2cP3 (pts : List Nat) (kA nAA nAB nBB q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 : Nat) : Bool :=
  ptsValid pts && !pts.isEmpty && q_den > 0 && S > 0 && T > 0 &&
  let dt := mkDiffTbl pts
  let m := pts.length
  let L : Int := 4 * (q_den : Int)
  let qI : Int := (q_den : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  allRangeBool (m - p1) p1 (fun p2 =>
    spHerm2P3CheckOne dt m kA L qI (nAA : Int) (nAB : Int) (nBB : Int) S2 T2 LH LG p0 p1 p2)
private def triplesSet (m : Nat) : Finset (Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2
private def sort3 (s a b : Nat) : Nat × Nat × Nat :=
  if s <= a then (s, a, b)
  else if s <= b then (a, s, b)
  else (a, b, s)
private lemma mem_triplesSet_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2 /\ t.2.2 < m := by
  unfold triplesSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma sum_triplesSet_eq {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat -> Nat -> Nat -> M) :
    ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ d1 ∈ Finset.range (m - q0), ∑ d2 ∈ Finset.range (m - (q0 + d1)),
        F q0 (q0 + d1) (q0 + d1 + d2) := by
  have h1 : ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ q1 ∈ Finset.range m, ∑ q2 ∈ Finset.range m,
        if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0 := by
    unfold triplesSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun q0 hq0 => ?_
  have hq0m : q0 < m := Finset.mem_range.mp hq0
  have hinner : ∀ q1 ∈ Finset.range m,
      (∑ q2 ∈ Finset.range m, if q0 <= q1 /\ q1 <= q2 then F q0 q1 q2 else 0) =
      if q0 <= q1 then ∑ d2 ∈ Finset.range (m - q1), F q0 q1 (q1 + d2) else 0 := by
    intro q1 hq1
    have hq1m : q1 < m := Finset.mem_range.mp hq1
    by_cases h01 : q0 <= q1
    . simp only [h01, true_and, ↓reduceIte]
      have hfil : (∑ q2 ∈ Finset.range m, if q1 <= q2 then F q0 q1 q2 else 0) =
          ∑ q2 ∈ (Finset.range m).filter (fun q2 => q1 <= q2), F q0 q1 q2 := (Finset.sum_filter _ _).symm
      rw [hfil]
      refine Finset.sum_bij (fun q2 _ => q2 - q1) (fun q2 hq2 => ?_) (fun a ha b hb h => ?_)
        (fun d hd => ⟨q1 + d, ?_, by omega⟩) (fun q2 hq2 => ?_)
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2 ⊢; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      . simp only [Finset.mem_filter, Finset.mem_range] at hq2; congr 1; omega
    . simp only [h01, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q1 _ => q1 - q0) (fun q1 hq1 => ?_) (fun a ha b hb h => ?_)
    (fun d hd => ⟨q0 + d, ?_, by omega⟩) (fun q1 hq1 => ?_)
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1 ⊢; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
  . simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  . simp only [Finset.mem_filter, Finset.mem_range] at hq1
    have hqeq : q0 + (q1 - q0) = q1 := by omega
    rw [hqeq]
private lemma sum_s_pair_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (G : Nat -> Nat -> Nat -> M) :
    (∑ s ∈ Finset.range m, ∑ p ∈ (pairsList m).toFinset, G s p.1 p.2) =
    ∑ t ∈ triplesSet m,
      (G t.1 t.2.1 t.2.2 +
       (if t.2.1 ≠ t.1 then G t.2.1 t.1 t.2.2 else 0) +
       (if t.2.2 ≠ t.2.1 then G t.2.2 t.1 t.2.1 else 0)) := by
  have hPset : (pairsList m).toFinset = (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2 := by
    ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [hPset]
  let P := (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 <= p.2
  rw [← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range m ×ˢ P, sort3 x.1 x.2.1 x.2.2 ∈ triplesSet m := by
    intro x hx; rcases x with ⟨s, ⟨a, b⟩⟩
    simp only [Finset.mem_product, Finset.mem_range, P, Finset.mem_filter] at hx
    rw [mem_triplesSet_iff]; dsimp only [sort3]; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
  rw [mem_triplesSet_iff] at hp; dsimp only at hp
  rcases hp with ⟨h01, h12, h2m⟩
  have hmem_fib : ∀ s a b, (s, (a, b)) ∈ (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) ↔
      (s = p0 /\ a = p1 /\ b = p2) \/ (s = p1 /\ a = p0 /\ b = p2) \/ (s = p2 /\ a = p0 /\ b = p1) := by
    intro s a b
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    . rintro ⟨⟨hs, ⟨ha, hb⟩, hab⟩, hsort⟩
      unfold sort3 at hsort
      split_ifs at hsort with h1 h2
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      . rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    . rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h12⟩, ?_⟩; unfold sort3; simp [h01]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, by omega⟩, ?_⟩; unfold sort3
        by_cases heq : s = a
        . rw [heq]; simp
        . have hlt : ¬(s <= a) := by omega
          simp [hlt, h12]
      . refine ⟨⟨by omega, ⟨by omega, by omega⟩, h01⟩, ?_⟩; unfold sort3
        by_cases h1 : s <= a
        . have e1 : a = b := by omega
          have e2 : b = s := by omega
          rw [e1, e2]; simp
        . by_cases h2 : s <= b
          . have e2 : b = s := by omega
            rw [e2]; simp [h1]
          . simp [h1, h2]
  by_cases e01 : p1 = p0 <;> by_cases e12 : p2 = p1
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) = {(p0, (p1, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12, e01]; tauto
    rw [hfib, Finset.sum_singleton]; simp [e12, e01]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e01]; tauto
    have hne : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (by have := (Prod.mk.inj h).1; omega)
    have he20 : p2 ≠ p0 := by omega
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, he20]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12]; tauto
    have hne : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, e12]
  . have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩
      rw [hmem_fib, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    have hne1 : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    have hne2 : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => by have := (Prod.mk.inj h).1; omega
    have hne3 : (p1, (p0, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    simp only [e01, e12, ne_eq, not_false_eq_true, ↓reduceIte, add_assoc]
private lemma sum3x3_symm (F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int)
    (hs : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1)
    (p0 p1 p2 q0 q1 q2 : Nat) :
    let row (s a0 a1 : Nat) : Int :=
      F s a0 a1 q0 q1 q2 +
      (if (q1 != q0) = true then F s a0 a1 q1 q0 q2 else 0) +
      (if (q2 != q1) = true then F s a0 a1 q2 q0 q1 else 0)
    let col (r b0 b1 : Nat) : Int :=
      F r b0 b1 p0 p1 p2 +
      (if (p1 != p0) = true then F r b0 b1 p1 p0 p2 else 0) +
      (if (p2 != p1) = true then F r b0 b1 p2 p0 p1 else 0)
    row p0 p1 p2 + (if (p1 != p0) = true then row p1 p0 p2 else 0) +
      (if (p2 != p1) = true then row p2 p0 p1 else 0) =
    col q0 q1 q2 + (if (q1 != q0) = true then col q1 q0 q2 else 0) +
      (if (q2 != q1) = true then col q2 q0 q1 else 0) := by
  dsimp only
  rw [hs p0 p1 p2 q0 q1 q2, hs p0 p1 p2 q1 q0 q2, hs p0 p1 p2 q2 q0 q1,
    hs p1 p0 p2 q0 q1 q2, hs p1 p0 p2 q1 q0 q2, hs p1 p0 p2 q2 q0 q1,
    hs p2 p0 p1 q0 q1 q2, hs p2 p0 p1 q1 q0 q2, hs p2 p0 p1 q2 q0 q1]
  by_cases hp1 : (p1 != p0) = true <;> by_cases hp2 : (p2 != p1) = true <;>
    by_cases hq1 : (q1 != q0) = true <;> by_cases hq2 : (q2 != q1) = true <;>
    simp only [hp1, hp2, hq1, hq2, Bool.false_eq_true, ↓reduceIte] <;> ring
private lemma c3IntP3Fast_symm (pts : List Nat) (kA nAA nAB nBB q_den : Nat)
    (p0 p1 p2 q0 q1 q2 : Nat)
    (hp0 : p0 < pts.length) (hp1 : p1 < pts.length) (hp2 : p2 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) (hq2 : q2 < pts.length) :
    c3IntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int)
      p0 p1 p2 q0 q1 q2 =
    c3IntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int)
      q0 q1 q2 p0 p1 p2 := by
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun s a0 a1 r b0 b1 =>
    if s == r then cIntP3 pts kA nAA nAB nBB q_den a0 a1 b0 b1 else 0
  have hF_sym : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1 := fun s a0 a1 r b0 b1 => by
    dsimp only [F]
    by_cases hsr : s = r
    . subst hsr; simp [cIntP3_symm]
    . have h1 : (s == r) = false := beq_false_of_ne hsr
      have h2 : (r == s) = false := beq_false_of_ne (Ne.symm hsr)
      simp [h1, h2]
  have heq_side : ∀ a0 a1 a2 b0 b1 b2,
      a0 < pts.length -> a1 < pts.length -> a2 < pts.length →
      b0 < pts.length -> b1 < pts.length -> b2 < pts.length →
      c3IntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int)
        a0 a1 a2 b0 b1 b2 =
      (F a0 a1 a2 b0 b1 b2 + (if (b1 != b0) = true then F a0 a1 a2 b1 b0 b2 else 0) +
        (if (b2 != b1) = true then F a0 a1 a2 b2 b0 b1 else 0)) +
      (if (a1 != a0) = true then
        F a1 a0 a2 b0 b1 b2 + (if (b1 != b0) = true then F a1 a0 a2 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a1 a0 a2 b2 b0 b1 else 0) else 0) +
      (if (a2 != a1) = true then
        F a2 a0 a1 b0 b1 b2 + (if (b1 != b0) = true then F a2 a0 a1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a2 a0 a1 b2 b0 b1 else 0) else 0) := by
    intro a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have hone : ∀ s x0 x1, x0 < pts.length -> x1 < pts.length →
        (if (s == b0) = true then cIntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int) x0 x1 b1 b2 else 0) +
        (if (b1 != b0 && s == b1) = true then cIntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int) x0 x1 b0 b2 else 0) +
        (if (b2 != b1 && s == b2) = true then cIntP3Fast (mkDiffTbl pts) kA (4 * (q_den : Int)) (q_den : Int) (nAA : Int) (nAB : Int) (nBB : Int) x0 x1 b0 b1 else 0) =
        F s x0 x1 b0 b1 b2 + (if (b1 != b0) = true then F s x0 x1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F s x0 x1 b2 b0 b1 else 0) := by
      intro s x0 x1 hx0 hx1
      rw [cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den x0 x1 b1 b2 hx0 hx1 hb1 hb2,
        cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den x0 x1 b0 b2 hx0 hx1 hb0 hb2,
        cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den x0 x1 b0 b1 hx0 hx1 hb0 hb1]
      dsimp only [F]
      by_cases h1 : (b1 != b0) = true <;> by_cases h2 : (b2 != b1) = true <;>
        simp [h1, h2]
    unfold c3IntP3Fast; dsimp only
    rw [hone a0 a1 a2 ha1 ha2, hone a1 a0 a2 ha0 ha2, hone a2 a0 a1 ha0 ha1]
  rw [heq_side p0 p1 p2 q0 q1 q2 hp0 hp1 hp2 hq0 hq1 hq2,
    heq_side q0 q1 q2 p0 p1 p2 hq0 hq1 hq2 hp0 hp1 hp2]
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spH2Fast_symm (LH : List (List (List (List (Nat × Int)))))
    (hs : sp4Sorted LH = true) (p0 p1 p2 q0 q1 q2 : Nat) :
    spH2Fast LH p0 p1 p2 q0 q1 q2 = spH2Fast LH q0 q1 q2 p0 p1 p2 := by
  let F : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Int := fun k x y s i j =>
    dotSpM (get3H LH i j k) (get3H LH x y s)
  have hF_sym : ∀ k x y s i j, F k x y s i j = F s i j k x y := fun k x y s i j =>
    dotSpM_comm _ _ (sp4Sorted_get LH hs i (j - i) k) (sp4Sorted_get LH hs x (y - x) s)
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spHerm2P3_of_allIJ (pts : List Nat) (kA nAA nAB nBB q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int)))))
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
      h2cP3 pts kA nAA nAB nBB q_den S T LH LG p0 p1 = true)
    (g : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0) :
    let A0 := AvalOn (setOfPts (pts.take kA)) g
    let B0 := Aval g - A0
    extraG g + (1 / 4 : ℝ) * Bval g ≥
      ((nAA : ℝ) / (q_den : ℝ)) * A0 ^ 2 +
      2 * ((nAB : ℝ) / (q_den : ℝ)) * A0 * B0 +
      ((nBB : ℝ) / (q_den : ℝ)) * B0 ^ 2 := by
  intro A0 B0
  have hA_nn : 0 <= Aval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0_nn : 0 <= A0 := AvalOn_nonneg _ g
  have hA0_le : A0 <= Aval g := AvalOn_le_Aval _ g
  by_cases hA0 : Aval g = 0
  . have hA0z : A0 = 0 := le_antisymm (hA0_le.trans (le_of_eq hA0)) hA0_nn
    have hB0z : B0 = 0 := by dsimp only [B0]; linarith
    rw [hA0z, hB0z]; have hB_nn : 0 <= Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_nn : 0 <= extraG g := extraG_nonneg g; linarith
  have hA_pos : 0 < Aval g := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hne_pts : pts.length > 0 := by
    by_contra h0; push Not at h0
    have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hA0; unfold Aval; refine Finset.sum_eq_zero fun x _ => ?_
    have : g x = 0 := hsupp x (by simp [hnil, setOfPts])
    simp [this]
  have h00 := hall 0 hne_pts 0 (le_refl _) hne_pts
  simp only [h2cP3, Bool.and_eq_true, decide_eq_true_eq] at h00
  rcases h00 with ⟨⟨⟨⟨⟨hvalid, _⟩, hq_pos⟩, hS_pos⟩, hT_pos⟩, _⟩
  simp only [Bool.and_eq_true] at hsort
  rcases hsort with ⟨hsLH, hsLG⟩
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let dt := mkDiffTbl pts
  let L : Int := 4 * (q_den : Int)
  let qI : Int := (q_den : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let z : Nat -> ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u2 : Nat × Nat -> ℂ := fun p => z p.1 * z p.2
  let u3 : Nat × Nat × Nat -> ℂ := fun t => z t.1 * z t.2.1 * z t.2.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let Tset : Finset (Nat × Nat × Nat) := triplesSet m
  have hPhi_eq := phi_eq_cIntP3 pts kA nAA nAB nBB q_den hvalid g hsupp
  have hAval_C : ((Aval g : ℝ) : ℂ) = ∑ s ∈ Finset.range m, z s * star (z s) := by
    have hsub : ∑ x ∈ setOfPts pts, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPhi3_eq :
      ((Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
        4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2)) : ℝ) : ℂ) =
        ∑ p ∈ Tset, ∑ q ∈ Tset,
          ((c3IntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q) := by
    rw [Complex.ofReal_mul, hAval_C, hPhi_eq, Finset.sum_mul]
    have hstep1 :
        (∑ s ∈ Finset.range m, z s * star (z s) *
          ∑ p' ∈ Pset, ∑ q' ∈ Pset, ((cIntP3 pts kA nAA nAB nBB q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) * u2 p' * star (u2 q')) =
        ∑ s ∈ Finset.range m, ∑ p' ∈ Pset, ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntP3 pts kA nAA nAB nBB q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            (z s * u2 (p'.1, p'.2)) * star (z r * u2 q') := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_eq_single s]
      . rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
        dsimp only [u2]; rw [if_pos rfl, star_mul, star_mul, star_mul]; ring
      . intro r _ hrs; refine Finset.sum_eq_zero fun q' _ => by rw [if_neg hrs.symm]; ring
      . intro hn; exact absurd hs hn
    rw [hstep1]
    rw [sum_s_pair_regroup m (fun s a0 a1 =>
      ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
        (if s = r then ((cIntP3 pts kA nAA nAB nBB q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
          (z s * u2 (a0, a1)) * star (z r * u2 q'))]
    refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
    rw [mem_triplesSet_iff] at hp; dsimp only at hp
    have hu3_p : ∀ s a0 a1, (s = p0 /\ a0 = p1 /\ a1 = p2) \/ (s = p1 /\ a0 = p0 /\ a1 = p2) \/ (s = p2 /\ a0 = p0 /\ a1 = p1) →
        z s * u2 (a0, a1) = u3 (p0, p1, p2) := by
      rintro s a0 a1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> dsimp only [u2, u3] <;> ring
    have hreg_q : ∀ s a0 a1, a0 < m -> a1 < m →
        (∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntP3 pts kA nAA nAB nBB q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            u3 (p0, p1, p2) * star (z r * u2 q')) =
        ∑ q ∈ Tset,
          (((if s == q.1 then cIntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) a0 a1 q.2.1 q.2.2 else 0) +
            (if q.2.1 != q.1 && s == q.2.1 then cIntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) a0 a1 q.1 q.2.2 else 0) +
            (if q.2.2 != q.2.1 && s == q.2.2 then cIntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) a0 a1 q.1 q.2.1 else 0) : Int) : ℝ) *
            u3 (p0, p1, p2) * star (u3 q) := by
      intro s a0 a1 ha0 ha1
      have hq_eta : ∀ r q', star (z r * u2 q') = star (z r * u2 (q'.1, q'.2)) := fun _ _ => rfl
      simp_rw [hq_eta]
      rw [sum_s_pair_regroup m (fun r b0 b1 =>
        (if s = r then ((cIntP3 pts kA nAA nAB nBB q_den a0 a1 b0 b1 : ℝ) : ℂ) else 0) *
          u3 (p0, p1, p2) * star (z r * u2 (b0, b1)))]
      refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ hq => ?_
      rw [mem_triplesSet_iff] at hq; dsimp only at hq
      have hq_0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      rw [hq_0, hq_1, hq_2,
        cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den a0 a1 q1 q2 ha0 ha1 (by omega) (by omega),
        cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den a0 a1 q0 q2 ha0 ha1 (by omega) (by omega),
        cIntP3Fast_eq_cIntP3 pts kA nAA nAB nBB q_den a0 a1 q0 q1 ha0 ha1 (by omega) (by omega)]
      have hq_case : ∀ (x y z : Int) (u : ℂ),
          ((if s = q0 then ((x : ℝ) : ℂ) else 0) * u +
           (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) +
           (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0)) =
          (((if s == q0 then x else 0) + (if q1 != q0 && s == q1 then y else 0) +
            (if q2 != q1 && s == q2 then z else 0) : Int) : ℝ) * u := by
        intro x y z u
        have h1 : (if s = q0 then ((x : ℝ) : ℂ) else 0) * u =
            (((if s == q0 then x else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases e0 : s = q0 <;> simp [e0]
        have h2 : (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) =
            (((if q1 != q0 && s == q1 then y else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d01 : q1 = q0 <;> by_cases e1 : s = q1 <;> simp [d01, e1]
        have h3 : (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0) =
            (((if q2 != q1 && s == q2 then z else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d12 : q2 = q1 <;> by_cases e2 : s = q2 <;> simp [d12, e2]
        rw [h1, h2, h3]; push_cast; ring
      have hmul_assoc : ∀ (a b c : ℂ), a * b * c = a * (b * c) := fun _ _ _ => mul_assoc _ _ _
      simp_rw [hmul_assoc]
      exact hq_case (cIntP3 pts kA nAA nAB nBB q_den a0 a1 q1 q2) (cIntP3 pts kA nAA nAB nBB q_den a0 a1 q0 q2)
        (cIntP3 pts kA nAA nAB nBB q_den a0 a1 q0 q1) (u3 (p0, p1, p2) * star (u3 (q0, q1, q2)))
    have h0' : ∀ r q', (if p0 = r then ((cIntP3 pts kA nAA nAB nBB q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p0 * u2 (p1, p2)) * star (z r * u2 q') =
        (if p0 = r then ((cIntP3 pts kA nAA nAB nBB q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p0 p1 p2 (Or.inl ⟨rfl, rfl, rfl⟩)]
    have h1' : ∀ r q', (if p1 = r then ((cIntP3 pts kA nAA nAB nBB q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p1 * u2 (p0, p2)) * star (z r * u2 q') =
        (if p1 = r then ((cIntP3 pts kA nAA nAB nBB q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p1 p0 p2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
    have h2' : ∀ r q', (if p2 = r then ((cIntP3 pts kA nAA nAB nBB q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p2 * u2 (p0, p1)) * star (z r * u2 q') =
        (if p2 = r then ((cIntP3 pts kA nAA nAB nBB q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p2 p0 p1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))]
    simp_rw [h0', h1', h2']
    rw [hreg_q p0 p1 p2 (by omega) (by omega)]
    by_cases d01 : p1 = p0
    . by_cases d12 : p2 = p1
      . subst d01; subst d12
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntP3Fast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      . have d20 : p2 ≠ p0 := by omega
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_neg (by simp [d01]), add_zero, if_pos d12, hr2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntP3Fast
        simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
    . by_cases d12 : p2 = p1
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        rw [if_pos d01, if_neg (by simp [d12]), add_zero, hr1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntP3Fast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_pos d01, if_pos d12, hr1, hr2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntP3Fast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
  have hLH_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KH := maxKeySp4 LH
    let v3 : Nat × Nat -> Nat -> ℂ := fun ab k => star (z ab.1) * star (z ab.2) * z k
    have hreg :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s)) := by
      have hv3_eq : ∀ ij xy : Nat × Nat, ∀ k s : Nat,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (v3 ij k * star (v3 xy s)) =
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (z k * u2 (xy.1, xy.2)) * star (z s * u2 (ij.1, ij.2)) := fun ij xy k s => by
        dsimp only [v3, u2]; rw [star_mul, star_mul, star_mul, star_mul, star_star, star_star]; ring
      simp_rw [hv3_eq]
      symm
      rw [sum_s_pair_regroup m (fun k x y =>
        ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
            (z k * u2 (x, y)) * star (z s * u2 (ij.1, ij.2)))]
      refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
      rw [mem_triplesSet_iff] at hp; dsimp only at hp
      have hreg_q : ∀ k x y,
          (∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
            ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (z s * u2 (ij.1, ij.2))) =
          ∑ q ∈ Tset,
            (((dotSpM (get3H LH q.2.1 q.2.2 k) (get3H LH x y q.1) +
               (if q.2.1 != q.1 then dotSpM (get3H LH q.1 q.2.2 k) (get3H LH x y q.2.1) else 0) +
               (if q.2.2 != q.2.1 then dotSpM (get3H LH q.1 q.2.1 k) (get3H LH x y q.2.2) else 0) : Int) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (u3 q) := by
        intro k x y
        rw [sum_s_pair_regroup m (fun s i j =>
          ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) *
            u3 (p0, p1, p2) * star (z s * u2 (i, j)))]
        refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ _ => ?_
        have hq0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        rw [hq0, hq1, hq2]
        by_cases d12 : q2 = q1
        . subst d12
          simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases d01 : q2 = q0
          . subst d01; simp only [not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          . simp only [d01, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]; push_cast; ring
        . simp only [d12, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
          by_cases d01 : q1 = q0
          . simp only [d01, not_true_eq_false, ↓reduceIte, add_zero]; push_cast; ring
          . simp only [d01, not_false_eq_true, ↓reduceIte]; push_cast; ring
      have hp0 : z p0 * u2 (p1, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp1 : z p1 * u2 (p0, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp2 : z p2 * u2 (p0, p1) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      simp_rw [hp0, hp1, hp2]
      rw [hreg_q p0 p1 p2]
      by_cases d01 : p1 = p0
      . by_cases d12 : p2 = p1
        . subst d01; subst d12
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        . have d20 : p2 ≠ p0 := by omega
          rw [if_neg (by simp [d01]), add_zero, if_pos d12, hreg_q p2 p0 p1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      . by_cases d12 : p2 = p1
        . rw [if_pos d01, if_neg (by simp [d12]), add_zero, hreg_q p1 p0 p2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
        . rw [if_pos d01, if_pos d12, hreg_q p1 p0 p2, hreg_q p2 p0 p1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
    rw [hreg]
    have hdot : ∀ i j k x y s,
        ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KH,
            ((evalSp (get3H LH i j k) r : ℝ) : ℂ) * ((evalSp (get3H LH x y s) r : ℝ) : ℂ) := by
      intro i j k x y s; unfold get3H
      rw [dotSpM_eq_sum_range _ _ KH (sp4Sorted_get LH hsLH i (j - i) k)
        (sp4Sorted_get LH hsLH x (y - x) s) (maxKeySp4_spec LH i (j - i) k) (maxKeySp4_spec LH x (y - x) s)]
      push_cast; rfl
    have hgram :
        (∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ k ∈ Finset.range m, ∑ ij ∈ Pset,
            ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ r ∈ Finset.range KH, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            have hsw : (∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                  star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s)) =
              ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                  (v3 ij k * star (v3 xy s)) := by
              have h1 : ∀ ij ∈ Pset,
                  ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                    star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s) =
                  ∑ s ∈ Finset.range m, ∑ xy ∈ Pset,
                    ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                      (v3 ij k * star (v3 xy s)) := by
                intro ij _; rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
                rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => ?_
                rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              calc _ = ∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ∑ ij ∈ Pset, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
            exact hsw
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  have hLG_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KG := maxKeySp4 LG
    have hdot : ∀ p q : Nat × Nat × Nat,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KG,
            ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) *
            ((evalSp (get3G LG q.1 q.2.1 q.2.2) r : ℝ) : ℂ) := by
      intro p q; unfold get3G
      rw [dotSpM_eq_sum_range _ _ KG (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
        (maxKeySp4_spec LG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (maxKeySp4_spec LG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))]
      push_cast; rfl
    have hgram :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Tset, ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) * u3 p‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Tset, ∑ r ∈ Finset.range KG, ∑ q ∈ Tset, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Tset, ∑ q ∈ Tset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  let R3 : Nat × Nat × Nat -> Nat × Nat × Nat -> Int := fun p q =>
    T2 * (S2 * c3IntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 -
      spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) -
      dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2)
  have hR_nn : 0 <= (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    refine diag_dom_herm_nonneg Tset (fun p q => (R3 p q : ℝ)) ?_ ?_ u3
    . intro p hp q hq
      rw [mem_triplesSet_iff] at hp hq
      congr 1; dsimp only [R3, dt, L, qI]
      rw [c3IntP3Fast_symm pts kA nAA nAB nBB q_den p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        spH2Fast_symm LH hsLH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2]
      congr 1; unfold get3G
      exact dotSpM_comm _ _ (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
          (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
    . intro p hp
      rw [mem_triplesSet_iff] at hp
      have hij := hall p.1 (by omega) p.2.1 hp.1 (by omega)
      simp only [h2cP3, Bool.and_eq_true, decide_eq_true_eq] at hij
      have hone := (allRangeBool_iff (m - p.2.1) p.2.1 _).mp hij.2 p.2.2 hp.2.1 (by omega)
      simp only [spHerm2P3CheckOne, decide_eq_true_eq] at hone
      have hoff_eq :
          sumRangeInt m 0 (fun q0 =>
            sumRangeInt (m - q0) q0 (fun q1 =>
              sumRangeInt (m - q1) q1 (fun q2 =>
                if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then 0
                else
                  let rPQ : Int := T2 * (S2 * c3IntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2.1 p.2.2 q0 q1 q2 -
                    spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
                  if rPQ < 0 then -rPQ else rPQ) 0) 0) 0 =
          ∑ q ∈ Tset.erase p, |R3 p q| := by
        simp_rw [sumRangeInt_eq, zero_add]
        rw [← sum_triplesSet_eq m (fun q0 q1 q2 =>
          if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then (0 : Int)
          else
            let rPQ : Int := T2 * (S2 * c3IntP3Fast dt kA L qI (nAA : Int) (nAB : Int) (nBB : Int) p.1 p.2.1 p.2.2 q0 q1 q2 -
              spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ)]
        rw [← Finset.add_sum_erase Tset _ (mem_triplesSet_iff m p |>.mpr hp)]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hbf : (p.1 == q.1 && p.2.1 == q.2.1 && p.2.2 == q.2.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra hc; push Not at hc
          exact hne (Prod.ext hc.1.1.symm (Prod.ext hc.1.2.symm hc.2.symm))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : R3 p q < 0
        . dsimp only [R3] at hneg ⊢; rw [if_pos hneg, abs_of_neg hneg]
        . dsimp only [R3] at hneg ⊢; rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hint : (∑ q ∈ Tset.erase p, |R3 p q|) <= R3 p p := by
        dsimp only [m, dt, L, qI, S2, T2, R3] at hoff_eq hone ⊢
        rwa [hoff_eq] at hone
      have hreal : ((∑ q ∈ Tset.erase p, |R3 p q| : Int) : ℝ) <= (R3 p p : ℝ) := by exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal
  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
          4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2))) =
      (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
            4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2))) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)) := by
      rw [Complex.ofReal_mul, hPhi3_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [R3, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre; exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) <= (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi3_nn : 0 <= Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
      4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2)) := by
    have hprod_nn : 0 <= (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
          4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2))) := by
      rw [hident]; nlinarith
    nlinarith
  have hPhi_nn : 0 <= 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g -
      4 * ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) := by
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2 ≤
      (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by linarith
  calc ((nAA : ℝ) / (q_den : ℝ)) * A0 ^ 2 +
        2 * ((nAB : ℝ) / (q_den : ℝ)) * A0 * B0 +
        ((nBB : ℝ) / (q_den : ℝ)) * B0 ^ 2
      = ((nAA : ℝ) * A0 ^ 2 + 2 * (nAB : ℝ) * A0 * B0 + (nBB : ℝ) * B0 ^ 2) / (q_den : ℝ) := by ring
    _ <= ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
private abbrev L2C := List (List (Nat × Int))
private abbrev L2R := List L2C
private abbrev L2M := List L2R
private def triplesList (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap fun a =>
    (List.range (m - a)).flatMap fun d1 =>
      (List.range (m - (a + d1))).map fun d2 => (a, a + d1, a + d1 + d2)
private lemma mem_triplesList_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesList m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2 /\ t.2.2 < m := by
  rcases t with ⟨x, y, z⟩
  unfold triplesList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨a, ha, d1, hd1, d2, hd2, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    omega
  . rintro ⟨h1, h2, h3⟩
    have hxy : x + (y - x) = y := by omega
    have hyz : y + (z - y) = z := by omega
    exact ⟨x, by omega, y - x, by omega, z - y, by omega, by rw [hxy, hyz]⟩
private def h2cP3TriSlice (pts : List Nat) (dt : List (List Nat)) (kA nAA nAB nBB q_den S T : Nat)
    (LH LG : L2M) (lo len : Nat) : Bool :=
  let m := pts.length
  let L : Int := 4 * (q_den : Int)
  let qI : Int := (q_den : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  (((triplesList m).drop lo).take len).all fun t =>
    spHerm2P3CheckOne dt m kA L qI (nAA : Int) (nAB : Int) (nBB : Int) S2 T2 LH LG t.1 t.2.1 t.2.2

private def innerPts : List Nat := [0, 4, 6, 7, 11, 15, 16, 20]
private def innerDiff : List (List Nat) :=
  [[0, 1, 24, 23, 19, 10, 14, 5], [4, 0, 23, 22, 18, 14, 13, 9], [6, 7, 0, 4, 20, 16, 15, 11], [7, 8, 1, 0, 21, 17, 16, 12], [11, 12, 5, 9, 0, 21, 20, 16], [15, 16, 14, 13, 9, 0, 4, 20], [16, 17, 10, 14, 5, 1, 0, 21], [20, 21, 19, 18, 14, 5, 9, 0]]
private def innerH0 : L2R := [
  [[(0, -16801), (1, -2972), (2, 11820), (3, 4361), (4, 18628), (5, 38210), (6, 3662), (7, 31763), (8, 24202), (9, -11022), (10, -14895), (11, -28827), (12, -985), (13, -1105), (14, -5569), (15, -11016), (16, 22193)], [(17, 25443), (18, -44171), (19, 18944), (20, -1473), (21, -25842), (22, -39810), (23, 51664), (24, 16856), (25, 26534), (26, 20524), (27, 46686), (28, -57206), (29, 5490), (30, 13357), (31, 403), (32, 14095), (33, -28513)], [(408, 54), (409, -250), (410, 376), (411, 39), (412, 25), (413, -419), (414, 459), (415, -553), (416, -304), (417, 1535), (418, -75), (419, -75), (420, -827), (421, 280), (422, -913), (423, -79), (424, 655)], [(391, -19500), (392, -7406), (393, 9480), (394, 30239), (395, -1583), (396, 29332), (397, 13850), (398, 1203), (399, -17592), (400, -29900), (401, -21890), (402, 21170), (403, 50440), (404, 8281), (405, 941), (406, 36678), (407, -2336)], [(323, 1352), (324, -13407), (325, 4173), (326, -2035), (327, -6338), (328, 3846), (329, 19367), (330, -10614), (331, -1753), (332, -13476), (333, -2729), (334, -9272), (335, 12328), (336, -12161), (337, 331), (338, -11353), (339, -5182)], [(170, -28), (171, 1797), (172, 786), (173, 387), (174, 2320), (175, -333), (176, 274), (177, -854), (178, 2970), (179, 1374), (180, 751), (181, -430), (182, 1701), (183, 941), (184, -968), (185, 3344), (186, -277)], [(238, 119461), (239, -69034), (240, 31040), (241, 901), (242, -64231), (243, 5487), (244, -13957), (245, 8083), (246, 64141), (247, 60116), (248, 25695), (249, -12427), (250, 38742), (251, 92931), (252, -1630), (253, 82090), (254, -28533)], [(85, 24744), (86, 74808), (87, -70263), (88, -34288), (89, 21080), (90, 57672), (91, 8408), (92, -23437), (93, 70830), (94, 20334), (95, 4535), (96, 58232), (97, 67349), (98, -56068), (99, 23642), (100, -63376), (101, -31530)]],
  [[(68, 37386), (69, 24603), (70, -80061), (71, -28121), (72, 47077), (73, -51466), (74, 78714), (75, -56188), (76, 45840), (77, -61395), (78, -70805), (79, -104936), (80, 69402), (81, 113646), (82, -79367), (83, -83845), (84, 59802)], [(0, -72645), (1, 28253), (2, -25720), (3, -20366), (4, 92214), (5, -11459), (6, -54414), (7, 31763), (8, 6642), (9, 17541), (10, -74052), (11, -80318), (12, 93836), (13, -292), (14, -115895), (15, -41138), (16, 166455)], [(391, -22353), (392, -15540), (393, 12145), (394, 34714), (395, -450), (396, 39875), (397, 14833), (398, -737), (399, -24187), (400, -34647), (401, -30894), (402, 20005), (403, 62045), (404, 9768), (405, 271), (406, 43272), (407, -4027)], [(374, -30702), (375, -17126), (376, 8249), (377, -9604), (378, 27910), (379, 18244), (380, -49352), (381, -37997), (382, 21009), (383, -11682), (384, -10333), (385, -27709), (386, 44828), (387, 7287), (388, -48038), (389, 9150), (390, -2118)], [(306, -11453), (307, -6279), (308, 5248), (309, 2350), (310, -6463), (311, -9527), (312, -1270), (313, 10193), (314, 9362), (315, -5148), (316, 11690), (317, 3970), (318, 6671), (319, -5000), (320, -20289), (321, 1333), (322, -18670)], [(238, 76649), (239, -48316), (240, 39016), (241, -6202), (242, -36486), (243, -12138), (244, -42119), (245, -30140), (246, 48719), (247, 28753), (248, 27671), (249, 25626), (250, 19412), (251, 64666), (252, -12479), (253, 55694), (254, -30164)], [(221, -49053), (222, -8764), (223, -1525), (224, -44345), (225, -26429), (226, 5545), (227, -51352), (228, 12929), (229, 14851), (230, -33204), (231, 16217), (232, -23610), (233, -8327), (234, 26042), (235, -65678), (236, 68412), (237, 11688)], [(153, 51556), (154, -55283), (155, 41403), (156, -105709), (157, 21561), (158, 77991), (159, -40280), (160, -40875), (161, -10319), (162, 10113), (163, -120840), (164, 74080), (165, 76941), (166, -9187), (167, -49697), (168, -4707), (169, -25504)]],
  [[(102, -69137), (103, 59365), (104, 20195), (105, 59323), (106, -8840), (107, -9836), (108, 76019), (109, -23020), (110, -99593), (111, 35835), (112, 90658), (113, -44659), (114, 71299), (115, -2292), (116, -76861), (117, 50377), (118, 29642)], [(119, 49418), (120, 83970), (121, 6653), (122, 269693), (123, -39143), (124, 177972), (125, 44313), (126, -197546), (127, -86711), (128, -123528), (129, 33618), (130, -23084), (131, 4144), (132, -15158), (133, -67071), (134, 95635), (135, -30898)], [(0, 2583), (1, -59713), (2, 49811), (3, 20219), (4, -11072), (5, 104903), (6, 28108), (7, 12242), (8, 43188), (9, -12709), (10, -76534), (11, 7558), (12, -87347), (13, 13282), (14, 48688), (15, 145472), (16, -71937)], [(68, 43503), (69, 118696), (70, -144516), (71, 160311), (72, -29087), (73, -129247), (74, -134764), (75, -93288), (76, 1673), (77, 89271), (78, 71131), (79, -175169), (80, 152514), (81, -27147), (82, -170954), (83, -45814), (84, 116374)], [(340, 130511), (341, 164349), (342, -81513), (343, 127466), (344, -64562), (345, -134891), (346, -99502), (347, 72494), (348, -81453), (349, 24491), (350, 39550), (351, -6351), (352, -187275), (353, -46669), (354, 39561), (355, -151838), (356, 9025)], [(272, 112727), (273, 42417), (274, 82888), (275, 58197), (276, -82638), (277, -157459), (278, -55438), (279, 36030), (280, 107956), (281, 53797), (282, -5284), (283, -248384), (284, -153217), (285, 134481), (286, -192353), (287, 86552), (288, 25712)], [(255, 155630), (256, -102897), (257, -141674), (258, 33285), (259, 39028), (260, 227363), (261, 83702), (262, 72512), (263, 75192), (264, 65410), (265, -159678), (266, -227787), (267, 39549), (268, -104717), (269, 25372), (270, -66854), (271, -12889)], [(187, 86786), (188, 7748), (189, -69892), (190, -97449), (191, 27944), (192, -57749), (193, 47085), (194, -90082), (195, -40650), (196, 55587), (197, -88918), (198, 143260), (199, -55310), (200, 135707), (201, 128993), (202, 30003), (203, -50960)]],
  [[(119, 105949), (120, 82358), (121, 5288), (122, 72166), (123, -73061), (124, 14780), (125, -32939), (126, -103689), (127, 36831), (128, -97680), (129, 128425), (130, -87645), (131, -23070), (132, 16095), (133, -59361), (134, -49409), (135, 66877)], [(136, -17812), (137, -37866), (138, -12860), (139, 72527), (140, -27080), (141, 15775), (142, -28758), (143, 1986), (144, 34944), (145, 8930), (146, 20669), (147, 37571), (148, 5425), (149, 20164), (150, -22757), (151, -52411), (152, -8089)], [(17, 13903), (18, -43979), (19, -13811), (20, 7377), (21, -21804), (22, -23787), (23, 54016), (24, 20991), (25, 65322), (26, 26277), (27, 47149), (28, -51070), (29, -5674), (30, 23878), (31, 29621), (32, -2034), (33, -29092)], [(0, -24641), (1, -61783), (2, 16597), (3, -21939), (4, 106666), (5, -18973), (6, -76818), (7, 38971), (8, 47474), (9, 82721), (10, -48060), (11, -91860), (12, 69692), (13, 40), (14, -35648), (15, -132958), (16, 130574)], [(357, -90798), (358, -72248), (359, -84694), (360, -12962), (361, 65203), (362, 14526), (363, -13604), (364, -91537), (365, 45917), (366, -23124), (367, -41961), (368, -17915), (369, -23980), (370, 4184), (371, -12078), (372, -47572), (373, -17676)], [(289, -43855), (290, -3096), (291, -38218), (292, 39757), (293, 30869), (294, 32193), (295, -7158), (296, -11027), (297, 10058), (298, -10843), (299, -3024), (300, 42539), (301, 4102), (302, 5304), (303, 7949), (304, -48427), (305, 14414)], [(272, -116235), (273, -190259), (274, 9059), (275, -80913), (276, -81301), (277, -26953), (278, 152681), (279, 44313), (280, -17964), (281, -111953), (282, 4775), (283, 76890), (284, 13048), (285, -84897), (286, -65217), (287, 89511), (288, -140653)], [(204, -2629), (205, -24113), (206, 114), (207, -58841), (208, -58530), (209, 18366), (210, 2718), (211, 62678), (212, -27775), (213, 52703), (214, 93603), (215, -45764), (216, -57312), (217, -89495), (218, -25609), (219, -2863), (220, -37561)]],
  [[(187, 63274), (188, 12322), (189, -81827), (190, -50705), (191, 100556), (192, -59602), (193, 19947), (194, -74121), (195, 73820), (196, 14814), (197, -161238), (198, 113828), (199, 16423), (200, 69334), (201, 125766), (202, -106108), (203, -27498)], [(204, -9655), (205, 16318), (206, 35980), (207, 24434), (208, 50214), (209, -20899), (210, -9065), (211, -81951), (212, 31056), (213, -17919), (214, -77954), (215, -2430), (216, 56546), (217, 43356), (218, 63432), (219, 57905), (220, 67031)], [(85, 26274), (86, 76942), (87, -74568), (88, -33851), (89, 25188), (90, 58712), (91, 11114), (92, -21536), (93, 76959), (94, 20584), (95, 3774), (96, 59813), (97, 69694), (98, -56867), (99, 26979), (100, -65086), (101, -33450)], [(153, -168170), (154, -12911), (155, -79498), (156, 15269), (157, -40365), (158, -83174), (159, 52797), (160, 67462), (161, 16124), (162, 48745), (163, 126640), (164, 20834), (165, 37965), (166, 8995), (167, 25686), (168, 108404), (169, 27214)], [(0, -121581), (1, -86753), (2, -13006), (3, 25977), (4, 47476), (5, 17963), (6, -136898), (7, -80312), (8, -79767), (9, 17379), (10, -172227), (11, -46808), (12, -10614), (13, -56723), (14, -32426), (15, 110154), (16, 50921)], [(357, -91471), (358, -49788), (359, -60160), (360, -10763), (361, 51805), (362, 10536), (363, -7846), (364, -74327), (365, 58431), (366, -10967), (367, -43667), (368, -9208), (369, -11883), (370, 8270), (371, -15932), (372, -32698), (373, -7789)], [(340, 91294), (341, 59176), (342, 89446), (343, -160962), (344, 15563), (345, -54363), (346, 65165), (347, 98607), (348, -191264), (349, 6429), (350, 46876), (351, 9945), (352, -80800), (353, -215956), (354, -1870), (355, -41933), (356, -196547)], [(272, 57685), (273, -150894), (274, 106356), (275, -98258), (276, 46721), (277, -9078), (278, 69548), (279, -11352), (280, 58993), (281, -33515), (282, -24441), (283, -26477), (284, -62412), (285, -24487), (286, -95538), (287, 28147), (288, -44231)]],
  [[(255, 52007), (256, -84928), (257, -113259), (258, -25933), (259, -78203), (260, 5579), (261, 16515), (262, 81879), (263, -1157), (264, -40715), (265, -106001), (266, -139033), (267, 3619), (268, -73571), (269, -83011), (270, -39408), (271, -71066)], [(272, 129644), (273, -219520), (274, -99190), (275, -6877), (276, -138281), (277, -199117), (278, 140593), (279, -81662), (280, 49566), (281, -107184), (282, -90559), (283, -71452), (284, 48726), (285, 65818), (286, -134702), (287, 65681), (288, -6719)], [(238, 150719), (239, -94261), (240, 20337), (241, 5617), (242, -105771), (243, 20648), (244, 3018), (245, 27240), (246, 88834), (247, 90279), (248, 28583), (249, -29753), (250, 49905), (251, 122381), (252, 11449), (253, 112172), (254, -17886)], [(221, 72718), (222, 54900), (223, 13924), (224, 59707), (225, -60877), (226, -5345), (227, 4031), (228, -20533), (229, -46904), (230, 19108), (231, -56679), (232, 23208), (233, -46821), (234, -45047), (235, 67209), (236, -32838), (237, 41009)], [(153, -93770), (154, -20469), (155, -60470), (156, -114522), (157, -28137), (158, 57777), (159, -7377), (160, 13889), (161, 17138), (162, 47297), (163, -67094), (164, -15539), (165, 2319), (166, 34654), (167, -72486), (168, 32241), (169, -51578)], [(0, -122078), (1, -34038), (2, 20430), (3, 4876), (4, 30866), (5, 77608), (6, -77285), (7, 23034), (8, 9321), (9, -39257), (10, -149186), (11, -82254), (12, 11465), (13, -47357), (14, -48674), (15, 96632), (16, 60323)], [(68, 27456), (69, -9976), (70, -255548), (71, 61500), (72, 39024), (73, -86489), (74, 86026), (75, -139872), (76, 173414), (77, 75651), (78, 3744), (79, -154202), (80, 159090), (81, 60412), (82, -72366), (83, 10228), (84, 76931)], [(340, 87177), (341, 104689), (342, -127723), (343, 149238), (344, -54295), (345, 50635), (346, 22552), (347, -39501), (348, -227252), (349, 77500), (350, -26091), (351, -133832), (352, -105909), (353, -129928), (354, -6121), (355, -56220), (356, -92827)]],
  [[(272, 10683), (273, -1574), (274, 20523), (275, -85785), (276, -70452), (277, -6549), (278, -23875), (279, 132315), (280, 69809), (281, -14947), (282, 16094), (283, 9588), (284, 43628), (285, -66569), (286, -66239), (287, -42908), (288, -37424)], [(289, 40036), (290, 25121), (291, 63518), (292, -98284), (293, -46227), (294, -41396), (295, -21763), (296, 29508), (297, -9522), (298, 24356), (299, 28703), (300, -48594), (301, 5874), (302, 9644), (303, 4489), (304, 53584), (305, -27789)], [(170, -1649), (171, 9938), (172, 477), (173, 3117), (174, 8969), (175, -5273), (176, -3452), (177, -7016), (178, 11832), (179, 4067), (180, 6526), (181, -892), (182, 8588), (183, 4048), (184, 1077), (185, 13885), (186, -5926)], [(238, 98737), (239, -60129), (240, 42163), (241, -6545), (242, -43614), (243, -5622), (244, -42273), (245, -24217), (246, 59945), (247, 36349), (248, 35907), (249, 18864), (250, 30060), (251, 84253), (252, -14497), (253, 72833), (254, -31179)], [(85, 21087), (86, 63768), (87, -57210), (88, -32758), (89, 9445), (90, 55088), (91, 4321), (92, -28645), (93, 54848), (94, 19854), (95, 8188), (96, 52669), (97, 61159), (98, -54995), (99, 15814), (100, -55289), (101, -24716)], [(17, 11569), (18, -23941), (19, 8521), (20, -1580), (21, -15832), (22, -17794), (23, 23790), (24, 7218), (25, 16622), (26, 7713), (27, 27577), (28, -27139), (29, 6808), (30, 7391), (31, 1121), (32, 7500), (33, -16336)], [(0, 5778), (1, 3978), (2, 22893), (3, 1485), (4, 40733), (5, 22618), (6, -20456), (7, 80417), (8, 67753), (9, -6112), (10, 67328), (11, -38972), (12, -2688), (13, 12946), (14, 44425), (15, -181123), (16, 23609)], [(357, -60234), (358, -41957), (359, -111022), (360, -51881), (361, -27303), (362, -27704), (363, 9206), (364, -26356), (365, 28349), (366, -65988), (367, -36075), (368, 27232), (369, 4753), (370, 50233), (371, 3120), (372, -10288), (373, -53689)]],
  [[(340, 122656), (341, 77275), (342, 53919), (343, -15192), (344, -21745), (345, 6749), (346, -24179), (347, -2970), (348, -124402), (349, 78343), (350, 21413), (351, 49957), (352, -2449), (353, -90195), (354, 22828), (355, -140421), (356, -97936)], [(357, -75379), (358, -45433), (359, -37804), (360, -4234), (361, 60712), (362, 27880), (363, -13822), (364, -76293), (365, 39076), (366, 1036), (367, -36764), (368, -19380), (369, -22188), (370, -7561), (371, -13484), (372, -30329), (373, 4287)], [(323, 877), (324, -19338), (325, 6541), (326, -2451), (327, -10000), (328, 5787), (329, 27611), (330, -15673), (331, -2580), (332, -20401), (333, -4283), (334, -13043), (335, 17292), (336, -17047), (337, 142), (338, -15864), (339, -6561)], [(306, 19311), (307, 11045), (308, -5724), (309, 4492), (310, 7739), (311, 20213), (312, 5214), (313, -13743), (314, -14678), (315, 6433), (316, -9909), (317, -10801), (318, -11674), (319, -866), (320, 27140), (321, 2303), (322, 26299)], [(238, 88556), (239, -55665), (240, 35966), (241, -7391), (242, -44535), (243, -4907), (244, -36749), (245, -22770), (246, 54959), (247, 34551), (248, 32530), (249, 19130), (250, 25379), (251, 77332), (252, -10772), (253, 65419), (254, -25227)], [(85, 24513), (86, 72115), (87, -65400), (88, -31553), (89, 16206), (90, 57559), (91, 5883), (92, -28765), (93, 67246), (94, 18739), (95, 6806), (96, 55414), (97, 67823), (98, -56037), (99, 23598), (100, -58976), (101, -26409)], [(153, 110326), (154, 125883), (155, 54313), (156, 138448), (157, -29569), (158, -99075), (159, -85722), (160, -62553), (161, -107002), (162, -31120), (163, 13245), (164, 23935), (165, 31469), (166, 59042), (167, 142180), (168, -23572), (169, -95081)], [(0, -58548), (1, -42873), (2, -29697), (3, -28185), (4, 28776), (5, -97111), (6, -134677), (7, -75779), (8, -57017), (9, 63794), (10, -90395), (11, -22480), (12, 61560), (13, -32144), (14, -42405), (15, 21895), (16, 51065)]]
]

private def innerH1 : L2R := [
  [[(51, 1136), (52, -19126), (53, -9995), (54, 7015), (55, -6994), (56, -4370), (57, 31411), (58, -14476), (59, 2957), (60, 17234), (61, 27432), (62, 40720), (63, 21939), (64, 25978), (65, -24899), (66, -63907), (67, -22886)], [(68, -9916), (69, 2114), (70, -39071), (71, 17738), (72, 8111), (73, -25266), (74, 8439), (75, -14822), (76, 17025), (77, 13175), (78, 16868), (79, -30904), (80, 17552), (81, 2614), (82, -15279), (83, -295), (84, 22365)], [(374, -24365), (375, -18303), (376, 7539), (377, -3863), (378, 25498), (379, 18963), (380, -38649), (381, -32665), (382, 18910), (383, -12079), (384, -8804), (385, -22349), (386, 37421), (387, 6794), (388, -40090), (389, 6807), (390, -8804)], [(357, -920), (358, 888), (359, 1089), (360, -1245), (361, 285), (362, 978), (363, -923), (364, -719), (365, -524), (366, 853), (367, -1366), (368, 308), (369, -560), (370, -449), (371, -374), (372, 77), (373, 1295)], [(289, -4446), (290, 2537), (291, 8611), (292, 15167), (293, -236), (294, -1150), (295, -7522), (296, -73), (297, -5214), (298, 3215), (299, 9539), (300, -6002), (301, -9718), (302, -8330), (303, 1170), (304, -4786), (305, -8018)], [(221, -64530), (222, 6578), (223, -217), (224, -55276), (225, -94595), (226, -13596), (227, -99548), (228, -7990), (229, 7935), (230, -58027), (231, 1547), (232, -25002), (233, -42547), (234, 18382), (235, -104527), (236, 116551), (237, 45429)], [(204, -6249), (205, 2389), (206, 4751), (207, 5768), (208, 257), (209, 2460), (210, 1745), (211, 4774), (212, 6809), (213, -1214), (214, -2006), (215, -3416), (216, -19), (217, 3842), (218, -4423), (219, 4990), (220, -6459)], [(136, -19980), (137, -4016), (138, -47589), (139, 4028), (140, 23295), (141, 20568), (142, 147690), (143, 66942), (144, -15394), (145, 53990), (146, 6899), (147, 43502), (148, 85653), (149, -67679), (150, -59571), (151, 22185), (152, -8607)]],
  [[(85, -27505), (86, 9474), (87, 35831), (88, 46245), (89, -55773), (90, 81959), (91, 16821), (92, -7723), (93, -11033), (94, -17197), (95, -8376), (96, 57381), (97, -48498), (98, -15728), (99, -1622), (100, 50233), (101, -7047)], [(102, 99786), (103, -78282), (104, -5814), (105, 65269), (106, 72953), (107, 95768), (108, 35378), (109, 6677), (110, 42471), (111, 27523), (112, -158645), (113, 51029), (114, -56520), (115, -18900), (116, -72238), (117, 88661), (118, -41825)], [(68, 64696), (69, 31129), (70, -115533), (71, -60708), (72, 5152), (73, -50906), (74, 55220), (75, -36468), (76, 105539), (77, -75057), (78, -46016), (79, -83067), (80, 49519), (81, 72141), (82, -69324), (83, -88417), (84, 76434)], [(51, 11079), (52, -17361), (53, 3615), (54, 447), (55, 3872), (56, -52550), (57, 40877), (58, -36320), (59, 44679), (60, 55574), (61, 32461), (62, 59809), (63, -5840), (64, 6690), (65, -17468), (66, -74078), (67, -17219)], [(408, 78630), (409, 40594), (410, -9323), (411, 20665), (412, -54881), (413, -67699), (414, 44027), (415, -27324), (416, -18540), (417, 107846), (418, -44333), (419, -52939), (420, -65467), (421, -4238), (422, -38302), (423, -26614), (424, 63941)], [(255, -1571), (256, -120719), (257, -55691), (258, 85451), (259, 51867), (260, -112900), (261, -87475), (262, 88964), (263, -127585), (264, 9107), (265, -145342), (266, 122153), (267, -81604), (268, -30910), (269, 5433), (270, 59565), (271, -165813)], [(323, 291), (324, 44475), (325, -2727), (326, -19202), (327, -31452), (328, -12866), (329, 28073), (330, -67034), (331, -5711), (332, 17806), (333, -46444), (334, 15505), (335, -21807), (336, -21128), (337, -7220), (338, 49949), (339, 61275)], [(170, -101469), (171, -518), (172, 10014), (173, -81174), (174, -44156), (175, -46459), (176, -130311), (177, -9611), (178, -34007), (179, -7073), (180, -81959), (181, 11473), (182, 2756), (183, -101247), (184, 66436), (185, 52604), (186, -44741)]],
  [[(102, -175246), (103, -53797), (104, 21797), (105, 138142), (106, 122087), (107, 94310), (108, 222586), (109, -76154), (110, -152885), (111, -31622), (112, -76237), (113, 96384), (114, 96718), (115, -39396), (116, -237261), (117, 81433), (118, 14473)], [(119, -76111), (120, -57456), (121, 26602), (122, 54796), (123, 9592), (124, 61942), (125, 50522), (126, -48291), (127, -85759), (128, -52977), (129, -44699), (130, 25252), (131, -12190), (132, 29346), (133, 480), (134, 89000), (135, -96058)], [(0, -113131), (1, -139664), (2, 76500), (3, 45235), (4, 149477), (5, 207248), (6, -68153), (7, 79704), (8, 83473), (9, 20253), (10, -217966), (11, -145405), (12, -57234), (13, -7350), (14, -12522), (15, 58854), (16, 118256)], [(68, -70198), (69, 19905), (70, 37936), (71, 91122), (72, -11153), (73, -47325), (74, -100671), (75, 69105), (76, -74096), (77, 76761), (78, -1049), (79, -19573), (80, 15232), (81, -88241), (82, -60005), (83, 60361), (84, -7481)], [(340, 39870), (341, 9378), (342, -55588), (343, 11361), (344, -103516), (345, -53611), (346, -110608), (347, -65218), (348, -28985), (349, 29724), (350, 169549), (351, 53704), (352, -37925), (353, 194215), (354, 85184), (355, 178647), (356, 28957)], [(272, 75757), (273, -195017), (274, 11358), (275, 157917), (276, 49942), (277, 80322), (278, -8237), (279, -209378), (280, -118422), (281, 4637), (282, 82499), (283, -29296), (284, 3253), (285, 132848), (286, 106347), (287, 22552), (288, 92651)], [(255, -73463), (256, 86712), (257, 31659), (258, -150501), (259, -225290), (260, -153749), (261, 9409), (262, 16736), (263, 131019), (264, -161495), (265, 150485), (266, -81483), (267, -28400), (268, 12242), (269, -119768), (270, -84243), (271, 7802)], [(187, -36862), (188, -55147), (189, -90196), (190, 202650), (191, 158570), (192, 44926), (193, -75505), (194, -193116), (195, 62853), (196, 48952), (197, -14278), (198, 32460), (199, 25801), (200, -41719), (201, -67009), (202, -85670), (203, -166912)]],
  [[(170, 55877), (171, 56561), (172, -6511), (173, 50568), (174, 36473), (175, 67121), (176, 59674), (177, 28907), (178, 17507), (179, 6882), (180, 94244), (181, -24092), (182, 7020), (183, 65738), (184, -62420), (185, -81257), (186, 34630)], [(187, 20316), (188, -69959), (189, -71504), (190, 62437), (191, 86780), (192, -49909), (193, -28813), (194, -108513), (195, -53425), (196, 71479), (197, -91872), (198, 113), (199, 32688), (200, -19821), (201, 55982), (202, -78942), (203, -172180)], [(153, -77423), (154, 42792), (155, -26617), (156, 94893), (157, 23080), (158, 2989), (159, 95062), (160, 30056), (161, 117808), (162, -30773), (163, 52084), (164, -136382), (165, -216417), (166, -57666), (167, -3329), (168, -99314), (169, 65069)], [(136, -21328), (137, -5045), (138, -51528), (139, 7104), (140, 24726), (141, 25090), (142, 163625), (143, 74525), (144, -16701), (145, 60770), (146, 7740), (147, 49914), (148, 96011), (149, -74980), (150, -67346), (151, 21711), (152, -8899)], [(68, 69589), (69, 69529), (70, -35282), (71, 89527), (72, -46627), (73, -63878), (74, -73254), (75, -79566), (76, -37657), (77, 99138), (78, -49666), (79, -85295), (80, 187313), (81, 49957), (82, -54548), (83, -26722), (84, 7884)], [(340, 96559), (341, 26696), (342, 30804), (343, -20955), (344, 36043), (345, 106241), (346, 149689), (347, -44566), (348, -51275), (349, 123324), (350, 55734), (351, 76623), (352, -78447), (353, -129103), (354, 143589), (355, 259178), (356, -134363)], [(408, 70914), (409, 26861), (410, -5815), (411, 22520), (412, -40155), (413, -51167), (414, 21617), (415, -18702), (416, -8732), (417, 91402), (418, -58941), (419, -47680), (420, -49761), (421, -15033), (422, -57998), (423, -10006), (424, 57071)], [(255, -34377), (256, -69842), (257, -1153), (258, -51903), (259, -142679), (260, -72934), (261, 26898), (262, 98323), (263, -13970), (264, 44235), (265, 19397), (266, 51612), (267, -34306), (268, -43168), (269, -127092), (270, 47737), (271, -14463)]],
  [[(323, -1314), (324, -60214), (325, 5242), (326, 32279), (327, 56737), (328, 3963), (329, -23979), (330, 71445), (331, -4406), (332, -13264), (333, 45608), (334, -9228), (335, 16119), (336, 686), (337, -8998), (338, -61173), (339, -64221)], [(255, -68290), (256, 12196), (257, 49318), (258, -3805), (259, -21797), (260, -83229), (261, 35214), (262, 6434), (263, 15069), (264, 32684), (265, 39916), (266, 128596), (267, -77767), (268, 47071), (269, -36744), (270, -18009), (271, -28531)], [(221, -66093), (222, -9509), (223, -2509), (224, -60449), (225, -42613), (226, -2350), (227, -70475), (228, 9279), (229, 14489), (230, -42494), (231, 19701), (232, -33180), (233, -13926), (234, 29376), (235, -92524), (236, 92793), (237, 15966)], [(204, -13055), (205, 6667), (206, 11988), (207, 13276), (208, 1308), (209, 2153), (210, 4423), (211, 9625), (212, 16349), (213, -865), (214, -3993), (215, -6599), (216, 344), (217, 7626), (218, -10742), (219, 8512), (220, -15413)], [(136, -16842), (137, -4330), (138, -44547), (139, 1137), (140, 18520), (141, 16527), (142, 119622), (143, 60206), (144, -11188), (145, 40673), (146, 7701), (147, 34837), (148, 74025), (149, -61596), (150, -49689), (151, 21061), (152, -8346)], [(68, 22993), (69, -46707), (70, -122187), (71, -30674), (72, 20598), (73, 39654), (74, 60306), (75, -48288), (76, 150174), (77, -8338), (78, 46817), (79, 15196), (80, -35533), (81, -26846), (82, 19612), (83, 34847), (84, 8490)], [(51, 2459), (52, -8098), (53, -4777), (54, 1217), (55, -2050), (56, -5759), (57, 17993), (58, -10274), (59, 6834), (60, 15106), (61, 14877), (62, 25878), (63, 8226), (64, 9837), (65, -11436), (66, -36213), (67, -8985)], [(408, 23907), (409, -30141), (410, -5308), (411, 70725), (412, 28274), (413, 36444), (414, -21926), (415, -71768), (416, 28606), (417, 61042), (418, -17607), (419, -47294), (420, -11931), (421, 23768), (422, -102991), (423, -14250), (424, 14956)]],
  [[(255, 35019), (256, -173164), (257, -128922), (258, -17189), (259, -165318), (260, -215570), (261, -79387), (262, 47786), (263, -128576), (264, -174299), (265, -28286), (266, -98887), (267, 25328), (268, -42480), (269, -202303), (270, -32854), (271, -73634)], [(272, 91569), (273, -184411), (274, -9332), (275, 66373), (276, -63450), (277, -31917), (278, 33257), (279, -92985), (280, -51144), (281, -15930), (282, 25445), (283, -74951), (284, 4270), (285, 84690), (286, -45351), (287, 47958), (288, 48394)], [(238, -15036), (239, 14203), (240, -43681), (241, 29434), (242, -5220), (243, 33141), (244, 75869), (245, 83144), (246, -19207), (247, 32485), (248, -38959), (249, -88423), (250, 9956), (251, -34349), (252, 26997), (253, -8408), (254, 16562)], [(221, -72268), (222, 29133), (223, 4769), (224, -60687), (225, -145207), (226, -38453), (227, -132610), (228, -23644), (229, -6199), (230, -60250), (231, -12227), (232, -32598), (233, -70896), (234, 6783), (235, -133219), (236, 148533), (237, 57872)], [(153, -78525), (154, -137490), (155, -29107), (156, -125728), (157, 58538), (158, 90773), (159, 85798), (160, 44467), (161, 106399), (162, 44227), (163, -11788), (164, 23362), (165, -2629), (166, -60191), (167, -100438), (168, 18704), (169, 126146)], [(0, -161586), (1, -48781), (2, 27628), (3, 14333), (4, 140930), (5, 107733), (6, -140947), (7, 99586), (8, 59816), (9, -18283), (10, -139478), (11, -169178), (12, 38344), (13, -40689), (14, -52955), (15, -112120), (16, 179712)], [(68, -96090), (69, -25797), (70, -54391), (71, 86512), (72, 33428), (73, -106611), (74, 34358), (75, 12047), (76, -15766), (77, 108833), (78, -60414), (79, -100137), (80, 120699), (81, 23065), (82, -41045), (83, 62016), (84, 11158)], [(340, 95033), (341, -107091), (342, 64013), (343, -97602), (344, -117501), (345, 10352), (346, -30504), (347, -34632), (348, -242711), (349, 94383), (350, 175740), (351, -67582), (352, 109219), (353, 32982), (354, -13530), (355, 131080), (356, -69110)]],
  [[(408, 66039), (409, 30743), (410, -1822), (411, 4355), (412, -41080), (413, -70608), (414, 31483), (415, -3652), (416, -24319), (417, 87024), (418, -36139), (419, -28489), (420, -49141), (421, -27848), (422, -29110), (423, -15944), (424, 50648)], [(340, 77300), (341, 36581), (342, 2784), (343, 27821), (344, -20422), (345, 111637), (346, 9091), (347, -100834), (348, -53642), (349, 101097), (350, 27778), (351, 84197), (352, 30885), (353, 5244), (354, 78322), (355, 60794), (356, -86189)], [(306, 13434), (307, 8329), (308, -12168), (309, 1602), (310, 14535), (311, 17209), (312, 929), (313, -11592), (314, -16908), (315, 3497), (316, -13722), (317, -3074), (318, -9019), (319, 6348), (320, 29324), (321, -4427), (322, 28477)], [(289, -6904), (290, 3414), (291, 14555), (292, 23427), (293, -777), (294, -2326), (295, -12678), (296, 663), (297, -8938), (298, 6097), (299, 15888), (300, -10224), (301, -15487), (302, -13035), (303, 1960), (304, -7464), (305, -13159)], [(221, -63966), (222, -4900), (223, -2966), (224, -55896), (225, -52842), (226, -10087), (227, -71939), (228, 4646), (229, 13377), (230, -41364), (231, 14855), (232, -27660), (233, -19022), (234, 26677), (235, -91575), (236, 90058), (237, 20237)], [(153, 142234), (154, 75559), (155, 82857), (156, 151647), (157, 33518), (158, -58400), (159, -24045), (160, -55662), (161, -30622), (162, -52268), (163, 22200), (164, 5598), (165, -35502), (166, -9411), (167, 117405), (168, -82065), (169, 11302)], [(136, -16868), (137, -3988), (138, -49332), (139, 6662), (140, 21904), (141, 23763), (142, 142301), (143, 69285), (144, -13116), (145, 50364), (146, 8998), (147, 42747), (148, 88028), (149, -70032), (150, -59982), (151, 19357), (152, -7296)], [(68, 18593), (69, 8137), (70, 31402), (71, -38111), (72, -5610), (73, -41471), (74, 28039), (75, 40355), (76, -18214), (77, -1750), (78, -185914), (79, -34382), (80, 107564), (81, 83773), (82, -36566), (83, -24064), (84, -31636)]]
]

private def innerH2 : L2R := [
  [[(204, -477), (205, -1659), (206, -210), (207, 371), (208, 1187), (209, 79), (210, -495), (211, -893), (212, 345), (213, 48), (214, -805), (215, 347), (216, 678), (217, 402), (218, 347), (219, -307), (220, -362)], [(221, -17377), (222, 1229), (223, -5749), (224, 6584), (225, -19717), (226, -45916), (227, 16590), (228, 5295), (229, 21018), (230, 11908), (231, -3463), (232, 46808), (233, 10422), (234, 18952), (235, 2738), (236, -38408), (237, 8415)], [(102, 716), (103, -22128), (104, -4157), (105, -8303), (106, 21107), (107, 19460), (108, 14122), (109, -23739), (110, -14074), (111, 6096), (112, -25010), (113, 26208), (114, 16485), (115, -14957), (116, -28169), (117, 20051), (118, -16976)], [(85, 11168), (86, -10372), (87, 24176), (88, 58131), (89, -39051), (90, 55721), (91, 58071), (92, -2858), (93, 5594), (94, -12008), (95, -26063), (96, 54317), (97, -43298), (98, -31596), (99, -38854), (100, 39586), (101, -2573)], [(17, -7518), (18, 7757), (19, 53384), (20, -87605), (21, -105118), (22, -38532), (23, 31432), (24, -80561), (25, 5767), (26, -67992), (27, -73793), (28, -24162), (29, -36304), (30, 113098), (31, 47348), (32, -55512), (33, -26576)], [(374, 9858), (375, -50581), (376, 9446), (377, 76636), (378, 30890), (379, 51357), (380, 75740), (381, -64861), (382, 47695), (383, -17261), (384, -37985), (385, 21077), (386, 20308), (387, -42979), (388, -28769), (389, -71799), (390, -112794)], [(357, 1718), (358, -1411), (359, -645), (360, -975), (361, 7997), (362, -4972), (363, -6570), (364, 4476), (365, -3158), (366, -3775), (367, -2005), (368, -1774), (369, 1794), (370, 1370), (371, 1075), (372, -147), (373, 3414)], [(289, -3099), (290, -6438), (291, -294), (292, 2774), (293, 5481), (294, -3173), (295, 572), (296, 2538), (297, -3431), (298, 2356), (299, 606), (300, -1020), (301, 946), (302, 1185), (303, -3966), (304, -3264), (305, 4033)]],
  [[(221, -24334), (222, -22), (223, -5691), (224, 6396), (225, -27630), (226, -60536), (227, 18554), (228, 7009), (229, 26392), (230, 15848), (231, -2723), (232, 58685), (233, 12842), (234, 26331), (235, 2042), (236, -47254), (237, 11973)], [(238, 6140), (239, 38348), (240, -37754), (241, -23653), (242, 65865), (243, -32721), (244, -5135), (245, 14537), (246, 5819), (247, 57452), (248, -9336), (249, -4843), (250, 49450), (251, -14229), (252, -27556), (253, 11656), (254, 15354)], [(119, 128032), (120, 69883), (121, -28773), (122, 117719), (123, 7637), (124, 133), (125, -32630), (126, -89363), (127, -2873), (128, -14682), (129, 99981), (130, -40154), (131, 16570), (132, 6824), (133, -96942), (134, 22739), (135, 25999)], [(102, 38533), (103, -116671), (104, 22728), (105, 74472), (106, 103946), (107, 59532), (108, 21747), (109, -3819), (110, 72696), (111, -42486), (112, -138070), (113, 53800), (114, 20923), (115, -77983), (116, -29425), (117, 88553), (118, -36192)], [(34, 40273), (35, -8487), (36, -545), (37, 2785), (38, 10412), (39, -106935), (40, 44450), (41, 20918), (42, -8815), (43, -34751), (44, -27781), (45, 13445), (46, -111883), (47, -189249), (48, -48113), (49, -42414), (50, 113986)], [(391, -21696), (392, -22771), (393, 1399), (394, 17690), (395, 88261), (396, 77737), (397, -9579), (398, -17489), (399, 23388), (400, -65279), (401, 30155), (402, 35994), (403, 7531), (404, -52825), (405, 70698), (406, -14212), (407, 16341)], [(374, -3025), (375, -50486), (376, 13360), (377, 84310), (378, 44007), (379, 47163), (380, 15455), (381, -17647), (382, 704), (383, -28870), (384, -21080), (385, 40997), (386, -9775), (387, 24998), (388, 18639), (389, -30514), (390, -104603)], [(306, 7225), (307, -23284), (308, 892), (309, -957), (310, 10622), (311, 13893), (312, -10573), (313, -3229), (314, -19151), (315, -14338), (316, -4608), (317, -1930), (318, 21604), (319, -2168), (320, -1949), (321, -6635), (322, -3122)]],
  [[(289, -4391), (290, -9464), (291, 1388), (292, 4339), (293, 7796), (294, -5516), (295, 584), (296, 4249), (297, -5695), (298, 4017), (299, 1738), (300, -3455), (301, 945), (302, 1597), (303, -5805), (304, -3801), (305, 5439)], [(306, 2463), (307, 26686), (308, -5808), (309, 5572), (310, -17602), (311, -10612), (312, 17360), (313, 6505), (314, 20770), (315, 13586), (316, 7738), (317, 3197), (318, -36102), (319, 7108), (320, 4039), (321, 6710), (322, 17)], [(187, 41020), (188, -10744), (189, 2188), (190, 8306), (191, -4465), (192, -78064), (193, 72596), (194, 33384), (195, -41344), (196, -24049), (197, 25175), (198, -35861), (199, 32679), (200, 119000), (201, 152726), (202, -9780), (203, -48546)], [(170, -76029), (171, 17546), (172, 10073), (173, -59158), (174, -27164), (175, -15689), (176, -97048), (177, 2477), (178, -17540), (179, -821), (180, -48750), (181, 3335), (182, 6937), (183, -72600), (184, 33533), (185, 28263), (186, -25760)], [(102, 33682), (103, -17132), (104, 68638), (105, 140383), (106, 59649), (107, 29499), (108, -1101), (109, 64664), (110, 81121), (111, -14204), (112, -40854), (113, -59630), (114, -11762), (115, -33253), (116, 16955), (117, 66183), (118, 15787)], [(34, 24537), (35, 18682), (36, -103010), (37, 31145), (38, -82109), (39, 49810), (40, 60805), (41, 21392), (42, 5817), (43, -43532), (44, -10629), (45, -51801), (46, 72374), (47, 119225), (48, -180342), (49, -69203), (50, 24041)], [(17, -11359), (18, 12325), (19, 52195), (20, -85664), (21, -102179), (22, -38222), (23, 28135), (24, -75700), (25, 1475), (26, -64934), (27, -69557), (28, -25234), (29, -32414), (30, 108420), (31, 43600), (32, -55958), (33, -27958)], [(374, 1402), (375, -51134), (376, 13867), (377, 81392), (378, 40815), (379, 50339), (380, 33999), (381, -34326), (382, 20907), (383, -29098), (384, -31487), (385, 27242), (386, 2748), (387, -97), (388, -3571), (389, -46189), (390, -107802)]],
  [[(357, 3040), (358, -1906), (359, -3278), (360, -5364), (361, 16799), (362, -12939), (363, -13956), (364, 10510), (365, -5409), (366, -9083), (367, -7356), (368, -3607), (369, 5656), (370, 4739), (371, 2748), (372, 177), (373, 7100)], [(374, 1928), (375, -60967), (376, 18421), (377, 93928), (378, 48184), (379, 61264), (380, 32820), (381, -41768), (382, 20090), (383, -35312), (384, -36191), (385, 35845), (386, 2558), (387, 4707), (388, -1732), (389, -49971), (390, -125127)], [(255, 37894), (256, -5976), (257, -19243), (258, 82614), (259, 135933), (260, 48614), (261, -44452), (262, -22676), (263, -18656), (264, -10982), (265, -72338), (266, 8422), (267, -42581), (268, 20517), (269, 127826), (270, -26693), (271, -51523)], [(323, -1663), (324, -52794), (325, 3342), (326, 29769), (327, 54936), (328, 2554), (329, -24609), (330, 67669), (331, -4137), (332, -7717), (333, 42379), (334, -5701), (335, 11509), (336, 1856), (337, -8386), (338, -53288), (339, -58049)], [(170, -35281), (171, -68145), (172, 20125), (173, -38963), (174, -27448), (175, -70152), (176, -47372), (177, -34704), (178, -19868), (179, -6125), (180, -88397), (181, 14324), (182, -10330), (183, -60038), (184, 56199), (185, 79987), (186, -26517)], [(102, 113185), (103, 25589), (104, -47920), (105, -50431), (106, 16271), (107, 96872), (108, -29757), (109, -9147), (110, 32658), (111, 74328), (112, -102355), (113, 43520), (114, -60231), (115, 21504), (116, 8114), (117, 2651), (118, -51289)], [(85, 641), (86, -5870), (87, 16361), (88, 31057), (89, -22588), (90, 33464), (91, 28815), (92, 67), (93, 1654), (94, -5676), (95, -15726), (96, 30684), (97, -27897), (98, -17436), (99, -15180), (100, 24515), (101, -1468)], [(17, -8405), (18, 12320), (19, 46184), (20, -75225), (21, -85968), (22, -29500), (23, 22386), (24, -70272), (25, 3613), (26, -53310), (27, -65025), (28, -24251), (29, -26796), (30, 95757), (31, 39936), (32, -48703), (33, -27068)]],
  [[(374, 19562), (375, -47264), (376, 914), (377, 69238), (378, 22102), (379, 54357), (380, 117190), (381, -91675), (382, 77224), (383, -23243), (384, -62623), (385, -1173), (386, 46309), (387, -95199), (388, -65831), (389, -108011), (390, -126265)], [(391, 9016), (392, -23766), (393, 29137), (394, -70039), (395, -25121), (396, -69367), (397, 60816), (398, 29502), (399, -9176), (400, 106642), (401, -90217), (402, -96699), (403, 60800), (404, -38395), (405, -106981), (406, -5360), (407, -50842)], [(272, 21625), (273, -124277), (274, 85385), (275, 30594), (276, -13465), (277, -68069), (278, 39326), (279, -74499), (280, -10203), (281, -5841), (282, 13178), (283, -119358), (284, -98445), (285, 87406), (286, -77302), (287, 107579), (288, -943)], [(255, 204417), (256, -247110), (257, -114947), (258, -19064), (259, -52067), (260, -62347), (261, -104768), (262, 69794), (263, -39636), (264, -118567), (265, -130027), (266, -125080), (267, 91774), (268, -89788), (269, 49798), (270, 23427), (271, -49582)], [(187, -50853), (188, -12331), (189, -98650), (190, -116062), (191, 50042), (192, 48783), (193, 163408), (194, -19931), (195, 179024), (196, -113034), (197, -75874), (198, 82034), (199, 9643), (200, 139329), (201, 120991), (202, -100289), (203, -129289)], [(119, 99988), (120, 220650), (121, -12403), (122, 238507), (123, -86320), (124, 100556), (125, -27360), (126, -139854), (127, -22916), (128, -25158), (129, 101241), (130, 30707), (131, -12108), (132, 39132), (133, -119782), (134, -57241), (135, 89461)], [(102, -68674), (103, -36673), (104, 57622), (105, 68515), (106, 115183), (107, 58240), (108, 56931), (109, -58213), (110, -44779), (111, -845), (112, -19967), (113, 14746), (114, 125505), (115, -89463), (116, -82135), (117, 89554), (118, -20501)], [(34, 91144), (35, -1239), (36, 27083), (37, -104128), (38, 63790), (39, -3761), (40, -19456), (41, -51333), (42, 22900), (43, 7480), (44, 74072), (45, -43737), (46, -113301), (47, -73637), (48, 94536), (49, -41914), (50, -12637)]],
  [[(17, -9417), (18, 6725), (19, 56039), (20, -92975), (21, -112424), (22, -43427), (23, 34990), (24, -82944), (25, 5502), (26, -74374), (27, -75400), (28, -23289), (29, -40021), (30, 119599), (31, 49729), (32, -57854), (33, -26641)], [(34, 56583), (35, 25589), (36, 87871), (37, -90991), (38, 102458), (39, 111340), (40, 21068), (41, 44394), (42, -129660), (43, 72614), (44, 51184), (45, 11325), (46, 105514), (47, 51627), (48, 116758), (49, 94841), (50, -18320)], [(340, 107690), (341, 115702), (342, -91650), (343, 99580), (344, -64082), (345, -65892), (346, -4509), (347, -46261), (348, -57929), (349, 45591), (350, 79760), (351, -5091), (352, -173443), (353, -45283), (354, 83142), (355, 2825), (356, -35761)], [(408, -54805), (409, -8789), (410, 4331), (411, -42606), (412, 12490), (413, 10691), (414, -6894), (415, 49771), (416, -15075), (417, -83188), (418, 42404), (419, 53631), (420, 38367), (421, -11429), (422, 72987), (423, 15118), (424, -40865)], [(255, 9921), (256, -52894), (257, -99898), (258, 73317), (259, 15328), (260, 37830), (261, -51778), (262, 50807), (263, -111187), (264, -18563), (265, -81801), (266, -84838), (267, -29041), (268, -53443), (269, -50809), (270, 6271), (271, -56006)], [(187, -60827), (188, -98521), (189, 14232), (190, -104223), (191, -20842), (192, -88196), (193, 78260), (194, 141651), (195, -130984), (196, -15069), (197, -95758), (198, -58012), (199, 132650), (200, 78833), (201, 279644), (202, -7100), (203, -101459)], [(170, -82542), (171, -14209), (172, 3332), (173, -67763), (174, -43198), (175, -40983), (176, -87587), (177, -5477), (178, -13741), (179, 928), (180, -82464), (181, 25776), (182, 3378), (183, -79082), (184, 57566), (185, 59789), (186, -34367)], [(102, -175110), (103, -19098), (104, 79426), (105, 170041), (106, 99008), (107, 40571), (108, 120390), (109, 24850), (110, -27100), (111, -94030), (112, -34725), (113, 12097), (114, 36982), (115, -18190), (116, -78946), (117, -7862), (118, 58987)]]
]

private def innerH3 : L2R := [
  [[(238, 122), (239, 32913), (240, -30885), (241, -19493), (242, 53961), (243, -29249), (244, -4753), (245, 10171), (246, 2007), (247, 45358), (248, -9213), (249, -3141), (250, 37717), (251, -13488), (252, -23196), (253, 6003), (254, 12851)], [(170, 1539), (171, -1646), (172, 593), (173, 1076), (174, 1036), (175, -1248), (176, 635), (177, -1829), (178, -133), (179, -948), (180, 247), (181, -1488), (182, -168), (183, 406), (184, -820), (185, 1204), (186, -428)], [(136, -35147), (137, -32431), (138, 4756), (139, 30511), (140, 351), (141, 18877), (142, -27380), (143, -10181), (144, 43364), (145, 13776), (146, 17533), (147, 52430), (148, -5721), (149, -13226), (150, 5952), (151, -34504), (152, 5609)], [(119, 11014), (120, 32310), (121, -5292), (122, 33766), (123, 4714), (124, 35036), (125, -8288), (126, -23908), (127, -9912), (128, -2983), (129, -3528), (130, 10715), (131, -8732), (132, 10614), (133, -26917), (134, 1270), (135, 17788)], [(51, -25370), (52, -66502), (53, 46202), (54, -23253), (55, 36293), (56, -952), (57, -63762), (58, 29243), (59, 5438), (60, 78201), (61, 37070), (62, -74617), (63, -14057), (64, 60536), (65, -80515), (66, -13581), (67, -9764)], [(408, -11118), (409, -3933), (410, -1397), (411, 5706), (412, -5251), (413, -4561), (414, 3659), (415, 2532), (416, -6524), (417, -23), (418, 302), (419, 6423), (420, -3203), (421, 4555), (422, -7854), (423, 3733), (424, 5231)], [(391, -26624), (392, -56441), (393, 17957), (394, -30846), (395, 146541), (396, 90766), (397, 40685), (398, -17971), (399, 29202), (400, -24958), (401, -6216), (402, -14868), (403, 53068), (404, -125693), (405, 53541), (406, -34367), (407, -513)], [(323, -2409), (324, 1477), (325, 894), (326, 5043), (327, -1914), (328, -661), (329, -6820), (330, 21), (331, -2419), (332, -6145), (333, -3178), (334, -671), (335, -4076), (336, 3775), (337, -6788), (338, -3690), (339, 7177)]],
  [[(306, -5659), (307, 28453), (308, 5325), (309, -3429), (310, -23018), (311, -7808), (312, 14147), (313, 8001), (314, 18965), (315, 16767), (316, 8868), (317, 1710), (318, -39456), (319, 5573), (320, -2902), (321, 9148), (322, 5610)], [(323, -2748), (324, 1908), (325, 1277), (326, 7086), (327, -1395), (328, -771), (329, -10410), (330, 1775), (331, -3105), (332, -8907), (333, -3686), (334, -1076), (335, -5367), (336, 5788), (337, -9338), (338, -5700), (339, 8530)], [(204, -8175), (205, -26432), (206, 20144), (207, -55021), (208, -31267), (209, 8570), (210, 13780), (211, 20530), (212, -9426), (213, 45902), (214, 71030), (215, -43722), (216, -35359), (217, -74082), (218, -14071), (219, 11173), (220, -20116)], [(187, -9682), (188, 11714), (189, -27994), (190, 144157), (191, 101458), (192, 3743), (193, 21084), (194, -18092), (195, 115796), (196, -64012), (197, 32296), (198, -25891), (199, 70512), (200, 61839), (201, 67713), (202, -111873), (203, -32089)], [(119, 73332), (120, -1943), (121, 33034), (122, 92153), (123, -47023), (124, -86264), (125, 32813), (126, -28998), (127, -25066), (128, -6590), (129, 117550), (130, -52304), (131, 29184), (132, 19253), (133, -45827), (134, 29941), (135, -47698)], [(51, -24669), (52, -67927), (53, 48860), (54, -20629), (55, 35031), (56, -4234), (57, -62326), (58, 27773), (59, 4017), (60, 78188), (61, 32888), (62, -81092), (63, -16197), (64, 52961), (65, -80494), (66, -13398), (67, -7762)], [(34, -76422), (35, -11408), (36, -100183), (37, 105096), (38, -90793), (39, -36914), (40, 18290), (41, 35917), (42, 18511), (43, -32752), (44, -74346), (45, -2423), (46, 78707), (47, 86231), (48, -157930), (49, -9467), (50, 29698)], [(391, -21306), (392, -30726), (393, 8141), (394, 1179), (395, 111127), (396, 82502), (397, 9861), (398, -16961), (399, 28918), (400, -52435), (401, 22900), (402, 21979), (403, 19993), (404, -78778), (405, 69668), (406, -24158), (407, 13692)]],
  [[(374, 29466), (375, 58799), (376, -24532), (377, -100162), (378, -66374), (379, -43236), (380, 63574), (381, -38806), (382, 29814), (383, 38299), (384, -5374), (385, -39764), (386, 37380), (387, -110194), (388, -52373), (389, -24315), (390, 91595)], [(391, -27839), (392, -78847), (393, 42783), (394, -68448), (395, 195071), (396, 93703), (397, 99285), (398, -4544), (399, 37988), (400, 11974), (401, -40490), (402, -49944), (403, 106279), (404, -193081), (405, 35556), (406, -39250), (407, -17489)], [(272, -45995), (273, -269967), (274, 113683), (275, -18367), (276, 77388), (277, -56368), (278, 123179), (279, -217701), (280, -42726), (281, -90942), (282, -19613), (283, -3309), (284, -35102), (285, 77401), (286, 53025), (287, 131963), (288, -31151)], [(255, 30937), (256, -28594), (257, -38661), (258, -100997), (259, -130839), (260, -92776), (261, -36883), (262, 52516), (263, 56064), (264, -128783), (265, -14619), (266, -99764), (267, 17517), (268, -40516), (269, -26844), (270, -24850), (271, -49212)], [(187, -85361), (188, -148200), (189, -26896), (190, 153657), (191, 70994), (192, -130018), (193, 29096), (194, -114370), (195, 117585), (196, -55087), (197, -3832), (198, -151069), (199, 97704), (200, -47627), (201, -33618), (202, -131814), (203, -248401)], [(119, 31568), (120, 75104), (121, 15332), (122, 180817), (123, 4006), (124, 54234), (125, 18374), (126, -68266), (127, -98875), (128, 27689), (129, 27902), (130, 54366), (131, -2692), (132, 74936), (133, -123572), (134, 57961), (135, -20358)], [(102, 6997), (103, -80863), (104, 13366), (105, 70544), (106, 187062), (107, 194955), (108, 79369), (109, -58961), (110, 9605), (111, 11332), (112, -225350), (113, 123540), (114, 38156), (115, -74516), (116, -115434), (117, 84414), (118, -69820)], [(34, -41907), (35, -29645), (36, 110197), (37, -1892), (38, 78018), (39, -74326), (40, -22312), (41, -382), (42, -24223), (43, 42197), (44, -9872), (45, 67156), (46, -47818), (47, -143056), (48, 122110), (49, 84035), (50, 23874)]],
  [[(391, -24003), (392, -29692), (393, 6826), (394, 6758), (395, 114275), (396, 88305), (397, 490), (398, -19090), (399, 33490), (400, -64092), (401, 29645), (402, 29246), (403, 13795), (404, -76747), (405, 77596), (406, -28845), (407, 16433)], [(408, -16644), (409, -5700), (410, -590), (411, 8143), (412, -8064), (413, -7093), (414, 5721), (415, 1658), (416, -9235), (417, 1853), (418, 3304), (419, 8111), (420, -5614), (421, 4822), (422, -12341), (423, 6491), (424, 7262)], [(289, 38406), (290, 22569), (291, 58480), (292, -88593), (293, -43326), (294, -38226), (295, -18274), (296, 26628), (297, -8761), (298, 21905), (299, 25730), (300, -45137), (301, 4498), (302, 7196), (303, 3551), (304, 50681), (305, -26152)], [(272, -134584), (273, 6853), (274, -29028), (275, 58173), (276, -2328), (277, 45490), (278, 15458), (279, -5797), (280, -65464), (281, -23656), (282, 54297), (283, 74494), (284, 5946), (285, -5410), (286, 89695), (287, 24088), (288, -48175)], [(204, 32023), (205, 10367), (206, -53651), (207, -8223), (208, -62042), (209, 19768), (210, 5571), (211, 92977), (212, -44485), (213, 1920), (214, 59012), (215, 27045), (216, -63059), (217, -18642), (218, -68654), (219, -57655), (220, -58830)], [(136, -16349), (137, -16849), (138, -1686), (139, 18728), (140, -554), (141, 12599), (142, -15924), (143, -2605), (144, 28751), (145, 5753), (146, 14292), (147, 28476), (148, -1385), (149, -9415), (150, 5580), (151, -20391), (152, 5672)], [(119, -11748), (120, 92437), (121, -13482), (122, -42296), (123, -69826), (124, 19852), (125, -50531), (126, -13015), (127, 62300), (128, -29806), (129, 25574), (130, 19045), (131, -39766), (132, 17552), (133, 15188), (134, -125366), (135, 87671)], [(51, -18993), (52, -56572), (53, 41315), (54, -17572), (55, 30877), (56, -5787), (57, -55529), (58, 25059), (59, 6177), (60, 70842), (61, 35200), (62, -70649), (63, -9993), (64, 52504), (65, -74495), (66, -10387), (67, -10971)]],
  [[(34, -58166), (35, -32395), (36, -91120), (37, -26083), (38, 35064), (39, -80111), (40, -132129), (41, -11845), (42, 39191), (43, 29071), (44, -18619), (45, -38496), (46, -15102), (47, 74855), (48, 132796), (49, 47764), (50, -80046)], [(51, -28459), (52, -75255), (53, 50636), (54, -25901), (55, 40096), (56, 446), (57, -67662), (58, 32711), (59, 3774), (60, 84675), (61, 38493), (62, -82171), (63, -16154), (64, 64549), (65, -86295), (66, -17304), (67, -8694)], [(357, 64891), (358, 53168), (359, 94002), (360, 22547), (361, -14212), (362, 18621), (363, -2775), (364, 49791), (365, -38885), (366, 42340), (367, 27737), (368, -6722), (369, 2772), (370, -29198), (371, 4207), (372, 25798), (373, 40410)], [(340, 63398), (341, 20238), (342, -2338), (343, -79151), (344, -100023), (345, -122602), (346, -68553), (347, -32161), (348, -115106), (349, 2372), (350, 178257), (351, -1083), (352, -63123), (353, 60069), (354, 32788), (355, 41219), (356, -41562)], [(272, -42854), (273, -95543), (274, -92378), (275, 113079), (276, 5928), (277, -10799), (278, 125561), (279, -108015), (280, -80520), (281, -49486), (282, -7791), (283, 32133), (284, -59726), (285, 44242), (286, 9582), (287, 79754), (288, -44484)], [(204, -7150), (205, -41243), (206, 1612), (207, -52538), (208, -31844), (209, 12992), (210, 14420), (211, 40382), (212, -15766), (213, 43366), (214, 85241), (215, -32797), (216, -39418), (217, -76480), (218, -32649), (219, -28029), (220, -45063)], [(187, -98997), (188, -40858), (189, 4329), (190, 50332), (191, 143054), (192, -49529), (193, -27270), (194, 85757), (195, 160104), (196, -79527), (197, -146609), (198, -25490), (199, 206916), (200, -21586), (201, 143144), (202, -176048), (203, 43417)], [(119, 70835), (120, 41748), (121, 31875), (122, 232434), (123, -60258), (124, 2994), (125, 84435), (126, -71576), (127, -62633), (128, -3431), (129, 76703), (130, -27100), (131, 66730), (132, -45354), (133, -23359), (134, 79647), (135, -69912)]]
]

private def innerH4 : L2R := [
  [[(374, -8007), (375, -9191), (376, 7031), (377, 18731), (378, 16688), (379, 7069), (380, -33309), (381, 22908), (382, -21975), (383, -14155), (384, 2360), (385, 11960), (386, -17521), (387, 41261), (388, 24793), (389, 17083), (390, -12375)], [(391, 501), (392, 17614), (393, -8695), (394, 30538), (395, -14554), (396, 7644), (397, -29430), (398, -3290), (399, 3880), (400, -35654), (401, 30548), (402, 37448), (403, -28072), (404, 31323), (405, 26805), (406, 5018), (407, 15361)], [(272, 71589), (273, -136803), (274, 90520), (275, -33464), (276, 131131), (277, 52251), (278, 33340), (279, -120318), (280, -3243), (281, -5303), (282, -14179), (283, -1135), (284, -44830), (285, 20330), (286, 20066), (287, -1082), (288, 22375)], [(255, 46778), (256, -86936), (257, -31846), (258, -35169), (259, -89623), (260, 66392), (261, 52725), (262, 74326), (263, 7760), (264, 77709), (265, -11469), (266, -50374), (267, 34368), (268, -68088), (269, -72831), (270, 38935), (271, 49211)], [(187, -29755), (188, -20490), (189, -9355), (190, -8724), (191, -420), (192, 6383), (193, 18413), (194, -15869), (195, 35342), (196, -19116), (197, -1173), (198, -4434), (199, 298), (200, -4741), (201, -21511), (202, -7236), (203, -37578)], [(119, 90510), (120, 21284), (121, 31088), (122, 149833), (123, -45023), (124, -65302), (125, 39553), (126, -52812), (127, -44807), (128, -1252), (129, 123360), (130, -43858), (131, 36871), (132, 19341), (133, -69367), (134, 49541), (135, -51944)], [(102, -3885), (103, -35309), (104, 80436), (105, 159247), (106, 90724), (107, 42699), (108, 25582), (109, 50051), (110, 66918), (111, -32276), (112, -55079), (113, -40564), (114, 15244), (115, -51161), (116, -9691), (117, 75052), (118, 15752)], [(34, -30339), (35, 3740), (36, -67914), (37, 47711), (38, -64053), (39, 35104), (40, 14649), (41, 10232), (42, 14440), (43, -16367), (44, -19907), (45, -22873), (46, 83415), (47, 125444), (48, -104551), (49, -15957), (50, -15478)]],
  [[(17, 367), (18, 3136), (19, -5929), (20, 10967), (21, 18795), (22, 7756), (23, -7993), (24, 9229), (25, -796), (26, 14529), (27, 9042), (28, -1368), (29, 8968), (30, -16149), (31, -7066), (32, 8192), (33, -2131)], [(34, -37905), (35, 1173), (36, 25234), (37, 21395), (38, -743), (39, 72867), (40, 5701), (41, 14216), (42, -38135), (43, 37122), (44, 3897), (45, 12161), (46, 126573), (47, 121804), (48, -4178), (49, 63143), (50, -37438)], [(340, -4045), (341, 72332), (342, -95184), (343, 64799), (344, 55055), (345, -3208), (346, 135825), (347, 15065), (348, 54229), (349, -824), (350, 39), (351, -5703), (352, -224872), (353, -103304), (354, 108407), (355, 234595), (356, -32606)], [(408, -54582), (409, -69129), (410, -491), (411, 62084), (412, 82121), (413, 113039), (414, -61497), (415, -59140), (416, 49500), (417, -43390), (418, 33946), (419, -4263), (420, 49541), (421, 44423), (422, -63540), (423, 1929), (424, -49465)], [(255, 34758), (256, -74097), (257, -29722), (258, -7850), (259, -49713), (260, 93002), (261, 64407), (262, 71991), (263, 31), (264, 115045), (265, -29480), (266, -26161), (267, 22166), (268, -64045), (269, -61779), (270, 41868), (271, 41205)], [(187, 69440), (188, -55628), (189, -9109), (190, -1236), (191, -15865), (192, -126003), (193, -1966), (194, -23758), (195, -147963), (196, 71819), (197, -56569), (198, -59019), (199, 14180), (200, -5937), (201, 93871), (202, -18296), (203, -108337)], [(170, 45926), (171, -76353), (172, 12994), (173, 24894), (174, 6436), (175, -43886), (176, 52264), (177, -33694), (178, -338), (179, -4695), (180, -28765), (181, 3605), (182, -15455), (183, 17269), (184, 10553), (185, 42421), (186, 4763)], [(102, 63709), (103, -30233), (104, 59956), (105, 174949), (106, 137292), (107, 149174), (108, 39595), (109, 54850), (110, 94781), (111, 10414), (112, -176559), (113, 5362), (114, -43526), (115, -35045), (116, -35762), (117, 87257), (118, -16158)]],
  [[(34, -26906), (35, -8273), (36, -84727), (37, -3492), (38, -32471), (39, 31011), (40, -50096), (41, -31561), (42, 56099), (43, 1416), (44, 15103), (45, -58663), (46, 50218), (47, 165334), (48, -9966), (49, -13136), (50, -83715)], [(51, 6980), (52, 6456), (53, -4488), (54, 3901), (55, -2625), (56, -4719), (57, 5225), (58, -762), (59, 322), (60, -2690), (61, 3203), (62, -1024), (63, 6576), (64, -475), (65, 325), (66, 2225), (67, -3051)], [(357, 32101), (358, 18056), (359, -51538), (360, -47795), (361, -95224), (362, -48945), (363, 22134), (364, 62147), (365, -24595), (366, -58005), (367, 4629), (368, 45781), (369, 26420), (370, 50760), (371, 19403), (372, 29028), (373, -48578)], [(340, 5319), (341, -54688), (342, 108005), (343, -231806), (344, -1035), (345, -173736), (346, 22813), (347, 170850), (348, -80332), (349, -83017), (350, 127233), (351, -18340), (352, -66422), (353, -75652), (354, -28481), (355, 97524), (356, -60025)], [(272, 61514), (273, -122079), (274, 64697), (275, -32648), (276, 113670), (277, 73028), (278, 26309), (279, -94359), (280, -15413), (281, -4676), (282, -4889), (283, 24826), (284, -18902), (285, -2546), (286, 29568), (287, -19511), (288, 19769)], [(204, 37967), (205, 38765), (206, -66568), (207, 45430), (208, -29033), (209, 10204), (210, -5054), (211, 66325), (212, -30624), (213, -42330), (214, -14218), (215, 67957), (216, -26781), (217, 55646), (218, -53119), (219, -58925), (220, -35593)], [(187, 52669), (188, 54379), (189, -53908), (190, -25992), (191, 101675), (192, 2814), (193, -17126), (194, -14441), (195, 103722), (196, -6029), (197, -138960), (198, 84582), (199, 30433), (200, 5713), (201, 64988), (202, -134649), (203, 59613)], [(119, 117255), (120, 119484), (121, 31295), (122, 184440), (123, -136178), (124, -49763), (125, 17860), (126, -97607), (127, 1237), (128, -47091), (129, 188138), (130, -56560), (131, 19563), (132, 18265), (133, -64188), (134, -44051), (135, 12560)]],
  [[(102, -130310), (103, -25447), (104, 147320), (105, 295413), (106, 167450), (107, 77042), (108, 128086), (109, 45517), (110, 8191), (111, -61188), (112, -41838), (113, -57282), (114, 90095), (115, -83276), (116, -97289), (117, 117614), (118, 53594)], [(119, 105920), (120, 39902), (121, 66398), (122, 336666), (123, -78494), (124, -33232), (125, 108901), (126, -124737), (127, -136030), (128, -18663), (129, 160600), (130, -36912), (131, 64456), (132, 32092), (133, -114376), (134, 135420), (135, -130787)], [(0, -183763), (1, -128453), (2, -9583), (3, -1125), (4, 72118), (5, -7023), (6, -235607), (7, -102228), (8, -80783), (9, 50624), (10, -284191), (11, -87498), (12, 27393), (13, -78782), (14, -66829), (15, 176022), (16, 87265)], [(68, -1203), (69, 50455), (70, -7502), (71, 90462), (72, -23350), (73, -144343), (74, -40506), (75, 13818), (76, -71438), (77, 133928), (78, -235844), (79, -141312), (80, 281870), (81, 92536), (82, -113614), (83, 4674), (84, -20093)], [(340, -65068), (341, -18392), (342, 25544), (343, -53326), (344, 80938), (345, -39880), (346, 43473), (347, 142249), (348, 101862), (349, -68969), (350, -38134), (351, 29222), (352, -61539), (353, -27177), (354, 7525), (355, 126456), (356, 32882)], [(272, 145424), (273, -93791), (274, 13027), (275, 98646), (276, 120969), (277, -15573), (278, 55639), (279, -186543), (280, -4371), (281, 20113), (282, -43812), (283, -93793), (284, -136741), (285, 122437), (286, -35541), (287, 40836), (288, 56283)], [(255, 1349), (256, -34559), (257, -68042), (258, -64663), (259, -187706), (260, 63616), (261, 48674), (262, 74744), (263, -4950), (264, 171), (265, 57211), (266, -175383), (267, 32971), (268, -84278), (269, -187210), (270, -1333), (271, 78491)], [(187, -86250), (188, -31286), (189, 43514), (190, -77058), (191, -22176), (192, 38523), (193, -72171), (194, 78667), (195, -76803), (196, 44238), (197, -60951), (198, 33263), (199, 42639), (200, -74834), (201, -3027), (202, 86091), (203, 79717)]]
]

private def innerH5 : L2R := [
  [[(85, 5429), (86, -3873), (87, 2201), (88, 8931), (89, -4156), (90, 6797), (91, 13962), (92, 920), (93, 2523), (94, 18), (95, -6655), (96, 9377), (97, -6881), (98, -8105), (99, -10241), (100, 4085), (101, -1016)], [(102, 123599), (103, 6896), (104, -37221), (105, -12716), (106, 38667), (107, 119833), (108, -12862), (109, 3582), (110, 47701), (111, 69662), (112, -141265), (113, 49731), (114, -77675), (115, 18556), (116, -9803), (117, 21323), (118, -51903)], [(68, 54382), (69, -26652), (70, -146183), (71, -43263), (72, 13423), (73, 21264), (74, 62701), (75, -62559), (76, 168484), (77, -21633), (78, 19153), (79, -11912), (80, -624), (81, 1544), (82, -4313), (83, 3100), (84, 25120)], [(51, -580), (52, -283), (53, -1857), (54, 406), (55, -1075), (56, 4234), (57, 231), (58, 1169), (59, -2840), (60, -1386), (61, 1451), (62, 1499), (63, 3083), (64, 3090), (65, -2302), (66, -2525), (67, -1704)], [(408, -25493), (409, -51793), (410, 147), (411, 56386), (412, 60396), (413, 78315), (414, -44578), (415, -57378), (416, 39819), (417, -6033), (418, 15454), (419, -15022), (420, 26344), (421, 31981), (422, -70702), (423, -1709), (424, -25680)], [(255, 15481), (256, -30674), (257, -21220), (258, -4585), (259, -15727), (260, -22746), (261, -16477), (262, 20022), (263, -14849), (264, -16342), (265, -27848), (266, -12192), (267, 8953), (268, -18351), (269, -11708), (270, 10833), (271, -22763)], [(323, -689), (324, -38571), (325, 2242), (326, 20550), (327, 37504), (328, 3941), (329, -18520), (330, 51530), (331, -511), (332, -6629), (333, 33885), (334, -6662), (335, 11536), (336, 4177), (337, -2983), (338, -39528), (339, -46105)], [(170, 27148), (171, -68258), (172, 12792), (173, 11127), (174, -293), (175, -44259), (176, 30260), (177, -31284), (178, -2308), (179, -3977), (180, -37036), (181, 5829), (182, -13000), (183, 2272), (184, 17447), (185, 46509), (186, -1217)]],
  [[(102, -1133), (103, 50888), (104, 11614), (105, 108679), (106, 100531), (107, 165258), (108, 118351), (109, -31298), (110, -72731), (111, 91673), (112, -98353), (113, 30874), (114, 20052), (115, -5464), (116, -144716), (117, 90944), (118, -20565)], [(119, -7502), (120, 118330), (121, 34566), (122, 155373), (123, -134507), (124, 86495), (125, 17784), (126, -131495), (127, -34455), (128, -113512), (129, 80479), (130, 6561), (131, -38736), (132, 50603), (133, -33841), (134, -48643), (135, 10590)], [(0, -77145), (1, -124717), (2, 82011), (3, 24210), (4, 105976), (5, 135519), (6, -114549), (7, 94796), (8, 108168), (9, 18131), (10, -103865), (11, -116467), (12, -60849), (13, -9994), (14, 74395), (15, -91101), (16, 39023)], [(68, -5783), (69, 1395), (70, -180715), (71, 86889), (72, -1296), (73, -70698), (74, -30449), (75, -39552), (76, 126271), (77, 106720), (78, 12754), (79, -88741), (80, 99479), (81, -63400), (82, -85759), (83, 65659), (84, 39278)], [(340, 25360), (341, 63806), (342, -131778), (343, 55709), (344, -122502), (345, -231604), (346, -92486), (347, -26883), (348, 5569), (349, -64103), (350, 176387), (351, -60241), (352, -206765), (353, 114048), (354, 41425), (355, 32581), (356, 83696)], [(272, 119172), (273, -5283), (274, -681), (275, 75452), (276, 63648), (277, -47774), (278, -21257), (279, -133141), (280, 22043), (281, 24818), (282, -39157), (283, -86039), (284, -41734), (285, 115241), (286, 15499), (287, 1588), (288, 81899)], [(255, 59561), (256, -31751), (257, -36613), (258, -54845), (259, -104711), (260, 38892), (261, 30959), (262, -8854), (263, 44910), (264, -51044), (265, 65032), (266, -156889), (267, 74242), (268, -30888), (269, -73669), (270, -41121), (271, 92710)], [(187, 62701), (188, -31261), (189, -103110), (190, -63177), (191, 83833), (192, -29555), (193, -76035), (194, -169275), (195, -49945), (196, 140004), (197, -204935), (198, 138310), (199, -47804), (200, -63495), (201, -8941), (202, -41808), (203, -96097)]],
  [[(170, 54046), (171, -69890), (172, 13479), (173, 32208), (174, 12050), (175, -37850), (176, 59634), (177, -29756), (178, -1228), (179, -5165), (180, -17156), (181, -1042), (182, -14643), (183, 24927), (184, 3672), (185, 31338), (186, 8809)], [(187, -77308), (188, -150113), (189, 32091), (190, -80926), (191, -26473), (192, -121859), (193, -55969), (194, 52783), (195, -190216), (196, 91483), (197, -147656), (198, -67743), (199, 105363), (200, -100055), (201, 99718), (202, 38101), (203, -104177)], [(153, 2658), (154, 101083), (155, -7517), (156, 125390), (157, -7864), (158, -56672), (159, 7851), (160, -6270), (161, 2371), (162, -20963), (163, 50748), (164, -82559), (165, -115076), (166, 23679), (167, 79409), (168, -60179), (169, -16834)], [(136, 1191), (137, -2550), (138, -1412), (139, -2979), (140, -6033), (141, -4654), (142, -21779), (143, -1220), (144, 3256), (145, -11167), (146, 1498), (147, -6633), (148, -6515), (149, 1956), (150, 5443), (151, 1073), (152, -2055)], [(68, 74803), (69, 7719), (70, -122733), (71, -24452), (72, -1882), (73, -56137), (74, 59017), (75, -51467), (76, 113038), (77, 25849), (78, -162440), (79, -89184), (80, 173494), (81, 97879), (82, -63938), (83, -24766), (84, 4739)], [(340, 49783), (341, 92855), (342, -97663), (343, 107793), (344, -23724), (345, 1893), (346, 57892), (347, -146255), (348, 32754), (349, 51080), (350, 43959), (351, 11558), (352, -143538), (353, -23001), (354, 106514), (355, 41296), (356, -19788)], [(408, -43277), (409, -67722), (410, 783), (411, 65141), (412, 78865), (413, 102557), (414, -58517), (415, -63659), (416, 48680), (417, -24187), (418, 26460), (419, -9502), (420, 41239), (421, 39424), (422, -77259), (423, 870), (424, -40282)], [(255, -63762), (256, 43109), (257, -14633), (258, -12824), (259, -78217), (260, -48984), (261, -41108), (262, -1439), (263, -58752), (264, -75587), (265, 68797), (266, -53529), (267, -13675), (268, -3645), (269, -98403), (270, -460), (271, 11606)]]
]

private def innerH6 : L2R := [
  [[(119, 22256), (120, 109463), (121, -7289), (122, -8818), (123, -96127), (124, 10427), (125, -46537), (126, -37502), (127, 69947), (128, -51172), (129, 67841), (130, -10842), (131, -34381), (132, 11124), (133, 7161), (134, -130264), (135, 92499)], [(136, -2997), (137, -2857), (138, -2302), (139, 1169), (140, 78), (141, 1843), (142, -4157), (143, 1039), (144, 5934), (145, -491), (146, 3712), (147, 3693), (148, -107), (149, -4195), (150, 2126), (151, -1565), (152, 883)], [(17, 5597), (18, -7171), (19, 7518), (20, -1658), (21, -3526), (22, -7648), (23, 6125), (24, 1380), (25, -1844), (26, 1229), (27, 7480), (28, -7543), (29, 3143), (30, -353), (31, -4924), (32, 6142), (33, -4007)], [(0, -10959), (1, -22704), (2, 22578), (3, -2649), (4, 70371), (5, 8394), (6, -62590), (7, 73405), (8, 65549), (9, 23030), (10, 41306), (11, -62525), (12, 12369), (13, 7137), (14, 38225), (15, -207220), (16, 54182)], [(357, 3519), (358, -100), (359, -62974), (360, -43357), (361, -68315), (362, -39544), (363, 17267), (364, 32109), (365, -7029), (366, -55185), (367, -5761), (368, 37090), (369, 18566), (370, 47030), (371, 13046), (372, 17261), (373, -46547)], [(289, 27351), (290, 11963), (291, 38874), (292, -56802), (293, -28122), (294, -26622), (295, -8967), (296, 16890), (297, -7622), (298, 13988), (299, 14714), (300, -31795), (301, 2779), (302, 4428), (303, 267), (304, 35539), (305, -16015)], [(272, 1474), (273, -48350), (274, 8212), (275, -7607), (276, -12730), (277, -20797), (278, 27670), (279, -16946), (280, -4202), (281, -16327), (282, -7201), (283, -10773), (284, -3794), (285, 5985), (286, -18529), (287, 25701), (288, -8330)], [(204, 33042), (205, 30944), (206, -56128), (207, 31486), (208, -30620), (209, 9886), (210, -1423), (211, 61092), (212, -28904), (213, -30954), (214, -1235), (215, 54117), (216, -29685), (217, 38222), (218, -50024), (219, -51188), (220, -34489)]],
  [[(187, -101465), (188, -9528), (189, -33623), (190, -136886), (191, 102767), (192, 59045), (193, -42650), (194, 75660), (195, 106553), (196, -13092), (197, -237882), (198, 125555), (199, 111448), (200, -50815), (201, 97871), (202, -88804), (203, 87379)], [(204, 39054), (205, 45466), (206, -64365), (207, 50772), (208, -22961), (209, 6935), (210, -7444), (211, 56040), (212, -28018), (213, -46674), (214, -29211), (215, 72371), (216, -19125), (217, 65755), (218, -43711), (219, -50189), (220, -24762)], [(85, -3726), (86, -13362), (87, 13156), (88, 746), (89, -11204), (90, -4355), (91, -3383), (92, -4205), (93, -17376), (94, 577), (95, 4392), (96, -7205), (97, -6333), (98, 1308), (99, -9029), (100, 7794), (101, 6497)], [(153, -23577), (154, 25563), (155, -18603), (156, 88857), (157, 6292), (158, -74700), (159, 34198), (160, 21151), (161, 7786), (162, 11231), (163, 101232), (164, -3187), (165, -17905), (166, 8101), (167, 75283), (168, 17676), (169, 50184)], [(0, -119396), (1, -83726), (2, -9932), (3, -16328), (4, 107738), (5, -53645), (6, -218087), (7, -22993), (8, -18411), (9, 71017), (10, -124311), (11, -101888), (12, 64278), (13, -45120), (14, -30905), (15, -100505), (16, 123649)], [(357, 16304), (358, 9333), (359, -65014), (360, -51644), (361, -91159), (362, -49259), (363, 21349), (364, 51648), (365, -14888), (366, -64700), (367, -2509), (368, 47606), (369, 24922), (370, 56228), (371, 17231), (372, 25977), (373, -52562)], [(340, 45750), (341, 3292), (342, 46958), (343, -128134), (344, -69341), (345, -136339), (346, -36654), (347, -20730), (348, -79457), (349, -39191), (350, 129614), (351, -4778), (352, -23922), (353, -8721), (354, -19159), (355, -98426), (356, -58524)], [(272, 20613), (273, 47147), (274, -67108), (275, 75091), (276, 197), (277, -67050), (278, 58778), (279, -33464), (280, 10801), (281, 1373), (282, -47328), (283, -45807), (284, -89246), (285, 48460), (286, -59806), (287, 49083), (288, -14078)]]
]

private def innerH7 : L2R := [
  [[(255, -47618), (256, 15878), (257, -43560), (258, -9081), (259, -94306), (260, -35567), (261, -32906), (262, 8544), (263, -71180), (264, -75935), (265, 54972), (266, -90665), (267, -4398), (268, -18126), (269, -128309), (270, -10212), (271, 15613)], [(272, 48965), (273, 10604), (274, -89962), (275, 95721), (276, -2111), (277, -73263), (278, 69726), (279, -68951), (280, -1031), (281, -5842), (282, -52295), (283, -49938), (284, -79594), (285, 68720), (286, -55426), (287, 47483), (288, 1363)], [(238, -13763), (239, 4196), (240, 11394), (241, -9030), (242, 13214), (243, -12015), (244, -27723), (245, -32224), (246, -665), (247, -17045), (248, 10862), (249, 31840), (250, -7667), (251, -2705), (252, -10905), (253, -5490), (254, -2857)], [(221, -10484), (222, -11204), (223, -3759), (224, -9888), (225, 26932), (226, 1900), (227, 11873), (228, 13200), (229, 8032), (230, 6475), (231, 14355), (232, -6190), (233, 17417), (234, 13863), (235, -3658), (236, -8797), (237, -16504)], [(153, 74968), (154, 84228), (155, 35314), (156, 127648), (157, -2384), (158, -74219), (159, -27082), (160, -30005), (161, -44746), (162, -29612), (163, 43810), (164, -9740), (165, -22673), (166, 22067), (167, 104275), (168, -35809), (169, -20585)], [(0, -91184), (1, -48128), (2, -28073), (3, -20448), (4, 43364), (5, -68780), (6, -147152), (7, -70029), (8, -59772), (9, 50580), (10, -128422), (11, -43706), (12, 60070), (13, -41007), (14, -59935), (15, 46845), (16, 74268)], [(68, 16723), (69, 16124), (70, 7181), (71, -9131), (72, -2147), (73, -63376), (74, 24737), (75, 17577), (76, -20159), (77, 22515), (78, -179219), (79, -65302), (80, 142177), (81, 92865), (82, -52156), (83, -24297), (84, -18984)], [(340, -2016), (341, -19646), (342, -10023), (343, 6528), (344, -12003), (345, 6354), (346, 104), (347, 14143), (348, -43418), (349, 4895), (350, 2847), (351, -42053), (352, 9500), (353, -3949), (354, -19228), (355, 24641), (356, 1794)]]
]

private def innerH : L2M := [innerH0, innerH1, innerH2, innerH3, innerH4, innerH5, innerH6, innerH7]

private def innerG0 : L2R := [
  [[(0, 277), (1, -55), (2, 642), (3, 790), (4, -120), (5, -1283), (6, 681), (7, -14), (8, -410), (9, -32), (10, -30), (11, -416), (12, 659), (13, 30), (14, -489), (15, 73), (16, 538)], [(68, 765), (69, 333), (70, -184), (71, 913), (72, -1109), (73, 424), (74, 292), (75, 278), (76, -254), (77, 254), (78, -490), (79, 946), (80, -460), (81, 347), (82, 730), (83, 236), (84, -473)], [(102, -18679), (103, 4448), (104, -56088), (105, -13864), (106, -21116), (107, -68665), (108, 19153), (109, 19333), (110, -17803), (111, 61690), (112, 88216), (113, -5622), (114, 73279), (115, -126066), (116, 41563), (117, 64953), (118, 82661)], [(119, -1579), (120, 6919), (121, 3576), (122, 2099), (123, -2244), (124, 5662), (125, 1404), (126, 7465), (127, -2704), (128, -1563), (129, -3692), (130, 2005), (131, 800), (132, -4014), (133, 608), (134, 293), (135, -2607)], [(187, 1763), (188, -4256), (189, -1032), (190, 3959), (191, -6693), (192, 2230), (193, -3576), (194, 2529), (195, -571), (196, 6354), (197, -1677), (198, 1233), (199, 7557), (200, 1906), (201, -4634), (202, 6812), (203, -2965)], [(255, 15525), (256, -21158), (257, 17987), (258, 15540), (259, -20165), (260, -2246), (261, 30806), (262, 29548), (263, 14949), (264, 4270), (265, 28729), (266, 8579), (267, -2148), (268, 11064), (269, 13324), (270, 5201), (271, -24399)], [(272, 489), (273, 490), (274, 216), (275, -428), (276, -36), (277, -381), (278, 134), (279, 270), (280, -83), (281, -182), (282, 563), (283, -30), (284, -307), (285, 166), (286, -169), (287, -182), (288, -206)], [(340, -253), (341, -18), (342, -75), (343, 257), (344, -226), (345, -167), (346, -115), (347, -151), (348, 297), (349, -245), (350, -276), (351, 18), (352, 66), (353, 17), (354, 411), (355, -312), (356, -369)]],
  [[(51, -466), (52, 225), (53, 70), (54, 377), (55, -777), (56, 86), (57, -129), (58, -124), (59, -65), (60, 210), (61, 232), (62, -94), (63, 17), (64, 412), (65, -276), (66, 103), (67, -646)], [(85, -62445), (86, 33306), (87, -53587), (88, 8294), (89, 6572), (90, -39929), (91, 14498), (92, -149), (93, -121992), (94, 14775), (95, 51185), (96, 33481), (97, 18633), (98, 87112), (99, -32228), (100, -147073), (101, 90427)], [(102, 34847), (103, -9379), (104, 8519), (105, -207), (106, -46621), (107, 4471), (108, 2842), (109, 20931), (110, 23776), (111, 45935), (112, 40688), (113, -39092), (114, 118515), (115, -21417), (116, 82469), (117, 5469), (118, 88084)], [(170, 2046), (171, 733), (172, -1600), (173, 123), (174, 5307), (175, 2155), (176, 2927), (177, -2041), (178, 223), (179, -2298), (180, -4964), (181, -939), (182, 3266), (183, 1426), (184, 1698), (185, -3603), (186, -2533)], [(323, -24532), (324, 35904), (325, 62392), (326, 18317), (327, 36569), (328, -1387), (329, -1554), (330, 24424), (331, -14243), (332, -30454), (333, 20689), (334, -27663), (335, 2459), (336, 44846), (337, -37953), (338, -41182), (339, -58793)], [(255, 34105), (256, -46753), (257, 39971), (258, 34016), (259, -43153), (260, -6724), (261, 66168), (262, 64480), (263, 32152), (264, 9740), (265, 62105), (266, 16939), (267, -4240), (268, 23207), (269, 30890), (270, 10286), (271, -53898)], [(408, 1019), (409, -949), (410, -1095), (411, -413), (412, -1016), (413, -964), (414, 602), (415, -610), (416, 1432), (417, 257), (418, 659), (419, -1090), (420, 366), (421, 2059), (422, -1374), (423, 655), (424, 1310)]],
  [[(204, -98344), (205, 31217), (206, 93228), (207, 10757), (208, 49573), (209, -53498), (210, 27862), (211, -24609), (212, -78783), (213, 26053), (214, 29730), (215, 3340), (216, -56080), (217, -34254), (218, -65974), (219, 9680), (220, 96637)], [(221, 28324), (222, 9708), (223, -84090), (224, -73317), (225, 28085), (226, 55035), (227, 65411), (228, -127480), (229, -19545), (230, -1270), (231, 50626), (232, -87052), (233, 6421), (234, 67582), (235, 90689), (236, 47082), (237, -86079)], [(289, -33278), (290, -108919), (291, 40865), (292, 38897), (293, -27124), (294, 42101), (295, 60464), (296, 44607), (297, -28637), (298, -8093), (299, 16114), (300, 41739), (301, -24291), (302, 65254), (303, 35050), (304, -50053), (305, 5421)], [(357, -21827), (358, 21910), (359, -9745), (360, 5794), (361, -71212), (362, 114071), (363, 18044), (364, -34316), (365, -40704), (366, 1255), (367, 28401), (368, 62372), (369, -92733), (370, 83604), (371, 93306), (372, 16716), (373, -2963)], [(374, 26219), (375, 102477), (376, 77850), (377, -4628), (378, -18736), (379, 60316), (380, 17239), (381, -7678), (382, 79947), (383, 652), (384, -3621), (385, 33511), (386, 65001), (387, -109430), (388, -40074), (389, -1085), (390, -10662)], [(17, 15932), (18, 60648), (19, -46986), (20, -26883), (21, -64201), (22, 44795), (23, -55109), (24, -42990), (25, 2259), (26, 91256), (27, 97233), (28, -2224), (29, 1736), (30, -50247), (31, -24000), (32, 1509), (33, 72003)]],
  [[(238, 826), (239, -6922), (240, -4719), (241, -1578), (242, 1806), (243, 2673), (244, 4210), (245, -7270), (246, -9927), (247, 5310), (248, -6), (249, 1005), (250, -1603), (251, -310), (252, 450), (253, -3336), (254, 5632)], [(306, 6688), (307, -19885), (308, 11610), (309, 48), (310, 67129), (311, 96072), (312, 25228), (313, -5618), (314, 13452), (315, -51370), (316, -17372), (317, -3985), (318, -45587), (319, 28239), (320, 4028), (321, -49588), (322, 36471)], [(374, -1000), (375, -50942), (376, -38241), (377, 16577), (378, 12612), (379, -41170), (380, -10822), (381, 27456), (382, -64937), (383, -28683), (384, 19215), (385, 40861), (386, 7160), (387, 91325), (388, -14748), (389, 20319), (390, 40366)], [(391, 6863), (392, 2171), (393, 9567), (394, -4474), (395, -6518), (396, 7214), (397, -538), (398, 10436), (399, 279), (400, -3629), (401, -8326), (402, -1636), (403, 4950), (404, 1254), (405, -7952), (406, 10603), (407, -12351)], [(34, 62289), (35, 8536), (36, 40532), (37, -38464), (38, 38245), (39, 7299), (40, 7578), (41, 13510), (42, -17800), (43, -21947), (44, -81573), (45, -50679), (46, 737), (47, 43210), (48, 25025), (49, -18317), (50, 2705)]],
  [[(374, -2622), (375, -11006), (376, -11879), (377, 2021), (378, 3714), (379, -2063), (380, -2637), (381, 3169), (382, -12923), (383, -6435), (384, 3531), (385, 7451), (386, 5242), (387, 14158), (388, -688), (389, 3779), (390, 5064)], [(17, 8561), (18, 17129), (19, -11614), (20, -7180), (21, -17986), (22, 11997), (23, -9936), (24, -9145), (25, 902), (26, 23625), (27, 26756), (28, -4270), (29, -3476), (30, -12301), (31, -4530), (32, 2182), (33, 17598)], [(34, 35933), (35, 3015), (36, 25775), (37, -18161), (38, 24404), (39, 2004), (40, -867), (41, 9345), (42, -10410), (43, -17760), (44, -47118), (45, -29417), (46, 1946), (47, 28525), (48, 8515), (49, -10136), (50, 4977)], [(102, -12980), (103, 1916), (104, -27666), (105, -7498), (106, -5477), (107, -33875), (108, 7101), (109, 7282), (110, -12463), (111, 26910), (112, 37799), (113, 966), (114, 22592), (115, -59048), (116, 10483), (117, 30022), (118, 31735)]],
  [[(85, 11546), (86, -12832), (87, 14546), (88, -6100), (89, -5661), (90, 8120), (91, -3883), (92, -7535), (93, 24747), (94, 9803), (95, -26003), (96, -10287), (97, -18051), (98, 11879), (99, 1667), (100, 36754), (101, -8121)], [(102, -36719), (103, 1974), (104, -60718), (105, -18510), (106, -556), (107, -74625), (108, 9201), (109, 12501), (110, -37175), (111, 53326), (112, 71251), (113, 11173), (114, 19951), (115, -123901), (116, 832), (117, 62136), (118, 52127)], [(170, -4677), (171, 1699), (172, -3343), (173, 2101), (174, -4250), (175, 1079), (176, -638), (177, 1318), (178, -346), (179, 641), (180, 3760), (181, 1261), (182, -1347), (183, 659), (184, 1799), (185, 4479), (186, -644)]],
  [[(119, -256), (120, -602), (121, -686), (122, -22), (123, 658), (124, -389), (125, 94), (126, -686), (127, 238), (128, 452), (129, 530), (130, -482), (131, 99), (132, 438), (133, -214), (134, 146), (135, 293)], [(187, 972), (188, -2867), (189, -616), (190, 2773), (191, -4662), (192, 1797), (193, -2555), (194, 1717), (195, -526), (196, 4478), (197, -1258), (198, 914), (199, 5261), (200, 1211), (201, -3270), (202, 4849), (203, -2062)]],
  [[(255, 2960), (256, -4101), (257, 3599), (258, 3036), (259, -4001), (260, -479), (261, 5995), (262, 5840), (263, 2921), (264, 843), (265, 5657), (266, 1642), (267, -410), (268, 2187), (269, 2607), (270, 991), (271, -4743)]]
]

private def innerG1 : L2R := [
  [[(34, -71), (35, 40), (36, -99), (37, -71), (38, -97), (39, 36), (40, 80), (41, -32), (42, 37), (43, 155), (44, 66), (45, 66), (46, -40), (47, -120), (48, 128), (49, -2), (50, -72)], [(153, -11659), (154, 8517), (155, 5831), (156, -5732), (157, -5846), (158, -8394), (159, -2695), (160, 10589), (161, 8414), (162, 1182), (163, -7174), (164, -7076), (165, -54), (166, 731), (167, 1768), (168, 665), (169, -8882)], [(85, -58576), (86, 11446), (87, -34177), (88, -5465), (89, -7051), (90, -27561), (91, 6705), (92, -14303), (93, -98788), (94, 49268), (95, -8381), (96, 17341), (97, -27067), (98, 156941), (99, -35098), (100, -87077), (101, 101027)], [(238, 3786), (239, -8241), (240, 13767), (241, -1603), (242, -6090), (243, -9665), (244, -4425), (245, -577), (246, -3164), (247, -10985), (248, -3620), (249, -12947), (250, 8690), (251, -1970), (252, 7697), (253, 967), (254, 4480)], [(306, -392), (307, -280), (308, -1), (309, 672), (310, 337), (311, 463), (312, 168), (313, 131), (314, 13), (315, -405), (316, 117), (317, 5), (318, 289), (319, -171), (320, 376), (321, -275), (322, 122)], [(323, -13086), (324, 19070), (325, 31340), (326, 9025), (327, 18753), (328, -238), (329, -794), (330, 12454), (331, -7363), (332, -15409), (333, 10477), (334, -14090), (335, 1014), (336, 22776), (337, -18740), (338, -21104), (339, -30217)], [(391, 130), (392, -7), (393, 150), (394, -61), (395, -135), (396, 28), (397, 22), (398, 105), (399, -8), (400, 19), (401, -77), (402, 43), (403, 39), (404, 35), (405, -79), (406, 114), (407, -125)]],
  [[(187, 9307), (188, 6350), (189, -3615), (190, -8710), (191, -16320), (192, 2979), (193, -12845), (194, -11205), (195, 7555), (196, 7636), (197, 731), (198, -5895), (199, -6201), (200, -6307), (201, 3232), (202, 8291), (203, -5482)], [(204, 7163), (205, 8537), (206, 26523), (207, 4784), (208, 74578), (209, -53790), (210, 63754), (211, 31601), (212, -86838), (213, -2391), (214, 36394), (215, -38868), (216, -75987), (217, -20242), (218, -9083), (219, 20391), (220, 104722)], [(272, -19945), (273, -34952), (274, 19241), (275, 17117), (276, 4028), (277, 11755), (278, -52062), (279, 3763), (280, -24821), (281, -34480), (282, -42096), (283, -27200), (284, 55463), (285, -8186), (286, -26845), (287, -21941), (288, 25154)], [(340, -7747), (341, -720), (342, -3810), (343, 5725), (344, -9907), (345, -1970), (346, 122), (347, -5462), (348, 10501), (349, -6990), (350, -11133), (351, -2367), (352, 3350), (353, -675), (354, 12304), (355, -8832), (356, -11666)], [(357, -17240), (358, 63525), (359, -9651), (360, 28819), (361, 20360), (362, -53876), (363, -18710), (364, 33034), (365, -61577), (366, 10681), (367, -9141), (368, -15430), (369, 23860), (370, -72534), (371, -45858), (372, -61605), (373, 20922)], [(0, -34438), (1, -2830), (2, -38788), (3, -69218), (4, -4315), (5, 91247), (6, -55061), (7, 6596), (8, 16676), (9, 22993), (10, -3312), (11, 34726), (12, -44216), (13, -7922), (14, 52458), (15, -3483), (16, -47469)]],
  [[(221, 55433), (222, 1119), (223, -81664), (224, -27023), (225, -38414), (226, 21328), (227, 63858), (228, -95088), (229, -67351), (230, 37901), (231, 52882), (232, -85835), (233, -28179), (234, 13345), (235, 73201), (236, 8728), (237, -76341)], [(289, -32691), (290, -95981), (291, 30877), (292, 33598), (293, -29577), (294, 42361), (295, 59906), (296, 36629), (297, -21934), (298, -9035), (299, 16789), (300, 39257), (301, -28215), (302, 55916), (303, 34796), (304, -50268), (305, 8965)], [(357, -8471), (358, 14069), (359, -17101), (360, -2510), (361, -78524), (362, 115476), (363, 23214), (364, -28698), (365, -31629), (366, -1225), (367, 28900), (368, 66036), (369, -105243), (370, 86939), (371, 91719), (372, 25800), (373, 361)], [(374, 18293), (375, 103302), (376, 63092), (377, -8330), (378, -14482), (379, 83950), (380, 19206), (381, -15105), (382, 75309), (383, -7110), (384, -1652), (385, 44997), (386, 93644), (387, -125193), (388, -36493), (389, -1449), (390, -18603)], [(17, 14581), (18, 62375), (19, -40517), (20, -23763), (21, -67680), (22, 43852), (23, -54512), (24, -44962), (25, 4478), (26, 96470), (27, 98238), (28, 86), (29, 7723), (30, -56183), (31, -29806), (32, -4011), (33, 74301)]],
  [[(357, -4049), (358, 6935), (359, 2383), (360, 5430), (361, 4570), (362, -7575), (363, -2992), (364, 3102), (365, -5809), (366, 958), (367, -1310), (368, -5246), (369, 8948), (370, -10459), (371, -6290), (372, -7626), (373, 1496)], [(0, -25569), (1, -3192), (2, -18691), (3, -40468), (4, -6926), (5, 51876), (6, -34338), (7, 1743), (8, 1934), (9, 16173), (10, -2634), (11, 18270), (12, -21478), (13, -5370), (14, 32352), (15, -3197), (16, -30708)], [(17, 8421), (18, 20778), (19, -6488), (20, -4429), (21, -22595), (22, 12943), (23, -9657), (24, -12063), (25, 2931), (26, 30962), (27, 30179), (28, -2066), (29, 1993), (30, -19461), (31, -10597), (32, -3061), (33, 22127)], [(85, -24058), (86, 3979), (87, -12532), (88, -2849), (89, -3215), (90, -8627), (91, 1188), (92, -4002), (93, -36983), (94, 21268), (95, -8283), (96, 6012), (97, -13388), (98, 65323), (99, -12428), (100, -26703), (101, 39419)]],
  [[(153, 1439), (154, -748), (155, -916), (156, 822), (157, 889), (158, 1133), (159, 43), (160, -1243), (161, -618), (162, -491), (163, 746), (164, 837), (165, -263), (166, -20), (167, 10), (168, 74), (169, 988)], [(85, -34221), (86, -1090), (87, -12674), (88, -8169), (89, -8209), (90, -6662), (91, -355), (92, -9631), (93, -44935), (94, 40481), (95, -29689), (96, 2469), (97, -33792), (98, 115420), (99, -19413), (100, -19010), (101, 59134)], [(238, 2695), (239, -5944), (240, 9820), (241, -958), (242, -4549), (243, -6924), (244, -3314), (245, -664), (246, -2198), (247, -7754), (248, -2638), (249, -9210), (250, 6182), (251, -1556), (252, 5427), (253, 528), (254, 3112)]],
  [[(102, -21670), (103, 7305), (104, -24495), (105, -3752), (106, 12451), (107, -26632), (108, 8129), (109, -2480), (110, -14622), (111, -233), (112, 14914), (113, 15046), (114, -24030), (115, -35980), (116, -19367), (117, 21923), (118, -9757)], [(170, -5340), (171, 1403), (172, 457), (173, 21), (174, -3679), (175, -1065), (176, -480), (177, -778), (178, -2828), (179, 199), (180, 3220), (181, 2118), (182, -2143), (183, -1377), (184, -715), (185, 5238), (186, -377)]],
  [[(323, -2465), (324, 3686), (325, 6275), (326, 1798), (327, 3628), (328, -97), (329, -67), (330, 2523), (331, -1559), (332, -3102), (333, 2045), (334, -2909), (335, 358), (336, 4536), (337, -3791), (338, -4166), (339, -5991)]]
]

private def innerG2 : L2R := [
  [[(306, -106), (307, -103), (308, -110), (309, -73), (310, 30), (311, -157), (312, -257), (313, -150), (314, -242), (315, 192), (316, 236), (317, 224), (318, -35), (319, -297), (320, 5), (321, 199), (322, 4)], [(323, 2043), (324, -2005), (325, -2905), (326, -889), (327, -2720), (328, -603), (329, -329), (330, -1723), (331, 1357), (332, 1646), (333, -483), (334, 1877), (335, -49), (336, -2713), (337, 1570), (338, 1867), (339, 3871)], [(391, 10), (392, -59), (393, 20), (394, -5), (395, -41), (396, -29), (397, -99), (398, -50), (399, 27), (400, -6), (401, -15), (402, 18), (403, 119), (404, 28), (405, -61), (406, 71), (407, 21)], [(34, 971), (35, -435), (36, 318), (37, 18), (38, 449), (39, -7), (40, 156), (41, 782), (42, -360), (43, -871), (44, -1221), (45, -1182), (46, -447), (47, 736), (48, -649), (49, -742), (50, 521)], [(51, 1305), (52, -12739), (53, 10450), (54, -2236), (55, 28734), (56, 6556), (57, -1853), (58, -5114), (59, -7131), (60, 4797), (61, 1732), (62, 11627), (63, -12526), (64, -9601), (65, 7885), (66, -8725), (67, 11439)], [(119, -3840), (120, -8080), (121, -7239), (122, 7646), (123, 12355), (124, 1253), (125, -5200), (126, 1292), (127, 5472), (128, 7879), (129, 363), (130, -3128), (131, 1943), (132, 315), (133, 1466), (134, 6339), (135, 6218)]],
  [[(255, -498), (256, 1073), (257, -1551), (258, -877), (259, 1347), (260, 576), (261, -1449), (262, -2007), (263, -767), (264, -335), (265, -1765), (266, -64), (267, 3), (268, -629), (269, -994), (270, -21), (271, 1307)], [(408, -1360), (409, 236), (410, 49), (411, -45), (412, 264), (413, -1528), (414, -585), (415, -219), (416, 2001), (417, -426), (418, -1215), (419, -243), (420, 596), (421, 2177), (422, -1706), (423, -1256), (424, -821)], [(51, 160), (52, -29954), (53, 26147), (54, -6318), (55, 65120), (56, 15322), (57, -4019), (58, -10989), (59, -17517), (60, 11572), (61, 5612), (62, 27572), (63, -29195), (64, -21022), (65, 17833), (66, -21760), (67, 23960)], [(68, -10085), (69, -30335), (70, 19961), (71, -43816), (72, 37303), (73, -5180), (74, 9493), (75, -24484), (76, -2938), (77, -48260), (78, 58932), (79, -28264), (80, 30712), (81, 16241), (82, -18585), (83, -6251), (84, 33252)], [(136, -1952), (137, 6307), (138, 2221), (139, 5804), (140, -3306), (141, 990), (142, 6829), (143, 2891), (144, -404), (145, -5734), (146, 363), (147, 3651), (148, -6161), (149, 1831), (150, -2465), (151, -3328), (152, -7967)]],
  [[(51, 169), (52, -2936), (53, 2493), (54, -497), (55, 6532), (56, 1507), (57, -392), (58, -1124), (59, -1728), (60, 1116), (61, 562), (62, 2673), (63, -2889), (64, -2179), (65, 1852), (66, -2095), (67, 2511)], [(119, -2478), (120, -5488), (121, -4970), (122, 5208), (123, 8465), (124, 1055), (125, -3587), (126, 801), (127, 3851), (128, 5511), (129, 449), (130, -2012), (131, 1232), (132, 187), (133, 1136), (134, 4529), (135, 4418)], [(136, 4157), (137, -6241), (138, -1486), (139, -3833), (140, 2620), (141, 2163), (142, -3789), (143, -3123), (144, 1396), (145, 2664), (146, -2003), (147, -4515), (148, 4672), (149, 1942), (150, 3262), (151, 786), (152, 6202)], [(204, -45763), (205, 13407), (206, 40170), (207, 2605), (208, 17995), (209, -20813), (210, 6365), (211, -14616), (212, -30721), (213, 10260), (214, 10165), (215, 1821), (216, -20029), (217, -14986), (218, -27832), (219, 1993), (220, 35500)]],
  [[(187, -614), (188, -465), (189, -79), (190, 709), (191, 1393), (192, -4), (193, 1184), (194, 726), (195, -727), (196, -909), (197, -195), (198, 456), (199, 181), (200, 246), (201, 104), (202, -970), (203, 690)], [(204, -96781), (205, 27247), (206, 79006), (207, 4310), (208, 21684), (209, -32649), (210, 1666), (211, -36375), (212, -47565), (213, 22426), (214, 13728), (215, 13006), (216, -26023), (217, -27863), (218, -57016), (219, 253), (220, 53392)], [(272, -11604), (273, -20651), (274, 5683), (275, 11429), (276, -3444), (277, 11272), (278, -29800), (279, 4849), (280, -15750), (281, -24168), (282, -29063), (283, -12291), (284, 31370), (285, -1404), (286, -15746), (287, -10322), (288, 13380)]],
  [[(221, 9557), (222, -2919), (223, 6249), (224, 24132), (225, -30455), (226, -16802), (227, -5980), (228, 20169), (229, -17248), (230, 20420), (231, 945), (232, 7205), (233, -13202), (234, -26085), (235, -10335), (236, -19330), (237, 12050)], [(289, -9548), (290, -43634), (291, 20412), (292, 10167), (293, -11658), (294, 16137), (295, 22898), (296, 18070), (297, -13529), (298, -4576), (299, 12376), (300, 17962), (301, -9372), (302, 28745), (303, 17410), (304, -19007), (305, -1385)]],
  [[(357, 1572), (358, 5674), (359, -685), (360, 2284), (361, 1956), (362, -10302), (363, -2296), (364, 7691), (365, -3758), (366, -303), (367, -2243), (368, -4512), (369, 5388), (370, -12585), (371, -9053), (372, -6219), (373, 3949)]]
]

private def innerG3 : L2R := [
  [[(272, -41), (273, -336), (274, -32), (275, 190), (276, -246), (277, 392), (278, -378), (279, 88), (280, -213), (281, -469), (282, -689), (283, 49), (284, 332), (285, 105), (286, -354), (287, -117), (288, 75)], [(340, 22), (341, -6), (342, -56), (343, -109), (344, -152), (345, 168), (346, 196), (347, -38), (348, 68), (349, 2), (350, -146), (351, -147), (352, 77), (353, -70), (355, 36), (356, -18)], [(68, -5969), (69, -14252), (70, 9850), (71, -21411), (72, 18923), (73, -2907), (74, 3370), (75, -12418), (76, -2634), (77, -23772), (78, 29065), (79, -14207), (80, 14229), (81, 6900), (82, -9878), (83, -2706), (84, 14651)], [(0, 233), (1, 214), (2, 138), (3, 1), (4, 340), (5, 499), (6, -328), (7, 464), (8, 695), (9, 786), (10, 270), (11, 26), (12, -622), (13, 255), (14, 797), (15, 42), (16, -357)], [(153, 10872), (154, 1794), (155, 424), (156, -5967), (157, 1650), (158, 6469), (159, 4058), (160, 8189), (161, 11363), (162, -2498), (163, -3311), (164, -2793), (165, 1868), (166, 9219), (167, 5831), (168, -7558), (169, 1055)]],
  [[(68, -1111), (69, -3168), (70, 2096), (71, -4541), (72, 3884), (73, -518), (74, 944), (75, -2608), (76, -464), (77, -5114), (78, 6277), (79, -2974), (80, 3158), (81, 1683), (82, -1967), (83, -573), (84, 3384)], [(136, 2410), (137, -3769), (138, -3264), (139, -1909), (140, 3553), (141, -3309), (142, -3414), (143, -45), (144, -2554), (145, 3316), (146, 38), (147, -678), (148, 2932), (149, -2848), (150, 1517), (151, 1296), (152, 3976)], [(153, 7576), (154, 1046), (155, 108), (156, -4007), (157, 1201), (158, 4507), (159, 2965), (160, 5654), (161, 7923), (162, -1998), (163, -2431), (164, -1976), (165, 1340), (166, 6390), (167, 3928), (168, -5210), (169, 834)], [(221, 23225), (222, -489), (223, -32391), (224, -8656), (225, -18240), (226, 6588), (227, 25853), (228, -36183), (229, -29710), (230, 15777), (231, 20131), (232, -34601), (233, -13515), (234, 2313), (235, 27459), (236, 1718), (237, -30840)]],
  [[(204, -38967), (205, 8093), (206, 22969), (207, 4737), (208, -13706), (209, 3517), (210, -14413), (211, -20734), (212, 9690), (213, 13371), (214, -3532), (215, 20615), (216, 11430), (217, -1996), (218, -21935), (219, -3767), (220, -7550)], [(221, 47334), (222, -5802), (223, -55109), (224, 600), (225, -51457), (226, -721), (227, 43960), (228, -51252), (229, -67276), (230, 37490), (231, 33886), (232, -59209), (233, -34846), (234, -14775), (235, 38722), (236, -9726), (237, -50424)], [(289, -8943), (290, -30944), (291, 10800), (292, 5020), (293, -14100), (294, 16293), (295, 22380), (296, 10161), (297, -7027), (298, -5476), (299, 13075), (300, 15608), (301, -13163), (302, 19802), (303, 17148), (304, -19333), (305, 2213)]],
  [[(238, -424), (239, 959), (240, -54), (241, 150), (242, 43), (243, -117), (244, -532), (245, 654), (246, 774), (247, -317), (248, -220), (249, 192), (250, -125), (251, -170), (252, -59), (253, 174), (254, -367)], [(306, 4426), (307, -6583), (308, 10191), (309, 3836), (310, 38038), (311, 52498), (312, 7962), (313, -7541), (314, 14192), (315, -26438), (316, -4597), (317, -5943), (318, -27762), (319, 20339), (320, 4300), (321, -28655), (322, 24814)]],
  [[(374, 1606), (375, -7542), (376, -848), (377, 3757), (378, 1817), (379, -11019), (380, -1905), (381, 4966), (382, -7775), (383, -3929), (384, 1025), (385, 3364), (386, -5999), (387, 15923), (388, -2863), (389, 2184), (390, 7464)]]
]

private def innerG4 : L2R := [
  [[(136, 532), (137, -929), (138, -400), (139, -619), (140, 542), (141, -111), (142, -763), (143, -349), (144, -44), (145, 623), (146, -163), (147, -498), (148, 765), (149, -121), (150, 418), (151, 281), (152, 1007)], [(204, -7899), (205, 1965), (206, 5675), (207, 75), (208, 243), (209, -1620), (210, -1295), (211, -3600), (212, -2225), (213, 1615), (214, 231), (215, 1520), (216, -547), (217, -2139), (218, -4188), (219, -422), (220, 2109)], [(221, 2644), (222, -470), (223, -2916), (224, 539), (225, -3226), (226, -618), (227, 2169), (228, -2154), (229, -3843), (230, 2218), (231, 1821), (232, -2961), (233, -2216), (234, -1406), (235, 1715), (236, -984), (237, -2451)], [(289, -10113), (290, -29741), (291, 9536), (292, 11428), (293, -7763), (294, 11847), (295, 17467), (296, 11721), (297, -7324), (298, -2562), (299, 3327), (300, 11442), (301, -6967), (302, 17038), (303, 9401), (304, -14002), (305, 2530)]],
  [[(272, -3134), (273, -5502), (274, -353), (275, 3519), (276, -2781), (277, 4443), (278, -7423), (279, 2080), (280, -4661), (281, -7213), (282, -8642), (283, -2058), (284, 7770), (285, 709), (286, -3868), (287, -1887), (288, 3255)], [(289, -21151), (290, -59984), (291, 18140), (292, 23811), (293, -14584), (294, 22952), (295, 34861), (296, 23250), (297, -15042), (298, -5521), (299, 4906), (300, 22287), (301, -12664), (302, 33585), (303, 18407), (304, -26888), (305, 4903)], [(357, -5352), (358, 8917), (359, -3078), (360, 2824), (361, -20715), (362, 29175), (363, 4611), (364, -6281), (365, -13307), (366, 8), (367, 7513), (368, 15999), (369, -24869), (370, 18728), (371, 23317), (372, 2501), (373, 1144)]],
  [[(306, 1173), (307, -369), (308, 3686), (309, 2386), (310, 9810), (311, 13037), (312, 61), (313, -3437), (314, 5644), (315, -5991), (316, 544), (317, -2420), (318, -7913), (319, 6536), (320, 1894), (321, -7399), (322, 7596)], [(374, 6650), (375, 25344), (376, 17398), (377, 312), (378, -3067), (379, 17739), (380, 3994), (381, -356), (382, 16567), (383, -5216), (384, 857), (385, 16811), (386, 24868), (387, -25428), (388, -13636), (389, 1962), (390, 387)]],
  [[(17, 3931), (18, 18387), (19, -13536), (20, -8531), (21, -20152), (22, 13001), (23, -17812), (24, -13113), (25, 1419), (26, 28436), (27, 29145), (28, -549), (29, 1745), (30, -15806), (31, -8085), (32, -334), (33, 21662)]]
]

private def innerG5 : L2R := [
  [[(340, 109), (341, -246), (342, -147), (343, -21), (344, 148), (345, 350), (346, 294), (347, -216), (348, 269), (349, 220), (350, 154), (351, 175), (352, 382), (353, -107), (354, 225), (355, -53), (356, 18)], [(357, -3564), (358, -8958), (359, -4377), (360, -8539), (361, -46827), (362, 76870), (363, 16251), (364, -27005), (365, -1517), (366, -3266), (367, 17575), (368, 39064), (369, -59842), (370, 67794), (371, 63669), (372, 29553), (373, -7189)], [(0, -8898), (1, -1231), (2, -4018), (3, -11474), (4, -3342), (5, 14244), (6, -10476), (7, -155), (8, -1922), (9, 5701), (10, -1174), (11, 4546), (12, -4740), (13, -1624), (14, 9511), (15, -1511), (16, -9475)]],
  [[(374, 11841), (375, 69809), (376, 48302), (377, -7515), (378, -13548), (379, 50304), (380, 12275), (381, -13112), (382, 60283), (383, 5577), (384, -6379), (385, 11406), (386, 41515), (387, -88620), (388, -17297), (389, -6025), (390, -17969)], [(17, 7791), (18, 36125), (19, -25809), (20, -18846), (21, -40657), (22, 24494), (23, -36005), (24, -24469), (25, 4700), (26, 56465), (27, 56633), (28, -2735), (29, 3192), (30, -30662), (31, -15616), (32, -529), (33, 40683)]],
  [[(85, -2441), (86, -172), (87, -927), (88, -451), (89, -675), (90, 210), (91, -25), (92, -162), (93, -2534), (94, 2582), (95, -2404), (96, -87), (97, -2234), (98, 7291), (99, -729), (100, 61), (101, 3359)]]
]

private def innerG6 : L2R := [
  [[(391, -576), (392, 555), (393, -677), (394, 418), (395, 552), (396, 96), (397, 490), (398, -138), (399, 100), (400, 430), (401, 86), (402, 61), (403, -366), (404, 142), (405, -199), (406, -556), (407, 362)], [(34, 9019), (35, 193), (36, 7513), (37, -3374), (38, 6759), (39, 74), (40, -2042), (41, 3218), (42, -2787), (43, -5897), (44, -11934), (45, -7668), (46, 1146), (47, 8337), (48, 357), (49, -2638), (50, 2109)]],
  [[(102, -2917), (103, 754), (104, -4306), (105, -733), (106, 736), (107, -4977), (108, 1215), (109, 531), (110, -2418), (111, 2098), (112, 4143), (113, 1505), (114, -396), (115, -7821), (116, -938), (117, 4240), (118, 1873)]]
]

private def innerG7 : L2R := [
  [[(170, -765), (171, 202), (172, -84), (173, 52), (174, -498), (175, -103), (176, -84), (177, -78), (178, -280), (179, 42), (180, 437), (181, 264), (182, -244), (183, -165), (184, 78), (185, 726), (186, -58)]]
]

private def innerG : L2M := [innerG0, innerG1, innerG2, innerG3, innerG4, innerG5, innerG6, innerG7]

private theorem sorted : (sp4Sorted innerH && sp4Sorted innerG) = true := by decide
private theorem innerSlice0 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 0 1 = true := by decide
private theorem innerSlice1 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 1 1 = true := by decide
private theorem innerSlice2 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 2 1 = true := by decide
private theorem innerSlice3 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 3 1 = true := by decide
private theorem innerSlice4 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 4 1 = true := by decide
private theorem innerSlice5 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 5 1 = true := by decide
private theorem innerSlice6 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 6 1 = true := by decide
private theorem innerSlice7 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 7 1 = true := by decide
private theorem innerSlice8 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 8 1 = true := by decide
private theorem innerSlice9 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 9 1 = true := by decide
private theorem innerSlice10 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 10 1 = true := by decide
private theorem innerSlice11 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 11 1 = true := by decide
private theorem innerSlice12 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 12 1 = true := by decide
private theorem innerSlice13 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 13 1 = true := by decide
private theorem innerSlice14 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 14 1 = true := by decide
private theorem innerSlice15 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 15 1 = true := by decide
private theorem innerSlice16 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 16 1 = true := by decide
private theorem innerSlice17 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 17 1 = true := by decide
private theorem innerSlice18 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 18 1 = true := by decide
private theorem innerSlice19 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 19 1 = true := by decide
private theorem innerSlice20 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 20 1 = true := by decide
private theorem innerSlice21 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 21 1 = true := by decide
private theorem innerSlice22 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 22 1 = true := by decide
private theorem innerSlice23 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 23 1 = true := by decide
private theorem innerSlice24 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 24 1 = true := by decide
private theorem innerSlice25 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 25 1 = true := by decide
private theorem innerSlice26 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 26 1 = true := by decide
private theorem innerSlice27 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 27 1 = true := by decide
private theorem innerSlice28 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 28 1 = true := by decide
private theorem innerSlice29 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 29 1 = true := by decide
private theorem innerSlice30 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 30 1 = true := by decide
private theorem innerSlice31 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 31 1 = true := by decide
private theorem innerSlice32 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 32 1 = true := by decide
private theorem innerSlice33 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 33 1 = true := by decide
private theorem innerSlice34 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 34 1 = true := by decide
private theorem innerSlice35 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 35 1 = true := by decide
private theorem innerSlice36 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 36 1 = true := by decide
private theorem innerSlice37 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 37 1 = true := by decide
private theorem innerSlice38 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 38 1 = true := by decide
private theorem innerSlice39 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 39 1 = true := by decide
private theorem innerSlice40 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 40 1 = true := by decide
private theorem innerSlice41 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 41 1 = true := by decide
private theorem innerSlice42 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 42 1 = true := by decide
private theorem innerSlice43 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 43 1 = true := by decide
private theorem innerSlice44 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 44 1 = true := by decide
private theorem innerSlice45 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 45 1 = true := by decide
private theorem innerSlice46 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 46 1 = true := by decide
private theorem innerSlice47 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 47 1 = true := by decide
private theorem innerSlice48 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 48 1 = true := by decide
private theorem innerSlice49 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 49 1 = true := by decide
private theorem innerSlice50 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 50 1 = true := by decide
private theorem innerSlice51 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 51 1 = true := by decide
private theorem innerSlice52 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 52 1 = true := by decide
private theorem innerSlice53 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 53 1 = true := by decide
private theorem innerSlice54 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 54 1 = true := by decide
private theorem innerSlice55 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 55 1 = true := by decide
private theorem innerSlice56 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 56 1 = true := by decide
private theorem innerSlice57 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 57 1 = true := by decide
private theorem innerSlice58 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 58 1 = true := by decide
private theorem innerSlice59 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 59 1 = true := by decide
private theorem innerSlice60 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 60 1 = true := by decide
private theorem innerSlice61 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 61 1 = true := by decide
private theorem innerSlice62 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 62 1 = true := by decide
private theorem innerSlice63 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 63 1 = true := by decide
private theorem innerSlice64 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 64 1 = true := by decide
private theorem innerSlice65 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 65 1 = true := by decide
private theorem innerSlice66 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 66 1 = true := by decide
private theorem innerSlice67 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 67 1 = true := by decide
private theorem innerSlice68 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 68 1 = true := by decide
private theorem innerSlice69 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 69 1 = true := by decide
private theorem innerSlice70 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 70 1 = true := by decide
private theorem innerSlice71 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 71 1 = true := by decide
private theorem innerSlice72 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 72 1 = true := by decide
private theorem innerSlice73 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 73 1 = true := by decide
private theorem innerSlice74 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 74 1 = true := by decide
private theorem innerSlice75 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 75 1 = true := by decide
private theorem innerSlice76 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 76 1 = true := by decide
private theorem innerSlice77 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 77 1 = true := by decide
private theorem innerSlice78 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 78 1 = true := by decide
private theorem innerSlice79 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 79 1 = true := by decide
private theorem innerSlice80 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 80 1 = true := by decide
private theorem innerSlice81 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 81 1 = true := by decide
private theorem innerSlice82 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 82 1 = true := by decide
private theorem innerSlice83 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 83 1 = true := by decide
private theorem innerSlice84 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 84 1 = true := by decide
private theorem innerSlice85 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 85 1 = true := by decide
private theorem innerSlice86 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 86 1 = true := by decide
private theorem innerSlice87 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 87 1 = true := by decide
private theorem innerSlice88 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 88 1 = true := by decide
private theorem innerSlice89 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 89 1 = true := by decide
private theorem innerSlice90 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 90 1 = true := by decide
private theorem innerSlice91 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 91 1 = true := by decide
private theorem innerSlice92 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 92 1 = true := by decide
private theorem innerSlice93 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 93 1 = true := by decide
private theorem innerSlice94 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 94 1 = true := by decide
private theorem innerSlice95 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 95 1 = true := by decide
private theorem innerSlice96 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 96 1 = true := by decide
private theorem innerSlice97 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 97 1 = true := by decide
private theorem innerSlice98 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 98 1 = true := by decide
private theorem innerSlice99 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 99 1 = true := by decide
private theorem innerSlice100 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 100 1 = true := by decide
private theorem innerSlice101 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 101 1 = true := by decide
private theorem innerSlice102 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 102 1 = true := by decide
private theorem innerSlice103 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 103 1 = true := by decide
private theorem innerSlice104 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 104 1 = true := by decide
private theorem innerSlice105 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 105 1 = true := by decide
private theorem innerSlice106 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 106 1 = true := by decide
private theorem innerSlice107 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 107 1 = true := by decide
private theorem innerSlice108 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 108 1 = true := by decide
private theorem innerSlice109 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 109 1 = true := by decide
private theorem innerSlice110 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 110 1 = true := by decide
private theorem innerSlice111 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 111 1 = true := by decide
private theorem innerSlice112 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 112 1 = true := by decide
private theorem innerSlice113 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 113 1 = true := by decide
private theorem innerSlice114 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 114 1 = true := by decide
private theorem innerSlice115 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 115 1 = true := by decide
private theorem innerSlice116 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 116 1 = true := by decide
private theorem innerSlice117 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 117 1 = true := by decide
private theorem innerSlice118 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 118 1 = true := by decide
private theorem innerSlice119 :
    h2cP3TriSlice innerPts innerDiff 0 165 165 165 1000 4096 1 innerH innerG 119 1 = true := by decide

private lemma l2p3_slice_bound (pts : List Nat) (dt : List (List Nat))
    (kA nAA nAB nBB q_den S T step n pAA pAB pBB : Nat)
    (LH LG : L2M)
    (hdt : dt = mkDiffTbl pts)
    (hval : (ptsValid pts && !pts.isEmpty && decide (q_den > 0) && decide (S > 0) && decide (T > 0)) = true)
    (hmeta : (∀ p ∈ pts, p < 25) /\ step > 0 /\ q_den > 0 ∧
      (triplesList pts.length).length <= n * step ∧
      pAA * q_den <= nAA * 1000 /\ pAB * q_den <= nAB * 1000 /\ pBB * q_den <= nBB * 1000)
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ j < n, h2cP3TriSlice pts dt kA nAA nAB nBB q_den S T LH LG (j * step) step = true)
    (g : F2 -> ℂ) (hg : ∀ x : F2, 5 * (x 0).val + (x 1).val ∉ pts -> g x = 0) :
    let A0 := AvalOn (setOfPts (pts.take kA)) g
    let B0 := Aval g - A0
    ((pAA : ℝ) / 1000) * A0 ^ 2 +
      2 * ((pAB : ℝ) / 1000) * A0 * B0 +
      ((pBB : ℝ) / 1000) * B0 ^ 2 ≤
    extraG g + (1 / 4 : ℝ) * Bval g := by
  intro A0 B0
  rcases hmeta with ⟨hlt, hstep, hq, hlen, hAA, hAB, hBB⟩
  have hsupp : ∀ x : F2, x ∉ setOfPts pts -> g x = 0 := fun x hx =>
    hg x (fun hm => hx ((mem_setOfPts_iff pts hlt x).mpr hm))
  have hallT : ∀ p0 p1 p2, p0 <= p1 -> p1 <= p2 -> p2 < pts.length →
      spHerm2P3CheckOne (mkDiffTbl pts) pts.length kA (4 * (q_den : Int)) (q_den : Int)
        (nAA : Int) (nAB : Int) (nBB : Int) ((S : Int) * (S : Int)) ((T : Int) * (T : Int))
        LH LG p0 p1 p2 = true := by
    intro p0 p1 p2 h01 h12 h2m
    have hmem : (p0, p1, p2) ∈ triplesList pts.length := (mem_triplesList_iff pts.length (p0, p1, p2)).mpr ⟨h01, h12, h2m⟩
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    have hj : k / step < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hk hlen)
    have hslice := hall (k / step) hj
    unfold h2cP3TriSlice at hslice; rw [hdt, List.all_eq_true] at hslice
    have hcm := Nat.mul_comm (k / step) step
    have hdm := Nat.div_add_mod k step
    have hmod := Nat.mod_lt k hstep
    have hk' : k % step < (((triplesList pts.length).drop (k / step * step)).take step).length := by
      simp only [List.length_take, List.length_drop]; omega
    have heq : (((triplesList pts.length).drop (k / step * step)).take step)[k % step]'hk' = (p0, p1, p2) := by
      rw [List.getElem_take, List.getElem_drop, ← hget]; congr 1; omega
    have hres := hslice _ (List.getElem_mem hk')
    rwa [heq] at hres
  have hallIJ : ∀ p0 < pts.length, ∀ p1, p0 <= p1 -> p1 < pts.length →
      h2cP3 pts kA nAA nAB nBB q_den S T LH LG p0 p1 = true := by
    intro p0 hp0 p1 h01 hp1
    unfold h2cP3; dsimp only; rw [Bool.and_eq_true]
    exact ⟨hval, (allRangeBool_iff _ _ _).mpr fun p2 hp2a hp2b => hallT p0 p1 p2 h01 hp2a (by omega)⟩
  have hb := spHerm2P3_of_allIJ pts kA nAA nAB nBB q_den S T LH LG hsort hallIJ g hsupp
  have hq_pos : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq
  have hrAA : ((pAA : ℝ) / 1000) <= ((nAA : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hAA
  have hrAB : ((pAB : ℝ) / 1000) <= ((nAB : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hAB
  have hrBB : ((pBB : ℝ) / 1000) <= ((nBB : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hBB
  have hA0_nn : 0 <= A0 := AvalOn_nonneg _ g
  have hB0_nn : 0 <= B0 := sub_nonneg.mpr (AvalOn_le_Aval _ g)
  have h1 : ((pAA : ℝ) / 1000) * A0 ^ 2 <= ((nAA : ℝ) / (q_den : ℝ)) * A0 ^ 2 :=
    mul_le_mul_of_nonneg_right hrAA (sq_nonneg A0)
  have h2 : 2 * ((pAB : ℝ) / 1000) * A0 * B0 <= 2 * ((nAB : ℝ) / (q_den : ℝ)) * A0 * B0 := by
    have : 0 <= 2 * (A0 * B0) := by positivity
    nlinarith
  have h3 : ((pBB : ℝ) / 1000) * B0 ^ 2 <= ((nBB : ℝ) / (q_den : ℝ)) * B0 ^ 2 :=
    mul_le_mul_of_nonneg_right hrBB (sq_nonneg B0)
  dsimp only at hb; linarith

-- 120件を結合する際、三つ組の列挙と長さの計算に必要な再帰の深さを確保する。
set_option maxRecDepth 4096 in
theorem bound (g : F2 → ℂ)
    (hg : ∀ x : F2, 5 * (x 0).val + (x 1).val ∉ ([0, 4, 6, 7, 11, 15, 16, 20] : List Nat) → g x = 0) :
    (165 / 1000 : ℝ) * Aval g ^ 2 ≤ extraG g + (1 / 4 : ℝ) * Bval g := by
  have hb := l2p3_slice_bound innerPts innerDiff 0 165 165 165 1000 4096 1 1 120
    165 165 165 innerH innerG rfl (by decide) (by decide) sorted (fun j hj => match j with
      | 0 => innerSlice0
      | 1 => innerSlice1
      | 2 => innerSlice2
      | 3 => innerSlice3
      | 4 => innerSlice4
      | 5 => innerSlice5
      | 6 => innerSlice6
      | 7 => innerSlice7
      | 8 => innerSlice8
      | 9 => innerSlice9
      | 10 => innerSlice10
      | 11 => innerSlice11
      | 12 => innerSlice12
      | 13 => innerSlice13
      | 14 => innerSlice14
      | 15 => innerSlice15
      | 16 => innerSlice16
      | 17 => innerSlice17
      | 18 => innerSlice18
      | 19 => innerSlice19
      | 20 => innerSlice20
      | 21 => innerSlice21
      | 22 => innerSlice22
      | 23 => innerSlice23
      | 24 => innerSlice24
      | 25 => innerSlice25
      | 26 => innerSlice26
      | 27 => innerSlice27
      | 28 => innerSlice28
      | 29 => innerSlice29
      | 30 => innerSlice30
      | 31 => innerSlice31
      | 32 => innerSlice32
      | 33 => innerSlice33
      | 34 => innerSlice34
      | 35 => innerSlice35
      | 36 => innerSlice36
      | 37 => innerSlice37
      | 38 => innerSlice38
      | 39 => innerSlice39
      | 40 => innerSlice40
      | 41 => innerSlice41
      | 42 => innerSlice42
      | 43 => innerSlice43
      | 44 => innerSlice44
      | 45 => innerSlice45
      | 46 => innerSlice46
      | 47 => innerSlice47
      | 48 => innerSlice48
      | 49 => innerSlice49
      | 50 => innerSlice50
      | 51 => innerSlice51
      | 52 => innerSlice52
      | 53 => innerSlice53
      | 54 => innerSlice54
      | 55 => innerSlice55
      | 56 => innerSlice56
      | 57 => innerSlice57
      | 58 => innerSlice58
      | 59 => innerSlice59
      | 60 => innerSlice60
      | 61 => innerSlice61
      | 62 => innerSlice62
      | 63 => innerSlice63
      | 64 => innerSlice64
      | 65 => innerSlice65
      | 66 => innerSlice66
      | 67 => innerSlice67
      | 68 => innerSlice68
      | 69 => innerSlice69
      | 70 => innerSlice70
      | 71 => innerSlice71
      | 72 => innerSlice72
      | 73 => innerSlice73
      | 74 => innerSlice74
      | 75 => innerSlice75
      | 76 => innerSlice76
      | 77 => innerSlice77
      | 78 => innerSlice78
      | 79 => innerSlice79
      | 80 => innerSlice80
      | 81 => innerSlice81
      | 82 => innerSlice82
      | 83 => innerSlice83
      | 84 => innerSlice84
      | 85 => innerSlice85
      | 86 => innerSlice86
      | 87 => innerSlice87
      | 88 => innerSlice88
      | 89 => innerSlice89
      | 90 => innerSlice90
      | 91 => innerSlice91
      | 92 => innerSlice92
      | 93 => innerSlice93
      | 94 => innerSlice94
      | 95 => innerSlice95
      | 96 => innerSlice96
      | 97 => innerSlice97
      | 98 => innerSlice98
      | 99 => innerSlice99
      | 100 => innerSlice100
      | 101 => innerSlice101
      | 102 => innerSlice102
      | 103 => innerSlice103
      | 104 => innerSlice104
      | 105 => innerSlice105
      | 106 => innerSlice106
      | 107 => innerSlice107
      | 108 => innerSlice108
      | 109 => innerSlice109
      | 110 => innerSlice110
      | 111 => innerSlice111
      | 112 => innerSlice112
      | 113 => innerSlice113
      | 114 => innerSlice114
      | 115 => innerSlice115
      | 116 => innerSlice116
      | 117 => innerSlice117
      | 118 => innerSlice118
      | 119 => innerSlice119
      | _ + 120 => by omega) g hg
  have hA0 : AvalOn (setOfPts (innerPts.take 0)) g = 0 := by simp [AvalOn, setOfPts]
  dsimp only at hb
  rw [hA0, sub_zero] at hb
  linarith

end EightPointCertificate

namespace PuritySupport15
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl
private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl
private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]
private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold ω at him
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at him
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith
private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]
private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]
private lemma star_omega_pow (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  have h1 : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, hstar_mul, one_pow]
  have h2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = star (ω ^ a.val) * (ω ^ a.val * ω ^ (-a).val) := by rw [h2, mul_one]
    _ = (star (ω ^ a.val) * ω ^ a.val) * ω ^ (-a).val := by ring
    _ = ω ^ (-a).val := by rw [h1, one_mul]
private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  . subst ha; simp
  . simp only [ha, ↓reduceIte]
    have hbij : (∑ c : ZMod 5, ω ^ (c * a).val) = ∑ d : ZMod 5, ω ^ d.val := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c => ω ^ (c * a).val) (fun d => ω ^ d.val) fun _ => rfl
    rw [hbij]
    change (∑ d : Fin 5, ω ^ d.val) = 0
    rw [Fin.sum_univ_five]
    change ω ^ (0 : ℕ) + ω ^ (1 : ℕ) + ω ^ (2 : ℕ) + ω ^ (3 : ℕ) + ω ^ (4 : ℕ) = 0
    simp only [pow_zero, pow_one]
    exact hgeom
private lemma sum_omega_F2 (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then (25 : ℂ) else 0 := by
  have hsplit :
      (∑ v : F2, ω ^ (dot v z).val) =
        (∑ a : ZMod 5, ω ^ (a * z 0).val) * (∑ b : ZMod 5, ω ^ (b * z 1).val) := by
    rw [Fintype.sum_equiv f2Equiv
      (fun v => ω ^ (dot v z).val)
      (fun p : ZMod 5 × ZMod 5 => ω ^ (p.1 * z 0).val * ω ^ (p.2 * z 1).val)]
    . rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    . intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  . subst hz; norm_num
  . simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 \/ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    . simp [h0]
    . simp [h1]
private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
private lemma parseval_F2 (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2, g x * star (g y) * ω ^ (dot v (x - y)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul]
        calc g x * ω ^ (dot v x).val * (star (ω ^ (dot v y).val) * star (g y))
            = g x * star (g y) * (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by
              rw [star_omega_pow]; ring
          _ = g x * star (g y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, ω ^ (dot v (x - y)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        . simp [mul_comm]
        . intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        . intro hx; exact absurd (Finset.mem_univ x) hx
private noncomputable def W (ψ : F2 -> ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x
private noncomputable def P2 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
private noncomputable def P4 (ψ : F2 -> ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 4
private noncomputable def autocorr (ψ : F2 -> ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
private noncomputable def Q (ψ : F2 -> ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2
private noncomputable def gShift (ψ : F2 -> ℂ) (u : F2) : F2 -> ℂ :=
  fun x => star (ψ (x + u)) * ψ x
private noncomputable def ac (g : F2 -> ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)
private noncomputable def Aval (g : F2 -> ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2
private noncomputable def Bval (g : F2 -> ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2
private noncomputable def extraG (g : F2 -> ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2
private lemma Aval_gShift (ψ : F2 -> ℂ) (u : F2) : Aval (gShift ψ u) = autocorr ψ u := by
  unfold Aval gShift autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]
private lemma autocorr_neg (ψ : F2 -> ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2) fun x => by
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ (x + -u + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [neg_add_cancel_right]; ring
private lemma sum_Bval_gShift (ψ : F2 -> ℂ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) = P2 ψ ^ 2 - P4 ψ := by
  have htot : (∑ u : F2, Bval (gShift ψ u)) = P2 ψ ^ 2 := by
    have hterm : ∀ u x : F2, (‖gShift ψ u x‖ ^ 2) ^ 2 = (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      intro u x; unfold gShift; rw [norm_mul, norm_star]; ring
    unfold Bval; simp_rw [hterm]; rw [Finset.sum_comm]
    calc ∑ x : F2, ∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2
        = ∑ x : F2, (∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2) * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, P2 ψ * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; unfold P2
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => (‖ψ (x + u)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
      _ = P2 ψ ^ 2 := by rw [← Finset.mul_sum]; unfold P2; ring
  have h0 : Bval (gShift ψ 0) = P4 ψ := by
    unfold Bval gShift P4
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero, norm_mul, norm_star]; ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u => Bval (gShift ψ u)) (Finset.mem_univ (0 : F2))
  linarith
private lemma fourier_fourth_eq_sum_ac_sq (g : F2 -> ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4) =
      25 * ∑ h : F2, ‖ac g h‖ ^ 2 := by
  have hsq : ∀ v : F2,
      ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        ∑ h : F2, ac g h * ω ^ (dot v h).val := by
    intro v
    have hnorm : ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        (∑ y : F2, g y * ω ^ (dot v y).val) * star (∑ x : F2, g x * ω ^ (dot v x).val) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    calc (∑ y : F2, g y * ω ^ (dot v y).val * ∑ x : F2, star (g x * ω ^ (dot v x).val))
        = ∑ y : F2, ∑ x : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul, star_omega_pow]
          calc g y * ω ^ (dot v y).val * (ω ^ (-dot v x).val * star (g x))
              = g y * star (g x) * (ω ^ (dot v y).val * ω ^ (-dot v x).val) := by ring
            _ = g y * star (g x) * ω ^ (dot v (y - x)).val := by
                rw [← omega_pow_add, dot_sub]
      _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
      _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
            (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
            fun h => by simp [add_sub_cancel_left]).symm
      _ = ∑ h : F2, ac g h * ω ^ (dot v h).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by unfold ac; rw [Finset.sum_mul]
  have h4 : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    have h1 := congrArg norm (hsq v)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h2 : ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        (‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) ^ 2 := by ring
    rw [h2, h1]
  simp_rw [h4]
  exact parseval_F2 (ac g)
private lemma ac_zero (g : F2 -> ℂ) : ‖ac g 0‖ ^ 2 = Aval g ^ 2 := by
  have hsum : ac g 0 = ((Aval g : ℝ) : ℂ) := by
    unfold ac Aval
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= Aval g from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
private lemma ac_gShift_zero (ψ : F2 -> ℂ) (h : F2) :
    ‖ac (gShift ψ 0) h‖ ^ 2 = autocorr ψ h ^ 2 := by
  have hsum : ac (gShift ψ 0) h = ((autocorr ψ h : ℝ) : ℂ) := by
    unfold ac gShift autocorr
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, add_zero, star_mul, star_star, Complex.ofReal_mul]
    have h1 : star (ψ (x + h)) * ψ (x + h) = ((‖ψ (x + h)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 <= autocorr ψ h from Finset.sum_nonneg fun _ _ => by positivity)]
private lemma purity_eq_Q_add_extra (ψ : F2 -> ℂ) :
    purity ψ = Q ψ + ∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u) := by
  have hinner : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) = 25 * ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2, W ψ u v = ∑ x : F2, gShift ψ u x * ω ^ (dot v x).val := by
      intro v; unfold W gShift
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew]
    exact fourier_fourth_eq_sum_ac_sq (gShift ψ u)
  have hp : purity ψ = ∑ u : F2, ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 = _
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  have hu0 : (∑ h : F2, ‖ac (gShift ψ 0) h‖ ^ 2) =
      P2 ψ ^ 2 + ∑ h ∈ Finset.univ.erase (0 : F2), autocorr ψ h ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    simp_rw [ac_gShift_zero]
    have h0 : autocorr ψ 0 = P2 ψ := by
      unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    rw [h0]
  have hune : ∀ u ∈ Finset.univ.erase (0 : F2),
      (∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2) = autocorr ψ u ^ 2 + extraG (gShift ψ u) := by
    intro u _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2)), ac_zero, Aval_gShift]
    rfl
  rw [hu0, Finset.sum_congr rfl hune, Finset.sum_add_distrib]
  unfold Q; ring
private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)
private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val
private lemma natOfF2_lt (x : F2) : natOfF2 x < 25 := by
  unfold natOfF2
  have h0 : (x 0).val < 5 := ZMod.val_lt (x 0)
  have h1 : (x 1).val < 5 := ZMod.val_lt (x 1)
  omega
private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)
private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩
private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this
private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5
private def addF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5
private lemma addF2Nat_spec (x y : F2) :
    addF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x + y) := by
  have h : ∀ a b c d : ZMod 5,
      addF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a + c).val + (b + d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)
private def detNat (a b c d : Nat) : Nat :=
  (a * d + 5 - (b * c) % 5) % 5
private lemma detNat_ne_zero (a b c d : Nat) (h : detNat a b c d ≠ 0) :
    ((a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5)) ≠ 0 := by
  intro h0
  have heq : ((a * d : Nat) : ZMod 5) = ((b * c : Nat) : ZMod 5) := by
    push_cast; exact sub_eq_zero.mp h0
  have hmod : (a * d) % 5 = (b * c) % 5 := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp heq
  unfold detNat at h
  omega
private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset
private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  . rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  . intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩
private def getDNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n
private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi
private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 -> M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat -> M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))
private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup
private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) /\ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h
private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)
private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 <= p.2 /\ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  . rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  . rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def hshiftOfDiff (d : Nat) : Nat :=
  match d with
  | 1 | 4 => 0 | 2 | 3 => 1 | 5 | 20 => 2 | 6 | 24 => 3 | 7 | 23 => 4 | 8 | 22 => 5
  | 9 | 21 => 6 | 10 | 15 => 7 | 11 | 19 => 8 | 12 | 18 => 9 | 13 | 17 => 10 | _ => 11
private lemma hshiftOfDiff_symm (a b : Nat) (ha : a < 25) (hb : b < 25) :
    hshiftOfDiff (subF2Nat a b) = hshiftOfDiff (subF2Nat b a) := by
  have h : ∀ x y : Fin 25, hshiftOfDiff (subF2Nat x.val y.val) = hshiftOfDiff (subF2Nat y.val x.val) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩
private lemma hshiftOfDiff_lt (d : Nat) : hshiftOfDiff d < 12 := by
  unfold hshiftOfDiff; split <;> omega
private lemma hshiftOfDiff_spec (x y : F2) (hxy : x ≠ y) (k : Nat) (hk : k < 12) :
    hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k ↔
      y = x + f2OfNat (getDNat halfShiftsNat k) \/ x = y + f2OfNat (getDNat halfShiftsNat k) := by
  have h : ∀ a b : Fin 25, ∀ c : Fin 12, a ≠ b →
      ((hshiftOfDiff (subF2Nat a.val b.val) == c.val) =
       (b.val == addF2Nat a.val (getDNat halfShiftsNat c.val) ||
        a.val == addF2Nat b.val (getDNat halfShiftsNat c.val))) := by decide
  have hne : (⟨natOfF2 x, natOfF2_lt x⟩ : Fin 25) ≠ ⟨natOfF2 y, natOfF2_lt y⟩ := fun heq =>
    hxy (natOfF2_inj (Fin.mk.inj heq))
  have h0 := h ⟨natOfF2 x, natOfF2_lt x⟩ ⟨natOfF2 y, natOfF2_lt y⟩ ⟨k, hk⟩ hne
  have hk25 : getDNat halfShiftsNat k < 25 := by
    have : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25 := by decide
    exact this ⟨k, hk⟩
  have h1 : natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ↔ y = x + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) = natOfF2 (x + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec x (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have h2 : natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) ↔ x = y + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) = natOfF2 (y + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec y (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have hiff : (hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k) ↔
      (natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ∨
       natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k)) :=
    iff_of_eq (by simpa only [beq_iff_eq, Bool.or_eq_true] using congrArg (fun b => b = true) h0)
  rw [hiff, h1, h2]
private lemma sum_erase_zero_eq_two_halfShifts (f : F2 -> ℝ) (hneg : ∀ u : F2, f (-u) = f u) :
    (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      2 * ∑ k ∈ Finset.range 12, f (f2OfNat (getDNat halfShiftsNat k)) := by
  have hsub25 : ∀ a : Fin 25, subF2Nat 0 a.val < 25 := by decide
  have hhs25 : ∀ k : Nat, k < 12 -> getDNat halfShiftsNat k < 25 := fun k hk =>
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk⟩
  have hfin : ∀ g : Fin 25 -> ℝ, (∀ i : Fin 25, g ⟨subF2Nat 0 i.val, hsub25 i⟩ = g i) →
      (∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, g i) =
      2 * ∑ k : Fin 12, g ⟨getDNat halfShiftsNat k.val, hhs25 k.val k.isLt⟩ := by
    intro g hg
    have h24 : ((Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩) =
        {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨5, by decide⟩, ⟨20, by decide⟩, ⟨6, by decide⟩, ⟨24, by decide⟩,
         ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨8, by decide⟩, ⟨22, by decide⟩,
         ⟨9, by decide⟩, ⟨21, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩,
         ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨12, by decide⟩, ⟨18, by decide⟩,
         ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩} := by decide
    have hpair : ∀ a b : Fin 25, subF2Nat 0 a.val = b.val -> g b = g a := fun a b hab => by
      have hfin_eq : (⟨subF2Nat 0 a.val, hsub25 a⟩ : Fin 25) = b := Fin.ext hab
      rw [← hfin_eq]; exact hg a
    have h4 : g ⟨4, by decide⟩ = g ⟨1, by decide⟩ := hpair ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h3 : g ⟨3, by decide⟩ = g ⟨2, by decide⟩ := hpair ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h20 : g ⟨20, by decide⟩ = g ⟨5, by decide⟩ := hpair ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
    have h24' : g ⟨24, by decide⟩ = g ⟨6, by decide⟩ := hpair ⟨6, by decide⟩ ⟨24, by decide⟩ (by decide)
    have h23 : g ⟨23, by decide⟩ = g ⟨7, by decide⟩ := hpair ⟨7, by decide⟩ ⟨23, by decide⟩ (by decide)
    have h22 : g ⟨22, by decide⟩ = g ⟨8, by decide⟩ := hpair ⟨8, by decide⟩ ⟨22, by decide⟩ (by decide)
    have h21 : g ⟨21, by decide⟩ = g ⟨9, by decide⟩ := hpair ⟨9, by decide⟩ ⟨21, by decide⟩ (by decide)
    have h15 : g ⟨15, by decide⟩ = g ⟨10, by decide⟩ := hpair ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
    have h19 : g ⟨19, by decide⟩ = g ⟨11, by decide⟩ := hpair ⟨11, by decide⟩ ⟨19, by decide⟩ (by decide)
    have h18 : g ⟨18, by decide⟩ = g ⟨12, by decide⟩ := hpair ⟨12, by decide⟩ ⟨18, by decide⟩ (by decide)
    have h17 : g ⟨17, by decide⟩ = g ⟨13, by decide⟩ := hpair ⟨13, by decide⟩ ⟨17, by decide⟩ (by decide)
    have h16 : g ⟨16, by decide⟩ = g ⟨14, by decide⟩ := hpair ⟨14, by decide⟩ ⟨16, by decide⟩ (by decide)
    rw [h24, Fin.sum_univ_def]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, List.finRange,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    dsimp only [Fin.succ, Fin.val_zero, Fin.val_succ, halfShiftsNat, getDNat] at *
    linarith
  have hbij : (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      ∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, f (f2OfNat i.val) := by
    refine Finset.sum_bij (fun u _ => ⟨natOfF2 u, natOfF2_lt u⟩) (fun u hu => ?_) (fun u1 _ u2 _ h => ?_)
      (fun i hi => ⟨f2OfNat i.val, ?_, ?_⟩) (fun u _ => by rw [f2OfNat_natOfF2])
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      apply natOfF2_inj; have h0' := Fin.mk.inj h0; exact h0'.trans (by decide : (0 : Nat) = natOfF2 0)
    . exact natOfF2_inj (Fin.mk.inj h)
    . refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      apply Fin.ext; rw [← natOfF2_f2OfNat i.val i.isLt, h0]; decide
    . apply Fin.ext; exact natOfF2_f2OfNat i.val i.isLt
  rw [hbij, ← Fin.sum_univ_eq_sum_range (fun k => f (f2OfNat (getDNat halfShiftsNat k))) 12]
  refine hfin (fun i => f (f2OfNat i.val)) fun i => ?_
  have hsub : f2OfNat (subF2Nat 0 i.val) = -(f2OfNat i.val) := by
    have : ∀ a : Fin 25, f2OfNat (subF2Nat 0 a.val) = -(f2OfNat a.val) := by decide
    exact this i
  rw [hsub, hneg]
private lemma Bval_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  unfold Bval gShift
  exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma extraG_gShift_neg (ψ : F2 -> ℂ) (u : F2) :
    extraG (gShift ψ (-u)) = extraG (gShift ψ u) := by
  have hrel : ∀ x : F2, gShift ψ (-u) x = star (gShift ψ u (x + -u)) := fun x => by
    unfold gShift; rw [neg_add_cancel_right, star_mul, star_star, mul_comm]
  have hac : ∀ h : F2, ‖ac (gShift ψ (-u)) h‖ ^ 2 = ‖ac (gShift ψ u) h‖ ^ 2 := fun h => by
    have hst : ac (gShift ψ (-u)) h = star (ac (gShift ψ u) h) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
        change gShift ψ (-u) (x + h) * star (gShift ψ (-u) x) =
          star (gShift ψ u ((x + -u) + h) * star (gShift ψ u (x + -u)))
        rw [hrel (x + h), hrel x, star_mul, star_star, add_right_comm, mul_comm]
    rw [hst, norm_star]
  unfold extraG; exact Finset.sum_congr rfl fun h _ => hac h
private lemma purity_eq_halfShifts (ψ : F2 -> ℂ) :
    purity ψ = P4 ψ + 2 * ∑ k ∈ Finset.range 12,
      (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
       2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
       extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
  rw [purity_eq_Q_add_extra]
  unfold Q
  have hP2 : P2 ψ ^ 2 = P4 ψ + ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) := by
    linarith [sum_Bval_gShift ψ]
  rw [hP2]
  have hcomb :
      (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) +
      2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
      (∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hneg : ∀ u : F2,
      Bval (gShift ψ (-u)) + 2 * autocorr ψ (-u) ^ 2 + extraG (gShift ψ (-u)) =
      Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u) := fun u => by
    rw [Bval_gShift_neg, autocorr_neg, extraG_gShift_neg]
  linarith [hcomb, sum_erase_zero_eq_two_halfShifts
    (fun u => Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) hneg]
private def mkShTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)
private lemma getSh_mkShTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    ((mkShTbl pts).getD i []).getD j 0 = hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) := by
  unfold mkShTbl
  have hi' : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hi]
  have hj' : j < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def normP (x0 x1 y0 y1 : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if x0 < y0 || (x0 == y0 && x1 <= y1) then ((x0, x1), (y0, y1)) else ((y0, y1), (x0, x1))
private def merge22 (u0 u1 v0 v1 : Nat) : Nat × Nat × Nat × Nat :=
  if u0 <= v0 then
    if u1 <= v0 then (u0, u1, v0, v1)
    else if u1 <= v1 then (u0, v0, u1, v1)
    else (u0, v0, v1, u1)
  else
    if v1 <= u0 then (v0, v1, u0, u1)
    else if v1 <= u1 then (v0, u0, v1, u1)
    else (v0, u0, u1, v1)
private def quadsSet (m : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun t => t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2
private lemma mem_quadsSet_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet m ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < m := by
  unfold quadsSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma normP_eq_iff (u0 u1 v0 v1 p0 p1 q0 q1 : Nat) :
    normP u0 u1 v0 v1 = normP p0 p1 q0 q1 ↔
      ((u0 = p0 /\ u1 = p1 /\ v0 = q0 /\ v1 = q1) \/ (u0 = q0 /\ u1 = q1 /\ v0 = p0 /\ v1 = p1)) := by
  unfold normP
  by_cases h1 : u0 < v0 \/ (u0 = v0 /\ u1 <= v1) <;> by_cases h2 : p0 < q0 \/ (p0 = q0 /\ p1 <= q1)
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_pos hb1, if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_pos hb1, if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_neg (by rw [hb1]; decide), if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    . intro h; right; omega
    . rintro (h | h) <;> omega
  . have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_neg (by rw [hb1]; decide), if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    . intro h; left; omega
    . rintro (h | h) <;> omega
private lemma merge22_m2_fiber_mem (a b c d x0 x1 y0 y1 : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d)
    (hx : x0 <= x1) (hy : y0 <= y1) :
    merge22 x0 x1 y0 y1 = (a, b, c, d) ↔
      normP x0 x1 y0 y1 = normP a b c d ∨
      normP x0 x1 y0 y1 = normP a c b d ∨
      normP x0 x1 y0 y1 = normP a d b c := by
  rw [normP_eq_iff, normP_eq_iff, normP_eq_iff]
  unfold merge22
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega
private def mkPairs2 (P : (Nat × Nat) × (Nat × Nat)) : Finset ((Nat × Nat) × (Nat × Nat)) :=
  {P, (P.2, P.1)}
private lemma normP_ord (u0 u1 v0 v1 : Nat) :
    (normP u0 u1 v0 v1).1.1 < (normP u0 u1 v0 v1).2.1 ∨
    ((normP u0 u1 v0 v1).1.1 = (normP u0 u1 v0 v1).2.1 /\ (normP u0 u1 v0 v1).1.2 <= (normP u0 u1 v0 v1).2.2) := by
  unfold normP
  by_cases h : u0 < v0 \/ (u0 = v0 /\ u1 <= v1)
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h]
    rw [if_pos hb]; exact h
  . have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    rw [if_neg (by rw [hb]; decide)]; dsimp only; omega
private lemma mem_mkPairs2_iff (P : (Nat × Nat) × (Nat × Nat)) (u v : Nat × Nat)
    (hord : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2)) :
    (u, v) ∈ mkPairs2 P ↔ normP u.1 u.2 v.1 v.2 = P := by
  rcases P with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rcases u with ⟨x0, x1⟩; rcases v with ⟨y0, y1⟩
  dsimp only at hord ⊢
  have hnormP : normP a0 a1 b0 b1 = ((a0, a1), (b0, b1)) := by
    unfold normP; have hb : (a0 < b0 || (a0 == b0 && a1 <= b1)) = true := by simp [hord]
    rw [if_pos hb]
  simp only [mkPairs2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  . rintro (h | h)
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact hnormP
    . rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨e1, e2⟩; rcases Prod.mk.inj h2 with ⟨e3, e4⟩
      subst x0; subst x1; subst y0; subst y1
      unfold normP
      by_cases h1 : b0 < a0 \/ (b0 = a0 /\ b1 <= a1)
      . have e0 : a0 = b0 := by omega
        have e1 : a1 = b1 := by omega
        subst e0; subst e1; simp
      . have hb : (b0 < a0 || (b0 == a0 && b1 <= a1)) = false := by simp; omega
        rw [if_neg (by rw [hb]; decide)]
  . intro h
    unfold normP at h
    split_ifs at h
    . exact Or.inl h
    . rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Or.inr (Prod.ext h2 h1)
private lemma sum_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) (P : (Nat × Nat) × (Nat × Nat)) :
    ∑ uv ∈ mkPairs2 P, F uv.1 uv.2 = (if P.1 = P.2 then 1 else 2) * F P.1 P.2 := by
  rcases P with ⟨u, v⟩
  by_cases huv : u = v
  . subst huv; simp [mkPairs2]
  . have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    dsimp only [mkPairs2]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, if_neg huv, hsym v u]; ring
private lemma disjoint_mkPairs2 (P Q : (Nat × Nat) × (Nat × Nat))
    (hP : P.1.1 < P.2.1 \/ (P.1.1 = P.2.1 /\ P.1.2 <= P.2.2))
    (hQ : Q.1.1 < Q.2.1 \/ (Q.1.1 = Q.2.1 /\ Q.1.2 <= Q.2.2))
    (hne : P ≠ Q) : Disjoint (mkPairs2 P) (mkPairs2 Q) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ hu hv
  rw [mem_mkPairs2_iff P u v hP] at hu; rw [mem_mkPairs2_iff Q u v hQ] at hv
  exact hne (hu.symm.trans hv)
private lemma normP_eq_bounds (m u0 u1 v0 v1 x0 x1 y0 y1 : Nat)
    (h : normP u0 u1 v0 v1 = normP x0 x1 y0 y1)
    (hx : x0 <= x1 /\ x1 < m) (hy : y0 <= y1 /\ y1 < m) :
    u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
  rw [normP_eq_iff] at h; rcases h with h | h <;> omega
private lemma sum_union3_mkPairs2 (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (p1 p2 p3 : (Nat × Nat) × (Nat × Nat))
    (hp1o : p1.1.1 < p1.2.1 \/ (p1.1.1 = p1.2.1 /\ p1.1.2 <= p1.2.2))
    (hp2o : p2.1.1 < p2.2.1 \/ (p2.1.1 = p2.2.1 /\ p2.1.2 <= p2.2.2))
    (hp3o : p3.1.1 < p3.2.1 \/ (p3.1.1 = p3.2.1 /\ p3.1.2 <= p3.2.2)) :
    ∑ x ∈ mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3, F x.1 x.2 =
      (if p1.1 = p1.2 then 1 else 2) * F p1.1 p1.2 +
      (if p2 = p1 then 0 else (if p2.1 = p2.2 then 1 else 2) * F p2.1 p2.2) +
      (if p3 = p1 \/ p3 = p2 then 0 else (if p3.1 = p3.2 then 1 else 2) * F p3.1 p3.2) := by
  by_cases h21 : p2 = p1 <;> by_cases h31 : p3 = p1 <;> by_cases h32 : p3 = p2
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 := by rw [h21, h31]; ext x; simp
    rw [hu, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p3 := by rw [h21]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . exact absurd (h32.symm.trans h31) h21
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h31]; ext x; simp; tauto
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  . have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h32]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h32]
  . have hd12 := disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)
    have hd13 := disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)
    have hd23 := disjoint_mkPairs2 p2 p3 hp2o hp3o (Ne.symm h32)
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]
    simp [h21, h31, h32]
private lemma sum_m2_pair_regroup_gen (m : Nat) (F : (Nat × Nat) -> (Nat × Nat) -> ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList m).toFinset, ∑ v ∈ (pairsList m).toFinset, F u v) =
    ∑ t ∈ quadsSet m,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 \/ p3 = p2 then 0 else ev p3) := by
  let Pm := (pairsList m).toFinset
  rw [← Finset.sum_product']
  have hmaps : ∀ uv ∈ Pm ×ˢ Pm, merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 ∈ quadsSet m := by
    intro uv huv
    simp only [Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff] at huv
    rw [mem_quadsSet_iff]; unfold merge22; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet_iff] at ht; dsimp only at ht
  rcases ht with ⟨hab, hbc, hcd, hdm⟩
  let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
  have hfib_eq : (Pm ×ˢ Pm).filter (fun uv => merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 = (a, b, c, d)) =
      mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 := by
    ext ⟨⟨u0, u1⟩, ⟨v0, v1⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff,
      Finset.mem_union, mem_mkPairs2_iff p1 (u0, u1) (v0, v1) (normP_ord a b c d),
      mem_mkPairs2_iff p2 (u0, u1) (v0, v1) (normP_ord a c b d),
      mem_mkPairs2_iff p3 (u0, u1) (v0, v1) (normP_ord a d b c)]
    constructor
    . rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hm⟩
      have hm' := (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd hu1 hv1).mp hm
      tauto
    . intro hor
      have huv_in : u0 <= u1 /\ u1 < m /\ v0 <= v1 /\ v1 < m := by
        rcases hor with (h | h) | h
        . exact normP_eq_bounds m u0 u1 v0 v1 a b c d h ⟨hab, by omega⟩ ⟨hcd, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a c b d h ⟨by omega, by omega⟩ ⟨by omega, hdm⟩
        . exact normP_eq_bounds m u0 u1 v0 v1 a d b c h ⟨by omega, hdm⟩ ⟨hbc, by omega⟩
      refine ⟨⟨⟨huv_in.1, huv_in.2.1⟩, ⟨huv_in.2.2.1, huv_in.2.2.2⟩⟩, ?_⟩
      exact (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd huv_in.1 huv_in.2.2.1).mpr (by tauto)
  rw [hfib_eq]
  exact sum_union3_mkPairs2 F hsym p1 p2 p3 (normP_ord a b c d) (normP_ord a c b d) (normP_ord a d b c)
private lemma normP_ordered_1 (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    normP a b c d = ((a, b), (c, d)) := by
  unfold normP; have hb : (a < c || (a == c && b <= d)) = true := by
    by_cases h : a < c <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_2 (a b c d : Nat) (hab : a <= b) (hcd : c <= d) :
    normP a c b d = ((a, c), (b, d)) := by
  unfold normP; have hb : (a < b || (a == b && c <= d)) = true := by
    by_cases h : a < b <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_3 (a b c d : Nat) (hab : a <= b) :
    normP a d b c = if a = b /\ c < d then ((b, c), (a, d)) else ((a, d), (b, c)) := by
  unfold normP
  by_cases h : a = b /\ c < d
  . have hb : (a < b || (a == b && d <= c)) = false := by simp; omega
    rw [if_pos h, if_neg (by rw [hb]; decide)]
  . have hb : (a < b || (a == b && d <= c)) = true := by
      by_cases hlt : a < b <;> simp [hlt]; omega
    rw [if_neg h, if_pos hb]
private lemma multinom_coeff_eq (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let w (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
    w p1 + (if p2 = p1 then 0 else w p2) + (if p3 = p1 \/ p3 = p2 then 0 else w p3) =
      if a = b then
        if b = c then (if c = d then 1 else 4) else (if c = d then 6 else 12)
      else
        if b = c then (if c = d then 4 else 12) else (if c = d then 12 else 24) := by
  dsimp only
  rw [normP_ordered_1 a b c d hab hbc hcd, normP_ordered_2 a b c d hab hcd, normP_ordered_3 a b c d hab]
  by_cases eab : a = b <;> by_cases ebc : b = c <;> by_cases ecd : c = d
  . subst eab; subst ebc; subst ecd; simp
  . subst eab; subst ebc
    have hlt : a < d := by omega
    simp [hlt, ne_of_lt hlt]
  . subst eab; subst ecd
    have hlt : a < c := by omega
    simp [ne_of_lt hlt, ne_of_gt hlt]
  . subst eab
    have h1 : a < c := by omega
    have h2 : c < d := by omega
    have h3 : a < d := by omega
    simp [h2, ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h1]
  . subst ebc; subst ecd
    have h1 : a < b := by omega
    simp [ne_of_lt h1]
  . subst ebc
    have h1 : a < b := by omega
    have h2 : b < d := by omega
    have h3 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . subst ecd
    have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : a < c := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  . have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : c < d := by omega
    have h4 : a < c := by omega
    have h5 : b < d := by omega
    have h6 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5, ne_of_lt h6,
      ne_of_gt h2, ne_of_gt h3]
private lemma normP_prod4 (p : Nat -> ℝ) (u0 u1 v0 v1 : Nat) :
    p (normP u0 u1 v0 v1).1.1 * p (normP u0 u1 v0 v1).1.2 *
    p (normP u0 u1 v0 v1).2.1 * p (normP u0 u1 v0 v1).2.2 = p u0 * p u1 * p v0 * p v1 := by
  unfold normP; split_ifs <;> ring
private def allRangeBool : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (Nat.add i 1) f
private lemma allRangeBool_iff (k i : Nat) (f : Nat -> Bool) :
    allRangeBool k i f = true ↔ ∀ x, i <= x -> x < i + k -> f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Nat.add_eq, Bool.and_eq_true, ih]
    constructor
    . rintro ⟨h0, hrest⟩ x h1 h2
      by_cases hxi : x = i
      . subst hxi; exact h0
      . exact hrest x (by omega) (by omega)
    . intro hall
      exact ⟨hall i (le_refl i) (by omega), fun x h1 h2 => hall x (by omega) (by omega)⟩
private lemma getDNat_eq_getD (l : List Nat) (i : Nat) : getDNat l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [getDNat, ih]
private lemma natBeq_eq_beq (x y : Nat) : Nat.beq x y = (x == y) := by
  have h : ∀ a b : Nat, Nat.beq a b = true ↔ a = b := by
    intro a; induction a with
    | zero => intro b; cases b <;> simp [Nat.beq]
    | succ a ih => intro b; cases b <;> simp [Nat.beq, ih]
  exact Bool.eq_iff_iff.mpr ((h x y).trans beq_iff_eq.symm)
private lemma sum_map_range_nat (n : Nat) (f : Nat -> Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
private def getDList {α : Type} : List (List α) -> Nat -> List α
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDList xs n
private lemma getDList_eq_getD {α : Type} (l : List (List α)) (i : Nat) :
    getDList l i = l.getD i [] := by
  induction l generalizing i with
  | nil => simp [getDList]
  | cons x xs ih => cases i <;> simp [getDList, ih]
private def getPairRow : List (Nat × List Nat) -> Nat -> Nat × List Nat
  | [], _ => (0, [])
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getPairRow xs n
private lemma getPairRow_eq_getD (l : List (Nat × List Nat)) (i : Nat) :
    getPairRow l i = l.getD i (0, []) := by
  induction l generalizing i with
  | nil => simp [getPairRow]
  | cons x xs ih => cases i <;> simp [getPairRow, ih]
private def forceList {α : Type} (xs : List α) (k : List α -> Bool) : Bool :=
  match xs with
  | [] => k []
  | h :: t => k (h :: t)
private lemma forceList_eq {α : Type} (xs : List α) (k : List α -> Bool) :
    forceList xs k = k xs := by
  cases xs <;> rfl
private def dotNatAux : List Nat -> List Nat -> Nat -> Nat
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: xs, b :: ys, acc => dotNatAux xs ys (Nat.add acc (Nat.mul a b))
private lemma dotNatAux_add (xs ys : List Nat) (acc : Nat) :
    dotNatAux xs ys acc = acc + dotNatAux xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotNatAux]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dotNatAux]
    | cons b ys =>
      simp only [dotNatAux, Nat.add_eq, Nat.mul_eq, zero_add]
      rw [ih ys (acc + a * b), ih ys (a * b)]; omega
private lemma dotNat_signed (u v : List Nat) (R H : Nat) (hu : u.length = R) (hv : v.length = R) :
    (∑ r ∈ Finset.range R, (((u.getD r 0 : Int) - (H : Int)) * ((v.getD r 0 : Int) - (H : Int)))) =
      ((dotNatAux u v 0 + R * (H * H) : Nat) : Int) - ((H * (u.sum + v.sum) : Nat) : Int) := by
  induction R generalizing u v with
  | zero =>
    have h1 : u = [] := List.eq_nil_of_length_eq_zero hu
    have h2 : v = [] := List.eq_nil_of_length_eq_zero hv
    subst h1; subst h2; simp [dotNatAux]
  | succ R ih =>
    cases u with
    | nil => simp at hu
    | cons a xs =>
      cases v with
      | nil => simp at hv
      | cons b ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, dotNatAux,
          Nat.add_eq, Nat.mul_eq, zero_add]
        rw [dotNatAux_add xs ys (a * b), ih xs ys hu hv]
        push_cast; ring
private def quadsSet15 : Finset (Nat × Nat × Nat × Nat) := quadsSet 15
private lemma mem_quadsSet15_iff (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet15 ↔ t.1 <= t.2.1 /\ t.2.1 <= t.2.2.1 /\ t.2.2.1 <= t.2.2.2 /\ t.2.2.2 < 15 :=
  mem_quadsSet_iff 15 t
private def mkPosTbl (pts : List Nat) : List Nat :=
  (List.range 25).map fun x => pts.idxOf x
private lemma getDNat_mkPosTbl (pts : List Nat) (x : Nat) (hx : x < 25) :
    getDNat (mkPosTbl pts) x = pts.idxOf x := by
  unfold mkPosTbl
  rw [getDNat_eq_getElem _ x (by simp [hx]), List.getElem_map, List.getElem_range]
private def sort4 (i j l m : Nat) : Nat × Nat × Nat × Nat :=
  merge22 (min i j) (max i j) (min l m) (max l m)
private lemma sort4_prod (p : Nat -> ℝ) (i j l m : Nat) :
    let t := sort4 i j l m
    p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 = p i * p j * p l * p m := by
  unfold sort4 merge22
  dsimp only
  by_cases hij : i <= j <;> by_cases hlm : l <= m
  . simp only [min_eq_left hij, max_eq_right hij, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_left hij, max_eq_right hij, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    simp only [min_eq_right hji, max_eq_left hji, min_eq_left hlm, max_eq_right hlm]
    split_ifs <;> dsimp only <;> ring
  . have hji : j <= i := Nat.le_of_not_le hij
    have hml : m <= l := Nat.le_of_not_le hlm
    simp only [min_eq_right hji, max_eq_left hji, min_eq_right hml, max_eq_left hml]
    split_ifs <;> dsimp only <;> ring
private lemma sort4_mem_quadsSet15 (i j l m : Nat)
    (hi : i < 15) (hj : j < 15) (hl : l < 15) (hm : m < 15) :
    sort4 i j l m ∈ quadsSet15 := by
  rw [mem_quadsSet15_iff]
  unfold sort4 merge22
  split_ifs <;> dsimp only <;> omega
private def u1HitAux (pts pos : List Nat) (u h : Nat) :
    Nat -> Nat -> Nat -> Option (Nat × Nat × Nat × Nat) -> Option (Nat × Nat × Nat × Nat)
  | 0, _, cnt, res => if cnt == 1 then res else none
  | rem + 1, i, cnt, res =>
    let x := getDNat pts i
    let xu := addF2Nat x u
    let j := getDNat pos xu
    if j < 15 then
      let xh := addF2Nat x h
      let l := getDNat pos xh
      if l < 15 then
        let m := getDNat pos (addF2Nat xu h)
        if m < 15 then
          if cnt == 0 then u1HitAux pts pos u h rem (i + 1) 1 (some (sort4 i j l m))
          else none
        else u1HitAux pts pos u h rem (i + 1) cnt res
      else u1HitAux pts pos u h rem (i + 1) cnt res
    else u1HitAux pts pos u h rem (i + 1) cnt res
private def u1Hit (pts pos : List Nat) (u h : Nat) : Option (Nat × Nat × Nat × Nat) :=
  u1HitAux pts pos u h 15 0 0 none
private lemma u1HitAux_spec (pts : List Nat) (u h : Nat) :
    let pos := mkPosTbl pts
    let pred (i : Nat) : Prop :=
      getDNat pos (addF2Nat (getDNat pts i) u) < 15 ∧
      getDNat pos (addF2Nat (getDNat pts i) h) < 15 ∧
      getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15
    ∀ rem i cnt res t,
      i + rem = 15 →
      u1HitAux pts pos u h rem i cnt res = some t →
      (cnt = 0 /\ ∃ i0, i <= i0 /\ i0 < 15 /\ pred i0 ∧
        (∀ i1, i <= i1 -> i1 < 15 -> pred i1 -> i1 = i0) ∧
        t = sort4 i0
              (getDNat pos (addF2Nat (getDNat pts i0) u))
              (getDNat pos (addF2Nat (getDNat pts i0) h))
              (getDNat pos (addF2Nat (addF2Nat (getDNat pts i0) u) h))) ∨
      (cnt = 1 /\ res = some t /\ ∀ i1, i <= i1 -> i1 < 15 -> ¬pred i1) := by
  intro pos pred rem
  induction rem with
  | zero =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    by_cases hc1 : cnt = 1
    . subst hc1; simp only [beq_self_eq_true, ↓reduceIte] at hres
      exact Or.inr ⟨rfl, hres, fun i1 h1 h2 => by omega⟩
    . have hbf : (cnt == 1) = false := beq_false_of_ne hc1
      simp [hbf] at hres
  | succ rem ih =>
    intro i cnt res t hsum hres
    unfold u1HitAux at hres
    dsimp only at hres
    by_cases hp : pred i
    . rcases hp with ⟨hj, hl, hm⟩
      rw [if_pos hj, if_pos hl, if_pos hm] at hres
      by_cases hc0 : cnt = 0
      . subst hc0
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        rcases ih (i + 1) 1 (some (sort4 i _ _ _)) t (by omega) hres with hleft | ⟨_, hreq, hnone⟩
        . omega
        . injection hreq with ht
          refine Or.inl ⟨rfl, i, le_refl _, by omega, ⟨hj, hl, hm⟩, ?_, ht.symm⟩
          intro i1 h1 h2 hp1
          by_cases heq : i1 = i
          . exact heq
          . exfalso; exact hnone i1 (by omega) h2 hp1
      . have hbf : (cnt == 0) = false := beq_false_of_ne hc0
        simp [hbf] at hres
    . have hskip : u1HitAux pts pos u h rem (i + 1) cnt res = some t := by
        by_cases hj : getDNat pos (addF2Nat (getDNat pts i) u) < 15
        . rw [if_pos hj] at hres
          by_cases hl : getDNat pos (addF2Nat (getDNat pts i) h) < 15
          . rw [if_pos hl] at hres
            have hm : ¬(getDNat pos (addF2Nat (addF2Nat (getDNat pts i) u) h) < 15) := fun h' => hp ⟨hj, hl, h'⟩
            rwa [if_neg hm] at hres
          . rwa [if_neg hl] at hres
        . rwa [if_neg hj] at hres
      rcases ih (i + 1) cnt res t (by omega) hskip with ⟨rfl, i0, hi01, hi02, hp0, huniq, ht⟩ | ⟨rfl, hreq, hnone⟩
      . refine Or.inl ⟨rfl, i0, by omega, hi02, hp0, ?_, ht⟩
        intro i1 h1 h2 hp1
        by_cases heq : i1 = i
        . subst heq; exact absurd hp1 hp
        . exact huniq i1 (by omega) h2 hp1
      . refine Or.inr ⟨rfl, hreq, fun i1 h1 h2 hp1 => ?_⟩
        by_cases heq : i1 = i
        . subst heq; exact hp hp1
        . exact hnone i1 (by omega) h2 hp1
private lemma idxOf_lt_iff_mem (pts : List Nat) (hlen : pts.length = 15) (x : Nat) :
    pts.idxOf x < 15 ↔ x ∈ pts := by
  rw [← hlen]; exact List.idxOf_lt_length_iff
private lemma getDNat_idxOf (pts : List Nat) (x : Nat) (hx : x ∈ pts) :
    getDNat pts (pts.idxOf x) = x := by
  have hlt : pts.idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hx
  rw [getDNat_eq_getElem pts _ hlt, List.getElem_idxOf]
private lemma u1Hit_le_ac_sq (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (u h : Nat) (hu : u < 25) (hh : h < 25) :
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (match u1Hit pts (mkPosTbl pts) u h with
     | none => (0 : ℝ)
     | some (a, b, c, d) => p a * p b * p c * p d) ≤
    ‖ac (gShift ψ (f2OfNat u)) (f2OfNat h)‖ ^ 2 := by
  intro p
  cases hhit : u1Hit pts (mkPosTbl pts) u h with
  | none => exact sq_nonneg _
  | some t =>
    rcases t with ⟨a, b, c, d⟩
    dsimp only
    rcases ptsValid_spec pts hvalid with ⟨hlt, _⟩
    rcases u1HitAux_spec pts u h 15 0 0 none (a, b, c, d) rfl hhit with
      ⟨_, i0, _, hi0, ⟨hj0, hl0, hm0⟩, huniq, hteq⟩ | hbad
    . let uF := f2OfNat u; let hF := f2OfNat h
      let x0 := f2OfNat (getDNat pts i0)
      have hxi0_lt : getDNat pts i0 < 25 := hlt _ (getDNat_mem pts i0 (by omega))
      have hadd_lt : ∀ x y, addF2Nat x y < 25 := fun x y => by unfold addF2Nat; omega
      have hj_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u) = pts.idxOf (addF2Nat (getDNat pts i0) u) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hl_eq : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h) = pts.idxOf (addF2Nat (getDNat pts i0) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hm_eq : getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h) =
          pts.idxOf (addF2Nat (addF2Nat (getDNat pts i0) u) h) :=
        getDNat_mkPosTbl pts _ (hadd_lt _ _)
      have hmem_j : addF2Nat (getDNat pts i0) u ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hj_eq])
      have hmem_l : addF2Nat (getDNat pts i0) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hl_eq])
      have hmem_m : addF2Nat (addF2Nat (getDNat pts i0) u) h ∈ pts := (idxOf_lt_iff_mem pts hlen _).mp (by rwa [← hm_eq])
      have hac_eq : ac (gShift ψ uF) hF = gShift ψ uF (x0 + hF) * star (gShift ψ uF x0) := by
        unfold ac
        rw [Finset.sum_eq_single x0]
        . intro x _ hne
          by_cases hxS : x ∈ setOfPts pts
          . by_cases hxuS : x + uF ∈ setOfPts pts
            . by_cases hxhS : x + hF ∈ setOfPts pts
              . by_cases hxuhS : x + hF + uF ∈ setOfPts pts
                . exfalso
                  rw [mem_setOfPts_iff pts hlt] at hxS hxuS hxhS hxuhS
                  let i1 := pts.idxOf (natOfF2 x)
                  have hi1_lt : i1 < 15 := (idxOf_lt_iff_mem pts hlen _).mpr hxS
                  have hpi1 : getDNat pts i1 = natOfF2 x := getDNat_idxOf pts _ hxS
                  have ha1 : addF2Nat (getDNat pts i1) u = natOfF2 (x + uF) := by
                    rw [hpi1, ← natOfF2_f2OfNat u hu]; exact addF2Nat_spec x uF
                  have ha2 : addF2Nat (getDNat pts i1) h = natOfF2 (x + hF) := by
                    rw [hpi1, ← natOfF2_f2OfNat h hh]; exact addF2Nat_spec x hF
                  have ha3 : addF2Nat (addF2Nat (getDNat pts i1) u) h = natOfF2 (x + hF + uF) := by
                    rw [ha1, ← natOfF2_f2OfNat h hh, addF2Nat_spec (x + uF) hF, add_right_comm]
                  have hp1 : getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) u) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i1) h) < 15 ∧
                      getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i1) u) h) < 15 := by
                    rw [getDNat_mkPosTbl pts _ (hadd_lt _ _), getDNat_mkPosTbl pts _ (hadd_lt _ _),
                      getDNat_mkPosTbl pts _ (hadd_lt _ _), ha3, ha1, ha2]
                    exact ⟨(idxOf_lt_iff_mem pts hlen _).mpr hxuS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxhS,
                           (idxOf_lt_iff_mem pts hlen _).mpr hxuhS⟩
                  have heq_i := huniq i1 (Nat.zero_le _) hi1_lt hp1
                  apply hne
                  have hnx : natOfF2 x = getDNat pts i0 := by rw [← hpi1, heq_i]
                  dsimp only [x0]; rw [← hnx, f2OfNat_natOfF2]
                . simp [gShift, hsupp _ hxuhS]
              . simp [gShift, hsupp _ hxhS]
            . simp [gShift, hsupp _ hxuS]
          . simp [gShift, hsupp _ hxS]
        . intro hx0; exact absurd (Finset.mem_univ x0) hx0
      have hnorm : ‖ac (gShift ψ uF) hF‖ ^ 2 =
          ‖ψ (x0 + hF + uF)‖ ^ 2 * ‖ψ (x0 + hF)‖ ^ 2 * ‖ψ (x0 + uF)‖ ^ 2 * ‖ψ x0‖ ^ 2 := by
        rw [hac_eq]; unfold gShift; simp only [norm_mul, norm_star]; ring
      have hadd_f2 : ∀ a b : Nat, a < 25 -> b < 25 -> f2OfNat (addF2Nat a b) = f2OfNat a + f2OfNat b := fun a b ha hb => by
        apply natOfF2_inj
        rw [natOfF2_f2OfNat _ (hadd_lt a b), ← addF2Nat_spec, natOfF2_f2OfNat a ha, natOfF2_f2OfNat b hb]
      have hpj : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u)) = ‖ψ (x0 + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hj_eq, getDNat_idxOf pts _ hmem_j, hadd_f2 _ _ hxi0_lt hu]
      have hpl : p (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h)) = ‖ψ (x0 + hF)‖ ^ 2 := by
        dsimp only [p]; rw [hl_eq, getDNat_idxOf pts _ hmem_l, hadd_f2 _ _ hxi0_lt hh]
      have hpm : p (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h)) = ‖ψ (x0 + hF + uF)‖ ^ 2 := by
        dsimp only [p]; rw [hm_eq, getDNat_idxOf pts _ hmem_m, hadd_f2 _ _ (hadd_lt _ _) hh,
          hadd_f2 _ _ hxi0_lt hu, add_right_comm]
      have hprod := sort4_prod p i0
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) u))
        (getDNat (mkPosTbl pts) (addF2Nat (getDNat pts i0) h))
        (getDNat (mkPosTbl pts) (addF2Nat (addF2Nat (getDNat pts i0) u) h))
      rw [← hteq] at hprod
      dsimp only at hprod
      rw [hnorm, hprod, hpj, hpl, hpm]; dsimp only [p, x0]; linarith
    . omega
private def mkU1HitsNat (pts pos a4 : List Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 12).flatMap fun k =>
    let w : Nat := 5000 * (4 - getDNat a4 k)
    if w == 0 then []
    else
      let u := getDNat halfShiftsNat k
      (List.range 24).filterMap fun dh =>
        match u1Hit pts pos u (dh + 1) with
        | some (a, b, c, d) => some (a, b, c, d, w)
        | none => none
private def mkU1BucketsNat (pts pos a4 : List Nat) : List (List (Nat × Nat × Nat × Nat)) :=
  let hits := mkU1HitsNat pts pos a4
  (List.range 15).map fun a =>
    hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none
private def evalU1N (b c d : Nat) : List (Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (b', c', d', w) :: rest =>
    Nat.add (if Nat.beq b' b && Nat.beq c' c && Nat.beq d' d then w else 0) (evalU1N b c d rest)
private def evalU1HitsNat (a b c d : Nat) : List (Nat × Nat × Nat × Nat × Nat) -> Nat
  | [] => 0
  | (a', b', c', d', w) :: rest =>
    (if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0) + evalU1HitsNat a b c d rest
private lemma evalU1HitsNat_append (a b c d : Nat) (l1 l2 : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1HitsNat a b c d (l1 ++ l2) = evalU1HitsNat a b c d l1 + evalU1HitsNat a b c d l2 := by
  induction l1 with
  | nil => simp [evalU1HitsNat]
  | cons e rest ih => rcases e with ⟨a', b', c', d', w⟩; simp [evalU1HitsNat, ih, add_assoc]
private lemma evalU1N_filterMap (a b c d : Nat) (hits : List (Nat × Nat × Nat × Nat × Nat)) :
    evalU1N b c d (hits.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none) =
      evalU1HitsNat a b c d hits := by
  induction hits with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a', b', c', d', w⟩
    simp only [List.filterMap_cons, evalU1HitsNat]
    by_cases ha : a' = a
    . subst ha
      simp only [beq_self_eq_true, ↓reduceIte, evalU1N, Nat.add_eq, ih]
      congr 1
      by_cases e2 : b' = b <;> by_cases e3 : c' = c <;> by_cases e4 : d' = d <;> simp [e2, e3, e4]
    . have hbf : (a' == a) = false := beq_false_of_ne ha
      simp only [hbf, ha, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
      exact ih
private lemma evalU1HitsNat_filterMap_dh (pts pos : List Nat) (u w a b c d : Nat) (l : List Nat) :
    evalU1HitsNat a b c d (l.filterMap fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => some (a', b', c', d', w)
      | none => none) =
    (l.map fun dh =>
      match u1Hit pts pos u (dh + 1) with
      | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
      | none => 0).sum := by
  induction l with
  | nil => rfl
  | cons dh rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases u1Hit pts pos u (dh + 1) with
    | none => simp [ih]
    | some q => rcases q with ⟨a', b', c', d'⟩; simp [evalU1HitsNat, ih]
private lemma evalU1HitsNat_flatMap_k (pts pos : List Nat) (wf : Nat -> Nat) (M a b c d : Nat) (ks : List Nat) :
    evalU1HitsNat a b c d (ks.flatMap fun k =>
      let w : Nat := wf k
      if w == 0 then []
      else
        let u := getDNat halfShiftsNat k
        (List.range M).filterMap fun dh =>
          match u1Hit pts pos u (dh + 1) with
          | some (a', b', c', d') => some (a', b', c', d', w)
          | none => none) =
    (ks.map fun k =>
      ∑ dh ∈ Finset.range M,
        match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
        | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then wf k else 0
        | none => 0).sum := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, evalU1HitsNat_append, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases hw : wf k = 0
    . have hbt : (wf k == 0) = true := beq_iff_eq.mpr hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_pos hbt]; simp only [evalU1HitsNat]; symm
      exact Finset.sum_eq_zero fun dh _ => by cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) <;> simp [hw]
    . have hbf : (wf k == 0) = false := beq_false_of_ne hw
      change evalU1HitsNat a b c d (if wf k == 0 then [] else _) = _
      rw [if_neg (by rw [hbf]; decide), evalU1HitsNat_filterMap_dh, sum_map_range_nat]
private lemma evalU1N_mkU1BucketsNat (pts pos a4 : List Nat) (a b c d : Nat) (ha : a < 15) :
    evalU1N b c d (getDList (mkU1BucketsNat pts pos a4) a) =
      ∑ k ∈ Finset.range 12,
        ∑ dh ∈ Finset.range 24,
          let w : Nat := 5000 * (4 - getDNat a4 k)
          match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
          | some (a', b', c', d') => if a' = a /\ b' = b /\ c' = c /\ d' = d then w else 0
          | none => 0 := by
  rw [getDList_eq_getD]; unfold mkU1BucketsNat
  have ha' : a < ((List.range 15).map fun a => (mkU1HitsNat pts pos a4).filterMap fun e =>
      if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by simp [ha]
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range,
    evalU1N_filterMap, mkU1HitsNat,
    evalU1HitsNat_flatMap_k pts pos (fun k => 5000 * (4 - getDNat a4 k)) 24, sum_map_range_nat]
private lemma sum_U1_reg (pts a4 : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ha4 : ∀ k < 12, getDNat a4 k <= 4)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let pos := mkPosTbl pts
    let bks := mkU1BucketsNat pts pos a4
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) ≤
    ∑ k ∈ Finset.range 12,
      (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
  intro pos bks p
  have hrew :
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
      ∑ k ∈ Finset.range 12,
        (5000 * (4 - (getDNat a4 k : ℝ))) *
          ∑ dh ∈ Finset.range 24,
            match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
            | none => (0 : ℝ)
            | some (a, b, c, d) => p a * p b * p c * p d := by
    have h1 : ∀ t ∈ quadsSet15,
        (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList bks t.1) : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        ∑ k ∈ Finset.range 12, ∑ dh ∈ Finset.range 24,
          (5000 * (4 - (getDNat a4 k : ℝ))) *
            (match u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
             | none => (0 : ℝ)
             | some q => if q = t then p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2 else 0) := by
      intro ⟨a, b, c, d⟩ ht
      have ha15 : a < 15 := by rw [mem_quadsSet15_iff] at ht; omega
      dsimp only [bks]; rw [evalU1N_mkU1BucketsNat pts pos a4 a b c d ha15]
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      have h4le : getDNat a4 k <= 4 := ha4 k hk12
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun dh _ => ?_
      cases u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
      | none => simp
      | some q =>
        rcases q with ⟨a', b', c', d'⟩
        by_cases heq : a' = a /\ b' = b /\ c' = c /\ d' = d
        . rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h4le]
        . have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h => by
            rcases Prod.mk.inj h with ⟨e1, h'⟩; rcases Prod.mk.inj h' with ⟨e2, h''⟩
            rcases Prod.mk.inj h'' with ⟨e3, e4⟩; exact heq ⟨e1, e2, e3, e4⟩
          simp [heq, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun dh _ => ?_
    rw [← Finset.mul_sum]; congr 1
    cases hhit : u1Hit pts pos (getDNat halfShiftsNat k) (dh + 1) with
    | none => simp
    | some q =>
      have hq_mem : q ∈ quadsSet15 := by
        rcases u1HitAux_spec pts _ _ 15 0 0 none q rfl hhit with
          ⟨_, i0, _, hi0, ⟨hj, hl, hm⟩, _, rfl⟩ | hbad
        . exact sort4_mem_quadsSet15 _ _ _ _ hi0 hj hl hm
        . omega
      rcases q with ⟨a, b, c, d⟩
      rw [Finset.sum_eq_single (a, b, c, d)]
      . simp
      . intro t _ hne; simp [Ne.symm hne]
      . intro hn; exact absurd hq_mem hn
  rw [hrew]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk12 := Finset.mem_range.mp hk
  have hw_nn : 0 <= (5000 * (4 - (getDNat a4 k : ℝ))) := by
    have : (getDNat a4 k : ℝ) <= 4 := by exact_mod_cast ha4 k hk12
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  have hu25 : getDNat halfShiftsNat k < 25 :=
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk12⟩
  have hsum_ac :
      (∑ dh ∈ Finset.range 24, ‖ac (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) (f2OfNat (dh + 1))‖ ^ 2) =
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) := by
    unfold extraG
    refine Finset.sum_bij (fun dh _ => f2OfNat (dh + 1)) (fun dh hdh => ?_)
      (fun a ha b hb h => ?_) (fun v hv => ⟨natOfF2 v - 1, ?_, ?_⟩) (fun _ _ => rfl)
    . have hlt25 : dh + 1 < 25 := by have := Finset.mem_range.mp hdh; omega
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have := congrArg natOfF2 h0
      rw [natOfF2_f2OfNat _ hlt25, show natOfF2 0 = 0 by decide] at this; omega
    . have ha' : a + 1 < 25 := by have := Finset.mem_range.mp ha; omega
      have hb' : b + 1 < 25 := by have := Finset.mem_range.mp hb; omega
      have := congrArg natOfF2 h
      rw [natOfF2_f2OfNat _ ha', natOfF2_f2OfNat _ hb'] at this; omega
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hv25 := natOfF2_lt v
      exact Finset.mem_range.mpr (by omega)
    . have hv0 : natOfF2 v ≠ 0 := fun h0 => (Finset.mem_erase.mp hv).1 (natOfF2_inj (h0.trans (by decide)))
      have hadd1 : natOfF2 v - 1 + 1 = natOfF2 v := by omega
      rw [hadd1, f2OfNat_natOfF2]
  rw [← hsum_ac]
  refine Finset.sum_le_sum fun dh hdh => ?_
  have hdh24 := Finset.mem_range.mp hdh
  exact u1Hit_le_ac_sq pts hvalid hlen ψ hsupp (getDNat halfShiftsNat k) (dh + 1) hu25 (by omega)
private def pairGRow (shX shY wK : List Nat) (mult x0 x1 y0 y1 : Nat) : Nat :=
  if Nat.beq x0 x1 || Nat.beq y0 y1 then 0
  else
    let s1 := getDNat shX x1
    let s2 := getDNat shY y1
    if Nat.beq s1 s2 then Nat.mul mult (getDNat wK s1) else 0
private def sos105D (shA shB shC wK bK : List Nat)
    (u1BkA : List (Nat × Nat × Nat × Nat))
    (la lb lc : List (Nat × List Nat)) (S2 H RH2 a b c : Nat)
    (sab : Nat) (lab : List Nat) (sbc : Nat) (lbc : List Nat)
    (sac : Nat) (lac : List Nat) (d : Nat) : Bool :=
  let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
  let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
  let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
  let gDiag :=
    if Nat.beq a d then 10000
    else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c)
    else 0
  let gU1 := evalU1N b c d u1BkA
  let multinom :=
    if Nat.beq a b then
      if Nat.beq b c then (if Nat.beq c d then 1 else 4)
      else (if Nat.beq c d then 6 else 12)
    else
      if Nat.beq b c then (if Nat.beq c d then 4 else 12)
      else (if Nat.beq c d then 12 else 24)
  let gPos := Nat.add (Nat.add (Nat.add (Nat.add g1 g2) g3) gDiag) gU1
  match getPairRow lc (Nat.sub d c) with
  | (scd, lcd) =>
    let m1 := if Nat.beq a d then 1 else 2
    let qp1 := Nat.mul m1 (Nat.add (dotNatAux lab lcd 0) RH2)
    let qn1 := Nat.mul m1 (Nat.mul H (Nat.add sab scd))
    if Nat.beq b c then
      if Nat.beq a b || Nat.beq c d then
        Nat.ble (Nat.add (Nat.mul 10000 qp1) (Nat.mul S2 (Nat.mul 784 multinom)))
                (Nat.add (Nat.mul 10000 qn1) (Nat.mul S2 gPos))
      else
        match getPairRow la (Nat.sub d a) with
        | (sad, lad) =>
          let qp3 := Nat.add qp1 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
          let qn3 := Nat.add qn1 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
          Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
    else
      match getPairRow lb (Nat.sub d b) with
      | (sbd, lbd) =>
        let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
        let qp2 := Nat.add qp1 (Nat.mul m2 (Nat.add (dotNatAux lac lbd 0) RH2))
        let qn2 := Nat.add qn1 (Nat.mul m2 (Nat.mul H (Nat.add sac sbd)))
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (Nat.add (Nat.mul 10000 qp2) (Nat.mul S2 (Nat.mul 784 multinom)))
                  (Nat.add (Nat.mul 10000 qn2) (Nat.mul S2 gPos))
        else
          match getPairRow la (Nat.sub d a) with
          | (sad, lad) =>
            let qp3 := Nat.add qp2 (Nat.mul 2 (Nat.add (dotNatAux lad lbc 0) RH2))
            let qn3 := Nat.add qn2 (Nat.mul 2 (Nat.mul H (Nat.add sad sbc)))
            Nat.ble (Nat.add (Nat.mul 10000 qp3) (Nat.mul S2 (Nat.mul 784 multinom)))
                    (Nat.add (Nat.mul 10000 qn3) (Nat.mul S2 gPos))
private def s105Hoist (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S2 H RH2 : Nat) (L : List (List (Nat × List Nat))) (aLo aLen : Nat) : Bool :=
  allRangeBool aLen aLo fun a =>
    forceList (getDList u1Bks a) fun bkA =>
    forceList (getDList shTbl a) fun shA =>
    forceList (getDList L a) fun la =>
    allRangeBool (Nat.sub 15 a) a fun b =>
      forceList (getDList shTbl b) fun shB =>
      forceList (getDList L b) fun lb =>
      match getPairRow la (Nat.sub b a) with
      | (sab, lab) =>
        allRangeBool (Nat.sub 15 b) b fun c =>
          forceList (getDList shTbl c) fun shC =>
          forceList (getDList L c) fun lc =>
          match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
          | (sbc, lbc), (sac, lac) =>
            allRangeBool (Nat.sub 15 c) c fun d =>
              sos105D shA shB shC wK bK bkA la lb lc S2 H RH2 a b c sab lab sbc lbc sac lac d
private def s105Meta (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S R : Nat) (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 15 && S > 0 &&
  a4.length == 12 && a4.all (fun x => x <= 4) &&
  shTbl == mkShTbl pts &&
  wK == (List.range 12).map (fun k => 40000 + 5 * getDNat a4 k * getDNat p1000 k) &&
  bK == (List.range 12).map (fun k => 20000 - 1250 * getDNat a4 k) &&
  u1Bks == mkU1BucketsNat pts (mkPosTbl pts) a4 &&
  L.length == 15 &&
  (List.range 15).all fun x0 =>
    let row := getDList L x0
    row.length == 15 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
private lemma autocorr_and_Bval_on_pts15 (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
        if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0) ⟨k, hk⟩
  have h2u_ne : u ≠ -u :=
    (by decide : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val))) ⟨k, hk⟩
  have hgen : ∀ (f : F2 -> ℝ), (∀ x : F2, x ∉ setOfPts pts -> f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
    intro f hf
    let E := setOfPts pts
    have h1 : (∑ x : F2, f (x + u) * f x) = ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by
      have hsub : ∑ x : F2, f (x + u) * f x = ∑ x ∈ E, f (x + u) * f x := by
        symm; exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hf x hx]
      rw [hsub]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxu : x + u ∈ E
      . rw [Finset.sum_eq_single (x + u)]
        . simp
        . intro y _ hy; rw [if_neg hy]
        . intro hn; exact absurd hxu hn
      . rw [hf _ hxu, zero_mul]; symm
        exact Finset.sum_eq_zero fun y hy => by rw [if_neg (fun heq => hxu (by rw [← heq]; exact hy))]
    have h2 : 2 * (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0 := by
      have hswap : (∑ x ∈ E, ∑ y ∈ E, if x = y + u then f x * f y else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by rw [Finset.sum_comm]
      have hcomm : (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f x * f y else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdisj : ∀ x y : F2, (if y = x + u \/ x = y + u then f x * f y else 0) =
          (if y = x + u then f x * f y else 0) + (if x = y + u then f x * f y else 0) := by
        intro x y
        by_cases h1' : y = x + u <;> by_cases h2' : x = y + u
        . exfalso; apply h2u_ne
          have : u + u = 0 := by have := congrArg (· - x) h2'; rw [h1'] at this; simpa [add_assoc] using this.symm
          exact eq_neg_of_add_eq_zero_left this
        . rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', add_zero]
        . rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_add]
        . simp only [h1', h2', or_self, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hdisj x y]
      simp_rw [Finset.sum_add_distrib, hswap, hcomm]; ring
    have h3 : (∑ x ∈ E, ∑ y ∈ E, if y = x + u \/ x = y + u then f x * f y else 0) =
        2 * ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]; rw [sum_setOfPts pts hnd hlt]; simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by omega))
        by_cases hij : i = j
        . subst hij
          have hno : ¬(f2OfNat (getDNat pts i) = f2OfNat (getDNat pts i) + u) := fun h =>
            hu_ne (by have := congrArg (· - f2OfNat (getDNat pts i)) h; simpa using this.symm)
          simp [hno]
        . have hneF : f2OfNat (getDNat pts i) ≠ f2OfNat (getDNat pts j) := fun heq => by
            have := congrArg natOfF2 heq
            rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj, getDNat_eq_getElem pts i (by omega),
              getDNat_eq_getElem pts j (by omega)] at this
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp this)
          have hsp := hshiftOfDiff_spec (f2OfNat (getDNat pts i)) (f2OfNat (getDNat pts j)) hneF k hk
          rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj] at hsp
          rcases lt_trichotomy i j with hlt' | rfl | hgt'
          . rw [if_neg (by omega : ¬(j < i /\ _)), add_zero]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hlt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
          . exact absurd rfl hij
          . rw [if_neg (by omega : ¬(i < j /\ _)), zero_add]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            . rw [if_pos (hsp.mp hsh), if_pos ⟨hgt', hsh⟩]
            . rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hiff i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw2 : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if j < i /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j /\ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]; split_ifs <;> ring
      rw [hsw2]; ring
    linarith
  refine ⟨?_, ?_⟩
  . exact hgen (fun x => ‖ψ x‖ ^ 2) fun x hx => by simp [hsupp x hx]
  . have hB : Bval (gShift ψ u) = ∑ x : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      unfold Bval gShift; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]; ring
    rw [hB]; exact hgen (fun x => (‖ψ x‖ ^ 2) ^ 2) fun x hx => by simp [hsupp x hx]
private lemma pow4_sum_eq_quadsSet15 (p : Nat -> ℝ) :
    (∑ i ∈ Finset.range 15, p i) ^ 4 =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      ((if Nat.beq a b then
          if Nat.beq b c then (if Nat.beq c d then 1 else 4)
          else (if Nat.beq c d then 6 else 12)
        else
          if Nat.beq b c then (if Nat.beq c d then 4 else 12)
          else (if Nat.beq c d then 12 else 24) : Nat) : ℝ) * (p a * p b * p c * p d) := by
  have hsq : (∑ i ∈ Finset.range 15, p i) ^ 2 =
      ∑ u ∈ (pairsList 15).toFinset, (if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2) := by
    have hset : (pairsList 15).toFinset = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _; rcases lt_trichotomy i j with h | rfl | h
      . simp [h, ne_of_lt h, not_lt_of_gt h]
      . simp
      . simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]; simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    . simp [le_of_lt h, ne_of_lt h, h]; ring
    . simp
    . simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 15, p i) ^ 4 = ((∑ i ∈ Finset.range 15, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup_gen 15 (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let w : (Nat × Nat) × (Nat × Nat) -> Int := fun P =>
    (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
  have hw_term : ∀ u0 u1 v0 v1,
      let P := normP u0 u1 v0 v1
      (if P.1 = P.2 then (1 : ℝ) else 2) * (((if P.1.1 = P.1.2 then (1 : ℝ) else 2) * (p P.1.1 * p P.1.2)) *
        ((if P.2.1 = P.2.2 then (1 : ℝ) else 2) * (p P.2.1 * p P.2.2))) =
      (w P : ℝ) * (p u0 * p u1 * p v0 * p v1) := fun u0 u1 v0 v1 => by
    dsimp only [w]; rw [← normP_prod4 p u0 u1 v0 v1]; split_ifs <;> push_cast <;> ring
  have hmc := multinom_coeff_eq a b c d hab hbc hcd
  have hc_real : ((w (normP a b c d) +
      (if normP a c b d = normP a b c d then 0 else w (normP a c b d)) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else w (normP a d b c)) : Int) : ℝ) =
      ((if Nat.beq a b then if Nat.beq b c then if Nat.beq c d then 1 else 4 else if Nat.beq c d then 6 else 12
        else if Nat.beq b c then if Nat.beq c d then 4 else 12 else if Nat.beq c d then 12 else 24 : Nat) : ℝ) := by
    rw [hmc]
    by_cases e1 : a = b <;> by_cases e2 : b = c <;> by_cases e3 : c = d <;> simp [e1, e2, e3]
  dsimp only; rw [← hc_real, hw_term a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  . simp [h21, h31]
  . exact absurd (h31.trans h21.symm) h32
  . exact absurd (h32.trans h21) h31
  . rw [hw_term a d b c]; simp only [h21, h31, or_self, ↓reduceIte, add_zero]; push_cast; ring
  . exact absurd (h32.symm.trans h31) h21
  . rw [hw_term a c b d]; simp only [h21, h31, true_or, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d]; simp only [h21, h32, or_true, ↓reduceIte, add_zero]; push_cast; ring
  . rw [hw_term a c b d, hw_term a d b c]; simp only [h21, h31, h32, or_self, ↓reduceIte]; push_cast; ring
private lemma ordered_pairings_sum {α : Type} [AddCommMonoid α]
    (F : (Nat × Nat) -> (Nat × Nat) -> α)
    (a b c d : Nat) (hab : a <= b) (hbc : b <= c) (hcd : c <= d) :
    (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
    (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
    (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
    (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) +
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) +
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
  have hp1 : normP a b c d = ((a, b), (c, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have hp2 : normP a c b d = ((a, c), (b, d)) := by
    unfold normP; rw [if_pos (by simp; omega)]
  have h1_diag : ((a, b) = (c, d)) ↔ a = d := by simp; omega
  have h21_iff : normP a c b d = normP a b c d ↔ b = c := by rw [hp1, hp2]; simp; omega
  have h2_diag : ((a, c) = (b, d)) ↔ a = b /\ c = d := by simp
  have h3_dup : (normP a d b c = normP a b c d \/ normP a d b c = normP a c b d) ↔ a = b \/ c = d := by
    rw [normP_eq_iff, normP_eq_iff]; omega
  have ht1_eq : (if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
      else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) =
      (if a = d then F (a, b) (c, d) else F (a, b) (c, d) + F (a, b) (c, d)) := by
    rw [hp1]; simp only [h1_diag]
  have ht2_eq : (if normP a c b d = normP a b c d then 0
      else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
      else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) =
      (if b = c then 0 else if a = b /\ c = d then F (a, c) (b, d) else F (a, c) (b, d) + F (a, c) (b, d)) := by
    by_cases h : b = c
    . rw [if_pos (h21_iff.mpr h), if_pos h]
    . rw [if_neg (fun hc => h (h21_iff.mp hc)), if_neg h, hp2]; simp only [h2_diag]
  have ht3_eq : (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
      else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
      else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) =
      (if a = b \/ c = d then 0 else F (a, d) (b, c) + F (a, d) (b, c)) := by
    by_cases h : a = b \/ c = d
    . rw [if_pos (h3_dup.mpr h), if_pos h]
    . have hab' : a < b := by omega
      have hp3 : normP a d b c = ((a, d), (b, c)) := by unfold normP; rw [if_pos (by simp; omega)]
      have hne3 : (a, d) ≠ (b, c) := by intro heq; have := (Prod.mk.inj heq).1; omega
      rw [if_neg (fun hc => h (h3_dup.mp hc)), if_neg h, hp3, if_neg hne3]
  rw [ht1_eq, ht2_eq, ht3_eq]
private lemma sos105_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (wK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
    ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
      let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
      let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
      let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
      ((Nat.add (Nat.add g1 g2) g3 : Nat) : ℝ) * (p a * p b * p c * p d) := by
  intro shTbl p
  let P15 := (pairsList 15).toFinset
  have hP15 : P15 = (Finset.range 15 ×ˢ Finset.range 15).filter fun u : Nat × Nat => u.1 <= u.2 := by
    ext u; simp only [P15, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsh_get : ∀ i j, getDNat (getDList shTbl i) j = (shTbl.getD i []).getD j 0 := fun i j => by
    rw [getDList_eq_getD, getDNat_eq_getD]
  have hAk_P15 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P15, if u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k hk).1, hP15, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    . by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      . simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    . simp
    . simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P15, ∑ v ∈ P15,
        if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k /\ (shTbl.getD v.1 []).getD v.2 0 = k
        then (getDNat wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P15 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u.1 ≠ u.2 /\ (shTbl.getD u.1 []).getD u.2 0 = k <;>
      by_cases hv : v.1 ≠ v.2 /\ (shTbl.getD v.1 []).getD v.2 0 = k
    . rw [if_pos hu, if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]; ring
    . rw [if_pos hu, if_neg hv, mul_zero, mul_zero, if_neg (fun hc => hv ⟨hc.2.1, hc.2.2.2⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
    . rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
  have hAk2_sum :
      (∑ k ∈ Finset.range 12, (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
      ∑ u ∈ P15, ∑ v ∈ P15,
        (if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (getDNat wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu15 : u.1 < 15 /\ u.2 < 15 := by simp only [P15, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    . by_cases hc : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      . rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      . rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    . intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup_gen 15 _ (fun u v => by
    by_cases h1 : u.1 = u.2 <;> by_cases h2 : v.1 = v.2 <;>
      by_cases h3 : (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . simp [h1, h2]
    . rw [h3]; simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    . rw [if_neg (fun hc => h3 hc.2.2), if_neg (fun hc => h3 hc.2.2.symm)]; ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
  let F : (Nat × Nat) -> (Nat × Nat) -> Nat := fun u v =>
    if u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    then getDNat wK ((shTbl.getD u.1 []).getD u.2 0) else 0
  have hord := ordered_pairings_sum F a b c d hab hbc hcd
  have hpair_eq : ∀ mult x0 x1 y0 y1,
      pairGRow (getDList shTbl x0) (getDList shTbl y0) wK mult x0 x1 y0 y1 = mult * F (x0, x1) (y0, y1) := by
    intro mult x0 x1 y0 y1; unfold pairGRow; dsimp only [F]; rw [hsh_get, hsh_get]
    simp only [natBeq_eq_beq, beq_iff_eq, Nat.mul_eq]
    by_cases e1 : x0 = x1 <;> by_cases e2 : y0 = y1 <;>
      by_cases e3 : (shTbl.getD x0 []).getD x1 0 = (shTbl.getD y0 []).getD y1 0 <;> simp [e1, e2, e3]
  have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
      (if P.1 = P.2 then (1 : ℝ) else 2) *
        ((if P.1.1 ≠ P.1.2 /\ P.2.1 ≠ P.2.2 /\ (shTbl.getD P.1.1 []).getD P.1.2 0 = (shTbl.getD P.2.1 []).getD P.2.2 0
          then (getDNat wK ((shTbl.getD P.1.1 []).getD P.1.2 0) : ℝ) else 0) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
      ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Nat) : ℝ) *
        (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
    intro ⟨u, v⟩; dsimp only [F]
    by_cases h1 : u = v <;> by_cases h2 : u.1 ≠ u.2 /\ v.1 ≠ v.2 /\ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
    . rw [if_pos h2, if_pos h2]; simp only [h1, ↓reduceIte]; push_cast; ring
    . rw [if_neg h2, if_neg h2]; simp only [h1, ↓reduceIte, add_zero, zero_mul, mul_zero, Nat.cast_zero]
  dsimp only at hord ⊢
  rw [hcoef (normP a b c d), normP_prod4 p a b c d]
  have hrhs :
      ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
         else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
        (if normP a c b d = normP a b c d then 0
         else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
         else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
        (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
         else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
         else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Nat) =
      Nat.add (Nat.add (pairGRow (getDList shTbl a) (getDList shTbl c) wK (if Nat.beq a d then 1 else 2) a b c d)
        (if Nat.beq b c then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d))
        (if Nat.beq a b || Nat.beq c d then 0 else pairGRow (getDList shTbl a) (getDList shTbl b) wK 2 a d b c) := by
    rw [hord, hpair_eq, hpair_eq, hpair_eq]
    simp only [Nat.add_eq, natBeq_eq_beq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    split_ifs <;> omega
  rw [← hrhs]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
  . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
private lemma sos105_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 15)
    (bK : List Nat) (ψ : F2 -> ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    10000 * P4 ψ + ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet15,
      ((if Nat.beq t.1 t.2.2.2 then 10000
        else if Nat.beq t.1 t.2.1 && Nat.beq t.2.2.1 t.2.2.2 then getDNat bK (getDNat (getDList shTbl t.1) t.2.2.1)
        else 0 : Nat) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 10000 * P4 ψ =
      ∑ t ∈ quadsSet15, (if t.1 = t.2.1 /\ t.2.1 = t.2.2.1 /\ t.2.2.1 = t.2.2.2 then (10000 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; dsimp only at h ht1 ht2; subst h; simp_all
    . simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet15_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩; rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet15,
        if t.1 = t.2.1 /\ t.2.1 < t.2.2.1 /\ t.2.2.1 = t.2.2.2 then
          (getDNat bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
          if i < j then (getDNat bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15,
            if i < j /\ (shTbl.getD i []).getD j 0 = k then (getDNat bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
        intro k hk
        rw [(autocorr_and_Bval_on_pts15 pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hk_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi15 := Finset.mem_range.mp hi; have hj15 := Finset.mem_range.mp hj
      have hsh_lt : (shTbl.getD i []).getD j 0 < 12 := by
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; exact hshiftOfDiff_lt _
      rw [Finset.sum_eq_single ((shTbl.getD i []).getD j 0)]
      . by_cases hij : i < j <;> simp [hij]
      . intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      . intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    . simp only [Finset.mem_filter, mem_quadsSet15_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    . simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    . simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet15_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    . simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩; rw [← e1, ← e3]; ring
  rw [hP4_q, hBk_q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht; dsimp only at ht ⊢
  simp only [getDList_eq_getD, getDNat_eq_getD, natBeq_eq_beq, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> first | omega | ring
private def signedDot (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) : Int :=
  let rx := getPairRow (getDList L x0) (x1 - x0)
  let ry := getPairRow (getDList L y0) (y1 - y0)
  ∑ r ∈ Finset.range R, (((rx.2.getD r 0 : Int) - (H : Int)) * ((ry.2.getD r 0 : Int) - (H : Int)))
private lemma signedDot_comm (L : List (List (Nat × List Nat))) (R H x0 x1 y0 y1 : Nat) :
    signedDot L R H x0 x1 y0 y1 = signedDot L R H y0 y1 x0 x1 := by
  unfold signedDot; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma sos105_Q_nonneg_and_reg (L : List (List (Nat × List Nat))) (R H : Nat) (p : Nat -> ℝ) :
    0 <= ∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
  let P15 := (pairsList 15).toFinset
  have hQ_nn : 0 <= ∑ u ∈ P15, ∑ v ∈ P15,
      ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    have hgram :
        (∑ u ∈ P15, ∑ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
        ∑ r ∈ Finset.range R,
          (∑ u ∈ P15, ((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) ^ 2 := by
      have hdot : ∀ u ∈ P15, ∀ v ∈ P15,
          ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) =
          ∑ r ∈ Finset.range R,
            (((((getPairRow (getDList L u.1) (u.2 - u.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p u.1 * p u.2)) *
            (((((getPairRow (getDList L v.1) (v.2 - v.1)).2.getD r 0 : Int) - (H : Int) : Int) : ℝ) * (p v.1 * p v.2)) := by
        intro u _ v _; unfold signedDot; rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hdot u hu v hv]
      calc _ = ∑ u ∈ P15, ∑ r ∈ Finset.range R, ∑ v ∈ P15, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range R, ∑ u ∈ P15, ∑ v ∈ P15, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_reg :
      (∑ u ∈ P15, ∑ v ∈ P15,
        ((signedDot L R H u.1 u.2 v.1 v.2 : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
      ∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup_gen 15 _ (fun u v => by rw [signedDot_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, _⟩
    let F : (Nat × Nat) -> (Nat × Nat) -> Int := fun u v => signedDot L R H u.1 u.2 v.1 v.2
    have hord := ordered_pairings_sum F a b c d hab hbc hcd
    have hcoef : ∀ P : (Nat × Nat) × (Nat × Nat),
        (if P.1 = P.2 then (1 : ℝ) else 2) * (((F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
        ((if P.1 = P.2 then F P.1 P.2 else F P.1 P.2 + F P.1 P.2 : Int) : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
      intro ⟨u, v⟩; by_cases h1 : u = v <;> (simp [h1]; try ring)
    dsimp only at hord ⊢
    change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * (((F (normP a b c d).1 (normP a b c d).2 : Int) : ℝ) * (p (normP a b c d).1.1 * p (normP a b c d).1.2 * p (normP a b c d).2.1 * p (normP a b c d).2.2)) +
      (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then (1 : ℝ) else 2) * (((F (normP a c b d).1 (normP a c b d).2 : Int) : ℝ) * (p (normP a c b d).1.1 * p (normP a c b d).1.2 * p (normP a c b d).2.1 * p (normP a c b d).2.2))) +
      (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then (1 : ℝ) else 2) * (((F (normP a d b c).1 (normP a d b c).2 : Int) : ℝ) * (p (normP a d b c).1.1 * p (normP a d b c).1.2 * p (normP a d b c).2.1 * p (normP a d b c).2.2))) = _
    rw [hcoef (normP a b c d), normP_prod4 p a b c d]
    have hrhs :
        ((if (normP a b c d).1 = (normP a b c d).2 then F (normP a b c d).1 (normP a b c d).2
           else F (normP a b c d).1 (normP a b c d).2 + F (normP a b c d).1 (normP a b c d).2) +
          (if normP a c b d = normP a b c d then 0
           else if (normP a c b d).1 = (normP a c b d).2 then F (normP a c b d).1 (normP a c b d).2
           else F (normP a c b d).1 (normP a c b d).2 + F (normP a c b d).1 (normP a c b d).2) +
          (if normP a d b c = normP a b c d \/ normP a d b c = normP a c b d then 0
           else if (normP a d b c).1 = (normP a d b c).2 then F (normP a d b c).1 (normP a d b c).2
           else F (normP a d b c).1 (normP a d b c).2 + F (normP a d b c).1 (normP a d b c).2) : Int) =
        ((if a = d then 1 else 2) * signedDot L R H a b c d +
          (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
          (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) := by
      rw [hord]
      by_cases ead : a = d <;> by_cases ebc : b = c <;> by_cases eab : a = b <;> by_cases ecd : c = d <;>
        simp [ead, ebc, eab, ecd, F] <;> omega
    rw [← hrhs]
    by_cases h21 : normP a c b d = normP a b c d <;> by_cases h3 : normP a d b c = normP a b c d \/ normP a d b c = normP a c b d
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte, add_zero]; rw [hcoef (normP a c b d), normP_prod4 p a c b d]; push_cast; ring
    . simp only [h3, ↓reduceIte]; simp only [h21, ↓reduceIte]; rw [hcoef (normP a c b d), normP_prod4 p a c b d, hcoef (normP a d b c), normP_prod4 p a d b c]; push_cast; ring
  rwa [← hQ_reg]
private lemma sos105D_spec (shTbl : List (List Nat)) (wK bK : List Nat)
    (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (L : List (List (Nat × List Nat))) (S2 H R a b c d : Nat)
    (hab : a <= b) (hbc : b <= c) (hcd : c <= d) (hd15 : d < 15)
    (hL : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum)
    (hchk :
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc S2 H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true) :
    let shA := getDList shTbl a; let shB := getDList shTbl b; let shC := getDList shTbl c
    let g1 := pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d
    let g2 := if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d
    let g3 := if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c
    let gDiag := if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0
    let gU1 := evalU1N b c d (getDList u1Bks a)
    let multinom : Nat :=
      if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
      else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
    let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
    let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
    let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
    10000 * (q1 + q2 + q3) <= (S2 : Int) * (((g1 + g2 + g3 + gDiag + gU1 : Nat) : Int) - 784 * (multinom : Int)) := by
  have hsd : ∀ x0 x1 y0 y1, x0 <= x1 -> x1 < 15 -> y0 <= y1 -> y1 < 15 →
      let rx := getPairRow (getDList L x0) (x1 - x0)
      let ry := getPairRow (getDList L y0) (y1 - y0)
      signedDot L R H x0 x1 y0 y1 =
        ((dotNatAux rx.2 ry.2 0 + R * (H * H) : Nat) : Int) - ((H * (rx.1 + ry.1) : Nat) : Int) := by
    intro x0 x1 y0 y1 hx1 hx2 hy1 hy2
    rcases hL x0 (by omega) x1 hx1 hx2 with ⟨hlx, hsx⟩
    rcases hL y0 (by omega) y1 hy1 hy2 with ⟨hly, hsy⟩
    unfold signedDot; dsimp only; rw [dotNat_signed _ _ R H hlx hly, hsx, hsy]
  have h1 := hsd a b c d hab (by omega) hcd hd15
  have h2 := hsd a c b d (by omega) (by omega) (by omega) hd15
  have h3 := hsd a d b c (by omega) hd15 hbc (by omega)
  dsimp only [sos105D] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hchk
  set shA := getDList shTbl a
  set shB := getDList shTbl b
  set shC := getDList shTbl c
  set gPos : Nat :=
    pairGRow shA shC wK (if Nat.beq a d then 1 else 2) a b c d +
    (if Nat.beq b c then 0 else pairGRow shA shB wK (if Nat.beq a b && Nat.beq c d then 1 else 2) a c b d) +
    (if Nat.beq a b || Nat.beq c d then 0 else pairGRow shA shB wK 2 a d b c) +
    (if Nat.beq a d then 10000 else if Nat.beq a b && Nat.beq c d then getDNat bK (getDNat shA c) else 0) +
    evalU1N b c d (getDList u1Bks a)
  set multinom : Nat :=
    if Nat.beq a b then if Nat.beq b c then (if Nat.beq c d then 1 else 4) else (if Nat.beq c d then 6 else 12)
    else if Nat.beq b c then (if Nat.beq c d then 4 else 12) else (if Nat.beq c d then 12 else 24)
  change (match getPairRow (getDList L c) (d - c) with
    | (scd, lcd) =>
      let m1 := if Nat.beq a d then 1 else 2
      let qp1 := m1 * (dotNatAux (getPairRow (getDList L a) (b - a)).2 lcd 0 + R * (H * H))
      let qn1 := m1 * (H * ((getPairRow (getDList L a) (b - a)).1 + scd))
      if Nat.beq b c then
        if Nat.beq a b || Nat.beq c d then
          Nat.ble (10000 * qp1 + S2 * (784 * multinom)) (10000 * qn1 + S2 * gPos)
        else
          match getPairRow (getDList L a) (d - a) with
          | (sad, lad) =>
            Nat.ble (10000 * (qp1 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                    (10000 * (qn1 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)
      else
        match getPairRow (getDList L b) (d - b) with
        | (sbd, lbd) =>
          let m2 := if Nat.beq a b && Nat.beq c d then 1 else 2
          let qp2 := qp1 + m2 * (dotNatAux (getPairRow (getDList L a) (c - a)).2 lbd 0 + R * (H * H))
          let qn2 := qn1 + m2 * (H * ((getPairRow (getDList L a) (c - a)).1 + sbd))
          if Nat.beq a b || Nat.beq c d then
            Nat.ble (10000 * qp2 + S2 * (784 * multinom)) (10000 * qn2 + S2 * gPos)
          else
            match getPairRow (getDList L a) (d - a) with
            | (sad, lad) =>
              Nat.ble (10000 * (qp2 + 2 * (dotNatAux lad (getPairRow (getDList L b) (c - b)).2 0 + R * (H * H))) + S2 * (784 * multinom))
                      (10000 * (qn2 + 2 * (H * (sad + (getPairRow (getDList L b) (c - b)).1))) + S2 * gPos)) = true at hchk
  change 10000 * ((if a = d then 1 else 2) * signedDot L R H a b c d +
      (if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d) +
      (if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c)) ≤
    (S2 : Int) * ((gPos : Int) - 784 * (multinom : Int))
  simp only [natBeq_eq_beq] at hchk
  by_cases hbc_eq : b = c
  . have hbc_b : (b == c) = true := beq_iff_eq.mpr hbc_eq
    rw [if_pos hbc_b] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      rw [if_pos hbc_eq, if_pos h3_eq, h1]
      by_cases ead : a = d
      . rw [if_pos (beq_iff_eq.mpr ead)] at hleI; rw [if_pos ead]; push_cast at hleI ⊢; linarith
      . rw [if_neg (by rw [beq_false_of_ne ead]; decide)] at hleI; rw [if_neg ead]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_pos hbc_eq, if_neg h3_eq, if_neg hne_ad, h1, h3]
      push_cast at hleI ⊢; linarith
  . have hbc_b : (b == c) = false := beq_false_of_ne hbc_eq
    rw [if_neg (by rw [hbc_b]; decide)] at hchk
    by_cases h3_eq : a = b \/ c = d
    . have h3_b : (a == b || c == d) = true := by rcases h3_eq with h | h <;> simp [h]
      rw [if_pos h3_b] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide)] at hleI
      rw [if_neg hbc_eq, if_pos h3_eq, if_neg hne_ad, h1, h2]
      by_cases eab : a = b /\ c = d
      . have h12b : (a == b && c == d) = true := by simp [eab.1, eab.2]
        rw [if_pos h12b] at hleI; rw [if_pos eab]; push_cast at hleI ⊢; linarith
      . have h12b : (a == b && c == d) = false := by
          by_cases e1 : a = b
          . have e2 : c ≠ d := fun h => eab ⟨e1, h⟩; simp [e1, beq_false_of_ne e2]
          . simp [beq_false_of_ne e1]
        rw [if_neg (by rw [h12b]; decide)] at hleI; rw [if_neg eab]; push_cast at hleI ⊢; linarith
    . have h1' : a ≠ b := fun h => h3_eq (Or.inl h)
      have h2' : c ≠ d := fun h => h3_eq (Or.inr h)
      have h3_b : (a == b || c == d) = false := by simp [beq_false_of_ne h1', beq_false_of_ne h2']
      rw [if_neg (by rw [h3_b]; decide)] at hchk
      have hleI : ((_ : Nat) : Int) <= ((_ : Nat) : Int) := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true hchk)
      have hne_ad : a ≠ d := by omega
      have h12b : (a == b && c == d) = false := by simp [beq_false_of_ne h1']
      rw [if_neg (by rw [beq_false_of_ne hne_ad]; decide), if_neg (by rw [h12b]; decide)] at hleI
      rw [if_neg hbc_eq, if_neg h3_eq, if_neg hne_ad, if_neg (fun hc => h1' hc.1), h1, h2, h3]
      push_cast at hleI ⊢; linarith
private lemma sos105_sound_slices3 (pts p1000 a4 : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S H R : Nat) (L : List (List (Nat × List Nat)))
    (hMeta : s105Meta pts p1000 a4 shTbl wK bK u1Bks S R L = true)
    (h0 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 0 2 = true)
    (h1 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 2 3 = true)
    (h2 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 5 10 = true)
    (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (hshift : ∀ k < 12, getDNat a4 k > 0 →
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) <= purity ψ := by
  simp only [s105Meta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvalid, hlen⟩, hS_pos⟩, ha4_len⟩, ha4_le⟩, hSh⟩, hWK⟩, hBK⟩, hU1⟩, hLlen⟩, hLrows⟩
  subst hSh; subst hU1
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  have ha4_bound : ∀ k < 12, getDNat a4 k <= 4 := fun k hk => by
    have hk' : k < a4.length := by omega
    rw [getDNat_eq_getElem a4 k hk']; exact ha4_le a4[k] (List.getElem_mem hk')
  have hWK_at : ∀ k < 12, getDNat wK k = 40000 + 5 * getDNat a4 k * getDNat p1000 k := fun k hk => by
    rw [hWK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hBK_at : ∀ k < 12, getDNat bK k = 20000 - 1250 * getDNat a4 k := fun k hk => by
    rw [hBK, getDNat_eq_getElem _ k (by simp [hk]), List.getElem_map, List.getElem_range]
  have hL_ok : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum := by
    intro x0 hx0 x1 hx1 hx15
    rcases hLrows x0 (List.mem_range.mpr hx0) with ⟨hrow_len, hrow_all⟩
    have hlt_row : x1 - x0 < (getDList L x0).length := by omega
    rw [getPairRow_eq_getD, List.getD_eq_getElem _ _ hlt_row]
    exact hrow_all _ (List.getElem_mem hlt_row)
  let shTbl := mkShTbl pts
  let pos := mkPosTbl pts
  let u1Bks := mkU1BucketsNat pts pos a4
  let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 15, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hU1_le := sum_U1_reg pts a4 hvalid hlen ha4_bound ψ hsupp
  have hpur_lb :
      10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 ≤
      10000 * (purity ψ - 49 / 625) := by
    rw [hsum_p, one_pow, mul_one, purity_eq_halfShifts ψ]
    have hsum_k :
        (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
          (5000 * (4 - (getDNat a4 k : ℝ))) * extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))) ≤
        ∑ k ∈ Finset.range 12, 20000 * (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
          extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      have ha4k := ha4_bound k hk12
      have h1250 : 1250 * getDNat a4 k <= 20000 := by omega
      rw [hBK_at k hk12, hWK_at k hk12, Nat.cast_sub h1250]; push_cast
      by_cases ha0 : getDNat a4 k = 0
      . rw [ha0]; push_cast; linarith
      . have hpos : getDNat a4 k > 0 := by omega
        have hsh := hshift k hk12 hpos
        have ha_nn : (0 : ℝ) <= (getDNat a4 k : ℝ) := Nat.cast_nonneg _
        nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_k
    dsimp only [u1Bks, pos, p] at hU1_le ⊢
    linarith
  have hQ_nn := sos105_Q_nonneg_and_reg L R H p
  have hall_d : ∀ a < 15, ∀ b, a <= b -> b < 15 -> ∀ c, b <= c -> c < 15 -> ∀ d, c <= d -> d < 15 →
      let la := getDList L a; let lb := getDList L b; let lc := getDList L c
      let pab := getPairRow la (b - a); let pbc := getPairRow lb (c - b); let pac := getPairRow la (c - a)
      sos105D (getDList shTbl a) (getDList shTbl b) (getDList shTbl c) wK bK (getDList u1Bks a)
        la lb lc (S * S) H (R * (H * H)) a b c pab.1 pab.2 pbc.1 pbc.2 pac.1 pac.2 d = true := by
    intro a ha b hab hb c hbc hc d hcd hd
    have ha_ok :
        forceList (getDList u1Bks a) (fun bkA => forceList (getDList shTbl a) fun shA => forceList (getDList L a) fun la =>
          allRangeBool (Nat.sub 15 a) a fun b =>
            forceList (getDList shTbl b) fun shB => forceList (getDList L b) fun lb =>
            match getPairRow la (Nat.sub b a) with
            | (sab, lab) =>
              allRangeBool (Nat.sub 15 b) b fun c =>
                forceList (getDList shTbl c) fun shC => forceList (getDList L c) fun lc =>
                match getPairRow lb (Nat.sub c b), getPairRow la (Nat.sub c a) with
                | (sbc, lbc), (sac, lac) =>
                  allRangeBool (Nat.sub 15 c) c fun d =>
                    sos105D shA shB shC wK bK bkA la lb lc (S * S) H (R * (H * H)) a b c sab lab sbc lbc sac lac d) = true := by
      by_cases hlt2 : a < 2
      . exact (allRangeBool_iff 2 0 _).mp h0 a (Nat.zero_le _) hlt2
      . by_cases hlt5 : a < 5
        . exact (allRangeBool_iff 3 2 _).mp h1 a (by omega) hlt5
        . exact (allRangeBool_iff 10 5 _).mp h2 a (by omega) (by omega)
    simp only [forceList_eq, Nat.sub_eq] at ha_ok
    have hb_ok := (allRangeBool_iff (15 - a) a _).mp ha_ok b hab (by omega)
    have hc_ok := (allRangeBool_iff (15 - b) b _).mp hb_ok c hbc (by omega)
    exact (allRangeBool_iff (15 - c) c _).mp hc_ok d hcd (by omega)
  have hterm_le :
      10000 * (∑ t ∈ quadsSet15,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
        let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
        let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
        ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) ≤
      ((S * S : Nat) : ℝ) *
        (10000 * P4 ψ +
         (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
           (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
         (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
           (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
         784 * (∑ i ∈ Finset.range 15, p i) ^ 4) := by
    rw [Finset.sum_add_distrib, ← add_assoc, sos105_Diag_reg pts hvalid hlen bK ψ hsupp,
      sos105_Ak2_reg pts hvalid hlen wK ψ hsupp, pow4_sum_eq_quadsSet15 p,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet15_iff] at ht; dsimp only at ht; rcases ht with ⟨hab, hbc, hcd, hd15⟩
    have hd_chk := hall_d a (by omega) b hab (by omega) c hbc (by omega) d hcd hd15
    have hint := sos105D_spec shTbl wK bK u1Bks L (S * S) H R a b c d hab hbc hcd hd15 hL_ok hd_chk
    have hreal : ((_ : Int) : ℝ) <= ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 <= p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl, u1Bks, pos] at hmul ⊢
    simp only [Nat.add_eq] at hmul ⊢
    push_cast at hmul ⊢; linarith
  have hS2_pos : (0 : ℝ) < ((S * S : Nat) : ℝ) := by positivity
  have h10Q_nn : 0 <= 10000 * (∑ t ∈ quadsSet15,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let q1 : Int := (if a = d then 1 else 2) * signedDot L R H a b c d
      let q2 : Int := if b = c then 0 else (if a = b /\ c = d then 1 else 2) * signedDot L R H a c b d
      let q3 : Int := if a = b \/ c = d then 0 else 2 * signedDot L R H a d b c
      ((q1 + q2 + q3 : Int) : ℝ) * (p a * p b * p c * p d)) := by linarith
  have hG_nn : 0 <= 10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans h10Q_nn hterm_le) hS2_pos
  linarith


private def points : List Nat := [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20]
private def a4 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
private def p1000 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 165]
private def wK : List Nat := [40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 43300]
private def bK : List Nat := [20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 15000]
private def shifts : List (List Nat) := [
  [11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 7, 11, 2],
  [0, 11, 3, 4, 5, 6, 2, 8, 9, 10, 11, 7, 11, 10, 6],
  [2, 3, 11, 0, 1, 1, 0, 2, 3, 4, 5, 6, 7, 8, 7],
  [3, 4, 0, 11, 0, 1, 1, 6, 2, 3, 4, 5, 11, 7, 8],
  [4, 5, 1, 0, 11, 0, 1, 5, 6, 2, 3, 4, 10, 11, 9],
  [5, 6, 1, 1, 0, 11, 0, 4, 5, 6, 2, 3, 9, 10, 10],
  [6, 2, 0, 1, 1, 0, 11, 3, 4, 5, 6, 2, 8, 9, 11],
  [7, 8, 2, 6, 5, 4, 3, 11, 0, 1, 1, 0, 2, 3, 7],
  [8, 9, 3, 2, 6, 5, 4, 0, 11, 0, 1, 1, 6, 2, 11],
  [9, 10, 4, 3, 2, 6, 5, 1, 0, 11, 0, 1, 5, 6, 10],
  [10, 11, 5, 4, 3, 2, 6, 1, 1, 0, 11, 0, 4, 5, 9],
  [11, 7, 6, 5, 4, 3, 2, 0, 1, 1, 0, 11, 3, 4, 8],
  [7, 11, 7, 11, 10, 9, 8, 2, 6, 5, 4, 3, 11, 0, 2],
  [11, 10, 8, 7, 11, 10, 9, 3, 2, 6, 5, 4, 0, 11, 6],
  [2, 6, 7, 8, 9, 10, 11, 7, 11, 10, 9, 8, 2, 6, 11]
]
private def hits : List (List (Nat × Nat × Nat × Nat)) := [
  [(3, 11, 12, 20000), (3, 11, 12, 20000), (4, 10, 12, 20000), (4, 10, 12, 20000), (5, 9, 12, 20000), (5, 9, 12, 20000), (5, 9, 12, 20000), (5, 9, 12, 20000), (4, 10, 12, 20000), (4, 10, 12, 20000)],
  [(2, 7, 13, 20000), (2, 7, 13, 20000), (3, 11, 13, 20000), (3, 11, 13, 20000), (4, 10, 13, 20000), (4, 10, 13, 20000), (3, 11, 13, 20000), (3, 11, 13, 20000), (2, 7, 13, 20000), (2, 7, 13, 20000)],
  [],
  [(11, 14, 14, 20000), (11, 14, 14, 20000)],
  [(10, 14, 14, 20000), (10, 14, 14, 20000)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (61117407, [1223196, 1365046, 1279195, 1264903, 1168896, 850276, 1272520, 1029186, 1342817, 1390132, 1153676, 1012522, 835259, 1241866, 1194573, 1294538, 1125272, 1168295, 1352534, 1346537, 1244722, 1280725, 1322712, 1188493, 1046920, 1119887, 853153, 1031843, 1205733, 1140566, 1013451, 1185384, 1200007, 1173541, 878336, 1043031, 1124637, 1111087, 1353616, 985585, 1367803, 1119282, 1400194, 1184789, 1184361, 1289094, 1259309, 1211399, 1149761, 1194569, 1080925, 1261253]),
  (63159047, [1188462, 825678, 858383, 1505416, 976784, 1186968, 1648634, 1575071, 1486297, 1657974, 1158407, 1597242, 1054000, 1552504, 930172, 1067372, 1496390, 1129218, 1477389, 1257486, 1015075, 1086677, 704609, 1150269, 1369923, 1860422, 952573, 760998, 884225, 1250838, 1607556, 797929, 980782, 1233603, 1784901, 1628936, 1234602, 1323736, 1280622, 1236635, 1134728, 926343, 1642935, 851982, 552386, 1183201, 1175629, 833471, 1121824, 1156954, 1439808, 1365028]),
  (61661424, [1567099, 1415586, 1279324, 1192135, 882103, 1402905, 1457237, 1090808, 1009022, 1076737, 1611555, 968970, 1004293, 743405, 1671815, 535836, 1821170, 1308202, 889115, 1143335, 1214409, 1415659, 1081884, 1490594, 886039, 1333370, 1344293, 750077, 975631, 1529446, 714364, 990384, 1224826, 1177019, 1488935, 800194, 1506989, 1184466, 1002923, 1364156, 663983, 1069171, 1107724, 1337439, 1411786, 1325740, 1365564, 975220, 1303806, 1897293, 727054, 930334]),
  (63113713, [1238588, 944218, 1154826, 1011667, 1377946, 1165507, 867068, 1084967, 951897, 925036, 805948, 1652923, 1194267, 1272856, 1121254, 842782, 1118747, 1632874, 1419299, 779596, 836343, 1124021, 1743287, 1021950, 1236928, 1355610, 813325, 997172, 1944950, 1280471, 1396311, 1401956, 1556703, 1246500, 1679457, 939791, 1598398, 952315, 744548, 820113, 828424, 1550438, 1476353, 1556612, 1436528, 1540229, 1779160, 1192282, 1106411, 878170, 1166983, 1349708]),
  (58294257, [1284392, 1088122, 1277203, 1067739, 1427771, 1647095, 1543862, 1339423, 997869, 926184, 1443214, 1246683, 1065399, 638500, 1271858, 1401107, 892940, 1217175, 1098527, 1196360, 1017676, 730172, 990002, 1001954, 992176, 1045835, 1410779, 1382562, 1232635, 1409429, 1247085, 722966, 1014983, 978713, 1075529, 855724, 261644, 670516, 962195, 993984, 952971, 1400193, 1704945, 849910, 1297034, 540816, 1246786, 1149517, 957821, 1038004, 1031940, 2056338]),
  (61026369, [1341089, 900562, 1568023, 1084949, 762599, 1380281, 1044850, 1294678, 847968, 839853, 1376092, 894820, 1174745, 1141948, 761079, 837050, 1336591, 1007251, 1070984, 1015872, 1660423, 1214994, 1176582, 1441246, 1126766, 1010102, 1410503, 1166897, 1282521, 1548449, 1236376, 1796006, 1603195, 1160803, 970528, 672606, 938645, 1711347, 1334867, 1139628, 1132201, 598077, 1241245, 1453333, 588479, 1369599, 1008719, 1256530, 785337, 785348, 1999272, 1524461]),
  (61443622, [1508514, 1193548, 1401616, 1312694, 1366804, 1215063, 1096766, 1131911, 1290919, 1734619, 1298004, 831251, 1404593, 725986, 1088321, 672134, 1426085, 1457853, 1221651, 1379169, 1199314, 915203, 1422617, 1130621, 1952033, 1190509, 1291297, 1546079, 1132700, 584164, 1279503, 852020, 826558, 1068157, 788255, 1281692, 1280082, 792149, 844479, 866578, 1037569, 1323763, 700226, 1884866, 875680, 1146663, 918731, 1155352, 1720210, 936562, 1426694, 1315795]),
  (56107526, [839585, 995022, 1024684, 1133635, 798022, 894211, 1472579, 1055211, 1344448, 1109583, 1208115, 924996, 1197881, 938070, 427094, 900176, 400044, 1208968, 947657, 1222067, 1226266, 1357976, 1212431, 791245, 1388491, 666174, 1547276, 747347, 982189, 837243, 1031544, 1177447, 1163558, 1378619, 1210526, 1191880, 1182638, 1383507, 1033150, 1340340, 824738, 1290260, 875786, 275288, 1466910, 1271558, 1549915, 1507252, 1340194, 1002800, 1181240, 629690]),
  (61697071, [918908, 1576095, 891762, 1228888, 1559721, 1035247, 583802, 1293693, 1049950, 1030706, 940223, 1233727, 1492737, 1086969, 1841602, 1261528, 1200919, 1626773, 1366298, 1764135, 1354968, 1350114, 1441871, 1159700, 732898, 882906, 991947, 1400294, 869088, 1339126, 1606312, 1433011, 761180, 842579, 1081375, 1558001, 1071360, 1488533, 775403, 1385206, 795159, 992560, 1263790, 709587, 792512, 1290532, 1015533, 1464880, 1217244, 1356885, 1441546, 847288]),
  (60992164, [1182109, 1427906, 1656182, 1079229, 988013, 592971, 1060386, 956807, 1438782, 1047746, 969857, 1254759, 1733128, 1341842, 1631833, 1055942, 716858, 504059, 1039444, 1249116, 1124468, 1036043, 738380, 1297962, 1292458, 1475510, 1331287, 1678586, 1126537, 1140059, 1233295, 1242306, 1156423, 1385600, 1662950, 1291341, 1174696, 1790432, 1395133, 326304, 1151627, 1354346, 1231676, 1359344, 1212319, 657664, 919663, 1492449, 957909, 1238251, 854473, 735704]),
  (56497437, [510526, 1131371, 850617, 1359717, 1436637, 957013, 1130305, 959565, 1375892, 892853, 1040293, 1225156, 716541, 1261202, 898842, 1371663, 1623008, 1057608, 535505, 1285718, 540920, 684592, 1189149, 1486769, 852299, 929459, 1461292, 1266960, 1526067, 961319, 994880, 1099492, 1167349, 927100, 1297311, 1073793, 1051784, 1334029, 912964, 1300041, 1720046, 1336344, 939457, 1282654, 1214945, 1229030, 437620, 927493, 840353, 1080570, 1153805, 657519]),
  (61484931, [1018908, 850337, 1706371, 1088664, 1523074, 1708896, 921875, 564706, 1139720, 1335237, 1525713, 1315318, 933263, 1322056, 1393103, 1498548, 1071199, 1211053, 1609644, 350146, 1585492, 1294240, 552892, 1138133, 923878, 885846, 1068051, 1475391, 1012769, 1081977, 1485172, 1035608, 1020520, 1218491, 1175143, 1502506, 1281254, 1262099, 1042350, 1324462, 1575755, 876808, 872188, 985178, 1744401, 1540586, 1242259, 936997, 1364983, 936803, 965716, 989152]),
  (56923511, [628541, 1359404, 685470, 816381, 911135, 1210787, 1758545, 973728, 1042549, 1323130, 1367854, 986729, 1524537, 1091053, 299620, 1178300, 223998, 1262206, 512823, 1212017, 1381375, 1358396, 1350945, 1123749, 1469479, 1168277, 1002623, 927840, 1068885, 777041, 1051260, 1273497, 1224045, 1052217, 1172475, 1071442, 1525964, 1253460, 1143339, 1257032, 1014672, 998996, 776122, 460126, 1348892, 972422, 1655522, 1295561, 1248674, 979678, 1218308, 932390]),
  (59833231, [963914, 914754, 1431558, 1000274, 1543418, 1672772, 809199, 641382, 930101, 1298586, 1672878, 1295373, 859944, 1323473, 1344754, 1216148, 1075372, 1154269, 1492468, 387523, 1704439, 1172052, 384917, 831695, 1140811, 984338, 939148, 1525665, 1086385, 1034674, 1417997, 1061738, 1221671, 844218, 1029304, 1714896, 1519584, 1104283, 1468165, 1457834, 1585488, 852995, 1021492, 1048052, 1310809, 1407388, 1154262, 987981, 1168736, 913010, 664324, 1046720]),
  (62839927, [1487503, 1629337, 1144328, 1088570, 1115146, 1209937, 1279963, 1257735, 958991, 1026764, 1370291, 1257000, 1182706, 902190, 1504187, 571743, 1470135, 1370111, 1040560, 1077644, 1317319, 1240904, 1241220, 1288375, 973326, 1819860, 1701135, 668835, 718715, 1853885, 309466, 1240564, 1286790, 1301315, 1138446, 1156975, 1350537, 1291045, 961356, 1561452, 1292998, 1126331, 960011, 1321213, 1340821, 1352571, 1198462, 751752, 1613183, 1939173, 379424, 1197627])
]
private def row1 : MatrixRow := [
  (60947471, [1351789, 1378703, 1274565, 1168059, 1253812, 767895, 1252147, 980167, 1182372, 1381137, 1059404, 1408893, 946804, 1076722, 1143663, 1267884, 1249718, 997108, 1315274, 1150494, 1061823, 1231825, 1266533, 1157514, 1121684, 1127875, 1038227, 1150430, 1133818, 1301514, 1139069, 1103875, 1159289, 1141593, 747822, 1026657, 1168805, 1108288, 1496899, 1100236, 1208008, 1280434, 1189329, 1082609, 1095105, 1353641, 1226621, 1283430, 1177827, 1232168, 1180975, 1246938]),
  (62398606, [1166280, 878054, 1143959, 918758, 1453894, 1302320, 704175, 1052444, 916360, 998122, 899210, 1645607, 1195919, 1316235, 1178654, 857569, 1167071, 1487842, 1449641, 1011623, 712470, 1152947, 1682080, 1032662, 1064714, 1356196, 1048560, 918605, 1872653, 1137805, 1044633, 1470059, 1575932, 1264131, 1684284, 1089411, 1567973, 985059, 885192, 586399, 655309, 1393682, 1481481, 1377978, 1443236, 1666844, 1758124, 1167509, 1217859, 693548, 1295298, 1372236]),
  (57967677, [1327006, 1048699, 1350626, 1408158, 1382438, 1768011, 1098618, 1218748, 1029673, 935288, 1259390, 1161917, 1242212, 719697, 1160493, 1424685, 814556, 1528833, 947043, 1107937, 839070, 706055, 824458, 1235963, 1190084, 1048260, 1368565, 1321558, 1103449, 1140147, 1009555, 838223, 1017524, 1047344, 1010460, 581739, 341270, 778625, 1105063, 995358, 879767, 1284022, 1842178, 701113, 1302871, 622584, 1175968, 1135270, 1280248, 1178709, 1036269, 2091880]),
  (63080812, [1236760, 1187602, 1562920, 1066503, 872921, 1487761, 1238835, 1341708, 871030, 790023, 1296708, 1037089, 1373162, 1138611, 677238, 843593, 1326043, 1267908, 1086369, 870114, 1468080, 1390295, 1166097, 1518082, 1265387, 1027006, 1296437, 1242159, 1324993, 1526630, 1362585, 1660710, 1594043, 1112830, 853956, 702330, 770038, 1962700, 1421922, 1526735, 1172109, 776277, 1263636, 1663548, 692504, 1287355, 1259844, 1322435, 722752, 916965, 1926740, 1310734]),
  (63726486, [1393538, 1144650, 1210765, 1122401, 1249923, 1407392, 1333181, 1281216, 1356086, 1604867, 1261130, 964991, 1380527, 667450, 971346, 918096, 1365000, 1407530, 1280985, 1718636, 1462323, 920601, 1337707, 1304413, 1941316, 1199612, 1308556, 1578859, 1492756, 792442, 1166443, 761040, 650915, 1180948, 859063, 1340299, 1318130, 1091065, 1074771, 1079351, 1193963, 1369924, 734171, 2016158, 1033459, 1255773, 988657, 1249256, 1808477, 623030, 1291757, 1261541]),
  (61712281, [1498427, 1380197, 1096514, 1102462, 599966, 1429189, 1495963, 1007038, 936062, 1100260, 1696578, 1235419, 951221, 645811, 1725231, 596663, 1556713, 1055334, 1114496, 1401686, 1321380, 1369270, 1062808, 1588602, 744382, 1372805, 1500166, 841703, 885317, 1397138, 533293, 977249, 1327410, 1133054, 1514945, 965108, 1318240, 1240345, 925575, 1207581, 861794, 1065440, 1123751, 1496238, 1533677, 1422504, 1095078, 1236656, 1399834, 1777187, 722017, 1126504]),
  (62562613, [852653, 1610109, 752889, 1628619, 1446923, 983681, 721587, 1332193, 1289519, 1298124, 792195, 1137740, 1686019, 868033, 2026804, 1357163, 1249679, 1792752, 1154822, 1389334, 1441613, 1320733, 1757157, 994911, 698428, 1088407, 980822, 1415815, 872528, 1305727, 1584431, 1433488, 893368, 821894, 1229166, 1466865, 993334, 1485819, 870643, 1257714, 1111106, 861430, 1226121, 742081, 1143084, 1520821, 773197, 1260217, 1164816, 1256598, 1244980, 974461]),
  (60298709, [1290244, 1001674, 1475069, 1417075, 835039, 500429, 849983, 932453, 1370477, 918917, 984647, 1162150, 1648850, 1153513, 1619794, 1112995, 620445, 601727, 1170796, 1172746, 1364103, 1174548, 778230, 1005649, 1561140, 1477655, 1370532, 1549499, 1360270, 1329694, 1089337, 1404616, 1160940, 1459396, 1605576, 1171233, 1264396, 1532787, 1154285, 702058, 1282121, 1587101, 1353709, 1270683, 990031, 802266, 717796, 1475582, 950225, 1112578, 703878, 697772]),
  (53833919, [608233, 1147615, 907311, 1070537, 1487123, 1128223, 1008760, 1196306, 1069999, 809281, 634634, 1129152, 574626, 1342100, 839845, 1163603, 1563055, 859793, 725652, 1440304, 694231, 689107, 806527, 1289060, 703257, 892385, 1161081, 1073092, 1222481, 1128531, 883510, 1269806, 877976, 871735, 1244938, 1034416, 972845, 1110885, 708261, 1519335, 1702566, 1504674, 872743, 1397579, 940976, 1091487, 674732, 1033185, 1003979, 1004823, 1146253, 601311]),
  (60832461, [1020401, 1117975, 1643347, 915340, 1559003, 1815571, 1059179, 739204, 1138491, 1315618, 1473491, 1163796, 771850, 1456079, 1404438, 1133390, 1073067, 1281354, 1441560, 495309, 1655178, 1204594, 362649, 870810, 1013943, 835978, 938855, 1487442, 1057646, 986651, 1398190, 1162573, 1166677, 1229067, 918445, 1770778, 1472050, 1362626, 1268638, 1076713, 1715537, 956408, 957715, 980316, 1531212, 1275751, 1172591, 936382, 1123912, 928069, 839320, 1157282]),
  (56301920, [766330, 1184984, 1056273, 1109011, 574986, 932912, 1539682, 793013, 1342687, 1230342, 1311391, 1082075, 1191107, 1153345, 554648, 878473, 417977, 1263457, 847308, 1240052, 1150830, 895565, 1552128, 853310, 1401772, 591082, 1372277, 991194, 1023183, 935950, 1010928, 1064050, 1324681, 1141290, 1186393, 1479174, 1180808, 1299946, 1025507, 1225698, 963933, 900925, 964984, 370841, 1417837, 1130668, 1584035, 1233786, 1241150, 1352714, 1360733, 604495]),
  (61855697, [1156348, 869105, 1603485, 866848, 1651713, 1745844, 708350, 525519, 1188699, 1438730, 1550044, 1119004, 920962, 1332850, 1331462, 1543112, 1023833, 1227415, 1470106, 465218, 1529968, 1232394, 307399, 1201696, 1096709, 1106644, 941202, 1174924, 1100848, 912935, 1647216, 1159640, 1126855, 1072298, 1046730, 1729769, 1378360, 1413517, 1149836, 1505106, 1482817, 1003164, 841773, 997974, 1473362, 1457676, 1408325, 1154341, 1254478, 1223984, 794088, 1191022]),
  (54779246, [675316, 1086756, 816350, 1137378, 1597801, 1230877, 1372709, 1117306, 980296, 897686, 832378, 1253287, 759486, 1021120, 835041, 1678829, 1276459, 797181, 172780, 1114884, 927853, 952011, 1089318, 1547286, 998334, 997743, 883999, 1000870, 1291294, 1230492, 947555, 1300669, 1171652, 602496, 1503604, 976026, 1438948, 994426, 973329, 1240360, 1364067, 1547517, 607707, 1415553, 844647, 1087176, 602373, 586725, 769977, 1167712, 1190598, 873009]),
  (62787254, [1352483, 883327, 1134345, 899956, 1686047, 920750, 1411882, 1294295, 1375406, 1475882, 1496267, 915386, 1316431, 1184756, 1112371, 1101914, 1359693, 1323747, 1577651, 1477425, 1255155, 856316, 1713613, 1172067, 1983988, 1180399, 1332625, 1494911, 1087153, 597859, 1277541, 1252383, 591954, 1228627, 961060, 961233, 1260487, 1140738, 864102, 1034599, 1142546, 950296, 482026, 1973343, 1052758, 867120, 1059322, 1161179, 2018698, 1013002, 1191441, 1328699])
]
private def row2 : MatrixRow := [
  (61609196, [1320440, 1141897, 1303184, 1197347, 1174511, 893836, 1186041, 937090, 1308769, 1292293, 1235514, 1036306, 1039198, 1174663, 1027544, 1355408, 1178143, 1127191, 1438327, 1284434, 1197196, 1511449, 1411238, 1374153, 1040656, 1227603, 938311, 1205625, 1275056, 1099305, 1017559, 1098353, 1201631, 1072439, 968819, 973211, 1065585, 1107220, 1397697, 1126516, 1319640, 1426228, 1172880, 1050174, 1209942, 1240497, 1217068, 1264918, 1131693, 1276547, 1218447, 1119404]),
  (64295119, [1265660, 1003534, 1021612, 1272313, 1117225, 1502760, 1334130, 1653040, 1103393, 1368709, 1330770, 1628339, 1381699, 1551331, 783170, 983098, 1385078, 1486574, 1500975, 1669585, 775203, 1471539, 793693, 1357167, 1433818, 1685828, 831481, 736549, 930935, 1393966, 1557725, 814401, 1385907, 1268366, 1778423, 1573414, 1150633, 1154238, 1447864, 1263062, 1522958, 1269986, 1283181, 751592, 693612, 918089, 838216, 930055, 1262683, 1177156, 1513971, 986413]),
  (64552081, [1510341, 1386991, 1084577, 1385058, 974707, 1342136, 949578, 1673279, 1289706, 1128070, 1151918, 1039839, 1097533, 1755675, 1227974, 1552945, 980617, 831189, 1032899, 1437416, 1172137, 1428803, 956397, 1097078, 1012954, 1025301, 1347280, 1594460, 879108, 1113416, 1304607, 1282323, 1680584, 1014858, 1211565, 1515873, 1580698, 396160, 1177350, 1496341, 985572, 1075465, 621501, 1659089, 1774574, 917862, 1372673, 1584482, 948936, 1405230, 1504346, 1582610]),
  (62869770, [1134007, 1269862, 796436, 1432601, 804474, 1407532, 843248, 1473735, 1311928, 994432, 1256001, 1147328, 1286331, 1655000, 908958, 1631639, 1058261, 664310, 1095066, 1258121, 959684, 1360402, 1164467, 945690, 1235510, 1140719, 1415781, 1577812, 1066988, 1186511, 1312453, 1067822, 1665285, 1107499, 931812, 1504751, 1513997, 468310, 1129088, 1518950, 902760, 1017005, 643988, 1602792, 1659125, 1303762, 1104188, 1495876, 842617, 1765378, 1302996, 1526482]),
  (64597082, [1138403, 728818, 900378, 1427236, 884929, 1336579, 1357552, 1460430, 1164972, 1731650, 1391379, 1544078, 1300825, 1683422, 1130375, 1228960, 1395410, 1407114, 1345782, 1317285, 949809, 1372862, 1041351, 1160196, 1499412, 1590122, 969498, 822532, 717937, 1439947, 1625442, 617342, 1256811, 1297867, 1958315, 1365233, 1277662, 1215480, 1311223, 1111981, 1651862, 1301156, 1377867, 646384, 869341, 1220875, 723478, 946375, 1277581, 1251420, 1533747, 1320397]),
  (61969077, [1488092, 1466138, 1199666, 1376275, 1340741, 1365388, 1677973, 1157101, 763491, 974332, 1684570, 1214493, 1117724, 637079, 1282327, 919738, 1512647, 1014400, 721009, 1071493, 1501469, 1407574, 1350038, 1414754, 896369, 1627195, 1202760, 627082, 903892, 1593626, 438045, 1183828, 1094318, 1249927, 1397939, 1072517, 1623480, 1288668, 840905, 1342913, 790507, 1316771, 1006274, 1485942, 1421946, 1265601, 953497, 875131, 1203127, 1791901, 700911, 1115493]),
  (63631769, [925252, 1252321, 1096053, 1357223, 1387340, 1130261, 1151871, 1136956, 888945, 692334, 1120617, 1610431, 1492855, 1646020, 1067194, 882895, 1416389, 1462250, 1514828, 808966, 774559, 1112366, 1643743, 1026979, 988202, 1303056, 1156692, 1176485, 1678178, 990423, 1024867, 1432180, 1371234, 1295277, 1558669, 1136833, 1530932, 913841, 925437, 658808, 948859, 1547427, 1646916, 1402025, 1390956, 1609389, 1841397, 1121757, 1266845, 611135, 1279730, 1225571]),
  (59323566, [1321281, 975553, 1348850, 1335132, 1327208, 1384338, 1506082, 1381957, 1301533, 759457, 1260538, 1363650, 939337, 643403, 1150140, 1248790, 1013512, 1206287, 1112626, 1231110, 963155, 875226, 876178, 1154713, 1081643, 794301, 1229132, 1485635, 1361529, 1445509, 1307925, 1089411, 1231360, 1099466, 844527, 1023299, 530651, 930221, 1002588, 971752, 817380, 1383161, 1831213, 604037, 1371662, 402342, 1056289, 1014522, 1530882, 1131394, 1034908, 2036771]),
  (61676216, [1369784, 864806, 1401259, 1310764, 566898, 1172510, 1016326, 1487415, 1093458, 789049, 931810, 1198044, 1241857, 913340, 973861, 1017993, 1293201, 1281955, 1148437, 926471, 1505595, 1098830, 1253218, 1529205, 1313283, 999745, 1318970, 1157273, 1104372, 1582518, 1291954, 1580625, 1507157, 1311849, 642071, 860944, 1073249, 1927517, 1223003, 1220061, 1568868, 668104, 1269127, 1403277, 677960, 1354840, 1426434, 1029030, 523535, 906588, 1760095, 1587681]),
  (63919105, [1399175, 1329311, 1207105, 1178168, 1425694, 1313334, 1218267, 1289176, 1324881, 1870715, 1039357, 949886, 1395073, 984135, 1056125, 797861, 1303161, 1446373, 1126719, 1196302, 1393011, 995568, 1539283, 1322410, 2036600, 991514, 1307822, 1341161, 1195028, 543675, 1441270, 1086781, 425124, 1576207, 854076, 1166221, 1141686, 1097854, 883212, 1035826, 1201928, 1503105, 870043, 1950351, 1201674, 1178058, 905493, 1211477, 1682521, 1247000, 1344153, 1398155]),
  (56653148, [965916, 1309738, 918736, 666782, 1038840, 589113, 1446210, 1266975, 1303747, 1442062, 1149892, 897325, 1490400, 1198782, 574512, 911290, 277646, 1421481, 747389, 1075675, 1448186, 1068463, 1266868, 810330, 1350168, 893222, 1796280, 670939, 867093, 974666, 776392, 1151155, 1416847, 1180232, 1028449, 1323569, 1384929, 975128, 1063645, 1247569, 1329399, 919366, 1251541, 347418, 1197242, 1215872, 1522350, 1156414, 1333639, 1067683, 1089639, 835944]),
  (62170882, [882167, 1625597, 865581, 1620533, 1487603, 1002530, 843670, 1292348, 1310480, 1160342, 811614, 1018668, 1702176, 845486, 2063572, 1472104, 1303299, 1455222, 1465514, 1404044, 1298406, 1256856, 1811479, 1128143, 697898, 909099, 972753, 1354780, 834671, 1242319, 1646652, 1533968, 957966, 939276, 1245624, 1408603, 957432, 1492932, 861994, 1204548, 910637, 670326, 1149671, 649395, 1152315, 1460531, 855565, 1151069, 1380627, 1236132, 1293886, 872779]),
  (54313554, [595871, 1265045, 1060807, 645898, 561085, 860587, 1419935, 1162366, 1149568, 1702346, 1147721, 710574, 1161702, 1253338, 528455, 613424, 628968, 1433921, 685041, 1121449, 1375721, 1114618, 1347662, 599014, 1026575, 739367, 1291036, 913710, 1008552, 924142, 1040956, 793430, 1204965, 1227409, 1220804, 1621954, 920687, 1224405, 1305387, 1220038, 773377, 1035309, 1033562, 582379, 1150995, 986481, 1741252, 1253479, 1111607, 1050360, 963172, 803048])
]
private def row3 : MatrixRow := [
  (62243694, [1370767, 1295356, 1443206, 1152352, 1219050, 1129127, 1314382, 1154797, 1383995, 1235252, 1088350, 1038289, 940125, 1386870, 1176680, 1271414, 1186050, 1108524, 1434612, 1316115, 1238987, 1296097, 1365921, 1114600, 850715, 1300693, 1031442, 1261444, 1186131, 1021349, 974064, 1200997, 1229761, 936003, 996925, 1026070, 1195212, 1091144, 1405320, 1167168, 1353331, 1417815, 1237266, 1073546, 1178512, 1104640, 1314097, 1232176, 1198770, 1201371, 1268144, 1128670]),
  (64539891, [1144646, 627572, 982566, 1423086, 976527, 1493255, 1739105, 1209327, 1433091, 1339426, 1303102, 1458996, 1275867, 1661843, 1028736, 1052383, 1245449, 1384162, 1450933, 1453759, 684843, 1271197, 1307843, 1235955, 1500640, 1609849, 1049520, 840579, 812067, 1315916, 1688620, 702864, 1409517, 1179296, 1647975, 1386147, 1585835, 1243318, 1577216, 1356401, 1350542, 947011, 1526963, 924039, 981363, 972532, 344938, 887047, 1371779, 1373959, 1486746, 1283543]),
  (63997434, [1116914, 1193609, 728860, 1337767, 925619, 1267862, 770628, 1583169, 1173368, 1136519, 981367, 1062064, 1367784, 1434809, 990036, 1719832, 1280935, 931581, 942719, 1167568, 1259141, 1559905, 1074945, 1015814, 1084587, 1302802, 1427304, 1758448, 974817, 1021583, 1115281, 923970, 1843755, 1531989, 1255819, 1449609, 1303604, 514310, 1286804, 1482294, 1163349, 1030163, 608509, 1516515, 1766111, 1349413, 1208535, 1583137, 994900, 1542466, 1185254, 1749291]),
  (62559028, [1322469, 959788, 717421, 1486795, 981101, 1252231, 588122, 1697892, 966595, 1041014, 1193629, 694684, 1282990, 1575796, 1080157, 1636933, 1202315, 608658, 1071319, 1303081, 1035351, 1643620, 954954, 1207849, 1287020, 976082, 1353748, 1548596, 1118537, 1023972, 1243020, 1298318, 1665523, 1446932, 1188814, 1527093, 1329965, 484811, 1153625, 1422426, 953927, 1309240, 683248, 1274738, 1456189, 1199625, 1409547, 1543203, 823485, 1669813, 1162195, 1500572]),
  (63470309, [1423340, 1365790, 924592, 1377279, 1316877, 1151568, 1579616, 1180020, 925772, 1446544, 1365689, 915564, 1560758, 1014507, 1045446, 1174421, 1559841, 1477224, 1518086, 1468717, 1487066, 752076, 1353912, 1207703, 1809397, 1021879, 1429188, 1382987, 1140820, 692135, 1270068, 931634, 962129, 1337369, 740503, 1276168, 1096080, 1023415, 1055512, 747397, 1194675, 1474953, 804244, 1932974, 967117, 1265555, 1216654, 1120764, 2017419, 757504, 1194721, 1014640]),
  (63142115, [1482377, 1643499, 1292567, 1275779, 875071, 1258792, 1619000, 1269560, 997235, 1081037, 1506012, 1282147, 907035, 685319, 1756465, 621582, 1703949, 1050830, 927284, 1124597, 1182359, 1567194, 1060296, 1340294, 776765, 1062141, 1496830, 969595, 1095656, 1531924, 701277, 1111658, 1211814, 1641486, 1215042, 982668, 1760544, 1307043, 960074, 1489070, 845856, 1151302, 1357006, 1141137, 1421411, 1235832, 1166879, 886347, 1625110, 1619943, 738327, 1129098]),
  (61985412, [888526, 850007, 1298569, 1083388, 1059770, 1076682, 949792, 1139581, 1267493, 872984, 667518, 1640056, 1274160, 1279254, 1045693, 1060175, 1418176, 1413333, 1425268, 956849, 724884, 977929, 1733648, 802224, 1102054, 1326134, 656153, 949057, 1638094, 1199515, 1266812, 1313848, 1321283, 1522558, 1294411, 1283944, 1570804, 1325104, 588657, 919116, 829357, 1393966, 1729852, 1612952, 1656541, 1453200, 1800853, 983925, 949870, 817650, 1215324, 1358419]),
  (60789562, [1024286, 1262262, 1300195, 1309987, 1578810, 1603966, 1348494, 1459651, 1274302, 1236009, 1214424, 1237470, 1183483, 1037506, 1078235, 1377239, 718669, 1307988, 1252773, 1153200, 1076968, 881957, 1030252, 1170593, 1213305, 981019, 1442570, 992304, 1208143, 1499818, 1243140, 1215051, 680123, 1348332, 1062743, 970995, 0, 878981, 1021476, 1153481, 1045901, 1489217, 1812150, 1030096, 1474583, 643901, 1162591, 1122323, 909164, 1262232, 851706, 1955498]),
  (61122223, [1140008, 1281580, 1247023, 983656, 900853, 1484468, 1316549, 1270579, 772677, 1094187, 1372095, 1081478, 1415697, 857739, 444116, 1495071, 1145213, 1012448, 853252, 835969, 1819275, 1485868, 1326423, 1767499, 1235758, 1194243, 1144106, 1187545, 1070469, 1494537, 1215511, 1855032, 1254640, 875269, 1066207, 666564, 1301782, 1836819, 1305008, 997294, 1206868, 951524, 1071650, 1385225, 470366, 1178461, 1129177, 957262, 652862, 872836, 1674537, 1466948]),
  (61850097, [861712, 877542, 1540336, 928411, 1548142, 1463055, 858903, 726434, 1152863, 1249100, 1664987, 1179821, 1057007, 1325113, 1447903, 1172761, 1174864, 1314278, 1476058, 321451, 1594319, 1130383, 537995, 1167127, 1141971, 939957, 931294, 1416263, 1210827, 1161638, 1618425, 1278475, 1347265, 954767, 915634, 1778933, 1234132, 1247245, 1307391, 1485918, 1658558, 952747, 1126399, 1016871, 1509982, 1399771, 1332099, 695110, 1462499, 1191021, 713828, 1050512]),
  (57016812, [1010364, 1446001, 1069172, 856961, 576609, 868578, 1466909, 1011188, 1358830, 1378894, 1213947, 1015755, 1403075, 1146340, 672040, 949330, 390080, 1439141, 673877, 1095709, 1107834, 941218, 1465038, 985064, 1397786, 581502, 1234471, 893153, 1341740, 863707, 944639, 982863, 1042205, 1292673, 1251940, 1386445, 1210640, 1278018, 1053080, 1329088, 1252303, 877697, 960305, 217248, 1393430, 1101190, 1849852, 1101785, 1177927, 1401062, 1360082, 698027]),
  (60626524, [1349358, 1424366, 846092, 1277888, 1539010, 1200028, 791211, 1425218, 1283533, 1001210, 928159, 1232965, 1562649, 983383, 2320022, 1489308, 966640, 1592709, 1073546, 1441762, 1305104, 1446526, 1622705, 996141, 834764, 826556, 918474, 1036683, 1037485, 1280403, 1369340, 1257274, 663035, 645340, 1132690, 1603393, 1156554, 1244172, 1174485, 1075935, 663840, 694251, 1133134, 836130, 758902, 1603575, 756259, 1610424, 933114, 1062395, 1343413, 874971])
]
private def row4 : MatrixRow := [
  (62539157, [1323812, 1124844, 1239245, 1146150, 1214873, 942406, 1089348, 1089311, 1304842, 1489561, 1015827, 1136213, 1097295, 1267080, 1145781, 1339293, 1214936, 1268750, 1235439, 1119297, 1325026, 1310238, 1510821, 1093054, 1029191, 1318316, 1101577, 1315135, 1123176, 1253590, 1026251, 1059694, 1237551, 1228825, 1003396, 920938, 1101023, 1154181, 1463850, 1235759, 1506625, 1397822, 1212171, 1031229, 1145075, 1316576, 1274304, 1256413, 1128896, 1248741, 1100846, 1304564]),
  (63898149, [1013458, 514464, 958788, 1573041, 1103904, 1297900, 1480493, 1742899, 1245264, 1520044, 1473928, 1429741, 1281675, 1526643, 1131668, 1033643, 1236271, 1084397, 1543871, 1385186, 887811, 1517493, 1006538, 1381241, 1548025, 1566431, 784567, 557137, 945667, 1309714, 1649923, 827350, 1229903, 1436101, 1864904, 1245386, 1113908, 1229340, 1361701, 1295430, 1427753, 1305450, 1138957, 687761, 909854, 906648, 902790, 988708, 1263010, 1217803, 1626815, 1186752]),
  (64024449, [1256878, 1347620, 857037, 1546535, 1049870, 1602872, 755354, 1510329, 891105, 1026141, 1075442, 1051805, 1401924, 1548289, 927753, 1564469, 1176070, 646537, 1053231, 1712572, 991244, 1518572, 877127, 980128, 979100, 1130671, 1288920, 1576562, 1242320, 1059566, 1163125, 1171121, 1718862, 1383481, 950032, 1738564, 1319163, 534510, 1289283, 1710438, 1059807, 1263732, 772745, 1479804, 1427980, 1166228, 1459874, 1609513, 988233, 1444203, 1368651, 1359057]),
  (62730909, [1205339, 1334138, 1507911, 1079661, 731303, 1220951, 1457767, 1478662, 1211670, 947478, 1113587, 1218316, 1074018, 1257940, 947217, 1166288, 1332257, 1213773, 1220685, 825253, 1504167, 1537616, 1117112, 1358285, 1222851, 751434, 1520264, 1439403, 1416543, 1761849, 1320533, 1773873, 1506737, 1296172, 710531, 900620, 1062686, 1771469, 1258556, 949721, 885213, 699162, 1152763, 1313314, 479497, 1278067, 1052500, 936506, 914234, 965066, 1880703, 1449248]),
  (61846496, [1477122, 962719, 1087427, 953441, 899173, 992485, 1113589, 1198395, 1309182, 1400928, 1246341, 1002873, 1271768, 680509, 1071368, 1205517, 1592345, 1496923, 1282769, 1710789, 1287551, 730425, 1280455, 1209511, 1754741, 1096083, 1214270, 1429919, 1192302, 660929, 1351505, 844935, 682499, 1510177, 551034, 1492236, 1403948, 1247985, 963270, 951628, 1199655, 1351559, 936338, 1984547, 1029879, 1053329, 1213719, 933209, 1776763, 894166, 1304754, 1357512]),
  (63440127, [1551450, 1578827, 1276276, 1301788, 1107311, 1272673, 1399589, 1197053, 965388, 1352082, 1585801, 1079218, 1072910, 1070565, 1657111, 564901, 1548035, 1314298, 781334, 1085591, 1468709, 1431338, 1218492, 1611534, 865859, 1342086, 1377623, 448692, 978526, 1501453, 746782, 1273456, 921673, 1617235, 1329562, 1054071, 1190724, 1155671, 904088, 1397428, 947679, 1248798, 1316765, 1608845, 1593670, 1213401, 1092881, 980455, 1107962, 1899115, 721423, 1111930]),
  (61307023, [762942, 1167527, 1136333, 865868, 1523572, 1434574, 1185853, 1001153, 801160, 993250, 1050222, 1729329, 1464468, 1224045, 854976, 1067268, 1063917, 1148229, 1042114, 982753, 993014, 1319336, 1765883, 1207656, 1143146, 1475136, 480402, 882772, 1763060, 1104312, 1067535, 1602540, 1182473, 968277, 1649264, 942527, 1910692, 1046595, 957715, 542141, 764945, 1600132, 1276554, 1368052, 1383779, 1276600, 1700692, 1006874, 1142368, 835831, 1024789, 1422378]),
  (58887203, [1271580, 1155653, 1069209, 1399478, 1375555, 1511551, 1567335, 1338631, 934523, 582045, 1115227, 1360204, 1359883, 1071882, 1120628, 1416945, 1078319, 1387179, 1310079, 1006342, 1112380, 864820, 854293, 1124221, 1071504, 982712, 1589665, 1308753, 936167, 1066546, 1278384, 1075422, 947472, 1020912, 1029840, 831014, 190498, 759939, 1071863, 949022, 1046039, 1565753, 1877078, 792623, 1154856, 602479, 1354807, 1259504, 1204053, 1073121, 766228, 1692987]),
  (56479858, [566656, 1357709, 757953, 1269925, 1416821, 787059, 1131500, 1233236, 1347961, 935239, 981487, 1187221, 743357, 1209230, 1206442, 1538392, 1556664, 1100428, 567165, 1117586, 540296, 672616, 931283, 1491845, 997055, 931436, 1332247, 1168473, 1863057, 1064648, 860598, 1030705, 1205247, 885288, 1287132, 926374, 1049226, 1317344, 950875, 1289459, 1899531, 1247681, 685497, 1197205, 1082644, 1163625, 661234, 735254, 932177, 1061612, 1204608, 801555]),
  (61196074, [1338149, 762469, 1600017, 788168, 1668561, 1652039, 1026130, 700298, 1037079, 1150153, 1675562, 1087330, 1131432, 1317313, 1436520, 1331043, 1042446, 1380668, 1557397, 380825, 1318751, 1281987, 433286, 1202377, 1153040, 878301, 861266, 1380514, 1150082, 825649, 1512947, 1211447, 1192909, 1158049, 941218, 1805388, 1244666, 1477264, 1310935, 1256861, 1663275, 1037156, 977770, 1076221, 1486719, 1397255, 1339854, 854059, 1070757, 1077438, 707936, 847098]),
  (60161773, [1000384, 1419794, 1612738, 1240912, 633040, 594407, 841137, 606777, 1392491, 1093740, 1137969, 1108985, 1700791, 970454, 1505024, 1244600, 730030, 278350, 1230597, 1105033, 1253428, 768329, 774965, 1099650, 1511688, 1712351, 1091251, 1582463, 1317537, 1286767, 1154890, 1366738, 1296559, 1411837, 1712585, 1153251, 1069721, 1107518, 1320535, 958124, 1254602, 1140184, 1730040, 1455367, 875596, 912582, 899116, 1516678, 1202685, 1344192, 913004, 520287])
]
private def row5 : MatrixRow := [
  (61821630, [1371007, 1128884, 1322372, 1106571, 1235003, 928976, 1145995, 1124115, 1158550, 1310414, 1134453, 1180333, 1072869, 1202840, 1039505, 1209979, 1371201, 1054506, 1253613, 1268648, 1178265, 1394608, 1437063, 1119146, 1199196, 1194779, 929175, 1302560, 1191118, 1224845, 971572, 1192297, 1197223, 912961, 904469, 1056898, 1176385, 1071960, 1423280, 1217069, 1471325, 1448357, 1356349, 994203, 1147536, 1230436, 1277521, 1295008, 1133973, 1321964, 1142284, 1087971]),
  (64711784, [1230605, 992581, 1141279, 1359352, 1192257, 1442689, 1750101, 1605359, 1281415, 1493900, 1312698, 1354673, 1298869, 1726528, 1178910, 935137, 1450351, 1234706, 1364521, 1498705, 789242, 1337785, 860189, 1223500, 1414738, 1552294, 801672, 760247, 785202, 1271114, 1703146, 731653, 1322030, 1175935, 1817529, 1503394, 1329466, 1287962, 1468790, 1061474, 1510733, 1155674, 1394712, 785593, 1092768, 893451, 720470, 940439, 1225306, 1061466, 1701686, 1187488]),
  (58391474, [1264004, 793046, 1375347, 1283722, 1153171, 1396075, 1251108, 1389707, 1291768, 760855, 990924, 1512789, 1224754, 601416, 1231765, 1494068, 890151, 1392776, 1183600, 1151438, 779641, 663064, 991489, 1276004, 1197674, 1220982, 1347122, 1341387, 917846, 1412422, 1053739, 978176, 988205, 1203706, 647437, 983942, 576287, 839376, 868196, 1386638, 1054474, 1200462, 1864151, 777452, 1320257, 639354, 1275448, 916818, 1153942, 993484, 882513, 2007302]),
  (63392847, [1424589, 1090517, 1551054, 899837, 825935, 1390932, 1076365, 1476584, 1011239, 1147749, 1038734, 977250, 1227619, 1315898, 768956, 1036123, 1283407, 1319708, 961140, 858177, 1602286, 1292524, 1299212, 1427659, 1146083, 929672, 1523900, 1038427, 1280687, 1421793, 1451149, 1943665, 1407109, 1411843, 980913, 835200, 665887, 1881753, 1228910, 1134034, 1371403, 788204, 1385479, 1561365, 894471, 1319465, 1030219, 1148041, 765642, 1241330, 1852564, 1450145]),
  (62293316, [1387356, 1383011, 988947, 1186360, 1323253, 1270878, 1393933, 1072686, 1028163, 1533023, 1520662, 809727, 1533549, 890125, 676279, 1168845, 1218475, 1375196, 1176332, 1445848, 1467913, 919208, 1414565, 1431958, 1904976, 1466993, 878468, 1487076, 1332474, 579326, 1235058, 1159858, 607692, 1338035, 822846, 1147453, 1370585, 1169054, 894314, 1092579, 988457, 1400566, 652781, 1757372, 862257, 942033, 1109833, 1155554, 1882987, 911909, 1236798, 1289690]),
  (62909727, [1644504, 1695384, 920008, 1299522, 811773, 1365729, 1753075, 1053680, 664250, 802760, 1565463, 1222703, 1071014, 1121858, 1607538, 715869, 1687067, 1299191, 1257214, 1165582, 1473877, 1547364, 1108951, 1452373, 803963, 1335262, 1556777, 947145, 796403, 1407485, 582519, 967308, 1107939, 1262071, 1429207, 1056363, 1142635, 1338381, 909764, 1175835, 1050490, 1347894, 1184900, 1562104, 1435417, 1304362, 1327935, 1002898, 1413181, 1630866, 649248, 874626]),
  (64191362, [870117, 1306743, 1283618, 1092132, 1287978, 1172004, 1250048, 1187815, 1262042, 949752, 775874, 1829971, 1069984, 1262057, 1269259, 801018, 1164188, 1354504, 1587292, 1034615, 763035, 1105806, 1553534, 1008294, 961026, 1144343, 919000, 1228012, 2052380, 1374417, 1320254, 1657924, 1578481, 1389788, 1506193, 1045128, 1737874, 922217, 855995, 856759, 792831, 1410954, 1418359, 1333568, 1347349, 1307957, 1714309, 1100889, 1427330, 813946, 1360625, 1371774]),
  (59966238, [1168307, 1236757, 1591143, 1195169, 846975, 563857, 955467, 923140, 1355780, 1018607, 901013, 1305141, 1854733, 1252560, 1585347, 893625, 669763, 454118, 1037156, 1154156, 1087309, 990617, 926670, 1286929, 1336697, 1545273, 1294633, 1655103, 1212154, 1183407, 1063552, 1315821, 930301, 1497517, 1492958, 1500321, 1061424, 1692784, 1557341, 606961, 1209070, 1222519, 1265289, 1342601, 1223917, 644997, 913150, 1407055, 905788, 1120480, 729564, 781222]),
  (55384183, [1112096, 1138864, 664783, 1009226, 1492170, 807535, 1360497, 784763, 1218056, 843084, 800345, 1171255, 578309, 1526428, 1244719, 1505679, 1376744, 1154271, 631757, 1324512, 758614, 751582, 871110, 1206288, 691405, 889045, 1365813, 1055030, 1556543, 1014520, 1246849, 1262091, 1029542, 896274, 1429154, 754646, 956784, 1087802, 930319, 1519318, 1608429, 1521924, 546728, 1428872, 860637, 966244, 609467, 793887, 951683, 1030525, 1232336, 815629]),
  (56101002, [741304, 1165847, 848949, 1274851, 1726328, 1201040, 1382045, 817219, 1245353, 1466586, 597790, 1090418, 540106, 1197249, 1196689, 1605289, 1643836, 833939, 611059, 1195096, 498906, 631213, 949773, 1390770, 758347, 845013, 1316548, 985325, 1181522, 758393, 872268, 1087314, 1374320, 1022934, 1372195, 905853, 1116870, 1445407, 917702, 1388536, 1465532, 1317659, 998513, 1548549, 881146, 1224805, 689999, 1053403, 807912, 940986, 1127223, 845073])
]
private def row6 : MatrixRow := [
  (62681656, [1203349, 1190670, 1286464, 1155823, 1272981, 1039089, 1282006, 1101860, 1369650, 1334668, 1094849, 1139722, 916539, 1237809, 1172041, 1278982, 1287136, 1065232, 1288678, 1267553, 1185100, 1292107, 1538222, 1208381, 1240906, 1331509, 966794, 1397090, 1186932, 1295220, 976450, 1137946, 1177216, 991627, 927668, 1020637, 1132910, 1159690, 1569202, 1103365, 1348647, 1242478, 1227678, 1038063, 1325879, 1317218, 1323353, 1254441, 1145169, 1331947, 1150653, 1152057]),
  (64391695, [1165236, 1091325, 1273613, 908222, 1461168, 1128945, 784512, 1140851, 1234735, 1130535, 954726, 1746386, 1335061, 1476418, 980396, 740619, 1106677, 1509395, 1399161, 926719, 1008353, 1152809, 1734869, 1227679, 997457, 1148566, 932911, 697917, 1742980, 1150989, 1438310, 1674616, 1402584, 1341668, 1573092, 1060862, 1418885, 904695, 760378, 795670, 991064, 1592861, 1567051, 1573644, 1787028, 1395126, 1579055, 1319168, 1183078, 1002660, 1330058, 1410912]),
  (59131981, [1013882, 1140552, 1233535, 1138053, 1508139, 1750449, 1395512, 1451901, 1049693, 930117, 1441651, 1111274, 1347166, 638008, 990741, 1588687, 890637, 1096419, 1261323, 1171147, 986884, 822412, 1070003, 1020863, 1183711, 1240440, 1188847, 1334375, 1253009, 1368889, 957218, 1141431, 969145, 929937, 1147003, 896358, 429047, 961598, 839900, 1024269, 1014454, 1366068, 1748839, 790625, 1301218, 482373, 1025311, 1246429, 1207536, 1204492, 920391, 1910020]),
  (62200007, [1383071, 1235876, 1391436, 1251433, 653021, 1385219, 1317089, 1337241, 619008, 780169, 1120333, 1115776, 1327992, 1398166, 879348, 1121785, 1327753, 1385571, 1303954, 845591, 1455085, 1440326, 1345393, 1488579, 1066556, 1012535, 1713142, 1426798, 996175, 1373625, 1110167, 1610672, 1443186, 1120399, 882006, 727947, 841385, 1785401, 1377684, 1077492, 1402920, 775170, 1202509, 1471421, 738550, 1313221, 1116271, 1153207, 824112, 578288, 1817274, 1332679]),
  (62498253, [1433077, 1213800, 1240132, 1283931, 1215236, 1068349, 1242677, 1403379, 1382967, 1699559, 1215543, 989080, 1040384, 887972, 1163349, 950904, 1345873, 1505982, 1385335, 1320336, 1007816, 905985, 1265964, 1272181, 1913303, 869555, 1348353, 1724063, 1255024, 708167, 1293338, 1094715, 830862, 1466288, 696382, 990551, 1648493, 1092297, 875828, 963530, 963029, 1315668, 804456, 1770592, 779810, 966393, 935510, 1003511, 2041081, 1059155, 1315176, 1333312]),
  (62355166, [1379660, 1227808, 1159766, 1147001, 674470, 1295810, 1365664, 1015745, 1104550, 915667, 1570955, 1167860, 1023453, 629284, 1532908, 624739, 1641996, 1374285, 995302, 1540720, 1285851, 1461708, 1125372, 1295712, 687927, 1583643, 1426011, 797339, 825668, 1636019, 723616, 987034, 1182454, 1428047, 1107353, 1231176, 1457732, 1366668, 766586, 1417038, 1136846, 1104870, 1261104, 1572885, 1640363, 1252370, 1375561, 893040, 1320127, 1732671, 668982, 1215750]),
  (59988518, [1045532, 1522366, 562433, 1215185, 1393091, 918150, 930293, 1422576, 1465560, 940994, 942386, 1354297, 1548493, 1130065, 1961799, 1199295, 944731, 1338653, 1577756, 1319982, 1337912, 1121687, 1676331, 934577, 697900, 967964, 969775, 1155709, 783142, 1292678, 1510445, 1518119, 533382, 752064, 1103021, 1390168, 1009655, 1357943, 942317, 1439127, 773351, 709810, 958367, 877563, 845015, 1509686, 904485, 1286678, 1195568, 1270155, 1267541, 1162746]),
  (61481443, [1076734, 1457677, 1688639, 1102364, 945261, 672581, 983104, 958491, 1447104, 1095312, 663533, 1123367, 1618875, 1333022, 1330845, 1065156, 734066, 625337, 1088498, 1390056, 1259813, 728764, 776246, 1105178, 1260949, 1832433, 1528013, 1646652, 1128446, 1171118, 1315711, 1474192, 1209659, 1399462, 1547515, 1342207, 1350501, 1673585, 1247833, 812620, 1277383, 1230349, 1497813, 1323065, 1004212, 821155, 967950, 1394369, 1058430, 1213510, 581634, 900654]),
  (60115621, [1113135, 903797, 1566937, 1163532, 1773086, 1549859, 920541, 635380, 1153493, 1203179, 1607908, 1526870, 711854, 1336809, 1273475, 1245228, 1019423, 1011002, 1501151, 367589, 1728517, 1048754, 380842, 1227641, 1163248, 1056567, 932295, 1318024, 1264272, 1242823, 1332738, 1167801, 1130573, 1303156, 945149, 1717579, 1345177, 1210390, 1197958, 1210106, 1291738, 651002, 762848, 845599, 1229316, 1496009, 1330979, 823747, 1243222, 920989, 780978, 1231336])
]
private def row7 : MatrixRow := [
  (61094361, [1230521, 1210702, 1220769, 1097967, 1219191, 980708, 1172614, 1165670, 1434434, 1317101, 1140132, 995689, 997487, 1392037, 1020711, 1235850, 1402503, 1107258, 1203458, 1233694, 1337198, 1201598, 1377701, 1017409, 983783, 1360265, 958654, 1287975, 1070600, 1258322, 971921, 1150854, 1113158, 1084086, 946205, 979003, 1179284, 1054822, 1604295, 1119592, 1222178, 1237638, 1283597, 1058498, 1242061, 1206819, 1340304, 1185271, 1154195, 1107753, 1047442, 1173384]),
  (64629485, [1065717, 696345, 1144739, 1503469, 985582, 1467580, 1407817, 1603120, 1361999, 1467758, 1305715, 1313476, 1421136, 1649952, 1102701, 1182557, 1426381, 1211658, 1484506, 1476042, 891842, 1280870, 1016107, 1275750, 1499638, 1506009, 1049134, 443739, 914852, 1354325, 1669482, 786052, 1335161, 1165984, 1771488, 1409168, 1289619, 1203748, 1629077, 1272571, 1366305, 1011600, 1474017, 795447, 1077322, 937020, 879935, 698723, 1472234, 1266343, 1617808, 989865]),
  (64343814, [1373014, 1277730, 879301, 1376436, 787061, 1467892, 798041, 1699277, 1189662, 1039845, 1363155, 923254, 1412399, 1426306, 1291701, 1705841, 1115432, 680940, 858826, 1208955, 1073821, 1335130, 1227319, 1086721, 1285157, 1015494, 1129574, 1572689, 1450633, 1055381, 1028371, 1249332, 1737812, 1463933, 1155768, 1782823, 1345622, 394362, 1195490, 1676684, 1282681, 1216053, 744168, 1325353, 1297121, 1110306, 1431460, 1597675, 854990, 1578994, 1332599, 1435230]),
  (62243192, [1508866, 1044917, 772565, 1319172, 811903, 1378389, 670440, 1335246, 885014, 1102134, 1098357, 1070673, 1524841, 1353005, 1123285, 1542713, 1236600, 572691, 1076820, 1216607, 917292, 1673180, 1284074, 1262982, 996331, 871212, 1219186, 1528015, 1135557, 940184, 1039870, 1136475, 1636775, 1527006, 1117224, 1857065, 1255240, 460127, 1402658, 1574692, 1114360, 1282935, 622184, 1427781, 1370867, 993055, 1271348, 1576361, 834273, 1430391, 1250801, 1589453]),
  (64440022, [1399441, 925461, 865199, 1560815, 1248040, 1439356, 1572144, 1411930, 1375622, 1291673, 1179986, 1348671, 1204099, 1750594, 916461, 1214239, 1357894, 1325865, 1477363, 1398174, 825904, 1158727, 938785, 1308064, 1473599, 1575154, 975291, 631634, 802482, 1283499, 1714670, 671474, 1075849, 1440486, 1969840, 1270050, 1619397, 1357795, 1617764, 1306563, 1205994, 1018878, 1252824, 732395, 948782, 1071840, 719381, 871374, 1165506, 1209207, 1564604, 1399183]),
  (61622592, [1344646, 1640247, 1167161, 1035925, 736575, 1331414, 1349005, 1089958, 924309, 1146878, 1782991, 1143442, 805652, 778971, 1658663, 775711, 1494261, 1215786, 1069521, 1349046, 1336177, 1606270, 1195138, 1325377, 669878, 1353104, 1326056, 656185, 1026122, 1387283, 484394, 963043, 1189123, 1548857, 1402716, 1118956, 1394298, 1294399, 837207, 1425096, 863327, 1081735, 1401960, 1575954, 1194159, 1206684, 1211015, 787238, 1333836, 1795097, 669209, 1122537]),
  (62838102, [1094152, 949448, 1302615, 929289, 1507187, 1164601, 768643, 1189444, 974788, 1095721, 1129751, 1491993, 1291185, 1382724, 1255774, 938140, 1129715, 1569895, 1326965, 903860, 598903, 1267876, 1693860, 842143, 974054, 1348570, 969563, 857610, 1940229, 1126120, 1095903, 1392140, 1519920, 1172631, 1669384, 1033012, 1639312, 1007736, 739914, 542352, 902187, 1460509, 1525674, 1449721, 1287442, 1605967, 1764099, 1127769, 1205505, 793839, 1340606, 1547662]),
  (55498185, [1033911, 1202785, 1186715, 614068, 804651, 762519, 1576339, 1143560, 1083949, 1388482, 958718, 603621, 1217619, 1086024, 876544, 953649, 363485, 1495573, 969168, 1002359, 1052410, 1374454, 1270568, 1272366, 1342488, 806739, 1518281, 856392, 988051, 711517, 1157707, 601484, 1216937, 1180093, 1171604, 1041595, 1166179, 1220007, 913824, 1156298, 1025079, 1010021, 786191, 315853, 1500325, 1044898, 1815912, 1407202, 1051028, 1142383, 1452182, 604378])
]
private def row8 : MatrixRow := [
  (62374207, [1241391, 1262857, 1310621, 1226307, 1226974, 1041035, 1183389, 1112984, 1328133, 1341794, 1166917, 1087448, 975111, 1245685, 1146787, 1426342, 1313230, 1078631, 1246774, 1258127, 1224924, 1354008, 1453332, 1096389, 1127432, 1229503, 923413, 1215636, 1227073, 1223407, 1032769, 1119325, 1090939, 1106639, 865161, 972855, 1165716, 1173944, 1619403, 1040014, 1313842, 1318661, 1309622, 1067660, 1298589, 1236720, 1329809, 1306541, 1120412, 1334986, 1176082, 1078864]),
  (63285893, [1302089, 659989, 977155, 1271062, 1087468, 1483009, 1490954, 1554326, 1095021, 1334589, 1174395, 1518478, 1370729, 1552986, 1093459, 1011706, 1348715, 1248712, 1458770, 1380146, 805758, 1416538, 1174930, 1198647, 1510351, 1655427, 925557, 759895, 967593, 1288545, 1623708, 754645, 1055814, 1574198, 1774737, 1351151, 1235063, 1108762, 1759480, 1361912, 1543770, 1086835, 1297402, 646896, 956495, 861716, 691646, 732527, 1165210, 1103734, 1502560, 980633]),
  (63544344, [1429961, 1390785, 656530, 1240860, 926747, 1393287, 953029, 1561659, 1050117, 1120543, 1054913, 1005152, 1195018, 1784645, 1200079, 1597963, 921965, 646491, 1094844, 1161757, 980359, 1382300, 1277160, 1069833, 1057537, 1177302, 1320413, 1628079, 974158, 1132411, 1344136, 1289672, 1600791, 1456683, 1169294, 1450831, 1424831, 459630, 1132634, 1814921, 1236202, 1163391, 551418, 1468926, 1510278, 864988, 1344334, 1608079, 926428, 1385424, 1282505, 1673051]),
  (63959955, [1269890, 1303866, 878421, 1194302, 996752, 1308600, 857209, 1627177, 1285831, 1083682, 967662, 915370, 1446794, 1616690, 983467, 1868224, 1049338, 891940, 1091052, 1315595, 1117474, 1460350, 968691, 1210925, 1038427, 1247015, 1459446, 1506782, 999655, 1092358, 1013232, 1214423, 1927069, 1379383, 1117190, 1745788, 1360581, 362362, 1235517, 1561847, 940977, 1106580, 718528, 1583669, 1437787, 1159295, 1268700, 1418768, 1024553, 1579099, 1189408, 1562214]),
  (61263447, [1557500, 1147424, 934721, 1010629, 1136505, 1234518, 1045914, 1372892, 1090612, 1704747, 1340437, 678657, 1217815, 645796, 1302292, 1239454, 1368095, 1376851, 1320062, 1399781, 1169611, 762736, 1399815, 1262248, 1788401, 1009552, 1245066, 1285893, 1242058, 588952, 1308098, 925007, 614716, 1472327, 869677, 1276611, 1397238, 951494, 1187005, 815012, 1130570, 1244199, 960622, 2014552, 856613, 1133602, 1072074, 1123219, 1877991, 667574, 1267985, 1218227]),
  (61810576, [1589059, 1437651, 1156870, 1058960, 909908, 1185525, 1426064, 1085996, 795503, 1020274, 1785272, 1031224, 1067725, 854819, 1787981, 774532, 1723818, 1164362, 718858, 1076591, 1263528, 1608379, 1109488, 1189716, 892900, 1502902, 1568255, 603651, 1131396, 1421142, 694945, 1080675, 890830, 1385380, 1329080, 964920, 1515890, 1237919, 1020119, 1579965, 777504, 943722, 1337010, 1430876, 1432383, 1106417, 1213554, 1049732, 1235364, 1793266, 714933, 1133743]),
  (62037953, [1034770, 983048, 1662786, 993817, 1774422, 1603367, 949532, 716595, 1054293, 1048080, 1714226, 1294691, 934528, 1194321, 1387608, 1259193, 898883, 1445181, 1516545, 346036, 1657650, 1273474, 469196, 1212849, 1261591, 1250400, 699362, 1275294, 1362833, 1028911, 1688273, 1028911, 1350734, 1070192, 871258, 1547012, 1250952, 1346753, 1157973, 1506990, 1575970, 1081657, 822430, 1068931, 1406978, 1510527, 1198107, 1077081, 1214980, 1087168, 758354, 1113240])
]
private def row9 : MatrixRow := [
  (62966052, [1361234, 1041599, 1317394, 1167352, 1335610, 1018671, 1268669, 1002648, 1411782, 1329072, 1051119, 1179214, 1055962, 1268808, 1058131, 1392743, 1337904, 1017672, 1226582, 1271187, 1410549, 1234676, 1416621, 1135845, 1035936, 1125263, 1053536, 1224483, 1156900, 1310510, 1027133, 1134618, 1090057, 1064247, 1103866, 1005791, 1188037, 1181347, 1625104, 1261212, 1229490, 1389837, 1211992, 1128866, 1277573, 1359287, 1253649, 1365613, 1258457, 1218121, 1164648, 1209435]),
  (64231805, [1014153, 762551, 958447, 1175637, 1055802, 1492602, 1707962, 1473519, 1192807, 1382420, 1114636, 1743130, 1407033, 1765417, 921448, 1163396, 1530935, 1309169, 1333757, 1484691, 1006220, 1263634, 837731, 1227587, 1494017, 1844887, 1142753, 815082, 862776, 1336590, 1697406, 732224, 1255215, 1289754, 1657915, 1434889, 1340592, 1040828, 1659025, 1302538, 1112325, 933754, 1363614, 797025, 928250, 1122866, 679073, 837299, 1357924, 1242749, 1536867, 1088884]),
  (63625248, [1210689, 1259709, 982246, 1444522, 913011, 1425889, 948441, 1906549, 1042182, 1287147, 1260389, 711693, 1330074, 1651760, 1237666, 1639343, 1233070, 486736, 1173820, 1229722, 984917, 1474172, 1140369, 1053167, 1094293, 1076793, 1375997, 1300389, 1285022, 872962, 1225609, 1458598, 1926137, 1220976, 880094, 1602916, 1445256, 436234, 1176365, 1597410, 990812, 1160897, 816986, 1350452, 1455462, 1050271, 1268598, 1559813, 1018508, 1400821, 1129902, 1420392]),
  (61780322, [1480098, 1011650, 1433026, 896136, 693122, 1339677, 1117617, 1207254, 829444, 942402, 1308732, 949221, 1176769, 1189285, 905416, 1036280, 1248668, 1221004, 1021378, 841439, 1556301, 1311530, 1162324, 1420743, 1126324, 1103231, 1430027, 1221122, 1314357, 1531062, 1294350, 1719680, 1637172, 1327748, 1051809, 624053, 838884, 1771596, 1323632, 1086543, 1323536, 655827, 1182551, 1475388, 429991, 1421837, 1062904, 1249020, 737009, 956047, 1990456, 1594650]),
  (61517255, [1422260, 1182504, 1146504, 1221049, 1361201, 1042934, 1117955, 1261635, 967964, 1724228, 1422125, 992248, 1368714, 790670, 1093807, 1092746, 1374793, 1195764, 1262559, 1282824, 1149455, 732283, 1535222, 1031417, 1952957, 1175765, 1203261, 1364516, 1137686, 768857, 1527874, 958796, 701624, 1511847, 611120, 940405, 1402886, 967543, 966614, 1109526, 1171183, 1227633, 726939, 1993844, 842614, 987594, 1095072, 1168363, 1976018, 834669, 1218685, 1200503]),
  (56808549, [585261, 1337951, 605441, 1120205, 1556337, 925887, 1063435, 968210, 1121363, 1233370, 672884, 1190980, 543307, 962409, 1235909, 1208965, 1488683, 1215223, 639477, 1498517, 862209, 932633, 704371, 1247682, 1027970, 964226, 1314546, 1238700, 1748437, 976287, 811655, 1114983, 1306018, 646032, 1493732, 850961, 1051144, 1127125, 1078505, 1638707, 1858396, 1317886, 1013541, 1540973, 1254106, 858071, 782414, 819959, 811903, 1008409, 1417162, 815992])
]
private def row10 : MatrixRow := [
  (62083166, [1283579, 1170447, 1343527, 1200781, 1239278, 841209, 1287317, 1164363, 1255272, 1289604, 1189566, 1020732, 911696, 1364812, 1093709, 1356190, 1303674, 1169881, 1412578, 1421254, 1295280, 1159321, 1257808, 1214643, 1181754, 1106430, 934976, 1175204, 1134360, 1169364, 1074462, 1227872, 1376606, 865153, 977573, 1067502, 1107834, 1093167, 1509825, 1196833, 1075332, 1273929, 1344017, 1158411, 1310850, 1326134, 1247979, 1272028, 1153797, 1226111, 1137263, 1111879]),
  (64626100, [1258817, 871477, 1126239, 1493007, 872180, 1398869, 1343699, 1786727, 1339242, 1589388, 1511151, 1499217, 1342809, 1441282, 1197506, 1187721, 1567097, 1333752, 1268694, 1521325, 817632, 1355021, 754010, 1366509, 1503433, 1696983, 735208, 799785, 1262604, 1280377, 1448003, 555408, 1196532, 1308824, 1752311, 1399891, 1207470, 1213573, 1459148, 1106612, 1482285, 1218132, 1300274, 539456, 808131, 1044138, 1113272, 735904, 1208798, 1222765, 1705626, 1077786]),
  (58533621, [1314483, 919898, 1167131, 1237966, 1491479, 1668315, 1667953, 1170928, 935173, 1127003, 1441818, 1309323, 1104416, 515113, 1269974, 1390586, 797939, 1178642, 1073811, 1060552, 792642, 691181, 1050996, 1148404, 1025746, 1110140, 1452953, 1335748, 1239974, 1326674, 1253771, 863187, 1095895, 1066552, 942220, 925167, 208505, 777761, 1139218, 1100185, 725118, 1416521, 1764126, 904947, 1379299, 697398, 1138605, 1097109, 971282, 1161021, 963426, 1925347]),
  (62794568, [1207656, 1135823, 1453843, 1129848, 957340, 1254321, 1280322, 1415146, 1087810, 913010, 1305018, 1209883, 1251479, 1249946, 782393, 1139176, 1381821, 966027, 1100135, 803230, 1632973, 1272987, 1148801, 1394539, 1089452, 1096556, 1536774, 1192415, 1222262, 1527634, 1171812, 1715298, 1445801, 1220576, 887066, 782720, 951282, 1888219, 1223721, 1215235, 1179122, 422795, 1175607, 1587934, 533158, 1339350, 1347052, 1235459, 828037, 795796, 2030116, 1679792]),
  (60734409, [1127857, 1217189, 1655438, 1337761, 880636, 653806, 858651, 450171, 1609601, 1116818, 1136097, 1008455, 1725616, 1060403, 1499781, 1225911, 540342, 301796, 1175224, 1186362, 1215105, 976662, 746321, 1164874, 1358890, 1761330, 1302627, 1661977, 1202434, 1308863, 1327103, 1308682, 1300147, 1375899, 1681139, 898820, 1179817, 1225702, 1074675, 732854, 1179766, 1182640, 1645177, 1387981, 925531, 1006699, 891737, 1595825, 1234650, 1437392, 1046884, 628291])
]
private def row11 : MatrixRow := [
  (61632365, [1304994, 1129698, 1270909, 1148535, 1238064, 826657, 1125200, 984892, 1082560, 1321508, 1119986, 1248191, 1002312, 1293253, 1088760, 1150613, 1399729, 1160453, 1198347, 1265031, 1117294, 1311521, 1396089, 1153044, 1195268, 1083839, 932398, 1359534, 1116864, 1248571, 1058977, 1056911, 1184359, 1198389, 973420, 1031011, 1094432, 1169954, 1624132, 1236692, 1251335, 1343282, 1274121, 1049834, 1293310, 1346022, 1207163, 1348759, 1016360, 1249660, 1065689, 1284439]),
  (62400968, [1140165, 1094775, 1324240, 1136458, 1433184, 1203861, 945130, 989712, 1046532, 1015840, 787769, 1614079, 1299290, 1474715, 864989, 990843, 1146448, 1506594, 1496536, 814152, 872714, 1031810, 1679454, 802137, 950884, 1504177, 959092, 963484, 1931035, 1277946, 1102153, 1326504, 1362129, 1280100, 1535528, 1239077, 1684101, 884812, 675269, 653867, 696645, 1379396, 1513695, 1590759, 1281077, 1585047, 1862756, 861804, 1076549, 879799, 1265437, 1366419]),
  (58263463, [1095465, 1042277, 1320120, 1426703, 1429951, 1568014, 1297157, 1314937, 1097581, 898598, 1449834, 1013990, 1122400, 825009, 1140672, 1349085, 896151, 1444968, 959253, 1220887, 923616, 709995, 977947, 1193118, 1246056, 880639, 1301818, 1353459, 1078556, 1176428, 1069799, 989232, 1181268, 1024570, 1007816, 867469, 328514, 732805, 1031520, 989254, 934267, 1110309, 2165552, 857082, 1222148, 480903, 1175715, 1054851, 1253954, 1114995, 851482, 2065274]),
  (59919177, [1333988, 1323058, 576302, 1351736, 1481814, 1245394, 603078, 1374982, 1274980, 1074482, 950781, 1244621, 1474063, 954483, 2131905, 1183229, 940278, 1610946, 1120020, 1572549, 1468530, 1405250, 1548015, 893073, 843824, 1029215, 904695, 1246558, 1013272, 1408295, 1277361, 1288778, 765918, 392570, 1078841, 1659730, 1003978, 1318908, 1129214, 956613, 713603, 740006, 1193954, 820343, 901694, 1616823, 749194, 1412728, 963003, 1109893, 1361150, 881459])
]
private def row12 : MatrixRow := [
  (61600033, [1235248, 1158205, 1362098, 1167759, 1214495, 1191143, 1208771, 1185446, 1397877, 1128958, 899012, 1107475, 869315, 1151388, 1230450, 1210061, 1358444, 1350302, 1190469, 1229416, 1220181, 1299463, 1275465, 1126834, 1239185, 1322931, 1070259, 1360450, 1124363, 1119249, 1009226, 1238053, 1148977, 1147013, 983440, 867229, 1106121, 1131352, 1597235, 1261466, 1077420, 1320585, 1223032, 1015118, 1175601, 1282083, 1385034, 1291647, 1182659, 1170470, 1075604, 905956]),
  (63774648, [1204854, 821235, 1269608, 1404637, 1094497, 1381752, 1434646, 1335583, 1331091, 1399505, 1057071, 1713994, 1373000, 1267735, 1108199, 1118781, 1359903, 1462852, 1614771, 1464969, 896340, 1359182, 854598, 1272766, 1637403, 1348158, 737718, 446029, 1071572, 1681305, 1539053, 505390, 1475384, 1469937, 1567375, 1265299, 1349157, 1134043, 1402076, 1512096, 1279380, 1145424, 1335331, 838550, 889516, 816255, 650070, 1208057, 1249070, 1098642, 1592578, 928211]),
  (62217351, [1504488, 1589238, 1333705, 1630928, 1087611, 1150912, 1382958, 1292472, 679111, 703303, 1920808, 789213, 788803, 867523, 1392809, 873601, 1735727, 863338, 1105426, 1309958, 1401768, 1564731, 1248987, 1221035, 740040, 1277232, 1377197, 500523, 960917, 1419447, 850175, 1057560, 820545, 1471644, 1442049, 880125, 1610283, 1537746, 663493, 1330580, 1077496, 1277452, 1254176, 1192504, 1687602, 1165404, 1198075, 1293116, 1428883, 1544827, 697158, 1022649])
]
private def row13 : MatrixRow := [
  (62235319, [1113562, 1081373, 1307657, 1010399, 1327212, 1118489, 1237303, 1313445, 1381410, 1105617, 1088148, 1202542, 831708, 1130011, 1221262, 1261007, 1164013, 1126107, 1354803, 1361796, 1308963, 1187424, 1426480, 1263083, 1280725, 1247521, 1084049, 1225750, 1143026, 1244379, 1014326, 1118226, 1024119, 1070135, 1096225, 950819, 1046678, 1151865, 1560205, 1276804, 1173906, 1261924, 1264071, 1249589, 1363764, 1346568, 1406135, 1369897, 1092924, 1172624, 1123981, 951270]),
  (61759054, [1253448, 1121088, 954028, 1191459, 1106735, 1218991, 1004377, 1184220, 986267, 1636121, 1145617, 978586, 1222503, 719095, 772902, 1020189, 1643591, 1187643, 1333318, 1496982, 1474728, 1008596, 1144474, 1048775, 1852265, 1364512, 1226912, 1288606, 1479134, 527316, 1216378, 1261292, 385740, 1454209, 456547, 1520596, 1177430, 1296928, 976765, 1089984, 972282, 1693595, 820834, 1651081, 1053008, 1159651, 865590, 1408982, 2018371, 959876, 1391394, 1336043])
]
private def row14 : MatrixRow := [
  (61125152, [1098470, 1225671, 1136407, 1003488, 1089861, 1255925, 1173535, 1123448, 1257944, 1057276, 1236998, 1359009, 1115818, 1066182, 868168, 1372624, 1160123, 1093361, 1130342, 1198381, 1120366, 1313661, 1337946, 1250124, 1229297, 1158737, 1075818, 1163099, 1034706, 1167268, 1181416, 1440992, 976649, 900013, 1119220, 921350, 1439267, 1156539, 1580003, 955894, 1318116, 1316751, 1225125, 1101568, 1148538, 1328050, 1307913, 1157798, 1116931, 1247831, 1059874, 1251261])
]

private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape :
    s105Meta points p1000 a4 shifts wK bK hits 1048576 52 certificate = true := by
  decide

private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits 1099511627776 1176084 71925025902912
      certificate 0 2 = true := by
  decide

private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits 1099511627776 1176084 71925025902912
      certificate 2 3 = true := by
  decide

private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits 1099511627776 1176084 71925025902912
      certificate 5 10 = true := by
  decide

-- 差14で両端が支持にある座標だけを取り出す。
private theorem shift14 (ψ : F2 → ℂ)
    (hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0) :
    extraG (gShift ψ (f2OfNat 14)) + (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat 14)) ≥
      (165 / 1000 : ℝ) * autocorr ψ (f2OfNat 14) ^ 2 := by
  let g := gShift ψ (f2OfNat 14)
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hg : ∀ x : F2, natOfF2 x ∉ ([0, 4, 6, 7, 11, 15, 16, 20] : List Nat) → g x = 0 := by
    intro x hx
    have hfinite : ∀ i : Fin 25, i.val ∉ ([0, 4, 6, 7, 11, 15, 16, 20] : List Nat) →
        i.val ∉ points ∨ natOfF2 (f2OfNat i.val + f2OfNat 14) ∉ points := by decide
    have hz := hfinite ⟨natOfF2 x, natOfF2_lt x⟩ hx
    rw [f2OfNat_natOfF2] at hz
    rcases hz with hz | hz
    · have he := hsupport _ ((mem_setOfPts_iff points hvalid _).not.mpr hz)
      simp [g, gShift, he]
    · have he := hsupport _ ((mem_setOfPts_iff points hvalid _).not.mpr hz)
      simp [g, gShift, he]
  have hb := EightPointCertificate.bound g hg
  change (165 / 1000 : ℝ) * Aval g ^ 2 ≤ extraG g + (1 / 4 : ℝ) * Bval g at hb
  simpa only [g, Aval_gShift] using hb

private theorem maskSpec (i : Fin 25) :
    (0x011fff1 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011fff1 : Nat).testBit i.val = true ↔ i.val ∈ points) i

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x011fff1 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011fff1 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011fff1 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011fff1 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]

  refine sos105_sound_slices3 points p1000 a4 shifts wK bK hits 1048576 1176084
    52 certificate certificateShape certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  intro k hk hpos
  have hc : ∀ i : Fin 12, getDNat a4 i.val > 0 → i.val = 11 := by decide
  have hindex : k = 11 := hc ⟨k, hk⟩ hpos
  subst k
  exact shift14 ψ hsupport

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := PuritySupport15.bound
