import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
namespace P3ShiftH3S1T2U3G2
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
private def bP2 : List Nat := [0,1,2,4,6,10,15]
private def bH2_0 : L2R := [[[(6,30),(23,27),(34,38),(100,-74),(103,-43),(121,-131),(124,17),(143,37),(151,-68)],[(5,80),(10,102),(32,361),(91,240),(102,66),(112,-36),(130,52),(131,26),(149,70)],[(8,307),(16,-185),(53,116),(96,313)],[(1,69),(9,338),(41,-132),(57,84),(109,256)],[(22,125),(37,-56),(62,14),(85,351)],[(2,232),(7,112),(24,-35),(78,353),(110,-18),(113,42),(123,-20),(127,-14)],[(0,258),(49,10),(75,83),(79,371)]],[[(1,72),(9,319),(41,-91),(57,50),(86,-6),(109,215),(120,-84),(135,-45),(145,-81)],[(6,299),(23,-14),(34,-84),(103,213),(121,-87),(124,5),(143,50),(151,68)],[(5,354),(10,120),(32,488)],[(4,629)],[(35,484)],[(12,546)],[(14,-154),(29,489)]],[[(4,212),(30,182),(71,-82),(101,293)],[(1,205),(9,570)],[(6,96),(23,71),(34,297),(100,57),(103,287)],[(8,195),(16,-268),(53,447)],[(43,95),(48,-8),(59,86),(70,394)],[(17,-71),(38,153),(87,347)],[(15,-43),(27,95),(65,408)]],[[(5,83),(10,104),(32,302),(91,329)],[(8,573)],[(4,353),(30,488)],[(6,269),(23,24),(34,103),(100,48),(103,-205),(121,156)],[(73,387)],[(28,491)],[(20,513)]],[[(3,251),(47,65),(67,-22),(94,32),(115,-23),(117,66),(154,59)],[(26,500)],[(39,116),(51,-78),(61,432)],[(52,135),(81,369)],[(6,159),(23,227),(34,27),(100,44),(103,105),(124,148)],[(43,465)],[(12,185),(19,134),(21,-176),(63,283),(72,-11),(105,270)]],[[(0,231),(49,-6),(75,89),(79,319),(97,-38),(116,-10),(137,14),(153,5)],[(20,134),(33,25),(40,475)],[(25,195),(46,143),(83,365)],[(11,-88),(14,210),(29,116),(60,25),(69,396)],[(39,-119),(51,-14),(61,171),(98,-69),(104,286)],[(6,119),(23,239),(34,47),(100,-138),(103,88),(121,38),(124,-36),(143,14),(151,25)],[(35,79),(42,-24),(45,45),(64,382),(88,60),(141,-51),(162,15)]],[[(2,218),(7,85),(24,-14),(78,373)],[(28,101),(54,103),(82,367)],[(18,184),(44,-22),(66,402)],[(12,105),(19,513)],[(20,234),(33,-150),(40,169),(90,330)],[(26,16),(31,-9),(55,366),(58,-90),(80,79),(150,69)],[(6,114),(23,255),(34,38),(100,297)]]]
private def bH2_1 : L2R := [[[(4,358),(30,-125),(71,103),(101,-227),(114,18),(119,94),(136,66),(152,62)],[(1,85),(9,38),(41,97),(57,9),(109,19),(120,-58),(135,-61),(145,81)],[(6,363),(23,-12),(34,-132),(100,27),(103,253),(121,-63),(124,22),(143,87)],[(8,-105),(16,312),(53,128),(96,227),(118,-45),(122,153)],[(43,-159),(48,-9),(59,436)],[(17,341),(38,-158),(50,-132),(87,169),(111,-156),(133,109)],[(15,333),(27,-123),(65,83),(89,97),(125,-33),(138,97)]],[[(8,-192),(16,255),(53,447)],[(4,289),(30,-85),(71,78),(101,-228),(114,14),(119,170)],[(1,101),(9,215),(41,58),(57,-86),(86,47),(109,-188),(120,158)],[(5,623)],[(13,540)],[(18,201),(44,73),(66,-206),(92,323)],[(25,186),(46,-71),(83,-209),(108,257)]],[[(6,604)],[(5,234),(10,-16),(32,63),(91,-214),(102,-123),(112,100),(130,-41),(131,-10),(149,50)],[(8,186),(16,523)],[(1,93),(9,50),(41,271),(57,111),(86,-40),(109,210),(120,-16),(135,106)],[(22,506)],[(2,643)],[(0,649)]],[[(52,185),(81,133),(95,315)],[(3,204),(47,130),(67,-130),(94,20),(115,226)],[(26,111),(31,169),(55,17),(58,441)],[(36,101),(76,381)],[(1,302),(57,-81),(86,24),(109,81),(120,-28),(135,35),(145,-7),(156,-38)],[(13,28),(56,443)],[(17,281),(38,-209),(50,44),(87,173),(111,-220),(133,-8)]],[[(11,-70),(14,129),(29,223),(60,15),(69,-22),(74,385)],[(0,233),(49,119),(75,-107),(79,-74),(97,-203),(116,12),(134,-21),(137,99)],[(20,-124),(33,261),(40,248),(90,-99),(93,-132),(147,74)],[(15,523)],[(26,-83),(31,488)],[(1,244),(9,-23),(41,-104),(57,113),(86,-197),(109,-66),(120,51),(135,-12),(145,10),(156,51)],[(43,-39),(48,307),(59,293),(70,-14),(106,-27),(132,113)]],[[(12,103),(19,16),(21,507)],[(2,272),(7,54),(24,-99),(78,-9),(110,252)],[(28,-168),(54,330),(82,221),(84,-148),(139,94)],[(17,520)],[(0,421),(49,451)],[(3,635)],[(1,156),(9,24),(41,6),(57,103),(86,350)]]]
private def bH2_2 : L2R := [[[(5,349),(10,-18),(32,-127),(91,240),(102,66),(112,-36),(130,52),(131,26),(149,70)],[(8,-96),(16,-84),(53,321),(96,-270),(118,40),(122,-64),(148,73)],[(4,136),(30,-8),(71,64),(101,-36),(114,-7),(119,-91),(136,-38),(152,62)],[(6,91),(23,109),(34,354),(100,27),(103,253),(121,-63),(124,22),(143,87)],[(73,77),(77,375)],[(28,17),(54,-11),(82,13),(84,13)],[(20,-26),(33,54),(40,33),(93,322)]],[[(1,281),(9,284),(41,468)],[(6,332),(23,120),(34,485)],[(5,284),(10,-25),(32,-88),(91,184),(102,99),(112,-67),(130,118)],[(4,75),(30,274),(71,42),(101,-255),(114,11),(119,15),(136,105)],[(35,61),(42,466)],[(12,72),(19,-118),(21,-97),(63,-53),(72,388)],[(11,171),(14,208),(29,117),(60,39),(69,-243),(74,-268),(128,131)]],[[(36,170),(76,236),(99,-42),(107,262)],[(52,448)],[(3,144),(47,143),(67,-156),(94,317)],[(39,157),(51,-152),(61,132),(98,305)],[(4,168),(30,49),(71,369),(101,18),(114,-33),(119,13),(136,5),(152,-8),(158,25)],[(73,73),(77,356),(167,10)],[(18,210),(44,61),(66,-199),(92,229),(155,-48)]],[[(15,53),(27,500)],[(11,83),(14,532)],[(0,275),(49,-20),(75,89),(79,55),(97,178),(116,202)],[(25,503)],[(3,340),(47,456)],[(4,252),(30,83),(71,204),(101,-85),(114,228)],[(13,95),(56,-73),(68,396)]],[[(17,80),(38,477)],[(12,-152),(19,222),(21,133),(63,-133),(72,328),(105,74),(142,91)],[(2,288),(7,135),(24,11),(78,89),(110,-36),(113,231)],[(18,519)],[(11,548)],[(52,235),(81,-197),(95,-189),(157,42)],[(4,235),(30,149),(71,276),(101,-57),(114,-181),(119,53),(136,23),(152,49),(158,13)]]]
private def bH2_3 : L2R := [[[(8,276),(16,212),(53,-118),(96,-270),(118,5),(122,-89),(148,-73)],[(4,82),(30,363),(71,103),(101,-227),(114,18),(119,94),(136,66),(152,62)],[(1,145),(9,52),(41,336),(57,84),(109,256)],[(5,102),(10,39),(32,84),(91,-58),(102,90),(112,-70),(130,-24),(131,36),(149,20)],[(13,-37),(56,-8),(68,-75),(126,37)],[(18,-104),(44,465)],[(25,-102),(46,356),(83,-222),(108,78),(129,128)]],[[(26,23),(31,-29),(55,10),(58,185),(80,370)],[(39,476)],[(36,482)],[(3,324),(47,15),(67,-9),(94,34),(115,104),(117,187)],[(5,175),(10,251),(32,46),(91,-91),(102,290)],[(35,-40),(42,154),(45,152),(64,-69),(88,338)],[(2,284),(7,221),(24,504)]],[[(20,74),(33,485)],[(25,64),(46,456)],[(15,178),(27,175),(65,-141),(89,-188),(125,134)],[(0,289),(49,-68),(75,98),(79,23),(97,36),(116,-89),(134,17),(137,8),(153,60)],[(36,126),(76,-281),(99,163),(107,47),(146,77)],[(5,131),(10,227),(32,-6),(91,144),(102,33),(112,236)],[(22,49),(37,477)]],[[(28,142),(54,447)],[(18,125),(44,362),(66,180),(92,-186),(155,59)],[(17,215),(38,189),(50,73),(87,-199),(111,236)],[(2,272),(7,-78),(24,32),(78,18),(110,-138),(113,-132),(123,152)],[(25,-94),(46,334),(83,-205),(108,74),(129,119),(168,9)],[(39,155),(51,449)],[(5,83),(10,323),(32,-61),(91,25),(102,-74),(112,-192),(130,15),(131,117)]]]
private def bH2_4 : L2R := [[[(27,72),(65,-139),(89,331)],[(11,-163),(14,50),(29,-66),(60,433)],[(0,181),(49,164),(75,384)],[(25,-10),(46,-42),(83,-83),(108,-69),(129,34)],[(47,34),(67,-40),(94,-44),(161,6),(163,8)],[(4,215),(30,58),(71,392)],[(13,-138),(56,358),(68,144),(126,128),(165,10)]],[[(12,-108),(19,-81),(21,125),(63,423)],[(2,251),(7,581)],[(28,-14),(54,-28),(82,48),(84,360)],[(17,-45),(38,-29),(50,450)],[(0,132),(49,155),(75,351),(79,-8),(97,-25),(116,-29),(134,-16),(160,24)],[(3,200),(47,76),(67,401)],[(1,644)]],[[(43,204),(59,131),(70,-190),(106,265)],[(35,5),(42,-56),(45,456)],[(22,-19),(37,-157),(62,426)],[(13,-141),(56,369),(68,142),(126,134)],[(2,14),(7,327),(24,17),(78,-5),(110,70),(113,-140),(123,9),(127,133)],[(11,56),(14,-93),(29,-65),(60,404),(69,24),(74,98),(128,-28)],[(3,296),(47,-63),(67,-163),(94,-69),(115,-205),(117,-79),(154,-16),(163,14)]]]
private def bH2_5 : L2R := [[[(35,-57),(42,52),(45,21),(64,412)],[(22,-158),(37,418),(62,97),(85,13),(140,93)],[(73,51),(77,-24)],[(43,48),(48,452)],[(28,-15),(54,-27),(82,46),(84,344),(166,10)],[(0,17),(49,29),(75,15),(116,7),(134,106)],[(26,-29),(31,358),(55,-14),(58,-89),(80,13)]],[[(6,206),(23,505)],[(5,269),(10,554)],[(16,-119),(53,-52),(96,-72),(118,181)],[(1,412),(9,80),(41,16),(57,442)],[(22,-40),(37,311),(62,330),(85,23),(140,54)],[(2,144),(7,217),(24,-130),(78,7),(110,-175),(113,61),(123,60),(127,-80)],[(0,100),(49,117),(75,-42),(79,90),(97,309)]]]
private def bH2_6 : L2R := [[[(26,-105),(31,-6),(55,446)],[(39,-67),(51,306),(61,29),(98,64),(104,-61),(144,85)],[(76,61),(99,298)],[(3,359),(47,-59),(67,-179),(94,-74),(115,-200),(117,-55),(154,-16),(161,16)],[(5,118),(10,351),(32,-40),(102,-16),(112,-193),(130,11),(131,114),(159,24)],[(35,-26),(42,-72),(45,287),(64,-9),(88,-158),(141,92)],[(7,-7),(24,67),(110,8),(113,41),(123,-23),(127,-20),(164,10)]]]
private def bH2 : L2M := [bH2_0,bH2_1,bH2_2,bH2_3,bH2_4,bH2_5,bH2_6]
private def bG2 : L2M := [[[[(4,220),(43,-262),(48,23),(52,37),(66,510)],[(15,893),(51,629)],[(10,497),(36,632),(47,365),(63,569)],[(53,-120),(55,-21),(57,594)],[(11,3295)],[(22,988),(34,359),(74,386)],[(12,-110),(19,917),(33,298),(70,419)]],[[(10,503),(36,574),(47,702)],[(30,680),(44,789)],[(4,878),(43,258),(48,669)],[(3,1593),(17,2747)],[(9,3431)],[(2,3617)]],[[(53,609)],[(15,993),(51,18),(54,50),(59,589)],[(1,4216)],[(7,3437)],[(23,2534)]],[[(30,695),(44,342),(50,640)],[(0,4635)],[(14,-1340),(61,577)],[(28,2058)]],[[(7,1011),(20,2664)],[(2,1924),(24,2367)],[(27,2065)]],[[(25,2355)],[(4,3562)]],[[(0,48),(75,10),(76,361)]]],[[[(30,-364),(44,53),(50,36),(58,591)],[(53,-21),(57,-127),(62,-143),(65,537)],[(15,940),(51,134),(54,607)],[(1,243),(46,724)],[(7,316),(20,-223),(31,1220)],[(23,1216),(29,1403),(38,945)]],[[(4,869),(43,219),(48,125),(52,612)],[(10,504),(36,969)],[(18,1727),(45,744)],[(8,3433)],[(6,1693),(26,2152)]],[[(53,-181),(55,82),(57,-6),(62,572)],[(11,1486),(16,2848)],[(22,2632)],[(12,722),(19,2722)]],[[(8,1326),(73,391)],[(23,1187),(29,2010)],[(5,-1672),(71,-195),(82,264)]],[[(27,203),(32,1088)],[(15,2992)]],[[(11,-638),(16,-1012),(21,2248),(39,920)]]],[[[(15,55),(51,105),(54,-105),(59,-114),(78,320)],[(30,1255)],[(0,-3),(75,368)],[(14,3055)],[(28,-1180),(42,803)]],[[(4,686),(43,800)],[(3,3589)],[(9,2222),(13,1799),(37,964)],[(2,2069),(24,-1313),(64,553)]],[[(14,456),(61,-18),(69,430)],[(6,3443)],[(72,412)]],[[(5,3474)],[(10,3364)]],[[(3,20),(17,1854),(35,1041)]]],[[[(10,-21),(36,-24),(47,171),(63,-73),(79,318)],[(18,2723)],[(8,1913),(49,668)],[(6,116),(26,12),(56,7),(77,351)]],[[(9,-1328),(13,3073)],[(12,3150)],[(25,1915),(41,861)]],[[(40,899)],[(53,-26),(55,601)]],[[(18,393),(45,67),(67,478)]]],[[[(6,491),(26,21),(56,599)],[(5,504),(71,416)],[(10,156),(36,28),(47,-29),(63,19),(79,25),(83,164)]],[[(15,40),(51,-6),(54,-16),(59,-126),(78,-115),(81,284)],[(11,390),(16,630),(21,2643)]],[[(9,-200),(13,431),(37,44),(68,460)]]],[[[(75,-51),(76,-49),(80,304)],[(22,1923),(34,1041)]],[[(12,-1038),(19,2303),(33,1055)]]],[[[(25,282),(41,129),(60,585)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private def bDT2 : List (List Nat) := mkDiffTbl bP2
private theorem ok2t_2_0 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 0 1 = true := by decide
private theorem ok2t_2_1 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 1 1 = true := by decide
private theorem ok2t_2_2 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 2 1 = true := by decide
private theorem ok2t_2_3 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 3 1 = true := by decide
private theorem ok2t_2_4 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 4 1 = true := by decide
private theorem ok2t_2_5 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 5 1 = true := by decide
private theorem ok2t_2_6 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 6 1 = true := by decide
private theorem ok2t_2_7 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 7 1 = true := by decide
private theorem ok2t_2_8 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 8 1 = true := by decide
private theorem ok2t_2_9 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 9 1 = true := by decide
private theorem ok2t_2_10 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 10 1 = true := by decide
private theorem ok2t_2_11 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 11 1 = true := by decide
private theorem ok2t_2_12 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 12 1 = true := by decide
private theorem ok2t_2_13 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 13 1 = true := by decide
private theorem ok2t_2_14 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 14 1 = true := by decide
private theorem ok2t_2_15 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 15 1 = true := by decide
private theorem ok2t_2_16 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 16 1 = true := by decide
private theorem ok2t_2_17 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 17 1 = true := by decide
private theorem ok2t_2_18 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 18 1 = true := by decide
private theorem ok2t_2_19 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 19 1 = true := by decide
private theorem ok2t_2_20 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 20 1 = true := by decide
private theorem ok2t_2_21 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 21 1 = true := by decide
private theorem ok2t_2_22 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 22 1 = true := by decide
private theorem ok2t_2_23 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 23 1 = true := by decide
private theorem ok2t_2_24 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 24 1 = true := by decide
private theorem ok2t_2_25 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 25 1 = true := by decide
private theorem ok2t_2_26 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 26 1 = true := by decide
private theorem ok2t_2_27 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 27 1 = true := by decide
private theorem ok2t_2_28 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 28 1 = true := by decide
private theorem ok2t_2_29 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 29 1 = true := by decide
private theorem ok2t_2_30 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 30 1 = true := by decide
private theorem ok2t_2_31 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 31 1 = true := by decide
private theorem ok2t_2_32 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 32 1 = true := by decide
private theorem ok2t_2_33 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 33 1 = true := by decide
private theorem ok2t_2_34 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 34 1 = true := by decide
private theorem ok2t_2_35 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 35 1 = true := by decide
private theorem ok2t_2_36 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 36 1 = true := by decide
private theorem ok2t_2_37 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 37 1 = true := by decide
private theorem ok2t_2_38 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 38 1 = true := by decide
private theorem ok2t_2_39 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 39 1 = true := by decide
private theorem ok2t_2_40 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 40 1 = true := by decide
private theorem ok2t_2_41 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 41 1 = true := by decide
private theorem ok2t_2_42 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 42 1 = true := by decide
private theorem ok2t_2_43 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 43 1 = true := by decide
private theorem ok2t_2_44 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 44 1 = true := by decide
private theorem ok2t_2_45 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 45 1 = true := by decide
private theorem ok2t_2_46 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 46 1 = true := by decide
private theorem ok2t_2_47 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 47 1 = true := by decide
private theorem ok2t_2_48 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 48 1 = true := by decide
private theorem ok2t_2_49 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 49 1 = true := by decide
private theorem ok2t_2_50 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 50 1 = true := by decide
private theorem ok2t_2_51 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 51 1 = true := by decide
private theorem ok2t_2_52 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 52 1 = true := by decide
private theorem ok2t_2_53 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 53 1 = true := by decide
private theorem ok2t_2_54 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 54 1 = true := by decide
private theorem ok2t_2_55 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 55 1 = true := by decide
private theorem ok2t_2_56 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 56 1 = true := by decide
private theorem ok2t_2_57 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 57 1 = true := by decide
private theorem ok2t_2_58 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 58 1 = true := by decide
private theorem ok2t_2_59 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 59 1 = true := by decide
private theorem ok2t_2_60 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 60 1 = true := by decide
private theorem ok2t_2_61 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 61 1 = true := by decide
private theorem ok2t_2_62 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 62 1 = true := by decide
private theorem ok2t_2_63 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 63 1 = true := by decide
private theorem ok2t_2_64 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 64 1 = true := by decide
private theorem ok2t_2_65 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 65 1 = true := by decide
private theorem ok2t_2_66 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 66 1 = true := by decide
private theorem ok2t_2_67 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 67 1 = true := by decide
private theorem ok2t_2_68 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 68 1 = true := by decide
private theorem ok2t_2_69 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 69 1 = true := by decide
private theorem ok2t_2_70 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 70 1 = true := by decide
private theorem ok2t_2_71 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 71 1 = true := by decide
private theorem ok2t_2_72 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 72 1 = true := by decide
private theorem ok2t_2_73 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 73 1 = true := by decide
private theorem ok2t_2_74 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 74 1 = true := by decide
private theorem ok2t_2_75 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 75 1 = true := by decide
private theorem ok2t_2_76 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 76 1 = true := by decide
private theorem ok2t_2_77 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 77 1 = true := by decide
private theorem ok2t_2_78 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 78 1 = true := by decide
private theorem ok2t_2_79 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 79 1 = true := by decide
private theorem ok2t_2_80 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 80 1 = true := by decide
private theorem ok2t_2_81 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 81 1 = true := by decide
private theorem ok2t_2_82 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 82 1 = true := by decide
private theorem ok2t_2_83 : h2cP3TriSlice bP2 bDT2 4 11 23 36 200 16 8 bH2 bG2 83 1 = true := by decide
private def bP3 : List Nat := [1,2,3,4,6,10,15]
private def bH3_0 : L2R := [[[(3,-18),(11,248),(33,-78),(41,280),(82,-81),(94,-87),(117,-21),(135,76),(142,44)],[(20,-373),(31,-190),(64,592),(104,299),(138,-32),(147,42)],[(5,286),(9,-87),(24,1040),(73,-214),(91,-383),(107,297),(124,42),(126,26),(143,5)],[(2,372),(14,265),(19,739),(79,-286),(95,288),(98,335),(116,-141)],[(34,101),(48,875),(97,554)],[(32,-204),(43,1069)],[(23,-179),(42,-440),(44,743),(89,239),(123,116)]],[[(6,85),(13,189),(25,412),(65,950)],[(3,420),(11,732),(33,-176),(41,-81),(82,155),(94,-511),(117,-65),(135,-56),(142,-43)],[(20,-488),(31,552),(64,952)],[(5,473),(9,484),(24,1180)],[(46,93),(52,1015)],[(10,1295)],[(36,35),(54,698),(85,-355),(108,278),(132,-33)]],[[(2,339),(14,330),(19,702),(79,-329),(95,341),(98,425),(116,-42),(129,-16),(146,20)],[(6,455),(13,1002),(25,448),(65,384),(93,-203),(102,-320),(115,-90),(122,119)],[(3,444),(11,121),(33,381),(41,-580),(82,98),(94,613)],[(20,386),(31,-593),(64,952)],[(21,464),(39,1079)],[(16,319),(40,374),(61,-364),(78,837)],[(38,-191),(57,992)]],[[(5,218),(9,129),(24,666),(73,57),(91,-593),(124,116)],[(2,716),(14,-49),(19,1223)],[(6,694),(13,65),(25,1180)],[(3,100),(11,143),(33,818),(41,294),(82,-23),(94,-516),(117,138)],[(18,315),(22,234),(47,-13),(53,1012)],[(0,399),(7,1382)],[(4,834),(15,648),(69,-256),(84,791)]],[[(1,498),(28,202),(62,75),(80,-568),(96,560)],[(35,316),(74,784),(90,-93),(136,-53)],[(12,289),(56,310),(83,-376),(137,-45)],[(30,540),(58,454),(67,-147),(103,468)],[(3,735),(11,-93),(33,-79),(41,-98),(82,48),(94,-44),(117,82),(135,20),(142,60)],[(46,-128),(52,-178),(66,942)],[(32,-119),(43,867),(70,-83),(71,127),(134,96)]],[[(4,156),(15,567),(69,-474),(84,191),(86,-299),(106,209),(112,218)],[(38,261),(57,712),(72,272),(131,101)],[(36,-254),(54,1012)],[(23,267),(44,1068)],[(35,1111)],[(3,625),(11,-143),(33,61),(82,-452),(94,96),(117,60),(135,91)],[(34,71),(48,1036)]],[[(0,397),(7,641),(17,-412),(50,-41),(88,-480),(92,68),(105,-249),(110,47),(114,179)],[(16,1253)],[(10,-66),(26,1167)],[(32,299),(43,890),(70,-532),(71,198),(134,90)],[(4,653),(15,1257)],[(1,1548)],[(3,556),(11,-95),(33,158),(41,333),(82,822)]]]
private def bH3_1 : L2R := [[[(2,82),(14,1269)],[(6,232),(13,-104),(25,21),(65,-297),(93,-107),(102,-93),(115,52),(122,-13),(128,109)],[(3,382),(11,717),(33,-177),(41,-87),(82,149),(94,-501),(117,53),(135,21)],[(20,-164),(31,785),(64,354),(104,-408),(138,-38),(147,-42)],[(21,-154),(39,47),(45,1058)],[(16,-125),(40,-253),(61,485),(78,229)],[(38,846),(57,-13),(72,-648),(131,-36)]],[[(5,584),(9,1323)],[(2,257),(14,860),(19,45),(79,-239),(95,-220),(98,-269),(116,70),(129,105)],[(6,120),(13,889),(25,10),(65,-177),(93,-137),(102,-335),(115,-120),(122,48),(128,-54),(141,-5)],[(3,643),(11,1285)],[(18,1230)],[(0,636),(7,677),(17,-158),(50,1028)],[(4,1458)]],[[(20,348),(31,1145)],[(5,106),(9,227),(24,608),(73,-236),(91,658)],[(2,426),(14,955),(19,484),(79,286),(95,-288),(98,-335),(116,141)],[(6,299),(13,365),(25,736),(65,-476),(93,244),(102,427),(115,68),(122,-35),(128,-56),(141,5)],[(68,-43),(76,882)],[(37,-37),(51,456),(100,519)],[(8,324),(27,1166)]],[[(29,-458),(59,409),(63,691),(99,-110),(157,5)],[(1,364),(28,448),(62,956)],[(35,41),(74,886)],[(12,1278)],[(6,422),(13,236),(25,176),(65,721),(93,88),(102,450),(115,-22),(128,-23),(141,61)],[(21,-145),(39,43),(45,1002),(151,22)],[(10,623),(26,-168),(49,-42),(60,847),(101,75)]],[[(8,1368)],[(4,597),(15,166),(69,-390),(84,-469),(86,-382),(106,-388),(112,-23),(127,12),(130,-21),(140,-7)],[(38,1079)],[(36,-336),(54,502),(85,759)],[(1,854),(28,1161)],[(6,746),(13,414),(25,-224),(65,-57),(93,-410),(102,416),(115,163)],[(46,1056)]],[[(37,-324),(51,425),(100,-209)],[(0,266),(7,323),(17,-7),(50,538),(88,-90),(92,-549),(105,-133),(110,-83),(114,-38),(145,-16)],[(16,372),(40,64),(61,963)],[(10,613),(26,239),(49,626),(60,-13),(101,519)],[(8,274),(27,690),(55,-240),(77,-209),(87,726)],[(29,114),(59,918),(63,22),(99,-26)],[(6,486),(13,265),(25,174),(65,318),(93,642)]]]
private def bH3_2 : L2R := [[[(20,678),(31,-459),(64,420),(104,-341),(138,70)],[(5,397),(9,753),(24,-140),(73,-214),(91,-383),(107,297),(124,42),(126,26),(143,5)],[(2,187),(14,-180),(19,49),(79,-266),(95,-121),(98,-156),(116,-28),(129,-89),(146,-20)],[(6,42),(13,1273)],[(68,-25),(76,419),(133,-18),(152,-10)],[(37,1093)],[(8,-437),(27,188),(55,837),(77,-329),(87,298),(113,-136)]],[[(3,564),(11,527),(33,1122)],[(20,1221)],[(5,447),(9,669),(24,-37),(73,-232),(91,-310),(107,402)],[(2,15),(14,210),(19,427),(79,834)],[(34,1112)],[(32,429),(43,145),(70,906)],[(23,470),(42,14),(44,-275),(89,710)]],[[(30,-26),(58,991)],[(29,503),(59,12),(63,953)],[(1,710),(28,397),(62,-200),(80,-345),(96,376),(109,31),(118,-84),(139,-52),(148,31)],[(35,185),(74,452),(90,664)],[(2,741),(14,-26),(19,-36),(79,-20),(95,-343),(98,-207),(116,-6),(129,-72),(146,43)],[(18,418),(22,407),(47,119),(53,-282),(75,883)],[(16,-381),(40,792),(61,-262),(78,470)]],[[(23,1187)],[(8,178),(27,-302),(55,1008)],[(4,626),(15,-237),(69,51),(84,404),(86,336),(106,437)],[(38,79),(57,257),(72,893)],[(29,1149)],[(2,476),(14,538),(19,-99),(79,52),(95,608)],[(39,-177),(45,22),(81,831)]],[[(32,653),(43,11),(70,-239),(71,-320),(134,-82)],[(37,827),(51,530),(100,-417)],[(0,180),(7,348),(17,-61),(50,577),(92,650)],[(16,169),(40,1077)],[(23,816),(42,-217),(44,-195),(89,98),(123,-38)],[(30,36),(58,-93),(67,930)],[(2,608),(14,355),(19,-33),(79,439),(95,-210),(98,547)]]]
private def bH3_3 : L2R := [[[(6,281),(13,336),(25,732),(65,-384),(93,203),(102,320),(115,90),(122,-119)],[(3,303),(11,-41),(33,945),(41,-87),(82,149),(94,-501),(117,53),(135,21)],[(20,592),(31,416),(64,-415),(104,449)],[(5,100),(9,211),(24,-197),(73,197),(91,-139),(107,-101),(124,-74),(126,26),(143,5)],[(46,95),(52,69),(66,-70),(111,220)],[(10,-30),(26,-340),(49,864),(60,68),(101,-347)],[(36,1093)]],[[(12,109),(56,997)],[(30,1147)],[(29,-692),(59,-222),(63,384),(99,546)],[(1,913),(28,-287),(62,201),(80,595),(96,354),(109,354)],[(5,774),(9,27),(24,363),(73,888)],[(68,86),(76,580),(133,97)],[(0,573),(7,600),(17,1240)]],[[(36,737),(54,452),(85,593),(108,-259),(132,100)],[(23,349),(42,1070)],[(8,22),(27,305),(55,503),(77,511),(87,-499),(113,192)],[(4,581),(15,126),(69,-194),(84,580),(86,305),(106,-329),(112,-170),(127,-24),(130,104)],[(30,30),(58,-161),(67,98),(103,-390),(125,115)],[(5,606),(9,150),(24,293),(73,-292),(91,468),(107,298),(124,93),(126,40),(143,18),(144,50)],[(18,-37),(22,-281),(47,1042)]],[[(10,-424),(26,359),(49,1035)],[(32,1127)],[(37,-169),(51,1027)],[(7,591),(17,88),(50,79),(88,725)],[(36,1033),(54,13),(85,27),(108,-79),(132,15),(150,23)],[(12,-103),(56,336),(83,822)],[(5,780),(9,-408),(24,51),(73,-285),(91,-136),(107,28),(124,11),(126,114)]]]
private def bH3_4 : L2R := [[[(8,-78),(27,-322),(55,-85),(77,869)],[(4,477),(15,386),(69,-233),(84,-78),(86,738),(106,-76),(112,-15),(127,19),(140,61)],[(38,-276),(57,-235),(72,94),(131,-90)],[(36,94),(54,-165),(85,-136),(108,382)],[(1,16),(28,35),(62,-86),(80,-132),(109,-6),(148,25),(155,7)],[(6,548),(13,275),(25,137),(65,639),(93,8),(102,483)],[(46,10),(52,-509),(66,799),(111,17),(120,118),(149,26)]],[[(0,1570)],[(16,-429),(40,-252),(61,-49),(78,341),(153,13)],[(10,-391),(26,267),(49,-192),(60,964)],[(32,-261),(43,-398),(70,-24),(71,905)],[(4,348),(15,330),(69,-151),(84,-7),(86,754)],[(1,385),(28,469),(62,-324),(80,832)],[(3,1463)]],[[(68,927)],[(18,-221),(22,1197)],[(21,1207)],[(46,-21),(52,-476),(66,829),(111,58),(120,126)],[(0,654),(7,-141),(17,120),(50,72),(88,38),(92,285),(105,-321),(110,226)],[(8,-534),(27,95),(55,-56),(77,540),(87,495),(113,128),(154,9)],[(1,669),(28,-131),(62,-47),(80,-331),(96,-516),(109,-122),(118,110),(139,68)]]]
private def bH3_5 : L2R := [[[(18,-136),(22,-106),(47,888),(53,-468),(75,-195),(119,134)],[(21,229),(39,-350),(45,-113),(81,425)],[(46,943),(52,-211),(66,11),(111,42),(120,-47),(149,-10)],[(34,258),(48,609),(97,-470),(121,123)],[(16,-405),(40,-238),(61,-49),(78,325),(153,-10),(156,5)],[(4,131),(15,85),(69,-95),(86,51),(106,-116),(112,-36),(127,111)],[(35,645),(74,-65),(90,5),(136,78)]],[[(5,1452)],[(2,1528)],[(6,1443)],[(3,909),(11,188),(33,43),(41,1071)],[(18,88),(22,618),(47,635),(53,-143),(75,-780),(119,81)],[(0,611),(7,33),(17,-184),(50,36),(88,216),(92,-137),(105,448)],[(4,329),(15,229),(69,917)]]]
private def bH3_6 : L2R := [[[(12,246),(56,-141),(83,550),(137,76)],[(30,154),(58,-382),(67,879),(103,139),(125,-39)],[(29,-44),(59,969)],[(1,849),(28,-181),(62,-27),(80,-272),(96,-482),(109,-95),(118,135)],[(5,874),(9,-357),(24,75),(73,-112),(91,-145),(107,15),(126,87),(143,57)],[(68,568),(76,-262),(133,71),(152,15)],[(0,-18),(7,28),(17,154),(50,-22),(88,-110),(92,-47),(105,49),(110,-30),(145,45)]]]
private def bH3 : L2M := [bH3_0,bH3_1,bH3_2,bH3_3,bH3_4,bH3_5,bH3_6]
private def bG3 : L2M := [[[[(16,-1090),(33,-225),(38,-179),(49,269),(67,740)],[(26,-192),(43,999)],[(28,142),(35,-530),(41,412),(60,823)],[(30,-228),(36,167),(53,-367),(61,817)],[(0,2516),(46,975)],[(8,1906),(27,1218)],[(6,2721),(34,1135)]],[[(28,24),(35,1108)],[(30,1197)],[(11,1399),(29,1198)],[(42,-73),(63,799)],[(7,6758)],[(2,7723)]],[[(11,1403),(29,-338),(51,-270),(56,880)],[(16,1026),(33,1151)],[(13,5952)],[(14,5480)],[(3,7640)]],[[(26,-204),(43,-236),(52,120),(54,917)],[(1,8675)],[(4,-5701),(25,-128),(31,1175)],[(5,1291),(17,3696),(40,1010)]],[[(7,4028),(20,283),(37,1047)],[(6,1165),(34,-42),(48,959)],[(18,-9),(62,803)]],[[(24,1258)],[(30,126),(36,1061)]],[[(1,-4835),(10,1064),(32,1159)]]],[[[(30,-233),(36,8),(53,-254),(61,165),(68,-16),(72,703)],[(11,2521),(29,-273),(51,939)],[(16,1024),(33,-246),(38,1024)],[(13,59),(69,729)],[(14,3947),(19,1612)],[(3,3731),(58,180),(64,799)]],[[(16,2124),(33,-175),(38,-307),(49,956)],[(26,1223)],[(1,5474),(10,6260)],[(4,-1979),(25,616),(31,171),(74,689)],[(5,-2252),(17,2669),(40,340),(83,544)]],[[(28,-477),(35,122),(41,1008)],[(15,5229)],[(12,5986)],[(9,6492)]],[[(14,599),(19,227),(47,968)],[(2,6782),(21,18),(39,1015)],[(70,727)]],[[(18,1948)],[(11,6065)]],[[(15,1307),(55,142),(81,626)]]],[[[(26,-77),(43,-92),(52,-100),(54,327),(73,693)],[(28,1208)],[(15,5070),(55,882)],[(12,2441),(23,287),(57,-431),(75,683)],[(9,3660),(65,775)]],[[(30,-221),(36,16),(53,924)],[(0,10053)],[(8,6693)],[(6,6922)]],[[(4,7360)],[(3,2250),(58,835)],[(59,101),(82,560)]],[[(70,228),(76,666)],[(16,4776)]],[[(0,276),(46,-17),(71,724)]]],[[[(11,-1141),(29,-158),(51,188),(56,-94),(66,754)],[(42,1001)],[(7,4220),(20,1370)],[(2,1583),(21,-5),(39,53),(79,628)]],[[(12,4596),(23,1315)],[(5,7093)],[(22,-37),(45,988)]],[[(59,829)],[(26,64),(43,113),(52,931)]],[[(42,207),(50,947)]]],[[[(2,1026),(21,1356)],[(18,268),(44,998)],[(11,1221),(51,156),(56,68),(66,-104),(80,627)]],[[(30,43),(36,62),(53,38),(61,20),(68,736)],[(1,1156),(10,3803),(32,58),(78,629)]],[[(12,638),(23,113),(57,839)]]],[[[(13,383),(69,-33),(77,660)],[(4,-6593),(25,1227)]],[[(5,-2783),(17,4423)]]],[[[(22,1321)]]]]
private theorem ok2s_3 : (sp4Sorted bH3 && sp4Sorted bG3) = true := by decide
private def bDT3 : List (List Nat) := mkDiffTbl bP3
private theorem ok2t_3_0 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 0 1 = true := by decide
private theorem ok2t_3_1 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 1 1 = true := by decide
private theorem ok2t_3_2 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 2 1 = true := by decide
private theorem ok2t_3_3 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 3 1 = true := by decide
private theorem ok2t_3_4 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 4 1 = true := by decide
private theorem ok2t_3_5 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 5 1 = true := by decide
private theorem ok2t_3_6 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 6 1 = true := by decide
private theorem ok2t_3_7 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 7 1 = true := by decide
private theorem ok2t_3_8 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 8 1 = true := by decide
private theorem ok2t_3_9 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 9 1 = true := by decide
private theorem ok2t_3_10 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 10 1 = true := by decide
private theorem ok2t_3_11 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 11 1 = true := by decide
private theorem ok2t_3_12 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 12 1 = true := by decide
private theorem ok2t_3_13 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 13 1 = true := by decide
private theorem ok2t_3_14 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 14 1 = true := by decide
private theorem ok2t_3_15 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 15 1 = true := by decide
private theorem ok2t_3_16 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 16 1 = true := by decide
private theorem ok2t_3_17 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 17 1 = true := by decide
private theorem ok2t_3_18 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 18 1 = true := by decide
private theorem ok2t_3_19 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 19 1 = true := by decide
private theorem ok2t_3_20 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 20 1 = true := by decide
private theorem ok2t_3_21 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 21 1 = true := by decide
private theorem ok2t_3_22 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 22 1 = true := by decide
private theorem ok2t_3_23 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 23 1 = true := by decide
private theorem ok2t_3_24 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 24 1 = true := by decide
private theorem ok2t_3_25 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 25 1 = true := by decide
private theorem ok2t_3_26 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 26 1 = true := by decide
private theorem ok2t_3_27 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 27 1 = true := by decide
private theorem ok2t_3_28 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 28 1 = true := by decide
private theorem ok2t_3_29 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 29 1 = true := by decide
private theorem ok2t_3_30 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 30 1 = true := by decide
private theorem ok2t_3_31 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 31 1 = true := by decide
private theorem ok2t_3_32 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 32 1 = true := by decide
private theorem ok2t_3_33 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 33 1 = true := by decide
private theorem ok2t_3_34 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 34 1 = true := by decide
private theorem ok2t_3_35 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 35 1 = true := by decide
private theorem ok2t_3_36 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 36 1 = true := by decide
private theorem ok2t_3_37 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 37 1 = true := by decide
private theorem ok2t_3_38 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 38 1 = true := by decide
private theorem ok2t_3_39 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 39 1 = true := by decide
private theorem ok2t_3_40 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 40 1 = true := by decide
private theorem ok2t_3_41 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 41 1 = true := by decide
private theorem ok2t_3_42 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 42 1 = true := by decide
private theorem ok2t_3_43 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 43 1 = true := by decide
private theorem ok2t_3_44 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 44 1 = true := by decide
private theorem ok2t_3_45 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 45 1 = true := by decide
private theorem ok2t_3_46 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 46 1 = true := by decide
private theorem ok2t_3_47 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 47 1 = true := by decide
private theorem ok2t_3_48 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 48 1 = true := by decide
private theorem ok2t_3_49 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 49 1 = true := by decide
private theorem ok2t_3_50 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 50 1 = true := by decide
private theorem ok2t_3_51 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 51 1 = true := by decide
private theorem ok2t_3_52 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 52 1 = true := by decide
private theorem ok2t_3_53 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 53 1 = true := by decide
private theorem ok2t_3_54 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 54 1 = true := by decide
private theorem ok2t_3_55 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 55 1 = true := by decide
private theorem ok2t_3_56 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 56 1 = true := by decide
private theorem ok2t_3_57 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 57 1 = true := by decide
private theorem ok2t_3_58 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 58 1 = true := by decide
private theorem ok2t_3_59 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 59 1 = true := by decide
private theorem ok2t_3_60 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 60 1 = true := by decide
private theorem ok2t_3_61 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 61 1 = true := by decide
private theorem ok2t_3_62 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 62 1 = true := by decide
private theorem ok2t_3_63 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 63 1 = true := by decide
private theorem ok2t_3_64 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 64 1 = true := by decide
private theorem ok2t_3_65 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 65 1 = true := by decide
private theorem ok2t_3_66 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 66 1 = true := by decide
private theorem ok2t_3_67 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 67 1 = true := by decide
private theorem ok2t_3_68 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 68 1 = true := by decide
private theorem ok2t_3_69 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 69 1 = true := by decide
private theorem ok2t_3_70 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 70 1 = true := by decide
private theorem ok2t_3_71 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 71 1 = true := by decide
private theorem ok2t_3_72 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 72 1 = true := by decide
private theorem ok2t_3_73 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 73 1 = true := by decide
private theorem ok2t_3_74 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 74 1 = true := by decide
private theorem ok2t_3_75 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 75 1 = true := by decide
private theorem ok2t_3_76 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 76 1 = true := by decide
private theorem ok2t_3_77 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 77 1 = true := by decide
private theorem ok2t_3_78 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 78 1 = true := by decide
private theorem ok2t_3_79 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 79 1 = true := by decide
private theorem ok2t_3_80 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 80 1 = true := by decide
private theorem ok2t_3_81 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 81 1 = true := by decide
private theorem ok2t_3_82 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 82 1 = true := by decide
private theorem ok2t_3_83 : h2cP3TriSlice bP3 bDT3 4 55 112 178 1000 16 8 bH3 bG3 83 1 = true := by decide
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  refine ⟨?_, ?_⟩
  ·
    intro g hg
    have hb := l2p3_slice_bound bP2 bDT2 4 11 23 36 200 16 8 1 84 55 115 180 bH2 bG2
      rfl (by decide) (by decide) ok2s_2 (fun j hj => match j with
        | 0 => ok2t_2_0
        | 1 => ok2t_2_1
        | 2 => ok2t_2_2
        | 3 => ok2t_2_3
        | 4 => ok2t_2_4
        | 5 => ok2t_2_5
        | 6 => ok2t_2_6
        | 7 => ok2t_2_7
        | 8 => ok2t_2_8
        | 9 => ok2t_2_9
        | 10 => ok2t_2_10
        | 11 => ok2t_2_11
        | 12 => ok2t_2_12
        | 13 => ok2t_2_13
        | 14 => ok2t_2_14
        | 15 => ok2t_2_15
        | 16 => ok2t_2_16
        | 17 => ok2t_2_17
        | 18 => ok2t_2_18
        | 19 => ok2t_2_19
        | 20 => ok2t_2_20
        | 21 => ok2t_2_21
        | 22 => ok2t_2_22
        | 23 => ok2t_2_23
        | 24 => ok2t_2_24
        | 25 => ok2t_2_25
        | 26 => ok2t_2_26
        | 27 => ok2t_2_27
        | 28 => ok2t_2_28
        | 29 => ok2t_2_29
        | 30 => ok2t_2_30
        | 31 => ok2t_2_31
        | 32 => ok2t_2_32
        | 33 => ok2t_2_33
        | 34 => ok2t_2_34
        | 35 => ok2t_2_35
        | 36 => ok2t_2_36
        | 37 => ok2t_2_37
        | 38 => ok2t_2_38
        | 39 => ok2t_2_39
        | 40 => ok2t_2_40
        | 41 => ok2t_2_41
        | 42 => ok2t_2_42
        | 43 => ok2t_2_43
        | 44 => ok2t_2_44
        | 45 => ok2t_2_45
        | 46 => ok2t_2_46
        | 47 => ok2t_2_47
        | 48 => ok2t_2_48
        | 49 => ok2t_2_49
        | 50 => ok2t_2_50
        | 51 => ok2t_2_51
        | 52 => ok2t_2_52
        | 53 => ok2t_2_53
        | 54 => ok2t_2_54
        | 55 => ok2t_2_55
        | 56 => ok2t_2_56
        | 57 => ok2t_2_57
        | 58 => ok2t_2_58
        | 59 => ok2t_2_59
        | 60 => ok2t_2_60
        | 61 => ok2t_2_61
        | 62 => ok2t_2_62
        | 63 => ok2t_2_63
        | 64 => ok2t_2_64
        | 65 => ok2t_2_65
        | 66 => ok2t_2_66
        | 67 => ok2t_2_67
        | 68 => ok2t_2_68
        | 69 => ok2t_2_69
        | 70 => ok2t_2_70
        | 71 => ok2t_2_71
        | 72 => ok2t_2_72
        | 73 => ok2t_2_73
        | 74 => ok2t_2_74
        | 75 => ok2t_2_75
        | 76 => ok2t_2_76
        | 77 => ok2t_2_77
        | 78 => ok2t_2_78
        | 79 => ok2t_2_79
        | 80 => ok2t_2_80
        | 81 => ok2t_2_81
        | 82 => ok2t_2_82
        | 83 => ok2t_2_83
        | _ + 84 => by omega) g hg
    have hlt : ∀ p ∈ bP2, p < 25 := by decide
    have hltA : ∀ p ∈ bP2.take 4, p < 25 := fun p hp => hlt p (List.mem_of_mem_take hp)
    have hAeq : (Finset.univ.filter fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP2.take 4) = setOfPts (bP2.take 4) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setOfPts_iff _ hltA]; rfl
    dsimp only at hb ⊢
    change (55 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP2.take 4), ‖g x‖ ^ 2) ^ 2 +
      2 * (115 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP2.take 4), ‖g x‖ ^ 2) *
        (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP2.take 4), ‖g x‖ ^ 2) +
      (180 / 1000 : ℝ) * (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP2.take 4), ‖g x‖ ^ 2) ^ 2 ≤
      extraG g + (1 / 4 : ℝ) * Bval g
    rw [hAeq]; exact hb
  ·
    intro g hg
    have hb := l2p3_slice_bound bP3 bDT3 4 55 112 178 1000 16 8 1 84 55 112 178 bH3 bG3
      rfl (by decide) (by decide) ok2s_3 (fun j hj => match j with
        | 0 => ok2t_3_0
        | 1 => ok2t_3_1
        | 2 => ok2t_3_2
        | 3 => ok2t_3_3
        | 4 => ok2t_3_4
        | 5 => ok2t_3_5
        | 6 => ok2t_3_6
        | 7 => ok2t_3_7
        | 8 => ok2t_3_8
        | 9 => ok2t_3_9
        | 10 => ok2t_3_10
        | 11 => ok2t_3_11
        | 12 => ok2t_3_12
        | 13 => ok2t_3_13
        | 14 => ok2t_3_14
        | 15 => ok2t_3_15
        | 16 => ok2t_3_16
        | 17 => ok2t_3_17
        | 18 => ok2t_3_18
        | 19 => ok2t_3_19
        | 20 => ok2t_3_20
        | 21 => ok2t_3_21
        | 22 => ok2t_3_22
        | 23 => ok2t_3_23
        | 24 => ok2t_3_24
        | 25 => ok2t_3_25
        | 26 => ok2t_3_26
        | 27 => ok2t_3_27
        | 28 => ok2t_3_28
        | 29 => ok2t_3_29
        | 30 => ok2t_3_30
        | 31 => ok2t_3_31
        | 32 => ok2t_3_32
        | 33 => ok2t_3_33
        | 34 => ok2t_3_34
        | 35 => ok2t_3_35
        | 36 => ok2t_3_36
        | 37 => ok2t_3_37
        | 38 => ok2t_3_38
        | 39 => ok2t_3_39
        | 40 => ok2t_3_40
        | 41 => ok2t_3_41
        | 42 => ok2t_3_42
        | 43 => ok2t_3_43
        | 44 => ok2t_3_44
        | 45 => ok2t_3_45
        | 46 => ok2t_3_46
        | 47 => ok2t_3_47
        | 48 => ok2t_3_48
        | 49 => ok2t_3_49
        | 50 => ok2t_3_50
        | 51 => ok2t_3_51
        | 52 => ok2t_3_52
        | 53 => ok2t_3_53
        | 54 => ok2t_3_54
        | 55 => ok2t_3_55
        | 56 => ok2t_3_56
        | 57 => ok2t_3_57
        | 58 => ok2t_3_58
        | 59 => ok2t_3_59
        | 60 => ok2t_3_60
        | 61 => ok2t_3_61
        | 62 => ok2t_3_62
        | 63 => ok2t_3_63
        | 64 => ok2t_3_64
        | 65 => ok2t_3_65
        | 66 => ok2t_3_66
        | 67 => ok2t_3_67
        | 68 => ok2t_3_68
        | 69 => ok2t_3_69
        | 70 => ok2t_3_70
        | 71 => ok2t_3_71
        | 72 => ok2t_3_72
        | 73 => ok2t_3_73
        | 74 => ok2t_3_74
        | 75 => ok2t_3_75
        | 76 => ok2t_3_76
        | 77 => ok2t_3_77
        | 78 => ok2t_3_78
        | 79 => ok2t_3_79
        | 80 => ok2t_3_80
        | 81 => ok2t_3_81
        | 82 => ok2t_3_82
        | 83 => ok2t_3_83
        | _ + 84 => by omega) g hg
    have hlt : ∀ p ∈ bP3, p < 25 := by decide
    have hltA : ∀ p ∈ bP3.take 4, p < 25 := fun p hp => hlt p (List.mem_of_mem_take hp)
    have hAeq : (Finset.univ.filter fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP3.take 4) = setOfPts (bP3.take 4) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setOfPts_iff _ hltA]; rfl
    dsimp only at hb ⊢
    change (55 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP3.take 4), ‖g x‖ ^ 2) ^ 2 +
      2 * (112 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP3.take 4), ‖g x‖ ^ 2) *
        (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP3.take 4), ‖g x‖ ^ 2) +
      (178 / 1000 : ℝ) * (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP3.take 4), ‖g x‖ ^ 2) ^ 2 ≤
      extraG g + (1 / 4 : ℝ) * Bval g
    rw [hAeq]; exact hb
end P3ShiftH3S1T2U3G2
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 :=
  P3ShiftH3S1T2U3G2.solution_aux
