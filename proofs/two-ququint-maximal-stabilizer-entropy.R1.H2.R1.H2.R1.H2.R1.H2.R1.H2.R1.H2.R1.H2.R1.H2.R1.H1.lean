import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace P3ShiftH2S2T2U2G1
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
private def bP0 : List Nat := [1,3,4,6,8,10,11,15]
private def bH0_0 : L2R := [[[(6,104),(19,77),(52,75),(65,-22),(119,41),(125,-7),(150,-195),(156,-9),(186,83),(200,-25),(215,12),(221,-28)],[(7,221),(24,170),(62,446),(103,-87),(111,-351),(137,179),(146,-129),(160,186)],[(1,304),(11,179),(41,112),(105,49),(107,448),(124,80),(131,250),(145,128),(164,-26),(193,17)],[(30,65),(57,365),(100,-327),(110,-178),(121,460),(182,22),(206,71)],[(0,-39),(14,-203),(18,-70),(40,-204),(66,553),(68,-37),(74,-119),(109,-341),(180,-31),(220,34)],[(32,-91),(33,530),(51,361),(70,68),(77,-228),(92,82),(178,-42),(189,-21)],[(44,-16),(71,-71),(87,-434),(113,235),(138,91),(157,-76),(234,-6)],[(12,81),(37,-182),(64,5),(80,692),(94,247),(112,55),(155,-45)]],[[(1,145),(11,285),(41,107),(105,71),(107,613)],[(6,190),(19,391),(52,168),(65,-156),(119,-246),(125,212),(150,217)],[(49,476),(98,249),(102,-205),(130,279),(188,106)],[(45,430),(63,-118),(89,473),(176,15),(187,58),(212,-21)],[(30,333),(57,440),(100,-418),(110,238),(121,350),(182,129)],[(43,285),(47,485),(54,-94),(83,-332),(106,256),(120,297),(148,5),(190,97),(227,18)],[(46,-38),(59,338),(88,-130),(99,-355),(142,173),(192,9),(210,-15),(231,13)],[(48,-18),(75,-189),(78,425),(129,479)]],[[(7,187),(24,213),(62,378),(103,-317),(111,-417),(137,118),(146,-61),(160,110),(179,-10),(211,-12)],[(26,150),(36,-324),(56,412),(85,-45),(96,-423),(114,398),(149,222)],[(6,223),(19,269),(52,-303),(65,169),(119,-159),(125,-313),(150,-80),(156,70),(186,-83),(200,12),(215,-16),(221,32)],[(0,368),(14,-290),(18,10),(40,61),(66,454),(68,-96),(74,-50),(109,-536),(175,135)],[(27,226),(28,43),(38,866)],[(2,1067)],[(43,-104),(47,832)],[(5,555),(13,216),(73,419),(95,-55),(97,631)]],[[(10,385),(20,-63),(35,-100),(67,187),(108,54),(116,87),(135,425)],[(25,-270),(58,490),(79,-347),(81,-255),(84,286),(169,45),(183,30)],[(4,1054)],[(6,161),(19,-131),(52,440),(65,304),(119,-181),(125,-343),(150,-27),(156,197)],[(7,545),(24,243),(62,787)],[(27,157),(28,-247),(38,150),(60,620),(86,-379),(118,125),(174,70),(202,53)],[(30,-210),(57,544),(100,-72),(110,149),(121,552)],[(32,48),(33,886)]],[[(4,303),(9,116),(15,-11),(42,-101),(93,-86),(128,484)],[(10,615),(20,437),(35,55),(67,202),(116,575)],[(16,234),(50,-320),(72,762)],[(1,540),(11,171),(41,503),(105,31),(107,386),(124,259),(131,295),(145,171),(164,5),(193,99)],[(6,277),(19,82),(52,145),(65,314),(119,228),(125,491)],[(0,-116),(14,11),(18,-199),(40,-251),(66,780)],[(45,85),(63,-27),(126,248),(187,38),(212,33),(232,11)],[(43,-171),(47,432),(54,-162),(83,-192),(106,141),(120,453),(148,29),(190,104)]],[[(5,133),(13,157),(73,-109),(95,14),(97,621),(132,-39),(144,24),(167,-14),(201,48),(216,-10),(225,-10),(229,14)],[(21,348),(23,405),(31,35),(39,338),(55,-48),(91,187),(104,620)],[(12,-116),(37,302),(64,-68),(80,742)],[(16,-329),(50,384),(72,655),(136,7),(154,65),(177,134)],[(4,783),(9,509),(15,96),(42,-61),(93,-267),(128,-31),(134,-223),(143,57),(153,-19),(170,32),(172,31),(205,-10),(233,10)],[(6,481),(19,17),(52,-13),(65,-248),(119,209),(125,-117),(150,122),(156,-65),(200,56),(215,-6),(221,17),(236,-5)],[(49,-48),(98,630)],[(30,-30),(57,798)]],[[(3,544),(22,156),(90,126),(101,111),(133,-30),(141,331)],[(48,832)],[(21,25),(23,922)],[(10,479),(20,207),(35,227),(67,779)],[(25,-309),(58,-116),(79,60),(81,43),(84,705)],[(26,915)],[(6,345),(19,342),(52,236),(65,311),(119,558)],[(27,914)]],[[(2,405),(8,229),(17,-67),(34,95),(76,-75),(122,144),(140,-62),(147,241)],[(46,-97),(59,794)],[(32,-230),(33,226),(51,824)],[(5,298),(13,606),(73,175),(95,-348),(97,497),(132,-110),(144,65),(158,-60),(167,88),(201,88)],[(21,98),(23,341),(31,-215),(39,-360),(55,-194),(91,679)],[(10,993)],[(16,-238),(50,-163),(72,288),(136,381)],[(6,386),(19,17),(52,-29),(65,319),(119,-250),(125,297),(150,8),(156,-14),(186,38),(200,-66),(221,-16),(236,7)]]]
private def bH0_1 : L2R := [[[(49,828)],[(1,109),(11,-61),(41,21),(105,-100),(107,-79),(124,-27),(131,114),(145,20),(164,43),(193,63),(199,39)],[(26,-193),(36,-58),(56,21),(85,419),(96,-50),(114,-348),(149,-73),(209,61)],[(29,-112),(61,129),(69,414),(117,-217),(127,125),(151,212)],[(45,496),(63,23),(89,485),(126,-315),(176,-22),(187,86),(212,50)],[(44,494),(71,15),(87,-502),(113,95),(138,223),(157,-53),(226,-11),(234,8)],[(2,415),(8,118),(17,71),(34,154),(76,165),(122,535)],[(3,331),(22,354),(90,-25),(101,622)]],[[(6,364),(19,935)],[(7,297),(24,331),(62,186),(103,319),(111,-69),(137,-276),(146,-122),(160,42),(179,44),(211,40),(222,23)],[(1,477),(11,59),(41,138),(105,-283),(107,-121),(124,87),(131,211),(145,252)],[(30,107),(57,-380),(100,-102),(110,598)],[(0,404),(14,-67),(18,-209),(40,854)],[(32,303),(33,139),(51,-16),(70,-133),(77,133),(92,670)],[(44,835)],[(12,962)]],[[(4,492),(9,133),(15,411),(42,197),(93,657)],[(10,251),(20,227),(35,391),(67,-96),(108,210),(116,20),(135,20),(139,-236),(159,188)],[(16,276),(50,30),(72,-303),(136,166),(154,207)],[(1,318),(11,255),(41,281),(105,-49),(107,-71),(124,-149),(131,458)],[(6,387),(19,341),(52,820)],[(0,239),(14,956)],[(45,834)],[(43,839)]],[[(16,943)],[(4,8),(9,51),(15,423),(42,94),(93,275),(128,-41),(134,-210),(143,290)],[(53,111),(82,288),(115,176),(123,465),(162,-95),(197,92)],[(49,556),(98,-273),(102,18),(130,453),(188,7),(194,96)],[(1,148),(11,-46),(41,437),(105,53),(124,306),(131,-112),(145,74),(164,127),(193,30),(199,89)],[(30,903)],[(29,-120),(61,134),(69,769)],[(44,412),(71,211),(87,-445),(113,-248),(138,362)]],[[(12,213),(37,869)],[(5,255),(13,304),(73,-70),(95,331),(97,-48),(132,-190),(144,20),(158,-5),(201,-37)],[(48,-62),(75,33),(78,751)],[(53,136),(82,170),(115,-185),(123,504)],[(16,178),(50,828)],[(1,229),(11,425),(41,-225),(105,-125),(107,33),(124,289),(131,75),(145,17),(164,-73),(193,-16),(199,-7)],[(26,-56),(36,-55),(56,-181),(85,703)],[(45,371),(63,-89),(89,694)]],[[(21,-220),(23,357),(31,-69),(39,-210),(55,338),(91,-446),(104,-459),(152,212)],[(3,260),(22,41),(90,187),(101,455),(133,-158),(141,-34),(161,182)],[(5,393),(13,551),(73,342),(95,646)],[(4,242),(9,301),(15,944)],[(10,275),(20,245),(35,876)],[(7,461),(24,515),(62,22),(103,620)],[(1,283),(11,110),(41,-11),(105,-132),(107,135),(124,-228),(131,-251),(145,-128),(164,176)],[(0,-76),(14,96),(18,-143),(40,-28),(66,-82),(68,71),(74,760)]],[[(32,-130),(33,-165),(51,286),(70,77),(77,753)],[(2,406),(8,35),(17,51),(34,115),(76,195),(122,450),(140,174),(147,-26),(163,116),(168,-46),(173,-12),(218,-23)],[(43,361),(47,-222),(54,223),(83,-234),(106,613)],[(12,169),(37,156),(64,264),(80,37),(94,652)],[(5,175),(13,956)],[(4,288),(9,88),(15,526),(42,716),(93,37),(128,34),(134,-101),(143,108),(153,8),(170,65),(172,51),(205,12),(233,6)],[(53,73),(82,721)],[(1,324),(11,157),(41,48),(105,617)]]]
private def bH0_2 : L2R := [[[(26,-134),(36,29),(56,336),(85,-79),(96,-610),(114,25),(149,151),(209,-22)],[(49,123),(98,279),(102,436),(130,-259),(188,-88),(194,-47)],[(7,78),(24,13),(62,65),(103,147),(111,21),(137,33),(146,-52),(160,54),(179,-73),(211,-22),(222,-16)],[(27,-263),(28,-76),(38,533),(60,77),(86,74),(118,112),(174,124),(202,-21),(223,15)],[(29,-102),(61,562),(69,8),(117,373),(127,218),(151,-103),(184,32),(198,91)],[(46,-84),(59,-16),(88,-195),(99,62),(142,283),(192,12),(210,-14)],[(32,492),(33,-49),(51,30),(70,-169),(77,-140),(92,550),(178,-15),(189,23)],[(21,-270),(23,-11),(31,-90),(39,619),(55,-205),(91,168),(104,-310),(152,-131),(166,-22),(171,60),(207,-6)]],[[(25,285),(58,796)],[(53,108),(82,-253),(115,576)],[(10,49),(20,511),(35,-18),(67,72),(108,-14),(116,-399),(135,-95),(139,-10),(159,-25),(165,168)],[(7,127),(24,110),(62,404),(103,209),(111,279),(137,-260),(146,-5),(160,42),(179,-97),(211,-37),(222,-24),(238,6)],[(26,-272),(36,9),(56,806)],[(29,-147),(61,506),(69,-162),(117,373),(127,393),(151,-129),(184,-88),(198,49),(230,13)],[(0,1098)],[(2,779),(17,19),(34,562),(76,-144),(122,-30),(140,-207),(163,57),(168,156)]],[[(10,299),(20,934)],[(25,916)],[(4,210),(9,292),(15,-206),(42,247),(93,223),(128,7),(134,-314),(143,89),(153,-30),(170,152)],[(6,526),(19,390),(52,-22),(65,783)],[(7,254),(24,239),(62,11),(103,-312),(111,316),(137,93),(146,245)],[(27,-309),(28,-320),(38,430),(60,-72),(86,468),(118,338),(174,67),(202,8),(223,29)],[(30,501),(57,-137),(100,626)],[(32,893)]],[[(21,48),(23,-75),(31,-112),(39,862)],[(3,1064)],[(5,263),(13,-41),(73,761)],[(4,215),(9,1001)],[(10,404),(20,559),(35,60),(67,-357),(108,317),(116,-332),(135,96),(159,65),(165,8),(181,10),(196,-30),(219,35)],[(7,434),(24,-144),(62,36),(103,155),(111,210),(137,368)],[(1,351),(11,964)],[(0,241),(14,-407),(18,244),(40,118),(66,-91),(68,770)]],[[(48,210),(75,754)],[(12,381),(37,-294),(64,151),(80,182),(94,-386),(112,423),(155,111),(203,23)],[(3,416),(22,128),(90,-162),(101,-264),(133,-205),(141,-255),(185,-32),(204,-14),(208,-32),(213,23)],[(25,676),(58,104),(79,334),(81,108),(84,374),(169,154)],[(53,559),(82,-221),(115,-145),(123,48),(162,35),(197,38),(228,-7),(239,6)],[(49,-19),(98,93),(102,621)],[(7,185),(24,389),(62,-130),(103,128),(111,-193),(137,223),(146,203),(160,31),(179,131)],[(29,254),(61,790)]],[[(46,-256),(59,379),(88,-302),(99,349),(142,314)],[(44,225),(71,-59),(87,700)],[(2,421),(8,-208),(17,111),(34,-12),(76,-29),(122,-235),(140,83),(147,-154),(163,-53),(168,49),(173,-24),(218,38)],[(21,-44),(23,-59),(31,-292),(39,456),(55,67),(91,426),(104,-403),(152,29),(166,50),(171,43),(207,53)],[(3,662),(22,524),(90,-315),(101,74),(133,120),(141,51),(161,-88),(185,115)],[(25,204),(58,244),(79,748)],[(4,339),(9,442),(15,-81),(42,840)],[(7,503),(24,71),(62,-190),(103,-55),(111,-57),(137,-316),(146,-55),(160,-35),(179,79),(211,52)]]]
private def bH0_3 : L2R := [[[(3,201),(22,444),(90,200),(101,-116),(133,-98),(141,-96),(161,83),(185,-9),(204,-31),(208,-43),(213,-25)],[(48,-183),(75,383),(78,187),(129,223),(195,94)],[(21,379),(23,44),(31,368),(39,44),(55,-243),(91,-36),(104,-242),(152,17),(166,-42),(171,148)],[(10,39),(20,145),(35,33),(67,69),(108,32),(116,-8),(135,-27),(139,-153),(159,30),(165,63),(181,31),(196,93)],[(25,-179),(58,659),(79,-257),(81,82),(84,32),(169,-16),(183,120)],[(26,-101),(36,-44),(56,398),(85,68),(96,638)],[(6,148),(19,-104),(52,644),(65,166),(119,10),(125,-287),(150,-48),(156,104),(186,40),(200,-72),(215,44)],[(27,-183),(28,87),(38,-56),(60,613),(86,-377),(118,-130),(174,18),(202,86)]],[[(21,45),(23,-126),(31,895)],[(3,486),(22,587),(90,679)],[(5,1045)],[(4,301),(9,81),(15,56),(42,-118),(93,98),(128,-179),(134,430)],[(10,85),(20,255),(35,79),(67,-241),(108,-181),(116,460),(135,-52),(139,222),(165,-29),(181,129)],[(7,413),(24,266),(62,469),(103,86),(111,598)],[(1,322),(11,320),(41,848)],[(0,254),(14,87),(18,-194),(40,-505),(66,208),(68,385),(74,9),(109,477),(175,-11),(180,99),(220,31),(237,7)]],[[(2,229),(8,418),(17,-104),(34,884)],[(46,832)],[(32,-251),(33,58),(51,-35),(70,582),(77,-128),(92,338),(178,133)],[(5,451),(13,16),(73,-80),(95,-163),(97,-47),(132,85),(144,280)],[(21,925)],[(10,360),(20,98),(35,-98),(67,-127),(108,611)],[(16,5),(50,709),(72,118),(136,-209),(154,158),(177,102),(191,5),(217,39)],[(6,736),(52,358),(65,190),(119,-36),(125,-314),(150,-133),(156,46),(186,110)]],[[(44,-164),(71,546),(87,36),(113,142),(138,-145),(157,142),(226,19)],[(43,318),(47,88),(54,40),(83,706)],[(46,558),(59,41),(88,240),(99,344),(142,148),(192,10),(210,60)],[(3,21),(22,493),(90,231),(101,-264),(133,-269),(141,-157),(161,115),(185,-58),(204,-25),(208,-14),(213,49)],[(48,257),(75,698),(129,66),(195,18),(214,47)],[(53,814)],[(10,100),(20,-34),(35,464),(67,184),(108,13),(116,-126),(135,-113),(139,338)],[(26,303),(36,222),(56,470),(85,-49),(96,447),(114,-235),(149,-24),(209,-29)]],[[(29,363),(61,-298),(69,-223),(117,183),(127,485)],[(45,209),(63,-37),(89,-571),(126,363),(176,-31),(187,107)],[(27,-138),(28,138),(38,-291),(60,792)],[(2,188),(8,-11),(17,102),(34,358),(76,-177),(122,162),(140,336)],[(46,384),(59,298),(88,-220),(99,629)],[(3,364),(22,923)],[(5,515),(13,588),(73,-165),(95,-528),(97,-90),(132,224),(144,86),(158,11),(167,161)],[(10,413),(20,36),(35,217),(67,-301),(108,-354),(116,-98),(135,-156),(139,-37),(159,76),(165,-37),(181,9),(196,-35),(219,22)]]]
private def bH0_4 : L2R := [[[(5,553),(13,59),(73,-178),(95,105),(97,153),(132,-174),(144,-100),(158,128),(167,31),(201,54),(216,40)],[(21,-201),(23,-143),(31,465),(39,64),(55,361),(91,201),(104,328),(152,-103),(166,168)],[(12,65),(37,-46),(64,476),(80,-138),(94,-280),(112,-228),(155,116),(203,85)],[(16,535),(50,-185),(72,274),(136,-175),(154,-46),(177,8),(191,100)],[(4,115),(9,34),(15,74),(42,38),(93,58),(128,27),(134,-98),(143,-143),(153,41),(170,-30),(172,143)],[(6,386),(19,117),(52,63),(65,446),(119,187),(125,437),(150,138),(156,-20),(186,-63),(200,88)],[(49,-102),(98,-385),(102,91),(130,470)],[(30,557),(57,81),(100,314),(110,-352),(121,-72),(182,-84),(224,25)]],[[(32,245),(33,-146),(70,769)],[(2,241),(8,410),(17,203),(34,393),(76,754)],[(43,-276),(47,-187),(54,375),(83,-82),(106,-105),(120,556)],[(12,-96),(37,393),(64,344),(80,196),(94,-460),(112,-296),(155,202)],[(5,473),(13,77),(73,-172),(95,76),(97,145),(132,-117),(144,-183),(158,191)],[(4,224),(9,291),(15,11),(42,35),(93,-231),(128,-304),(153,32),(170,34),(172,-14),(205,-19)],[(53,-91),(82,-181),(115,189),(123,351),(162,10),(197,28),(228,15)],[(1,531),(11,389),(41,290),(105,103),(107,-239),(124,493)]],[[(46,-232),(59,121),(88,695)],[(44,-141),(71,765)],[(2,469),(8,195),(17,938)],[(21,-108),(23,129),(31,348),(39,70),(55,811)],[(3,289),(22,277),(90,263),(101,214),(133,430)],[(25,-64),(58,51),(79,-93),(81,741)],[(4,287),(9,109),(15,293),(42,94),(93,-219),(128,62),(134,-32),(143,-122),(153,211)],[(7,372),(24,920)]],[[(27,-108),(28,276),(38,-190),(60,201),(86,701)],[(29,528),(61,-204),(69,359),(117,569)],[(0,-41),(14,-47),(18,338),(40,41),(66,385),(68,-256),(74,9),(109,605)],[(32,252),(33,-297),(51,419),(70,152),(77,367),(92,-293),(178,-12),(189,104)],[(2,209),(8,25),(17,397),(34,172),(76,348),(122,27),(140,-203),(147,58),(163,37),(168,61),(173,142)],[(21,-154),(23,-209),(31,308),(39,-138),(55,385),(91,560),(104,-34),(152,-158),(166,96),(171,38),(207,69)],[(12,-108),(37,-115),(64,783)],[(4,158),(9,208),(15,105),(42,330),(93,-158),(128,-18),(134,304),(153,-10),(170,-109),(172,63),(205,73)]]]
private def bH0_5 : L2R := [[[(0,-214),(14,54),(18,407),(40,-108),(66,25),(68,544),(74,-66),(109,-79),(175,-39),(180,-29),(220,9)],[(27,-244),(28,437),(38,118),(60,-92),(86,-191),(118,427),(174,136)],[(30,-117),(57,329),(100,331),(110,159),(121,-459),(182,-41),(206,-49)],[(43,-212),(47,-83),(54,350),(83,-5),(106,-161),(120,255),(190,33),(227,13)],[(32,-120),(33,-266),(70,610),(77,-198),(92,217),(178,45),(189,-17),(235,8)],[(5,132),(13,149),(73,49),(95,-32),(97,30),(132,31),(144,24),(158,-39),(167,16),(201,19),(229,-13)],[(48,78),(75,-21),(78,447),(129,-427),(195,43),(214,7)],[(16,-96),(50,591),(72,271),(136,-173),(154,27),(177,106),(191,6),(217,7)]],[[(29,294),(61,381),(69,-223),(117,-341),(127,-270),(151,-26),(184,118)],[(45,-122),(63,600),(89,75),(126,490)],[(27,20),(28,479),(38,-57),(60,-226),(86,-177),(118,567)],[(2,313),(8,1019)],[(46,69),(59,212),(88,394),(99,-229),(142,-265),(192,99)],[(3,350),(22,145),(90,-96),(101,314),(133,140),(141,-184),(161,-81),(185,-57),(208,68)],[(5,282),(13,261),(73,-34),(95,168),(97,70),(132,444)],[(10,300),(20,381),(35,560),(108,334),(116,-320),(135,-133),(139,112),(159,46),(165,103),(196,19),(219,-9)]],[[(7,1023)],[(26,-224),(36,479),(56,-216),(85,59),(96,195),(114,581)],[(6,1023)],[(0,-82),(14,60),(18,935)],[(27,-25),(28,913)],[(2,77),(8,343),(17,-191),(34,166),(76,275),(122,-87),(140,91),(147,-138),(163,-121),(168,-84),(218,-16)],[(43,-59),(47,-52),(54,813)],[(5,-37),(13,322),(73,-5),(95,-307),(97,-97),(132,-35),(144,-123),(158,-7),(167,77),(201,-42),(216,7),(225,22)]]]
private def bH0_6 : L2R := [[[(30,99),(57,-170),(100,-94),(110,15),(121,111),(182,34),(206,30),(224,15)],[(14,-50),(18,27),(40,-209),(66,11),(68,-117),(74,574),(109,-226),(175,-21),(180,130)],[(45,8),(63,784)],[(44,-76),(71,605),(87,-27),(113,341),(138,-241),(157,197)],[(43,-132),(47,-73),(54,40),(83,437),(106,309),(120,150),(148,231)],[(12,-188),(37,94),(64,13),(80,54),(94,-255),(112,596)],[(3,171),(22,65),(90,56),(101,22),(133,143),(141,62),(161,25),(185,-9),(208,-45),(213,-20)],[(53,541),(82,-64),(115,-373),(123,7),(162,179)]],[[(49,-106),(98,119),(102,443),(130,62),(188,-50),(194,80)],[(1,1076)],[(26,157),(36,876)],[(29,907)],[(45,-55),(63,602),(89,53),(126,-103),(176,135)],[(71,350),(87,82),(113,595)],[(2,315),(8,348),(17,190),(34,-126),(76,-254),(122,126),(140,-168),(147,117),(163,-9),(168,-21),(173,139),(218,-9)],[(3,154),(22,354),(90,-373),(101,144),(133,156),(141,233),(161,-32),(185,61),(204,75)]]]
private def bH0_7 : L2R := [[[(25,-392),(58,-42),(79,529),(81,-6),(84,117),(169,-14),(183,26)],[(53,130),(82,466),(115,-96),(123,-408),(162,-81),(197,13)],[(10,521),(20,99),(35,95),(67,-312),(108,-267),(116,-205),(135,-279),(139,136),(159,-37),(165,-51),(181,-24),(196,-11),(219,-5)],[(7,628),(24,-95),(62,36),(103,104),(111,115),(137,-264),(146,101),(160,-85),(179,27),(211,-11),(222,30)],[(26,-172),(36,528),(56,-57),(85,-67),(96,-60),(114,430),(149,60),(209,-5)],[(29,509),(61,-402),(69,9),(117,213),(127,204),(151,41),(184,16),(198,-11),(230,-8)],[(0,133),(14,15),(18,468),(40,106),(68,-344),(74,25),(109,296),(175,-83),(180,80),(220,-23)],[(2,91),(8,73),(17,12),(34,73),(76,-19),(140,-161),(163,177)]]]
private def bH0 : L2M := [bH0_0,bH0_1,bH0_2,bH0_3,bH0_4,bH0_5,bH0_6,bH0_7]
private def bG0 : L2M := [[[[(4,2873),(46,1077),(67,-68),(96,2397)],[(23,-2768),(33,-1630),(87,2611)],[(21,-4464),(40,-1693),(59,3218)],[(7,8556),(39,1155),(53,512),(68,2963)],[(1,6725),(47,215),(79,-293),(100,2365)],[(17,2293),(44,1426),(54,1758),(95,2405)],[(14,4811),(20,9577)],[(11,2355),(22,7235),(29,-560),(31,4381)]],[[(5,6658),(28,917),(49,3493)],[(4,21185)],[(1,26195)],[(15,8316),(55,-7),(66,3088)],[(58,-141),(104,2252)],[(8,12257),(18,7577),(25,2529),(35,1695),(43,-690),(84,2631)],[(24,3184),(42,3883)]],[[(0,-8946),(16,-4469),(50,-527),(51,-164),(77,2792)],[(10,16562)],[(7,15866),(39,4071)],[(8,17435)],[(3,6193),(48,-190),(69,2959)],[(9,13027),(13,6753),(27,5258)]],[[(14,13449)],[(8,7930),(18,8778),(25,5336)],[(11,3464),(22,8618)],[(2,24449)],[(12,15403)]],[[(17,-1609),(44,471),(54,-71),(95,-174),(103,2280)],[(24,-487),(42,510),(75,2819)],[(9,6601),(13,2159),(27,1341),(38,-665),(60,3202)],[(19,1905),(34,1223),(76,421),(116,1775)]],[[(61,-413),(65,3130)],[(12,10237),(37,4176)],[(21,3502),(40,4012)]],[[(91,2490)],[(5,19664)]],[[(10,-4210),(26,255),(63,-1311),(82,101),(92,2451)]]],[[[(0,-4819),(16,-2012),(50,813),(51,521),(77,622),(111,2092)],[(23,-1215),(33,-1317),(87,448),(94,2438)],[(15,10664),(55,3295)],[(56,3278)],[(3,12122),(48,-1606),(69,-477),(72,2842)],[(17,10032),(44,250),(54,3322)],[(83,-51),(97,-532),(112,-506),(115,1854)]],[[(21,-6361),(40,-502),(59,924),(90,-11),(105,2219)],[(7,17490)],[(1,15288),(47,3525)],[(17,11004)],[(14,-8718),(20,-5035),(30,1078),(45,3680)],[(11,8609),(22,5521),(29,2587),(31,2043),(41,111),(57,3253)]],[[(8,4531),(18,-6380),(25,-435),(35,598),(43,3774)],[(17,9165),(44,3750)],[(24,6319)],[(9,-10329),(13,8353),(27,508),(38,515),(60,-2147),(117,1613)],[(19,2229),(34,4244)]],[[(58,3248)],[(83,57),(97,2393)],[(11,16537)],[(61,3171)]],[[(91,80),(102,2295)],[(19,10497)],[(4,17792),(46,3539)]],[[(6,12994),(36,4204)],[(0,-13960),(16,3828),(50,3470)]],[[(7,3105),(39,1341),(53,3368)]]],[[[(5,5834),(28,485),(49,-876),(86,-264),(88,2549)],[(56,400),(74,-428),(78,2754)],[(10,10530),(26,3674),(63,1486),(82,2656)],[(14,-6726),(20,-6721),(30,798),(45,1434),(71,2888)],[(58,450),(104,-101),(108,2112)],[(2,6095),(32,451),(70,240),(89,2548)]],[[(3,-552),(48,3509)],[(14,7111),(20,-6383),(30,4863)],[(9,-9310),(13,14026)],[(83,2639)],[(6,4117),(36,727),(62,3167)]],[[(8,-3477),(18,10913)],[(11,15708),(22,-962),(29,4979)],[(2,21768),(32,4357)],[(12,9365),(37,668),(52,-236),(64,3136)]],[[(19,786),(34,-654),(76,2806)],[(6,16332),(36,1775),(62,-150),(93,2440)],[(0,-12966),(16,-1319),(50,-126),(51,3423)]],[[(61,-40),(65,200),(107,2179)],[(23,4664),(33,4315)]],[[(56,-51),(74,2820)]]],[[[(2,3048),(32,760),(70,2899)],[(9,-8703),(13,8250),(27,491),(38,4167)],[(12,6325),(37,267),(52,563),(64,617),(73,2841)],[(91,51),(102,-175),(114,1966)],[(5,8727),(28,2326),(49,-578),(86,2624)]],[[(11,10812),(22,-3741),(29,1561),(31,-652),(41,3937)],[(19,2078),(34,-985),(76,-175),(116,949),(118,1241)],[(6,18280)],[(0,-1878),(16,11016)]],[[(21,8985)],[(5,16214),(28,5084)],[(10,12144),(26,2213),(63,3155)]],[[(4,5807),(46,-99),(67,2993)],[(15,12891)]],[[(3,6281),(48,-479),(69,287),(72,501),(110,2101)]]],[[[(24,476),(42,83),(75,-335),(80,2702)],[(61,79),(65,478),(107,-247),(109,2112)],[(12,2510),(37,-483),(52,3406)],[(21,-2935),(40,-392),(59,23),(90,2504)]],[[(4,9305),(46,997),(67,-751),(96,-191),(101,2342)],[(0,26534)],[(7,10913),(39,882),(53,1506),(68,1836),(85,438),(119,521)]],[[(23,6514)],[(56,-677),(74,-772),(78,61),(81,2658)]],[[(14,5867),(20,-2978),(30,904),(45,338),(71,-554),(98,2385)]]],[[[(1,5621),(47,51),(79,2733)],[(10,11036),(26,5294)],[(8,11010),(18,-1110),(25,1438),(35,4233)]],[[(15,-5040),(55,-435),(66,26),(106,2200)],[(3,24386)]],[[(9,16981)]]],[[[(7,3325),(39,486),(53,1932),(68,168),(85,2626)],[(17,1468),(44,1539),(54,-850),(95,137),(103,-623),(113,1990)]],[[(83,48),(97,-755),(112,2047)]]],[[[(6,1876),(36,296),(62,8),(93,515),(99,2366)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private def bDT0 : List (List Nat) := mkDiffTbl bP0
private theorem ok2t_0_0 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 0 1 = true := by decide
private theorem ok2t_0_1 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 1 1 = true := by decide
private theorem ok2t_0_2 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 2 1 = true := by decide
private theorem ok2t_0_3 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 3 1 = true := by decide
private theorem ok2t_0_4 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 4 1 = true := by decide
private theorem ok2t_0_5 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 5 1 = true := by decide
private theorem ok2t_0_6 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 6 1 = true := by decide
private theorem ok2t_0_7 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 7 1 = true := by decide
private theorem ok2t_0_8 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 8 1 = true := by decide
private theorem ok2t_0_9 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 9 1 = true := by decide
private theorem ok2t_0_10 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 10 1 = true := by decide
private theorem ok2t_0_11 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 11 1 = true := by decide
private theorem ok2t_0_12 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 12 1 = true := by decide
private theorem ok2t_0_13 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 13 1 = true := by decide
private theorem ok2t_0_14 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 14 1 = true := by decide
private theorem ok2t_0_15 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 15 1 = true := by decide
private theorem ok2t_0_16 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 16 1 = true := by decide
private theorem ok2t_0_17 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 17 1 = true := by decide
private theorem ok2t_0_18 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 18 1 = true := by decide
private theorem ok2t_0_19 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 19 1 = true := by decide
private theorem ok2t_0_20 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 20 1 = true := by decide
private theorem ok2t_0_21 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 21 1 = true := by decide
private theorem ok2t_0_22 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 22 1 = true := by decide
private theorem ok2t_0_23 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 23 1 = true := by decide
private theorem ok2t_0_24 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 24 1 = true := by decide
private theorem ok2t_0_25 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 25 1 = true := by decide
private theorem ok2t_0_26 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 26 1 = true := by decide
private theorem ok2t_0_27 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 27 1 = true := by decide
private theorem ok2t_0_28 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 28 1 = true := by decide
private theorem ok2t_0_29 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 29 1 = true := by decide
private theorem ok2t_0_30 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 30 1 = true := by decide
private theorem ok2t_0_31 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 31 1 = true := by decide
private theorem ok2t_0_32 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 32 1 = true := by decide
private theorem ok2t_0_33 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 33 1 = true := by decide
private theorem ok2t_0_34 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 34 1 = true := by decide
private theorem ok2t_0_35 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 35 1 = true := by decide
private theorem ok2t_0_36 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 36 1 = true := by decide
private theorem ok2t_0_37 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 37 1 = true := by decide
private theorem ok2t_0_38 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 38 1 = true := by decide
private theorem ok2t_0_39 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 39 1 = true := by decide
private theorem ok2t_0_40 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 40 1 = true := by decide
private theorem ok2t_0_41 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 41 1 = true := by decide
private theorem ok2t_0_42 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 42 1 = true := by decide
private theorem ok2t_0_43 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 43 1 = true := by decide
private theorem ok2t_0_44 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 44 1 = true := by decide
private theorem ok2t_0_45 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 45 1 = true := by decide
private theorem ok2t_0_46 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 46 1 = true := by decide
private theorem ok2t_0_47 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 47 1 = true := by decide
private theorem ok2t_0_48 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 48 1 = true := by decide
private theorem ok2t_0_49 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 49 1 = true := by decide
private theorem ok2t_0_50 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 50 1 = true := by decide
private theorem ok2t_0_51 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 51 1 = true := by decide
private theorem ok2t_0_52 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 52 1 = true := by decide
private theorem ok2t_0_53 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 53 1 = true := by decide
private theorem ok2t_0_54 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 54 1 = true := by decide
private theorem ok2t_0_55 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 55 1 = true := by decide
private theorem ok2t_0_56 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 56 1 = true := by decide
private theorem ok2t_0_57 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 57 1 = true := by decide
private theorem ok2t_0_58 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 58 1 = true := by decide
private theorem ok2t_0_59 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 59 1 = true := by decide
private theorem ok2t_0_60 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 60 1 = true := by decide
private theorem ok2t_0_61 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 61 1 = true := by decide
private theorem ok2t_0_62 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 62 1 = true := by decide
private theorem ok2t_0_63 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 63 1 = true := by decide
private theorem ok2t_0_64 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 64 1 = true := by decide
private theorem ok2t_0_65 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 65 1 = true := by decide
private theorem ok2t_0_66 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 66 1 = true := by decide
private theorem ok2t_0_67 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 67 1 = true := by decide
private theorem ok2t_0_68 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 68 1 = true := by decide
private theorem ok2t_0_69 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 69 1 = true := by decide
private theorem ok2t_0_70 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 70 1 = true := by decide
private theorem ok2t_0_71 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 71 1 = true := by decide
private theorem ok2t_0_72 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 72 1 = true := by decide
private theorem ok2t_0_73 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 73 1 = true := by decide
private theorem ok2t_0_74 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 74 1 = true := by decide
private theorem ok2t_0_75 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 75 1 = true := by decide
private theorem ok2t_0_76 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 76 1 = true := by decide
private theorem ok2t_0_77 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 77 1 = true := by decide
private theorem ok2t_0_78 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 78 1 = true := by decide
private theorem ok2t_0_79 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 79 1 = true := by decide
private theorem ok2t_0_80 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 80 1 = true := by decide
private theorem ok2t_0_81 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 81 1 = true := by decide
private theorem ok2t_0_82 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 82 1 = true := by decide
private theorem ok2t_0_83 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 83 1 = true := by decide
private theorem ok2t_0_84 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 84 1 = true := by decide
private theorem ok2t_0_85 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 85 1 = true := by decide
private theorem ok2t_0_86 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 86 1 = true := by decide
private theorem ok2t_0_87 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 87 1 = true := by decide
private theorem ok2t_0_88 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 88 1 = true := by decide
private theorem ok2t_0_89 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 89 1 = true := by decide
private theorem ok2t_0_90 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 90 1 = true := by decide
private theorem ok2t_0_91 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 91 1 = true := by decide
private theorem ok2t_0_92 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 92 1 = true := by decide
private theorem ok2t_0_93 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 93 1 = true := by decide
private theorem ok2t_0_94 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 94 1 = true := by decide
private theorem ok2t_0_95 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 95 1 = true := by decide
private theorem ok2t_0_96 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 96 1 = true := by decide
private theorem ok2t_0_97 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 97 1 = true := by decide
private theorem ok2t_0_98 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 98 1 = true := by decide
private theorem ok2t_0_99 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 99 1 = true := by decide
private theorem ok2t_0_100 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 100 1 = true := by decide
private theorem ok2t_0_101 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 101 1 = true := by decide
private theorem ok2t_0_102 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 102 1 = true := by decide
private theorem ok2t_0_103 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 103 1 = true := by decide
private theorem ok2t_0_104 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 104 1 = true := by decide
private theorem ok2t_0_105 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 105 1 = true := by decide
private theorem ok2t_0_106 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 106 1 = true := by decide
private theorem ok2t_0_107 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 107 1 = true := by decide
private theorem ok2t_0_108 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 108 1 = true := by decide
private theorem ok2t_0_109 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 109 1 = true := by decide
private theorem ok2t_0_110 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 110 1 = true := by decide
private theorem ok2t_0_111 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 111 1 = true := by decide
private theorem ok2t_0_112 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 112 1 = true := by decide
private theorem ok2t_0_113 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 113 1 = true := by decide
private theorem ok2t_0_114 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 114 1 = true := by decide
private theorem ok2t_0_115 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 115 1 = true := by decide
private theorem ok2t_0_116 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 116 1 = true := by decide
private theorem ok2t_0_117 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 117 1 = true := by decide
private theorem ok2t_0_118 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 118 1 = true := by decide
private theorem ok2t_0_119 : h2cP3TriSlice bP0 bDT0 0 41 41 41 500 16 32 bH0 bG0 119 1 = true := by decide
private def bP4 : List Nat := [2,3,4,5,6,10,15]
private def bH4 : L2M := [[[[(3,68),(15,55),(74,36),(81,7),(86,-36),(111,-12)],[(23,-166),(42,-26),(60,347)],[(85,308)],[(11,-39),(21,63),(31,-47),(48,457)],[(17,-100),(22,-170),(53,96),(72,321),(83,-85)],[(8,-243),(28,108),(46,-67),(51,-54),(70,281)],[(20,-45),(24,-46),(52,444)]],[[(4,168),(7,54),(37,-126),(40,182),(91,282)],[(3,118),(15,279),(74,-198),(81,-159),(86,-222),(103,-19),(111,-11)],[(23,-134),(42,-106),(60,424)],[(13,-52),(39,470)],[(11,-121),(21,-212),(31,208),(48,319),(75,56)],[(1,704)],[(2,680)]],[[(0,360),(65,-131),(92,-19),(94,-243),(104,-77)],[(4,157),(7,623)],[(3,233),(15,215),(74,-68),(81,360)],[(71,336)],[(13,-37),(39,95),(62,420)],[(12,98),(33,-140),(61,424)],[(10,11),(14,541)]],[[(6,141),(59,308),(68,41),(95,54),(101,109),(108,67)],[(36,326),(54,-169)],[],[(3,111),(15,197),(74,-65),(81,79),(86,309)],[(23,-193),(42,221),(60,316)],[(19,198),(30,-123),(44,465)],[(69,395)]],[[(5,81),(9,215),(25,62),(78,-139),(84,63),(88,-54),(98,-199)],[(6,473),(59,425)],[(36,-17),(54,443)],[(4,317),(7,254),(37,-17),(40,469)],[(3,151),(15,158),(74,352),(81,-14),(103,24),(111,-6)],[(17,-78),(22,-132),(53,104),(72,383)],[(18,529)]],[[(2,263),(38,75),(67,-143),(82,-107),(96,-197),(106,-60)],[(20,150),(24,-77),(26,149),(52,409)],[(57,-7),(99,198)],[(16,-44),(29,499)],[(5,284),(9,556)],[(3,313),(15,-79),(74,62),(81,94),(86,10),(103,-71),(111,35)],[(19,-114),(30,431),(44,138),(110,-3)]],[[(1,256),(27,-113),(80,-89),(87,113),(89,-20),(102,-73),(105,71)],[(8,21),(28,-39),(46,-191),(51,-123),(70,391)],[(18,94),(41,-151),(73,-156)],[(49,143),(63,418)],[(10,-179),(14,87),(43,68),(50,309),(114,10)],[(29,143),(32,62),(35,36),(45,384),(100,-140)],[(3,251),(15,-14),(74,68),(81,-10),(86,86),(103,110)]]],[[[(0,368),(65,-164),(92,-123),(94,32),(104,24)],[(4,-7),(7,74),(37,9),(40,-11),(91,-39),(93,-76),(107,68)],[(3,180),(15,338),(74,-186),(81,-61),(86,-228),(103,-3),(111,41)],[(71,42)],[(13,106),(39,329),(62,-121),(66,-81)],[(12,-98),(33,396),(61,219)],[(10,-132),(14,158),(43,389),(50,88),(114,-4)]],[[(58,397)],[(0,294),(65,-143),(92,-117),(94,60),(104,108)],[(4,65),(7,164),(37,174),(40,-111),(91,-17),(93,273)],[(76,256)],[(71,386)],[(56,315)],[(49,450)]],[[(5,304),(9,227),(25,505)],[(6,212),(59,-49),(68,396)],[(36,479)],[(4,192),(7,-28),(37,252),(40,97),(91,100),(93,-188),(107,-59),(112,-15)],[(3,322),(15,536)],[(17,529)],[(18,79),(41,165),(73,382)]],[[(16,534)],[(5,220),(9,142),(25,-18),(78,64),(84,-61),(88,304)],[(6,650)],[(0,707)],[(4,148),(7,68),(37,69),(40,235),(91,-133),(93,72),(107,3),(112,11)],[(11,195),(21,-100),(31,495)],[(8,-161),(28,501)]],[[(10,52),(43,466)],[(2,257),(38,7),(67,-67),(82,49),(96,247)],[(20,523)],[(34,186),(47,208),(79,-275)],[(16,169),(29,216),(32,247),(35,-296),(45,-54),(100,193)],[(4,271),(7,69),(37,-104),(40,-23),(91,-131),(93,26),(107,-5),(112,-20)],[(17,-58),(22,61),(53,-23),(72,-117),(83,349)]],[[(12,148),(33,485)],[(1,308),(27,85),(80,-165),(87,-105),(102,114)],[(8,234),(28,317),(46,-280),(51,-104),(70,195)],[(64,119)],[(49,155),(63,281)],[(34,11),(47,457)],[(4,279),(7,48),(37,74),(40,-90),(91,-100),(93,18),(107,-54),(112,25)]]],[[[],[(58,426)],[(0,83),(65,21),(92,-47),(104,-91)],[],[(76,371)],[],[(64,417)]],[[(16,30),(29,-100),(32,487)],[(5,652)],[(6,228),(59,-27),(68,-105),(95,182),(101,191)],[(0,195),(65,-113),(92,275)],[(4,326),(7,198),(37,472)],[(11,125),(21,519)],[(8,110),(28,56),(46,458)]],[[(34,90),(47,-186),(79,366)],[(16,216),(32,-86),(35,480)],[(5,171),(9,33),(25,111),(78,98),(84,337)],[(58,412)],[(0,257),(65,413)],[(13,544)],[(1,318),(27,502)]],[[(49,329),(63,-143)],[(10,546)],[(2,266),(38,19),(67,28),(82,223),(96,-187),(106,-20),(109,57)],[(90,215)],[(34,482)],[(0,370),(65,-49),(92,28),(94,270)],[(11,-34),(21,24),(31,-106),(48,-105),(75,372)]],[[(56,430)],[(12,544)],[(1,162),(27,189),(80,-47),(87,305)],[],[(64,376)],[(90,297)],[(0,274),(65,109),(92,241),(94,-57),(104,-26)]]],[[[(57,430)],[(77,122)],[],[(6,81),(59,12),(68,58),(95,25),(101,-81),(108,15),(113,16)],[(36,341),(54,-267)],[(85,308)],[]],[[(20,-29),(24,509)],[(57,391),(99,20)],[(77,369)],[(5,166),(9,-21),(25,244),(78,-32),(84,-63),(88,-228),(98,116)],[(6,247),(59,135),(68,-228),(95,-99),(101,-49),(108,-34),(113,-12)],[(23,26),(42,467)],[(55,-21),(97,60)]],[[(18,-107),(41,468)],[(69,349)],[],[(2,115),(38,211),(67,-146),(82,350)],[(20,94),(24,65),(26,502)],[(6,183),(59,114),(68,264),(95,224),(101,43),(108,-25),(113,19)],[(85,334)]],[[(17,85),(22,146),(53,443)],[(19,526)],[(55,439)],[(1,216),(27,238),(80,8),(87,27),(89,298)],[(8,563)],[(2,312),(38,472)],[(6,182),(59,228),(68,-27),(95,206),(101,-146),(108,-33),(113,-16)]]],[[[(2,217),(38,197),(67,-210),(82,268),(96,21),(106,-20),(109,8)],[(20,56),(24,326),(26,-236),(52,52)],[(57,185),(99,168)],[(16,324),(29,78),(32,-233),(35,254),(45,-29),(100,-89)],[(5,58),(9,27),(25,-54),(78,70),(84,-43),(88,28)],[(3,248),(15,140),(74,375)],[(19,-110),(30,-37),(44,-304),(110,-8)]],[[(8,-69),(28,46),(46,-100),(51,369),(70,-96)],[(18,274),(41,299),(73,-126)],[(69,221)],[(10,255),(14,-166),(43,155),(50,15),(114,-6)],[(2,164),(38,193),(67,-119),(82,288),(96,72),(106,-14),(109,9)],[(9,266),(25,145),(78,-89),(84,111),(88,-55),(98,216)],[(23,56),(42,253),(60,63)]],[[(11,545)],[(17,-80),(22,517)],[(19,-70),(30,-15),(44,-300),(110,55)],[(12,281),(33,-24),(61,-395)],[(1,352),(27,-40),(80,228),(87,-41),(89,-69),(102,21),(105,-16)],[(10,-49),(14,-9),(43,-106),(50,449)],[(5,114),(9,237),(25,112),(78,343),(84,-68),(88,-34),(98,-17)]]],[[[(17,-208),(22,-100),(53,171),(72,-58),(83,291)],[(19,80),(30,496)],[(55,110),(97,244)],[(1,210),(27,130),(80,361)],[(8,-11),(28,-73),(46,-77),(51,449)],[(38,20),(67,-46),(82,-57),(96,-11),(106,68)],[(6,249),(59,136),(68,275),(95,265)]],[[(4,670)],[(3,672)],[(23,513)],[(13,6),(39,-44),(62,-64),(66,412)],[(11,161),(21,-283),(31,-330),(48,-55),(75,77)],[(1,172),(27,72),(80,349),(87,3),(89,-32),(102,-30),(105,-70)],[(2,227),(38,90),(67,407)]]],[[[(34,-139),(47,335),(79,303)],[(16,-98),(29,-12),(32,114),(35,12),(45,462)],[(5,139),(9,257),(25,128),(78,366)],[(58,-32)],[(0,321),(65,187),(92,230),(94,-55),(104,-44)],[(13,129),(39,-111),(62,-181),(66,310)],[(1,-44),(27,92),(80,-31),(87,-73),(102,-7),(105,5)]]]]
private def bG4 : L2M := [[[[(11,668),(50,171),(72,299)],[(26,822)],[(32,-96),(34,421)],[(46,371)],[(10,34),(17,1114),(53,351)],[(3,-1126),(31,-197),(51,-38),(83,204)],[(6,1187),(38,25),(79,269)]],[[(32,432)],[(12,1032),(69,60),(78,272)],[(10,964),(17,2712)],[(5,1511),(15,1344),(39,402)],[(7,1143),(8,-1093),(33,-79),(35,413)],[(25,614),(36,104),(45,373)]],[[(23,1969)],[(5,3710)],[(1,4001)],[(9,3394)],[(20,2544)]],[[(73,293)],[(18,1105),(28,532)],[(47,370)],[(14,3037)]],[[(3,172),(31,458)],[(21,1628),(27,560)],[(0,1068),(65,52),(77,273)]],[[(14,1669),(30,472)],[(26,272),(29,-176),(37,405)]],[[(1,2032),(2,-1606),(41,388)]]],[[[(12,91),(69,307)],[(23,-257),(80,264)],[(5,-887),(15,2981)],[(1,-1565),(2,853),(41,-168),(66,321)],[(9,533),(48,-40),(56,346)],[(20,-580),(81,262)]],[[(75,278)],[(1,-231),(2,3940)],[(4,1576),(74,-80),(82,251)],[(63,329)],[(61,336)]],[[(18,2674)],[(3,2238),(31,-193),(51,353)],[(21,2305)],[(0,4127)]],[[(7,1029),(8,-380),(33,428)],[(6,1041),(38,403)],[(16,-118),(24,-397),(42,379)]],[[(0,720),(65,321)],[(32,153),(34,2),(55,347)]],[[(4,-698),(74,291)]]],[[[(71,302)],[(4,3839)],[(54,347)],[(13,3082)],[(49,369)]],[[(3,3892)],[(7,3558)],[(6,3571)],[(16,2933)]],[[(9,2127),(48,44),(56,-7),(76,277)],[(25,918)],[(22,1980)]],[[(16,1816),(24,1877)],[(12,3105)]],[[(54,60),(62,332)]]],[[[(68,311)],[(70,303)],[(59,343)],[(19,2631)]],[[(47,-138),(60,337)],[(52,353)],[(11,3275)]],[[(19,1160),(57,344)],[(10,3384)]],[[(7,720),(8,3441)]]],[[[(21,385),(27,-102),(43,378)],[(14,201),(30,-117),(40,396)],[(26,-568),(29,496)]],[[(11,638),(50,354)],[(5,3146),(15,171),(39,-101),(58,344)]],[[(9,753),(48,369)]]],[[[(10,674),(17,-66),(53,17),(67,316)],[(7,114),(8,652),(33,147),(35,70),(44,375)]],[[(25,500),(36,407)]]],[[[(22,-235),(64,322)]]]]
private theorem ok2s_4 : (sp4Sorted bH4 && sp4Sorted bG4) = true := by decide
private def bDT4 : List (List Nat) := mkDiffTbl bP4
private theorem ok2t_4_0 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 0 1 = true := by decide
private theorem ok2t_4_1 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 1 1 = true := by decide
private theorem ok2t_4_2 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 2 1 = true := by decide
private theorem ok2t_4_3 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 3 1 = true := by decide
private theorem ok2t_4_4 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 4 1 = true := by decide
private theorem ok2t_4_5 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 5 1 = true := by decide
private theorem ok2t_4_6 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 6 1 = true := by decide
private theorem ok2t_4_7 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 7 1 = true := by decide
private theorem ok2t_4_8 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 8 1 = true := by decide
private theorem ok2t_4_9 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 9 1 = true := by decide
private theorem ok2t_4_10 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 10 1 = true := by decide
private theorem ok2t_4_11 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 11 1 = true := by decide
private theorem ok2t_4_12 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 12 1 = true := by decide
private theorem ok2t_4_13 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 13 1 = true := by decide
private theorem ok2t_4_14 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 14 1 = true := by decide
private theorem ok2t_4_15 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 15 1 = true := by decide
private theorem ok2t_4_16 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 16 1 = true := by decide
private theorem ok2t_4_17 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 17 1 = true := by decide
private theorem ok2t_4_18 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 18 1 = true := by decide
private theorem ok2t_4_19 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 19 1 = true := by decide
private theorem ok2t_4_20 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 20 1 = true := by decide
private theorem ok2t_4_21 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 21 1 = true := by decide
private theorem ok2t_4_22 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 22 1 = true := by decide
private theorem ok2t_4_23 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 23 1 = true := by decide
private theorem ok2t_4_24 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 24 1 = true := by decide
private theorem ok2t_4_25 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 25 1 = true := by decide
private theorem ok2t_4_26 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 26 1 = true := by decide
private theorem ok2t_4_27 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 27 1 = true := by decide
private theorem ok2t_4_28 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 28 1 = true := by decide
private theorem ok2t_4_29 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 29 1 = true := by decide
private theorem ok2t_4_30 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 30 1 = true := by decide
private theorem ok2t_4_31 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 31 1 = true := by decide
private theorem ok2t_4_32 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 32 1 = true := by decide
private theorem ok2t_4_33 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 33 1 = true := by decide
private theorem ok2t_4_34 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 34 1 = true := by decide
private theorem ok2t_4_35 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 35 1 = true := by decide
private theorem ok2t_4_36 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 36 1 = true := by decide
private theorem ok2t_4_37 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 37 1 = true := by decide
private theorem ok2t_4_38 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 38 1 = true := by decide
private theorem ok2t_4_39 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 39 1 = true := by decide
private theorem ok2t_4_40 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 40 1 = true := by decide
private theorem ok2t_4_41 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 41 1 = true := by decide
private theorem ok2t_4_42 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 42 1 = true := by decide
private theorem ok2t_4_43 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 43 1 = true := by decide
private theorem ok2t_4_44 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 44 1 = true := by decide
private theorem ok2t_4_45 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 45 1 = true := by decide
private theorem ok2t_4_46 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 46 1 = true := by decide
private theorem ok2t_4_47 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 47 1 = true := by decide
private theorem ok2t_4_48 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 48 1 = true := by decide
private theorem ok2t_4_49 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 49 1 = true := by decide
private theorem ok2t_4_50 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 50 1 = true := by decide
private theorem ok2t_4_51 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 51 1 = true := by decide
private theorem ok2t_4_52 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 52 1 = true := by decide
private theorem ok2t_4_53 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 53 1 = true := by decide
private theorem ok2t_4_54 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 54 1 = true := by decide
private theorem ok2t_4_55 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 55 1 = true := by decide
private theorem ok2t_4_56 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 56 1 = true := by decide
private theorem ok2t_4_57 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 57 1 = true := by decide
private theorem ok2t_4_58 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 58 1 = true := by decide
private theorem ok2t_4_59 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 59 1 = true := by decide
private theorem ok2t_4_60 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 60 1 = true := by decide
private theorem ok2t_4_61 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 61 1 = true := by decide
private theorem ok2t_4_62 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 62 1 = true := by decide
private theorem ok2t_4_63 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 63 1 = true := by decide
private theorem ok2t_4_64 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 64 1 = true := by decide
private theorem ok2t_4_65 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 65 1 = true := by decide
private theorem ok2t_4_66 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 66 1 = true := by decide
private theorem ok2t_4_67 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 67 1 = true := by decide
private theorem ok2t_4_68 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 68 1 = true := by decide
private theorem ok2t_4_69 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 69 1 = true := by decide
private theorem ok2t_4_70 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 70 1 = true := by decide
private theorem ok2t_4_71 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 71 1 = true := by decide
private theorem ok2t_4_72 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 72 1 = true := by decide
private theorem ok2t_4_73 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 73 1 = true := by decide
private theorem ok2t_4_74 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 74 1 = true := by decide
private theorem ok2t_4_75 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 75 1 = true := by decide
private theorem ok2t_4_76 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 76 1 = true := by decide
private theorem ok2t_4_77 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 77 1 = true := by decide
private theorem ok2t_4_78 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 78 1 = true := by decide
private theorem ok2t_4_79 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 79 1 = true := by decide
private theorem ok2t_4_80 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 80 1 = true := by decide
private theorem ok2t_4_81 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 81 1 = true := by decide
private theorem ok2t_4_82 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 82 1 = true := by decide
private theorem ok2t_4_83 : h2cP3TriSlice bP4 bDT4 0 31 31 31 200 16 8 bH4 bG4 83 1 = true := by decide
private lemma triplesList_length_eq (m : Nat) :
    (triplesList m).length =
      ((List.range m).map fun a => ((List.range (m - a)).map fun d1 => m - (a + d1)).sum).sum := by
  unfold triplesList
  simp only [List.length_flatMap, List.length_map, List.length_range]
private lemma l2p3_slice_bound (pts : List Nat) (dt : List (List Nat))
    (kA nAA nAB nBB q_den S T step n pAA pAB pBB : Nat)
    (LH LG : L2M)
    (hdt : dt = mkDiffTbl pts)
    (hval : (ptsValid pts && !pts.isEmpty && decide (q_den > 0) && decide (S > 0) && decide (T > 0)) = true)
    (hmeta : (∀ p ∈ pts, p < 25) /\ step > 0 /\ q_den > 0 ∧
      ((List.range pts.length).map fun a => ((List.range (pts.length - a)).map fun d1 => pts.length - (a + d1)).sum).sum <= n * step ∧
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
  rcases hmeta with ⟨hlt, hstep, hq, hlen', hAA, hAB, hBB⟩
  have hlen : (triplesList pts.length).length <= n * step := by rwa [triplesList_length_eq]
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  ·
    intro g hg
    have hb := l2p3_slice_bound bP0 bDT0 0 41 41 41 500 16 32 1 120 82 82 82 bH0 bG0
      rfl (by decide) (by decide) ok2s_0 (fun j hj => (if h_0_60 : j < 60 then
      (if h_0_30 : j < 30 then
      (if h_0_15 : j < 15 then
      (if h_0_7 : j < 7 then
      by
        match j with
        | 0 => exact ok2t_0_0
        | 1 => exact ok2t_0_1
        | 2 => exact ok2t_0_2
        | 3 => exact ok2t_0_3
        | 4 => exact ok2t_0_4
        | 5 => exact ok2t_0_5
        | 6 => exact ok2t_0_6
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 7 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_7
        | 1 => exact ok2t_0_8
        | 2 => exact ok2t_0_9
        | 3 => exact ok2t_0_10
        | 4 => exact ok2t_0_11
        | 5 => exact ok2t_0_12
        | 6 => exact ok2t_0_13
        | 7 => exact ok2t_0_14
        | _ + 8 => omega)
    else
      (if h_15_22 : j < 22 then
      by
        rcases Nat.exists_eq_add_of_le (show 15 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_15
        | 1 => exact ok2t_0_16
        | 2 => exact ok2t_0_17
        | 3 => exact ok2t_0_18
        | 4 => exact ok2t_0_19
        | 5 => exact ok2t_0_20
        | 6 => exact ok2t_0_21
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 22 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_22
        | 1 => exact ok2t_0_23
        | 2 => exact ok2t_0_24
        | 3 => exact ok2t_0_25
        | 4 => exact ok2t_0_26
        | 5 => exact ok2t_0_27
        | 6 => exact ok2t_0_28
        | 7 => exact ok2t_0_29
        | _ + 8 => omega))
    else
      (if h_30_45 : j < 45 then
      (if h_30_37 : j < 37 then
      by
        rcases Nat.exists_eq_add_of_le (show 30 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_30
        | 1 => exact ok2t_0_31
        | 2 => exact ok2t_0_32
        | 3 => exact ok2t_0_33
        | 4 => exact ok2t_0_34
        | 5 => exact ok2t_0_35
        | 6 => exact ok2t_0_36
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 37 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_37
        | 1 => exact ok2t_0_38
        | 2 => exact ok2t_0_39
        | 3 => exact ok2t_0_40
        | 4 => exact ok2t_0_41
        | 5 => exact ok2t_0_42
        | 6 => exact ok2t_0_43
        | 7 => exact ok2t_0_44
        | _ + 8 => omega)
    else
      (if h_45_52 : j < 52 then
      by
        rcases Nat.exists_eq_add_of_le (show 45 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_45
        | 1 => exact ok2t_0_46
        | 2 => exact ok2t_0_47
        | 3 => exact ok2t_0_48
        | 4 => exact ok2t_0_49
        | 5 => exact ok2t_0_50
        | 6 => exact ok2t_0_51
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 52 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_52
        | 1 => exact ok2t_0_53
        | 2 => exact ok2t_0_54
        | 3 => exact ok2t_0_55
        | 4 => exact ok2t_0_56
        | 5 => exact ok2t_0_57
        | 6 => exact ok2t_0_58
        | 7 => exact ok2t_0_59
        | _ + 8 => omega)))
    else
      (if h_60_90 : j < 90 then
      (if h_60_75 : j < 75 then
      (if h_60_67 : j < 67 then
      by
        rcases Nat.exists_eq_add_of_le (show 60 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_60
        | 1 => exact ok2t_0_61
        | 2 => exact ok2t_0_62
        | 3 => exact ok2t_0_63
        | 4 => exact ok2t_0_64
        | 5 => exact ok2t_0_65
        | 6 => exact ok2t_0_66
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 67 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_67
        | 1 => exact ok2t_0_68
        | 2 => exact ok2t_0_69
        | 3 => exact ok2t_0_70
        | 4 => exact ok2t_0_71
        | 5 => exact ok2t_0_72
        | 6 => exact ok2t_0_73
        | 7 => exact ok2t_0_74
        | _ + 8 => omega)
    else
      (if h_75_82 : j < 82 then
      by
        rcases Nat.exists_eq_add_of_le (show 75 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_75
        | 1 => exact ok2t_0_76
        | 2 => exact ok2t_0_77
        | 3 => exact ok2t_0_78
        | 4 => exact ok2t_0_79
        | 5 => exact ok2t_0_80
        | 6 => exact ok2t_0_81
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 82 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_82
        | 1 => exact ok2t_0_83
        | 2 => exact ok2t_0_84
        | 3 => exact ok2t_0_85
        | 4 => exact ok2t_0_86
        | 5 => exact ok2t_0_87
        | 6 => exact ok2t_0_88
        | 7 => exact ok2t_0_89
        | _ + 8 => omega))
    else
      (if h_90_105 : j < 105 then
      (if h_90_97 : j < 97 then
      by
        rcases Nat.exists_eq_add_of_le (show 90 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_90
        | 1 => exact ok2t_0_91
        | 2 => exact ok2t_0_92
        | 3 => exact ok2t_0_93
        | 4 => exact ok2t_0_94
        | 5 => exact ok2t_0_95
        | 6 => exact ok2t_0_96
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 97 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_97
        | 1 => exact ok2t_0_98
        | 2 => exact ok2t_0_99
        | 3 => exact ok2t_0_100
        | 4 => exact ok2t_0_101
        | 5 => exact ok2t_0_102
        | 6 => exact ok2t_0_103
        | 7 => exact ok2t_0_104
        | _ + 8 => omega)
    else
      (if h_105_112 : j < 112 then
      by
        rcases Nat.exists_eq_add_of_le (show 105 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_105
        | 1 => exact ok2t_0_106
        | 2 => exact ok2t_0_107
        | 3 => exact ok2t_0_108
        | 4 => exact ok2t_0_109
        | 5 => exact ok2t_0_110
        | 6 => exact ok2t_0_111
        | _ + 7 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 112 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_0_112
        | 1 => exact ok2t_0_113
        | 2 => exact ok2t_0_114
        | 3 => exact ok2t_0_115
        | 4 => exact ok2t_0_116
        | 5 => exact ok2t_0_117
        | 6 => exact ok2t_0_118
        | 7 => exact ok2t_0_119
        | _ + 8 => omega))))) g hg
    have hA0 : AvalOn (setOfPts (bP0.take 0)) g = 0 := by simp [AvalOn, setOfPts]
    dsimp only at hb; rw [hA0, sub_zero] at hb
    change (82 / 1000 : ℝ) * Aval g ^ 2 <= extraG g + (1 / 4 : ℝ) * Bval g
    linarith
  ·
    intro g hg
    have hb := l2p3_slice_bound bP4 bDT4 0 31 31 31 200 16 8 1 84 155 155 155 bH4 bG4
      rfl (by decide) (by decide) ok2s_4 (fun j hj => (if h_0_42 : j < 42 then
      (if h_0_21 : j < 21 then
      (if h_0_10 : j < 10 then
      by
        match j with
        | 0 => exact ok2t_4_0
        | 1 => exact ok2t_4_1
        | 2 => exact ok2t_4_2
        | 3 => exact ok2t_4_3
        | 4 => exact ok2t_4_4
        | 5 => exact ok2t_4_5
        | 6 => exact ok2t_4_6
        | 7 => exact ok2t_4_7
        | 8 => exact ok2t_4_8
        | 9 => exact ok2t_4_9
        | _ + 10 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 10 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_10
        | 1 => exact ok2t_4_11
        | 2 => exact ok2t_4_12
        | 3 => exact ok2t_4_13
        | 4 => exact ok2t_4_14
        | 5 => exact ok2t_4_15
        | 6 => exact ok2t_4_16
        | 7 => exact ok2t_4_17
        | 8 => exact ok2t_4_18
        | 9 => exact ok2t_4_19
        | 10 => exact ok2t_4_20
        | _ + 11 => omega)
    else
      (if h_21_31 : j < 31 then
      by
        rcases Nat.exists_eq_add_of_le (show 21 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_21
        | 1 => exact ok2t_4_22
        | 2 => exact ok2t_4_23
        | 3 => exact ok2t_4_24
        | 4 => exact ok2t_4_25
        | 5 => exact ok2t_4_26
        | 6 => exact ok2t_4_27
        | 7 => exact ok2t_4_28
        | 8 => exact ok2t_4_29
        | 9 => exact ok2t_4_30
        | _ + 10 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 31 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_31
        | 1 => exact ok2t_4_32
        | 2 => exact ok2t_4_33
        | 3 => exact ok2t_4_34
        | 4 => exact ok2t_4_35
        | 5 => exact ok2t_4_36
        | 6 => exact ok2t_4_37
        | 7 => exact ok2t_4_38
        | 8 => exact ok2t_4_39
        | 9 => exact ok2t_4_40
        | 10 => exact ok2t_4_41
        | _ + 11 => omega))
    else
      (if h_42_63 : j < 63 then
      (if h_42_52 : j < 52 then
      by
        rcases Nat.exists_eq_add_of_le (show 42 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_42
        | 1 => exact ok2t_4_43
        | 2 => exact ok2t_4_44
        | 3 => exact ok2t_4_45
        | 4 => exact ok2t_4_46
        | 5 => exact ok2t_4_47
        | 6 => exact ok2t_4_48
        | 7 => exact ok2t_4_49
        | 8 => exact ok2t_4_50
        | 9 => exact ok2t_4_51
        | _ + 10 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 52 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_52
        | 1 => exact ok2t_4_53
        | 2 => exact ok2t_4_54
        | 3 => exact ok2t_4_55
        | 4 => exact ok2t_4_56
        | 5 => exact ok2t_4_57
        | 6 => exact ok2t_4_58
        | 7 => exact ok2t_4_59
        | 8 => exact ok2t_4_60
        | 9 => exact ok2t_4_61
        | 10 => exact ok2t_4_62
        | _ + 11 => omega)
    else
      (if h_63_73 : j < 73 then
      by
        rcases Nat.exists_eq_add_of_le (show 63 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_63
        | 1 => exact ok2t_4_64
        | 2 => exact ok2t_4_65
        | 3 => exact ok2t_4_66
        | 4 => exact ok2t_4_67
        | 5 => exact ok2t_4_68
        | 6 => exact ok2t_4_69
        | 7 => exact ok2t_4_70
        | 8 => exact ok2t_4_71
        | 9 => exact ok2t_4_72
        | _ + 10 => omega
    else
      by
        rcases Nat.exists_eq_add_of_le (show 73 <= j by omega) with ⟨k, rfl⟩
        match k with
        | 0 => exact ok2t_4_73
        | 1 => exact ok2t_4_74
        | 2 => exact ok2t_4_75
        | 3 => exact ok2t_4_76
        | 4 => exact ok2t_4_77
        | 5 => exact ok2t_4_78
        | 6 => exact ok2t_4_79
        | 7 => exact ok2t_4_80
        | 8 => exact ok2t_4_81
        | 9 => exact ok2t_4_82
        | 10 => exact ok2t_4_83
        | _ + 11 => omega)))) g hg
    have hA0 : AvalOn (setOfPts (bP4.take 0)) g = 0 := by simp [AvalOn, setOfPts]
    dsimp only at hb; rw [hA0, sub_zero] at hb
    change (155 / 1000 : ℝ) * Aval g ^ 2 <= extraG g + (1 / 4 : ℝ) * Bval g
    linarith
end P3ShiftH2S2T2U2G1
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  P3ShiftH2S2T2U2G1.solution_aux
