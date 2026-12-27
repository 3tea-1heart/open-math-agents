import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
namespace P3ShiftH2S2T3U2G3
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
private def bP3 : List Nat := [1,2,3,5,6,7,10]
private def bH3 : L2M := [[[[(5,55),(10,40),(55,24),(58,5),(60,28),(72,104),(91,32)],[(36,339),(64,254)],[(85,155)],[(33,345),(54,279),(76,-153)],[(40,383)],[],[]],[[(6,218),(16,-68),(26,190),(38,-106),(43,-59),(46,118),(77,216)],[(5,257),(10,-64),(55,289),(58,-172),(60,34),(72,-70),(91,-29)],[(36,279),(64,357)],[(27,128),(39,29),(42,-204),(49,441)],[(33,522)],[(40,311)],[]],[[(4,350),(11,128),(56,-112),(57,-100),(59,-13),(71,280)],[(6,192),(16,298),(26,180),(38,-102),(43,45),(46,476)],[(5,350),(10,128),(55,-112),(58,-100),(60,-13),(72,280)],[(32,157),(53,408)],[(27,538)],[(33,157),(54,408)],[]],[[(2,195),(12,152),(20,49),(24,-132),(69,13),(73,-226),(79,-3),(87,-25)],[(31,525)],[],[(5,-94),(10,302),(55,224),(58,90),(60,-67),(72,-50),(91,-13)],[(36,516)],[(85,106)],[(40,496)]],[[(0,219),(1,67),(7,-35),(9,66),(14,37),(15,32),(18,-33),(23,214),(70,280)],[(2,259),(12,208),(20,572)],[(31,62),(34,340)],[(6,673)],[(5,274),(10,-13),(55,-184),(58,274),(60,-56),(72,9),(91,5)],[(36,233),(64,341)],[(33,280),(54,321),(76,-117)]],[[(3,151),(13,-53),(19,29),(25,227),(68,319)],[(0,24),(1,139),(7,225),(9,206),(14,63),(15,-86),(18,160),(23,560)],[(2,695)],[(4,157),(11,634)],[(6,248),(16,170),(26,542)],[(5,191),(10,171),(55,-191),(58,-147),(60,-48),(72,-121),(91,-5)],[(27,137),(39,504)]],[[(8,301),(17,98),(61,77),(62,76),(65,351)],[(22,241),(28,230),(47,-87),(66,333)],[(50,-166),(89,61)],[(0,147),(1,90),(7,55),(9,658)],[(2,270),(12,626)],[(31,33),(34,517)],[(5,268),(10,166),(58,51),(60,394)]]],[[[(4,326),(11,-70),(56,275),(57,-125),(59,-1),(71,-11),(90,13)],[(6,9),(16,36),(26,27),(38,-7),(43,-2),(46,26),(77,-107),(83,60)],[(5,326),(10,-70),(55,275),(58,-125),(60,-1),(72,-11),(91,13)],[(32,274),(53,-280),(75,3)],[(27,-78),(39,-93),(42,-71),(49,406)],[(33,274),(54,-280),(76,3)],[]],[[(37,279),(63,357)],[(4,257),(11,-64),(56,289),(57,-172),(59,34),(71,-70),(90,-29)],[(6,4),(16,235),(26,-127),(38,-90),(43,152),(46,118),(77,216)],[(41,311)],[(32,522)],[(27,128),(39,-190),(42,80),(49,441)],[]],[[(0,722)],[(2,163),(12,12),(20,54),(24,202),(69,-149),(73,100),(79,207)],[(31,418),(34,-50)],[(6,233),(16,234),(26,-86),(38,-34),(43,-231),(46,-8),(77,-185),(83,62)],[(5,359),(10,255),(55,400)],[(36,171),(64,-340)],[(33,174),(54,-281),(76,234)]],[[(3,184),(13,18),(19,384),(25,269),(68,152),(74,248)],[(0,201),(1,-278),(7,181),(9,-1),(14,-1),(15,105),(18,125),(23,94),(70,-126)],[(2,184),(12,18),(20,384),(24,269),(69,152),(73,248)],[(4,688)],[(6,226),(16,1),(26,-75),(38,187),(43,100),(46,-223),(77,125),(83,-136)],[(5,688)],[(27,-119),(39,21),(42,16),(49,433)]],[[(30,418),(35,-50)],[(3,163),(13,12),(19,54),(25,202),(68,-149),(74,100),(80,207)],[(0,250),(1,95),(7,671)],[(37,171),(63,-340)],[(4,359),(11,255),(56,400)],[(6,64),(16,76),(26,241),(38,8),(43,321),(46,-8),(77,-185),(83,62)],[(32,174),(53,-281),(75,234)]],[[(21,563)],[(8,283),(17,177),(61,65),(62,-117),(65,-94),(78,214)],[(22,563)],[(3,148),(13,278),(19,53),(25,545)],[(0,212),(1,82),(7,138),(9,123),(14,89),(15,618)],[(2,148),(12,278),(20,53),(24,545)],[(6,293),(16,-25),(26,-120),(38,118),(43,145),(46,251),(77,-26),(83,162)]]],[[[(84,155)],[(37,339),(63,254)],[(4,55),(11,40),(56,24),(57,5),(59,28),(71,104),(90,32)],[],[(41,383)],[(32,345),(53,279),(75,-153)],[]],[[(3,695)],[(0,236),(1,96),(7,-75),(9,125),(14,176),(15,-86),(18,582)],[(2,151),(12,-53),(20,29),(24,227),(69,319)],[(4,191),(11,171),(56,-191),(57,-147),(59,-48),(71,-121),(90,-5)],[(6,65),(16,616)],[(5,157),(10,634)],[(27,137),(39,129),(42,487)]],[[(30,62),(35,340)],[(3,259),(13,208),(19,572)],[(0,52),(1,101),(7,202),(9,56),(14,51),(15,32),(18,197),(23,-91),(70,280)],[(37,233),(63,341)],[(4,274),(11,-13),(56,-184),(57,274),(59,-56),(71,9),(90,5)],[(6,374),(16,232),(26,-163),(38,36),(43,481)],[(32,280),(53,321),(75,-117)]],[[],[(30,525)],[(3,195),(13,152),(19,49),(25,-132),(68,13),(74,-226),(80,-3),(86,-25)],[(84,106)],[(37,516)],[(4,-94),(11,302),(56,224),(57,90),(59,-67),(71,-50),(90,-13)],[(41,496)]],[[(51,-166),(88,61)],[(21,241),(29,230),(48,-87),(67,333)],[(8,301),(17,125),(61,5),(62,359)],[(30,33),(35,517)],[(3,270),(13,626)],[(0,114),(1,97),(7,102),(9,206),(14,625)],[(4,268),(11,166),(57,51),(59,394)]]],[[[(22,-54),(28,-42),(47,450)],[(50,316),(89,-21)],[],[(2,36),(12,66),(20,-34),(24,27),(69,-55),(73,74),(79,-9),(87,-11)],[(31,355),(34,-158)],[],[(36,347),(64,-347)]],[[(8,268),(17,459),(61,390)],[(22,-228),(28,193),(47,399),(66,51),(81,68)],[(50,416),(89,-23)],[(0,222),(1,152),(7,-108),(9,180),(14,-79),(15,-206),(18,87),(23,-157),(70,-131)],[(2,-40),(12,87),(20,353),(24,-2),(69,123),(73,152),(79,-96),(87,-9)],[(31,364),(34,-148)],[(5,281),(10,365),(55,16),(58,399)]],[[(21,1),(29,-132),(48,395),(67,58),(82,199)],[(8,668)],[(22,1),(28,-132),(47,395),(66,58),(81,199)],[(3,165),(13,-78),(19,212),(25,204),(68,-139),(74,-100),(80,-183),(86,5)],[(0,140),(1,697)],[(2,165),(12,-78),(20,212),(24,204),(69,-139),(73,-100),(79,-183),(87,5)],[(6,180),(16,263),(26,156),(38,505)]],[[(52,423)],[(45,273)],[],[(8,206),(17,-58),(61,245),(62,-35),(65,-155),(78,-80),(92,-3)],[(22,229),(28,110),(47,440),(66,59),(81,-64)],[(50,427)],[(2,62),(12,136),(20,68),(24,147),(69,122),(73,-147),(79,112),(87,145)]]],[[[(21,-187),(29,329),(48,-10),(67,-45),(82,92)],[(8,17),(17,386),(61,142),(62,-8),(65,-7),(78,56)],[(22,-187),(28,329),(47,-10),(66,-45),(81,92)],[(3,2),(13,27),(19,426),(25,80),(68,96),(74,84),(80,-80),(86,13)],[(0,-31),(1,64),(7,-31),(9,-13),(14,-10),(15,95),(18,38),(23,29),(70,13)],[(2,2),(12,27),(20,426),(24,80),(69,96),(73,84),(79,-80),(87,13)],[(6,334),(16,-34),(26,-141),(38,196),(43,162),(46,-136),(77,67),(83,-67)]],[[(51,416),(88,-23)],[(21,-228),(29,193),(48,399),(67,51),(82,68)],[(8,268),(17,602)],[(30,364),(35,-148)],[(3,-40),(13,87),(19,353),(25,-2),(68,123),(74,152),(80,-96),(86,-9)],[(0,-4),(1,197),(7,212),(9,-19),(14,196),(15,-206),(18,-127),(23,127),(70,-131)],[(4,281),(11,365),(56,16),(57,399)]],[[(44,391)],[(52,407)],[(45,391)],[(21,62),(29,532)],[(8,-52),(17,387),(61,142),(62,-4),(65,-3),(78,41),(92,-4)],[(22,62),(28,532)],[(0,104),(1,14),(7,71),(9,202),(14,146),(15,15),(18,-238),(23,-180),(70,24)]]],[[[],[(51,316),(88,-21)],[(21,-54),(29,-42),(48,450)],[],[(30,355),(35,-158)],[(3,36),(13,66),(19,-34),(25,27),(68,-55),(74,74),(80,-9),(86,-11)],[(37,347),(63,-347)]],[[],[(44,273)],[(52,423)],[(51,427)],[(21,229),(29,110),(48,440),(67,59),(82,-64)],[(8,206),(17,114),(61,-224),(62,-159),(65,-2),(78,-80),(92,-3)],[(3,62),(13,136),(19,68),(25,147),(68,122),(74,-147),(80,112),(86,145)]]],[[[],[],[],[(44,480)],[(52,408)],[(45,480)],[(8,72),(17,46),(61,17),(62,72),(65,58),(78,-32),(92,26)]]]]
private def bG3 : L2M := [[[[(69,302)],[(60,322)],[(61,20),(66,308)],[(54,339)],[(16,640),(23,538)],[(3,3453),(32,471)],[(14,2039)]],[[(61,321)],[(71,20),(83,175)],[(16,966)],[(3,1267),(32,118),(52,343)],[(5,3819),(20,666)],[(1,1763),(12,-2429),(42,-265),(43,-72),(75,290)]],[[(53,17),(65,309)],[(3,4155)],[(5,-542),(20,-27),(44,295),(81,234)],[(4,4155)],[(0,4347)]],[[(34,464)],[(14,299),(27,499)],[(1,4275)],[(18,797)]],[[(1,299),(12,-396),(42,-57),(43,384)],[(0,-585),(10,1067),(13,2758)],[(7,-22),(40,-165),(50,346)]],[[(2,2712),(11,2891)],[(9,3114)]],[[(63,313)]]],[[[(71,299)],[(53,342)],[(3,-212),(32,-36),(76,287)],[(5,1475),(20,144),(44,379)],[(4,-207),(33,-137),(45,-49),(82,191)],[(0,-2074),(10,2135),(13,-638),(28,492)]],[[(47,359)],[(5,3878)],[(4,1268),(33,138),(45,375)],[(17,961)],[(2,1763),(11,-2416),(37,443)]],[[(14,-616),(27,-207),(72,297)],[(1,1021),(12,730),(42,411)],[(0,517),(10,3003)],[(7,2534),(40,174),(50,-127),(62,316)]],[[(0,-619),(10,856),(13,967),(28,215),(31,225),(77,279)],[(2,1018),(11,732),(37,-247),(41,16),(59,326)],[(9,1183),(22,44),(29,488)]],[[(15,-617),(21,-178),(68,303)],[(8,2530),(36,130),(51,343)]],[[(6,2751),(30,482)]]],[[[(70,302)],[(4,3453),(33,471)],[(17,650),(26,511)],[(55,339)],[(15,2038)]],[[(1,2712),(12,2891)],[(0,-590),(10,1066),(13,2713),(28,-132),(31,471)],[(2,4275)],[(9,3099),(22,-31),(29,-68),(73,-8),(80,266)]],[[(2,290),(11,-389),(37,-48),(41,416)],[(15,291),(21,551)],[(8,-26),(36,-129),(51,-157),(79,268)]],[[(35,464)],[(19,796)]],[[(46,90),(74,293)]]],[[[(38,441)],[(18,148),(25,517)],[(7,3402)],[(57,334)]],[[(7,585),(40,440)],[(9,408),(22,539)],[(63,82),(78,273)]],[[(8,3402)],[(6,3736)]],[[(56,335)]]],[[[(9,31),(22,-14),(29,94),(73,295)],[(8,590),(36,447)],[(6,652),(30,171),(64,309)]],[[(19,168),(24,517)],[(46,362)]],[[(58,332)]]],[[[(39,441)],[(49,351)]],[[(48,356)]]],[[[(67,304)]]]]
private theorem ok2s_3 : (sp4Sorted bH3 && sp4Sorted bG3) = true := by decide
private def bDT3 : List (List Nat) := mkDiffTbl bP3
private theorem ok2t_3_0 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 0 1 = true := by decide
private theorem ok2t_3_1 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 1 1 = true := by decide
private theorem ok2t_3_2 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 2 1 = true := by decide
private theorem ok2t_3_3 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 3 1 = true := by decide
private theorem ok2t_3_4 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 4 1 = true := by decide
private theorem ok2t_3_5 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 5 1 = true := by decide
private theorem ok2t_3_6 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 6 1 = true := by decide
private theorem ok2t_3_7 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 7 1 = true := by decide
private theorem ok2t_3_8 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 8 1 = true := by decide
private theorem ok2t_3_9 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 9 1 = true := by decide
private theorem ok2t_3_10 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 10 1 = true := by decide
private theorem ok2t_3_11 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 11 1 = true := by decide
private theorem ok2t_3_12 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 12 1 = true := by decide
private theorem ok2t_3_13 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 13 1 = true := by decide
private theorem ok2t_3_14 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 14 1 = true := by decide
private theorem ok2t_3_15 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 15 1 = true := by decide
private theorem ok2t_3_16 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 16 1 = true := by decide
private theorem ok2t_3_17 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 17 1 = true := by decide
private theorem ok2t_3_18 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 18 1 = true := by decide
private theorem ok2t_3_19 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 19 1 = true := by decide
private theorem ok2t_3_20 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 20 1 = true := by decide
private theorem ok2t_3_21 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 21 1 = true := by decide
private theorem ok2t_3_22 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 22 1 = true := by decide
private theorem ok2t_3_23 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 23 1 = true := by decide
private theorem ok2t_3_24 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 24 1 = true := by decide
private theorem ok2t_3_25 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 25 1 = true := by decide
private theorem ok2t_3_26 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 26 1 = true := by decide
private theorem ok2t_3_27 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 27 1 = true := by decide
private theorem ok2t_3_28 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 28 1 = true := by decide
private theorem ok2t_3_29 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 29 1 = true := by decide
private theorem ok2t_3_30 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 30 1 = true := by decide
private theorem ok2t_3_31 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 31 1 = true := by decide
private theorem ok2t_3_32 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 32 1 = true := by decide
private theorem ok2t_3_33 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 33 1 = true := by decide
private theorem ok2t_3_34 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 34 1 = true := by decide
private theorem ok2t_3_35 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 35 1 = true := by decide
private theorem ok2t_3_36 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 36 1 = true := by decide
private theorem ok2t_3_37 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 37 1 = true := by decide
private theorem ok2t_3_38 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 38 1 = true := by decide
private theorem ok2t_3_39 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 39 1 = true := by decide
private theorem ok2t_3_40 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 40 1 = true := by decide
private theorem ok2t_3_41 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 41 1 = true := by decide
private theorem ok2t_3_42 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 42 1 = true := by decide
private theorem ok2t_3_43 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 43 1 = true := by decide
private theorem ok2t_3_44 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 44 1 = true := by decide
private theorem ok2t_3_45 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 45 1 = true := by decide
private theorem ok2t_3_46 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 46 1 = true := by decide
private theorem ok2t_3_47 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 47 1 = true := by decide
private theorem ok2t_3_48 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 48 1 = true := by decide
private theorem ok2t_3_49 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 49 1 = true := by decide
private theorem ok2t_3_50 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 50 1 = true := by decide
private theorem ok2t_3_51 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 51 1 = true := by decide
private theorem ok2t_3_52 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 52 1 = true := by decide
private theorem ok2t_3_53 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 53 1 = true := by decide
private theorem ok2t_3_54 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 54 1 = true := by decide
private theorem ok2t_3_55 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 55 1 = true := by decide
private theorem ok2t_3_56 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 56 1 = true := by decide
private theorem ok2t_3_57 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 57 1 = true := by decide
private theorem ok2t_3_58 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 58 1 = true := by decide
private theorem ok2t_3_59 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 59 1 = true := by decide
private theorem ok2t_3_60 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 60 1 = true := by decide
private theorem ok2t_3_61 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 61 1 = true := by decide
private theorem ok2t_3_62 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 62 1 = true := by decide
private theorem ok2t_3_63 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 63 1 = true := by decide
private theorem ok2t_3_64 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 64 1 = true := by decide
private theorem ok2t_3_65 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 65 1 = true := by decide
private theorem ok2t_3_66 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 66 1 = true := by decide
private theorem ok2t_3_67 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 67 1 = true := by decide
private theorem ok2t_3_68 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 68 1 = true := by decide
private theorem ok2t_3_69 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 69 1 = true := by decide
private theorem ok2t_3_70 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 70 1 = true := by decide
private theorem ok2t_3_71 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 71 1 = true := by decide
private theorem ok2t_3_72 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 72 1 = true := by decide
private theorem ok2t_3_73 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 73 1 = true := by decide
private theorem ok2t_3_74 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 74 1 = true := by decide
private theorem ok2t_3_75 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 75 1 = true := by decide
private theorem ok2t_3_76 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 76 1 = true := by decide
private theorem ok2t_3_77 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 77 1 = true := by decide
private theorem ok2t_3_78 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 78 1 = true := by decide
private theorem ok2t_3_79 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 79 1 = true := by decide
private theorem ok2t_3_80 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 80 1 = true := by decide
private theorem ok2t_3_81 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 81 1 = true := by decide
private theorem ok2t_3_82 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 82 1 = true := by decide
private theorem ok2t_3_83 : h2cP3TriSlice bP3 bDT3 0 31 31 31 200 16 8 bH3 bG3 83 1 = true := by decide
private def bP4 : List Nat := [1,2,5,6,8,10,11]
private def bH4_0 : L2R := [[[(5,146),(18,45),(65,18),(75,8),(107,-17),(111,-250),(121,78),(131,-107),(149,7),(164,5),(178,5)],[(24,-280),(26,645),(28,90),(39,64),(58,613),(116,46),(138,-37),(175,5)],[(46,696),(73,-540),(127,164)],[(56,-107),(61,650),(129,73),(152,-7),(186,3)],[(68,-148),(79,755)],[(96,557)],[]],[[(2,156),(21,347),(42,520),(89,-170),(103,-290),(105,-187),(119,-158),(146,17),(171,6)],[(5,548),(18,-155),(65,-51),(75,219),(100,-254),(107,-48),(111,71),(121,-41),(131,128)],[(54,924)],[(46,936)],[(44,939)],[(101,524)],[(96,15)]],[[(3,479),(8,-193),(31,75),(40,512),(72,-144),(94,-90),(118,157),(133,-83),(139,28),(144,65),(172,6)],[(13,23),(16,-243),(30,13),(47,-3),(50,927)],[(5,119),(18,368),(65,114),(75,555),(100,16),(107,32),(111,-8),(121,217)],[(24,282),(26,282),(28,91),(39,-279),(58,865)],[(12,56),(33,8),(48,382),(70,-59),(82,750)],[(56,27),(61,854)],[(44,601),(92,599)]],[[(4,336),(7,314),(22,248),(32,-122),(35,-320),(81,-141),(93,-170),(114,-165),(117,-97),(123,-96),(134,76),(176,5)],[(3,412),(8,636),(31,169),(40,953)],[(2,603),(21,1073)],[(5,291),(18,552),(65,-141),(75,-359),(100,-122),(107,-218),(111,327)],[(36,961)],[(46,584),(73,-532),(127,-37),(161,10),(184,3)],[(56,-210),(61,815),(129,147)]],[[(0,548),(14,127),(69,259),(86,-6),(90,-98),(109,-250),(113,302)],[(9,-178),(10,217),(15,1108)],[(36,93),(51,926)],[(33,-295),(48,930)],[(5,373),(18,196),(65,723),(75,168),(100,-77),(107,-158),(111,-9),(121,-4),(131,-17),(149,-44),(164,13)],[(68,-194),(79,679),(156,12),(166,7)],[(54,261),(85,673)]],[[(6,297),(17,172),(66,240),(76,-112),(99,-57),(108,407)],[(23,-45),(25,1050)],[(4,302),(7,1189)],[(3,1294)],[(0,333),(14,517),(69,787)],[(5,297),(18,172),(65,240),(75,-112),(100,-57),(107,407)],[(24,-45),(26,1050)]],[[(1,357),(20,261),(41,289),(88,128),(104,519)],[(6,1239)],[(9,131),(10,1148)],[(4,186),(7,361),(22,1066)],[(13,1114)],[(2,574),(21,467),(42,951)],[(5,508),(18,167),(65,57),(75,40),(100,544)]]]
private def bH4_1 : L2R := [[[(12,-326),(33,760),(48,373),(70,355),(82,-24),(143,14),(182,3)],[(2,194),(21,122),(42,46),(89,20),(103,-27),(105,-18),(119,218)],[(68,805)],[(54,691),(85,-593),(153,29)],[(56,787),(61,7),(129,-40),(152,29)],[],[(101,-148),(168,7)]],[[(4,1287)],[(3,307),(8,147),(31,359),(40,93),(72,-154),(94,570)],[(2,456),(21,172),(42,-83),(89,-329),(103,-63),(105,498)],[(5,778),(18,459),(65,67),(75,762)],[(36,92),(51,-239),(63,842)],[(46,376),(73,770)],[(56,916)]],[[(9,346),(10,-250),(15,-15),(19,83),(27,-228),(55,918)],[(4,451),(7,3),(22,179),(32,-171),(35,182),(81,194),(93,-292),(114,-92),(117,241)],[(12,-195),(33,419),(48,71),(70,781)],[(2,254),(21,593),(42,-361),(89,140),(103,242),(105,19),(119,-11),(125,198)],[(24,272),(26,-16),(28,256),(39,958)],[(54,667),(85,-205),(188,3)],[(46,336),(73,752),(127,-39),(161,20)]],[[(13,-167),(16,144),(30,1002)],[(0,358),(14,291),(69,196),(86,-207),(90,624)],[(24,-97),(26,-88),(28,1010)],[(36,-372),(51,530),(63,395),(78,269),(97,-454),(136,101)],[(2,664),(21,-38),(42,-38),(89,15),(105,-293),(119,-30),(125,-63),(146,65)],[(44,464),(92,-471),(157,23)],[(68,646),(79,21),(156,26)]],[[(1,574),(20,467),(41,951)],[(6,508),(17,167),(66,57),(76,40),(99,544)],[(9,1155)],[(4,438),(7,297),(22,181),(32,-183),(35,978)],[(13,170),(16,1101)],[(2,357),(21,261),(42,289),(89,128),(103,519)],[(5,1239)]],[[(11,95),(34,982)],[(1,323),(20,70),(41,182),(88,627)],[(0,1378)],[(9,197),(10,176),(15,-92),(19,1092)],[(3,552),(8,323),(31,1000)],[(12,95),(33,982)],[(2,323),(21,70),(42,182),(89,627)]]]
private def bH4_2 : L2R := [[[(23,696),(25,-230),(29,36),(38,-248),(59,466),(115,256)],[(37,107),(52,-97),(64,559),(77,163),(98,555)],[(3,157),(8,62),(31,125),(40,12),(72,53),(94,-38),(118,-188),(133,-73),(139,83)],[(13,-170),(16,-146),(30,76),(47,72),(50,635),(87,26),(110,128),(140,38),(150,39)],[(9,30),(10,27),(15,-84),(19,139),(27,-47),(55,-127),(60,740),(141,74)],[(24,696),(26,-230),(28,36),(39,-248),(58,466),(116,256)],[(36,107),(51,-97),(63,559),(78,163),(97,555)]],[[(6,513),(17,1092)],[(23,1053)],[(4,338),(7,145),(22,-81),(32,200),(35,-113),(81,105),(93,571)],[(3,-182),(8,635),(31,74),(40,335),(72,262),(94,-13),(118,-67),(133,127)],[(0,470),(14,1109)],[(5,513),(18,1092)],[(24,1053)]],[[(11,1127)],[(1,1311)],[(0,323),(14,255),(69,-184),(86,-277),(90,-383),(109,102),(113,217),(124,-17),(147,59)],[(9,-170),(10,-151),(15,178),(19,179),(27,126),(55,79),(60,864)],[(3,402),(8,-20),(31,326),(40,-69),(72,652),(94,16),(118,81),(133,43),(139,58),(144,-30),(159,22)],[(12,1127)],[(2,1311)]],[[(57,27),(62,854)],[(43,601),(91,599)],[(6,119),(17,368),(66,114),(76,555),(99,16),(108,32),(112,-8),(122,217)],[(23,282),(25,282),(29,91),(38,-279),(59,865)],[(11,56),(34,8),(49,382),(71,-59),(83,750)],[(3,479),(8,326),(31,-93),(40,-436),(72,-144),(94,143),(118,110),(133,-83),(139,28),(144,66)],[(13,-237),(16,59),(30,18),(50,854),(87,-14),(110,360)]],[[(45,376),(74,770)],[(57,916)],[(1,456),(20,172),(41,-83),(88,-329),(104,-63),(106,498)],[(6,778),(17,459),(66,67),(76,762)],[(37,92),(52,-239),(64,842)],[(4,719),(7,144),(22,354),(32,997)],[(3,307),(8,210),(31,339),(40,-21),(72,-154),(94,-526),(118,220)]]]
private def bH4_3 : L2R := [[[(1,335),(20,673),(41,-293),(88,216),(104,361),(106,6),(120,31),(126,128),(145,-21),(181,5)],[(6,394),(17,586),(66,-136),(76,-436),(99,-56),(108,-234),(112,166),(122,108),(132,-6),(148,57)],[(9,9),(10,8),(15,-187),(19,-416),(27,-146),(55,754),(60,100),(141,56),(162,19)],[(4,-26),(7,-9),(22,51),(32,-31),(35,46),(81,-4),(93,61),(114,-32),(117,-46),(123,213)],[(13,114),(16,98),(30,-233),(47,931)],[(2,335),(21,673),(42,-293),(89,216),(103,361),(105,6),(119,31),(125,128),(146,-21),(180,5)],[(5,394),(18,586),(65,-136),(75,-436),(100,-56),(107,-234),(111,166),(121,108),(131,-6),(149,57)]],[[(37,148),(52,335),(64,-50),(77,760)],[(11,500),(34,-182),(49,261),(71,575),(83,-418),(142,66)],[(13,-140),(16,-120),(30,174),(47,801),(50,-141),(87,142),(110,-29),(140,80)],[(0,461),(14,489),(69,-30),(86,-6),(90,-8),(109,-92),(113,-197),(124,199)],[(4,295),(7,338),(22,99),(32,84),(35,51),(81,636),(93,-191),(114,10),(117,15),(123,-82),(134,109)],[(36,148),(51,335),(63,-50),(78,760)],[(12,500),(33,-182),(48,261),(70,575),(82,-418),(143,66)]],[[(45,584),(74,-532),(128,-37),(160,10),(185,3)],[(57,-210),(62,815),(130,147)],[(1,603),(20,1073)],[(6,291),(17,552),(66,-141),(76,-359),(99,-122),(108,-218),(112,327)],[(37,961)],[(4,197),(7,349),(22,-157),(32,298),(35,342),(81,-141),(93,-170),(114,-32),(117,-189),(123,-96),(134,76),(177,5)],[(3,412),(8,1158)]],[[(53,667),(84,-205),(189,3)],[(45,336),(74,752),(128,-39),(160,20)],[(11,-195),(34,419),(49,71),(71,781)],[(1,254),(20,593),(41,-361),(88,140),(104,242),(106,19),(120,-11),(126,198)],[(23,272),(25,-16),(29,256),(38,958)],[(9,-209),(10,372),(15,-219),(19,66),(27,83),(55,918),(173,5)],[(4,170),(7,75),(22,358),(32,322),(35,178),(81,194),(93,-292),(114,258)]]]
private def bH4_4 : L2R := [[[(6,324),(17,282),(66,810)],[(23,-10),(25,66),(29,568),(38,-533),(59,-372),(115,-73),(137,97)],[(4,305),(7,449),(22,-6),(32,111),(35,-34),(81,750)],[(3,457),(8,120),(31,278),(40,17),(72,772)],[(0,-140),(14,74),(69,46),(86,60),(90,84),(109,-19),(113,-41),(124,-62),(147,51),(163,13)],[(5,324),(18,282),(65,810)],[(24,-10),(26,66),(28,568),(39,-533),(58,-372),(116,-73),(138,97)]],[[(67,-194),(80,679),(155,12),(167,7)],[(53,261),(84,673)],[(37,93),(52,926)],[(34,-295),(49,930)],[(6,373),(17,196),(66,723),(76,168),(99,-77),(108,-158),(112,-9),(122,-4),(132,-17),(148,-44),(165,13)],[(0,548),(14,127),(69,259),(86,-91),(90,-36),(109,392)],[(9,195),(10,-202),(15,445),(19,-56),(27,1013)]],[[(43,464),(91,-471),(158,23)],[(67,646),(80,21),(155,26)],[(23,-97),(25,-88),(29,1010)],[(37,-372),(52,530),(64,395),(77,269),(98,-454),(135,101)],[(1,664),(20,-38),(41,-38),(88,15),(106,-293),(120,-30),(126,-63),(145,65)],[(13,117),(16,-187),(30,759),(47,-61),(50,9),(87,651)],[(0,358),(14,291),(69,196),(86,658)]]]
private def bH4_5 : L2R := [[[(95,557)],[],[(45,696),(74,-540),(128,164)],[(57,-107),(62,650),(130,73),(151,-7),(187,3)],[(67,-148),(80,755)],[(6,146),(17,45),(66,18),(76,8),(108,-17),(112,-250),(122,78),(132,-107),(148,7),(165,5),(179,5)],[(23,-280),(25,645),(29,90),(38,64),(59,613),(115,46),(137,-37),(174,5)]],[[(102,524)],[(95,15)],[(53,924)],[(45,936)],[(43,939)],[(1,156),(20,347),(41,520),(88,-170),(104,-290),(106,-187),(120,-158),(145,17),(170,6)],[(6,548),(17,-155),(66,-51),(76,219),(99,-254),(108,-48),(112,71),(122,-41),(132,128)]]]
private def bH4_6 : L2R := [[[],[(102,-148),(169,7)],[(67,805)],[(53,691),(84,-593),(154,29)],[(57,787),(62,7),(130,-40),(151,29)],[(11,-326),(34,760),(49,373),(71,355),(83,-24),(142,14),(183,3)],[(1,194),(20,122),(41,46),(88,20),(104,-27),(106,-18),(120,218)]]]
private def bH4 : L2M := [bH4_0,bH4_1,bH4_2,bH4_3,bH4_4,bH4_5,bH4_6]
private def bG4 : L2M := [[[[(78,542)],[(82,527)],[(35,1566)],[(18,6504)],[(26,4018)],[(12,7139)],[(7,7279)]],[[(80,528)],[(18,3801),(60,792)],[(23,5495)],[(77,566)],[(7,5996),(21,3507),(51,201),(61,792)],[(2,7759)]],[[(33,1790)],[(12,4285),(30,3377)],[(2,3366),(28,-1816),(44,1074)],[(0,8513)],[(5,1723),(22,5629),(36,1396)]],[[(7,1405),(21,1381),(51,95),(61,71),(74,583)],[(9,11),(14,6726)],[(5,7340)],[(1,-870),(6,7334)]],[[(12,2074),(30,-1194),(52,-241),(63,763)],[(11,7229)],[(16,6673)]],[[(13,7139)],[(8,5996),(20,3506),(47,202),(59,794)]],[[(3,5999),(27,3611)]]],[[[(75,572)],[(23,2752),(70,657)],[(26,1508),(65,753)],[(35,-315),(64,754)],[(2,5999),(28,3611)],[(9,7231)]],[[(12,867),(30,2685),(52,974)],[(7,-544),(21,6419)],[(9,2556),(14,3377),(48,1021)],[(5,1721),(22,5811)],[(1,8321)]],[[(2,1136),(28,2341),(44,-237),(55,854)],[(33,656),(45,1071)],[(1,-854),(6,7282),(39,68),(41,-102),(57,836)],[(11,885),(17,6631)]],[[(7,325),(21,3558),(51,985)],[(16,5769),(31,3347)],[(0,-3272),(4,7365)]],[[(8,7279)],[(3,7759)]],[[(10,7231)]]],[[[(16,536),(31,150),(53,56),(69,705)],[(0,4957),(4,-1764),(38,231),(40,1281)],[(1,3053),(6,-1847),(39,595),(41,1200)],[(32,1797)],[(13,870),(29,2690),(54,936)]],[[(5,1556),(22,1528),(36,221),(42,-13),(56,842)],[(11,682),(17,4902),(37,1389)],[(13,4289),(29,3377)],[(8,-546),(20,6420)]],[[(0,2423),(4,1507),(38,1387)],[(3,3381),(27,-1822),(49,1020)],[(10,2553),(15,3379),(46,1037)]],[[(34,1568)],[(19,3797),(62,767)]],[[(24,2747),(71,655)]]],[[[(1,-265),(6,1133),(39,1360)],[(16,2868),(31,777),(53,972)],[(8,1394),(20,1379),(47,156),(59,101),(73,590)],[(3,1126),(27,2355),(49,-273),(58,803)]],[[(5,945),(22,-906),(36,-124),(42,1154)],[(10,18),(15,6725)],[(32,603),(43,1099)]],[[(19,6500)],[(24,5488)]],[[(25,1516),(68,726)]]],[[[(11,771),(17,1528),(37,-136),(50,1018)],[(13,2074),(29,-1183),(54,-292),(66,738)],[(8,325),(20,3553),(47,1037)]],[[(25,4019)],[(72,593)]],[[(34,-286),(67,734)]]],[[[(79,542)],[(83,527)]],[[(81,528)]]],[[[(76,572)]]]]
private theorem ok2s_4 : (sp4Sorted bH4 && sp4Sorted bG4) = true := by decide
private def bDT4 : List (List Nat) := mkDiffTbl bP4
private theorem ok2t_4_0 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 0 1 = true := by decide
private theorem ok2t_4_1 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 1 1 = true := by decide
private theorem ok2t_4_2 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 2 1 = true := by decide
private theorem ok2t_4_3 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 3 1 = true := by decide
private theorem ok2t_4_4 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 4 1 = true := by decide
private theorem ok2t_4_5 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 5 1 = true := by decide
private theorem ok2t_4_6 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 6 1 = true := by decide
private theorem ok2t_4_7 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 7 1 = true := by decide
private theorem ok2t_4_8 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 8 1 = true := by decide
private theorem ok2t_4_9 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 9 1 = true := by decide
private theorem ok2t_4_10 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 10 1 = true := by decide
private theorem ok2t_4_11 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 11 1 = true := by decide
private theorem ok2t_4_12 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 12 1 = true := by decide
private theorem ok2t_4_13 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 13 1 = true := by decide
private theorem ok2t_4_14 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 14 1 = true := by decide
private theorem ok2t_4_15 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 15 1 = true := by decide
private theorem ok2t_4_16 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 16 1 = true := by decide
private theorem ok2t_4_17 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 17 1 = true := by decide
private theorem ok2t_4_18 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 18 1 = true := by decide
private theorem ok2t_4_19 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 19 1 = true := by decide
private theorem ok2t_4_20 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 20 1 = true := by decide
private theorem ok2t_4_21 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 21 1 = true := by decide
private theorem ok2t_4_22 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 22 1 = true := by decide
private theorem ok2t_4_23 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 23 1 = true := by decide
private theorem ok2t_4_24 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 24 1 = true := by decide
private theorem ok2t_4_25 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 25 1 = true := by decide
private theorem ok2t_4_26 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 26 1 = true := by decide
private theorem ok2t_4_27 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 27 1 = true := by decide
private theorem ok2t_4_28 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 28 1 = true := by decide
private theorem ok2t_4_29 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 29 1 = true := by decide
private theorem ok2t_4_30 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 30 1 = true := by decide
private theorem ok2t_4_31 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 31 1 = true := by decide
private theorem ok2t_4_32 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 32 1 = true := by decide
private theorem ok2t_4_33 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 33 1 = true := by decide
private theorem ok2t_4_34 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 34 1 = true := by decide
private theorem ok2t_4_35 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 35 1 = true := by decide
private theorem ok2t_4_36 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 36 1 = true := by decide
private theorem ok2t_4_37 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 37 1 = true := by decide
private theorem ok2t_4_38 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 38 1 = true := by decide
private theorem ok2t_4_39 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 39 1 = true := by decide
private theorem ok2t_4_40 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 40 1 = true := by decide
private theorem ok2t_4_41 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 41 1 = true := by decide
private theorem ok2t_4_42 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 42 1 = true := by decide
private theorem ok2t_4_43 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 43 1 = true := by decide
private theorem ok2t_4_44 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 44 1 = true := by decide
private theorem ok2t_4_45 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 45 1 = true := by decide
private theorem ok2t_4_46 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 46 1 = true := by decide
private theorem ok2t_4_47 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 47 1 = true := by decide
private theorem ok2t_4_48 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 48 1 = true := by decide
private theorem ok2t_4_49 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 49 1 = true := by decide
private theorem ok2t_4_50 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 50 1 = true := by decide
private theorem ok2t_4_51 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 51 1 = true := by decide
private theorem ok2t_4_52 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 52 1 = true := by decide
private theorem ok2t_4_53 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 53 1 = true := by decide
private theorem ok2t_4_54 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 54 1 = true := by decide
private theorem ok2t_4_55 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 55 1 = true := by decide
private theorem ok2t_4_56 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 56 1 = true := by decide
private theorem ok2t_4_57 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 57 1 = true := by decide
private theorem ok2t_4_58 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 58 1 = true := by decide
private theorem ok2t_4_59 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 59 1 = true := by decide
private theorem ok2t_4_60 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 60 1 = true := by decide
private theorem ok2t_4_61 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 61 1 = true := by decide
private theorem ok2t_4_62 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 62 1 = true := by decide
private theorem ok2t_4_63 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 63 1 = true := by decide
private theorem ok2t_4_64 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 64 1 = true := by decide
private theorem ok2t_4_65 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 65 1 = true := by decide
private theorem ok2t_4_66 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 66 1 = true := by decide
private theorem ok2t_4_67 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 67 1 = true := by decide
private theorem ok2t_4_68 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 68 1 = true := by decide
private theorem ok2t_4_69 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 69 1 = true := by decide
private theorem ok2t_4_70 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 70 1 = true := by decide
private theorem ok2t_4_71 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 71 1 = true := by decide
private theorem ok2t_4_72 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 72 1 = true := by decide
private theorem ok2t_4_73 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 73 1 = true := by decide
private theorem ok2t_4_74 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 74 1 = true := by decide
private theorem ok2t_4_75 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 75 1 = true := by decide
private theorem ok2t_4_76 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 76 1 = true := by decide
private theorem ok2t_4_77 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 77 1 = true := by decide
private theorem ok2t_4_78 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 78 1 = true := by decide
private theorem ok2t_4_79 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 79 1 = true := by decide
private theorem ok2t_4_80 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 80 1 = true := by decide
private theorem ok2t_4_81 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 81 1 = true := by decide
private theorem ok2t_4_82 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 82 1 = true := by decide
private theorem ok2t_4_83 : h2cP3TriSlice bP4 bDT4 0 23 23 23 200 32 8 bH4 bG4 83 1 = true := by decide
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  refine ⟨?_, ?_⟩
  ·
    intro g hg
    have hb := l2p3_slice_bound bP3 bDT3 0 31 31 31 200 16 8 1 84 155 155 155 bH3 bG3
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
    have hA0 : AvalOn (setOfPts (bP3.take 0)) g = 0 := by simp [AvalOn, setOfPts]
    dsimp only at hb; rw [hA0, sub_zero] at hb
    change (155 / 1000 : ℝ) * Aval g ^ 2 <= extraG g + (1 / 4 : ℝ) * Bval g
    linarith
  ·
    intro g hg
    have hb := l2p3_slice_bound bP4 bDT4 0 23 23 23 200 32 8 1 84 115 115 115 bH4 bG4
      rfl (by decide) (by decide) ok2s_4 (fun j hj => match j with
        | 0 => ok2t_4_0
        | 1 => ok2t_4_1
        | 2 => ok2t_4_2
        | 3 => ok2t_4_3
        | 4 => ok2t_4_4
        | 5 => ok2t_4_5
        | 6 => ok2t_4_6
        | 7 => ok2t_4_7
        | 8 => ok2t_4_8
        | 9 => ok2t_4_9
        | 10 => ok2t_4_10
        | 11 => ok2t_4_11
        | 12 => ok2t_4_12
        | 13 => ok2t_4_13
        | 14 => ok2t_4_14
        | 15 => ok2t_4_15
        | 16 => ok2t_4_16
        | 17 => ok2t_4_17
        | 18 => ok2t_4_18
        | 19 => ok2t_4_19
        | 20 => ok2t_4_20
        | 21 => ok2t_4_21
        | 22 => ok2t_4_22
        | 23 => ok2t_4_23
        | 24 => ok2t_4_24
        | 25 => ok2t_4_25
        | 26 => ok2t_4_26
        | 27 => ok2t_4_27
        | 28 => ok2t_4_28
        | 29 => ok2t_4_29
        | 30 => ok2t_4_30
        | 31 => ok2t_4_31
        | 32 => ok2t_4_32
        | 33 => ok2t_4_33
        | 34 => ok2t_4_34
        | 35 => ok2t_4_35
        | 36 => ok2t_4_36
        | 37 => ok2t_4_37
        | 38 => ok2t_4_38
        | 39 => ok2t_4_39
        | 40 => ok2t_4_40
        | 41 => ok2t_4_41
        | 42 => ok2t_4_42
        | 43 => ok2t_4_43
        | 44 => ok2t_4_44
        | 45 => ok2t_4_45
        | 46 => ok2t_4_46
        | 47 => ok2t_4_47
        | 48 => ok2t_4_48
        | 49 => ok2t_4_49
        | 50 => ok2t_4_50
        | 51 => ok2t_4_51
        | 52 => ok2t_4_52
        | 53 => ok2t_4_53
        | 54 => ok2t_4_54
        | 55 => ok2t_4_55
        | 56 => ok2t_4_56
        | 57 => ok2t_4_57
        | 58 => ok2t_4_58
        | 59 => ok2t_4_59
        | 60 => ok2t_4_60
        | 61 => ok2t_4_61
        | 62 => ok2t_4_62
        | 63 => ok2t_4_63
        | 64 => ok2t_4_64
        | 65 => ok2t_4_65
        | 66 => ok2t_4_66
        | 67 => ok2t_4_67
        | 68 => ok2t_4_68
        | 69 => ok2t_4_69
        | 70 => ok2t_4_70
        | 71 => ok2t_4_71
        | 72 => ok2t_4_72
        | 73 => ok2t_4_73
        | 74 => ok2t_4_74
        | 75 => ok2t_4_75
        | 76 => ok2t_4_76
        | 77 => ok2t_4_77
        | 78 => ok2t_4_78
        | 79 => ok2t_4_79
        | 80 => ok2t_4_80
        | 81 => ok2t_4_81
        | 82 => ok2t_4_82
        | 83 => ok2t_4_83
        | _ + 84 => by omega) g hg
    have hA0 : AvalOn (setOfPts (bP4.take 0)) g = 0 := by simp [AvalOn, setOfPts]
    dsimp only at hb; rw [hA0, sub_zero] at hb
    change (115 / 1000 : ℝ) * Aval g ^ 2 <= extraG g + (1 / 4 : ℝ) * Bval g
    linarith
end P3ShiftH2S2T3U2G3
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  P3ShiftH2S2T3U2G3.solution_aux
