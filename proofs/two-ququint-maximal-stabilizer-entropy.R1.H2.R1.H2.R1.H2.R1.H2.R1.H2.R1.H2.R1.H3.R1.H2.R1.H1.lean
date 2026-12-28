import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
namespace P3ShiftH2S2T3U2G1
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
private def bP0 : List Nat := [5,6,7,8,0,3,10]
private def bH0_0 : L2R := [[[(0,-30),(11,22),(15,75),(34,74),(41,13),(63,29),(79,-117),(93,-44),(99,20),(108,-16),(127,-37),(131,17)],[(12,302),(26,214),(37,34),(47,97),(77,-256),(103,71)],[(4,-41),(6,13),(18,384),(25,197),(58,-80),(62,161),(82,-104),(89,10),(96,14),(100,-15),(102,23),(148,9)],[(2,44),(19,17),(31,86),(40,362),(73,97),(78,113),(90,186),(97,25),(111,61)],[(7,418),(32,-55),(67,-184),(87,-61),(91,-93),(95,18),(104,52),(120,30),(123,10)],[(21,305),(39,153),(61,-216),(83,16),(107,8),(133,-10),(144,30)],[(3,356),(9,90),(48,-272),(65,-176),(88,22),(92,5),(112,61)]],[[(1,280),(13,-6),(42,97),(76,315)],[(0,103),(11,180),(15,69),(34,290),(41,-88),(63,-211),(79,197),(93,-25),(99,49),(108,-17),(127,-9),(131,22)],[(12,196),(26,524)],[(4,119),(6,197),(18,559)],[(17,143),(27,269),(51,-187),(74,-298),(121,25),(132,3),(136,37)],[(10,257),(23,-229),(28,-240),(52,395),(68,50),(128,48)],[(16,132),(24,-45),(35,-74),(45,470)]],[[(2,82),(19,37),(31,89),(40,356),(73,130),(78,140),(90,171),(97,92)],[(1,650)],[(0,281),(11,-79),(15,-134),(34,131),(41,98),(63,153),(79,9),(93,88),(99,-65),(108,-16),(127,48)],[(12,576)],[(21,556)],[(30,270),(36,-105),(66,-47),(85,258)],[(8,85),(14,574)]],[[(4,-9),(6,-56),(18,348),(25,131),(58,-89),(62,110),(82,-79),(89,-84),(96,-8),(100,-54),(102,-31),(148,-15)],[(2,311),(19,-21),(31,179),(40,477)],[(1,335),(13,55),(42,477)],[(0,-8),(11,280),(15,48),(34,59),(41,-198),(63,262),(79,56),(93,-48),(99,31),(108,66)],[(10,86),(23,180),(28,-255),(52,164),(68,385)],[(7,615)],[(5,298),(20,246),(43,125),(60,430)]],[[(3,246),(9,63),(48,-248),(65,-171),(88,154),(92,-57),(112,45),(118,-17),(125,6),(146,-14)],[(22,146),(38,5),(50,-293),(59,64),(94,-9),(106,11),(129,24),(158,11)],[(5,322),(20,113),(43,476)],[(8,-145),(14,259),(29,194),(53,122),(71,370)],[(0,201),(11,123),(15,-116),(34,-36),(41,205),(63,-118),(79,51),(93,-105),(99,86)],[(2,256),(19,263),(31,18),(40,377),(73,206),(78,-21),(90,56),(97,27),(111,35),(124,49)],[(46,258),(70,375)]],[[(5,-22),(20,129),(43,320),(60,250),(81,-40),(84,-169),(116,22),(130,-14),(135,26),(154,17)],[(8,45),(14,244),(29,-359),(53,184),(71,292),(114,13),(126,-14),(139,35)],[(16,-205),(24,184),(35,-144),(45,103),(75,342)],[(3,641)],[(4,276),(6,94),(18,311),(25,97),(58,-86),(62,423)],[(0,215),(11,192),(15,159),(34,-170),(41,-79),(63,-151),(79,-97),(93,153)],[(33,301),(64,-354),(109,39)]],[[(7,313),(32,-3),(67,-179),(87,-137),(91,-128),(95,-21),(104,71)],[(30,141),(36,170),(66,410)],[(10,588)],[(21,243),(39,479)],[(57,364),(149,3)],[(54,377),(151,21)],[(0,93),(11,71),(15,202),(34,28),(41,141),(63,82),(79,293)]]]
private def bH0_1 : L2R := [[[(2,380),(19,37),(31,-93),(40,-116),(73,97),(78,113),(90,186),(97,25),(111,61)],[(1,50),(13,45),(42,56),(76,-112),(80,-38),(86,-104),(98,18),(101,-29),(115,-11),(119,55)],[(0,70),(11,167),(15,103),(34,320),(41,-94),(63,-188),(79,146),(93,-29),(99,35),(108,16),(131,40)],[(12,-129),(26,328),(37,3),(47,-99),(77,267),(103,-22),(122,22),(152,-10),(159,10)],[(21,-3),(39,6),(61,58),(83,270)],[(30,-149),(36,350),(66,-211),(85,175),(113,60)],[(8,-186),(14,-4),(29,49),(53,402),(71,-179),(114,59)]],[[(4,253),(6,215),(18,263),(25,-61),(58,433)],[(2,294),(19,-21),(31,-9),(40,-120),(73,-33),(78,-4),(90,200)],[(1,299),(13,-22),(42,-155),(76,-194),(80,33),(86,78),(101,79)],[(0,273),(11,55),(15,79),(34,504)],[(10,-155),(23,-124),(28,108),(52,452)],[(7,338),(32,507)],[(5,216),(20,557)]],[[(12,-156),(26,271),(37,-69),(47,348),(77,260),(103,26),(122,48),(152,11),(159,10)],[(4,27),(6,231),(18,204),(25,-151),(58,33),(62,-117),(82,48),(89,178),(96,3),(100,-34),(102,-20),(148,24)],[(2,647)],[(1,87),(13,4),(42,353),(76,-157),(80,90),(86,188),(101,-32),(115,44),(119,-18)],[(30,-58),(36,273),(66,-205),(85,90),(113,12),(141,-17),(156,11)],[(17,560)],[(22,249),(38,5),(50,455)]],[[(16,562)],[(3,249),(9,172),(48,3),(65,122),(88,242)],[(22,553)],[(5,326),(20,265),(43,237),(60,-273),(81,-198),(84,-102),(116,35),(130,-9),(135,-15),(145,29)],[(1,240),(13,251),(42,56),(76,-116),(80,137),(86,-65),(98,89)],[(4,115),(6,622)],[(44,35),(72,357)]],[[(22,202),(38,88),(50,195),(59,-239),(94,-90),(106,68)],[(5,7),(20,255),(43,12),(60,-13),(81,-241),(84,-57),(116,56)],[(8,129),(14,-122),(29,-124),(53,446)],[(16,112),(24,305),(35,-385),(45,147),(75,119),(110,62)],[(12,-153),(26,235),(37,-105),(47,49),(77,313)],[(1,91),(13,236),(42,-39),(76,79),(80,-141),(86,227),(98,-55),(101,37),(115,57)],[(69,334),(140,7)]],[[(17,39),(27,521)],[(7,184),(32,238),(67,-65),(87,246)],[(30,66),(36,491)],[(10,85),(23,219),(28,96),(52,328),(68,-292),(128,-13),(137,36)],[],[(55,412),(153,17)],[(1,219),(13,181),(42,36),(76,47),(80,290)]]]
private def bH0_2 : L2R := [[[(12,301),(26,-227),(37,-43),(47,-113),(77,249),(103,-24),(122,26),(152,21)],[(4,93),(6,31),(18,87),(25,136),(58,353),(62,161),(82,-104),(89,10),(96,14),(100,-15),(102,23),(148,9)],[(2,61),(19,-13),(31,124),(40,30),(73,-17),(78,-83),(90,4),(97,-51),(111,40),(124,-6),(143,-30)],[(1,381),(13,-35),(42,-126),(76,-148),(80,85),(86,162),(98,16),(101,18),(115,33),(119,37)],[(30,371),(36,-157),(66,-196),(85,159),(113,5),(141,33)],[(17,18),(27,-174),(51,324),(74,-177),(121,53)],[(22,-97),(38,321),(50,107),(59,333),(94,7),(106,-17),(129,43)]],[[(0,275),(11,236),(15,-45),(34,234),(41,-81),(63,421)],[(12,224),(26,-253),(37,-69),(47,348),(77,260),(103,26),(122,48),(152,11),(159,10)],[(4,81),(6,47),(18,85),(25,150),(58,343),(62,170),(82,-108),(89,16),(96,40),(100,81)],[(2,254),(19,13),(31,-118),(40,95),(73,16),(78,60),(90,-190),(97,-16),(111,21),(124,6),(143,30)],[(7,349),(32,298),(67,401)],[(21,202),(39,-332),(61,275),(83,-204),(107,10),(133,39)],[(3,188),(9,596)]],[[(8,126),(14,116),(29,520)],[(16,164),(24,-32),(35,218),(45,-64),(75,286),(110,-36),(117,-48),(138,17)],[(3,76),(9,252),(48,-161),(65,159),(88,-95),(92,-31),(112,5),(118,35),(125,-18),(146,29)],[(22,66),(38,200),(50,-29),(59,433)],[(2,98),(19,294),(31,-114),(40,67),(73,-99),(78,-182),(90,6),(97,-27),(111,4),(124,15),(143,27)],[(12,321),(26,-161),(37,27),(47,-92),(77,220),(103,-18),(122,52)],[(49,460)]],[[(3,427),(9,196),(48,23),(65,413)],[(22,-150),(38,488)],[(5,181),(20,241),(43,-10),(60,-10),(81,277)],[(8,598)],[(0,650)],[(2,236),(19,90),(31,80),(40,-39),(73,356)],[(46,255),(70,-372),(105,44),(160,7)]],[[(21,144),(39,96),(61,428)],[(17,-111),(27,136),(51,454)],[(7,80),(32,268),(67,101),(87,-202),(91,-51),(95,-23),(104,4),(120,11),(123,51)],[(30,519)],[(54,405),(151,11)],[(56,378),(155,16)],[(2,101),(19,215),(31,128),(40,-44),(73,-102),(78,300)]]]
private def bH0_3 : L2R := [[[(1,67),(13,21),(42,351),(76,-148),(80,85),(86,162),(98,16),(101,18),(115,33),(119,37)],[(0,73),(11,348),(15,-21),(34,50),(41,-174),(63,233),(79,146),(93,-29),(99,35),(108,16),(131,40)],[(12,-55),(26,-44),(37,-63),(47,462)],[(4,113),(6,5),(18,10),(25,6),(58,66),(82,35),(89,-99),(96,-22),(100,-7),(102,74)],[(17,326),(27,-188),(51,46),(74,179),(132,39)],[(10,-145),(23,318),(28,-207),(52,52),(68,201),(128,23),(137,20),(147,29)],[(16,-5),(24,294),(35,242),(45,132),(75,-277),(110,-14),(117,41),(138,35)]],[[(5,632)],[(8,-71),(14,-156),(29,292),(53,30),(71,313),(114,26),(126,49)],[(16,145),(24,186),(35,493)],[(3,83),(9,288),(48,121),(65,-242),(88,-50),(92,-28),(112,17),(118,55)],[(4,86),(6,141),(18,-12),(25,137),(58,4),(62,140),(82,271)],[(0,184),(11,578)],[(33,213),(64,418)]],[[(16,-100),(24,541)],[(3,323),(9,216),(48,462)],[(22,-87),(38,123),(50,152),(59,-235),(94,152)],[(5,267),(20,98),(43,-230),(60,151),(81,50),(84,11),(116,10),(130,3),(135,37)],[(1,279),(13,288),(42,349),(76,-53),(80,14),(86,257)],[(4,198),(6,204),(18,-89),(25,-92),(58,-102),(62,169),(82,-154),(89,9),(96,99)],[(44,430),(72,-98),(150,14),(161,3)]],[[(10,63),(23,545)],[(21,-63),(39,154),(61,312),(83,-157),(107,66)],[(17,288),(27,77),(51,204),(74,353)],[(7,209),(32,-20),(67,275),(87,131),(91,93),(95,-22),(104,-31),(120,10),(123,6),(134,38)],[(55,360)],[(57,388),(149,23)],[(4,210),(6,-45),(18,117),(25,221),(58,17),(62,-106),(82,24),(89,239)]]]
private def bH0_4 : L2R := [[[(46,275),(70,240),(105,32),(160,-4)],[(69,294),(140,34)],[(33,293),(64,351),(109,12),(162,3)],[(49,296),(142,-18)],[(3,11),(9,7),(65,3)],[(8,-173),(14,4),(29,347),(53,50),(71,157),(114,34),(126,-13),(139,33)],[]],[[(33,507)],[(49,436),(142,31)],[(44,471)],[(46,469)],[(5,244),(20,-100),(43,134),(60,-235),(81,-36),(84,48),(130,41)],[(3,221),(9,-114),(48,199),(65,184),(88,-53),(92,31),(118,3),(125,49)],[]],[[(0,122),(11,232),(15,98),(34,102),(41,477)],[(12,-86),(26,59),(37,491)],[(4,203),(6,235),(18,23),(25,535)],[(2,217),(19,558)],[(7,301),(32,57),(67,25),(87,129),(91,-142),(95,-5),(104,-8),(120,53)],[(21,-192),(39,348),(61,247),(83,-149),(107,40),(133,17),(144,6),(157,11)],[(3,222),(9,84),(48,21),(65,75),(88,-107),(92,174)]]]
private def bH0_5 : L2R := [[[(44,313),(72,-71),(150,23)],[(46,315),(70,-327),(105,69)],[(69,380)],[(33,297),(64,-227),(109,65)],[(16,-167),(24,279),(35,-212),(45,18),(75,155),(110,17),(117,55)],[(5,6),(20,5),(43,3)],[]],[[(4,635)],[(2,225),(19,212),(31,516)],[(1,167),(13,576)],[(0,206),(11,122),(15,563)],[(10,206),(23,119),(28,521)],[(7,181),(32,78),(67,-130),(87,-49),(91,190)],[(5,124),(20,87),(43,80),(60,46),(81,-52),(84,267)]]]
private def bH0_6 : L2R := [[[(57,434)],[(56,436)],[(55,437)],[(54,438)],[],[],[(7,28),(32,11),(67,4),(91,-28),(95,104)]]]
private def bH0 : L2M := [bH0_0,bH0_1,bH0_2,bH0_3,bH0_4,bH0_5,bH0_6]
private def bG0 : L2M := [[[[(7,-533),(18,232),(43,-122),(46,-58),(67,422)],[(0,1016),(19,-168),(44,-19),(47,540)],[(16,-24),(48,-70),(59,-111),(60,135),(72,363)],[(14,938),(42,6),(53,36),(55,460)],[(3,1038),(9,-68),(37,148),(69,394)],[(11,930),(21,860),(41,635)],[(6,900),(62,444)]],[[(16,34),(48,42),(59,454)],[(14,1073),(42,601)],[(4,1087),(36,673)],[(1,-479),(17,2780)],[(8,1450),(35,718)],[(45,548)]],[[(4,1115),(36,-84),(54,11),(66,-97),(73,356)],[(7,820),(18,303),(43,601)],[(20,969),(34,48),(70,159),(77,323)],[(3,3847)],[(57,38),(83,157)]],[[(0,1411),(19,-266),(44,-85),(47,-95),(50,-102),(63,440)],[(11,2445),(21,1760)],[(1,1708),(17,1514),(30,888)],[(2,1706),(39,647)]],[[(5,2257),(32,810)],[(10,3558)],[(7,806),(18,2655)]],[[(12,1651),(22,1350)],[(14,3100)]],[[(75,335)]]],[[[(14,147),(42,-164),(53,74),(55,80),(68,-127),(74,339)],[(4,1493),(36,-81),(54,474)],[(7,817),(18,324),(43,-100),(46,-152),(67,-115),(79,302)],[(20,2202)],[(3,1766),(9,-1314),(37,662)],[(57,455)]],[[(7,1349),(18,79),(43,-119),(46,542)],[(0,1026),(19,-187),(44,88),(47,-16),(50,514)],[(11,2045),(21,-150),(41,-214),(49,-274),(82,238)],[(1,1875),(17,479),(30,155),(40,644)],[(2,1762),(39,30),(52,501)]],[[(16,25),(48,-150),(59,-53),(60,449)],[(8,3690)],[(20,1669),(34,789)],[(15,3064)]],[[(12,2324),(22,374),(24,1284)],[(13,3130)],[(0,-216),(19,2611)]],[[(31,886)],[(4,3846)]],[[(58,454)]]],[[[(0,-381),(19,99),(44,558)],[(16,-15),(48,539)],[(8,1279),(35,105),(38,30),(78,316)],[(20,1402),(34,64),(70,373)],[(15,1572),(71,364)]],[[(14,1077),(42,-48),(53,123),(55,-97),(68,421)],[(3,916),(9,663),(37,-64),(69,-13),(80,292)],[(11,1114),(21,1039),(41,325),(49,529)],[(6,1416),(62,39),(64,433)]],[[(31,-11),(61,447)],[(5,3771)],[(16,2878)]],[[(10,1086),(26,254),(33,794)],[(7,3704)]],[[(81,288)]]],[[[(4,-390),(36,-112),(54,-53),(66,426)],[(1,478),(17,609),(30,-96),(51,511)],[(8,841),(35,147),(38,659)],[(45,-17),(65,426)]],[[(10,2839),(26,1107)],[(12,3392)],[(14,2296),(42,118),(53,499)]],[[(13,1575),(25,1169)],[(0,4346)]],[[(56,457)]]],[[[(29,946)],[(27,1066)],[(3,-731),(9,3587)]],[[(23,1327)],[(11,3414)]],[[(6,3758)]]],[[[(28,950)],[(1,4024)]],[[(2,3955)]]],[[[(76,325)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private def bDT0 : List (List Nat) := mkDiffTbl bP0
private theorem ok2t_0_0 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 0 1 = true := by decide
private theorem ok2t_0_1 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 1 1 = true := by decide
private theorem ok2t_0_2 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 2 1 = true := by decide
private theorem ok2t_0_3 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 3 1 = true := by decide
private theorem ok2t_0_4 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 4 1 = true := by decide
private theorem ok2t_0_5 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 5 1 = true := by decide
private theorem ok2t_0_6 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 6 1 = true := by decide
private theorem ok2t_0_7 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 7 1 = true := by decide
private theorem ok2t_0_8 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 8 1 = true := by decide
private theorem ok2t_0_9 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 9 1 = true := by decide
private theorem ok2t_0_10 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 10 1 = true := by decide
private theorem ok2t_0_11 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 11 1 = true := by decide
private theorem ok2t_0_12 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 12 1 = true := by decide
private theorem ok2t_0_13 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 13 1 = true := by decide
private theorem ok2t_0_14 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 14 1 = true := by decide
private theorem ok2t_0_15 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 15 1 = true := by decide
private theorem ok2t_0_16 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 16 1 = true := by decide
private theorem ok2t_0_17 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 17 1 = true := by decide
private theorem ok2t_0_18 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 18 1 = true := by decide
private theorem ok2t_0_19 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 19 1 = true := by decide
private theorem ok2t_0_20 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 20 1 = true := by decide
private theorem ok2t_0_21 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 21 1 = true := by decide
private theorem ok2t_0_22 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 22 1 = true := by decide
private theorem ok2t_0_23 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 23 1 = true := by decide
private theorem ok2t_0_24 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 24 1 = true := by decide
private theorem ok2t_0_25 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 25 1 = true := by decide
private theorem ok2t_0_26 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 26 1 = true := by decide
private theorem ok2t_0_27 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 27 1 = true := by decide
private theorem ok2t_0_28 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 28 1 = true := by decide
private theorem ok2t_0_29 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 29 1 = true := by decide
private theorem ok2t_0_30 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 30 1 = true := by decide
private theorem ok2t_0_31 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 31 1 = true := by decide
private theorem ok2t_0_32 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 32 1 = true := by decide
private theorem ok2t_0_33 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 33 1 = true := by decide
private theorem ok2t_0_34 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 34 1 = true := by decide
private theorem ok2t_0_35 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 35 1 = true := by decide
private theorem ok2t_0_36 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 36 1 = true := by decide
private theorem ok2t_0_37 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 37 1 = true := by decide
private theorem ok2t_0_38 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 38 1 = true := by decide
private theorem ok2t_0_39 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 39 1 = true := by decide
private theorem ok2t_0_40 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 40 1 = true := by decide
private theorem ok2t_0_41 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 41 1 = true := by decide
private theorem ok2t_0_42 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 42 1 = true := by decide
private theorem ok2t_0_43 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 43 1 = true := by decide
private theorem ok2t_0_44 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 44 1 = true := by decide
private theorem ok2t_0_45 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 45 1 = true := by decide
private theorem ok2t_0_46 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 46 1 = true := by decide
private theorem ok2t_0_47 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 47 1 = true := by decide
private theorem ok2t_0_48 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 48 1 = true := by decide
private theorem ok2t_0_49 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 49 1 = true := by decide
private theorem ok2t_0_50 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 50 1 = true := by decide
private theorem ok2t_0_51 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 51 1 = true := by decide
private theorem ok2t_0_52 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 52 1 = true := by decide
private theorem ok2t_0_53 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 53 1 = true := by decide
private theorem ok2t_0_54 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 54 1 = true := by decide
private theorem ok2t_0_55 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 55 1 = true := by decide
private theorem ok2t_0_56 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 56 1 = true := by decide
private theorem ok2t_0_57 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 57 1 = true := by decide
private theorem ok2t_0_58 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 58 1 = true := by decide
private theorem ok2t_0_59 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 59 1 = true := by decide
private theorem ok2t_0_60 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 60 1 = true := by decide
private theorem ok2t_0_61 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 61 1 = true := by decide
private theorem ok2t_0_62 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 62 1 = true := by decide
private theorem ok2t_0_63 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 63 1 = true := by decide
private theorem ok2t_0_64 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 64 1 = true := by decide
private theorem ok2t_0_65 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 65 1 = true := by decide
private theorem ok2t_0_66 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 66 1 = true := by decide
private theorem ok2t_0_67 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 67 1 = true := by decide
private theorem ok2t_0_68 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 68 1 = true := by decide
private theorem ok2t_0_69 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 69 1 = true := by decide
private theorem ok2t_0_70 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 70 1 = true := by decide
private theorem ok2t_0_71 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 71 1 = true := by decide
private theorem ok2t_0_72 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 72 1 = true := by decide
private theorem ok2t_0_73 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 73 1 = true := by decide
private theorem ok2t_0_74 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 74 1 = true := by decide
private theorem ok2t_0_75 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 75 1 = true := by decide
private theorem ok2t_0_76 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 76 1 = true := by decide
private theorem ok2t_0_77 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 77 1 = true := by decide
private theorem ok2t_0_78 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 78 1 = true := by decide
private theorem ok2t_0_79 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 79 1 = true := by decide
private theorem ok2t_0_80 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 80 1 = true := by decide
private theorem ok2t_0_81 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 81 1 = true := by decide
private theorem ok2t_0_82 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 82 1 = true := by decide
private theorem ok2t_0_83 : h2cP3TriSlice bP0 bDT0 4 11 23 36 200 16 8 bH0 bG0 83 1 = true := by decide
private def bP1 : List Nat := [0,1,2,3,4,5,6]
private def bH1_0 : L2R := [[[(4,197),(9,196),(27,43),(32,46),(41,44),(50,66),(95,336)],[(3,-10),(8,710),(26,-508),(30,629),(39,21),(47,32),(97,101),(103,24),(105,-39),(112,170)],[(0,731),(6,44),(23,-545),(28,-407),(38,50),(49,74),(96,235),(100,-113),(104,118),(110,98),(115,-47),(122,-7),(153,32)],[(1,731),(5,44),(24,582),(31,447),(94,-5),(101,79),(106,-57),(109,-47),(114,118),(154,-29),(171,12)],[(2,-10),(7,710),(25,-508),(29,629),(40,21),(48,32),(98,101),(102,24),(108,-39),(111,170)],[(53,-140),(63,-233),(73,-163),(78,590),(144,-8),(149,51)],[(56,-265),(66,-62),(76,607),(79,-78),(146,52)]],[[(2,-22),(7,589),(25,-407),(29,454),(40,38),(48,56),(98,-74),(102,15),(108,181)],[(4,-22),(9,589),(27,409),(32,-452),(41,41),(50,61),(95,-57),(99,-76),(107,-74),(113,89),(117,124)],[(3,708),(8,710),(26,-976),(30,40),(39,49),(47,73),(97,230),(103,-35),(105,61),(112,51),(116,70),(120,-6),(173,12)],[(0,1436)],[(1,708),(5,710),(24,1014)],[(54,175),(62,-346),(72,659)],[(53,-276),(63,273),(73,-94),(78,652)]],[[(1,632),(5,23),(24,444),(31,311),(37,-57),(46,-84),(94,-79),(101,280)],[(2,-46),(7,1333)],[(4,632),(9,23),(27,444),(32,311),(41,-57),(50,-84),(95,-79),(99,280)],[(3,708),(8,710),(26,-13),(30,969)],[(0,708),(6,710),(23,50),(28,-929),(38,49),(49,73),(96,230),(100,-35),(104,61),(110,51),(115,70),(122,-6),(169,12)],[(57,797)],[(54,797)]],[[(0,632),(6,23),(23,-451),(28,-319),(38,-18),(49,-26),(96,105),(100,-254),(104,-46),(110,-38),(115,-54),(122,-6),(169,12)],[(1,708),(5,710),(24,-13),(31,969)],[(2,708),(7,710),(25,-13),(29,969)],[(4,632),(9,23),(27,-451),(32,-319),(41,-18),(50,-26),(95,105),(99,-254),(107,-46),(113,-38),(117,-54),(123,-6),(170,12)],[(3,-46),(8,1333)],[(55,244),(65,759)],[(57,244),(64,759)]],[[(3,-22),(8,589),(26,-407),(30,454),(39,38),(47,56),(97,-74),(103,15),(105,181)],[(0,708),(6,710),(23,-976),(28,40),(38,49),(49,73),(96,230),(100,-35),(104,61),(110,51),(115,70),(122,-6),(169,12)],[(1,1436)],[(2,708),(7,710),(25,-976),(29,40),(40,49),(48,73),(98,230),(102,-35),(108,61),(111,51),(118,70),(121,-6),(172,12)],[(4,-22),(9,589),(27,-407),(32,454),(41,38),(50,56),(95,-74),(99,15),(107,181)],[(56,175),(66,-346),(76,659)],[(55,-276),(65,273),(74,659)]],[[(11,467),(43,174),(52,397),(67,286),(83,-172),(85,-69),(90,537)],[(13,-472),(14,608),(17,-214),(33,953)],[(58,-241),(59,215),(69,-257),(71,-198),(84,635)],[(12,780),(15,-429),(16,371),(34,84),(36,568),(44,285),(61,-341),(87,535),(125,71)],[(10,1114),(42,414),(51,163),(68,118),(82,-80),(86,-137),(89,-439),(93,-276),(127,6),(133,-20),(135,61)],[(4,380),(9,87),(27,22),(32,24),(41,-335),(50,824)],[(3,561),(8,657),(26,-644),(30,257),(39,364),(47,541),(97,125),(103,-44),(105,43),(112,76),(116,-7),(120,83),(155,15),(162,18)]],[[(10,408),(42,80),(51,798)],[(11,1002),(43,864)],[(13,780),(14,-425),(17,377),(33,569),(35,431),(45,-368),(60,-245),(88,-328),(124,71)],[(58,-44),(59,782)],[(12,-472),(15,608),(16,-214),(34,258),(36,918)],[(2,561),(7,657),(25,-644),(29,257),(40,364),(48,541),(98,125),(102,-44),(108,43),(111,76),(118,-7),(121,83),(156,15),(161,18)],[(4,380),(9,87),(27,22),(32,24),(41,890)]]]
private def bH1_1 : L2R := [[[(1,-10),(5,710),(24,545),(31,-589),(37,27),(46,41),(94,129),(101,-58),(106,100),(109,-119),(114,70),(119,-6),(171,12)],[(2,197),(7,196),(25,43),(29,46),(40,44),(48,66),(98,336)],[(4,-10),(9,710),(27,545),(32,-589),(41,27),(50,41),(95,129),(99,-58),(107,100),(113,-119),(117,70),(123,-6),(170,12)],[(3,731),(8,44),(26,-545),(30,-407),(39,50),(47,74),(97,235),(103,-113),(105,118),(112,98),(116,-47),(120,-7),(155,32)],[(0,731),(6,44),(23,582),(28,447),(96,-5),(100,79),(104,-57),(110,-47),(115,118),(153,-29),(169,12)],[(57,-265),(64,-62),(75,-163),(77,590),(142,52)],[(54,-265),(62,-62),(72,607),(80,-78),(143,52)]],[[(0,708),(6,710),(23,1014)],[(1,-22),(5,589),(24,409),(31,-452),(37,41),(46,61),(94,-57),(101,-76),(106,-74),(109,89),(114,124)],[(2,-22),(7,589),(25,409),(29,-452),(40,41),(48,61),(98,-57),(102,-76),(108,-74),(111,89),(118,124)],[(4,708),(9,710),(27,1014)],[(3,1436)],[(55,175),(65,-346),(74,-94),(81,652)],[(57,175),(64,-346),(75,-94),(77,652)]],[[(3,708),(8,710),(26,50),(30,-929),(39,49),(47,73),(97,230),(103,-35),(105,61),(112,51),(116,70),(120,-6),(173,12)],[(0,632),(6,23),(23,444),(28,311),(38,-57),(49,-84),(96,-79),(100,280)],[(1,-46),(5,1333)],[(2,632),(7,23),(25,444),(29,311),(40,-57),(48,-84),(98,-79),(102,280)],[(4,708),(9,710),(27,50),(32,-929),(41,49),(50,73),(95,230),(99,-35),(107,61),(113,51),(117,70),(123,-6),(170,12)],[(56,244),(66,759)],[(55,797)]],[[(4,-46),(9,1333)],[(3,632),(8,23),(26,-451),(30,-319),(39,-18),(47,-26),(97,105),(103,-254),(105,-46),(112,-38),(116,-54),(120,-6),(173,12)],[(0,708),(6,710),(23,-13),(28,969)],[(1,708),(5,710),(24,50),(31,-929),(37,49),(46,73),(94,230),(101,-35),(106,61),(109,51),(114,70),(119,-6),(171,12)],[(2,632),(7,23),(25,-451),(29,-319),(40,-18),(48,-26),(98,105),(102,-254),(108,-46),(111,-38),(118,-54),(121,-6),(172,12)],[(53,244),(63,759)],[(56,797)]],[[(10,1002),(42,543),(51,207),(68,18),(82,321),(86,-284),(89,-138),(93,448),(127,6),(133,64)],[(11,408),(43,242),(52,210),(67,373),(83,85),(85,628)],[(13,-475),(14,608),(17,-207),(33,258),(35,918)],[(58,-185),(59,218),(69,-298),(70,-198),(71,-6),(84,-565),(91,281),(130,-54),(152,-31),(158,31)],[(12,780),(15,-425),(16,377),(34,569),(36,431),(44,-368),(61,-245),(87,-328),(125,-22),(131,68)],[(2,380),(7,87),(25,22),(29,24),(40,-335),(48,824)],[(4,561),(9,657),(27,722),(32,-175),(41,341),(50,507),(95,17),(99,18),(113,-41),(117,61),(123,87)]],[[(12,-475),(15,608),(16,-207),(34,953)],[(10,467),(42,83),(51,210),(68,373),(82,-236),(86,338),(89,-140),(93,461)],[(11,1114),(43,243),(52,207),(67,18),(83,639)],[(13,775),(14,-430),(17,381),(33,84),(35,568),(45,-205),(60,395),(88,535),(124,-22),(132,68)],[(58,-44),(59,-244),(69,-288),(70,214),(71,-358),(84,-459),(91,-286),(130,-11),(152,44)],[(1,561),(5,657),(24,722),(31,-175),(37,341),(46,507),(94,17),(101,18),(109,-41),(114,61),(119,87)],[(2,380),(7,87),(25,22),(29,24),(40,890)]]]
private def bH1_2 : L2R := [[[(3,731),(8,44),(26,582),(30,447),(97,-5),(103,79),(105,-57),(112,-47),(116,118),(155,-29),(173,12)],[(0,-10),(6,710),(23,545),(28,-589),(38,27),(49,41),(96,129),(100,-58),(104,100),(110,-119),(115,70),(122,-6),(169,12)],[(1,197),(5,196),(24,43),(31,46),(37,44),(46,66),(94,336)],[(2,-10),(7,710),(25,545),(29,-589),(40,27),(48,41),(98,129),(102,-58),(108,100),(111,-119),(118,70),(121,-6),(172,12)],[(4,731),(9,44),(27,582),(32,447),(95,-5),(99,79),(107,-57),(113,-47),(117,118),(157,-29),(170,12)],[(56,-140),(66,-233),(76,-163),(79,590),(146,-8),(151,51)],[(55,-265),(65,-62),(74,-163),(81,590),(145,52)]],[[(4,1436)],[(3,708),(8,710),(26,1014)],[(0,-22),(6,589),(23,409),(28,-452),(38,41),(49,61),(96,-57),(100,-76),(104,-74),(110,89),(115,124)],[(1,-22),(5,589),(24,-407),(31,454),(37,38),(46,56),(94,-74),(101,15),(106,181)],[(2,708),(7,710),(25,1014)],[(53,175),(63,-346),(73,659)],[(56,-276),(66,273),(76,-94),(79,652)]],[[(2,708),(7,710),(25,50),(29,-929),(40,49),(48,73),(98,230),(102,-35),(108,61),(111,51),(118,70),(121,-6),(172,12)],[(4,708),(9,710),(27,-13),(32,969)],[(3,632),(8,23),(26,444),(30,311),(39,-57),(47,-84),(97,-79),(103,280)],[(0,-46),(6,1333)],[(1,632),(5,23),(24,-451),(31,-319),(37,-18),(46,-26),(94,105),(101,-254),(106,-46),(109,-38),(114,-54),(119,-6),(171,12)],[(54,244),(62,759)],[(53,797)]],[[(12,775),(15,-430),(16,381),(34,570),(36,-73),(44,-205),(61,395),(87,539)],[(10,1323)],[(11,361),(43,206),(52,798)],[(13,-125),(14,701),(17,-461),(33,238),(35,263),(45,323),(60,773)],[(58,-241),(59,-256),(69,142),(70,685)],[(1,380),(5,87),(24,22),(31,24),(37,890)],[(2,561),(7,657),(25,722),(29,-175),(40,341),(48,507),(98,17),(102,18),(111,-41),(118,61),(121,87)]],[[(58,-241),(59,-58),(69,743)],[(12,-125),(15,701),(16,-461),(34,317),(36,159),(44,323),(61,773)],[(10,467),(42,174),(51,397),(68,286),(82,-172),(86,-69),(89,537)],[(11,1114),(43,414),(52,163),(67,118),(83,-80),(85,-137),(90,-439),(92,-276),(126,6),(134,-20),(136,61)],[(13,1323)],[(0,561),(6,657),(23,722),(28,-175),(38,341),(49,507),(96,17),(100,18),(110,-41),(115,61),(122,87)],[(1,380),(5,87),(24,22),(31,24),(37,-335),(46,824)]]]
private def bH1_3 : L2R := [[[(2,731),(7,44),(25,582),(29,447),(98,-5),(102,79),(108,-57),(111,-47),(118,118),(156,-29),(172,12)],[(4,731),(9,44),(27,-545),(32,-407),(41,50),(50,74),(95,235),(99,-113),(107,118),(113,98),(117,-47),(123,-7),(157,32)],[(3,-10),(8,710),(26,545),(30,-589),(39,27),(47,41),(97,129),(103,-58),(105,100),(112,-119),(116,70),(120,-6),(173,12)],[(0,197),(6,196),(23,43),(28,46),(38,44),(49,66),(96,336)],[(1,-10),(5,710),(24,-508),(31,629),(37,21),(46,32),(94,101),(101,24),(106,-39),(109,170)],[(54,-140),(62,-233),(72,-163),(80,590),(143,-8),(148,51)],[(53,-265),(63,-62),(73,607),(78,-78),(144,52)]],[[(1,708),(5,710),(24,-976),(31,40),(37,49),(46,73),(94,230),(101,-35),(106,61),(109,51),(114,70),(119,-6),(171,12)],[(2,1436)],[(4,708),(9,710),(27,-976),(32,40),(41,49),(50,73),(95,230),(99,-35),(107,61),(113,51),(117,70),(123,-6),(170,12)],[(3,-22),(8,589),(26,409),(30,-452),(39,41),(47,61),(97,-57),(103,-76),(105,-74),(112,89),(116,124)],[(0,-22),(6,589),(23,-407),(28,454),(38,38),(49,56),(96,-74),(100,15),(104,181)],[(57,-276),(64,273),(75,659)],[(54,-276),(62,273),(72,-94),(80,652)]],[[(58,228),(59,-173),(69,301),(70,-322),(71,-329),(84,109),(91,465)],[(12,1323)],[(10,1002),(42,864)],[(11,408),(43,80),(52,252),(67,758)],[(13,-125),(14,1238)],[(0,380),(6,87),(23,22),(28,24),(38,-335),(49,824)],[(1,561),(5,657),(24,-644),(31,257),(37,364),(46,541),(94,125),(101,-44),(106,43),(109,76),(114,-7),(119,83),(154,15),(159,18)]],[[(13,775),(14,-55),(17,1070)],[(58,783)],[(12,-125),(15,1238)],[(10,408),(42,242),(51,420),(68,82),(82,85),(86,628)],[(11,1002),(43,543),(52,83),(67,191),(83,321),(85,-284),(90,-138),(92,448),(126,6),(134,64)],[(3,561),(8,657),(26,722),(30,-175),(39,341),(47,507),(97,17),(103,18),(112,-41),(116,61),(120,87)],[(0,380),(6,87),(23,22),(28,24),(38,890)]]]
private def bH1_4 : L2R := [[[(0,-10),(6,710),(23,-508),(28,629),(38,21),(49,32),(96,101),(100,24),(104,-39),(110,170)],[(1,731),(5,44),(24,-545),(31,-407),(37,50),(46,74),(94,235),(101,-113),(106,118),(109,98),(114,-47),(119,-7),(154,32)],[(2,731),(7,44),(25,-545),(29,-407),(40,50),(48,74),(98,235),(102,-113),(108,118),(111,98),(118,-47),(121,-7),(156,32)],[(4,-10),(9,710),(27,-508),(32,629),(41,21),(50,32),(95,101),(99,24),(107,-39),(113,170)],[(3,197),(8,196),(26,43),(30,46),(39,44),(47,66),(97,336)],[(55,-140),(65,-233),(74,607),(81,-78),(145,-8),(150,51)],[(57,-140),(64,-233),(75,607),(77,-78),(142,-8),(147,51)]],[[(13,-475),(14,666),(17,224),(33,317),(35,159),(45,838)],[(58,228),(59,-229),(69,-198),(70,-14),(71,685)],[(12,775),(15,-55),(16,1070)],[(10,1114),(42,243),(51,83),(68,191),(82,639)],[(11,467),(43,83),(52,420),(67,82),(83,-236),(85,338),(90,-140),(92,461)],[(3,380),(8,87),(26,22),(30,24),(39,-335),(47,824)],[(0,561),(6,657),(23,-644),(28,257),(38,364),(49,541),(96,125),(100,-44),(104,43),(110,76),(115,-7),(122,83),(153,15),(160,18)]],[[(11,1323)],[(13,780),(14,-429),(17,371),(33,570),(35,-73),(45,285),(60,-341),(88,539)],[(58,-241),(59,-255),(69,-145),(70,-362),(71,206),(84,281),(91,-460),(130,70)],[(12,-475),(15,666),(16,224),(34,238),(36,263),(44,838)],[(10,361),(42,206),(51,252),(68,758)],[(4,561),(9,657),(27,-644),(32,257),(41,364),(50,541),(95,125),(99,-44),(107,43),(113,76),(117,-7),(123,83),(157,15),(163,18)],[(3,380),(8,87),(26,22),(30,24),(39,890)]]]
private def bH1_5 : L2R := [[[(20,646),(140,59),(168,14)],[(18,646),(141,59),(167,14)],[(21,646),(139,59),(166,14)],[(19,646),(137,59),(165,14)],[(22,646),(138,61)],[],[(13,-561),(14,693),(17,-251),(33,197),(35,149),(45,202),(60,135),(88,-50),(129,70)]],[[(22,1063)],[(20,1063)],[(18,1063)],[(21,1063)],[(19,1063)],[(10,470),(42,175),(51,-329),(68,-237),(82,201),(86,-240),(89,-168),(93,-62),(127,71)],[(11,470),(43,175),(52,-329),(67,-237),(83,201),(85,-240),(90,-168),(92,-62),(126,71)]]]
private def bH1_6 : L2R := [[[(19,646),(137,61)],[(22,646),(138,59),(164,14)],[(20,646),(140,61)],[(18,646),(141,61)],[(21,646),(139,61)],[(12,-561),(15,693),(16,-251),(34,197),(36,149),(44,202),(61,135),(87,-50),(128,70)],[]]]
private def bH1 : L2M := [bH1_0,bH1_1,bH1_2,bH1_3,bH1_4,bH1_5,bH1_6]
private def bG1 : L2M := [[[[(49,-34),(53,-14),(58,-152),(66,-23),(69,-115),(76,-190),(83,682)],[(45,133),(46,-331),(57,-251),(63,-112),(73,302),(74,806)],[(50,-162),(54,-68),(55,1133)],[(44,1172)],[(47,-359),(51,115),(59,-175),(65,-141),(70,312),(78,775)],[(9,-1115),(12,-1856),(19,-1290),(23,4697),(41,60),(67,1061)],[(5,-2092),(10,-487),(16,4799),(20,-630),(34,1272)]],[[(50,-147),(54,129),(55,-372),(68,-108),(72,335),(75,800)],[(44,-150),(48,-93),(60,1108)],[(47,27),(51,-46),(59,14),(65,1077)],[(49,-188),(53,-132),(58,1110)],[(5,1414),(10,-2759),(16,5351)],[(7,1419),(13,-2758),(18,5341)]],[[(47,-45),(51,1154)],[(49,27),(53,-19),(58,26),(66,1068)],[(45,-34),(46,-48),(57,1110)],[(7,6417)],[(8,6417)]],[[(45,1172)],[(50,1154)],[(8,1945),(11,6114)],[(6,6427)]],[[(44,-357),(48,115),(60,-156),(62,-168),(71,303),(77,778)],[(6,1414),(14,-2766),(17,-715),(22,5275)],[(9,-2181),(12,2199),(19,-696),(23,5274)]],[[(0,5089),(28,1503)],[(3,8638)]],[[(1,5094),(31,1465)]]],[[[(44,-26),(48,-7),(60,-119),(62,-26),(71,-90),(77,-172),(80,697)],[(47,151),(51,-325),(59,-124),(65,-220),(70,896)],[(49,-45),(53,1146)],[(45,-44),(46,1172)],[(7,-2088),(13,-495),(18,4803),(24,-681),(42,1195)],[(8,-2084),(11,-488),(15,4786),(21,-661),(32,1301)]],[[(49,152),(53,-327),(58,-142),(66,-193),(69,898)],[(45,-121),(46,-117),(57,19),(63,1087)],[(54,15),(55,29),(68,1045)],[(8,1415),(11,-2727),(15,5368)],[(6,-2194),(14,2196),(17,5344)]],[[(50,-154),(54,1136)],[(48,-47),(62,1088)],[(6,1952),(14,6097)],[(9,6417)]],[[(47,1165)],[(9,1949),(12,6105)],[(5,6429)]],[[(3,5097),(29,1478)],[(1,8641)]],[[(4,5103),(30,737),(38,1231)]]],[[[(45,-6),(46,-6),(57,-45),(63,-118),(73,-181),(74,-125),(81,689)],[(50,-124),(54,-353),(55,115),(68,-168),(72,871)],[(44,-44),(48,1159)],[(6,-1095),(14,-1855),(17,4822),(22,-695),(43,144),(56,1127)],[(9,-2083),(12,-498),(19,4800),(23,-673),(41,1204)]],[[(44,133),(48,-351),(60,-121),(62,-254),(71,879)],[(47,-159),(51,-123),(59,1109)],[(9,1421),(12,-2753),(19,5335)],[(5,-2178),(10,2175),(16,-727),(20,5292)]],[[(49,1159)],[(5,1948),(10,6121)],[(7,1961),(13,6105)]],[[(1,5103),(31,719),(37,1241)],[(4,8637)]],[[(2,5089),(27,1504)]]],[[[(47,-34),(51,-7),(59,-135),(65,-24),(70,-88),(78,-205),(82,685)],[(49,-334),(53,135),(58,-177),(66,-105),(69,322),(76,785)],[(5,-1093),(10,-1851),(16,-1297),(20,4677),(34,-137),(52,1150)],[(7,-1104),(13,-1850),(18,-1296),(24,4700),(42,220),(61,1090)]],[[(45,-357),(46,115),(57,-196),(63,-143),(73,863)],[(7,-2199),(13,2208),(18,-691),(24,5265)],[(8,-2204),(11,2186),(15,-716),(21,5283)]],[[(4,5098),(30,1472)],[(2,8640)]],[[(0,5098),(28,737),(36,1250)]]],[[[(50,-139),(54,-53),(55,-58),(68,-5),(72,-124),(75,-90),(79,700)],[(8,-1106),(11,-1871),(15,-1274),(21,4696),(32,-40),(64,1083)],[(6,-2094),(14,-486),(17,-1276),(22,4685),(43,1181)]],[[(2,5093),(27,765),(33,1279)],[(0,8642)]],[[(3,5093),(29,738),(35,1269)]]],[[[(39,1225)],[(25,2179)]],[[(26,2179)]]],[[[(40,1225)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private def bDT1 : List (List Nat) := mkDiffTbl bP1
private theorem ok2t_1_0 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 0 1 = true := by decide
private theorem ok2t_1_1 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 1 1 = true := by decide
private theorem ok2t_1_2 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 2 1 = true := by decide
private theorem ok2t_1_3 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 3 1 = true := by decide
private theorem ok2t_1_4 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 4 1 = true := by decide
private theorem ok2t_1_5 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 5 1 = true := by decide
private theorem ok2t_1_6 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 6 1 = true := by decide
private theorem ok2t_1_7 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 7 1 = true := by decide
private theorem ok2t_1_8 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 8 1 = true := by decide
private theorem ok2t_1_9 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 9 1 = true := by decide
private theorem ok2t_1_10 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 10 1 = true := by decide
private theorem ok2t_1_11 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 11 1 = true := by decide
private theorem ok2t_1_12 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 12 1 = true := by decide
private theorem ok2t_1_13 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 13 1 = true := by decide
private theorem ok2t_1_14 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 14 1 = true := by decide
private theorem ok2t_1_15 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 15 1 = true := by decide
private theorem ok2t_1_16 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 16 1 = true := by decide
private theorem ok2t_1_17 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 17 1 = true := by decide
private theorem ok2t_1_18 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 18 1 = true := by decide
private theorem ok2t_1_19 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 19 1 = true := by decide
private theorem ok2t_1_20 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 20 1 = true := by decide
private theorem ok2t_1_21 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 21 1 = true := by decide
private theorem ok2t_1_22 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 22 1 = true := by decide
private theorem ok2t_1_23 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 23 1 = true := by decide
private theorem ok2t_1_24 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 24 1 = true := by decide
private theorem ok2t_1_25 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 25 1 = true := by decide
private theorem ok2t_1_26 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 26 1 = true := by decide
private theorem ok2t_1_27 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 27 1 = true := by decide
private theorem ok2t_1_28 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 28 1 = true := by decide
private theorem ok2t_1_29 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 29 1 = true := by decide
private theorem ok2t_1_30 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 30 1 = true := by decide
private theorem ok2t_1_31 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 31 1 = true := by decide
private theorem ok2t_1_32 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 32 1 = true := by decide
private theorem ok2t_1_33 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 33 1 = true := by decide
private theorem ok2t_1_34 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 34 1 = true := by decide
private theorem ok2t_1_35 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 35 1 = true := by decide
private theorem ok2t_1_36 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 36 1 = true := by decide
private theorem ok2t_1_37 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 37 1 = true := by decide
private theorem ok2t_1_38 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 38 1 = true := by decide
private theorem ok2t_1_39 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 39 1 = true := by decide
private theorem ok2t_1_40 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 40 1 = true := by decide
private theorem ok2t_1_41 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 41 1 = true := by decide
private theorem ok2t_1_42 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 42 1 = true := by decide
private theorem ok2t_1_43 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 43 1 = true := by decide
private theorem ok2t_1_44 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 44 1 = true := by decide
private theorem ok2t_1_45 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 45 1 = true := by decide
private theorem ok2t_1_46 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 46 1 = true := by decide
private theorem ok2t_1_47 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 47 1 = true := by decide
private theorem ok2t_1_48 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 48 1 = true := by decide
private theorem ok2t_1_49 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 49 1 = true := by decide
private theorem ok2t_1_50 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 50 1 = true := by decide
private theorem ok2t_1_51 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 51 1 = true := by decide
private theorem ok2t_1_52 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 52 1 = true := by decide
private theorem ok2t_1_53 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 53 1 = true := by decide
private theorem ok2t_1_54 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 54 1 = true := by decide
private theorem ok2t_1_55 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 55 1 = true := by decide
private theorem ok2t_1_56 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 56 1 = true := by decide
private theorem ok2t_1_57 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 57 1 = true := by decide
private theorem ok2t_1_58 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 58 1 = true := by decide
private theorem ok2t_1_59 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 59 1 = true := by decide
private theorem ok2t_1_60 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 60 1 = true := by decide
private theorem ok2t_1_61 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 61 1 = true := by decide
private theorem ok2t_1_62 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 62 1 = true := by decide
private theorem ok2t_1_63 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 63 1 = true := by decide
private theorem ok2t_1_64 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 64 1 = true := by decide
private theorem ok2t_1_65 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 65 1 = true := by decide
private theorem ok2t_1_66 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 66 1 = true := by decide
private theorem ok2t_1_67 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 67 1 = true := by decide
private theorem ok2t_1_68 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 68 1 = true := by decide
private theorem ok2t_1_69 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 69 1 = true := by decide
private theorem ok2t_1_70 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 70 1 = true := by decide
private theorem ok2t_1_71 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 71 1 = true := by decide
private theorem ok2t_1_72 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 72 1 = true := by decide
private theorem ok2t_1_73 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 73 1 = true := by decide
private theorem ok2t_1_74 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 74 1 = true := by decide
private theorem ok2t_1_75 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 75 1 = true := by decide
private theorem ok2t_1_76 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 76 1 = true := by decide
private theorem ok2t_1_77 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 77 1 = true := by decide
private theorem ok2t_1_78 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 78 1 = true := by decide
private theorem ok2t_1_79 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 79 1 = true := by decide
private theorem ok2t_1_80 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 80 1 = true := by decide
private theorem ok2t_1_81 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 81 1 = true := by decide
private theorem ok2t_1_82 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 82 1 = true := by decide
private theorem ok2t_1_83 : h2cP3TriSlice bP1 bDT1 5 44 130 225 1000 16 8 bH1 bG1 83 1 = true := by decide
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
private lemma solution_aux : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  ·
    intro g hg
    have hb := l2p3_slice_bound bP0 bDT0 4 11 23 36 200 16 8 1 84 55 115 180 bH0 bG0
      rfl (by decide) (by decide) ok2s_0 (fun j hj => match j with
        | 0 => ok2t_0_0
        | 1 => ok2t_0_1
        | 2 => ok2t_0_2
        | 3 => ok2t_0_3
        | 4 => ok2t_0_4
        | 5 => ok2t_0_5
        | 6 => ok2t_0_6
        | 7 => ok2t_0_7
        | 8 => ok2t_0_8
        | 9 => ok2t_0_9
        | 10 => ok2t_0_10
        | 11 => ok2t_0_11
        | 12 => ok2t_0_12
        | 13 => ok2t_0_13
        | 14 => ok2t_0_14
        | 15 => ok2t_0_15
        | 16 => ok2t_0_16
        | 17 => ok2t_0_17
        | 18 => ok2t_0_18
        | 19 => ok2t_0_19
        | 20 => ok2t_0_20
        | 21 => ok2t_0_21
        | 22 => ok2t_0_22
        | 23 => ok2t_0_23
        | 24 => ok2t_0_24
        | 25 => ok2t_0_25
        | 26 => ok2t_0_26
        | 27 => ok2t_0_27
        | 28 => ok2t_0_28
        | 29 => ok2t_0_29
        | 30 => ok2t_0_30
        | 31 => ok2t_0_31
        | 32 => ok2t_0_32
        | 33 => ok2t_0_33
        | 34 => ok2t_0_34
        | 35 => ok2t_0_35
        | 36 => ok2t_0_36
        | 37 => ok2t_0_37
        | 38 => ok2t_0_38
        | 39 => ok2t_0_39
        | 40 => ok2t_0_40
        | 41 => ok2t_0_41
        | 42 => ok2t_0_42
        | 43 => ok2t_0_43
        | 44 => ok2t_0_44
        | 45 => ok2t_0_45
        | 46 => ok2t_0_46
        | 47 => ok2t_0_47
        | 48 => ok2t_0_48
        | 49 => ok2t_0_49
        | 50 => ok2t_0_50
        | 51 => ok2t_0_51
        | 52 => ok2t_0_52
        | 53 => ok2t_0_53
        | 54 => ok2t_0_54
        | 55 => ok2t_0_55
        | 56 => ok2t_0_56
        | 57 => ok2t_0_57
        | 58 => ok2t_0_58
        | 59 => ok2t_0_59
        | 60 => ok2t_0_60
        | 61 => ok2t_0_61
        | 62 => ok2t_0_62
        | 63 => ok2t_0_63
        | 64 => ok2t_0_64
        | 65 => ok2t_0_65
        | 66 => ok2t_0_66
        | 67 => ok2t_0_67
        | 68 => ok2t_0_68
        | 69 => ok2t_0_69
        | 70 => ok2t_0_70
        | 71 => ok2t_0_71
        | 72 => ok2t_0_72
        | 73 => ok2t_0_73
        | 74 => ok2t_0_74
        | 75 => ok2t_0_75
        | 76 => ok2t_0_76
        | 77 => ok2t_0_77
        | 78 => ok2t_0_78
        | 79 => ok2t_0_79
        | 80 => ok2t_0_80
        | 81 => ok2t_0_81
        | 82 => ok2t_0_82
        | 83 => ok2t_0_83
        | _ + 84 => by omega) g hg
    have hlt : ∀ p ∈ bP0, p < 25 := by decide
    have hltA : ∀ p ∈ bP0.take 4, p < 25 := fun p hp => hlt p (List.mem_of_mem_take hp)
    have hAeq : (Finset.univ.filter fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP0.take 4) = setOfPts (bP0.take 4) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setOfPts_iff _ hltA]; rfl
    dsimp only at hb ⊢
    change (55 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP0.take 4), ‖g x‖ ^ 2) ^ 2 +
      2 * (115 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP0.take 4), ‖g x‖ ^ 2) *
        (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP0.take 4), ‖g x‖ ^ 2) +
      (180 / 1000 : ℝ) * (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP0.take 4), ‖g x‖ ^ 2) ^ 2 ≤
      extraG g + (1 / 4 : ℝ) * Bval g
    rw [hAeq]; exact hb
  ·
    intro g hg
    have hb := l2p3_slice_bound bP1 bDT1 5 44 130 225 1000 16 8 1 84 44 130 225 bH1 bG1
      rfl (by decide) (by decide) ok2s_1 (fun j hj => match j with
        | 0 => ok2t_1_0
        | 1 => ok2t_1_1
        | 2 => ok2t_1_2
        | 3 => ok2t_1_3
        | 4 => ok2t_1_4
        | 5 => ok2t_1_5
        | 6 => ok2t_1_6
        | 7 => ok2t_1_7
        | 8 => ok2t_1_8
        | 9 => ok2t_1_9
        | 10 => ok2t_1_10
        | 11 => ok2t_1_11
        | 12 => ok2t_1_12
        | 13 => ok2t_1_13
        | 14 => ok2t_1_14
        | 15 => ok2t_1_15
        | 16 => ok2t_1_16
        | 17 => ok2t_1_17
        | 18 => ok2t_1_18
        | 19 => ok2t_1_19
        | 20 => ok2t_1_20
        | 21 => ok2t_1_21
        | 22 => ok2t_1_22
        | 23 => ok2t_1_23
        | 24 => ok2t_1_24
        | 25 => ok2t_1_25
        | 26 => ok2t_1_26
        | 27 => ok2t_1_27
        | 28 => ok2t_1_28
        | 29 => ok2t_1_29
        | 30 => ok2t_1_30
        | 31 => ok2t_1_31
        | 32 => ok2t_1_32
        | 33 => ok2t_1_33
        | 34 => ok2t_1_34
        | 35 => ok2t_1_35
        | 36 => ok2t_1_36
        | 37 => ok2t_1_37
        | 38 => ok2t_1_38
        | 39 => ok2t_1_39
        | 40 => ok2t_1_40
        | 41 => ok2t_1_41
        | 42 => ok2t_1_42
        | 43 => ok2t_1_43
        | 44 => ok2t_1_44
        | 45 => ok2t_1_45
        | 46 => ok2t_1_46
        | 47 => ok2t_1_47
        | 48 => ok2t_1_48
        | 49 => ok2t_1_49
        | 50 => ok2t_1_50
        | 51 => ok2t_1_51
        | 52 => ok2t_1_52
        | 53 => ok2t_1_53
        | 54 => ok2t_1_54
        | 55 => ok2t_1_55
        | 56 => ok2t_1_56
        | 57 => ok2t_1_57
        | 58 => ok2t_1_58
        | 59 => ok2t_1_59
        | 60 => ok2t_1_60
        | 61 => ok2t_1_61
        | 62 => ok2t_1_62
        | 63 => ok2t_1_63
        | 64 => ok2t_1_64
        | 65 => ok2t_1_65
        | 66 => ok2t_1_66
        | 67 => ok2t_1_67
        | 68 => ok2t_1_68
        | 69 => ok2t_1_69
        | 70 => ok2t_1_70
        | 71 => ok2t_1_71
        | 72 => ok2t_1_72
        | 73 => ok2t_1_73
        | 74 => ok2t_1_74
        | 75 => ok2t_1_75
        | 76 => ok2t_1_76
        | 77 => ok2t_1_77
        | 78 => ok2t_1_78
        | 79 => ok2t_1_79
        | 80 => ok2t_1_80
        | 81 => ok2t_1_81
        | 82 => ok2t_1_82
        | 83 => ok2t_1_83
        | _ + 84 => by omega) g hg
    have hlt : ∀ p ∈ bP1, p < 25 := by decide
    have hltA : ∀ p ∈ bP1.take 5, p < 25 := fun p hp => hlt p (List.mem_of_mem_take hp)
    have hAeq : (Finset.univ.filter fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP1.take 5) = setOfPts (bP1.take 5) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setOfPts_iff _ hltA]; rfl
    dsimp only at hb ⊢
    change (44 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP1.take 5), ‖g x‖ ^ 2) ^ 2 +
      2 * (130 / 1000 : ℝ) * (∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP1.take 5), ‖g x‖ ^ 2) *
        (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP1.take 5), ‖g x‖ ^ 2) +
      (225 / 1000 : ℝ) * (Aval g - ∑ x ∈ Finset.univ.filter (fun z : F2 => 5 * (z 0).val + (z 1).val ∈ bP1.take 5), ‖g x‖ ^ 2) ^ 2 ≤
      extraG g + (1 / 4 : ℝ) * Bval g
    rw [hAeq]; exact hb
end P3ShiftH2S2T3U2G1
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  P3ShiftH2S2T3U2G1.solution_aux
