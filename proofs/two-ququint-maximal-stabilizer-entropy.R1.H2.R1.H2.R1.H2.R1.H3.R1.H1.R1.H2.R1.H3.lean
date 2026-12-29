import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

-- Credit: @doncan-orozco (sums of squares for the single shifts, their use in the 15-point checker,
-- and all certificate data below)
-- Source: https://lefttosolve.com/api/submissions/131bbeb7353dd5dd25265501 (my proof of a sibling step:
-- `shift_bound`, the bucket lemmas and `sos105_sound_free` are taken from it unchanged; the certificate data
-- below are new)
-- The generic lemmas and the 15-point checker are reused from the merged proof of a sibling step:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88021227ae8266f93f195a3cbb290311e54e42f3/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean
-- whose own credits are:
-- Credit: PythonProgrammer77 (15点に合わせて調整した平方和検証器の原著者)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95f6b96ded34feae8f0fc96bc9132800390f4f41/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean (PR #386645)

-- Smart-turtle's separate computational result gives 7841/100000 for support size at most 15.
-- Credit: https://gist.github.com/Smart-turtle/4b0e69a4fc08476f5167f87966df57d0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/be5ccc6b1a41ea597cfc4e6171d3b39fd29ac69d/proofs/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean (PR #387962)
-- Credit: PythonProgrammer77 (7点支持の平方和検証器と証明書)
/-!
Each support has 15 points. The reused checker works with a quartic form in the squared moduli of the
amplitudes. As in my proof named above, the autocorrelation terms of some of the twelve shifts (here ten)
are first bounded below, together with the squared moduli, by a sum of squares in the products of the
shifted amplitudes that keeps their phases (`shift_bound`). The resulting weights enter the quartic form,
which then has an exact integer sum-of-squares certificate.
-/
namespace SevenPointCertificate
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

/-! ### Certificates for a single shift

`4 X + B + 8 A²` is a Hermitian form in the products `z i * z j` (`i ≤ j`). We subtract two sums of
squares, one in the products `z i * z j` grouped by the sum of the points and one in the products
`z i * star (z j)` grouped by the difference, and check diagonal dominance of what is left. -/

private def dotZ : List Int → List Int → Int
  | a :: xs, b :: ys => a * b + dotZ xs ys
  | _, _ => 0

private lemma dotZ_eq (n : Nat) (xs ys : List Int) (hx : xs.length ≤ n) :
    dotZ xs ys = ∑ r ∈ Finset.range n, xs.getD r 0 * ys.getD r 0 := by
  induction xs generalizing ys n with
  | nil => simp [dotZ]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dotZ]
    | cons b ys =>
      cases n with
      | zero => simp at hx
      | succ n =>
        rw [Finset.sum_range_succ', dotZ, ih n ys (by simpa using hx)]
        simp [add_comm]

private lemma block_gram_nonneg {ι : Type*} (s : Finset ι) (κ : ι → Nat) (a : ι → List Int)
    (N n : Nat) (hκ : ∀ p ∈ s, κ p < N) (ha : ∀ p ∈ s, (a p).length ≤ n) (u : ι → ℂ) :
    0 ≤ (∑ p ∈ s, ∑ q ∈ s,
      (((if κ p = κ q then dotZ (a p) (a q) else 0 : Int) : ℝ) : ℂ) * u p * star (u q)).re := by
  have h : (∑ p ∈ s, ∑ q ∈ s,
      (((if κ p = κ q then dotZ (a p) (a q) else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
      ∑ c ∈ Finset.range N, ∑ r ∈ Finset.range n,
        (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) *
          star (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) := by
    have h1 : ∀ c ∈ Finset.range N, ∀ r ∈ Finset.range n,
        (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) *
          star (∑ p ∈ s, if κ p = c then (((a p).getD r 0 : Int) : ℂ) * u p else 0) =
        ∑ p ∈ s, ∑ q ∈ s, if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0 := by
      intro c _ r _
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : κ p = c <;> by_cases h2 : κ q = c <;> simp [h1, h2]
      ring
    rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun r hr => h1 c hc r hr]
    have h2 : ∀ c ∈ Finset.range N, (∑ r ∈ Finset.range n, ∑ p ∈ s, ∑ q ∈ s,
        if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0) = ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ Finset.range n,
        if κ p = c then (if κ q = c then
          (((a p).getD r 0 : Int) : ℂ) * (((a q).getD r 0 : Int) : ℂ) * (u p * star (u q)) else 0)
          else 0 := by
      intro c _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_eq_single (κ p)]
    · by_cases e : κ p = κ q
      · rw [if_pos e, dotZ_eq n _ _ (ha p hp)]
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [if_pos rfl, if_pos e.symm]; ring
      · rw [if_neg e]
        simp [Ne.symm e]
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => by rw [if_neg (Ne.symm hc)]
    · intro hn
      exact absurd (Finset.mem_range.mpr (hκ p hp)) hn
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private def addN (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5
private lemma addN_lt (a b : Nat) : addN a b < 25 := by unfold addN; omega
private lemma subF2Nat_lt (a b : Nat) : subF2Nat a b < 25 := by unfold subF2Nat; omega

private def rowOf (m : Nat) (A : List (List Int)) (i j : Nat) : List Int := A.getD (m * i + j) []

/-- Coefficient of the squares in `z i * star (z j)`, before regrouping. -/
private def betaZ (pts : List Nat) (B : List (List Int)) (i j k l : Nat) : Int :=
  if subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l) then
    dotZ (rowOf pts.length B i j) (rowOf pts.length B k l) else 0

private def regZ (F : Nat → Nat → Nat → Nat → Int) (p0 p1 q0 q1 : Nat) : Int :=
  if p0 = p1 then
    if q0 = q1 then F p0 q0 q0 p0 else F p0 q0 q1 p0 + F p0 q1 q0 p0
  else
    if q0 = q1 then F p0 q0 q0 p1 + F p1 q0 q0 p0
    else F p0 q0 q1 p1 + F p0 q1 q0 p1 + F p1 q0 q1 p0 + F p1 q1 q0 p0

private def alphaZ (pts : List Nat) (A : List (List Int)) (p q : Nat × Nat) : Int :=
  if addN (getDNat pts p.1) (getDNat pts p.2) = addN (getDNat pts q.1) (getDNat pts q.2) then
    dotZ (rowOf pts.length A p.1 p.2) (rowOf pts.length A q.1 q.2) else 0

private def resZ (pts : List Nat) (A B : List (List Int)) (w : List Nat) (p q : Nat × Nat) : Int :=
  100000000 * (3 * cIntPQ pts 0 1 p.1 p.2 q.1 q.2 - 2 * cIntPQ pts 1 1 p.1 p.2 q.1 q.2)
    - alphaZ pts A p q - regZ (betaZ pts B) p.1 p.2 q.1 q.2
    - (if p = q then 20000 * ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : Int) else 0)

private def sumL {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumL f xs

private lemma sumL_eq {α : Type} (f : α → Int) (l : List α) : sumL f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumL, ih]

private def shiftCheck (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n : Nat) : Bool :=
  ptsValid pts && A.all (fun r => r.length ≤ n) && B.all (fun r => r.length ≤ n)

private def shiftRow (pts : List Nat) (A B : List (List Int)) (w : List Nat) (p : Nat × Nat) : Bool :=
  (pairsList pts.length).all (fun q => resZ pts A B w p q == resZ pts A B w q p) &&
  decide (sumL (fun q => if p = q then 0 else ((resZ pts A B w p q).natAbs : Int)) (pairsList pts.length) ≤
    resZ pts A B w p p)

private lemma pairsList_nodup (m : Nat) : (pairsList m).Nodup := by
  unfold pairsList
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    refine List.Nodup.map ?_ List.nodup_range
    intro a b h
    have := (Prod.mk.inj h).2
    omega
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b hab x hx hy
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hab (Prod.mk.inj h).1.symm

private lemma rowOf_length (m n : Nat) (A : List (List Int)) (h : ∀ r ∈ A, r.length ≤ n) (i j : Nat) :
    (rowOf m A i j).length ≤ n := by
  unfold rowOf
  by_cases hi : m * i + j < A.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem shift_bound (pts : List Nat) (A B : List (List Int)) (w : List Nat) (n : Nat)
    (hc : shiftCheck pts A B w n = true)
    (hr : ∀ p ∈ pairsList pts.length, shiftRow pts A B w p = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    ∑ p ∈ (pairsList pts.length).toFinset, ((w.getD (pts.length * p.1 + p.2) 0 : Nat) : ℝ) *
      (‖g (f2OfNat (getDNat pts p.1))‖ ^ 2 * ‖g (f2OfNat (getDNat pts p.2))‖ ^ 2) ≤
    20000 * (2 * Aval g ^ 2 + extraG g) + 5000 * Bval g := by
  simp only [shiftCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hvalid, hA⟩, hB⟩ := hc
  set m := pts.length with hm
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let s : Finset (Nat × Nat) := (pairsList m).toFinset
  let R : Nat × Nat → Nat × Nat → ℝ := fun p q => ((resZ pts A B w p q : Int) : ℝ)
  have hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p := by
    intro p hp q hq
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRow, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact congrArg (fun t : Int => (t : ℝ)) (h.1 q (List.mem_toFinset.mp hq))
  have hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| ≤ R p p := by
    intro p hp
    have h := hr p (List.mem_toFinset.mp hp)
    simp only [shiftRow, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := h.2
    rw [sumL_eq, ← List.sum_toFinset _ (pairsList_nodup _)] at h2
    have h3 : (∑ q ∈ s, if p = q then (0 : ℝ) else |R p q|) ≤ R p p := by
      have := (Int.cast_le (R := ℝ)).mpr h2
      rw [Int.cast_sum] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) this
      by_cases e : p = q <;> simp [e, R, Int.natCast_natAbs]
    rw [← Finset.add_sum_erase s _ hp, if_pos rfl, zero_add] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) h3
    rw [if_neg (Ne.symm (Finset.mem_erase.mp hq).1)]
  have hR := diag_dom_herm_nonneg s R hsym hdd u
  have h1 := block_gram_nonneg s (fun p => addN (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m A p.1 p.2) 25 n (fun _ _ => addN_lt _ _)
    (fun p _ => rowOf_length m n A hA _ _) u
  have h2 := block_gram_nonneg (Finset.range m ×ˢ Finset.range m)
    (fun p => subF2Nat (getDNat pts p.1) (getDNat pts p.2))
    (fun p => rowOf m B p.1 p.2) 25 n (fun _ _ => subF2Nat_lt _ _)
    (fun p _ => rowOf_length m n B hB _ _) (fun p => z p.1 * star (z p.2))
  have h2' : (∑ p ∈ Finset.range m ×ˢ Finset.range m, ∑ q ∈ Finset.range m ×ˢ Finset.range m,
      (((if subF2Nat (getDNat pts p.1) (getDNat pts p.2) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
        then dotZ (rowOf m B p.1 p.2) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
        (z p.1 * star (z p.2)) * star (z q.1 * star (z q.2))) =
      ∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q) := by
    rw [Finset.sum_product]
    have e1 : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
        (∑ q ∈ Finset.range m ×ˢ Finset.range m,
          (((if subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts q.1) (getDNat pts q.2)
            then dotZ (rowOf m B i j) (rowOf m B q.1 q.2) else 0 : Int) : ℝ) : ℂ) *
            (z i * star (z j)) * star (z q.1 * star (z q.2))) =
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (((betaZ pts B i j k l : Int) : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
      intro i _ j _
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp only [betaZ, u]
      rw [star_mul, star_mul, star_star]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e1 i hi j hj]
    rw [sum_4tuple_regroup m]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hu : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only [regZ]
    by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
    · subst hp; subst hq; simp only [if_true]; ring
    · subst hp; simp only [if_true, if_neg hq]; push_cast; rw [hu q1 q0]; ring
    · subst hq; simp only [if_true, if_neg hp]; push_cast; rw [hu p1 p0]; ring
    · simp only [if_neg hp, if_neg hq]; push_cast; rw [hu p1 p0, hu q1 q0]; ring
  rw [h2'] at h2
  have k0 := congrArg Complex.re (phi_eq_cIntPQ pts 0 1 hvalid g hsupp)
  have k1 := congrArg Complex.re (phi_eq_cIntPQ pts 1 1 hvalid g hsupp)
  rw [Complex.ofReal_re] at k0 k1
  have hw : (∑ p ∈ s, ∑ q ∈ s, (((if p = q then 20000 * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q)).re =
      20000 * ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [if_pos rfl, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [u]; rw [norm_mul]; push_cast; ring
    · intro q _ hq; rw [if_neg (Ne.symm hq)]; simp
    · intro hn; exact absurd hp hn
  have hsplit : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)) =
      100000000 * (3 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))
        - 2 * (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)))
      - (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((regZ (betaZ pts B) p.1 p.2 q.1 q.2 : Int) : ℝ) : ℂ) * u p * star (u q))
      - (∑ p ∈ s, ∑ q ∈ s, (((if p = q then 20000 * ((w.getD (m * p.1 + p.2) 0 : Nat) : Int)
        else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [R, resZ]
    push_cast; ring
  rw [hsplit] at hR
  have h100 : ∀ x y : ℂ, (100000000 * (3 * x - 2 * y)).re = 100000000 * (3 * x.re - 2 * y.re) := by
    intro x y; simp [Complex.mul_re, Complex.sub_re]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, h100, hw] at hR
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((0 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 0 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k0
  change 4 * ((1 : Nat) : ℝ) * extraG g + ((1 : Nat) : ℝ) * Bval g - 4 * ((1 : Nat) : ℝ) * Aval g ^ 2 =
    (∑ p ∈ s, ∑ q ∈ s, ((cIntPQ pts 1 1 p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re at k1
  rw [← k0, ← k1] at hR
  change 0 ≤ (∑ p ∈ s, ∑ q ∈ s, (((alphaZ pts A p q : Int) : ℝ) : ℂ) * u p * star (u q)).re at h1
  change ∑ p ∈ s, ((w.getD (m * p.1 + p.2) 0 : Nat) : ℝ) * (‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2) ≤ _
  simp only [Nat.cast_one, Nat.cast_zero] at hR
  linarith

end SevenPointCertificate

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
private def affMap (a b c d tx ty : ZMod 5) (x : F2) : F2 :=
  pair (a * x 0 + b * x 1 + tx) (c * x 0 + d * x 1 + ty)
private lemma affMap_add_sub (a b c d tx ty : ZMod 5) (x u : F2) :
    affMap a b c d tx ty (x + u) =
      affMap a b c d tx ty x + affMap a b c d 0 0 u := by
  funext i; fin_cases i <;> simp [affMap, pair] <;> ring
private def affEquiv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) : F2 ≃ F2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  refine
    { toFun := affMap a b c d tx ty
      invFun := fun y =>
        affMap (d * detInv) (-b * detInv) (-c * detInv) (a * detInv)
          (-(d * detInv * tx + (-b * detInv) * ty))
          (-((-c * detInv) * tx + a * detInv * ty)) y
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    . change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  . have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    . change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    . change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv
private lemma isNormalized_comp_aff (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
private lemma ac_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h : F2) :
    ac (fun x => g (affMap a b c d tx ty x)) h = ac g (affMap a b c d 0 0 h) := by
  unfold ac
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => g (affMap a b c d tx ty (x + h)) * star (g (affMap a b c d tx ty x)))
    (fun y => g (y + affMap a b c d 0 0 h) * star (g y))
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Aval_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Aval (fun x => g (affMap a b c d tx ty x)) = Aval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖g (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖g y‖ ^ 2) fun _ => rfl
private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]
private lemma extraG_comp_aff (g : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    extraG (fun x => g (affMap a b c d tx ty x)) = extraG g := by
  have htot : (∑ h : F2, ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) =
      ∑ h : F2, ‖ac g h‖ ^ 2 := by
    simp_rw [ac_comp_aff g a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun h => ‖ac g (affMap a b c d 0 0 h)‖ ^ 2) (fun h => ‖ac g h‖ ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun h => ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ (fun h => ‖ac g h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : ‖ac (fun x => g (affMap a b c d tx ty x)) 0‖ ^ 2 = ‖ac g 0‖ ^ 2 := by
    rw [ac_zero, ac_zero, Aval_comp_aff g a b c d tx ty hdet]
  unfold extraG; linarith
private lemma P2_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
private lemma autocorr_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]
private lemma Q_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Q (fun x => ψ (affMap a b c d tx ty x)) = Q ψ := by
  have htot : (∑ u : F2, autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) =
      ∑ u : F2, autocorr ψ u ^ 2 := by
    simp_rw [autocorr_comp_aff ψ a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => autocorr ψ (affMap a b c d 0 0 u) ^ 2) (fun u => autocorr ψ u ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr ψ u ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : autocorr (fun x => ψ (affMap a b c d tx ty x)) 0 = autocorr ψ 0 := by
    rw [autocorr_comp_aff ψ a b c d tx ty hdet 0, affMap_lin_zero]
  unfold Q
  rw [P2_comp_aff ψ a b c d tx ty hdet]
  rw [h0] at h1
  linarith
private lemma purity_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    purity (fun x => ψ (affMap a b c d tx ty x)) = purity ψ := by
  rw [purity_eq_Q_add_extra, purity_eq_Q_add_extra, Q_comp_aff ψ a b c d tx ty hdet]
  congr 1
  have hstep : ∀ u : F2,
      extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u) =
        extraG (gShift ψ (affMap a b c d 0 0 u)) := by
    intro u
    have hfun : gShift (fun x => ψ (affMap a b c d tx ty x)) u =
        fun x => gShift ψ (affMap a b c d 0 0 u) (affMap a b c d tx ty x) := by
      funext x; unfold gShift; dsimp only; rw [affMap_add_sub]
    rw [hfun]
    exact extraG_comp_aff (gShift ψ (affMap a b c d 0 0 u)) a b c d tx ty hdet
  have htot : (∑ u : F2, extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) =
      ∑ u : F2, extraG (gShift ψ u) := by
    simp_rw [hstep]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => extraG (gShift ψ (affMap a b c d 0 0 u)))
      (fun u => extraG (gShift ψ u)) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift ψ u)) (Finset.mem_univ (0 : F2))
  have h0 : extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) 0) = extraG (gShift ψ 0) := by
    rw [hstep 0, affMap_lin_zero]
  linarith
private lemma full_diff_comp_aff (ψ : F2 -> ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (hDiff : ∀ u : F2, u ≠ 0 -> ∃ x : F2, ψ (x + u) ≠ 0 /\ ψ x ≠ 0) :
    ∀ u : F2, u ≠ 0 -> ∃ x : F2,
      ψ (affMap a b c d tx ty (x + u)) ≠ 0 /\ ψ (affMap a b c d tx ty x) ≠ 0 := by
  intro u hu
  let eL := affEquiv a b c d 0 0 hdet
  let e := affEquiv a b c d tx ty hdet
  have hu' : affMap a b c d 0 0 u ≠ 0 := by
    intro h0; apply hu; apply eL.injective
    change affMap a b c d 0 0 u = affMap a b c d 0 0 0
    rw [h0, affMap_lin_zero]
  rcases hDiff (affMap a b c d 0 0 u) hu' with ⟨y, hy1, hy2⟩
  refine ⟨e.symm y, ?_, ?_⟩
  . rw [affMap_add_sub]
    change ψ (e (e.symm y) + affMap a b c d 0 0 u) ≠ 0
    rwa [e.apply_symm_apply]
  . change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]
private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)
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
private def freeMeta (pts : List Nat) (shTbl : List (List Nat)) (S R : Nat)
    (L : List (List (Nat × List Nat))) : Bool :=
  ptsValid pts && pts.length == 15 && S > 0 &&
  shTbl == mkShTbl pts &&
  L.length == 15 &&
  (List.range 15).all fun x0 =>
    let row := getDList L x0
    row.length == 15 - x0 &&
    row.all fun e => e.2.length == R && e.1 == e.2.sum
private lemma sos105_sound_free (pts : List Nat) (shTbl : List (List Nat))
    (wK bK : List Nat) (u1Bks : List (List (Nat × Nat × Nat × Nat)))
    (S H R : Nat) (L : List (List (Nat × List Nat)))
    (hMeta : freeMeta pts shTbl S R L = true)
    (h0 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 0 2 = true)
    (h1 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 2 3 = true)
    (h2 : s105Hoist shTbl wK bK u1Bks (S * S) H (R * (H * H)) L 5 10 = true)
    (ψ : F2 -> ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts -> ψ x = 0)
    (hbound : ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) +
      ∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (‖ψ (f2OfNat (getDNat pts t.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts t.2.1))‖ ^ 2 *
          ‖ψ (f2OfNat (getDNat pts t.2.2.1))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts t.2.2.2))‖ ^ 2) ≤
      ∑ k ∈ Finset.range 12, 20000 * (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
        extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))) :
    (49 / 625 : ℝ) <= purity ψ := by
  simp only [freeMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨hvalid, hlen⟩, hS_pos⟩, hSh⟩, hLlen⟩, hLrows⟩
  subst hSh
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  have hL_ok : ∀ x0 < 15, ∀ x1, x0 <= x1 -> x1 < 15 →
      (getPairRow (getDList L x0) (x1 - x0)).2.length = R ∧
      (getPairRow (getDList L x0) (x1 - x0)).1 = (getPairRow (getDList L x0) (x1 - x0)).2.sum := by
    intro x0 hx0 x1 hx1 hx15
    rcases hLrows x0 (List.mem_range.mpr hx0) with ⟨hrow_len, hrow_all⟩
    have hlt_row : x1 - x0 < (getDList L x0).length := by omega
    rw [getPairRow_eq_getD, List.getD_eq_getElem _ _ hlt_row]
    exact hrow_all _ (List.getElem_mem hlt_row)
  let shTbl := mkShTbl pts
  let p : Nat -> ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 15, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hpur_lb :
      10000 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (getDNat wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) +
      (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList u1Bks t.1) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) -
      784 * (∑ i ∈ Finset.range 15, p i) ^ 4 ≤
      10000 * (purity ψ - 49 / 625) := by
    rw [hsum_p, one_pow, mul_one, purity_eq_halfShifts ψ]
    rw [← Finset.mul_sum] at hbound
    dsimp only [p]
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
    dsimp only [shTbl] at hmul ⊢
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

/-! ### Products of two shifted amplitudes as entries of the buckets -/

private def bucketsOf (H : List (Nat × Nat × Nat × Nat × Nat)) : List (List (Nat × Nat × Nat × Nat)) :=
  (List.range 15).map fun a =>
    H.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none

private lemma sum_hits_list (p : Nat → ℝ) (H : List (Nat × Nat × Nat × Nat × Nat))
    (hH : ∀ e ∈ H, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15) :
    (∑ t ∈ quadsSet15, (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 H : ℝ) *
      (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
    (H.map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum := by
  induction H with
  | nil => simp [evalU1HitsNat]
  | cons e rest ih =>
    rcases e with ⟨a, b, c, d, w⟩
    rw [List.map_cons, List.sum_cons, ← ih fun e he => hH e (List.mem_cons_of_mem _ he)]
    have h1 := hH _ List.mem_cons_self
    dsimp only at h1 ⊢
    have h2 : ∀ t ∈ quadsSet15, (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 ((a, b, c, d, w) :: rest) : ℝ) *
        (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) =
        (if t = (a, b, c, d) then (w : ℝ) * (p a * p b * p c * p d) else 0) +
        (evalU1HitsNat t.1 t.2.1 t.2.2.1 t.2.2.2 rest : ℝ) *
          (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
      rintro ⟨a', b', c', d'⟩ _
      dsimp only [evalU1HitsNat]
      by_cases h : a = a' ∧ b = b' ∧ c = c' ∧ d = d'
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp only [and_self, if_true]; push_cast; ring
      · have hne : (a', b', c', d') ≠ (a, b, c, d) := fun h' => by
          simp only [Prod.mk.injEq] at h'
          exact h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.1.symm, h'.2.2.2.symm⟩
        rw [if_neg h, if_neg hne]; push_cast; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' quadsSet15 (a, b, c, d),
      if_pos h1]

private lemma sum_buckets (p : Nat → ℝ) (H : List (Nat × Nat × Nat × Nat × Nat))
    (hH : ∀ e ∈ H, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15) :
    (∑ t ∈ quadsSet15, (evalU1N t.2.1 t.2.2.1 t.2.2.2 (getDList (bucketsOf H) t.1) : ℝ) *
      (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2)) =
    (H.map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum := by
  rw [← sum_hits_list p H hH]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet15_iff] at ht
  dsimp only at ht ⊢
  have ha : a < ((List.range 15).map fun a =>
      H.filterMap fun e => if e.1 == a then some (e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2) else none).length := by
    simp; omega
  rw [getDList_eq_getD, bucketsOf, List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_range,
    evalU1N_filterMap]

/-- The entries of one shift: `I` lists the index pairs (point, point + shift). -/
private def shiftHits (I : List (Nat × Nat)) (w : List Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  (SevenPointCertificate.pairsList I.length).map fun q =>
    let e := I.getD q.1 (0, 0)
    let f := I.getD q.2 (0, 0)
    let t := sort4 e.1 e.2 f.1 f.2
    (t.1, t.2.1, t.2.2.1, t.2.2.2, w.getD (I.length * q.1 + q.2) 0)

private def shiftIndexOk (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat) : Bool :=
  I.length == E.length &&
  (I.all fun e => decide (e.1 < 15) && decide (e.2 < 15)) &&
  ((List.range I.length).all fun i =>
    decide (f2OfNat (getDNat pts (I.getD i (0, 0)).1) = f2OfNat (getDNat E i)) &&
    decide (f2OfNat (getDNat pts (I.getD i (0, 0)).2) = f2OfNat (getDNat E i) + f2OfNat u)) &&
  ((List.range 25).all fun x =>
    E.contains x || !(pts.contains x) || !(pts.contains (natOfF2 (f2OfNat x + f2OfNat u))))

private lemma shiftHits_mem (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat) (w : List Nat)
    (hI : shiftIndexOk pts E I u = true) :
    ∀ e ∈ shiftHits I w, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
  simp only [shiftIndexOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hI
  have hlt : ∀ i, (I.getD i (0, 0)).1 < 15 ∧ (I.getD i (0, 0)).2 < 15 := by
    intro i
    by_cases h : i < I.length
    · rw [List.getD_eq_getElem _ _ h]; exact hI.1.1.2 _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  intro e he
  simp only [shiftHits, List.mem_map] at he
  obtain ⟨q, _, rfl⟩ := he
  exact sort4_mem_quadsSet15 _ _ _ _ (hlt _).1 (hlt _).2 (hlt _).1 (hlt _).2

private lemma point_eq (E : List Nat) (i : Nat) :
    SevenPointCertificate.f2OfNat (SevenPointCertificate.getDNat E i) = f2OfNat (getDNat E i) := by
  have h : ∀ (E : List Nat) (i : Nat), SevenPointCertificate.getDNat E i = getDNat E i := by
    intro E
    induction E with
    | nil => intro i; cases i <;> rfl
    | cons a l ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  rw [h]; rfl

private lemma shiftHits_le (pts E : List Nat) (I : List (Nat × Nat)) (u : Nat)
    (A B : List (List Int)) (w : List Nat) (n : Nat)
    (hpts : ∀ x ∈ pts, x < 25) (hE : ∀ x ∈ E, x < 25)
    (hI : shiftIndexOk pts E I u = true)
    (hc : SevenPointCertificate.shiftCheck E A B w n = true)
    (hr : (SevenPointCertificate.pairsList E.length).all
      (SevenPointCertificate.shiftRow E A B w) = true)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    ((shiftHits I w).map fun e => (e.2.2.2.2 : ℝ) * (p e.1 * p e.2.1 * p e.2.2.1 * p e.2.2.2.1)).sum ≤
      20000 * (2 * autocorr ψ (f2OfNat u) ^ 2 + extraG (gShift ψ (f2OfNat u))) +
        5000 * Bval (gShift ψ (f2OfNat u)) := by
  intro p
  simp only [shiftIndexOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.mem_range] at hI
  obtain ⟨⟨⟨hlen, _⟩, hidx⟩, hcov⟩ := hI
  have hg : ∀ x : F2, x ∉ SevenPointCertificate.setOfPts E → gShift ψ (f2OfNat u) x = 0 := by
    intro x hx
    have hxE : natOfF2 x ∉ E := fun h => hx ((mem_setOfPts_iff E hE x).2 h)
    unfold gShift
    rcases hcov (natOfF2 x) (natOfF2_lt x) with (h | h) | h
    · exact absurd (by simpa using h) hxE
    · have h0 : ψ x = 0 := hsupp x fun hm => by
        have := (mem_setOfPts_iff pts hpts x).1 hm
        simp_all
      rw [h0, mul_zero]
    · rw [f2OfNat_natOfF2] at h
      have h0 : ψ (x + f2OfNat u) = 0 := hsupp _ fun hm => by
        have := (mem_setOfPts_iff pts hpts _).1 hm
        simp_all
      rw [h0, star_zero, zero_mul]
  have hb := SevenPointCertificate.shift_bound E A B w n hc (List.all_eq_true.mp hr)
    (gShift ψ (f2OfNat u)) hg
  rw [← Aval_gShift ψ (f2OfNat u)]
  refine le_trans (le_of_eq ?_) hb
  rw [List.sum_toFinset _ (SevenPointCertificate.pairsList_nodup _), shiftHits, List.map_map, hlen]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have hq' : q.1 < E.length ∧ q.2 < E.length := by
    simp only [SevenPointCertificate.pairsList, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, j, hj, rfl⟩ := hq
    constructor <;> dsimp only <;> omega
  have hz : ∀ i < E.length, ‖gShift ψ (f2OfNat u) (f2OfNat (getDNat E i))‖ ^ 2 =
      p (I.getD i (0, 0)).1 * p (I.getD i (0, 0)).2 := by
    intro i hi
    have h := hidx i (by omega)
    dsimp only [p, gShift]
    rw [h.1, h.2, norm_mul, norm_star, mul_pow, mul_comm]
  have hs := sort4_prod p (I.getD q.1 (0, 0)).1 (I.getD q.1 (0, 0)).2
    (I.getD q.2 (0, 0)).1 (I.getD q.2 (0, 0)).2
  have e1 := hz q.1 hq'.1
  have e2 := hz q.2 hq'.2
  dsimp only [Function.comp] at hs ⊢
  rw [hs]
  rw [point_eq, point_eq]
  rw [e1, e2]; ring

namespace Mask10BBFF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (6, 10), (7, 11), (8, 12), (13, 14), (14, 0)]
private def A2 : List (List Int) := [
  [4761, 776, 1090], [-1687, -8473, 762, -8867], [2276, -916, 3133, -12062], [5150, 3534, 5197, 4327],
  [-209, -8115, 2448], [-3536, 7141, -2546], [4656, -2695, -6948], [-2918, 7066, -10040],
  [-2868, 828], [], [], [2561, -3305, 2909, -7212],
  [6309, 4294, 7394, 7675], [-1172, -9145, 4689], [6416, 1412, 375], [3878, -2804, -7279],
  [-2434, 3647, -4979], [-1329, 3248, 5329], [], [-7251, 16884],
  [], [], [-896, -7410, 3368], [5798, 1512, -10],
  [-708, -6979, 306, -5352], [-2297, 5394, -8731], [-1800, 4155, 5958], [8587, 5198, 2674, -6211],
  [], [6806, 10812], [], [],
  [], [-839, -4646, 2086, -4433], [2114, -1524, 2704, -7354], [-2750, 6209, 8401],
  [7661, 4178, 2285, -4415], [-2989, 7663, -1259], [], [-9309, 7432],
  [], [], [], [],
  [4841, 2354, 1036, 3183], [16808, 8228, 3884, -8436], [-4354, 10777, -1966], [5926, -4784, -11716],
  [], [], [], [],
  [], [], [], [],
  [], [-40, -4339], [-7112, 16514], [-699, -8080, 1820, -6886],
  [], [], [], [],
  [], [], [-107, -2623], [9501, 11719],
  [3307, 5429], [1570, -1211, 1807, -6505], [], [],
  [], [], [], [],
  [], [], [-2868, 2158], [4317, 2851, 3947, 4261],
  [], [], [], [],
  [], [], [], [],
  [4390, 2993, 1525, -3370], [7533, 9294], [], [],
  [], [], [], [],
  [], [], [], [-876, -2900]]
private def B2 : List (List Int) := [
  [], [], [], [-9838, 3390, 8870, -11324, 18782, -11088],
  [11491, 649, -2338, -7202, -16130, 5963, -17658], [], [], [],
  [], [11359, -12861, -11380, -615, -17122], [12611, -885, -800, -6036, -14439, 5934, -17555], [],
  [], [], [-8366, 2708, 10693, -12171, 18146, -10759], [],
  [], [], [-19625, 4342], [-2058, -2595, -13641, 22076],
  [-6427, 3546, 11177, -12599, 17839, -10745], [9771, 3095, -4372, -6082, -6649, 1246, -24547], [], [],
  [], [], [], [],
  [19562, 4302, -18964], [-11798, -22417, 2671, 13380], [], [-2485, 2340, 11265, -11824, 20054, -6808],
  [11104, 1765, -2768, -6648, -14965, 6420, -17981], [], [], [],
  [], [], [1915, 4236, -26680], [-15203, 9211, -21818, -3822],
  [], [], [-724, 2540, 10660, -11794, 21702, -5855], [11278, 1575, -3289, -6413, -7641, 1761, -24314],
  [], [], [], [],
  [2687, -27285], [14134, 808, 5526, -26667], [-2976, -2134, -13629, 21567], [17355, -11529, -12317, -861, -17995],
  [11737, 864, 4248, -22715], [-12207, 8987, -20363, -3896], [-10179, -19674, 1640, 10790], [],
  [], [], [], [-17330, 3826],
  [-11230, -21366, 2266, 13052], [-3871, -2417, -16483, 22682], [12563, -12632, -11631, -244, -16432], [13686, -311, 5513, -23294],
  [-13061, 8146, -18850, -3242], [12216, 1078, -2145, -7187, -16815, 7350, -17585], [], [],
  [], [18066, 3850, -17940], [-14787, 9570, -22474, -3855], [-11503, -22016, 2581, 12320],
  [-2810, -2389, -14554, 22066], [15071, -11014, -10453, -638, -16266], [14015, -2055, 6306, -19629], [-9638, 3147, 10609, -12255, 17177, -11849],
  [11812, 772, -2887, -6983, -10102, 3018, -22466], [], [], [1914, 4273, -27051],
  [], [], [], [],
  [], [2774, -24181], [1903, 4212, -26763], [18237, 3854, -18372],
  [], [], [], [],
  [], [], [], [],
  [], [], [17204, -12765, -12253, -159, -17566], []]
private def w2 : List Nat := [43775, 74868, 73368, 76216, 76537, 83284, 78232, 70527, 119554, 84126, 0, 41100, 70934, 78305, 78592, 70686, 77447, 79189, 99800, 68897, 0, 0, 41645, 79864, 77851, 80841, 81061, 77057, 81959, 70443, 0, 0, 0, 42682, 74874, 81184, 76933, 80400, 83328, 72574, 0, 0, 0, 0, 42989, 67685, 82911, 78949, 82415, 72895, 0, 0, 0, 0, 0, 45000, 77367, 79009, 74214, 98423, 0, 0, 0, 0, 0, 0, 44655, 67964, 81096, 84369, 0, 0, 0, 0, 0, 0, 0, 45000, 85106, 79288, 0, 0, 0, 0, 0, 0, 0, 0, 42903, 66961, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44540]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (5, 10), (6, 11), (7, 12), (14, 1)]
private def A3 : List (List Int) := [
  [1899, 4348, 1162, -2417], [6741, -100, -6440, 11033], [-10042, -2517, -4112, 426], [6810, -3555, 531],
  [-2190, 6806, 859], [-285, 151, -16807], [-2816, 14490, 1773], [-5983, 11327, 800],
  [], [], [-5715, -167, -4322, -1556], [9075, -4841, 1046],
  [-2304, 6859, 758], [2727, 9230, 3537, -3383], [-3631, 13492, 2250], [-5805, 12096, -446],
  [5906, -4144, 11517], [], [], [],
  [-1271, 3336, 37], [2294, 9266, 2937, -3754], [5288, 479, -2508, 4433], [-4952, 11322, 247],
  [5624, -3674, 11238], [6447, 9799, 1038], [], [],
  [], [], [1837, -1097, -3030, 5734], [-9391, -1570, -5071, -739],
  [7224, -3595, 14222], [7528, 11513, 1307], [181, -40, -14409], [],
  [], [], [], [],
  [3812, -1896, 369], [6878, 10487, 1339], [-62, 40, -14811], [-2352, 10701, 1264],
  [], [], [], [],
  [], [], [], [],
  [103, -294], [8236, 24081, 8961, -9482], [], [],
  [], [], [], [],
  [207, 436], [], [15048, -931, -11225, 19415], [],
  [], [], [], [],
  [], [], [], [-23139, -3224, -13123, -2617],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [-13092, 3355, 10713, -11235, 7546, 15290],
  [-15791, 808, 16130, -6243, -9357, -3390, -10447], [], [], [],
  [6119, 438, 12681, -22357], [-15659, 3048, 9908, -4320, -9863, -1087, -20091], [], [],
  [], [-12983, 3467, 11528, -11150, 7187, 16020], [], [],
  [], [18753, 10217, 6140, -7421], [-13888, 1738, 13071, -10407, 5027, 17025], [-10992, 2938, 16718, -11309, -10467, -1985, -11154],
  [], [], [], [],
  [], [], [-15477, 12023, 571, -16321], [],
  [-13309, 1632, 12546, -9691, 4590, 16161], [-12247, 4891, 14312, -9947, -12468, -863, -12660], [], [],
  [], [], [], [-13288, 10859, -9422, -17898],
  [], [], [-13632, 2963, 11784, -11512, 6633, 16025], [-14782, -594, 15012, -6292, -6668, -3565, -17063],
  [], [], [], [],
  [5548, 12624, -16642, -17287], [4531, 265, 12749, -20433], [5217, 11655, -15169, -15866], [-12783, 10516, -9806, -17849],
  [-13849, 10556, 1378, -15815], [20243, 11170, 6114, -7739], [], [],
  [], [], [19178, 10212, 6306, -7514], [6000, 60, 12429, -20538],
  [5267, 12083, -15925, -16477], [-11668, 10084, -9001, -15457], [-15855, 12341, 892, -17201], [-12376, -221, 15336, -8909, -8791, -2800, -15513],
  [], [], [], [-15415, 11876, 83, -15387],
  [20631, 11118, 7143, -8365], [5541, 338, 12489, -21546], [4804, 11134, -14008, -14835], [-12230, 10464, -9146, -16207],
  [-14394, 2616, 12713, -11755, 6217, 17214], [-14448, 4015, 15118, -8506, -10963, -1663, -13765], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def w3 : List Nat := [43512, 65894, 74276, 81315, 79538, 75837, 80532, 80990, 85086, 0, 42308, 75916, 81683, 76864, 77740, 80373, 77251, 92558, 0, 0, 44361, 74597, 78951, 77923, 76485, 80514, 87460, 0, 0, 0, 42667, 72546, 78866, 82563, 81448, 84819, 0, 0, 0, 0, 44086, 80452, 74013, 83647, 81702, 0, 0, 0, 0, 0, 45000, 80322, 77554, 79102, 0, 0, 0, 0, 0, 0, 44987, 78090, 83485, 0, 0, 0, 0, 0, 0, 0, 45000, 83755, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 7 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 5, 6, 9, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (5, 11), (6, 12), (9, 10), (12, 13), (14, 2)]
private def A4 : List (List Int) := [
  [562, 885, 7139, -2818], [1956, -12983, 1274, -1582], [411, -451, 12037], [-8882, 1111, 1575],
  [-635, -5929, 2327, 4647], [-1038, -7812, 4900], [5958, 1057, -9564], [-9379, -6918, -9059],
  [17645, -1056], [], [], [-283, -586, 5353],
  [-11730, 3463, 474], [3424, -7264, 3529, 7256], [-1666, -2862, 11282, 1858], [4097, 1073, -7036],
  [8147, -8897, -3986], [-1526, -8958, 5846], [215, -295], [-5284, -6444],
  [], [], [-687, -4761, 1949, 3661], [-1779, -437, 8298, -74],
  [-59, -6462, -393, -3649], [9547, -10298, -4819], [-3756, 18911, -663, -1503], [8937, 2331, -15134],
  [-12387, -1406, 3180], [], [], [],
  [], [632, -4252, -464, 170], [-387, 620, 10305], [-2344, 19692, -716, -2795],
  [-13541, -9623, -13668], [10648, -11415, -5132], [433, 5859], [],
  [], [], [], [],
  [-3955, 1287, 102], [-8985, -6704, -9055], [-1615, -14081, 8800], [-1616, 17015, -666, -2937],
  [-6999, 15148], [], [], [],
  [], [], [], [-4015, -247, 906],
  [783, 10570], [-101, 1892], [], [-910, -1120, 9647, -535],
  [], [], [], [],
  [], [], [-594, 2126], [-11378, -2048, 4525],
  [], [900, -6469, 1187, -2281], [], [],
  [], [], [], [],
  [], [2924, -46], [], [8112, -15095, 8166, 15018],
  [], [], [], [],
  [], [], [], [],
  [-2436, -3031], [-4086, 28004, -910, -3349], [], [],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [26071, 2133, -1745, -5213, -2817, 6031],
  [11143, 12287, -11134, -3333, 90, -13047, -16056], [], [], [],
  [], [9144, 21110, -5703, -12127], [7968, 6466, -13679, 2816, -4076, -15775, -13176], [],
  [], [], [26586, 1659, 456, -5906, -2387, 4630], [],
  [], [], [], [-6076, -18763, -3707, -15282],
  [24860, 3283, -4626, -3798, -3414, 8178], [9858, 6845, -12963, -2657, -3466, -14719, -14909], [], [],
  [], [], [], [],
  [], [19798, -7364, -11940, 1989, -17673], [], [25485, 2315, -2281, -4996, -2988, 6071],
  [7215, 6968, -14628, 6018, -4119, -16771, -12123], [], [], [],
  [], [], [], [-28082, -4297, 5886, -6422, -12528],
  [], [], [25477, 3005, -3562, -4252, -3188, 7710], [9112, 7396, -13409, 2180, -3810, -15422, -14199],
  [], [], [], [],
  [], [-19728, -16561, -14165, 9817, -12307], [9420, 21529, -5951, -12910], [-16320, -14386, -11499, 7500, -8006],
  [-21293, -3964, 332, -6377, -9808], [16222, -5833, -9684, 1517, -14387], [-5685, -17453, -3437, -14227], [],
  [], [9509, 7726, -14269, 1900, -3827, -16647, -14742], [], [-3519, -4236],
  [-6527, -20676, -4251, -16803], [10647, 24262, -6334, -13468], [-14915, -12130, -11589, 6733, -9057], [-20619, -3577, 8835, -2237, -8948],
  [16316, -6896, -6516, 279, -14789], [11067, 10839, -10026, -5625, -505, -11355, -16104], [], [26730, 2000, -809, -5740, -2774, 5141],
  [], [523, -8137], [-15900, -13794, -11365, 6846, -7635], [-23254, -4045, 3970, -5275, -10566],
  [13885, -2944, -12954, 2706, -11666], [-4764, -13710, -2273, -11134], [7487, 16595, -4402, -9788], [],
  [], [], [], [-11816, -1254],
  [], [-17840, -23806], [654, -9497], [-3761, -3938],
  [-11959, -1305], [-26918, -4233, 6259, -5742, -12069], [21212, -7491, -13440, 2187, -18778], [-17014, -13897, -12933, 8064, -10999],
  [], [], [], [],
  [], [], [], [],
  [], [], [-15501, -20627], []]
private def w4 : List Nat := [41998, 74202, 75578, 77929, 74958, 77977, 75068, 75234, 104375, 84558, 0, 43545, 74004, 76979, 74323, 80332, 65752, 78544, 75743, 84714, 0, 0, 42982, 76587, 79312, 78673, 69713, 78648, 107191, 74747, 0, 0, 0, 44062, 75850, 69905, 66806, 89508, 116791, 68004, 0, 0, 0, 0, 44133, 82057, 77330, 82607, 98841, 64402, 0, 0, 0, 0, 0, 44148, 76350, 76499, 71984, 113709, 0, 0, 0, 0, 0, 0, 44755, 72982, 67795, 114210, 0, 0, 0, 0, 0, 0, 0, 44571, 78206, 83645, 0, 0, 0, 0, 0, 0, 0, 0, 44243, 46062, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 7 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 5, 8, 9, 12, 20]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (5, 12), (8, 10), (9, 11), (11, 13), (14, 3)]
private def A5 : List (List Int) := [
  [-6158, -1755, -1330, 1576], [-4667, 2363, 8287], [-2797, -1978, -6260], [-1626, 4156, 7015, -7895],
  [3367, 7153, -9059, -1213], [7449, -1318, 7136], [-5940, -833, -6088], [5565, 9342, 11396],
  [6829, 3190], [], [], [-2272, -1664, -4182],
  [-1486, 4207, 7316, -7660], [1417, 3746, -4942, -1518], [-8506, -6259, -3097, 1138], [2589, -10821, -3230],
  [3006, 5119, 5286], [9736, -1492, 11341], [5856, 10068, 8139], [],
  [], [], [589, 2700, -3477, -1271], [-6386, -2091, -2649, 1350],
  [-3635, 2988, 6049], [-2010, -9604, -4823, 2423], [4621, -470, 7819], [4524, -13597, -5019],
  [-7286, 6979], [], [], [],
  [], [-2544, 2767, 4210], [-4896, -3439, -9315], [-12180, -3446, -12996],
  [3464, -14957, -4927], [-5968, -21392, -9487, 3606], [16771, -2209], [],
  [], [], [], [],
  [1164, 140, 3320, -4348], [3433, 5631, 7623], [-2208, -7332, -3837, 1995], [-7913, -2726, -8213],
  [1865, 3630], [1789, 794], [], [],
  [], [], [], [6116, -873],
  [3446, 5297, 3578], [-5567, 5480], [], [-12708, -5961, -3661, 2581],
  [], [], [], [],
  [], [], [2831, 5521], [5071, 1852],
  [-2155, 8520], [-1020, 3413, 6635, -7505], [], [],
  [], [], [], [],
  [], [154, 3760, 697], [], [5249, 10891, -13948, -2642],
  [], [], [], [],
  [], [], [], [],
  [761, 387], [-4806, -18039, -8721, 3983], [], [],
  [], [], [], [],
  [], [], [], [-822, 2610]]
private def B5 : List (List Int) := [
  [], [], [], [15454, 12171, -3122, -11022, -15725, -4399],
  [4579, -2732, 11774, -3212, -21249, 4144, 10522], [], [], [],
  [], [-19030, -8805, -11483, -9515], [6141, -8501, 12056, -3968, -19427, 3214, 9368], [],
  [], [], [11029, 12369, -6454, -8668, -18877, -4027], [],
  [], [], [], [-19120, -12249, 13585, 10422],
  [12828, 11873, -5040, -9445, -17310, -3766], [4970, -4130, 12673, -3591, -21876, 3591, 10139], [], [],
  [], [], [], [],
  [], [-4098, -9209, 8473, 6021, -24118], [], [12251, 12103, -5351, -9192, -17363, -4323],
  [5438, -5605, 12554, -3989, -20200, 3183, 9174], [], [], [],
  [], [], [], [12579, 12630, -7855, -9716, 23920],
  [], [], [15698, 12070, -2747, -11313, -15298, -4109], [3052, -11147, 13242, -3806, -20500, 2058, 8270],
  [], [], [], [],
  [], [-8655, -9784, 21050, 7989, 5646], [-19892, -8988, -12299, -10871], [-8900, -10151, 19805, 8467, 5915],
  [10138, 10116, -6148, -7656, 18993], [-1198, -7038, 8337, 4757, -20396], [-18125, -10953, 12372, 9332], [],
  [16544, 12999, -3150, -11909, -16141, -5081], [3237, -8049, 12218, -3206, -20672, 2677, 9323], [], [16399, 14029],
  [10667, 10779, -7086, -8609, 20484], [-3530, -8941, 7749, 6094, -22748], [-17794, -11022, 11408, 9605], [-16361, -7063, -10839, -8490],
  [-9362, -9511, 22727, 6370, 7558], [], [], [],
  [], [6343, -24457, 5461], [-9006, -10078, 20690, 8450, 5908], [9062, 10030, -5903, -7036, 19450],
  [-6335, -8841, 4130, 4508, -22644], [-15877, -9733, 11236, 7943], [-19227, -9152, -10750, -9669], [],
  [4310, -9104, 13668, -4196, -21100, 1663, 7375], [], [], [5185, 9519],
  [], [], [18929, 15875], [5595, 10084],
  [6359, -25275, 5251], [-4029, -9439, 8369, 5788, -25835], [-8968, -9243, 22459, 5798, 7336], [11703, 11710, -7339, -8955, 21890],
  [], [], [], [],
  [], [], [], [],
  [], [], [7042, -28635, 5676], []]
private def w5 : List Nat := [42736, 77869, 80756, 74183, 74858, 77296, 77652, 71738, 117158, 86896, 0, 43728, 72918, 81366, 75679, 79229, 81486, 76448, 109903, 79560, 0, 0, 43932, 80458, 78135, 80614, 82838, 75051, 84393, 80433, 0, 0, 0, 43407, 73057, 75587, 81643, 63377, 99042, 67699, 0, 0, 0, 0, 43433, 80485, 76516, 80000, 83825, 84336, 0, 0, 0, 0, 0, 43091, 73323, 79136, 76184, 85857, 0, 0, 0, 0, 0, 0, 43074, 78129, 78253, 80936, 0, 0, 0, 0, 0, 0, 0, 44266, 75634, 96738, 0, 0, 0, 0, 0, 0, 0, 0, 44963, 52886, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44625]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 7 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 7, 8, 9, 11, 20]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (7, 10), (8, 11), (9, 12), (10, 13), (14, 4)]
private def A6 : List (List Int) := [
  [-1055, 4637, -129], [576, -9178, 2720], [1052, -2931, 10065, -2382], [4135, -1530, -3039, -97],
  [10958, 969, -4453, 1470], [359, -1021, 7820], [-2028, 3611, 5973], [-2008, 3748, 851],
  [2316, -21179, 8519], [], [], [-268, -1349, 3599, -744],
  [6931, -5845, -7630, 121], [5578, -545, -2178, -827], [-135, 7158, 1992], [-1326, 2844, 4320],
  [-2910, 5786, 1168], [-1648, 3759, 3487], [2625, 2421], [],
  [], [], [5686, 1295, -2341, 1690], [-552, 10899, 2107],
  [-769, -9149, 3503], [-3836, 9169, 2095], [-892, 4556, 3917], [-2046, -271, 5153, 6721],
  [-3006, -3547], [3867, -1188], [], [],
  [], [-281, -1290, 514], [-318, -1071, 6149, -712], [-1795, 7731, 6685],
  [-2015, -338, 7259, 9474], [-84, -1289, 9459], [-6839, -4029], [],
  [], [], [], [],
  [1642, -2696, -5281, 419], [-651, -259, 8024, 10710], [399, -1300, 9115], [-2251, 3591, 6069],
  [-7263, 4148], [], [], [],
  [], [], [], [-6183, -3567],
  [-7004, 4010], [3551, 183, 3106], [], [1482, -782, 12165, -941],
  [], [], [], [],
  [], [], [-374, -593, 16], [199, 237],
  [], [9192, -6803, -9675, 44], [], [],
  [], [], [], [],
  [], [-2150, -2780], [130, 770], [9829, -839, -4025, -694],
  [], [], [], [],
  [], [], [], [],
  [932, -279], [-1255, -247, 8069, 10930], [], [],
  [], [], [], [],
  [], [], [], [66, 353]]
private def B6 : List (List Int) := [
  [], [], [], [9460, 7219, 18524, 12605, 1920, 11178],
  [-8806, -3684, -2566, -10587, 23896, -2245, 388], [], [], [],
  [], [-9528, 7864, -7047, 22860], [-8591, -4599, -2494, -11941, 22740, 509, -1871], [],
  [], [], [10240, 6531, 18611, 11768, 1472, 10864], [],
  [], [], [], [-12212, -19236, 3165, -13180],
  [9402, 8164, 17954, 11803, 767, 10595], [-10225, -6203, -3612, -11582, 21817, -776, 566], [], [],
  [], [], [], [],
  [], [16372, -9240, 12654, 166, -13223], [], [9506, 6577, 18954, 13032, 2488, 11574],
  [-7901, -2379, -1343, -11059, 24635, -435, -1765], [], [], [],
  [], [], [], [1532, 18511, -21451, 7384, 7020],
  [], [], [7599, 7809, 17588, 13218, 1921, 10861], [-6790, -3032, -3106, -14013, 22774, -1157, -2623],
  [], [], [], [],
  [], [5807, 7193, -6872, -19041, -16416], [17975, -9446, 13630, 343, -12815], [-13009, -20641, 3291, -14304],
  [-8919, 7774, -6190, 24418], [7252, 4915, -7188, -17893, -14911], [1180, 17326, -19081, 5351, 5766], [],
  [], [], [], [-12060, -20841],
  [1267, 18344, -18062, 5217, 6136], [17693, -9861, 13621, 155, -13725], [-12346, -18617, 3388, -12780], [-9318, 6879, -6341, 22927],
  [5046, 8127, -5172, -17077, -16265], [-11496, -6243, -1850, -9214, 24068, 853, 720], [], [],
  [], [18181, -12989], [5752, 8783, -5538, -18460, -18031], [1708, 18684, -19724, 5334, 6463],
  [19008, -11884, 12557, 1689, -11856], [-11515, -18675, 2954, -12886], [-9878, 6582, -6723, 21908], [11210, 6962, 19858, 12069, 688, 11028],
  [-5256, -1009, -2323, -14462, 24988, -1765, -3871], [], [], [-22529, -14361, 7508],
  [], [], [-22536, -13653, 8257], [20157, -14195],
  [-13005, -22325], [6700, 6770, -7368, -19717, -17149], [1269, 17859, -21094, 7195, 6588], [19111, -11304, 12081, 2054, -11042],
  [], [], [], [],
  [], [], [], [],
  [], [], [-23555, -14320, 8446], []]
private def w6 : List Nat := [43866, 77169, 77687, 79950, 73549, 78759, 80895, 78718, 93674, 83756, 0, 44229, 74621, 78014, 79609, 78036, 78622, 77985, 119361, 84855, 0, 0, 42882, 73703, 78949, 76112, 84462, 76017, 80796, 84759, 0, 0, 0, 44898, 78611, 81068, 77666, 82635, 86458, 74552, 0, 0, 0, 0, 43097, 74642, 82029, 83956, 83124, 81763, 0, 0, 0, 0, 0, 42451, 74743, 77072, 78607, 83425, 0, 0, 0, 0, 0, 0, 44975, 75709, 76965, 83814, 0, 0, 0, 0, 0, 0, 0, 44382, 81713, 75791, 0, 0, 0, 0, 0, 0, 0, 0, 44951, 69125, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44992]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 7 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 3, 5, 15, 20]
private def I7 : List (Nat × Nat) := [(1, 10), (2, 11), (3, 12), (5, 13), (13, 0), (14, 5)]
private def A7 : List (List Int) := [
  [], [], [9366, 17608], [],
  [], [], [], [2241, 3906],
  [-4958, -7514], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [8089, -7032], [], [-3293, -5038],
  [], [], [], [],
  [], [25144, -23286], [], [],
  [], [], [], []]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [], [-23163, -18255], [],
  [], [], [], [17112, -29543],
  [], [-18960, -14849], [], [],
  [], [-1965, -17468], [], [-2101, -18518],
  [17822, -30913], [], [], [5815, 19201],
  [], [], [], [6277, 20642],
  [], [], [], [],
  [], [], [], []]
private def w7 : List Nat := [45000, 76511, 100111, 120000, 120000, 120000, 0, 43985, 86948, 102633, 120000, 61719, 0, 0, 45000, 56338, 120000, 104550, 0, 0, 0, 39255, 96725, 98063, 0, 0, 0, 0, 45000, 61276, 0, 0, 0, 0, 0, 45000]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 2 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 9, 15, 20]
private def I8 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 12), (9, 13), (13, 1), (14, 6)]
private def A8 : List (List Int) := [
  [], [], [-21329, -3856], [],
  [1098, 12362], [], [], [-6605, -1231],
  [], [-27463, -8198], [], [],
  [], [], [-161, -126], [],
  [], [], [], [],
  [], [], [], [4599, -8853],
  [], [], [], [],
  [-7718, -2186], [], [], [],
  [], [], [], [114, -493]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [-3339, 26676], [7367, 25805], [],
  [], [], [-17414, 14548], [],
  [], [6632, 23465], [], [],
  [], [-24631, 9064], [], [],
  [-28548, 10642], [], [], [],
  [], [], [], [-19261, 16132],
  [], [], [], [],
  [], [], [-3790, 29739], []]
private def w8 : List Nat := [45000, 83991, 96510, 120000, 112298, 83862, 0, 42742, 90270, 78927, 94255, 120000, 0, 0, 44997, 73587, 120000, 85557, 0, 0, 0, 45000, 88438, 115023, 0, 0, 0, 0, 41781, 75061, 0, 0, 0, 0, 0, 44987]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 2 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 4, 8, 13, 15, 20]
private def I9 : List (Nat × Nat) := [(0, 11), (1, 12), (4, 10), (8, 13), (12, 14), (13, 2), (14, 7)]
private def A9 : List (List Int) := [
  [5797, -4307], [], [], [-31657, -11313],
  [], [-584, -13622], [], [],
  [], [19930, -14837], [], [],
  [-8332, -29713], [1160, -414], [], [],
  [7377, 3392, -3788], [], [], [],
  [], [], [], [],
  [], [-4919, -17344], [], [16052, 7269, -8422],
  [], [], [], [],
  [328, -55], [11450, 5110, -5804], [-13171, -4706], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [137, -3496]]
private def B9 : List (List Int) := [
  [], [], [23666, 7480], [],
  [], [], [-11647, -13933, -23318], [23668, 8081],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [18585, 16631],
  [3016, 24616], [], [-10952, 13308], [2359, 25102],
  [], [], [], [-4280, 16380],
  [-5577, 21083], [14917, 3147, -26492], [20214, 18071], [-10042, -12107, -20368],
  [], [], [], [],
  [], [], [12695, 2729, -22305], [-9425, 11389],
  [], [], [], [],
  [], [], [12089, 2218, -23112], [-10218, -12200, -19876],
  []]
private def w9 : List Nat := [42391, 88726, 89198, 63491, 96220, 110704, 76324, 0, 45000, 89132, 105147, 73287, 72384, 119924, 0, 0, 40986, 88216, 83241, 88900, 89247, 0, 0, 0, 45000, 70634, 86693, 86596, 0, 0, 0, 0, 44994, 99527, 75956, 0, 0, 0, 0, 0, 45000, 87584, 0, 0, 0, 0, 0, 0, 44387]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 3, 4, 7, 12, 15, 20]
private def I10 : List (Nat × Nat) := [(0, 12), (3, 10), (4, 11), (7, 13), (11, 14), (13, 3), (14, 8)]
private def A10 : List (List Int) := [
  [], [-5147, 25388], [], [-17261, 22336],
  [], [-5806, 6992], [], [],
  [], [-17713, -769, 9078], [6218, 1063], [9289, 6426],
  [], [], [], [],
  [-1226, 6205], [], [], [7892, -14256],
  [-4103, -456], [], [], [],
  [], [5738, -10767], [], [-12213, -436, 6301],
  [], [], [], [],
  [-244, 215], [-10686, -467, 5540], [-5476, 7039], [],
  [], [], [], [],
  [778, 319], [4651, 3129], [], [],
  [], [], [], [],
  [-2121, 2492]]
private def B10 : List (List Int) := [
  [], [], [-24479, 11063], [],
  [], [], [-10095, -16441, 22728], [],
  [], [], [], [],
  [-11419, -7502, -18841, -17827], [-24876, -5339, -14499], [], [-21679, 9535],
  [], [], [], [18497, -11435],
  [148, -22154], [], [371, -24568], [-22660, -4707, -13310],
  [], [], [], [18865, -8279],
  [25964, -11369], [20993, -13012], [-11098, -6758, -17923, -17270], [-8827, -13977, 19598],
  [], [], [], [],
  [], [], [-10758, -6904, -17356, -16446], [-20407, -4542, -11741],
  [], [], [], [],
  [], [], [-11274, -7400, -18271, -17169], [-9193, -13842, 19794],
  []]
private def w10 : List Nat := [45000, 86447, 83919, 80157, 79830, 115869, 75561, 0, 45000, 72116, 87823, 83119, 77027, 77122, 0, 0, 42999, 84360, 80583, 83079, 94606, 0, 0, 0, 45000, 79689, 83244, 89325, 0, 0, 0, 0, 44994, 83997, 75499, 0, 0, 0, 0, 0, 44964, 85032, 0, 0, 0, 0, 0, 0, 44464]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [2, 3, 4, 6, 11, 15, 20]
private def I11 : List (Nat × Nat) := [(2, 10), (3, 11), (4, 12), (6, 13), (10, 14), (13, 4), (14, 9)]
private def A11 : List (List Int) := [
  [], [], [-13243, 14523, -19856, -10085], [],
  [], [2879, -19147], [-10824, -10140], [],
  [-4192, 4271, -5923, -3205], [], [], [],
  [], [], [], [],
  [], [8676, 625], [13120, 11593], [],
  [], [], [], [],
  [], [2757, -18238], [], [-13223, 14238, -19423, -10171],
  [], [], [], [],
  [-2765, -1998], [-11073, 12598, -17030, -8501], [], [],
  [], [], [], [],
  [503, 296], [12971, 13089], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [-4973, 4209], [7179, 7603], [-15394, -17181],
  [], [], [], [],
  [-21318, -8522], [11398, -18939], [], [-15961, -16694],
  [], [], [], [20630, -8002, -15868, 10406],
  [14981, -13069, -13713], [16209, -14362, -14789], [12159, -20991], [5987, 7047],
  [], [], [], [],
  [19277, -7337, -14465, 9576], [-23040, -9447], [-7414, 5720], [-7176, -5094],
  [], [], [], [],
  [], [], [20302, -6718, -14256, 9288], [11912, -10534, -11002],
  [], [], [], [],
  [], [], [19670, -7090, -15621, 9677], [-9815, -5303],
  []]
private def w11 : List Nat := [45000, 93391, 75885, 85614, 83681, 99131, 103533, 0, 40939, 93327, 90576, 88995, 93645, 95569, 0, 0, 45000, 111941, 100288, 77514, 90836, 0, 0, 0, 45000, 99115, 82659, 77084, 0, 0, 0, 0, 44417, 69122, 81258, 0, 0, 0, 0, 0, 44982, 96798, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3059424, [91348, 89852, 88123, 77929, 87617, 73580, 83798, 48234, 73590, 66304, 91934, 60902, 57642, 69825, 82076, 70929, 70069, 76929, 87399, 75184, 65619, 81234, 87056, 71943, 69455, 71790, 73839, 90301, 72941, 71192, 88220, 72553, 77447, 84851, 79700, 71858, 71643, 73073, 68360, 93085]),
  (3235211, [111710, 60729, 65522, 72246, 94307, 64957, 62958, 110948, 52682, 102558, 69680, 69722, 101251, 87239, 70076, 71622, 93582, 92069, 72047, 77164, 102767, 37757, 86155, 118397, 99922, 64902, 61612, 103658, 87508, 54539, 92619, 87104, 89320, 92457, 81198, 85621, 35050, 55800, 82657, 113099]),
  (2861506, [76086, 69519, 98084, 54643, 72063, 46942, 86436, 94056, 94296, 62114, 79413, 83243, 93442, 64658, 64876, 101778, 44342, 88949, 79612, 95156, 71221, 41224, 67636, 29663, 82409, 63595, 78206, 36885, 62938, 76869, 38887, 53561, 72061, 80358, 106260, 107721, 67371, 50205, 39526, 85202]),
  (2906186, [89993, 58514, 104107, 64099, 70976, 51293, 61808, 89603, 110494, 64777, 78854, 77098, 92760, 71685, 58391, 108441, 47749, 68517, 86957, 93251, 59062, 49280, 68887, 45341, 92381, 64839, 77630, 46641, 61760, 74731, 29710, 51727, 52170, 96944, 115106, 104315, 81692, 49336, 54506, 80761]),
  (3241462, [113283, 66740, 64783, 67944, 87861, 70880, 66960, 114669, 63335, 98031, 76861, 92962, 85182, 87860, 66766, 88666, 87145, 84438, 77999, 61153, 111816, 37833, 88267, 119815, 95646, 64965, 69146, 107930, 89175, 57603, 97182, 100388, 74938, 82377, 77761, 76610, 31907, 43920, 77677, 112988]),
  (3286389, [95884, 62178, 85493, 109328, 64562, 69830, 93027, 68929, 103448, 60334, 89542, 102868, 82962, 68145, 80223, 98022, 93572, 115871, 70491, 103170, 113587, 86154, 88337, 106211, 98464, 66909, 89199, 56283, 56612, 72801, 114592, 48179, 81984, 81671, 59991, 48941, 109359, 95408, 51900, 41928]),
  (3154322, [45502, 98266, 66818, 103786, 120805, 63589, 55130, 69085, 97135, 79587, 75349, 70430, 65911, 112933, 105809, 81623, 83012, 56607, 102704, 56059, 125339, 73387, 82243, 64021, 89132, 113522, 83800, 81200, 99500, 83208, 47363, 61848, 84479, 35815, 75572, 58877, 78137, 64064, 72714, 69961]),
  (3006702, [95002, 92940, 78613, 73360, 57595, 52308, 62540, 71618, 55729, 38235, 79075, 83414, 110356, 87797, 63858, 74173, 63247, 74544, 61646, 31574, 76530, 96080, 53920, 64361, 93558, 99124, 55420, 69490, 67551, 116717, 62387, 125795, 67793, 107117, 64080, 37733, 86975, 89001, 88398, 77048]),
  (2818558, [62629, 101529, 63500, 80609, 69158, 117961, 66181, 95578, 48136, 84502, 99099, 83307, 67048, 54135, 73583, 80734, 95648, 54368, 23161, 57901, 81376, 72410, 55459, 47710, 62401, 53808, 52023, 71017, 75697, 58258, 73846, 27075, 64212, 71681, 90382, 50229, 87426, 70305, 95634, 78842]),
  (3258817, [33179, 98473, 72675, 81254, 69983, 47878, 54869, 105211, 71769, 88809, 59499, 97264, 77543, 73549, 60561, 77291, 94762, 78915, 97246, 71235, 50128, 101374, 114752, 64184, 66122, 44318, 100352, 102220, 94441, 99030, 89862, 67254, 123023, 113395, 81823, 97139, 90320, 89484, 86522, 71109]),
  (2699309, [40690, 69330, 31053, 64870, 90199, 83119, 53676, 70986, 93320, 55318, 34000, 48265, 80669, 57664, 66242, 67614, 78924, 74639, 78087, 64643, 80911, 98923, 72389, 103787, 39035, 83487, 64052, 77539, 8326, 71257, 90029, 74211, 35983, 69725, 56483, 111973, 46787, 83015, 64625, 63464]),
  (2933695, [68842, 32668, 93896, 68942, 52057, 73118, 100223, 83423, 36233, 105679, 65215, 87552, 59158, 86765, 123392, 75494, 68947, 85965, 66071, 65667, 26298, 115289, 103246, 96938, 85430, 97924, 76832, 68113, 91119, 78290, 50472, 66034, 52294, 57798, 49021, 74924, 62014, 50627, 65415, 66310]),
  (3089616, [93486, 15586, 65877, 74569, 70899, 103629, 117511, 100064, 109433, 72625, 64397, 55581, 78119, 38910, 76981, 38711, 70527, 70700, 103557, 77743, 86754, 76788, 64840, 43543, 49732, 95838, 75271, 86163, 93605, 84781, 92886, 100732, 117364, 71974, 84828, 59817, 86132, 55396, 108353, 55914]),
  (3158898, [100886, 102915, 69811, 40080, 70494, 97837, 64235, 46712, 60675, 90188, 83931, 54663, 67697, 80198, 54001, 110442, 83416, 101698, 98684, 80240, 49875, 67024, 31307, 106759, 83255, 84685, 98924, 45291, 94398, 89351, 79558, 74515, 106562, 27162, 74789, 112793, 87152, 97632, 122553, 66510]),
  (3259930, [81588, 61024, 87839, 93979, 66101, 82881, 97341, 78238, 102577, 49539, 90438, 86213, 70307, 87652, 75658, 89557, 109616, 102179, 58591, 110390, 94560, 73480, 73605, 108170, 130677, 73327, 113999, 81299, 42611, 70947, 102406, 46311, 82274, 90191, 60069, 40730, 104888, 93707, 47590, 47381])
]
private def row1 : MatrixRow := [
  (3035418, [85163, 83473, 82118, 72995, 92215, 76335, 83316, 47677, 68970, 68355, 84436, 75786, 53626, 71738, 88605, 75656, 68951, 82710, 81183, 81979, 65120, 83500, 80032, 67626, 75413, 61873, 70497, 86933, 64815, 77317, 82961, 75165, 91185, 82799, 78561, 67610, 65020, 73733, 67484, 92487]),
  (3224954, [133128, 61473, 50287, 69073, 95762, 57857, 68006, 113265, 54202, 97210, 86247, 95834, 86625, 86161, 67440, 70131, 74639, 70666, 75686, 60394, 102264, 54315, 78504, 124657, 108057, 68422, 67011, 103415, 70471, 43597, 83645, 83614, 81191, 90436, 85683, 92357, 57310, 54368, 92189, 109362]),
  (2929156, [87498, 69115, 102944, 48744, 78493, 61960, 78772, 98249, 112988, 58332, 77106, 77250, 93234, 74248, 57756, 119619, 55792, 67367, 88957, 89889, 67213, 40498, 76274, 46172, 70880, 64070, 83247, 46646, 81314, 82254, 35057, 59408, 59734, 83874, 101740, 95234, 71868, 48759, 28203, 88398]),
  (2906551, [76549, 74307, 91118, 72872, 66586, 39318, 84834, 96775, 101563, 62330, 80926, 70572, 96390, 53557, 64304, 119198, 47126, 92457, 85688, 84003, 68865, 49455, 73613, 45094, 77218, 71211, 83850, 44101, 70028, 57976, 35170, 66139, 68199, 74038, 124591, 100907, 68747, 57888, 28925, 80063]),
  (3295783, [28207, 101878, 88832, 73266, 93121, 44231, 66264, 90900, 70076, 86134, 76458, 116649, 99596, 69802, 52708, 76902, 106518, 68886, 109423, 65028, 44352, 100453, 113445, 74161, 60085, 51992, 116489, 101364, 96217, 87692, 88808, 66982, 104727, 102220, 82425, 91922, 92544, 76763, 97642, 60621]),
  (3220620, [91063, 70594, 91242, 110277, 69752, 69049, 81648, 89356, 81512, 68359, 90394, 76957, 66664, 71732, 70760, 92914, 87914, 97335, 68317, 115117, 111148, 97235, 76729, 83618, 99567, 87746, 94657, 64562, 66721, 72106, 132319, 54823, 58244, 100546, 62786, 49536, 78915, 86427, 54368, 27611]),
  (3091679, [55653, 78995, 74861, 116076, 102376, 75992, 61165, 55538, 77117, 78945, 68462, 56285, 51111, 123055, 76170, 72545, 63790, 45657, 81186, 56788, 127788, 68463, 99325, 65741, 98981, 114460, 82077, 89252, 98617, 98454, 55004, 54473, 85294, 32738, 83363, 77508, 81556, 67872, 63720, 75226]),
  (2985007, [105611, 99058, 93768, 95440, 48888, 51365, 61924, 69038, 71015, 51299, 65947, 63091, 112560, 91124, 64091, 69024, 47897, 67159, 51789, 26077, 73078, 90945, 54399, 72022, 88978, 69573, 58165, 77404, 72322, 120271, 66494, 116690, 72199, 100146, 60367, 51528, 86101, 95394, 80870, 71896]),
  (2831404, [68607, 97659, 68439, 87078, 54388, 114461, 60906, 95183, 39458, 73738, 100347, 99503, 69823, 55019, 70962, 74151, 101387, 61188, 38691, 73842, 95342, 66936, 57141, 49067, 49957, 43429, 37559, 66949, 69014, 69434, 70152, 30959, 69391, 58144, 90711, 69562, 93563, 66272, 99941, 73051]),
  (3173521, [100755, 96364, 60333, 47604, 45191, 107473, 54128, 47258, 80112, 84691, 90747, 52351, 61686, 82194, 58461, 120015, 88138, 101200, 90515, 78559, 49249, 70268, 44132, 91478, 104621, 86278, 98320, 51154, 100276, 85416, 98222, 73792, 101829, 32651, 64310, 117105, 77006, 96651, 112397, 70591]),
  (2813837, [40549, 67792, 39978, 72483, 86447, 99258, 68891, 74194, 101774, 45993, 36647, 60490, 84681, 69017, 83535, 76093, 63601, 60520, 86213, 58483, 69781, 81708, 75291, 111593, 45192, 78820, 58517, 89112, 12074, 70017, 100873, 73546, 48892, 72177, 60425, 122034, 63639, 83805, 62242, 57460]),
  (2994475, [63909, 26629, 101085, 50071, 52483, 63370, 98898, 93421, 43149, 109748, 73605, 81484, 61209, 87460, 130978, 65211, 82257, 103993, 66197, 59916, 40211, 121234, 84992, 94073, 80004, 91167, 68353, 67886, 103422, 81291, 60177, 59041, 32976, 58845, 59327, 78577, 77682, 70626, 66928, 82590]),
  (2789574, [36998, 72611, 33915, 66569, 108734, 97596, 55368, 77463, 95897, 43012, 37100, 53315, 99325, 59464, 91637, 73175, 78766, 65893, 92825, 67402, 70561, 93015, 64540, 101441, 47780, 91424, 65605, 67344, 21451, 67811, 84782, 72478, 44164, 80473, 36274, 100874, 51995, 76135, 68953, 75409]),
  (3180226, [49239, 92537, 61840, 104065, 124042, 70683, 58412, 64374, 88830, 81928, 70410, 77209, 56082, 139740, 100279, 66634, 53917, 68339, 89597, 64320, 135812, 63841, 77694, 58729, 89153, 114290, 79204, 91158, 96152, 96822, 47901, 56631, 87580, 34099, 87550, 74879, 90885, 73889, 72764, 68716])
]
private def row2 : MatrixRow := [
  (3067754, [91135, 92668, 81475, 72671, 78392, 74358, 83670, 53014, 74183, 67246, 77588, 69776, 57430, 75686, 93986, 76038, 78752, 75702, 91509, 78061, 68731, 75151, 84619, 62693, 71838, 63039, 82440, 98453, 71366, 75575, 85632, 81030, 71741, 81092, 85104, 64994, 64604, 75651, 70489, 90172]),
  (3273421, [108929, 71765, 72036, 81744, 96720, 71021, 76743, 112270, 62261, 96829, 79107, 91610, 92175, 81686, 54545, 75157, 76875, 92535, 69477, 76875, 102321, 47868, 79351, 129766, 100266, 64987, 52086, 103368, 89435, 57787, 104167, 96858, 76485, 74087, 85759, 87057, 46992, 40876, 73408, 120137]),
  (2949137, [77478, 62212, 108377, 60466, 79050, 65141, 68194, 95889, 93113, 68233, 85711, 67403, 105815, 70735, 62113, 113219, 41065, 73391, 102079, 91359, 66511, 46074, 89716, 53663, 73535, 65520, 83967, 36094, 64360, 78456, 34114, 57910, 66730, 92142, 119696, 90223, 64306, 59180, 39315, 76582]),
  (2812337, [56195, 99535, 74997, 78028, 72856, 130817, 71988, 95414, 36971, 91359, 88349, 87291, 60735, 53637, 69255, 83515, 90293, 60113, 30375, 55794, 95865, 68342, 48212, 45870, 57516, 46673, 57785, 68249, 73508, 66727, 73877, 32526, 65886, 76922, 84289, 44515, 76400, 77091, 91492, 73075]),
  (3228977, [35907, 77213, 76306, 90069, 84178, 55369, 64432, 84992, 54219, 86995, 69715, 91091, 88853, 69349, 45050, 66415, 79780, 66171, 79380, 61365, 48185, 84219, 126262, 71973, 77719, 59051, 113586, 99301, 95551, 112461, 104309, 57379, 109640, 104624, 86766, 106396, 90692, 98815, 82032, 73167]),
  (3276541, [108898, 87277, 79839, 97691, 70005, 67038, 92873, 81533, 107463, 70393, 82743, 80137, 83024, 79028, 80442, 84358, 96340, 91579, 59602, 114649, 107915, 100242, 98615, 103519, 88370, 69478, 99350, 50104, 57216, 88370, 112949, 47494, 73763, 88464, 58819, 45311, 103089, 76340, 51888, 40333]),
  (3206512, [56648, 79128, 72297, 109798, 95970, 77980, 44547, 67169, 103522, 68648, 64404, 83488, 64823, 133002, 97127, 74373, 74993, 69791, 92634, 65943, 129494, 78278, 85874, 59312, 86693, 101844, 68826, 85197, 106476, 94814, 57660, 60041, 84724, 27063, 87512, 80237, 88736, 68477, 74186, 84783]),
  (3065836, [91871, 94174, 110840, 92152, 68770, 55271, 66222, 68951, 68897, 47172, 81358, 76306, 113548, 77202, 65767, 88690, 69693, 61365, 62229, 24329, 74945, 90481, 50610, 73460, 96054, 82006, 67411, 79164, 65347, 98803, 52515, 131188, 64616, 94130, 52704, 52554, 98597, 93098, 93287, 70059]),
  (3143433, [72307, 89489, 82144, 79295, 67917, 89274, 63075, 66277, 107515, 109623, 103354, 88001, 61428, 81278, 83865, 20351, 97632, 62990, 57436, 95274, 74772, 64627, 77802, 79916, 62027, 88994, 81212, 48721, 97518, 40911, 54442, 126575, 87402, 103643, 73255, 102441, 68741, 119128, 38455, 74326]),
  (3163970, [89808, 93594, 63300, 22873, 51092, 99100, 66330, 36377, 73036, 97155, 86630, 48638, 80416, 81170, 53078, 107340, 102401, 98182, 91770, 82987, 57708, 76569, 43401, 102205, 97995, 90407, 100520, 57710, 79595, 95901, 83225, 72895, 99316, 32580, 86446, 103827, 84971, 92012, 104124, 77286]),
  (2791939, [39799, 70276, 31558, 76299, 82937, 83765, 61096, 69261, 97564, 52781, 43368, 54063, 79322, 62205, 79545, 80295, 68838, 73109, 79809, 62548, 86857, 98519, 61499, 101590, 39505, 79746, 64591, 94828, 19237, 71339, 83103, 73548, 38275, 82402, 52694, 131469, 51491, 77579, 70995, 64234]),
  (2892174, [61689, 34608, 107039, 44370, 56168, 62770, 89707, 98637, 38036, 90209, 74956, 88181, 50731, 84244, 123128, 60732, 58245, 101273, 65267, 63679, 33952, 111296, 92209, 94366, 86904, 104531, 74510, 74037, 97836, 75234, 62415, 63135, 43792, 49346, 44828, 67884, 61674, 59978, 69039, 71539]),
  (3094691, [92117, 98811, 100623, 78143, 59964, 60746, 76511, 78932, 57146, 31562, 73230, 69208, 121562, 101697, 73937, 88348, 54969, 84024, 53183, 32672, 74149, 84235, 63711, 69185, 72198, 95321, 46300, 71909, 59292, 97549, 76249, 137266, 88629, 93833, 66235, 51959, 104097, 97701, 85894, 71594])
]
private def row3 : MatrixRow := [
  (3096320, [76936, 84974, 84419, 79036, 79459, 80697, 84499, 43814, 69138, 69420, 79858, 70515, 63891, 75003, 89214, 79479, 75540, 83191, 85148, 89315, 71771, 83738, 85909, 66621, 71746, 66010, 81699, 96315, 70658, 79000, 80356, 81105, 72282, 88665, 89609, 66908, 60868, 69033, 77148, 93333]),
  (3232421, [114130, 68478, 70274, 65547, 104251, 70683, 82652, 107676, 42373, 96542, 76134, 79708, 89140, 88780, 57315, 73087, 77057, 86174, 72849, 69549, 118884, 58363, 81786, 116739, 105993, 54771, 52104, 89871, 86007, 42947, 96176, 94735, 85920, 91205, 83732, 96987, 44099, 47454, 87677, 104572]),
  (3001250, [98225, 95038, 72153, 90316, 57732, 56314, 76075, 77330, 43176, 33488, 80362, 70199, 118279, 85145, 65997, 64101, 70734, 65016, 51562, 37197, 67181, 89219, 57351, 58925, 115577, 93320, 75718, 79329, 63762, 121064, 58406, 121128, 69530, 92993, 59816, 54712, 72973, 92035, 78052, 71720]),
  (2780337, [66064, 110618, 58879, 84763, 51516, 110128, 73582, 95336, 50819, 93431, 94885, 71420, 63471, 65745, 76634, 61070, 77258, 68603, 42521, 55083, 90158, 69441, 59664, 58643, 46303, 27832, 46114, 57910, 64206, 72785, 64837, 24114, 77794, 76583, 79071, 51021, 96087, 69293, 90499, 86156]),
  (3237217, [28343, 85214, 72033, 88509, 60360, 45143, 49475, 98035, 76119, 76325, 63302, 113175, 82574, 72147, 54105, 77096, 88802, 92184, 98163, 71587, 54199, 88708, 114864, 62711, 65206, 38336, 93673, 96319, 112701, 90148, 99247, 73461, 112911, 97137, 72574, 107112, 103564, 85791, 98306, 77558]),
  (3269141, [89662, 77459, 81482, 100702, 74422, 70554, 95163, 74071, 98703, 66552, 91641, 94313, 86755, 73993, 80325, 97244, 95388, 95214, 78728, 118906, 108901, 97018, 80569, 108520, 91703, 68486, 88506, 51103, 66850, 78736, 110844, 55562, 69911, 91485, 63941, 40329, 92796, 84132, 55192, 23280]),
  (3118625, [50312, 84753, 76925, 108125, 109671, 79525, 51910, 73694, 81578, 79836, 62118, 69857, 37985, 114082, 86760, 77124, 70678, 62189, 105320, 53481, 128947, 70639, 64444, 51760, 102165, 112834, 80638, 88110, 108658, 85755, 74860, 69177, 76118, 36553, 83589, 70749, 82908, 70946, 55497, 68355]),
  (3093454, [78022, 4807, 69402, 66235, 80747, 92817, 115550, 96973, 109344, 92697, 77877, 44274, 74597, 37643, 69601, 54243, 84587, 81643, 99065, 69969, 79417, 71482, 46982, 47457, 57549, 97755, 64474, 91836, 82186, 98675, 93086, 96436, 111760, 80173, 90200, 49461, 93159, 72139, 90672, 78462]),
  (3084941, [68844, 92161, 78113, 77372, 67714, 79518, 66035, 67444, 97959, 118366, 103940, 97971, 59225, 88408, 72117, 26336, 93187, 57979, 51253, 97611, 73035, 63490, 81098, 76095, 50987, 89074, 97368, 53784, 75811, 47167, 55002, 135266, 77064, 83172, 76504, 91460, 58674, 118919, 45112, 74306]),
  (3105152, [106350, 99978, 73607, 41267, 58694, 88677, 54157, 47320, 80026, 85960, 96687, 41267, 63938, 82707, 50778, 110639, 89863, 111834, 89728, 75660, 47644, 74634, 43407, 101373, 80949, 91653, 108131, 57029, 81934, 77709, 80467, 63322, 102842, 30448, 69469, 99588, 65201, 92535, 120756, 66924]),
  (3054579, [101508, 20203, 64503, 79673, 75460, 92081, 111824, 80762, 112250, 66257, 64592, 56741, 88007, 41133, 75833, 29873, 56672, 58398, 75241, 84533, 84214, 73197, 67993, 57726, 56941, 105788, 100614, 84025, 91090, 74496, 76097, 77517, 120862, 75579, 84010, 60153, 90407, 45375, 121252, 71699]),
  (2906528, [69691, 101456, 59182, 84358, 68916, 121503, 57716, 95891, 44036, 84376, 90924, 93469, 84856, 42695, 94692, 98527, 109742, 43938, 26176, 66778, 72361, 60558, 70283, 55502, 54498, 63043, 48585, 79802, 85618, 60433, 72223, 36869, 60601, 60248, 104165, 44483, 91830, 76281, 92420, 77803])
]
private def row4 : MatrixRow := [
  (3067878, [87799, 86191, 76339, 81442, 79562, 72121, 83667, 49481, 68650, 69872, 91590, 63782, 56590, 72812, 81131, 80761, 79478, 66826, 91493, 87423, 67033, 84193, 78796, 68012, 75334, 69599, 78742, 99013, 66470, 72886, 75914, 81471, 68169, 89287, 81226, 70848, 73841, 71624, 76286, 92124]),
  (3124754, [68145, 93482, 68606, 111375, 114404, 63083, 51226, 76432, 88600, 90504, 62044, 70962, 46017, 134627, 95100, 80729, 59052, 57739, 95705, 62961, 121758, 68845, 80117, 60490, 70712, 97148, 84161, 79034, 85181, 104711, 60899, 61917, 82557, 28065, 67688, 71952, 96372, 63369, 72575, 76410]),
  (3024166, [85063, 71171, 100703, 91534, 53997, 53021, 53700, 62884, 67759, 38910, 87049, 109172, 112802, 99061, 52529, 84374, 71430, 76845, 64999, 37383, 68856, 93663, 54811, 66304, 98852, 90540, 38445, 69673, 51464, 105739, 64112, 124577, 69252, 82815, 60997, 49785, 86917, 92669, 102235, 78074]),
  (2903377, [54865, 100030, 92184, 92513, 72972, 131530, 75360, 90885, 39817, 95106, 92747, 91620, 92103, 62238, 68925, 69881, 105578, 55442, 39063, 61143, 81773, 75502, 51694, 47387, 55687, 53832, 60378, 71862, 58819, 53758, 78332, 36163, 73026, 61354, 96290, 50022, 91467, 57362, 84348, 80319]),
  (3246191, [30333, 80224, 92097, 81409, 92645, 48178, 56509, 100402, 60265, 77687, 72008, 101813, 71162, 54733, 44322, 67342, 85694, 78973, 98657, 67474, 57166, 90602, 109138, 69698, 71684, 59772, 101837, 96292, 110274, 98575, 96849, 65232, 100864, 111505, 83513, 98828, 95241, 97952, 97576, 71666]),
  (3239865, [102210, 73031, 77696, 115806, 74575, 62218, 97541, 75179, 89354, 59968, 78366, 79142, 83902, 71330, 72360, 82915, 106297, 95482, 56556, 117531, 100065, 90749, 92004, 105600, 100740, 81478, 100210, 53920, 63410, 78327, 118352, 42281, 67013, 84418, 63624, 45850, 95816, 93265, 48204, 43080]),
  (2878878, [67239, 37507, 92200, 59966, 50137, 67576, 98735, 80951, 36135, 102019, 75087, 76100, 58408, 86481, 112329, 66281, 66893, 82974, 59587, 53611, 28812, 114552, 97244, 92756, 99279, 103867, 72293, 69628, 98772, 72758, 54568, 52735, 48604, 59409, 48119, 77812, 69225, 57188, 59500, 71541]),
  (2992815, [89293, 10763, 69954, 83801, 68603, 86554, 117265, 92647, 120536, 74693, 62164, 46359, 74125, 58919, 57248, 42829, 73231, 77069, 78313, 80022, 72947, 77767, 54214, 51596, 48868, 90229, 86992, 91067, 86203, 84452, 79859, 85271, 105072, 63625, 90105, 43442, 62350, 63695, 122702, 67971]),
  (3078240, [73240, 90100, 65953, 82067, 81929, 69752, 58736, 57485, 112663, 119677, 110786, 107723, 71683, 74713, 94420, 25124, 93660, 69591, 42622, 105246, 65335, 57905, 85010, 62784, 56962, 77786, 85698, 47786, 88725, 53049, 67266, 137572, 73305, 72182, 66532, 93504, 60146, 97379, 58545, 63599]),
  (3102351, [78198, 98958, 89922, 72620, 57864, 86747, 64494, 76610, 104811, 105195, 83594, 83331, 48167, 94813, 84194, 28394, 77978, 56100, 49784, 101045, 70223, 59228, 73916, 99271, 41562, 84702, 74533, 46290, 95609, 52737, 51371, 120863, 97465, 113225, 72487, 84414, 68070, 124692, 44577, 84297]),
  (3194829, [24722, 91446, 64177, 82216, 87195, 53192, 81470, 90217, 57725, 74943, 55893, 120998, 74210, 52987, 36330, 78152, 82121, 85495, 98873, 71211, 54321, 72819, 109888, 71320, 63926, 53423, 104647, 98124, 102399, 94944, 84228, 70694, 106841, 112093, 64446, 103176, 112146, 85571, 89956, 76294])
]
private def row5 : MatrixRow := [
  (3110124, [90368, 87039, 74763, 69715, 80490, 68650, 92192, 50230, 77308, 69222, 78241, 76132, 63889, 74359, 87255, 81182, 71504, 71209, 83101, 89623, 79823, 84061, 85971, 58958, 75938, 75634, 75083, 91950, 82831, 68798, 84097, 72924, 55601, 90282, 80498, 75418, 71933, 83068, 87874, 92910]),
  (3197127, [110221, 66308, 69120, 72917, 110224, 63645, 80568, 112464, 63471, 91503, 74793, 70773, 84685, 101364, 50722, 65824, 81115, 97422, 61191, 76679, 103162, 43628, 81863, 128826, 101670, 44028, 56189, 108522, 87114, 54672, 79279, 89568, 76229, 75918, 86799, 79852, 37038, 60087, 98974, 98700]),
  (2937140, [70574, 70861, 80018, 76307, 92248, 59968, 74814, 88763, 104148, 68484, 79150, 69433, 95066, 85638, 74823, 116029, 46489, 98485, 72892, 96321, 40038, 31048, 75218, 38123, 80858, 61017, 76691, 29088, 70958, 87779, 47088, 68724, 71343, 95900, 109357, 90348, 62393, 48142, 47301, 85215]),
  (2947226, [82923, 75394, 89363, 59482, 83372, 72224, 67750, 99859, 94741, 67727, 83599, 75669, 94882, 73369, 62731, 109096, 43582, 85867, 100526, 91314, 48706, 42018, 89635, 41514, 84569, 69978, 62441, 38419, 59473, 74768, 43514, 65205, 63024, 86352, 128558, 93130, 73673, 62562, 33849, 72368]),
  (3360563, [95640, 64667, 62684, 59724, 107544, 82302, 89730, 109155, 77034, 107805, 90385, 84981, 94975, 79903, 49463, 84683, 90944, 93835, 71500, 67334, 106638, 54991, 86345, 129584, 106410, 67830, 46985, 115116, 86984, 75750, 84441, 95192, 73169, 85229, 84185, 82016, 62594, 49233, 79567, 124016]),
  (3178256, [55863, 91012, 65023, 110192, 115679, 81747, 50442, 64604, 91694, 76847, 71668, 80966, 66985, 118663, 102901, 73496, 60050, 59782, 114314, 55534, 125066, 77963, 72931, 70610, 85875, 106018, 79202, 84005, 93652, 104317, 53851, 51474, 88319, 33972, 76497, 68008, 81132, 71745, 58486, 87671]),
  (3029445, [76887, 102844, 106588, 55510, 59847, 45865, 56801, 88551, 62764, 36498, 89755, 68138, 104439, 78529, 73199, 77960, 52450, 84195, 52718, 33912, 82293, 96961, 57553, 69428, 89127, 105931, 57343, 89987, 67141, 101155, 73775, 128339, 73099, 92240, 64976, 39831, 90547, 93355, 77905, 71009]),
  (2790148, [49766, 87694, 72357, 78324, 56902, 123451, 59828, 85289, 47675, 77489, 91911, 83650, 86298, 61452, 70572, 73108, 84245, 62087, 15571, 65884, 87350, 54161, 58262, 48305, 55302, 59694, 73759, 80352, 74778, 55365, 85288, 25991, 67699, 65246, 89707, 39690, 82439, 68318, 94303, 90586]),
  (3200885, [93005, 105611, 72704, 30191, 47736, 101840, 64369, 48740, 83396, 91278, 95618, 43010, 71169, 82139, 66529, 115119, 87525, 86379, 90234, 81446, 60128, 84410, 45663, 101545, 100364, 87723, 98516, 55685, 88241, 81828, 90711, 70351, 108891, 38977, 72980, 111602, 77576, 88450, 107761, 71445]),
  (3163200, [106745, 99944, 75738, 44839, 57358, 104300, 56068, 42787, 72112, 85238, 88015, 42293, 61776, 76955, 55469, 115843, 88358, 105832, 89214, 66273, 51524, 75217, 45770, 102348, 84919, 95538, 98511, 52070, 98488, 77920, 88862, 66483, 107010, 40774, 74316, 112476, 68039, 104685, 110660, 72433])
]
private def row6 : MatrixRow := [
  (3087595, [88559, 85816, 89860, 73827, 90451, 84043, 86165, 44782, 84098, 73688, 69035, 76984, 66293, 72287, 89252, 79035, 65494, 76946, 82377, 81604, 69288, 80198, 88942, 59568, 77729, 64637, 66074, 87288, 79056, 73246, 86129, 75714, 74868, 87856, 70474, 70043, 64911, 79885, 78489, 92604]),
  (3322452, [104141, 79074, 65861, 61802, 105913, 91707, 92253, 121702, 68193, 98454, 84290, 90200, 87881, 95447, 57421, 67748, 73453, 87963, 87636, 59314, 101636, 47659, 95378, 126275, 117924, 59779, 41425, 94685, 80368, 54039, 95719, 99165, 73387, 81841, 83933, 93376, 60563, 52775, 86512, 95560]),
  (2972810, [62504, 69549, 89445, 42102, 77495, 56556, 91975, 88521, 105964, 71340, 79570, 74043, 109612, 70730, 67472, 107652, 52346, 89034, 85115, 92779, 65188, 35827, 68202, 47938, 87179, 68367, 78261, 41433, 73624, 90479, 43329, 61117, 52318, 83815, 123005, 95513, 86263, 58355, 37044, 91749]),
  (3005409, [72653, 72876, 91376, 60488, 69144, 58844, 85458, 91863, 99810, 61819, 88761, 74208, 105755, 82747, 61776, 112652, 46779, 93206, 84844, 93654, 74860, 49465, 72247, 38490, 81095, 74241, 95958, 42561, 73337, 67149, 36356, 57390, 46394, 103878, 120057, 106768, 65176, 54560, 55134, 81580]),
  (3286127, [99105, 71495, 78361, 77572, 69408, 80120, 87454, 73743, 100827, 69610, 84535, 92584, 94298, 92026, 90215, 88135, 94979, 101883, 62345, 121136, 108778, 89738, 89435, 97912, 92319, 80823, 94683, 63704, 61288, 79134, 123866, 46488, 71391, 95613, 64024, 40186, 106832, 76090, 51824, 22168]),
  (3190134, [53897, 81931, 62492, 110375, 115029, 76961, 56655, 55856, 84194, 74758, 70785, 74925, 67578, 113614, 100053, 65780, 53798, 56988, 89621, 70698, 135131, 72354, 76509, 73215, 91030, 122983, 84913, 85163, 101484, 97269, 46031, 47808, 90764, 41397, 86889, 77785, 92773, 69018, 76296, 85334]),
  (3109335, [82078, 101125, 113849, 84049, 43986, 55792, 70563, 74848, 62822, 36730, 81957, 68918, 111878, 98996, 79510, 81366, 59118, 71850, 49401, 46235, 77104, 74667, 65045, 87775, 72892, 102388, 42381, 74223, 64065, 110777, 65914, 131877, 86811, 103686, 68273, 56124, 88002, 94243, 96595, 71422]),
  (3062411, [74671, 91621, 66612, 76178, 81255, 73940, 68607, 58332, 98859, 122111, 105934, 109216, 62028, 77156, 70789, 33242, 94249, 49421, 41807, 107328, 69409, 71431, 72858, 77244, 48010, 80664, 101087, 56113, 91501, 44166, 53985, 143073, 72692, 73527, 73299, 86962, 65070, 104991, 44542, 68431]),
  (2725945, [39234, 67671, 27669, 71502, 96669, 86586, 51817, 76409, 90535, 41768, 32134, 56499, 81315, 53613, 86082, 73794, 76828, 83250, 82887, 68892, 74134, 87779, 60007, 98273, 42202, 75835, 66527, 83883, 12009, 75099, 86279, 80633, 48170, 70288, 46717, 117075, 47851, 80692, 60446, 66892])
]
private def row7 : MatrixRow := [
  (3096758, [84067, 82288, 84997, 65068, 88509, 72786, 92155, 50379, 79969, 76965, 66405, 70719, 65944, 77426, 83162, 83978, 82962, 67987, 88665, 83314, 73935, 76908, 80818, 63429, 71798, 63786, 70743, 92657, 74082, 73907, 88338, 78087, 64024, 83886, 76032, 68452, 81616, 86924, 76951, 102640]),
  (3346743, [104128, 73237, 56304, 70595, 92583, 69055, 91850, 115370, 57078, 103823, 89755, 84405, 102097, 99937, 64409, 83194, 74756, 92981, 79081, 76390, 121740, 60363, 78729, 121443, 96134, 60561, 58399, 103063, 91135, 56841, 89805, 92543, 63135, 94446, 86720, 99754, 40439, 50109, 98582, 101774]),
  (2878124, [75212, 67144, 105669, 63019, 87977, 52428, 74672, 105409, 100306, 46038, 77567, 66636, 93508, 85682, 47736, 103402, 46457, 85179, 72159, 104363, 49690, 38465, 70815, 42164, 80610, 71375, 87755, 48501, 75338, 72285, 41897, 56010, 57270, 72827, 117660, 90009, 55220, 63950, 48625, 77095]),
  (3253118, [28275, 84973, 87233, 79105, 88763, 50564, 56844, 97475, 60132, 72553, 66107, 100448, 90838, 58894, 56058, 49958, 75843, 76510, 94335, 80752, 56998, 85383, 109014, 78962, 72181, 60044, 117348, 93551, 102396, 96363, 97586, 59871, 106073, 103472, 82296, 102409, 104608, 86718, 101694, 80491]),
  (3235771, [100017, 80713, 88449, 93238, 61276, 60437, 89487, 78440, 106463, 63147, 71555, 88237, 70470, 82493, 86290, 79708, 105171, 100875, 66909, 110471, 109739, 86562, 95476, 106369, 96802, 74932, 86579, 37409, 57602, 80704, 115879, 42325, 68853, 101696, 70514, 40895, 93772, 82470, 69533, 33814]),
  (3090794, [56093, 79550, 66947, 105295, 112102, 67240, 54589, 52574, 76046, 79275, 61768, 83607, 46183, 124421, 100176, 76478, 73925, 73271, 104003, 52383, 130803, 61649, 65078, 66343, 88871, 96036, 74127, 85787, 98103, 89240, 49486, 62865, 94206, 34567, 91462, 74582, 93569, 70372, 61643, 56079]),
  (3088861, [95066, 26746, 51368, 84956, 59781, 92997, 126308, 99995, 109716, 77010, 80873, 58061, 69314, 32650, 88677, 57884, 67982, 63529, 105186, 81090, 81211, 81915, 66337, 48966, 51839, 80216, 74834, 84636, 89336, 98245, 83729, 107682, 116909, 61366, 91861, 53531, 71578, 56260, 105788, 53433]),
  (2937105, [70440, 26243, 96318, 55134, 63647, 58524, 93889, 87070, 39196, 104155, 75321, 89017, 49479, 76738, 126104, 78827, 55360, 96103, 61392, 65989, 37863, 123227, 82476, 99261, 85503, 90594, 66230, 67864, 93655, 72824, 52464, 56732, 58861, 57886, 46044, 82494, 84674, 69124, 55454, 84929])
]
private def row8 : MatrixRow := [
  (3059039, [82629, 85729, 86324, 72863, 85493, 71531, 87685, 44511, 73825, 66675, 80671, 71414, 64849, 77649, 81069, 73460, 72936, 78170, 87760, 93042, 68426, 81289, 79963, 65599, 74131, 68712, 73613, 100017, 72901, 70021, 79402, 73915, 63733, 79674, 81365, 64495, 66101, 79494, 84594, 93309]),
  (3264773, [104487, 74960, 56587, 83417, 114496, 67556, 73580, 117849, 67828, 99603, 82644, 85789, 86097, 90768, 73796, 84399, 79212, 88353, 64058, 74502, 86148, 39496, 81158, 123868, 104757, 56873, 55019, 93850, 88469, 60549, 97997, 104916, 76356, 86351, 75126, 78570, 39676, 40709, 99871, 105033]),
  (2883983, [46444, 105956, 79089, 95420, 48341, 110018, 78139, 99002, 51922, 86476, 98797, 88413, 64050, 61448, 81100, 85820, 98023, 62368, 27827, 69083, 86615, 57159, 48891, 62164, 43119, 60358, 44052, 69006, 66050, 73919, 71397, 30853, 73864, 72839, 87675, 50064, 82147, 70834, 100240, 95001]),
  (3117442, [38318, 90826, 75586, 81942, 85028, 32353, 51157, 79078, 56964, 81077, 64181, 112267, 81731, 63502, 42330, 64025, 90331, 90641, 101764, 65178, 46756, 72061, 98490, 74816, 52577, 59912, 105652, 100212, 110051, 86410, 90276, 56151, 105593, 112427, 72963, 100953, 98361, 72168, 98773, 54561]),
  (3229547, [95852, 77807, 64896, 102916, 93293, 65572, 99781, 75408, 93707, 49764, 89943, 84607, 92661, 71012, 78090, 91599, 111309, 83136, 75140, 124148, 90170, 104347, 70676, 114399, 91389, 76599, 75126, 49597, 77801, 83304, 107721, 38085, 82117, 95388, 54315, 43588, 92491, 84627, 36392, 40774]),
  (3008437, [84998, 32262, 109935, 73195, 62920, 78227, 101221, 90918, 35433, 112411, 51840, 85563, 56225, 83652, 123659, 71868, 84605, 89733, 69543, 61495, 26769, 108195, 92367, 92026, 83912, 94409, 68708, 71148, 90391, 90109, 55827, 63885, 36318, 60664, 56741, 88770, 75727, 62907, 67813, 62048]),
  (3032004, [99577, 0, 50147, 74440, 61851, 89672, 103538, 91083, 112178, 68977, 73642, 58116, 75476, 55822, 74247, 61866, 67781, 47117, 98674, 77295, 78349, 84808, 68778, 59410, 52343, 85825, 94008, 80795, 80063, 70297, 72083, 88987, 122577, 81327, 89860, 47411, 88255, 54409, 116279, 74641])
]
private def row9 : MatrixRow := [
  (3086469, [90575, 91005, 74297, 70864, 90952, 75851, 87580, 52470, 76889, 72342, 83174, 77520, 64576, 74983, 86759, 71647, 67234, 76080, 95176, 85324, 64004, 78507, 90438, 61026, 78384, 68385, 62084, 88619, 67625, 70406, 83350, 75432, 67915, 81694, 82093, 64968, 79024, 87065, 80040, 90112]),
  (2990691, [103506, 104764, 88087, 82795, 62795, 38484, 70117, 74695, 54910, 37693, 69914, 73836, 115697, 84892, 67636, 69713, 65432, 83749, 57613, 19516, 73013, 79953, 53719, 77265, 76626, 90639, 55479, 68770, 71840, 109796, 61269, 125398, 67964, 87690, 70048, 50499, 98118, 97504, 91080, 58177]),
  (2903102, [67498, 95532, 72315, 83187, 71921, 120121, 56775, 101703, 46834, 76704, 103704, 82461, 96993, 51288, 100116, 83880, 115927, 55340, 42821, 56898, 84123, 65588, 64747, 48680, 41285, 58848, 54872, 65684, 74365, 57446, 74221, 27428, 74462, 66757, 81323, 50153, 80300, 75901, 86809, 88092]),
  (3201710, [23207, 96135, 77935, 54065, 78058, 48054, 56782, 106661, 63803, 75685, 70304, 111338, 80568, 67683, 50040, 68106, 77299, 73863, 102097, 71616, 65841, 105695, 118153, 69254, 71572, 54180, 113707, 91357, 101097, 88110, 89014, 66472, 112436, 102529, 67983, 82554, 90104, 84299, 93612, 80442]),
  (2757826, [44418, 66907, 38954, 67711, 99149, 88423, 69373, 68750, 98283, 59872, 30765, 62089, 75342, 64945, 74880, 81303, 72818, 65554, 78111, 51595, 74596, 93805, 62479, 101380, 46464, 73570, 65238, 87976, 1837, 66404, 93875, 80329, 48452, 75681, 53814, 124661, 61896, 69678, 60440, 56009]),
  (3089568, [71627, 76695, 79505, 75436, 61278, 89763, 61883, 64757, 104249, 110715, 99237, 92885, 57176, 90725, 66617, 22417, 85276, 58338, 49938, 100092, 79915, 69235, 77881, 90431, 40965, 83845, 88796, 48516, 97278, 47454, 56822, 126637, 76509, 95149, 74956, 89709, 62657, 126659, 43258, 94287])
]
private def row10 : MatrixRow := [
  (3111531, [83612, 84735, 84109, 63536, 80445, 84474, 96433, 54312, 68712, 72723, 59105, 75573, 79514, 78914, 88441, 80606, 72535, 63856, 83076, 92774, 80336, 73293, 89908, 59319, 77483, 71625, 73077, 89331, 78111, 71104, 80514, 80836, 63707, 79395, 75322, 73189, 73633, 93861, 89448, 90554]),
  (3243449, [93908, 80430, 51753, 78323, 87155, 79323, 71694, 109801, 59239, 99662, 72895, 87006, 90798, 73023, 66175, 82673, 68299, 98470, 72636, 88543, 103722, 50330, 89031, 137374, 100120, 55914, 56176, 108237, 92062, 57736, 76733, 108689, 76155, 79251, 86452, 67428, 49993, 37130, 87610, 111500]),
  (2929207, [78342, 79897, 90558, 68155, 75781, 53956, 94785, 110173, 92778, 53044, 70005, 78769, 83503, 69253, 59325, 119827, 55880, 88592, 89023, 100887, 53149, 30491, 71692, 41807, 68521, 75775, 86514, 46609, 71996, 72364, 35367, 68018, 64982, 83329, 97905, 98761, 79119, 47245, 36632, 86398]),
  (3240797, [31480, 85919, 88683, 70681, 83461, 42851, 44503, 99839, 63373, 79521, 60580, 100001, 88055, 80613, 61155, 80933, 94799, 64209, 99017, 70263, 48109, 102937, 118413, 66571, 66326, 47797, 103374, 101729, 93437, 86417, 96527, 65135, 126054, 114359, 92212, 96596, 81075, 84569, 97131, 62093]),
  (3110726, [67519, 91717, 86600, 78624, 87956, 84469, 60788, 54312, 113126, 116635, 131392, 110573, 83921, 75048, 70966, 37394, 90356, 52025, 58006, 94959, 64452, 81404, 81038, 73480, 55325, 77091, 101971, 62669, 73990, 42103, 51170, 136427, 71935, 68713, 59857, 81106, 61626, 96439, 52721, 70823])
]
private def row11 : MatrixRow := [
  (3107407, [85632, 93478, 82112, 71308, 90824, 73811, 98077, 63688, 74563, 74747, 65244, 71256, 69201, 69890, 86962, 79723, 69633, 71336, 87712, 91578, 69859, 72998, 86050, 61580, 80368, 67480, 67987, 86578, 80572, 64512, 79811, 78740, 67006, 75494, 63436, 72773, 86941, 95117, 88258, 91072]),
  (3263842, [107406, 66256, 67823, 67768, 111104, 79491, 64480, 109463, 60765, 96409, 70472, 91715, 88793, 73209, 62248, 77655, 74586, 96949, 65861, 80196, 102563, 54117, 78387, 127387, 119169, 65702, 60746, 99526, 73350, 43869, 85485, 100255, 93559, 87663, 80070, 80525, 57155, 45039, 82162, 114464]),
  (2814793, [64099, 96016, 70660, 76217, 66452, 132975, 83434, 86638, 34454, 69713, 103139, 95317, 70854, 60571, 70654, 69117, 95648, 69075, 24662, 57673, 96878, 73837, 51088, 40720, 60703, 31036, 44633, 69413, 68846, 65815, 68056, 27366, 82391, 70400, 85372, 68520, 84643, 68597, 77253, 81858]),
  (3069754, [83770, 7905, 74295, 95502, 76396, 109901, 90287, 108920, 82701, 81576, 77937, 46220, 58973, 50866, 50601, 58939, 71241, 59663, 120582, 92124, 81200, 93481, 49477, 35549, 65882, 92753, 72843, 82876, 98745, 82251, 104147, 104732, 92367, 83520, 87534, 53424, 72831, 64224, 98960, 54559])
]
private def row12 : MatrixRow := [
  (3089019, [79836, 87088, 82086, 71553, 87751, 79601, 89358, 57184, 73511, 78881, 65412, 69728, 73613, 76477, 89534, 78700, 62844, 64532, 93027, 90648, 66304, 70270, 83472, 64156, 91026, 70719, 68095, 84490, 73910, 62826, 86030, 74526, 64103, 83870, 74959, 68682, 79142, 96855, 89492, 84728]),
  (3008949, [114341, 81005, 88311, 91314, 51569, 57201, 44680, 67331, 76975, 42470, 82390, 98439, 100525, 83990, 53554, 72277, 66041, 65338, 70939, 27644, 68692, 87562, 54937, 67066, 104815, 88467, 57933, 77747, 52892, 116126, 51131, 119491, 56753, 100513, 57688, 48115, 99447, 87877, 92713, 82650]),
  (2923468, [73407, 34908, 86007, 91547, 50716, 75815, 116431, 72479, 28250, 97785, 68085, 69478, 61333, 81789, 91141, 72684, 66134, 64037, 49814, 55295, 33887, 109765, 123330, 86767, 104549, 96362, 77454, 61618, 92391, 95217, 67017, 63986, 65929, 46919, 53321, 92869, 52689, 61044, 48418, 82801])
]
private def row13 : MatrixRow := [
  (3064988, [68483, 75361, 84484, 83690, 62130, 81174, 83332, 55576, 63826, 69912, 66125, 71607, 76753, 71530, 77233, 80118, 77875, 86224, 91359, 96990, 76708, 63717, 84861, 68099, 82423, 74413, 76990, 100831, 67847, 59378, 76494, 83629, 72330, 71458, 75603, 67297, 86216, 90628, 73005, 89279]),
  (3319990, [95973, 76885, 75425, 106183, 72979, 52500, 92511, 74882, 104508, 67970, 97301, 74636, 87452, 80565, 81114, 86369, 103182, 105645, 59911, 113970, 116921, 104383, 97240, 89294, 92352, 81194, 85849, 52606, 72369, 87745, 134336, 42856, 46601, 97669, 73700, 53841, 85043, 91587, 66706, 37737])
]
private def row14 : MatrixRow := [
  (3073043, [85875, 99421, 90752, 80244, 60964, 67663, 84652, 59587, 71761, 81100, 64299, 63020, 67319, 73357, 92049, 69054, 79485, 63483, 98455, 88019, 74279, 75815, 75260, 79014, 73901, 67188, 77448, 93801, 69867, 71163, 78440, 79925, 68136, 80107, 86390, 76272, 84854, 65328, 73994, 81302])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76718 (40 * (76718 * 76718)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76718 (40 * (76718 * 76718)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 76718 (40 * (76718 * 76718)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x010bbff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x010bbff : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
  have b1 : getDNat bK 1 = 20000 := by decide
  have c1 : getDNat wK 1 = 40000 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith [hX 0, hX 1]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x010bbff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x010bbff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x010bbff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x010bbff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 76718 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask10BBFF

namespace Mask10FCFF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 5, 6, 7, 10, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (5, 8), (6, 9), (7, 10), (8, 13), (13, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-1125, -219, -24], [-3554, -8980], [5978, -25136, 14111], [548, 13, 293],
  [-1506, -246], [18313, 14660, -3698], [-125, -1505, -963], [-591, 1059, -84],
  [149, 131, -2117], [], [1192, -5115, 2833], [],
  [-1227, -206], [3838, 3072, -758], [914, 51], [-251, -1347],
  [9266, -2290], [-9624, -16360], [], [],
  [], [18373, 14604, -3897], [-6840, -5614], [],
  [2467, 20274, -6051], [-10612, -16039], [15650, -2636], [],
  [], [], [-461, -268, 70], [-24, -2407],
  [2131, 25395, -6703], [834, -1797, 384], [-320, -450, 161], [-1670, -298, -83],
  [], [], [], [],
  [468, 3436, -1014], [], [10694, -3053], [-8005, -13463],
  [-3007, -6464], [], [], [],
  [], [], [], [-13988, -21159],
  [11543, -2306], [3990, -16874, 9479], [], [],
  [], [], [], [],
  [-155, 150, -961], [-793, -141, -99], [341, 93, 204], [],
  [], [], [], [],
  [], [], [-23, -37, -6], [751, -403, -636],
  [], [], [], [],
  [], [], [], [],
  [198, -391, 539]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [21118, -2020, -354, -18526, 2515],
  [-21369, -10189, 5119, -4772, 11748, 7172, 525], [-1117, 3984, 9175, 24192], [], [],
  [], [], [], [],
  [7269, 16535], [-8676, 7821, -18507], [5364, -3740], [-1656, 4878, 9428, 21351],
  [], [], [], [],
  [], [-7580, -16025], [2215, 3965], [-21201, -9365, 5630, -4415, 11818, 8370, 1576],
  [-20828, -13939, 14654], [-815, 6353], [], [],
  [], [], [], [21028, -1900, 473, -18716, 2296],
  [-11479, 10795, -24687], [-23081, -10965, 7430, -4638, 13907, 8487, 1896], [-21227, -14240, 15084], [2680, -3111, 2637, 28794],
  [], [], [], [],
  [9305, 20893], [2255, 3791], [-12167, 11746, -26187], [-27049, -12708, 5504, -6274, 14194, 9160, 259],
  [5072, -3164], [2574, -3439, 1154, 23766], [], [],
  [], [-9928, -20986], [21161, -1738, 574, -18521, 2295], [-24755, -10918],
  [-1457, 11924], [-21770, -9548, 4428, -4813, 11284, 8113, 764], [-16830, -11540, 13357], [-846, 6171],
  [], [], [], [],
  [], [], [21371, -1689, -679, -18297, 2431], [-20135, -8682],
  [-1193, 9297], [-20429, -10700, 7109, -4226, 12914, 6739, 1378], [], [],
  [], [], [], [],
  [], [], [20751, -1735, 2252, -18898, 1969], [-21949, -9623, 4061, -5034, 11087, 8112, 482],
  []]
private def w2 : List Nat := [44933, 81008, 74525, 79948, 76996, 90827, 79867, 79939, 79813, 0, 43218, 91435, 77780, 68825, 71369, 83305, 99131, 78038, 0, 0, 45000, 89646, 72039, 57587, 90097, 85793, 106374, 0, 0, 0, 44984, 77064, 83493, 79715, 79945, 79776, 0, 0, 0, 0, 44346, 90769, 84073, 83693, 91303, 0, 0, 0, 0, 0, 45000, 85891, 108679, 73523, 0, 0, 0, 0, 0, 0, 44950, 79250, 80005, 0, 0, 0, 0, 0, 0, 0, 44998, 79684, 0, 0, 0, 0, 0, 0, 0, 0, 44975]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 4, 5, 6, 7, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (4, 5), (5, 9), (6, 10), (7, 11), (12, 13), (14, 1)]
private def A3 : List (List Int) := [
  [-595, -1252, -348], [-8405, 8575], [], [1052, -652],
  [-346, -988, -961], [4927, -1374], [-7297, -9303], [],
  [], [38, 95], [-285, 5389, 541], [-5652, -15142, -15837],
  [5662, -889], [], [-9926, 12369], [],
  [], [], [], [-10353, -8376],
  [816, -595], [-6343, -17119, -17774], [-6981, -1136], [],
  [], [], [], [-589, 661],
  [], [1513, 447], [], [-3, 4424, 565],
  [], [], [], [],
  [453, 401], [-13747, -2195], [1680, -1168], [1448, -1453],
  [], [], [], [],
  [], [-1192, -1522], [], [2034, -1256],
  [], [], [], [],
  [], [], [], [-11325, -9145],
  [], [], [], [],
  [], [], [], [113, -64]]
private def B3 : List (List Int) := [
  [], [], [-6323, -25390, 16196, -319], [],
  [], [], [], [-8117, -11291, 24859],
  [-5948, -21110, 14393, -158], [], [15078, -7640], [],
  [], [], [], [-20257, 554, -7585, 17233],
  [], [], [], [],
  [], [], [], [16658, -15390, 20698],
  [-8028, -11314, 24652], [15211, -14157, 19134], [-18974, 228, -6613, 15894], [],
  [], [], [], [-21008, -8345],
  [-20976, 458, -7725, 17819], [-8290, -11824, 25464], [8713, -20819, 21943], [-6785, -22230, 15987, -284],
  [], [], [], [11863, 27246],
  [6191, -14670, 15107], [-21142, 576, -7969, 18047], [14162, -12239], [14942, -7504],
  [-6179, -23279, 14999, 275], [], [], [],
  [], [], [-22690, -8999], [15175, -13953, 18691],
  [15675, -13477], [9815, -23437, 24661], [], [],
  [], [], [], [],
  [], [], [10930, 24593], []]
private def w3 : List Nat := [44897, 78381, 72647, 79913, 79028, 94603, 113010, 79432, 0, 44999, 104242, 54501, 75509, 78174, 107423, 81741, 0, 0, 45000, 78311, 70406, 70021, 87707, 72862, 0, 0, 0, 44960, 80206, 105896, 81283, 93456, 0, 0, 0, 0, 44981, 70052, 98423, 75635, 0, 0, 0, 0, 0, 44812, 57310, 119714, 0, 0, 0, 0, 0, 0, 45000, 73191, 0, 0, 0, 0, 0, 0, 0, 44998]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 4 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 3, 4, 5, 6, 7, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (3, 5), (4, 6), (5, 10), (6, 11), (7, 12), (11, 13), (14, 2)]
private def A4 : List (List Int) := [
  [-3735, 590], [332, 614], [], [2739, 19373, -11099],
  [-15, 778], [], [-9706, 15112], [],
  [], [-33, -88], [-3550, -4424], [-10027, 10883],
  [-6833, 5990], [2545, 18095, -10386], [275, 2091], [],
  [], [], [32, 66], [-7405, 6477],
  [-39, -168, 106], [-1, -552], [-5519, 17355, -1708], [],
  [], [], [], [],
  [507, 3472], [-3399, 10232, -1450], [], [-4326, 502],
  [], [], [], [],
  [-1029, 2473, 12], [-9050, 14364], [], [8326, -4798],
  [], [], [], [],
  [], [], [-321, 1020], [-1543, -1990],
  [], [], [], [],
  [], [], [], [-11683, 12695],
  [], [], [], [],
  [], [], [], [-17, -81]]
private def B4 : List (List Int) := [
  [], [2288, 22282], [11670, 8081, 28084, -303], [],
  [], [], [], [15252, 23254],
  [], [], [], [],
  [], [], [], [16255, -525, -7849, -21896],
  [], [8027, 7526, 22987, 345], [], [],
  [], [], [], [-21561, 14297],
  [15499, 23529], [1177, 5849, -25172, 4114], [-17435, -6746, 5754], [],
  [], [], [], [-17652, -12167],
  [-30008, -11821, 10238], [16306, -187, -7842, -21609], [1316, 6467, -27287, 4731], [9562, 8401, 27180, 433],
  [], [], [], [],
  [1217, 6185, -26737, 4583], [-20261, 13487], [19106, -1279, -9469, -26055], [1823, 17663],
  [8631, 8216, 22802, -249], [], [], [25720, 14547],
  [], [-16786, -11563], [], [18270, -792, -8922, -24675],
  [1236, 5986, -25319, 4276], [-14717, -5742, 4934], [], [],
  [], [], [], [],
  [], [], [23614, 13250], []]
private def w4 : List Nat := [44284, 94889, 70485, 55005, 62717, 81219, 103870, 81331, 0, 44999, 85910, 74743, 76152, 68289, 99003, 79722, 0, 0, 44999, 96030, 79470, 63224, 103270, 86535, 0, 0, 0, 45000, 74336, 98316, 68856, 96069, 0, 0, 0, 0, 44639, 72488, 85165, 115382, 0, 0, 0, 0, 0, 45000, 106246, 76025, 0, 0, 0, 0, 0, 0, 45000, 68457, 0, 0, 0, 0, 0, 0, 0, 44998]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 4 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [2, 3, 4, 5, 6, 7, 12, 20]
private def I5 : List (Nat × Nat) := [(2, 5), (3, 6), (4, 7), (5, 11), (6, 12), (7, 8), (10, 13), (14, 3)]
private def A5 : List (List Int) := [
  [], [-942, 1283], [-9333, 1371, 7905], [566, 90],
  [5961, -2909], [5295, -805, -23353], [-372, 1401], [],
  [], [-1689, 705, 1666], [-18171, 111], [4234, -2058],
  [53, 64, -236], [134, -819], [1756, 1042], [],
  [], [], [], [5127, -721, -22603],
  [188, -1586], [], [4699, -457], [0, -131],
  [], [], [], [-388, -43],
  [8569, -709], [1494, 1040], [], [-623, 766],
  [], [], [], [],
  [422, 59], [], [], [-13282, 1909, 12047],
  [], [], [], [],
  [], [-397, 2194], [], [-15865, -14],
  [], [], [], [],
  [], [], [-11, -1010], [-2, 20],
  [], [], [], [],
  [], [], [], []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-4773, 19392, -18491, -14197],
  [9694, 7541, 20457, -18738], [], [], [],
  [], [], [], [7928, 9382, -10289, -20963],
  [-7885, -14165], [5815, 4849, 17290, -17262], [], [],
  [], [], [], [10212, -14725, 1378],
  [8183, 9618, -10501, -21535], [-4256, 18388, -17357, -13100], [-15686, -18862], [],
  [], [], [], [9384, 26148],
  [12214, -17595, 1647], [8618, 10032, -11250, -22800], [-5900, 20139, -19260, -15303], [8213, 6169, 17629, -16323],
  [], [], [], [],
  [-25078, 14153], [17529, -25480, 2332], [8637, 10339, -10977, -22701], [-8127, -14549],
  [8688, 7914, 20432, -19540], [], [], [],
  [8971, 25319], [], [6057, -29068], [-4376, 17445, -16769, -12997],
  [-17098, -20791], [-24093, 13608], [], [],
  [], [], [], [],
  [], [], [5443, -26383], []]
private def w5 : List Nat := [45000, 73850, 99284, 83308, 94726, 49835, 83817, 72884, 0, 44693, 70777, 77436, 78930, 71867, 119791, 85190, 0, 0, 45000, 63023, 67595, 79133, 74801, 103848, 0, 0, 0, 44992, 82164, 105947, 81320, 81361, 0, 0, 0, 0, 44990, 73130, 83769, 103739, 0, 0, 0, 0, 0, 44750, 81717, 107414, 0, 0, 0, 0, 0, 0, 44948, 83715, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 5, 6, 7, 11, 20]
private def I6 : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (5, 12), (6, 8), (7, 9), (9, 13), (14, 4)]
private def A6 : List (List Int) := [
  [194, -349], [], [1807, -883], [8030, 10586],
  [-4266, -6478], [-1165, -10744, 11194], [-136, -187, -313], [],
  [], [-475, -212], [-16125, -2727], [-3842, -5810],
  [-186, -1475, 1557], [2342, 4350], [529, 827], [-299, 7553],
  [], [], [427, -1088], [-1374, -11497, 12034],
  [2410, 4385], [], [2941, 2325], [],
  [], [], [], [],
  [], [668, -86, -2692], [], [-7177, -1186],
  [], [], [], [],
  [224, -1, -1600], [-1594, -2446], [], [3574, -7315],
  [], [], [], [],
  [], [906, 690], [], [1566, 11626],
  [], [], [], [],
  [], [], [-111, 1787], [9710, 12769],
  [], [], [], [],
  [], [], [], []]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-13080, -18287, -14941],
  [2649, -18092, -17744, 10803], [], [], [],
  [], [], [], [2816, -22359],
  [20687, 11735], [1437, -17581, -20508, 10636], [], [],
  [], [], [], [-28685, -16731, 6401],
  [18930, 7686, 12928, 9222], [-25293, -14729, 5863], [2571, -20765], [],
  [], [], [], [-388, 23895],
  [16597, 12692, -18922], [20268, 8247, 13762, 9850], [-19853, -11639, 4109], [3065, -19932, -18847, 11758],
  [], [], [], [],
  [-14392, -20215, -16454], [17387, 13169, -19801], [21039, 8454, 14310, 10207], [21864, 12398],
  [738, -15079, -20181, 9557], [], [], [],
  [-425, 24586], [-29082, -897], [], [-14356, -20038, -16397],
  [16868, 12349, -19175], [20121, 8457, 13946, 9930], [], [],
  [], [], [], [],
  [], [], [-27026, -540], []]
private def w6 : List Nat := [44991, 81705, 91514, 77692, 77261, 63568, 89759, 83563, 0, 44986, 64383, 73020, 81505, 75388, 77622, 91749, 0, 0, 44931, 84165, 91422, 78846, 119296, 62813, 0, 0, 0, 45000, 74993, 88027, 76176, 88797, 0, 0, 0, 0, 44868, 83246, 79764, 116685, 0, 0, 0, 0, 0, 44934, 81526, 113118, 0, 0, 0, 0, 0, 0, 44838, 70598, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 4 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 4, 5, 10, 15, 20]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (8, 14), (13, 0), (14, 5)]
private def A7 : List (List Int) := [
  [-134, -240, 17, -281, 63], [695, -2628, 1334], [677, -526, 3110], [-3870, 1165, -9170],
  [192, -257, 24], [-573, -760, 275], [424, 829, 918], [-480, 2001, -1343],
  [1358, -320, 840], [], [-232, 147, -961], [500, -9, 779],
  [2353, -3286, 402], [-3470, -12191, -2059, 2793, -6045], [], [],
  [], [], [], [],
  [1084, -1448, 177], [-3119, -9667, -2522, 4036, -5873], [226, -595, 342], [],
  [], [], [], [],
  [], [], [-285, 1019, -515], [733, -397, 3037],
  [], [], [], [],
  [], [], [], [],
  [15, 158, -235], [], [], [],
  [], [], [], [],
  [], [], [281, 486, 670], [-270, 1055, -724],
  [453, -124, 210], [-1839, -5839, -519, 413, -2436], [], [],
  [], [], [], [],
  [1557, -561, 850], [-5323, -17563, -6420, 10109, -12109], [-756, -888, 393], [],
  [], [], [], [],
  [], [], [-176, -573, 457], [1015, 1845, 2348],
  [], [], [], [],
  [], [], [], [],
  [86, 94, -51]]
private def B7 : List (List Int) := [
  [], [], [], [-17088, 15856, -13351, -10873, -2019],
  [-2582, -15195, -11341, 14278, -16479], [], [], [1913, -3531, -9695, -26745, -2114],
  [9289, 10156, -6069, -24662, -318], [-12650, -12003, -11815, 9240, -19228], [], [],
  [], [-17027, 16236, -16074, -7638, 37], [], [],
  [-31070, -642], [-25052, -7774], [-15915, 15140, -17842, -4650, 977], [-8240, -12245, -10934, 10217, -17081],
  [], [], [], [],
  [], [16148, -18231], [-30920, 6706], [],
  [-16289, 15094, -12390, -10690, -2097], [-6090, -14331, -11840, 12745, -17991], [], [],
  [], [], [24586, 10931], [-23032, 5690],
  [], [], [-14719, 14348, -18952, -1556, 2620], [-2205, -14329, -10622, 13772, -15608],
  [], [], [], [8019, -16464],
  [-25123, -9975], [14721, 6862, -6524, -22325, -6362], [-26247, -10397], [-22485, 5602],
  [-29979, 6540], [-27038, -8366], [], [],
  [], [-1186, -4754, -8439, -27301, -3908], [-4000, -5579, -6832, -26505, -5495], [7956, -16301],
  [22953, 10151], [16679, -18698], [-29617, -579], [12977, 6055, -6165, -22043, -5337],
  [], [], [], [],
  [], [], [], [],
  [3232, -3091, -9762, -25614, -1204], [12330, 8785, -6361, -23959, -3466], [], [],
  [], [], [], [],
  [], [], [-4722, -5578, -6121, -25396, -5831], [9041, 10321, -5652, -23380, -262],
  []]
private def w7 : List Nat := [44990, 74601, 78306, 72778, 77913, 77688, 78588, 78202, 78138, 0, 44949, 83277, 80905, 66023, 80149, 103548, 71712, 85598, 0, 0, 44833, 68544, 80423, 93152, 88505, 90343, 69949, 0, 0, 0, 44929, 81687, 72924, 88609, 83802, 91857, 0, 0, 0, 0, 44994, 79947, 76124, 103231, 83466, 0, 0, 0, 0, 0, 44961, 82039, 81345, 75012, 0, 0, 0, 0, 0, 0, 44826, 45870, 81431, 0, 0, 0, 0, 0, 0, 0, 44970, 81157, 0, 0, 0, 0, 0, 0, 0, 0, 44998]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 3, 4, 14, 15, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 12), (4, 8), (12, 14), (13, 1), (14, 6)]
private def A8 : List (List Int) := [
  [-198, -309, 15], [-2311, 607, 2781], [-6228, 2160, 5123], [-4991, 2865, 2732],
  [-5350, 1064, 5515, 62], [], [-1232, 2083], [],
  [], [-831, 225, 750], [-7548, 3904, 3987], [-15595, 3753, 14505, 922],
  [-2081, -1699, -1505], [-19709, -3043], [], [],
  [], [], [-2283, 708, 2488, 266], [-2097, -1682, -1561],
  [-6192, 908, 8353], [], [], [],
  [], [], [], [-956, 123, 1265],
  [-8992, 3052, 7493], [], [], [-6140, -1594],
  [], [], [], [],
  [-1506, 904, 906], [], [], [],
  [], [], [], [],
  [], [30, -7], [-17106, 4215, 16202, 1045], [],
  [], [], [], [],
  [], [], [], [-24050, -3717],
  [], [], [], [],
  [], [], [], [-132, 396]]
private def B8 : List (List Int) := [
  [], [], [], [18902, 12124, -3147, 15329, 2295],
  [-22520, 14597, 1083, -3351, 9977], [], [22361, -11303], [29865, -8962],
  [-21690, 14793, 2885, -897, 8876], [], [], [],
  [19135, 16357, -1261, 9463, 769], [], [27064, 4453, -5255], [18907, 3003],
  [21127, 10969, -5464, 16092, 1265], [-22621, 14298, 1783, -1928, 9177], [], [],
  [], [], [-25152, 7653], [],
  [], [21216, 15767, -2655, 12506, 858], [-18296, 13637, -1332, -7752, 11329], [],
  [], [], [-6957, -18447], [],
  [], [], [19218, 19749, 1072, 9586, 1790], [-17694, 14425, -3927, -12753, 14022],
  [], [], [11038, 25939], [],
  [11097, 26147], [-5719, -15123], [-26024, 8209], [26472, 4332, -5128],
  [21867, -11048], [], [], [],
  [], [], [], [],
  [], [15290, 2439], [], [],
  [], [], [], [],
  [], [28381, 4729, -5539], [24547, -7356], []]
private def w8 : List Nat := [44992, 80467, 73660, 80248, 75380, 79659, 88318, 71388, 0, 44934, 75230, 53426, 83252, 87043, 81004, 101675, 0, 0, 44399, 83968, 71772, 82768, 85440, 120000, 0, 0, 0, 44872, 67892, 82708, 100565, 117987, 0, 0, 0, 0, 44803, 89988, 80266, 120000, 0, 0, 0, 0, 0, 44999, 79313, 77073, 0, 0, 0, 0, 0, 0, 45000, 57555, 0, 0, 0, 0, 0, 0, 0, 44990]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 2, 3, 4, 13, 15, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 12), (3, 8), (4, 9), (11, 14), (13, 2), (14, 7)]
private def A9 : List (List Int) := [
  [33, -131, -1321], [-943, 284, -756], [-1299, 777, 9181], [-63, -627, -1160, -386],
  [3561, 1199, -4318], [], [-3750, -7310], [],
  [], [159, 74, 226], [1329, -13418, -16642, -1447], [5661, 2677, -6812],
  [273, -393, -4010], [], [], [-2914, -6001],
  [], [], [692, 577, -823], [-343, 143, 2743],
  [3342, -846, 2996], [-24541, 419], [], [],
  [], [], [], [1639, 24, 1883],
  [-391, 675, 8913], [], [], [],
  [], [], [], [],
  [304, -2108, -2979, 108], [], [], [],
  [], [], [], [],
  [], [-1136, -2247], [1177, -11877, -15038, -1192], [],
  [], [], [], [],
  [], [], [], [-25393, 550],
  [], [], [], [],
  [], [], [], [-654, -1185]]
private def B9 : List (List Int) := [
  [], [], [], [-13735, -845, 10877, -21293, -3782],
  [5165, 12048, -24055, -4847, -7693], [], [31847, 4667], [-29666, -10187],
  [5457, 13148, -22121, -3066, -7936], [], [], [],
  [-13062, -4051, 10721, -20745, -5922], [], [-2920, 21641], [],
  [-15952, 74, 12278, -20757, -2404], [5649, 15590, -22040, -810, -9101], [], [],
  [], [], [-3492, -12232, 25044], [-4814, 10404],
  [], [-13330, -2343, 11246, -22400, -4921], [5297, 14783, -20547, -293, -8289], [],
  [], [], [4790, 21851], [],
  [], [], [-15038, 2606, 11714, -19681, -362], [6173, 17808, -20022, 1854, -9904],
  [], [], [13554, 21019], [],
  [4887, 22166], [-3399, -11140, 22222], [-2878, 21904], [32800, 4794],
  [16010, 24404], [], [], [],
  [], [], [], [],
  [], [-3656, 7874], [], [],
  [], [], [], [],
  [], [-3642, -13426, 27956], [-23839, -8018], []]
private def w9 : List Nat := [44910, 81704, 73575, 81135, 76703, 94239, 64824, 70807, 0, 44994, 54745, 73936, 80813, 88526, 96157, 117773, 0, 0, 44924, 82737, 81075, 65474, 80549, 113429, 0, 0, 0, 44688, 73113, 65058, 94979, 120000, 0, 0, 0, 0, 44327, 77406, 88724, 120000, 0, 0, 0, 0, 0, 44681, 97729, 71247, 0, 0, 0, 0, 0, 0, 45000, 56115, 0, 0, 0, 0, 0, 0, 0, 44908]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 2, 3, 4, 7, 12, 15]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 12), (2, 8), (3, 9), (4, 10), (7, 13), (10, 14), (13, 3)]
private def A10 : List (List Int) := [
  [-1178, 83, 794], [1359, 5885, -6003], [-4414, 4700, -434, 1658], [2049, -5904, 7410],
  [3343, 14, -2414], [], [], [],
  [], [-71, 2659, 448, -71], [2574, -4687, 5602], [4051, 103, -2304],
  [-4702, -178, 3969], [], [], [],
  [], [], [1035, 500, -778], [-2399, 23, 1608],
  [1307, 4805, -5980], [], [1293, -2875], [],
  [], [], [], [77, 136, -305],
  [-9086, 25081, 1284, 3570], [4830, 3391], [], [],
  [], [], [], [],
  [-257, 84, -17], [], [], [19588, 17397],
  [], [], [], [],
  [], [356, -786], [21058, 18567], [],
  [], [], [], [],
  [], [], [], [-8891, 24615, 1379, 3305],
  [], [], [], [],
  [], [], [], [2345, 564]]
private def B10 : List (List Int) := [
  [], [], [], [5135, -22864, 16459, 5730, 3659],
  [5226, 8177, 53, -17607, 18700], [], [], [31208, -3119],
  [5198, 7225, -157, -21018, 17916], [], [], [],
  [2088, -14488, 18251, 10767, 9575], [], [], [-13648, 25637],
  [2826, -17490, 18014, 9783, 7913], [-981, 7912, -1087, -14345, 24211], [], [],
  [], [], [], [-22132, -5869],
  [], [3176, -19244, 16505, 8452, 5708], [96, 6805, -1022, -15196, 21523], [],
  [], [], [], [20469, 15728, -472],
  [], [], [-150, -11290, 19543, 14880, 12635], [1739, 7460, -712, -18879, 21320],
  [], [], [], [-11018, -8883],
  [], [], [31130, -18], [],
  [6024, 4333], [], [], [],
  [-22530, -5967], [-11897, 22279], [28762, -2860], [-10502, -8382],
  [21483, 16416, -421], [25611, -368], [], [],
  [], [], [], [],
  [], [24351, 18325, -252], [4423, 3182], []]
private def w10 : List Nat := [44898, 74272, 77938, 71988, 81454, 120000, 92839, 70816, 0, 44634, 74165, 81068, 80355, 120000, 88105, 77823, 0, 0, 44901, 82505, 72445, 71546, 77731, 93786, 0, 0, 0, 44993, 40190, 118257, 110972, 86671, 0, 0, 0, 0, 44994, 117246, 83440, 75666, 0, 0, 0, 0, 0, 44962, 47787, 73557, 0, 0, 0, 0, 0, 0, 45000, 83625, 0, 0, 0, 0, 0, 0, 0, 44708]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 2, 3, 4, 6, 11, 15]
private def I11 : List (Nat × Nat) := [(0, 12), (1, 8), (2, 9), (3, 10), (4, 11), (6, 13), (9, 14), (13, 4)]
private def A11 : List (List Int) := [
  [-154, 169, 12], [-3003, -1714, -1967, 1996], [-306, -678, -616], [704, -584, 989],
  [-35, 1368, 6468], [], [], [],
  [], [62, 236, 168], [659, -964, 404], [384, 658, 4315],
  [-1873, 4056, 818], [], [-8967, -6403], [],
  [], [], [39, 160, 1025], [-3439, 5994, 609],
  [-12378, -8924, -7611, 10065], [], [], [-1215, 15027],
  [], [], [], [-1224, -856, -645, 645],
  [-442, -1228, -1131], [], [], [],
  [], [], [], [],
  [555, -358, 883], [-776, -1247], [], [],
  [], [], [], [],
  [], [-1036, -737], [-1527, 18429], [],
  [], [], [], [],
  [], [], [], [-11379, -7981, -6844, 8555],
  [], [], [], [],
  [], [], [], [-248, -531]]
private def B11 : List (List Int) := [
  [], [], [], [-7642, 22327, 14259, -1228, -9943],
  [-677, 5936, 21863, -17950, 4668], [], [], [-21854, 29400],
  [-89, 5835, 22728, -11857, 11696], [], [], [],
  [-13431, 18496, 14482, 216, -6528], [], [], [11366, -9005],
  [-10787, 19582, 14289, -252, -7517], [-834, 5820, 22407, -9222, 12622], [], [],
  [], [], [], [-19750, 5388],
  [], [-15605, 17894, 15503, 961, -5395], [5, 5805, 22331, -10404, 13102], [],
  [], [], [], [28136, -2329],
  [], [], [-12153, 20055, 14922, -147, -7461], [-1181, 5813, 22035, -13759, 7395],
  [], [], [], [23714, 11435, -4688],
  [], [27203, -14633], [8756, 21391], [],
  [], [], [], [],
  [11465, -9080], [-21342, 28678], [25268, 12309, -4933], [27172, -2055],
  [-22927, 6284], [22378, -12112], [], [],
  [], [], [], [],
  [], [26299, 13345, -4886], [7695, 18743], []]
private def w11 : List Nat := [44996, 77608, 81923, 76878, 74930, 120000, 109305, 52902, 0, 44994, 80873, 77334, 80223, 72293, 50033, 109486, 0, 0, 44945, 76978, 58980, 93287, 79284, 87680, 0, 0, 0, 44844, 81612, 120000, 82872, 80147, 0, 0, 0, 0, 44937, 119891, 91743, 84245, 0, 0, 0, 0, 0, 44918, 70527, 75320, 0, 0, 0, 0, 0, 0, 45000, 83812, 0, 0, 0, 0, 0, 0, 0, 44982]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2949047, [72970, 73578, 86816, 67824, 64315, 68013, 60261, 50530, 80687, 76802, 89659, 66773, 59986, 69328, 79839, 81665, 60342, 84052, 78149, 58987, 60616, 90753, 77726, 82640, 79386, 78758, 86429, 71096, 64935, 86973, 81587, 87084, 79987, 66477, 75378, 62033, 64433, 67742, 71541, 82897]),
  (2752450, [109891, 50330, 64959, 82693, 82416, 87742, 68578, 58260, 106978, 105470, 77552, 112922, 66461, 45178, 51588, 74482, 48206, 82976, 69229, 42142, 80008, 93135, 68932, 59929, 87524, 64161, 50550, 64776, 76367, 73365, 43555, 4863, 44084, 73123, 43491, 75751, 63555, 91464, 62902, 42862]),
  (2776670, [74663, 65213, 91063, 24415, 88038, 103942, 82729, 53740, 45396, 55317, 42356, 78528, 76809, 91777, 122175, 73375, 56343, 33322, 24467, 75674, 103491, 52979, 45004, 92667, 66849, 62905, 98057, 92042, 70574, 68204, 74053, 59858, 85565, 84726, 67010, 60881, 49243, 57876, 45979, 79365]),
  (2671898, [87070, 72278, 90927, 46912, 92333, 70293, 98955, 44546, 34073, 62853, 30220, 73355, 100868, 89131, 68588, 80718, 51390, 35534, 17761, 68637, 92636, 67637, 51374, 86077, 66282, 59458, 91228, 81648, 60586, 78385, 53986, 79068, 70849, 78842, 56724, 71895, 30143, 64013, 29259, 85366]),
  (2854911, [123306, 76367, 72584, 101103, 79683, 84018, 54050, 61339, 92221, 116695, 76433, 105018, 58147, 66299, 82210, 77508, 51518, 75783, 85984, 40776, 103613, 98444, 55563, 57600, 72007, 53747, 61118, 42109, 76208, 39169, 56591, 31003, 59673, 93698, 27853, 73094, 91084, 71905, 57136, 52254]),
  (3136112, [78239, 87434, 85220, 96535, 71257, 104028, 86743, 99541, 37469, 74455, 72045, 47180, 98573, 73615, 123890, 44930, 66501, 120307, 87732, 34163, 64826, 78143, 71220, 52095, 44596, 87913, 70250, 97872, 89786, 84462, 62840, 73755, 35496, 112609, 111781, 68086, 69863, 98754, 78398, 93510]),
  (2978944, [73983, 76440, 89625, 70286, 57247, 103672, 70652, 113432, 74948, 105978, 57637, 96138, 80316, 104107, 48644, 94948, 89926, 65367, 93116, 92193, 23344, 55949, 56728, 120367, 42071, 91935, 95080, 48038, 70464, 80977, 33320, 114712, 42265, 68471, 56142, 68832, 73615, 57146, 77449, 43384]),
  (3135852, [97749, 31535, 99193, 59516, 28330, 51429, 82750, 73890, 39369, 84623, 80124, 76291, 88905, 68082, 68362, 125862, 132154, 78424, 64823, 97470, 104287, 97152, 74277, 45426, 104863, 104497, 56171, 78001, 83778, 72726, 33695, 77812, 93330, 65356, 105931, 78177, 100641, 70890, 75001, 84960]),
  (2850635, [49434, 29337, 70942, 46303, 86525, 83767, 83127, 86724, 87709, 71377, 39763, 51673, 54686, 94482, 64407, 43653, 51660, 102064, 88734, 106711, 79147, 94382, 92672, 14106, 74066, 98916, 68470, 66838, 66675, 53314, 105979, 98090, 75729, 55589, 38545, 96029, 76130, 80661, 53502, 68717]),
  (3121842, [80562, 82450, 45603, 58215, 84661, 41038, 75865, 65204, 70349, 82282, 65433, 69107, 97827, 51308, 74844, 90044, 62483, 59691, 92183, 93821, 90526, 83293, 114621, 128819, 73305, 71695, 70006, 100890, 50905, 55371, 121239, 92478, 34199, 98710, 87621, 106833, 82527, 73489, 106493, 35852]),
  (2956816, [65443, 108616, 50669, 97305, 76855, 66574, 54527, 79150, 67692, 76555, 84476, 66947, 49029, 67487, 72937, 74972, 113171, 90001, 49634, 116250, 86382, 74764, 56982, 48745, 70042, 55968, 93481, 32259, 78111, 95550, 108525, 41822, 43180, 64269, 84745, 109883, 38076, 52638, 82780, 110324]),
  (3082643, [73978, 80028, 78825, 94049, 88340, 35840, 96128, 106166, 105467, 60390, 60463, 57748, 54867, 90138, 76047, 87886, 66208, 47773, 124402, 98286, 58910, 72431, 84013, 76462, 72750, 39220, 109718, 80453, 63962, 78427, 74803, 33620, 89399, 78200, 118320, 53955, 102966, 95261, 33464, 83280]),
  (2805561, [12912, 66653, 14394, 81241, 113373, 103397, 56580, 86559, 76714, 66300, 91285, 38938, 59513, 77379, 59410, 98724, 91669, 50590, 69838, 38753, 73908, 68755, 99749, 65982, 97182, 56988, 63199, 80668, 61892, 54998, 38591, 95294, 87202, 91526, 89371, 67109, 65876, 58439, 68295, 66315]),
  (2644918, [33518, 48068, 39766, 43796, 48501, 59013, 78969, 44986, 79840, 73288, 31426, 75041, 78668, 92740, 60374, 18034, 60911, 103677, 106818, 95906, 60588, 71445, 72061, 26367, 69404, 110251, 70113, 61275, 94252, 48117, 94994, 67702, 101262, 61766, 42753, 72413, 79587, 40357, 68294, 58577]),
  (3252527, [89407, 113447, 98310, 86267, 79313, 95461, 88739, 86842, 57369, 83311, 69691, 60734, 112700, 90990, 103558, 63656, 102242, 135062, 75313, 27529, 52026, 27432, 101756, 57174, 89084, 73487, 56653, 105486, 106606, 82946, 100589, 76934, 70130, 103392, 66011, 49832, 48608, 113196, 72991, 78253])
]
private def row1 : MatrixRow := [
  (2999191, [82652, 72602, 91096, 69678, 72627, 80224, 49979, 64612, 86665, 67013, 89730, 59624, 70013, 83398, 86592, 86340, 63909, 85428, 71327, 81359, 71796, 74386, 64179, 76134, 95206, 68598, 75640, 67665, 60681, 74042, 78236, 84602, 80445, 71590, 69611, 60367, 78770, 79404, 86826, 66145]),
  (2680496, [103936, 67899, 80018, 72976, 77973, 63722, 85304, 28803, 95023, 84861, 83003, 105060, 59813, 38073, 48127, 77134, 64909, 81325, 71981, 23779, 80714, 90732, 72133, 49566, 86109, 65157, 68063, 45734, 64716, 48861, 40550, 36623, 54371, 102889, 58010, 79975, 63478, 72181, 53343, 33572]),
  (2810025, [100023, 70070, 76964, 70054, 86299, 115642, 72323, 66064, 53722, 98082, 35925, 71281, 95019, 84596, 89808, 76615, 61958, 27591, 42754, 83013, 96701, 41138, 42096, 78566, 56124, 57253, 104071, 92314, 40448, 76306, 78552, 77240, 77995, 63647, 49005, 69610, 67396, 67460, 12498, 83802]),
  (2829996, [73797, 47471, 79110, 40030, 94786, 103693, 70227, 32790, 52050, 64599, 42128, 89151, 87779, 80485, 99309, 71219, 65431, 33233, 25221, 69156, 88809, 58155, 60583, 88719, 56232, 64796, 109308, 87828, 36063, 86182, 85871, 81330, 75524, 102397, 83925, 87043, 68004, 70266, 28304, 88992]),
  (2769695, [72399, 97121, 58757, 79937, 91878, 59027, 88028, 70181, 63677, 59770, 91440, 74311, 59145, 69257, 74718, 82682, 88930, 55438, 56742, 66692, 35399, 84668, 43336, 48172, 17855, 85956, 35495, 110624, 50095, 96361, 67441, 72863, 114236, 34515, 55148, 66697, 54778, 85481, 101239, 49206]),
  (3160615, [78741, 89050, 107630, 80848, 85774, 101434, 81036, 86465, 70927, 67885, 58287, 43047, 113817, 59433, 120094, 44296, 105951, 80045, 92190, 34004, 43211, 99005, 82820, 37712, 74117, 74794, 85215, 96645, 98931, 92057, 75327, 70846, 34068, 103006, 117377, 56425, 81656, 88288, 75655, 72506]),
  (3082781, [74742, 90687, 76350, 69986, 51689, 80384, 67809, 106749, 89510, 87790, 73009, 88243, 78059, 124517, 63368, 111472, 88592, 73591, 77433, 68936, 53110, 62347, 87156, 76283, 32185, 76272, 131124, 29962, 99886, 100262, 31676, 98542, 58258, 64147, 53923, 117343, 84018, 41508, 92686, 49177]),
  (2804606, [0, 71914, 25181, 83527, 101330, 81123, 41487, 101665, 67204, 89417, 92713, 47039, 49669, 79935, 67949, 94126, 65997, 39732, 76748, 49951, 79392, 63167, 71241, 74886, 94784, 84662, 51317, 82961, 70723, 53508, 35575, 84734, 76555, 109807, 86578, 71017, 56839, 68780, 75162, 86211]),
  (2751274, [25595, 45300, 73581, 49525, 71083, 52090, 88454, 76019, 75195, 98468, 44085, 55072, 64727, 101741, 69278, 26320, 56566, 129384, 98936, 93128, 72403, 96822, 63915, 36167, 71540, 76328, 70116, 84038, 52742, 54259, 87085, 88668, 58837, 57644, 44660, 86708, 64772, 55880, 60226, 73917]),
  (3082412, [63792, 77339, 45645, 66956, 59505, 57511, 80650, 74910, 81574, 64576, 70150, 72388, 99520, 33668, 93144, 107600, 71566, 61408, 104904, 96747, 110029, 93131, 100056, 120638, 58707, 55324, 69751, 101577, 89142, 73701, 119619, 85908, 41659, 88341, 48451, 72325, 54945, 73850, 96963, 44742]),
  (3014358, [82039, 104867, 62573, 95393, 81200, 77104, 61302, 67528, 69182, 86515, 72493, 56772, 20626, 63164, 75848, 65313, 97450, 95856, 45493, 106963, 90812, 70668, 75222, 65108, 65367, 78223, 91540, 49614, 87089, 83986, 107261, 27311, 67038, 71914, 99240, 97634, 40162, 34665, 113098, 110725]),
  (3052777, [76416, 85026, 81290, 80782, 75277, 36630, 105860, 107556, 101545, 42865, 63734, 64055, 43380, 78333, 58690, 80701, 54683, 78159, 103067, 101868, 60999, 77829, 91248, 97376, 71942, 45017, 103423, 93950, 66684, 84676, 53798, 40393, 92207, 74705, 97161, 46152, 101811, 97830, 34045, 101614]),
  (2921492, [115161, 63249, 33963, 73756, 50181, 71213, 46657, 82541, 50347, 46775, 62436, 80130, 100063, 52738, 67645, 91059, 56824, 57233, 98399, 98984, 79774, 92408, 117109, 121604, 62479, 46734, 41293, 96791, 92538, 55125, 123027, 91695, 31416, 74063, 47236, 69999, 72389, 57020, 82768, 66670]),
  (3011697, [66979, 74557, 91373, 66650, 71341, 84997, 85096, 90688, 56296, 63764, 59076, 125462, 60759, 110428, 72623, 81343, 87510, 75860, 99140, 64778, 47809, 35030, 78023, 124282, 68468, 112345, 97490, 25386, 98035, 103313, 41109, 90898, 53163, 68597, 62073, 63420, 91971, 28437, 93485, 39643])
]
private def row2 : MatrixRow := [
  (3040413, [81383, 80612, 94364, 84609, 62660, 72189, 58024, 75987, 89450, 77570, 84191, 68268, 73926, 79566, 87228, 77009, 57593, 73689, 79677, 66668, 81683, 75759, 67505, 80656, 95190, 84485, 87082, 70835, 54716, 78455, 74008, 86180, 74363, 58074, 68296, 69119, 68064, 84227, 81163, 75890]),
  (2891806, [101728, 58694, 56264, 85709, 80502, 89298, 62723, 36519, 102412, 80565, 85551, 123639, 51423, 61956, 89459, 79395, 59561, 89803, 63173, 31091, 83896, 108778, 63562, 52097, 70026, 60686, 70394, 49899, 73932, 64821, 54620, 30070, 49870, 110134, 74204, 101716, 88840, 94994, 56153, 43649]),
  (2753379, [86794, 50570, 79798, 49845, 73726, 104255, 82991, 52854, 66473, 82791, 25441, 87432, 93732, 82974, 83919, 77611, 79260, 39128, 37393, 78388, 86040, 51132, 57106, 104073, 56136, 62017, 81701, 103864, 48637, 78291, 71894, 60674, 83000, 57433, 63129, 63477, 22917, 78172, 19466, 88845]),
  (2820117, [66367, 82723, 96868, 68441, 69878, 46476, 45769, 91994, 88972, 91566, 102773, 86774, 83244, 45283, 78592, 22546, 82057, 48474, 57136, 92715, 61219, 46147, 70002, 71172, 61820, 37004, 57395, 62647, 126820, 45564, 55434, 95114, 75894, 51234, 88068, 57518, 92287, 91742, 56490, 67898]),
  (2733610, [69042, 89162, 59421, 85365, 58615, 54415, 87173, 76283, 73468, 57127, 104529, 62731, 85780, 95254, 62089, 77856, 85030, 36414, 34825, 56482, 26766, 82201, 73251, 37657, 18308, 86867, 48894, 85549, 37325, 107950, 85360, 51488, 95000, 37951, 40412, 102268, 67276, 74879, 103091, 60056]),
  (3307379, [69096, 111025, 97306, 81070, 86888, 109991, 94889, 67376, 73182, 94236, 55780, 50059, 135715, 81797, 80245, 82896, 60157, 97183, 60140, 64291, 38525, 99760, 93870, 66243, 72847, 94770, 56921, 86520, 112432, 94645, 105286, 82672, 37917, 108198, 111383, 68853, 68338, 113675, 68129, 73073]),
  (2983291, [74733, 80962, 68688, 82538, 66536, 42994, 109682, 98867, 108240, 50672, 60229, 48193, 51468, 70533, 74832, 90889, 52859, 78110, 101329, 103550, 54510, 59048, 86986, 85576, 69630, 39309, 93222, 84506, 50823, 79817, 61786, 29352, 94636, 96678, 90664, 56184, 111521, 87858, 38984, 96297]),
  (2855735, [9616, 51638, 27692, 99318, 120279, 97308, 54296, 99058, 78275, 87556, 100339, 58774, 58785, 52461, 66956, 95010, 80005, 45626, 77493, 60956, 80725, 73789, 73056, 65631, 85249, 83720, 62272, 72297, 56628, 81249, 56854, 95330, 64041, 100170, 74683, 35058, 57753, 58215, 62740, 94834]),
  (2797561, [40516, 37192, 78487, 47699, 75072, 66598, 63933, 69196, 79749, 70069, 28781, 60316, 46625, 89016, 77024, 32182, 59918, 117036, 96346, 96704, 86344, 98646, 89386, 15358, 73662, 70777, 76542, 98208, 72858, 64892, 75966, 90881, 82318, 54858, 45305, 89292, 78916, 64452, 74075, 62366]),
  (2928751, [96840, 56981, 41852, 56903, 63709, 38159, 46591, 78020, 68289, 59562, 76838, 56058, 111361, 32781, 86338, 83201, 74684, 76247, 103218, 102090, 81729, 89531, 96170, 130379, 51495, 67622, 65638, 87378, 67091, 63643, 97527, 83975, 50726, 96550, 55786, 87947, 52897, 58832, 96261, 37852]),
  (3012085, [94749, 104821, 72229, 63824, 102261, 70439, 48732, 76099, 67498, 84919, 57872, 51617, 42373, 80480, 55265, 80604, 107831, 82954, 54873, 100528, 96814, 71214, 61593, 53685, 70147, 66152, 102059, 39355, 83416, 66733, 97376, 42281, 53065, 65938, 108351, 87102, 53624, 62824, 125791, 104597]),
  (2911204, [92963, 97929, 73645, 96720, 79190, 85693, 73786, 46430, 71144, 56197, 81061, 45801, 21930, 83066, 56272, 70012, 106974, 94102, 39669, 97763, 92422, 44035, 59821, 75763, 94344, 59122, 75892, 51910, 80799, 50016, 109272, 48218, 40648, 68910, 96264, 94083, 50226, 33230, 109435, 106447]),
  (3282473, [85840, 38638, 78504, 78817, 44799, 59673, 105724, 78218, 31185, 100510, 78609, 86253, 107946, 67245, 63465, 123393, 109834, 81831, 58406, 87136, 104616, 98592, 78748, 67636, 120147, 105822, 60381, 75156, 96139, 72127, 58441, 78877, 113896, 61062, 75334, 84255, 121217, 56571, 76045, 111385])
]
private def row3 : MatrixRow := [
  (2921256, [84023, 68371, 82225, 72321, 61726, 77315, 54556, 64449, 84440, 74693, 81582, 69312, 69103, 65465, 83998, 83410, 52238, 83271, 73009, 78603, 56085, 64491, 78236, 81798, 84436, 74708, 64602, 82219, 68406, 88209, 65985, 74563, 80603, 57976, 70062, 69676, 51141, 82620, 83184, 78146]),
  (2827880, [100355, 66471, 63624, 56259, 81729, 62644, 71493, 60275, 109891, 109977, 96229, 104334, 62122, 80483, 105687, 76112, 70663, 89217, 55420, 47468, 96566, 87709, 61955, 63614, 75859, 71034, 47410, 46937, 68283, 39831, 40444, 17363, 53488, 98392, 42078, 75043, 88621, 65889, 68350, 48561]),
  (3076424, [79808, 49019, 90778, 69545, 14771, 44164, 88706, 91181, 19186, 90808, 87676, 67265, 65083, 52446, 72604, 125495, 117020, 72733, 64938, 69902, 99484, 87710, 82472, 55795, 90647, 108799, 74517, 63229, 93719, 72356, 60003, 72965, 93488, 55900, 85778, 107782, 87825, 84729, 72791, 93307]),
  (3038434, [60971, 82486, 87952, 54844, 89611, 51111, 62346, 84969, 89652, 86466, 98683, 97230, 97525, 49192, 96258, 24131, 64041, 49367, 49453, 120411, 92782, 47258, 87327, 87593, 53347, 48771, 43432, 43305, 97488, 64364, 67747, 118709, 84230, 58326, 97593, 81671, 116525, 100952, 75791, 74524]),
  (2762364, [59399, 66267, 64878, 91755, 88342, 66227, 88303, 65102, 64115, 63694, 77879, 48536, 80024, 88723, 43423, 54073, 103451, 62111, 81406, 48442, 57918, 78114, 17148, 64756, 27186, 69179, 15640, 95376, 60413, 122578, 110533, 53451, 96905, 37399, 64759, 89404, 74934, 86148, 96091, 38282]),
  (2995472, [78704, 107626, 66808, 93446, 79353, 78487, 65903, 60075, 89455, 80876, 54515, 57705, 37115, 76721, 61186, 73950, 110386, 85060, 29509, 112213, 90292, 66278, 79399, 59830, 76530, 63879, 88279, 46086, 84552, 74458, 113141, 46312, 46712, 73255, 90290, 75105, 46261, 43699, 115672, 116349]),
  (2978630, [65917, 76495, 82793, 100260, 88535, 26783, 100214, 100476, 83246, 58211, 61360, 59562, 49670, 85869, 77529, 84381, 59961, 76331, 96910, 97872, 57198, 78205, 87264, 89141, 78430, 32442, 103510, 92041, 69199, 75523, 61497, 18668, 87922, 65685, 118250, 39832, 96962, 88491, 34935, 71060]),
  (2781747, [5887, 67759, 30749, 81924, 113212, 107313, 56989, 87414, 80534, 62476, 106735, 41199, 62446, 76325, 42687, 96111, 78201, 48778, 66623, 43969, 77705, 72053, 93902, 73957, 103900, 73951, 41568, 68768, 59663, 47017, 39288, 99389, 81398, 81031, 77740, 69395, 60782, 62049, 57858, 83002]),
  (2755587, [38170, 31187, 97028, 33039, 75333, 67444, 83268, 76655, 78145, 78156, 37383, 48020, 54496, 86883, 64122, 41157, 57286, 101150, 103621, 97099, 69573, 109084, 73506, 15973, 84086, 61751, 83926, 74305, 69063, 44799, 88340, 95394, 65275, 61100, 35276, 76165, 66616, 71067, 81417, 79229]),
  (2973999, [86221, 76930, 50831, 68845, 61537, 46017, 55424, 80285, 75823, 52712, 65754, 63170, 102359, 39373, 60807, 107730, 64550, 65977, 91533, 88958, 89953, 91317, 110516, 113318, 40854, 77097, 86450, 102040, 71373, 41197, 115870, 89326, 39545, 101984, 63827, 90282, 59153, 71428, 84742, 28891]),
  (3058603, [87243, 75440, 80156, 74760, 95255, 39439, 130071, 92056, 78721, 38622, 107045, 74090, 44570, 86241, 48164, 51076, 45724, 74676, 111387, 87491, 52384, 68999, 100432, 111393, 72582, 62196, 101350, 79500, 66243, 84734, 72224, 18834, 98115, 94295, 79400, 54111, 87236, 79623, 41107, 111618]),
  (3017470, [71955, 93054, 79199, 72080, 56325, 78880, 71149, 85009, 89566, 87216, 112776, 112184, 101026, 34424, 60216, 3914, 40145, 60421, 53671, 74291, 94541, 54628, 59745, 73635, 71095, 42656, 86827, 38193, 102508, 59191, 82457, 116407, 110132, 59125, 109281, 69286, 99970, 84912, 90702, 74678])
]
private def row4 : MatrixRow := [
  (2930978, [84029, 69895, 89656, 80058, 66425, 57432, 69731, 62379, 73297, 78614, 85842, 66398, 66264, 59107, 80704, 76560, 60848, 76097, 78307, 80657, 57745, 62786, 59725, 80828, 100900, 78978, 81527, 72772, 56021, 76633, 68778, 82907, 74046, 75346, 75890, 72951, 57267, 78616, 83677, 71285]),
  (3117753, [60677, 84714, 86316, 70250, 83906, 120630, 107061, 91363, 76196, 96404, 66319, 83626, 93584, 86950, 53452, 110251, 69381, 68003, 81775, 97187, 43745, 61550, 75358, 85073, 61030, 78213, 114645, 24845, 98981, 108551, 60298, 99516, 49265, 63738, 51221, 65642, 90462, 74430, 97144, 26001]),
  (3086805, [87421, 31284, 85021, 74397, 36493, 67122, 103888, 65622, 19846, 97008, 75352, 55477, 85584, 65930, 47041, 91145, 101489, 85758, 60867, 89459, 105016, 112650, 79051, 65511, 99089, 105214, 49890, 77423, 87800, 85203, 52437, 63194, 89095, 56634, 117402, 109418, 109066, 58857, 55280, 82371]),
  (2897128, [74663, 73522, 93452, 45429, 111078, 74283, 53014, 85211, 95456, 49407, 114662, 89754, 65738, 25611, 102375, 46983, 84082, 70211, 54943, 91414, 70265, 59175, 86861, 63975, 42475, 51611, 46573, 54322, 111709, 66720, 57245, 115077, 99211, 41824, 101554, 66495, 69284, 86358, 45038, 60068]),
  (2931895, [67794, 64774, 56658, 82120, 71069, 36970, 69904, 63363, 63450, 56183, 68569, 64317, 107630, 39775, 77812, 99012, 60625, 63688, 107116, 84282, 104044, 82678, 102577, 118171, 45243, 57094, 66443, 97548, 88093, 52074, 116521, 82225, 31844, 88175, 59698, 79136, 70612, 41475, 102829, 40304]),
  (2935670, [92547, 107047, 58786, 79622, 60152, 78974, 52826, 69663, 77325, 62074, 65142, 57484, 29605, 76008, 54271, 74338, 107730, 89932, 33337, 123831, 91201, 83082, 74573, 54376, 48178, 84280, 98444, 38474, 80101, 79368, 101392, 54969, 56351, 71916, 91532, 69218, 37049, 44981, 112214, 113277]),
  (3112912, [86275, 88671, 76785, 62647, 95359, 32962, 101354, 111403, 121147, 50418, 37270, 61450, 65876, 100342, 70902, 92070, 53090, 61378, 103200, 74078, 59342, 77435, 69623, 90524, 84981, 44461, 78623, 87130, 71962, 72642, 58129, 40417, 82286, 79496, 117440, 73448, 109060, 89871, 61202, 118163]),
  (2791531, [21671, 92598, 19847, 81760, 94977, 91962, 51170, 92727, 58694, 68973, 102281, 36563, 49929, 87390, 32667, 100180, 73013, 63296, 69948, 46299, 83305, 64731, 75490, 71265, 98901, 50634, 58671, 88744, 71068, 54166, 25511, 106331, 77147, 105413, 74426, 70158, 55824, 77835, 68624, 77342]),
  (2802444, [34377, 47285, 79116, 45385, 70269, 78499, 73855, 71188, 85228, 79847, 39187, 45177, 58430, 80122, 81043, 40165, 54665, 102528, 115855, 82894, 73813, 96882, 74524, 24648, 76628, 72333, 80572, 82301, 70504, 59874, 87159, 97741, 72284, 45325, 14594, 101243, 75337, 71858, 71520, 88189]),
  (3001400, [32587, 64858, 26245, 114914, 109238, 83416, 28296, 94364, 54574, 91039, 95598, 63412, 52563, 83938, 59988, 86442, 63303, 27082, 85476, 60369, 102114, 49184, 95754, 54628, 108672, 95896, 65856, 97182, 88662, 81877, 53867, 89645, 101714, 114240, 68384, 52259, 74004, 64164, 71397, 94199]),
  (2839367, [62823, 102063, 78213, 96196, 65739, 75249, 88374, 58056, 64320, 39936, 92170, 89272, 60113, 70809, 42819, 57390, 94603, 47146, 58145, 37956, 46657, 89938, 37578, 69771, 35770, 94248, 30443, 113431, 37302, 102652, 111733, 56780, 109710, 60650, 48410, 71243, 94062, 93766, 113676, 40155])
]
private def row5 : MatrixRow := [
  (3035309, [74725, 81196, 85872, 80935, 70127, 72046, 46749, 72489, 84736, 67875, 75414, 72848, 86175, 78602, 82519, 72315, 64252, 73180, 77550, 80435, 71445, 86932, 65233, 90409, 92327, 97988, 80007, 67924, 57559, 71709, 68959, 70597, 83403, 66656, 81902, 63613, 75835, 78094, 88134, 76543]),
  (2874087, [126039, 93471, 43604, 31994, 95522, 56593, 77880, 72811, 108652, 118757, 68860, 114560, 66298, 52337, 56435, 70625, 64519, 99449, 62870, 21832, 80969, 80993, 48184, 63846, 113051, 61231, 61793, 57646, 55350, 69317, 47969, 39218, 47298, 86012, 44826, 89418, 94749, 77198, 81134, 70777]),
  (2780362, [72074, 59226, 76654, 20148, 92449, 96119, 54824, 33420, 24436, 65520, 36606, 99764, 97396, 80213, 91343, 82233, 58966, 30817, 35948, 57122, 101148, 40281, 52151, 98109, 67806, 70802, 112954, 97022, 66856, 84037, 78223, 63356, 84179, 71132, 45868, 85670, 67192, 97290, 39457, 91551]),
  (3128260, [83633, 88047, 78526, 78369, 71958, 95736, 90621, 89197, 47299, 81566, 74567, 61900, 127688, 93703, 106179, 42565, 86218, 101245, 90379, 29735, 47529, 77000, 105920, 51259, 47023, 89400, 74153, 83172, 74592, 77715, 83155, 69135, 46200, 108761, 121701, 56344, 61907, 77078, 65608, 91477]),
  (3075599, [73172, 82613, 72779, 66912, 74701, 120035, 98601, 88189, 60561, 71198, 69698, 113204, 70006, 92401, 62113, 80450, 71769, 81713, 106221, 84028, 46645, 55585, 88396, 106828, 61542, 86507, 93154, 38920, 95573, 115363, 61122, 100166, 69161, 46141, 66689, 71954, 91094, 23813, 80461, 36121]),
  (3232305, [95821, 25096, 85984, 86165, 39912, 67465, 108690, 88286, 53071, 96336, 79391, 74909, 65588, 57735, 76742, 99615, 137234, 95719, 44159, 79844, 82421, 74592, 84857, 88172, 114153, 89984, 54820, 96267, 83698, 60543, 67784, 78347, 102204, 62746, 95457, 99963, 96759, 69237, 90969, 81570]),
  (2890218, [49137, 78364, 100582, 74433, 76977, 42313, 58514, 81785, 95260, 70375, 100986, 103966, 98594, 43843, 32524, 22785, 80143, 76739, 39863, 82822, 77186, 51303, 83525, 84083, 46470, 48201, 66993, 45560, 110541, 49864, 61490, 112423, 81283, 57504, 99624, 75895, 79399, 101557, 60004, 87308]),
  (2921493, [65698, 95705, 74965, 92765, 81653, 50503, 94759, 79330, 70561, 42774, 91917, 75906, 80465, 93435, 55693, 75559, 87827, 48294, 65090, 56096, 63691, 80536, 31164, 47358, 27857, 73722, 38549, 107282, 44340, 111773, 98977, 83382, 105478, 73921, 45075, 68864, 94716, 72631, 109100, 64082]),
  (2674114, [47199, 49823, 83828, 47162, 48233, 73087, 73954, 53940, 96856, 70222, 34589, 29331, 48526, 81317, 71816, 36774, 68056, 107106, 100798, 104599, 53733, 79373, 64047, 28298, 92061, 93323, 45610, 66641, 65147, 73379, 84200, 99716, 72011, 69572, 33182, 85082, 61861, 68586, 37913, 73163]),
  (2754196, [82821, 28110, 80166, 43078, 53763, 90069, 86000, 50702, 105251, 42345, 45908, 35753, 50134, 93782, 48177, 31200, 46464, 88284, 111638, 77217, 65858, 78217, 78617, 33210, 77403, 106600, 71032, 83769, 76423, 44755, 93678, 111804, 66415, 60242, 61047, 84591, 72638, 67438, 56464, 73133])
]
private def row6 : MatrixRow := [
  (2909151, [91608, 77176, 60306, 88522, 63422, 70760, 70393, 53416, 78843, 59868, 78314, 65603, 70799, 69677, 81367, 86642, 74681, 77775, 98418, 69534, 70801, 59219, 63437, 74390, 75649, 70485, 64011, 57514, 80334, 81474, 81550, 82266, 74481, 58223, 74853, 63504, 76458, 75898, 60226, 77254]),
  (2798123, [101557, 87653, 63221, 61245, 65098, 72817, 96674, 68439, 99627, 88295, 84461, 127416, 42741, 41306, 59224, 78692, 55306, 94227, 58181, 47087, 68706, 67588, 60688, 35291, 114593, 53170, 59244, 77678, 77287, 63570, 57995, 41043, 35833, 103273, 37771, 78922, 81446, 76805, 80636, 33317]),
  (2842661, [52964, 100487, 83057, 75708, 75353, 66018, 91561, 74235, 74713, 43656, 78355, 69978, 65580, 58172, 46714, 71071, 98485, 49795, 53659, 52235, 55995, 89336, 34484, 68977, 31421, 97254, 37216, 100324, 26837, 113099, 95124, 73442, 105276, 69774, 48329, 53507, 87917, 98573, 113600, 60380]),
  (3320917, [82773, 94826, 97228, 102807, 90924, 109741, 79560, 96749, 68335, 64335, 66773, 68987, 104300, 106341, 106241, 55721, 104380, 109438, 77175, 32983, 49558, 60627, 99706, 55399, 72028, 112766, 64255, 90388, 107177, 50281, 97593, 68250, 46176, 99979, 104854, 78868, 59927, 115268, 80963, 87237]),
  (3146207, [68752, 76303, 96439, 56411, 81151, 96288, 108311, 94967, 66213, 92745, 94664, 108416, 46312, 107846, 36612, 76860, 79830, 79662, 117288, 71401, 45698, 60913, 86413, 113324, 45960, 74473, 117036, 55343, 94018, 111156, 58295, 97307, 70151, 65267, 56197, 73245, 79225, 49984, 85352, 50379]),
  (3285193, [80038, 15321, 76501, 85647, 55009, 60075, 89647, 72470, 51090, 113719, 84604, 75305, 89439, 57093, 65420, 114120, 112665, 83471, 57088, 92896, 101949, 78598, 77339, 60567, 108319, 104926, 63045, 106741, 101793, 87645, 55543, 79481, 114185, 76189, 81674, 71431, 114785, 69274, 86331, 113760]),
  (2776916, [42706, 81746, 76119, 67838, 56959, 42632, 60307, 84734, 77089, 101234, 95563, 89107, 95584, 48617, 70361, 8413, 44184, 73546, 48918, 77902, 79359, 44069, 69860, 68223, 39035, 68663, 76847, 24339, 117119, 31133, 76047, 88559, 115404, 55081, 103213, 63045, 88471, 83528, 74291, 67071]),
  (2790652, [4546, 72602, 24075, 86510, 108152, 106088, 55108, 74900, 59116, 47046, 92359, 42446, 49495, 86392, 57674, 99187, 68609, 58024, 76901, 46529, 101127, 76621, 104924, 81149, 108340, 56021, 62664, 60782, 56738, 44657, 14764, 93729, 93117, 87511, 86398, 73659, 48436, 85504, 72419, 66333]),
  (2938709, [91571, 52181, 67552, 82033, 58006, 29678, 43270, 79560, 84197, 50162, 78661, 57895, 118159, 49551, 68263, 90917, 44728, 63650, 93830, 91985, 117527, 102680, 103568, 114426, 50107, 72207, 73602, 104981, 85441, 51000, 112478, 63263, 52670, 112884, 47660, 75354, 40326, 36815, 88829, 37042])
]
private def row7 : MatrixRow := [
  (2947551, [89672, 89660, 60696, 76739, 73432, 66025, 95404, 56448, 76198, 75777, 77119, 55368, 72831, 76205, 79183, 72244, 64862, 66126, 80236, 70043, 73334, 52143, 69283, 79537, 84709, 77681, 72702, 73741, 64339, 58813, 71922, 93985, 71806, 62190, 84740, 81023, 77446, 64991, 78013, 80885]),
  (2831667, [63909, 59901, 101979, 60240, 67057, 54667, 56455, 109852, 95089, 75734, 92434, 90922, 81402, 10831, 65466, 7575, 72539, 53283, 47974, 66946, 78698, 58361, 74889, 81925, 61190, 46774, 82383, 41167, 107809, 43702, 67245, 97114, 88605, 45211, 114512, 65016, 83944, 102281, 84070, 72516]),
  (2849026, [67809, 92941, 95041, 83636, 76281, 62280, 99108, 72712, 64019, 51563, 120758, 40214, 57800, 82544, 20804, 55460, 80499, 49651, 70393, 39641, 51891, 83954, 64527, 83283, 26212, 82130, 41085, 70917, 47560, 103217, 94292, 45042, 112428, 72580, 30564, 81036, 92493, 110456, 94853, 77352]),
  (3327221, [81558, 106417, 86668, 95585, 80554, 90741, 68336, 120407, 46603, 80534, 84169, 69722, 113540, 91794, 92726, 37630, 71708, 78873, 97031, 52671, 57321, 79889, 78193, 36885, 94345, 114598, 88881, 108092, 89562, 84816, 86981, 92867, 55885, 130440, 86344, 54974, 72227, 95998, 78334, 93322]),
  (2967970, [51335, 70243, 61709, 85649, 65633, 86324, 94884, 95154, 61538, 79624, 36999, 105821, 60102, 89466, 77664, 71830, 83022, 86062, 103875, 57866, 45884, 55995, 78144, 114863, 41058, 120234, 108668, 39769, 100850, 105799, 33747, 94682, 69208, 71911, 51410, 67164, 86808, 30791, 89416, 36769]),
  (3076478, [112493, 37529, 62536, 71506, 28870, 71610, 89772, 104039, 10072, 81040, 83356, 80709, 91638, 51081, 63877, 106933, 111306, 101072, 61575, 92025, 70153, 107611, 84871, 88006, 95385, 70066, 52766, 88283, 82020, 69166, 69604, 87956, 95449, 46388, 65196, 52805, 98770, 54315, 74087, 110542]),
  (3021283, [57001, 77743, 72993, 97536, 66157, 35952, 89628, 99892, 100811, 47211, 67498, 87521, 56084, 112383, 99174, 83220, 58293, 80112, 103618, 114364, 67240, 77383, 91021, 92670, 70439, 28464, 100905, 102251, 31074, 69719, 62710, 17454, 87637, 55398, 103728, 49153, 102744, 96075, 28258, 79769]),
  (2934061, [77847, 86752, 67782, 83135, 80503, 97671, 55808, 50490, 102891, 84337, 66987, 58377, 18042, 65427, 81283, 65475, 101210, 87189, 30066, 130394, 96497, 66973, 73273, 61008, 58698, 84535, 81643, 43092, 68223, 81268, 105118, 33564, 62814, 104975, 96261, 53634, 29851, 18060, 110798, 112110])
]
private def row8 : MatrixRow := [
  (2987174, [76830, 85809, 84362, 78332, 60667, 72320, 49138, 75185, 74649, 71492, 75560, 85012, 76844, 75925, 77235, 79920, 49202, 88163, 89094, 71539, 74105, 74090, 61502, 77968, 92036, 76753, 67318, 70180, 59649, 84715, 82664, 83942, 80922, 59576, 82665, 73443, 67979, 63517, 73339, 83533]),
  (2855218, [115983, 81785, 51796, 71381, 84343, 71192, 70190, 54023, 93114, 74199, 64087, 144149, 42701, 44054, 54076, 60912, 82013, 83918, 80399, 29997, 85236, 98351, 85456, 51017, 95439, 51914, 63944, 63371, 63889, 70453, 45313, 48271, 59816, 96656, 45482, 94787, 83310, 79573, 66026, 52602]),
  (2852327, [72298, 67772, 77610, 58470, 87954, 99031, 77568, 47209, 25348, 67495, 36710, 98094, 96327, 88779, 105792, 54447, 78049, 47225, 42643, 89192, 67335, 63217, 37010, 106270, 87175, 46245, 91886, 101118, 71836, 64688, 75181, 57930, 101922, 85528, 50616, 85179, 34779, 75702, 40689, 90008]),
  (2850292, [77653, 68538, 69131, 37674, 85801, 90041, 87995, 53034, 30222, 60676, 56303, 98024, 95178, 93388, 82428, 62277, 65303, 33190, 50358, 70677, 85004, 57007, 27906, 102640, 81283, 62374, 116048, 82707, 76899, 61865, 104250, 62654, 92758, 82064, 55265, 78702, 52972, 75976, 34890, 89137]),
  (2923816, [111682, 62718, 54559, 97870, 77590, 91992, 72457, 44110, 90897, 78588, 76109, 137596, 56663, 89023, 64864, 70306, 64966, 73305, 81496, 40183, 102825, 87131, 93172, 43865, 85274, 56845, 50697, 48413, 57394, 53332, 54223, 33316, 65104, 88894, 49110, 87218, 87667, 101414, 81646, 59302]),
  (3209810, [90528, 81788, 71877, 81871, 91657, 107609, 67571, 53366, 73593, 53477, 87314, 56504, 121985, 88301, 106843, 64016, 72586, 120557, 48468, 40286, 40914, 68775, 85139, 47447, 66749, 93967, 88825, 101289, 93714, 101718, 83442, 86945, 29083, 111112, 109756, 66238, 103482, 99939, 71911, 79168]),
  (2748262, [56939, 27527, 71862, 57755, 74741, 91441, 94300, 55206, 79002, 90452, 55312, 19472, 47684, 88135, 63901, 24269, 52217, 110789, 100220, 76490, 97068, 97970, 57847, 49890, 69863, 89470, 60805, 80340, 85529, 71876, 83493, 78603, 66285, 23262, 49764, 102476, 85623, 74763, 38941, 46680])
]
private def row9 : MatrixRow := [
  (3007051, [63295, 84157, 88904, 77199, 62987, 68577, 53906, 60741, 86965, 62950, 72330, 76752, 85048, 78892, 91589, 88315, 70210, 81240, 76916, 70159, 71971, 77222, 76596, 83042, 92926, 69231, 69588, 73471, 65905, 75303, 66215, 76745, 83595, 65112, 59497, 68718, 79569, 68860, 90882, 91471]),
  (2789314, [108789, 60451, 60532, 79543, 68211, 88514, 70570, 49184, 94544, 80691, 88123, 136124, 69175, 48730, 48250, 70713, 55927, 69306, 82480, 34421, 69860, 85869, 78565, 37868, 95873, 54774, 83293, 59753, 71694, 33021, 57086, 32669, 54736, 82285, 54150, 79500, 66515, 93729, 82883, 50913]),
  (2827026, [71147, 76279, 64254, 56938, 70070, 106011, 75478, 53357, 23448, 52258, 37903, 94840, 83841, 73511, 87159, 60516, 62319, 40859, 54117, 89630, 97355, 48035, 19633, 99041, 78086, 66080, 106860, 96758, 60861, 79501, 82047, 64812, 73200, 81838, 42502, 92781, 71381, 98895, 35504, 97921]),
  (2854153, [77059, 73416, 83708, 61810, 69782, 95780, 84406, 67558, 34990, 81028, 31317, 91304, 96875, 85670, 93294, 74240, 70914, 34253, 48942, 74072, 98888, 42517, 38145, 99626, 88442, 62245, 87232, 90932, 70663, 65352, 99215, 57419, 99733, 97138, 42356, 65182, 34567, 77992, 23425, 82666]),
  (2719387, [80304, 57303, 81346, 78491, 70639, 62450, 75471, 71824, 80566, 73247, 89457, 57469, 78311, 83159, 48601, 73825, 82500, 48239, 42667, 37948, 36997, 79343, 36110, 64646, 31003, 54707, 27838, 111398, 41225, 119117, 99827, 51217, 109634, 41969, 78258, 69889, 64316, 80671, 115040, 32365]),
  (2880197, [55234, 81439, 14215, 75420, 123490, 105183, 57369, 85141, 77821, 64858, 111941, 48669, 28260, 67016, 90832, 111684, 74257, 66007, 78111, 64100, 84305, 61360, 83143, 59993, 74184, 64506, 48281, 88291, 67091, 61281, 28743, 118547, 102470, 81077, 70833, 70562, 47259, 68487, 46147, 72590])
]
private def row10 : MatrixRow := [
  (2964002, [76979, 83855, 83756, 88657, 59651, 66127, 56964, 45285, 78408, 69718, 73205, 73273, 72214, 88558, 79607, 77150, 71506, 77470, 76861, 68152, 77722, 68508, 70284, 84486, 87763, 73921, 76448, 67504, 54743, 76233, 73720, 94901, 69505, 63778, 68809, 61383, 83227, 77050, 83384, 83237]),
  (2883250, [109478, 69063, 59410, 90697, 74882, 90743, 79241, 53573, 101869, 92624, 68238, 130702, 78961, 70558, 59082, 73374, 80694, 88533, 85462, 35860, 103789, 78166, 89344, 41651, 82471, 51966, 59523, 38831, 60566, 53358, 66224, 20816, 74470, 105281, 52311, 56603, 66398, 83157, 60244, 45037]),
  (2796083, [52633, 48951, 73568, 36336, 91631, 100689, 69175, 44013, 30151, 50193, 39015, 105942, 76131, 80886, 89473, 71036, 57763, 41393, 41643, 71244, 87654, 38843, 47756, 101686, 84287, 90792, 98334, 76426, 77217, 89848, 96393, 48540, 87567, 86472, 66848, 73767, 56910, 83679, 41958, 89240]),
  (2855035, [74533, 91250, 91804, 47301, 76571, 59312, 69043, 86526, 96305, 92849, 122290, 73864, 95701, 30962, 83219, 11840, 50642, 53885, 34986, 88182, 103281, 53671, 66269, 81882, 41914, 52693, 46967, 26610, 102734, 60435, 58435, 105705, 89771, 50908, 96589, 58949, 95813, 92253, 62560, 76531]),
  (2777286, [86776, 83321, 85619, 97485, 78329, 21182, 93062, 95333, 84024, 44628, 60919, 45801, 46743, 66347, 80664, 88933, 42525, 64524, 100572, 90497, 26418, 56826, 73502, 81814, 73492, 39779, 99714, 88709, 60080, 52997, 50622, 21481, 79182, 79211, 104328, 48590, 110981, 63679, 25761, 82836])
]
private def row11 : MatrixRow := [
  (2926119, [70961, 70469, 91237, 73549, 57821, 74677, 50534, 65926, 81482, 63143, 84552, 88498, 67912, 85414, 77720, 81283, 59084, 77936, 82656, 63309, 75033, 55865, 71588, 75578, 80179, 78066, 68819, 88020, 55904, 73281, 80772, 77628, 74908, 60184, 84300, 68870, 72744, 58708, 81074, 76435]),
  (2893039, [112912, 59735, 42587, 78684, 80695, 78974, 79073, 83891, 85737, 83723, 70173, 137255, 59876, 71710, 80459, 67057, 54939, 84530, 66342, 50641, 88100, 90535, 88815, 58545, 104203, 59513, 38926, 38773, 48252, 59905, 58706, 28449, 57193, 92392, 52228, 84808, 95857, 87833, 77206, 53807]),
  (3216028, [89821, 59938, 116599, 65850, 33065, 52549, 115841, 51368, 40984, 100720, 96771, 68128, 97903, 63070, 70806, 135715, 97737, 60166, 62570, 84932, 97903, 112179, 84134, 44149, 109819, 109551, 57413, 77782, 98813, 69297, 46800, 78325, 107300, 73000, 97870, 84458, 91056, 62837, 67557, 81252]),
  (2850685, [93462, 106404, 56134, 72694, 62721, 67025, 52441, 71879, 74355, 82433, 93983, 41715, 48222, 83897, 97057, 77911, 97844, 62240, 18789, 93743, 73316, 74643, 100940, 46840, 62842, 75273, 110145, 41487, 75828, 97627, 92973, 26372, 41958, 37238, 69264, 105913, 51399, 29204, 85166, 97308])
]
private def row12 : MatrixRow := [
  (3001635, [67999, 80787, 89843, 71747, 58654, 75768, 62243, 64942, 94078, 74125, 86810, 86001, 72975, 71923, 77125, 75579, 68159, 73364, 76472, 77457, 72187, 71518, 63338, 81249, 101063, 81242, 69515, 81954, 53709, 69895, 77641, 89127, 65255, 68532, 85134, 60451, 65228, 73577, 83549, 81420]),
  (3012924, [77283, 83387, 89237, 74559, 55947, 100901, 74868, 89656, 94506, 104078, 68450, 93849, 73127, 107435, 60564, 93235, 96373, 66872, 90112, 72067, 32000, 55008, 68048, 103317, 53000, 86365, 120460, 53674, 105683, 101839, 17139, 102209, 45725, 67918, 46786, 79725, 78500, 40710, 66185, 22127]),
  (3086693, [88809, 56814, 57665, 79485, 96076, 47787, 66332, 31675, 81589, 90400, 68882, 62418, 107125, 61932, 81804, 84981, 48765, 46237, 86799, 113496, 85997, 78987, 126695, 133032, 46747, 63491, 56252, 95284, 75754, 71636, 92580, 87326, 38790, 85697, 76895, 111652, 66822, 90815, 97110, 46060])
]
private def row13 : MatrixRow := [
  (3061281, [77338, 78707, 83986, 73098, 91430, 76276, 66837, 98337, 72039, 74369, 52771, 74376, 67847, 63235, 77175, 79313, 72161, 86763, 73654, 71668, 77550, 88317, 68843, 85944, 74506, 99639, 83853, 68124, 72752, 68649, 85138, 77385, 85969, 63603, 79695, 64844, 65257, 84575, 83410, 71848]),
  (3183570, [59108, 94636, 69691, 81870, 70043, 78091, 98124, 79788, 45577, 92929, 84201, 48144, 122862, 67065, 112150, 61694, 91656, 126721, 96304, 23098, 52550, 64583, 74023, 48267, 57466, 59751, 93616, 83464, 77303, 98442, 79846, 92179, 37793, 107963, 98204, 75687, 82681, 102802, 91441, 101757])
]
private def row14 : MatrixRow := [
  (2929168, [49018, 76103, 79978, 70494, 73939, 72512, 50451, 86322, 76297, 65543, 58257, 81945, 87819, 87794, 71376, 75591, 84570, 72138, 71988, 84639, 66916, 94477, 70728, 71100, 78550, 69568, 64741, 70708, 71397, 69543, 69284, 73540, 67790, 60933, 92004, 70129, 60695, 86542, 69793, 73956])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73719 (40 * (73719 * 73719)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73719 (40 * (73719 * 73719)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73719 (40 * (73719 * 73719)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x010fcff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x010fcff : Nat).testBit i.val = true ↔ i.val ∈ points) i

private lemma combine (B A X : Nat → ℝ) (V : ℝ) (V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 : ℝ)
    (hX : ∀ k, 0 ≤ X k) (hV : V = V2 + V3 + V4 + V5 + V6 + V7 + V8 + V9 + V10 + V11)
    (h2 : V2 ≤ 20000 * (2 * A 2 ^ 2 + X 2) + 5000 * B 2)
    (h3 : V3 ≤ 20000 * (2 * A 3 ^ 2 + X 3) + 5000 * B 3)
    (h4 : V4 ≤ 20000 * (2 * A 4 ^ 2 + X 4) + 5000 * B 4)
    (h5 : V5 ≤ 20000 * (2 * A 5 ^ 2 + X 5) + 5000 * B 5)
    (h6 : V6 ≤ 20000 * (2 * A 6 ^ 2 + X 6) + 5000 * B 6)
    (h7 : V7 ≤ 20000 * (2 * A 7 ^ 2 + X 7) + 5000 * B 7)
    (h8 : V8 ≤ 20000 * (2 * A 8 ^ 2 + X 8) + 5000 * B 8)
    (h9 : V9 ≤ 20000 * (2 * A 9 ^ 2 + X 9) + 5000 * B 9)
    (h10 : V10 ≤ 20000 * (2 * A 10 ^ 2 + X 10) + 5000 * B 10)
    (h11 : V11 ≤ 20000 * (2 * A 11 ^ 2 + X 11) + 5000 * B 11) :
    ∑ k ∈ Finset.range 12, ((getDNat bK k : ℝ) * B k + (getDNat wK k : ℝ) * A k ^ 2) + V ≤
      ∑ k ∈ Finset.range 12, 20000 * (B k + 2 * A k ^ 2 + X k) := by
  have b0 : getDNat bK 0 = 20000 := by decide
  have c0 : getDNat wK 0 = 40000 := by decide
  have b1 : getDNat bK 1 = 20000 := by decide
  have c1 : getDNat wK 1 = 40000 := by decide
  have b2 : getDNat bK 2 = 15000 := by decide
  have c2 : getDNat wK 2 = 0 := by decide
  have b3 : getDNat bK 3 = 15000 := by decide
  have c3 : getDNat wK 3 = 0 := by decide
  have b4 : getDNat bK 4 = 15000 := by decide
  have c4 : getDNat wK 4 = 0 := by decide
  have b5 : getDNat bK 5 = 15000 := by decide
  have c5 : getDNat wK 5 = 0 := by decide
  have b6 : getDNat bK 6 = 15000 := by decide
  have c6 : getDNat wK 6 = 0 := by decide
  have b7 : getDNat bK 7 = 15000 := by decide
  have c7 : getDNat wK 7 = 0 := by decide
  have b8 : getDNat bK 8 = 15000 := by decide
  have c8 : getDNat wK 8 = 0 := by decide
  have b9 : getDNat bK 9 = 15000 := by decide
  have c9 : getDNat wK 9 = 0 := by decide
  have b10 : getDNat bK 10 = 15000 := by decide
  have c10 : getDNat wK 10 = 0 := by decide
  have b11 : getDNat bK 11 = 15000 := by decide
  have c11 : getDNat wK 11 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, c0, b1, c1, b2, c2, b3, c3, b4, c4, b5, c5, b6, c6, b7, c7, b8, c8, b9, c9, b10, c10, b11, c11]
  push_cast
  linarith [hX 0, hX 1]

theorem bound (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hmask : ∀ x : F2, !(0x010fcff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x010fcff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x010fcff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x010fcff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 73719 40 certificate certificateShape
    certificateSlice0 certificateSlice1 certificateSlice2 ψ hψ hsupport ?_
  have hmem : ∀ e ∈ hitList, (e.1, e.2.1, e.2.2.1, e.2.2.2.1) ∈ quadsSet15 := by
    intro e he
    simp only [hitList, List.mem_append] at he
    rcases he with ((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he
    · exact shiftHits_mem points E2 I2 5 w2 index2 e he
    · exact shiftHits_mem points E3 I3 6 w3 index3 e he
    · exact shiftHits_mem points E4 I4 7 w4 index4 e he
    · exact shiftHits_mem points E5 I5 8 w5 index5 e he
    · exact shiftHits_mem points E6 I6 9 w6 index6 e he
    · exact shiftHits_mem points E7 I7 10 w7 index7 e he
    · exact shiftHits_mem points E8 I8 11 w8 index8 e he
    · exact shiftHits_mem points E9 I9 12 w9 index9 e he
    · exact shiftHits_mem points E10 I10 13 w10 index10 e he
    · exact shiftHits_mem points E11 I11 14 w11 index11 e he
  have s2 := shiftHits_le points E2 I2 5 A2 B2 w2 _ hvalid (by decide) index2 lengths2 dominant2 ψ hsupport
  have s3 := shiftHits_le points E3 I3 6 A3 B3 w3 _ hvalid (by decide) index3 lengths3 dominant3 ψ hsupport
  have s4 := shiftHits_le points E4 I4 7 A4 B4 w4 _ hvalid (by decide) index4 lengths4 dominant4 ψ hsupport
  have s5 := shiftHits_le points E5 I5 8 A5 B5 w5 _ hvalid (by decide) index5 lengths5 dominant5 ψ hsupport
  have s6 := shiftHits_le points E6 I6 9 A6 B6 w6 _ hvalid (by decide) index6 lengths6 dominant6 ψ hsupport
  have s7 := shiftHits_le points E7 I7 10 A7 B7 w7 _ hvalid (by decide) index7 lengths7 dominant7 ψ hsupport
  have s8 := shiftHits_le points E8 I8 11 A8 B8 w8 _ hvalid (by decide) index8 lengths8 dominant8 ψ hsupport
  have s9 := shiftHits_le points E9 I9 12 A9 B9 w9 _ hvalid (by decide) index9 lengths9 dominant9 ψ hsupport
  have s10 := shiftHits_le points E10 I10 13 A10 B10 w10 _ hvalid (by decide) index10 lengths10 dominant10 ψ hsupport
  have s11 := shiftHits_le points E11 I11 14 A11 B11 w11 _ hvalid (by decide) index11 lengths11 dominant11 ψ hsupport
  refine combine (fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))))
    (fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k)))
    (fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) _ _ _ _ _ _ _ _ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  rw [hits, sum_buckets (fun i => ‖ψ (f2OfNat (getDNat points i))‖ ^ 2) hitList hmem, hitList]
  simp only [List.map_append, List.sum_append]

end Mask10FCFF

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask10BBFF.bound ψ hψ hmask
  · exact PuritySupport15.Mask10FCFF.bound ψ hψ hmask
