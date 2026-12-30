import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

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

namespace Mask10FDDF

private def points : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 3, 6, 7, 8, 10, 15, 20]
private def I2 : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (5, 9), (6, 10), (7, 11), (8, 13), (13, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-728, -659], [3466, 923], [-1606, 7447], [],
  [-258, -3637], [2927, 11896, 9036], [-3235, 2818], [-8196, 5792],
  [-12468, -11920], [], [-704, 3315], [522, -16],
  [-477, -3831], [-53, 227, 243], [548, 3945, -4828, -1329], [-92, 1897],
  [1700, -1029], [-2358, 227], [], [],
  [-1972, -2923], [3012, 12096, 9199], [594, 4537, -5442, -1458], [],
  [-1527, 1891], [-2988, -238], [-2654, 577], [],
  [], [], [-55, -318], [-384, 466],
  [1893, 5447], [-7654, 5764], [-10990, -10549], [-1343, -2007],
  [], [], [], [],
  [1437, 3789], [164, 429], [1901, -1147], [-2040, 177],
  [1127, 987], [], [], [],
  [], [], [-2228, 2053], [-3301, -269],
  [-2592, 582], [117, 21], [], [],
  [], [], [], [],
  [], [-542, 19], [1180, 8992, -10611, -2823], [],
  [], [], [], [],
  [], [], [-268, -2047, 2530, 683], [94, 192],
  [], [], [], [],
  [], [], [], [],
  []]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [-11124, 11244],
  [-16260, 12028, -15551], [-14033, -18859, -9136, -6235], [], [],
  [], [], [], [],
  [-27201, -1759, 6041, -7098], [-16163, -15396, -18275], [11483, -15226], [-14686, -21964, -12205, -6791],
  [], [], [], [],
  [], [-20386, 13543, -13018, -2342], [-24664, 922, 5903], [3239, 7787, -6970, 23089, 23251],
  [20268, 22169, 2145], [-30309, 1204, 7256], [], [],
  [], [], [], [-13509, 13549],
  [-20478, 14761, -18709], [1911, 5736, -5584, 16975, 17727], [18316, 19854, 1104], [-17531, -18394, -5306, -8127],
  [], [], [], [],
  [-26842, -1918, 6072, -6901], [-17349, -16551, -19553], [-17415, 13116, -17109], [2632, 6375, -5782, 19005, 19145],
  [12041, -15992], [-18708, -19263, -5272, -8167], [], [],
  [], [-19325, 13215, -12470, -2444], [-5501, 25318], [-20901, 14802, -13489, -2986],
  [-25938, -1349, 5495, -7047], [17964, 19548, 1455], [-27420, 1063, 6534], [-14245, -13567, -16127],
  [], [], [], [],
  [], [], [-4426, 19741], [-21326, 15032, -13732, -3039],
  [-26952, -937, 5291, -7694], [3401, 6568, -4829, 19125, 19025], [], [],
  [], [], [], [],
  [], [], [], [1842, 6473, -7217, 19802, 20245],
  []]
private def w2 : List Nat := [44951, 85609, 98912, 60328, 69971, 60548, 85516, 102454, 72577, 0, 44424, 75327, 73911, 86484, 79547, 77477, 78309, 78106, 0, 0, 44378, 59361, 80819, 79563, 81980, 80852, 87429, 0, 0, 0, 44993, 82986, 98300, 80061, 87931, 101404, 0, 0, 0, 0, 44178, 79212, 79969, 75861, 79454, 0, 0, 0, 0, 0, 44540, 87097, 78921, 84519, 0, 0, 0, 0, 0, 0, 45000, 79697, 109857, 0, 0, 0, 0, 0, 0, 0, 44443, 75029, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 6, 7, 8, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (5, 10), (6, 11), (7, 12), (12, 13), (14, 1)]
private def A3 : List (List Int) := [
  [], [-2120, 50], [-7285, 16051, 4474], [],
  [73, -80], [-22923, -9854, -1133], [-8555, -15263, -21182], [],
  [], [-2128, 2926, 1212], [898, 979], [-486, 316],
  [-8081, -3516, -579], [22182, -842, -2469], [-246, 491], [],
  [], [], [], [-22133, -9494, -1144],
  [14437, -404, -1382], [], [669, -2288], [],
  [], [], [], [],
  [], [-8737, -15160, -21251], [17263, -1755], [-1391, 23],
  [], [], [], [],
  [-312, -805, -835], [-447, 876], [], [-5977, 9683, 2912],
  [], [], [], [],
  [], [1482, -1678], [], [669, 704],
  [], [], [], [],
  [], [], [], [23059, -894, -2566],
  [], [], [], [],
  [], [], [], [6008, -497]]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [11460, -3015, 25357],
  [-20189, -504, -21026, -2467], [], [], [],
  [], [], [], [-24399, 14937, 480, -7696, -4276],
  [-10055, -12913], [-16399, -1264, -18792, -2137], [], [],
  [], [], [], [-451, -8359, 20331, -20750],
  [-23118, 13676, 280, -6708, -3907], [11186, -2900, 24581], [], [],
  [], [], [], [4099, 28942],
  [-1043, -6626, 16835, -16510], [-19422, 16369, -1167, -3653, -2218], [9222, -2651, 21043], [-24632, -345, -18665, -1807],
  [], [], [], [13707, -11405],
  [-328, -1059], [39, -7569, 17749, -18396], [-22497, 11267, 889, -7371, -4335], [-9651, -12387],
  [-18297, 318, -16788, -1877], [], [], [4722, 12147],
  [], [5141, 12802], [13471, -11623], [-497, -1617],
  [-1150, -8559, 21420, -21129], [-24226, 15893, 188, -7245, -4043], [], [],
  [], [], [], [],
  [], [], [3452, 23539], []]
private def w3 : List Nat := [45000, 76973, 90069, 80909, 89948, 88744, 82258, 80830, 0, 44271, 88500, 83094, 82858, 59520, 110467, 75191, 0, 0, 45000, 90933, 82730, 84651, 103887, 74300, 0, 0, 0, 45000, 72074, 69782, 104802, 77180, 0, 0, 0, 0, 44927, 88937, 71008, 97202, 0, 0, 0, 0, 0, 44749, 74582, 111460, 0, 0, 0, 0, 0, 0, 45000, 64743, 0, 0, 0, 0, 0, 0, 0, 43182]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 4, 6, 7, 8, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 6), (1, 7), (4, 5), (5, 11), (6, 12), (7, 8), (11, 13), (14, 2)]
private def A4 : List (List Int) := [
  [-19, -659], [-1299, -3266], [], [3238, 5513],
  [-3913, -5922, -4763], [2603, 18270, -10525], [-4467, 4586], [],
  [], [-12, 12], [214, -2326], [-8529, -12419, -10104],
  [1481, 10430, -6006], [], [-79, 145, 220], [-2664, 1203],
  [], [], [-1785, 1867], [],
  [3397, 5262], [-11224, -16349, -13336], [1585, 8152], [],
  [], [], [], [-80, 814],
  [-10289, 11278], [-3460, -3884, 136], [], [-8792, -20813],
  [], [], [], [],
  [531, 325, -108], [], [-1789, -831], [644, -672],
  [], [], [], [],
  [], [], [], [-1931, 2239],
  [], [], [], [],
  [], [], [-134, 477], [1946, 13750, -7919],
  [], [], [], [],
  [], [], [], [69, 49]]
private def B4 : List (List Int) := [
  [], [], [-2975, 32226, 7871, 7575], [],
  [], [], [], [13142, 13289, 20175],
  [-1597, 22125, 6236, 4178], [], [5615, 16529], [],
  [], [], [], [-2168, -2251, -25681, 10419],
  [], [], [], [],
  [], [], [], [31888, 7788],
  [-2242, -2533, -26712, 10872], [12405, 12495, 18919], [-1585, 9863, -25307, 4782], [],
  [], [], [], [],
  [-1214, 8948, -21928, 4324], [-2785, -2710, -26207, 11024], [-14977, -16179], [-2099, 24826, 5718, 5668],
  [], [], [], [-17072, -4244, 17880],
  [-10692, -11587], [-1276, 9657, -23489, 4698], [23423, 5837], [7931, 24672],
  [-1790, 28772, 8366, 6567], [], [], [-10300, -16573],
  [-9373, -15175], [-17093, -4228, 17815], [], [-1487, 10605, -26149, 5188],
  [-2181, -2218, -25685, 10414], [15825, 16037, 24349], [], [],
  [], [], [], [],
  [], [], [-21758, -5337, 22711], []]
private def w4 : List Nat := [44977, 91961, 61665, 75796, 87291, 85002, 102042, 82182, 0, 44999, 104489, 70148, 71474, 86565, 88624, 80680, 0, 0, 44666, 81844, 93733, 62306, 116550, 66125, 0, 0, 0, 44965, 74067, 85064, 78731, 94475, 0, 0, 0, 0, 44979, 72792, 80912, 88498, 0, 0, 0, 0, 0, 45000, 64975, 100525, 0, 0, 0, 0, 0, 0, 44987, 56336, 0, 0, 0, 0, 0, 0, 0, 44999]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 4 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 3, 4, 6, 7, 8, 12, 20]
private def I5 : List (Nat × Nat) := [(0, 7), (3, 5), (4, 6), (5, 12), (6, 8), (7, 9), (10, 13), (14, 3)]
private def A5 : List (List Int) := [
  [], [1239, 3658, -3650], [], [17228, 15749, 6161],
  [-8607, -16489, 3236], [], [-1161, 950], [],
  [], [834, 723], [-8307, -12342], [],
  [190, -11712], [13987, 13016, 5085], [9868, -13903], [],
  [], [], [209, -401, 443], [-78, -9678],
  [6762, 6170, 2424], [-5916, -11274, 2204], [-3005, 671], [-2507, -2370],
  [], [], [], [-436, 468],
  [], [47, 3129], [], [3234, 3542],
  [], [], [], [],
  [535, -123], [1179, -1682], [], [-1994, -2860],
  [], [], [], [],
  [], [54, 35], [2178, -3600], [-1013, -941, 971],
  [], [], [], [],
  [], [], [-298, -285], [-7122, -13497, 2605],
  [], [], [], [],
  [], [], [], [550, -321]]
private def B5 : List (List Int) := [
  [], [-25103, -9502], [24228, -21582, 2492, 3878], [],
  [], [], [], [-7146, 5240, -29935],
  [], [], [], [],
  [], [], [], [-15688, 6213, 14087, -20003],
  [], [16425, -18174, -3263, 5357], [], [],
  [], [], [], [-13589, 4972, -1322, 24510],
  [-11241, -21334], [-14456, 5638, 12569, -17791], [19616, 960], [],
  [], [], [], [],
  [13144, 643], [-14262, 5111, -1450, 25719], [-12128, 4846, 11058, -16022], [24190, -23379, -1041, 6421],
  [], [], [], [2667, 20884],
  [-13228, 5239, 11827, -16349], [-6401, 4730, -26858], [-13357, 4469, -1529, 24221], [-16062, -6234],
  [17668, -15516, 2690, 2032], [], [], [-9177, -21932, 4614],
  [3089, 24199], [], [-9197, -21951, 4630], [-15214, -29437],
  [-5786, 4238, -24405], [-13627, 5219, -1173, 24483], [], [],
  [], [], [], [],
  [], [], [-12638, -29716, 6487], []]
private def w5 : List Nat := [45000, 82564, 66298, 61785, 93518, 89520, 90129, 71268, 0, 44938, 76962, 84236, 68483, 61219, 105465, 75836, 0, 0, 44979, 96030, 88038, 72282, 90132, 78810, 0, 0, 0, 44978, 61297, 104666, 65099, 118849, 0, 0, 0, 0, 44983, 91574, 87647, 97229, 0, 0, 0, 0, 0, 44999, 78428, 90530, 0, 0, 0, 0, 0, 0, 44990, 53773, 0, 0, 0, 0, 0, 0, 0, 44979]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 4 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [2, 3, 4, 6, 7, 8, 11, 20]
private def I6 : List (Nat × Nat) := [(2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (9, 13), (14, 4)]
private def A6 : List (List Int) := [
  [], [], [16435, -18699, 14264], [],
  [736, -4500], [-1936, -18770, 19673], [4575, 3561], [1699, -13097],
  [], [1884, -1899, 1488], [4135, 5732], [17, 67],
  [-682, -7824, 8022], [17040, -7585, -1468], [6115, 1356, -10453], [],
  [], [], [-467, -504], [-1875, -17326, 18188],
  [21050, -9083, -1537], [], [556, 1155], [],
  [], [], [], [],
  [6865, 5343], [11793, 2013, -19557], [], [15415, -17075, 13238],
  [], [], [], [],
  [3089, 594, -5141], [-178, -98], [], [637, 978],
  [], [], [], [],
  [], [], [], [-936, 269],
  [], [], [], [],
  [], [], [522, -3996], [24215, -10475, -1788],
  [], [], [], [],
  [], [], [], []]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [289, -2555],
  [4087, -12661, 27558, 116], [], [], [],
  [], [], [], [-12052, 21732, -3251, 18174],
  [12678, -3523], [3355, -9289, 21082, 137], [], [],
  [], [], [], [24701, -12229, 1180, -12266, 331],
  [22446, -10783, 1230, -11773, 394], [-8403, 16441, -2633, 13850], [290, -2407], [],
  [], [], [], [],
  [-12002, -20186, -14714], [20982, -9529, 5238, -9422, -862], [-10483, 18952, -2848, 15848], [2444, -14250, 26105, -2113],
  [], [], [], [-2613, -10591],
  [], [-9848, -16254, -12011], [21389, -10494, 665, -11586, 410], [13394, -3662],
  [1441, -11251, 18970, -1308], [], [], [568, 12396],
  [-10543, -27968], [521, 12371], [-2499, -10203], [-11746, -19597, -14358],
  [23678, -11569, 864, -12251, 507], [-11648, 21620, -3519, 18158], [], [],
  [], [], [], [],
  [], [], [-9041, -23293], []]
private def w6 : List Nat := [45000, 73176, 70180, 81981, 80558, 82844, 73650, 110948, 0, 44530, 90401, 93015, 81295, 77224, 104908, 72080, 0, 0, 44976, 87978, 57183, 84877, 114400, 74417, 0, 0, 0, 45000, 71466, 84078, 83591, 84777, 0, 0, 0, 0, 43183, 95486, 77721, 113981, 0, 0, 0, 0, 0, 45000, 72740, 112253, 0, 0, 0, 0, 0, 0, 44187, 53818, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 4, 10, 15]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (8, 14), (13, 0)]
private def A7 : List (List Int) := [
  [-10869, -1801, -1671, 3288], [4217, -600, 860], [-5489, -3180, -5498], [700, 3635, -4518],
  [765, -487, 421], [], [], [],
  [-682, -309, -752], [-59, -334, 508], [2559, -1962, 1188], [-9238, -1469, -1191, 2774],
  [], [], [], [],
  [1639, -1065, 846], [-6330, -632, -326, 1929], [7830, -848, 2284], [],
  [], [], [], [],
  [-646, 54, -380], [-2658, -1536, -2639], [], [],
  [], [], [], [],
  [257, 1351, -1736], [], [], [],
  [], [], [], [],
  [], [-33242, -4610, -3645, 10066], [], [],
  [], [], [], [],
  []]
private def B7 : List (List Int) := [
  [], [], [], [-13025, -17369, -11699, 12225, -12243],
  [20747, 13575, 44, -13978, -444], [], [1354, 19058], [22916, 9968, 10792, -5686, 11018],
  [], [], [], [-6242, -13903, -11429, 12721, -17563],
  [], [14697, -25654], [1700, -9726, -10858, 13248, -23474], [21654, 11517, 5824, -9423, 5779],
  [], [], [], [],
  [-7598, 28421], [], [-6977, -13916, -10927, 11990, -16017], [23098, 11766, 5844, -9578, 5668],
  [], [], [], [4772, -21459],
  [], [], [-5947, -13381, -10883, 12491, -16792], [22018, 12712, 3524, -11373, 3229],
  [], [], [17864, 7997], [1251, 20437],
  [19254, 8616], [5172, -23069], [-7430, 27793], [14211, -24642],
  [], [], [], [],
  [], [], [], [],
  []]
private def w7 : List Nat := [38248, 74320, 69378, 72916, 79433, 99038, 101747, 0, 44942, 82097, 81307, 73508, 97752, 76293, 0, 0, 44772, 76284, 78094, 92053, 76725, 0, 0, 0, 44971, 79249, 78617, 95836, 0, 0, 0, 0, 44754, 79540, 100846, 0, 0, 0, 0, 0, 45000, 57953, 0, 0, 0, 0, 0, 0, 45000]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 3, 4, 14, 15, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 12), (4, 8), (12, 14), (13, 1), (14, 5)]
private def A8 : List (List Int) := [
  [-4190, -2218, -2956], [1811, -3834, -1430], [1638, 220, 3059], [-9133, -5740, -901],
  [-302, 2592, -19958, -4098], [], [1605, 5404], [],
  [], [378, 158, 370], [-8669, -4956, -755], [-900, 2832, -18004, -4066],
  [-6243, -3036, -4584], [-19088, -14119], [], [],
  [], [], [-873, 805, -1001, -717], [-7974, -4421, -5498],
  [1750, -3186, -1349], [], [], [],
  [], [], [], [1367, -1772, -950],
  [1644, -31, 3452], [], [], [12937, 9758],
  [], [], [], [],
  [-2411, -1581, -252], [], [], [],
  [], [], [], [],
  [], [528, 435], [-1064, 3927, -26107, -5720], [],
  [], [], [], [],
  [], [], [], [-19598, -14432],
  [], [], [], [],
  [], [], [], [463, 1492]]
private def B8 : List (List Int) := [
  [], [], [], [-14408, 5627, -19120, 2243, 9561],
  [-14332, -2200, -18374, 10957, -14770], [], [16573, -2956], [-10936, -29125],
  [-2505, 3026, -19813, 10270, -16772], [], [], [],
  [-18266, 7912, -14916, 3399, 9979], [], [-3631, 23848, 13171], [-7492, 15197],
  [-15129, 6737, -20806, 4134, 8110], [-8691, 88, -19528, 11365, -16250], [], [],
  [], [], [4422, -23720], [],
  [], [-17670, 7600, -20335, 3955, 9867], [-17983, -3799, -16287, 9756, -11761], [],
  [], [], [-18835, -2544], [],
  [], [], [-18880, 7503, -15901, 1691, 12418], [-20888, -6095, -12201, 8411, -9449],
  [], [], [-14751, 23785], [],
  [-14529, 23377], [-18398, -2809], [6179, -31128], [-3626, 23267, 13131],
  [16074, -2804], [], [], [],
  [], [], [], [],
  [], [-5705, 11527], [], [],
  [], [], [], [],
  [], [-3895, 25327, 14128], [-8977, -23794], []]
private def w8 : List Nat := [43437, 79260, 79893, 79077, 54599, 82121, 104239, 71606, 0, 44984, 72479, 57698, 80045, 74495, 82230, 105646, 0, 0, 44852, 72501, 78114, 69643, 90890, 120000, 0, 0, 0, 44703, 80150, 83653, 101938, 106870, 0, 0, 0, 0, 44581, 106688, 80834, 120000, 0, 0, 0, 0, 0, 44976, 75184, 77188, 0, 0, 0, 0, 0, 0, 45000, 58044, 0, 0, 0, 0, 0, 0, 0, 44876]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 2, 3, 4, 8, 13, 15, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 12), (3, 8), (4, 9), (7, 13), (11, 14), (13, 2), (14, 6)]
private def A9 : List (List Int) := [
  [412, 492, 143], [-7022, 2109, -4863], [6658, 5748, 6425], [2652, 301, 6337, 4306, -1666],
  [4474, 9156, 4246], [-3091, 4008], [], [1725, -923],
  [], [], [533, 390, 448], [11898, 3955, 18152, 12481, -1827],
  [5171, 8949, 4168], [-3981, -3830, -1162], [], [],
  [532, 33], [544, -232], [], [],
  [767, 1444, 559], [-7767, -7292, -2293], [-5621, 1774, -3807], [583, 1874],
  [-2468, 1312], [], [], [],
  [], [], [848, -240, 831], [8366, 6707, 8335],
  [], [1200, 679], [], [-136, -3624],
  [], [], [], [],
  [2348, 878, 4143, 2461, -590], [], [], [],
  [], [], [], [],
  [], [], [-821, -423], [-789, -108],
  [-16, -2622], [7454, 2385, 12774, 8146, -1890], [], [],
  [], [], [], [],
  [806, -623], [7841, 2832, 14900, 8844, -2416], [-2933, 3732], [],
  [], [], [], [],
  [], [], [665, 1320], [-3343, 1793],
  [], [], [], [],
  [], [], [], [],
  [-99, 64]]
private def B9 : List (List Int) := [
  [], [], [], [4800, -24279, 2248, -6137, 13213],
  [4880, 11734, -19917, 2518, 16280], [], [], [16710, 6524],
  [-11370, -17257, -6089, -24798], [3107, 10273, -20063, 3164, 15997], [], [],
  [], [6754, -22889, 7412, -7315, 9326], [], [],
  [-3504, 9929], [-10732, 17316], [2865, -23178, -3297, -4709, 15830], [9363, 14715, -18083, 590, 15404],
  [], [], [], [],
  [], [-15376, -21133, -3723, -16614], [6495, 19675, -16204], [],
  [6060, -24104, 6424, -6917, 10544], [14099, 16972, -11543, -2449, 12448], [], [],
  [], [], [-13782, 12586, 28517], [-17908, -193],
  [], [], [2338, -21842, -3317, -4177, 14997], [13332, 16975, -13798, -1695, 13568],
  [], [], [], [-3475, 25252],
  [-14907, -22688], [-21390, -418], [7080, 21066, -17577], [-10867, 17498],
  [-11514, -17233, -6176, -24652], [-14113, -21859], [], [],
  [], [-9404, 8554, 19441], [-13461, 12295, 27859], [-14671, -20644, -3854, -16198],
  [-5339, 14726], [15945, 6234], [-3456, 27015], [-8634, -12744, -4575, -18416],
  [], [], [], [],
  [], [], [], [],
  [-12462, -18246, -1987, -12791], [7250, 21740, -18021], [], [],
  [], [], [], [],
  [], [], [-12845, -17602, -3881, -14361], [-8513, -12749, -4340, -18429],
  []]
private def w9 : List Nat := [44976, 76946, 72613, 75076, 72426, 95832, 64575, 103719, 66045, 0, 44967, 44263, 72888, 80158, 79857, 74067, 114441, 99230, 0, 0, 44849, 75009, 80741, 98592, 107339, 71354, 85406, 0, 0, 0, 44924, 68615, 66229, 105249, 61921, 103305, 0, 0, 0, 0, 43505, 86150, 82912, 87513, 83151, 0, 0, 0, 0, 0, 44957, 90115, 86867, 78302, 0, 0, 0, 0, 0, 0, 44947, 58722, 84066, 0, 0, 0, 0, 0, 0, 0, 44889, 89605, 0, 0, 0, 0, 0, 0, 0, 0, 44999]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 2, 3, 4, 7, 12, 15, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 12), (2, 8), (3, 9), (4, 10), (6, 13), (10, 14), (13, 3), (14, 7)]
private def A10 : List (List Int) := [
  [-107, -565, 1864], [14171, -2271, -2975], [-690, -299, 8396, 729, 3254], [-11632, 1741, 3337],
  [-7357, 9186, 1686], [-3693, -13680], [], [-1469, -2017],
  [], [], [-658, -226, 6003, 130, 3017], [-12477, 1630, 3468],
  [-5272, 6349, 897], [-347, -1160, 10410], [], [],
  [], [], [], [],
  [-640, 846, 362], [-698, -2314, 11512], [10565, -560, -2158], [],
  [-1113, 3109], [], [12559, 5374], [],
  [], [], [4098, 302, -643], [-2333, -164, 16135, 460, 8592],
  [-1978, 11], [3755, 1267], [], [],
  [], [], [], [],
  [-3251, 668, 854], [], [], [-11207, 1683],
  [-1422, 4316], [], [], [],
  [], [], [331, 937], [-10658, 1600],
  [7466, 3191], [-1730, -421, 15558, 415, 7799], [], [],
  [], [], [], [],
  [-403, 1120], [-2057, -611, 15663, 376, 8093], [-1568, -5885], [],
  [], [], [], [],
  [], [], [-1973, -288], [7855, 2661],
  [], [], [], [],
  [], [], [], [],
  [575, 390]]
private def B10 : List (List Int) := [
  [], [], [], [20491, -13553, -3376, 7660, 11525],
  [9272, 1049, 20309, 7214, -15407], [], [], [17882, -10069],
  [10165, 28832, -6657, 7318], [9305, -2607, 20781, 7188, -14438], [], [],
  [], [15742, -17581, 695, 6260, 10407], [], [],
  [-27149, -3211], [-17722, -18226], [17750, -16781, -218, 7548, 11059], [7981, -10336, 17748, 10604, -13361],
  [], [], [], [],
  [], [-10450, -13417, -26143], [13337, 17864], [],
  [18668, -13220, -1937, 7745, 9816], [7114, -14940, 18122, 9563, -11728], [], [],
  [], [], [-17490, 4894, 10086, 22548], [-15595, 13241, -18910],
  [], [], [16307, -19531, 2401, 7786, 10080], [8024, -5833, 20132, 7982, -14502],
  [], [], [], [-18396, -6583],
  [-22279, 10897], [11352, 15219], [-18777, -19149], [10043, 28331, -6811, 7491],
  [-22297, 10925], [-13264, 11298, -16150], [], [],
  [], [-7503, -9651, -18749], [-10572, -13574, -26440], [-24710, -2855],
  [19389, -10900], [-15418, -5213], [-17921, 4845, 10262, 22798], [8246, 22217, -5479, 6395],
  [], [], [], [],
  [], [], [], [],
  [-14917, 3997, 8236, 19184], [-15710, 13350, -19199], [], [],
  [], [], [], [],
  [], [], [-14617, 4047, 8573, 18644], [7854, 22555, -4765, 5434],
  []]
private def w10 : List Nat := [44808, 69990, 77089, 72201, 73484, 91936, 70245, 98631, 68375, 0, 42716, 72657, 82386, 79262, 84037, 89063, 82631, 87687, 0, 0, 44936, 71519, 73401, 69699, 94717, 71366, 85819, 0, 0, 0, 44133, 64118, 88978, 105969, 73000, 81194, 0, 0, 0, 0, 44411, 91779, 71515, 94489, 88211, 0, 0, 0, 0, 0, 44950, 82565, 82985, 79638, 0, 0, 0, 0, 0, 0, 44928, 64538, 85588, 0, 0, 0, 0, 0, 0, 0, 44800, 85428, 0, 0, 0, 0, 0, 0, 0, 0, 44975]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 5 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 2, 3, 4, 6, 11, 15]
private def I11 : List (Nat × Nat) := [(0, 12), (1, 8), (2, 9), (3, 10), (4, 11), (5, 13), (9, 14), (13, 4)]
private def A11 : List (List Int) := [
  [117, -74, 133], [-844, 8987, -3079, -15297], [2656, -166, 1571], [-1030, 5714, -2421],
  [6988, -1814, 1607], [], [], [],
  [], [1434, -88, 1547], [-2177, 9349, -3942], [8915, -2284, 2241],
  [-3576, 1284, -42], [], [-5406, 4308], [],
  [], [], [2861, -198, 743], [-4536, 1419, -861],
  [-530, 9120, -2947, -15639], [], [], [-22409, 11743],
  [], [], [], [-171, 787, -283, -1238],
  [4875, -282, 4713], [], [], [],
  [], [], [], [],
  [-783, 2814, -774], [-682, -1127], [], [],
  [], [], [], [],
  [], [-5199, 4471], [-21493, 11148], [],
  [], [], [], [],
  [], [], [], [-696, 12587, -4162, -21722],
  [], [], [], [],
  [], [], [], [-63, -83]]
private def B11 : List (List Int) := [
  [], [], [], [5923, -18475, 18452, 2132, 10014],
  [-1077, 25090, 647, -5232, 9174], [], [], [12351, -14151],
  [-122, 25992, 253, -8726, 11167], [], [], [],
  [-2506, -22097, 15277, 9672, -1517], [], [], [-24242, -14046],
  [10124, -15434, 18145, -800, 12238], [2582, 21038, -1252, -12867, 12116], [], [],
  [], [], [], [5178, 17727],
  [], [2873, -20644, 17513, 7698, 3495], [454, 24700, -4737, -10997, 8596], [],
  [], [], [], [4040, 30444],
  [], [], [4931, -21045, 18665, 4093, 5584], [-477, 24918, 5045, -6316, 12996],
  [], [], [], [-4052, 18223, -19230],
  [], [21250, -21021], [-2976, 14113], [],
  [], [], [], [],
  [-23601, -13582], [13257, -15162], [-4476, 19118, -19992], [3128, 24612],
  [5739, 19867], [18080, -17527], [], [],
  [], [], [], [],
  [], [-4994, 20367, -21242], [-2180, 10243], []]
private def w11 : List Nat := [44996, 59925, 78502, 76935, 80132, 120000, 82926, 102360, 0, 44775, 76456, 74882, 78087, 75327, 97329, 80751, 0, 0, 44559, 77454, 59986, 109598, 80739, 70943, 0, 0, 0, 44885, 74925, 120000, 89223, 72842, 0, 0, 0, 0, 44543, 119913, 98618, 84085, 0, 0, 0, 0, 0, 42648, 58984, 75451, 0, 0, 0, 0, 0, 0, 45000, 82110, 0, 0, 0, 0, 0, 0, 0, 44999]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3841022, [94386, 89064, 95766, 108843, 113195, 106373, 84775, 95714, 103465, 98940, 100995, 89129, 100529, 118993, 104141, 90739, 113340, 83380, 99929, 86764, 94282, 86718, 91663, 98073, 102253, 96462, 80315, 99525, 101484, 85527, 89548, 92162, 94100, 100982, 89353, 75449, 78839, 93698, 109392, 102737]),
  (3848016, [127833, 116954, 94887, 66916, 85505, 40435, 71003, 132571, 102658, 81658, 104554, 106471, 76463, 104509, 124204, 125534, 113137, 93479, 66720, 95256, 118385, 78096, 118008, 81221, 80113, 66552, 90335, 70568, 95095, 129717, 102797, 96009, 109522, 87661, 79090, 78538, 118492, 87490, 95267, 134313]),
  (3851067, [123578, 106683, 77975, 95916, 65966, 90877, 84737, 85085, 106210, 93535, 60799, 45664, 111835, 79790, 127965, 106966, 88086, 83987, 112877, 133095, 68273, 146324, 92484, 78486, 111091, 82183, 99331, 140494, 88134, 68491, 107340, 109975, 105510, 105519, 92655, 109520, 99578, 62153, 103950, 97950]),
  (3702215, [88851, 104297, 77627, 113163, 59947, 91209, 88663, 93897, 107039, 73686, 59713, 43710, 99561, 96159, 107019, 115187, 80248, 97642, 88041, 137289, 58643, 137828, 106258, 82787, 85551, 87032, 92471, 103994, 66096, 57941, 103560, 100735, 120677, 113798, 117183, 97229, 100578, 56304, 92458, 98144]),
  (4077728, [138183, 107087, 107338, 68452, 77334, 68647, 68146, 112868, 82176, 77672, 108111, 98584, 107795, 130729, 96726, 132438, 104249, 108910, 95949, 106077, 131612, 99138, 125951, 81538, 93768, 61744, 97598, 68005, 112008, 124566, 124314, 125205, 124054, 81087, 98436, 65304, 99169, 111376, 113469, 141915]),
  (3967154, [85147, 101893, 114120, 69193, 107075, 108932, 102149, 39326, 90849, 135071, 95396, 121934, 62373, 116781, 77446, 101290, 115504, 46491, 129203, 115470, 94435, 118877, 107854, 90955, 101522, 66704, 92483, 93657, 116592, 102721, 77030, 94218, 153471, 95654, 126935, 114003, 111489, 125823, 80081, 67007]),
  (3725044, [47117, 71728, 73346, 107875, 82757, 91430, 78492, 89023, 87218, 67474, 71158, 87166, 142553, 96449, 83180, 67568, 112228, 119138, 88294, 123113, 91172, 93191, 101780, 114955, 110569, 76527, 113204, 82266, 121992, 132332, 61513, 87559, 73447, 59718, 81368, 129058, 104021, 125477, 79468, 98120]),
  (4212152, [94620, 115208, 71334, 92661, 94374, 137442, 117399, 59811, 122252, 91595, 97569, 119778, 61712, 87120, 117499, 147779, 108936, 122427, 118101, 97889, 90832, 98480, 107503, 125460, 132479, 122878, 132559, 99064, 99952, 118268, 67957, 108519, 78990, 122060, 79099, 96127, 96678, 100878, 122637, 136226]),
  (3898360, [95418, 141728, 93918, 89462, 109601, 121193, 122118, 117294, 98788, 125130, 103883, 106601, 114624, 70915, 90213, 76755, 114803, 133431, 107038, 91348, 91220, 112944, 105499, 94137, 83526, 100161, 118098, 85889, 116619, 90801, 127306, 86371, 97921, 81572, 72938, 57019, 68789, 67693, 36567, 79029]),
  (3848625, [90689, 103880, 78876, 85017, 132028, 78335, 87724, 54916, 93743, 79593, 96447, 101318, 111281, 103374, 96225, 106632, 93136, 125627, 86772, 61134, 124393, 96661, 75316, 68459, 32548, 111929, 110818, 113943, 105934, 94415, 119911, 74313, 94994, 120603, 108592, 131132, 108048, 93457, 129830, 66582]),
  (4034144, [104424, 124764, 125249, 102218, 114701, 113806, 130828, 85340, 64378, 89658, 96999, 131838, 103740, 125828, 135260, 65654, 65512, 82510, 58080, 90881, 107009, 116456, 84954, 135617, 100280, 103778, 85137, 84311, 75819, 70463, 107631, 131489, 91193, 78608, 98703, 130798, 105293, 88163, 100635, 126139]),
  (3979645, [68468, 114104, 79804, 93992, 66646, 118284, 85530, 145758, 92004, 126482, 157132, 100360, 98660, 78216, 87819, 97537, 94073, 80965, 135900, 107419, 105064, 113807, 62698, 93830, 83624, 102527, 58005, 77811, 97757, 114686, 102587, 132547, 49493, 111694, 101855, 122434, 110165, 100966, 116398, 92544]),
  (4348764, [110053, 98459, 99992, 96963, 113286, 122214, 125058, 158107, 95475, 111155, 72449, 91213, 126704, 130380, 107457, 89900, 111520, 90758, 122826, 100084, 133150, 91511, 125166, 82445, 109551, 135508, 107486, 131177, 79391, 103588, 86925, 63308, 96668, 116053, 128222, 103021, 146094, 132402, 93676, 109369]),
  (3801115, [95248, 122277, 84804, 91267, 89560, 122069, 134137, 105036, 64500, 117706, 87606, 130899, 118112, 68442, 98947, 86349, 101040, 129216, 115478, 88881, 87842, 87009, 131045, 89824, 68543, 101284, 114551, 84158, 127949, 80455, 125046, 86897, 98602, 78379, 102323, 34958, 59175, 70036, 41453, 80012]),
  (3889505, [142464, 72800, 148414, 113294, 72284, 82255, 62553, 142667, 117628, 109838, 104047, 110610, 81946, 78090, 56071, 107340, 79804, 96180, 70904, 50875, 56723, 113587, 80670, 111935, 112436, 127230, 126379, 111694, 99660, 101950, 77965, 82497, 93385, 101866, 123685, 111627, 63207, 107012, 84572, 101361])
]
private def row1 : MatrixRow := [
  (3912084, [98721, 95429, 85423, 101935, 106105, 102010, 89953, 104483, 107023, 101792, 107027, 90396, 92647, 126320, 87248, 84592, 93655, 97249, 101865, 90662, 94896, 88387, 102114, 110169, 105061, 94675, 92594, 115986, 112029, 87939, 90745, 85330, 104465, 94969, 88865, 80201, 96836, 87447, 117082, 97759]),
  (3905541, [118469, 118812, 105098, 75166, 91144, 54695, 74074, 129272, 106330, 57816, 89470, 97288, 89890, 89519, 94272, 126473, 122906, 102240, 86577, 93035, 108935, 78328, 141176, 100924, 70095, 65796, 84882, 77261, 90362, 122742, 102250, 112502, 109054, 83945, 97718, 74377, 102194, 94517, 108499, 157438]),
  (3835249, [94459, 68314, 84101, 85560, 63161, 92021, 80846, 89405, 83289, 102371, 71509, 64688, 110439, 84933, 126886, 127122, 72782, 91805, 99447, 122449, 75846, 157013, 100600, 86852, 116304, 76927, 101970, 122095, 97711, 49610, 119502, 106792, 135495, 101625, 115613, 93809, 111980, 60712, 90942, 98264]),
  (3823293, [92041, 87323, 91692, 124334, 74601, 100675, 69567, 82899, 91281, 96025, 68906, 47052, 118724, 92114, 140497, 123770, 95030, 55797, 111141, 128094, 66842, 116661, 96040, 97095, 100759, 88404, 89764, 106866, 83846, 62772, 131197, 100316, 126294, 128032, 100888, 99590, 96272, 54637, 83150, 102305]),
  (3978234, [123517, 111854, 173420, 145461, 72414, 86332, 85725, 99463, 95196, 104246, 104026, 78271, 92575, 91826, 105807, 134453, 122548, 109049, 93673, 55288, 103628, 113935, 59981, 111799, 111025, 107672, 96416, 123049, 107031, 101967, 76956, 68212, 93783, 92194, 70432, 114135, 56038, 117491, 88498, 78848]),
  (3986886, [119810, 116219, 110949, 89355, 98412, 102557, 103076, 34594, 110698, 125292, 94400, 127061, 86460, 119133, 70923, 80525, 112499, 67287, 115542, 113593, 64445, 112094, 94237, 77589, 104844, 63443, 79552, 83369, 111477, 131168, 81272, 110579, 136594, 106288, 122058, 91564, 105898, 140201, 84836, 86993]),
  (3571181, [40211, 85847, 73073, 94744, 85747, 73100, 84277, 89640, 75626, 55288, 83426, 95568, 139251, 97704, 66616, 89337, 97772, 108310, 91166, 115708, 81065, 85637, 87958, 97398, 128321, 88415, 114753, 74486, 95698, 97429, 80506, 73240, 82225, 67675, 63103, 124059, 84888, 129549, 77279, 95086]),
  (4180505, [122067, 91832, 89572, 92282, 150411, 112295, 122825, 148337, 72327, 87381, 76267, 84003, 115248, 125952, 100566, 96775, 105623, 106244, 111762, 107490, 111787, 123681, 115358, 86291, 101613, 110785, 95152, 119092, 52982, 108263, 88429, 74785, 75911, 125982, 128964, 93190, 124690, 141974, 83309, 99008]),
  (3998993, [98408, 135823, 87910, 101302, 98005, 122743, 106347, 126277, 91606, 126424, 69616, 125521, 104478, 83012, 110491, 77237, 95405, 132206, 134651, 72897, 98374, 109739, 103332, 97244, 80627, 95484, 126258, 88210, 137522, 82871, 130392, 120343, 92971, 72260, 75371, 71953, 81442, 93965, 50130, 90146]),
  (3885332, [102157, 86028, 105501, 64419, 112792, 111893, 91904, 75910, 108936, 94681, 75748, 104840, 121879, 108126, 96368, 111995, 108006, 100683, 84322, 81364, 100752, 78630, 90712, 60650, 23155, 113672, 109492, 110747, 126770, 100600, 99497, 111239, 78653, 116154, 96605, 132998, 117101, 78053, 133207, 59093]),
  (4038112, [94480, 132448, 107749, 107572, 114961, 101497, 122821, 90944, 68161, 100115, 122451, 105061, 92561, 138415, 121427, 65704, 90289, 91939, 47243, 120005, 102924, 111985, 96210, 105911, 88589, 116286, 112126, 97371, 63349, 75448, 73839, 146680, 109933, 57361, 103182, 138736, 81750, 89985, 105857, 124747]),
  (3909836, [70382, 88733, 82851, 106787, 63612, 124808, 88080, 136946, 114523, 101364, 136599, 110141, 90211, 67035, 67604, 102911, 83966, 86194, 147076, 108134, 130037, 126260, 68877, 91529, 84187, 106866, 45983, 83989, 84391, 110002, 81288, 126548, 77343, 92777, 99333, 114882, 95007, 89427, 121201, 101952]),
  (3933500, [85216, 79999, 89004, 80905, 123899, 100423, 98015, 54770, 109247, 91650, 107386, 96813, 118743, 104523, 82816, 101349, 124759, 114370, 84796, 61281, 110437, 78624, 79931, 52204, 33448, 115992, 118867, 98349, 125121, 89908, 126008, 80114, 102499, 123894, 126036, 145782, 118863, 74278, 118634, 104547]),
  (3861808, [110898, 102870, 107863, 79143, 77091, 91398, 108103, 40093, 91440, 96514, 121728, 142853, 62201, 81619, 89662, 62126, 101381, 58953, 116930, 115047, 93624, 110569, 138396, 93746, 93131, 58178, 84976, 111245, 119032, 94857, 85053, 79532, 92121, 109795, 144339, 93751, 102139, 140058, 90650, 68703])
]
private def row2 : MatrixRow := [
  (3896905, [97415, 87528, 89077, 83278, 105220, 109250, 82030, 107723, 102951, 100552, 105576, 97655, 100036, 114020, 98981, 89463, 108754, 91567, 98585, 82462, 94573, 85938, 87482, 112422, 112371, 90325, 90250, 106302, 111812, 74290, 86047, 104564, 103157, 107070, 91976, 84636, 101779, 98155, 102018, 99615]),
  (4039943, [135486, 123892, 105988, 96751, 81631, 65084, 83294, 123903, 102674, 67483, 115620, 76508, 102485, 102592, 111661, 113381, 113812, 80665, 91000, 86436, 135613, 79719, 143909, 81605, 89640, 57205, 104603, 81953, 108830, 127439, 108949, 113012, 107596, 92022, 84224, 84013, 93040, 102438, 116829, 146958]),
  (3698803, [96836, 93658, 73526, 96367, 66361, 68300, 77406, 93623, 104015, 113746, 67899, 62976, 87638, 90716, 127379, 102103, 80887, 69366, 96030, 131598, 75945, 139990, 88643, 71555, 108086, 82706, 111389, 116185, 71258, 66325, 116158, 89372, 117040, 115606, 91140, 98673, 119948, 46806, 82002, 89546]),
  (3778141, [85439, 82610, 110497, 112262, 108123, 83981, 143917, 96992, 130095, 97556, 95181, 63716, 55530, 90017, 83292, 92346, 75996, 105141, 85378, 95504, 85686, 37694, 66191, 91665, 122606, 92426, 106773, 107540, 71249, 131893, 106653, 126513, 109280, 71283, 95097, 76688, 138858, 94115, 82182, 70176]),
  (4002365, [111278, 104321, 164234, 153645, 87627, 63477, 64286, 104110, 70471, 88637, 104610, 103689, 82780, 92823, 74550, 110313, 107484, 116410, 97008, 46353, 82312, 115203, 90664, 122738, 111404, 111254, 121826, 127879, 100167, 100664, 84878, 86785, 93818, 125184, 104668, 121352, 88042, 98526, 93478, 73417]),
  (4063775, [105450, 114837, 110468, 84981, 106722, 101848, 96640, 41993, 118758, 121342, 108976, 128356, 69229, 99106, 67313, 80288, 114991, 72210, 127950, 124368, 91927, 129564, 108515, 104682, 91248, 56876, 87582, 88069, 116021, 108617, 106273, 99647, 137495, 101894, 122562, 106924, 102313, 153828, 72582, 81330]),
  (3972985, [74241, 90193, 100908, 111677, 67155, 122569, 98861, 130275, 91117, 111125, 141301, 116818, 111759, 81980, 102105, 116378, 89246, 120802, 143006, 97751, 89791, 123620, 80861, 89636, 70128, 93090, 32629, 64361, 91158, 112106, 87380, 115728, 86750, 103694, 89627, 118035, 120635, 83444, 119916, 81129]),
  (4300927, [124567, 102807, 110303, 98749, 124758, 133613, 137236, 149170, 97319, 90154, 79163, 78942, 114588, 138778, 121750, 120942, 111034, 82268, 112014, 109023, 108463, 95438, 118904, 88304, 100727, 125329, 95001, 113365, 85655, 99933, 105092, 51722, 94088, 115590, 118007, 118305, 134934, 131294, 69928, 93670]),
  (3839296, [80003, 120645, 96048, 95333, 84269, 114522, 124645, 120209, 70948, 125138, 67340, 121894, 89979, 88478, 96776, 88394, 98054, 105782, 125950, 87776, 106486, 97556, 117752, 77090, 86138, 120310, 121510, 81213, 141084, 79506, 111566, 109725, 99477, 77573, 84954, 58145, 61923, 71446, 46837, 86822]),
  (3816122, [82871, 84975, 79239, 64373, 127687, 99316, 86444, 55081, 95578, 86720, 98295, 97040, 108145, 114951, 75792, 113250, 105399, 117228, 85881, 69855, 121791, 91310, 78701, 60704, 12353, 114503, 126873, 110868, 105009, 95869, 114124, 105784, 93937, 116265, 108495, 125947, 102655, 88282, 114644, 79888]),
  (3925351, [106101, 113649, 131700, 98756, 98655, 116234, 123517, 73734, 69149, 89276, 88834, 123002, 111452, 128297, 115923, 47437, 54852, 90284, 68472, 87447, 122688, 113509, 65076, 115971, 105851, 102922, 100351, 69045, 64416, 88421, 102788, 119549, 90547, 82655, 114738, 102012, 94199, 80350, 108918, 144574]),
  (3910701, [125669, 104912, 95385, 124357, 121726, 108591, 114574, 77574, 65398, 94914, 122992, 124195, 99125, 105155, 124243, 72008, 86993, 73405, 29949, 100018, 101202, 124976, 93330, 98680, 92428, 118188, 91388, 89402, 65783, 63928, 76259, 131062, 111122, 32872, 102965, 116994, 84814, 103802, 121409, 118914]),
  (3815388, [41831, 79720, 89897, 92144, 77521, 72440, 69269, 87099, 95109, 84982, 94343, 70292, 156085, 99712, 99680, 59838, 97720, 111986, 79794, 143246, 99208, 87115, 114281, 135311, 114250, 105297, 118114, 61199, 127705, 123824, 96335, 83549, 69092, 72679, 91060, 112819, 83069, 134250, 106745, 76778])
]
private def row3 : MatrixRow := [
  (3783707, [101421, 91313, 84884, 85964, 105086, 110388, 77456, 105389, 108197, 98891, 93513, 91081, 88574, 99962, 98470, 83573, 94087, 91596, 99878, 79150, 84827, 85685, 81752, 107600, 99350, 95407, 87918, 90763, 103023, 80164, 88517, 96487, 92520, 95972, 95679, 83488, 102018, 107826, 104224, 111614]),
  (4082093, [142434, 126242, 96432, 87489, 84063, 68892, 77685, 123035, 104128, 67059, 103297, 100382, 111010, 102255, 96494, 117150, 123170, 99221, 93257, 87818, 119775, 79866, 132688, 87141, 89798, 56117, 97210, 102068, 105306, 135273, 100878, 129109, 118564, 82794, 78300, 93433, 120215, 85773, 107289, 148983]),
  (4054011, [93363, 112457, 76628, 81980, 116562, 133681, 110285, 53843, 105176, 44703, 96790, 138883, 81617, 90764, 82266, 153797, 86502, 106941, 127693, 105424, 97144, 107406, 97786, 113600, 143284, 117073, 124136, 108994, 91580, 104116, 92787, 87415, 83601, 127827, 52920, 94898, 91401, 76200, 128334, 114154]),
  (3970508, [90851, 91299, 109458, 102899, 136000, 67901, 160132, 109048, 136170, 104028, 93646, 58822, 68344, 74747, 101352, 104454, 92828, 113047, 82089, 90128, 108463, 75463, 74308, 118220, 117213, 76786, 114932, 102294, 89656, 104828, 136219, 136499, 100946, 70800, 79567, 88025, 118796, 108560, 107809, 53881]),
  (3990586, [113639, 97949, 179944, 118868, 98178, 79683, 74276, 122208, 89410, 113549, 82189, 86210, 97622, 73995, 69482, 108291, 130393, 98430, 92593, 70667, 84424, 116192, 70170, 116906, 111086, 112875, 114036, 120481, 102325, 112568, 71711, 83066, 84969, 127668, 97185, 114180, 70732, 93059, 90405, 98972]),
  (4098653, [109038, 133021, 131621, 101635, 93692, 109338, 110404, 86936, 67103, 111700, 114750, 117745, 111845, 144927, 100724, 63836, 79598, 101759, 72270, 110528, 112055, 85760, 85201, 119370, 104540, 122860, 101473, 88979, 68559, 58234, 98263, 152033, 113262, 80562, 92855, 128780, 110924, 85619, 101149, 115705]),
  (3861059, [75609, 113012, 82411, 97751, 70146, 101036, 116548, 143187, 95335, 119375, 151293, 109739, 105052, 63358, 88672, 110849, 80288, 88002, 129735, 116116, 116937, 112485, 59335, 74302, 80074, 95978, 47176, 74371, 81497, 117938, 77301, 89363, 77124, 94576, 96241, 116900, 95616, 84360, 117034, 94937]),
  (4227239, [120264, 92454, 84147, 81345, 124831, 131460, 130575, 145032, 82225, 96598, 87979, 84882, 129816, 122070, 109905, 92189, 110326, 89079, 116752, 97779, 110927, 100845, 117809, 89930, 106897, 119847, 110089, 129426, 56006, 112041, 108392, 50667, 103835, 119503, 120481, 99349, 125791, 143490, 75998, 96208]),
  (3940639, [66153, 128625, 92974, 101458, 93063, 111482, 112027, 112249, 93390, 130459, 84982, 124790, 107109, 95109, 128219, 89282, 120565, 129026, 123281, 65021, 100004, 102713, 122091, 76873, 90958, 97805, 120632, 105401, 133345, 77054, 115364, 109787, 78781, 72565, 95270, 62458, 52260, 90249, 41065, 86700]),
  (3840640, [75670, 68912, 93799, 91666, 123864, 100116, 78872, 54965, 101534, 104370, 84327, 113523, 102909, 127090, 93811, 111093, 108491, 94611, 79074, 73867, 104052, 87727, 92890, 58015, 11549, 123554, 114393, 111758, 102059, 113021, 127039, 106154, 75754, 119903, 104148, 113378, 102403, 88899, 118175, 83205]),
  (4004530, [84031, 89759, 76441, 124376, 77873, 116045, 83475, 115304, 96014, 119264, 176070, 90826, 72682, 63352, 58053, 92241, 97882, 102667, 131994, 131612, 120186, 131318, 91392, 96261, 78750, 120160, 53368, 96886, 93294, 116804, 112796, 106053, 67258, 93973, 114066, 97870, 117975, 91252, 105260, 99647]),
  (4114492, [101179, 105420, 73594, 88113, 113612, 93861, 96983, 37625, 95182, 120977, 98289, 117993, 86830, 77559, 124917, 155570, 69037, 103326, 112743, 108598, 95725, 82391, 116249, 122840, 143078, 162978, 112899, 83467, 95604, 130486, 91050, 94220, 93946, 128820, 75500, 77134, 85995, 104188, 107263, 129251])
]
private def row4 : MatrixRow := [
  (3808115, [95337, 92769, 93092, 95310, 103179, 116152, 82865, 103875, 110117, 89683, 96091, 86531, 85804, 100232, 94258, 85559, 97489, 102610, 97266, 88148, 93840, 96149, 82155, 98291, 93507, 89622, 95595, 98673, 99524, 83749, 68180, 97478, 109494, 99537, 97049, 77316, 90270, 105441, 110742, 105136]),
  (3797855, [31996, 79968, 98801, 100556, 104962, 60071, 100000, 101378, 93454, 61810, 68286, 88395, 133407, 77553, 90439, 63613, 133099, 130982, 105990, 130122, 72392, 107803, 118240, 107639, 104758, 98358, 124678, 53427, 104391, 112493, 86079, 80746, 95927, 49476, 90528, 134492, 79858, 120635, 112824, 88229]),
  (4193967, [104451, 106290, 75110, 80489, 123645, 118180, 113476, 64761, 100117, 96031, 110099, 110536, 81145, 79122, 88677, 137535, 119726, 131505, 101665, 128353, 91027, 105988, 110368, 95928, 156028, 131624, 129693, 124282, 95457, 101791, 83938, 104409, 60422, 133194, 76623, 97620, 83210, 88623, 120946, 131883]),
  (3889965, [82408, 90019, 114631, 109125, 117761, 79471, 156868, 108143, 122287, 94152, 116194, 53723, 65820, 85022, 106264, 137177, 96181, 111352, 60696, 92455, 97084, 76050, 78724, 104363, 111315, 84171, 68963, 109257, 93625, 99031, 119537, 125440, 82092, 85839, 89256, 85318, 112175, 126095, 90356, 51525]),
  (3957169, [69327, 79584, 108719, 83348, 139499, 93463, 93334, 72610, 90224, 92367, 104951, 107814, 119579, 112689, 84893, 112827, 98135, 97009, 88165, 82561, 137265, 90877, 90023, 65939, 25113, 105396, 128058, 135552, 127414, 94193, 111708, 96650, 95056, 124222, 97940, 117118, 105665, 75530, 123046, 79306]),
  (4029138, [90395, 126053, 134303, 117724, 106567, 96239, 120831, 78085, 79664, 97095, 116937, 131673, 100972, 147241, 124423, 46477, 60999, 98817, 65803, 116240, 101428, 103044, 69096, 102353, 108590, 113350, 99116, 103551, 66810, 80125, 94660, 120814, 101031, 71729, 102251, 117269, 100777, 75724, 96997, 143885]),
  (3939714, [79433, 102412, 70928, 130082, 77578, 102710, 89116, 126812, 93922, 108180, 148731, 95428, 97110, 89893, 76443, 87649, 67253, 107505, 148161, 88393, 122467, 135314, 79680, 86091, 88320, 108775, 45895, 67869, 72876, 134232, 104789, 113472, 75705, 112358, 87471, 121053, 97439, 89803, 107391, 100975]),
  (4229476, [94913, 99968, 92050, 89579, 107276, 134181, 112966, 152333, 109644, 103773, 69678, 100378, 121498, 129871, 104506, 105117, 100493, 75667, 104996, 89545, 102324, 97157, 132479, 84925, 98698, 133638, 93825, 140498, 53887, 117651, 105631, 69286, 91547, 106652, 141118, 86877, 130949, 154351, 87909, 101642]),
  (3789732, [91615, 142895, 85325, 73971, 80630, 132418, 122644, 121534, 70262, 131154, 72364, 112180, 83320, 94008, 106386, 86231, 100171, 120481, 117027, 65273, 85515, 90825, 126818, 100879, 70381, 101671, 116738, 84038, 131272, 101302, 109546, 100583, 81201, 76509, 76927, 62171, 71255, 76721, 43869, 71622]),
  (4217377, [135817, 89981, 81641, 87825, 103868, 117026, 111065, 139167, 123114, 85356, 59030, 106626, 139261, 111033, 109899, 112681, 89288, 113809, 115119, 119281, 137659, 83843, 105829, 124391, 90806, 145828, 88142, 103959, 73316, 81623, 92029, 57364, 99604, 102973, 135831, 103679, 129142, 138771, 69238, 102463]),
  (3802441, [118272, 51468, 93980, 117651, 101080, 85754, 167109, 89831, 125866, 100938, 114077, 65751, 81649, 81132, 99704, 101093, 86408, 97077, 78707, 67566, 97326, 29785, 99228, 121415, 122534, 67870, 102567, 104490, 80776, 103688, 117919, 116253, 96859, 81286, 93124, 81771, 122248, 83263, 98577, 56349])
]
private def row5 : MatrixRow := [
  (3974178, [95537, 99594, 91293, 102464, 104554, 89619, 104094, 107037, 113614, 95001, 113293, 102983, 114721, 111941, 93891, 101643, 101095, 86497, 88753, 85671, 89807, 93635, 99122, 96096, 111754, 101063, 89236, 86502, 130362, 84914, 99872, 100992, 86195, 110551, 102902, 104307, 107662, 92828, 89656, 93427]),
  (3853928, [140243, 129645, 113362, 53643, 86104, 61959, 86557, 125662, 61926, 72672, 121159, 71905, 86698, 100606, 100042, 124537, 114782, 77636, 92918, 112905, 104897, 63511, 139558, 114621, 57495, 92442, 96443, 63099, 97374, 126391, 81257, 91813, 95390, 95513, 97954, 79673, 111235, 74530, 104141, 131630]),
  (3796092, [105499, 92637, 79611, 103997, 40250, 96689, 67599, 70529, 82451, 76514, 86221, 36722, 105841, 96342, 134187, 109972, 70385, 94725, 105006, 116940, 68324, 132479, 107618, 85599, 106235, 86830, 118643, 111947, 77600, 60079, 118539, 118002, 97120, 134184, 140526, 90267, 123155, 79132, 79522, 88174]),
  (3800949, [98449, 42633, 88706, 114139, 104713, 95329, 168147, 90166, 111181, 117710, 92240, 76968, 79449, 73234, 97336, 103216, 101214, 95184, 80622, 87358, 106707, 36634, 84194, 133938, 109411, 74495, 88185, 131136, 69490, 104277, 106425, 116640, 83136, 75818, 99945, 83077, 120277, 85181, 99425, 74564]),
  (3921745, [150577, 80105, 139690, 127771, 82246, 100755, 61812, 114841, 83143, 118196, 91623, 126142, 99087, 58732, 75038, 97046, 91195, 87644, 50325, 71810, 87756, 125265, 98588, 111437, 112312, 110887, 126503, 108195, 98481, 120981, 82333, 87778, 74777, 101094, 102555, 111142, 71733, 111892, 99757, 70501]),
  (4078927, [103258, 99316, 102184, 97234, 93504, 107758, 98626, 42759, 98192, 127465, 114002, 121745, 62119, 101175, 45500, 86337, 127282, 70094, 117124, 136889, 106719, 124853, 114192, 114679, 86403, 73294, 73176, 100870, 122624, 101482, 116063, 101919, 113316, 102218, 126494, 90707, 114378, 149625, 96232, 97120]),
  (3862204, [64752, 73602, 91326, 101821, 95571, 87834, 78705, 100666, 110904, 80361, 51395, 78112, 145069, 90838, 100539, 66492, 110783, 132033, 91880, 133818, 132801, 89114, 97368, 149081, 104098, 103753, 110072, 51270, 105076, 98904, 68125, 69444, 90202, 74901, 94658, 110239, 100516, 131763, 103591, 90727]),
  (4187961, [86885, 132646, 69744, 102095, 124801, 105723, 104630, 56064, 124019, 107350, 106577, 140385, 92666, 66712, 104736, 152654, 97485, 125373, 98058, 123851, 98331, 105228, 108184, 108752, 144421, 129004, 125465, 98007, 81892, 114093, 86458, 95119, 82098, 126596, 71455, 68857, 94108, 90570, 111567, 125302]),
  (4310891, [103528, 98292, 91146, 88720, 115704, 116648, 120816, 168233, 94951, 93114, 82162, 110647, 121904, 130019, 112650, 75429, 79072, 98144, 121965, 99825, 99177, 88983, 131037, 68290, 122247, 125121, 90856, 154498, 63624, 109067, 113047, 60097, 123915, 123320, 119618, 112453, 116492, 150169, 100811, 115100]),
  (3867260, [102028, 72215, 79870, 82065, 122470, 98374, 69670, 64345, 125303, 95245, 94707, 102512, 102600, 134376, 101567, 104475, 115615, 115200, 68954, 71085, 126511, 104518, 73731, 59974, 0, 111980, 118964, 124712, 102070, 102987, 119065, 101511, 81650, 100266, 97497, 106593, 100113, 80981, 136515, 94946])
]
private def row6 : MatrixRow := [
  (3898170, [98181, 89589, 100911, 99219, 114298, 110585, 94780, 104935, 109963, 79963, 104716, 98548, 106483, 94288, 83955, 102308, 89862, 85737, 96428, 98735, 99856, 97289, 96189, 102125, 103320, 108753, 87951, 101964, 116888, 80834, 86451, 86986, 118235, 85412, 102809, 80432, 87217, 90859, 105818, 95298]),
  (3892220, [132175, 125564, 108930, 59652, 85322, 62295, 60806, 111867, 75954, 83825, 122712, 98954, 95422, 89831, 123587, 134977, 104942, 103825, 83411, 94688, 123249, 67580, 156660, 102853, 88493, 68915, 89966, 79751, 93083, 131626, 93436, 89549, 116038, 63796, 75674, 76187, 110316, 82406, 101071, 122832]),
  (4178063, [97215, 102482, 70758, 103245, 97971, 99544, 130942, 50965, 124735, 97459, 109264, 132532, 76061, 89390, 110042, 134879, 84560, 109858, 98752, 111931, 107393, 101499, 117888, 111712, 146960, 147162, 129844, 86795, 108076, 115694, 79855, 95503, 71838, 147673, 68406, 86508, 89020, 87045, 116746, 129861]),
  (3935847, [102705, 57592, 93595, 120315, 101308, 94348, 156783, 93006, 116286, 103020, 111781, 52706, 70389, 73320, 80220, 96903, 103262, 92899, 82134, 85231, 109035, 53156, 77639, 123852, 110175, 95626, 102598, 99311, 85323, 119158, 146406, 136177, 103208, 82657, 99353, 85272, 112649, 120136, 96792, 89521]),
  (4009408, [127344, 91016, 155900, 150044, 74542, 99568, 54295, 113087, 76589, 100784, 83399, 104011, 88778, 80125, 84539, 115286, 130367, 101833, 86812, 56027, 112670, 105870, 78430, 116697, 128709, 102508, 123478, 104331, 91739, 102121, 88645, 91311, 72863, 115909, 130115, 98711, 88154, 109071, 101726, 72004]),
  (3962057, [124845, 117076, 112539, 93907, 92861, 102858, 123855, 42490, 118283, 116310, 88550, 155195, 81901, 88968, 68516, 83428, 128979, 81965, 121576, 129458, 80871, 115812, 108825, 94980, 86278, 34908, 79486, 94278, 104443, 98545, 85829, 78686, 116929, 100806, 113558, 97970, 109615, 133002, 86996, 66680]),
  (3811229, [51059, 64999, 76173, 99148, 95605, 72803, 78161, 99548, 105526, 85009, 88083, 78997, 125216, 93607, 95866, 54564, 124647, 120775, 90837, 136897, 95771, 103728, 87459, 123113, 107976, 88412, 136607, 68389, 118337, 121175, 80639, 51063, 85769, 69824, 85961, 140264, 104690, 104187, 97980, 102365]),
  (3868450, [67607, 122417, 78597, 88114, 56708, 112267, 90663, 139980, 105948, 121878, 146347, 109381, 121420, 67078, 90004, 97011, 70995, 70048, 134526, 98381, 115280, 109406, 46536, 79947, 98700, 103287, 44787, 83133, 71313, 118293, 107715, 116184, 77958, 114243, 95297, 118613, 94945, 82835, 122205, 78403]),
  (4107789, [78491, 131556, 127973, 121795, 100253, 115541, 114158, 94048, 76079, 124906, 116179, 119134, 88320, 154585, 119521, 68704, 84313, 102772, 58269, 122659, 98167, 103904, 96031, 121290, 82904, 114383, 91379, 98597, 61166, 41819, 101689, 134055, 111519, 59610, 99594, 120162, 94724, 93036, 120799, 143705])
]
private def row7 : MatrixRow := [
  (3830246, [97368, 98148, 87649, 99562, 121393, 96002, 90209, 98100, 95802, 92308, 105146, 91834, 86900, 101630, 97802, 79481, 96576, 98189, 108508, 76904, 97681, 97283, 90217, 102709, 100811, 90080, 96495, 91577, 95710, 83661, 100023, 75372, 94988, 103602, 103424, 76079, 98133, 94650, 120016, 98224]),
  (3706089, [43505, 64645, 88656, 97566, 81494, 73935, 89465, 84697, 68882, 68907, 70662, 84046, 126096, 104779, 81284, 56548, 113911, 108614, 93638, 126776, 94247, 79702, 99167, 105762, 124696, 104842, 114447, 61962, 126706, 136059, 93015, 79003, 75142, 71555, 89250, 119525, 88075, 119413, 96685, 98730]),
  (4226775, [104395, 104813, 69224, 106447, 106361, 125790, 103913, 62119, 137005, 84464, 98480, 125433, 93188, 87523, 119760, 145514, 105146, 125185, 102207, 125310, 113012, 91141, 107182, 134345, 127968, 143773, 117307, 72050, 91109, 102660, 69557, 107316, 94977, 138358, 108682, 90284, 61411, 97688, 120953, 104725]),
  (3832877, [105328, 83101, 93302, 116673, 101422, 77726, 157433, 101099, 136878, 105946, 101000, 70424, 69201, 99877, 69104, 110098, 80653, 113172, 69060, 103112, 91146, 58687, 75899, 115622, 111807, 83386, 102470, 112483, 68001, 120475, 131354, 129544, 94327, 68290, 93429, 68196, 107489, 98166, 89286, 48211]),
  (3953843, [129558, 89853, 148598, 148417, 85550, 74403, 88153, 111284, 69749, 132293, 88001, 111959, 108716, 58131, 63459, 129892, 101358, 81308, 75398, 55354, 91829, 102889, 75270, 120148, 110552, 103037, 132841, 109126, 104809, 101583, 84513, 62651, 78131, 105664, 118973, 123068, 85408, 93364, 91719, 106834]),
  (3946708, [133370, 100316, 95011, 97447, 97000, 84616, 114045, 52077, 109649, 106592, 98869, 154966, 81138, 81953, 94932, 62193, 127639, 45210, 98989, 119424, 95916, 125698, 117649, 101187, 95664, 63499, 84862, 102480, 106173, 77306, 78798, 101217, 116509, 104950, 99089, 110875, 116031, 144844, 84741, 63784]),
  (4036861, [89661, 114861, 151471, 98499, 119456, 117975, 127919, 86650, 76461, 94025, 101786, 122003, 95662, 130253, 136608, 56522, 51961, 92921, 54110, 113527, 96237, 116087, 80454, 109765, 99458, 123318, 78471, 84864, 85265, 81985, 93357, 125012, 120006, 67063, 104997, 112660, 102572, 76094, 108041, 138824]),
  (3980083, [83486, 85103, 84708, 126662, 69356, 118148, 85569, 125331, 113056, 129248, 132941, 107294, 108686, 71677, 74262, 96591, 98479, 94055, 157296, 108386, 117596, 121749, 80677, 83336, 76957, 108663, 29976, 86315, 77909, 123812, 92822, 109367, 93034, 84452, 77658, 125940, 125074, 60525, 129244, 104643])
]
private def row8 : MatrixRow := [
  (3906054, [93739, 97706, 80971, 96895, 107109, 99701, 80184, 112412, 104560, 113768, 96545, 104051, 87298, 103136, 82735, 88811, 87373, 106317, 88065, 80645, 80134, 91595, 92375, 106301, 105321, 96888, 94782, 98962, 113215, 85541, 96286, 93742, 108131, 105854, 108496, 90842, 100149, 108110, 113448, 103861]),
  (3943891, [111014, 126466, 122657, 89377, 83706, 59389, 65431, 119223, 89993, 80548, 117455, 115336, 82725, 88383, 121797, 107725, 108063, 94240, 96484, 93483, 106514, 49029, 165628, 80135, 84387, 55930, 82430, 97613, 96224, 113053, 104248, 100355, 109377, 103422, 69821, 95997, 107890, 109355, 106162, 132826]),
  (3861918, [98289, 107635, 94981, 119291, 76144, 97699, 64347, 91833, 117676, 105375, 65724, 44338, 114924, 70653, 144748, 90272, 61547, 83534, 94984, 153106, 82434, 119978, 105776, 79387, 96675, 90659, 105214, 110017, 94908, 56685, 120308, 100693, 103465, 117530, 106689, 93268, 105536, 84716, 105126, 85754]),
  (3853579, [110622, 92097, 79336, 89291, 88192, 79426, 57064, 82563, 101889, 96013, 57957, 60778, 96957, 66399, 136226, 110532, 62400, 96393, 118022, 144793, 80871, 117318, 95750, 79694, 117858, 104569, 87486, 122991, 82805, 69662, 134622, 120394, 117334, 115220, 129946, 107477, 92985, 69373, 84611, 95663]),
  (4071069, [141233, 114786, 84843, 98368, 80499, 75713, 88725, 129817, 100113, 55402, 119174, 100275, 108318, 95017, 126875, 102979, 108625, 107204, 98007, 87974, 115184, 60045, 128146, 80117, 93210, 46586, 100623, 89925, 96455, 131384, 133569, 112690, 131970, 98605, 87962, 93730, 73542, 107193, 127701, 138485]),
  (3919026, [137462, 76750, 165760, 127136, 79430, 90788, 49948, 106246, 106243, 112460, 111092, 90968, 80684, 113033, 114541, 110599, 120098, 76293, 95939, 66986, 74197, 106173, 73632, 107084, 102992, 129114, 109848, 111317, 100439, 120557, 86422, 72064, 79344, 99873, 99795, 115783, 44604, 93271, 78186, 81875]),
  (3903025, [79254, 135065, 80163, 86856, 100459, 123504, 119204, 121026, 92424, 116463, 70258, 96393, 96055, 80335, 112430, 89454, 116642, 115513, 131524, 59944, 107008, 118628, 126965, 94697, 81979, 104188, 141835, 67693, 121448, 86595, 117629, 117126, 117440, 56104, 89449, 53752, 76363, 77477, 48016, 75667])
]
private def row9 : MatrixRow := [
  (3852680, [95959, 86172, 94067, 87685, 111316, 97556, 89555, 105471, 109742, 103306, 100493, 89980, 93023, 115149, 87823, 82757, 85317, 96936, 92751, 93419, 90669, 91343, 102107, 94086, 117816, 101940, 82326, 88731, 125330, 93023, 98264, 84304, 93879, 103685, 94471, 88637, 91276, 87722, 106752, 97842]),
  (3953563, [127744, 126448, 100819, 59761, 87255, 41248, 66324, 109569, 83077, 90029, 102259, 103526, 93310, 77391, 121488, 105039, 124022, 95723, 86148, 98260, 112221, 58655, 136073, 94082, 94318, 90846, 79963, 87199, 90384, 142209, 125054, 101242, 125638, 97913, 81366, 90682, 105473, 91234, 109166, 140405]),
  (3886682, [107059, 79078, 85175, 116935, 71319, 109583, 85129, 97886, 99067, 91743, 62079, 63790, 107342, 78101, 138173, 111237, 65410, 94847, 122563, 129759, 69254, 107955, 96950, 92230, 105844, 62613, 97577, 126650, 89821, 55284, 135041, 110470, 114357, 110386, 123889, 108374, 83850, 64025, 114094, 101743]),
  (3808684, [94707, 91525, 93629, 94835, 55146, 106513, 66041, 96261, 104613, 111165, 62464, 58682, 100644, 70740, 131664, 119277, 72794, 106651, 88597, 127482, 56768, 118819, 100192, 83663, 93689, 78377, 95117, 116912, 85458, 52166, 106927, 106922, 109982, 125901, 137859, 88050, 115571, 72771, 104103, 106007]),
  (3793546, [92506, 57626, 91573, 98444, 96493, 62453, 154349, 106805, 111725, 97704, 110708, 60456, 56024, 108365, 107833, 110796, 90513, 95286, 70402, 83595, 122316, 73419, 73839, 120004, 106379, 92729, 109726, 115278, 78967, 108979, 95852, 145682, 93875, 87324, 78354, 63505, 130417, 105994, 75108, 52143]),
  (4200901, [98515, 80965, 90732, 82665, 153422, 141801, 108192, 150606, 67645, 108066, 89367, 78580, 136300, 124161, 91706, 100820, 127101, 86657, 107453, 104150, 101242, 101391, 126167, 95053, 107212, 102132, 99385, 131768, 50491, 110878, 90454, 91641, 94458, 138262, 112733, 82827, 115862, 130414, 73824, 115803])
]
private def row10 : MatrixRow := [
  (3908832, [96247, 92329, 76950, 108701, 108043, 108683, 84281, 106831, 105865, 102839, 109067, 96893, 94927, 112672, 99774, 96989, 98956, 86398, 89251, 87853, 89619, 76260, 88638, 107034, 106392, 96246, 86501, 104120, 119543, 88527, 96274, 87675, 112591, 103698, 98829, 102381, 85973, 92652, 97212, 105118]),
  (4007630, [142423, 111425, 111532, 80801, 57225, 62201, 89903, 126760, 85993, 65620, 115642, 111917, 93040, 94061, 111669, 99997, 108090, 123182, 65796, 106336, 111186, 76911, 134161, 71215, 96747, 66152, 86060, 85313, 117961, 130114, 114011, 95175, 120403, 114063, 92029, 78575, 100351, 97105, 117737, 138748]),
  (3777372, [94792, 93181, 95334, 111235, 83586, 81539, 79741, 82745, 99353, 100105, 77131, 61771, 95291, 73172, 133436, 111184, 54111, 103426, 120517, 142911, 72986, 106815, 124800, 92443, 85640, 68174, 85694, 128512, 82749, 51082, 109478, 91552, 91189, 109154, 136329, 105056, 89261, 70820, 83229, 97848]),
  (4118652, [98931, 121347, 68682, 75721, 94265, 125558, 119219, 59969, 125839, 69761, 124583, 116206, 85310, 94118, 98361, 151680, 107797, 116274, 113138, 94912, 75732, 109317, 118962, 106560, 161582, 112260, 136909, 106465, 89285, 96196, 69166, 101105, 57392, 115831, 69368, 93805, 103559, 80209, 114671, 138607]),
  (3930913, [61575, 86940, 116296, 99307, 93527, 106822, 113593, 133322, 107706, 119090, 153930, 101432, 113800, 55779, 119750, 117953, 90741, 103958, 139791, 102518, 113891, 122143, 57344, 67077, 85571, 88056, 42945, 80231, 80711, 110218, 64286, 94391, 119689, 97475, 81730, 98041, 88971, 93553, 128676, 78084])
]
private def row11 : MatrixRow := [
  (3842213, [107331, 83911, 82807, 100389, 108204, 106072, 96862, 96825, 85930, 103682, 98540, 92880, 86207, 113948, 95610, 84819, 79432, 90212, 95713, 92083, 82576, 87515, 102260, 102415, 101563, 105471, 83722, 92875, 121619, 98534, 90612, 89765, 101275, 112730, 84844, 101539, 91850, 102675, 87449, 99467]),
  (4122459, [131026, 97688, 112029, 72138, 84013, 62323, 88378, 124157, 80349, 74680, 130654, 106857, 112868, 84358, 134356, 96106, 110190, 110419, 75184, 123988, 115901, 80990, 136972, 108053, 81130, 76317, 96970, 102808, 127050, 149369, 118510, 103808, 127078, 108185, 77503, 81169, 93952, 85160, 119889, 119884]),
  (3519723, [33693, 73136, 95578, 101416, 76797, 82909, 90057, 93668, 87214, 42193, 56513, 70306, 109907, 103170, 73503, 85967, 135340, 107059, 105845, 113645, 69540, 97305, 110838, 98546, 107124, 94540, 101154, 34342, 84505, 107638, 70869, 67214, 86132, 54182, 88042, 100642, 98424, 107827, 102769, 100174]),
  (4007182, [99591, 139871, 148916, 112157, 103529, 97454, 107727, 75619, 90538, 88838, 125197, 108391, 110231, 132626, 95441, 40249, 62706, 98331, 74093, 118098, 103900, 87981, 71456, 90725, 117840, 121007, 114365, 89287, 72899, 82527, 79222, 114946, 128690, 77812, 109811, 105149, 136100, 63790, 82797, 127275])
]
private def row12 : MatrixRow := [
  (3885854, [99137, 88574, 84459, 95067, 120806, 101986, 87916, 101127, 84449, 97291, 111782, 89031, 82501, 100993, 98928, 90464, 104297, 93940, 90513, 91175, 93008, 85828, 97802, 93898, 117643, 115349, 81945, 94882, 114061, 81327, 95907, 101397, 109714, 105321, 100841, 103740, 89575, 92434, 94349, 102397]),
  (4033935, [114673, 105684, 107633, 69960, 92161, 92481, 101432, 41403, 94551, 138891, 97174, 104582, 96827, 134482, 65805, 120014, 113735, 58012, 120925, 117003, 98123, 131312, 107115, 92259, 118882, 50681, 84877, 88952, 141412, 113038, 83037, 90370, 151103, 81124, 115009, 91248, 109526, 142794, 85134, 70511]),
  (3795315, [79240, 90955, 107102, 65959, 125003, 85387, 93251, 58721, 100438, 39315, 92824, 115530, 119911, 116030, 65556, 126034, 82544, 94465, 108807, 70647, 105332, 100409, 83770, 58897, 40106, 126349, 116956, 115958, 95207, 82527, 135079, 103040, 99677, 123128, 75785, 128067, 93244, 99793, 103035, 71237])
]
private def row13 : MatrixRow := [
  (3898865, [97777, 106084, 97474, 99220, 121012, 100815, 85320, 97977, 119183, 112360, 77985, 97837, 90945, 84873, 84407, 79650, 90300, 103465, 100348, 90562, 107133, 105282, 103441, 112447, 96701, 82748, 101045, 107167, 91581, 97545, 98309, 94976, 95286, 93695, 80032, 105896, 95918, 93708, 102432, 95929]),
  (4165912, [106803, 104268, 150655, 166165, 87683, 81181, 82037, 125086, 87262, 112311, 91182, 114726, 91340, 90600, 87049, 118611, 135829, 86389, 95649, 67517, 70387, 109328, 68668, 135644, 105842, 116733, 131374, 102949, 124099, 105079, 82990, 101027, 78943, 134839, 118032, 110744, 78630, 113988, 101515, 92758])
]
private def row14 : MatrixRow := [
  (3924257, [108657, 105795, 95314, 94323, 107537, 107484, 102622, 99973, 96847, 97402, 73204, 105113, 83717, 103988, 96076, 91151, 102009, 121536, 95912, 110953, 95841, 97803, 78500, 94293, 114417, 88767, 82794, 106367, 108026, 103600, 102977, 84459, 98585, 97953, 85526, 110931, 89056, 96956, 96854, 90939])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 98505 (40 * (98505 * 98505)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 98505 (40 * (98505 * 98505)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 98505 (40 * (98505 * 98505)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x010fddf : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x010fddf : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x010fddf : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x010fddf : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x010fddf : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x010fddf : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 98505 40 certificate certificateShape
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

end Mask10FDDF

namespace Mask118FFF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 5, 6, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (10, 12), (11, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-440, 814, -1268, 148, -1269], [-1223, 702, 2495, 5448, 7438], [5043, -6005, -3384], [2508, -198, -117],
  [10905, -11040, -3971], [2868, -37, 4231, -3129], [-7752, 691, 2694], [1168, -1649, 7946, 95],
  [45, -167, -208], [-2829, 217, 253], [-5565, 1398, -1297], [],
  [670, 125, -1598], [9465, 2059, 2133], [478, -1005, -35], [-2780, 6374, -4979, -302, -2336],
  [-4791, 481, 1799], [96, 811], [-99, 41, -386], [-1858, 930, -843],
  [632, 908, -44], [-1709, -3385, 5859], [], [],
  [3732, -3201, -1485], [-5365, 10070, -9963, -115, -4074], [-3626, 2734, 2588, 2538, 751], [822, -2301],
  [-2953, 925], [-1418, 911, -815], [451, -565], [888, -1058],
  [-2443, -526], [], [], [],
  [-2894, 1969, 2852, 4585, 4813], [6088, -7393, -3707], [-1698, 631], [-705, 387],
  [1690, -1727], [-13, -338], [], [],
  [], [], [], [],
  [3161, 1044, 1199], [-6714, 3197], [4803, 418, 8695, -6718], [-840, -1433],
  [42, -562, 1381, -71], [], [], [],
  [], [], [], [],
  [507, -74, 2869, 501], [8754, 7618, -5173], [-1602, 85, 51], [2253, 1895, -274],
  [-5709, 1169, -1238], [-2869, 4332, -5437, -102, -855], [], [],
  [], [], [], [],
  [-1434, 2065, -776], [1373, 2243, -531], [-289, 419], [-790, -2454, 4815],
  [-2639, 1889, 2848, 4505, 4534], [], [], [],
  [], [], [], [],
  [-2139, 488, -459], [-1700, -3882, 6664], [-2396, 4172, -4569, -2, -1716], [1957, 97, 3693, -3482],
  [], [], [], [],
  [], [], [], [],
  [-2188, -662], [-3583, 2514, 2994, 4191, 3777], [-6181, 576, 2383], [],
  [], [], [], [],
  [], [], [], [],
  [308, 50, 757, -1051], [198, 61, -13, 165], [], [],
  [], [], [], [],
  [], [], [], [],
  [-3843, 676, -2350]]
private def B2 : List (List Int) := [
  [], [], [], [6607, 15538, -3928, -3981, -20816],
  [-13727, -12850, -1518, -7793, 5030, 19767, -1830], [], [], [],
  [], [-17617, -2383, -5735, 4632, -15028, 14036], [-5024, -16438, -9209, -17389, -3652, 8517, -6245], [-13250, -10073, 6036, -8736, 9941, 18246, -1868],
  [], [], [], [4193, 18199, -3190, -2852, -22518],
  [], [], [], [],
  [19186, -9852, 16857, 4487], [-12304, 13500, -11103, 14883], [8358, 15007, -4588, -5264, -21342], [-11836, -8771, 5773, -10171, 9442, 17805, -2322],
  [], [], [], [],
  [], [], [], [16788, 17746, -10948],
  [-23450, -13433, -400], [], [4058, 16406, -2928, -2363, -20395], [-14731, -10273, 5621, -5573, 9241, 19795, -704],
  [], [], [], [],
  [], [], [11857, 13348, 21065], [22715, 398, -11859],
  [], [], [4016, 15810, -2923, -2315, -19756], [-6985, -10911, -140, -15554, 7624, 19491, -6162],
  [], [], [], [],
  [], [2815, 9251, 5940, -13921, -21930], [12110, 7624, 7563, -22982, 6851], [-5342, -14440, -10686, -17758, -366, 7422, -8212],
  [12339, 8058, 7621, -23373, 7127], [25843, 788, -14101], [-23426, -13348, -284], [-13093, 13759, -10680, 14473],
  [], [], [], [],
  [], [-18049, -2970, -6317, 4465, -16192, 12093], [-13058, 14368, -11486, 15495], [-4850, -16899, -9739, -17343, -2215, 8641, -6758],
  [11805, 7294, 8537, -23110, 6756], [25159, 891, -14015], [-23113, -13428, -335], [-8949, -10509, -3094, -15766, 3098, 20391, -4767],
  [], [], [], [],
  [19105, -9888, 16462, 4669], [-16924, -4802, -8290, 5027, -15053, 12889], [2678, 9174, 5870, -13667, -21620], [12392, 13659, 21439],
  [16126, 17952, -11185], [18817, -9524, 16196, 4558], [-5442, -13666, -10701, -17581, -525, 7587, -8155], [11732, 7535, 6110, -21687, 7199],
  [], [], [], [],
  [19236, -9749, 16761, 4692], [-17091, -3042, -6482, 4385, -15233, 12254], [4136, 9662, 5864, -12718, -22436], [11903, 12881, 20208],
  [17256, 18301, -12744], [-14531, 15882, -12844, 17277], [-4654, -16267, -9249, -16494, -2696, 8392, -6313], [-11462, -12494, 1567, -9877, 8577, 20141, -3636],
  [], [], [], [],
  [], [], [], [],
  [-17562, -3380, -7208, 4657, -15817, 12436], [4149, 9406, 5700, -12274, -21953], [-5030, -16213, -10126, -17492, -2031, 8028, -7340], [11961, 7976, 6169, -22037, 7295],
  [], [], [], [],
  [], [], [], [],
  [], [-17555, -2357, -6599, 4606, -15473, 13003], [3173, 9332, 6106, -12998, -21835], [-4839, -15941, -9292, -16628, -3321, 9244, -6029],
  []]
private def w2 : List Nat := [44790, 74086, 76383, 82198, 65370, 78738, 79157, 76826, 81592, 79931, 77892, 0, 44848, 76811, 84148, 72354, 75059, 78467, 80988, 82506, 81465, 83641, 0, 0, 43679, 64548, 84767, 76334, 77263, 79835, 79474, 84073, 83161, 0, 0, 0, 41770, 70435, 83484, 78457, 84335, 84195, 81875, 87161, 0, 0, 0, 0, 44373, 83021, 77066, 83468, 80131, 79824, 78145, 0, 0, 0, 0, 0, 44560, 67087, 81653, 73219, 78308, 76990, 0, 0, 0, 0, 0, 0, 44652, 81944, 81915, 79969, 79245, 0, 0, 0, 0, 0, 0, 0, 44746, 72883, 76692, 79167, 0, 0, 0, 0, 0, 0, 0, 0, 44738, 77821, 78779, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44909, 81334, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43961]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 5, 9, 10, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (5, 11), (9, 10), (10, 13), (14, 1)]
private def A3 : List (List Int) := [
  [99, -1625, -314, 1392], [-1508, 6233, -6816], [-593, -2317, 1906], [3330, -3126, 1758],
  [2305, 5847, 8092, 326], [-3675, 743, 57], [-4197, 1188], [2679, -72],
  [-1535, 1943], [], [-1663, -2989, 2368], [5060, -5144, 3898],
  [1803, 4547, 6442, 127], [990, -7845, 312, 2120], [-1116, 1143], [-17681, 3427, 604],
  [], [], [], [],
  [984, 1706, 3123, 84], [1241, -12258, 377, 3685], [-1326, 5146, -5640], [216, -906],
  [-2158, 1258], [], [], [],
  [], [], [-383, 1745, -1791], [-3551, -6614, 5657],
  [-247, 726], [737, -1871], [4687, 11786], [],
  [], [], [], [],
  [2964, -3076, 3272], [3917, -140], [2581, -6795], [-4986, 16689],
  [], [], [], [],
  [], [], [915, 68], [-1067, 3670],
  [323, -3273], [1598, -13743, 438, 3977], [], [],
  [], [], [], [],
  [460, 1238], [], [3241, 5958, 10083, 217], [],
  [], [], [], [],
  [], [], [-364, 463], [-13647, 2564, 562],
  [], [], [], [],
  [], [], [], [],
  [211, -387]]
private def B3 : List (List Int) := [
  [], [], [], [-4448, 17087, 13426, -6109, 16089],
  [-2854, -8608, -1335, -19524, -6240, -17211], [], [], [],
  [-929, -22848, 14115, -11153], [-6602, -3959, -1459, -17115, -9305, -19592], [], [],
  [], [-4255, 17508, 12966, -5866, 15076], [], [],
  [], [16436, 400, -21749, 12057], [-4196, 18967, 13404, -3868, 14208], [-5093, -5012, -1336, -17748, -7990, -18072],
  [], [], [], [],
  [], [], [-19236, 2227, 18962], [],
  [-4540, 18165, 13238, -5622, 14523], [-4075, -8312, -1991, -18844, -5967, -17882], [], [],
  [], [], [], [18872, 3834, -17880],
  [], [], [-4456, 17243, 13182, -5672, 15349], [-5111, -11864, -4550, -17018, -1812, -17919],
  [], [], [], [],
  [-11258, 609, 25239], [-642, -21526, 12888, -8766], [-10367, 1114, 22841], [19942, 4150, -19460],
  [-17818, 3043, 17140], [14349, 582, -19440, 10723], [], [-5450, -7091, -1725, -20577, -8828, -21100],
  [], [1258, -26040, 961], [-10021, 443, 22494], [18360, 4186, -16957],
  [-20068, 4480, 18940], [15936, -168, -20374, 10897], [-1051, -19529, 12881, -14903], [],
  [], [], [14244, -18967], [1074, -26044, 980],
  [13021, -17489], [], [], [],
  [-831, -25122, 14611, -7750], [15339, 435, -20355, 11395], [], [],
  [], [], [], [],
  [], [], [], [1458, -30560, 1117],
  []]
private def w3 : List Nat := [44763, 74382, 80839, 79392, 74725, 83960, 88717, 85620, 77366, 0, 44133, 78722, 78308, 78920, 88350, 71654, 96229, 75565, 0, 0, 44316, 71716, 79061, 80276, 80611, 120000, 83272, 0, 0, 0, 44678, 75503, 88943, 80405, 111956, 85472, 0, 0, 0, 0, 43551, 84274, 78832, 104830, 81793, 0, 0, 0, 0, 0, 44957, 67793, 74190, 75598, 0, 0, 0, 0, 0, 0, 44912, 81017, 84481, 0, 0, 0, 0, 0, 0, 0, 44981, 63478, 0, 0, 0, 0, 0, 0, 0, 0, 44989]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 8, 9, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (8, 10), (9, 11), (14, 2)]
private def A4 : List (List Int) := [
  [2865, -696, 4542], [-2033, 1384, 711], [-5160, -5667, -9697], [-3793, 4723, -4116, 4171],
  [8940, 2674, 1283, -3800], [662, 465], [2446, -2234], [],
  [], [-873, -1178, -1708], [-6404, 8246, -7806, 6142], [7513, 2251, 1081, -3109],
  [3416, -2690, 6381], [520, -449], [-416, 326], [],
  [], [], [5635, 1651, 888, -1415], [3488, -1606, 5921],
  [-10652, 9214, 4877], [-833, 1111], [-1617, 1359], [],
  [], [], [], [-3753, 3037, 1398],
  [-3716, -3437, -7227], [6331, -4765], [315, 297], [],
  [], [], [], [],
  [-1637, 1923, -2066, 1503], [-1401, -5939], [-1385, -1092], [],
  [], [], [], [],
  [], [], [], [-14793, 18383, -17774, 14611],
  [], [], [], [],
  [], [], [], [25786, 7620, 3948, -9251],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [-12934, 13431, 16206, 1814, 12872],
  [-13041, 15251, -11917, 3076, -13048, -8366], [], [], [-10810, -12062, 20475],
  [-13502, 13834, -11864, 1374, -12512, -7580], [], [], [],
  [-12413, 13974, 15190, 2015, 13488], [], [], [16018, 16203, -6450],
  [-12435, 13681, 15310, 1811, 12897], [-13476, 15328, -12388, 2569, -13146, -8348], [], [],
  [], [], [], [-490, -21287, -11102],
  [], [-12866, 13960, 15987, 1825, 13276], [-14461, 12856, -10777, 1873, -12096, -7107], [],
  [], [], [], [19347, 16409, 12223],
  [], [], [-12397, 13176, 15474, 1773, 12729], [-16029, 13019, -10808, 2236, -12696, -7290],
  [], [], [], [1389, -26261, -8484],
  [16602, 14088, 10516], [-776, -19465, -9944], [17060, 17358, -7062], [-10151, -11195, 19403],
  [1526, -23208, -8268], [], [], [],
  [1615, -22350, -8153], [17827, 14992, 11221], [-988, -23195, -11824], [17982, 18156, -7105],
  [-10227, -11182, 19785], [-18095, 18579, -15381, 2679, -16612, -10185], [], [],
  [], [], [], [],
  [], [], [], []]
private def w4 : List Nat := [43532, 83153, 75070, 77481, 75122, 90731, 91021, 85921, 0, 44746, 68659, 76602, 78713, 96057, 86562, 91964, 0, 0, 43135, 82965, 72295, 87792, 85836, 91168, 0, 0, 0, 43735, 77978, 86617, 84816, 80351, 0, 0, 0, 0, 44351, 87672, 88789, 81822, 0, 0, 0, 0, 0, 45000, 55197, 65689, 0, 0, 0, 0, 0, 0, 45000, 78791, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 7, 8, 20]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (7, 10), (8, 11), (14, 3)]
private def A5 : List (List Int) := [
  [-657, -3156, 3039], [-6984, 1546, 5105], [-2253, -5832, -3699, -1989], [-745, -4081, 581, -12390],
  [-8478, -6299, -7731], [-3280, -4001], [515, 816], [],
  [], [-2465, -5208, -2303, -1748], [-3950, -5903, 3747, -15679], [-4636, -3882, -4529],
  [-1428, -5224, 6480], [605, 172], [143, 579], [],
  [], [], [-3504, -2176, -2915], [-1233, -6125, 6745],
  [-8200, 1901, 5405], [-435, -1381], [2458, -353], [],
  [], [], [], [-4825, 1089, 2675],
  [-5987, -11337, -5484, -3437], [308, 64], [-249, 69], [],
  [], [], [], [],
  [-1119, -1196, 1004, -2656], [871, -55], [-3454, -4505], [],
  [], [], [], [],
  [], [], [], [-11848, -25272, -11554, -8518],
  [], [], [], [],
  [], [], [], [-4669, -9738, 4178, -26565],
  [], [], [], [],
  [], [], [], []]
private def B5 : List (List Int) := [
  [], [], [], [-1784, -8547, 11269, -23794, 6742],
  [2086, 10087, -5888, -16798, -19249, 5868], [], [], [-8108, 25958, -11801],
  [1323, 7229, -7842, -16841, -17048, 5109], [], [], [],
  [-2020, -7851, 10410, -22688, 6180], [], [], [21642, 6384, -9880],
  [-2558, -8348, 10756, -22020, 5678], [2277, 3808, -9365, -16215, -19813, 7290], [], [],
  [], [], [], [-11216, 9853, -15378],
  [], [-796, -10560, 12488, -20204, 5610], [2948, -923, -9679, -12711, -20289, 8253], [],
  [], [], [], [-7984, -2895, -18703],
  [], [], [-2057, -8628, 11201, -22727, 6309], [1548, 2234, -11144, -17223, -17687, 6757],
  [], [], [], [8405, -24799, -9478],
  [-13618, 11938, -19996], [21503, 6883, -8944], [-6933, 23354, -10672], [7162, -20977, -8682],
  [-9149, -3383, -21622], [], [], [],
  [-8971, -3303, -20871], [-11873, 9868, -17746], [21292, 6309, -8860], [-6614, 22317, -10230],
  [7936, -22101, -9875], [2050, 8775, -10971, -22549, -23120, 7657], [], [],
  [], [], [], [],
  [], [], [], []]
private def w5 : List Nat := [44017, 80345, 81710, 70703, 70037, 82270, 93603, 76058, 0, 42921, 63682, 81756, 80081, 90492, 92318, 89662, 0, 0, 43723, 78544, 76973, 84526, 91108, 97031, 0, 0, 0, 43418, 70350, 91658, 87673, 98903, 0, 0, 0, 0, 44462, 91827, 85940, 81226, 0, 0, 0, 0, 0, 45000, 54840, 70744, 0, 0, 0, 0, 0, 0, 45000, 78009, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 6, 7, 11, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (6, 10), (7, 11), (11, 12), (13, 14), (14, 4)]
private def A6 : List (List Int) := [
  [3643, 2251, 2502], [7366, 10327, 7219, 1447], [7593, -2416, 3083, 1238, 3239], [-4203, 945, -10212],
  [-3, 960, 5626], [-1367, -16783, 9135], [-1539, 15126, 2864], [214, -283],
  [], [], [], [6654, -1917, 2873, 1007, 2767],
  [-5232, 1259, -12502], [-219, 145, 6448], [6796, 5344, 5868], [-1428, 12424, 2376],
  [368, -254], [-1267, 142], [-283, 639], [],
  [], [], [-633, -56, 5210], [9601, 6713, 9181],
  [7565, 10873, 7761, 1146], [990, -135], [293, -4], [-1405, 3948],
  [-1143, 488], [-8493, -7978, 3855], [], [],
  [], [3463, 4697, 3307, 867], [13184, -4524, 5052, 2258, 5813], [-93, 81],
  [-1517, -2109], [81, 428], [], [-3605, -3978],
  [], [], [], [],
  [-1887, 524, -4447], [-2942, -3776], [-981, -12843, 7273], [],
  [2276, 518], [], [], [],
  [], [], [], [166, 56],
  [231, -703], [462, -6019], [-7766, -7130, 3890], [7757, 11181, 7836, 1300],
  [], [], [], [],
  [], [], [-411, -1314], [-1892, 1794],
  [-2754, -3241], [11396, -3462, 4876, 1728, 4973], [], [],
  [], [], [], [],
  [], [-3710, -3537, 1572], [13333, -4412, 4993, 2208, 5953], [-649, -9094, 4952],
  [], [], [], [],
  [], [], [], [],
  [-331, 2016, 419], [-712, 915], [], [],
  [], [], [], [],
  [], [], [], [1317, 1358]]
private def B6 : List (List Int) := [
  [], [], [], [2806, -5975, 9991, -18252, -15712],
  [6263, -4720, 6350, 2248, -21256, 10206], [], [], [],
  [22207, -13084, 7755, 13088], [21202, 4924, -1695, 19922, 12572], [9159, -6851, 8863, 6438, -23370, 8948], [],
  [], [], [2914, -5610, 8892, -17333, -15589], [],
  [], [], [19083, 6710, 15057], [12432, -21261, -3967],
  [2840, -6288, 9432, -18289, -16126], [1172, -4947, 6218, -3073, -22476, 13473], [], [],
  [], [], [], [],
  [-17260, 1427, 19362], [19505, 5281, 8580], [], [2661, -5885, 9219, -17656, -15522],
  [-723, -7184, 8340, -1877, -22789, 12005], [], [], [],
  [], [], [-14872, 17483, 12123], [10880, -20191, 6157],
  [], [], [3352, -5972, 10228, -19216, -17101], [13975, -3639, 5970, 6485, -22767, 10291],
  [], [], [], [],
  [-10269, 23161], [-449, 16794, 22413, -3651, -4071], [8761, -14760, -2733], [19160, 3816, -2979, 17936, 11771],
  [-3901, 18285, 21422, -1787, -5751], [12749, -25553, 6326], [21680, 5907, 9845], [],
  [], [], [], [-15874, 1248, 18062],
  [19501, 5383, 8852], [13870, -23429, -4407], [20210, 5294, -584, 19267, 11748], [-3279, 19195, 22932, -1799, -5861],
  [9308, -18760, 4605], [15381, -4677, 7156, 9057, -23474, 8992], [], [],
  [], [-15413, 18223, 12225], [-13891, 1101, 16369], [21286, 7443, 14189],
  [22976, -11872, 6534, 13461], [-10767, 23656], [-15058, 18163, 11504], [17912, 4485, -864, 17378, 10672],
  [-1989, 15281, 20305, -2427, -5245], [], [], [],
  [], [], [], [],
  [], [24130, 8355, 17065], [20272, -9471, 4333, 12232], [17713, 3638, -2517, 16601, 10832],
  [], [], [], [],
  [], [], [], [],
  [], [18744, -10418, 5933, 10481], [-5931, 19042, 19948, 70, -6634], []]
private def w6 : List Nat := [43769, 65389, 79191, 77687, 85227, 86545, 83650, 96886, 75211, 68420, 0, 41754, 72703, 83948, 81416, 69357, 81954, 84427, 88180, 88883, 0, 0, 43621, 69488, 67485, 77713, 72692, 74484, 86179, 88369, 0, 0, 0, 42709, 61537, 77222, 72529, 86213, 86310, 90360, 0, 0, 0, 0, 43818, 88762, 86069, 85551, 87633, 79275, 0, 0, 0, 0, 0, 44998, 68793, 80298, 66521, 78595, 0, 0, 0, 0, 0, 0, 44904, 85500, 85642, 74376, 0, 0, 0, 0, 0, 0, 0, 43561, 70560, 84369, 0, 0, 0, 0, 0, 0, 0, 0, 44782, 77945, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44821]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 5, 6, 10, 15, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 10), (1, 11), (5, 12), (6, 13), (10, 14), (12, 0), (13, 1), (14, 5)]
private def A7 : List (List Int) := [
  [-932, 1487, 886], [13049, 13319, -10934], [-535, 189, 261], [-1479, 18396, -2530],
  [-1094, 588, 881], [2883, 520, -439], [-14548, -13675, -6085], [-1882, 1118, 2773],
  [], [], [-1741, 18455, -2542], [-1449, -1833],
  [-17375, 11108, 1993], [-13716, -13164, -6051], [], [-1518, 11271, -15413],
  [], [], [191, 693, -1118], [-17133, 11150, 1164],
  [588, 74, -137], [-185, -136, 72], [-1416, 11346, -15950], [-281, -383, 1381],
  [], [], [], [],
  [-13596, -12735, -5646], [-1302, 11488, -16751], [], [11724, 11921, -9645],
  [], [], [], [],
  [208, -611, -777], [-7, -120, 455], [12758, 12826, -10500], [-499, -719, -343],
  [], [], [], [],
  [], [185, -724, -848], [-2042, 23182, -2992], [-333, 2502, -2629],
  [], [], [], [],
  [], [], [766, 1213], [-17643, 11156, 1881],
  [], [], [], [],
  [], [], [], [1140, 284, 3]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [7645, -2524, 2661, -11776, -781, 24320, 1050], [-2651, -13708, -11939], [-14399, -4903, 17507, 10420, 11067, 5336],
  [-18731, 4201, -2592], [], [], [],
  [], [14581, 9398, -7255], [7718, -1310, 4422, -10711, -1296, 25005, -1106], [-16633, 4800, 4799],
  [-13198, -3685, 17960, 11132, 11406, 6438], [13853, 10966, -7243], [], [],
  [], [], [], [8313, -1586, 1496, -10816, -260, 24609, 1366],
  [-17481, 5368, 5245], [-13693, -3452, 18699, 12097, 12554, 6494], [-20074, 4384, -3138], [],
  [], [], [], [15045, 10441, -6949],
  [8994, -266, 1364, -11952, -168, 23991, 2265], [-1680, -13867, -12725], [-14764, -5003, 17612, 10293, 10818, 5160], [13723, 9070, -6071],
  [], [], [], [],
  [], [], [7810, -1742, 3851, -10828, -1322, 24596, -580], [-2508, -14311, -12750],
  [-13583, -3633, 17877, 11012, 11222, 6145], [], [], [],
  [], [], [14316, 9512, -6884], [8735, -1174, 235, -12430, 262, 24168, 3418],
  [-18182, 5782, 5637], [-18823, 3922, -2463], [], [],
  [], [], [], [],
  [8605, -958, 2791, -11987, -903, 24002, 1108], [-14028, -4173, 18033, 10520, 10513, 6081], [16599, 12033, -8195], []]
private def w7 : List Nat := [44805, 77877, 79688, 84553, 79563, 79372, 81341, 79505, 0, 45000, 84264, 74968, 80683, 82419, 78814, 85517, 0, 0, 44910, 77436, 79839, 79838, 83601, 79971, 0, 0, 0, 45000, 85681, 80601, 78595, 82187, 0, 0, 0, 0, 44947, 79874, 78334, 79724, 0, 0, 0, 0, 0, 44935, 73684, 79457, 0, 0, 0, 0, 0, 0, 44897, 73659, 0, 0, 0, 0, 0, 0, 0, 44930]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 7 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 4, 5, 9, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 11), (4, 10), (5, 13), (9, 12), (12, 1), (13, 2), (14, 6)]
private def A8 : List (List Int) := [
  [316, -288], [53, -1385], [-429, -56], [667, -458],
  [-7631, 244, -1253], [], [-9983, -5514, 472], [],
  [], [7053, -6370], [], [],
  [-28321, -714, -6030], [10162, 7948], [], [],
  [203, 50], [], [-13163, -7774, -117], [],
  [-1047, -50], [], [], [],
  [], [4391, 3678], [-21148, -12531, -134], [76, 650],
  [], [], [], [],
  [-39, -927], [], [-870, 355], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-6351, -538, -1835]]
private def B8 : List (List Int) := [
  [], [-17659, -15420, -1155], [], [],
  [-20728, 8402, -16062], [-14843, 12204, 14254], [-28759, 3512, 1676, -7783], [],
  [], [], [], [-17157, 14212, 16430],
  [], [-2241, 20841, 11699], [-25764, 3673, 787, -5800], [],
  [], [-23978, -20877, -1538], [], [],
  [-20751, 7810, -16343], [-2712, 23468, 13133], [-30491, 4010, 1293, -7573], [],
  [], [], [], [-16189, 13834, 15801],
  [], [], [-21738, 8654, -17224], [-1677, -14921],
  [], [], [], [],
  [], [-1915, -16922], [], [-22930, -19949, -1429],
  [], [], [], [],
  [], [], [-24289, 3923, 573, -4636], [-2976, 22026, 12222],
  []]
private def w8 : List Nat := [44990, 92356, 84413, 83437, 79093, 91378, 68345, 0, 45000, 115483, 69759, 81685, 78050, 82866, 0, 0, 44997, 69342, 66108, 105498, 82009, 0, 0, 0, 45000, 107086, 89785, 84821, 0, 0, 0, 0, 44956, 73710, 88597, 0, 0, 0, 0, 0, 45000, 87831, 0, 0, 0, 0, 0, 0, 42798]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [3, 4, 8, 9, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(3, 10), (4, 11), (8, 12), (9, 13), (12, 2), (13, 3), (14, 7)]
private def A9 : List (List Int) := [
  [], [], [-557, -1037], [23198, 11878, 676],
  [], [-700, 1403], [10895, 6825], [],
  [-295, -46], [5860, 2795, 51], [], [-4919, 6724],
  [2757, -774], [-8923, 7016, -1564], [], [],
  [-124, 264], [], [2279, 1312], [-13225, 10128, -2391],
  [3384, 342], [], [], [],
  [], [-13359, 10318, -2376], [], [],
  [], [], [], [],
  [], [-834, -1245], [], [],
  [], [], [], [],
  [4447, 2147, 132], [1195, -1369], [], [],
  [], [], [], [],
  [1915, -529]]
private def B9 : List (List Int) := [
  [], [], [], [],
  [-13492, -1608, 26115, 7565], [22097, 10196, -13384], [], [-19499, -19073, 9011],
  [], [], [], [-18271, -18614],
  [-10159, -1544, 21994, 6596], [-9516, -12669, -24454], [25426, 4254, -2669], [-8880, -11991, -23088],
  [], [], [], [],
  [-11424, -1436, 22574, 6528], [], [26374, 4535, -2849], [-17344, -16902, 8077],
  [], [], [], [-16233, -16525],
  [], [], [19115, 8808, -11653], [],
  [], [], [], [],
  [], [-14415, -1571, 25928, 7398], [19168, 8522, -12015], [-19523, -18892, 9131],
  [], [], [], [],
  [], [], [29155, 5015, -3100], [-8769, -11347, -23191],
  []]
private def w9 : List Nat := [45000, 78740, 86345, 86015, 73807, 81307, 111734, 0, 44995, 80107, 83786, 82513, 87948, 70981, 0, 0, 44994, 87413, 90714, 58977, 85182, 0, 0, 0, 45000, 105470, 90780, 93170, 0, 0, 0, 0, 45000, 78816, 75761, 0, 0, 0, 0, 0, 43779, 82660, 0, 0, 0, 0, 0, 0, 44802]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [2, 3, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(2, 10), (3, 11), (7, 12), (8, 13), (12, 3), (13, 4), (14, 8)]
private def A10 : List (List Int) := [
  [], [], [], [26536, -8599, 10911],
  [], [-8194, 11097], [6965, -12306], [],
  [], [13786, -4470, 5676], [663, -149], [-1292, 1693],
  [], [-15714, 4460, -8215], [], [],
  [], [-6396, 8341], [1645, -2994], [-21009, 6535, -11032],
  [], [], [], [],
  [753, 359], [-11264, 3230, -5651], [], [],
  [], [], [], [],
  [2213, -853, 1720], [3611, 164], [-2519, 3234], [],
  [], [], [], [],
  [], [3012, 2190], [], [],
  [], [], [], [],
  []]
private def B10 : List (List Int) := [
  [], [], [], [],
  [-19385, 1679, -18421, -7577], [], [], [-11070, 20202, -15199],
  [], [], [], [-3917, -7668, -4107, -25477],
  [-22501, 2123, -20887, -8639], [], [-6838, -19982, -15596], [-12755, 4869],
  [], [], [], [],
  [-20961, 1977, -20284, -8361], [], [-5656, -17248, -13202], [-7817, 14490, -10876],
  [], [], [], [-3888, -7931, -4263, -26135],
  [], [], [-2784, -8812, -4510, -25863], [-17778, 1867, -17054, -7032],
  [], [], [], [],
  [], [], [-4123, -8031, -4311, -26740], [-9993, 18150, -13380],
  [], [], [], [],
  [], [], [-6751, -20544, -15926], [-12246, 4545],
  []]
private def w10 : List Nat := [45000, 81916, 85536, 75140, 81232, 110485, 110002, 0, 45000, 98566, 94787, 82768, 68914, 103283, 0, 0, 45000, 95007, 80684, 89709, 73769, 0, 0, 0, 44964, 78545, 79244, 81038, 0, 0, 0, 0, 44569, 88931, 83095, 0, 0, 0, 0, 0, 45000, 110775, 0, 0, 0, 0, 0, 0, 45000]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 4 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 6, 7, 11, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(1, 10), (2, 11), (6, 12), (7, 13), (11, 14), (12, 4), (13, 0), (14, 9)]
private def A11 : List (List Int) := [
  [2591, 3821, 4945], [], [-1129, -1928], [650, 2003],
  [-747, 901], [], [-2737, 600, -10074], [61, 113],
  [], [], [1529, 1514], [],
  [383, -573], [-4711, 952, -17926], [-282, 1413], [-16912, 4484, 8899, -2596],
  [], [], [1220, 2992], [1417, 9785],
  [-2787, 718, -8918], [-441, -143], [-11529, 3230, 5745, -1773], [-2215, 1711],
  [], [], [], [],
  [204, 876], [-19541, 5607, 9960, -3444], [], [10414, 14468, 18919],
  [], [], [], [],
  [-4999, 941, 2907, -221], [-5041, 3815], [4605, 5912, 8995], [-76, -792],
  [], [], [], [],
  [], [], [130, 427], [],
  [], [], [], [],
  [], [], [-651, -925], [],
  [], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [2268, 3700, 21433], [-18067, 23854, 2756], [24670, 5994],
  [-5273, 2856, 26861], [], [], [],
  [], [-1144, 3407], [3100, 4424, 25533], [],
  [17514, -6155, -14182, -12576, -15789], [18356, -10217, -4584, 18991], [], [],
  [], [], [], [1879, 4138, 23582],
  [23882, 5844], [20203, -4762, -16516, -12365, -15659], [-3989, 1994, 20444], [],
  [], [], [], [105, -162],
  [-14456, 19003, 2366], [-13430, -22230, 4173, -3206], [14180, -6007, -11853, -10885, -13168], [16770, -9754, -3662, 17330],
  [], [], [], [],
  [], [], [-13715, -21847, 3389, -3949], [],
  [15944, -8368, -4667, 17382], [], [], [],
  [], [], [-16055, 21013, 2237], [-12392, -21320, 3668, -2547],
  [17190, -3801, -13959, -10465, -13387], [-6165, 2985, 29570], [], [],
  [], [], [], [],
  [-13556, -21407, 3318, -4065], [19202, -7827, -15890, -14591, -17843], [15857, -9305, -2849, 16291], []]
private def w11 : List Nat := [42710, 82126, 72089, 89552, 91146, 96089, 69381, 87771, 0, 45000, 78617, 64914, 84862, 102130, 85839, 100394, 0, 0, 44477, 93218, 82132, 85364, 75807, 90769, 0, 0, 0, 45000, 85453, 93780, 88597, 86211, 0, 0, 0, 0, 43280, 85593, 73469, 86490, 0, 0, 0, 0, 0, 45000, 73924, 59312, 0, 0, 0, 0, 0, 0, 44935, 89422, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 5 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2969836, [81991, 66141, 69640, 72428, 73230, 91428, 82683, 70052, 77256, 69456, 76939, 81852, 62551, 69472, 61830, 58357, 83562, 50511, 76049, 83005, 62955, 69388, 88256, 81171, 62143, 77157, 64580, 83756, 75680, 72730, 70460, 77099, 70258, 76288, 71907, 65197, 87894, 98505, 79515, 76464]),
  (3065372, [69403, 96502, 54706, 96140, 77605, 90264, 85140, 91426, 89962, 102912, 3941, 53550, 104994, 68227, 71593, 90501, 91853, 50530, 58381, 72084, 99863, 97107, 44406, 87197, 91152, 49230, 78920, 78946, 94348, 115128, 71355, 67449, 52365, 76406, 55731, 69621, 105693, 70509, 75071, 65161]),
  (3201593, [102682, 96492, 90204, 72586, 63363, 92017, 59926, 74901, 112038, 83847, 81028, 103148, 76301, 84236, 100352, 58589, 67826, 106777, 103226, 75162, 90837, 68570, 48069, 60949, 122244, 58041, 39914, 64736, 83357, 33494, 75679, 120210, 52888, 82690, 68746, 94970, 78252, 114295, 68295, 70656]),
  (3252678, [93132, 109809, 97079, 71547, 70295, 107899, 62516, 67884, 100426, 102699, 82226, 100329, 49692, 72869, 79724, 70349, 71421, 109332, 103730, 96384, 93532, 84259, 39337, 85818, 103059, 61882, 57132, 62629, 91185, 33536, 81837, 119040, 53962, 73376, 64624, 108599, 79326, 103563, 67067, 69573]),
  (3165948, [67824, 77494, 68536, 93645, 91213, 81332, 94605, 104707, 89268, 103919, 21358, 70479, 101522, 84549, 77462, 87484, 115328, 46618, 41790, 62709, 91522, 95167, 37954, 86087, 94029, 43731, 86229, 83703, 105022, 97853, 75701, 60885, 59566, 98188, 62771, 78543, 110010, 76727, 69715, 70703]),
  (2847353, [91561, 80831, 57520, 92660, 61258, 47922, 75195, 75144, 44858, 51291, 85595, 72864, 53076, 93072, 103841, 45053, 41380, 62373, 43372, 78690, 78296, 82956, 51076, 68552, 72067, 73873, 55481, 67426, 81170, 96222, 103093, 58780, 64808, 51957, 112481, 100359, 80697, 56588, 32476, 101439]),
  (3089398, [78542, 48507, 80143, 99973, 76530, 65946, 72791, 58018, 49920, 86830, 95433, 103548, 74061, 57888, 64809, 101043, 76188, 82015, 117708, 18715, 63767, 86184, 92297, 72661, 70736, 33806, 65501, 87770, 89561, 91177, 64386, 92502, 69796, 73577, 81518, 101708, 86799, 39956, 117888, 99200]),
  (3215430, [69550, 130162, 79612, 60040, 80783, 74135, 98603, 52925, 72110, 97286, 130832, 87036, 96100, 83038, 44566, 82512, 75014, 73807, 57904, 65491, 90343, 41558, 81146, 77154, 106646, 67367, 80791, 114896, 60183, 97321, 87009, 82831, 99291, 94726, 92904, 47164, 84033, 66410, 54690, 77461]),
  (3105055, [45894, 51279, 77641, 65140, 53799, 67906, 71777, 71901, 58602, 85863, 73519, 80099, 94831, 56608, 115540, 98488, 94325, 110808, 75108, 77621, 56041, 66633, 86499, 109554, 80499, 63861, 98773, 70897, 107121, 61970, 86440, 57409, 105507, 37222, 114400, 48912, 71805, 122224, 70218, 62321]),
  (3107926, [83105, 109467, 95675, 70039, 91239, 87197, 68238, 116041, 61475, 55182, 73607, 79913, 99374, 48044, 100900, 78654, 64091, 80259, 82034, 80779, 49862, 92706, 104049, 124137, 73731, 81413, 57188, 42270, 23770, 55499, 83695, 55870, 92823, 108854, 64196, 72317, 83770, 50712, 79830, 85921]),
  (3017293, [55374, 80930, 106358, 58814, 109373, 81435, 79410, 76833, 76994, 70752, 62326, 73720, 84558, 81064, 86698, 48630, 82003, 72460, 85173, 78748, 52298, 105587, 40723, 42247, 72355, 108190, 89717, 125770, 60667, 65924, 77050, 83270, 44379, 67929, 109437, 59477, 34897, 48610, 114317, 62796]),
  (3228850, [62724, 79031, 108475, 71947, 79806, 76603, 57357, 113492, 89679, 71516, 57317, 92562, 51398, 90136, 54887, 91184, 54189, 98942, 73660, 72187, 82103, 89705, 144809, 42433, 67376, 101804, 108361, 70513, 105178, 92667, 71961, 96817, 60035, 87607, 95931, 80026, 105302, 77519, 40460, 61151]),
  (3014345, [45305, 65340, 111077, 61421, 115382, 93398, 87285, 69405, 69236, 81132, 68137, 59563, 80008, 92208, 73255, 58570, 89394, 69037, 91154, 75793, 63874, 112635, 48473, 28377, 82428, 94620, 73868, 98753, 46972, 68477, 77981, 64251, 61760, 85939, 121108, 69744, 29932, 68199, 105744, 55110]),
  (3107967, [87279, 68502, 69550, 92326, 78472, 51405, 75485, 83461, 90757, 71901, 118728, 71352, 102826, 79741, 54111, 89314, 107590, 116310, 101029, 112186, 73587, 54747, 52070, 63912, 47031, 100317, 84059, 41163, 83225, 106841, 87970, 42021, 36349, 80366, 38999, 61919, 69814, 85070, 79751, 96431]),
  (2844607, [94444, 72010, 68325, 101206, 76366, 42312, 100553, 63262, 50915, 60644, 80042, 55107, 56565, 92654, 85248, 48069, 38173, 57849, 52251, 76761, 90420, 83042, 53981, 79259, 65321, 70357, 74058, 47547, 65699, 69429, 103108, 68919, 64136, 41544, 116641, 104318, 81428, 60327, 35267, 97050])
]
private def row1 : MatrixRow := [
  (3050657, [95872, 58391, 70673, 78672, 71939, 89147, 86871, 68725, 70320, 77066, 63618, 92463, 58491, 74294, 73483, 70091, 83548, 59066, 78380, 84369, 65027, 69177, 88574, 81453, 73851, 82127, 68699, 90052, 71847, 77539, 81051, 85649, 76146, 90248, 67714, 61831, 73915, 93882, 72780, 73616]),
  (3146493, [58402, 66345, 62918, 73541, 87140, 106973, 96340, 87687, 101042, 107554, 30815, 68413, 94213, 78316, 82677, 86052, 86366, 52755, 53702, 82381, 91777, 87247, 32392, 102202, 99141, 50339, 85477, 74783, 97021, 112989, 79071, 52356, 53155, 79991, 56691, 84605, 128963, 66287, 74927, 73447]),
  (3286138, [88663, 113821, 80905, 92191, 83238, 75332, 62487, 81780, 93590, 102757, 95386, 105532, 60282, 82897, 102674, 58317, 95102, 115085, 87207, 84202, 90177, 79450, 26605, 66687, 93580, 71732, 42046, 66413, 96742, 22875, 71749, 125093, 65744, 98777, 77432, 88471, 93132, 105674, 69793, 72518]),
  (3190009, [96321, 115981, 57677, 69651, 89844, 92424, 62122, 87348, 103205, 80268, 81160, 101279, 59340, 88468, 76164, 67279, 68352, 108614, 116327, 57759, 87208, 59153, 37642, 60285, 103483, 62584, 36201, 57237, 95425, 34183, 91843, 104077, 65252, 79062, 89425, 99919, 86561, 119837, 78736, 62313]),
  (3136864, [83691, 108110, 81315, 83835, 80784, 80970, 68455, 111504, 70404, 59790, 70262, 61484, 96240, 46642, 94644, 71569, 65611, 75753, 105642, 88376, 44772, 99231, 99426, 116469, 79717, 73876, 81368, 42801, 28655, 52243, 97792, 69659, 101900, 111234, 69902, 69177, 86547, 47937, 83198, 75879]),
  (2803523, [89725, 75316, 71316, 94579, 67316, 47354, 74370, 68868, 55626, 50803, 85495, 73743, 56159, 61956, 95144, 44745, 42189, 67706, 27105, 81980, 83757, 76083, 65236, 80474, 77691, 63437, 54491, 72738, 79095, 86810, 115977, 69885, 50343, 39667, 100385, 97598, 60655, 56558, 38051, 103097]),
  (3127026, [66864, 58555, 93438, 105215, 82699, 76304, 68805, 39282, 43570, 53537, 85725, 109857, 87593, 56232, 73237, 83966, 85393, 87423, 105298, 35059, 65786, 91012, 83546, 64170, 73677, 38590, 72639, 80500, 92768, 99633, 56417, 97128, 90581, 70461, 76988, 82854, 101678, 54220, 117312, 119014]),
  (3176981, [63778, 136464, 88573, 53501, 82065, 81604, 114470, 48649, 67378, 83793, 127248, 75710, 103171, 81094, 43514, 82982, 61869, 63400, 60640, 63665, 93367, 55500, 87375, 77544, 95625, 51739, 91660, 111384, 53642, 91448, 76597, 77277, 97663, 91588, 84153, 52968, 77069, 92818, 53268, 80728]),
  (2991317, [50887, 61271, 76115, 53210, 24355, 62249, 66530, 76463, 61349, 82266, 70589, 86686, 112460, 63642, 102690, 103007, 104469, 97408, 71789, 71234, 56313, 81648, 90899, 102598, 77065, 79422, 88146, 88943, 82194, 43627, 73948, 54920, 82094, 17064, 89777, 69996, 71907, 118683, 66303, 57101]),
  (3214209, [117072, 79359, 95391, 88779, 75380, 44958, 94590, 76508, 99509, 70552, 102554, 65178, 94744, 96751, 57552, 67541, 114298, 117179, 87701, 104879, 69184, 74225, 83653, 58601, 75816, 83246, 93734, 36616, 71630, 116207, 93674, 51011, 47392, 65219, 37289, 62813, 56825, 98063, 98611, 89925]),
  (2956504, [42623, 73616, 86468, 43771, 97339, 90934, 83551, 63570, 81969, 82091, 62844, 83593, 77702, 77998, 79183, 64369, 49707, 68929, 85840, 82712, 43896, 104542, 41347, 45157, 80084, 108881, 87763, 97239, 65457, 72624, 74956, 70405, 39138, 81809, 123459, 67470, 30989, 56901, 122311, 63267]),
  (3166289, [38372, 62204, 91748, 73244, 81922, 72764, 50078, 103864, 87872, 91222, 69900, 80777, 64813, 74588, 55876, 73471, 53314, 88894, 94818, 70375, 110246, 82530, 144557, 52414, 63203, 117725, 94665, 68458, 97284, 90142, 73172, 100246, 45392, 89507, 85117, 85422, 105652, 77276, 30511, 72654]),
  (2998768, [65087, 62742, 76990, 51625, 115052, 117503, 67697, 85144, 54163, 79170, 65981, 67305, 83938, 53455, 78407, 69246, 74604, 80270, 76595, 93899, 72836, 96499, 43331, 31398, 68015, 90654, 97204, 84720, 70707, 85881, 68247, 67869, 69113, 86023, 132405, 65945, 18989, 66485, 106700, 56874]),
  (3042140, [81400, 54276, 82269, 112813, 64743, 81948, 82338, 51571, 57533, 83981, 83745, 114449, 87168, 53226, 53726, 87941, 84676, 103068, 111918, 27707, 76668, 72054, 75582, 71057, 47974, 49960, 56567, 84918, 84615, 93911, 53282, 82542, 93276, 69468, 77135, 92953, 90875, 18824, 99717, 90266])
]
private def row2 : MatrixRow := [
  (2966776, [79587, 67143, 61734, 85885, 76315, 83647, 90240, 65792, 67744, 87867, 74221, 89785, 62501, 67369, 77025, 67036, 90253, 60340, 70248, 85706, 63561, 63923, 87966, 74938, 57464, 74586, 72849, 76486, 72277, 61464, 72600, 84831, 70740, 84864, 64953, 63262, 79301, 85813, 75076, 69384]),
  (3070514, [67517, 75591, 43715, 80477, 109461, 98748, 86876, 113681, 95153, 76607, 33062, 62954, 94624, 78918, 68574, 100222, 107289, 47500, 52161, 46713, 95719, 92145, 32040, 99033, 92995, 51578, 78364, 74249, 99136, 99245, 70530, 55099, 48573, 89579, 62543, 71598, 100005, 84025, 62324, 71891]),
  (3289280, [111868, 115229, 75957, 69140, 72023, 91960, 50975, 66055, 107793, 90691, 79240, 82037, 71622, 75161, 96358, 68691, 79585, 100543, 105262, 97525, 89854, 82997, 61379, 62777, 98438, 37106, 41691, 63980, 88884, 48235, 74834, 120511, 54053, 92548, 98988, 108532, 81993, 115288, 79430, 80047]),
  (3097784, [69315, 50076, 79531, 48234, 52684, 68079, 63263, 82555, 63023, 90165, 61432, 84933, 91351, 71608, 95305, 93536, 107233, 126273, 57075, 73974, 59175, 79536, 92307, 115519, 90938, 80095, 73187, 88411, 95669, 61110, 82878, 62072, 100579, 30380, 115530, 40836, 66779, 103074, 61171, 68893]),
  (3080271, [78781, 108085, 87431, 64734, 85612, 84705, 55859, 119596, 48150, 67683, 71980, 83427, 88577, 45677, 89339, 64404, 61797, 78994, 80174, 82508, 43041, 86602, 90745, 119409, 91941, 87380, 74396, 32267, 29918, 72631, 70243, 61335, 102021, 114723, 70351, 78887, 82671, 54867, 89134, 80196]),
  (2863176, [94874, 85526, 69841, 95582, 81160, 49183, 83850, 66030, 48729, 50689, 66916, 85009, 42678, 77283, 89704, 37750, 41048, 65493, 50327, 78042, 99444, 82878, 69757, 84486, 75185, 66478, 78842, 59639, 83431, 88286, 107386, 61728, 69840, 47181, 95294, 100369, 50695, 59081, 23499, 99963]),
  (3122598, [83664, 45386, 81387, 94748, 68814, 76497, 68155, 43818, 48699, 66522, 88563, 107698, 83034, 59450, 57881, 96650, 88921, 88128, 112345, 25451, 73852, 102046, 73610, 72178, 60913, 45696, 71324, 92974, 86958, 94338, 58144, 98487, 89073, 72899, 82109, 93407, 99987, 40334, 105133, 123325]),
  (3215169, [66916, 123918, 84763, 67805, 79505, 60588, 100062, 53786, 67521, 76347, 136499, 88302, 94525, 88084, 36515, 92262, 68948, 52667, 81233, 72350, 94951, 63922, 74819, 91103, 102682, 51574, 100205, 106319, 72388, 92343, 96883, 87719, 96214, 96405, 87916, 41968, 72371, 82914, 63028, 46849]),
  (3297860, [71217, 67695, 44126, 78679, 86376, 59136, 114185, 87104, 74901, 53156, 83643, 73292, 59161, 82841, 96469, 101127, 67428, 79634, 63567, 118271, 115476, 86506, 98603, 79848, 117483, 118639, 53982, 100681, 102212, 60905, 32815, 74730, 109735, 79668, 57813, 98375, 67687, 70623, 115284, 94787]),
  (3140881, [100479, 69314, 88965, 96430, 81348, 53287, 83140, 84121, 86759, 80247, 105330, 66265, 99986, 87994, 50000, 66638, 95608, 123093, 95962, 110571, 71750, 71565, 75757, 64863, 63526, 77148, 99241, 35742, 76175, 121880, 79909, 51622, 41708, 65979, 24695, 70025, 48294, 95615, 96372, 83478]),
  (3039213, [90289, 73047, 80067, 85890, 68559, 90309, 13267, 43579, 120340, 101756, 79328, 34830, 74271, 95645, 90412, 77702, 79601, 52425, 53222, 46675, 71176, 46771, 78481, 77228, 70632, 109345, 93742, 82786, 85400, 71736, 85536, 69864, 119888, 87491, 52004, 94087, 49460, 68610, 85132, 88630]),
  (3195720, [47978, 78697, 110468, 87146, 64676, 76098, 65672, 104993, 95549, 79092, 62885, 73584, 57492, 93241, 69534, 83592, 63263, 101992, 71426, 68955, 86535, 73986, 138140, 46449, 52971, 105029, 101317, 88707, 76858, 104624, 48593, 102536, 49283, 97075, 106500, 87288, 120356, 69551, 38309, 45280]),
  (3210277, [61196, 141172, 79559, 58374, 71643, 67357, 101128, 58809, 62507, 83177, 129468, 75879, 108577, 81108, 34125, 82712, 70491, 59690, 63458, 71805, 90742, 46582, 80826, 78856, 104800, 61704, 93682, 120663, 70328, 87101, 99565, 95119, 95829, 93420, 89138, 43423, 78018, 82807, 62052, 73387])
]
private def row3 : MatrixRow := [
  (2923818, [84034, 79781, 66528, 79654, 70549, 80155, 74206, 64438, 73321, 77673, 66827, 72131, 67319, 57453, 64356, 65219, 85884, 53929, 76112, 85087, 68721, 60927, 93661, 74451, 64217, 77480, 58007, 77951, 74169, 74012, 57139, 80089, 69881, 77058, 80460, 69833, 79246, 91703, 78238, 71919]),
  (3063093, [73198, 63759, 61947, 92073, 85345, 102916, 89992, 89517, 85508, 104544, 12535, 59509, 113087, 87512, 75383, 83942, 73491, 57390, 42045, 65080, 91524, 91049, 53681, 84539, 126687, 50078, 70655, 70583, 94966, 102363, 75623, 62213, 54573, 87372, 50905, 57579, 110771, 72326, 74892, 61941]),
  (3257657, [58685, 129286, 95371, 54829, 87577, 69455, 101332, 58438, 67065, 79874, 134564, 94814, 93897, 88770, 36343, 74590, 71480, 56908, 63578, 74378, 91565, 54650, 85820, 87187, 107755, 50953, 102524, 105932, 68608, 95623, 86561, 79101, 94717, 94604, 89994, 50402, 82168, 90790, 65652, 81817]),
  (3059827, [53260, 61793, 75959, 48735, 47210, 61683, 65052, 75473, 76184, 101677, 63629, 83880, 89704, 69594, 115116, 76255, 89753, 111749, 87678, 66737, 68228, 77229, 94452, 110329, 85252, 61070, 96093, 87079, 92990, 59214, 71362, 36061, 98285, 28696, 108518, 34712, 64292, 110711, 69783, 84350]),
  (3156678, [65582, 94686, 72037, 75873, 82290, 80296, 62481, 106203, 87059, 66759, 78975, 84217, 98599, 57472, 95508, 63364, 65163, 74151, 94418, 87550, 33032, 93768, 94990, 132093, 86772, 91745, 68918, 38590, 16916, 73812, 89982, 64054, 96963, 106615, 79312, 87084, 96674, 50347, 88290, 74038]),
  (2747780, [88235, 78803, 55917, 93278, 54426, 59233, 74756, 64080, 38152, 36801, 75085, 72544, 39327, 91807, 107446, 49713, 34671, 69320, 41300, 75872, 80593, 88743, 55108, 65977, 76179, 62233, 71257, 69602, 55874, 98787, 106994, 64902, 63210, 47876, 82201, 97272, 67647, 72462, 25940, 94157]),
  (3143704, [87176, 51828, 86058, 93956, 82105, 74909, 71430, 41514, 65624, 52195, 81750, 121360, 80605, 49103, 60395, 98842, 91328, 97140, 108246, 23328, 67192, 81595, 74555, 86286, 63380, 47998, 71312, 101844, 89162, 104863, 61577, 96405, 87920, 65106, 78703, 98318, 93123, 35534, 102276, 117663]),
  (3100955, [80301, 65609, 109440, 87433, 102377, 75868, 18546, 49398, 113626, 91495, 88874, 54285, 82233, 122784, 95303, 88890, 73256, 39189, 49511, 56518, 85813, 49344, 78158, 94270, 49446, 98118, 87462, 65871, 81081, 66458, 80349, 85285, 116808, 69250, 49831, 93461, 50795, 83582, 92211, 78426]),
  (3202326, [72951, 70295, 36668, 64191, 76934, 56679, 112137, 107275, 80254, 60390, 82384, 74892, 42056, 99860, 98719, 118732, 76292, 70203, 84858, 129638, 100783, 64356, 91681, 66949, 110009, 80368, 76500, 94754, 92121, 70537, 27111, 77268, 114105, 69464, 57298, 104948, 57526, 50559, 99349, 81232]),
  (3161715, [72932, 54768, 47718, 63415, 71635, 93724, 111781, 91594, 74077, 52568, 94596, 37585, 64377, 105932, 79788, 98160, 68490, 94224, 80674, 126281, 95798, 63742, 105093, 77399, 103109, 79096, 68700, 99243, 99547, 38330, 50376, 68832, 97991, 68021, 60025, 88755, 85756, 40007, 106085, 81491]),
  (3194433, [82364, 67141, 84784, 107294, 62152, 98349, 33975, 50526, 86664, 106047, 82891, 40178, 77032, 108158, 82019, 96384, 85161, 53224, 51104, 47713, 65293, 66954, 92785, 86828, 62289, 108208, 95502, 68439, 96402, 69055, 114849, 93391, 116076, 93873, 53567, 104657, 38264, 85099, 97441, 82301]),
  (3092761, [58425, 59115, 76730, 51263, 41923, 64831, 78224, 76014, 74741, 102225, 60959, 88482, 100701, 59400, 110194, 88118, 99235, 116887, 75617, 67217, 75956, 77906, 98246, 103109, 72407, 64829, 93240, 84668, 88271, 50560, 88022, 33384, 104400, 21805, 105383, 52299, 67588, 120590, 70129, 69668])
]
private def row4 : MatrixRow := [
  (3004246, [69609, 62933, 63020, 74884, 71333, 92466, 82692, 68802, 70747, 90061, 79191, 90367, 63556, 71731, 68678, 55426, 85457, 54455, 82896, 93673, 74729, 62537, 86668, 83178, 64162, 78485, 77344, 73550, 67231, 73074, 72496, 72426, 69470, 74695, 74270, 75915, 87924, 90160, 81346, 72609]),
  (3140904, [81415, 58935, 82151, 105464, 93382, 75955, 75344, 44750, 44079, 82492, 79915, 113874, 79527, 63980, 65497, 86857, 93639, 88948, 116765, 24289, 70179, 89622, 89951, 66968, 70325, 44702, 69404, 76293, 86579, 103247, 55506, 94015, 99071, 61582, 79856, 92575, 82918, 38265, 102256, 110332]),
  (3170375, [52210, 131848, 81643, 48738, 75769, 72788, 99854, 59831, 69908, 96244, 128753, 88155, 88327, 98948, 36060, 94071, 72045, 65843, 66103, 72841, 86178, 61974, 82016, 81605, 88484, 54755, 85869, 104200, 63060, 99930, 90779, 99175, 101380, 89901, 70149, 49640, 64458, 72670, 43851, 80322]),
  (3099241, [65283, 48468, 78672, 55160, 48692, 56396, 65960, 83913, 76946, 96364, 81002, 73843, 74114, 59119, 101618, 92607, 101950, 105709, 83893, 54790, 77900, 97003, 87332, 127480, 79648, 67303, 96519, 86302, 96330, 55901, 82127, 63600, 99836, 42846, 114101, 40284, 50186, 110186, 67517, 52341]),
  (3153840, [83282, 101245, 89747, 67334, 77332, 90066, 54804, 133111, 60407, 58569, 77320, 73968, 101099, 51096, 90534, 77700, 60315, 72346, 110834, 87334, 53957, 83523, 88887, 132703, 78800, 84793, 71871, 56338, 35132, 58905, 87379, 58393, 83634, 118231, 61364, 77593, 83342, 45068, 73002, 102482]),
  (2809681, [73007, 75358, 97070, 115212, 77150, 47719, 70117, 68968, 34310, 40558, 67818, 64402, 50713, 71931, 82012, 41567, 34993, 61217, 38950, 91809, 87660, 79733, 59843, 92723, 73784, 63659, 48975, 66408, 98412, 88402, 83329, 68803, 69516, 54212, 100434, 79320, 57121, 83301, 39522, 109643]),
  (3103733, [50992, 74128, 108644, 72036, 82002, 68253, 59227, 107534, 82693, 75698, 57299, 82503, 52475, 75957, 68845, 83664, 62963, 106053, 68063, 61696, 100677, 74348, 137722, 38763, 58736, 105261, 102305, 77432, 84207, 89928, 56068, 102254, 47026, 95301, 81546, 92795, 105295, 72871, 38630, 41843]),
  (3039771, [93889, 80193, 96439, 93847, 84078, 82595, 11115, 60984, 123186, 92232, 86786, 44323, 78005, 108883, 89661, 72483, 77218, 43306, 53389, 60006, 85132, 42532, 67174, 73655, 50638, 93433, 104413, 83671, 76428, 62734, 78858, 74504, 115913, 54251, 58426, 82895, 70949, 55027, 100565, 75955]),
  (3258302, [107912, 68421, 93009, 102119, 63576, 66044, 96914, 71375, 91122, 76789, 113655, 65962, 92268, 81409, 54009, 89452, 108715, 131808, 78454, 109495, 75105, 81201, 66518, 73624, 55992, 95733, 101691, 34227, 76120, 120443, 89970, 55028, 45768, 81955, 48432, 74197, 57469, 91961, 96252, 74108]),
  (3191972, [74345, 71246, 44433, 66587, 80961, 74912, 118269, 68467, 80520, 42312, 94077, 56759, 46111, 106087, 85791, 109684, 78837, 82868, 71638, 123002, 110342, 94585, 96621, 83241, 105850, 101913, 58106, 99012, 103282, 40270, 41345, 63333, 98409, 67664, 56496, 96357, 83259, 38391, 95017, 81573]),
  (3257180, [67832, 100540, 84860, 96946, 93207, 79361, 71793, 129498, 83714, 54526, 83704, 74968, 89193, 44094, 96946, 75696, 72846, 73670, 86235, 87046, 33713, 98325, 93558, 120926, 86524, 87668, 72509, 51999, 16639, 68385, 85611, 75328, 113118, 106145, 79326, 90641, 94382, 65620, 86593, 83495])
]
private def row5 : MatrixRow := [
  (2980884, [82384, 73444, 72348, 74916, 69441, 88079, 77388, 74684, 73152, 76416, 70704, 86900, 56094, 65737, 72798, 68044, 88056, 52129, 81577, 88799, 76240, 67622, 77922, 75735, 49969, 79334, 65869, 83663, 67070, 80696, 78686, 82718, 77120, 70559, 69229, 56299, 82076, 91305, 82759, 72923]),
  (3108696, [74773, 70694, 64497, 71975, 81244, 84129, 89099, 117182, 93571, 75502, 16789, 76573, 103454, 86429, 75316, 90258, 79755, 50572, 45948, 50634, 92188, 103552, 44976, 90865, 97984, 46183, 84610, 88128, 100398, 112261, 86152, 77993, 58672, 83620, 42383, 74132, 102123, 79361, 82437, 62284]),
  (3261174, [91234, 120315, 93547, 74958, 49494, 90852, 68949, 81153, 109498, 102473, 74045, 104962, 63055, 88701, 91512, 63166, 60939, 116243, 94058, 86392, 92357, 66266, 32871, 72301, 86936, 55299, 47092, 67913, 91436, 35860, 69187, 119480, 62981, 90856, 87733, 98721, 74334, 101776, 95400, 86829]),
  (3233104, [89576, 98885, 94096, 70826, 77376, 97505, 80856, 77175, 119995, 91278, 88866, 87216, 68875, 85218, 96932, 63973, 72534, 107959, 113168, 81523, 90366, 55580, 50091, 71708, 93216, 44698, 24743, 43818, 93841, 46870, 83513, 120156, 64084, 72713, 81302, 110259, 79797, 108206, 74676, 59635]),
  (2983647, [52148, 72228, 57757, 68135, 91318, 72672, 107624, 112290, 81596, 77024, 20056, 65228, 91164, 83195, 66935, 97270, 93764, 60713, 34878, 37402, 102160, 84506, 24475, 85642, 85251, 62933, 83834, 58802, 88793, 87578, 76958, 80955, 69151, 91830, 43548, 73579, 107772, 83181, 80576, 68726]),
  (2819525, [88395, 77062, 75512, 104024, 65466, 61534, 80756, 65462, 34076, 39819, 70799, 65630, 42968, 113540, 78613, 62603, 42040, 70579, 59293, 86827, 104122, 86541, 54133, 86978, 62612, 59079, 65605, 55979, 73596, 75325, 100854, 44029, 64495, 44729, 113176, 99632, 70410, 56518, 37556, 79158]),
  (3110094, [71617, 45204, 65319, 105512, 90240, 76236, 67000, 37376, 53926, 65174, 94784, 129794, 105331, 58845, 73014, 104220, 84168, 90519, 99163, 31109, 81976, 85745, 89289, 64428, 60146, 53248, 57982, 73960, 85781, 88226, 69855, 98841, 79563, 70095, 77361, 81014, 96100, 33735, 104131, 110067]),
  (2975114, [54943, 58458, 112215, 55621, 100821, 74134, 101710, 62087, 89374, 78481, 55980, 79400, 88560, 75884, 67523, 79941, 54180, 56814, 85198, 87564, 41304, 111241, 50219, 28469, 86062, 97095, 81654, 102640, 58131, 57403, 73460, 63440, 53149, 83415, 116594, 71574, 35830, 69228, 105082, 70236]),
  (3118375, [49391, 73831, 109881, 74981, 76940, 74897, 56239, 104914, 85339, 78950, 70207, 67763, 42158, 64357, 68455, 77610, 61793, 112675, 79362, 58037, 98794, 67874, 136939, 47763, 62184, 106976, 100810, 86659, 75602, 104947, 47791, 97560, 54063, 86361, 82674, 99557, 113785, 75177, 42366, 42713]),
  (2946651, [52095, 68690, 84937, 49456, 122726, 97843, 75429, 78962, 83452, 73641, 70334, 72248, 81856, 73580, 74136, 69194, 65178, 74601, 101186, 73530, 42510, 97166, 38379, 32600, 74685, 98583, 81234, 112670, 71667, 66001, 76191, 54931, 43183, 80322, 110549, 76471, 26728, 66243, 90682, 62782])
]
private def row6 : MatrixRow := [
  (3026613, [85603, 60461, 69426, 72174, 69947, 91509, 87788, 72208, 72565, 77012, 66951, 93779, 59605, 71703, 71796, 60198, 83496, 60112, 75686, 88403, 78132, 58396, 89730, 73839, 61284, 76138, 76239, 79838, 68234, 76534, 84641, 82596, 76161, 85081, 72962, 62070, 79225, 89746, 89244, 76101]),
  (3059837, [52846, 68331, 66321, 60140, 81403, 76016, 95222, 98045, 100325, 97195, 20822, 58605, 96253, 79801, 90715, 89953, 82847, 56176, 48599, 57176, 105158, 89662, 38203, 85799, 87661, 53172, 73833, 70335, 92226, 121660, 85812, 76930, 64797, 88059, 48492, 71108, 112323, 68976, 87528, 61312]),
  (3153786, [86307, 114987, 85366, 72189, 65127, 82570, 70386, 85643, 98110, 92972, 76501, 104046, 64306, 77891, 82896, 66499, 72620, 115489, 91986, 69842, 98157, 69922, 30867, 59146, 82258, 71915, 39777, 62104, 85320, 17256, 80590, 121379, 76854, 75753, 65339, 101646, 86548, 108799, 80440, 63983]),
  (3292626, [93300, 118933, 79631, 68326, 85096, 81297, 58990, 90082, 108253, 96958, 94738, 111199, 57741, 79769, 96927, 56096, 74020, 92175, 106663, 81792, 94409, 81935, 28947, 66873, 81594, 67064, 57823, 62368, 100523, 28060, 89732, 116077, 69045, 73856, 80030, 100292, 95428, 108222, 86190, 72172]),
  (3170410, [78201, 105178, 102960, 76442, 74427, 90505, 61090, 137784, 71947, 55381, 68426, 81076, 100562, 52598, 97771, 97497, 67183, 71263, 97672, 98266, 49315, 71202, 89713, 108721, 75396, 78511, 63694, 44224, 26795, 63740, 88178, 54840, 91365, 116946, 75522, 74110, 82663, 47896, 82391, 98959]),
  (2840860, [83262, 67918, 64522, 95423, 59320, 47640, 83084, 81447, 38349, 48291, 82919, 58690, 51279, 83985, 90405, 56711, 35990, 74622, 39449, 82152, 100071, 78241, 48949, 75204, 51078, 64160, 64247, 59996, 77729, 91661, 105641, 68245, 68826, 66334, 115248, 106915, 53943, 74739, 39724, 104451]),
  (3271152, [120636, 57904, 82824, 104715, 87500, 48041, 103091, 77464, 92155, 82223, 111568, 73485, 115091, 79116, 58965, 71840, 89918, 137280, 81676, 106437, 69767, 74217, 62817, 64275, 62733, 107441, 85633, 48792, 74046, 124127, 75946, 59443, 61389, 74133, 47283, 62136, 77412, 93676, 89529, 74428]),
  (2915829, [59890, 82317, 82294, 51432, 119328, 98476, 97606, 57600, 67835, 52662, 64905, 55027, 104627, 67296, 91408, 69895, 66319, 64666, 101248, 73434, 46171, 88079, 42226, 23644, 66044, 95737, 98266, 103454, 73085, 62915, 67324, 76086, 58198, 84215, 107089, 69226, 29707, 64198, 88653, 43247]),
  (3161816, [64382, 85206, 83132, 83499, 66885, 76456, 49312, 90098, 90736, 86639, 51220, 72343, 74437, 71885, 57098, 82057, 73015, 85263, 90108, 76275, 106890, 93412, 148346, 44722, 71194, 109722, 97439, 73191, 81954, 88745, 56281, 101823, 47394, 84423, 98718, 89222, 97852, 69530, 30065, 60847])
]
private def row7 : MatrixRow := [
  (2976068, [81390, 61295, 67746, 66129, 79632, 88508, 83867, 77634, 73871, 75443, 72507, 90244, 52975, 65976, 63598, 65933, 87423, 65695, 65825, 82325, 65349, 53710, 89239, 79424, 60538, 73634, 72792, 75993, 77471, 73164, 76619, 79989, 71363, 90216, 72279, 71173, 75546, 90752, 83932, 74869]),
  (2986620, [56677, 84863, 63047, 63562, 93378, 59287, 83990, 109459, 92804, 98660, 27830, 59848, 99964, 68426, 82803, 68526, 85155, 41122, 45191, 62958, 91809, 88088, 41706, 87782, 87531, 46071, 85203, 73919, 111210, 103443, 75772, 80221, 61115, 69096, 42640, 67966, 116961, 63197, 90355, 54985]),
  (3353450, [113482, 119779, 82797, 69003, 74901, 95201, 66702, 87710, 104683, 91927, 78595, 101992, 69481, 94138, 90731, 74354, 66919, 102113, 100131, 94759, 76370, 78365, 61195, 57428, 100999, 43674, 43028, 52638, 110164, 46706, 95136, 119502, 66714, 70487, 89180, 104174, 88946, 111804, 88315, 69227]),
  (3086784, [59909, 51352, 69100, 47306, 45725, 69658, 63489, 89732, 70523, 99248, 74442, 78345, 83159, 63075, 108102, 80496, 87801, 125473, 78375, 52017, 83948, 84786, 91116, 109486, 80791, 74242, 89893, 88065, 99620, 55486, 78114, 40518, 102638, 39872, 118321, 29175, 61179, 116084, 74054, 72069]),
  (3067716, [98094, 98091, 95238, 62452, 91009, 81749, 67804, 110259, 69791, 67332, 65543, 52291, 103652, 35819, 83771, 83817, 51933, 76744, 104610, 91266, 66808, 85526, 100578, 118760, 62046, 79395, 54457, 40827, 35297, 42981, 91500, 57029, 100428, 104592, 66403, 70591, 91478, 41074, 86052, 80629]),
  (3206970, [68157, 76542, 30779, 70157, 75904, 73170, 122959, 90184, 74967, 40757, 82572, 54375, 54811, 94567, 102997, 117320, 84910, 84192, 75168, 112479, 99980, 77723, 92968, 67574, 110405, 106341, 72600, 94405, 88128, 59198, 24622, 81524, 109056, 80758, 55670, 97410, 57265, 62350, 90263, 91763]),
  (3144344, [117067, 65275, 87719, 81140, 71879, 33491, 96160, 86411, 86222, 90012, 109425, 71013, 107805, 84390, 55843, 84140, 107956, 107045, 96250, 108305, 70207, 80713, 58889, 55123, 45656, 94151, 106083, 47228, 67433, 104740, 73872, 43840, 47187, 68214, 33688, 74680, 67431, 99129, 73710, 84822]),
  (3131106, [93146, 49398, 89212, 93932, 83642, 101887, 22637, 50806, 102317, 88330, 94608, 50168, 105230, 118943, 102662, 79195, 74635, 45174, 44430, 42568, 74464, 52358, 84917, 81036, 76443, 102236, 88273, 90216, 83072, 60794, 85175, 77576, 102379, 89307, 46777, 107627, 48101, 84206, 74208, 89021])
]
private def row8 : MatrixRow := [
  (3068591, [86083, 68344, 81817, 80409, 73911, 89957, 90030, 83086, 82298, 72898, 65278, 99852, 59711, 79565, 61156, 59101, 91276, 62564, 69344, 84552, 66530, 72367, 99080, 77454, 66867, 70015, 74784, 81186, 77225, 69569, 88373, 76747, 79009, 75244, 69561, 65624, 73508, 84056, 82914, 77246]),
  (3071657, [54483, 92119, 63526, 73335, 70831, 67406, 100171, 83795, 88763, 109118, 0, 59919, 102358, 92094, 77282, 74751, 84310, 51279, 55891, 56842, 100820, 100324, 52190, 94818, 96555, 65361, 59011, 65159, 102286, 118455, 80249, 72036, 61578, 90249, 60458, 62902, 97117, 65331, 101373, 67112]),
  (3245137, [61641, 137322, 76783, 53163, 71366, 89704, 110598, 59418, 83380, 86084, 138664, 82895, 102894, 93775, 31990, 85874, 68982, 64194, 46942, 70085, 79550, 45479, 82619, 82973, 97291, 59652, 92864, 111075, 62314, 100622, 67451, 86287, 86699, 90175, 103917, 62648, 94249, 84060, 50247, 89211]),
  (3155583, [57096, 65742, 69100, 60944, 49370, 69797, 71561, 72465, 62169, 90411, 59355, 83324, 96680, 68869, 121569, 95578, 114062, 116313, 81038, 63969, 69432, 68299, 89605, 114415, 85127, 81377, 105059, 82676, 89507, 54730, 87352, 48696, 98246, 27035, 108984, 52960, 71314, 120290, 63511, 67556]),
  (2970519, [101209, 67445, 92942, 74566, 81146, 66251, 4245, 44092, 126019, 99103, 83097, 59929, 63215, 108742, 78788, 93503, 70017, 34539, 54763, 59137, 67232, 47583, 61423, 86507, 53546, 101688, 94978, 75955, 90115, 65398, 61011, 62268, 115383, 83857, 60373, 83133, 59274, 71214, 77997, 88836]),
  (3304978, [62168, 65318, 29660, 88419, 88649, 48646, 113543, 93198, 90690, 58221, 88335, 71736, 66333, 77580, 94887, 96569, 75177, 74035, 78937, 124049, 107541, 87134, 105160, 63915, 118234, 102346, 69697, 92357, 80459, 59888, 42031, 83142, 128964, 75972, 60017, 103278, 67442, 77756, 104934, 88561]),
  (3210040, [67110, 64049, 51257, 80156, 91390, 83350, 98681, 84657, 63794, 56391, 99444, 54477, 39421, 101689, 81052, 120785, 76596, 84392, 66912, 134444, 106453, 79718, 99100, 88271, 107286, 84074, 61327, 93535, 103354, 56139, 31800, 65981, 89781, 69117, 62372, 94979, 79217, 55093, 113738, 68658])
]
private def row9 : MatrixRow := [
  (2955583, [69544, 57793, 71195, 71210, 64160, 85564, 95126, 70847, 93027, 76796, 80089, 81180, 54983, 74306, 74317, 63260, 82790, 68256, 76408, 81301, 72332, 63513, 87216, 72599, 59273, 66771, 57111, 73496, 62169, 77794, 78520, 78109, 79376, 82476, 72092, 63910, 77656, 85025, 81643, 72350]),
  (3081690, [72211, 52891, 71506, 118217, 80060, 84636, 71366, 61665, 39989, 86563, 97994, 102244, 85157, 56006, 53434, 82335, 78704, 89712, 106879, 8300, 63778, 93647, 86597, 58244, 61220, 50600, 70543, 83953, 87383, 83066, 62911, 92901, 91262, 71899, 69224, 103114, 91484, 41129, 111817, 107049]),
  (3161371, [60636, 133006, 102450, 55996, 73256, 80822, 93222, 53796, 48025, 95959, 128606, 74741, 92046, 91023, 28865, 85489, 72129, 61988, 72700, 72969, 105661, 57303, 77299, 76982, 108915, 53409, 86318, 106980, 55620, 91640, 87117, 72137, 98894, 96337, 84174, 49795, 74834, 81244, 58851, 60137]),
  (3176771, [42759, 75570, 80717, 78303, 84366, 86850, 55959, 92711, 92223, 92066, 68882, 90014, 63175, 75829, 74788, 83316, 57436, 87605, 84514, 78579, 101426, 90477, 147033, 44688, 55855, 111731, 115475, 68886, 95847, 92419, 64742, 100913, 39270, 89375, 87855, 73700, 106838, 63303, 18733, 62543]),
  (3121112, [94699, 62581, 89762, 87913, 87539, 91213, 10556, 58703, 118002, 101276, 85103, 33452, 75800, 121666, 99737, 89157, 83325, 49949, 53076, 55305, 61823, 39726, 77902, 91867, 58320, 90968, 95340, 90600, 83609, 72328, 91129, 83931, 118999, 77332, 53539, 99086, 51131, 69880, 78666, 86122]),
  (3137491, [123806, 74471, 69489, 98101, 95639, 36490, 81927, 83015, 81239, 90850, 102964, 65259, 88451, 82659, 64462, 70994, 95567, 123170, 88262, 102104, 66329, 67068, 64600, 60957, 61131, 94176, 106484, 41796, 76762, 108973, 71119, 56555, 43262, 78733, 36312, 43710, 60253, 98467, 88895, 92990])
]
private def row10 : MatrixRow := [
  (2949699, [81363, 64156, 67673, 57077, 58435, 85540, 87379, 70114, 76317, 67978, 72253, 82943, 72203, 74084, 71521, 71722, 71662, 51904, 89161, 84929, 65336, 68853, 76611, 62123, 60819, 81498, 73349, 64992, 78348, 78127, 75848, 82305, 87995, 72027, 73540, 67440, 89412, 85855, 82633, 64174]),
  (3164774, [85856, 52318, 57119, 99543, 69827, 96392, 104299, 94446, 114141, 102859, 30325, 75732, 114085, 55888, 67641, 92250, 92845, 48527, 54468, 73544, 110263, 115401, 34614, 92845, 80625, 54852, 86851, 88040, 95980, 91142, 81612, 71989, 69489, 106242, 61450, 76764, 89173, 61323, 50295, 63719]),
  (2853253, [103792, 66387, 55720, 103996, 62839, 44159, 76249, 79244, 42245, 39372, 62686, 57049, 53152, 81986, 81231, 64740, 39908, 75722, 62856, 83322, 82006, 62128, 51421, 72598, 72740, 67898, 68580, 87670, 71082, 86648, 123532, 64163, 67685, 60915, 109960, 116497, 63747, 71359, 29275, 86694]),
  (3139985, [87647, 62815, 85082, 106216, 101148, 82806, 70286, 19296, 39262, 73293, 77319, 104056, 69710, 51428, 80380, 93231, 84326, 89374, 116531, 31323, 61216, 96765, 89038, 78544, 67325, 31003, 78422, 91059, 93704, 106679, 48312, 96631, 89044, 64506, 67455, 91457, 101419, 50485, 100437, 110955]),
  (2917463, [35437, 61210, 82177, 52760, 108772, 76599, 75417, 54185, 77280, 87331, 61079, 74904, 73741, 80542, 67462, 83176, 85326, 76515, 81470, 83491, 34109, 104594, 43844, 46334, 93902, 108494, 79809, 107229, 44297, 65324, 81153, 74882, 39781, 81322, 112577, 68829, 35537, 53663, 95824, 67085])
]
private def row11 : MatrixRow := [
  (3111140, [76648, 67697, 73839, 70093, 74545, 91242, 100462, 76668, 69977, 73316, 75240, 77840, 68018, 78592, 79285, 53509, 92200, 65151, 81536, 80156, 67614, 64315, 83371, 72705, 56608, 87633, 71576, 88246, 78723, 79943, 91861, 85585, 85299, 84534, 67223, 75181, 92502, 89005, 82830, 80372]),
  (3212426, [93011, 110175, 79887, 80479, 102846, 78679, 60400, 100773, 82499, 66733, 66970, 56713, 100165, 41051, 95264, 73126, 74889, 83435, 102539, 98936, 50581, 88280, 108279, 129103, 75349, 78285, 48828, 48696, 25338, 66210, 92790, 70901, 98653, 111383, 95438, 75762, 88281, 52957, 78368, 80374]),
  (2736094, [90157, 65095, 76034, 120241, 38396, 53042, 78272, 62833, 31821, 33213, 67277, 49254, 61861, 97529, 97116, 57884, 30672, 67981, 43369, 76885, 72811, 78219, 54921, 66212, 80450, 66473, 59143, 72444, 53673, 73137, 94680, 74596, 52731, 69295, 94593, 89897, 68975, 81819, 34300, 98793]),
  (3096606, [116662, 79345, 69849, 94669, 79019, 49693, 95742, 65521, 96169, 68527, 108718, 70253, 88289, 68272, 60569, 72714, 94800, 123695, 76084, 91880, 68355, 85748, 73980, 63860, 65025, 97989, 97312, 44015, 67038, 116152, 66231, 54674, 48070, 76283, 30891, 61056, 46563, 106268, 81297, 75329])
]
private def row12 : MatrixRow := [
  (2967699, [81941, 76523, 69246, 70138, 57310, 85338, 76716, 68196, 54851, 73245, 73307, 84289, 76251, 70275, 67662, 69427, 92116, 55114, 78413, 83597, 61735, 73761, 80080, 73788, 64987, 93521, 66666, 78320, 71205, 74289, 74445, 86316, 76239, 67359, 65493, 75265, 90950, 87836, 80606, 60883]),
  (3033295, [69229, 71738, 53821, 69956, 78473, 64572, 97088, 107728, 106437, 93168, 48791, 54406, 84703, 75501, 79273, 82976, 87253, 26255, 54010, 48415, 107671, 122003, 46659, 105957, 82028, 42387, 79991, 76634, 103656, 104995, 91835, 72405, 49143, 86987, 48212, 55646, 102170, 68618, 86082, 46423]),
  (2902213, [99136, 79013, 81026, 96051, 68448, 52727, 78585, 66283, 44800, 40136, 75908, 74331, 51551, 81974, 115685, 53252, 50324, 62469, 45512, 92959, 101539, 78233, 50253, 67075, 64513, 59685, 93987, 78610, 49922, 85053, 107892, 72730, 60415, 37577, 100020, 106789, 79949, 56612, 40072, 101117])
]
private def row13 : MatrixRow := [
  (3089465, [98528, 63151, 69253, 63868, 79125, 76231, 80771, 73004, 80057, 75678, 66324, 85021, 72314, 68522, 60750, 63452, 89507, 68356, 75760, 73450, 67644, 68094, 87194, 81956, 82059, 98592, 63391, 93948, 75604, 72534, 89670, 82180, 71062, 76996, 86063, 66432, 88637, 88169, 79292, 86826]),
  (3121105, [87654, 95251, 98769, 67148, 89991, 84279, 59903, 139122, 67787, 47853, 78194, 95501, 99163, 65846, 74289, 66675, 50889, 61947, 97275, 87486, 47522, 91737, 100620, 133280, 90014, 74200, 75392, 35302, 39736, 51701, 80154, 57283, 98256, 106118, 67055, 72283, 76788, 47558, 81864, 79220])
]
private def row14 : MatrixRow := [
  (3030967, [82675, 61435, 78576, 72743, 70052, 93792, 78714, 67318, 66534, 75313, 74735, 75529, 58070, 79362, 71529, 58786, 87610, 55603, 92616, 88533, 68446, 78980, 79674, 72407, 70534, 78462, 65743, 79011, 73975, 84846, 82961, 79132, 88215, 78460, 69284, 61133, 92158, 94319, 74320, 69382])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77166 (40 * (77166 * 77166)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77166 (40 * (77166 * 77166)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77166 (40 * (77166 * 77166)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x0118fff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x0118fff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x0118fff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x0118fff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x0118fff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x0118fff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 77166 40 certificate certificateShape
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

end Mask118FFF

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask10FDDF.bound ψ hψ hmask
  · exact PuritySupport15.Mask118FFF.bound ψ hψ hmask
