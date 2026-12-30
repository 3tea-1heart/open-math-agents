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

namespace Mask1197FF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 5, 7, 10, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (7, 11), (10, 12), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-181, 389, 65, -7, -457], [-856, -971, -2355], [6929, 8816, 1334, 4756], [-290, 479, 64],
  [7470, 2944, 1778], [2763, -5691, 4433, 1872], [-962, 2497], [-393, 993, -1464],
  [-477, -997, -521], [333, 255, -178], [], [2110, 2576, 376, 1302],
  [-361, 577, 114], [-40, 349, 268], [-3005, 4170, -5492, -29, -2585], [171, -378],
  [486, -890], [], [], [],
  [], [], [669, 151, 109], [-5855, 10285, -10689, -353, -5192],
  [-92, -19, 54], [1912, -4613], [-490, -824], [435, -582],
  [282, 109], [-2073, -883], [], [],
  [], [-344, -430, -1226], [1680, 1463, 721, 121], [289, -388],
  [5796, -11890, 9323, 3893], [], [], [],
  [], [], [], [],
  [-263, 215, 252], [-1594, -2497], [-131, 723], [-217, 924],
  [], [], [], [],
  [], [], [], [-176, 118, -212],
  [-2, -3], [-335, -801, -397], [265, 244, -154], [-5039, 8964, -9462, -368, -4144],
  [], [], [], [],
  [], [], [71, 219], [2714, 1048],
  [-1522, -661], [4966, 6102, 1048, 3085], [], [],
  [], [], [], [],
  [], [391, 339, -155], [-3231, 5116, -5857, -113, -2851], [2365, -4799, 3804, 1485],
  [], [], [], [],
  [], [], [], [],
  [1143, -2309, 1845, 726], [-386, 928, -1347], [], [],
  [], [], [], [],
  [], [], [], [37, -834, -216]]
private def B2 : List (List Int) := [
  [], [], [], [5774, 7671, -776, 3738, -27277, -2508],
  [-16492, 7303, -7946, -5907, -21286], [], [], [],
  [-23032, -10990, 1954, -12371, -447], [-7493, 784, -24650, 11186, -7301, -603], [-14038, 3432, -10134, -11950, -18290], [],
  [], [], [10951, 6437, -2302, 6326, -25420, -367], [],
  [], [], [-17059, -4177], [2658, 27750, 5412],
  [13503, 5894, -2602, 7530, -23500, 437], [-13476, 3211, -9659, -11498, -17523], [], [],
  [], [], [], [],
  [7237, -19021, 17515], [8583, -18208, 12149], [], [7587, 6740, -1439, 4619, -24891, -1414],
  [-13730, 2158, -12135, -15200, -18033], [], [], [],
  [], [], [4918, -24664, 10907], [434, 18330, -17079, -10377],
  [], [], [12429, 5802, -2608, 7016, -22661, 397], [-14389, 4822, -9377, -9287, -18694],
  [], [], [], [],
  [16196, -30044], [-13919, -18218, 13698], [-7132, -6406, -23935, 7781, -9432, -31], [-13479, -17497, 13205],
  [594, 20126, -18643, -11338], [8590, -18099, 12098], [2514, 27478, 5237], [],
  [], [], [], [-22217, -13640, 579, -14384, -1260],
  [9176, -19492, 12989], [2751, 26414, 5375], [-7973, 4085, -26090, 13439, -6482, -875], [-15993, -20903, 15712],
  [-200, 18823, -17956, -10729], [4214, 8196, -353, 2996, -28307, -3240], [], [],
  [], [7467, -19558, 18037], [-26445, -6062, 5764, -8922, 1843], [16426, -30462],
  [4915, -24756, 10957], [7015, -18386, 16915], [-19255, -4719], [-6692, -9828, -22853, 6109, -9999, 264],
  [191, 19122, -17995, -10886], [], [], [],
  [], [], [], [],
  [], [-22802, -9538, 2753, -11224, 167], [4843, -24486, 10833], [-7296, -5009, -24439, 8668, -9032, -114],
  [], [], [], [],
  [], [], [], [],
  [], [-24089, -8373, 3380, -10308, 288], [-7050, -16, -23432, 10525, -6939, -455], []]
private def w2 : List Nat := [44978, 80193, 70842, 77129, 72794, 76124, 87998, 77219, 79508, 77829, 0, 44353, 83751, 82591, 74186, 86881, 83240, 60112, 104577, 79679, 0, 0, 44974, 61095, 82105, 74676, 70737, 82119, 83947, 92105, 0, 0, 0, 44909, 82026, 92602, 59166, 86331, 82426, 83222, 0, 0, 0, 0, 44990, 80121, 80379, 100303, 61752, 84336, 0, 0, 0, 0, 0, 44994, 74708, 79903, 82767, 64944, 0, 0, 0, 0, 0, 0, 44997, 79175, 82842, 78192, 0, 0, 0, 0, 0, 0, 0, 44984, 74430, 79325, 0, 0, 0, 0, 0, 0, 0, 0, 44470, 81962, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44962]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 6, 9, 10, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (6, 11), (9, 10), (10, 13), (14, 1)]
private def A3 : List (List Int) := [
  [-508, 302, 71], [9554, 6861, -7096, -746], [2499, -5380, 2876], [-1854, 951, 2245],
  [-2344, -1321, 1415, -9166], [-187, 265], [-511, 388], [-208, 713],
  [2386, -422], [], [1135, -2150, 953], [-1133, 920, 1649],
  [-2506, -1424, 1681, -10275], [-123, 104, -87], [1739, -1516], [15930, -10151, 11049],
  [], [], [], [],
  [-451, -110, 606, -2232], [-359, 233, -20], [7152, 4314, -4438, 414], [-873, -6255],
  [1035, -1103], [9164, -1972], [], [],
  [], [], [1342, 934, -965, -69], [1853, -4265, 2102],
  [-499, 456], [1027, -905], [485, 1781], [],
  [], [], [], [],
  [-961, 604, 1082], [9640, -6144, 6677], [-716, -5055], [],
  [], [], [], [],
  [], [], [-1213, 231], [419, -1106],
  [], [15307, 10570, -10946, -701], [], [],
  [], [], [], [],
  [-234, -83], [], [-3013, -1541, 2317, -12542], [],
  [], [], [], [],
  [], [], [1667, -264], [18255, -11626, 12670],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [1081, -24900, -4715, -5344, 9205, -1170],
  [655, 14541, -7584, 21116, 9624], [], [], [],
  [-21196, -12360, 9258], [-489, 11448, -6949, 21545, 13105], [], [],
  [], [-911, -25589, -1699, -261, 7428, 6369], [], [],
  [], [25277, 9356, -5114, -3511], [2475, -24978, -7395, -8297, 9931, -3834], [-226, 11180, -7082, 20606, 12330],
  [], [], [], [],
  [], [], [18733, 3857, -15386], [],
  [-75, -27032, -3211, -2320, 8480, 4062], [-179, 11394, -7520, 21193, 12764], [], [],
  [], [], [], [13329, 6958, 23281],
  [], [], [-965, -27535, -1181, -1100, 8866, 3602], [487, 14102, -7422, 20833, 9731],
  [], [], [], [],
  [8163, -25038, 21085, -3583], [24126, 8942, -4947, -3334], [-17691, -10172, 7762], [6029, -19160, 15762, -2052],
  [13318, 6743, 22961], [16382, 3329, -13537], [], [1675, -28808, -6117, -6812, 10629, -1874],
  [], [1795, -13207], [6254, -19068, 16100, -2665], [12395, 6317, 21454],
  [23991, 5015, -19519], [24793, 9108, -4809, -3522], [-18278, -10949, 7823], [],
  [], [], [-267, 15115], [-20421, -21832],
  [-253, 15463], [], [], [1913, -14280],
  [7731, -23231, 19778, -3951], [27020, 9992, -5415, -3778], [], [],
  [], [], [], [],
  [], [], [], [-18271, -19366],
  []]
private def w3 : List Nat := [44981, 69759, 74482, 81626, 74940, 85113, 86527, 75289, 85318, 0, 44658, 82164, 72420, 82281, 95898, 63362, 108041, 81752, 0, 0, 44720, 80066, 72853, 85200, 70799, 115606, 89873, 0, 0, 0, 44817, 79552, 82473, 83246, 119829, 81595, 0, 0, 0, 0, 44876, 88100, 92938, 109621, 62452, 0, 0, 0, 0, 0, 44923, 68278, 69688, 87798, 0, 0, 0, 0, 0, 0, 44996, 76324, 99865, 0, 0, 0, 0, 0, 0, 0, 44857, 53107, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 5, 8, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (5, 11), (8, 10), (14, 2)]
private def A4 : List (List Int) := [
  [617, 635, 2099, -2158], [-4461, -512, -1561], [-5460, -5034, -6624], [-6514, -5459, -513, 7981],
  [-785, 3701, 149], [274, 53], [14, 113], [],
  [], [-1200, -1266, -1859], [-8111, -6830, -662, 10129], [-838, 3817, 226],
  [2319, 2172, 7755, -7908], [14070, -3050], [-98, -455], [],
  [], [], [-48, 215, -54], [2957, 2738, 9929, -10121],
  [-7117, -861, -2342], [-1540, -2732], [1823, 150], [],
  [], [], [], [-1952, -108, -853],
  [-3116, -2819, -3745], [19, 145], [14778, -3235], [],
  [], [], [], [],
  [-1677, -1341, -95, 1873], [-40, -88], [-696, -1227], [],
  [], [], [], [],
  [], [], [], [6773, 6432, 22958, -23440],
  [], [], [], [],
  [], [], [], [-19421, -16390, -1604, 24219],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [], [], [21007, 4627, -13974, -9561, -7726, 5111],
  [-11373, 3991, 15765, -14542, 13616], [], [], [20517, -21244, -9624],
  [-12716, 4608, 13469, -14426, 13126], [], [], [],
  [20450, 4475, -13762, -9847, -8597, 5680], [], [], [-12169, 19351, 10069],
  [17602, 5784, -6732, -15414, -7969, 10606], [-10498, 3816, 16645, -14936, 14021], [], [],
  [], [], [], [11187, 4479, -16268],
  [], [19780, 3305, -16073, -5550, -9182, 2050], [-14330, 5052, 13511, -14725, 13169], [],
  [], [], [], [-14405, -20712, -1722],
  [], [], [18056, 5995, -6792, -15393, -6797, 10327], [-14461, 5175, 12360, -14511, 12908],
  [], [], [], [4163, -27016, -15871],
  [14719, -15281, -6894], [2928, -18816, -11060], [-16599, -23707, -2118], [9924, 3855, -14454],
  [-9975, 15834, 8249], [], [27370, 6005, -18407, -12773, -12412, 7029], [],
  [-11546, -16635, -1275], [10032, 4117, -14557], [-14056, 22187, 11549], [14384, -14914, -6741],
  [2935, -18935, -11101], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def w4 : List Nat := [44506, 81631, 74937, 71428, 79749, 95111, 99415, 71756, 0, 44673, 68150, 80241, 71822, 85388, 103513, 88803, 0, 0, 44995, 68951, 77261, 77405, 78671, 99507, 0, 0, 0, 44771, 80122, 103884, 84817, 88027, 0, 0, 0, 0, 44592, 99086, 95380, 70045, 0, 0, 0, 0, 0, 45000, 45469, 61810, 0, 0, 0, 0, 0, 0, 45000, 58251, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 7, 9, 12, 20]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (7, 10), (9, 11), (11, 12), (14, 3)]
private def A5 : List (List Int) := [
  [1385, 675, 259], [-2392, 6489, -1396], [-43, -2666, 5503, -5401], [170, 900, -168],
  [-2284, -2878, -8533, -1803], [-6738, -10671, 2511], [4576, -5092], [],
  [], [], [-81, -817, 1363, -1578], [-330, -1925, 340],
  [-2490, -3199, -9628, -2057], [4033, 1977, 463], [-26, -1], [-1379, 273],
  [-590, 1035], [], [], [],
  [-857, -1216, -3049, -583], [3285, 1251, 839], [-2609, 7104, -1597], [5648, -6286],
  [-667, 1062], [2248, -1552], [], [],
  [], [], [-1015, 2756, -786], [-110, -4802, 9489, -9851],
  [-2115, 392], [-11396, -17943, 4150], [], [],
  [], [], [], [],
  [-378, -1196, 230], [-282, 387], [-306, 76], [207, -309],
  [-390, -1486], [], [], [],
  [], [], [-820, 191], [-348, 689],
  [], [-319, -7883, 15461, -15972], [], [],
  [], [], [], [],
  [391, -1514], [], [-3389, -4352, -12598, -2621], [],
  [], [], [], [],
  [], [], [-210, -815], [-13065, -20559, 4763],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [-13173, 4983, 10904, -2790, 4028, -19951],
  [-16802, 9126, -7444, 15985, -11032], [], [], [],
  [-3718, -5705, -33331, 491], [-16856, 8997, -7493, 15779, -10844], [], [],
  [], [-11542, 9644, 12382, -7521, 7712, -15868], [], [],
  [], [-16865, -12071, 18791], [-14129, 5496, 11775, -3021, 4490, -21351], [-15211, 9414, -7350, 16307, -11832],
  [], [], [], [],
  [], [], [19548, 12802, 8373], [],
  [-13326, 7108, 12342, -4472, 5387, -19993], [-14661, 9311, -7123, 16051, -11719], [], [],
  [], [], [], [-6997, 2738, -26054, -4570],
  [], [], [-11040, 12444, 13687, -10295, 9697, -14392], [-15577, 9477, -7512, 16537, -12030],
  [], [], [], [],
  [-2489, -9148, -23427], [16461, 10771, 7040], [-16224, -11851, 17594], [-2941, -4249, -25613, 252],
  [-1864, -7394, -18905], [-6795, 2653, -25625, -4475], [], [],
  [], [-9116, -10825], [-2253, -8467, -21684], [-6767, 2642, -25371, -4440],
  [23840, 15598, 10288], [-15456, -11098, 17053], [-2850, -4420, -25216, 400], [-13794, 10616, 14651, -7485, 8036, -19898],
  [], [], [5036, -14186], [-10768, -12749],
  [], [], [5507, -14861], [-13946, 27079],
  [-3292, -5219, -30068, 520], [-7725, 3005, -28355, -5000], [], [],
  [], [], [], [],
  [], [], [], [-12028, 23301],
  []]
private def w5 : List Nat := [44877, 78121, 73988, 82989, 75608, 89892, 90307, 106075, 62121, 0, 44746, 80805, 72872, 81611, 84338, 84091, 119928, 80838, 0, 0, 44406, 81979, 73446, 82289, 74046, 119625, 89193, 0, 0, 0, 44536, 69136, 98990, 63903, 107441, 82192, 0, 0, 0, 0, 44917, 83494, 86811, 73604, 87946, 0, 0, 0, 0, 0, 44963, 68262, 72878, 82165, 0, 0, 0, 0, 0, 0, 44877, 75114, 98867, 0, 0, 0, 0, 0, 0, 0, 44964, 54815, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 6, 8, 12, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (6, 10), (8, 11), (11, 13), (13, 14), (14, 4)]
private def A6 : List (List Int) := [
  [-44, -131, -794], [-314, -221, -61, 91], [1380, 638, -434], [-3626, 235, 6439, 2246, -2340],
  [-4209, 9218, -1508], [65, -184], [-386, -62], [817, 637],
  [], [], [], [-265, -111, 108],
  [-5661, -432, 11886, 3009, -3473], [441, -310, 82], [-83, -270, -1647], [-14829, 2306, -2567, -6190],
  [3256, 797], [], [], [],
  [], [], [-1022, 2212, -360], [-131, -257, -2143],
  [-3758, 3305, -7776, 5123], [-350, -8], [-2892, -350], [-141, 795],
  [176, 123], [3153, 989], [], [],
  [], [-1047, 999, -2255, 1467], [-1287, -592, 385], [3582, 860],
  [-475, 1483], [], [], [],
  [], [], [], [],
  [-161, 103, 70, 186, -144], [1871, 178], [-5759, 828, -939, -2372], [3470, 2847, 3104],
  [-124, -281, -787], [839, 1820, 845], [], [],
  [], [], [], [787, 611],
  [-129, 360], [-1113, -794], [2531, 849], [-2371, 1960, -4739, 3126],
  [], [], [], [],
  [], [], [864, 731, 754], [8, 1, -35],
  [2167, 4622, 2171], [-5018, -382, 10855, 2528, -3060], [], [],
  [], [], [], [],
  [], [845, 1779, 841], [-3874, 157, 7206, 2349, -2511], [-5924, 913, -1010, -2630],
  [], [], [], [],
  [], [], [], [],
  [-3201, 549, -588, -1474], [1132, 921, 963], [], [],
  [], [], [], [],
  [], [], [], [-257, -493, -1137]]
private def B6 : List (List Int) := [
  [], [], [], [-14043, 3944, 7219, 14097, 16913, -10131],
  [-7877, -16275, 19562, 7795, -8661], [], [], [],
  [-38960, -722], [5410, -17853, -18222], [-8882, -14393, 18060, 7354, -9678], [],
  [], [], [-11974, 4582, 6366, 17812, 14821, -10064], [],
  [], [], [-17800, 7110, 20073], [-19821, -18872, 2982, -2998],
  [-14611, 3465, 6805, 10983, 16735, -9122], [-12781, -12766, 18092, 7184, -12776], [], [],
  [], [], [], [],
  [-3366, 20373, -17258], [7255, -7705, -21649], [], [-11825, 3951, 6438, 15834, 14715, -9812],
  [-10523, -12931, 17317, 6923, -10847], [], [], [],
  [], [], [1075, -946], [27247, -1958, -9651],
  [], [], [-13673, 3056, 7792, 11951, 17113, -10277], [-11883, -12595, 17612, 6828, -11759],
  [], [], [], [],
  [10451, 17460, 8988, -2815, 17147], [-9045, 7483, -1858, -26242, 2782, -1100], [-20209, -19120, 3162, -3099], [6526, -21504, -21939],
  [-8911, 6420, -1179, -28729, 1125, 659], [25311, -1766, -9035], [8063, -8529, -24037], [],
  [], [], [], [-3430, 21073, -17848],
  [27069, -1914, -9647], [7494, -7933, -22358], [-20416, -21366, 1808, -3789], [5263, -17410, -17862],
  [-9166, 10224, -1932, -23178, 7333, -5388], [-12836, 5272, 5549, 17383, 14624, -8997], [], [],
  [], [11976, 18581, 10176, -3406, 15804], [1196, -1047], [-3138, 19257, -16211],
  [-18438, 7456, 20567], [-39157, -724], [8069, 16026, 6836, -2088, 21379], [-20766, -18727, 3872, -2906],
  [-8812, 11287, -1644, -20846, 9518, -7475], [], [], [],
  [], [], [], [],
  [], [-17257, 7071, 19090], [9810, 16457, 7929, -3045, 17925], [-9117, 9744, -1748, -23898, 6548, -4603],
  [], [], [], [],
  [], [], [], [],
  [], [9199, 16545, 8001, -2316, 18543], [-8517, 7414, -1602, -24863, 3305, -1641], []]
private def w6 : List Nat := [44966, 81992, 82089, 74124, 72481, 80318, 78519, 119819, 44079, 85998, 0, 44995, 66842, 81962, 77704, 57176, 88489, 87826, 81484, 81654, 0, 0, 44694, 82595, 74495, 72540, 75027, 79039, 83786, 90419, 0, 0, 0, 44531, 80145, 83051, 87384, 43310, 119897, 78031, 0, 0, 0, 0, 44993, 84045, 77366, 77005, 80123, 77820, 0, 0, 0, 0, 0, 44950, 78975, 79638, 84031, 79193, 0, 0, 0, 0, 0, 0, 44906, 80560, 80434, 69372, 0, 0, 0, 0, 0, 0, 0, 44769, 75244, 79226, 0, 0, 0, 0, 0, 0, 0, 0, 44345, 81752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44918]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 2, 5, 6, 10, 15, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 10), (2, 11), (5, 12), (6, 13), (10, 14), (12, 0), (13, 1), (14, 5)]
private def A7 : List (List Int) := [
  [-161, -362, 50], [], [-214, 308, -387], [20009, 1225],
  [35, -79, 209], [-380, 3, -1045], [-1416, -20908], [-721, 680, 297],
  [], [], [22830, -850], [],
  [20298, 237], [], [], [-694, -934],
  [], [], [-335, 73, 676], [-25, -87],
  [95, 158, 211], [-117, 94, 45], [-11289, 16418], [-278, -643, -72],
  [], [], [], [1287, 58],
  [-1393, -19752], [-10757, 15604], [-113, -152], [-992, -312],
  [], [], [], [],
  [222, -271, -96], [222, 248, -489], [-944, -302], [-110, 172, -224],
  [], [], [], [],
  [], [-266, 209, -58], [15058, 924], [138, -141, 183],
  [], [], [], [],
  [], [], [2698, -61], [1296, -868],
  [], [], [], [],
  [], [], [], [-135, -58, -356]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [-13161, -9856, 12904, -7130, 17635, 1106], [5396, 20111], [10018, 978, 19812, -17350, -2177],
  [], [], [], [],
  [], [], [-17172, -18464, -15400], [],
  [9947, 1069, 19818, -17422, -1901], [], [], [],
  [], [], [], [-12895, -10210, 12878, -7038, 17679, 1270],
  [-621, 16416], [28812, 8421, -7868], [-3585, 17981], [],
  [], [], [], [-15440, -16498, -13673],
  [-13075, -10018, 12913, -7206, 17582, 1134], [], [9913, 1224, 20070, -17126, -2026], [23155, 6770, -6319],
  [], [], [], [],
  [], [], [-12780, -10133, 12847, -7768, 17550, 1010], [4449, 16592],
  [9992, 1071, 19950, -17223, -2146], [], [], [],
  [], [], [-14451, -15622, -13102], [-15063, -11875, 15118, -9023, 20633, 1201],
  [-499, 14891], [-3060, 15068], [], [],
  [], [], [], [],
  [-12961, -9995, 12863, -7457, 17617, 1062], [9825, 1244, 19860, -17473, -1529], [24526, 7135, -6705], []]
private def w7 : List Nat := [44990, 120000, 79985, 86413, 79975, 79940, 76363, 79966, 0, 45000, 93902, 71852, 99396, 120000, 76352, 119931, 0, 0, 44970, 103190, 79995, 79977, 68923, 79970, 0, 0, 0, 44916, 69299, 87285, 64745, 85067, 0, 0, 0, 0, 44992, 79970, 108849, 79972, 0, 0, 0, 0, 0, 44993, 96799, 79986, 0, 0, 0, 0, 0, 0, 44635, 85008, 0, 0, 0, 0, 0, 0, 0, 44990]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 6 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [1, 4, 5, 9, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(1, 11), (4, 10), (5, 13), (9, 12), (12, 1), (13, 2), (14, 6)]
private def A8 : List (List Int) := [
  [], [-19956, 4985], [1058, -1060], [14345, 8703],
  [], [], [-401, 253], [],
  [], [], [], [],
  [-10460, -23332], [-395, -806], [], [],
  [-297, -128], [], [-10791, -2726], [-301, 187],
  [-8595, 2153], [], [], [],
  [], [-314, -624], [-16028, -4048], [],
  [], [], [], [],
  [4275, 2596], [2223, -2220], [-324, -99], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [-1232, -2758]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [-28211, 1231, 1526], [22309, 16425, -10810], [23801, -13], [],
  [], [], [], [18421, -13992],
  [], [-3418, 5118, 27644], [-3408, 5229, 28040], [25385, -20],
  [], [-21939, -10213], [], [],
  [21847, 16089, -10646], [], [-19792, -28752], [],
  [], [], [], [18137, -13778],
  [], [], [20599, 15158, -9955], [-25258, 1118, 1408],
  [], [], [], [],
  [], [-27486, 1242, 1469], [], [-26910, -12526],
  [], [], [], [],
  [], [], [-17420, -25310], [-2783, 4788, 24914],
  []]
private def w8 : List Nat := [45000, 98844, 78627, 105923, 80014, 75783, 91664, 0, 45000, 87780, 59079, 93244, 87309, 79856, 0, 0, 44994, 90718, 76146, 82034, 73599, 0, 0, 0, 45000, 87915, 106335, 94060, 0, 0, 0, 0, 43749, 75453, 72791, 0, 0, 0, 0, 0, 45000, 87431, 0, 0, 0, 0, 0, 0, 44542]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 3, 8, 9, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(0, 11), (3, 10), (8, 12), (9, 13), (12, 2), (13, 3), (14, 7)]
private def A9 : List (List Int) := [
  [], [17434, -9317], [], [],
  [-16147, 3442], [], [-1378, 105], [],
  [], [-690, -1742], [-12330, 12667], [],
  [], [-951, 949], [], [],
  [571, -451], [], [-394, 416], [14392, 3913],
  [7569, -4079], [], [], [],
  [], [22307, 5934], [-551, 68], [],
  [], [], [], [],
  [], [-850, -2272], [], [],
  [], [], [], [],
  [-3644, 3658], [1009, -843], [], [],
  [], [], [], [],
  [-2450, 522]]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [5804, 12265], [-26929, -2066, -9708], [],
  [], [], [], [-8239, -2085, -28462],
  [-21689, 15134, 9385], [2771, 22823], [3176, 26101], [-26972, -2086, -9776],
  [], [], [], [],
  [-7757, -1893, -27089], [-10496, 38400], [], [-16760, 15403],
  [], [], [], [5619, 11930],
  [], [], [-20795, 14456, 9080], [],
  [], [], [], [],
  [], [-7907, -2054, -27089], [-19500, 13824, 8160], [-18591, 17186],
  [], [], [], [],
  [], [], [-24865, -1838, -8783], [-9416, 34414],
  []]
private def w9 : List Nat := [45000, 100461, 85432, 40763, 106370, 110794, 78718, 0, 45000, 78453, 104375, 75884, 80623, 93480, 0, 0, 44973, 94092, 83790, 68850, 76424, 0, 0, 0, 45000, 93359, 88086, 111305, 0, 0, 0, 0, 45000, 87656, 85060, 0, 0, 0, 0, 0, 43666, 56263, 0, 0, 0, 0, 0, 0, 44685]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [2, 4, 7, 8, 12, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(2, 10), (4, 11), (7, 12), (8, 13), (11, 14), (12, 3), (13, 4), (14, 8)]
private def A10 : List (List Int) := [
  [], [], [], [16831, -4043],
  [-13826, -20483], [], [], [-1237, -790],
  [], [146, -32, -196], [-18526, 5927], [66, 316, 782],
  [-323, 117, 65], [-5972, -21089], [849, -755, -383], [-770, -37, 1214],
  [], [], [-1028, -1549], [-7, 94],
  [-5826, -20157], [192, 132], [-12363, -3399], [-88, -7],
  [], [], [], [-354, 113, -11],
  [-159, 103, -76], [-12569, -3452], [-112, -69, 122], [508, 324, -252],
  [], [], [], [],
  [109, 106, -68], [-509, 52], [57, -49, -202], [29, 134, -71],
  [], [], [], [],
  [], [2200, -393], [-13105, 4111], [31, 255],
  [], [], [], [],
  [], [], [-26, 40, -158], [-99, 97, 237],
  [], [], [], [],
  [], [], [], [57, -61, -150]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [1495, -12786, 27061], [], [],
  [], [], [], [],
  [], [-13790, 16788], [-15604, 3543, -14714, -3400, -13916, 11051], [-2415, -23055, -7955, 4198, 13483],
  [-12451, -18985, 20842], [-14835, -2767], [], [],
  [], [], [], [1255, -10961, 23355],
  [], [-2188, -23273, -7622, 4157, 13347], [7042, 22779], [],
  [], [], [], [-15380, 3588, -15021, -3274, -13918, 10977],
  [], [-15520, 3719, -14908, -3185, -13800, 11073], [-9963, -15007, 16557], [-2347, -23093, -7786, 4148, 13540],
  [], [], [], [],
  [], [], [-18584, 4428, -17264, -3802, -16205, 13183], [1428, -11224, 22754],
  [-12778, -2377], [], [], [],
  [], [], [-11391, 13817], [-15852, 3662, -14477, -3343, -13773, 11197],
  [-2322, -23178, -7805, 4183, 13385], [6044, 19582], [], [],
  [], [], [], [],
  [-15497, 3903, -15009, -3000, -13677, 11115], [-10909, -16455, 18140], [-2214, -23293, -7597, 4145, 13323], []]
private def w10 : List Nat := [45000, 120000, 72507, 105018, 89463, 75099, 120000, 119891, 0, 44996, 89695, 79967, 79985, 72379, 79933, 79891, 0, 0, 44826, 91575, 68057, 64303, 95746, 86639, 0, 0, 0, 44992, 79998, 79216, 79969, 79979, 0, 0, 0, 0, 44996, 111539, 79987, 79985, 0, 0, 0, 0, 0, 44749, 89568, 84054, 0, 0, 0, 0, 0, 0, 44998, 80002, 0, 0, 0, 0, 0, 0, 0, 44997]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 6 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [1, 3, 6, 7, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(1, 10), (3, 11), (6, 12), (7, 13), (12, 4), (13, 0), (14, 9)]
private def A11 : List (List Int) := [
  [814, -431], [], [-381, 476], [],
  [], [], [16663, 19833], [],
  [-425, -2347], [], [404, -419], [],
  [], [26338, -598], [], [],
  [], [], [12771, 15190], [-17387, -15073],
  [-697, -3635], [], [], [],
  [], [-17411, -15093], [20323, -463], [1892, -983],
  [], [], [], [],
  [-257, 268], [], [], [],
  [], [], [], [],
  [-726, 764], [], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [21236, -15277], [1657, -30647], [-20764, -18056], [],
  [], [], [], [-26382, 16700],
  [-14116, -28251], [-19360, 19400], [2881, 20922], [-20409, 20415],
  [], [], [], [],
  [20098, -14458], [-21879, -19037], [1102, 10184], [32257, -3083],
  [], [], [], [-13606, -27230],
  [], [], [88, -72], [-21652, 13713],
  [], [], [], [],
  [], [1386, -26008], [-256, 209], [32866, -3142],
  [], [], [], [],
  [], [], [2854, 20554], [1079, 10009],
  []]
private def w11 : List Nat := [44957, 120000, 97679, 77945, 85782, 72900, 48591, 0, 44715, 78335, 114735, 71255, 70130, 47739, 0, 0, 45000, 67499, 100307, 59606, 88666, 0, 0, 0, 45000, 60608, 99332, 73442, 0, 0, 0, 0, 44992, 65497, 98469, 0, 0, 0, 0, 0, 44944, 114932, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 2 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2806785, [60958, 64946, 47781, 71552, 63127, 69733, 82867, 72642, 57506, 87899, 72174, 59566, 81041, 78302, 62303, 56055, 64108, 85852, 66011, 78771, 73494, 70219, 74361, 60967, 66883, 65348, 78576, 76872, 67030, 76177, 61334, 76222, 61866, 71060, 82148, 65772, 76639, 59500, 93308, 65815]),
  (2623509, [95127, 85313, 53186, 45207, 73792, 72205, 57177, 37733, 83458, 49739, 99313, 68958, 66100, 36372, 52545, 71514, 58145, 34118, 77579, 64278, 111753, 91940, 70829, 67887, 103561, 53405, 78308, 80138, 62041, 41208, 61028, 43647, 70854, 81799, 61883, 28103, 16848, 65457, 74269, 76692]),
  (3063411, [57725, 59173, 96182, 77917, 58369, 48753, 87055, 32174, 80518, 100883, 98206, 79258, 82112, 66758, 74624, 62049, 95201, 50139, 78898, 76608, 98170, 52391, 106192, 68532, 92954, 105746, 65085, 92490, 93354, 63965, 50797, 95334, 99473, 73028, 27250, 61529, 130357, 96379, 71324, 56459]),
  (2937003, [69485, 46155, 91424, 59022, 43097, 76296, 54254, 49012, 71406, 92157, 83674, 73216, 78793, 73870, 72989, 47184, 85321, 44218, 78656, 94997, 86148, 58731, 111959, 66706, 71799, 99889, 73225, 81206, 94566, 50912, 51603, 99720, 119434, 54263, 25162, 77704, 120071, 94159, 61680, 52840]),
  (2700267, [74680, 108446, 56065, 59306, 84149, 74524, 56858, 27369, 64053, 46251, 88802, 84591, 91808, 44771, 57663, 59661, 69138, 63677, 94229, 66133, 123261, 73101, 74120, 63198, 91364, 33397, 78758, 56353, 52397, 56193, 70833, 60038, 82062, 89470, 63523, 44442, 17227, 82654, 54254, 61448]),
  (3016465, [88388, 84785, 61426, 53308, 53440, 59825, 72739, 62769, 97344, 49090, 57420, 68075, 80177, 91914, 76411, 117158, 64787, 77954, 74378, 36261, 93960, 87816, 44951, 105623, 45291, 101889, 107956, 57461, 74601, 129031, 33241, 69609, 101387, 79266, 98395, 59192, 85805, 80935, 77584, 54823]),
  (3142468, [74805, 85696, 36587, 48263, 95871, 49730, 95684, 65426, 84916, 74282, 98434, 90437, 26660, 94865, 61631, 81745, 123960, 54024, 70633, 90955, 69954, 71052, 89372, 85453, 50037, 56509, 86465, 86191, 98526, 89120, 92667, 98126, 67494, 91109, 73108, 126450, 59609, 59134, 80624, 106864]),
  (2980633, [97818, 58263, 88600, 123410, 81102, 79543, 52709, 101458, 103742, 36417, 65444, 80027, 108423, 54431, 70647, 49201, 90392, 67800, 27208, 70178, 54192, 68949, 65132, 57507, 92943, 67741, 90158, 82317, 94316, 93925, 46303, 102977, 44747, 66445, 69298, 97685, 42112, 93090, 86354, 57629]),
  (2987177, [101194, 99706, 58294, 91823, 95753, 54043, 89775, 86681, 51291, 94166, 49410, 41588, 95508, 52529, 82382, 95114, 93040, 83159, 65548, 70144, 79287, 70643, 105221, 106397, 61060, 59928, 41580, 86560, 38075, 47401, 58691, 54426, 84870, 38887, 92484, 105636, 82608, 91520, 41911, 88844]),
  (2914400, [88135, 90818, 103039, 101107, 59187, 71355, 70911, 72860, 66884, 57564, 60617, 104917, 71750, 93866, 73479, 67937, 35605, 80467, 106293, 48471, 64953, 86914, 98223, 74954, 48843, 74093, 75108, 68801, 103406, 28416, 54173, 35692, 50467, 104335, 72120, 101302, 93837, 20166, 69132, 64203]),
  (3170956, [83522, 61493, 76736, 103289, 40789, 107594, 93261, 106980, 73386, 122696, 78520, 89594, 79094, 63316, 103076, 60939, 93527, 76692, 92357, 28805, 89568, 40333, 63326, 55518, 70861, 102187, 81107, 50450, 70781, 66043, 130490, 83920, 96324, 100738, 92074, 48771, 45085, 78890, 79059, 89765]),
  (2957067, [42164, 26998, 70110, 58382, 95523, 61129, 90876, 110441, 86763, 39838, 103453, 79616, 70383, 86073, 59777, 55887, 39836, 88874, 115959, 87879, 53142, 88415, 56840, 79729, 98559, 55852, 13149, 96262, 79311, 84065, 85429, 69846, 108135, 75005, 111742, 74506, 68402, 95407, 41378, 51932]),
  (3044213, [102501, 64967, 57164, 111473, 50357, 92020, 94724, 80988, 108771, 88429, 63488, 61500, 77205, 83024, 93487, 67028, 97112, 81566, 103240, 71072, 49736, 35258, 40103, 74007, 74194, 102229, 74930, 39729, 65313, 29073, 118033, 96223, 96144, 84341, 79657, 35281, 57820, 65732, 87408, 88886]),
  (2675837, [55605, 94492, 95100, 34131, 89400, 71446, 74270, 72088, 34329, 65488, 38794, 67546, 92354, 75710, 69262, 54290, 91308, 70082, 66685, 50924, 67353, 85580, 36178, 56548, 64192, 106063, 39927, 74715, 55211, 96244, 104317, 92513, 31183, 64055, 32407, 64724, 75740, 51669, 27424, 86490]),
  (3014206, [102756, 88552, 61378, 49946, 62622, 61756, 66794, 62394, 99750, 81212, 67786, 60966, 76553, 104210, 88392, 100023, 62966, 71020, 79175, 60549, 81758, 68339, 51588, 81813, 53609, 103946, 98424, 57634, 72570, 143799, 55730, 34128, 84993, 68399, 96113, 71053, 76416, 98159, 65656, 41279])
]
private def row1 : MatrixRow := [
  (2904102, [63648, 61843, 69813, 79665, 78516, 78708, 94316, 83528, 59490, 80378, 87107, 51264, 69689, 72497, 70531, 62358, 72816, 90546, 71294, 83039, 76669, 62757, 76417, 53530, 69582, 62771, 90666, 76304, 78603, 72303, 55069, 66063, 68262, 81505, 68943, 62636, 77774, 71925, 74992, 76285]),
  (2591241, [109949, 85925, 53384, 61942, 79888, 91907, 43334, 39652, 58980, 38138, 95853, 78623, 71042, 32751, 45642, 52588, 68855, 44856, 87826, 57981, 124209, 65223, 56656, 54779, 78820, 28554, 69318, 68519, 46206, 61362, 76690, 50789, 75445, 64669, 63223, 49673, 49243, 92629, 63062, 53056]),
  (3040326, [59866, 58396, 76445, 71650, 46279, 72644, 60730, 43928, 71808, 84598, 79255, 84671, 80817, 98965, 61922, 64112, 101453, 69140, 96521, 81023, 88961, 57484, 104055, 80747, 117676, 107260, 67077, 94407, 64946, 64804, 49659, 104424, 110835, 67079, 14755, 81438, 115584, 73122, 78025, 33765]),
  (2906215, [63249, 59606, 81655, 39541, 48861, 58052, 63530, 56800, 80843, 99046, 81842, 98216, 77707, 75449, 58965, 31722, 94114, 46664, 65870, 81759, 75801, 65140, 98113, 74056, 88962, 90415, 67014, 78880, 74006, 50911, 43911, 105151, 123654, 67547, 48743, 69793, 131755, 77751, 69866, 41255]),
  (2916913, [90242, 103836, 108537, 110212, 65723, 71141, 60874, 74543, 57478, 60964, 85600, 95270, 79941, 74633, 80975, 64218, 20818, 70155, 93080, 68594, 52310, 80338, 72875, 89034, 50570, 80752, 92993, 70320, 96107, 31915, 67181, 52802, 71135, 101885, 74838, 101372, 74898, 6022, 47030, 65702]),
  (3123312, [95842, 100270, 64151, 54204, 59961, 48586, 72417, 91654, 82636, 86092, 82283, 69764, 82014, 79904, 89510, 110998, 67666, 65724, 88757, 44174, 89911, 87971, 48371, 92820, 46656, 111053, 109730, 55228, 76845, 142718, 43800, 57378, 71046, 96614, 88943, 47953, 97189, 98873, 82342, 41264]),
  (2989697, [82099, 90354, 42723, 47261, 79196, 32553, 53762, 74610, 85393, 76928, 76168, 86059, 37667, 90847, 63089, 85331, 116318, 74951, 71938, 88170, 86424, 52984, 50871, 62005, 35100, 33213, 81147, 90403, 105729, 69283, 97721, 103176, 66557, 95927, 68038, 122645, 68564, 68944, 77740, 97809]),
  (3041649, [71491, 53752, 72901, 110383, 89023, 67859, 55203, 95967, 108067, 41574, 47612, 91866, 114113, 72772, 88642, 36471, 108514, 79373, 32721, 68887, 72866, 102006, 79982, 71868, 90923, 74425, 104920, 93920, 82938, 85648, 60288, 76293, 46108, 53492, 75312, 96040, 39489, 80725, 106616, 40599]),
  (3117439, [102492, 95076, 77073, 74956, 83543, 71724, 101111, 88726, 70916, 90504, 68622, 56464, 91290, 53603, 96762, 96910, 78941, 104170, 42876, 69589, 104808, 81464, 110894, 111761, 73310, 66169, 30738, 88073, 44162, 37703, 47180, 72605, 85800, 30693, 108273, 96698, 85257, 75387, 51351, 99765]),
  (2644062, [62916, 70262, 98127, 56108, 61203, 74143, 61016, 48790, 27260, 53690, 54800, 46566, 115973, 82642, 82922, 70521, 73163, 71632, 33671, 60900, 58763, 84143, 60372, 59010, 42719, 86579, 56088, 88583, 69384, 85564, 127431, 97165, 25607, 65467, 39573, 35216, 90665, 51369, 28041, 86018]),
  (2947355, [52910, 43020, 120381, 86503, 106359, 101494, 65112, 47088, 41785, 123394, 85817, 89058, 40413, 107524, 67983, 110768, 80260, 33591, 64619, 80707, 59781, 85750, 38987, 73618, 82232, 56825, 59745, 46115, 48780, 89879, 58341, 74568, 73096, 49484, 88090, 87444, 57298, 74947, 106600, 86989]),
  (2906259, [47541, 81986, 106885, 73218, 99146, 77985, 73823, 45783, 62640, 130185, 96654, 68458, 85545, 75590, 58047, 97925, 67645, 57096, 80897, 75201, 31628, 104738, 53619, 68189, 61027, 65008, 55175, 22332, 60941, 78773, 58716, 68941, 77947, 40694, 48495, 102286, 52431, 88361, 110230, 94478]),
  (2912399, [115960, 63469, 39792, 91279, 60213, 96204, 103940, 72828, 108330, 103548, 20412, 76034, 67410, 74719, 63810, 44522, 93312, 77531, 98861, 81918, 34746, 59561, 65136, 68396, 70016, 91352, 77645, 40890, 52947, 45920, 107893, 75293, 88014, 85324, 82972, 46039, 44324, 76472, 64860, 80507]),
  (3076148, [66370, 75471, 20759, 41948, 82026, 55333, 80122, 71049, 67833, 72894, 78014, 108773, 51718, 77231, 86811, 115177, 106454, 50320, 60024, 88083, 79131, 59278, 72875, 52373, 56049, 48869, 83485, 95110, 118223, 81152, 102110, 83679, 87490, 91582, 75698, 114769, 64916, 57711, 84883, 110355])
]
private def row2 : MatrixRow := [
  (2882877, [49176, 79825, 50403, 75522, 76596, 82956, 87287, 82237, 49644, 84223, 77948, 61103, 65432, 87474, 68073, 69475, 69498, 90737, 70978, 74871, 78880, 74879, 82202, 68978, 71763, 72590, 77670, 74953, 72782, 67858, 67709, 69874, 65358, 72607, 63369, 69635, 61210, 78467, 82554, 56081]),
  (2659234, [71341, 91241, 68502, 71227, 74527, 71681, 53418, 28484, 90621, 46323, 92052, 69075, 72916, 42053, 50838, 29330, 54163, 46237, 66128, 67766, 123684, 96417, 59941, 84201, 72979, 32242, 91684, 68750, 45331, 42485, 84619, 65329, 88568, 94139, 66338, 34788, 31391, 79337, 64648, 74440]),
  (2919840, [76072, 64694, 72554, 60810, 41163, 54265, 49866, 48581, 65967, 105004, 79257, 90305, 64606, 75487, 63365, 65916, 91360, 40598, 81861, 79642, 71486, 59351, 112656, 64759, 116991, 107042, 61339, 93335, 95338, 68204, 52336, 103716, 107519, 63714, 28069, 69145, 102569, 66788, 58851, 45259]),
  (3013527, [117502, 93471, 77722, 79821, 92844, 45443, 84660, 104149, 69537, 113007, 59596, 35949, 81656, 39651, 87778, 98161, 72831, 84745, 42930, 86004, 108910, 79485, 99866, 98978, 70598, 66396, 30008, 71273, 65490, 32060, 57440, 63055, 79364, 39190, 107295, 80645, 81335, 78233, 50572, 85877]),
  (2906083, [108362, 87980, 101401, 103510, 75868, 52559, 62959, 79575, 52460, 58437, 79586, 105460, 72555, 99786, 68352, 80552, 42564, 80123, 99399, 56468, 48189, 83251, 93732, 70820, 53364, 71601, 83445, 64114, 82055, 31202, 61768, 43980, 52649, 118101, 64173, 100359, 87087, 23714, 54506, 50017]),
  (3128225, [84351, 107830, 48383, 72715, 54616, 61438, 51586, 68713, 100063, 78133, 81749, 66918, 96370, 93833, 89423, 112307, 67957, 75450, 87570, 61636, 80342, 97374, 41023, 94167, 34248, 98652, 100832, 93758, 63135, 129490, 52017, 55497, 86669, 74846, 90062, 55333, 102034, 89860, 82398, 45447]),
  (3018206, [57234, 75324, 50961, 32590, 87981, 52710, 64213, 70510, 96678, 73139, 68025, 68297, 42310, 99496, 69175, 96914, 121827, 54892, 62062, 89555, 89984, 57492, 75898, 59945, 38113, 29051, 89643, 76929, 117220, 71700, 110204, 90601, 96956, 103069, 83276, 114755, 61426, 51398, 71956, 94697]),
  (2975177, [76120, 62974, 85958, 109076, 91229, 84512, 53514, 116517, 120817, 28786, 73885, 62761, 95143, 67843, 79872, 48980, 106225, 60896, 34509, 46663, 48610, 85396, 83353, 53525, 80792, 82668, 93729, 101442, 77079, 67560, 53573, 94297, 58592, 43949, 64700, 91701, 50125, 78891, 105851, 53064]),
  (2998787, [36318, 105257, 91527, 73129, 56634, 98507, 38464, 74054, 73844, 39922, 53265, 71892, 22052, 22246, 93603, 81667, 50928, 93994, 77865, 108309, 54484, 59455, 113310, 84565, 109382, 79445, 82006, 54883, 63391, 90341, 116799, 67960, 46587, 71596, 98773, 70904, 113182, 89444, 86371, 82432]),
  (3079445, [106873, 58257, 62017, 94055, 37486, 97214, 109235, 73808, 101485, 112011, 43848, 78726, 71393, 91743, 82052, 52777, 108335, 94558, 106517, 42003, 64842, 28282, 45175, 61790, 87252, 104010, 76101, 49985, 52122, 53660, 117207, 79267, 87858, 99035, 100306, 48759, 42340, 76790, 86543, 93728]),
  (2929413, [39534, 14089, 69339, 56082, 86246, 48859, 86486, 120511, 87813, 48207, 105829, 80053, 101140, 75192, 66741, 59629, 55249, 79235, 110979, 100953, 58227, 85193, 55609, 91699, 91047, 74126, 29163, 58190, 90837, 78539, 79390, 70676, 64023, 83455, 84505, 60674, 68849, 97306, 30402, 85337]),
  (2929079, [75486, 43973, 92017, 80396, 89511, 89260, 89388, 40873, 55181, 88675, 64551, 92237, 65352, 68596, 59805, 130187, 59863, 56729, 67489, 81126, 41315, 118194, 43492, 58065, 86769, 62204, 56111, 37632, 64214, 85131, 59979, 72275, 86372, 49096, 47433, 92288, 59993, 83171, 130879, 103771]),
  (3044593, [73862, 60721, 91729, 109775, 96775, 83843, 49289, 108375, 106372, 38518, 65893, 72894, 122184, 76213, 94622, 52229, 108950, 64790, 41041, 60169, 63869, 71538, 90208, 44130, 95192, 75898, 88312, 79132, 93440, 86112, 50821, 87622, 60713, 50700, 75930, 91639, 40089, 73559, 100437, 47008])
]
private def row3 : MatrixRow := [
  (2749789, [59074, 65548, 52783, 78971, 60091, 78271, 76932, 69443, 60752, 81997, 72298, 59514, 64549, 56465, 72044, 75315, 64501, 87014, 65478, 69914, 69897, 66634, 68665, 49871, 71499, 62488, 78010, 82522, 76339, 75815, 58087, 72157, 71701, 63759, 83754, 74372, 68131, 60158, 72781, 52195]),
  (2692289, [69298, 100147, 55756, 64692, 90257, 70245, 38756, 40454, 68588, 49405, 101562, 60111, 75549, 64214, 60353, 51809, 62674, 38620, 94522, 51927, 123757, 75332, 67763, 70846, 94560, 31428, 70499, 77619, 62606, 49026, 55939, 57841, 55131, 101128, 61803, 31136, 38989, 89026, 83848, 85073]),
  (3149282, [94432, 71339, 81048, 106593, 92703, 82424, 55863, 120475, 92787, 51241, 63430, 87067, 130413, 66982, 80866, 38576, 102389, 65524, 40493, 80638, 67841, 83590, 80423, 54971, 98324, 64704, 93216, 73542, 103539, 96071, 49862, 82796, 44382, 71493, 72612, 93917, 49578, 92238, 113299, 57601]),
  (3050645, [109402, 76304, 62914, 90441, 75356, 46957, 82751, 89483, 58799, 94986, 56157, 52647, 103816, 40138, 56076, 99946, 92419, 107643, 50165, 88551, 106632, 90727, 115651, 112076, 67524, 76536, 41411, 81406, 47102, 44576, 69993, 47375, 82059, 46603, 90916, 87380, 79988, 85335, 46407, 95997]),
  (2943595, [92270, 90644, 80393, 106258, 84272, 62371, 82681, 71235, 69200, 61266, 85825, 101213, 76763, 99445, 75018, 77363, 19066, 75820, 76979, 62335, 52156, 81435, 95585, 53973, 70622, 94928, 88171, 60578, 84180, 29203, 76520, 27754, 53442, 115127, 62883, 105905, 97742, 16368, 56300, 70306]),
  (3065962, [97450, 101162, 78219, 33146, 49541, 59498, 73054, 69010, 102599, 67155, 76042, 83229, 80718, 73698, 62080, 107579, 60554, 74326, 81141, 42715, 79558, 77642, 57460, 92936, 36560, 120464, 111123, 65536, 79623, 118171, 30601, 78164, 79596, 86339, 116796, 55379, 78159, 90296, 78976, 59667]),
  (3098171, [88686, 89650, 59704, 49230, 71651, 57101, 68970, 90919, 74565, 79979, 100373, 77228, 18469, 89617, 64865, 86657, 129541, 56415, 62715, 96675, 85128, 53350, 50327, 79771, 51350, 37032, 84788, 98274, 102713, 88255, 98842, 111283, 70959, 100244, 72008, 130031, 65567, 44924, 64280, 96035]),
  (3048854, [56947, 16772, 74366, 65710, 94880, 73814, 86099, 91721, 74079, 53246, 121571, 82737, 71312, 106176, 92564, 55409, 29521, 74269, 99804, 92049, 64880, 74502, 62756, 107124, 91843, 62902, 13488, 101870, 86766, 96344, 85600, 80530, 86605, 68978, 124195, 69811, 66497, 81331, 42732, 67054]),
  (2713760, [75093, 73666, 108378, 32171, 92846, 64139, 95459, 46067, 28929, 65327, 33890, 78412, 96062, 62242, 85546, 66108, 91883, 86707, 46255, 48381, 62072, 93436, 37138, 61576, 49746, 94995, 49545, 102549, 65429, 95966, 112320, 78904, 35674, 74792, 35638, 37505, 83865, 53750, 47020, 64279]),
  (2873902, [26659, 100397, 78631, 83744, 69604, 86938, 51043, 86780, 86244, 16959, 35260, 57391, 44669, 44675, 86432, 74268, 60046, 77584, 88862, 109416, 80134, 47148, 91932, 63347, 69008, 74453, 72617, 33336, 44740, 100099, 106495, 68874, 76773, 55843, 64082, 76567, 105601, 80714, 101142, 95395]),
  (2918847, [52058, 37361, 57128, 56291, 92524, 41789, 99892, 94952, 93340, 61186, 124624, 71685, 67122, 91930, 73892, 57968, 29380, 80598, 97644, 80878, 36242, 91075, 92368, 90558, 78550, 69145, 32479, 71891, 85443, 103976, 86292, 92081, 78627, 58255, 73457, 63987, 48459, 96374, 40557, 66789]),
  (3045952, [96499, 82936, 74830, 81272, 97697, 56239, 95954, 113457, 53364, 97623, 50131, 46440, 98617, 63212, 65036, 111143, 79485, 84200, 53278, 60919, 97796, 66112, 115085, 112370, 77477, 44230, 49097, 83733, 49785, 42324, 55857, 62019, 88833, 52176, 95560, 65862, 88746, 82488, 58983, 95087])
]
private def row4 : MatrixRow := [
  (2833089, [72626, 65365, 59972, 73301, 53746, 81946, 89838, 77178, 44587, 77573, 80033, 53123, 61974, 74041, 59753, 61606, 66097, 87505, 70922, 77515, 74084, 74359, 81685, 59235, 64664, 73639, 85069, 79033, 68219, 71798, 64466, 67196, 64864, 69887, 75953, 80041, 68501, 75589, 82012, 64094]),
  (3142409, [70528, 82162, 54900, 71191, 92495, 32078, 86927, 74642, 78858, 67756, 84206, 90474, 31086, 91272, 67021, 78858, 114424, 72706, 68273, 97881, 108237, 66614, 61482, 78823, 45226, 41881, 102411, 79378, 96119, 88197, 104355, 93470, 81026, 81712, 55195, 129988, 71384, 66808, 69862, 112503]),
  (2906191, [79786, 54663, 80203, 97400, 73074, 79525, 64964, 92825, 104367, 20178, 51655, 81496, 110180, 63919, 74306, 49104, 115142, 63561, 33382, 63014, 52702, 90890, 78262, 47459, 96597, 69958, 82722, 63442, 86141, 96602, 40310, 93716, 48086, 46790, 93014, 102600, 43978, 67781, 91017, 61380]),
  (3020690, [88886, 95797, 63152, 93141, 100751, 52955, 81461, 77248, 76787, 94758, 66939, 41975, 99364, 59291, 58588, 103158, 78981, 78051, 54292, 72378, 71735, 65845, 125957, 116009, 61477, 70906, 39875, 89704, 49093, 50161, 56905, 74582, 89014, 31142, 112231, 86485, 69007, 75901, 50414, 96294]),
  (2775024, [90568, 92399, 100471, 94060, 70612, 77296, 83838, 87848, 64913, 58794, 63856, 102527, 74702, 85010, 77045, 73239, 17209, 41433, 74413, 62251, 60143, 59476, 70255, 67758, 60390, 74039, 65021, 56318, 112182, 27276, 63626, 36373, 41924, 90088, 61706, 102761, 98141, 24327, 51270, 59466]),
  (3027674, [92911, 81751, 56678, 57503, 50050, 54073, 57367, 65349, 98933, 67847, 79445, 68338, 87168, 102140, 98053, 126842, 61613, 70892, 83592, 57286, 89357, 61989, 47379, 93940, 30886, 116289, 114018, 81066, 72490, 112236, 55707, 47903, 70639, 69733, 89605, 53669, 87608, 98784, 77726, 38819]),
  (3007098, [69767, 51703, 125223, 101487, 87600, 102674, 54043, 47832, 51727, 115224, 94182, 85133, 60868, 81951, 73784, 112953, 66047, 50652, 71500, 113311, 42703, 104528, 31605, 66364, 62233, 52661, 78945, 42766, 65506, 67447, 58919, 77381, 96309, 44366, 60744, 70380, 53376, 94663, 117160, 101381]),
  (2961761, [35255, 87212, 78653, 65383, 79435, 84692, 52808, 70513, 98434, 58519, 56772, 75153, 23069, 43543, 96775, 84893, 62873, 95569, 53734, 83541, 53435, 73305, 104605, 60809, 117314, 60130, 96907, 66367, 47212, 72496, 125885, 42164, 51790, 76047, 90099, 65758, 122855, 103459, 77094, 67204]),
  (2794220, [70667, 75036, 83248, 37345, 77375, 95564, 93985, 59206, 53715, 67240, 29167, 52434, 91593, 87518, 95965, 75961, 57026, 71499, 53635, 60077, 67839, 109398, 59709, 74881, 59828, 75227, 58745, 93887, 49970, 94585, 95754, 127332, 43887, 79481, 20803, 48845, 73251, 53720, 31328, 87494]),
  (2976180, [48176, 92322, 103336, 69469, 82690, 96496, 44252, 87594, 85163, 39388, 39396, 70980, 21932, 23711, 66522, 87491, 74129, 100221, 106714, 87587, 60671, 52016, 109996, 87387, 82229, 72429, 80670, 57888, 59392, 100926, 105455, 59205, 64781, 73699, 77186, 61024, 104661, 85865, 99439, 53692]),
  (2884992, [86165, 75386, 97166, 99716, 70115, 60784, 79791, 65589, 74479, 60915, 66852, 84285, 83950, 85129, 80596, 64150, 26443, 62570, 73911, 79150, 65450, 72233, 91068, 85882, 69240, 90401, 73053, 37372, 97764, 35988, 77535, 35301, 58263, 114685, 72115, 105115, 88196, 12082, 62761, 63346])
]
private def row5 : MatrixRow := [
  (2881525, [61979, 55597, 73499, 76325, 64528, 64174, 80935, 64631, 47636, 67089, 79000, 53836, 77314, 75152, 72295, 73746, 79529, 85983, 65135, 93128, 67397, 75573, 72370, 58083, 65062, 80547, 79736, 89223, 68894, 71502, 72229, 66913, 76430, 78913, 89772, 63724, 70196, 64930, 87423, 71097]),
  (2629686, [67004, 86464, 72361, 34918, 69474, 66778, 68431, 48592, 88186, 43765, 109322, 75622, 65115, 53437, 72424, 57298, 60479, 12508, 61044, 46191, 105540, 62200, 83378, 60665, 99461, 52779, 91117, 77671, 24072, 40650, 67900, 47866, 66733, 87435, 83173, 43300, 33398, 75688, 73243, 94004]),
  (3019423, [61104, 77190, 89387, 62197, 54470, 72825, 76516, 50372, 69901, 92771, 75586, 83501, 63782, 85449, 74119, 47875, 94370, 44813, 67585, 75322, 72943, 51164, 78199, 80415, 115505, 99016, 57366, 108090, 93676, 54686, 45049, 105809, 116762, 88776, 47316, 76388, 122394, 90976, 61186, 34572]),
  (2970068, [75694, 71337, 75719, 72888, 69120, 73430, 76351, 41921, 53856, 84045, 64176, 86473, 63599, 94900, 68691, 24907, 77906, 40891, 66336, 93520, 80205, 54108, 78522, 66890, 100442, 97775, 75886, 88339, 82923, 66790, 51239, 95110, 120778, 63791, 46654, 82910, 129152, 113310, 47090, 52394]),
  (2679664, [80937, 87896, 63002, 67659, 58059, 77765, 48657, 41123, 54303, 35034, 85988, 88683, 64091, 68780, 77436, 65839, 75500, 26184, 89734, 59999, 108694, 87266, 96602, 69479, 87260, 28424, 69778, 69712, 51748, 56047, 66872, 44215, 77963, 78184, 74497, 25105, 20226, 95040, 70284, 85599]),
  (2799385, [67423, 91373, 70192, 55073, 55774, 39409, 68211, 46974, 117160, 80868, 47562, 76539, 71519, 82950, 77035, 121847, 65759, 62480, 68986, 58129, 70310, 50496, 66923, 88019, 24330, 100803, 78307, 57024, 61709, 134709, 46328, 70574, 68891, 76059, 96801, 39788, 56545, 93881, 73134, 19491]),
  (2983654, [77803, 63808, 69453, 112752, 85529, 73948, 47003, 118753, 103097, 57742, 58444, 78690, 127275, 62551, 80047, 42327, 120714, 69307, 50368, 88065, 61699, 92751, 72387, 42462, 99495, 58391, 93206, 58077, 92185, 84317, 46535, 84512, 44950, 77978, 64671, 88903, 30971, 94551, 77481, 30456]),
  (3046119, [99488, 51968, 63367, 95569, 43544, 76688, 82679, 72313, 90778, 108289, 54262, 87299, 71310, 72517, 87942, 52366, 96701, 101337, 111220, 16524, 57716, 45616, 52705, 62953, 78854, 108552, 74037, 66220, 70945, 41094, 120648, 81170, 81765, 81203, 83658, 57611, 52923, 85954, 96362, 109972]),
  (2967490, [57460, 52983, 91573, 65261, 85620, 126128, 60099, 58825, 71051, 129712, 86108, 105428, 71433, 81299, 50179, 117436, 66003, 56610, 71180, 84977, 47208, 115646, 30229, 66688, 70834, 45209, 79585, 63090, 56261, 64669, 58163, 53384, 75317, 36685, 58886, 90884, 89490, 72738, 111963, 91196]),
  (3064340, [118884, 45734, 45637, 103453, 85468, 106750, 104136, 62670, 104470, 94605, 55405, 80624, 57884, 84303, 82646, 52889, 94217, 97800, 97167, 53174, 60295, 47444, 57068, 72855, 74841, 95873, 83854, 57419, 64220, 49492, 111591, 93825, 80024, 83068, 83562, 26485, 60407, 70408, 78687, 85006])
]
private def row6 : MatrixRow := [
  (2871340, [57594, 70759, 60264, 64639, 65739, 69570, 69463, 94808, 52839, 88000, 68332, 69836, 70195, 73746, 74042, 62188, 62407, 77616, 76805, 83317, 66087, 74528, 63775, 72626, 73288, 81714, 79759, 97709, 72248, 58988, 61553, 77010, 66427, 68476, 78833, 72250, 62054, 69952, 93367, 68537]),
  (2780400, [95113, 85049, 63123, 59179, 80316, 84990, 30497, 55396, 74455, 53173, 111438, 89987, 65319, 72068, 86463, 53471, 74592, 42345, 68901, 74068, 140767, 73564, 62659, 66610, 99241, 36526, 63200, 77987, 31392, 55723, 58979, 62263, 76732, 82543, 78556, 25252, 45032, 53551, 81260, 88620]),
  (2938400, [66308, 72117, 90321, 72349, 65459, 65634, 49169, 29229, 49392, 76169, 75623, 96081, 57699, 82807, 73752, 55311, 90903, 67893, 64947, 70479, 67638, 56250, 100913, 67862, 102831, 102500, 76540, 87885, 102934, 52552, 46480, 100753, 137352, 48890, 43921, 67629, 104084, 98349, 49452, 51943]),
  (2994469, [62734, 53271, 85581, 80808, 53049, 85395, 76492, 30854, 44829, 89115, 76821, 78360, 81188, 72859, 58648, 43545, 84081, 44288, 79319, 65954, 80983, 30207, 102998, 69319, 106728, 103451, 87798, 98136, 104084, 86581, 50891, 82635, 130947, 63707, 60103, 76831, 107860, 88564, 50981, 64474]),
  (2797559, [71882, 109851, 72050, 104879, 76984, 58316, 86539, 58238, 66766, 69613, 64958, 104186, 88956, 91247, 77956, 60909, 21398, 66531, 70944, 69119, 61908, 48680, 67614, 60455, 75391, 78523, 54487, 44173, 97133, 40569, 51589, 27353, 39194, 123575, 55317, 105120, 101666, 36727, 68016, 68747]),
  (3073612, [72673, 72303, 31366, 53912, 85331, 47142, 74815, 82845, 65013, 49427, 75179, 82966, 47395, 98142, 66608, 104149, 108675, 60962, 58370, 99785, 102928, 56917, 73055, 58519, 39205, 54811, 86811, 74184, 108147, 82697, 117959, 102317, 99452, 89484, 48406, 122059, 63713, 61307, 91991, 102592]),
  (2916308, [68502, 78325, 88163, 38197, 71371, 112676, 93149, 43898, 71625, 88816, 32311, 67309, 113924, 79393, 92421, 77160, 52744, 79244, 57857, 63303, 76902, 102370, 56007, 67049, 48369, 58586, 71349, 118499, 58213, 92403, 112761, 115054, 37427, 70502, 43466, 75313, 80837, 62760, 21765, 76288]),
  (3034780, [92193, 88619, 67904, 124256, 56626, 85910, 90435, 81345, 98522, 95539, 74248, 61707, 58015, 99996, 94174, 51013, 112067, 106467, 86433, 42390, 51770, 59764, 23693, 53972, 76738, 68574, 69395, 60385, 91070, 45495, 114943, 59132, 91259, 64774, 89072, 33551, 61614, 82317, 76860, 92543]),
  (2894979, [57876, 38826, 113645, 76973, 103990, 100926, 71341, 37805, 68994, 119310, 84705, 78554, 63829, 60189, 46663, 115985, 71483, 50702, 79727, 80670, 43668, 97577, 43662, 72634, 75619, 60344, 63473, 38221, 57759, 75056, 57391, 65558, 78101, 52331, 61725, 94158, 59692, 81479, 109313, 85025])
]
private def row7 : MatrixRow := [
  (2871362, [50202, 67214, 68523, 81025, 60283, 74291, 86066, 72083, 51502, 67431, 74827, 67795, 68993, 83233, 76416, 59411, 75895, 95134, 60554, 83974, 71000, 81880, 75814, 64533, 56085, 71210, 76056, 82404, 65269, 65537, 59399, 66957, 75384, 74412, 72175, 66568, 69367, 81395, 88990, 82075]),
  (2723078, [81246, 88187, 48791, 76051, 49001, 77145, 58089, 49407, 69777, 56893, 106475, 81346, 74995, 64674, 54156, 54320, 60928, 11570, 74649, 54265, 116746, 72866, 96015, 60135, 100119, 52887, 70539, 88983, 34753, 77422, 83043, 36128, 80424, 90436, 84017, 37212, 21004, 69746, 66368, 92270]),
  (2928602, [51704, 63263, 98037, 52623, 80099, 48286, 80728, 29387, 61427, 99967, 67401, 94180, 70287, 60696, 66930, 46627, 86666, 43681, 69293, 81872, 66925, 43989, 92386, 63067, 110742, 99516, 96750, 90493, 84106, 60458, 38246, 91760, 109577, 78700, 73372, 68293, 121165, 86692, 50831, 48380]),
  (2948535, [102124, 81162, 74493, 81566, 99254, 57642, 94031, 111972, 59200, 100754, 35789, 37474, 97853, 42996, 78289, 100602, 90501, 79359, 56020, 74581, 90964, 69456, 103021, 114116, 72139, 50717, 27659, 79896, 33814, 39757, 54937, 45363, 86150, 63745, 77467, 93618, 84952, 90558, 52087, 62457]),
  (2895259, [91415, 69905, 43510, 59962, 40496, 48829, 66132, 76343, 77056, 58298, 50640, 57037, 68013, 103583, 78237, 107563, 68402, 60694, 75284, 52885, 90517, 83731, 61143, 117039, 57083, 107481, 119859, 44892, 85929, 131983, 38871, 39089, 82068, 64537, 65373, 45767, 82600, 92239, 68345, 62429]),
  (3157241, [39250, 93232, 92963, 67050, 75745, 115928, 48084, 87087, 70276, 64375, 50533, 71640, 29696, 32413, 99086, 87767, 55558, 99394, 94929, 84885, 83908, 74364, 106934, 96488, 112233, 62689, 90297, 75013, 94461, 85420, 110553, 67713, 43921, 67752, 96461, 71773, 91616, 97098, 103332, 65324]),
  (2751682, [59674, 79466, 102169, 35897, 87102, 91618, 88961, 65601, 28065, 55431, 48867, 72987, 113527, 75305, 55087, 65045, 88516, 83747, 57878, 40901, 82853, 78306, 51797, 57025, 53738, 85398, 65872, 75550, 67416, 96651, 121540, 94597, 41272, 36034, 53914, 65488, 83177, 46414, 18127, 80669]),
  (2887288, [59113, 14481, 67828, 65835, 83658, 48274, 78400, 104882, 100186, 53194, 123067, 71710, 71183, 75185, 66664, 64025, 28451, 87560, 108484, 84838, 53677, 84320, 73081, 81998, 77062, 53588, 21691, 72307, 95314, 95866, 77210, 87338, 77199, 69882, 73968, 55979, 70639, 95182, 42097, 71872])
]
private def row8 : MatrixRow := [
  (2795437, [66899, 61036, 68540, 65911, 67645, 65639, 67960, 73058, 43711, 80172, 82599, 57228, 81095, 64940, 77551, 66954, 66576, 72644, 68279, 88674, 63006, 55085, 72223, 64806, 59907, 73688, 76895, 74739, 69905, 68002, 69672, 79753, 64973, 70416, 85585, 64501, 71952, 63905, 96640, 62673]),
  (2657145, [72318, 95609, 72887, 67485, 67744, 60226, 52670, 45108, 68908, 37099, 93597, 53864, 64835, 60906, 66456, 51136, 78945, 33824, 99966, 54752, 124969, 65325, 42366, 77970, 105113, 48057, 62644, 84136, 35955, 53966, 66457, 46006, 59847, 93158, 68107, 55701, 25883, 92077, 75031, 76042]),
  (3197944, [92207, 61658, 64840, 124031, 98104, 75600, 71135, 82389, 99546, 24993, 63886, 78839, 123787, 70164, 81511, 63746, 92788, 86832, 50297, 77517, 79243, 108040, 89047, 47126, 111379, 70233, 90140, 79706, 85766, 101595, 67239, 94732, 63667, 60670, 65181, 109150, 42346, 81974, 132333, 34507]),
  (2964367, [99041, 74372, 95822, 98616, 86305, 80879, 73856, 69137, 67153, 59743, 68702, 72046, 94732, 96441, 68493, 66835, 33479, 60673, 120413, 77095, 58464, 74693, 100225, 63304, 75379, 88605, 94859, 45064, 106279, 38243, 73134, 31707, 55761, 93400, 69771, 98041, 94437, 0, 50301, 88867]),
  (2933247, [41020, 6575, 62880, 76252, 98392, 68316, 63454, 114548, 84538, 52849, 110942, 94192, 72770, 83410, 67479, 73337, 28663, 111540, 98120, 65904, 75433, 70586, 54458, 76088, 74259, 60309, 15581, 95317, 85418, 87119, 67497, 84045, 95954, 79046, 92775, 61616, 77242, 85269, 37495, 82559]),
  (3082842, [37999, 105247, 103837, 69568, 37763, 105615, 51848, 86399, 86570, 47822, 68550, 64560, 28915, 40702, 89998, 79741, 67321, 93865, 69852, 85839, 61138, 84220, 110754, 96630, 95127, 66586, 76911, 69620, 68962, 78935, 125934, 61147, 54500, 64081, 83666, 65453, 117664, 99516, 102216, 77771]),
  (3019350, [47284, 107961, 82986, 80662, 73434, 101546, 52300, 91127, 86706, 43303, 58740, 78182, 34370, 24076, 75088, 82570, 69686, 90682, 83872, 117101, 71460, 58176, 85561, 77689, 99035, 69348, 80886, 52681, 38562, 101641, 99774, 75192, 53838, 73877, 76553, 70225, 117616, 77762, 77437, 80361])
]
private def row9 : MatrixRow := [
  (2909467, [71720, 71000, 63779, 74021, 76071, 66661, 68651, 80594, 43076, 79597, 72458, 60016, 76802, 86520, 80714, 53601, 66572, 79286, 64786, 94976, 69649, 81711, 73929, 65169, 60496, 80645, 64473, 80613, 64091, 77691, 68000, 71671, 75405, 86901, 72227, 68422, 73013, 75269, 95693, 73498]),
  (2956362, [84658, 79358, 61264, 53570, 85365, 12551, 97996, 93257, 76392, 75171, 92029, 87842, 27188, 89184, 46567, 62340, 86078, 59933, 57056, 75577, 66536, 70054, 94852, 95217, 43457, 26274, 106782, 58404, 101530, 105786, 111142, 97455, 90005, 75258, 42635, 103270, 43732, 51909, 71591, 97097]),
  (2968687, [86286, 118194, 59441, 48198, 103190, 66392, 95132, 72073, 77331, 104991, 86152, 37353, 126906, 30094, 98331, 79115, 75190, 86015, 63768, 70706, 68720, 62169, 90163, 112949, 57639, 54393, 49883, 51256, 60238, 44404, 52407, 49086, 82266, 19488, 86437, 111278, 80680, 86914, 73917, 89542]),
  (2895339, [63435, 43959, 102834, 91584, 89573, 104865, 51204, 39176, 66650, 131266, 84274, 96248, 59177, 86628, 31862, 123303, 56401, 57624, 69961, 78141, 39908, 106544, 48273, 60036, 88146, 66164, 68538, 38986, 38924, 73301, 65005, 69482, 77408, 50643, 62594, 100856, 53616, 76582, 99595, 82573]),
  (3018874, [44179, 18988, 60266, 57048, 87135, 65062, 85977, 104981, 107518, 51948, 120627, 96243, 87455, 85956, 62514, 66528, 25571, 81265, 111814, 92626, 72383, 83692, 57121, 81693, 89076, 68219, 24945, 87449, 85447, 88260, 86364, 96366, 80050, 70112, 106437, 49409, 81617, 83460, 43224, 69849]),
  (2665395, [43166, 88651, 67635, 53788, 80990, 89461, 89916, 50742, 47591, 66279, 36013, 63111, 94348, 77076, 70014, 79246, 84375, 87505, 47022, 46770, 77089, 96100, 56433, 63393, 65260, 85935, 57680, 79647, 87828, 91497, 91091, 88114, 25374, 61161, 12829, 41837, 67799, 53545, 16922, 82162])
]
private def row10 : MatrixRow := [
  (2884132, [58594, 67794, 64912, 66885, 75366, 66428, 72805, 70886, 86634, 81150, 57378, 80024, 77926, 73337, 63783, 54220, 81780, 85824, 77511, 67665, 53642, 73073, 68134, 67988, 71712, 79549, 80135, 93228, 63994, 72170, 62683, 58204, 73460, 60214, 79999, 73681, 74195, 70283, 77839, 99047]),
  (2961497, [64966, 67656, 65717, 57589, 49391, 78149, 50893, 54987, 77143, 100449, 106353, 85000, 74641, 83006, 50486, 64378, 97759, 67259, 81074, 66757, 89916, 66527, 109051, 65160, 103112, 100735, 61198, 93293, 82797, 52361, 26663, 113651, 103845, 73134, 15448, 65655, 123107, 67136, 62988, 42067]),
  (2794195, [102992, 72304, 57724, 34880, 62147, 59871, 81641, 82893, 81051, 66403, 34499, 61238, 41627, 87735, 92492, 100055, 81798, 57228, 79470, 56900, 78886, 91026, 37360, 68636, 53476, 92545, 85445, 44162, 92637, 104221, 25434, 60944, 85053, 59269, 106954, 32495, 104273, 63313, 82218, 30900]),
  (3148996, [81927, 71142, 35173, 44996, 93809, 45374, 64685, 64084, 79572, 64624, 97478, 63508, 35629, 85862, 64202, 109497, 127351, 64358, 81615, 109642, 99873, 61497, 82150, 65844, 56075, 43832, 108892, 95559, 113530, 73233, 105073, 81600, 98415, 97629, 65346, 123944, 69111, 51456, 65698, 105711]),
  (3171329, [114906, 68944, 73341, 90904, 53788, 108626, 104095, 93678, 94790, 87424, 84141, 65372, 56271, 83972, 77569, 68772, 92655, 117045, 92266, 34480, 75646, 53485, 35333, 75117, 75085, 111134, 77922, 54006, 64800, 23510, 115148, 103812, 76314, 104848, 73601, 60427, 50133, 102811, 86467, 88691])
]
private def row11 : MatrixRow := [
  (2907789, [72456, 64101, 79685, 82818, 56243, 79375, 76032, 78840, 66386, 67856, 74866, 78319, 68498, 56894, 66064, 67954, 61571, 72832, 73963, 77504, 54297, 60843, 76718, 82387, 57701, 72592, 85130, 97615, 78936, 72885, 61797, 82988, 60991, 67205, 69598, 73800, 70097, 85905, 78206, 95841]),
  (3058433, [104991, 95267, 79672, 99168, 79147, 43449, 109564, 91661, 68389, 110769, 80448, 54026, 90943, 30067, 76966, 113548, 91619, 83120, 51738, 75778, 120292, 66056, 110337, 98379, 62736, 50233, 25902, 86848, 49260, 41504, 51626, 61256, 81304, 44586, 101478, 77230, 91721, 75322, 56395, 75638]),
  (2886473, [79028, 89176, 107199, 97416, 68866, 90211, 61858, 68464, 72201, 58103, 68865, 44694, 68215, 97755, 79881, 59761, 9999, 75154, 64804, 99730, 78597, 63701, 74616, 72592, 52429, 106560, 56346, 42930, 110583, 47011, 60012, 58727, 71204, 121521, 75276, 103419, 78958, 24960, 60121, 65530]),
  (3075997, [43709, 122245, 73622, 70473, 51458, 86774, 27588, 92602, 90310, 64964, 58248, 83825, 36181, 37946, 99110, 81402, 60657, 95345, 82524, 91379, 53906, 111166, 99251, 74232, 98975, 60322, 72661, 62610, 43822, 85599, 124596, 86385, 64205, 73765, 97757, 61708, 115562, 72321, 96647, 70145])
]
private def row12 : MatrixRow := [
  (2842883, [66898, 83004, 61493, 64252, 69275, 69930, 84516, 70339, 70158, 67055, 80182, 69516, 71065, 79623, 56616, 70420, 79958, 106993, 47523, 79261, 53881, 62786, 69500, 67391, 80985, 73282, 79522, 78201, 71525, 73537, 69665, 58382, 62782, 69476, 75201, 70195, 66289, 65839, 75012, 71355]),
  (2494074, [81420, 73539, 57072, 48322, 71358, 70075, 52398, 55542, 75308, 30771, 96525, 61812, 60980, 46729, 50246, 37665, 55984, 13384, 59347, 46786, 104918, 80994, 68711, 66151, 78236, 50295, 87781, 79615, 31714, 32622, 55854, 62423, 59928, 82969, 91008, 55171, 7826, 89798, 80053, 82744]),
  (3048001, [100864, 94589, 73541, 57290, 44482, 86753, 70429, 81557, 78092, 76329, 72272, 63016, 77947, 77942, 85571, 84572, 82671, 57208, 84433, 56143, 75006, 83169, 47955, 93547, 34135, 110762, 93778, 75120, 87215, 154201, 40873, 30915, 88872, 84086, 107393, 55135, 87775, 80012, 65279, 47072])
]
private def row13 : MatrixRow := [
  (2905307, [66362, 62130, 63030, 82794, 57275, 78235, 76954, 91823, 56131, 85754, 69508, 64639, 78958, 63392, 80176, 79803, 66705, 86519, 69996, 67795, 72860, 62134, 73489, 75606, 74559, 56011, 84027, 83212, 70738, 82830, 58037, 89066, 59210, 91426, 66513, 69711, 64871, 68165, 77110, 77753]),
  (2747201, [73549, 78259, 112076, 103620, 84317, 40807, 54047, 63095, 71399, 65707, 64934, 100119, 60058, 102068, 80631, 68178, 22426, 84272, 49088, 67549, 61321, 44432, 74316, 74601, 56052, 91696, 74968, 56443, 84611, 31080, 58004, 34404, 47847, 112082, 72731, 90130, 86544, 19027, 64191, 66522])
]
private def row14 : MatrixRow := [
  (2800536, [60931, 66916, 63868, 65641, 57835, 72236, 83656, 74172, 54224, 79248, 70251, 52173, 78000, 73367, 63268, 61360, 63921, 85719, 81153, 85206, 68981, 63196, 74662, 56635, 58687, 64431, 88400, 80348, 67986, 67223, 70606, 74720, 66519, 65363, 80862, 76143, 69279, 67836, 88289, 57225])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73118 (40 * (73118 * 73118)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73118 (40 * (73118 * 73118)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 73118 (40 * (73118 * 73118)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x01197ff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x01197ff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x01197ff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x01197ff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x01197ff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x01197ff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 73118 40 certificate certificateShape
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

end Mask1197FF

namespace Mask11A7FF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 5, 8, 10, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (8, 11), (10, 12), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [-385, 205, -1397, -39, 214], [-4243, -4845, -10695], [-2867, 6069, 4424], [6991, 8151, 7357, -1489],
  [10706, 2003, 1161], [3432, -7133, 5204, 1778], [-730, -1275], [-2160, 3932, -6080],
  [2400, 6188, 2879], [3536, 2864, -1119], [], [-1693, 3910, 3154],
  [1581, 2094, 2019, -640], [5762, 789, 125], [-4614, 9385, -9405, -582, -3208], [185, -5],
  [-936, -1326], [-249, 339], [], [],
  [], [], [5291, 1137, 604], [-6557, 12840, -12004, -620, -5715],
  [-1843, -2281, -4964], [-1699, 5659], [5184, -10729, 8204, 3424], [],
  [], [], [], [],
  [], [-2873, -3311, -7486], [-4139, 8568, 5421], [1250, 404],
  [-1598, 3411], [618, -2609], [2124, 800], [4727, 2055],
  [], [], [], [],
  [3711, 3797, 3169, -190], [-1265, -2226], [-931, 2535], [],
  [], [], [], [],
  [], [], [], [-715, 2866, -3959],
  [-571, 1880], [1299, 2925, 1472], [7897, 6726, -1955], [-4775, 8892, -8955, -325, -4356],
  [], [], [], [],
  [], [], [-519, 666], [-827, -310],
  [2813, 1197], [5901, 6513, 5697, -823], [], [],
  [], [], [], [],
  [], [3542, 2964, -908], [-4329, 8513, -8613, -487, -3200], [2259, -4649, 3548, 1376],
  [], [], [], [],
  [], [], [], [],
  [1946, -4056, 3049, 1307], [-909, 2046, -2833], [], [],
  [], [], [], [],
  [], [], [], [923, 3018, 1296]]
private def B2 : List (List Int) := [
  [], [], [], [11151, 6131, -2922, 7649, -23092, -191],
  [-15052, 5843, -7889, -7862, -19628], [], [], [],
  [-23035, -9948, 2557, -11763, 171], [-7655, 1060, -24016, 10460, -9114, -1687], [-13983, 4249, -11167, -12222, -18562], [],
  [], [], [8528, 6714, -1756, 4849, -26984, -759], [],
  [], [], [-4212, -1029], [3330, 25450, 5258],
  [11228, 8098, -1228, 6412, -23883, -1411], [-11911, 2986, -11333, -12765, -15928], [], [],
  [], [], [], [],
  [7175, -19555, 14605], [-20268, -5772, 20282, -1072], [], [8334, 5312, -2250, 5467, -22422, -226],
  [-14622, 3948, -10937, -12068, -19123], [], [], [],
  [], [], [771, -25591, 9544], [3482, -17444, 9030],
  [], [], [7454, 6638, -967, 3763, -24113, -1210], [-14294, 4625, -7329, -7677, -18298],
  [], [], [], [],
  [17309, -32148], [-12953, -17537, 13740], [-6729, -7959, -24586, 7802, -7918, 1509], [-12840, -16955, 13392],
  [4213, -19275, 9481], [-20622, -5904, 21304, -1164], [3678, 27763, 5642], [],
  [5341, 6328, -880, 1962, -28864, -950], [], [], [-23790, -11410, 1352, -12328, -1409],
  [5086, -25593, 13349], [-19921, -5555, 19583, -1056], [3731, 27012, 5887], [-8021, 1947, -25178, 11714, -9199, -1959],
  [-15035, -18899, 15210], [], [], [],
  [], [706, -26285, 9770], [-24665, -8128, 4439, -10596, 1372], [18065, -33490],
  [658, -22824, 8494], [7038, -20423, 15393], [-4313, -1072], [-6220, -6282, -22565, 7363, -7241, 1129],
  [-19382, -5547, 19490, -989], [], [], [],
  [], [], [], [],
  [], [-22400, -9782, 2046, -10866, -748], [8116, -21632, 16136], [-7197, -3587, -24545, 9299, -8378, 17],
  [], [], [], [],
  [], [], [], [],
  [], [-23498, -8571, 4153, -10294, 894], [-6993, 111, -22575, 9979, -8034, -1167], []]
private def w2 : List Nat := [44888, 70596, 76435, 73302, 75499, 73404, 76938, 76730, 78657, 77309, 0, 43594, 84635, 86536, 65919, 88411, 79252, 47594, 119060, 85678, 0, 0, 43516, 57729, 83456, 94296, 70036, 90324, 87640, 77169, 0, 0, 0, 41236, 80343, 74146, 72901, 84461, 82412, 98773, 0, 0, 0, 0, 43086, 78864, 78906, 119012, 53345, 86794, 0, 0, 0, 0, 0, 43779, 74445, 84616, 78414, 67342, 0, 0, 0, 0, 0, 0, 44964, 80596, 79823, 75136, 0, 0, 0, 0, 0, 0, 0, 43891, 70013, 80456, 0, 0, 0, 0, 0, 0, 0, 0, 43436, 83145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44417]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 7, 9, 10, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (7, 11), (9, 10), (10, 13), (14, 1)]
private def A3 : List (List Int) := [
  [-996, 666, -89], [1593, -4215, 5684], [-4177, 705, 3841, -1410], [-3017, 1725, 3857],
  [-1648, -898, 1343, -7388], [-10714, 9277], [1852, -1378], [],
  [552, -80], [], [-1512, 71, 1426, -592], [-2054, 1531, 2332],
  [-787, -566, 489, -3520], [-5219, 3344, -106], [-877, -6025], [13267, -8462, 9310],
  [702, -1962], [], [], [],
  [-622, -473, 306, -2582], [-5305, 3515, -496], [693, -1696, 1599], [370, -386],
  [-490, 377], [], [], [],
  [], [], [-39, 116, -67], [-5397, -397, 5990, -1157],
  [7234, -4572, 5296], [-2019, 1765], [6611, -1394], [],
  [], [], [], [],
  [-589, 281, 505], [-710, 941], [-648, -4286], [-3354, -4732],
  [], [], [], [],
  [], [], [3, 1050], [-138, 704],
  [], [-12893, 812, 13350, -3012], [], [],
  [], [], [], [],
  [88, 13], [], [-616, -343, 723, -3681], [],
  [], [], [], [],
  [], [], [875, -205], [15266, -9737, 10747],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [2814, -25870, -7769, -6391, 8166, -843],
  [-574, 12486, -6706, 21254, 11814], [], [], [],
  [-24578, -14412, 10381], [534, 13041, -8335, 20768, 11237], [], [],
  [], [-1434, -26358, -661, -1824, 10041, 2867], [], [],
  [], [27895, 11413, -5868, -4090], [-137, -26037, -3458, -3128, 9226, 3627], [169, 12723, -7200, 20755, 11593],
  [], [], [], [],
  [], [], [21206, 4583, -15714], [],
  [625, -25850, -3642, -4140, 9244, -215], [508, 12791, -7762, 20975, 11727], [], [],
  [], [], [], [23848, 8462, -8668, -8128],
  [], [], [-1746, -26003, 663, -1659, 10379, 862], [111, 12656, -7099, 21104, 11992],
  [], [], [], [],
  [-12462, 6130, 17803], [21863, 4780, -15831], [21580, 9163, -6618, -3481], [-20090, -12262, 8211],
  [-16726, 8031, 23320], [23653, 8665, -8616, -7670], [], [],
  [], [3324, -24789], [-13896, 6644, 19320], [24361, 8678, -8907, -8313],
  [23255, 4989, -17418], [23176, 9149, -3762, -3387], [-27227, -15377, 11738], [1688, -25977, -5676, -5211, 8704, -445],
  [], [], [-235, 15142], [-20898, -21819],
  [-268, 15883], [], [3237, -22796], [],
  [24771, 8864, -9086, -8340], [28478, 11284, -5705, -4350], [], [],
  [], [], [], [],
  [], [], [], [-18110, -19297],
  []]
private def w3 : List Nat := [44927, 77497, 78365, 76362, 77378, 72382, 89207, 74360, 74006, 0, 44764, 80452, 80095, 77596, 87865, 62423, 107165, 72022, 0, 0, 44630, 77882, 80160, 88915, 76527, 120000, 84118, 0, 0, 0, 44998, 76682, 70530, 87315, 91210, 80923, 0, 0, 0, 0, 44964, 81549, 63281, 118317, 94508, 0, 0, 0, 0, 0, 44944, 79325, 77785, 71011, 0, 0, 0, 0, 0, 0, 44999, 70510, 107803, 0, 0, 0, 0, 0, 0, 0, 44959, 62814, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 6, 8, 13, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (6, 11), (8, 10), (11, 12), (14, 2)]
private def A4 : List (List Int) := [
  [4833, 367, -519], [4232, 157, -5253, -7969], [-421, -618, 138], [-6267, -4878, -291, 6678],
  [-2035, 8241, 574], [903, 73], [-2018, 1884, -5598], [],
  [], [], [-2169, -2258, -3488], [-6376, -5149, -387, 7234],
  [-1441, 7520, 110], [6362, 318, -1113], [-1093, -1908], [-12, -41],
  [2359, -2498], [-3318, 1535], [], [],
  [-286, 1866, -31], [6526, 830, -340], [4706, 76, -5374, -8401], [-7184, 7144, -22243],
  [-8309, -696], [], [], [],
  [], [], [1532, 114, -1485, -2188], [-5814, -5527, -6434],
  [7, -212], [1939, -912], [4561, -1229], [],
  [], [], [], [],
  [-1866, -1706, -222, 2860], [-6350, -460], [-1485, -2678], [7659, -4363],
  [], [], [], [],
  [], [], [-1430, 844], [283, -318],
  [], [5763, 334, -6718, -10282], [], [],
  [], [], [], [],
  [-461, 220], [], [-13975, -11699, -1084, 17383], [],
  [], [], [], [],
  [], [], [-505, 199], [-7802, 7712, -24163],
  [], [], [], [],
  [], [], [], [],
  []]
private def B4 : List (List Int) := [
  [], [], [], [-9732, -640, 2952, 21452, -1088, -16142],
  [6054, 21972, -11631, 5896, -7987], [], [], [],
  [-13287, -17252, -4361, -25011], [5616, 22437, -11780, 6327, -8420], [], [],
  [], [-6612, -2062, 3835, 19014, -6173, -16483], [], [],
  [], [-21469, -10953, 4102], [-10571, 483, 3681, 20556, -2198, -13084], [5503, 23024, -12025, 6323, -8195],
  [], [], [], [],
  [], [], [22127, 7187, 15567, 10003], [],
  [-6176, -2063, 3993, 19299, -7533, -16903], [6999, 21541, -11150, 6482, -9275], [], [],
  [], [], [], [-4910, -20138, 15045],
  [], [], [-11288, 37, 3344, 22131, -458, -15018], [5148, 21993, -11474, 6788, -9132],
  [], [], [], [],
  [3632, -25901, 6663], [-18446, -9437, 3521], [-11241, -14538, -3670, -21124], [2782, -20702, 5122],
  [-6160, -22941, 17708], [22275, 6496, 15223, 9335], [], [],
  [], [-6247, -10445], [-4239, -16372, 12488], [17375, 5721, 12233, 7986],
  [-22456, -11723, 4411], [-9749, -12462, -2789, -17746], [3636, -25091, 6143], [-10545, -895, 3513, 25351, -3252, -19486],
  [], [], [1987, -15404], [2668, -19978],
  [-7435, 28132], [-5240, -8716], [], [],
  [20654, 6802, 14603, 9435], [-13185, -17283, -4493, -25128], [], [],
  [], [], [], [],
  [], [], [], [-7135, 26481],
  []]
private def w4 : List Nat := [43810, 75315, 83764, 73321, 78716, 97873, 95951, 99688, 64062, 0, 43900, 73410, 78404, 81208, 79886, 92597, 77074, 89445, 0, 0, 44820, 79560, 71211, 66999, 83465, 114828, 75817, 0, 0, 0, 44531, 76146, 76106, 91118, 118884, 87200, 0, 0, 0, 0, 44267, 75109, 85504, 116115, 83577, 0, 0, 0, 0, 0, 44861, 62125, 81243, 103383, 0, 0, 0, 0, 0, 0, 44986, 63792, 76161, 0, 0, 0, 0, 0, 0, 0, 44984, 47181, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 5, 7, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (5, 11), (7, 10), (11, 13), (14, 3)]
private def A5 : List (List Int) := [
  [-305, 649, 292, -326], [4424, -862, 793], [-126, -73, -554, 41], [2011, -1716, 882],
  [572, 726, 352], [6477, -1104], [-1320, -1593], [],
  [], [], [769, -1650, -679, -1206], [2522, -2235, 1300],
  [-7, -601, 241], [3, 1004, 730, -800], [-208, -50], [-1518, -3124, -1501],
  [1984, 1216], [-132, -860], [], [],
  [1018, -80, 766], [-1187, 3744, 1976, -2630], [3791, -983, 555], [143, 188],
  [-163, 76], [1075, 1852], [], [],
  [], [], [547, -283, -87], [1016, -4809, -3991, -3470],
  [-10110, -19355, -9713], [-243, 306], [], [],
  [], [], [], [],
  [1260, -791, 850], [18, -64], [552, 64], [1388, -14],
  [], [], [], [],
  [], [], [-988, -1367], [2469, -69],
  [], [-1084, 5219, 3026, -3989], [], [],
  [], [], [], [],
  [-2, -31], [1113, 1915], [2669, -7259, -4432, -5326], [],
  [], [], [], [],
  [], [], [83, 509], [-6898, -13546, -6694],
  [], [], [], [],
  [], [], [], [],
  [-549, -994]]
private def B5 : List (List Int) := [
  [], [], [], [2894, -10531, -8366, -24244, -5320, 4915],
  [-338, -14877, 10585, -7175, -20284], [], [], [],
  [-9252, -22531, -18890], [-790, -14814, 10611, -7229, -20411], [], [],
  [], [4845, -8570, -8543, -23295, -5816, 6340], [], [],
  [], [-11098, -24454, -7759, 9611], [6268, -8707, -9120, -22106, -7914, 6432], [-126, -14867, 10591, -7067, -20373],
  [], [], [], [],
  [], [], [-24731, 9675, -2412], [],
  [5797, -8821, -9154, -22337, -7304, 6260], [-512, -14813, 10572, -7142, -20471], [], [],
  [], [], [], [15822, -19019, 2011, -6994],
  [], [], [7288, -7055, -9805, -22553, -6854, 7754], [-333, -15396, 10552, -7806, -19646],
  [], [], [], [],
  [19732, -22335, 4186], [-7767, -18910, -15680], [15753, -17767, 3339], [17987, -22050, 2297, -7956],
  [-27697, 11050, -2733], [-10104, -24150, -8708, 10141], [], [],
  [], [-10822, 23671], [-23425, 8907, -2224], [-9368, -21722, -7365, 8764],
  [-9194, -22261, -18004], [18811, -21050, 4004], [15874, -19117, 2027, -7049], [4464, -10011, -9244, -24337, -6340, 5943],
  [], [], [-22891, 2966, 10290], [],
  [-22786, 2932, 10374], [], [-8236, 17518], [],
  [16548, -20044, 2135, -7425], [-11375, -25183, -8027, 9964], [], [],
  [], [], [], [],
  [], [], [], [-28743, 3726, 12975],
  []]
private def w5 : List Nat := [44962, 78875, 80434, 78135, 80130, 84650, 88134, 120000, 72496, 0, 44737, 79435, 80643, 80560, 91248, 84749, 87957, 76274, 0, 0, 44917, 78610, 78478, 76080, 74786, 119770, 84447, 0, 0, 0, 44979, 77622, 46605, 79341, 101264, 86749, 0, 0, 0, 0, 44852, 76800, 86422, 119903, 74713, 0, 0, 0, 0, 0, 44857, 76024, 83235, 83452, 0, 0, 0, 0, 0, 0, 44999, 73390, 82673, 0, 0, 0, 0, 0, 0, 0, 44985, 55785, 0, 0, 0, 0, 0, 0, 0, 0, 44935]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 6, 9, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (6, 10), (9, 11), (13, 14), (14, 4)]
private def A6 : List (List Int) := [
  [-4371, 1944, 3225], [509, -7742, 4611, 1499], [-3027, 1777, -1560], [-692, -1062, -7443],
  [5423, 3047, -990, 1431], [-856, -428], [-309, -1024], [],
  [20391, 2896], [], [-3697, 2338, -1978], [-270, -1430, -5670],
  [6685, 3753, -1208, 1759], [-3155, 1184, 2261], [11015, 5920, 6235], [4172, 6366],
  [], [], [], [],
  [3370, 2164, -622, 1145], [-4596, 2273, 3438], [422, -8507, 5278, 817], [-299, 176],
  [-1171, -1070], [], [10004, -5005], [],
  [], [], [91, -2032, 1332, -74], [-6865, 4297, -3645],
  [156, 473], [4714, 2544, 2670], [], [],
  [], [], [], [],
  [93, -877, -2217], [-1443, -2579], [-1766, 1034], [3395, -2252],
  [], [], [], [],
  [], [], [], [],
  [11687, -5948], [759, -12162, 7692, 914], [], [],
  [], [], [], [],
  [], [23316, 3386], [13497, 7207, -2503, 3241], [],
  [], [], [], [],
  [], [], [2717, 1490, 1558], [],
  [], [], [], [],
  [], [], [], [],
  [-505, 54]]
private def B6 : List (List Int) := [
  [], [], [], [-5426, -10822, 18196, 3309, 17000, -1046],
  [-1437, -23953, 10770, 7262, -5142], [], [], [973, -15600],
  [304, -21111, -18520], [-3835, -23668, 11598, 6944, -5611], [], [],
  [], [-5489, -11170, 18043, 3116, 15896, -824], [], [],
  [-1454, 27386], [6701, -5204, -24016], [-3762, -6871, 17435, 2236, 20160, -2149], [-4499, -23205, 11742, 6790, -5660],
  [], [], [], [],
  [], [22288, -7351], [-18068, -16387, 11115], [],
  [-4302, -8588, 18592, 1842, 18573, -1695], [-3100, -23407, 11211, 7003, -5348], [], [],
  [], [], [-18123, 19744], [-6529, -27321, 5162],
  [], [], [-5774, -12607, 20403, 1848, 15060, -490], [-1203, -24139, 11660, 7246, -4765],
  [], [], [], [],
  [10397, -18870, -10683, 11509], [6819, -4723, -24101], [110, -21999, -19173], [11129, -20120, -11333, 12189],
  [-6232, -25609, 4779], [-17580, -15982, 10671], [], [-6687, -14150, 20777, 3344, 15877, -415],
  [], [24284, -7946], [10868, -19267, -10947, 12537], [-6170, -24193, 4194],
  [-18508, -16905, 10996], [7806, -5639, -27874], [87, -20440, -17733], [],
  [], [], [1086, -18015], [],
  [], [], [], [],
  [-1447, 27366], [-19707, 21379], [], [],
  [], [], [], [],
  [], [], [], [11897, -21009, -11979, 13358],
  []]
private def w6 : List Nat := [43334, 76358, 80191, 78214, 79363, 87470, 81625, 107784, 59352, 0, 43846, 79549, 77374, 81999, 67657, 85055, 82394, 87562, 0, 0, 44111, 80051, 72994, 79710, 82411, 92460, 77815, 0, 0, 0, 44702, 76289, 84112, 74723, 84086, 79214, 0, 0, 0, 0, 44715, 85645, 83177, 119169, 84462, 0, 0, 0, 0, 0, 45000, 72997, 73851, 76931, 0, 0, 0, 0, 0, 0, 45000, 49972, 91168, 0, 0, 0, 0, 0, 0, 0, 44397, 74757, 0, 0, 0, 0, 0, 0, 0, 0, 44986]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 3, 5, 6, 10, 15, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 10), (3, 11), (5, 12), (6, 13), (10, 14), (12, 0), (13, 1), (14, 5)]
private def A7 : List (List Int) := [
  [111, -29, 206], [], [1500, -678, 2128], [9185, 19896],
  [-2488, 195, 423], [-113, 79, -394], [-22228, -389], [-280, -876, -771],
  [], [-2471, 2384, 5336], [], [],
  [], [], [], [],
  [], [], [-407, -587, 228], [-7887, -23225],
  [-2326, -214, -916], [-375, -988, -327], [-16948, -5418], [673, -159, 642],
  [], [], [], [],
  [-19998, -348], [-16410, -5233], [], [-9575, 8893, 20419],
  [], [], [], [],
  [413, 1101, 257], [1632, -325, 675], [-9532, 8872, 20335], [894, -72, 1694],
  [], [], [], [],
  [], [236, -326, 188], [8631, 18797], [-1978, -1060, 529],
  [], [], [], [],
  [], [], [], [-6568, -19167],
  [], [], [], [],
  [], [], [], [-1300, 30, -948]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [8170, 16571, -431, 8302, 5049, -19018], [12269, -6361], [-6124, -12937, -4400, 14322, 19182],
  [], [], [], [],
  [], [], [-28074, 3716], [-29198, 4687],
  [-5895, -12845, -4883, 13960, 19607], [], [], [],
  [], [], [], [8560, 16229, -170, 8387, 5327, -18984],
  [10642, 9718], [-21595, 3338], [18017, -6270], [],
  [], [], [], [-6368, 9650],
  [8130, 16939, -1280, 7819, 4309, -19209], [-22685, 2668], [-6765, -12677, -5278, 15502, 18059], [6712, 2860],
  [], [], [], [],
  [], [], [8927, 16131, -341, 8223, 5405, -19091], [12029, -6233],
  [-6925, -12894, -4592, 15817, 17807], [], [], [],
  [], [], [-6954, 10435], [9947, 19949, -764, 9824, 5883, -22930],
  [9932, 8979], [16485, -5634], [], [],
  [], [], [], [],
  [8689, 16590, -1410, 7594, 4389, -19236], [-6055, -12896, -4750, 14254, 19317], [6871, 2982], []]
private def w7 : List Nat := [44996, 120000, 79491, 85604, 79509, 80107, 85738, 80061, 0, 42985, 120000, 96125, 93913, 120000, 79902, 76275, 0, 0, 44970, 71723, 79645, 79872, 96307, 80163, 0, 0, 0, 45000, 97336, 95988, 62280, 83930, 0, 0, 0, 0, 44925, 79708, 81881, 79831, 0, 0, 0, 0, 0, 44989, 83433, 79640, 0, 0, 0, 0, 0, 0, 45000, 96669, 0, 0, 0, 0, 0, 0, 0, 44868]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 6 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [2, 4, 5, 9, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(2, 11), (4, 10), (5, 13), (9, 12), (12, 1), (13, 2), (14, 6)]
private def A8 : List (List Int) := [
  [-2071, 1219], [], [677, -13689], [-1008, 25965],
  [], [], [], [],
  [], [], [], [],
  [-11320, 30563], [-11154, 6168], [], [],
  [-586, -3912], [], [17502, -906], [],
  [], [], [], [],
  [], [-8843, 4879], [15666, -831], [-3038, 1830],
  [], [], [], [],
  [], [-839, 21649], [-825, -4562], [],
  [], [], [], [],
  [-8, -665], [], [], [],
  [], [], [], [],
  [-2931, 7825]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [-16609, -9662], [-26957, 3398, 6967], [-27081, 15480], [],
  [], [], [], [519, 3589],
  [], [16007, -17953], [], [],
  [], [-19052, 22288], [], [],
  [-22652, -14357], [-22026, 12596], [-14609, 35855], [],
  [], [], [], [494, 3414],
  [], [], [-24475, -15828], [-23092, 2877, 5957],
  [], [], [], [],
  [], [-27114, 3345, 6979], [-16343, -9503], [-14355, 16793],
  [], [], [], [],
  [], [], [-14217, 34892], [14741, -16249],
  []]
private def w8 : List Nat := [44710, 120000, 110607, 54049, 101539, 80661, 71349, 0, 45000, 120000, 45049, 119342, 66887, 82949, 0, 0, 44216, 77013, 62164, 80246, 84038, 0, 0, 0, 45000, 86048, 89822, 118775, 0, 0, 0, 0, 45000, 72126, 47945, 0, 0, 0, 0, 0, 44977, 95933, 0, 0, 0, 0, 0, 0, 41508]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 11), (3, 10), (8, 12), (9, 13), (11, 14), (12, 2), (13, 3), (14, 7)]
private def A9 : List (List Int) := [
  [], [28116, -6092, 12900], [], [423, 402],
  [], [-4975, -9089], [-11263, -6502], [272, 2994],
  [], [], [-85, -252], [-720, 247],
  [-6884, 20765, 778], [], [], [-1067, 407],
  [], [], [-503, 1665, 91], [],
  [-5492, -10035], [-734, 275], [20994, -1547], [-1086, 1031],
  [], [], [], [],
  [-4545, -3351], [19721, -1404], [], [28238, -6102, 12964],
  [], [], [], [],
  [-93, -679], [-2332, 1821], [21723, -4612, 9907], [],
  [], [], [], [],
  [], [-319, -352], [664, 1547], [],
  [], [], [], [],
  [], [], [-604, -27], [-5067, 15090, 485],
  [], [], [], [],
  [], [], [], []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [-27219, 7392], [6133, -4871], [-6991, -10349],
  [], [], [], [],
  [], [-231, 19136, 18767], [20590, -6126, -4297, 8588, -11592], [1566, 18448, 9416],
  [-18519, 13817], [28613, -2663, 7459], [], [],
  [], [], [], [-212, 19246, 19030],
  [1679, 19693, 10032], [-6330, -9374], [13304, -4679], [],
  [], [], [], [],
  [24135, -7047, -5106, 9591, -13365], [3416, -2676], [24651, -1648, 6993], [-3135, 4542],
  [], [], [], [],
  [], [], [25159, -7460, -5070, 10733, -13631], [-27381, 7441],
  [-17754, 13164], [], [], [],
  [], [], [-243, 20308, 20041], [24254, -7165, -4711, 10589, -12518],
  [1991, 24023, 12143], [14186, -4975], [], [],
  [], [], [], [],
  [20876, -6308, -3738, 10021, -10368], [28326, -2347, 7628], [-2859, 3525], []]
private def w9 : List Nat := [45000, 70297, 93306, 95418, 73557, 74855, 108476, 111749, 0, 45000, 75923, 113573, 95098, 84077, 85596, 98362, 0, 0, 44847, 110055, 80492, 69202, 57135, 83257, 0, 0, 0, 45000, 116882, 60199, 73469, 69865, 0, 0, 0, 0, 44976, 95137, 54007, 85125, 0, 0, 0, 0, 0, 44988, 108557, 76697, 0, 0, 0, 0, 0, 0, 44981, 106287, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (2, 10), (7, 12), (8, 13), (12, 3), (13, 4), (14, 8)]
private def A10 : List (List Int) := [
  [], [-7959, 14663], [-128, -5187], [],
  [4182, -3660], [], [], [],
  [], [], [13485, -14654], [],
  [], [3505, 9449], [], [],
  [], [-4743, -1414], [2074, 5546], [259, -17806],
  [-2465, 4379], [], [], [],
  [3275, 2733], [320, -15575], [], [],
  [], [], [], [],
  [351, -480], [], [-2801, -830], [],
  [], [], [], [],
  [67, -1370], [8509, 7090], [], [],
  [], [], [], [],
  [677, -53]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-28504, 16991], [3946, -18661, -29677], [],
  [], [], [], [2240, -20980, 16499],
  [], [-17004, 9195], [-18878, 10308], [3858, -16300, -26316],
  [], [], [], [],
  [2657, -24103, 19616], [], [], [24513, -2154],
  [], [], [], [-9682, -8475, -23166],
  [], [], [-9237, -8057, -22009], [2532, -22820, 18413],
  [], [], [], [],
  [], [-20505, 12266], [-10384, -9022, -24853], [24577, -2100],
  [], [], [], [],
  [], [], [3357, -11518, -19166], [],
  []]
private def w10 : List Nat := [45000, 106082, 95521, 120000, 118455, 64941, 57773, 0, 45000, 71344, 100170, 84130, 120000, 96236, 0, 0, 45000, 88498, 86514, 75597, 70096, 0, 0, 0, 44089, 64555, 79655, 84888, 0, 0, 0, 0, 44982, 89578, 94008, 0, 0, 0, 0, 0, 44905, 113865, 0, 0, 0, 0, 0, 0, 44976]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [1, 4, 6, 7, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(1, 10), (4, 11), (6, 12), (7, 13), (12, 4), (13, 0), (14, 9)]
private def A11 : List (List Int) := [
  [-2396, 2035], [], [1256, 2010], [],
  [], [], [13538, -11574], [],
  [], [-16704, -8289], [-6596, -31113], [],
  [603, 1267], [], [], [],
  [], [], [9971, -8543], [-15644, -12023],
  [], [], [], [],
  [], [-17564, -13459], [], [-5005, 4368],
  [], [], [], [],
  [-4098, -2054], [-4843, -22892], [], [],
  [], [], [], [],
  [1437, 2351], [], [], [],
  [], [], [], [],
  [173, 480]]
private def B11 : List (List Int) := [
  [], [], [], [],
  [-35341, -9144], [11016, -26499], [8167, 26406], [],
  [], [], [], [3520, 28032, -6991],
  [824, 8052], [-28458, -5315], [-1107, -9749], [],
  [], [], [], [],
  [-33773, -8724], [8347, 26924], [], [9917, -17181],
  [], [], [], [],
  [], [], [3026, 23635, -5914], [584, 5746],
  [], [], [], [],
  [], [10826, -25443], [3406, 26761, -6710], [12129, -20992],
  [], [], [], [],
  [], [], [-1063, -9397], [-27135, -5095],
  []]
private def w11 : List Nat := [44505, 120000, 114905, 80271, 53370, 78822, 65939, 0, 45000, 102612, 69423, 77647, 116625, 78094, 0, 0, 45000, 100323, 81242, 62307, 59163, 0, 0, 0, 45000, 93849, 81361, 117793, 0, 0, 0, 0, 43948, 63235, 115528, 0, 0, 0, 0, 0, 44620, 81886, 0, 0, 0, 0, 0, 0, 44986]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 3 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3225921, [84756, 82726, 84497, 97475, 60795, 82427, 90230, 74972, 78633, 84684, 97033, 79166, 87620, 83184, 86759, 65495, 84699, 85221, 77400, 67995, 100937, 86506, 95735, 63404, 95306, 82997, 83958, 53724, 83328, 77273, 83983, 79191, 70303, 75615, 77836, 75899, 71890, 76042, 73180, 83047]),
  (3420430, [85293, 58865, 81549, 81071, 92435, 78588, 116031, 64139, 88962, 86162, 98558, 50661, 101738, 88562, 48757, 79567, 118215, 77443, 110778, 120632, 82042, 83664, 57975, 95129, 100163, 70411, 57795, 93118, 95137, 57214, 79595, 135889, 95090, 95208, 93763, 37439, 80236, 98950, 72855, 110751]),
  (3004187, [113153, 82591, 99811, 65106, 84766, 82910, 58224, 96937, 42209, 87853, 96907, 37884, 80594, 86670, 89226, 62479, 66691, 64539, 69725, 76844, 30280, 67472, 78143, 42035, 53459, 82320, 48001, 84561, 100846, 69992, 67584, 66029, 93542, 48299, 85313, 104062, 72011, 122507, 57927, 84685]),
  (2941040, [120637, 73931, 89972, 62790, 85105, 77976, 57721, 97889, 63272, 78586, 89675, 37253, 71872, 78283, 77797, 60022, 44934, 73196, 74255, 81292, 25488, 55033, 89529, 48698, 72084, 73223, 34394, 79993, 107052, 98141, 61931, 74334, 89852, 54398, 72984, 97598, 78512, 77393, 43361, 110584]),
  (3341442, [88788, 73677, 67762, 67361, 73801, 96298, 98531, 86558, 90287, 67279, 98407, 69103, 101473, 74575, 41386, 81109, 124247, 78696, 138835, 89818, 81290, 67205, 48123, 75367, 101236, 78891, 66288, 108404, 89662, 54143, 81139, 139532, 89834, 89147, 89005, 49036, 61849, 86972, 70469, 105859]),
  (3023471, [45946, 62056, 79851, 97546, 71403, 50178, 83167, 80263, 83770, 76567, 49700, 103886, 61237, 131685, 36973, 46440, 72527, 99871, 89615, 82895, 71159, 63409, 77853, 98200, 71027, 71486, 83817, 77096, 86385, 92421, 85068, 44542, 86675, 35811, 85375, 40877, 77260, 108681, 107385, 53368]),
  (3045603, [62284, 123590, 75100, 66341, 107330, 55074, 67648, 41561, 70322, 58227, 74609, 70620, 65634, 77098, 44946, 96754, 63694, 20112, 71509, 75851, 97968, 94314, 91253, 52905, 98453, 79080, 63843, 72948, 56355, 104280, 74231, 98974, 53029, 104792, 87323, 79081, 108755, 96214, 90936, 52565]),
  (3369372, [22644, 91516, 104002, 58941, 104969, 95228, 67839, 110303, 79489, 77196, 105218, 106906, 94395, 51256, 108915, 66147, 76354, 93689, 90186, 98828, 90760, 99293, 77607, 84670, 52177, 94145, 80281, 84289, 65346, 139663, 103973, 79495, 73983, 78550, 77511, 55936, 67908, 82577, 64872, 112315]),
  (3293945, [110215, 54888, 83888, 58101, 88059, 28467, 94734, 88663, 94475, 69760, 96633, 93246, 53810, 75345, 83016, 122971, 82543, 109498, 86306, 82548, 94620, 87066, 69912, 88598, 92140, 136597, 112142, 95799, 68962, 70138, 99879, 60631, 81293, 65590, 90937, 91119, 99594, 69197, 20540, 42025]),
  (3020971, [76969, 44816, 77270, 49907, 56374, 77613, 97725, 84040, 37101, 89767, 42850, 113400, 97186, 30655, 59284, 74120, 67351, 68341, 41802, 84644, 109368, 83704, 93993, 118875, 59174, 84830, 64844, 85391, 105804, 66888, 66440, 100434, 71174, 79360, 65921, 101553, 65483, 65071, 87982, 73467]),
  (3276105, [78696, 53527, 89841, 113979, 90559, 139949, 68510, 72326, 79226, 98373, 61096, 58675, 92136, 73856, 93944, 107087, 44609, 90514, 75937, 82356, 91947, 67071, 74184, 55585, 85317, 78757, 126544, 97935, 75442, 90831, 58086, 85269, 134504, 93016, 62241, 41539, 90764, 74276, 84905, 42696]),
  (3280079, [76617, 92667, 28474, 63906, 112332, 101258, 91698, 83482, 78531, 95483, 92186, 63440, 63257, 86839, 94493, 94794, 128585, 72755, 116296, 80711, 77171, 108328, 108646, 111938, 70601, 58285, 93491, 68529, 105941, 68348, 41041, 0, 78743, 114330, 54386, 85934, 73994, 79409, 78782, 84378]),
  (3406302, [89895, 61125, 70795, 125413, 99878, 125571, 73044, 114829, 96056, 116670, 69553, 89141, 94387, 72325, 99350, 120783, 44615, 77086, 68818, 58627, 105746, 61210, 55523, 54844, 105297, 90478, 86463, 100166, 77513, 92674, 59461, 89774, 111842, 92284, 59163, 55663, 101406, 95179, 94618, 49037]),
  (3211706, [91417, 58362, 47265, 86246, 67133, 97395, 58966, 60491, 81835, 39230, 104900, 118186, 62916, 67477, 99471, 75026, 86332, 124678, 62211, 95113, 33267, 77366, 54913, 74219, 76437, 79449, 106021, 60585, 59277, 71270, 70994, 103007, 40826, 90154, 90219, 105648, 105790, 104338, 123030, 100246]),
  (3115936, [75799, 73644, 88045, 117221, 53143, 63220, 70477, 83158, 75635, 60071, 63645, 102345, 52488, 133948, 43441, 57835, 75101, 105135, 98733, 83354, 72608, 56955, 91857, 82988, 66828, 69381, 44605, 113752, 82708, 105530, 102424, 46032, 87955, 79541, 95039, 52404, 59439, 58124, 117621, 53707])
]
private def row1 : MatrixRow := [
  (3128168, [74859, 68827, 79806, 78309, 62265, 74250, 90310, 63464, 82817, 89307, 86452, 85076, 73892, 79806, 94940, 71182, 89095, 70914, 79729, 72031, 98145, 87570, 80804, 64692, 94117, 74668, 80477, 54370, 73465, 79600, 88470, 73890, 82241, 73928, 69691, 81772, 62638, 82625, 73715, 83959]),
  (3292294, [78333, 61969, 73263, 104215, 70294, 75228, 115081, 78022, 89116, 69497, 95871, 49769, 102220, 75749, 40398, 90036, 120194, 76622, 115120, 110451, 72371, 89166, 51381, 92852, 76320, 84763, 48520, 94059, 86383, 58006, 80658, 118798, 94403, 93228, 90170, 42070, 62980, 88524, 62343, 113851]),
  (2891818, [114763, 69188, 107570, 40707, 90902, 88082, 48406, 85738, 63256, 83331, 95547, 61338, 81963, 87612, 84711, 49187, 54507, 66496, 74731, 68618, 35491, 45790, 87163, 57256, 76965, 74556, 43963, 94321, 66683, 66725, 44447, 72606, 88913, 57405, 99134, 86352, 67640, 95636, 30036, 84083]),
  (3022794, [103769, 71498, 90631, 68864, 94412, 76976, 60011, 110862, 42325, 94390, 108234, 54417, 91336, 98499, 92956, 59283, 62201, 50464, 70134, 84402, 46805, 60282, 91748, 36972, 73241, 82761, 48113, 88354, 85660, 64986, 43796, 66433, 76908, 37367, 103050, 96796, 84475, 95316, 55295, 98772]),
  (3080063, [84519, 41162, 83100, 50214, 69935, 101550, 97472, 77381, 41331, 73788, 40137, 97733, 97818, 30463, 66302, 70822, 62293, 69807, 57139, 77997, 108281, 68727, 104101, 117331, 47189, 94791, 54706, 87085, 102395, 60412, 102213, 89623, 64109, 86670, 68590, 103067, 81099, 61043, 107730, 79938]),
  (3127696, [61348, 66590, 78812, 85342, 54291, 59380, 67652, 89228, 77066, 75811, 36120, 113872, 53015, 129833, 44076, 67711, 77328, 103125, 87269, 81895, 61579, 69991, 91753, 77645, 75005, 81110, 88641, 91681, 101410, 102424, 97138, 50773, 85532, 50720, 95455, 33204, 77183, 104562, 107853, 74273]),
  (3101205, [59287, 122883, 80173, 71097, 84670, 56552, 65102, 60782, 78050, 83399, 84252, 61859, 69283, 67510, 27237, 99301, 52256, 47515, 87124, 61087, 90077, 99998, 90080, 53567, 83068, 109056, 75251, 73517, 50256, 95513, 68302, 100947, 48376, 119881, 90356, 87639, 88339, 93816, 104990, 58757]),
  (3462146, [26373, 104557, 98321, 76653, 102946, 95713, 85520, 121335, 67743, 69148, 111425, 111055, 104527, 62920, 104442, 55925, 91398, 101598, 84841, 86430, 88849, 78132, 87287, 89114, 48231, 99244, 85787, 65892, 68709, 145550, 100932, 91277, 84686, 85943, 72321, 64853, 89997, 88342, 59970, 104160]),
  (3362021, [118632, 55577, 93989, 79178, 102312, 20934, 83372, 105866, 80751, 56535, 97286, 89071, 68408, 77601, 86021, 108256, 96683, 98335, 89066, 66148, 88932, 93035, 78971, 88705, 85853, 124311, 122302, 99475, 73002, 65272, 104892, 76915, 75509, 72870, 73233, 95294, 88446, 86538, 52006, 42439]),
  (3179935, [109882, 83238, 53435, 65814, 53065, 117032, 78296, 70071, 92430, 84290, 112510, 89922, 49683, 59216, 95718, 80356, 94113, 118690, 43618, 95191, 32400, 82501, 39968, 95682, 67527, 59463, 90276, 68234, 44775, 80524, 87688, 107269, 44682, 75234, 87464, 89562, 103729, 87665, 112692, 76030]),
  (3328954, [31018, 68960, 55107, 98249, 70981, 74545, 45883, 78257, 95930, 69920, 55781, 53790, 117058, 104095, 106853, 102594, 87626, 86205, 53090, 42245, 66194, 91612, 108459, 112755, 111994, 53452, 83404, 112308, 61712, 80558, 106674, 81996, 88353, 96260, 121171, 124401, 83492, 75616, 63514, 106842]),
  (3454185, [74089, 127646, 150737, 90307, 97070, 77750, 74240, 74593, 114937, 74686, 57076, 79577, 71188, 74670, 99962, 75494, 87006, 104252, 87492, 91325, 86809, 102084, 66543, 67254, 76106, 65206, 85159, 65900, 123741, 47537, 75476, 94606, 102640, 54236, 76204, 112754, 102514, 62353, 108146, 94820]),
  (3203428, [89809, 68924, 60571, 122590, 102123, 116429, 86373, 83530, 79536, 100237, 87040, 82708, 84734, 87313, 74394, 138618, 33580, 91314, 78815, 60042, 106599, 42206, 71746, 57307, 78442, 67559, 94920, 79357, 69600, 79367, 56210, 96734, 124501, 67269, 43071, 54536, 91623, 55384, 76828, 61489]),
  (3229037, [80238, 137401, 83475, 73633, 97163, 86876, 78493, 52433, 81059, 79793, 89077, 86326, 79788, 53491, 26025, 92406, 61351, 20285, 87788, 72715, 72269, 95207, 84725, 52720, 122395, 92670, 73912, 71442, 76353, 103176, 91915, 79109, 62848, 112064, 113068, 81749, 98558, 85439, 92985, 46617])
]
private def row2 : MatrixRow := [
  (3195985, [81449, 76806, 77707, 91645, 59397, 84406, 85166, 74238, 83153, 80060, 82449, 87064, 72769, 73439, 100180, 69090, 95613, 71403, 87025, 74104, 98745, 76031, 98353, 62784, 95462, 80241, 72178, 66152, 69326, 79800, 93374, 83008, 78485, 77750, 72873, 85158, 68215, 85098, 69575, 76214]),
  (3311842, [80994, 68274, 79502, 88737, 79637, 82083, 122985, 85733, 95406, 70150, 99382, 51244, 113668, 83532, 54763, 89667, 128087, 63887, 108600, 94131, 92114, 69903, 41347, 86390, 83329, 58606, 63735, 93890, 84666, 51172, 76514, 115812, 83778, 76226, 108492, 27678, 87510, 98116, 66262, 105840]),
  (3073692, [107353, 66058, 92605, 48122, 88849, 68840, 69123, 84919, 49878, 102512, 104604, 53283, 78500, 104327, 100735, 64039, 54443, 70486, 73362, 86445, 35767, 52072, 96793, 43079, 67396, 84388, 28768, 84183, 104066, 81321, 59884, 78259, 83903, 65041, 89232, 103026, 96449, 95515, 57101, 98966]),
  (3305981, [119491, 66955, 82386, 48121, 102663, 28177, 87519, 108469, 88394, 64202, 97992, 82236, 48971, 76383, 83021, 107698, 73569, 103801, 98150, 72191, 91424, 98780, 73458, 79377, 83802, 123728, 130616, 93874, 70750, 54179, 113362, 81048, 92577, 69735, 83262, 85243, 79806, 72138, 47395, 41038]),
  (3118931, [84286, 43365, 91913, 44806, 66113, 104482, 110832, 86110, 48304, 85524, 32404, 99594, 102183, 44330, 50941, 75687, 48489, 77225, 54562, 67601, 107077, 82951, 115905, 113839, 47112, 81424, 76415, 85978, 79425, 52922, 84331, 102179, 72244, 97218, 69735, 94570, 72622, 75333, 95159, 93741]),
  (3116100, [55391, 83261, 69808, 91585, 42297, 60371, 67702, 107782, 87530, 95274, 59096, 116946, 63787, 134571, 31074, 52828, 82039, 96883, 81511, 91902, 65203, 66243, 97674, 82731, 74674, 61190, 91486, 81945, 97228, 92767, 82691, 75345, 81958, 49622, 93887, 52568, 81655, 76736, 89029, 49830]),
  (3265263, [73631, 140535, 73257, 64450, 100674, 68816, 78071, 62486, 77321, 71494, 96864, 58225, 70614, 69915, 28962, 102289, 51056, 44354, 69870, 76627, 101334, 96276, 97582, 51716, 113892, 98253, 63569, 68166, 73506, 105394, 86740, 96031, 60540, 122791, 96176, 83995, 101835, 97516, 116682, 53758]),
  (3284453, [49125, 93980, 112988, 64789, 107387, 83100, 73964, 102973, 95582, 71942, 99833, 93897, 112023, 62073, 100669, 46069, 88076, 91673, 79221, 82747, 90872, 65756, 57493, 85610, 39205, 73640, 88314, 77890, 72485, 149875, 107078, 65951, 53941, 104752, 65009, 57179, 90870, 80839, 53574, 92009]),
  (3256325, [86295, 110041, 20972, 60754, 103439, 106481, 89054, 88634, 93379, 84222, 77451, 70089, 59483, 77957, 95761, 84942, 108675, 87516, 125526, 68653, 81148, 92850, 108010, 114613, 67025, 76043, 96866, 62733, 115862, 69271, 20089, 26350, 73566, 98990, 71465, 78659, 68513, 83819, 70951, 80178]),
  (3337750, [64374, 119765, 150909, 80985, 99000, 65135, 86931, 88477, 111503, 83141, 48179, 84966, 85499, 65147, 102595, 76622, 79501, 94355, 103778, 107918, 76588, 101698, 64698, 69577, 114121, 58895, 60315, 87225, 74923, 41336, 59596, 79275, 82945, 51347, 52523, 116513, 103687, 43258, 114515, 85935]),
  (3308276, [51862, 86582, 62113, 90612, 57514, 63513, 45423, 68491, 92210, 90182, 83833, 39853, 97857, 109247, 109040, 103316, 62062, 73202, 68129, 30821, 76764, 84687, 79947, 136784, 101680, 81512, 95192, 103167, 86056, 90508, 110200, 92170, 85020, 71805, 92931, 101919, 57164, 67611, 83785, 123512]),
  (3587803, [103736, 95623, 143116, 90102, 113681, 72501, 72414, 91843, 115160, 83001, 45128, 108022, 94050, 80887, 84777, 83861, 125287, 79800, 80672, 92732, 71852, 106101, 87747, 85364, 109680, 75430, 70781, 66138, 83978, 90662, 56852, 100296, 116132, 47125, 74135, 122466, 103215, 52473, 106283, 104700]),
  (3355769, [20842, 101387, 93180, 72572, 102358, 87604, 77284, 94146, 72453, 81815, 101911, 100736, 102709, 55577, 100614, 51291, 88883, 94420, 77082, 107010, 98202, 70542, 66477, 64161, 36207, 114337, 105839, 79998, 59034, 136744, 90495, 57273, 98930, 86808, 85777, 68547, 91702, 76848, 70781, 113193])
]
private def row3 : MatrixRow := [
  (3278845, [85413, 79527, 83220, 82332, 77031, 79288, 88112, 73192, 75423, 94477, 86445, 67004, 75086, 84494, 92263, 67758, 99644, 84780, 76724, 80925, 96721, 72804, 107990, 65021, 93112, 65364, 88483, 63132, 73416, 84997, 93842, 86472, 79174, 83699, 75138, 86608, 73205, 92175, 85976, 78378]),
  (3331678, [68796, 66183, 61475, 77526, 78765, 76114, 109424, 80440, 87106, 72144, 87596, 45535, 100336, 59800, 61176, 91517, 128463, 83972, 120676, 101866, 71624, 86266, 43296, 92498, 110565, 80995, 47298, 104403, 99143, 62774, 92908, 113997, 95814, 78381, 90212, 43856, 56552, 113384, 83127, 105675]),
  (3403492, [38410, 98318, 99646, 82013, 122204, 96777, 78553, 108390, 78805, 76715, 91922, 115946, 113727, 75006, 107905, 59689, 87705, 93136, 89123, 95025, 89448, 99913, 81699, 69105, 32369, 96590, 77980, 69896, 66554, 147822, 95199, 93273, 54927, 84430, 92126, 63582, 65240, 72798, 46914, 94612]),
  (3349552, [98104, 65250, 82591, 58564, 78335, 19035, 92999, 121323, 73777, 66896, 87933, 90299, 58560, 80939, 93297, 119997, 81277, 113998, 90249, 75073, 101645, 96148, 80687, 81276, 82615, 116277, 114379, 96252, 70989, 66637, 98912, 89933, 78541, 76928, 77289, 96165, 110662, 93577, 25517, 46627]),
  (3071197, [90009, 35743, 93876, 63614, 75497, 79321, 79656, 94440, 31092, 89899, 49771, 98103, 92800, 45575, 55100, 78454, 70359, 66953, 50772, 78372, 118274, 85437, 88365, 121391, 49865, 67954, 65879, 85267, 111248, 56958, 89579, 96384, 58854, 99345, 61571, 96373, 62523, 60118, 96869, 79537]),
  (3050919, [53782, 68519, 74340, 107563, 50707, 55146, 67987, 76565, 78812, 63843, 40921, 108193, 50750, 124574, 40484, 70133, 70302, 109178, 95483, 82039, 57587, 86922, 98700, 79497, 71295, 82498, 66874, 66254, 94220, 99162, 96149, 60688, 96491, 38383, 95666, 50356, 55237, 93968, 105046, 66605]),
  (3089439, [66762, 124082, 73525, 46424, 114804, 62719, 77959, 46134, 64993, 46463, 86535, 67659, 76907, 78584, 34803, 101261, 58441, 41670, 58226, 76819, 77605, 98898, 76768, 57519, 112869, 95512, 69386, 60263, 80775, 105379, 81753, 88489, 73749, 109339, 89532, 67949, 96757, 85214, 109535, 47378]),
  (3429409, [51203, 116762, 77948, 105467, 58791, 90142, 80510, 82507, 75268, 78029, 69184, 47220, 107413, 125506, 107831, 74593, 66542, 75988, 66250, 31111, 68783, 71564, 72448, 145335, 112354, 82440, 97884, 112429, 89744, 90429, 110332, 94582, 82741, 93586, 96431, 120340, 80861, 63752, 66597, 88512]),
  (3447821, [87632, 41653, 90284, 136896, 93316, 128782, 74468, 69387, 78912, 111490, 91807, 88868, 103983, 92347, 96561, 135581, 38788, 97386, 87149, 82708, 101982, 74616, 76107, 52753, 94909, 84286, 88530, 97054, 73220, 103150, 41738, 81370, 127187, 92868, 53073, 50120, 100117, 83430, 99589, 43724]),
  (3270536, [99036, 79026, 40364, 72174, 101255, 100295, 87425, 80565, 115670, 86045, 82197, 77975, 73770, 77371, 64602, 75886, 118001, 69611, 106366, 68050, 91512, 104100, 99219, 111489, 80354, 88946, 101170, 66800, 96397, 91705, 24154, 16331, 77525, 85813, 61864, 97988, 77095, 61401, 66828, 94161]),
  (3429176, [65240, 99130, 48334, 92886, 79538, 77798, 32482, 74395, 81721, 88838, 80588, 60517, 128433, 116062, 116785, 93751, 50987, 63705, 63570, 60723, 89645, 78431, 87269, 130896, 108895, 91919, 96036, 94430, 67137, 70000, 117754, 78066, 82595, 77164, 97361, 98537, 97834, 83085, 78984, 127655]),
  (3402450, [119738, 59795, 64899, 67672, 80170, 26303, 91678, 121901, 101894, 78002, 88026, 80869, 41189, 88508, 98770, 107611, 87302, 73685, 88069, 96147, 82197, 81302, 80855, 70656, 58517, 130722, 118515, 109656, 76493, 68064, 119329, 91563, 86352, 90426, 90427, 99576, 100770, 78328, 55379, 51095])
]
private def row4 : MatrixRow := [
  (3170109, [92167, 81502, 86651, 89191, 61220, 81191, 76665, 64545, 70796, 84730, 73540, 76279, 77311, 75638, 91523, 82459, 95376, 84696, 81900, 70226, 97788, 79224, 95690, 65840, 90170, 69683, 82763, 61421, 71489, 82521, 94434, 74026, 72087, 80650, 74519, 70085, 72612, 84389, 63190, 89922]),
  (3149600, [55483, 126211, 79193, 64555, 90709, 71070, 83785, 56881, 71369, 75402, 104508, 66908, 63211, 63725, 20383, 96594, 52533, 34520, 79683, 63383, 98324, 94314, 93290, 59827, 112766, 97999, 70060, 57264, 61014, 99958, 72732, 93844, 68326, 106770, 91820, 87416, 111063, 94652, 104389, 53666]),
  (3394661, [24861, 84868, 115064, 88363, 120496, 86574, 69770, 117024, 88345, 74042, 114339, 103087, 93056, 58046, 95517, 54689, 88722, 89217, 88412, 92147, 80058, 82543, 78790, 89759, 42195, 86938, 85852, 55828, 76122, 146188, 108838, 80988, 69180, 96690, 81339, 66529, 83366, 66126, 59605, 111088]),
  (3337821, [104535, 60523, 97563, 52755, 94150, 26983, 103355, 91634, 95878, 61307, 104947, 82360, 75727, 83612, 83529, 108424, 74605, 100018, 88584, 82780, 105407, 77463, 74094, 89229, 79499, 107563, 121396, 105746, 67250, 68118, 110437, 62987, 81480, 66845, 82698, 97896, 102144, 88876, 38140, 37284]),
  (2988797, [89407, 28493, 81440, 58036, 66307, 98390, 98291, 83597, 55338, 82057, 34562, 93487, 104638, 31606, 50262, 65155, 46528, 65196, 36933, 74374, 119189, 88960, 83211, 113040, 45208, 82496, 65260, 81307, 104340, 63068, 82185, 94282, 59894, 84779, 77621, 91257, 83157, 54918, 85332, 85196]),
  (3075105, [54033, 78627, 75882, 104166, 46031, 67105, 86365, 80587, 82665, 69926, 41888, 118206, 67952, 126208, 33971, 63912, 58709, 105712, 104058, 90989, 50611, 72934, 96425, 88326, 68059, 80079, 78098, 76477, 85522, 86454, 88444, 59283, 82097, 41632, 95371, 47370, 69701, 100620, 94940, 55670]),
  (3354481, [66502, 118466, 150362, 88051, 91269, 73902, 66166, 80051, 137689, 86586, 41109, 85727, 84107, 62430, 88869, 87143, 81504, 89925, 85025, 90717, 78298, 112497, 70218, 69395, 104416, 55569, 62689, 75213, 89236, 42401, 70127, 83362, 107185, 49941, 59125, 123762, 97997, 58010, 94995, 94445]),
  (3316816, [106033, 74223, 56926, 72670, 58215, 115950, 85225, 44690, 89855, 88300, 121414, 94383, 53722, 67978, 104127, 80974, 94206, 120649, 30549, 104961, 24520, 110534, 71511, 87673, 76338, 75672, 107723, 79223, 57981, 69907, 81100, 107909, 46520, 77205, 83221, 78486, 118959, 88642, 123009, 85633]),
  (3216451, [123034, 105145, 43049, 90567, 68647, 95212, 65448, 62757, 68940, 66533, 111879, 119518, 76555, 63904, 83029, 58043, 89031, 98249, 39291, 116735, 56005, 88064, 38211, 94314, 70571, 59209, 97419, 85475, 34787, 81224, 85451, 91350, 75566, 71801, 69443, 97634, 88512, 92335, 103439, 90075]),
  (3291551, [108056, 102027, 20216, 60363, 109364, 91753, 77777, 91703, 125781, 89465, 70378, 73228, 50355, 89732, 81763, 80938, 100044, 85557, 112800, 82371, 94092, 88181, 109511, 98104, 61126, 66982, 89115, 81892, 115574, 97705, 28587, 28320, 65647, 112758, 69105, 79947, 72289, 69451, 71611, 87883]),
  (3084889, [74486, 50794, 73665, 50617, 79023, 110388, 96092, 91403, 23802, 74886, 39584, 79255, 104362, 40547, 81692, 79586, 80184, 78318, 81216, 75067, 105315, 91774, 95719, 109512, 37499, 83083, 60211, 73881, 105858, 49077, 98194, 82222, 60893, 80696, 79607, 103483, 77144, 60396, 113830, 51528])
]
private def row5 : MatrixRow := [
  (3202299, [85248, 85972, 87957, 91552, 61339, 70809, 91245, 80428, 89116, 88432, 83532, 82174, 92127, 66479, 91472, 79630, 84923, 76468, 74510, 80347, 71510, 69083, 89603, 77641, 95755, 74880, 87964, 53204, 83976, 74187, 91950, 72542, 77436, 92815, 84678, 69414, 57712, 78318, 78004, 77867]),
  (3204787, [66669, 95734, 53834, 88196, 79873, 78219, 106964, 69706, 85661, 85642, 87620, 72227, 101882, 85185, 62473, 75693, 137192, 53700, 98384, 99940, 79730, 72066, 47425, 74346, 71352, 90452, 55888, 124509, 93654, 33853, 86264, 116637, 86589, 77419, 66538, 29561, 84384, 77611, 57159, 94556]),
  (3129932, [98784, 78939, 100501, 69712, 64414, 80714, 72859, 95287, 52815, 93513, 107008, 52194, 74316, 71318, 101872, 57779, 57854, 67025, 68463, 78715, 25981, 73140, 92873, 50067, 59771, 92192, 48583, 106481, 106161, 83468, 49599, 58628, 100936, 63633, 104510, 102917, 86344, 130231, 64082, 86253]),
  (3040791, [103428, 66198, 120680, 64567, 73858, 97907, 65315, 100455, 47258, 73858, 110315, 50798, 76905, 94505, 78551, 60575, 59990, 54774, 76609, 79838, 17377, 74022, 77058, 64882, 73371, 62313, 54062, 96324, 101483, 79075, 63618, 50057, 90168, 81829, 84169, 105231, 87092, 103434, 40944, 77898]),
  (3276358, [67302, 60715, 56987, 80451, 68172, 56437, 104337, 62161, 92102, 63406, 100119, 64160, 119278, 78355, 73075, 89529, 146047, 66951, 110710, 91614, 77764, 81725, 68832, 65620, 70966, 68006, 45158, 126353, 84007, 61232, 79268, 114752, 109756, 94458, 88579, 43816, 93430, 71143, 81668, 97917]),
  (3231184, [75250, 65132, 70476, 88682, 70547, 64469, 64029, 99090, 88295, 99506, 50153, 122544, 47757, 126057, 31600, 68037, 77783, 102139, 81824, 106830, 71877, 69151, 91157, 84678, 98324, 50738, 75057, 101358, 105476, 98299, 89816, 56265, 72692, 58656, 120832, 45941, 78494, 84771, 106061, 71341]),
  (3520673, [141426, 44487, 113583, 67548, 109227, 49902, 76374, 100460, 103112, 67436, 93280, 86492, 75799, 88545, 59461, 103849, 120256, 74813, 81864, 71424, 86876, 103622, 90341, 102235, 91650, 138381, 129042, 80965, 72294, 87984, 92344, 83786, 103266, 60369, 101358, 96626, 81368, 66363, 55187, 67278]),
  (3350294, [88260, 56184, 77770, 117924, 88165, 125020, 82361, 62399, 74262, 117374, 73747, 85028, 99177, 93060, 106903, 136110, 40356, 98617, 67622, 90474, 104383, 64735, 63605, 58497, 91011, 91360, 85012, 88313, 87252, 98549, 42378, 83532, 113440, 87652, 55415, 51599, 90603, 80501, 84197, 47447]),
  (3308862, [73680, 129192, 157466, 75765, 80078, 66378, 69810, 79345, 120921, 75741, 31969, 93360, 79859, 71095, 86813, 83449, 79098, 97441, 97297, 86525, 88270, 101322, 63621, 61411, 86881, 54964, 69404, 87428, 69778, 47080, 61800, 80621, 96261, 58991, 63075, 127851, 88173, 58611, 103601, 104437]),
  (3316594, [85128, 46350, 65824, 133183, 112058, 133453, 92363, 101801, 92533, 98502, 90926, 74242, 96675, 79163, 92363, 118651, 38666, 77485, 79322, 64683, 105131, 65743, 73224, 42266, 99798, 56383, 102821, 94211, 80769, 86887, 60204, 87780, 102844, 62576, 58147, 57678, 88573, 71328, 88331, 58529])
]
private def row6 : MatrixRow := [
  (3294890, [85145, 84285, 82087, 72630, 59482, 77925, 96144, 68322, 88386, 95192, 94316, 88634, 78058, 85398, 97784, 76357, 83803, 69188, 80196, 80037, 80802, 87183, 91780, 64516, 90024, 85935, 95281, 59329, 99049, 79059, 91358, 83072, 79892, 89024, 80561, 82042, 64687, 78186, 85321, 84420]),
  (3278222, [59484, 70952, 66203, 101020, 63681, 79115, 123931, 75251, 83328, 73830, 95498, 58901, 103724, 85352, 47872, 86898, 122330, 68750, 121147, 105534, 68237, 89326, 44897, 82398, 83479, 79977, 48970, 100887, 85916, 41485, 84303, 102069, 99036, 111289, 77163, 47687, 91318, 84040, 58744, 104200]),
  (3008256, [100798, 78053, 98373, 78787, 91017, 75554, 48722, 86543, 48134, 75419, 116635, 51170, 98681, 69876, 81697, 52442, 57971, 70324, 78150, 81168, 35150, 63803, 93791, 41168, 57123, 68017, 68589, 102666, 102370, 62878, 61440, 54761, 99399, 64855, 110338, 99274, 57903, 101750, 48903, 74564]),
  (3002201, [95670, 73275, 111691, 67520, 74085, 105072, 32703, 93404, 54767, 83308, 96966, 43675, 77555, 66431, 81379, 54141, 63913, 64269, 81856, 81703, 25760, 69356, 96454, 47990, 66112, 76170, 67451, 100168, 92447, 58126, 69124, 64515, 104135, 84256, 102931, 93810, 66883, 97416, 43794, 71920]),
  (3024420, [87785, 39796, 72493, 68356, 80063, 87274, 115365, 88232, 27716, 76891, 47277, 107722, 87174, 31215, 70652, 41469, 51657, 57287, 60593, 75402, 112220, 88041, 80359, 108476, 77465, 80843, 75225, 93407, 97874, 66463, 65145, 91780, 53526, 73750, 67978, 96702, 77596, 54130, 97753, 91268]),
  (3537435, [80981, 126481, 79013, 74075, 81907, 98049, 68729, 115761, 63946, 78370, 91044, 101596, 128068, 55140, 97887, 63981, 63375, 102572, 92237, 133750, 102423, 91495, 64599, 90960, 65597, 84557, 86956, 67369, 64458, 141875, 129656, 63380, 89361, 77713, 83320, 66126, 86328, 95998, 67635, 120667]),
  (3134055, [96819, 78582, 55782, 86582, 75176, 110812, 74622, 44035, 89382, 75092, 124774, 106915, 45997, 60350, 86007, 81605, 89840, 115876, 48457, 93269, 31259, 86969, 45099, 99343, 71651, 55548, 85740, 71719, 40793, 76182, 74161, 109067, 48177, 69429, 79965, 93798, 93795, 90977, 104704, 65705]),
  (3282607, [77393, 57522, 92728, 115007, 68148, 108891, 73072, 104345, 98384, 95056, 87056, 77111, 98800, 91997, 106635, 122984, 58236, 72128, 42350, 82785, 107279, 63079, 51787, 58913, 82130, 95917, 91199, 105744, 67939, 96547, 41043, 67915, 110792, 95130, 44612, 53622, 65378, 93193, 111657, 48103]),
  (3418048, [87020, 113933, 149949, 86359, 107443, 69246, 87111, 60878, 123571, 88054, 43263, 77097, 66541, 70414, 94602, 71004, 100536, 89672, 94047, 95211, 91676, 86171, 80665, 81532, 94312, 60784, 58341, 72375, 84116, 62336, 62995, 91114, 112432, 42206, 61042, 122112, 113274, 57046, 106535, 101033])
]
private def row7 : MatrixRow := [
  (3208421, [79861, 83956, 77131, 92289, 67386, 74749, 87893, 59859, 83282, 86392, 80972, 87715, 84105, 76423, 98398, 77820, 93928, 78619, 75532, 71957, 87385, 85737, 93862, 57180, 84030, 69099, 85386, 62765, 86736, 78911, 97809, 81992, 79740, 83448, 79225, 88007, 58522, 84710, 67864, 77746]),
  (3223264, [66554, 68539, 72664, 77790, 56773, 79571, 113796, 68336, 105732, 67426, 83949, 28803, 109553, 69900, 68933, 66550, 131509, 80414, 103982, 95601, 67402, 78958, 63088, 76281, 89543, 92165, 56648, 123448, 91417, 61419, 82687, 119661, 96364, 91929, 52267, 28611, 91365, 86147, 75317, 82172]),
  (2991222, [108690, 83245, 101286, 60562, 101900, 97139, 63764, 92125, 53362, 97456, 89789, 52428, 73887, 91568, 88145, 58307, 69464, 60699, 57709, 81289, 22677, 54248, 89195, 47360, 61500, 88996, 41277, 108475, 85655, 62438, 63867, 64709, 81955, 61877, 90459, 97280, 60906, 102051, 42165, 81318]),
  (3365147, [107247, 55251, 80842, 69011, 99439, 12009, 98995, 93021, 83662, 80059, 109142, 85127, 56533, 64939, 80521, 111301, 71218, 103337, 90700, 73627, 83951, 85156, 89789, 84807, 83688, 118529, 128701, 100928, 72212, 66954, 113958, 70222, 107686, 67563, 82032, 89344, 114573, 69749, 40578, 68746]),
  (3096608, [79065, 119179, 64893, 79063, 102058, 59237, 51636, 73149, 79814, 91271, 75997, 59783, 55832, 39497, 34902, 84707, 68947, 22449, 82386, 66505, 90343, 82168, 82346, 52903, 113537, 85877, 73148, 78116, 70122, 103025, 91726, 85041, 46374, 119524, 99463, 63377, 109085, 103152, 110037, 46874]),
  (3161598, [81829, 79218, 29675, 59206, 107527, 94092, 77304, 85415, 102108, 54646, 77441, 76105, 61562, 88251, 102461, 90634, 107942, 73448, 95576, 67051, 94636, 103395, 107957, 106828, 61145, 68888, 95215, 61589, 91950, 78400, 9589, 24921, 84141, 95531, 64523, 80127, 75550, 72582, 74674, 98466]),
  (3245412, [115072, 70876, 59328, 78668, 56693, 120848, 86650, 62268, 89683, 68523, 101043, 93461, 51315, 70019, 85654, 94263, 93731, 108193, 48428, 115810, 35985, 104006, 49487, 95343, 67075, 54614, 101476, 69392, 35502, 84743, 83439, 109302, 45635, 81322, 100063, 97275, 101403, 77453, 102765, 78606]),
  (3415627, [59964, 106362, 59504, 92066, 69506, 90364, 61469, 82368, 85072, 80003, 73822, 51221, 105753, 122707, 113987, 81540, 51494, 74407, 61844, 33543, 84785, 67466, 76803, 150624, 117805, 80788, 91532, 99407, 79742, 74745, 113817, 90585, 86336, 80381, 102784, 101390, 83203, 82715, 75310, 118413])
]
private def row8 : MatrixRow := [
  (3190218, [77640, 84345, 85467, 72485, 79272, 79726, 99483, 77925, 81715, 94922, 81434, 86202, 77688, 82499, 92213, 85340, 88984, 63388, 70004, 84342, 69657, 70863, 79996, 69775, 89617, 78291, 98463, 58584, 85899, 68638, 95396, 79045, 69613, 79664, 74207, 75016, 54281, 78652, 82559, 86928]),
  (3285981, [82453, 79785, 75049, 94189, 64014, 68889, 109914, 71589, 90841, 85061, 94629, 63582, 107434, 73870, 70191, 86115, 120202, 49753, 126900, 95520, 73196, 95415, 51665, 100643, 69290, 79725, 46152, 108624, 79132, 46829, 70830, 114626, 85786, 88121, 81277, 22021, 91207, 102527, 71202, 97733]),
  (3555393, [43418, 88665, 107981, 66174, 110748, 94303, 75833, 122364, 79255, 76951, 96050, 113664, 101692, 66990, 113571, 75262, 114984, 86416, 77251, 97195, 77814, 92020, 102683, 80190, 50710, 107301, 73016, 70688, 74641, 157046, 99437, 87998, 89280, 80844, 90618, 64572, 100165, 68757, 68371, 110475]),
  (3145711, [54725, 60420, 69927, 109629, 79239, 58495, 65237, 90251, 67964, 50078, 36165, 111699, 44117, 124578, 41981, 53402, 69724, 112164, 116672, 67948, 49304, 66991, 84054, 66126, 80073, 93880, 96279, 73639, 104799, 81773, 90090, 74953, 73465, 62771, 88733, 56692, 81151, 110257, 121843, 104423]),
  (3436559, [71083, 83699, 57563, 105678, 81345, 68762, 78373, 69394, 82608, 83789, 58022, 58398, 93712, 128420, 122518, 76464, 81687, 65818, 73769, 65275, 67027, 73302, 86025, 138886, 103399, 69432, 89079, 110809, 74802, 98409, 102939, 106326, 88628, 105260, 115655, 129132, 72556, 51658, 72257, 74601]),
  (3156678, [72276, 100528, 28785, 54902, 89125, 104109, 69569, 96967, 73999, 93829, 66123, 59572, 57860, 71276, 98627, 93362, 122844, 90523, 127974, 76952, 100919, 88859, 104430, 107058, 49372, 62061, 76423, 59002, 91484, 65673, 45165, 18862, 66339, 95514, 58869, 100048, 79730, 80346, 95437, 61885]),
  (3236939, [113853, 92769, 26117, 45959, 94758, 103088, 63768, 72352, 117764, 79940, 74915, 60779, 68498, 86721, 84502, 85973, 96968, 95471, 120627, 80956, 101071, 92342, 98854, 101044, 76032, 69184, 94281, 60260, 116002, 101622, 26729, 40810, 61285, 92753, 71712, 80043, 61812, 63711, 59499, 102115])
]
private def row9 : MatrixRow := [
  (3216737, [73613, 75999, 86939, 79435, 61595, 75052, 94426, 64938, 70589, 96364, 87021, 86898, 78191, 91871, 100125, 82509, 89718, 67889, 84155, 76841, 80443, 78787, 83527, 66765, 91769, 77602, 89102, 55787, 81386, 75339, 92165, 68585, 79918, 90236, 66912, 87411, 73731, 85643, 79400, 88061]),
  (3084107, [74742, 123166, 48102, 55373, 102550, 66514, 45304, 47010, 71323, 49218, 84773, 67637, 92187, 79368, 55863, 91534, 55992, 30612, 62294, 94357, 97541, 101947, 90004, 57834, 108611, 107207, 63222, 57201, 73602, 85272, 99060, 84270, 70092, 94905, 93038, 64253, 103499, 75284, 104349, 54997]),
  (3189101, [95969, 53657, 96607, 53998, 74100, 112174, 114135, 76619, 44441, 67381, 69107, 109794, 85913, 49682, 52548, 82179, 51242, 67030, 65321, 41393, 122318, 61833, 116560, 106392, 48147, 73835, 70270, 96241, 115829, 47046, 99182, 93697, 76281, 81813, 75559, 91754, 96044, 45792, 93941, 113277]),
  (3392205, [71391, 136086, 131069, 92219, 89742, 83350, 75270, 79404, 98426, 81864, 44559, 73728, 76640, 67819, 100812, 78339, 94298, 105742, 94836, 114457, 106891, 79622, 61980, 75432, 85487, 71145, 76310, 72903, 94707, 38676, 69517, 80126, 92773, 53245, 88837, 122371, 92673, 53067, 112295, 74097]),
  (3366049, [54353, 91924, 54632, 113574, 70080, 83955, 77834, 87505, 83793, 75997, 61151, 45771, 94284, 114643, 107942, 87383, 65847, 78095, 70797, 33284, 65939, 78232, 74184, 138682, 116899, 80654, 81351, 114394, 75656, 106671, 106022, 89503, 69687, 85255, 112182, 123547, 61184, 60804, 71203, 101156]),
  (3176690, [97955, 60502, 51261, 81734, 56669, 109603, 82992, 52290, 97935, 67584, 130039, 96143, 51450, 62677, 90600, 67838, 78239, 124457, 45489, 104316, 44578, 101580, 56483, 88969, 75030, 58132, 89514, 71325, 42574, 73595, 68027, 107552, 51927, 72416, 83966, 98406, 105705, 84071, 111302, 81765])
]
private def row10 : MatrixRow := [
  (3271988, [85820, 75104, 92549, 94813, 74753, 66989, 90864, 65411, 82856, 93938, 92144, 97824, 91396, 98138, 92539, 76174, 82518, 77046, 75406, 85809, 82038, 72494, 81877, 69567, 81476, 87010, 86725, 56984, 82961, 75862, 68516, 78926, 72561, 102575, 86363, 86937, 69828, 76603, 80593, 80001]),
  (2910529, [118468, 58462, 77212, 66628, 87307, 68156, 46880, 107505, 56210, 82330, 97564, 29057, 76706, 91410, 97433, 48295, 57553, 53037, 73997, 94439, 43258, 45548, 90675, 42832, 59299, 75753, 43025, 79310, 88017, 79879, 63583, 80852, 86150, 46667, 66188, 101909, 76184, 104339, 53079, 95333]),
  (3275775, [87840, 72276, 73450, 104895, 67582, 78673, 85403, 95113, 87026, 92151, 49783, 108490, 74022, 138953, 36889, 79142, 69089, 98494, 105048, 77962, 80264, 83162, 107243, 67624, 61728, 64187, 76285, 98643, 76319, 84222, 106770, 41482, 64829, 37300, 115873, 60213, 72065, 98704, 121622, 74959]),
  (3180919, [65747, 128931, 80793, 45451, 95645, 71524, 79155, 57437, 75829, 71092, 93151, 51874, 69905, 80209, 20696, 98262, 74183, 60620, 71273, 67899, 98102, 76367, 113353, 55461, 116189, 103472, 46482, 55958, 61141, 109693, 87854, 105550, 62514, 112023, 77619, 84961, 104730, 97620, 98824, 53330]),
  (3390001, [84958, 45124, 95846, 113943, 98328, 114473, 69097, 83192, 80000, 83183, 81031, 78792, 76704, 78792, 103259, 149727, 53689, 82587, 75940, 72466, 107208, 78569, 60608, 64330, 97365, 66773, 99819, 108547, 90029, 109452, 59064, 95487, 115630, 93520, 38021, 54205, 62741, 102235, 106210, 59057])
]
private def row11 : MatrixRow := [
  (3169254, [83102, 99703, 80335, 89754, 68712, 79979, 77904, 72147, 90945, 72366, 75944, 101498, 66536, 84780, 87053, 84799, 77836, 68727, 63190, 85145, 82646, 65946, 63844, 77669, 70425, 89196, 82216, 77738, 80182, 70662, 73433, 74406, 92110, 96423, 84707, 87208, 61474, 78723, 68001, 81790]),
  (3287944, [34866, 98897, 93180, 85854, 104862, 98049, 81368, 110430, 91644, 74619, 101982, 97696, 106213, 54089, 94067, 66405, 74486, 98390, 100737, 117491, 80895, 87429, 85212, 76305, 39801, 84506, 63939, 54883, 78183, 154748, 111174, 93337, 57476, 75647, 80200, 54330, 53011, 53691, 30449, 87403]),
  (3152749, [94937, 49797, 95529, 38028, 98733, 41463, 76721, 89283, 82711, 68882, 101475, 95374, 58540, 81327, 79301, 91827, 86880, 114944, 93726, 56060, 99214, 84854, 65925, 87042, 105849, 125965, 113519, 86889, 72714, 63579, 90590, 74264, 79751, 37550, 90878, 83607, 84742, 74700, 15775, 19804]),
  (3323598, [60164, 99468, 61578, 86884, 59154, 66766, 89310, 81900, 90458, 100518, 74487, 39668, 115673, 126795, 106265, 70819, 60565, 77886, 67957, 14272, 82132, 93997, 71929, 132631, 80643, 69275, 108329, 83209, 49450, 94454, 79533, 118851, 76915, 74566, 111895, 116584, 64039, 86361, 91310, 86908])
]
private def row12 : MatrixRow := [
  (3244242, [86338, 69334, 92191, 79597, 82501, 73003, 90863, 79899, 72837, 88737, 84047, 85522, 73713, 84429, 91791, 77328, 87877, 85330, 83991, 77003, 86821, 69911, 88476, 63737, 103192, 72849, 83551, 62824, 70898, 77366, 93241, 75802, 70120, 100027, 65173, 86226, 62107, 84272, 85819, 95499]),
  (3293679, [75950, 66034, 83081, 95406, 64632, 64605, 119492, 72152, 88669, 59077, 96430, 46581, 119010, 78837, 63073, 72800, 134650, 77069, 108727, 104353, 85494, 75397, 49318, 93281, 88507, 74277, 68871, 98864, 83320, 38955, 70828, 104395, 85157, 97899, 92946, 23099, 102669, 103382, 58186, 108206]),
  (3080975, [71859, 76850, 85168, 104950, 41220, 75375, 47259, 90169, 82510, 57775, 42463, 117705, 47280, 125717, 33101, 53427, 70899, 89576, 101993, 78117, 69411, 65281, 102867, 83902, 69516, 84533, 82655, 74749, 76763, 90852, 88051, 67713, 96617, 75520, 89577, 37083, 70939, 78106, 109321, 74106])
]
private def row13 : MatrixRow := [
  (3333975, [92032, 78343, 85302, 88968, 86121, 78467, 90164, 54387, 70208, 92995, 91763, 82151, 69969, 79058, 93683, 62546, 77664, 78658, 94555, 83160, 98911, 90272, 80694, 77359, 84057, 79593, 89317, 78156, 85197, 84132, 95678, 83147, 95282, 88971, 87209, 83157, 60966, 85438, 95647, 80598]),
  (3046862, [74965, 41765, 87475, 52224, 76555, 88990, 117465, 86360, 44131, 88327, 43300, 111799, 104132, 44143, 59862, 59205, 56642, 60772, 20018, 84158, 93410, 92548, 108482, 107104, 56034, 73326, 80016, 94360, 128822, 46467, 97943, 82868, 52244, 95487, 62954, 80933, 77183, 48077, 80234, 86082])
]
private def row14 : MatrixRow := [
  (3176637, [76887, 82333, 79774, 89521, 76524, 70591, 78347, 89172, 72164, 99339, 74902, 87136, 80553, 79942, 85799, 85242, 95572, 92817, 70511, 83582, 89888, 69074, 82435, 73949, 101452, 82437, 68160, 59181, 63144, 71538, 80387, 74032, 66306, 89214, 71895, 84242, 65794, 88956, 67447, 76398])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 80951 (40 * (80951 * 80951)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 80951 (40 * (80951 * 80951)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 80951 (40 * (80951 * 80951)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x011a7ff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011a7ff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011a7ff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011a7ff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011a7ff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011a7ff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 80951 40 certificate certificateShape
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

end Mask11A7FF

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask1197FF.bound ψ hψ hmask
  · exact PuritySupport15.Mask11A7FF.bound ψ hψ hmask
