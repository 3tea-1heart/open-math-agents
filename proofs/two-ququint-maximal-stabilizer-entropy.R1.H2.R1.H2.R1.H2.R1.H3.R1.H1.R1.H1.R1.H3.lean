import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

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

namespace Mask01AFFF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 5, 6, 8, 10, 11]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (8, 12), (10, 13), (11, 14)]
private def A2 : List (List Int) := [
  [3828, 806, 1257], [-6416, -2065, -1536], [5632, 3472, -1646], [-5474, -1962, 1384],
  [1882, -1057, 4295], [-412, 6766, 8065], [-6455, -8400, 7551], [-11, 1152, 11951],
  [-9074, 15215, -2634], [-17707, -8329, 2407, -9772], [], [5228, -971, 392],
  [-5174, -1614, 518], [5376, -3600, 6931], [3249, -21, 410], [-3050, -7948, 4218],
  [-4839, 7942, 4525], [-3513, -3664, 7107], [-16533, -7699, 1761, -9002], [2694, 19055, 5309],
  [], [], [3290, -14, 3181], [7046, 2464, -181],
  [-7841, -1761, -3256], [-3904, 10077, 5852], [-2324, 1832, 12307], [2707, 8776, 8217],
  [6991, 20390, 3379], [-6051, -7562, -14735], [], [],
  [], [-4437, -1933, -1815], [4859, 1642, -2524], [-969, 4208, 9568],
  [-4374, -2644, 8300], [-4615, -8181, 7092], [-6392, -8924, -17310], [20116, 7165, -3920],
  [], [], [], [],
  [-3101, -997, 1191], [-2531, -4325, 9214], [-49, 9628, 10867], [-8267, 7756, 5602],
  [20710, 8245, -6511], [-9568, 14134, -1769], [], [],
  [], [], [], [-3821, 5175, -3763],
  [-8519, -7393, -282, -8820], [-5623, -5768, -11374], [], [872, 496],
  [], [], [], [],
  [], [], [3847, 8410, -386], [14914, 5587, -3171],
  [1482, -550], [], [], [],
  [], [], [], [],
  [], [-8968, -2126, 2171, -1253], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B2 : List (List Int) := [
  [], [], [], [1282, -19089, 5434, 11266, -529, -11357, -11922],
  [-14104, 4264, -21861, 4227, 5799, -3128, -5371], [], [], [],
  [], [], [-14244, 6654, -21067, 5134, 3444, -3946, -8049], [],
  [], [], [-1495, -14863, 11771, 9424, -1888, -14396, -13219], [],
  [], [], [], [],
  [-483, -17345, 6431, 14029, -1154, -11389, -9884], [-11776, 3257, -22886, 4512, 6577, -4355, -4975], [], [],
  [], [], [], [],
  [], [], [], [2850, -13595, 8661, 16759, -1225, -12899, -9947],
  [-16048, 6827, -19244, 4991, 5442, -2974, -7503], [], [], [],
  [], [], [], [],
  [], [], [119, -16438, 6494, 14603, -2246, -11389, -11750], [-10202, 2801, -24514, 3506, 4108, -5066, -6182],
  [], [], [], [],
  [], [], [13365, 6367, -8622, 13011, -15895], [-11937, -12857, -7985, 19012],
  [-657, 7354, -27144, 2410], [9406, -22879, -7042, 4165], [-18489, 3330, 12063, -14688], [],
  [], [458, -10937, 13120, 11119, -3072, -15944, -13504], [], [],
  [-18127, -1350, 9372, -16244], [16602, 4292, -9025, 10169, -16147], [-11569, -13160, -6470, 18373], [-51, 5483, -24769, 4063],
  [10457, -24218, -7524, 5243], [-12100, 3423, -22264, 4489, 5399, -5423, -4784], [], [],
  [], [], [869, 4920, -24966, 5697], [10414, -23438, -6513, 4131],
  [-17368, -2087, 10468, -16460], [16682, 5472, -9476, 9907, -16532], [-11091, -11205, -7987, 17599], [],
  [1824, -19868, 3826, 14770, 710, -9090, -9044], [], [], [],
  [-6462, 7754], [8650, -7026], [-11193, 10419], [3149, 8338],
  [-16701, 1572], [14132, 4332, -8959, 8383, -17233], [-10160, -10380, -7814, 16232], [8409, -20381, -5348, 4881],
  [], [], [-15557, 270], [-6540, 7727],
  [11672, -7465], [-8848, 10164], [3464, 7207], [-17385, -2084, 9617, -17235],
  [14736, 5677, -7839, 8747, -12554], [-833, 6249, -22550, 2284], [-18263, 7162, -28336, 5933, 6433, -4616, -9090], []]
private def w2 : List Nat := [44155, 77131, 79274, 78519, 79587, 78677, 77431, 78755, 98866, 83684, 0, 43577, 79498, 74721, 77658, 78835, 77668, 80321, 92951, 94947, 0, 0, 43952, 77503, 76317, 72590, 77665, 78080, 84505, 94854, 0, 0, 0, 43663, 78069, 80547, 82244, 74599, 95019, 87350, 0, 0, 0, 0, 44397, 78788, 70460, 80901, 78965, 102079, 0, 0, 0, 0, 0, 42221, 71972, 67205, 86700, 85143, 0, 0, 0, 0, 0, 0, 40715, 67024, 93098, 92752, 0, 0, 0, 0, 0, 0, 0, 40437, 93073, 92326, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 51586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 5, 7, 9, 10]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (5, 11), (7, 12), (9, 10), (10, 14)]
private def A3 : List (List Int) := [
  [-1131, 1897, 4233], [-881, 288, -6387], [-357, 2948, 8563], [-3736, -5571, -3681],
  [1464, 6790, -3725], [-5610, 576, 5860], [1149, -2536, 16427], [8413, 10354, -6752],
  [16775, 4119], [], [-2199, -702, 4412], [-2793, -5965, -4722],
  [385, 4305, -2283], [371, -1323, 8647], [-6963, -1274, 448], [-1284, -5735, 11005],
  [-3408, -788, 5295], [754, 6804], [], [],
  [899, 6143, -3425], [742, -1248, 8295], [-3483, 1986, -5128], [789, -4319, 13193],
  [8240, 7227, -5407], [-10069, 1215, -343], [3048, 4791], [],
  [], [], [-2333, 1519, -3567], [-34, 1877, 9965],
  [945, -5949, 10898], [-6255, 529, 5691], [2124, -2577, 13410], [1629, -8680],
  [], [], [], [],
  [-3001, -4157, -3578], [6303, 8023, -3491], [-10293, -801, 251], [-2456, -3086, 8513],
  [-421, -6060, -9874], [], [], [],
  [], [], [7911, 1341], [2409, 3580],
  [-1898, -624, -5173], [], [], [],
  [], [], [], [],
  [1877, -4764, -1054], [479, 4957], [], [],
  [], [], [], [],
  [], [], [2986, -6132], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [-13111, 13941, 10983, 12832, -1461, 12034, 450],
  [-7640, 7808, -1982, -7132, -24111, 2332], [], [], [],
  [], [-5101, 5135, 6010, -7216, -26535, 3399], [], [],
  [], [-14609, 11701, 11848, 11491, 455, 11840, 6904], [], [],
  [], [], [-15094, 11418, 11940, 10975, 112, 11290, 7426], [-5950, 8781, -1851, -9313, -23576, 1883],
  [], [], [], [],
  [], [], [], [],
  [-13872, 17881, 11970, 7763, 1732, 9555, 66], [-5233, 8229, -33, -8548, -24522, 2226], [], [],
  [], [], [], [],
  [], [], [-12787, 15594, 12433, 8937, 1341, 9288, 2908], [-4049, 9099, 733, -8986, -24267, 1173],
  [], [], [], [],
  [], [-12746, 7869, 16006, -4239], [-23318, -12299, -4441], [-1470, 16212, -17524, -13547],
  [-18648, -1907, -16702], [-20556, 100, 6731, 12523], [], [],
  [-6579, 6182, 3897, -7305, -28143, 3516], [], [-19577, -1215, -18667], [-22507, -817, 7346, 14893],
  [-14079, 13339, 16113, -2362], [-20996, -10887, -5013], [-6029, 15954, -14974, -12324], [-16762, 11314, 9720, 15112, -1865, 14256, -777],
  [], [], [], [-21432, -11139, -3012],
  [-5078, 17341, -15071, -11407], [-15242, -531, -16731], [-20707, -753, 6273, 14764], [-14294, 13620, 19478, -2250],
  [], [-12382, 17651, 14389, 8052, 1802, 9481, 7017], [], [],
  [], [], [], [],
  [], [-16207, 14884, 20354, -2897], [-3428, 18720, -18219, -13743], [-22743, -616, 7161, 15278],
  []]
private def w3 : List Nat := [43859, 75104, 75699, 77136, 78847, 91764, 69459, 79195, 105081, 0, 43759, 78612, 78304, 75625, 81747, 73066, 83796, 117656, 0, 0, 42485, 77730, 80996, 72551, 80461, 89223, 118387, 0, 0, 0, 43974, 76320, 80728, 87183, 76115, 116099, 0, 0, 0, 0, 43045, 82950, 81316, 76882, 113279, 0, 0, 0, 0, 0, 41780, 72111, 70739, 74656, 0, 0, 0, 0, 0, 0, 43632, 74802, 75850, 0, 0, 0, 0, 0, 0, 0, 42673, 79883, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 7 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 6, 8, 9, 13]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (6, 12), (8, 10), (9, 11), (12, 13)]
private def A4 : List (List Int) := [
  [2885, 4803, -1584], [-521, 9059, -2482], [-2432, 3373, -7714], [9860, -4782, 1063],
  [-3119, 5647, -5134], [-4948, -15325, 3514], [4501, -21894, 2218], [10152, 169, -19820],
  [1480, 526], [], [-1828, 1833, -5916], [9615, -6803, -1506],
  [-1486, 7689, -6315], [307, 7518, -9486], [8220, 14425, 4393], [6130, 814, -12220],
  [1131, 3067, 3812], [-5393, -7512], [], [],
  [353, 4254, -3229], [-2492, 4050, -8801], [418, 11569, 1178], [3525, -14257, 1121],
  [4375, 1281, 6338], [-2681, -13141, 1171], [-416, 7720], [],
  [], [], [859, 4301, 2915], [-1881, 1525, -7951],
  [9795, -704, -18847], [-5949, -22882, 3430], [11371, 21368, 5409], [-20502, 317],
  [], [], [], [],
  [7028, -2473, 1334], [4417, 3244, 8209], [3031, 6517, -147], [1225, -5131, -429],
  [7599, 15754, 7936], [], [], [],
  [], [], [1618, -317, 1800], [-4585, -5989],
  [-691, 8104], [], [], [],
  [], [], [], [],
  [-10389, 414], [368, 5070, 254], [], [],
  [], [], [], [],
  [], [], [1280, 225], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B4 : List (List Int) := [
  [], [], [], [7944, -10632, -2398, -1584, -14107, -15352, 14637],
  [6021, -19367, 4960, -3829, -12227, 11909], [], [], [],
  [], [6670, -15232, 9785, -6533, -13806, 14314], [], [],
  [], [5610, -12325, 2592, -5913, -15357, -12597, 12732], [], [],
  [], [], [13268, -12000, 6818, -4403, -12037, -14229, 11062], [3537, -18210, 4611, -6988, -14739, 10376],
  [], [], [], [],
  [], [], [], [],
  [3829, -14824, -3273, -2003, -17125, -12132, 9691], [1990, -15528, 7517, -9397, -16019, 11682], [], [],
  [], [], [], [],
  [], [], [12574, -13201, -4854, 3319, -12977, -15548, 9538], [2991, -17318, 5726, -7275, -14473, 10987],
  [], [], [], [],
  [], [119, -2812, -17184], [4041, -1311, -26564, -5470], [-21250, -5592, -12521, -1923],
  [8933, -12642, -8783], [8717, 8373, 17052, 18130], [], [],
  [359, -13660, -5233, -3845, -19037, -13160, 14400], [], [9868, -11780, -8713], [11056, 4665, 14479, 16151],
  [-446, -3166, -19940], [-27, -1098, -19079, -3510], [-19205, -4823, -11243, -1864], [18284, -12254, 309, 1677, -11273, -18266, 12480],
  [], [], [], [-21792, -4673, -12871, -2706],
  [9948, -12128, -8932], [9897, 6398, 15618, 18223], [275, -2630, -15808], [2551, -1736, -26076, -5023],
  [], [5319, -17587, 11834, -10185, -18308, 16636], [], [],
  [], [], [], [],
  [], [10893, 6706, 16821, 18780], [2824, -1543, -29595, -5866], [-25928, -5819, -15339, -3079],
  []]
private def w4 : List Nat := [43303, 75052, 73377, 72271, 79504, 91253, 79169, 61716, 119876, 0, 42913, 75994, 75763, 73583, 67569, 79895, 102445, 115723, 0, 0, 43565, 75845, 69824, 76986, 96559, 75190, 117011, 0, 0, 0, 43612, 80306, 81577, 72584, 76396, 98977, 0, 0, 0, 0, 42134, 76850, 91315, 82862, 101552, 0, 0, 0, 0, 0, 44700, 61962, 68099, 80036, 0, 0, 0, 0, 0, 0, 39593, 59035, 73968, 0, 0, 0, 0, 0, 0, 0, 44914, 72455, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 7 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 13]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (5, 12), (7, 10), (8, 11), (12, 14)]
private def A5 : List (List Int) := [
  [2762, -2503, -5005], [-6765, 862, 4133], [-4941, 8001, -9116], [-4736, 4187, -2850],
  [-5184, -5413, -1629], [8824, -15158, -2699], [-15064, -3535, -3533], [-10332, -5304, 5785],
  [-13958, 12375], [], [-2819, 3016, -1784], [-4212, 4511, -1696],
  [-2665, -5153, -6300], [4411, -2139, -6292], [1338, 9202, 6880], [-17262, -10655, 8439],
  [-16062, -9829, -14729], [-6986, 7988], [], [],
  [-2083, -4217, -5008], [2619, -4118, -6339], [-8640, 2846, 4606], [-10770, -5574, -4198],
  [-6241, -3534, -6284], [8571, -4864, -2990], [-10578, -6630, 5979], [],
  [], [], [-3485, 2612, 2328], [1208, 2990, -6143],
  [-16502, -12344, 8064], [7903, -16920, -3142], [659, 10870, 11918], [1293, -9866],
  [], [], [], [],
  [-4559, 3811, -2302], [-12165, -7173, -10181], [56, 8751, 10597], [-14810, -3678, -6613],
  [4831, -12148], [], [], [],
  [], [], [-2300, 1887, 3679], [4533, -11822],
  [-9165, 8660], [], [], [],
  [], [], [], [],
  [-5083, 4855], [-6196, -8545, 461], [], [],
  [], [], [], [],
  [], [], [1141, -5649], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [13555, -3815, -17483, -4369, 4600, 330, -15765],
  [9809, 10371, -19433, 1328, -2266, -12311], [], [], [],
  [], [8204, 11518, -20008, 1386, -1218, -12805], [], [],
  [], [11193, 2647, -16352, -6348, 5983, 3886, -17405], [], [],
  [], [], [10317, 2666, -16575, -8432, 4381, 3134, -17333], [9202, 11116, -19544, 1238, -2062, -11473],
  [], [], [], [],
  [], [], [], [],
  [7587, 538, -18461, -11548, 4320, -795, -17187], [9157, 11785, -19719, 1727, -3083, -11507], [], [],
  [], [], [], [],
  [], [], [12081, -2530, -16325, -7209, 6091, -1905, -16628], [5832, 10934, -20969, -1247, 9962, -16410],
  [], [], [], [],
  [], [10686, 15005, 14914, -209], [-17574, 3295, 1077], [-20864, 11282, -5431, 11887],
  [11976, 17664, 8103], [15586, 21274, 61, 2911], [], [],
  [6511, 5382, -17665, -14208, 5687, 764, -19588], [], [9309, 16564, 6927], [16178, 19056, 1212, 4209],
  [11226, 18007, 16226, 933], [-18455, 1559, -259], [-18191, 10079, -6441, 9605], [13054, -3773, -18045, -5212, 4146, 1250, -16241],
  [], [], [], [-16547, 9023, -6225, 8477],
  [12169, 17446, 7416], [13263, 17162, 125, 1943], [6019, 16840, 15158, -2228], [-18856, 2616, 51],
  [], [6045, 12478, -22918, -673, 8854, -17380], [], [],
  [], [], [], [],
  [], [-21786, 11844, -7034, 11762], [17356, 22556, 377, 3476], [12271, 21597, 20028, -737],
  []]
private def w5 : List Nat := [43051, 78436, 71980, 77952, 80063, 76162, 86953, 88290, 102601, 0, 43987, 81568, 73997, 77127, 97266, 63661, 66049, 114368, 0, 0, 42638, 78975, 75397, 75095, 79730, 90983, 110419, 0, 0, 0, 43779, 69424, 69458, 84913, 79240, 115048, 0, 0, 0, 0, 42968, 69645, 82243, 88049, 111453, 0, 0, 0, 0, 0, 43880, 70986, 61955, 79863, 0, 0, 0, 0, 0, 0, 42529, 59498, 78888, 0, 0, 0, 0, 0, 0, 0, 43338, 69066, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 7 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 6, 7, 9, 11]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (6, 10), (7, 11), (9, 12), (11, 13)]
private def A6 : List (List Int) := [
  [-1633, -1626, -2091], [-4726, 6725, -499], [4620, 1241, 895], [1609, 2850, 1467],
  [3102, 47, -3479], [-10745, -6898, 3006], [-8444, -2148, 1547], [7560, -11683, -1164],
  [15446, 6063], [], [4900, -1877, 192], [290, 2238, 2365],
  [3741, -3819, -4401], [-4467, -30, -2279], [-7965, -1576, 843], [-4091, 2272, 4661],
  [5466, -7642, -3089], [-4003, 10139], [], [],
  [-239, -3857, -2127], [-6042, 0, -1807], [-1430, 3663, -1201], [-2946, 3733, 7630],
  [8616, -10989, -1460], [-10317, -7224, 1188], [-8806, -11384, 9873], [],
  [], [], [-611, 4217, 1055], [6097, -979, 1366],
  [8071, -13275, -1044], [3785, -10374, -3416], [-16137, -4484, 2932], [-15116, -10760],
  [], [], [], [],
  [336, 3386, 2094], [4167, -4073, -3361], [-6803, -4211, -980], [-1573, 2016, 6219],
  [-6506, -8175], [], [], [],
  [], [], [-1548, 4544], [-7346, -9018, 7689],
  [-2758, -5204], [], [], [],
  [], [], [], [],
  [-5567, -5150], [14097, 5499], [], [],
  [], [], [], [],
  [], [], [-4020, -4931, 2783], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B6 : List (List Int) := [
  [], [], [], [3967, 7154, -14521, 10588, 5662, 19210, 897],
  [-5704, 15784, 15260, -2232, 15091, -6574], [], [], [],
  [], [-972, 12725, 15751, 498, 19988, -6179], [], [],
  [], [1712, 9214, -13234, 9515, 6926, 19498, 2603], [], [],
  [], [], [3521, 10515, -15563, 12294, 7526, 15334, 4256], [-2265, 17897, 12393, -4316, 15142, -8716],
  [], [], [], [],
  [], [], [], [],
  [4464, 8809, -14328, 11551, 7765, 16164, 4125], [-6418, 15483, 15847, -1969, 15338, -5508], [], [],
  [], [], [], [],
  [], [], [1280, 9719, -14371, 8713, 7423, 18531, 3768], [-2917, 16528, 14025, -2759, 15018, -9493],
  [], [], [], [],
  [], [8099, 3561, 23023], [4721, 5255, 23443, -12628], [-10041, 17676, 11450, -4194],
  [17451, 1959, -17555], [-19450, -2805, -360, 21693], [], [],
  [757, 10767, -13578, 10601, 7859, 15301, 7701], [], [-14465, -3157, -25, 19050], [9022, 2917, 26697],
  [3171, 1183, 23056, -12953], [-11201, 20214, 8905, -4135], [20440, 4868, -19585], [182, 16345, 13862, -2252, 17330, -9476],
  [], [], [], [-12316, 20700, 11867, -6260],
  [20246, 2228, -19876], [-15984, -4779, -965, 20825], [7754, 3479, 24876], [2052, 3142, 25506, -12488],
  [], [5473, 6703, -13974, 11589, 5731, 17349, 674], [], [],
  [], [], [], [],
  [], [839, 2447, 24595, -12221], [-12241, 19546, 11323, -6629], [-16345, -2324, 135, 19628],
  []]
private def w6 : List Nat := [44514, 74162, 77504, 79768, 79388, 80978, 86977, 72239, 106232, 0, 43620, 79320, 78859, 79319, 78719, 77686, 74612, 114058, 0, 0, 44025, 77934, 79592, 87859, 74601, 76349, 104767, 0, 0, 0, 44035, 77916, 77047, 81794, 70991, 102785, 0, 0, 0, 0, 44201, 74892, 75497, 76708, 114541, 0, 0, 0, 0, 0, 43847, 67550, 79843, 81952, 0, 0, 0, 0, 0, 0, 42123, 71613, 84797, 0, 0, 0, 0, 0, 0, 0, 42588, 87108, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 7 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 3, 5, 6, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 10), (1, 11), (3, 12), (5, 13), (6, 14), (13, 0), (14, 1)]
private def A7 : List (List Int) := [
  [], [6721, 4670], [], [3716, -3266],
  [-19504, 18792, 7702], [], [8133, 10667], [],
  [], [], [-20896, 18744, 8649], [13496, -3069],
  [9798, 11635], [], [], [],
  [3593, 2391], [], [], [],
  [], [], [], [],
  [], [], [], [-8928, -7323],
  [], [], [], [],
  [], [-7347, -5825], [], [],
  [], [], [], [],
  [2192, 767], [-20049, 17716, 8768], [], [],
  [], [], [], [],
  [4943, -329]]
private def B7 : List (List Int) := [
  [], [], [-24814, 14194], [],
  [], [-7944, 9316, -7298, -24858], [3168, 6779], [-8843, 21016, 5613],
  [], [], [], [],
  [-2155, 193], [-7750, 9503, -6959, -23949], [], [-23219, 13282],
  [], [], [], [],
  [], [5097, -8116], [], [],
  [], [], [], [],
  [], [5910, -5627], [], [-12113, 26457, 6171],
  [], [], [], [],
  [], [], [-7147, 8519, -7145, -24382], [3473, 6160],
  [], [], [], [],
  [], [-1453, 93], [-6714, 7599, -6883, -23388], [-9681, 22913, 5851],
  []]
private def w7 : List Nat := [45000, 89081, 79139, 114183, 80354, 78946, 108203, 0, 45000, 84223, 76858, 107091, 108196, 81382, 0, 0, 44068, 120000, 120000, 120000, 120000, 0, 0, 0, 45000, 75761, 81540, 113226, 0, 0, 0, 0, 45000, 113103, 85140, 0, 0, 0, 0, 0, 44729, 47715, 0, 0, 0, 0, 0, 0, 43772]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 4, 5, 9, 15, 16]
private def I8 : List (Nat × Nat) := [(0, 11), (2, 12), (4, 10), (5, 14), (9, 13), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [], [], [-7350, 272], [-390, 9925],
  [-19487, -5026], [14588, -10355], [], [],
  [-5073, 45], [], [-8153, 2086], [-27481, -9477],
  [], [], [], [],
  [], [-23397, -5520], [], [],
  [16666, -11843], [], [], [],
  [], [], [9611, 4428], [],
  [], [], [], [],
  [], [], [11318, 5031], [],
  [], [], [], [],
  [-40, 5312], [-22259, -7785], [], [],
  [], [], [], [],
  [-4173, 183]]
private def B8 : List (List Int) := [
  [], [], [-19343, -9112, -20457], [],
  [], [19596, -20676], [14670, 14868], [-15463, 23106],
  [], [], [], [],
  [14379, -6092], [-1964, 24321, 15422], [], [-15160, 22863],
  [], [], [], [14758, 15210],
  [], [9993, 9667], [], [],
  [], [-20088, -9576, -21091], [], [],
  [], [], [11073, 10181], [],
  [], [], [], [],
  [], [], [18180, -18912], [-1977, 20887, 12620],
  [], [], [], [],
  [], [-1525, 22075, 14636], [12310, -5091], [-17287, -8214, -18692],
  []]
private def w8 : List Nat := [45000, 81350, 73511, 105400, 99748, 63422, 98186, 0, 43712, 82372, 116458, 77749, 107806, 78339, 0, 0, 45000, 91103, 108686, 97542, 99098, 0, 0, 0, 45000, 72997, 79991, 84807, 0, 0, 0, 0, 45000, 90028, 103456, 0, 0, 0, 0, 0, 43588, 56411, 0, 0, 0, 0, 0, 0, 44127]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [1, 3, 4, 8, 9, 15, 16]
private def I9 : List (Nat × Nat) := [(1, 12), (3, 10), (4, 11), (8, 13), (9, 14), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-6318, 3042], [], [], [],
  [-22445, 13168], [], [], [],
  [], [-15364, 5871], [-6799, 12797], [-8447, 9223, 26365],
  [], [-43, -4927], [], [],
  [], [-10437, 8573, 22741], [], [-3983, -4373],
  [], [], [], [],
  [], [], [], [8751, -2209],
  [], [], [], [],
  [], [15852, -4091], [], [],
  [], [], [], [],
  [-10342, 5614], [-4697, 10146], [], [],
  [], [], [], [],
  [-1987, 2347, 6813]]
private def B9 : List (List Int) := [
  [], [], [25044, -8383], [],
  [], [-14041, -19830], [], [24597, -8238],
  [], [], [], [],
  [27951, -17353, 13065], [-11716, 21482, 680], [], [3219, -6023, 22512],
  [], [], [], [],
  [20882, -10608, 5585], [], [-1457, -11346], [],
  [], [], [], [],
  [], [], [-1910, -11417], [4193, -8695, 28208],
  [], [], [], [],
  [], [], [-9950, 19276, 671], [-12297, -16203],
  [], [], [], [],
  [], [19649, -12817, 10371], [-10445, 21369, 784], [4904, -9525, 29513],
  []]
private def w9 : List Nat := [42541, 86356, 85126, 120000, 86140, 90481, 120000, 0, 45000, 78802, 102957, 77422, 57346, 88825, 0, 0, 45000, 85020, 113300, 118250, 91011, 0, 0, 0, 45000, 75556, 96449, 83030, 0, 0, 0, 0, 45000, 85910, 91682, 0, 0, 0, 0, 0, 38075, 64459, 0, 0, 0, 0, 0, 0, 42205]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 3, 7, 8, 15, 16]
private def I10 : List (Nat × Nat) := [(0, 12), (2, 10), (3, 11), (7, 13), (8, 14), (13, 3), (14, 4)]
private def A10 : List (List Int) := [
  [5572, -6025], [], [], [4223, 12892],
  [], [], [], [],
  [], [7389, -8015], [], [-27248, -11428, -6519],
  [], [-332, -21200], [], [],
  [], [-19090, -8357, -5202], [17064, -6511], [626, -11892],
  [], [], [], [],
  [], [], [], [12286, -1201],
  [], [], [], [],
  [], [9661, -824], [], [],
  [], [], [], [],
  [-8633, -3469, -1901], [13908, -5228], [], [],
  [], [], [], [],
  [1718, 5558]]
private def B10 : List (List Int) := [
  [], [], [-23316, 13065], [],
  [], [], [-22523, 20474], [-23088, 13182],
  [], [], [], [],
  [6503, -9958, -16213], [], [], [3571, -13707, -23014],
  [], [], [], [-1804, -24669, 5827],
  [8745, -12815, -23486], [], [-5093, -10304], [],
  [], [], [], [],
  [], [], [-4075, -7914], [3754, -16167, -26641],
  [], [], [], [],
  [], [], [-1876, -23818, 921], [8018, -12256, -20880],
  [], [], [], [],
  [], [-17563, 15899], [-1753, -23662, 4152], [3034, -15079, -24565],
  []]
private def w10 : List Nat := [41632, 84658, 84283, 110797, 120000, 120000, 73676, 0, 45000, 77543, 113394, 74221, 99784, 97521, 0, 0, 45000, 96933, 99359, 80619, 80385, 0, 0, 0, 45000, 70739, 91416, 84318, 0, 0, 0, 0, 45000, 82775, 90989, 0, 0, 0, 0, 0, 40490, 66960, 0, 0, 0, 0, 0, 0, 43307]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 4, 6, 7, 15, 16]
private def I11 : List (Nat × Nat) := [(1, 10), (2, 11), (4, 12), (6, 13), (7, 14), (13, 4), (14, 0)]
private def A11 : List (List Int) := [
  [], [-16336, -8024], [], [5735, 13652],
  [17265, -14193], [], [-19167, -14756], [],
  [], [], [17500, -15629], [],
  [-25244, -19187], [], [], [],
  [-8769, -4543], [-1053, -15459], [-15579, -23847], [],
  [], [], [], [],
  [], [], [], [7575, -13340],
  [], [], [], [],
  [], [6557, -11202], [], [],
  [], [], [], [],
  [-1470, -8171], [-12743, -19540], [], [],
  [], [], [], [],
  [3231, 8114]]
private def B11 : List (List Int) := [
  [], [], [-5558, -24911], [],
  [], [9343, -1365], [-12654, -22458], [-13290, 12505, 16665],
  [], [], [], [],
  [], [9142, -1456], [], [-4912, -23804],
  [], [], [], [-6176, 17539, -20163],
  [16576, 11595], [-18111, -1968], [], [],
  [], [], [], [],
  [], [-20627, -2652], [], [-15381, 14058, 19024],
  [], [], [], [],
  [], [], [-5839, 15112, -18401], [12980, 9045],
  [], [], [], [],
  [], [-13240, -22404], [-4918, 14559, -16354], [-16245, 15261, 20334],
  []]
private def w11 : List Nat := [45000, 72900, 87427, 92442, 95023, 115542, 57518, 0, 45000, 90462, 92474, 98374, 69728, 115715, 0, 0, 40122, 107995, 79430, 82384, 99539, 0, 0, 0, 45000, 80194, 89946, 74371, 0, 0, 0, 0, 45000, 99061, 94819, 0, 0, 0, 0, 0, 41553, 47276, 0, 0, 0, 0, 0, 0, 41185]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 3 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2848100, [70877, 73964, 58221, 73365, 76155, 71837, 87084, 68911, 79281, 85010, 74118, 78409, 67040, 86518, 64299, 85821, 65826, 86650, 54299, 76131, 58266, 70833, 47137, 73236, 66385, 83498, 70721, 75277, 77396, 58267, 58866, 46162, 76311, 74636, 73119, 69578, 71090, 75281, 74503, 63722]),
  (3047567, [80582, 125508, 69920, 86657, 77093, 61740, 43787, 91758, 58249, 59354, 64105, 104039, 61480, 96100, 102205, 55728, 66695, 62493, 71623, 83089, 70497, 51353, 101579, 71687, 38976, 76196, 123766, 91969, 103070, 76848, 52271, 60216, 71105, 67818, 84915, 88661, 58682, 63110, 65440, 107203]),
  (2610278, [62688, 62202, 105952, 64274, 54628, 102288, 58474, 78835, 88339, 57553, 45133, 55651, 53571, 74984, 59186, 68195, 73898, 72462, 39608, 64902, 51077, 37132, 71753, 64612, 68670, 36265, 37585, 67359, 24750, 90054, 64735, 61507, 70167, 39727, 100676, 95593, 56257, 91844, 49403, 88289]),
  (2559188, [70392, 52507, 97769, 55027, 64034, 93537, 58173, 70807, 81930, 65987, 53350, 57732, 54475, 66158, 60857, 55293, 61450, 84802, 41714, 57183, 59308, 32280, 78222, 70757, 73031, 49337, 43876, 62783, 35335, 81234, 64735, 66005, 66028, 27587, 103897, 99442, 41468, 84891, 38552, 77243]),
  (2969288, [86192, 99273, 70334, 89001, 65923, 65156, 44578, 95426, 58628, 44579, 57217, 102840, 68745, 103244, 110514, 41193, 64066, 60040, 75528, 84249, 78666, 56763, 104170, 80033, 35807, 73674, 119127, 80845, 95525, 76976, 46156, 36508, 73910, 62677, 80214, 82258, 65031, 61215, 80566, 92441]),
  (3086537, [54810, 60420, 36337, 70457, 54277, 80385, 69139, 90834, 145100, 72781, 59840, 52716, 84132, 80415, 68774, 65502, 79671, 80803, 84070, 46419, 75601, 82443, 103558, 102083, 105778, 92216, 68112, 78759, 85440, 100807, 60866, 75531, 73875, 95877, 59133, 44269, 60005, 93351, 79195, 112756]),
  (2682254, [51261, 59733, 70817, 69171, 67796, 70167, 44942, 61149, 53881, 44245, 58058, 64660, 30589, 66290, 64678, 80098, 64843, 78920, 62523, 85890, 96288, 64085, 67864, 70270, 105089, 39273, 55379, 79304, 123875, 40865, 58870, 97274, 110596, 78551, 22224, 66859, 88909, 64847, 40041, 62080]),
  (2942750, [73579, 102455, 68372, 47766, 67123, 96787, 108962, 85109, 44408, 87187, 46385, 76831, 68706, 93832, 77366, 54150, 92077, 30360, 93920, 35125, 84922, 112102, 45969, 58268, 108126, 94569, 88376, 47947, 60962, 64284, 63943, 94563, 99594, 44607, 85853, 73717, 74330, 64397, 62728, 62993]),
  (2688800, [6828, 62458, 72396, 96312, 55470, 61351, 82858, 43291, 64958, 48345, 90014, 95384, 113093, 67605, 86939, 100629, 74458, 55888, 95316, 68968, 84264, 77120, 80765, 46109, 42976, 97027, 52337, 76875, 48738, 75326, 57593, 73028, 46042, 41858, 40522, 57810, 59863, 61457, 61010, 65519]),
  (2907971, [71509, 88632, 88569, 43533, 77785, 55668, 82270, 85978, 14390, 75919, 77026, 60827, 77027, 50290, 44125, 93218, 118518, 114784, 77470, 60531, 74855, 68939, 94940, 117024, 57005, 65991, 81415, 41816, 81869, 85723, 88791, 55978, 53381, 80256, 57593, 50377, 63307, 91654, 70233, 68755]),
  (2805623, [71592, 67198, 51665, 73595, 108493, 96400, 74646, 45697, 60812, 65746, 77015, 28832, 110659, 76243, 92499, 36872, 88172, 58647, 45949, 87043, 64913, 71593, 68299, 52259, 74638, 27861, 76596, 88319, 91928, 78118, 76818, 82210, 43348, 92181, 110283, 30911, 64487, 62726, 90115, 40245]),
  (2994113, [110098, 71476, 68690, 96331, 70795, 79559, 91636, 68966, 81546, 54306, 127058, 58721, 80674, 44701, 48425, 52408, 63681, 79908, 114769, 79960, 60653, 86862, 86651, 65344, 83578, 47975, 94617, 74287, 36111, 37892, 34271, 67396, 62888, 76923, 67349, 103948, 115432, 99636, 73377, 75215]),
  (3095530, [109383, 57531, 79599, 36784, 79873, 60252, 59921, 85270, 88808, 90352, 75444, 71647, 81715, 100797, 115168, 109177, 67234, 54728, 95583, 111314, 29012, 55819, 89736, 67576, 76456, 93733, 52636, 59465, 72217, 84050, 110420, 89583, 69818, 73875, 67591, 84174, 115168, 69034, 55984, 48603]),
  (2815301, [58002, 80184, 65193, 65362, 106769, 83621, 99496, 30799, 52755, 65896, 67032, 26441, 107587, 79309, 62433, 53848, 64036, 35871, 38594, 78253, 56311, 54019, 98756, 59428, 80917, 40965, 78267, 95723, 94364, 67108, 81953, 86788, 57645, 99274, 95309, 57199, 63715, 53174, 115975, 56930]),
  (2796424, [88471, 38750, 102077, 82584, 63475, 12096, 48853, 98844, 61266, 99946, 101898, 70805, 69843, 35822, 85940, 40977, 79464, 58519, 47456, 60578, 69772, 91475, 45170, 66845, 74555, 85506, 49730, 87810, 55963, 68415, 86186, 61667, 95135, 75674, 72891, 48445, 66831, 49821, 92889, 103980])
]
private def row1 : MatrixRow := [
  (2852096, [66134, 87571, 61847, 70663, 64077, 72463, 79631, 68746, 77479, 74990, 73462, 71279, 66198, 78133, 70063, 82106, 67907, 86962, 55089, 85292, 60687, 64735, 45410, 78371, 73282, 86996, 68604, 74931, 72302, 62320, 63530, 47254, 78007, 74220, 74628, 68036, 72747, 80233, 87507, 58204]),
  (2900030, [79895, 96029, 73906, 70219, 69749, 54712, 39200, 92452, 70335, 49370, 74727, 97300, 64716, 110705, 96762, 45612, 60457, 59171, 83929, 64871, 70545, 50201, 90436, 88364, 26659, 74140, 124741, 79310, 98636, 63986, 45854, 50213, 71858, 71463, 91285, 82400, 55419, 51630, 65563, 93210]),
  (2485235, [70354, 48957, 89624, 61592, 71795, 98240, 58660, 73973, 76728, 72482, 34527, 61607, 52360, 68509, 57716, 59141, 62335, 74046, 34535, 63845, 58668, 38224, 80923, 54369, 68826, 39492, 51900, 56047, 23927, 89934, 51816, 54339, 65714, 27487, 81147, 90974, 51992, 88378, 40190, 79862]),
  (2598815, [66653, 55248, 88662, 70425, 85972, 105346, 57744, 87498, 85892, 67850, 44590, 52453, 55971, 72780, 62055, 59583, 72894, 71631, 37919, 62106, 57055, 42142, 69751, 71778, 67037, 48189, 42775, 66114, 22588, 85174, 58765, 63687, 73495, 31243, 90527, 100460, 51132, 84005, 28651, 80975]),
  (2789430, [87741, 88585, 75961, 61072, 65552, 63889, 89360, 96713, 23334, 79901, 71710, 51473, 65241, 38445, 46427, 91223, 102377, 99604, 68905, 51717, 73440, 63779, 97953, 114995, 42821, 77167, 66861, 26560, 88727, 78132, 82658, 68854, 40712, 91031, 59351, 48063, 74395, 68705, 46507, 59489]),
  (3068081, [61801, 59406, 47788, 65210, 66938, 72867, 71817, 85532, 144344, 71240, 57211, 50531, 77251, 63107, 58622, 87896, 84802, 73391, 80374, 48893, 79350, 79247, 100143, 92535, 106107, 99979, 83177, 81408, 85188, 112017, 41722, 84785, 80435, 87156, 69912, 38339, 58771, 76571, 80421, 101797]),
  (2850113, [55672, 59198, 89972, 76269, 77569, 74552, 47038, 61446, 64341, 33667, 77601, 91450, 34662, 80478, 56508, 78164, 84225, 71600, 63058, 84350, 118320, 52395, 64405, 65886, 108778, 50067, 61622, 96827, 108117, 50197, 80609, 85058, 106493, 75996, 42585, 42338, 107635, 72582, 37883, 60500]),
  (3012619, [75088, 101810, 76930, 49996, 62831, 91086, 122614, 70588, 39634, 79513, 56135, 90889, 77848, 94135, 88216, 64276, 61714, 45838, 85825, 20247, 79936, 105155, 49568, 71904, 109620, 80066, 83837, 46533, 72980, 62381, 71605, 103827, 98904, 42434, 94240, 69207, 78843, 92191, 70047, 74128]),
  (2687413, [8727, 55263, 70667, 98586, 46141, 68580, 80039, 52516, 60236, 34478, 87811, 83709, 101053, 73389, 83554, 86410, 75416, 53679, 90532, 78290, 79668, 90610, 88235, 52669, 38288, 110633, 45029, 67277, 49089, 72109, 64032, 74518, 48938, 47625, 43590, 67118, 60905, 62103, 71773, 64128]),
  (2845346, [100624, 49433, 89604, 92984, 86433, 17464, 63169, 97210, 57326, 87019, 88094, 84089, 75297, 39723, 92042, 60938, 88365, 72383, 70439, 67675, 52836, 72400, 49088, 57400, 79183, 66238, 38480, 78125, 37822, 47513, 69261, 78594, 103101, 80421, 74663, 41969, 63029, 48873, 104058, 121981]),
  (2857492, [63786, 65371, 60112, 76256, 107040, 104041, 88197, 31158, 60410, 74660, 83551, 45912, 108039, 83106, 93492, 33846, 90630, 64278, 35726, 76370, 46727, 74558, 85706, 56710, 81132, 31054, 75411, 90235, 90606, 72059, 74512, 84708, 53982, 113423, 95335, 49629, 54131, 46721, 86367, 48505]),
  (2948874, [99893, 65708, 69022, 96008, 62131, 73777, 59904, 58169, 94435, 52683, 51504, 96452, 63864, 71063, 39183, 85574, 52883, 102819, 68098, 64089, 83177, 93246, 44316, 68417, 54393, 56916, 107240, 66378, 50324, 102821, 118412, 109101, 62207, 79284, 61259, 99630, 64070, 35083, 111329, 54012]),
  (2970222, [93301, 79198, 76214, 86566, 53513, 69358, 79605, 62148, 84995, 74929, 130645, 31861, 70051, 48236, 41900, 35299, 70488, 65136, 114573, 96497, 72893, 95599, 74192, 72473, 77337, 57934, 108982, 87927, 41103, 56922, 54553, 64915, 61986, 70326, 71059, 97003, 106627, 109531, 55928, 68419]),
  (2831266, [83397, 64252, 44010, 64724, 97652, 100642, 77285, 43375, 51541, 78631, 86255, 44102, 130331, 81907, 86438, 69730, 61809, 61019, 31992, 68915, 84163, 75061, 88142, 51570, 73993, 31471, 68929, 102084, 85375, 63426, 71403, 74474, 43437, 104072, 102669, 44168, 55257, 52613, 79845, 51107])
]
private def row2 : MatrixRow := [
  (2820749, [72076, 82990, 57232, 71820, 62487, 67008, 86959, 65289, 77436, 82445, 73280, 73132, 62871, 76262, 70130, 82309, 62737, 86540, 51519, 91495, 64419, 64762, 54092, 74089, 75098, 83362, 74191, 70275, 74665, 62470, 60163, 47766, 75384, 69086, 69001, 66159, 67536, 75779, 79166, 57269]),
  (2989064, [80214, 109994, 71000, 84888, 83654, 63158, 43136, 102013, 72752, 52537, 71410, 102685, 56351, 101078, 105960, 50154, 66854, 55686, 77861, 70405, 77279, 53159, 93739, 78767, 28536, 76693, 122168, 90205, 91790, 71092, 45712, 56213, 73139, 68063, 89804, 76339, 60328, 60460, 65159, 88629]),
  (2625072, [65084, 63341, 99676, 72971, 75677, 97187, 54951, 73493, 74826, 73305, 45744, 66532, 64294, 71581, 44481, 66614, 64859, 81813, 40260, 66193, 53113, 29782, 79906, 60594, 82668, 43537, 45490, 66779, 37805, 91092, 64588, 66266, 68117, 23703, 103707, 97778, 52391, 79335, 30380, 85159]),
  (2687765, [6436, 68977, 75993, 92312, 61399, 65650, 80342, 48694, 69092, 45882, 74939, 84616, 96308, 55718, 81757, 96624, 82340, 45378, 94257, 84055, 81460, 90341, 93076, 49982, 38695, 105593, 54717, 72597, 43352, 71145, 54965, 77881, 58182, 44020, 36609, 65173, 53223, 61754, 67193, 57038]),
  (2936119, [78465, 94772, 96650, 59096, 80851, 59912, 86664, 97331, 26591, 86824, 72721, 69388, 76613, 48327, 41304, 91542, 117505, 105007, 77193, 58599, 84386, 72834, 101279, 115979, 55799, 67211, 78767, 54992, 77814, 78611, 96468, 56693, 42272, 79715, 65131, 36084, 69452, 80405, 44838, 52034]),
  (3183931, [50541, 53245, 62419, 66419, 64494, 81926, 78548, 92001, 138338, 72730, 57626, 63388, 95412, 75002, 70361, 76373, 65900, 99088, 79979, 53608, 69355, 96683, 100315, 105075, 114613, 85549, 78282, 86382, 90266, 106983, 43928, 78870, 78938, 91231, 63935, 46149, 67149, 88122, 84153, 110555]),
  (2815765, [53564, 46055, 90305, 65164, 70091, 88467, 45253, 65119, 48838, 36347, 65625, 76132, 37727, 80807, 54807, 81217, 70477, 70983, 67085, 93310, 109758, 66620, 58039, 73000, 92125, 53578, 58116, 91192, 115753, 42707, 70112, 84319, 116350, 92157, 32316, 63570, 102910, 63569, 47764, 74437]),
  (2865548, [75633, 99183, 69447, 48412, 60278, 73063, 117206, 71510, 50882, 77438, 53884, 75916, 71355, 86256, 81882, 60272, 62748, 43538, 76620, 9619, 72091, 105851, 50215, 59599, 102117, 89044, 81817, 33124, 83905, 64428, 72914, 99565, 101950, 50583, 91232, 76624, 79635, 74379, 50245, 61088]),
  (3070614, [86890, 47416, 67896, 37380, 80987, 65314, 37602, 65748, 79441, 105502, 80852, 88121, 73445, 96681, 123099, 99237, 77449, 55019, 107809, 106742, 31635, 53011, 85865, 82355, 83121, 85324, 62917, 51827, 56180, 86854, 104219, 89609, 81445, 85047, 73737, 85034, 99466, 84981, 66723, 38634]),
  (2767988, [94090, 51671, 98300, 85002, 72293, 13539, 53372, 102482, 52697, 97971, 94192, 72244, 81597, 34609, 84905, 41097, 68902, 63000, 58013, 78711, 53341, 70916, 34264, 50174, 80120, 83930, 40685, 72824, 62212, 67844, 75380, 83270, 83145, 78517, 73521, 35784, 64913, 47539, 92277, 118645]),
  (2955527, [97311, 63069, 65932, 107686, 71476, 69911, 75997, 66472, 74965, 74354, 106245, 29793, 70979, 60911, 40681, 35450, 74362, 87806, 120409, 93433, 66935, 85677, 74061, 56921, 65697, 59808, 101773, 72835, 52922, 42979, 41564, 85194, 52096, 74165, 75671, 97359, 111836, 122512, 65430, 62850]),
  (2944303, [98669, 70032, 56479, 95519, 69562, 78743, 53782, 59635, 84720, 73781, 58692, 100363, 64756, 81752, 42760, 90050, 39165, 103304, 65985, 59342, 101865, 92661, 53633, 71559, 50967, 53632, 94292, 62007, 45828, 91635, 119251, 113860, 59602, 72398, 54124, 83591, 54875, 49533, 108233, 63666]),
  (3022779, [96300, 75017, 68278, 108723, 74363, 64498, 102960, 80975, 67183, 50237, 116239, 56163, 67955, 42687, 48549, 56876, 55722, 62208, 112411, 71750, 74974, 69542, 79836, 57118, 93446, 67905, 85512, 83901, 50225, 61590, 51563, 55996, 50678, 100124, 71262, 124096, 108735, 119547, 66976, 70659])
]
private def row3 : MatrixRow := [
  (2898946, [67747, 91306, 59493, 71568, 73802, 74811, 85958, 61544, 76663, 83029, 74788, 81293, 71127, 79170, 64954, 82898, 66200, 95250, 61403, 92325, 59984, 63537, 49152, 73996, 76417, 81739, 68698, 73955, 75466, 61524, 62552, 51866, 76748, 72784, 74520, 69714, 70713, 73752, 75297, 71203]),
  (2959099, [76745, 107287, 80987, 84349, 62402, 63019, 36952, 96172, 65502, 44832, 67201, 98936, 64235, 97461, 108004, 52997, 60436, 59395, 83213, 65041, 61903, 53390, 89036, 91626, 33365, 67715, 123326, 93048, 95463, 75782, 44397, 46878, 75008, 74307, 93348, 78315, 69350, 55198, 73764, 88714]),
  (3005415, [81867, 96922, 77958, 57148, 68890, 79984, 122879, 66777, 51194, 86078, 47066, 89488, 73759, 99154, 80172, 61310, 93704, 41536, 96167, 20542, 92563, 92316, 42048, 57184, 108631, 81712, 85330, 60209, 68201, 71231, 72895, 92207, 94802, 39849, 101432, 61112, 86936, 77891, 61795, 64476]),
  (2769126, [4295, 62765, 84735, 81678, 60226, 69018, 89248, 37992, 62852, 33732, 88964, 82706, 110701, 64548, 100499, 93416, 70611, 61508, 93703, 81236, 89256, 87042, 72491, 65989, 37050, 91908, 59014, 78998, 39126, 84176, 61236, 74341, 63541, 45099, 41491, 58821, 66315, 75016, 71179, 72604]),
  (2915071, [77885, 73421, 93737, 57240, 60817, 72312, 82674, 87757, 14796, 84472, 83728, 65770, 63265, 61213, 40941, 89822, 114805, 111493, 64306, 57753, 76487, 83454, 107665, 109616, 43460, 75720, 68050, 32712, 91292, 84428, 90133, 53622, 38789, 89179, 69067, 51444, 79602, 76625, 67562, 67957]),
  (3067095, [64232, 53657, 43119, 66862, 47182, 71764, 71053, 85682, 141568, 75635, 56445, 52617, 87097, 80465, 60431, 72814, 68812, 84415, 80027, 51003, 78133, 97105, 95995, 94880, 98644, 89558, 63316, 81099, 93304, 116612, 51807, 71986, 76130, 99655, 69985, 47734, 66369, 84023, 69425, 106455]),
  (2772720, [60729, 52829, 81754, 71563, 77725, 78056, 48321, 66446, 52075, 42881, 49793, 72348, 24576, 73530, 58115, 84461, 79114, 58039, 71625, 104011, 109843, 68990, 61883, 72129, 104546, 51562, 58203, 94161, 115713, 46724, 58581, 90891, 94014, 78851, 30926, 61730, 91240, 62161, 45370, 67211]),
  (2899485, [102863, 75361, 70741, 93957, 68639, 79009, 57563, 65792, 98989, 53035, 60865, 89564, 69577, 74371, 45098, 69135, 45888, 100114, 70609, 67722, 79521, 85134, 34501, 79264, 54657, 63998, 101170, 51830, 48923, 95539, 118280, 117815, 53639, 70173, 42483, 86138, 67333, 31581, 103628, 54986]),
  (3040349, [84094, 42413, 68811, 32435, 80645, 54678, 60380, 88491, 83004, 90108, 70999, 84159, 72145, 93219, 109206, 107219, 72011, 56674, 101627, 105403, 14328, 66466, 99035, 65604, 84734, 80241, 75063, 68018, 63126, 82946, 114093, 82844, 87950, 80257, 70222, 85609, 91877, 72678, 64097, 33440]),
  (2796548, [92973, 66929, 43773, 69889, 105953, 109995, 85642, 40358, 58703, 53807, 88341, 39898, 122169, 69196, 81083, 56531, 82659, 43786, 35856, 64908, 52543, 64384, 90757, 50371, 80043, 35406, 72039, 94497, 88633, 64107, 76224, 72717, 58751, 95751, 88231, 46949, 58747, 40922, 98212, 54815]),
  (3097082, [78423, 63035, 72963, 39600, 90869, 58350, 65555, 101307, 78630, 94721, 86402, 69180, 77633, 103491, 122500, 110081, 63229, 57347, 85146, 94782, 50227, 52776, 87254, 48560, 84105, 85226, 49577, 60821, 67088, 101854, 104564, 75626, 60303, 94861, 59937, 111149, 112940, 77470, 59184, 40316]),
  (3016014, [102881, 69956, 81491, 89993, 64437, 80872, 55528, 64559, 96623, 53098, 55382, 92175, 78035, 74526, 56124, 83831, 62876, 105890, 69067, 68327, 97728, 87208, 32932, 76303, 62187, 69295, 94948, 61793, 64742, 80191, 125601, 116365, 53781, 78244, 54858, 114116, 32122, 44184, 102212, 61533])
]
private def row4 : MatrixRow := [
  (2860050, [70030, 80978, 63461, 66346, 70752, 70514, 84166, 60903, 79958, 80056, 79314, 72546, 62245, 83690, 69619, 82172, 68896, 96571, 57438, 87809, 61509, 65793, 50343, 75006, 71159, 86617, 74102, 67162, 73934, 57187, 58447, 55331, 74642, 68995, 77542, 66027, 69014, 74476, 82583, 62717]),
  (2875261, [50827, 50107, 85198, 64944, 60122, 86098, 54421, 70563, 51056, 43791, 68646, 72560, 41524, 73350, 71179, 77953, 76404, 84542, 64336, 100774, 112968, 62288, 60470, 74601, 99767, 40088, 62491, 100372, 120900, 43485, 73286, 97039, 106413, 68150, 34136, 61564, 102975, 73322, 53798, 78753]),
  (2915880, [67522, 86360, 68174, 47537, 62617, 85533, 109943, 77727, 41559, 84057, 49663, 83347, 73454, 109499, 75864, 55230, 77429, 42163, 83959, 15360, 82237, 110183, 48460, 59729, 102036, 88877, 84587, 48654, 68674, 46774, 73622, 94496, 87047, 53833, 93499, 71156, 87351, 71821, 66431, 79416]),
  (2597563, [15951, 64874, 56241, 99304, 42205, 55759, 87190, 36453, 61727, 52187, 74689, 74429, 96398, 59615, 99594, 92244, 65997, 67653, 96819, 68702, 80386, 83526, 88304, 44862, 36961, 96631, 39241, 70455, 50096, 79407, 51546, 75886, 56373, 52058, 38826, 68125, 61248, 51206, 51361, 53034]),
  (2891326, [75499, 91533, 84840, 56722, 74447, 67969, 84219, 99586, 14793, 78303, 67361, 51465, 62644, 41871, 45711, 97096, 122256, 94317, 74887, 69931, 83982, 72152, 96472, 121347, 54956, 75150, 80759, 38187, 78666, 87666, 88574, 58654, 35730, 86669, 63147, 49678, 65561, 75209, 58451, 64866]),
  (3140146, [56819, 62218, 57435, 64900, 51467, 89530, 65726, 84549, 148765, 85254, 60683, 55008, 89628, 72237, 55792, 86138, 93870, 83280, 86109, 44996, 82392, 72295, 95764, 81214, 99468, 94342, 78591, 86076, 85898, 108800, 46360, 79937, 82946, 97637, 69183, 45484, 71417, 77722, 81151, 109065]),
  (2922250, [88333, 57831, 71199, 92455, 57437, 59195, 97506, 57822, 79679, 61007, 110112, 54671, 58947, 37601, 33716, 32691, 67190, 68626, 107733, 95602, 58163, 91997, 86027, 49728, 77622, 62823, 115914, 78525, 49060, 53080, 60598, 71256, 60649, 98030, 81104, 104487, 98882, 114011, 56085, 64856]),
  (2944747, [99711, 76456, 70059, 93270, 84024, 73469, 40559, 63194, 89914, 63131, 51844, 89632, 70251, 85653, 46321, 75701, 45001, 111388, 79381, 61247, 96335, 100516, 39341, 70144, 55111, 52747, 98869, 64202, 46934, 94556, 113790, 118354, 53779, 71656, 46819, 83891, 58938, 57333, 107790, 43436]),
  (2837584, [89427, 55113, 94357, 103478, 73077, 12775, 53568, 99327, 50926, 95969, 81297, 81044, 70609, 36456, 93438, 49665, 87284, 62767, 54144, 75492, 56205, 74205, 38997, 57932, 80499, 80285, 41336, 77677, 49931, 64623, 73129, 88557, 97046, 96039, 76790, 40973, 55939, 66655, 98006, 102547]),
  (2866146, [102361, 58522, 95458, 78748, 75050, 23753, 66507, 92747, 62417, 87503, 93907, 88927, 81235, 36350, 84184, 53817, 78992, 57341, 74678, 82065, 66818, 73259, 30712, 57993, 79955, 87603, 35907, 75963, 64886, 55475, 79092, 82966, 85183, 88112, 76399, 58420, 27339, 51695, 81930, 131877]),
  (3084500, [93327, 54211, 76788, 36509, 79066, 58502, 60415, 79296, 70573, 105515, 60094, 70981, 91275, 104091, 95039, 111659, 51771, 46449, 104436, 110057, 36007, 47502, 103773, 69125, 81771, 88337, 60720, 62460, 63941, 89040, 110405, 74123, 91623, 74679, 62613, 93490, 106999, 80514, 78314, 49010])
]
private def row5 : MatrixRow := [
  (2838626, [64483, 81366, 55715, 74261, 82821, 66693, 75384, 64253, 86255, 87424, 62176, 73706, 65847, 67955, 73510, 74722, 63239, 87672, 65571, 81881, 77983, 73743, 50422, 79692, 68106, 76525, 65075, 73866, 77624, 52626, 70736, 48328, 59298, 61823, 80940, 69132, 78570, 76909, 81211, 61083]),
  (2986664, [91223, 92776, 61782, 77036, 80779, 67275, 55116, 97427, 65505, 47748, 75991, 109158, 67465, 81942, 111544, 55786, 61985, 64593, 89811, 56956, 79659, 47829, 109791, 89681, 25339, 53371, 105301, 82748, 95425, 63807, 34859, 49676, 86783, 62261, 94414, 91689, 73893, 48761, 87460, 92019]),
  (2632472, [54641, 63249, 88769, 57228, 75188, 105046, 52361, 59236, 71811, 79188, 50495, 85504, 61165, 63770, 63600, 30403, 72191, 79260, 38184, 58219, 58494, 23463, 74719, 79401, 74272, 62349, 30232, 64103, 26069, 91029, 63523, 71914, 75428, 62502, 90550, 107960, 48869, 94124, 43030, 80933]),
  (2570071, [71112, 62391, 97882, 41956, 82532, 104016, 64038, 76409, 75918, 65660, 51155, 69047, 51216, 65763, 46250, 38307, 57510, 71890, 50975, 66672, 44718, 29607, 71255, 73752, 69889, 62548, 30559, 83552, 36341, 99597, 63551, 71777, 49808, 26947, 80406, 96316, 61122, 74438, 44215, 88974]),
  (2965041, [86681, 98837, 62960, 72555, 58439, 51629, 56216, 96849, 73141, 54848, 50436, 110836, 60797, 70485, 103790, 49929, 66818, 62460, 71984, 75825, 71151, 54363, 111130, 77935, 22562, 69026, 128074, 100161, 98215, 72192, 53523, 63152, 87578, 62080, 89318, 90131, 67867, 60939, 73541, 76588]),
  (3127215, [39044, 70941, 62139, 67640, 58189, 68236, 79651, 75888, 130791, 88467, 54808, 29978, 87094, 88068, 47489, 83659, 65977, 78174, 83824, 58278, 70647, 70901, 109664, 97445, 90264, 87844, 71719, 85606, 90453, 100531, 63107, 84668, 84567, 95111, 78501, 58845, 81343, 69508, 97713, 120443]),
  (2756002, [60808, 49063, 74201, 66884, 47779, 77048, 49739, 66917, 55844, 47990, 74860, 65529, 31959, 83602, 60171, 63301, 87139, 58072, 62624, 95376, 116888, 71588, 56133, 79315, 93883, 42888, 56713, 94263, 112075, 50070, 73997, 75932, 109969, 72948, 31151, 65872, 95777, 65630, 50384, 61620]),
  (2806836, [2495, 60277, 73462, 104470, 63826, 67336, 106315, 73041, 60529, 44906, 96688, 87349, 77982, 69203, 98654, 100967, 63696, 51082, 88079, 63747, 83517, 79883, 77172, 48976, 51843, 94357, 48881, 90171, 52406, 94806, 62626, 71293, 38232, 66254, 43304, 86166, 64874, 71179, 70944, 55848]),
  (2884280, [79997, 66855, 57275, 75326, 110310, 111770, 87795, 30976, 67171, 52364, 90723, 46685, 116026, 62906, 94369, 55423, 97281, 49107, 33342, 74566, 53923, 71052, 78113, 56312, 85432, 26770, 78202, 91015, 97852, 72979, 81664, 76887, 53256, 110668, 101440, 52887, 54267, 48127, 88708, 44459]),
  (3029085, [95503, 66109, 78525, 91970, 74789, 71542, 82885, 62702, 75884, 66492, 124772, 37878, 76179, 56559, 35373, 33923, 59922, 88102, 118085, 98819, 63325, 96382, 85387, 48693, 73685, 64871, 100138, 75984, 52926, 41978, 55296, 79564, 69718, 74894, 77460, 105915, 95195, 130096, 64981, 76584])
]
private def row6 : MatrixRow := [
  (2890150, [59745, 83347, 60686, 74543, 72830, 77007, 75523, 62896, 86322, 86027, 75507, 88429, 62037, 67753, 75308, 72957, 72997, 79529, 62410, 85582, 68502, 68486, 53780, 88424, 73574, 81206, 57777, 60634, 78052, 55882, 70595, 54437, 71738, 73427, 83659, 71654, 72182, 77264, 88739, 58703]),
  (2937533, [85350, 113050, 78351, 71902, 69998, 67528, 60320, 97275, 78716, 61949, 74798, 103339, 63045, 85319, 94129, 32801, 48564, 57584, 77247, 73275, 63804, 37708, 103427, 72629, 15300, 84637, 106154, 79480, 118183, 72664, 51735, 71439, 69348, 55902, 75753, 74858, 80938, 43574, 74233, 91227]),
  (2571407, [65748, 35244, 79728, 37969, 55872, 92378, 73572, 71016, 74228, 66335, 47306, 84496, 47130, 57703, 47991, 46535, 68791, 81630, 46568, 65785, 48093, 43293, 80278, 68979, 62653, 50838, 44420, 95144, 34921, 92127, 74763, 67761, 67307, 35273, 106777, 102513, 49159, 86390, 37745, 76948]),
  (2618361, [70867, 48299, 74349, 52070, 80470, 110486, 49560, 82004, 66740, 73784, 41448, 56820, 57021, 60051, 55655, 44161, 68665, 82201, 59224, 73863, 75215, 40649, 67308, 61690, 62920, 56590, 36114, 80587, 39320, 98606, 61179, 71043, 57949, 13849, 106649, 92548, 60542, 95072, 51455, 81338]),
  (2890824, [80557, 80886, 92719, 63797, 66714, 54729, 96216, 97891, 28300, 86363, 91687, 57836, 60889, 66170, 42685, 86663, 118897, 90325, 62270, 58558, 74209, 86017, 103336, 126386, 54041, 65246, 74143, 49373, 80631, 77997, 97529, 48773, 31780, 71276, 55150, 52989, 73693, 63916, 53315, 66872]),
  (3060199, [66262, 64545, 25342, 67644, 53065, 73659, 65351, 86136, 131918, 91855, 55638, 58594, 92377, 83407, 49261, 90510, 69204, 71620, 78036, 56742, 90208, 83221, 102604, 88048, 89972, 80529, 64249, 85373, 83374, 100764, 48730, 85464, 73102, 100456, 66728, 44630, 60256, 94292, 75943, 111090]),
  (3008098, [90011, 90730, 91639, 44307, 66664, 85656, 115339, 69629, 57272, 85116, 42067, 86189, 85983, 95163, 87986, 61849, 83071, 45236, 96569, 28364, 92894, 96662, 35773, 66133, 103334, 95487, 83504, 58545, 80394, 36082, 78445, 95740, 78545, 63835, 80475, 93777, 39684, 79470, 55037, 85442]),
  (2825038, [90151, 58902, 102453, 101476, 73315, 11715, 46594, 90586, 48232, 106781, 83871, 72946, 68999, 27405, 86918, 52615, 79800, 56370, 64351, 71716, 62795, 69381, 43231, 42402, 82166, 79814, 41152, 81192, 49311, 78889, 79800, 75815, 105502, 90914, 76939, 36368, 57379, 58777, 101852, 116163]),
  (2865321, [82547, 66011, 59444, 75538, 109104, 109201, 83708, 43287, 63857, 54955, 92433, 34415, 120778, 70048, 89040, 53731, 86513, 53512, 36592, 61609, 54107, 72089, 82461, 46303, 80163, 31242, 74798, 89566, 107561, 73785, 89864, 63231, 57428, 98008, 97009, 49950, 56598, 55208, 93441, 46186])
]
private def row7 : MatrixRow := [
  (2861890, [60871, 78721, 58957, 68674, 71992, 63842, 82849, 67535, 89737, 84322, 70409, 82941, 61256, 58577, 63847, 79865, 66288, 77230, 65144, 87279, 67245, 78507, 60134, 81785, 71648, 75922, 71202, 75749, 78291, 55616, 80348, 46966, 78340, 64400, 91354, 75480, 68534, 67281, 74325, 58427]),
  (2973373, [70633, 100096, 70784, 81238, 88333, 59383, 35491, 96799, 65775, 75717, 58172, 88901, 65795, 98910, 102118, 33824, 54918, 73014, 90011, 75536, 95882, 51600, 94426, 75960, 21185, 65422, 114429, 86005, 106563, 79672, 40943, 63596, 72297, 54034, 95386, 73968, 67726, 71872, 83962, 72997]),
  (2582136, [78512, 48268, 83609, 46810, 86821, 109151, 73263, 66126, 73161, 60171, 49378, 78060, 49717, 61259, 60183, 49498, 66433, 85197, 57566, 45726, 61069, 25011, 81748, 65262, 69172, 47202, 29970, 79181, 23849, 90258, 62045, 51586, 70587, 36466, 88751, 95389, 54374, 83646, 50847, 86814]),
  (2664749, [28643, 60255, 47820, 85974, 41237, 69417, 79873, 42696, 54890, 64972, 82122, 83460, 105445, 69100, 93093, 103328, 52120, 58005, 91089, 78295, 104004, 86297, 86067, 53538, 31887, 86402, 52655, 85392, 35628, 68725, 62471, 79117, 50242, 53239, 51789, 48263, 50898, 67163, 50036, 69102]),
  (3000165, [68101, 85007, 86786, 66066, 74461, 67577, 99526, 112297, 26006, 86337, 78994, 66317, 59659, 46091, 56374, 100280, 115163, 105705, 72344, 66012, 92247, 63874, 95400, 94102, 63831, 67627, 70651, 36932, 86466, 98011, 81005, 59494, 30167, 97303, 69189, 71748, 85646, 68366, 65972, 63031]),
  (2739230, [43487, 58209, 80392, 61012, 69937, 63461, 53896, 49058, 46478, 40159, 49333, 59747, 25930, 89173, 48389, 81503, 63241, 56280, 71314, 93458, 91324, 57482, 72894, 78051, 99659, 51794, 56894, 87668, 115932, 42830, 77603, 90807, 99363, 90443, 38335, 64512, 92393, 78237, 66604, 81948]),
  (3080557, [108917, 48771, 73629, 23690, 88423, 63344, 45092, 87601, 89459, 89874, 80604, 78768, 88623, 101030, 120093, 107955, 79016, 51288, 94473, 111576, 24322, 65191, 94762, 72252, 76256, 85724, 56401, 58235, 62636, 78735, 113703, 86552, 74643, 70569, 58070, 84111, 94993, 93282, 62845, 35049]),
  (2818786, [92881, 49317, 93083, 105415, 82833, 11316, 56602, 102912, 49199, 105917, 77465, 73095, 71340, 31250, 89057, 63060, 76588, 63237, 58890, 67505, 57082, 73335, 39810, 57808, 77889, 72130, 49044, 88754, 45112, 57240, 67954, 80034, 90706, 83839, 68698, 37640, 72563, 51269, 104915, 122002])
]
private def row8 : MatrixRow := [
  (2843280, [70528, 83924, 61295, 70899, 77463, 75541, 79701, 63172, 91585, 83569, 69965, 82956, 59323, 63671, 70001, 79442, 70189, 76716, 72202, 80274, 66908, 78138, 61703, 81783, 72040, 70049, 60922, 67336, 74684, 45655, 68681, 41126, 68935, 64080, 78809, 68069, 78733, 62076, 82727, 68410]),
  (2996336, [61596, 103582, 73805, 90726, 67985, 65895, 43496, 92381, 67410, 71215, 60090, 118116, 62803, 89233, 117407, 33002, 73592, 62272, 76793, 72845, 66958, 44362, 95130, 93222, 25372, 66121, 105941, 78519, 100510, 72514, 38181, 75411, 79272, 87418, 90985, 85421, 62722, 71613, 78859, 73561]),
  (2965711, [76255, 102446, 68750, 56712, 62858, 79459, 126102, 90139, 53620, 78932, 48157, 69592, 69385, 100380, 91124, 67154, 74196, 40747, 80033, 23957, 99973, 88889, 44879, 47550, 102032, 80394, 80012, 45822, 58928, 72980, 72497, 86565, 91328, 56154, 86335, 81378, 99791, 74491, 67804, 67911]),
  (2724428, [15948, 54805, 84328, 85864, 47911, 61240, 74402, 53053, 67572, 40893, 91791, 81054, 121251, 76643, 85244, 91632, 82722, 59497, 98472, 74840, 87636, 86204, 78361, 61199, 44347, 104621, 45751, 69313, 60264, 55550, 61525, 72866, 48032, 42237, 47936, 79969, 35540, 63378, 69753, 60784]),
  (3127399, [58682, 75318, 56354, 62111, 49293, 83859, 68526, 96853, 134866, 90640, 82399, 43791, 87304, 80226, 61191, 67359, 80902, 72629, 69280, 54624, 77372, 100748, 90694, 103586, 97914, 88953, 72961, 103295, 78097, 110342, 53795, 69986, 83826, 89608, 49957, 63802, 66534, 73438, 72333, 103951]),
  (2892425, [89782, 67418, 59408, 97145, 74504, 66377, 47039, 44309, 92902, 58636, 60732, 96154, 52960, 76439, 37430, 77384, 45073, 105111, 65740, 60259, 84324, 100174, 42982, 74218, 52658, 64547, 102340, 52915, 44586, 107178, 119206, 116165, 61442, 80661, 60290, 91354, 68461, 34760, 107459, 51903]),
  (3120255, [106763, 41875, 66454, 37611, 83232, 68340, 47775, 73921, 80684, 101458, 74186, 83259, 90768, 90480, 119506, 106334, 77356, 55128, 93506, 109513, 29455, 55481, 93184, 74791, 84314, 99187, 64616, 55044, 77262, 88322, 110902, 84389, 77614, 68547, 63304, 87748, 111089, 79943, 63144, 43770])
]
private def row9 : MatrixRow := [
  (2853185, [66449, 84372, 62420, 72933, 76164, 74989, 78521, 70166, 89819, 83691, 70659, 81909, 67303, 70020, 61635, 77716, 63807, 81589, 64520, 81009, 61218, 66262, 52847, 78611, 68386, 87684, 62899, 71366, 86059, 49312, 78813, 46848, 67457, 62890, 76136, 67063, 77520, 69967, 78548, 63608]),
  (2854172, [64158, 53771, 91781, 54297, 59582, 79600, 54538, 57370, 62762, 38098, 66394, 76383, 42142, 83875, 71357, 75298, 89270, 81468, 71908, 92293, 116522, 64991, 55331, 74680, 103387, 49418, 48955, 87462, 115645, 32820, 65821, 85920, 89005, 97492, 36871, 90893, 81269, 54200, 53323, 83822]),
  (2917097, [64327, 96032, 90619, 50026, 56051, 73206, 123662, 62774, 37944, 89729, 37709, 60181, 84083, 101890, 66293, 58731, 51581, 29900, 75906, 27080, 78761, 85340, 63520, 75022, 100423, 92491, 86034, 56030, 71354, 57101, 77027, 98979, 97080, 50360, 89399, 80243, 87690, 76814, 89005, 66700]),
  (2912865, [87102, 77923, 69295, 64187, 65259, 70235, 91054, 89244, 18859, 107643, 79055, 71300, 69660, 53204, 43572, 104410, 87751, 100976, 53356, 66005, 106518, 72157, 111239, 109681, 50681, 69663, 77991, 41335, 74622, 77882, 77398, 70336, 38967, 92541, 71304, 47433, 64830, 69951, 49720, 68526]),
  (2960505, [105875, 60753, 64602, 110255, 60261, 65584, 78244, 56639, 75386, 61732, 111866, 59576, 79408, 41857, 40874, 40973, 57090, 76966, 119794, 85068, 68972, 81471, 82466, 59757, 85666, 60134, 98839, 68899, 59614, 40934, 48961, 70739, 47705, 81319, 83517, 96396, 112967, 130461, 63516, 65369]),
  (2957915, [90786, 78303, 70935, 94677, 79998, 78173, 56138, 61602, 90645, 52473, 61708, 90256, 56962, 71242, 46839, 75594, 39308, 103417, 74305, 62394, 87557, 98483, 37604, 75765, 54953, 57996, 99189, 62530, 44619, 111099, 128724, 111313, 69507, 77222, 51358, 92953, 57837, 40189, 108714, 54548])
]
private def row10 : MatrixRow := [
  (2916228, [70030, 88467, 63489, 76624, 81829, 75334, 87115, 62196, 85772, 90607, 73758, 77891, 68192, 56460, 70041, 86767, 68115, 83060, 69807, 71627, 68801, 62070, 55133, 70369, 67346, 77230, 63607, 81154, 88090, 58542, 82040, 51487, 78005, 68271, 71385, 78413, 64562, 82786, 78102, 61654]),
  (3050168, [73976, 97194, 72414, 78195, 98070, 63790, 34521, 84096, 67068, 51857, 67655, 111137, 52807, 78572, 103102, 66788, 62267, 41682, 60380, 68112, 80751, 78076, 99976, 78633, 36388, 83684, 120083, 82858, 107270, 72503, 62108, 54141, 61491, 65350, 95766, 92759, 76005, 75999, 87244, 105400]),
  (2571067, [62367, 50826, 80183, 49871, 85074, 106669, 43976, 80646, 70186, 61902, 56423, 66719, 65283, 57277, 46144, 48064, 50591, 75590, 32549, 54953, 61189, 44240, 77880, 64246, 66888, 70618, 35827, 61300, 34698, 89775, 71806, 60979, 81176, 44245, 99458, 103839, 54837, 90128, 32099, 80546]),
  (3206432, [56605, 56577, 41907, 85587, 59391, 80485, 83296, 99479, 156442, 86690, 54140, 53329, 87739, 87790, 66329, 76147, 78278, 85670, 67265, 50596, 73342, 93157, 106465, 108321, 103037, 88211, 56208, 92198, 83762, 109743, 48688, 84379, 77186, 97867, 65617, 57630, 64927, 89696, 75800, 116456]),
  (2881448, [51066, 62477, 90580, 76762, 74261, 79823, 45609, 60775, 50154, 39888, 70658, 83206, 40702, 86109, 50703, 90363, 74858, 82051, 58916, 109647, 113929, 55993, 64049, 60548, 117437, 40349, 67040, 101119, 120819, 52478, 62417, 91728, 115956, 69311, 40675, 57556, 98213, 64061, 34905, 74257])
]
private def row11 : MatrixRow := [
  (2925682, [70656, 92297, 64698, 73647, 82190, 72255, 82440, 60241, 88216, 84681, 75730, 69397, 70354, 58964, 76109, 81827, 65165, 86165, 73869, 74798, 73347, 67319, 54641, 76185, 69521, 75636, 59015, 78805, 85899, 61123, 85899, 46240, 83030, 62474, 78812, 73547, 68299, 79658, 77360, 65173]),
  (2570674, [67717, 52118, 91603, 62509, 72743, 105777, 47408, 72799, 69514, 74722, 46020, 55429, 52553, 55359, 60049, 53165, 55725, 71317, 40807, 66913, 59400, 47487, 73883, 66880, 76015, 57493, 46848, 56457, 38571, 101459, 58221, 56677, 68960, 38677, 92136, 107576, 45520, 87854, 40527, 75786]),
  (2934385, [74385, 106593, 90200, 58203, 73879, 64992, 87313, 90384, 4822, 85262, 67461, 65624, 71895, 53219, 33771, 101566, 130723, 111252, 75414, 71675, 68507, 65432, 100480, 115829, 54478, 71635, 76385, 39807, 75838, 83767, 89452, 55257, 37893, 91838, 61528, 54661, 71545, 70307, 48849, 82264]),
  (3068126, [63695, 60665, 57936, 72123, 39599, 72920, 65251, 80004, 159310, 73154, 48317, 48023, 85976, 81082, 56722, 82060, 83973, 71586, 84588, 46999, 79325, 68799, 97417, 96185, 105480, 82532, 76711, 73831, 85767, 115512, 47319, 65626, 74954, 102216, 68482, 36809, 60932, 94408, 86229, 115609])
]
private def row12 : MatrixRow := [
  (2936469, [64048, 89659, 67531, 75576, 85573, 71577, 73994, 57719, 89453, 88366, 76285, 79002, 66853, 55908, 74061, 84789, 68993, 77728, 72786, 75677, 76870, 74475, 62384, 75610, 72864, 68178, 66501, 74058, 80316, 59742, 87425, 42344, 79007, 61573, 81449, 71617, 74176, 83581, 81387, 67334]),
  (2926206, [72782, 97151, 71064, 41669, 59712, 72630, 114425, 67624, 48555, 82937, 57108, 89599, 72800, 112456, 83688, 55487, 89534, 51279, 87675, 11604, 86007, 103407, 45765, 53328, 121796, 80891, 90645, 44313, 63604, 58223, 63653, 94414, 98974, 28287, 107356, 64775, 83322, 70022, 62616, 65029]),
  (2615294, [0, 66954, 62926, 89730, 47262, 56452, 86774, 38648, 67547, 35665, 86858, 89120, 106751, 72009, 96672, 89526, 82653, 58145, 83668, 86765, 84185, 87414, 87801, 38071, 36261, 92938, 52008, 54307, 39748, 78601, 56958, 67420, 49939, 33958, 29055, 62699, 60282, 61251, 66580, 71693])
]
private def row13 : MatrixRow := [
  (2858598, [72981, 60832, 77627, 70919, 75808, 92754, 65801, 76420, 67329, 71812, 72608, 64149, 62722, 84907, 65256, 82770, 62195, 74375, 64384, 74318, 68406, 88904, 60101, 65897, 62815, 95890, 73582, 68777, 77251, 59344, 62592, 40868, 73602, 76821, 75375, 67265, 72095, 72258, 85284, 71504]),
  (2723071, [79663, 87467, 53882, 80490, 56250, 56080, 73354, 95010, 71141, 59957, 68736, 73088, 50243, 63205, 108854, 65501, 38606, 78426, 80385, 41215, 48151, 44767, 83752, 82677, 14393, 62371, 103103, 66784, 114197, 62962, 36723, 79521, 105787, 78751, 67651, 81770, 50291, 58072, 46314, 53481])
]
private def row14 : MatrixRow := [
  (2836743, [70916, 84807, 69838, 72335, 74268, 89188, 69406, 72609, 76754, 77349, 68249, 65548, 48515, 76551, 64837, 76016, 73987, 58550, 68527, 90803, 68256, 79354, 55527, 72700, 68160, 98870, 69710, 69864, 67688, 59088, 59388, 58360, 67757, 82462, 78030, 64434, 65411, 64967, 79385, 58279])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72094 (40 * (72094 * 72094)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72094 (40 * (72094 * 72094)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 72094 (40 * (72094 * 72094)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x001afff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x001afff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x001afff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x001afff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x001afff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x001afff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 72094 40 certificate certificateShape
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

end Mask01AFFF

namespace Mask01FCFF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 5, 6, 7, 10, 11]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (5, 8), (6, 9), (7, 10), (8, 13), (9, 14)]
private def A2 : List (List Int) := [
  [], [], [2066, -565], [],
  [3948, 7780], [-10324, -22822, -7572], [8667, -643], [-6452, -8666, -16358],
  [], [2067, 181], [], [4820, 7343],
  [-3778, -9556, -2879], [5066, 2102], [-6281, -7112, -15423], [13066, 14706, -6259, 5949],
  [], [], [], [-8373, -17601, -5815],
  [5830, 2123], [], [17949, 21657, -6300, 11106], [3241, -5548],
  [], [], [], [6358, 2801],
  [-5518, -7181, -13065], [14054, 15314, -7276, 5898], [], [-4754, 5611],
  [], [], [], [],
  [2324, 3821, 4277, 3191], [2323, -3310], [-3916, 5370], [-2603, -2732],
  [], [], [], [],
  [], [], [-8106, -9713], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [24858, -9908, 3513, -3611, 9781], [], [], [],
  [], [], [], [],
  [18329, -6822], [26637, -6319, 1546, -1258, 6249], [], [],
  [], [], [], [],
  [10962, -3274, -24373, 4422, -5341], [7424, -15431, 13342, 10490], [-3025, -10536], [],
  [], [], [], [],
  [22468, 19, 12930], [9676, -3455, -24701, 1989, -4839], [9679, -13848, 16449, 15625], [21471, -11041, 891, -7112, 10005],
  [], [], [], [],
  [], [17189, 212, 10034], [10512, -3122, -25072, 4302, -5940], [13628, -4512],
  [26316, -6682, 1182, 351, 8372], [], [], [],
  [-3257, -18722], [7325, -6175], [], [9095, -2587, -24091, 4206, -6137],
  [7307, -15882, 13354, 10029], [-2795, -12724], [], [],
  [], [-3061, -17814], [6039, -6899], [18254, -480, 10474],
  [10340, -2794, -23112, 5503, -6136], [10083, -15591, 16631, 14722], [26653, -11272, 4379, -4898, 9690], []]
private def w2 : List Nat := [45000, 78143, 100645, 81349, 82594, 85759, 98166, 100783, 0, 44784, 80375, 87078, 77150, 98686, 99015, 80585, 0, 0, 45000, 93304, 78066, 79867, 72286, 113731, 0, 0, 0, 42585, 70644, 83707, 83742, 95137, 0, 0, 0, 0, 42575, 78742, 88563, 83445, 0, 0, 0, 0, 0, 45000, 103510, 78096, 0, 0, 0, 0, 0, 0, 45000, 71274, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 5 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 4, 5, 6, 7, 10, 14]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (4, 5), (5, 9), (6, 10), (7, 11), (8, 14), (12, 13)]
private def A3 : List (List Int) := [
  [-846, -141], [], [], [-15850, -5027],
  [424, 9868, 7166], [12892, 2597], [10709, -17982, -10061], [6989, -16899, -6925],
  [], [], [-3854, 839], [756, 12062, 8623],
  [10348, 2283], [], [2207, -7162], [12797, -21785, -11534],
  [], [], [], [],
  [-12824, -2950], [480, 13637, 9724], [8352, -25064, -9269], [-12697, 7691],
  [], [], [], [3014, -6585, -2418],
  [2757, -7054], [4341, -1789], [3455, -5621], [],
  [], [], [], [],
  [414, -3142], [-10134, 5883], [-1682, 12941], [4458, -9073],
  [], [], [], [],
  [], [2257, -6047, -2417], [], [-560, 10735],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B3 : List (List Int) := [
  [], [], [-5706, 12818, -5096, 84, -24927], [],
  [], [], [], [],
  [-4236, 6973, 5826, -1755, -28609], [], [-19655, -17103], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [17369, 5251, -9554], [-4016, -22913, 7803], [-16809, 11007, 13089], [],
  [], [], [], [],
  [-16415, 11026, 12862], [25260, 4439, -12751], [19569, -14023, -5711], [-6338, 12215, 947, 2032, -25202],
  [], [], [], [],
  [18701, -14447, -5829], [-18629, 12149, 14245], [-15328, -15988, 16459], [-21011, -17834],
  [-5035, 7760, -468, -2108, -26610], [], [], [],
  [-11672, -2087], [-4751, -6060], [], [27490, 3559, -13482],
  [-4212, -25400, 7995], [-11379, -15533, 11206], [], [-4930, 11327, -329, -900, -28373],
  [-3500, -4503], [], [-14367, -1929], [-2802, -24046, 3570],
  [-15990, -14041, 16984], [21759, -15365, -6251], [], []]
private def w3 : List Nat := [44962, 73896, 77790, 85147, 84730, 81731, 86006, 99252, 0, 45000, 85280, 78877, 73367, 85122, 114226, 81430, 0, 0, 45000, 91249, 80731, 67888, 80805, 98474, 0, 0, 0, 42084, 75654, 80921, 70315, 90059, 0, 0, 0, 0, 44496, 73218, 75143, 77824, 0, 0, 0, 0, 0, 42622, 95183, 76791, 0, 0, 0, 0, 0, 0, 45000, 72072, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 5 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 3, 4, 5, 6, 7, 13, 14]
private def I4 : List (Nat × Nat) := [(0, 7), (3, 5), (4, 6), (5, 10), (6, 11), (7, 12), (11, 13), (12, 14)]
private def A4 : List (List Int) := [
  [], [-5639, 3467], [], [-3270, 11598, -22864],
  [-1931, -1622], [], [9608, 2616, -17853], [-2665, -10237],
  [], [], [], [],
  [-8374, 12457], [-2420, 8512, -16925], [-789, -13770], [-4650, 22763, -14390, -2637],
  [], [], [-1654, 1453], [-7520, 10548],
  [-1206, 5081, -10388], [-1350, -1467], [-3477, 19270, -11824, -1519], [8713, -188, -13467],
  [], [], [], [],
  [-807, -11333], [-1335, 16328, -10719, -2090], [], [5691, -5954],
  [], [], [], [],
  [-3648, 4686, -2446, 421], [9317, 1952, -15598], [3792, -2781], [891, 9767],
  [], [], [], [],
  [], [-1703, -4979], [329, 11868], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B4 : List (List Int) := [
  [], [-12048, -14701], [10326, 11259, 10300, 9085, -23321], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [16096, 10975, 4037, 3718, -18031], [], [],
  [], [], [], [],
  [], [-10204, 9976, 19305, -10093, -130], [-18006, -7550, -3698], [],
  [], [], [], [],
  [-21656, -8458, -3876], [-10252, 19349, 4035, 14656], [-9793, 9480, 19164, -11177, 3201], [13702, 9547, 4818, 8476, -19548],
  [], [], [], [],
  [-11077, 11018, 22089, -12277, 658], [14996, -10017], [-11018, 21448, 3548, 11164], [-11046, -13610],
  [8405, 11216, 10657, 3995, -19738], [], [], [],
  [], [3192, 10859], [15461, 3259], [-11362, 21601, 3991, 14646],
  [-10353, 10131, 19405, -9561, -2316], [-17632, -7117, -3631], [], [],
  [18954, 2169], [], [3992, 10320], [19462, -11982],
  [-9790, 19646, 2587, 10328], [-8605, 8539, 19127, -10741, 1121], [14425, 12889, 8706, 6250, -22971], []]
private def w4 : List Nat := [45000, 99745, 71705, 86600, 91904, 75841, 99105, 96206, 0, 45000, 83261, 86089, 73205, 85497, 104082, 82307, 0, 0, 44757, 91863, 78829, 83869, 81237, 101011, 0, 0, 0, 45000, 75741, 85253, 78693, 90490, 0, 0, 0, 0, 42925, 67525, 84736, 85431, 0, 0, 0, 0, 0, 43614, 94215, 88528, 0, 0, 0, 0, 0, 0, 45000, 69163, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 5 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [2, 3, 4, 5, 6, 7, 12, 13]
private def I5 : List (Nat × Nat) := [(2, 5), (3, 6), (4, 7), (5, 11), (6, 12), (7, 8), (10, 13), (11, 14)]
private def A5 : List (List Int) := [
  [], [], [636, 3376], [],
  [2797, -9723], [727, -16717, -17853], [-10666, -10706], [-9564, 444, -10982],
  [], [-428, -2152], [], [3063, -7779],
  [280, -9134, -9774], [2493, 4021], [-11838, 5148, -13241], [2764, -19954, -7844],
  [], [], [], [448, -11300, -11787],
  [1552, 2240], [], [3889, -25262, -11287], [-4613, -12450, 18014],
  [], [], [], [-4710, 4836, -5804],
  [2670, -16064, -8210], [-5524, -10712, 14021], [], [5279, -2036],
  [], [], [], [],
  [1135, -1501, 3654], [], [6613, -4061], [-1921, 5159],
  [], [], [], [],
  [], [-5052, -5083], [-2912, 8845], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [9209, -6119, 16262, -5235, 25567], [], [], [],
  [], [], [], [],
  [5434, 19213], [5909, -10308, 16270, -3391, 15946], [], [],
  [], [], [], [],
  [-9426, 11057, 9602, 22317], [-18606, 5339, 8996, -11338], [-279, 14324, 10863], [],
  [], [], [], [],
  [-13409, -3757], [-8703, 9745, 8188, 20252], [-23470, 8375, 8614, -13356], [13695, -12823, 14567, -2182, 13396],
  [], [], [], [],
  [-21150, -9892], [-13140, -3749], [-11532, 10352, 9346, 24659], [5054, 16117],
  [3397, -4149, 17404, -6060, 27805], [], [], [],
  [-3150, -15024], [773, -10660], [], [-20729, 6531, 9341, -12163],
  [-109, 14151, 9600], [-26148, -14018], [], [],
  [], [-2452, -13017], [465, -8577], [-10742, 6392, 5908, 20630],
  [-19263, 7562, 7518, -10522], [-320, 19168, 14724], [10224, -11001, 20029, -4939, 24357], []]
private def w5 : List Nat := [45000, 66611, 99475, 79932, 105184, 62804, 96798, 109384, 0, 44758, 86417, 87294, 78651, 109543, 97188, 87858, 0, 0, 45000, 90494, 75948, 73221, 80964, 91271, 0, 0, 0, 41036, 65949, 88641, 84623, 87560, 0, 0, 0, 0, 44154, 62925, 102366, 88710, 0, 0, 0, 0, 0, 42431, 71652, 90784, 0, 0, 0, 0, 0, 0, 45000, 57781, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 5 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 3, 5, 6, 7, 11, 12]
private def I6 : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (5, 12), (6, 8), (7, 9), (9, 13), (10, 14)]
private def A6 : List (List Int) := [
  [], [], [-6545, 3807], [],
  [-6770, -11921], [-3009, -7348, 17236], [302, 6374, 15355], [-19844, 1394, 18774],
  [], [1466, -3517], [], [-8121, -15944],
  [-1546, -4583, 11628], [652, -5325], [-16098, 1170, 15347], [11770, -6571, 10371],
  [], [], [], [-3816, -11181, 25668],
  [532, -6799], [], [11851, -6836, 10975], [-25344, -19788],
  [], [], [], [-12787, -10188],
  [], [2197, 12404, 17260], [], [-17709, 187],
  [], [], [], [],
  [-1602, -2273, 5401], [-12017, 1318, 12453], [-9907, -130], [5089, 3143],
  [], [], [], [],
  [], [3593, -3336, 3007], [3021, 4226], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], []]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [-19551, 56, 9640, 9089, 8994], [], [], [],
  [], [], [], [],
  [-14086, -7410], [-23395, 54, 7036, 10259, 22738], [], [],
  [], [], [], [],
  [-5980, 27195, 911, -2951], [-12257, 9044], [-10138, -12027], [],
  [], [], [], [],
  [22388, -10116, 677, 16017], [-4552, 22671, 768, -2863], [-12633, 7995], [-19755, -1200, 8169, 8010, 18272],
  [], [], [], [],
  [2481, -19850, 7063], [18366, -10197, 351, 14824], [-6282, 27966, 1026, -3841], [-13995, -7619],
  [-17921, 1522, 4324, 8618, 15431], [], [], [],
  [-3928, -9728], [-3600, -11480], [], [3527, -25915, 7190],
  [16838, -10368, -1228, 15673], [-2901, 24335, -296, -822], [], [],
  [], [-4443, -12059], [-2562, -8005], [-11535, -13086],
  [1931, -14073, 5888], [19326, -11243, -565, 15868], [-25148, -192, 9652, 11131, 18920], []]
private def w6 : List Nat := [45000, 88066, 104466, 80756, 67574, 79489, 100671, 82590, 0, 44273, 59045, 92390, 84894, 85502, 87959, 97277, 0, 0, 45000, 67705, 106498, 78131, 104616, 64773, 0, 0, 0, 31634, 77177, 84473, 83213, 89102, 0, 0, 0, 0, 43153, 72210, 83183, 106387, 0, 0, 0, 0, 0, 43344, 88580, 82399, 0, 0, 0, 0, 0, 0, 45000, 59625, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 5 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 2, 3, 4, 5, 6, 15, 16]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (13, 0), (14, 1)]
private def A7 : List (List Int) := [
  [-3034, -7791, -74], [13893, 9710, -2996], [4714, 5846, 1923], [-2399, 4913, -3417],
  [-15115, 6552, 3675], [-3819, -4831, -19587], [-1520, -10187, -18233], [-6910, 4872],
  [-3590, -1717], [], [2460, 7589, 1562], [-7725, 8622, -4035],
  [-3181, 8441, -3496], [-349, -8566, -5492], [-1682, -10351, -17610], [-16473, 8857, 2121],
  [-3454, -1174], [-2414, 595], [], [],
  [-6840, -276, 3539], [-3360, -11102, -3190], [3077, 2981, -5341], [-16399, 8701, 2263],
  [-3102, 15955], [-3971, 1048], [11918, -13271], [],
  [], [], [5260, 3413, 674], [1852, 8733, 989],
  [-3640, 15795], [-9160, 9907], [14763, -16460], [7768, -17894],
  [], [], [], [],
  [-4390, 3852, -1497], [-11265, 12385], [-3450, -4273, -18262], [5289, -12436],
  [-9693, 5505], [], [], [],
  [], [], [], [],
  [], [-979, 202], [], [],
  [], [], [], [],
  [], [910, 723], [], [],
  [], [], [], [],
  [], [], [-1925, -2387, -11089], [-1437, -9528, -16144],
  [], [], [], [],
  [], [], [], [],
  [-10036, 5372, 1399]]
private def B7 : List (List Int) := [
  [], [], [], [-8489, -14551, -3180, -15163, 14516],
  [12399, -6015, 15936, 12482, -9106, 10549, -661], [], [], [-23016, -6901, 6455, -11974],
  [-12394, -10488, -19143], [16695, -6240, 9799, 13769, -8134, 7976, -1542], [], [],
  [], [-8055, -16415, -2490, -15891, 14041], [], [],
  [-4284, -28482, 2378], [-21291, -6723, 8342, -11336], [-6634, -17129, 337, -15186, 11595], [14744, -6891, 11813, 10458, -13531, 10232, -279],
  [], [], [], [],
  [], [-13229, -675], [-5206, -24707, 2452], [],
  [-6687, -15957, -298, -15084, 12205], [17540, -6163, 14026, 20102, -1431, 9342, -3556], [], [],
  [], [], [-13887, -17199], [-13634, -553],
  [], [], [-7135, -16338, -1266, -14531, 11901], [16405, -5714, 10713, 9947, -16172, 7997, -1748],
  [], [], [], [-12156, -10068, -19026],
  [-13807, -16827], [4292, -13360], [13407, 1755], [-16059, 3290],
  [-1490, -18804], [-10019, -12354], [], [],
  [], [], [-7626, -9614], [4177, -13060],
  [16564, 2129], [-14278, 3270], [-1536, -18272], [19766, -8481, 16127, 16542, -13428, 12391, -1125],
  [], [], [], [],
  [], [], [], [],
  [-15903, -4545, 9058, -9025], [-11563, -9935, -17874], [], [],
  [], [], [], [],
  [], [-3724, -22714, 2001], [-19400, -6137, 3925, -8564], [17238, -5835, 15524, 17614, -6958, 9854, -3584],
  []]
private def w7 : List Nat := [41503, 68413, 81863, 81194, 66037, 89075, 90543, 78304, 87704, 0, 41693, 72402, 81522, 75305, 89853, 92883, 77572, 84860, 0, 0, 42030, 60342, 84043, 89074, 92845, 110382, 71913, 0, 0, 0, 43010, 73763, 89072, 100169, 71122, 91663, 0, 0, 0, 0, 43181, 93335, 85005, 80312, 90096, 0, 0, 0, 0, 0, 45000, 53427, 98146, 93259, 0, 0, 0, 0, 0, 0, 45000, 92337, 94861, 0, 0, 0, 0, 0, 0, 0, 38380, 50284, 0, 0, 0, 0, 0, 0, 0, 0, 38421]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 7 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 2, 3, 4, 5, 15, 16]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 12), (4, 8), (5, 14), (13, 1), (14, 2)]
private def A8 : List (List Int) := [
  [627, 2855, -6121], [-7575, 1200, 4], [8024, -3936, -1016], [-4593, -107, -3824],
  [1127, 7699, -4639], [-2185, 17080], [-8207, 16540], [2201, -519],
  [], [7229, -3280, -767], [-4870, -2033, -6818], [1133, 7520, -4320],
  [-9250, 1568, -4087], [15246, -18086], [1876, -203], [1215, -6357],
  [], [], [1773, 3098, -3811], [-9098, 2228, -5631],
  [-6943, -128, -103], [-6671, -16617], [3925, -9991], [7917, 12183],
  [], [], [], [-4921, 2747, -695],
  [2048, -3212, -882], [], [11197, 18570], [594, 1755],
  [], [], [], [],
  [-1388, -1554, -3451], [], [743, 2534], [-9120, 18165],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [-1047, 7708], [12941, -15333],
  [], [], [], [],
  [], [], [], [-3848, -8619]]
private def B8 : List (List Int) := [
  [], [], [], [11983, 3691, 19457, 14749, -2983],
  [-13820, -6339, -1342, -22423, 2949, 9419], [], [9379, 19097, 8017], [5341, -4905],
  [-15016, -8718, 6, -19756, 4452, 6094], [], [], [],
  [12434, 4049, 19411, 15397, -2345], [], [-2016, -3371, 18225], [10442, 17767, 6697],
  [13129, 4210, 18887, 14976, -1223], [-13650, -8909, -904, -19512, 2466, 8076], [], [],
  [], [], [6558, -9287], [-1514, -5783, 23132],
  [], [12656, 3894, 19165, 14595, -1755], [-16207, -6596, -773, -22280, 4929, 3796], [],
  [], [], [-3869, -20099], [6248, -8983],
  [], [], [12107, 3188, 19595, 14087, -2492], [-13401, -11336, 735, -19505, 1378, 8786],
  [], [], [5165, -5219], [-4367, -23245],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [13020, 24348, 9849], [], [],
  [], [], [], [],
  [], [-1643, -6463, 25559], [-20297, -10994, -1139, -31195, 3972, 11527], []]
private def w8 : List Nat := [42698, 79620, 77324, 80101, 74237, 105174, 77105, 117114, 0, 41819, 80356, 78238, 75245, 92021, 102442, 94427, 0, 0, 43636, 71933, 80319, 103967, 107775, 80903, 0, 0, 0, 43387, 80826, 120000, 75541, 113841, 0, 0, 0, 0, 44186, 120000, 116954, 71371, 0, 0, 0, 0, 0, 45000, 77032, 85113, 0, 0, 0, 0, 0, 0, 41973, 17074, 0, 0, 0, 0, 0, 0, 0, 40544]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 6 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 2, 3, 4, 15, 16]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (2, 12), (3, 8), (4, 9), (13, 2), (14, 3)]
private def A9 : List (List Int) := [
  [-3065, 4546, -1193], [-1435, -7714, 4679], [-2639, 3987, 2], [1332, -435, -253],
  [3507, 3766, 6365], [-11451, -8059], [6800, -5301], [],
  [-96, 3954, 146], [1045, -544, -991], [1844, 359, 6148], [-1163, 1884, -1130],
  [6550, -6215], [243, -1168], [], [],
  [1110, 2173, 1843], [-3914, 5597, -1200], [611, -4784, 605], [602, -1257],
  [-16941, -1112], [], [], [],
  [-749, -3505, 2601], [-1678, 10344, -769], [-14715, 1681], [-8506, -15929],
  [], [], [], [],
  [930, -784, -1098], [-8623, -15966], [-11392, -6412], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B9 : List (List Int) := [
  [], [], [], [5891, -22645, 2035, 1978, -14347],
  [-2778, 2600, -9172, -18273, 3626, 19089], [4313, 18928], [13330, 11962], [-2916, 3764, -8924, -22606, 3098, 13750],
  [], [], [], [4966, -23534, 4202, 612, -13776],
  [18895, -3001], [4643, 18230], [3950, -23681, -5217, -295, -14832], [930, -1311, -13207, -18680, 5372, 17079],
  [], [], [], [-14503, -2938],
  [19075, -2806], [], [5434, -22039, -1248, 2580, -15757], [-2499, 3057, -9280, -23615, 3356, 12322],
  [], [], [-351, 8008], [-13048, -1904],
  [], [], [4101, -24912, 3834, -1988, -12774], [-735, 1145, -12192, -18569, 4308, 17098],
  [], [10844, 7699], [-146, 9011], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [79, -132, -18480, -27594, 7130, 25262],
  []]
private def w9 : List Nat := [43425, 75226, 77671, 81827, 76147, 91352, 100243, 0, 44216, 77555, 79345, 80374, 97621, 102233, 0, 0, 44531, 76471, 77854, 108953, 87000, 0, 0, 0, 44018, 74169, 105818, 95001, 0, 0, 0, 0, 44864, 94692, 107393, 0, 0, 0, 0, 0, 45000, 30401, 0, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 6 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 2, 3, 4, 7, 15, 16]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 12), (2, 8), (3, 9), (4, 10), (7, 13), (13, 3), (14, 4)]
private def A10 : List (List Int) := [
  [-1265, 6731, -691], [-4586, -21, 10022], [-660, 8826, 769], [4859, 8301, -4626],
  [2387, 9958, -12790], [-10989, -4760], [-3412, 7179], [-14996, 9998],
  [], [-855, 4568, 1675], [2766, 4179, -5564], [3777, 4513, -4317],
  [-1444, 10327, 287], [], [-16069, 11012], [-9303, 18965],
  [], [], [234, 3747, -5189], [-2266, 11290, -2376],
  [-4280, -185, 10370], [], [-7546, 17794], [2555, -17404],
  [], [], [], [-1944, 331, 5310],
  [-1528, 11733, 3252], [19232, 3383], [1522, -10621], [3576, 10589],
  [], [], [], [],
  [4735, 7701, -5803], [13723, 13147], [2428, 7478], [1298, 5554],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [9931, 1563], [11089, 10325],
  [], [], [], [],
  [], [], [], [-5492, -2380]]
private def B10 : List (List Int) := [
  [], [], [], [10061, -12396, 3385, 15069, 16199],
  [-17588, 6110, 15092, 583, 7519, 7149], [], [315, 12761], [9354, 2398, -21833],
  [-22652, 6741, 14038, 502, 7779, 2605], [], [], [],
  [5459, -12443, 3140, 16193, 17599], [], [-3840, 10350], [2758, 14100],
  [5963, -12369, 3449, 15637, 15980], [-16091, 9134, 18409, -5787, 5628, 12463], [], [],
  [], [], [16445, -558], [-4210, 11731],
  [], [8232, -12296, 2919, 15660, 15850], [-19810, 2609, 17323, 7682, 11136, 6428], [],
  [], [], [-20267, 11565, 2529], [17839, -1337],
  [], [], [10333, -12455, 3608, 14896, 14688], [-18488, 7597, 14715, -2167, 6399, 6393],
  [], [], [7660, 1104, -23021], [-18816, 11685, 2115],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [-22022, 12914, 3177], [], [],
  [], [], [], [],
  [], [11069, 2441, -28348], [-26541, 7299, 21960, 1810, 11147, 8385], []]
private def w10 : List Nat := [42630, 72765, 81037, 76512, 72455, 112828, 108693, 75260, 0, 43778, 72108, 81137, 76237, 120000, 94931, 87367, 0, 0, 42947, 66903, 78076, 120000, 87783, 96760, 0, 0, 0, 43394, 77341, 100933, 86698, 97752, 0, 0, 0, 0, 39229, 101941, 87415, 93620, 0, 0, 0, 0, 0, 45000, 86908, 73395, 0, 0, 0, 0, 0, 0, 39945, 36631, 0, 0, 0, 0, 0, 0, 0, 43208]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 6 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 2, 3, 4, 6, 7, 15, 16]
private def I11 : List (Nat × Nat) := [(0, 12), (1, 8), (2, 9), (3, 10), (4, 11), (6, 13), (7, 14), (13, 4), (14, 0)]
private def A11 : List (List Int) := [
  [4325, 4424, -5750], [-3094, -3852, -7798], [-47, 1560, -2407], [1840, 1923, 608],
  [471, -9369, -7258], [-11441, -4743, -12243], [9849, -685, 10761], [2621, 4143],
  [2453, -1114], [], [942, 1533, -2599], [5057, -548, 1092],
  [3875, -983, -1422], [2961, 5, -5750], [11849, -855, 10392], [-16424, 15202],
  [4122, -1395], [10086, 10201], [], [],
  [-1907, -4014, -2769], [2536, 1911, -4340], [-752, -1757, -872], [-11101, 9771],
  [12426, 1852], [10593, 10943], [-16506, 4285], [],
  [], [], [-2090, -2376, -5584], [2009, 3635, -6577],
  [10647, 1690], [6620, 10008, -1739], [-12592, 4523], [-9697, 5799],
  [], [], [], [],
  [5181, -1913, 2209], [9834, 12940, -2996], [-11475, -5826, -12339], [-3903, 2680],
  [2638, 4435], [], [], [],
  [], [], [], [],
  [], [-2825, 68], [], [],
  [], [], [], [],
  [], [2006, -408], [], [],
  [], [], [], [],
  [], [], [7512, 11320, -1996], [-14704, -7036, -16167],
  [], [], [], [],
  [], [], [], [],
  [8282, -559, 7524]]
private def B11 : List (List Int) := [
  [], [], [], [-9986, 12375, -19645, 10856, 4056],
  [7914, 1562, 161, -6533, 2734, 25828, -164], [], [], [2903, 8270, -26200],
  [-553, -5361, -26034, -4511], [8045, -1996, 1284, -9419, -2334, 24722, 1997], [], [],
  [], [-11508, 9803, -21424, 9683, 7399], [], [],
  [-1517, 21371], [2215, 6507, -25908], [-9910, 10799, -19218, 10405, 8016], [11138, 6, -2450, -11218, -1301, 24549, -5332],
  [], [], [], [],
  [], [-11099, -15598], [190, 22797], [],
  [-10559, 9145, -20274, 9501, 5126], [6314, -1710, 7034, -12760, 2412, 26755, 9447], [], [],
  [], [], [-3101, -27886, -4446], [-14995, -19726],
  [], [], [-8934, 13391, -17523, 11427, 6787], [9028, 7, -3709, -6086, -2888, 26700, -2813],
  [], [], [], [-2071, -6148, -26739, -5218],
  [-2426, -23337, -3032], [-14808, 6343], [12044, 7178], [-4536, -17366],
  [-8496, -20087], [-1334, 14064], [], [],
  [], [], [-1216, 16793], [-17651, 8089],
  [12892, 6562], [-3630, -13766], [-6109, -14487], [10000, 229, 2534, -13194, 1430, 34185, 4453],
  [], [], [], [],
  [], [], [], [],
  [-2456, 410, -21044, -1612], [-2390, -21932, -3263], [], [],
  [], [], [], [],
  [], [3040, 8257, -21720], [-369, -7902, -21855, -5666], [10622, -3154, 226, -10871, -3050, 26286, -1064],
  []]
private def w11 : List Nat := [41431, 76753, 81753, 80971, 73845, 91859, 95161, 80635, 83277, 0, 44500, 74210, 82962, 76106, 97713, 76106, 96100, 73786, 0, 0, 43627, 65253, 82637, 92956, 101644, 90077, 79471, 0, 0, 0, 42939, 73901, 90404, 102514, 70697, 82918, 0, 0, 0, 0, 43229, 96363, 91745, 79664, 90683, 0, 0, 0, 0, 0, 45000, 46447, 97417, 92141, 0, 0, 0, 0, 0, 0, 45000, 94921, 91383, 0, 0, 0, 0, 0, 0, 0, 35571, 46525, 0, 0, 0, 0, 0, 0, 0, 0, 38722]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 7 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2848000, [73244, 83919, 79509, 70774, 81142, 84643, 65423, 76452, 63846, 60938, 49913, 67386, 74112, 71790, 88374, 70012, 68420, 85960, 64013, 66177, 71566, 59101, 96076, 64948, 79656, 49639, 67543, 67099, 74020, 88034, 76187, 67202, 69901, 63136, 72133, 74346, 66841, 55926, 62682, 75917]),
  (2799994, [83075, 71219, 67843, 104257, 68476, 39740, 104062, 100102, 50169, 58954, 78174, 93554, 77627, 62118, 77104, 94078, 73143, 67251, 90296, 74206, 88078, 59117, 46977, 87700, 72473, 77500, 69143, 71937, 83566, 77429, 53571, 78757, 14014, 55497, 35610, 65381, 21487, 81712, 36775, 87822]),
  (2970321, [91685, 81534, 71883, 65469, 71412, 62814, 74893, 86280, 66717, 104871, 49614, 41030, 68604, 66776, 71454, 91673, 125560, 70644, 67215, 61463, 40373, 120634, 78126, 42563, 103999, 120855, 64399, 73073, 92764, 61574, 61036, 39718, 66434, 61471, 64086, 53234, 76607, 61199, 102416, 94169]),
  (3053619, [61640, 85306, 74338, 61331, 72570, 59880, 85933, 76610, 89945, 104070, 46618, 53610, 60230, 75049, 83549, 96192, 95341, 93505, 89281, 84256, 52244, 112561, 79198, 33562, 73481, 116555, 66718, 89934, 93029, 61376, 81326, 28400, 70306, 57934, 74706, 45569, 72184, 77818, 109525, 107939]),
  (2779588, [78956, 61902, 48804, 116535, 62392, 36172, 89954, 100009, 55947, 63906, 69357, 100101, 76401, 51930, 87624, 97312, 59559, 60855, 83589, 65320, 93742, 44476, 52592, 77101, 79858, 69138, 75259, 90950, 73144, 74506, 38945, 70116, 21218, 79514, 57646, 58506, 18844, 79494, 63229, 94685]),
  (2503546, [57524, 55742, 41426, 72000, 52964, 47193, 58874, 68231, 98224, 69762, 42052, 87784, 34401, 47543, 63030, 48293, 65973, 65542, 70207, 61094, 57936, 37584, 57495, 99848, 71264, 85959, 62030, 1247, 96274, 78374, 84882, 71739, 68423, 56480, 78707, 31432, 88966, 38064, 84727, 44256]),
  (2630515, [75342, 87356, 37140, 77085, 76846, 48699, 40999, 29973, 26305, 100276, 41297, 65944, 84444, 118928, 77527, 67637, 54273, 34926, 64669, 89297, 30931, 71976, 61653, 81389, 49350, 63851, 69409, 58697, 49131, 58116, 63324, 78202, 92080, 46115, 83379, 91932, 52395, 93069, 60268, 76285]),
  (2587537, [50295, 31753, 101658, 71364, 73746, 37602, 50633, 76070, 65054, 106814, 91618, 63044, 89167, 62854, 68099, 39491, 44178, 66054, 35220, 54159, 105989, 82173, 52437, 23420, 48767, 53583, 34999, 79649, 80480, 70261, 111508, 53187, 66109, 59422, 69922, 70382, 64212, 70492, 61555, 50117]),
  (2873868, [44666, 64452, 80881, 48213, 69465, 88510, 77144, 35249, 67745, 56095, 67941, 75937, 91804, 66796, 67491, 100116, 81195, 37725, 102921, 79201, 80612, 101840, 54411, 85327, 90967, 20076, 55047, 71354, 80530, 71372, 78495, 101242, 64213, 78746, 46164, 78118, 73757, 64682, 119408, 53960]),
  (2701549, [29987, 44412, 60056, 63129, 104399, 69426, 54892, 30477, 89435, 67310, 80749, 67455, 70606, 41057, 41066, 62112, 101973, 93402, 94843, 47183, 38509, 46273, 70936, 68995, 77139, 80997, 65422, 98113, 66075, 65302, 67014, 65588, 55057, 97600, 70578, 106697, 80966, 61948, 27698, 76673]),
  (2869109, [73668, 81122, 57543, 83853, 62303, 85816, 74312, 56117, 54089, 46905, 91914, 55422, 41878, 61357, 99484, 38974, 78727, 70668, 102050, 51672, 104919, 102757, 62151, 58345, 60307, 69426, 80741, 36857, 41736, 97984, 51834, 62649, 105081, 96482, 59965, 58427, 87062, 117559, 55801, 91152]),
  (2892710, [57866, 62193, 54330, 74334, 61744, 68925, 62941, 96948, 73527, 33728, 85484, 61347, 93868, 66241, 63244, 61579, 69096, 89957, 77146, 76409, 93222, 70720, 90401, 53908, 85099, 102967, 90800, 93093, 34315, 59939, 55126, 111269, 77923, 19061, 114775, 67644, 77043, 82882, 88496, 33120]),
  (2733996, [51186, 85160, 82460, 86020, 37596, 101756, 87281, 49563, 61263, 29870, 92637, 73821, 54358, 86345, 60154, 63033, 75836, 63741, 25458, 78945, 64607, 57189, 67869, 58978, 72424, 91589, 102438, 81399, 91763, 36703, 80381, 55817, 98730, 93572, 54773, 71040, 30742, 50735, 73731, 53033]),
  (2891340, [40112, 68371, 80019, 16421, 70831, 79088, 85305, 45162, 73918, 62953, 78560, 98448, 109005, 91645, 85587, 88882, 75885, 47401, 102743, 76555, 83248, 102100, 56510, 89617, 68679, 29978, 62039, 65139, 78866, 77762, 47690, 81958, 58278, 85903, 52192, 84122, 74547, 41481, 124538, 49802]),
  (2754706, [67113, 83388, 81470, 95867, 27506, 121703, 62023, 69628, 65776, 30983, 87912, 79371, 75294, 80812, 60956, 72787, 68844, 63555, 20667, 91933, 51651, 48329, 57151, 55604, 67494, 96829, 83158, 74453, 75217, 31026, 87376, 55912, 99358, 101248, 36522, 73637, 42927, 56766, 81912, 70548])
]
private def row1 : MatrixRow := [
  (2864406, [82336, 71853, 73016, 75246, 84218, 80106, 73210, 80791, 67107, 64193, 51667, 60430, 75980, 71588, 72100, 80760, 74878, 84141, 57222, 65202, 67866, 60314, 85087, 68536, 91550, 48030, 78927, 54222, 64328, 86486, 74211, 64595, 80046, 67316, 67717, 81620, 64907, 62184, 73500, 76920]),
  (2827709, [73252, 64697, 42976, 96231, 70360, 33679, 113172, 94914, 76336, 62201, 81518, 91170, 86706, 53427, 74003, 94677, 50010, 70762, 92455, 69127, 91181, 50206, 62408, 58415, 61233, 76698, 61288, 77681, 78891, 80638, 72914, 85380, 24018, 66464, 47977, 63806, 5188, 84338, 70465, 116847]),
  (3012569, [87660, 92798, 78015, 58936, 53249, 70260, 72401, 70246, 64906, 106928, 49250, 47533, 71195, 69659, 105073, 101753, 107059, 83112, 81205, 74142, 48528, 84851, 59475, 39228, 91287, 105825, 64112, 89972, 98350, 52679, 49881, 33549, 58054, 77070, 99002, 44430, 85970, 79062, 106724, 99140]),
  (2890384, [70202, 88891, 87813, 55862, 54036, 76365, 84507, 66730, 73458, 98463, 29156, 63587, 61550, 72439, 95060, 79695, 90100, 85867, 72224, 61468, 45477, 100002, 81645, 43733, 92397, 122621, 49458, 93616, 73802, 61341, 69952, 21262, 41455, 51301, 66431, 49960, 85297, 82367, 103217, 87577]),
  (2965704, [86904, 98901, 16921, 54054, 55161, 62169, 94625, 108360, 68728, 65533, 74575, 66318, 33095, 76612, 46907, 75837, 50382, 81776, 52276, 110361, 73148, 94226, 79523, 93290, 62951, 56338, 38276, 109574, 90551, 85998, 81159, 66359, 77395, 90443, 76156, 103886, 115990, 75097, 57826, 58023]),
  (2452797, [53431, 65138, 34975, 77443, 50015, 53479, 68297, 68287, 90976, 69029, 43882, 95853, 36683, 45653, 57498, 58931, 60256, 57894, 74066, 62081, 62539, 43107, 61160, 80973, 60382, 84095, 61177, 16486, 72292, 83455, 84810, 64959, 72670, 48305, 77745, 23407, 94371, 15293, 76277, 45427]),
  (2574797, [69666, 93358, 45574, 82462, 80767, 31039, 44388, 33248, 25327, 86631, 45213, 40975, 79514, 130748, 75268, 76667, 59496, 45113, 83124, 91317, 36477, 64372, 70627, 76096, 36086, 58897, 67074, 50622, 56743, 50814, 54552, 75946, 78929, 66005, 83564, 79612, 52902, 85258, 51193, 59133]),
  (2739210, [56096, 74491, 80554, 86880, 34044, 107468, 70996, 60531, 70836, 32276, 86911, 86561, 62066, 72016, 69702, 52025, 76192, 82219, 25373, 73153, 40498, 59854, 45514, 67610, 66974, 91361, 82282, 90697, 82406, 29081, 89970, 74924, 106834, 95496, 49072, 80027, 29326, 45488, 78642, 72764]),
  (2926215, [56634, 76025, 82512, 51826, 77861, 76572, 62993, 27204, 72157, 49306, 86526, 105151, 75246, 82003, 79978, 96403, 85040, 48651, 100244, 71561, 99267, 109573, 66178, 78256, 79948, 39935, 40667, 59582, 83268, 83302, 42235, 86635, 75498, 82475, 55134, 91251, 67633, 51007, 117677, 52801]),
  (2773410, [34941, 54950, 47155, 59690, 88705, 91359, 41456, 40734, 93255, 77078, 73529, 87814, 83344, 56852, 19257, 68383, 105208, 76192, 79290, 65580, 70516, 35527, 72447, 52587, 93362, 81983, 78528, 85438, 58925, 68065, 67601, 65869, 37890, 89461, 68292, 93362, 99594, 90014, 33149, 86028]),
  (2735997, [56631, 78850, 66395, 64342, 81348, 90598, 79356, 74270, 47569, 53553, 89230, 46829, 39949, 48962, 94541, 17151, 77809, 71593, 100249, 51289, 78640, 100662, 71165, 66086, 54755, 53524, 101465, 46397, 48394, 78703, 56576, 58636, 88073, 98751, 49492, 28171, 80608, 109632, 53626, 82127]),
  (2890684, [70913, 46632, 65291, 77352, 63286, 62553, 55715, 86206, 90033, 30021, 70915, 45709, 88335, 58546, 80341, 76466, 81231, 68983, 91144, 74216, 78921, 77839, 99242, 71305, 82544, 86079, 88492, 113460, 41219, 49873, 70958, 115537, 92658, 14406, 86305, 62625, 74726, 93948, 77118, 29541]),
  (2739596, [47467, 59466, 56224, 46414, 86065, 86343, 19740, 36791, 92984, 56706, 91455, 87492, 98040, 48268, 28368, 86249, 101085, 70264, 76582, 71081, 65915, 42905, 77977, 67071, 82502, 79482, 82069, 75961, 63380, 68310, 63234, 43597, 38695, 87259, 67445, 88039, 104594, 82714, 13941, 97422]),
  (2892279, [35846, 77196, 89701, 38846, 86765, 82959, 62892, 54569, 73886, 60845, 85248, 102608, 82116, 88324, 72115, 93116, 67140, 46381, 91715, 62218, 86651, 113929, 73816, 85521, 90377, 35425, 49179, 62511, 63329, 57189, 55555, 96842, 43839, 89677, 63251, 82511, 66012, 39586, 132740, 49853])
]
private def row2 : MatrixRow := [
  (2883083, [74238, 83606, 70160, 76673, 84881, 72461, 64078, 77998, 61042, 69040, 60040, 69650, 78221, 75443, 88321, 71700, 73594, 92386, 66244, 72141, 67186, 52089, 76358, 63945, 82781, 38735, 90046, 63808, 80620, 65707, 73707, 67606, 65632, 73075, 77044, 67547, 77560, 70440, 73335, 73945]),
  (2685622, [73771, 79495, 54293, 89154, 48332, 47177, 101197, 83906, 64632, 70743, 61511, 78722, 81537, 49620, 95558, 83992, 54802, 54114, 76773, 38627, 111393, 39937, 89255, 83429, 80783, 84177, 48956, 82991, 68528, 63659, 71145, 71333, 2384, 71006, 36632, 55405, 20700, 84502, 54509, 76942]),
  (2989474, [73616, 98470, 94102, 64079, 67157, 74014, 66899, 77066, 73273, 98819, 44506, 58814, 53939, 93008, 74743, 109802, 112938, 96883, 83714, 57076, 54472, 114277, 57585, 58845, 79401, 116058, 54405, 89250, 89546, 60993, 68788, 33246, 56886, 42121, 67903, 44914, 76463, 75646, 84769, 90988]),
  (2946004, [118242, 67388, 112404, 90178, 49421, 59609, 68162, 57334, 84942, 107827, 88955, 71537, 56445, 68234, 36507, 46529, 70850, 64632, 66098, 57528, 75059, 53120, 76021, 91569, 33307, 61271, 122321, 101311, 43553, 107141, 57026, 85171, 51545, 72505, 79549, 73472, 90218, 35061, 103854, 90108]),
  (2953503, [90693, 83329, 26173, 66783, 60511, 60349, 79889, 104113, 77879, 63255, 68928, 68604, 32648, 71182, 45280, 79993, 50724, 86327, 52181, 117805, 76294, 98689, 89664, 103198, 45930, 48076, 40164, 99552, 96589, 72448, 75573, 67564, 74003, 98950, 64063, 98082, 108240, 91048, 58615, 60115]),
  (2558604, [60096, 58672, 41629, 72785, 61278, 60173, 65585, 64112, 87867, 77025, 38385, 99043, 31868, 45645, 73108, 52659, 77274, 56119, 73401, 73271, 57090, 42390, 71761, 95009, 79601, 84255, 46542, 13675, 69360, 77941, 102029, 76573, 79470, 57196, 86056, 24697, 86443, 22668, 71309, 44544]),
  (2996293, [75627, 75082, 67407, 77592, 65672, 42694, 54511, 82519, 75312, 13721, 82050, 73852, 97228, 51606, 73660, 74106, 69478, 87957, 82238, 81652, 92201, 77604, 90822, 64059, 80763, 110871, 95592, 90596, 44444, 73834, 53858, 100584, 105632, 27821, 110197, 75971, 81021, 93637, 88582, 34240]),
  (2834476, [52150, 82702, 66736, 100672, 19642, 124628, 81678, 62874, 61345, 44353, 92983, 80359, 71172, 86640, 54227, 63574, 71327, 72718, 35235, 100619, 58373, 57046, 55229, 43898, 80875, 97551, 85195, 75521, 87158, 47724, 87146, 72209, 93942, 104211, 72503, 76682, 31272, 49420, 74584, 58303]),
  (2819590, [36348, 90280, 94034, 22290, 74036, 73933, 77822, 35275, 71654, 53405, 98966, 89530, 88047, 74767, 74673, 90384, 80154, 39861, 92922, 76972, 74858, 104061, 69970, 84515, 84637, 27438, 58301, 59537, 77544, 78998, 44704, 87649, 55066, 78468, 48071, 71913, 68728, 48635, 115031, 46113]),
  (2727724, [40556, 47193, 54940, 59445, 90236, 78566, 44185, 30823, 87036, 51663, 73503, 66570, 84185, 52320, 31976, 84901, 97206, 64154, 89711, 60776, 58692, 43194, 71283, 72339, 99327, 75110, 70530, 95080, 48245, 76575, 72296, 32580, 59591, 90084, 79401, 108967, 95338, 75415, 24091, 89641]),
  (2703421, [64128, 61969, 48764, 82538, 69004, 96166, 78138, 72133, 52325, 52408, 93229, 55009, 38668, 52608, 97259, 23078, 76643, 88078, 96152, 31112, 80739, 114614, 54983, 63564, 53526, 54435, 73765, 44882, 22824, 76063, 50601, 65729, 93782, 94111, 56577, 47750, 76730, 98690, 55180, 95467]),
  (2817142, [57292, 69484, 66562, 78034, 76379, 115257, 100171, 74541, 42482, 60180, 79029, 44518, 42810, 50012, 97125, 34120, 75805, 76642, 101419, 58912, 86363, 113291, 64339, 60015, 47921, 63675, 85838, 36411, 14214, 90466, 61179, 66024, 99047, 106103, 59486, 38946, 78577, 109903, 45913, 88657]),
  (2764126, [64594, 57782, 64256, 40456, 119344, 75555, 55306, 31417, 106704, 72688, 60967, 72565, 81369, 56789, 25642, 55745, 96845, 80724, 97577, 53097, 62122, 29805, 50158, 63184, 86943, 93520, 71829, 85974, 74504, 66873, 67285, 54573, 63089, 113795, 63153, 100504, 72835, 86525, 21541, 66492])
]
private def row3 : MatrixRow := [
  (2908117, [75655, 77905, 76982, 79854, 85645, 82794, 66366, 80825, 58780, 67210, 53373, 71033, 68308, 90545, 83161, 87294, 65958, 91377, 69079, 59130, 73886, 71932, 78372, 70891, 80272, 55494, 84393, 65981, 71302, 80529, 77836, 63081, 75555, 65757, 71845, 80965, 68233, 60958, 54250, 65311]),
  (2724457, [89703, 53860, 49394, 100812, 75788, 38859, 113836, 99047, 50853, 65417, 66285, 81648, 83290, 48897, 60650, 91085, 78708, 49590, 72716, 56583, 95462, 55324, 67960, 82430, 97062, 82981, 53218, 70932, 68857, 78289, 48008, 82241, 37161, 74700, 34248, 48878, 10755, 61279, 52390, 95261]),
  (2614224, [60186, 26690, 100170, 68115, 70335, 26634, 41472, 76035, 48408, 94955, 92367, 49814, 85932, 73018, 71893, 42783, 53365, 79984, 35292, 76631, 102515, 77959, 54045, 18794, 56831, 49901, 37334, 69466, 76206, 68646, 123339, 55880, 63791, 65395, 69377, 75613, 73538, 72165, 68216, 61134]),
  (3010414, [137244, 76733, 95431, 81005, 55362, 67209, 73163, 52483, 83371, 116819, 89533, 66819, 63146, 50731, 56716, 48455, 84671, 60926, 59470, 63631, 75235, 68842, 79739, 97657, 48875, 50759, 115023, 93759, 40888, 97581, 76358, 82387, 63790, 81031, 93313, 82825, 66827, 37651, 92873, 82083]),
  (2912819, [82489, 93752, 36521, 55692, 61294, 61223, 94179, 96347, 89131, 62994, 82281, 73092, 26193, 74139, 42368, 92786, 48516, 84334, 49658, 101117, 73096, 82799, 69513, 96972, 39092, 55662, 35638, 111511, 98379, 91157, 72959, 80408, 73698, 80572, 57698, 82079, 109563, 91588, 48835, 53494]),
  (2846204, [52825, 63007, 45191, 72750, 65671, 115542, 89421, 87745, 51528, 67567, 91253, 64462, 53549, 71469, 85529, 11772, 84752, 84591, 98157, 65198, 85196, 93075, 63312, 48692, 61657, 51303, 78874, 46399, 36643, 93276, 57448, 73131, 75878, 94681, 72671, 41173, 77372, 119541, 64854, 89049]),
  (2804282, [78236, 60445, 58711, 50730, 66095, 54334, 62815, 78328, 75558, 23826, 100365, 57422, 96977, 49499, 87935, 62897, 77756, 87289, 82952, 82367, 71970, 78164, 93978, 68629, 68428, 93267, 114728, 90820, 62008, 57599, 51427, 90639, 81250, 3732, 91388, 54538, 71962, 74263, 67685, 23270]),
  (2788035, [70663, 77836, 84903, 99225, 22103, 118695, 77531, 67673, 59400, 30186, 75665, 69755, 68168, 86086, 63004, 65820, 78460, 48990, 46642, 82825, 55491, 52412, 60618, 51709, 70850, 86756, 75988, 84653, 89438, 23726, 95917, 75015, 95754, 97524, 35358, 83855, 54963, 64273, 81385, 58720]),
  (2899711, [32379, 81907, 86958, 44041, 86735, 68475, 57576, 51190, 76896, 57916, 85130, 106812, 90643, 80052, 77992, 84822, 76924, 58451, 91575, 59803, 79347, 113083, 53909, 92081, 88251, 28808, 52016, 69025, 68765, 58776, 59868, 95286, 63097, 89447, 51055, 82481, 66193, 40024, 131144, 60778]),
  (2802998, [52335, 69061, 61105, 64927, 89911, 59323, 51227, 20943, 94469, 59658, 79579, 76573, 77617, 52039, 30563, 67988, 93708, 76736, 102019, 62160, 61994, 33355, 69154, 50312, 111038, 88659, 68562, 88168, 59042, 91349, 62084, 48835, 71527, 98833, 67192, 116575, 90496, 77924, 30321, 75637]),
  (2852160, [87475, 60270, 74863, 53265, 81902, 56873, 54658, 98094, 84511, 12471, 77118, 70832, 83158, 57004, 71501, 74908, 68983, 89465, 74347, 83886, 80712, 69715, 72998, 59025, 74594, 95884, 97109, 91912, 37704, 54221, 51074, 107858, 83848, 15632, 112864, 46548, 68108, 97561, 90493, 28716]),
  (2802386, [68850, 75094, 51294, 82690, 68004, 105436, 68594, 76345, 61150, 56388, 98349, 30790, 55145, 58887, 101813, 11307, 67668, 62335, 106519, 41124, 83151, 116273, 62332, 70406, 67871, 55129, 72306, 40922, 38044, 87781, 54743, 65573, 91663, 92090, 53802, 48628, 83269, 111905, 56887, 101829])
]
private def row4 : MatrixRow := [
  (2907448, [75955, 78179, 67590, 73951, 97636, 77273, 75299, 75775, 76873, 60219, 59177, 67429, 75235, 75999, 85326, 74548, 70119, 97197, 64279, 73615, 70022, 59264, 87749, 61430, 71565, 46674, 74887, 66177, 75690, 78962, 78558, 65403, 77007, 64639, 66068, 80556, 68146, 60998, 72267, 79712]),
  (2638091, [69643, 102702, 34543, 90404, 79517, 48738, 45007, 20524, 41204, 112398, 58047, 48831, 75671, 113944, 82905, 84434, 55554, 36811, 76706, 88521, 43087, 59635, 73147, 81549, 40435, 62403, 63991, 56663, 45277, 50428, 69485, 81571, 89980, 47128, 87160, 75742, 39643, 87394, 52521, 64748]),
  (2598234, [53340, 35228, 96514, 66260, 69647, 28618, 49699, 75597, 64534, 98283, 79956, 53755, 88029, 55507, 80893, 41865, 47043, 65897, 26473, 61161, 101508, 76186, 40311, 22991, 59001, 51563, 41129, 81865, 86400, 78202, 113577, 63890, 66003, 68055, 68149, 72420, 73444, 78327, 66037, 50877]),
  (3018717, [133401, 78679, 105377, 91954, 58463, 62636, 72397, 51821, 75222, 100540, 92507, 61907, 68852, 66392, 44749, 50762, 75713, 68791, 63504, 66058, 65486, 67905, 65124, 90919, 55261, 61015, 113009, 98598, 42292, 105436, 69211, 80794, 58209, 77656, 94331, 75241, 93288, 32328, 97198, 85691]),
  (2697563, [46741, 73162, 57550, 33460, 69660, 74046, 36979, 26467, 95466, 70608, 93594, 61809, 78327, 43697, 39357, 75556, 86305, 78167, 95043, 58953, 59034, 36686, 83110, 67679, 97492, 77981, 93809, 78229, 73764, 74784, 67798, 51555, 41256, 92853, 62206, 99356, 75299, 79053, 15751, 74921]),
  (2790608, [62891, 58068, 60055, 77691, 63677, 110580, 88155, 71864, 48818, 48258, 73898, 31557, 53165, 61659, 90192, 39861, 82620, 52044, 115369, 48607, 83899, 98061, 52871, 68752, 61121, 36578, 86127, 56306, 44266, 81462, 87555, 61470, 89733, 86306, 63272, 42769, 90523, 120038, 52045, 88425]),
  (2834532, [73936, 43932, 59821, 67465, 70147, 49602, 51460, 84523, 74101, 34435, 88503, 69410, 97212, 50028, 80471, 61866, 82326, 93630, 75953, 54725, 63359, 86104, 101849, 72213, 65746, 101910, 89840, 95697, 51719, 47370, 57665, 112826, 90664, 25710, 83268, 60530, 75249, 78645, 73595, 37027]),
  (2863559, [71786, 84379, 82531, 98579, 28972, 94654, 83119, 51366, 61439, 28652, 90292, 84116, 61728, 87432, 68074, 57929, 77111, 64412, 43120, 85955, 62985, 56898, 48739, 41815, 72391, 101279, 94287, 72427, 99889, 41232, 85009, 73006, 108025, 93562, 44489, 99801, 52762, 62335, 81051, 65931]),
  (2916072, [38613, 64466, 72175, 50302, 77737, 101625, 71678, 36623, 60510, 70363, 94651, 105137, 87317, 81481, 64782, 77857, 75306, 62482, 92504, 80852, 87902, 107971, 67342, 77461, 88963, 33853, 55660, 63668, 87213, 72298, 50365, 93858, 43588, 74351, 63372, 84222, 66479, 58567, 131074, 41404]),
  (2855902, [62696, 95085, 87020, 95459, 22697, 110905, 69686, 80690, 64182, 32616, 86184, 79705, 81455, 80239, 65968, 52360, 71478, 70625, 37667, 85055, 43583, 60349, 53182, 65511, 78554, 98135, 78004, 69671, 92157, 34324, 97440, 67706, 102115, 105945, 66450, 87716, 35639, 48780, 70593, 68276]),
  (2935197, [73911, 42304, 53825, 43206, 64466, 47386, 72746, 91133, 85483, 35548, 84243, 69319, 108857, 68320, 94033, 63441, 81952, 80899, 75598, 67151, 84062, 75048, 96363, 70991, 81268, 107806, 109791, 104648, 52358, 57752, 53348, 108381, 104837, 19459, 95554, 54854, 80662, 79004, 67504, 27686])
]
private def row5 : MatrixRow := [
  (2845758, [70577, 69048, 84106, 72944, 78621, 94594, 74485, 82414, 71344, 61435, 47803, 77270, 68781, 73067, 79460, 84886, 64437, 68120, 75688, 56580, 58817, 63362, 72699, 57286, 62813, 48625, 67095, 68585, 68267, 86032, 83712, 76524, 79326, 61045, 74200, 74718, 77598, 69467, 62326, 77601]),
  (2798772, [82841, 54708, 65645, 87742, 95671, 35432, 103315, 98272, 46550, 56127, 92127, 114441, 87229, 46022, 82068, 73995, 70886, 60642, 81297, 57424, 74670, 64877, 70152, 83239, 58487, 81008, 51075, 80868, 84283, 47502, 49812, 93760, 33379, 66682, 67079, 60787, 33637, 54280, 32829, 117932]),
  (3077760, [84691, 95753, 87310, 66508, 68094, 71177, 81176, 63498, 82478, 99426, 59490, 46171, 59722, 70111, 95061, 115498, 107558, 78208, 82214, 75100, 54398, 108998, 51999, 32431, 81394, 125570, 62351, 76745, 108493, 61807, 62923, 42444, 65480, 68677, 91049, 42095, 86458, 73483, 89846, 101875]),
  (2676831, [47835, 41132, 42959, 57865, 55818, 46489, 86347, 67786, 112619, 79200, 39565, 97281, 67675, 80410, 81219, 49300, 79674, 48917, 56336, 66627, 64300, 56868, 81830, 104695, 70614, 94887, 72063, 19350, 81277, 90082, 74403, 72012, 87224, 62572, 72734, 26420, 89978, 37243, 66989, 46236]),
  (2531830, [70703, 82903, 46154, 76700, 77383, 56128, 22656, 38956, 26611, 87490, 59077, 60240, 81470, 115409, 65841, 97907, 57565, 34846, 51426, 91886, 41084, 46869, 64485, 78580, 32734, 66253, 70987, 56163, 41818, 48342, 40023, 64361, 79217, 57510, 65920, 65322, 70918, 100618, 64370, 74905]),
  (2655589, [45569, 47154, 115281, 72715, 76652, 43661, 61711, 82621, 69108, 113283, 83988, 54598, 94183, 53906, 75756, 39640, 48694, 63756, 24316, 78414, 103355, 88439, 67488, 33899, 62133, 57198, 29960, 61112, 52067, 62156, 104871, 49883, 63707, 67059, 62392, 78780, 75681, 80824, 60805, 48774]),
  (2969721, [145769, 72532, 105646, 61446, 86769, 75917, 68095, 54116, 91301, 101705, 69524, 67197, 65766, 55876, 48581, 46944, 74873, 58700, 73854, 59624, 84029, 47647, 70930, 93184, 41114, 70361, 107483, 97743, 51047, 87825, 69187, 70602, 62057, 93520, 90585, 69103, 63934, 58141, 99269, 57725]),
  (2968565, [96274, 90453, 30385, 57697, 61367, 69852, 74876, 110777, 83292, 64459, 71098, 63329, 48842, 75333, 43193, 69208, 54466, 78590, 55790, 107693, 67652, 98671, 66715, 102403, 65358, 55085, 45532, 90575, 97571, 77738, 81547, 75772, 77927, 95140, 74798, 90592, 91155, 93929, 50252, 63179]),
  (2973623, [47195, 76696, 71795, 47987, 85524, 88741, 65600, 37818, 53899, 56999, 88444, 92737, 104055, 75651, 73210, 103068, 78637, 58204, 100546, 65561, 98238, 119713, 64062, 95748, 87269, 30922, 47254, 58049, 91582, 64520, 62583, 89188, 61712, 88536, 53644, 80311, 69758, 52437, 137858, 47872]),
  (2773337, [25612, 67073, 65123, 62196, 85193, 70699, 62543, 21298, 110255, 76081, 78087, 58758, 91911, 43477, 30644, 74573, 96291, 86453, 100258, 65990, 51550, 34843, 74693, 67216, 104540, 74869, 72510, 89620, 56057, 80295, 67689, 48253, 51679, 86166, 76702, 106003, 83650, 79876, 17728, 76883])
]
private def row6 : MatrixRow := [
  (2935956, [79371, 77186, 84112, 80257, 91298, 87124, 74995, 75465, 71457, 62789, 59614, 71039, 77734, 72263, 83660, 83379, 60594, 81847, 62508, 62180, 69870, 56513, 78095, 63409, 72149, 58000, 74603, 49660, 83013, 86442, 68595, 77805, 80151, 66741, 71204, 83526, 83717, 71441, 66960, 75190]),
  (2929392, [62883, 55886, 52386, 96791, 80060, 74532, 113513, 107814, 50223, 81762, 83032, 101165, 88017, 74280, 58757, 71553, 60701, 54692, 82324, 98289, 93039, 53021, 59722, 69691, 87458, 90211, 67323, 70225, 68053, 76731, 60901, 100642, 14272, 56685, 72519, 65382, 35692, 75585, 52259, 111321]),
  (2885777, [91110, 83173, 33164, 56757, 71942, 71475, 76166, 100872, 85949, 53802, 85673, 64351, 34774, 79480, 38575, 95425, 49826, 75274, 44211, 107148, 79492, 84495, 72027, 98595, 46614, 54718, 42472, 103441, 89357, 65462, 67620, 56926, 73287, 87253, 65034, 75932, 114978, 89819, 56104, 63004]),
  (2604304, [53509, 66366, 65534, 79490, 60443, 66029, 59532, 71691, 109339, 78314, 43589, 92222, 38652, 50650, 76149, 49740, 63183, 52038, 80694, 85371, 58421, 60763, 84480, 98733, 70393, 86763, 50207, 5354, 55037, 67710, 85980, 67412, 66506, 66922, 78522, 29264, 82853, 33803, 64326, 48320]),
  (2563976, [86164, 89045, 52873, 53931, 89887, 43907, 42249, 40659, 31662, 91654, 41694, 61055, 80168, 118939, 66086, 74927, 54573, 44873, 79832, 81335, 40052, 50538, 39341, 76951, 38245, 69843, 70017, 62185, 56097, 51664, 44413, 73732, 92680, 57162, 83255, 76524, 49560, 95146, 56351, 54707]),
  (2685305, [57971, 40879, 108183, 79684, 61492, 54272, 46436, 80381, 71518, 88719, 93821, 41049, 106410, 73064, 71867, 46374, 50192, 61035, 38491, 69738, 86450, 88851, 48173, 41481, 63630, 58301, 29351, 67169, 77771, 86632, 117010, 53576, 58758, 75623, 79356, 56837, 69483, 81511, 50732, 53034]),
  (3011544, [108843, 67071, 104069, 59128, 49764, 62844, 87508, 58699, 82694, 107327, 75738, 69015, 85062, 86049, 50589, 44767, 79022, 66666, 68881, 54126, 78125, 64656, 87889, 102286, 31523, 70186, 118678, 97802, 44695, 105510, 64057, 85915, 67148, 84320, 72643, 70153, 85667, 36380, 92588, 83461]),
  (2838511, [54344, 85491, 92913, 102672, 32159, 109643, 94864, 68290, 68547, 49885, 95726, 84882, 66992, 88486, 60946, 60899, 81321, 78702, 36250, 72489, 43826, 41173, 55914, 62892, 71097, 99550, 81558, 80755, 81657, 19897, 91703, 67568, 113658, 93514, 38400, 83051, 32071, 60018, 85935, 48773]),
  (2841998, [36743, 65562, 85994, 20360, 70252, 72755, 64563, 41732, 66083, 49954, 97987, 96063, 68549, 84530, 68348, 97176, 75824, 55184, 89581, 61735, 79177, 96089, 49293, 93886, 94349, 22779, 53465, 54535, 90458, 73467, 59962, 92731, 49110, 79676, 64572, 81290, 61268, 66289, 143339, 67288])
]
private def row7 : MatrixRow := [
  (2854051, [73734, 71710, 78836, 71770, 93118, 88579, 73186, 83671, 69074, 64508, 53241, 71512, 75452, 79703, 81553, 70768, 61283, 92905, 59348, 55782, 67930, 59686, 79752, 64474, 62950, 57932, 80249, 54987, 83376, 73523, 61276, 72761, 66446, 63634, 66851, 77044, 82249, 65798, 72168, 71232]),
  (2969410, [120995, 72634, 112669, 94452, 60712, 71098, 66067, 72321, 93267, 116201, 74089, 61446, 63246, 56592, 51103, 57261, 71506, 51415, 70622, 68672, 72187, 70247, 81799, 92521, 49468, 52006, 110068, 82028, 20185, 76642, 64099, 77826, 57160, 99855, 84763, 80661, 77842, 41948, 95664, 76073]),
  (2897547, [99228, 94827, 40548, 29591, 89271, 67709, 88987, 100068, 91459, 65496, 66868, 82917, 23442, 72149, 40167, 76958, 42999, 79557, 56586, 95088, 79839, 81329, 53489, 88624, 56763, 63702, 48003, 106824, 81510, 67089, 73792, 75389, 85956, 92636, 79017, 79111, 86707, 100384, 50533, 42935]),
  (2628310, [63081, 57400, 48890, 76121, 49060, 63673, 52849, 75857, 98449, 66027, 43318, 88676, 59624, 48411, 59769, 50783, 64887, 46310, 63127, 72571, 47575, 54857, 76802, 107999, 84918, 81999, 54536, 4623, 89115, 88473, 98835, 63884, 84616, 67014, 93215, 19199, 80385, 46456, 70856, 64070]),
  (2641710, [70690, 84892, 42533, 52768, 68212, 40279, 60537, 41843, 31388, 103791, 50318, 61053, 93871, 130110, 83732, 67634, 63622, 42778, 77641, 77427, 31269, 67787, 67297, 86766, 39023, 75746, 74150, 55455, 54306, 57460, 55829, 86378, 87459, 52589, 71096, 86937, 57719, 78693, 49409, 61223]),
  (2588926, [61556, 27269, 103151, 60251, 64998, 46498, 31427, 75292, 67637, 84444, 96549, 60933, 91770, 64432, 73802, 71430, 63177, 59790, 24368, 89359, 106903, 75320, 55943, 29866, 40338, 59486, 44918, 60094, 69221, 71336, 101500, 35322, 60797, 58829, 52660, 72435, 82561, 78538, 54851, 59875]),
  (2907583, [62707, 58161, 73769, 70823, 60519, 39718, 53555, 90756, 82495, 21735, 92701, 41807, 89860, 52357, 77009, 72351, 69264, 85802, 75222, 70022, 72618, 73237, 114064, 69463, 95810, 106662, 91507, 85188, 45704, 56807, 53580, 112905, 91263, 18031, 102032, 75892, 75843, 99279, 87918, 39147]),
  (2770744, [46985, 73522, 86170, 92284, 27607, 116278, 83208, 50761, 58434, 40851, 85416, 69870, 47415, 84427, 78195, 66127, 57204, 70509, 26835, 83338, 58925, 59278, 60235, 62453, 81579, 105184, 99435, 88028, 90076, 35261, 81156, 66444, 97957, 101275, 52499, 87108, 30918, 40120, 68338, 59039])
]
private def row8 : MatrixRow := [
  (2925260, [77190, 81388, 80168, 70777, 91213, 87614, 69856, 85637, 72414, 64757, 72041, 63074, 73676, 83804, 85120, 83147, 69318, 75202, 67399, 58114, 70759, 53124, 87750, 65104, 80402, 57622, 62796, 54785, 74912, 79043, 74015, 72472, 82859, 64485, 75153, 80617, 74180, 57830, 65423, 80020]),
  (2857160, [73380, 55641, 73236, 101171, 77474, 50374, 122118, 107431, 53021, 79110, 79327, 107104, 93070, 50746, 63308, 81510, 44480, 45846, 97757, 66323, 81213, 52089, 71571, 87565, 80363, 89788, 56033, 70916, 75232, 55831, 41825, 72481, 41344, 59697, 45584, 77315, 34909, 84661, 54943, 101373]),
  (2950860, [67101, 79217, 94652, 38313, 58556, 63653, 79096, 75795, 73485, 101124, 50946, 50008, 40514, 72525, 82950, 102370, 101024, 89278, 71117, 62800, 48618, 102404, 60770, 49100, 92587, 119468, 62299, 79848, 91176, 56948, 60151, 39156, 61210, 59863, 89586, 55220, 73396, 83204, 102346, 108986]),
  (2986423, [65470, 75919, 97756, 56246, 64406, 82935, 69011, 67405, 73320, 104287, 35682, 40197, 53866, 71753, 84059, 99355, 83433, 91115, 81791, 80211, 58334, 113039, 70085, 52111, 90243, 131581, 56930, 90437, 91459, 67685, 57562, 42392, 64236, 65630, 80584, 43038, 72357, 64439, 89824, 106240]),
  (2839125, [78599, 54917, 79936, 87707, 83100, 45979, 110556, 99178, 47028, 66240, 76257, 100751, 86415, 49368, 71618, 95629, 44873, 49783, 89119, 62529, 96703, 49292, 67444, 96765, 78238, 89797, 64571, 81030, 77189, 56287, 51909, 76298, 45597, 76922, 47124, 49551, 27178, 80173, 43187, 104288]),
  (2534603, [61789, 61497, 43313, 77937, 56826, 55887, 82990, 53765, 94483, 59549, 28730, 96026, 34043, 55878, 83033, 40587, 76107, 51950, 66761, 66491, 67146, 34102, 78619, 103355, 71682, 98878, 45215, 5582, 72038, 76599, 103572, 60157, 50868, 51210, 77498, 27704, 99044, 40227, 83489, 39976]),
  (2615769, [72912, 99519, 44129, 77775, 82204, 45000, 37295, 36944, 11237, 101359, 48420, 54212, 81908, 141910, 73230, 82938, 53852, 58407, 77580, 79081, 28603, 72339, 55488, 88135, 42664, 71742, 78904, 53534, 46632, 51425, 65588, 81482, 70505, 53543, 83939, 75236, 48023, 89165, 45350, 53560])
]
private def row9 : MatrixRow := [
  (2890407, [68885, 78993, 84465, 64003, 84178, 84153, 70286, 83862, 70419, 65898, 64986, 62755, 68353, 74020, 75987, 80743, 66410, 86988, 57838, 56840, 71617, 52432, 90087, 70804, 77249, 55547, 75102, 47347, 80757, 75010, 68105, 73933, 75794, 65427, 82548, 84490, 67194, 75229, 71938, 79735]),
  (2878881, [73499, 51529, 81975, 98899, 81457, 45484, 106744, 103259, 47204, 58478, 76313, 86568, 86849, 60480, 81899, 85405, 50168, 58239, 94728, 90220, 98229, 49941, 56851, 99962, 85681, 88439, 66085, 73411, 77090, 69599, 51434, 74606, 26600, 68471, 51421, 63463, 30954, 71945, 45546, 109756]),
  (3042511, [81323, 70419, 78504, 37962, 57688, 84191, 64453, 79465, 82084, 115841, 47707, 68206, 56948, 84717, 97778, 97717, 96838, 88797, 82100, 67420, 56972, 102547, 67890, 56902, 96549, 121556, 65664, 93634, 83768, 58891, 69606, 31180, 73832, 55816, 75317, 43839, 69276, 78011, 91923, 109180]),
  (3046629, [80531, 75338, 80170, 56875, 77288, 76726, 66565, 75721, 76714, 101704, 46316, 56248, 64247, 67481, 89761, 97696, 82593, 80528, 78230, 75373, 57963, 118106, 58521, 44745, 96587, 124850, 72690, 79726, 94167, 39950, 67053, 35900, 69074, 63992, 85871, 54812, 91116, 70331, 102560, 112510]),
  (2975248, [81316, 110666, 44238, 55544, 75368, 61037, 90683, 114604, 81683, 71605, 71363, 63402, 30113, 81895, 35734, 89158, 53371, 94521, 44542, 95103, 73365, 100007, 71100, 107112, 53746, 65516, 35799, 113306, 92730, 85134, 72023, 86008, 72963, 91075, 53286, 78328, 108350, 86449, 38614, 44391]),
  (2488322, [70001, 51047, 35641, 79987, 59312, 44603, 77170, 69961, 89104, 63321, 30264, 72417, 39664, 48497, 57504, 58041, 75942, 56357, 66585, 67697, 55473, 42155, 72479, 96955, 95484, 87130, 50401, 0, 70287, 83367, 95259, 67366, 72352, 62503, 60899, 16524, 89681, 26228, 84929, 45735])
]
private def row10 : MatrixRow := [
  (2886081, [79452, 70202, 81165, 63775, 85501, 91288, 77390, 77995, 68091, 72880, 66633, 75268, 67697, 78856, 77806, 87512, 61872, 91180, 69443, 60215, 71541, 56755, 87945, 58685, 73513, 50793, 75104, 53898, 75916, 70909, 73480, 75969, 80868, 61344, 74973, 74625, 71137, 61253, 58251, 74901]),
  (2769688, [71911, 53836, 65200, 96177, 73195, 42140, 109707, 103591, 66076, 60630, 86013, 81082, 91415, 51242, 66052, 100622, 39776, 43167, 86523, 70408, 87628, 48108, 55076, 81701, 72752, 79699, 67886, 71783, 80296, 63546, 40964, 75712, 41284, 65459, 51222, 56534, 23863, 76943, 52957, 117512]),
  (3077607, [63104, 91166, 93311, 64931, 55280, 79120, 84050, 72803, 85579, 117810, 56410, 61810, 67122, 73136, 87306, 96500, 96442, 95150, 89172, 73748, 50671, 98489, 55479, 58157, 88904, 116076, 59796, 90397, 88896, 50472, 63088, 27785, 77711, 46837, 86300, 50788, 84019, 77050, 97606, 105136]),
  (3027367, [143628, 68782, 104303, 88461, 59456, 71537, 71994, 65051, 76257, 108941, 70960, 56493, 65182, 61818, 35515, 59319, 93028, 59608, 58904, 57686, 81091, 72242, 74942, 100797, 48434, 62700, 115449, 95920, 34202, 103845, 75541, 83001, 56477, 91669, 92726, 76826, 74170, 30812, 96091, 83509]),
  (2993906, [88828, 96380, 13301, 56956, 85945, 55024, 95680, 101251, 95494, 63931, 82931, 59528, 38174, 76341, 60454, 77197, 50425, 97863, 56472, 128253, 65468, 91494, 85770, 95041, 46010, 52124, 36998, 108052, 87612, 67824, 84137, 71841, 75688, 93296, 54208, 85741, 103771, 75455, 64178, 68770])
]
private def row11 : MatrixRow := [
  (2935286, [71290, 75888, 86132, 77902, 88874, 85806, 79321, 76813, 80993, 76668, 60236, 62729, 75926, 74692, 84724, 77229, 71895, 89385, 69570, 69018, 70087, 53586, 84778, 66434, 77107, 48492, 72668, 53575, 79376, 66889, 73953, 79259, 79591, 59183, 70967, 82730, 72485, 69731, 62686, 76618]),
  (2830093, [75481, 45289, 78284, 91838, 73331, 46829, 115266, 96772, 49442, 65573, 76646, 91735, 82696, 55355, 72308, 89991, 41859, 55873, 84339, 56643, 91255, 45464, 56135, 102765, 80939, 93884, 64403, 69733, 82824, 60415, 48762, 76054, 24129, 70788, 58419, 74284, 31317, 97628, 56997, 98348]),
  (2657702, [56172, 36475, 98560, 60288, 71400, 32258, 50751, 71654, 65056, 94004, 109124, 59529, 91235, 72022, 75951, 61320, 46296, 77183, 41697, 68679, 99172, 78495, 70078, 12120, 43512, 53008, 34304, 74259, 75881, 88126, 137203, 42375, 61356, 63640, 68332, 58201, 55412, 82478, 65915, 54181]),
  (2996277, [134821, 75788, 106810, 88903, 47113, 61860, 76138, 60387, 78061, 117822, 89740, 56462, 71689, 63228, 54347, 53146, 85503, 62294, 63828, 55888, 71103, 43867, 71681, 86789, 49208, 52740, 116749, 98526, 46230, 93558, 53869, 81494, 50312, 99593, 99438, 68461, 90171, 36694, 105857, 76109])
]
private def row12 : MatrixRow := [
  (2904463, [73845, 76844, 84985, 66264, 89581, 89595, 72093, 79117, 74171, 70214, 72957, 57643, 71517, 78513, 86502, 75965, 65454, 87274, 62308, 70485, 67552, 55111, 90618, 73203, 81355, 59557, 67922, 49178, 74236, 73500, 69743, 79499, 73129, 61127, 70828, 80276, 72183, 60247, 59838, 80034]),
  (2594917, [68283, 102853, 32348, 83156, 83674, 35967, 37708, 34997, 19922, 103799, 49440, 54504, 86404, 129928, 84285, 80376, 62859, 45787, 66752, 77352, 19297, 43225, 61785, 76135, 47024, 53134, 73590, 61006, 53891, 45997, 52463, 78973, 74530, 71303, 95318, 62717, 50094, 99827, 66264, 67950]),
  (2581952, [55948, 49371, 113434, 54064, 65068, 32446, 52528, 79661, 54176, 94159, 86301, 55628, 92688, 70358, 86691, 37804, 54317, 64880, 29929, 66121, 109706, 72809, 66657, 12436, 49855, 61383, 20627, 74588, 63649, 80597, 126813, 45231, 46326, 64721, 61268, 71837, 68634, 81030, 62389, 45824])
]
private def row13 : MatrixRow := [
  (2730311, [65808, 65899, 62036, 77861, 68164, 75780, 69539, 73660, 81812, 79714, 46505, 72235, 73005, 51143, 66459, 77059, 54329, 74313, 58941, 48313, 70323, 73219, 61796, 55376, 65581, 57079, 75693, 64947, 83527, 71807, 53202, 71219, 85296, 59841, 71848, 83624, 69751, 67324, 71078, 75205]),
  (2901759, [74583, 38350, 89687, 89458, 90842, 64362, 68274, 92373, 41037, 80813, 70591, 116241, 44883, 59257, 85606, 49084, 75723, 40114, 99958, 100534, 72278, 56981, 82426, 96191, 75995, 69748, 64870, 94447, 97384, 77536, 58255, 59358, 73378, 36175, 59833, 88879, 36324, 73286, 55338, 101307])
]
private def row14 : MatrixRow := [
  (2741159, [68599, 70558, 60844, 73980, 65977, 80705, 67606, 78085, 78527, 76255, 49665, 78065, 77933, 61835, 64712, 77949, 48658, 78295, 65141, 50991, 70140, 75617, 63672, 52998, 58922, 53560, 80803, 67707, 88517, 77082, 55341, 66483, 74854, 55373, 69037, 78714, 72735, 64487, 67857, 72880])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70518 (40 * (70518 * 70518)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70518 (40 * (70518 * 70518)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 70518 (40 * (70518 * 70518)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x001fcff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x001fcff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x001fcff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x001fcff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x001fcff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x001fcff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 70518 40 certificate certificateShape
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

end Mask01FCFF

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask01AFFF.bound ψ hψ hmask
  · exact PuritySupport15.Mask01FCFF.bound ψ hψ hmask
