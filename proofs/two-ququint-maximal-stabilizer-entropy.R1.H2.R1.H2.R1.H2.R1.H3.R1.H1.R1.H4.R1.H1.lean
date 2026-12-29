import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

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

namespace Mask11E3FF

private def points : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 2, 3, 4, 8, 9, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (8, 10), (9, 11), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [2960, 702, -81], [-6370, -1901, -2330], [8340, 2678, -2428], [2084, -6626, 6326, 3444],
  [5782, 6260, 5453, -840], [-216, 1156], [-943, -8259], [-5604, 7053],
  [], [], [4653, 2613, -2099], [2381, -7982, 7606, 4032],
  [7526, 8195, 7109, -954], [9652, 2198, 597], [-1429, -12961], [11385, 2173, 1232],
  [], [], [], [],
  [3345, 3761, 3411, -868], [12182, 2746, 628], [-12467, -3815, -4348], [11979, 2382, 1310],
  [1813, -4072], [], [], [],
  [], [], [-7087, -1987, -2441], [11795, 3853, -3488],
  [-244, 389], [-1935, 1413], [], [-5569, 17648],
  [], [], [], [],
  [1288, -4950, 5170, 2106], [-997, 606], [-684, 2915], [],
  [-3940, 6129], [], [], [],
  [], [], [], [],
  [-5739, 17919], [3165, -11997, 11572, 5559], [], [],
  [], [], [], [],
  [], [-3897, 5948], [7412, 7728, 6485, -399], [],
  [], [], [], [],
  [], [], [4730, 942, 604], [],
  [], [], [], [],
  [], [], [], [],
  [1846, -3561]]
private def B2 : List (List Int) := [
  [], [], [], [7078, -15145, 20628, -6423, 1830],
  [-11516, -5980, -482, -20718, -2873, 14527], [], [], [],
  [2070, -1775, -16307, 21284], [-12985, -2778, -2063, -20891, -3833, 10941], [], [],
  [], [6582, -14626, 20094, -6531, 2638], [], [],
  [28002, -5017], [-10355, 10736, -23823], [8089, -15676, 20736, -5436, 2589], [-12493, -2142, -721, -21879, -5017, 9426],
  [], [], [], [],
  [], [27077, -4800], [20640, -16365, -9579], [],
  [6346, -14553, 20736, -6964, 4144], [-10964, -4572, -525, -20162, -3480, 12009], [], [],
  [], [], [14524, -5265], [-16447, 17085, -5743],
  [], [], [5757, -14076, 20288, -7404, 3715], [-13296, 267, -2257, -22445, -6139, 6146],
  [], [], [], [-18058, -15496],
  [2954, -11862, -24078], [-17330, 17778, -5804], [17837, -13986, -7750], [-9258, 9858, -21546],
  [1930, -2593, -18689, 22839], [2314, -11005, -21913], [], [],
  [], [19949, -7901], [2741, -11808, -23916], [-16799, 17517, -5855],
  [19286, -15087, -8219], [-10693, 11461, -24825], [1939, -2180, -17150, 21684], [-11454, -9659, 874, -21936, -1684, 19795],
  [], [], [-21939, -18715], [],
  [], [], [], [],
  [26512, -4678], [25760, -4391], [], [],
  [], [], [], [],
  [], [], [], [2113, -2464, -19246, 24095],
  []]
private def w2 : List Nat := [44535, 79946, 76996, 77511, 73988, 87426, 80597, 115940, 83681, 0, 43354, 75128, 73849, 79549, 82805, 82039, 79535, 80498, 0, 0, 43112, 76971, 74979, 80098, 85648, 82189, 80720, 0, 0, 0, 41992, 73631, 75920, 76612, 108066, 73107, 0, 0, 0, 0, 42131, 89598, 80909, 91689, 80886, 0, 0, 0, 0, 0, 45000, 64943, 66059, 81041, 0, 0, 0, 0, 0, 0, 45000, 83328, 70574, 0, 0, 0, 0, 0, 0, 0, 43817, 71924, 0, 0, 0, 0, 0, 0, 0, 0, 44194]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 6 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 2, 3, 4, 7, 8, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 6), (1, 7), (2, 8), (3, 9), (4, 5), (7, 10), (8, 11), (11, 12), (14, 1)]
private def A3 : List (List Int) := [
  [-1964, 1367, 1383], [-3456, -12822, -6423], [4190, 5114, -2929, -953], [7170, -4663, -2892, -4269],
  [-5726, 4680, -2623], [-991, 3717], [-2143, 1552], [417, -653],
  [], [], [2565, 4705, -1993, -1003], [4796, -5142, -3371, -354],
  [-6898, 5857, -2779], [-5463, 4996, 4306], [-7041, 5136], [-20015, 2179, 4731],
  [-154, 2500], [], [], [],
  [-1862, 1910, -481], [-7085, 5675, 5263], [-911, -5153, -2405], [-10455, 976, 2122],
  [-12752, -2824], [-7112, 2028], [], [],
  [], [], [-3053, -2601, -2971], [5837, 7671, -4261, -1335],
  [-9856, -2124], [-4807, -1934], [], [-1149, -835],
  [], [], [], [],
  [3019, -2955, -1951, -575], [-4731, -1731], [-500, 2481], [],
  [], [], [], [],
  [], [], [-1045, 1139], [-384, 7424],
  [], [12781, 16074, -9122, -2836], [], [],
  [], [], [], [],
  [-2250, 905], [], [7084, -5392, -3448, -3097], [],
  [], [], [], [],
  [], [], [-456, -192], [-24273, 2541, 5506],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [10414, 7145, 4129, -5754, -23297],
  [-10221, -102, -10683, -1233, -601, 23473], [], [], [],
  [-16751, -7767, -20526], [-11232, -225, -9340, -1522, -915, 23834], [], [],
  [], [10722, 7306, 3985, -5485, -23330], [], [],
  [], [23392, -3469, 3930, -13691], [11362, 7309, 3663, -5974, -23652], [-12367, -1396, -3913, -3080, -1292, 24199],
  [], [], [], [],
  [], [], [16400, -6752, -23893, 3723], [],
  [8458, 6658, 4841, -6169, -23432], [-12754, -907, -5637, -2240, -1439, 24167], [], [],
  [], [], [], [24628, 19, 11638],
  [], [], [9709, 7018, 4426, -6368, -23815], [-12989, -779, -6325, -1180, -1223, 23596],
  [], [], [], [],
  [-5890, 21199, 11764], [14364, -6006, -20810, 3364], [19955, -6433, 5614, -11642], [-14248, -6585, -17498],
  [-6895, 20923, 11306], [24668, 139, 11577], [], [],
  [], [7134, 19962], [24872, 137, 11477], [15293, -6686, -21945, 3827],
  [23078, 2406, -381, -11761], [-16521, -7551, -20431], [-9389, 25507, 13443], [-12117, 589, -13084, 153, -807, 24709],
  [], [], [-9971, -13274], [],
  [-8686, -11605], [6575, 18453], [31036, 137], [],
  [16739, -7008, -24293, 3898], [26648, -1828, 2862, -14680], [], [],
  [], [], [], [],
  [], [], [], [25753, 271],
  []]
private def w3 : List Nat := [44617, 69886, 77787, 77390, 78346, 84921, 82130, 119969, 81888, 0, 43313, 78603, 79196, 78402, 85869, 59871, 109179, 81894, 0, 0, 44632, 75173, 79800, 86632, 77627, 98077, 75035, 0, 0, 0, 43753, 75905, 84259, 81287, 71837, 82799, 0, 0, 0, 0, 43900, 81602, 73705, 120000, 88875, 0, 0, 0, 0, 0, 44880, 70757, 73267, 71880, 0, 0, 0, 0, 0, 0, 44705, 73142, 101179, 0, 0, 0, 0, 0, 0, 0, 44987, 55536, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 2, 3, 4, 6, 7, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 9), (3, 5), (4, 6), (6, 10), (7, 11), (10, 12), (11, 13), (14, 2)]
private def A4 : List (List Int) := [
  [1647, -409, 158], [-5486, 756, -150, 2063], [-1456, -5757, -227, -3753], [503, -5614, 2588],
  [237, 2131, -2546], [-391, -967], [4158, -364], [19048, 8367, 11570],
  [16322, -10988, -2630], [], [], [-404, -2350, -553, -1628],
  [609, -9216, 4456], [-109, 1452, -1399], [1709, -3563, -1003], [6980, -455],
  [4258, 3630, 3349], [6848, -4691, -998], [1651, 571], [-2021, -1609],
  [], [], [9, 3361, -3738], [4966, -5693, -607],
  [-8176, 171, -153, 3140], [7266, 6273, 5962], [2502, -483, -11027], [651, 98],
  [-895, -147], [136, 1013], [], [],
  [], [-2885, -565, 372, 1028], [-1906, -6121, 471, -3910], [2031, -294, -8944],
  [515, 2738], [1146, 94], [-9190, 2543, -1501], [-1753, -673],
  [], [], [], [],
  [-511, -662, 2], [-19, 461], [-813, -1931], [-22341, 5508, -3589],
  [17656, 7741, 10684], [], [], [],
  [], [], [], [-6275, 1878, -1161],
  [7579, 3475, 4638], [], [710, 1024, -98], [-9562, 562, -348, 3640],
  [], [], [], [],
  [], [], [6291, -4450, -469], [351, 223, 316],
  [], [-2720, -8385, 498, -5591], [], [],
  [], [], [], [],
  [], [-1184, -1021], [446, 1273], [6202, 5444, 5312],
  [], [], [], [],
  [], [], [], [],
  [-622, -215], [2283, -566, -10066], [], [],
  [], [], [], [],
  [], [], [], [1184, 2605, -226]]
private def B4 : List (List Int) := [
  [], [], [], [4594, 19924, -18600, 480, 6103],
  [-24365, -4399, -1343, 2886, -923, 13435, -1145], [], [], [],
  [], [25551, -11262, -1979], [-24478, -3107, 622, 2233, 492, 13332, -1331], [],
  [], [], [3392, 21194, -17160, 1140, 6288], [],
  [], [], [], [16261, 9484, -22165, 1821],
  [4470, 19624, -18273, 724, 6198], [-24468, -64, 4216, 3134, 5427, 12486, -1307], [], [],
  [], [], [], [],
  [], [11278, -6176, -10811, 21262, -16668], [], [4368, 19775, -17904, 1631, 5680],
  [-23749, -87, 3454, 2689, 4286, 12802, -2062], [], [], [],
  [], [], [], [-25391, -6895, -11312, -2620],
  [], [], [3777, 21067, -17195, 1124, 6129], [-24817, -4724, 2165, 2621, 2172, 12604, 790],
  [], [], [], [],
  [], [5149, -23920, -12338], [14191, 8581, -20272, 2358], [25226, -11131, -1975],
  [4865, -20987, -10269], [-24044, -5953, -9896, -2143], [9596, -5974, -9164, 17854, -13961], [],
  [], [], [], [9429, 7425, 22991, 6301],
  [9144, -5225, -9694, 16988, -15089], [13961, 8500, -20633, 2969], [22072, -9506, -1514], [5597, -24025, -11679],
  [-24296, -5919, -9761, -2172], [-26843, -3335, 712, 2654, 874, 14848, -1731], [], [],
  [], [16283, -16026, -3896, -13837], [-19502, 396], [16169, -16063, -3728, -13762],
  [9637, 7402, 23517, 6482], [-8417, 20777], [11215, -2384], [8551, -5463, -8119, 15899, -12344],
  [15415, 9210, -21161, 1840], [], [], [],
  [11315, -2504], [-25874, 421], [15126, -16381, -3153, -14040], [9494, 7854, 22945, 6111],
  [-6809, 18448], [-24281, -6572, -10830, -2650], [8514, -4446, -8293, 16045, -12801], [-28659, -6485, -1164, 2680, -1702, 15238, -32],
  [], [], [], [],
  [], [], [], [],
  [], [17433, -17961, -3809, -15361], [10636, 9384, 25454, 6555], []]
private def w4 : List Nat := [44853, 78552, 78631, 78000, 79154, 85368, 83070, 72640, 93580, 80819, 0, 44566, 74073, 81514, 79367, 79345, 82788, 80366, 86365, 77217, 0, 0, 43735, 78641, 76530, 85135, 84603, 82841, 84748, 69341, 0, 0, 0, 44506, 76470, 79985, 82365, 94806, 79556, 78469, 0, 0, 0, 0, 44964, 83718, 83514, 86308, 76374, 82454, 0, 0, 0, 0, 0, 42785, 67275, 91298, 82067, 79124, 0, 0, 0, 0, 0, 0, 42019, 81303, 90883, 78107, 0, 0, 0, 0, 0, 0, 0, 44877, 64557, 71333, 0, 0, 0, 0, 0, 0, 0, 0, 44977, 70053, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44586]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 7 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 2, 3, 4, 5, 6, 13, 20]
private def I5 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 5), (3, 6), (4, 7), (5, 10), (6, 11), (10, 13), (14, 3)]
private def A5 : List (List Int) := [
  [-425, -4578, -666, -367], [-2889, 5731, -7687, 3175], [663, 2861, -3997], [-316, -2749, -3037],
  [4957, 1549, 3920], [-109, 704], [-508, -299], [],
  [], [], [280, 1156, -1884], [-601, -5133, -5842],
  [5288, 1764, 4239], [70, -4676, 11, 100], [-636, -17], [-1867, 1133],
  [], [-2243, -7043], [], [],
  [1766, 25, 887], [-751, -7316, -1059, -680], [-1706, 2204, -3607, 2097], [-3397, 2016],
  [2627, -5020, -4596], [-261, -2075], [], [],
  [], [], [-1039, 2063, -2865, 1129], [1259, 5430, -7792],
  [6268, -13438, -11967], [-591, 376], [2539, 3626], [],
  [], [], [], [],
  [-163, -1518, -1609], [-297, 204], [-108, 1889], [-85, 403],
  [], [], [], [],
  [], [], [-264, -974], [3588, 5184],
  [], [-584, -10761, -947, -493], [], [],
  [], [], [], [],
  [23, -193], [], [-4678, 9805, -13294, 5236], [],
  [], [], [], [],
  [], [], [-1373, -4122], [7320, -14952, -13505],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [-23283, -12692, -545, 6049, -3457],
  [8913, -4199, -12131, 7335, -17386, -13739], [], [], [],
  [3732, -21337, -15432], [9553, -4778, -16493, 5220, -15079, -12587], [], [],
  [], [-23499, -11264, -216, 8986, -4472], [], [],
  [], [-13574, -18508, -10760], [-23538, -12825, -1246, 6869, -3527], [8549, -4277, -16050, 5696, -14802, -13445],
  [], [], [], [],
  [], [], [-9983, 8448, 9379, -22596], [],
  [-23257, -11617, -1355, 9159, -4188], [8554, -3135, -16444, 8169, -13655, -13963], [], [],
  [], [], [], [-19546, 3011, -15272, 14662],
  [], [], [-23763, -13443, 70, 6444, -3349], [9655, -5589, -13609, 4642, -17666, -12743],
  [], [], [], [],
  [-14809, -7557, -23263], [3413, -22350, -16852], [-15138, -7617, -23634], [-17406, -1753, -13637, 14437],
  [-9533, 8385, 9473, -22559], [-15105, -20711, -12074], [], [],
  [], [-3245, 18717], [-14610, -19754, -11565], [3589, -21601, -16125],
  [-13875, -6892, -21514], [-16456, 3630, -14747, 11808], [-9729, 8279, 9194, -22134], [10099, -6756, -13762, 2909, -19747, -13046],
  [], [], [16632, -19936], [],
  [28337, -6584], [15511, -18483], [-2896, 16378], [],
  [-20319, 965, -15958, 15813], [-10060, 8913, 10192, -24158], [], [],
  [], [], [], [],
  [], [], [], [25717, -5946],
  []]
private def w5 : List Nat := [43913, 74521, 79783, 81552, 78429, 80215, 83111, 120000, 84632, 0, 44751, 77891, 78591, 79909, 77692, 82786, 77683, 85139, 0, 0, 44804, 77136, 78833, 84197, 82194, 90669, 81521, 0, 0, 0, 44257, 75125, 63853, 87930, 105188, 78033, 0, 0, 0, 0, 44752, 79848, 82938, 119991, 79120, 0, 0, 0, 0, 0, 44948, 72731, 74074, 96090, 0, 0, 0, 0, 0, 0, 44997, 76593, 70186, 0, 0, 0, 0, 0, 0, 0, 44056, 62186, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 2, 3, 4, 5, 9, 16, 20]
private def I6 : List (Nat × Nat) := [(0, 9), (1, 5), (2, 6), (3, 7), (4, 8), (5, 11), (9, 10), (13, 14), (14, 4)]
private def A6 : List (List Int) := [
  [1194, 4725, -5063, -4277], [9455, -1694, 8999], [3394, -12864, -4276], [8004, -6225, -7335],
  [-6537, 213, -7631, -6679], [89, -1326], [4242, 4240], [],
  [-6143, -17830], [], [664, -7237, -1623], [9930, -7765, -9639],
  [-8288, 769, -8818, -7701], [1475, 6190, -6777, -5206], [2734, 2402], [-160, -2318],
  [], [20502, -5841], [], [],
  [-3734, 222, -4434, -3566], [1752, 7513, -8239, -6243], [7003, -1175, 7534], [15014, 12296, -297],
  [10890, 9601], [], [], [],
  [], [], [5797, -1140, 4327], [1725, -11199, -2916],
  [10051, 4106], [9024, 7437, 28], [], [],
  [], [], [], [],
  [2521, -1912, -2403], [3480, 3551], [5100, 2091], [-2431, 2273],
  [], [], [], [],
  [], [], [], [],
  [19741, -5713], [2422, 9773, -10815, -8267], [], [],
  [], [], [], [],
  [], [-5694, -16071], [-9904, 626, -11000, -9667], [],
  [], [], [], [],
  [], [], [5329, 4353, -99], [],
  [], [], [], [],
  [], [], [], [],
  [1073, -795]]
private def B6 : List (List Int) := [
  [], [], [], [12849, -15389, -516, 13734, 10430],
  [7420, -7420, 16427, -8279, -13945, -11791], [], [], [19131, -6117],
  [16142, 7545, -18743], [4784, -11401, 16298, -3771, -10878, -12015], [], [],
  [], [13303, -16534, 490, 12740, 10440], [], [],
  [4270, -13627], [-15725, -13957, 9365], [12956, -15418, -329, 13368, 10209], [6415, -7294, 16424, -7852, -12913, -12161],
  [], [], [], [],
  [], [-19739, -16407], [-7512, -28766, -636], [],
  [13585, -14882, -176, 14453, 9794], [3947, -11729, 16586, -4118, -10089, -12863], [], [],
  [], [], [-1484, 28136], [-16871, 14094, -14439],
  [], [], [14764, -16736, 1507, 12958, 9388], [5259, -10548, 16767, -5697, -11553, -12663],
  [], [], [], [],
  [-2046, -18323, -9779, 17284], [15848, 7412, -18624], [-3220, -20302, -11394, 19294], [-15520, 12877, -13231],
  [-5135, -24614, -1002], [-17730, -15628, 10591], [], [9279, -5787, 18385, -11978, -16777, -13314],
  [], [5504, -17300], [-2336, -17628, -9685, 16769], [-18104, 14703, -15160],
  [-6120, -22021, -330], [-18288, -16092, 10923], [16389, 7363, -18897], [],
  [], [], [23582, -7644], [],
  [], [], [], [],
  [-19625, -17009], [-1381, 25501], [], [],
  [], [], [], [],
  [], [], [], [-2622, -19814, -10994, 19006],
  []]
private def w6 : List Nat := [41614, 76566, 75803, 77188, 73617, 87264, 83639, 99829, 68776, 0, 42227, 70388, 74136, 78228, 73105, 81042, 109803, 70787, 0, 0, 42681, 76057, 76820, 72076, 83336, 87059, 75784, 0, 0, 0, 42317, 75837, 82443, 77526, 80308, 85412, 0, 0, 0, 0, 44210, 85224, 84484, 119445, 83285, 0, 0, 0, 0, 0, 45000, 67009, 65159, 89185, 0, 0, 0, 0, 0, 0, 45000, 72853, 73624, 0, 0, 0, 0, 0, 0, 0, 42631, 75921, 0, 0, 0, 0, 0, 0, 0, 0, 44910]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [3, 4, 5, 6, 15, 16, 20]
private def I7 : List (Nat × Nat) := [(3, 10), (4, 11), (5, 12), (6, 13), (12, 0), (13, 1), (14, 5)]
private def A7 : List (List Int) := [
  [556, -541], [], [], [-16483, -1304],
  [], [329, 10686], [], [],
  [], [-24882, -1689], [61, -6480], [479, 8194],
  [6598, 6570], [], [], [],
  [-4300, -1368], [17782, 12434], [], [119, -2600],
  [], [], [], [],
  [], [636, -5504], [], [259, -272],
  [], [], [], [],
  [172, -1092], [], [-18121, -4909], [],
  [], [], [], [],
  [], [16457, 11475], [], [],
  [], [], [], [],
  [1351, 1243]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [10050, 18051], [], [19503, 22635], [29504, 12426, -1613],
  [], [], [], [20676, -17913],
  [12445, 22141], [-28389, -12923], [-10964, 17010], [],
  [], [], [], [],
  [-1136, 23109, 13226], [17492, 20260], [-9075, 14355], [24298, 10037, -1477],
  [], [], [], [-711, -18128],
  [], [], [-1418, 22940, 13883], [22269, -18561],
  [], [], [], [],
  [], [-857, -21777], [-1004, 25272, 13921], [28410, 11820, -1512],
  [], [], [], [],
  [], [], [], [-22849, -10388],
  []]
private def w7 : List Nat := [44968, 68625, 99522, 70508, 98657, 114284, 75364, 0, 45000, 88901, 103479, 79211, 83409, 71353, 0, 0, 43981, 61792, 83950, 95912, 84487, 0, 0, 0, 45000, 76443, 78326, 103535, 0, 0, 0, 0, 44938, 72543, 102375, 0, 0, 0, 0, 0, 45000, 68373, 0, 0, 0, 0, 0, 0, 44830]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 3 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [2, 3, 5, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(2, 10), (3, 11), (5, 13), (9, 12), (11, 14), (12, 1), (13, 2), (14, 6)]
private def A8 : List (List Int) := [
  [2883, 720, -528], [6373, 7728, -17115], [3245, 10357, -9749], [-1794, -755],
  [-962, 1318], [], [77, 11378, 3717], [],
  [], [], [], [4271, 12066, -10678],
  [], [-51, 26836, 8643], [-1605, 338], [-5, 386],
  [], [], [3906, -877], [],
  [538, -83], [35, -541], [], [7073, 8336, -18562],
  [], [], [], [],
  [362, 26602, 8733], [], [369, -3584], [31745, 4101, -2513],
  [], [], [], [],
  [41, -712], [22954, 3517, -2669], [6612, 7957, -17633], [],
  [], [], [], [],
  [], [], [-626, -262], [13275, -2861],
  [], [], [], [],
  [], [], [1967, 5204, -4434], [-242, 854],
  [], [], [], [],
  [], [], [], []]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [-10993, -20324, 7799, -18751], [-8941, 8299, 15702, 12318, 6663], [25590, -8800, 5333, 19982],
  [13023, 16904, -7366], [], [], [],
  [], [], [-6652, -16138, 7071, -12543], [10190, -4601],
  [9604, -4133], [23048, -9026, 3363, 18454], [], [18034, 23555, -10168],
  [], [], [], [1722, -24857],
  [14622, -7720, -249, 13184], [-6536, 391], [], [],
  [], [], [], [],
  [-7744, -16345, 7553, -13528], [-6587, 8832, 18891, 12746, 10564], [-913, 18307], [656, 5164],
  [], [], [], [],
  [], [], [2156, -29848], [-6919, 9405, 19343, 12660, 10867],
  [-6193, -35], [], [], [],
  [], [], [-8442, 9058, 19330, 14532, 9500], [-10378, -20423, 9126, -17405],
  [19472, -7233, 3370, 15668], [14499, 19046, -8187], [], [],
  [], [], [], [],
  [-8426, 10012, 19759, 13655, 10322], [992, 5778], [-649, 17410], []]
private def w8 : List Nat := [44542, 74855, 103891, 97446, 91507, 72683, 83260, 61999, 0, 45000, 71773, 103963, 82383, 80254, 94264, 113741, 0, 0, 44198, 70827, 103185, 75207, 78580, 65752, 0, 0, 0, 45000, 79439, 80557, 73799, 68454, 0, 0, 0, 0, 44974, 90762, 64684, 77267, 0, 0, 0, 0, 0, 45000, 87976, 109060, 0, 0, 0, 0, 0, 0, 42468, 104783, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 8, 9, 13, 15, 16, 20]
private def I9 : List (Nat × Nat) := [(1, 10), (2, 11), (8, 12), (9, 13), (10, 14), (12, 2), (13, 3), (14, 7)]
private def A9 : List (List Int) := [
  [], [-13344, -12996, -9760], [], [876, 11506, -11161],
  [], [1619, 679], [-19021, -8320, -19994], [-1380, 335],
  [], [-2201, 580, 2460], [1094, 10567, -9952], [-3420, 17],
  [-2657, -126], [-6908, -3024, -7209], [], [],
  [], [], [3845, -2734], [],
  [-181, -28], [], [796, 517], [-13167, -12812, -9611],
  [], [], [], [],
  [-14797, -6340, -15012], [1922, 2021], [], [-19515, 6284, 24135],
  [], [], [], [],
  [6, -768], [-11279, -10983, -8248], [-12006, 3981, 15044], [],
  [], [], [], [],
  [], [-353, 4599, -3150], [-1280, 36], [-1612, -900],
  [], [], [], [],
  [], [], [], [9272, -6600],
  [], [], [], [],
  [], [], [], []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [-8039, 5374, -5553, 19949], [], [13704, -5640],
  [-9740, -6419, 20661], [], [], [],
  [], [-16639, 15720, 4333, 6886, -3844], [-10825, 8472, -7490, 24931], [-15434, -7126, 2608, 26731],
  [-15476, -6778, 2185, 24928], [12747, -5338], [], [],
  [], [], [], [-12717, 22615],
  [12050, -10756], [-12383, -4885, 1322, 17382], [-11560, -8302, 26116], [],
  [], [], [], [],
  [-18580, 17048, 4567, 6253, -4308], [-8690, 6657, -6887, 21347], [9628, 15748], [10588, 5208],
  [], [], [], [],
  [], [], [-21063, 18250, 5349, 6920, -3190], [-10043, 9579, -8435, 26728],
  [-13046, -6244, 1685, 22806], [], [], [],
  [], [], [-14151, 25043], [-19908, 17239, 4708, 5793, -3559],
  [10589, -9409], [-10779, -7169, 23079], [], [],
  [], [], [], [],
  [-21327, 18720, 5594, 7217, -3295], [9936, 16167], [11436, 5634], []]
private def w9 : List Nat := [45000, 69740, 74418, 94067, 84281, 93729, 78459, 108918, 0, 44437, 99854, 95360, 88498, 84309, 76669, 69483, 0, 0, 43887, 75769, 102962, 76830, 78584, 64846, 0, 0, 0, 45000, 88812, 70702, 81904, 69857, 0, 0, 0, 0, 44970, 67597, 90650, 75024, 0, 0, 0, 0, 0, 43439, 84906, 101824, 0, 0, 0, 0, 0, 0, 45000, 105397, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 5 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 7, 8, 15, 16, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 11), (7, 12), (8, 13), (12, 3), (13, 4), (14, 8)]
private def A10 : List (List Int) := [
  [], [], [-460, -7845], [-26977, -8035],
  [7371, 20970], [678, -16959], [], [],
  [528, -690], [-19318, -5778], [], [321, -14981],
  [], [], [], [],
  [], [18505, 15618], [], [1380, -122],
  [-86, 164], [], [], [],
  [4710, -1706], [-1647, 110], [], [],
  [], [], [], [],
  [], [], [14930, 12601], [],
  [], [], [], [],
  [-271, -576], [20479, -7030], [], [],
  [], [], [], [],
  [1354, 3872]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [7783, -11839], [-1741, -25660], [-26517, 15051], [3856, -16898, -27812],
  [], [], [], [],
  [10194, -12942], [-13368, -26394], [-11353, -1484], [-12232, -24121],
  [], [], [], [],
  [-20166, 2571], [], [-14125, -1935], [3037, -13710, -22502],
  [], [], [], [-20230, -12751, -9681],
  [], [], [-21257, -12028, -9557], [-22007, 2806],
  [], [], [], [],
  [], [-2092, -30854], [-20527, -13852, -10295], [4236, -17398, -28866],
  [], [], [], [],
  [], [], [-20323, 11289], [],
  []]
private def w10 : List Nat := [45000, 66304, 110357, 80383, 85259, 72522, 73515, 0, 44961, 63098, 109837, 108772, 106429, 76232, 0, 0, 45000, 55505, 85606, 72086, 99333, 0, 0, 0, 43745, 95254, 84038, 86721, 0, 0, 0, 0, 45000, 62305, 73891, 0, 0, 0, 0, 0, 44979, 96559, 0, 0, 0, 0, 0, 0, 44158]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 4, 6, 7, 15, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (4, 10), (6, 12), (7, 13), (12, 4), (13, 0), (14, 9)]
private def A11 : List (List Int) := [
  [], [], [-16166, -3969, -27391], [6859, -2414],
  [9709, -20387, -8184], [], [], [],
  [], [-8992, 2352], [-15851, -3840, -26997], [],
  [9476, -19252, -7801], [], [], [],
  [], [], [], [-6957, 16],
  [], [], [], [],
  [], [-7480, 29], [], [],
  [], [], [], [],
  [-2919, 771], [-12795, -3189, -21720], [], [],
  [], [], [], [],
  [1828, -909], [], [], [],
  [], [], [], [],
  [3444, -7151, -2913]]
private def B11 : List (List Int) := [
  [], [3926, 3544, -13710], [], [],
  [1920, 2552], [-18754, 15400, 4908, 9832], [-16151, -19840], [],
  [], [], [], [-19208, 14072, 5418, 10918],
  [-929, 1138], [-3760, -25018], [], [-4371, 11951],
  [], [], [], [],
  [], [-4147, 11329], [], [4892, 6211, -28761],
  [], [], [], [],
  [], [], [-20084, 17640, 4968, 10168], [-2481, 3529],
  [], [], [], [],
  [], [2445, 3212], [-21370, 14860, 6227, 12725], [3817, 4841, -22515],
  [], [], [], [],
  [], [], [-14716, -18108], [-3575, -23724],
  []]
private def w11 : List Nat := [45000, 109203, 68630, 110077, 90644, 84518, 87275, 0, 45000, 107583, 70256, 84223, 93825, 87998, 0, 0, 45000, 75514, 77869, 116764, 120000, 0, 0, 0, 45000, 116271, 76090, 120000, 0, 0, 0, 0, 44544, 60470, 92776, 0, 0, 0, 0, 0, 44790, 91219, 0, 0, 0, 0, 0, 0, 41425]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (3097456, [65444, 78138, 74230, 89025, 87184, 72559, 60778, 89946, 71397, 71627, 55880, 70061, 71919, 77132, 72354, 86984, 78010, 98865, 88223, 66556, 74064, 77917, 68832, 81593, 74521, 82147, 80825, 64631, 73404, 93638, 75927, 97964, 74601, 75491, 77963, 80775, 70775, 78006, 68040, 100030]),
  (3159920, [74406, 119190, 101931, 71414, 78293, 50294, 73370, 68691, 57200, 43618, 97263, 86905, 62676, 99924, 137229, 88795, 107054, 76605, 34907, 74024, 98084, 57409, 88486, 76063, 58707, 70383, 88295, 92539, 44999, 45713, 84282, 96027, 104331, 70786, 93251, 63299, 95436, 66385, 63376, 98280]),
  (2764563, [77792, 61934, 62171, 44753, 50809, 87360, 51730, 69738, 75267, 48564, 77533, 93421, 73523, 52849, 52212, 93490, 47923, 97659, 86586, 75805, 92179, 47408, 99222, 88602, 32682, 102116, 61201, 73039, 63059, 41218, 94124, 60620, 49588, 92203, 81305, 92314, 69488, 42598, 60052, 40426]),
  (2648173, [67979, 65309, 78121, 40133, 53376, 93931, 51932, 74733, 74903, 57817, 58675, 75125, 56875, 56212, 53854, 80070, 40159, 77678, 70643, 77415, 81166, 49882, 96818, 102824, 36866, 87920, 45975, 81982, 76471, 50600, 65317, 55100, 38334, 91539, 98263, 73559, 62480, 38627, 62036, 47474]),
  (3220570, [48318, 122326, 100533, 65871, 56709, 51148, 74756, 66940, 63311, 64811, 113472, 87873, 55492, 95361, 133427, 61393, 96082, 89880, 46599, 58864, 93084, 61486, 102624, 122550, 77449, 64449, 87802, 96655, 64520, 81120, 90902, 92013, 109152, 74844, 103531, 64606, 60544, 66423, 70236, 83414]),
  (3330238, [80244, 101436, 86706, 60944, 114298, 83497, 84756, 62986, 98548, 94620, 86490, 92676, 123315, 78646, 80345, 76613, 75645, 108358, 78631, 72836, 85364, 108600, 71172, 53235, 87453, 131720, 82401, 137378, 84613, 100213, 44803, 65394, 57287, 75536, 72389, 52174, 63558, 40242, 88616, 86500]),
  (3025967, [73515, 88114, 68721, 103439, 54150, 85954, 68672, 68128, 74710, 57030, 36993, 71124, 80076, 60342, 75324, 51263, 117500, 63506, 24045, 83015, 55812, 108718, 59619, 55022, 95538, 109537, 52592, 80633, 96641, 89469, 121944, 55388, 86102, 83898, 93769, 87722, 73514, 97439, 66614, 50375]),
  (3056276, [79461, 105752, 66006, 73179, 92072, 70986, 71411, 59271, 97443, 94883, 77666, 63000, 86909, 96528, 60911, 18882, 64545, 82310, 92470, 60699, 114245, 56622, 71919, 81356, 103336, 57995, 52606, 66789, 30437, 75345, 88728, 77415, 46454, 111558, 52243, 66484, 102812, 138980, 81436, 65132]),
  (3165519, [104605, 76058, 97851, 110860, 77622, 71563, 102611, 86022, 106160, 106191, 77957, 82874, 84616, 108860, 80211, 93645, 40886, 101250, 51022, 97798, 95877, 47034, 48666, 62275, 47675, 48019, 85726, 49912, 95273, 90221, 70598, 21097, 91747, 69065, 83203, 100342, 40539, 95618, 77262, 86708]),
  (3167628, [54983, 55750, 79717, 97879, 94843, 127654, 114736, 56121, 64545, 43139, 112788, 93565, 70910, 114086, 75132, 63182, 70711, 54466, 109783, 65794, 57578, 79544, 66669, 70001, 75113, 77144, 91836, 69557, 68311, 110788, 55295, 79471, 89440, 80085, 93647, 108891, 103727, 56759, 57188, 56800]),
  (2987609, [77881, 116124, 61484, 94514, 67141, 87316, 94555, 48925, 98386, 71385, 72620, 110563, 86412, 40853, 36963, 88100, 103497, 76967, 82782, 90143, 33730, 84800, 107535, 80102, 84910, 8240, 56736, 71943, 93363, 51643, 61405, 74966, 87276, 52167, 35346, 67830, 81868, 70225, 66332, 110581]),
  (3158680, [128960, 84681, 103127, 17821, 105171, 72227, 125514, 87314, 55893, 59776, 41753, 38463, 62137, 46280, 68210, 65929, 80371, 58440, 99694, 85320, 87646, 102443, 78787, 77991, 74197, 58733, 134391, 72548, 83130, 85671, 107078, 84084, 81508, 61057, 82022, 92581, 73870, 81090, 88699, 64073]),
  (2998343, [62677, 45633, 52273, 64471, 63313, 75352, 62245, 110452, 38107, 113625, 105681, 50634, 82444, 55299, 83211, 108304, 82208, 92103, 57531, 113867, 45870, 34374, 76691, 67574, 140688, 72377, 100031, 84287, 57113, 80340, 52449, 68460, 79954, 58257, 80294, 69038, 90923, 95043, 76736, 48414]),
  (3099771, [91840, 58108, 107481, 32009, 92455, 53472, 116873, 72126, 61479, 86586, 48972, 43778, 93716, 71409, 56344, 67262, 78454, 65732, 80210, 69027, 59886, 103986, 95951, 94096, 58752, 62369, 135849, 67415, 74295, 74469, 105224, 103410, 79377, 73429, 85140, 62804, 63025, 74269, 122688, 56004]),
  (3385210, [90992, 102100, 73859, 52000, 116331, 85162, 67403, 89683, 116081, 76603, 99999, 78798, 132127, 79721, 89028, 108092, 75689, 81256, 79439, 81979, 67584, 108747, 75010, 73196, 65811, 141512, 94878, 108790, 72683, 97587, 65391, 46335, 73861, 92199, 45267, 46732, 90252, 61759, 83620, 97654])
]
private def row1 : MatrixRow := [
  (3088675, [78741, 81728, 63099, 85017, 77944, 84499, 55613, 97912, 67924, 78035, 63687, 82527, 77808, 79009, 71633, 73318, 85164, 76968, 79865, 66414, 86828, 82274, 68341, 76096, 75632, 71697, 95113, 72259, 75862, 93044, 75949, 95092, 71354, 80194, 69986, 83867, 64397, 57546, 71692, 94547]),
  (3118821, [52478, 114942, 100840, 58497, 80137, 53516, 82223, 89364, 74142, 54280, 107997, 93289, 51276, 77099, 141401, 67028, 103453, 74787, 35026, 61791, 91237, 58048, 104258, 78541, 54928, 65804, 82237, 80932, 66999, 70053, 81329, 99543, 104220, 77725, 92995, 47946, 82527, 64025, 63043, 78865]),
  (2674028, [71420, 54437, 70368, 53253, 65762, 81026, 37103, 60763, 72837, 35499, 67641, 75346, 62214, 59738, 59929, 66667, 34010, 105880, 71266, 75346, 79505, 57809, 89546, 108915, 38524, 80428, 58179, 92018, 79059, 42962, 73187, 47541, 45588, 86843, 76486, 91722, 66687, 56243, 68817, 53464]),
  (2689307, [58141, 63593, 69472, 48500, 63002, 75092, 58433, 63387, 79695, 43047, 64077, 82370, 60532, 41029, 59174, 91510, 37544, 100454, 72681, 84361, 81827, 64123, 86579, 106435, 39919, 102655, 58011, 67043, 54268, 43522, 64824, 60654, 31255, 84105, 85298, 98605, 56954, 65398, 57096, 64642]),
  (3114658, [53537, 53757, 81057, 93961, 90509, 109073, 107220, 39658, 54813, 55422, 101482, 84597, 62672, 114185, 77006, 50197, 69263, 67846, 119484, 80063, 53688, 77489, 80328, 68443, 69728, 92833, 82836, 67519, 75539, 113270, 60735, 81083, 108674, 87140, 64828, 105417, 98074, 56189, 51780, 53263]),
  (3386501, [67922, 98025, 90943, 66919, 110387, 86098, 93740, 53963, 98748, 96434, 87112, 80186, 133476, 77081, 90966, 90088, 73724, 108534, 82293, 77034, 85648, 114428, 85736, 60911, 89215, 123815, 85087, 129381, 85844, 91032, 61966, 62531, 57421, 90712, 68360, 58661, 60417, 44549, 81870, 85244]),
  (3014725, [84724, 73873, 57430, 97534, 60817, 76808, 59670, 54523, 82492, 59000, 48016, 77807, 82019, 70009, 74728, 65965, 105028, 64275, 45078, 71034, 48541, 92660, 63351, 43174, 94450, 112876, 61977, 82805, 81166, 92593, 135403, 58706, 81078, 57527, 119052, 80824, 64051, 106956, 62704, 64001]),
  (3154904, [97109, 99896, 84071, 65226, 82478, 75953, 79681, 81512, 96826, 97476, 88527, 74912, 81625, 98493, 59003, 29187, 64736, 91821, 88747, 71084, 89323, 62486, 72014, 70511, 92287, 63145, 45750, 70084, 11306, 85227, 95681, 107655, 46318, 113994, 63616, 72459, 98302, 126053, 86097, 74233]),
  (3115056, [92053, 71350, 102475, 88943, 74766, 56072, 89878, 89104, 106928, 111244, 82793, 90012, 91946, 116200, 82937, 81330, 58391, 104576, 57687, 100141, 91389, 61355, 44055, 65820, 48919, 55876, 82206, 28433, 94766, 89158, 67358, 35829, 98587, 67052, 85075, 91930, 29056, 85640, 76702, 67024]),
  (3161324, [99237, 36656, 57787, 96019, 63042, 41798, 114201, 113024, 91411, 48052, 84214, 73775, 77771, 83615, 77414, 97315, 72463, 53589, 99054, 50542, 129804, 78082, 71440, 80495, 97043, 81488, 25080, 120635, 101779, 88933, 58608, 92370, 87015, 60662, 70311, 72050, 85134, 79744, 79209, 70463]),
  (2965415, [95288, 113237, 72985, 99483, 61560, 80911, 81858, 35769, 93931, 81366, 87924, 99041, 90816, 19869, 47065, 105137, 79884, 56073, 79417, 80622, 32291, 88385, 98330, 81256, 74103, 13884, 48931, 63671, 87216, 90692, 63635, 88735, 84376, 49841, 54399, 55643, 89476, 67811, 77318, 93186]),
  (3333125, [91825, 77716, 96792, 110697, 92468, 91229, 46352, 92474, 44392, 114735, 111605, 77790, 44340, 64541, 99264, 84244, 77638, 73933, 115064, 72974, 78313, 118656, 82645, 71349, 68942, 89679, 62165, 65993, 106429, 28503, 83863, 81860, 63187, 89029, 109625, 85466, 83374, 94592, 111106, 78276]),
  (3041287, [51361, 54326, 37114, 56645, 54267, 94024, 76574, 104347, 35333, 104844, 87368, 49544, 99893, 70581, 93181, 87567, 68716, 97539, 62972, 116751, 45176, 34728, 90958, 76756, 134118, 81794, 93687, 72302, 90701, 55371, 52397, 82182, 96175, 72985, 72101, 58816, 80845, 91644, 73811, 81793]),
  (3049904, [72102, 67907, 52796, 90940, 53079, 90123, 63169, 67505, 79616, 73610, 36554, 94402, 73546, 87397, 65320, 74998, 128378, 54270, 27209, 75879, 56308, 89327, 85112, 51327, 87613, 108674, 65750, 88553, 91606, 99654, 136226, 48214, 72857, 65270, 93822, 70050, 76161, 106020, 87181, 41379])
]
private def row2 : MatrixRow := [
  (3138863, [68037, 72297, 77016, 93814, 83711, 84540, 61524, 91279, 69053, 84548, 56979, 79848, 81607, 75786, 71241, 72577, 80219, 77546, 81114, 67822, 83865, 65563, 83302, 88354, 76059, 81307, 84893, 71690, 77053, 97908, 85901, 93073, 76362, 74111, 79346, 81217, 63453, 64916, 75013, 104919]),
  (3173813, [50794, 127752, 83483, 75498, 82971, 50358, 91970, 81158, 72525, 45370, 106508, 87050, 39285, 83584, 142045, 81885, 88965, 86530, 33839, 74372, 97477, 65947, 91467, 93925, 77227, 68712, 83370, 91460, 52177, 67976, 86235, 86684, 98717, 77467, 88546, 60733, 75391, 60355, 68431, 95574]),
  (2703562, [73683, 58492, 82796, 50745, 70509, 85466, 46470, 53963, 73117, 43337, 61321, 78766, 65629, 54392, 68841, 79228, 53031, 89507, 78875, 94047, 91379, 58897, 95476, 93212, 48489, 85457, 54044, 83581, 66727, 26779, 72010, 57035, 35762, 77506, 65898, 115178, 56406, 47874, 53016, 56621]),
  (3233194, [103517, 75337, 94897, 98995, 81227, 68916, 98992, 103845, 122400, 113380, 77252, 93047, 71268, 108368, 77726, 92953, 43918, 104826, 53609, 109008, 84331, 61066, 42316, 64149, 44235, 57875, 86453, 56804, 92938, 89105, 70264, 53261, 103021, 86212, 86575, 94765, 41838, 90065, 65316, 69124]),
  (3153331, [56015, 69467, 82192, 86729, 87373, 112599, 102495, 44353, 68150, 56288, 91588, 98535, 71936, 114304, 82489, 62780, 82478, 58153, 116119, 72182, 43731, 69264, 69329, 76567, 83060, 88671, 94760, 61272, 81747, 108840, 35774, 83709, 88528, 75950, 90918, 111393, 107305, 61312, 56379, 48597]),
  (3374213, [93744, 91867, 88420, 52192, 101273, 92482, 81714, 48044, 95333, 96901, 90847, 76275, 130049, 84399, 87841, 89000, 72067, 110191, 70011, 70576, 80523, 114289, 74506, 66048, 87133, 132613, 85663, 116355, 85264, 93681, 61755, 71293, 63962, 99507, 64870, 58325, 73558, 40938, 82995, 97709]),
  (3011089, [72011, 79807, 55915, 83878, 62820, 89330, 65522, 66158, 75969, 55854, 29665, 71387, 78887, 94586, 78565, 66421, 112914, 71744, 41934, 77861, 38252, 99933, 67148, 32066, 85222, 93629, 46109, 91721, 94507, 78112, 132980, 57155, 88425, 78893, 104158, 77912, 67103, 112177, 67143, 67216]),
  (3098401, [79476, 100706, 72808, 65535, 95231, 81280, 67298, 72224, 100704, 99582, 80863, 71725, 102423, 97981, 61004, 22240, 67913, 63714, 83587, 78763, 107107, 65972, 75625, 83123, 93629, 64644, 45504, 55211, 18328, 71640, 79170, 88476, 59398, 111267, 63652, 69270, 95570, 129216, 82261, 74281]),
  (3307206, [88248, 87736, 88688, 111055, 84622, 84251, 51202, 100360, 57469, 101628, 112396, 97818, 17676, 65760, 87273, 66015, 63341, 73630, 116873, 87654, 72824, 105993, 81310, 64794, 74260, 116348, 77799, 66292, 105581, 36197, 78377, 74791, 62287, 72704, 90704, 71614, 89261, 102993, 124977, 94405]),
  (3085601, [94228, 13102, 66246, 83528, 60625, 14817, 103324, 86878, 79889, 46594, 93447, 71290, 101219, 81870, 74685, 91834, 79235, 45537, 89735, 59709, 116752, 92761, 63774, 94609, 95015, 74808, 29069, 89909, 106439, 76157, 60725, 106372, 78704, 85173, 86478, 68673, 82181, 81274, 69098, 89838]),
  (3183538, [92565, 31132, 45365, 78681, 39161, 39173, 111460, 90856, 87721, 67808, 81219, 83108, 89482, 116153, 82549, 95285, 78503, 63938, 82438, 57052, 104304, 79179, 83413, 103398, 92094, 89871, 42794, 90781, 122641, 70885, 65375, 120550, 73886, 67958, 65446, 69661, 80558, 93992, 78465, 74638]),
  (3381342, [88809, 76824, 87406, 121201, 92201, 81480, 46338, 80047, 61628, 105903, 91443, 92614, 32247, 71072, 95759, 92785, 80225, 75388, 112781, 82048, 87598, 121092, 112481, 82363, 91217, 90231, 85787, 59322, 98240, 42946, 65013, 57914, 69680, 96141, 103923, 75508, 72778, 102690, 125558, 72661]),
  (3112419, [70258, 95124, 64222, 76223, 66406, 89634, 49339, 55528, 128944, 95713, 92104, 38529, 80633, 78778, 77691, 27238, 77786, 77660, 106007, 77105, 126259, 58609, 64153, 86249, 100026, 40394, 66467, 79838, 40007, 97673, 99990, 75670, 54184, 82918, 74432, 72780, 108858, 96912, 105075, 57003])
]
private def row3 : MatrixRow := [
  (3128319, [78134, 77198, 77668, 93627, 78321, 89799, 56338, 95851, 72467, 73664, 60549, 71094, 80329, 76005, 80806, 87036, 81511, 73531, 79977, 64275, 85896, 77291, 75969, 78975, 72342, 79421, 91250, 67823, 75050, 92775, 74930, 90191, 68746, 81315, 66682, 89303, 72624, 73577, 62515, 103464]),
  (3173790, [75432, 134272, 92930, 62425, 68918, 56497, 78129, 76065, 73291, 53025, 114016, 97380, 58871, 98853, 129799, 84607, 93328, 69334, 42321, 67588, 102360, 57633, 97391, 82934, 87755, 71275, 92705, 73006, 60720, 56510, 96363, 101079, 97202, 67362, 91503, 61426, 71347, 46655, 56280, 75203]),
  (3048190, [80688, 89004, 99215, 69112, 87257, 74112, 72782, 77347, 107125, 93713, 76015, 50271, 91535, 90752, 81588, 25844, 81763, 75192, 101105, 66070, 94840, 56269, 77215, 57155, 98547, 52145, 40910, 57559, 19145, 79178, 85861, 70788, 41569, 110052, 75474, 67194, 100380, 113239, 85381, 74799]),
  (3150481, [109598, 59471, 92374, 113239, 79818, 67619, 92913, 80851, 108877, 115641, 79790, 94189, 86505, 100673, 84649, 69044, 54312, 96054, 56202, 112010, 92576, 45869, 38319, 67768, 38436, 58777, 94888, 55156, 84852, 88113, 76808, 46313, 94870, 64052, 91866, 82851, 43407, 76699, 80126, 74906]),
  (3122186, [56606, 59692, 82174, 89974, 88098, 112730, 110824, 51209, 68520, 57289, 100210, 82607, 54455, 115227, 72701, 57492, 73951, 67185, 103385, 73112, 42816, 80902, 83423, 73895, 80750, 97115, 85754, 44559, 77340, 109869, 45514, 82976, 105145, 93380, 80689, 101453, 100248, 54996, 56819, 47102]),
  (3396336, [88739, 93678, 99373, 57623, 105289, 85097, 82236, 60970, 77524, 85816, 84980, 85974, 128186, 79444, 82344, 80546, 87347, 123792, 91275, 77669, 92353, 111458, 87732, 64932, 89736, 125076, 66281, 123235, 89966, 102972, 54691, 55366, 76103, 87402, 60645, 57665, 69640, 51749, 78695, 92737]),
  (3106563, [84620, 73564, 55710, 96357, 78023, 95917, 69648, 71750, 82649, 53132, 52116, 93796, 79584, 80716, 76695, 67751, 108741, 73039, 28734, 80369, 39032, 86854, 65299, 50569, 91938, 110627, 55497, 91863, 91899, 92656, 139813, 66319, 69630, 64291, 99384, 76372, 69557, 113971, 67900, 60181]),
  (2987108, [52583, 63408, 55906, 68115, 50805, 76744, 58126, 104072, 33859, 106703, 91010, 41626, 93491, 52447, 79426, 97830, 63407, 90786, 64684, 117226, 64005, 53935, 71128, 63575, 143271, 80077, 104772, 84285, 71415, 70862, 49263, 60835, 96508, 62005, 73041, 63858, 98873, 88580, 64965, 59601]),
  (3365454, [80230, 82980, 90270, 103203, 87233, 86141, 38713, 88254, 36356, 98440, 113889, 109378, 44798, 70221, 87549, 80370, 67679, 63350, 118716, 100021, 81421, 116191, 67016, 75334, 74303, 93578, 79599, 64142, 109987, 43268, 91342, 86821, 66482, 96034, 105046, 68299, 87771, 92087, 133239, 85703]),
  (3110518, [92167, 103435, 74163, 103138, 62465, 79739, 89341, 42934, 104169, 94718, 65019, 118164, 94431, 31599, 56855, 110903, 85223, 70747, 72670, 69546, 26112, 83040, 113850, 93440, 74717, 26452, 58139, 70080, 79633, 69253, 52239, 79598, 94685, 76782, 69552, 67671, 91018, 78591, 82715, 101525]),
  (3167747, [90204, 32053, 54437, 94116, 48859, 35427, 118765, 91963, 98396, 60878, 79720, 73794, 91917, 83620, 77343, 105005, 77585, 44469, 92714, 56892, 128392, 75427, 75188, 85361, 100280, 80301, 37462, 102201, 100102, 63989, 67655, 119133, 78716, 80963, 75699, 95101, 74879, 73076, 85750, 59915]),
  (3150033, [85802, 69833, 86631, 90510, 74298, 61185, 90027, 86708, 101984, 111402, 94065, 69219, 81731, 115392, 67854, 86279, 57977, 115247, 46618, 117392, 93952, 85409, 34888, 77506, 24440, 44115, 77627, 48092, 97513, 91965, 79103, 58013, 100856, 60483, 81384, 88121, 44554, 99560, 70305, 81993])
]
private def row4 : MatrixRow := [
  (3110831, [77298, 75017, 84510, 85062, 76850, 82729, 53880, 90916, 70663, 74848, 57453, 79269, 87146, 75213, 70737, 77493, 87149, 74766, 80723, 62054, 84190, 65000, 82878, 74211, 76469, 73001, 96441, 65349, 87706, 96195, 72377, 85908, 68566, 87290, 81975, 75619, 74051, 65735, 75252, 98842]),
  (3047446, [84542, 72926, 45502, 97462, 50910, 96705, 76162, 59744, 80337, 61677, 42313, 84492, 80269, 67722, 76209, 52319, 101226, 72350, 34130, 76699, 45155, 88572, 58812, 43462, 100778, 107507, 66062, 95258, 79335, 83108, 136128, 69671, 80941, 87050, 108067, 88812, 56616, 104602, 67211, 66603]),
  (3076739, [85912, 105675, 73644, 71720, 82764, 87858, 70540, 73886, 106915, 100115, 68962, 67108, 81425, 93869, 78215, 26050, 65840, 69334, 92496, 72956, 105654, 54281, 70709, 77215, 95115, 56605, 46632, 67697, 24615, 89623, 78657, 82486, 40362, 106308, 61182, 54406, 105033, 131331, 87215, 66329]),
  (3126897, [94693, 69816, 97736, 95513, 68292, 61624, 92720, 78460, 105131, 118879, 76090, 88388, 80852, 104895, 78377, 85022, 48722, 99391, 51552, 106739, 103140, 61042, 45124, 64714, 42996, 51313, 87035, 45827, 99679, 93582, 64699, 40301, 113147, 77595, 80972, 85611, 41053, 92827, 68506, 64842]),
  (3121297, [46216, 45415, 84229, 86258, 105988, 107478, 112329, 55022, 82522, 52937, 95062, 92440, 61994, 96857, 92520, 57009, 70582, 63400, 100988, 71029, 31589, 74550, 73302, 73620, 66872, 98565, 85052, 46619, 73630, 116082, 54279, 87393, 99027, 89096, 77447, 109929, 119128, 54507, 56897, 53438]),
  (3346039, [72964, 95492, 105259, 67763, 94334, 101063, 91476, 54608, 99588, 94310, 86132, 67439, 114662, 89330, 80640, 97814, 70146, 107070, 90423, 72323, 84570, 116703, 90678, 46190, 85538, 126790, 82169, 132605, 78905, 86385, 66243, 58002, 66625, 87389, 62203, 41995, 61105, 46201, 79044, 93863]),
  (3184061, [114578, 89881, 85297, 21004, 106633, 65225, 129397, 91679, 58082, 66628, 42654, 35648, 57862, 58632, 61865, 68679, 74976, 74220, 78924, 91081, 83976, 106631, 68865, 96728, 64262, 63583, 127465, 85211, 82198, 86329, 102203, 92400, 73535, 60000, 78739, 95678, 81426, 85439, 100479, 75969]),
  (3028489, [56060, 63153, 57751, 68442, 78372, 85069, 64444, 120409, 34068, 82106, 92297, 39534, 96847, 65790, 66577, 95373, 81193, 110936, 67714, 126012, 46212, 42191, 68491, 68377, 133774, 68364, 88178, 81904, 65215, 49686, 45907, 65066, 118424, 76923, 61911, 62721, 96355, 85079, 75174, 76390]),
  (3317768, [89960, 82251, 93573, 48528, 110768, 73926, 130763, 103152, 57458, 85944, 41882, 55056, 88621, 71951, 61949, 77263, 70792, 59860, 97546, 83300, 77039, 98204, 102395, 106555, 61317, 60219, 131942, 105129, 74815, 71223, 112561, 75170, 72431, 49519, 99869, 103075, 89841, 98864, 77541, 65516]),
  (3034776, [102031, 108646, 60775, 99216, 66368, 87549, 92437, 53208, 98912, 94226, 102844, 91813, 101515, 29709, 41646, 101025, 104573, 61843, 74560, 82916, 31656, 81746, 94704, 87233, 62013, 20113, 45260, 65281, 87693, 73171, 73465, 86386, 72271, 42995, 76809, 57708, 92904, 54720, 83185, 89651]),
  (2900972, [41635, 63142, 80684, 74451, 112570, 90047, 91250, 45543, 59502, 41879, 97201, 98924, 44905, 116962, 74079, 72808, 67508, 58738, 113412, 60488, 38689, 85478, 39579, 55407, 71432, 63456, 85177, 59443, 77514, 109730, 59414, 91748, 89923, 76721, 48478, 82568, 97163, 66181, 44269, 52874])
]
private def row5 : MatrixRow := [
  (3095294, [60438, 75069, 76455, 86435, 78232, 95379, 68683, 100261, 78149, 79190, 59191, 74558, 71799, 75305, 66728, 74366, 86726, 75841, 75745, 53713, 92490, 78153, 72595, 81719, 76675, 76944, 82250, 67234, 83734, 85602, 75672, 72987, 83714, 73330, 67680, 81546, 77954, 65997, 84460, 102295]),
  (3191547, [38950, 103660, 95778, 54166, 81304, 48443, 77010, 51500, 86461, 60935, 114402, 88266, 37627, 79186, 124774, 83655, 95030, 76218, 41447, 73581, 97629, 60900, 92531, 99728, 80613, 72691, 89262, 87729, 57599, 75169, 101067, 82994, 123292, 76598, 86675, 64385, 73778, 81221, 69397, 105896]),
  (2811827, [55642, 61290, 90576, 32770, 70109, 93201, 46491, 73879, 71494, 42581, 80068, 90810, 61498, 60925, 27644, 104014, 53454, 86299, 78541, 100117, 91956, 70269, 73239, 94958, 42102, 82583, 52887, 86834, 67049, 48403, 85170, 66650, 42057, 98833, 93357, 90149, 64772, 55829, 66007, 57320]),
  (2753051, [75102, 55673, 85327, 43491, 61418, 92040, 36413, 65477, 78639, 29433, 80544, 75090, 65193, 77370, 40303, 96713, 71761, 94293, 89436, 99294, 82385, 55568, 79143, 105112, 41092, 85807, 54453, 82541, 58484, 42996, 87092, 48103, 53038, 68490, 69045, 87059, 58472, 50226, 79652, 51283]),
  (3198478, [73189, 114461, 77874, 54610, 84758, 63047, 82186, 72447, 81928, 46515, 124204, 88076, 35603, 78187, 128012, 97569, 109094, 66832, 45658, 65348, 99929, 40313, 94134, 73348, 70580, 66663, 95653, 94750, 56972, 78133, 95003, 77057, 109784, 79568, 83008, 62966, 78120, 77361, 74086, 101452]),
  (3319442, [97154, 75502, 88305, 104933, 78895, 71940, 86841, 95689, 129560, 102538, 67143, 91585, 76012, 94665, 90209, 122932, 50053, 107455, 63543, 108396, 89138, 85927, 79587, 83561, 58366, 52844, 77288, 33492, 85133, 99083, 62086, 35681, 104152, 92883, 101754, 93337, 45078, 100845, 73815, 62042]),
  (3210341, [46475, 56104, 77120, 89063, 116310, 101735, 108683, 68739, 64479, 56700, 97079, 108711, 77170, 123691, 73966, 59093, 64503, 57300, 105745, 76543, 38555, 81032, 96452, 86033, 73758, 80688, 105549, 67188, 75004, 100878, 71781, 75008, 76583, 70549, 87157, 110189, 119783, 71264, 29077, 64604]),
  (3022854, [67385, 76335, 50113, 70546, 71279, 81357, 59283, 116406, 40168, 87898, 85631, 39687, 109017, 60636, 86955, 106190, 66180, 97837, 66796, 106133, 47075, 52608, 54755, 79191, 117291, 88709, 101078, 79807, 65273, 58248, 49215, 67354, 104254, 84980, 53808, 49695, 109881, 88435, 63494, 61871]),
  (3263690, [93776, 76072, 91086, 104547, 83143, 72055, 34067, 83973, 52153, 112957, 103010, 111039, 51592, 62686, 103634, 58272, 80164, 64713, 116939, 69183, 73302, 114258, 88046, 68151, 61807, 102696, 81578, 72049, 109947, 19228, 71795, 71478, 76352, 72139, 95581, 83735, 87430, 108634, 104517, 75906]),
  (2953500, [58031, 62918, 57533, 68445, 61231, 65341, 59634, 116142, 16255, 102481, 92362, 41085, 85224, 58627, 80588, 92664, 63368, 107314, 49462, 110613, 45943, 38770, 81823, 75552, 131922, 80021, 95251, 73520, 67887, 87414, 39612, 78550, 78597, 65577, 78275, 59993, 92924, 84558, 80106, 67887])
]
private def row6 : MatrixRow := [
  (3140288, [58829, 75563, 77666, 79954, 76923, 88024, 72139, 96082, 65969, 86947, 57540, 81220, 75538, 85692, 70664, 89298, 81906, 80810, 81819, 62109, 85988, 76880, 67000, 82041, 74643, 74427, 79779, 74270, 77290, 87519, 87032, 79846, 69047, 82552, 72281, 92723, 75924, 72083, 73318, 110953]),
  (3157141, [65514, 116510, 84506, 56970, 89940, 51255, 85760, 79413, 94241, 45738, 111033, 97090, 39634, 86016, 134766, 97336, 124100, 66693, 56408, 77111, 92349, 54454, 70109, 91985, 85573, 72914, 91484, 73006, 50938, 53694, 98258, 67003, 94706, 80948, 79761, 56314, 72577, 54752, 62046, 94236]),
  (2711794, [78238, 52192, 73368, 33980, 73950, 97017, 43222, 76218, 76900, 31055, 75680, 90133, 62993, 47960, 43893, 90271, 56121, 84089, 83313, 90661, 95877, 52317, 98438, 73555, 23690, 90299, 57672, 87347, 52739, 56688, 73428, 67282, 54816, 77778, 77292, 79946, 53192, 62254, 61743, 54187]),
  (2735234, [66024, 67157, 81237, 35493, 60289, 77601, 40976, 70500, 84893, 47215, 73468, 87371, 49503, 66858, 18548, 72842, 52859, 102947, 78192, 82988, 86303, 47098, 100576, 90379, 42505, 99449, 56760, 88547, 76047, 50846, 65902, 57564, 54260, 66109, 96909, 83509, 68741, 56798, 72248, 57723]),
  (3145977, [90048, 92921, 100710, 78767, 111344, 76877, 70257, 88312, 93565, 106366, 85679, 62002, 96973, 97795, 65552, 35356, 76750, 51595, 81978, 68582, 95996, 51701, 96865, 82615, 87297, 60936, 50421, 75877, 32359, 78021, 89535, 79802, 45617, 110637, 47680, 72976, 104325, 131172, 61378, 59338]),
  (3130514, [111857, 79147, 93463, 109163, 69058, 57620, 92104, 88161, 91902, 105498, 93506, 89740, 98704, 107670, 82784, 76751, 52698, 92703, 48985, 113350, 87587, 50801, 50313, 67076, 50112, 52888, 91468, 49312, 92641, 99135, 67394, 24949, 75008, 63520, 92460, 94794, 31933, 73533, 85238, 75488]),
  (3130203, [115417, 74344, 107218, 24090, 87576, 57088, 131286, 92487, 58617, 65996, 41227, 41771, 69786, 60693, 63877, 69554, 86432, 72209, 88897, 58520, 67063, 98718, 82702, 84917, 59220, 66785, 139665, 74488, 78720, 77128, 103540, 77414, 90163, 63362, 71791, 84635, 80197, 88690, 115371, 58549]),
  (3071665, [49548, 47888, 56637, 78082, 44188, 94784, 66241, 97018, 50410, 92977, 102487, 46742, 92605, 37484, 77171, 93102, 72208, 114982, 74399, 107062, 74690, 47573, 61098, 78289, 136763, 66597, 117993, 88840, 71173, 73769, 66407, 74729, 87176, 67848, 72043, 60216, 99465, 101898, 70261, 58822]),
  (3301198, [91787, 85353, 95882, 107391, 96322, 86123, 31014, 84925, 28123, 104504, 106867, 88227, 38043, 72738, 105675, 81637, 75585, 65346, 117037, 99608, 80268, 121288, 83797, 73681, 73064, 99286, 55569, 65196, 99960, 34073, 74101, 95202, 68032, 71857, 97709, 84647, 74941, 87994, 122356, 75990])
]
private def row7 : MatrixRow := [
  (3049012, [73932, 65719, 68584, 84767, 75915, 85936, 63861, 95713, 68273, 86381, 63674, 79975, 78400, 75180, 68211, 72847, 96679, 63545, 75967, 56331, 89434, 72534, 78706, 77213, 67553, 77687, 86904, 79141, 69255, 88411, 68777, 73370, 80793, 80961, 63323, 84630, 68344, 66771, 77059, 98256]),
  (3207715, [56845, 127845, 81196, 64482, 75638, 60749, 81180, 82029, 93562, 43920, 123176, 97635, 41141, 76522, 119199, 59242, 100528, 75462, 39042, 69320, 97188, 45955, 84870, 92498, 73464, 76901, 97145, 94282, 75566, 69549, 81986, 81705, 100527, 70758, 104746, 60605, 78317, 66309, 81594, 105037]),
  (2715692, [67832, 47426, 103150, 19583, 50052, 95726, 32684, 69895, 86527, 44461, 78859, 77839, 47124, 68127, 43963, 84195, 48192, 93699, 70435, 78331, 81773, 72507, 79017, 104699, 50726, 76518, 39556, 84858, 76275, 55049, 64792, 64275, 49976, 64644, 92874, 88311, 71133, 61804, 61650, 67155]),
  (3106013, [74688, 84484, 55385, 94869, 61542, 87895, 74323, 62544, 64050, 71359, 63017, 84692, 93920, 71243, 68636, 66207, 122603, 64483, 35126, 92725, 54374, 87615, 75489, 48866, 78256, 111889, 51206, 85733, 100049, 101942, 137427, 68437, 61949, 60700, 110526, 91284, 60098, 107441, 64441, 54500]),
  (2968610, [68337, 97464, 81368, 80968, 82010, 59402, 84337, 63219, 99467, 93053, 80247, 44504, 80083, 98392, 59898, 29714, 67052, 64936, 81775, 76973, 90296, 64855, 88971, 65310, 90080, 67635, 56434, 52717, 7477, 80182, 80193, 89355, 33077, 101612, 63040, 63994, 85395, 116394, 105461, 72933]),
  (3024634, [78104, 108164, 73467, 107151, 47053, 80916, 85317, 43741, 105157, 87946, 80345, 89146, 97972, 22614, 52794, 107745, 89800, 77963, 95150, 72328, 36519, 86867, 99268, 81470, 60011, 21482, 62519, 69039, 75912, 79246, 71740, 79132, 82971, 54079, 60752, 56317, 106148, 68169, 81660, 88460]),
  (3248722, [111520, 97861, 102113, 33916, 103174, 76794, 131368, 89599, 47230, 75258, 40624, 36541, 83466, 70508, 68566, 73182, 79350, 61819, 95109, 75110, 70660, 97429, 71224, 110447, 64753, 54327, 132599, 94350, 82265, 69853, 105092, 86008, 81639, 54472, 89794, 101373, 69353, 95474, 93617, 70885]),
  (3220416, [104011, 38785, 52537, 95168, 53188, 37080, 117362, 102455, 91796, 40701, 74656, 79205, 83380, 96646, 92133, 105490, 59308, 58944, 92396, 74611, 120750, 78224, 88892, 95745, 101573, 91326, 32913, 82201, 104594, 85139, 71847, 122874, 74585, 67617, 63456, 74186, 80576, 61490, 98323, 74253])
]
private def row8 : MatrixRow := [
  (3068472, [69721, 71788, 82235, 78089, 63283, 90179, 62537, 89768, 66718, 90837, 68105, 76835, 69987, 79107, 68807, 78052, 78562, 66267, 69250, 52026, 86667, 84853, 72171, 84608, 82801, 82087, 83563, 75559, 70471, 88130, 76068, 80371, 83290, 73286, 61004, 91735, 71646, 70230, 75376, 102403]),
  (3293816, [53239, 116789, 95015, 38264, 75410, 49716, 84905, 75676, 78525, 53393, 113390, 110913, 41689, 76698, 125482, 94142, 104490, 76207, 56000, 84894, 100533, 58932, 90389, 94623, 93801, 65007, 94499, 76083, 77663, 77811, 106865, 76125, 95991, 98911, 90831, 63758, 80859, 75016, 63445, 107837]),
  (3278230, [72590, 76686, 109301, 58290, 104509, 83564, 83379, 43779, 103469, 96803, 91479, 70681, 121701, 100302, 73921, 86234, 79065, 97270, 75188, 80947, 76338, 106210, 89283, 58808, 99435, 119143, 92342, 116065, 82631, 86727, 63711, 70932, 52460, 68248, 70080, 37914, 52218, 34558, 97184, 94785]),
  (3044814, [69379, 77079, 30680, 72302, 49850, 110662, 82034, 65970, 70490, 70566, 43582, 75648, 78462, 93282, 89844, 67936, 110694, 71972, 35781, 89124, 54707, 82721, 79323, 45864, 77623, 104485, 44403, 74537, 115232, 92090, 114118, 82755, 63748, 73964, 93517, 69549, 56072, 112114, 87023, 65632]),
  (3124598, [89370, 21125, 52393, 90738, 49861, 19166, 107267, 79222, 98518, 55852, 91136, 70580, 99693, 88613, 73978, 90650, 78344, 45477, 88445, 66730, 110637, 84462, 54370, 93365, 89469, 88280, 55166, 99835, 105669, 56380, 54974, 114445, 82668, 87184, 86036, 74908, 83715, 83950, 76261, 85666]),
  (2859888, [73858, 124259, 61209, 106197, 77060, 72586, 90219, 34296, 87815, 84847, 69066, 99059, 81977, 36773, 52129, 92904, 86313, 65311, 98100, 70571, 32762, 82640, 72842, 75069, 77441, 18157, 67827, 65600, 91929, 62205, 61260, 94324, 74793, 60050, 35660, 54340, 68169, 59404, 55832, 85035]),
  (3033827, [108185, 114357, 68649, 99779, 67459, 86246, 83052, 49366, 86866, 93989, 70541, 101202, 97591, 29855, 53485, 96616, 82500, 69795, 68551, 75474, 41719, 88685, 109655, 90570, 72782, 11403, 51109, 63851, 98451, 76121, 70850, 94809, 80739, 53896, 67851, 56324, 104800, 49869, 53842, 92943])
]
private def row9 : MatrixRow := [
  (3138813, [68454, 76580, 75824, 89464, 82652, 85550, 62744, 91717, 74234, 81225, 55260, 77697, 69933, 84412, 65696, 89847, 79820, 76619, 71923, 71510, 86033, 78633, 77980, 81112, 82635, 80443, 85967, 71746, 73332, 79685, 83787, 82688, 86320, 81093, 51182, 98578, 80083, 65183, 80472, 100700]),
  (3098060, [47106, 44812, 61847, 68409, 82827, 103286, 109280, 57374, 64784, 67776, 89888, 94510, 53911, 132479, 92882, 53736, 85655, 64894, 108420, 80159, 39354, 86476, 84480, 80381, 68124, 75636, 94982, 55427, 83893, 114999, 44260, 83696, 74393, 85704, 80649, 98012, 118029, 53954, 56052, 55524]),
  (3376869, [84796, 90400, 71894, 51697, 105551, 96176, 74324, 56969, 99817, 98516, 92792, 92244, 122406, 85317, 83242, 76201, 89363, 118004, 62574, 69758, 98025, 137757, 87508, 74112, 87770, 111985, 94041, 117763, 92638, 78072, 40227, 67594, 64849, 92162, 64687, 60837, 70756, 52183, 77627, 84235]),
  (3269205, [83719, 85243, 92802, 101831, 86982, 75193, 38922, 71945, 45471, 114534, 98953, 100709, 38744, 56983, 102967, 72987, 79508, 63113, 138722, 92463, 72044, 106884, 56563, 80335, 68113, 100207, 72856, 68885, 104717, 40527, 82272, 88997, 78557, 84955, 86115, 82887, 71330, 96238, 115513, 69419]),
  (3123358, [99297, 42438, 54397, 98715, 50903, 23832, 111203, 100301, 100545, 35739, 77382, 67490, 93218, 81445, 81156, 101514, 76638, 46038, 97358, 60948, 102547, 72322, 59707, 89405, 86027, 111032, 50212, 93668, 96021, 77924, 46862, 101652, 77497, 81569, 71578, 61242, 80405, 80126, 96275, 86730]),
  (3132876, [116126, 86457, 102488, 38059, 106789, 56868, 125450, 89065, 47058, 67217, 32476, 39914, 82916, 57681, 67557, 53186, 66294, 66900, 86747, 82059, 67126, 100375, 91570, 99227, 72132, 56497, 124206, 83563, 70411, 73832, 102553, 89720, 83582, 49215, 85353, 87349, 76349, 84074, 99752, 64683])
]
private def row10 : MatrixRow := [
  (3143578, [78383, 64847, 83625, 79937, 56748, 86018, 57703, 85066, 76567, 86704, 64624, 88485, 86674, 82563, 75128, 85968, 92013, 69586, 78154, 56558, 83524, 76543, 80073, 79452, 72760, 73731, 96384, 78278, 62505, 79431, 83832, 84294, 85225, 77471, 71057, 93315, 77032, 71500, 95869, 85951]),
  (3171410, [36246, 115156, 79709, 63969, 80357, 41974, 86843, 76653, 91450, 82728, 101820, 77041, 42023, 68900, 123363, 72222, 109479, 84514, 67367, 54195, 81702, 37758, 93012, 119620, 70023, 76493, 86328, 91881, 77814, 74222, 94652, 87517, 103926, 92701, 102572, 59392, 50598, 63963, 74672, 76555]),
  (3061990, [89010, 107850, 97190, 75149, 101118, 84134, 58425, 73619, 102130, 75487, 68553, 64028, 107288, 100244, 83846, 27259, 69948, 76789, 85839, 59271, 104656, 44782, 71546, 78519, 102844, 50771, 47412, 40030, 34369, 75333, 82026, 87290, 37729, 101712, 64944, 56798, 104102, 121688, 87123, 61139]),
  (3096882, [119144, 66367, 83826, 108691, 84362, 66630, 77393, 72306, 93499, 104598, 71059, 86742, 79094, 118577, 92290, 75056, 21608, 129901, 51852, 84877, 86324, 47280, 41573, 69757, 35025, 46179, 87920, 71316, 100595, 93158, 77389, 50771, 102559, 77541, 80316, 84599, 40876, 75813, 72278, 67741]),
  (3018640, [96779, 15702, 35778, 76882, 79281, 23875, 112465, 73048, 86738, 55435, 76221, 60688, 94067, 70263, 84371, 95760, 69703, 48553, 96321, 46927, 111119, 82138, 69624, 58458, 105919, 79059, 33557, 73290, 93910, 64738, 71680, 93869, 97564, 85853, 83562, 77762, 73384, 80087, 79461, 104749])
]
private def row11 : MatrixRow := [
  (3193413, [71704, 69974, 89485, 82488, 58289, 95395, 66300, 86198, 84380, 90738, 69784, 68345, 75600, 89589, 74625, 91449, 85670, 73172, 75488, 62921, 83961, 82133, 81352, 91194, 78627, 74606, 81514, 81498, 71738, 80389, 82503, 83096, 85293, 72788, 63713, 107061, 78668, 73543, 88940, 89202]),
  (3090103, [72537, 80377, 50668, 103524, 58864, 103931, 64556, 63158, 98664, 40551, 28894, 75380, 79873, 68666, 87680, 54938, 80910, 84127, 38459, 77377, 43505, 89093, 64962, 51018, 97210, 106330, 61497, 101543, 99523, 85939, 144003, 75131, 84331, 89653, 110129, 88166, 67882, 95212, 69022, 52820]),
  (3072949, [88729, 122479, 60718, 82286, 81682, 76454, 70273, 65660, 95313, 96533, 74123, 52171, 82851, 103893, 62702, 33788, 54756, 81151, 85408, 70969, 104215, 67023, 74365, 80230, 94438, 74401, 52296, 67179, 0, 85652, 78530, 100557, 50990, 91128, 68956, 64855, 91881, 137943, 69162, 77209]),
  (3341773, [93395, 67021, 92418, 110025, 96084, 90856, 62852, 93904, 65242, 134142, 76524, 110925, 29245, 57414, 104516, 71737, 67143, 74016, 115816, 97131, 74163, 84576, 63826, 65020, 60090, 105653, 82593, 80733, 107779, 22239, 93515, 87941, 75314, 93786, 79668, 61222, 113497, 91652, 101661, 86439])
]
private def row12 : MatrixRow := [
  (3092098, [81827, 74160, 66388, 84083, 84667, 83849, 57616, 88896, 84509, 89617, 69799, 67807, 73569, 78060, 73324, 63988, 78470, 57238, 68919, 79870, 85849, 76960, 87204, 74529, 78847, 78754, 89790, 71397, 83405, 89163, 78146, 88260, 78606, 74075, 62185, 84553, 76070, 50681, 79352, 97616]),
  (3162736, [40488, 117438, 105951, 77116, 71390, 49751, 96606, 80789, 46158, 56416, 91963, 86551, 47847, 67733, 124880, 63515, 106996, 85047, 35019, 94936, 119879, 83646, 97893, 79931, 60741, 66568, 63337, 88029, 75161, 103303, 76351, 78770, 112590, 88056, 70842, 54821, 81873, 66714, 68939, 78702]),
  (3420731, [77888, 95055, 100322, 44427, 106687, 97898, 89964, 52775, 92421, 96136, 90808, 99207, 122196, 85404, 75285, 89834, 82750, 118956, 95079, 71656, 92239, 107772, 85041, 55415, 104767, 128834, 81948, 126348, 76132, 104351, 56816, 50098, 53272, 83994, 73138, 60919, 44405, 52218, 85495, 112781])
]
private def row13 : MatrixRow := [
  (3129379, [70922, 67372, 73852, 74402, 96643, 68462, 53265, 91799, 86225, 85853, 65152, 69173, 69048, 76420, 75654, 84400, 75365, 75594, 77429, 76523, 78086, 85041, 79443, 73857, 79579, 75721, 76883, 72942, 79477, 95414, 88086, 84266, 81844, 70720, 68562, 92136, 96990, 65036, 70994, 100749]),
  (3143914, [53352, 44279, 104150, 75615, 84021, 133331, 118390, 59933, 73471, 43302, 105161, 103085, 59433, 112881, 75456, 53559, 84614, 51865, 99914, 69681, 41422, 71848, 66362, 71674, 86379, 89538, 81428, 49680, 67249, 111879, 42186, 65088, 85896, 100012, 90096, 122091, 114401, 61941, 52526, 66725])
]
private def row14 : MatrixRow := [
  (3105607, [67173, 84140, 81875, 105482, 62901, 79741, 70492, 86576, 79157, 75484, 66243, 71777, 93929, 71907, 71021, 80840, 83290, 74908, 87303, 58379, 78348, 75533, 71597, 78599, 69678, 81551, 98442, 83170, 73658, 69583, 66898, 90463, 74794, 87113, 74959, 90543, 59682, 82778, 69748, 75852])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77823 (40 * (77823 * 77823)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77823 (40 * (77823 * 77823)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 77823 (40 * (77823 * 77823)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x011e3ff : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011e3ff : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011e3ff : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011e3ff : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011e3ff : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011e3ff : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 77823 40 certificate certificateShape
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

end Mask11E3FF

namespace Mask11FFE3

private def points : List Nat := [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 1, 5, 6, 7, 8, 9, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 2), (1, 3), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [4092, 900, 166], [-12251, -4142, -4067], [-5899, -1117, 231, 1836], [7146, 7747, 1424],
  [6429, 4274], [-2601, -5711], [7957, -5488], [-372, -2840, -1125, 8113, -2376],
  [-551, 1175, 2368, 760, -5196], [-1087, -3911, 113, -9386], [-3919, -2213, 7160], [],
  [76, 894], [6403, 5600, 3866], [3961, 2674], [-2880, -6893],
  [6146, -4254], [-14877, -4009, -2897, 5026], [-194, 1666, 3722, 48, -5510], [2425, 708, -1881, 1893],
  [-6721, 835, -91], [4245, -5857, -3969], [], [],
  [-2369, -1197, 2296, 5668, -48], [97, 2211, 4679, 1816, -12805], [6660, 3022, -3879, 6335], [-4494, -8697, 1428],
  [5692, -2191, 13793], [-891, -2118, 643, -5578], [-8786, 817, 2516], [-3852, -2297, 7101],
  [8706, 1788, 737], [], [], [],
  [4088, 1613, -3001, 3739], [-6274, -12147, 1239], [3151, -3372, 6322], [-193, -3143, 188, 9300, -3091],
  [-7702, 1271, -2414], [6230, 2220], [3603, -5605, -3741], [-7273, -2430, -2499],
  [], [], [], [],
  [2758, 948, 7068], [11458, -8875, -6960, 17491, -9691], [-1864, 4048, 9003, -1550, -5625], [9803, 3283],
  [11240, 1652], [-1096, 261], [75, 132], [],
  [], [], [], [],
  [352, 236, 881, 1974, -7533], [9082, 3257, -5760, 7463], [9043, 1275], [-9944, 2460],
  [], [], [], [],
  [], [], [], [],
  [-2888, -5660, 1349], [-11946, 2589], [-1831, -5904, 14, -13967], [],
  [], [], [], [],
  [], [], [], [],
  [-1883, -1082, 3449], [6223, -8191, -5356], [7723, 1640, 658], [-8223, -2255, -1286, 2831],
  [], [], [], [],
  [], [], [], [],
  [812, 52], [-9574, -2969, -3438], [6131, 6048, 2340], [],
  [], [], [], [],
  [], [], [], [],
  [-5781, -1615, -720, 1954], [7543, -5590, -4856, 10634, -6485], [], [],
  [], [], [], [],
  [], [], [], [],
  [-475, -2288, 45, -5079]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-8105, -12430, 6365, 9655, 10060, 17183], [-9863, -18166, -6810, 9889, -6162, -1287, -12978], [-1469, -12754, 8978, 17487, -2925, -11780, -9333],
  [], [], [], [],
  [], [], [], [],
  [13283, 13663, 18560, -5427], [-16487, -5020, 4645, 18529, -6578], [-11128, -20115, -5073, 6098, -8707, -1586, -10552], [-24589, 5711, -5308, 5465, -3354],
  [], [], [], [-2696, -3069, -21326, 6628, 14758],
  [1338, -8883, 9275, 17759, -2719, -14119, -7640], [], [], [],
  [-11257, -14245, 4323, 7126, 11143, 17978], [-16729, -5682, 4953, 18967, -7264], [-10907, -18396, 342, 9703, -7712, 1499, -14111], [2516, -8730, 7304, 19136, -2657, -13577, -7209],
  [], [], [], [-3012, -2929, -21932, 7207, 14885],
  [], [], [], [14179, 14367, 19058, -5684],
  [10817, 16389, -18463, -1090], [-18445, -5514, 5446, 20803, -8717], [-2954, -4334, -20836, 4866, 15925], [2827, -9997, 7441, 18912, -2645, -11813, -7564],
  [], [], [], [],
  [], [], [-10995, -21961], [-6103, -8915, 15, 25516],
  [11311, 17939, -19994, -638], [], [-3157, -3827, -19686, 4925, 15080], [1952, -8298, 9213, 18565, -3715, -14424, -8128],
  [], [], [], [],
  [], [23748, 4146], [-26122, 5459, -5008, 6854, -3264], [-6238, -8755, 100, 25162],
  [], [], [-2355, -2729, -20486, 7410, 13012], [-1755, -12599, 6046, 18544, -2699, -11969, -8453],
  [], [], [], [],
  [3015, -1453, 9667, -24349], [-8412, -11419, 8144, 10736, 11996, 16325], [3186, -1688, 9264, -25478], [-10807, -18387, 204, 8542, -7988, 1386, -13618],
  [-25305, 5168, -4510, 5636, -2051], [-6511, -7756, 134, 23502], [10019, 15720, -17993, 432], [-17042, -4498, 5533, 18666, -8147],
  [], [], [], [],
  [12732, 12938, 16906, -5000], [-7445, -12552, 5614, 10215, 11592, 17591], [-16762, -5303, 4507, 18884, -5918], [-10701, -19185, -6542, 9015, -7251, -1652, -11899],
  [-27146, 4884, -4138, 5823, -1752], [-6533, -8516, 60, 25137], [10898, 16686, -19010, -347], [3685, -9139, 8407, 19776, -3890, -13286, -7772],
  [], [], [], [],
  [], [-2520, -10066, 7726, 14767, 13577, 16690], [2918, -1647, 10174, -25874], [24224, 4467],
  [-10402, -21546], [13029, 13151, 16989, -5076], [-11279, -18128, -107, 9017, -8201, 727, -12267], [-25933, 6034, -5670, 6373, -3910],
  [], [], [], [],
  [], [], [], [],
  [], [-6894, -10909, 6819, 10994, 12240, 16083], [2776, -1822, 8839, -25390], [-10660, -18047, -2104, 8825, -7559, 176, -12476],
  []]
private def w2 : List Nat := [44119, 71527, 78972, 76884, 80635, 79640, 75584, 76293, 86238, 77250, 77446, 0, 44959, 80308, 78233, 71756, 74710, 69011, 80248, 79689, 80852, 81333, 0, 0, 42775, 73022, 77617, 78444, 71266, 79204, 79736, 74054, 73697, 0, 0, 0, 42884, 74340, 83745, 76090, 80492, 77634, 77867, 76598, 0, 0, 0, 0, 42076, 47573, 80404, 81909, 72803, 89598, 89839, 0, 0, 0, 0, 0, 41918, 72687, 82258, 77399, 91378, 90942, 0, 0, 0, 0, 0, 0, 42889, 74725, 70399, 87145, 85123, 0, 0, 0, 0, 0, 0, 0, 44167, 72727, 79089, 78760, 0, 0, 0, 0, 0, 0, 0, 0, 44966, 74534, 79326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42980, 69931, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43435]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 1, 5, 6, 7, 8, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 8), (3, 9), (4, 10), (5, 11), (6, 7), (7, 13), (11, 12), (14, 1)]
private def A3 : List (List Int) := [
  [-1678, -1632], [-558, 1046], [-8261, -4761, 3221], [1385, 825],
  [788, -978], [4299, -6547], [6385, 10862, -9082], [-7110, 7671, 7605, 10733, 10789],
  [-7783, -10889, -12216, -451], [-8192, -572], [], [649, -845],
  [4899, 3396], [1043, -1474], [3834, -5663], [8523, 17049, -14858],
  [-16161, -10049, 7604], [5265, 2292, -7873, -13373], [-5478, 5217, 5762, 7210, 7332], [],
  [], [], [-2088, 1362, 2282, 2983, 2388], [3100, 1579, -5323, -9699],
  [10582, 464, 1375], [1728, -7129, 8820], [-7208, -9309, -11335, -557], [10299, -5679, -3189],
  [3608, 1352], [-2258, -2632], [], [],
  [], [6861, 180, 804], [2039, -6900, 8810], [-5862, -8411, -8902, -509],
  [-6324, 6198, 6811, 8838, 8928], [-3539, 648], [12232, -5499, -2494], [-270, 405],
  [], [], [], [],
  [-2453, -2905, -4005, -169], [-5539, 4077, 6064, 7170, 6447], [4282, 2040, -5891, -9915], [-1563, -2818],
  [-2599, 440], [-1589, 2945], [], [],
  [], [], [], [2428, 743, -3724, -6583],
  [14349, 319, 1527], [-811, 1494], [-416, -666], [],
  [], [], [], [],
  [], [], [2699, -6323, 7683], [753, 111],
  [872, -1768], [], [], [],
  [], [], [], [],
  [], [-7788, -502], [], [-11717, -6974, 5354],
  [], [], [], [],
  [], [], [], [],
  [], [8181, 16248, -14270], [], [],
  [], [], [], [],
  [], [], [], [4188, -1967, -1206]]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-7786, 15041, -12515, -5803, 18601], [1011, -13002, -5339, 7363, 5201, 27012, 3398], [],
  [], [], [], [],
  [], [], [], [-1997, -25044, -12411, -7713, -3496],
  [-7554, 13730, -12127, -6239, 18203], [-13615, 2518, -7499, -24409], [], [],
  [], [15558, 13129, -12479, -9535, -7178], [222, -10686, -4026, 7420, 6705, 21503, 5997], [],
  [], [6551, -22901, 12732], [-2124, -23758, -11908, -7234, -3396], [-7598, 14353, -12404, -4710, 17586],
  [-1155, -10128, -5693, 8777, 4493, 20910, 6561], [], [], [],
  [15430, 12739, -12244, -9537, -7496], [], [], [29129, -5518],
  [12632, 17750, 12600, 9117], [-4393, -23204, -13025, -5482, -2770], [16129, 13465, -12593, -9797, -7517], [-30, -9211, -719, 13556, 5824, 20318, 8962],
  [], [], [], [],
  [], [], [630, -7004, 13280, -14848], [10924, 15952, 10891, 9093],
  [], [15707, 12842, -11763, -9762, -7630], [176, -11846, -6339, 5191, 5176, 23726, 3260], [],
  [], [], [], [7334, -11938],
  [-9991, 927, -1596, -16077], [2503, -9490, 13831, -12492], [], [],
  [14931, 12871, -12216, -9229, -6837], [-677, -9955, -4476, 7511, 6638, 19306, 7147], [], [],
  [], [-12030, -19147, 4601], [6496, -22711, 12642], [-10262, -16391, 3943],
  [-6994, 14696, -10878, -4204, 15756], [-11686, 2245, -5593, -20724], [2142, -11444, 18164, -18148], [12333, 18754, 12481, 10814],
  [-4204, -24380, -13457, -6140, -3170], [], [2071, -12377, -1285, 9972, 6021, 26007, 4320], [],
  [-8846, -13784, 3096], [7462, -11996], [-12906, 1099, -3981, -21342], [1654, -9848, 16844, -17418],
  [12473, 17241, 12010, 9362], [-1204, -24726, -11810, -8113, -3582], [-8142, 16213, -12533, -6608, 19066], [],
  [], [], [], [],
  [], [], [], [],
  [], [6718, -23280, 12937], [24386, -4461], []]
private def w3 : List Nat := [44725, 68877, 76787, 81138, 84095, 94617, 89853, 64166, 89678, 75470, 0, 44942, 76035, 82384, 79405, 62040, 76815, 86832, 100210, 77153, 0, 0, 43695, 77581, 76668, 77788, 70188, 80117, 87302, 82923, 0, 0, 0, 42611, 73720, 75593, 70995, 89233, 76353, 76040, 0, 0, 0, 0, 43472, 70753, 78735, 79738, 85415, 119439, 0, 0, 0, 0, 0, 41815, 77388, 81027, 78420, 110184, 0, 0, 0, 0, 0, 0, 39684, 77925, 75134, 93375, 0, 0, 0, 0, 0, 0, 0, 41954, 70507, 71545, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 62542, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43856]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 7 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 1, 5, 6, 7, 8, 9, 13, 14]
private def I4 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 9), (3, 10), (4, 11), (5, 7), (6, 8), (10, 12), (11, 13)]
private def A4 : List (List Int) := [
  [], [], [-2065, 532], [2387, -2653],
  [1866, -4108], [2396, -4564], [1100, -268], [7375, -15184, -4545, 6865],
  [2765, -12097, 13019, -14221, -2027], [], [], [2160, -2406],
  [1437, -3369], [1837, -3648], [953, -88], [-1729, 441],
  [2931, -11932, 12469, -12985, -2052], [19649, 8944, -9972, 8788], [], [],
  [3720, 1939, -1693, 1879], [6085, 5954, -1644], [633, -8757, -4013], [4608, -7254, -2311, 3640],
  [2244, -6871, 7783, -6729, -2893], [208, -1606], [786, -2023], [],
  [], [], [698, -3891, -1796], [3917, -9728, -2769, 3979],
  [715, -4785, 5066, -5731, 1362], [7911, 3504, -3838, 3789], [348, -883], [-4636, 1170],
  [], [], [], [],
  [1479, -3395, 4049, -2445, -2123], [10327, 4295, -6034, 3782], [6215, 5949, -1462], [-6823, 1723],
  [-4427, -2005], [], [], [],
  [], [], [4066, 3883, -735], [873, -10522, -5464],
  [-4301, -2431], [2125, 4430], [], [],
  [], [], [], [],
  [3356, -5251, -1479, 2106], [2363, 5366], [-29, -3046], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-6115, -7538, 7672, -9463, -19225, -21272, -8741], [], [],
  [], [], [], [],
  [], [], [17150, 12309, -11169, 7026], [-2601, 3383, 14830, 19921],
  [], [], [], [-14384, 5154, -7993, -19342, 8692],
  [-5072, -7312, 5949, -10128, -13421, -17685, -8845], [], [], [-769, -24161, 519, 11215],
  [18878, 12749, -11934, 7481], [-4747, -5316, 7775, -5779, -16890, -16386, -7458], [], [],
  [], [-13747, 6449, -7974, -19400, 8378], [], [],
  [-8027, -18143, 8285, -13980], [-601, -21834, 431, 10272], [-12983, 7264, -8208, -18921, 9225], [-4583, -7183, 8739, -8945, -12946, -17097, -10712],
  [], [], [], [],
  [], [2650, -23720, -10106, -7186], [-8729, -17315, 7656, -14521], [],
  [-13995, 6488, -7746, -19506, 8858], [-5388, -5941, 4239, -7982, -16843, -17377, -5611], [], [],
  [], [], [-2754, 3644, 14836, 20959], [1844, -22632, -9040, -6961],
  [], [], [-13161, 6261, -8138, -18514, 9300], [-4768, -4719, 6543, -4764, -17873, -17577, -4384],
  [], [], [], [-480, 2099],
  [], [2721, -23287, -9744, -7099], [-8918, -16942, 7408, -14663], [-680, -25199, 556, 11462],
  [19878, 13960, -12728, 8027], [-2394, 3814, 14993, 20584], [], [],
  [], [-141, 2033], [-2304, 3934, 16630, 20594], [2301, -23914, -10057, -7226],
  [-9779, -17027, 7223, -15436], [-1084, -22297, 148, 11498], [17079, 11789, -11075, 6699], [-5537, -7239, 9044, -8674, -17669, -20055, -9821],
  []]
private def w4 : List Nat := [45000, 62943, 88784, 83842, 86097, 82498, 85923, 102129, 93504, 0, 45000, 87726, 83463, 90025, 87680, 87550, 96034, 87651, 0, 0, 43798, 78537, 78750, 78026, 72260, 85116, 83691, 0, 0, 0, 44056, 73142, 77963, 77765, 88132, 82330, 0, 0, 0, 0, 42969, 73050, 80796, 79166, 85019, 0, 0, 0, 0, 0, 43392, 75026, 77957, 87264, 0, 0, 0, 0, 0, 0, 42725, 84841, 89625, 0, 0, 0, 0, 0, 0, 0, 45000, 67452, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 7 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 1, 5, 6, 7, 8, 9, 12, 13]
private def I5 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 10), (3, 11), (4, 7), (5, 8), (6, 9), (9, 12), (10, 13)]
private def A5 : List (List Int) := [
  [], [], [1596, 1263], [1355, 4530],
  [1341, 1567], [1071, -4830], [-3920, 3920], [-16938, 5562, -483, -4226],
  [13923, -12405, 732, 2826, 6641], [], [], [1105, 2762],
  [1769, 1190], [2324, -10450], [-3496, 3510], [1821, 974],
  [15838, -13851, 922, 2376, 7337], [9468, -7608, -17215, 7744], [], [],
  [936, 6048, 4581], [7825, -8093, 3692], [-10016, 4304, -559, -3277], [9211, -4921, 406, -621, 2600],
  [4912, -5036, -9317, 3472], [-3008, -3110], [1811, -2737], [],
  [], [], [-5362, 1616, -264, -1273], [10178, -8208, -201, 3733, 5037],
  [5411, -3477, -9027, 4512], [1077, 7041, 4987], [1990, -2927], [-2115, -1239],
  [], [], [], [],
  [3146, -1777, -4678, 2516], [792, 9149, 6446], [7202, -7083, 3209], [-5496, -3189],
  [61, 91], [], [], [],
  [], [], [3506, -3423, 1653], [-12311, 3568, -566, -2806],
  [412, 432], [-2542, -128], [], [],
  [], [], [], [],
  [3752, -3031, -268, 2031, 1840], [-2579, 449], [-2683, -2760], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [21032, -5298, 5596, -11869, -7669, -14913, -12275], [], [],
  [], [], [], [],
  [], [], [450, 28337, 1116, -3172], [23397, -10951, 3113, -5773],
  [], [], [], [19692, -2743, 10358, -6071, -13612],
  [15325, -5739, 1701, -14093, -3392, -12727, -11341], [], [], [-6427, 7735, 17929, 18001],
  [-2065, 24476, -359, -2538], [18508, -4829, 3580, -10229, -5368, -11928, -8990], [], [],
  [], [19212, -2159, 10457, -6130, -13310], [], [],
  [-2378, 22143, -9109, 6956], [-7361, 6846, 15019, 18655], [18807, -2237, 11229, -6811, -13242], [14744, -5645, 2624, -13519, -3601, -13178, -12314],
  [], [], [], [],
  [], [-1636, -4810, 10260, 22775], [-2999, 23579, -9566, 6842], [],
  [20251, -2923, 10329, -5942, -13877], [17932, -4162, 5254, -8544, -6400, -12303, -9817], [], [],
  [], [], [24031, -12619, 500, -1618], [-680, -2629, 12100, 23183],
  [], [], [20114, -2998, 10433, -5924, -13652], [17176, -4569, 5314, -9723, -6067, -12785, -11314],
  [], [], [], [2452, 4627],
  [], [-2269, 23505, -9586, 7464], [-6042, 7150, 16685, 16744], [1097, 25275, 1295, -2844],
  [22419, -11943, 311, -1364], [-2137, -5943, 9896, 23452], [], [],
  [], [3389, 4807], [-1092, -3632, 10640, 21920], [-2930, 22227, -9036, 6384],
  [-7035, 6683, 14638, 18189], [-2542, 26820, -454, -2808], [22586, -11279, 1989, -3901], [20919, -5945, 4757, -14115, -6961, -15857, -13484],
  []]
private def w5 : List Nat := [45000, 66275, 79067, 81550, 88419, 86287, 81482, 101829, 99980, 0, 45000, 84039, 89276, 80538, 83607, 85224, 94846, 93075, 0, 0, 42077, 76219, 78176, 77943, 74009, 83801, 89057, 0, 0, 0, 43345, 70624, 75176, 81326, 87054, 88447, 0, 0, 0, 0, 42934, 77296, 77188, 85490, 88035, 0, 0, 0, 0, 0, 43662, 73025, 87621, 82982, 0, 0, 0, 0, 0, 0, 43456, 85266, 86433, 0, 0, 0, 0, 0, 0, 0, 45000, 61173, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 7 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 1, 5, 6, 7, 8, 9, 11, 12, 16]
private def I6 : List (Nat × Nat) := [(0, 6), (1, 2), (2, 11), (3, 7), (4, 8), (5, 9), (6, 10), (8, 12), (9, 13), (13, 14)]
private def A6 : List (List Int) := [
  [], [], [358, 300], [-342, -226],
  [-1325, 4677, 8603], [-148, 1218], [-72, -400], [8439, -4580, 579, 7068],
  [-142, 6610, 5554, 4483, -4288], [-13107, 2956, 15578], [], [-509, -6270],
  [805, -233], [-2764, 4009, 7274], [31, 1765], [-204, -2737],
  [-349, -257], [299, 10319, 9136, 6307, -6398], [-1652, -4559, 8476, -9537], [1385, 4850, -6468],
  [], [], [5691, -199, 1801], [7583, -4171, 264, 6938],
  [1583, 8244, 5751, 4483, -2995], [-643, -3457, 6628, -6622], [3432, 2610, -5037], [-4292, 2354, 7107],
  [1393, 7293, -8478], [], [], [],
  [], [-547, 1850, 1029, 2227, -2298], [-2509, -1194, 5821, -6031], [2111, 1575, -2867],
  [8465, -435, 2740], [1737, 3427, -5177], [-3815, 1056], [1901, -1347],
  [], [], [], [],
  [1671, 1192, -1938], [8236, -1353, 2314], [6389, -3837, 806, 4424], [-1464, -78],
  [-2379, -1418], [1674, 872], [], [],
  [], [], [], [2922, -1939, 174, 2606],
  [-739, 4638, 3841, 4438, -3624], [-996, 201], [-1515, -1683], [-4445, 456],
  [], [], [], [],
  [], [], [-184, -1437, 2848, -2866], [-3634, -4097],
  [-13832, 2812, 16037], [], [], [],
  [], [], [], [],
  [], [1800, -1272], [1924, 849], [-414, -3994],
  [], [], [], [],
  [], [], [], [],
  [-4491, 339], [], [], [],
  [], [], [], [],
  [], [], [], [-615, 2063, 3346]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [13137, -22438], [-19861, 16684, 7286, 3201, 11015, -3652, 2283], [],
  [], [], [], [],
  [], [], [], [-19319, -20213, 1722],
  [-3150, -18897, 19797, -6524, 4330], [13687, -637, -15812, -4302, -19124], [], [],
  [], [1530, 22979, 9139, 288, 11470], [-16030, 14351, 11730, 5420, 8729, -2185, 3451], [],
  [], [], [-11829, -4361, 17582, -17264], [-1572, -15898, 21121, -6277, 3802],
  [-19380, 13167, 11061, 2380, 9759, -2810, 3825], [], [], [],
  [1705, 23389, 9572, -62, 11778], [], [], [],
  [-1601, -17065, 20843, 5835], [-11248, -3685, 16837, -15902], [2983, 25522, 5299, -2931, 9597], [-16345, 15267, 11325, 5615, 8917, -2906, 2932],
  [], [], [], [],
  [], [], [-5708, -3305, -24240, -10254], [-759, -15867, 21813, 6280],
  [], [1764, 22975, 9543, 627, 11648], [-13917, 20973, 8226, 9211, 9795, -2753, 387], [],
  [], [], [], [],
  [17720, -1242, -13187, -6666, -18148], [-5398, -3222, -25240, -11079], [], [],
  [3352, 25080, 5966, -2208, 9715], [-20416, 12466, 11419, 1711, 9860, -3164, 4255], [], [],
  [], [], [12739, 7117, -15769], [-19544, -19427, 2612],
  [-11113, -4428, 15929, -14582], [-3649, -18777, 18303, -4577, 6148], [17132, -1345, -12453, -6348, -16395], [-5703, -3733, -24817, -9897],
  [-1576, -15860, 18530, 4810], [], [], [],
  [-14077, -10532], [14606, 8179, -18528], [-373, -13645, 19967, 5677], [-11681, -3523, 17575, -17355],
  [-1942, -17055, 20969, -4189, 6287], [15754, -1181, -13624, -5379, -16781], [-5540, -2841, -23256, -10437], [-20014, 15706, 10808, 3661, 10919, -3187, 3085],
  [], [], [], [],
  [16212, 9153, -20733], [-19427, -19076, 2784], [14576, -25371], [],
  [-14506, -11243], [-2804, -18685, 20508, -5568, 5362], [16235, -1061, -13855, -5815, -18045], []]
private def w6 : List Nat := [45000, 76198, 78976, 81684, 77003, 83112, 76830, 89795, 98889, 65037, 0, 43021, 78864, 78408, 86020, 81243, 80024, 68150, 79507, 77398, 0, 0, 43215, 74107, 73914, 77714, 81662, 85801, 82787, 81176, 0, 0, 0, 44246, 78269, 81335, 77015, 79939, 81269, 82274, 0, 0, 0, 0, 44599, 71761, 77456, 81917, 80044, 77014, 0, 0, 0, 0, 0, 44042, 74972, 81932, 82456, 119001, 0, 0, 0, 0, 0, 0, 44077, 87473, 62751, 103158, 0, 0, 0, 0, 0, 0, 0, 44755, 73960, 77327, 0, 0, 0, 0, 0, 0, 0, 0, 43985, 79195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44207]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 7 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 1, 5, 6, 10, 15, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 7), (1, 8), (2, 12), (3, 13), (7, 14), (12, 0), (13, 1), (14, 2)]
private def A7 : List (List Int) := [
  [74, -483, -155], [2896, -17410, -1057], [1511, 2155, -1994], [11155, -9859, -3582],
  [185, -1252, -202], [-443, -389, 29], [-3207, -19575, -9253], [-265, 1730, -3233],
  [], [], [11065, -9434, -3730], [1162, -552],
  [-9579, -15867, 10146], [-2952, -15813, -7049], [], [15613, -7194, 7146],
  [], [], [-47, 381, -2], [-8127, -13407, 8345],
  [-2439, -3088, 292], [479, 845, -181], [18441, -8895, 8480], [-400, 548, 277],
  [], [], [], [],
  [-3104, -16825, -7502], [14527, -6426, 6294], [], [3349, -20128, -1122],
  [], [], [], [],
  [141, -21, 16], [-14, 90, 406], [3099, -19176, -543], [238, 390, -355],
  [], [], [], [],
  [], [-142, -311, 225], [12178, -9716, -4329], [-751, 1892, 600],
  [], [], [], [],
  [], [], [60, -273], [-8500, -14433, 8921],
  [], [], [], [],
  [], [], [], [381, -507, 73]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [-2002, -2570, -15814, -10036, -2382, -9409, -18657], [-8129, -22501, 6463], [22057, 12595, 4003, 4095, 8275, 7407],
  [13430, -15919, 6340], [], [], [],
  [], [18836, 6115, 8146], [-6643, -4763, -14551, -15196, -1089, -12068, -15761], [-7897, -16487, 4950],
  [21470, 12511, 4528, 4623, 8300, 8568], [-6966, -7908, 14451], [], [],
  [], [], [], [-2574, -3595, -15038, -10339, -1707, -10031, -18440],
  [-7416, -15644, 4651], [25067, 14400, 4594, 5245, 8234, 7682], [13361, -15929, 6248], [],
  [], [], [], [15685, 5288, 6568],
  [-1826, -3241, -15333, -9987, -2245, -9499, -18796], [-5491, -16027, 5505], [22528, 12502, 3679, 2802, 7786, 7720], [-6979, -8080, 14703],
  [], [], [], [],
  [], [], [-2322, -3752, -15052, -10696, -1885, -10313, -18231], [-6561, -18781, 6619],
  [22144, 12712, 4255, 4677, 6973, 7657], [], [], [],
  [], [], [21778, 7505, 8916], [2190, -2787, -16678, -6999, -3445, -8500, -21933],
  [-8418, -17486, 5137], [11034, -13580, 5213], [], [],
  [], [], [], [],
  [-2320, -2573, -15742, -9345, -1412, -10128, -18806], [21824, 13073, 4706, 6217, 7373, 6568], [-8107, -9171, 16249], []]
private def w7 : List Nat := [44985, 80670, 79370, 92207, 80054, 79796, 65337, 79259, 0, 45000, 92736, 69360, 81808, 81649, 74765, 84735, 0, 0, 44991, 80663, 78949, 79814, 64937, 80164, 0, 0, 0, 45000, 86039, 83422, 74756, 83262, 0, 0, 0, 0, 44998, 80030, 80967, 79712, 0, 0, 0, 0, 0, 44990, 90260, 79499, 0, 0, 0, 0, 0, 0, 44996, 81297, 0, 0, 0, 0, 0, 0, 0, 44978]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 7 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 1, 5, 9, 14, 15, 20]
private def I8 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 13), (6, 12), (11, 14), (12, 1), (14, 3)]
private def A8 : List (List Int) := [
  [62, 757], [], [9626, 932, 15230], [-14608, -2985],
  [1603, -2012], [9, 415], [-2181, 2281], [],
  [], [], [13640, 1305, 21604], [10291, -9612, -29366],
  [], [], [], [],
  [1724, -1859, -6451], [3550, -4779], [], [-2685, 2841],
  [-955, 136], [], [], [],
  [], [], [], [-1794, -6020],
  [], [], [], [],
  [], [-1051, -5061], [-7004, -1060], [],
  [], [], [], [],
  [3827, 387, 6057], [6646, -6458, -19339], [], [],
  [], [], [], [],
  [-242, -38]]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [8328, 22150, -15283], [14228, 15755, -17907, -4250], [-6246, -20489],
  [], [], [], [],
  [4318, 23704, -7722], [-9168, -17277], [16352, 16055, -16810, -3136], [19104, -16993, 2840],
  [], [-6552, -21494], [], [],
  [8266, 21439, -14893], [19109, -16784, 2420], [], [],
  [], [], [], [22642, 144],
  [21918, 211], [], [16106, -15073, 3920], [18733, 20117, -21990, -4934],
  [], [], [], [],
  [], [7108, 18533, -13142], [4107, 22906, -7219], [-8067, -14624],
  [], [], [], [],
  [], [], [4113, 21248, -6937], [15977, 16021, -17104, -3297],
  []]
private def w8 : List Nat := [44970, 97059, 62847, 76249, 95645, 80313, 80032, 0, 45000, 86910, 87275, 66965, 87992, 100872, 0, 0, 42596, 92980, 94901, 90900, 82465, 0, 0, 0, 45000, 56823, 90316, 92392, 0, 0, 0, 0, 45000, 104716, 91665, 0, 0, 0, 0, 0, 42425, 56236, 0, 0, 0, 0, 0, 0, 44996]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 4 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 1, 8, 9, 13, 20]
private def I9 : List (Nat × Nat) := [(0, 9), (1, 10), (5, 12), (6, 13), (10, 14), (14, 4)]
private def A9 : List (List Int) := [
  [], [], [-17825, 14994], [284, -16494],
  [7030, 3199], [], [], [],
  [367, -21615], [], [], [-9984, 28235],
  [], [], [], [],
  [], [], [], [],
  [], [2771, 1227], [], [],
  [], [], [], [],
  [-3532, 9510], [-9092, 7645], [], [],
  [], [], [], []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [-10466, 30218], [8899, 24353], [],
  [], [], [], [],
  [-23232, 1532], [], [], [],
  [], [10994, -13907], [-10274, -25411], [-24832, 1638],
  [8792, 24051], [], [], [],
  [10631, -13986], [-2969, -22619], [-10338, 29907], [-10372, -26368],
  [], [], [], [],
  [], [], [-2517, -21607], []]
private def w9 : List Nat := [45000, 86386, 65768, 68828, 101585, 68866, 0, 45000, 96631, 89034, 93978, 75154, 0, 0, 45000, 87212, 69934, 104286, 0, 0, 0, 44540, 79857, 120000, 0, 0, 0, 0, 39853, 89284, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 2 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 1, 7, 8, 12, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 11), (4, 12), (5, 13), (9, 14), (14, 5)]
private def A10 : List (List Int) := [
  [], [], [224, 20812], [22441, 14320],
  [], [], [], [-1562, -1800],
  [17275, 10957], [], [], [],
  [], [], [], [],
  [], [-3330, -3756], [], [],
  [], [], [-28857, 12826], [],
  [], [], [], [],
  [], [95, 10515], [], [],
  [], [], [], [-9915, 4595]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [-11647, -27195], [10030, 21311], [],
  [], [], [], [3594, 28863],
  [2580, -21402], [3047, 26924], [], [],
  [], [-3099, -22100], [], [2590, -21932],
  [10312, 22332], [], [], [-20066, -8301],
  [-3070, -21721], [], [-11927, -27676], [],
  [], [], [], [],
  [], [], [-19434, -7829], []]
private def w10 : List Nat := [45000, 92262, 75103, 84566, 95938, 76238, 0, 44714, 62366, 95613, 120000, 77700, 0, 0, 45000, 89747, 74589, 93838, 0, 0, 0, 45000, 70138, 96422, 0, 0, 0, 0, 45000, 92521, 0, 0, 0, 0, 0, 39028]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 2 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 1, 6, 7, 11, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (1, 7), (3, 12), (4, 13), (8, 14), (13, 0), (14, 6)]
private def A11 : List (List Int) := [
  [], [666, -2425], [-7374, 4054], [21972, 6382, -2497],
  [-2679, 2553], [], [], [],
  [-3298, -3960, 3113], [13252, 3759, -1486], [], [-531, -2344],
  [5038, 2744], [], [], [],
  [-200, 898], [], [4762, 2454], [-72, -27],
  [351, -446], [], [], [],
  [], [], [], [-12288, -28750, 12576],
  [], [], [], [],
  [-1954, -723], [-8362, -18254, 8416], [-3372, 1829], [],
  [], [], [], [],
  [6098, 1976, -646], [-2970, 3368], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [531, 12559, 22275], [1020, 15400, -1109, 31881], [-11617, 21110],
  [], [], [], [],
  [-9690, -11744, -19062], [-6755, -21517, 2377], [-3545, -27836, -2191], [657, 12354, -695, 24757],
  [], [], [], [],
  [-14795, 18238], [], [-4737, -26783, -772], [-10350, 18801],
  [], [], [], [],
  [-14246, 18128], [-11131, -13595, -21319], [607, 13145, -647, 25800], [6285, -16281],
  [], [], [], [],
  [], [-11738, -14305, -22508], [960, 12971, 21925], [491, 12727, -485, 24493],
  [], [], [], [],
  [], [], [827, 11903, 20454], [5047, -14202],
  []]
private def w11 : List Nat := [45000, 90653, 76847, 93512, 92736, 87290, 57208, 0, 43184, 72078, 82981, 81548, 88593, 94286, 0, 0, 44956, 96969, 76602, 77547, 92406, 0, 0, 0, 45000, 104771, 87506, 63212, 0, 0, 0, 0, 44782, 58181, 91226, 0, 0, 0, 0, 0, 42923, 107632, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2908778, [69650, 77150, 85176, 72939, 66486, 72251, 71631, 66104, 61120, 63539, 85571, 54642, 67660, 74244, 75409, 82088, 65698, 82851, 72665, 75429, 86018, 67498, 82420, 66171, 64377, 94337, 59766, 53465, 72131, 78915, 95477, 75675, 77821, 69760, 73633, 77727, 50858, 66914, 78514, 74998]),
  (2783051, [63538, 54763, 72645, 28938, 76570, 84484, 124261, 54260, 86982, 47791, 61311, 31802, 63987, 75443, 76614, 113101, 101436, 68202, 69759, 91170, 54341, 71534, 87200, 91367, 83300, 48275, 83765, 47823, 43621, 76953, 23530, 97686, 68741, 73185, 70204, 47215, 55787, 87954, 65381, 58132]),
  (2988442, [59762, 83443, 92201, 77635, 88110, 124758, 76888, 75466, 47347, 108951, 86188, 98676, 61459, 87847, 80573, 62948, 34216, 71946, 137736, 86351, 55986, 62461, 96799, 69415, 75228, 47310, 70465, 77329, 62458, 74616, 60617, 47964, 71299, 85783, 66533, 66299, 75489, 57967, 48488, 73435]),
  (2929511, [70211, 80735, 66361, 57762, 102676, 88018, 72870, 97230, 66617, 27299, 88597, 65167, 56431, 49579, 92199, 38344, 109162, 106889, 64930, 94713, 74466, 77179, 26477, 92798, 66084, 72023, 50457, 82719, 86222, 66534, 74376, 46952, 87610, 74148, 96932, 74856, 109032, 44509, 48883, 81464]),
  (2600531, [59837, 49796, 56226, 72890, 48254, 51448, 37361, 48951, 69805, 108689, 78939, 77069, 55179, 92565, 52894, 98715, 109138, 73873, 66756, 35523, 44809, 74809, 52809, 59264, 48264, 84787, 50161, 44744, 32880, 36832, 70478, 36918, 82743, 97188, 79739, 74045, 97252, 54837, 63675, 70389]),
  (2895416, [88996, 48538, 91632, 54411, 70065, 74533, 81152, 49470, 104075, 99181, 55398, 70584, 82225, 54010, 83450, 72124, 62905, 47240, 71462, 35414, 79941, 3024, 74293, 92152, 50621, 95065, 78173, 103395, 102681, 73600, 73913, 92511, 64279, 50806, 101034, 66962, 94231, 48685, 75288, 77897]),
  (2574584, [40036, 86207, 72418, 44251, 66952, 56351, 53347, 95765, 47296, 80057, 39601, 69980, 88378, 47889, 54316, 82304, 59027, 57816, 54704, 71974, 65468, 70051, 33700, 87810, 59317, 48981, 100219, 55694, 64892, 85461, 94463, 72200, 24664, 68690, 37563, 83057, 46575, 52189, 41241, 113680]),
  (2808341, [30230, 68860, 53055, 82055, 52665, 73483, 78624, 91519, 50034, 64114, 102225, 85243, 36081, 65835, 50402, 64388, 62388, 70237, 29828, 59359, 82583, 50806, 90994, 50041, 89311, 39692, 117072, 62850, 95403, 72362, 71531, 48467, 90044, 49351, 84318, 80358, 96943, 92287, 108478, 64825]),
  (2776113, [82348, 53393, 54414, 83447, 63824, 38970, 70180, 50421, 34881, 64492, 90805, 101530, 83378, 111300, 108747, 63744, 72147, 66378, 44285, 95429, 65948, 67581, 63074, 67767, 77038, 68880, 40818, 107380, 91013, 46461, 44969, 72328, 45107, 63915, 59137, 44517, 40947, 77006, 97966, 100148]),
  (3069853, [55120, 74916, 79882, 114674, 101015, 79490, 54014, 109056, 102107, 85873, 46017, 71633, 55544, 87728, 62662, 63453, 74182, 79475, 60963, 52428, 79129, 119782, 88239, 59099, 39361, 78034, 69145, 100364, 59874, 71212, 48992, 118105, 63720, 66484, 106717, 84153, 48681, 101724, 62403, 94403]),
  (2845563, [56561, 98750, 73377, 54558, 63912, 11096, 73325, 70988, 87852, 70627, 59326, 72110, 111340, 55892, 55718, 30534, 36109, 102810, 93654, 73643, 63875, 59066, 80085, 74432, 119606, 91958, 64537, 63988, 47029, 40210, 76787, 74922, 78885, 69527, 85278, 60784, 91461, 119087, 63276, 68588]),
  (2762084, [118384, 42655, 41674, 85122, 117610, 81094, 67278, 68211, 37150, 61022, 32420, 74509, 81374, 84226, 66187, 45873, 81478, 37413, 63203, 42848, 97652, 70472, 75410, 53577, 110361, 85700, 73385, 53792, 66044, 91948, 73023, 63384, 87962, 65203, 48843, 98093, 59743, 72702, 48781, 36278]),
  (2789507, [25597, 68072, 59673, 74291, 56592, 64158, 70016, 93817, 54059, 76008, 86354, 92827, 29323, 60997, 68286, 67758, 66269, 83963, 50547, 64719, 88340, 56959, 74987, 46814, 79375, 44752, 130992, 62498, 82255, 70833, 61251, 73662, 91486, 43463, 72324, 76522, 84985, 68267, 131869, 34547]),
  (2728866, [111644, 47417, 61774, 90088, 91966, 69690, 49255, 55860, 37970, 60962, 26079, 68572, 93027, 79002, 52317, 42747, 91016, 35104, 61678, 67074, 84467, 69519, 83076, 57519, 106192, 64527, 64421, 71849, 63862, 100844, 71835, 71097, 112236, 58211, 57390, 102945, 52165, 65835, 46929, 30705]),
  (3126346, [46747, 82905, 107866, 104592, 81853, 127093, 70901, 65552, 62425, 110217, 96727, 97603, 82727, 83897, 87583, 71855, 61430, 60601, 127039, 95507, 70186, 70849, 95693, 77657, 90870, 59422, 80234, 70035, 75746, 67184, 59230, 61142, 67598, 87238, 41186, 60422, 90924, 58789, 51715, 65106])
]
private def row1 : MatrixRow := [
  (2898417, [71308, 78461, 79479, 78379, 69117, 66079, 82410, 57243, 56219, 72606, 68077, 64736, 58425, 69951, 61116, 80583, 72238, 90554, 71521, 69933, 87733, 70159, 82672, 72152, 70271, 85125, 58433, 56297, 87309, 78390, 90469, 69060, 57786, 87377, 78814, 74839, 57805, 71058, 76969, 67264]),
  (2586098, [36073, 88157, 59372, 43455, 66010, 60298, 60308, 102482, 57903, 77210, 60379, 54946, 85617, 62987, 61115, 78360, 61966, 63333, 59022, 54381, 66811, 64799, 32326, 84751, 67516, 64390, 100887, 76203, 64087, 92096, 94881, 62140, 21098, 61116, 32229, 81022, 40470, 44436, 38128, 103338]),
  (3025807, [56908, 94547, 90469, 71562, 88284, 140062, 74489, 59736, 56363, 112815, 85728, 80000, 89319, 83052, 95410, 53793, 47736, 82504, 126224, 55250, 68267, 77786, 94451, 61383, 77701, 41456, 74355, 76973, 51771, 66341, 60066, 54580, 69533, 93528, 59372, 66503, 71917, 54229, 80061, 81283]),
  (3090355, [94557, 68365, 56476, 69962, 101305, 83954, 57410, 94826, 62528, 43780, 88766, 70393, 68692, 28902, 103991, 64349, 98853, 122682, 70845, 95625, 70626, 85502, 36937, 83906, 78257, 59511, 66693, 74632, 77032, 62781, 86104, 83335, 93678, 83053, 100734, 86605, 99491, 47230, 62367, 105620]),
  (2583602, [93080, 64981, 66683, 90043, 30749, 63273, 36907, 50998, 81591, 100000, 86727, 68338, 46779, 101176, 65228, 99156, 99947, 83724, 53843, 45993, 48442, 68233, 36423, 47370, 55586, 80663, 62774, 51089, 33091, 29223, 68122, 51648, 71800, 76650, 75106, 57161, 92062, 55934, 41481, 51528]),
  (2808649, [92101, 70823, 68429, 71316, 54447, 95526, 90732, 43265, 89806, 78442, 54090, 72551, 72387, 49163, 57096, 63362, 64215, 47226, 74604, 46083, 63543, 0, 71853, 94120, 51224, 97213, 72353, 103417, 93563, 65207, 80409, 98421, 60919, 24250, 97287, 66803, 101499, 54518, 71780, 84606]),
  (2754209, [111256, 49040, 56769, 72213, 112066, 69131, 64248, 67742, 28441, 73002, 35776, 61416, 76546, 90331, 66898, 47920, 74807, 35019, 60533, 56693, 74650, 76193, 81494, 41979, 100250, 90677, 56299, 62233, 64759, 106159, 69959, 74539, 107681, 47063, 41955, 103647, 70882, 64563, 56201, 53179]),
  (2719545, [28406, 71412, 63509, 76168, 55270, 75228, 58471, 104613, 44520, 65863, 87011, 69687, 25784, 56933, 55400, 66055, 59623, 59117, 50565, 71144, 88041, 63824, 83271, 31690, 79974, 44044, 114471, 59809, 89988, 60062, 55387, 72905, 86066, 42039, 89583, 77754, 88696, 74670, 120320, 52172]),
  (2739127, [81043, 58443, 62038, 80455, 60290, 43770, 55799, 53617, 42525, 58337, 68989, 110195, 90971, 105509, 106589, 63306, 59743, 61213, 53699, 115033, 65229, 49473, 52322, 64001, 65888, 65762, 48089, 90126, 93561, 50840, 38778, 71682, 66583, 81120, 63139, 36665, 22165, 79848, 105595, 96697]),
  (3121200, [50903, 74340, 76843, 114472, 100675, 79103, 58711, 105824, 118831, 74366, 59720, 98088, 69197, 106859, 58218, 67656, 72212, 79417, 49340, 61642, 95048, 106845, 87754, 79397, 32409, 86389, 62353, 90457, 55706, 93691, 48324, 101061, 66678, 57814, 107241, 83388, 51851, 102590, 47317, 88470]),
  (2903218, [57973, 95304, 82711, 58167, 61166, 13424, 76559, 85610, 82034, 76436, 72752, 73386, 116803, 67432, 65093, 27490, 40799, 100066, 83011, 69626, 53372, 65247, 84296, 77717, 111969, 101704, 69521, 54794, 42957, 49031, 81026, 76998, 75569, 65581, 76502, 62220, 101581, 122466, 64503, 60322]),
  (2747122, [73991, 56935, 69376, 106328, 45455, 44361, 59831, 54418, 40939, 52650, 69062, 87256, 102257, 99156, 93297, 60601, 83336, 51976, 63593, 96054, 66156, 50958, 54205, 75394, 82156, 40452, 35495, 107891, 88272, 53108, 52612, 67077, 68220, 77757, 66139, 38679, 27504, 83716, 107896, 92563]),
  (2835048, [24596, 52458, 53566, 71401, 60958, 76383, 61066, 104727, 72473, 50080, 91229, 97363, 26437, 75064, 67780, 74772, 73263, 78422, 58518, 60740, 107813, 41300, 81322, 46894, 90614, 49893, 120237, 67405, 91880, 58947, 77304, 72826, 87850, 56183, 53473, 74110, 88455, 82470, 107784, 46992]),
  (3095458, [93652, 85783, 88812, 51681, 100025, 81950, 71307, 90136, 67492, 43389, 83977, 76701, 46494, 36496, 99853, 46922, 117197, 92350, 64024, 112295, 69662, 91787, 27218, 104961, 76383, 63578, 52276, 77977, 88710, 69863, 81134, 48658, 95819, 79197, 95161, 88947, 116089, 57916, 68745, 90841])
]
private def row2 : MatrixRow := [
  (2913305, [72101, 78914, 86652, 81786, 65217, 75542, 78748, 55375, 55842, 59955, 76424, 54568, 66567, 74902, 64237, 85525, 61247, 88366, 66353, 80903, 79079, 76105, 80068, 67000, 60990, 93461, 66810, 67253, 74001, 76047, 97249, 67996, 70487, 73082, 71186, 75016, 62193, 75595, 77906, 72557]),
  (2862880, [72780, 52548, 54190, 25776, 89454, 82202, 121303, 69923, 91901, 83887, 60598, 33788, 67168, 70013, 68116, 104317, 100886, 65301, 63741, 110881, 51782, 89369, 94556, 77392, 84665, 65285, 79895, 69581, 50801, 80951, 51010, 76059, 71974, 57715, 66460, 21089, 61469, 83751, 78232, 62071]),
  (2681735, [102259, 80469, 66166, 87914, 68139, 56695, 82510, 96435, 104148, 34785, 84161, 60309, 82647, 32546, 64937, 62071, 41258, 39234, 77963, 53487, 40763, 109458, 97620, 49220, 44653, 66522, 57629, 55069, 93060, 57057, 44517, 44414, 58954, 79687, 56191, 81423, 66489, 44693, 93934, 62249]),
  (2677799, [101432, 84096, 52303, 76759, 61246, 65126, 68380, 81207, 102179, 38467, 73694, 83446, 76497, 24758, 79661, 63950, 35584, 46472, 65564, 57579, 37220, 102108, 117699, 68823, 38235, 66335, 57494, 46458, 91691, 54622, 57250, 60564, 60810, 92254, 46460, 77155, 67612, 55308, 78790, 62511]),
  (2855907, [70967, 49878, 50719, 35724, 86767, 95173, 114504, 69705, 91341, 66794, 64343, 39084, 78567, 67658, 60021, 103686, 101176, 62334, 68258, 101102, 58161, 79263, 88954, 91319, 77998, 68452, 99340, 55104, 44205, 68447, 43049, 62693, 88020, 63410, 83698, 23653, 40564, 97827, 72355, 71594]),
  (2946715, [53590, 85203, 95303, 83075, 89607, 127510, 75810, 57011, 65621, 106775, 98676, 94111, 72274, 75194, 69989, 55902, 42197, 73104, 131254, 76480, 67637, 66999, 83775, 57454, 80823, 42808, 62981, 90845, 52562, 88221, 60550, 44543, 72266, 82482, 58633, 54790, 74154, 53563, 60279, 62664]),
  (2973359, [67726, 66725, 71732, 58782, 101191, 85374, 60231, 80583, 75696, 42201, 77970, 69758, 64474, 36090, 105582, 42503, 106239, 113132, 56352, 90239, 54447, 80245, 33612, 76747, 78687, 54574, 49032, 71286, 94105, 82559, 93724, 58685, 104927, 86642, 97991, 71947, 98720, 51323, 65119, 96407]),
  (2613795, [77862, 46587, 66270, 78404, 44872, 59716, 33150, 53440, 74524, 101353, 74514, 85202, 46960, 91304, 50966, 104488, 110275, 76964, 59712, 38854, 55868, 72725, 55330, 58798, 55048, 82740, 54510, 47063, 32506, 30906, 68294, 32960, 72925, 91798, 66349, 64140, 100076, 66892, 56821, 72629]),
  (2916234, [106281, 62429, 95831, 68826, 56424, 94603, 87748, 53781, 92582, 87233, 52978, 81311, 85086, 49403, 66523, 63945, 68724, 41532, 72766, 51101, 75653, 7756, 57450, 88670, 50218, 102460, 86424, 78420, 86524, 76240, 70770, 91081, 58734, 40027, 100653, 62602, 103578, 60405, 92617, 86845]),
  (2683594, [48001, 104139, 75297, 45043, 61391, 54549, 42270, 98819, 52065, 76227, 52216, 69578, 81812, 50787, 47509, 90873, 79169, 47889, 67284, 75879, 62066, 68861, 42519, 84102, 76689, 62821, 102326, 77509, 71111, 101091, 91318, 64930, 29714, 67057, 26233, 77592, 51542, 54544, 43956, 106816]),
  (2859695, [29300, 68156, 53148, 88512, 56620, 70044, 63008, 84543, 73904, 78859, 79587, 70781, 23232, 81708, 71426, 70458, 60204, 68398, 35540, 84822, 99847, 62306, 93220, 58975, 99587, 38433, 125686, 59318, 105475, 58187, 68414, 68154, 77454, 53727, 71338, 84512, 100405, 62933, 109004, 50470]),
  (2780774, [89568, 60914, 66348, 84673, 52728, 52862, 68557, 70878, 47529, 62922, 91747, 89653, 81858, 112101, 109593, 67983, 57651, 59482, 54374, 99333, 64384, 46636, 34054, 82135, 69980, 59559, 37388, 98598, 78271, 44833, 40258, 84278, 65624, 74117, 55786, 57281, 26308, 83936, 106176, 90418]),
  (2713504, [13354, 62084, 50959, 57086, 38929, 62607, 70269, 80355, 53577, 68052, 84472, 84092, 35178, 65345, 69255, 65524, 72116, 61466, 46818, 71305, 107160, 56293, 101216, 36233, 82592, 25851, 108400, 58242, 96110, 53898, 79424, 70369, 86762, 54495, 103122, 92181, 75004, 66666, 99608, 47035])
]
private def row3 : MatrixRow := [
  (2863374, [71538, 84173, 96297, 82385, 72625, 66452, 79042, 60563, 56709, 66445, 70971, 53307, 58943, 70646, 63132, 78547, 71778, 84269, 69404, 77949, 82840, 69164, 79674, 70847, 55209, 85490, 63052, 64078, 73703, 72542, 90196, 69374, 67678, 77607, 68727, 73999, 55987, 69762, 81655, 56615]),
  (2823079, [74375, 58507, 47720, 25343, 73823, 93500, 116703, 73761, 91645, 67954, 43709, 37122, 68501, 64814, 70324, 93158, 109102, 64697, 75655, 108574, 47404, 74291, 97531, 75412, 70374, 63226, 89245, 65608, 41890, 63407, 52003, 76884, 81446, 76731, 70038, 36300, 46442, 101717, 71685, 62458]),
  (2770741, [109658, 58315, 44680, 87331, 65697, 57327, 81058, 89858, 112008, 35193, 90155, 90422, 82950, 32246, 59270, 71563, 40489, 55106, 90290, 59341, 53960, 103927, 99470, 68882, 46628, 82562, 73289, 44000, 105355, 61579, 53984, 36678, 59483, 86990, 56667, 79486, 54629, 54000, 74526, 61689]),
  (2782942, [106002, 71001, 49980, 81466, 49998, 65932, 84754, 85143, 97872, 50357, 93095, 81572, 87426, 35917, 70973, 67306, 31217, 49012, 52733, 57937, 42787, 111791, 103734, 81461, 47798, 71983, 61692, 51408, 103558, 79365, 58250, 38929, 55582, 97551, 53986, 76395, 81231, 62253, 79083, 54412]),
  (2550088, [39772, 77485, 70809, 50353, 62937, 55232, 51229, 97837, 50941, 71910, 46612, 63481, 88076, 52090, 52235, 83007, 65924, 58470, 61628, 66152, 67750, 62928, 34158, 87596, 62691, 42959, 101514, 69819, 59019, 94619, 90596, 70181, 7060, 77423, 35322, 79542, 54170, 53902, 42282, 90377]),
  (2965001, [54797, 74277, 94961, 81937, 94260, 132331, 64933, 51370, 69433, 105695, 97361, 87642, 77142, 78529, 74391, 60840, 57190, 77225, 129228, 76889, 77019, 61220, 100116, 64675, 78812, 36637, 60600, 84266, 56169, 70800, 55868, 42642, 66383, 80781, 46452, 69746, 76646, 59602, 57945, 78191]),
  (3019338, [89910, 65379, 68591, 66952, 95910, 90195, 70554, 84547, 70080, 35999, 81135, 67074, 57795, 41435, 97223, 35726, 104305, 116080, 66105, 109358, 67766, 82295, 23561, 84479, 76752, 65761, 62367, 69557, 72658, 75101, 86414, 62666, 80452, 80351, 96167, 91024, 110921, 48424, 72120, 96149]),
  (2633391, [80322, 62790, 57437, 73275, 19026, 47229, 45052, 57828, 76010, 99621, 70509, 73552, 36958, 98764, 70625, 100001, 108661, 75297, 70840, 30387, 55905, 83700, 62135, 49223, 58940, 75523, 47884, 66255, 25474, 58976, 77663, 33580, 77433, 77193, 82641, 63576, 102518, 55389, 54508, 70691]),
  (2850203, [90404, 66764, 83896, 66801, 57007, 84264, 82312, 52650, 84055, 90813, 59670, 73848, 78985, 35869, 81732, 73374, 69270, 44047, 82251, 35645, 69591, 7866, 60504, 88861, 48450, 105464, 75641, 93115, 91562, 79620, 65248, 105427, 62826, 36732, 97271, 56976, 98742, 56271, 84079, 72300]),
  (2820007, [112074, 63670, 47913, 75397, 107599, 70152, 75488, 71920, 36605, 75536, 35469, 68508, 87634, 85158, 78119, 59454, 79110, 26265, 58665, 55118, 89070, 62934, 67057, 52300, 96819, 74187, 62083, 56883, 66645, 95409, 71471, 78896, 114874, 67325, 39171, 120750, 66433, 73465, 52005, 42376]),
  (2748358, [35698, 72806, 40753, 61164, 48842, 76175, 58616, 80050, 61379, 60198, 87983, 85673, 20991, 67735, 57101, 69988, 50398, 73391, 48523, 73444, 98543, 61461, 96220, 61363, 100470, 41175, 114815, 62167, 76255, 52311, 69814, 67982, 83575, 31517, 89986, 96286, 73297, 61361, 119271, 59581]),
  (2763488, [72242, 53728, 67677, 72989, 64711, 40225, 60984, 47384, 36198, 47706, 79765, 106251, 80106, 112997, 94635, 63381, 73904, 62600, 59333, 96307, 58134, 49027, 54802, 57307, 72644, 74259, 47429, 94958, 98923, 57255, 31136, 76002, 63435, 96707, 60399, 49205, 29964, 83390, 104583, 110806])
]
private def row4 : MatrixRow := [
  (2913080, [78299, 82177, 88476, 75387, 77838, 70139, 74780, 60493, 64240, 59400, 69224, 67196, 65151, 74792, 65827, 82530, 72419, 91602, 71424, 64686, 88402, 65293, 84452, 71316, 60611, 84305, 71008, 59515, 82273, 75899, 96498, 59886, 70641, 81152, 73964, 65002, 52358, 75672, 74055, 64698]),
  (2870639, [72867, 56771, 35524, 30031, 76368, 93382, 119830, 71342, 88917, 77196, 79253, 32118, 76031, 63307, 65270, 106501, 92975, 68807, 55366, 103692, 50214, 66694, 95979, 67533, 71656, 63873, 75094, 71378, 52993, 103887, 50276, 60241, 80998, 70200, 81289, 35673, 63294, 118610, 54458, 70751]),
  (2720754, [110293, 62422, 62844, 71341, 66101, 52124, 85273, 93575, 101170, 54684, 80078, 74956, 78032, 42023, 66743, 74835, 23213, 53164, 61121, 52696, 46360, 122798, 103604, 75390, 48072, 63681, 51251, 62177, 99345, 64824, 53105, 45472, 54343, 75009, 56958, 76158, 75410, 37718, 83260, 59131]),
  (2865054, [91508, 48509, 80934, 62287, 57968, 90751, 79151, 52542, 96083, 91401, 54504, 70361, 73736, 40127, 64621, 59680, 83871, 45864, 83994, 44985, 95611, 13876, 67369, 82298, 53442, 99382, 71181, 97750, 101872, 64721, 71203, 106765, 44733, 51635, 84158, 55371, 107727, 59693, 87836, 75554]),
  (2611779, [54422, 71740, 75478, 50179, 62108, 65632, 47276, 86984, 67793, 79178, 46148, 53442, 88017, 52877, 54867, 76757, 58897, 61091, 54978, 62595, 82259, 72515, 18016, 78391, 70221, 45080, 105903, 72617, 57987, 93850, 97066, 58118, 18438, 81468, 27792, 76121, 53264, 68214, 56042, 107958]),
  (3049596, [73107, 90140, 82718, 84401, 68691, 120628, 74131, 47118, 58751, 110243, 102315, 97228, 65111, 76326, 87087, 58321, 52669, 68498, 137191, 88323, 76222, 74482, 100337, 63422, 88105, 48447, 78417, 94779, 46692, 78276, 67288, 45718, 61778, 79916, 59273, 77338, 71553, 64257, 50471, 79828]),
  (2976148, [77986, 83206, 75131, 55036, 101824, 89090, 53927, 84192, 55657, 40368, 83635, 75748, 57266, 28187, 110278, 38522, 108688, 110381, 64678, 99357, 69083, 93634, 22355, 96753, 75980, 76318, 66819, 76017, 78784, 75858, 65229, 58843, 92527, 74742, 103048, 71491, 99634, 46885, 68244, 70747]),
  (2580928, [63051, 50006, 62936, 89409, 30782, 51464, 19038, 42457, 77874, 95998, 70634, 65379, 64002, 82085, 51068, 98957, 115541, 71129, 72374, 47978, 47398, 78099, 61706, 57926, 62011, 76522, 47891, 53361, 32876, 51650, 72450, 43289, 90476, 82431, 86095, 62906, 89374, 47834, 56921, 57550]),
  (2881626, [57908, 104233, 72498, 40634, 77444, 13055, 65559, 73914, 94474, 62909, 54696, 72213, 98458, 76236, 60945, 52599, 27706, 91733, 94557, 72016, 72537, 61210, 74025, 70830, 128261, 84691, 53898, 68393, 53202, 46828, 75009, 78997, 62309, 76680, 91472, 72513, 108823, 110931, 68431, 58799]),
  (2745143, [109797, 54839, 51358, 82107, 106604, 76198, 71642, 59831, 28342, 61386, 46274, 64171, 83522, 85458, 72144, 47549, 78987, 30407, 60992, 47113, 82719, 69235, 67905, 58980, 100421, 85201, 72560, 59503, 65851, 93282, 61827, 82862, 110818, 58670, 32538, 112099, 63723, 71671, 42787, 33770]),
  (3102746, [37253, 72903, 80765, 109041, 87131, 78177, 71395, 88364, 118978, 77130, 57188, 102726, 58813, 102188, 66343, 63483, 75771, 77017, 51147, 53397, 87948, 118334, 75035, 73574, 36432, 82115, 63327, 86904, 58210, 92568, 51494, 122208, 68563, 60696, 97722, 90436, 53815, 105542, 56100, 92513])
]
private def row5 : MatrixRow := [
  (2924164, [72638, 70340, 89794, 73634, 77853, 76728, 73232, 59905, 59000, 64730, 70786, 62246, 70257, 74414, 69729, 89741, 67441, 90247, 62670, 75262, 79542, 81486, 86492, 63348, 72423, 95086, 60138, 68586, 74928, 76319, 97927, 68299, 61098, 65172, 65262, 71729, 65721, 65007, 81455, 73499]),
  (2829284, [77865, 78672, 62576, 32254, 96364, 83443, 116384, 75901, 84376, 78065, 74481, 15792, 66903, 57364, 66233, 107521, 106282, 47516, 68540, 98288, 52389, 77056, 81513, 58843, 69843, 61759, 81127, 64894, 48059, 68189, 39875, 70165, 78410, 56966, 79205, 31465, 53212, 107691, 80339, 73464]),
  (2580065, [69306, 48521, 69919, 71773, 23773, 61701, 35257, 45817, 83489, 109911, 71873, 81249, 50845, 91346, 67343, 98098, 105178, 80503, 62620, 39864, 50081, 73266, 44453, 58537, 53439, 81500, 51317, 31632, 37209, 49006, 66965, 37252, 86014, 82633, 75237, 70463, 84094, 61135, 56950, 60496]),
  (2961242, [99595, 57346, 91374, 61937, 52066, 78905, 90359, 46822, 97650, 94414, 49504, 75164, 72673, 52582, 61710, 67067, 78996, 37793, 86815, 40456, 75921, 15950, 66874, 81521, 57208, 96123, 82481, 101586, 101275, 75177, 85027, 102266, 70591, 51327, 96090, 62463, 105887, 54932, 87259, 98056]),
  (2522381, [37721, 79795, 72259, 49139, 61326, 47509, 51231, 97139, 55649, 73462, 61560, 58116, 83292, 42814, 41624, 70999, 67448, 53393, 59859, 66951, 70270, 68758, 27491, 72281, 66745, 55014, 101233, 80475, 49378, 101927, 93652, 77043, 22111, 73964, 30865, 70042, 44148, 45172, 39197, 101329]),
  (2928381, [59804, 75252, 112727, 86394, 77962, 124623, 66450, 57698, 63271, 108605, 80776, 89303, 79330, 77081, 66297, 58688, 50956, 80035, 134100, 79952, 60617, 60353, 95828, 68572, 81811, 12977, 55937, 88189, 60627, 79930, 63419, 38139, 73110, 76626, 62934, 70178, 66450, 60655, 63684, 59041]),
  (2969949, [71336, 67819, 81007, 57766, 101480, 80529, 68107, 94420, 75153, 21376, 82953, 82295, 49999, 44056, 93967, 43024, 114977, 108658, 68904, 106030, 78204, 74749, 23616, 85356, 64030, 65758, 54100, 72739, 83770, 76923, 73886, 59916, 95164, 82060, 80831, 78097, 114487, 50731, 59080, 82596]),
  (3169677, [53873, 82122, 78916, 113327, 95934, 82710, 57821, 104963, 114726, 82080, 53828, 88638, 69181, 106054, 69448, 74862, 69662, 75317, 54347, 50504, 92089, 121966, 77861, 75547, 42778, 75626, 69994, 93069, 57042, 86649, 50513, 115704, 77406, 68172, 111930, 82131, 52494, 93758, 52835, 93800]),
  (2896032, [58175, 99764, 75885, 57821, 65443, 12877, 68101, 70752, 83483, 61938, 76151, 68410, 117472, 66180, 65431, 40750, 43532, 94735, 93921, 58727, 73528, 71622, 82084, 77999, 130925, 84866, 57598, 63800, 47226, 38895, 82126, 85370, 73964, 67418, 80368, 52914, 105096, 117264, 61255, 62166]),
  (2874635, [54498, 91939, 69063, 47808, 56120, 18332, 67478, 76868, 83865, 72095, 52208, 66949, 108388, 78147, 69115, 36312, 36815, 97252, 95035, 75573, 65513, 78257, 71181, 84400, 117728, 89949, 60262, 54841, 54112, 47118, 82697, 83994, 59340, 70083, 82498, 67222, 104473, 118120, 74026, 54961])
]
private def row6 : MatrixRow := [
  (2904622, [70924, 84831, 88620, 74651, 73459, 70441, 68942, 66287, 63868, 55294, 66843, 65785, 70084, 74715, 74992, 89641, 67013, 84485, 70354, 79688, 82646, 64806, 86531, 69022, 57463, 87978, 66255, 73411, 69539, 73504, 98329, 65963, 68833, 75983, 75433, 72371, 52155, 69199, 79177, 55107]),
  (3023891, [82296, 79643, 68936, 55544, 97950, 80916, 59706, 91410, 62672, 41746, 80022, 76066, 53150, 43706, 104061, 53314, 105554, 99300, 72991, 107119, 68926, 95697, 31751, 87645, 76872, 73565, 56558, 81603, 88229, 67140, 81938, 52940, 93880, 65651, 99370, 80297, 105724, 47592, 59884, 92527]),
  (2553119, [77922, 60322, 66203, 76255, 33793, 50380, 29483, 52369, 74185, 102424, 81007, 71634, 50536, 82317, 63888, 98956, 97278, 83795, 67171, 45771, 37824, 67944, 46853, 51416, 45233, 88305, 63628, 53598, 31526, 44675, 57735, 45242, 93224, 75131, 76512, 66643, 81919, 54508, 49737, 55777]),
  (2829619, [85425, 60581, 69405, 90176, 48123, 84668, 81241, 46682, 93995, 80991, 47861, 73892, 81908, 35966, 64466, 63107, 91065, 51410, 88705, 38808, 82565, 8755, 75831, 94312, 52008, 89917, 66547, 94909, 100858, 77885, 75589, 89664, 55073, 32831, 90508, 45576, 93187, 65402, 78247, 81480]),
  (2676257, [45953, 81719, 76001, 41364, 74335, 60446, 40078, 100815, 75261, 78178, 66067, 73827, 88770, 59113, 45729, 76728, 79709, 59775, 53075, 62264, 92601, 65233, 36450, 85531, 77143, 64445, 105905, 73199, 72249, 92817, 93479, 58993, 20359, 77141, 9054, 58757, 51123, 54312, 47634, 100625]),
  (2990752, [79804, 70614, 102223, 81778, 76781, 117782, 74969, 51088, 70493, 106724, 88260, 89081, 68017, 90911, 99243, 56390, 43584, 73225, 128818, 85307, 65469, 66598, 86276, 51682, 77387, 21504, 73566, 69264, 47201, 97089, 76479, 40336, 55811, 70534, 67189, 71786, 78494, 69257, 63467, 86271]),
  (2789804, [70416, 49569, 57130, 95300, 51056, 55292, 66090, 56134, 47883, 51049, 79893, 92460, 97556, 116167, 93247, 66413, 66659, 57226, 61655, 96345, 63061, 55606, 36721, 63899, 76355, 55195, 41172, 99255, 98111, 50446, 50225, 77604, 70997, 91678, 60853, 39153, 33717, 82751, 113115, 102350]),
  (3195856, [50877, 71212, 89404, 117747, 96666, 67913, 57868, 97420, 123960, 94228, 73963, 80965, 62756, 96474, 77916, 71502, 77258, 77919, 46280, 60284, 89081, 106110, 83358, 74367, 49261, 85286, 74044, 89270, 65273, 86346, 44455, 117807, 67970, 69645, 98848, 101265, 61193, 102199, 45539, 91927]),
  (2774435, [101413, 52493, 47939, 65526, 100118, 80244, 72814, 63758, 35114, 69802, 25616, 68462, 84971, 89714, 66989, 46618, 83515, 30537, 65999, 57636, 84748, 75310, 68563, 42166, 88674, 85541, 53843, 61194, 63564, 98876, 75440, 92527, 118291, 67682, 33007, 114470, 70133, 66464, 64975, 39689])
]
private def row7 : MatrixRow := [
  (2936745, [73662, 77856, 85484, 73890, 71025, 70949, 69429, 57353, 59394, 69206, 83448, 48425, 75790, 79712, 69974, 81008, 64892, 79924, 67915, 80241, 92824, 79090, 80123, 81149, 53500, 78757, 68412, 61384, 74516, 75957, 97981, 74350, 71057, 78837, 70783, 72478, 69151, 71795, 83947, 61077]),
  (2824218, [65235, 48492, 63860, 39577, 84997, 76003, 133340, 67456, 96420, 74298, 65116, 24500, 53432, 66887, 72726, 106441, 96313, 51229, 65130, 104278, 59406, 81149, 76567, 91029, 87186, 52170, 77410, 70708, 43867, 67972, 40913, 69538, 82502, 73002, 71976, 44643, 53832, 92977, 71021, 60620]),
  (2691061, [98155, 72854, 54088, 70678, 55544, 53868, 69519, 76508, 123563, 32318, 85517, 63885, 76519, 35804, 78125, 74115, 24141, 46034, 78353, 54657, 49350, 105609, 94589, 58810, 55752, 70978, 61910, 67547, 97328, 63631, 52894, 40968, 69722, 84496, 60928, 93367, 56953, 40816, 83060, 58108]),
  (2789635, [108601, 91971, 55353, 81560, 52242, 51478, 78864, 69933, 109984, 34390, 89509, 80441, 94904, 38787, 67252, 72540, 49706, 51283, 76431, 60027, 32976, 109142, 95525, 58341, 41901, 62403, 82770, 60403, 102934, 76220, 43982, 62970, 63940, 91306, 57284, 88656, 72316, 47446, 77172, 46692]),
  (2776200, [62519, 59487, 64856, 31105, 93029, 84608, 121852, 52812, 85383, 50448, 68753, 39728, 60060, 65793, 65961, 120452, 89599, 49928, 65569, 86649, 52433, 78785, 80587, 78686, 93766, 48894, 77641, 51522, 46123, 69991, 47076, 89975, 78398, 74505, 77533, 22755, 63216, 94556, 62695, 68472]),
  (2995009, [54825, 73227, 86558, 78039, 69532, 126741, 79225, 55154, 62607, 108237, 105711, 100550, 76692, 78731, 84611, 66154, 40784, 75492, 137612, 97551, 68712, 66978, 89002, 53598, 80436, 48812, 69245, 80888, 67998, 83658, 62892, 60311, 64855, 68921, 59354, 77244, 73500, 65366, 32406, 62800]),
  (3006999, [83175, 66511, 65079, 63888, 99599, 84819, 70011, 87042, 63193, 34472, 83762, 74653, 52510, 43668, 96263, 41083, 107435, 112806, 68886, 106654, 64165, 82500, 29094, 89065, 76613, 76751, 60392, 73031, 82911, 78151, 76946, 57870, 82126, 86032, 102099, 84587, 103072, 45208, 60198, 90679]),
  (2781836, [42599, 80379, 48644, 80541, 37982, 89897, 83905, 88154, 54195, 65165, 74530, 80146, 27018, 88877, 55759, 58705, 53790, 75602, 27004, 72989, 69225, 54236, 92762, 62528, 92949, 33045, 126763, 71085, 85436, 42339, 85086, 76056, 83555, 37383, 87535, 91527, 81309, 61466, 103726, 57944])
]
private def row8 : MatrixRow := [
  (2913881, [72312, 81688, 77664, 66949, 70772, 66483, 73415, 54392, 64765, 63634, 72014, 57115, 65374, 81485, 73218, 86564, 65255, 86402, 73945, 75327, 97928, 70142, 80359, 75475, 56910, 79336, 66564, 66308, 75468, 73619, 95581, 68245, 71798, 83633, 76212, 79274, 58396, 64813, 84400, 60647]),
  (2874493, [71003, 55027, 66777, 32666, 77510, 83532, 133921, 48192, 88488, 57951, 67439, 45288, 70309, 62870, 73775, 118682, 105221, 73851, 69159, 87715, 53031, 81824, 77374, 76756, 90441, 61890, 102058, 64379, 54163, 74244, 26960, 87647, 75688, 74345, 76864, 42694, 45945, 87959, 65293, 65562]),
  (2699943, [93924, 70938, 46058, 86595, 55275, 68578, 70260, 82297, 109341, 23544, 92548, 71327, 78713, 41652, 65498, 79660, 26602, 36656, 74012, 47164, 37375, 109364, 91562, 69547, 54875, 69173, 52094, 67255, 108228, 77796, 65542, 57931, 58182, 99775, 59472, 58649, 71153, 53960, 69430, 47938]),
  (2825112, [96138, 77059, 63642, 94234, 59879, 57760, 72035, 88127, 109475, 51510, 80693, 64481, 80173, 44551, 77664, 72846, 36482, 46363, 65385, 68392, 37462, 110467, 111948, 78265, 56328, 69561, 68744, 48221, 117542, 67746, 53143, 61633, 62030, 101383, 42228, 75943, 83847, 36134, 76111, 59487]),
  (2586710, [34156, 92059, 73514, 41928, 52750, 56500, 54283, 93632, 60023, 72066, 56414, 61587, 82155, 49967, 48874, 73104, 73224, 47314, 58033, 71705, 85631, 66648, 34526, 90387, 67960, 65492, 100454, 76684, 55943, 94592, 85717, 65282, 20187, 77870, 20524, 81198, 50361, 51526, 40472, 101968]),
  (2944041, [72280, 81939, 84241, 73182, 75270, 118063, 85967, 41806, 77141, 109773, 96714, 106050, 56983, 83066, 64571, 45775, 44586, 90804, 135766, 83621, 62478, 77114, 78246, 42704, 80301, 36191, 66155, 83449, 51956, 95331, 66339, 63335, 61649, 75400, 53765, 69765, 63952, 57682, 59267, 71364]),
  (2780175, [107654, 57710, 35705, 83152, 112052, 72696, 84356, 76292, 23944, 60031, 31483, 79933, 89765, 92984, 62071, 54570, 85687, 36691, 80440, 46284, 89392, 76451, 63557, 54591, 98074, 89757, 73453, 61759, 64240, 79735, 71881, 79475, 94285, 53125, 42396, 111172, 61518, 58782, 49152, 33880])
]
private def row9 : MatrixRow := [
  (2928293, [68650, 81189, 81195, 68712, 67965, 74427, 72155, 59935, 63926, 55503, 79702, 61138, 73839, 88890, 62822, 87155, 72500, 81164, 77500, 70507, 80007, 78741, 72876, 74252, 54737, 72988, 60986, 74222, 81687, 81095, 104075, 76398, 69940, 80055, 71311, 66649, 67057, 76546, 80248, 55549]),
  (2921530, [62683, 57727, 79321, 53003, 102116, 82363, 117409, 61876, 92832, 72784, 61628, 31351, 65847, 76177, 75890, 114513, 98931, 53993, 79554, 91495, 57968, 95870, 86830, 93529, 99794, 61531, 94360, 40658, 57418, 51982, 45873, 87707, 77982, 65842, 60358, 20224, 65856, 73406, 76691, 76158]),
  (2813014, [114326, 76923, 62118, 77325, 49619, 55654, 82697, 106770, 114204, 58912, 73768, 64794, 77397, 37467, 75842, 78926, 31786, 52677, 69333, 64454, 47444, 105404, 91961, 73272, 50160, 57350, 50838, 60899, 104131, 70320, 50781, 49921, 69012, 98645, 48020, 89325, 74958, 51280, 90207, 54094]),
  (2838370, [86196, 60252, 72172, 71084, 56828, 96018, 97922, 40556, 88036, 91516, 49751, 74115, 70941, 44823, 60589, 56909, 74960, 38489, 77851, 35250, 84978, 21179, 64085, 94421, 49517, 94332, 58965, 81979, 98502, 69989, 78088, 98065, 48786, 40721, 93553, 60744, 108335, 65105, 90730, 92038]),
  (2670138, [46013, 92394, 62670, 57325, 71578, 45094, 49243, 90012, 56448, 84123, 61414, 61215, 85718, 55347, 58896, 74496, 68550, 59258, 69822, 68494, 54224, 78014, 32571, 92807, 67856, 64566, 118508, 74490, 65478, 98192, 96682, 65774, 16214, 56464, 31900, 80038, 52410, 56901, 48358, 100581]),
  (2850125, [60601, 104455, 85758, 39995, 65049, 19018, 76264, 83044, 78329, 67202, 68608, 69530, 117288, 70219, 65234, 33864, 39039, 101550, 82196, 57303, 73261, 57104, 77111, 71722, 119678, 94006, 63617, 61074, 47455, 39549, 66954, 79785, 71222, 76341, 95072, 61397, 95925, 114400, 57671, 42235])
]
private def row10 : MatrixRow := [
  (2947335, [80972, 79319, 82048, 68851, 67807, 71270, 80620, 63076, 68037, 69711, 73012, 60200, 70781, 80189, 74584, 84931, 66056, 79620, 69820, 83383, 85936, 77489, 63966, 76277, 50403, 71711, 63971, 73571, 76784, 65121, 104188, 72172, 76188, 74770, 60005, 81546, 68219, 88747, 82275, 59709]),
  (2826535, [69290, 56321, 61574, 21303, 84524, 84394, 112922, 59074, 106021, 59112, 61293, 37749, 58061, 71796, 81952, 116635, 88065, 57666, 74961, 94062, 62225, 88029, 83424, 82436, 101229, 67231, 89349, 60386, 40410, 61203, 49688, 74896, 84922, 48055, 83061, 40200, 37717, 70732, 73619, 70948]),
  (2594323, [79227, 60657, 61784, 84190, 22496, 55334, 46411, 64135, 71638, 108557, 69279, 67803, 46347, 98583, 79292, 103206, 98653, 92486, 61469, 41845, 44435, 67633, 52873, 45102, 53995, 86598, 47752, 48323, 36633, 38265, 61522, 43668, 76659, 81849, 70889, 62091, 102447, 52800, 44950, 62447]),
  (2937786, [100206, 58774, 84459, 49595, 71959, 89857, 72358, 60572, 90305, 101495, 52690, 81472, 82484, 52293, 74254, 71325, 73391, 31360, 78619, 45347, 62475, 10253, 66358, 81894, 53056, 100967, 72241, 87572, 89076, 76657, 86555, 110538, 54640, 51816, 105123, 62511, 105904, 59233, 100196, 77906]),
  (3124320, [50997, 65365, 83141, 122910, 98180, 76258, 68846, 96476, 103960, 81021, 54783, 68698, 69714, 89097, 63560, 75377, 71700, 92477, 43779, 50395, 91723, 102036, 86687, 64617, 45588, 79203, 67303, 97538, 72508, 76260, 45831, 109071, 71626, 76742, 111364, 98014, 56383, 100036, 39782, 105274])
]
private def row11 : MatrixRow := [
  (2912237, [77603, 83779, 83500, 73388, 72605, 67109, 76549, 53528, 62048, 60112, 82077, 55536, 72470, 85371, 60808, 85103, 67365, 82277, 75821, 76211, 84356, 75147, 73076, 79524, 48229, 76713, 74411, 75069, 80712, 70037, 93647, 69960, 74553, 66543, 69875, 81163, 63558, 78138, 70084, 54182]),
  (2914038, [79266, 77241, 67206, 52512, 92246, 92937, 59514, 73362, 67018, 42669, 83838, 73803, 55857, 41125, 100374, 25114, 104359, 114818, 62411, 95502, 58124, 96491, 20217, 91356, 72602, 66431, 61310, 58148, 94976, 70479, 78314, 60759, 92202, 65152, 98391, 79655, 87293, 55627, 59373, 85966]),
  (2594718, [66042, 45471, 69612, 72167, 44356, 56936, 27750, 58477, 67659, 104474, 90923, 69668, 56926, 85091, 53978, 103401, 102267, 62107, 64965, 47194, 45928, 75955, 58168, 45331, 53419, 87666, 54089, 49976, 31510, 21912, 77739, 46834, 90672, 90089, 89552, 71407, 86906, 45219, 52917, 69965]),
  (2770333, [94482, 66699, 60288, 86370, 53337, 50123, 68025, 55834, 37519, 60227, 87024, 91026, 80040, 110164, 102377, 64697, 77459, 78946, 47569, 88354, 75613, 45441, 51240, 64486, 78276, 74436, 47508, 111150, 87242, 36183, 29857, 74956, 50785, 84720, 43086, 39603, 31447, 81638, 104531, 97575])
]
private def row12 : MatrixRow := [
  (2892493, [76518, 70957, 86601, 68753, 66664, 64095, 71463, 64063, 53984, 61821, 83733, 50907, 58832, 85006, 64086, 79781, 60808, 78947, 76810, 71530, 72766, 74188, 79038, 88611, 55590, 80013, 70545, 77419, 76401, 73072, 99548, 79996, 79420, 74401, 72280, 75472, 63026, 72602, 72481, 60265]),
  (2795282, [54006, 51566, 41705, 34566, 86632, 83246, 128616, 68433, 95103, 63420, 62179, 27798, 74902, 71105, 67000, 96663, 102155, 68470, 66797, 103622, 49484, 60424, 101841, 75056, 68217, 72411, 85140, 61747, 41278, 83384, 50407, 62056, 83719, 76508, 78731, 29367, 43468, 86154, 67016, 70890]),
  (2927929, [58320, 62692, 76063, 81309, 78402, 128401, 70268, 53216, 51442, 105634, 112277, 106904, 75878, 57189, 52595, 58827, 43300, 87010, 104081, 92002, 59287, 59337, 95428, 64076, 76236, 47875, 59517, 90927, 59643, 96621, 60729, 56140, 64509, 91736, 54789, 69984, 83265, 90246, 35923, 55851])
]
private def row13 : MatrixRow := [
  (2923368, [66639, 80956, 76258, 66926, 62272, 69047, 76813, 59764, 54415, 71434, 61965, 58718, 65415, 86824, 62592, 78200, 70031, 82224, 77990, 73101, 81646, 82604, 75089, 81022, 52833, 78026, 63886, 65898, 88726, 78577, 91007, 76688, 70653, 91304, 73151, 77732, 70148, 79109, 84607, 59078]),
  (2576465, [46499, 85297, 80724, 47499, 52987, 69637, 48220, 95218, 61380, 84025, 38180, 58074, 91076, 46115, 46044, 86317, 57464, 63445, 38864, 71951, 86967, 81753, 29170, 71482, 70645, 62713, 94139, 74227, 65159, 106856, 97180, 44599, 25056, 61499, 23982, 52950, 54544, 49282, 43280, 111966])
]
private def row14 : MatrixRow := [
  (2870148, [73213, 78698, 78665, 81874, 79224, 58549, 57071, 70714, 58964, 70917, 88271, 54866, 61143, 67595, 74431, 78253, 63006, 82378, 81953, 73230, 70116, 61905, 74041, 83306, 59984, 81830, 72421, 64605, 63837, 86933, 89432, 80082, 80006, 63041, 73758, 69960, 49204, 66423, 83109, 63140])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71119 (40 * (71119 * 71119)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71119 (40 * (71119 * 71119)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 71119 (40 * (71119 * 71119)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x011ffe3 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011ffe3 : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011ffe3 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011ffe3 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011ffe3 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011ffe3 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 71119 40 certificate certificateShape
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

end Mask11FFE3

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask11E3FF.bound ψ hψ hmask
  · exact PuritySupport15.Mask11FFE3.bound ψ hψ hmask
