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

namespace Mask11FFE5

private def points : List Nat := [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [0, 2, 5, 6, 7, 8, 9, 10, 11, 15, 20]
private def I2 : List (Nat × Nat) := [(0, 2), (1, 4), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (12, 14), (14, 0)]
private def A2 : List (List Int) := [
  [6111, 1358, 403], [-926, -2643], [4864, -5552, -1354, -308], [-937, 5993, 6065],
  [3349, 4477], [2365, -3691], [-3102, 3530], [-2035, 1131, -2276, -1212, 7765],
  [4754, -4606, 2043, -1277], [-3669, 3860, -9252, -3481], [1716, -7808, 1571], [],
  [3661, 1541], [1542, 781], [2840, -4357], [-3483, 3894],
  [11784, -13514, -3534, -477], [-1897, 6802, 6293], [-4691, -997, -14, -1688], [-560, 202, 372, 283],
  [2737, 362, 8535], [-1958, -1330, 1627], [], [],
  [-1445, 1546, -1423, 1907, 2844], [8230, -7871, 4639, -537], [-12778, -1977, 544, -4193], [-5077, 10147, 598, -7816],
  [3376, -142, 12257], [-3208, 3747, -8841, -2908], [-1273, -4216], [2150, -9604, 1940],
  [7463, 1664, 875], [], [], [],
  [-10136, -1090, 305, -3124], [-4265, 10945, 1129, -7670], [3033, 557, 11917], [-4438, 2700, -5092, -5094, 15608],
  [-2003, -5166], [2529, 566, 7449], [212, -1269], [249, 148],
  [], [], [], [],
  [2321, -323, 8141], [-6293, 6278, -7737, -3169, 15981], [8454, -8266, 4284, -457], [4937, 480, 14806],
  [5841, 11664], [-1753, -1004, 260], [1040, 1896], [],
  [], [], [], [],
  [4519, -4987, 2580, -209], [-6364, -572, 86, -1926], [1629, 3296], [927, -4076],
  [], [], [], [],
  [], [], [], [],
  [-1262, 4433, -110, -4230], [1121, -4522], [-5874, 6906, -16508, -5423], [],
  [-1138, 79], [], [], [],
  [], [], [], [],
  [715, -4677, 1557], [-75, 458], [7206, 1560, 525], [6027, -6430, -1568, -257],
  [], [], [], [],
  [], [], [], [],
  [-4340, -3097, 4120], [-765, -1180], [-2046, 9168, 8975], [],
  [], [], [], [],
  [], [], [], [],
  [3937, -4895, -1391, -67], [-3864, 3253, -4819, -3453, 11066], [], [],
  [], [], [], [],
  [], [], [], [],
  [-713, 1443, -3062, -385]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [21661, -8683, -956, -13249, -5556], [296, 7942, -6896, -4695, -16601, -9388, -16045], [7475, -8206, -8881, -20241, -9221, 14527],
  [], [], [], [],
  [], [], [], [],
  [-5832, 23199, 12943], [9945, 346, 11571, 5493, -21975], [598, 7755, -7214, -4618, -16592, -9305, -15943], [24314, 2083, -14115, 1668],
  [], [], [], [11674, -6296, -9909, -14986, -7160, 14608],
  [8854, -20137, 7658, -359, 13386, -8979], [], [], [],
  [21974, -8783, -768, -13326, -5018], [18615, -11051, -285, -18075], [-16820, -5209, 14863, -10717, -5993], [6022, -18374, 8079, 1965, 12935, -10012],
  [], [], [], [11667, -6259, -9313, -16481, -7217, 13639],
  [], [], [], [24181, 1045, 10986],
  [9428, 2852, 12001, 7007, -22681], [1915, 5642, -8588, -5079, -18446, -10738, -18698], [13793, -5426, -9229, -13559, -6332, 13392], [9558, -18703, 10478, -2376, 8016, -7011],
  [], [], [], [],
  [], [], [-6988, 23262, 12402], [19795, 3076, -11796, 34],
  [18085, -10689, -289, -17265], [], [7513, -7208, -6784, -20750, -7428, 10065], [5627, -20565, 7654, -1674, 13461, -9363],
  [], [], [], [],
  [], [23548, 3583, 3274], [-19405, -8131, 13547, -8250, -6878], [10238, 1780, 12761, 6857, -23495],
  [], [], [11034, -5638, -11595, -9804, -7301, 16680], [5292, -17874, 6696, 989, 13014, -9324],
  [], [], [], [],
  [-20696, 10286, -11077, -5619], [21812, -8226, -130, -13016, -6689], [23583, 3207, 3261], [755, 7451, -7307, -4643, -17451, -9746, -16288],
  [-20015, -7746, 15030, -9682, -6999], [20308, 1742, -12048, 1569], [11586, 145, 13204, 5289, -25566], [15493, -9274, -256, -15213],
  [], [], [], [],
  [23479, 1142, 10739], [-22320, 10834, -11618, -5501], [16791, -9799, 141, -16233], [1347, 8146, -8082, -4857, -18225, -9636, -16525],
  [-17785, -10023, 15027, -8200, -7230], [27364, 4002, -16619, 136], [10025, -371, 11493, 3931, -22305], [6014, -19882, 6479, 594, 15107, -10068],
  [], [], [], [],
  [], [21703, -8273, 179, -13645, -5260], [-22436, 11069, -11650, -5694], [26360, 3250, 3690],
  [-6974, 21301, 11409], [21220, 869, 9644], [1081, 5803, -7002, -4338, -16412, -9407, -15783], [-18864, -8587, 15607, -9804, -7155],
  [], [], [], [],
  [], [], [], [],
  [], [21799, -9846, -534, -12840, -5403], [-21923, 10927, -12145, -5794], [1460, 5828, -7267, -4422, -17626, -9559, -16342],
  []]
private def w2 : List Nat := [43031, 74214, 79680, 76549, 78207, 92016, 81816, 78499, 84122, 76099, 78984, 0, 44210, 79973, 84560, 71622, 66313, 72033, 89850, 80930, 78989, 82288, 0, 0, 44085, 76896, 75335, 72321, 71792, 74657, 86955, 77300, 78869, 0, 0, 0, 39309, 76594, 75348, 65284, 77002, 74131, 80214, 84669, 0, 0, 0, 0, 41411, 60540, 76299, 79655, 73386, 83840, 82576, 0, 0, 0, 0, 0, 42398, 85287, 69813, 67075, 88373, 91096, 0, 0, 0, 0, 0, 0, 43040, 91037, 63508, 92797, 85514, 0, 0, 0, 0, 0, 0, 0, 43759, 79819, 81785, 77665, 0, 0, 0, 0, 0, 0, 0, 0, 42729, 78876, 72505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42928, 71963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44393]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [0, 2, 5, 6, 7, 8, 9, 10, 14]
private def I3 : List (Nat × Nat) := [(0, 3), (1, 5), (2, 8), (3, 9), (4, 10), (5, 11), (6, 7), (7, 13), (11, 12)]
private def A3 : List (List Int) := [
  [], [], [-11427, 2793], [-560, 3049],
  [-9111, 6098], [-3473, -3199], [1862, -936], [-21412, -11131, 18121, 3169],
  [-5008, 6592, -18879, 7146], [], [], [-2518, 1155],
  [-5822, -5324], [1434, -814], [-7081, 1197], [-668, 2932],
  [16874, 479, -7800, 18087], [-1774, -3998, 21543, 3991], [], [],
  [-3028, -39, 2158, 34], [-335, -1669, 8389, 1945], [6678, -35, -2954, 6132], [-803, -2598, -18],
  [-2051, 2912, -7328, 2642], [7224, 4151], [-2006, 1265], [],
  [], [], [3033, -265, -1008, 1899], [-1315, -9055, -45],
  [-1649, 498, -6761, 2554], [-5310, -3845, 4824, 1118], [64, 3386], [7616, 4902],
  [], [], [], [],
  [-533, 901, -2912, 1256], [-5162, -2448, 4253, 661], [691, -743, 4161, 1322], [-3167, 850],
  [193, 2909], [], [], [],
  [], [], [736, -564, 3753, 1068], [5277, -158, -2871, 4381],
  [5222, -670], [-1338, 790], [], [],
  [], [], [], [],
  [-1653, -3305, 8], [-362, 376], [6570, -855], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [7033, 17359, -19072, 11164, 11179, -544], [], [],
  [], [], [], [],
  [], [], [-386, -15882, 14569, 15145], [-22042, 11709, 4594, 511],
  [], [], [], [5056, 14968, -17614, 9415, 9847, -1341],
  [-2397, -18467, -6217, -18879, -5346, -3656], [], [], [14119, 1645, -19886, 9765],
  [4387, 20039, -5682, -17212], [-2978, -18883, -4633, -18425, -5976, -2426], [], [],
  [], [3258, 13884, -19475, 9380, 10230, -2479], [], [],
  [-15998, 830, 18756, -9291], [-294, -15696, 14417, 15111], [6905, 16732, -18088, 9286, 8366, -972], [-2355, -17357, -7149, -19413, -4747, -4605],
  [], [], [], [],
  [], [-22712, 12586, 4417, 427], [13344, 1741, -19805, 10937], [],
  [7509, 16542, -18733, 8865, 6619, -1172], [-2797, -18073, -5860, -19162, -5001, -3883], [], [],
  [], [], [4198, 19685, -5787, -16798], [-17359, 477, 20547, -9352],
  [], [], [2796, 15072, -17823, 8874, 11165, -2005], [-53, -19710, -8523, -17220, -7528, -2091],
  [], [], [], [],
  [], [-1066, -15882, 14855, 14952], [4132, 18904, -5365, -16228], [-22649, 12189, 4668, 619],
  [-16449, 992, 18181, -9620], [12789, 1672, -19022, 10017], [], [-2214, -20849, -7291, -20635, -6453, -3708],
  [], [], [4021, 18812, -5478, -16095], [-23958, 12815, 5002, 749],
  [-16663, 1109, 19476, -10187], [14782, 1339, -20226, 10404], [-253, -16634, 15194, 15741], [],
  []]
private def w3 : List Nat := [45000, 71777, 78380, 84875, 79252, 84188, 83743, 73959, 96197, 0, 45000, 87399, 79420, 85731, 82773, 78987, 86350, 95038, 0, 0, 44307, 77746, 74852, 82266, 77140, 81648, 86762, 0, 0, 0, 44304, 76887, 77002, 77551, 86097, 77708, 0, 0, 0, 0, 44441, 78637, 80989, 85275, 81475, 0, 0, 0, 0, 0, 44194, 76298, 83880, 82997, 0, 0, 0, 0, 0, 0, 44317, 88559, 80034, 0, 0, 0, 0, 0, 0, 0, 45000, 71303, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 6 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [0, 2, 5, 6, 7, 8, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 4), (1, 6), (2, 9), (3, 10), (4, 11), (5, 7), (6, 8), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [1592, 3617], [122, -2064], [-13141, 8667], [-3794, 8986],
  [9624, 2060], [3882, -6597, 16669], [-1567, -5038, 4187], [3815, -1113, 604, -15047],
  [-6699, 10273, -4937, 12256], [], [], [-8802, -4765],
  [10875, 2213], [1535, -2642, 6970], [-1226, -6361, 4727], [-8346, 5546],
  [-3351, 8035], [-981, -568, 1557, -1151], [-1378, -1075, -951, -3983], [-1889, 1421],
  [], [], [-584, -660, 2352, -2014], [-1752, -1844, -1803, -5629],
  [8072, 3390, -1616], [3508, -600, -277, -13631], [-3579, 6119, -1845, 6887], [1469, -1190],
  [-9835, -3493], [-3199, -6209], [], [],
  [], [5717, 2603, -1667], [2028, -773, 1039, -7607], [-3782, 5489, -3383, 6831],
  [-3060, -1860, 9047, -8644], [-7716, -2752], [7841, 815, 8235], [],
  [], [], [], [],
  [-1665, 2503, -738, 2872], [-2118, -1288, 7027, -7049], [-3266, -3008, -3192, -11482], [4850, 514, 4807],
  [-114, -3639], [-521, 1384], [], [],
  [], [], [], [-515, -1166, -1349, -4212],
  [6871, 1595, -826], [83, -3653], [-218, -2055], [],
  [], [], [], [],
  [], [], [1252, -524, 172, -5006], [-106, -331],
  [2363, -1770], [-9952, -5217], [], [],
  [], [], [], [],
  [], [], [-4045, 2711], [2621, -4340, 11079],
  [], [], [], [],
  [], [], [], [],
  [], [-589, -2999, 2332], [], [],
  [], [], [], [],
  [], [], [], [3090, 342, 3194]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-12532, -21300, -17169, -17490, -8891], [2934, -7093, -13048, -22357, -13600, -1563], [],
  [], [], [], [],
  [], [], [], [6507, -8652, -20695, 6812, -796],
  [-9706, -10940, -11459, -8493, -14356], [14628, -18640, 10144, -10093], [], [],
  [], [-936, -8170, -10605, -23328, -11099, -2463], [-5507, 7269, -17890, -14456, 11346, 5560], [],
  [], [], [9424, -24328, -4135, -2953], [-15965, 247, 7869, 19492],
  [-6105, 8646, -18261, -12752, 11438, 3780], [], [], [],
  [4365, -5344, -12431, -20648, -12487, -857], [], [], [10888, -17363, 19407],
  [6916, -9015, -20488, 11331, -1511], [-10645, -14666, -13019, -12078, -10909], [4908, -4180, -12852, -21123, -10032, 1123], [-6738, 6256, -19043, -14165, 8808, 4751],
  [], [], [], [],
  [], [15695, -19531, -14409], [11004, -14061, 7417, -7335], [8602, -22202, -5638, -991],
  [], [3783, -4497, -11652, -21521, -10025, -293], [-5674, 4920, -17985, -16176, 9469, 7113], [],
  [], [], [], [-14978, 49],
  [-15810, 255, 7620, 18313], [7778, -10486, -23140, 9842, -351], [], [],
  [4721, -3088, -12135, -22933, -7907, 1634], [-6222, 4123, -17581, -15413, 7842, 6577], [], [],
  [], [1408, -23160], [-11915, 62], [10791, -17074, 20081],
  [15127, -19200, 10599, -10542], [7953, -10348, -23419, 11263, -1211], [9630, -24717, -4756, -2380], [-11624, -18945, -16333, -15874, -10213],
  [-17558, 402, 8408, 20612], [], [], [],
  [1566, -25479], [14593, -22699, -15301], [-19070, 919, 8517, 22115], [15037, -19184, 9592, -9298],
  [7578, -10233, -22688, 10064, -504], [11175, -28854, -7329, -1933], [-10454, -15823, -12740, -12612, -8385], [-4781, 7418, -16222, -13619, 11809, 5481],
  [], [], [], [],
  [], [], [], [],
  [], [11781, -20111, -13311], [9930, -15761, 18933], []]
private def w4 : List Nat := [44217, 73965, 76438, 79918, 81178, 81795, 85558, 100770, 71167, 55476, 0, 39990, 75530, 82262, 78644, 84994, 76065, 79186, 70891, 90092, 0, 0, 44480, 80267, 78294, 67393, 76350, 78773, 68247, 117559, 0, 0, 0, 42886, 79417, 78168, 72272, 74289, 74870, 80167, 0, 0, 0, 0, 44106, 75649, 73401, 81056, 80414, 78119, 0, 0, 0, 0, 0, 43940, 82121, 63476, 69042, 108782, 0, 0, 0, 0, 0, 0, 43651, 79794, 81996, 86768, 0, 0, 0, 0, 0, 0, 0, 45000, 84012, 76555, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 83987, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44005]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 6 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [0, 2, 5, 6, 7, 8, 9, 12, 13]
private def I5 : List (Nat × Nat) := [(0, 5), (1, 2), (2, 10), (3, 11), (4, 7), (5, 8), (6, 9), (9, 12), (10, 13)]
private def A5 : List (List Int) := [
  [], [], [-14699, -248], [-5801, -1487],
  [789, -582], [4012, 2683], [3186, 5748], [1467, 16815, -10570, 15813],
  [458, -705, -25368, 3082], [], [], [445, -405],
  [7100, 4357], [6401, 11206], [-8249, -313], [-9920, -2463],
  [-17595, -16515, 8366, 4393], [14212, 2772, 19067, 12105], [], [],
  [2827, 323, 3308, 2014], [4207, -3161, -7059], [1036, 7001, -4543, 6685], [291, -72, -7303, 1231],
  [-5798, -9375, 5055, 3176], [3190, 4067], [-4243, 1407], [],
  [], [], [140, 3362, -1878, 3053], [428, -444, -12372, 1404],
  [-5706, -5525, 2933, 1711], [5354, 958, 7315, 4590], [-6204, 2151], [-2146, 2359],
  [], [], [], [],
  [-4496, -3436, 1515, 798], [5932, 576, 6753, 4593], [6181, -5179, -10171], [-3715, 4128],
  [2987, 2286], [], [], [],
  [], [], [1024, -1261, -3137], [252, 6668, -4080, 6267],
  [2118, 1721], [3370, -5349], [], [],
  [], [], [], [],
  [-246, -630, -5979, 92], [2263, -3112], [3292, 4767], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-4183, 6103, 4797, -24883, 11241, 13117], [], [],
  [], [], [], [],
  [], [], [-22557, -10906, -3972, 14462], [18183, 5654, 16252, 1005],
  [], [], [], [-3380, 5046, 4322, -21571, 10357, 11613],
  [-348, 1425, 4063, -14595, -7795, -21950], [], [], [22198, -1012, 9210, 9346],
  [4490, -16420, 14430, -10741], [-1209, 2874, 484, -14708, -5572, -22166], [], [],
  [], [-3472, 5374, 4972, -20551, 9532, 12244], [], [],
  [-3580, -7460, 21181, 6740], [-19680, -10091, -4135, 11858], [-3536, 5296, 5454, -20575, 10693, 11594], [-1241, 3231, 932, -14593, -5711, -22092],
  [], [], [], [],
  [], [17764, 5072, 15674, 1110], [22418, -699, 9790, 9881], [],
  [-3208, 5000, 4147, -22101, 10015, 11633], [-2478, 2993, 763, -14021, -5329, -22680], [], [],
  [], [], [4802, -18431, 16257, -12074], [-4290, -8639, 25280, 8148],
  [], [], [-3145, 5235, 5464, -19970, 9675, 12812], [-2354, 5329, 2594, -13826, -5769, -22349],
  [], [], [], [],
  [], [-3779, -8218, 21585, 7275], [22253, -1022, 9926, 9493], [-19549, -9393, -2680, 13272],
  [4890, -18405, 16102, -12030], [17052, 5473, 15553, 1022], [], [],
  [], [], [19214, 6113, 17601, 1491], [-4006, -8332, 23625, 7713],
  [21770, -886, 8961, 9172], [-20239, -9988, -3840, 12461], [3720, -15493, 13565, -10253], [-1796, 4155, 3035, -17590, -7805, -27213],
  []]
private def w5 : List Nat := [45000, 70233, 66558, 84908, 91825, 89424, 79197, 87663, 87309, 0, 45000, 88595, 85860, 79329, 81764, 74850, 86416, 84011, 0, 0, 43844, 78690, 77106, 79099, 73428, 88630, 83072, 0, 0, 0, 43789, 74902, 77439, 78352, 83599, 84335, 0, 0, 0, 0, 43251, 77135, 75390, 85771, 87334, 0, 0, 0, 0, 0, 44375, 76744, 81294, 84030, 0, 0, 0, 0, 0, 0, 43186, 91074, 91170, 0, 0, 0, 0, 0, 0, 0, 45000, 62971, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 6 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [0, 2, 5, 6, 7, 8, 9, 11, 12, 16]
private def I6 : List (Nat × Nat) := [(0, 6), (1, 3), (2, 11), (3, 7), (4, 8), (5, 9), (6, 10), (8, 12), (9, 13), (13, 14)]
private def A6 : List (List Int) := [
  [], [181, 14777], [-1687, -709], [1061, -550],
  [3320, -1155, 6892], [-470, 489], [168, 117], [-379, 7936, -1867, -1640],
  [2173, 6387, 8074, -12431], [-6195, 20959, 7061], [], [],
  [5575, -2114, 9564], [-80, 355], [4092, 5637], [-1978, -825],
  [-261, 102], [257, 3816, -1312, -77], [7837, -3249, 1183, 4503], [3044, -18580, 7137],
  [], [], [4395, -3728, 605], [-867, 15064, -4766, -3341],
  [809, 3880, 4824, -6369], [1391, 7415, -3553, 416], [9896, -2754, 2353, 5952], [-1526, 4340, 1309],
  [-7521, 4305], [], [], [],
  [], [546, 2600, 3216, -6021], [1229, 8471, -3902, 489], [7661, -1564, 2598, 4253],
  [6832, -5011, 830], [-11308, 6472], [3809, -23893, 9268], [-2787, -3860],
  [], [], [], [],
  [4943, -4109, -208, 2672], [9713, -7194, 926], [-512, 10998, -3079, -2625], [-270, -3900, 675],
  [3556, 3524], [-273, -157], [], [],
  [], [], [], [106, 1982, 592, -551],
  [1455, 3833, 4829, -6175], [1039, 1037], [-10277, -8321], [24, 65],
  [], [], [], [],
  [], [], [1326, 5935, -3292, 581], [-4491, -3648],
  [-6957, 24164, 8295], [], [], [],
  [], [], [], [],
  [], [-965, -1849], [-2662, -1543], [33, 9205],
  [], [], [], [],
  [], [], [], [],
  [-45, -177], [], [], [],
  [], [], [], [],
  [], [], [], [1331, -450, 1840]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [3558, -21148, -20335], [6059, 17440, 7563, -17114, -6892, 3664], [],
  [], [], [], [],
  [], [], [], [-28328, 424, 4060],
  [-2926, 6341, -3206, 20953, 17672], [-21841, -13039, 14221, 1892], [], [],
  [], [5937, 17310, 8618, -17414, -5767, 5740], [6446, 2683, -7009, -23351, 9535, 1806], [],
  [], [], [-15687, 2311, 11128, 20305], [6858, 5362, 17759, -23110, -615],
  [3895, 2480, -5668, -24725, 10609, 441], [], [], [],
  [7284, 15009, 5663, -17590, -2116, 9065], [], [], [],
  [-14277, 15661, -6064, 17288], [-4293, 5844, -2744, 20008, 18347], [6295, 16887, 7121, -16153, -3601, 6413], [6112, 2302, -6278, -23359, 8692, 1686],
  [], [], [], [],
  [], [], [-21462, -12772, 13698, 2197], [-16775, 2763, 11500, 22226],
  [], [7287, 16720, 6586, -18207, -3894, 7359], [3397, 2302, -4611, -25617, 10626, -514], [],
  [], [], [], [],
  [6505, 4951, 18710, -21589, -760], [-15504, 17311, -6390, 19045], [], [],
  [7072, 16253, 6886, -17971, -3002, 8611], [5116, 2772, -5934, -23735, 11218, -551], [], [],
  [], [], [-23879, 523, 3389], [3302, -18646, -18071],
  [-14204, 2015, 10191, 18160], [-5247, 6438, -1647, 20622, 14858], [5766, 4139, 17994, -18632, -862], [-20691, -12165, 13241, 1689],
  [-12982, 13753, -5828, 15549], [], [], [],
  [-7737, -893], [-4792, -9452], [-13122, 13857, -5910, 15725], [-13498, 2204, 9928, 17438],
  [-1020, 4439, -2942, 18231, 18148], [5799, 2983, 19585, -16235, 610], [-18392, -10257, 11723, 618], [3308, 2698, -5064, -27717, 13233, -2043],
  [], [], [], [],
  [-26755, 735, 3889], [-5239, -10252], [3509, -18922, -18182], [],
  [-7649, -1097], [-5110, 7323, -2911, 22106, 17200], [7045, 5781, 17842, -24212, -982], []]
private def w6 : List Nat := [45000, 71486, 79313, 80549, 77769, 79165, 75819, 87434, 103703, 49951, 0, 45000, 71005, 73711, 77720, 74006, 72814, 84922, 109700, 58770, 0, 0, 43320, 68043, 81495, 77581, 75807, 86881, 83924, 83425, 0, 0, 0, 42316, 80256, 76858, 81051, 75625, 56949, 112238, 0, 0, 0, 0, 42573, 72275, 74731, 83108, 84190, 84946, 0, 0, 0, 0, 0, 44768, 78156, 82178, 76754, 119999, 0, 0, 0, 0, 0, 0, 42591, 86654, 55879, 117014, 0, 0, 0, 0, 0, 0, 0, 44782, 69956, 72126, 0, 0, 0, 0, 0, 0, 0, 0, 44998, 70571, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44731]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 6 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [0, 2, 5, 6, 10, 15, 20]
private def I7 : List (Nat × Nat) := [(0, 7), (1, 9), (2, 12), (3, 13), (7, 14), (12, 0), (14, 2)]
private def A7 : List (List Int) := [
  [989, 950, -370], [], [-1500, 683, -2406], [],
  [1574, 572, -1794], [151, -46, -37], [-2650, -2161, 3339], [],
  [], [], [], [5573, -26815],
  [], [], [], [],
  [-799, -382, 1225], [], [-2241, 4681, -3252], [-32, -516, -164],
  [231, 577, 2703], [], [], [],
  [150, -1286], [], [], [],
  [], [], [], [],
  [-22, 239, 72], [-1140, -1498, -2154], [-79, -91, -537], [],
  [], [], [], [],
  [989, 13, 277], [-1800, -335, 2431], [], [],
  [], [], [], [],
  [-234, 496, -250]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [-10767, 11505, -22742, -5866, 3028], [-1919, -23967, -7733, 4478, 12050], [],
  [], [], [], [],
  [], [], [-1503, -24140, -6774, 4186, 12254], [],
  [], [], [], [],
  [-10864, 11608, -22307, -5498, 3495], [], [19702, -14165], [],
  [], [], [], [],
  [-11149, 12191, -22148, -4447, 3857], [], [-536, -25031, -5832, 4181, 11557], [24496, -19912],
  [], [], [], [],
  [], [-11158, 13227, -21873, -3633, 3662], [], [-2791, -22876, -8522, 4312, 13698],
  [], [], [], [],
  [], [], [-11150, 12568, -22160, -4161, 3465], [-1560, -24100, -6515, 4058, 12525],
  []]
private def w7 : List Nat := [44898, 120000, 79645, 120000, 79792, 79543, 78697, 0, 45000, 120000, 90559, 82494, 120000, 120000, 0, 0, 44885, 120000, 77529, 79758, 79973, 0, 0, 0, 44915, 70172, 120000, 120000, 0, 0, 0, 0, 44995, 79092, 79850, 0, 0, 0, 0, 0, 44945, 79584, 0, 0, 0, 0, 0, 0, 44980]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 5 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [0, 2, 5, 9, 14, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 8), (1, 10), (2, 13), (6, 12), (11, 14), (13, 1), (14, 3)]
private def A8 : List (List Int) := [
  [48, -230, -3732], [], [], [7431, -8904],
  [3327, -5020], [], [-1288, 5126], [],
  [1358, 1809], [16847, 3568], [], [10291, 6952],
  [-10045, 4076], [], [], [],
  [], [12019, -19622], [], [],
  [-120, -3685, -29503], [], [], [],
  [], [-11870, 4835], [-2437, 9143], [928, 3085],
  [], [], [], [],
  [], [63, -1389, -12371], [2330, -2928], [],
  [], [], [], [],
  [3607, 1470], [10376, 7164], [], [],
  [], [], [], [],
  []]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [-13160, 20910, -17815], [27966, 6036, 1944], [],
  [], [], [], [],
  [18831, -868, 18800], [-6776, 12954, 19758], [23230, 5812, 2230], [],
  [], [], [], [],
  [], [14928, 5595, -24754], [-9235, 16943, 25869], [],
  [], [], [], [-11373, 18876, -15581],
  [-10881, 16740, -14610], [-8299, -14983], [12393, 4538, -20405], [30063, 7190, 2629],
  [], [], [], [],
  [], [20139, 113, 18875], [-10368, -18492], [-9094, 17877, 27488],
  [], [], [], [],
  [], [], [16256, -542, 15985], [12532, 4678, -20796],
  []]
private def w8 : List Nat := [44299, 120000, 91080, 69929, 87582, 73610, 77486, 0, 44743, 105172, 67922, 97619, 78683, 89795, 0, 0, 45000, 93525, 90472, 81907, 75797, 0, 0, 0, 45000, 63666, 93049, 83059, 0, 0, 0, 0, 45000, 54356, 93295, 0, 0, 0, 0, 0, 44241, 81480, 0, 0, 0, 0, 0, 0, 45000]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 3 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [0, 2, 8, 9, 13, 15, 20]
private def I9 : List (Nat × Nat) := [(0, 9), (1, 11), (5, 12), (6, 13), (10, 14), (12, 1), (14, 4)]
private def A9 : List (List Int) := [
  [], [], [-11057, -15781], [],
  [596, 95], [-5206, -20408], [], [],
  [746, -738], [3885, -11429], [], [6466, -10358],
  [4184, 5691], [], [], [],
  [], [], [], [],
  [-3975, -6292], [], [], [],
  [605, -146], [9398, 13590], [], [12188, -15788],
  [], [], [], [],
  [], [-3491, -5340], [-3436, -4639], [],
  [], [], [], [],
  [132, -1913], [5768, -10484], [], [],
  [], [], [], [],
  [777, 3064]]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [], [5874, -28137, 10193], [],
  [], [], [], [],
  [-3259, 26814, 7821], [3621, -25048, -8165], [], [],
  [], [], [], [],
  [-20388, -9159], [-22386, -16971], [6031, -27825, -7404], [],
  [], [], [], [],
  [-21109, -8937], [7886, 19245], [6152, -29846, 9878], [-23211, -16501],
  [], [], [], [],
  [], [-3218, 25693, 9998], [10992, 26158], [5948, -28724, -7852],
  [], [], [], [],
  [], [], [-2691, 21613, 7760], [5506, -26631, 8331],
  []]
private def w9 : List Nat := [45000, 120000, 101433, 80542, 93708, 97820, 73495, 0, 44944, 112713, 76728, 90916, 77965, 84640, 0, 0, 45000, 120000, 68689, 81477, 92251, 0, 0, 0, 44979, 65797, 79746, 100109, 0, 0, 0, 0, 45000, 71858, 91603, 0, 0, 0, 0, 0, 44815, 72393, 0, 0, 0, 0, 0, 0, 44500]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 3 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [0, 2, 7, 8, 12, 20]
private def I10 : List (Nat × Nat) := [(0, 10), (1, 7), (4, 12), (5, 13), (9, 14), (14, 5)]
private def A10 : List (List Int) := [
  [], [-11376, -6017], [-9170, -7657], [],
  [], [], [], [],
  [], [], [-4632, -669], [],
  [], [], [651, -757], [],
  [], [-9345, -4618], [], [],
  [], [], [23778, 25846], [],
  [], [], [], [],
  [], [-3049, -2267], [], [],
  [], [], [], [6693, 7308]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [3689, -9630, -34809], [], [],
  [], [], [], [12571, -24289],
  [9512, -18066], [2467, -6570, -23992], [], [],
  [], [13759, -13764], [], [],
  [], [], [], [-13614, 16059],
  [13888, -14397], [], [3122, -8180, -30888], [],
  [], [], [], [],
  [], [], [-13580, 16632], []]
private def w10 : List Nat := [45000, 111718, 92019, 120000, 99992, 54099, 0, 45000, 88756, 120000, 118904, 82600, 0, 0, 44950, 120000, 68463, 95628, 0, 0, 0, 45000, 58329, 97838, 0, 0, 0, 0, 45000, 96224, 0, 0, 0, 0, 0, 40089]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [0, 2, 6, 7, 11, 16, 20]
private def I11 : List (Nat × Nat) := [(0, 11), (1, 8), (3, 12), (4, 13), (8, 14), (13, 0), (14, 6)]
private def A11 : List (List Int) := [
  [], [12020, -4563, -15179], [-2015, -5818], [5181, 6151],
  [2526, -5265], [], [], [],
  [], [], [], [-565, -566],
  [-10068, -6911], [-16206, 13530, -12317], [], [],
  [], [-5003, -1811], [], [-17472, 18874, -9203],
  [], [], [], [],
  [], [-4954, -3608], [], [14711, -4770, -18128],
  [], [], [], [],
  [-2356, 1440, -2258], [9249, -3195, -11472], [-1047, -1360], [],
  [], [], [], [],
  [-275, 723], [3737, -6142], [], [],
  [], [], [], [],
  []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [9628, -10, 8479, -24717], [25544, 15659, -15858, 4468], [],
  [], [], [], [],
  [9106, 18865, -7097], [-2921, 6315], [], [-8005, 21425, -8580],
  [], [], [], [],
  [9605, 19946, -7569], [-4584, 7222], [23285, 14148, -14499, 4697], [],
  [], [], [], [],
  [10156, 21075, -7824], [9275, 76, 7724, -24264], [21833, 13306, -14116, 5137], [-8438, 24353, -9486],
  [], [], [], [],
  [], [], [9657, 397, 10168, -24994], [18491, 11304, -10509, 1639],
  [], [], [], [],
  [], [], [8964, -59, 8865, -23200], [-5652, 15542, -6113],
  []]
private def w11 : List Nat := [45000, 100214, 118103, 113106, 87869, 81223, 61543, 0, 45000, 90163, 71268, 83245, 88083, 87708, 0, 0, 45000, 118583, 76031, 82689, 92630, 0, 0, 0, 45000, 80407, 78924, 91609, 0, 0, 0, 0, 44362, 79489, 84992, 0, 0, 0, 0, 0, 44969, 101872, 0, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 4 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2758960, [74546, 60429, 100122, 70826, 81759, 71929, 61104, 68135, 85127, 63943, 63637, 54140, 53792, 70949, 89305, 71058, 62009, 64082, 68761, 69070, 68409, 61731, 59609, 58856, 55416, 78240, 57723, 72378, 61261, 65763, 62598, 73091, 78767, 66414, 64287, 73706, 89339, 69595, 64020, 73034]),
  (2855189, [59640, 109988, 42992, 69814, 44114, 80308, 89476, 72379, 75283, 26590, 75887, 40940, 82591, 66556, 47226, 85687, 37620, 75001, 82057, 72089, 68687, 108651, 66577, 35710, 99233, 95915, 104977, 71952, 68937, 98270, 72717, 90635, 78333, 71280, 48781, 58540, 109332, 59687, 22067, 88670]),
  (2642601, [57345, 90594, 73324, 55412, 56390, 76254, 52226, 55105, 92009, 92505, 88835, 44839, 102541, 74738, 58147, 73027, 58256, 72362, 57600, 61775, 67690, 51511, 78188, 113983, 43257, 39015, 51113, 50732, 71753, 92033, 50108, 26289, 62899, 75658, 58490, 27176, 62931, 104345, 34741, 87405]),
  (2626379, [45687, 67813, 57118, 63504, 70346, 58270, 80382, 56696, 65273, 85381, 28210, 73326, 34816, 69969, 81745, 74955, 63220, 64157, 72462, 87110, 38168, 51008, 86977, 67869, 105849, 71367, 52507, 61066, 62452, 125588, 72999, 64934, 66657, 47981, 103868, 23449, 78032, 31482, 92110, 21576]),
  (2689756, [47818, 23911, 76366, 28028, 99668, 61496, 36481, 103552, 46828, 63761, 59527, 67462, 109149, 69148, 49701, 66102, 79330, 52208, 55276, 97606, 57325, 63939, 68833, 30801, 64591, 86933, 101274, 73666, 75875, 66594, 64277, 36834, 89344, 93747, 98349, 69569, 35863, 66103, 70622, 81799]),
  (2712583, [79003, 36493, 91347, 65076, 50556, 82252, 75918, 90846, 72577, 63509, 73761, 94242, 50982, 39931, 7716, 53220, 65344, 60737, 52662, 47721, 57137, 81564, 71153, 86255, 56988, 87716, 39441, 82418, 127474, 91479, 82507, 93428, 44545, 96478, 40854, 85420, 73388, 57509, 58358, 44578]),
  (2812047, [56383, 54920, 43368, 103683, 106929, 60149, 56334, 71165, 63816, 84751, 108187, 81071, 68357, 89275, 57414, 41877, 103728, 84017, 81880, 54848, 61039, 85188, 60052, 108944, 80401, 67140, 55339, 74352, 53304, 57066, 68915, 64144, 114574, 22683, 55241, 81303, 73137, 22282, 53437, 81354]),
  (2668807, [56684, 43874, 37042, 105200, 41174, 69683, 46906, 89024, 18040, 60009, 68858, 82322, 74100, 50913, 100269, 66407, 25628, 60777, 78297, 99535, 107972, 55455, 84418, 90287, 64986, 72347, 45774, 69093, 32244, 46801, 73831, 71929, 57032, 92786, 46214, 71112, 74917, 78410, 87031, 71426]),
  (2716082, [96579, 79293, 70976, 97269, 21298, 39198, 64000, 80276, 85749, 90979, 41340, 91871, 50675, 82737, 64472, 31385, 97044, 80580, 57692, 77861, 64464, 54150, 83358, 38999, 71696, 69945, 112886, 66076, 61746, 58352, 50142, 62442, 62164, 40733, 38562, 91018, 55208, 114892, 58945, 59030]),
  (2756837, [56200, 59456, 110768, 42582, 61629, 27534, 91375, 37559, 71067, 49149, 86344, 99827, 88473, 82215, 106371, 56227, 71226, 69869, 91989, 36370, 92903, 79946, 69267, 68686, 77370, 27183, 96844, 88034, 70953, 36348, 110859, 65824, 29013, 68518, 71200, 54427, 66914, 57568, 69821, 58929]),
  (2921162, [91479, 77464, 44986, 83797, 66092, 96655, 70269, 10651, 95246, 68041, 89042, 80642, 103749, 76667, 49112, 75884, 75015, 86396, 77620, 88687, 73696, 79156, 38449, 49808, 32161, 77508, 62989, 122643, 44696, 75532, 60355, 72915, 57328, 73489, 103312, 87550, 63302, 86642, 112095, 40042]),
  (3136542, [89198, 86592, 58794, 87198, 90717, 50380, 79910, 67585, 71926, 69512, 62716, 18471, 63243, 124281, 79192, 86659, 70999, 71894, 62691, 94954, 94466, 69052, 89577, 96891, 65938, 74926, 78257, 52477, 121552, 66988, 110602, 100949, 85395, 98107, 70447, 82129, 44858, 78705, 103863, 64451]),
  (2609559, [64804, 49526, 31735, 110305, 36960, 52300, 50409, 84343, 21642, 45859, 77201, 87319, 81580, 57422, 99102, 73299, 41309, 65869, 71439, 56986, 90524, 23855, 70573, 88282, 69668, 87203, 41632, 38007, 38757, 45818, 65149, 88682, 56247, 107723, 87841, 89731, 78338, 65292, 55437, 61391]),
  (3011807, [100453, 112883, 65492, 67723, 100976, 64960, 90545, 75153, 79726, 55624, 60619, 46347, 50165, 113691, 71169, 64073, 35893, 74873, 44510, 86464, 78439, 64851, 81232, 120141, 55984, 81252, 100347, 61482, 99926, 47878, 81174, 88653, 82275, 89568, 72737, 71468, 29135, 55684, 106940, 81302]),
  (2682147, [44172, 79853, 79429, 66789, 50418, 100436, 47445, 58048, 75440, 92216, 105200, 33308, 80604, 59767, 53132, 90200, 61173, 69044, 61158, 68253, 71734, 41326, 78290, 108103, 63407, 37247, 66550, 41667, 90718, 75567, 51541, 30495, 57653, 40311, 90300, 39546, 77035, 115890, 47824, 80858])
]
private def row1 : MatrixRow := [
  (2761399, [73263, 70376, 84504, 73459, 75315, 72756, 65002, 74560, 81465, 84763, 74933, 64454, 75268, 66980, 86977, 49793, 55167, 55896, 68295, 60902, 54183, 78601, 63301, 50756, 64664, 72238, 60901, 63316, 80807, 51477, 69084, 82783, 71383, 69919, 66092, 61522, 83463, 60571, 79715, 62495]),
  (2764982, [69692, 31112, 96101, 66595, 36113, 82136, 102798, 95546, 60866, 60162, 67700, 83415, 61435, 34322, 10792, 70608, 78011, 63753, 83460, 52153, 64330, 69088, 62582, 103689, 50724, 104018, 38994, 92519, 127064, 81246, 75748, 93942, 62488, 71807, 57224, 70901, 56733, 75708, 56870, 42537]),
  (2994029, [33609, 71754, 59182, 95381, 120443, 97035, 42323, 75155, 65564, 79603, 82633, 100290, 81026, 75158, 64820, 44986, 85695, 90837, 116415, 44731, 82787, 69674, 68773, 98700, 96663, 55607, 68989, 92398, 55789, 72728, 79056, 74682, 128300, 42986, 45736, 85997, 57495, 53216, 68536, 69277]),
  (2667416, [73510, 63930, 69269, 81152, 68661, 70020, 53807, 62018, 102463, 96076, 93831, 24978, 86073, 71789, 58204, 84865, 63635, 70792, 75063, 35255, 56821, 49813, 80034, 105398, 43514, 32302, 77846, 59978, 70352, 95082, 29208, 8442, 54966, 89203, 56333, 39532, 87451, 88639, 55960, 81151]),
  (2686526, [51003, 66617, 39361, 66766, 96045, 41182, 85166, 69025, 57146, 95627, 45112, 92207, 30601, 78264, 71618, 77719, 78747, 65647, 84140, 68482, 57423, 70326, 108949, 63882, 96427, 80049, 48244, 61415, 54775, 109275, 34489, 77195, 35161, 59413, 116240, 17733, 71813, 41445, 89367, 32430]),
  (2931319, [58293, 42310, 92514, 44370, 79054, 56431, 56455, 129509, 64505, 75358, 71501, 69448, 97425, 59535, 67828, 97436, 85520, 60570, 65826, 118627, 68034, 64626, 55124, 55782, 56843, 96463, 111868, 64681, 65260, 75539, 77301, 27961, 101274, 78883, 93982, 67359, 60667, 56192, 90726, 70239]),
  (2824552, [89937, 76097, 45027, 58476, 64778, 102264, 67059, 5098, 84404, 54646, 95542, 77976, 101703, 79092, 49270, 78209, 79075, 75379, 59828, 91238, 62132, 71332, 49071, 49051, 27860, 84169, 49952, 132362, 37592, 59379, 64011, 81263, 57801, 58526, 109521, 96845, 75026, 90538, 92477, 40546]),
  (3056191, [79888, 86352, 56413, 96355, 99521, 62807, 85066, 45058, 77294, 74047, 55577, 33990, 56648, 130506, 66094, 82916, 58057, 74902, 47408, 92377, 92018, 56719, 76632, 96598, 64306, 77622, 81179, 53586, 119260, 62742, 108183, 89569, 78556, 100606, 67679, 83541, 42472, 69915, 95222, 78510]),
  (2595065, [58510, 33033, 44413, 105853, 33055, 51709, 43247, 72799, 14534, 51103, 70885, 66736, 70537, 57251, 109953, 58066, 21292, 76819, 66798, 81848, 88456, 31268, 78185, 99794, 68768, 84054, 32863, 55893, 29322, 46341, 65137, 85275, 64215, 111622, 68590, 77095, 80708, 87669, 72440, 78929]),
  (2615636, [95268, 66522, 54485, 95371, 36026, 47014, 76857, 80189, 71125, 93724, 54389, 94083, 38390, 78786, 68430, 35948, 79224, 69946, 47521, 77561, 65698, 34604, 85645, 32218, 61404, 62339, 125616, 60420, 57010, 60521, 55167, 57738, 68193, 27922, 29571, 94641, 61671, 108676, 52628, 53095]),
  (2751076, [60212, 70104, 113179, 33365, 49382, 34878, 77584, 52629, 65959, 30326, 96744, 96435, 71532, 97158, 90909, 65198, 84205, 68721, 100946, 44115, 88676, 61697, 76966, 56347, 75734, 29972, 90623, 88794, 72719, 53298, 107855, 59882, 15921, 70401, 74614, 66378, 58907, 53387, 70264, 75060]),
  (2700580, [70131, 59473, 115192, 49235, 71887, 22942, 85908, 24361, 69005, 38793, 73438, 78766, 67299, 43929, 89944, 63726, 75782, 77183, 88325, 69420, 96283, 89108, 56245, 90131, 78205, 9331, 111433, 73375, 68373, 38631, 100093, 74599, 36813, 67128, 94785, 59735, 68972, 46100, 43270, 63231]),
  (2735904, [93146, 78327, 77200, 100898, 18039, 60770, 66599, 75440, 43439, 96566, 23176, 88363, 62724, 87442, 93568, 43044, 93658, 96326, 38344, 79703, 78719, 73265, 59441, 42149, 76852, 47110, 87558, 76884, 85992, 76619, 45894, 58015, 83405, 36673, 50214, 84334, 53217, 105042, 48762, 48987]),
  (2767174, [54051, 37801, 76352, 34409, 94688, 63048, 21261, 115609, 57586, 63499, 69056, 77873, 97876, 51284, 50899, 88731, 77614, 68948, 33858, 97222, 79713, 89381, 41866, 41998, 58280, 94828, 118864, 40913, 58712, 81760, 77288, 47075, 77278, 79978, 89926, 70374, 53612, 60162, 95469, 78032])
]
private def row2 : MatrixRow := [
  (2724272, [82289, 66146, 82065, 67339, 88371, 68994, 67789, 75156, 77979, 69197, 66855, 63972, 60464, 66341, 88532, 73774, 68192, 63798, 69826, 60677, 83288, 59712, 54327, 51303, 47055, 80790, 57490, 61576, 66745, 67422, 61893, 81488, 68723, 54498, 55515, 58981, 74459, 65737, 67043, 78471]),
  (2831544, [73282, 74503, 52408, 35443, 63255, 93573, 114026, 80147, 84166, 80724, 63627, 59312, 44904, 46312, 79231, 80675, 109071, 67193, 65915, 54889, 34949, 79080, 72804, 61480, 78335, 58255, 35416, 55573, 27864, 60289, 103295, 50276, 79036, 97659, 70161, 105514, 68759, 87745, 78082, 104316]),
  (2827887, [68596, 87226, 44316, 69617, 48847, 89209, 104478, 50059, 59781, 34242, 103957, 56063, 71202, 68728, 68242, 79783, 50120, 57588, 79878, 78318, 64432, 100429, 67615, 34972, 101807, 81307, 109343, 73657, 69831, 78051, 49264, 88344, 95071, 88959, 38201, 35851, 91223, 67057, 38412, 83811]),
  (2936116, [78707, 63224, 47752, 77287, 54532, 94780, 96197, 42453, 74892, 45216, 97413, 62599, 70061, 77459, 70314, 86505, 47280, 57875, 91335, 90915, 85483, 102800, 78330, 38555, 121203, 90127, 95776, 83473, 82654, 76223, 38416, 72787, 84825, 87240, 45788, 51393, 85604, 60727, 25364, 102552]),
  (2863638, [78542, 85776, 54288, 49815, 71781, 80007, 116332, 64990, 60580, 68759, 44602, 65173, 56243, 46745, 73038, 85062, 102559, 55345, 60835, 50127, 61351, 105780, 84021, 69621, 70588, 62099, 40738, 36893, 42498, 68746, 97831, 42280, 70895, 79917, 73205, 117745, 72317, 85404, 95591, 115519]),
  (2668678, [67170, 78234, 75731, 66044, 53912, 75120, 57720, 60654, 96650, 86858, 95955, 46167, 97076, 82532, 48754, 91732, 56662, 73590, 57546, 54649, 71874, 55669, 78112, 113311, 49221, 34336, 60026, 29421, 67425, 90138, 43862, 24635, 57309, 61819, 64824, 39705, 76493, 104564, 50122, 73056]),
  (2551501, [46294, 67900, 51016, 64707, 81368, 65256, 80886, 55676, 75665, 66703, 34068, 85689, 20308, 77064, 68048, 59318, 59515, 61489, 62811, 74971, 43663, 54496, 101097, 65021, 91342, 71204, 53489, 62748, 57985, 104776, 42290, 68272, 57294, 52127, 106977, 20293, 66110, 41749, 91651, 40165]),
  (2735982, [54368, 22209, 87670, 45869, 93058, 43736, 40112, 102926, 63105, 71715, 63722, 63147, 96967, 35893, 52076, 66273, 81892, 62111, 57290, 116148, 71979, 91993, 46936, 50679, 62949, 65229, 122918, 55399, 62131, 81376, 55374, 51803, 81228, 90963, 96207, 67380, 41570, 56639, 81670, 81272]),
  (2772625, [84431, 36073, 98021, 80493, 42780, 92634, 90050, 94788, 60652, 67908, 58825, 89200, 56288, 40506, 23206, 51958, 77176, 57409, 51655, 50823, 80299, 96436, 53156, 92655, 63013, 83127, 39071, 87016, 127713, 86021, 81923, 76246, 65342, 81138, 61017, 62588, 67172, 72040, 53444, 38332]),
  (2805986, [54270, 80812, 55592, 76698, 111331, 64341, 31491, 70158, 66205, 53482, 104098, 80062, 63778, 66938, 58959, 45256, 100077, 100566, 93712, 55953, 68278, 76520, 59952, 102844, 102548, 64392, 51810, 67561, 61990, 58732, 64277, 63332, 122941, 36588, 42270, 91842, 64274, 48583, 69811, 53662]),
  (2677229, [52067, 36422, 57115, 119914, 41002, 70575, 37497, 68996, 19479, 48959, 74264, 85272, 78886, 44282, 106271, 66780, 31418, 67697, 53647, 74496, 81054, 48897, 90701, 90870, 73865, 90994, 51034, 51847, 34902, 47136, 88601, 83353, 61820, 90422, 70167, 69406, 76087, 83312, 79059, 78663]),
  (2727174, [95472, 98376, 68816, 84497, 31725, 40039, 64275, 74990, 61946, 104851, 27654, 88875, 57875, 60973, 68875, 50667, 75920, 97713, 67935, 67388, 71115, 40725, 94519, 33871, 77955, 62883, 116751, 76030, 77470, 58047, 40394, 62761, 74947, 40697, 33482, 103280, 47916, 110936, 63926, 50607]),
  (2641119, [55391, 44575, 52295, 110553, 42823, 55040, 45840, 85708, 13041, 60738, 67634, 59786, 72268, 63288, 96434, 47366, 21300, 83750, 68734, 71921, 78425, 44636, 71444, 81802, 72584, 72714, 35392, 70344, 33805, 47556, 77754, 74330, 64085, 107010, 75945, 68770, 99347, 82620, 80963, 83108])
]
private def row3 : MatrixRow := [
  (2698413, [66622, 70354, 87600, 72377, 83556, 64927, 80802, 63022, 75415, 81807, 73621, 58968, 70497, 58909, 83530, 69082, 69002, 61054, 56224, 66803, 80331, 56563, 54576, 54549, 57640, 77052, 59766, 66964, 62590, 62229, 61518, 87824, 67698, 64042, 47774, 64191, 70270, 51928, 67508, 69228]),
  (2885527, [80283, 64400, 57720, 58759, 69426, 97415, 128349, 62193, 70307, 89738, 57227, 61586, 69393, 51934, 84583, 72280, 91905, 58321, 65396, 62967, 44297, 88674, 63978, 61482, 99994, 54177, 37771, 36650, 52548, 69566, 95246, 38075, 72819, 80330, 78068, 118191, 61514, 81002, 83332, 113631]),
  (2821340, [66355, 83913, 40217, 62627, 69724, 76365, 84913, 33812, 59803, 23020, 67587, 71145, 79774, 82167, 52788, 91244, 54466, 46438, 70284, 65517, 69997, 98524, 82970, 47590, 110491, 104073, 93236, 73694, 78504, 66494, 50996, 85436, 85727, 75660, 36641, 35350, 108559, 86211, 42684, 106344]),
  (2946250, [96331, 88729, 40407, 45489, 49277, 75482, 83445, 73013, 59967, 48921, 95669, 62367, 72601, 82618, 64112, 89228, 63328, 40368, 99299, 70471, 84271, 100147, 84354, 52083, 104942, 91186, 104895, 82508, 59025, 86886, 41621, 98105, 78839, 82218, 39627, 42404, 102401, 69853, 43698, 96065]),
  (2753817, [64632, 89337, 60452, 74505, 99616, 76294, 41855, 77613, 71086, 57696, 79156, 95016, 64855, 87788, 50185, 23526, 86323, 81713, 77114, 56477, 58186, 78242, 55167, 122050, 84145, 59995, 59532, 82584, 43714, 41340, 64856, 66729, 131414, 39391, 59576, 70411, 60141, 26401, 54111, 80593]),
  (2701156, [58171, 75420, 82206, 54406, 61557, 69456, 57643, 62087, 111885, 78755, 81321, 34773, 100181, 56649, 66000, 82492, 57473, 73402, 67459, 72029, 67390, 64033, 78141, 118633, 46470, 35123, 65905, 45771, 75907, 93349, 41254, 30803, 66110, 60393, 58156, 47185, 80362, 104872, 50785, 67149]),
  (2669516, [76627, 53040, 63282, 71119, 75519, 79493, 80290, 60377, 72640, 62413, 29239, 70032, 43546, 80886, 88106, 59110, 88274, 79753, 65019, 75597, 75735, 71746, 103119, 54341, 95910, 74239, 44779, 44884, 57410, 117554, 56406, 50665, 65003, 59417, 100576, 12215, 71913, 41624, 88474, 9144]),
  (2698338, [48845, 32378, 88035, 35569, 100232, 45960, 43009, 106127, 45017, 59719, 71526, 64479, 93357, 59024, 54075, 79931, 74508, 74206, 48311, 97889, 49735, 85380, 71992, 37621, 60557, 94443, 100582, 60024, 78495, 57726, 40319, 31869, 88160, 87993, 88110, 76188, 48218, 56113, 86292, 76324]),
  (2734458, [84199, 49231, 72381, 73818, 44745, 91516, 70699, 85851, 62267, 66468, 76678, 96852, 49210, 40211, 22875, 66953, 69627, 53912, 60111, 40351, 74734, 60795, 54745, 94625, 62242, 87054, 43417, 81111, 135681, 91444, 71695, 74664, 51679, 105334, 60016, 98112, 77412, 47890, 44483, 39370]),
  (3048265, [89609, 98037, 61026, 70643, 89410, 58663, 66760, 74179, 76226, 56860, 65449, 17852, 47103, 122998, 74984, 73897, 65167, 74923, 55892, 92017, 81846, 61198, 100924, 93740, 58284, 76509, 87653, 61388, 116503, 62800, 97911, 110569, 73317, 88405, 68179, 81996, 25449, 80937, 111676, 77286]),
  (2702162, [65897, 42298, 45996, 115883, 37964, 54636, 52268, 93735, 19687, 55449, 85184, 79779, 69572, 42989, 104375, 71270, 17773, 77532, 76870, 79606, 101372, 41916, 75107, 99300, 67397, 78268, 37243, 52120, 26055, 46301, 76460, 84425, 58022, 99712, 92112, 64286, 75427, 93047, 65746, 79083]),
  (2606791, [75631, 98854, 70826, 97206, 24115, 40153, 62488, 69324, 57116, 103007, 32115, 93637, 47358, 77082, 56828, 41632, 78641, 81588, 57350, 64999, 49479, 48356, 76246, 32600, 65838, 59526, 116710, 63163, 66187, 58965, 59129, 58477, 69208, 40441, 35713, 97220, 63378, 106954, 61479, 47772])
]
private def row4 : MatrixRow := [
  (2713657, [75939, 74514, 88692, 76473, 86373, 63897, 66107, 64819, 70007, 73160, 57839, 62222, 73152, 66682, 83920, 70132, 67844, 61425, 57595, 62103, 84510, 71743, 62195, 48411, 55649, 73342, 46601, 70288, 71280, 64554, 58954, 79658, 67486, 60371, 58831, 59733, 72599, 56573, 63649, 84335]),
  (2905703, [82276, 74064, 47416, 30368, 54089, 92715, 101242, 81480, 76812, 87964, 43826, 76385, 67591, 38105, 94101, 81613, 93949, 42631, 76552, 56578, 64414, 94975, 93348, 74127, 78609, 50005, 43230, 55446, 34796, 81322, 94042, 58140, 71070, 83610, 57786, 120906, 62800, 76931, 95373, 115016]),
  (2861077, [78335, 84539, 62492, 67191, 35100, 82312, 94637, 62939, 77318, 25169, 99851, 55254, 65711, 85250, 55008, 87739, 75913, 58396, 75269, 79225, 64260, 92784, 76190, 46419, 103019, 101823, 101807, 73238, 50213, 79063, 54386, 91599, 80551, 86434, 42177, 37305, 92311, 64560, 24974, 90316]),
  (2727693, [92705, 25391, 84971, 64009, 53044, 68743, 86090, 82187, 72838, 69063, 72984, 94327, 54598, 31686, 14137, 46773, 54055, 71421, 59647, 53209, 69228, 74477, 56361, 89835, 62506, 62391, 44424, 74781, 126106, 94255, 77190, 107660, 72560, 88167, 54443, 71884, 66582, 73777, 58761, 50427]),
  (2969834, [43444, 75883, 63465, 90492, 108769, 69564, 41520, 71767, 80250, 66286, 91823, 90964, 70799, 71857, 62768, 45214, 105595, 101908, 98284, 58458, 79059, 75479, 70090, 98398, 103038, 69350, 55340, 86991, 61031, 58885, 76940, 62841, 130884, 39986, 57644, 79174, 70017, 50965, 64173, 70439]),
  (2695254, [57562, 100022, 77529, 51835, 62192, 75719, 34653, 57959, 100891, 77391, 96239, 58392, 88330, 64083, 60566, 100625, 50455, 83290, 64643, 67708, 69162, 67667, 84016, 106055, 43282, 37684, 54882, 33735, 81084, 89806, 41339, 19227, 62673, 76309, 49019, 47513, 78069, 92730, 64987, 65931]),
  (2556729, [42164, 58990, 43539, 60913, 71588, 61626, 67047, 49220, 74021, 64295, 39127, 86435, 23333, 87889, 76864, 68341, 74711, 61895, 67890, 61671, 72063, 51647, 91994, 63471, 92325, 78593, 53556, 36767, 59066, 120430, 33463, 71298, 49666, 69779, 107441, 49126, 68111, 33421, 83825, 29128]),
  (2497260, [47357, 32327, 59604, 22665, 88640, 60734, 45831, 98094, 59612, 53349, 61405, 56171, 88106, 61205, 51232, 60370, 63063, 53929, 31131, 91380, 62172, 74985, 51260, 46517, 58657, 83346, 107614, 68067, 71699, 44481, 58650, 29768, 88138, 77543, 90592, 71374, 29166, 50169, 71092, 75765]),
  (2932828, [79849, 77994, 51658, 75370, 72696, 87025, 76834, 29429, 91559, 75681, 78051, 71915, 118887, 80257, 37858, 77070, 62094, 89770, 68066, 84167, 77112, 79444, 50500, 59048, 37860, 84092, 61564, 119541, 22780, 67419, 65388, 93940, 54577, 57844, 109548, 96674, 82533, 89538, 99642, 37554]),
  (3096888, [90549, 118928, 56986, 72331, 103989, 59745, 69115, 91086, 61607, 72378, 72816, 11925, 48460, 110754, 89588, 80926, 69048, 64736, 48913, 89812, 66274, 74982, 74009, 106377, 72634, 78611, 86021, 75919, 113216, 68577, 104131, 109797, 62368, 92483, 78293, 78188, 40183, 80358, 94982, 55793]),
  (2741232, [59629, 54637, 105595, 33989, 61936, 42563, 84985, 49217, 58935, 44861, 82257, 97309, 87913, 100836, 95840, 64513, 77044, 75800, 92745, 45586, 71923, 62522, 66966, 74954, 78304, 35516, 93951, 76925, 82282, 31564, 112089, 56526, 16347, 57716, 75460, 64240, 85523, 48608, 67739, 65887])
]
private def row5 : MatrixRow := [
  (2673427, [76442, 73886, 88889, 72030, 67912, 73733, 65530, 77512, 79094, 72036, 65706, 49493, 55743, 68757, 64645, 70852, 73153, 62155, 63496, 62978, 86704, 52705, 56634, 51990, 70923, 78611, 53613, 71961, 50076, 53846, 67034, 76527, 63005, 59569, 60808, 57103, 69294, 60558, 72025, 76399]),
  (2842110, [60252, 67398, 68564, 46102, 69216, 77279, 139156, 65220, 68855, 82262, 60600, 67808, 59432, 35311, 98137, 85768, 89150, 84708, 64992, 41028, 34078, 83507, 68593, 58394, 74809, 58118, 48877, 50432, 39480, 74529, 84724, 63578, 83097, 88191, 61900, 113672, 44222, 80768, 91013, 108890]),
  (2843856, [56061, 24801, 80950, 46544, 79133, 67933, 48498, 121176, 58040, 66565, 59245, 61364, 105628, 64645, 64044, 67347, 91135, 66463, 40990, 90359, 87021, 91768, 56430, 35864, 62932, 79267, 111006, 60914, 79247, 66798, 63843, 31888, 101347, 82948, 107627, 61639, 68790, 65625, 96168, 71813]),
  (2689982, [93357, 41369, 96448, 64294, 44378, 70729, 68147, 80433, 49748, 55800, 75207, 87095, 58129, 39507, 14139, 67799, 65328, 68427, 58803, 31063, 56398, 85474, 71815, 88779, 56140, 92684, 41011, 87362, 127547, 93969, 69390, 80553, 66295, 78176, 41568, 74167, 58455, 57060, 84836, 48103]),
  (2977475, [52425, 94982, 56406, 84753, 91167, 77113, 30335, 78721, 82241, 72127, 107195, 107037, 58473, 70496, 71635, 53316, 111033, 81345, 81831, 51566, 75922, 52340, 49919, 104601, 93751, 62779, 67645, 82022, 58767, 73151, 74470, 74616, 127087, 57500, 75520, 102905, 84399, 29520, 43266, 73098]),
  (2634746, [64598, 104624, 83680, 63683, 58852, 83450, 69861, 64310, 102385, 73244, 77823, 56494, 90155, 73514, 58101, 63804, 27144, 68381, 48243, 51849, 52767, 57874, 83223, 126606, 43566, 56240, 67084, 51932, 69837, 67427, 34549, 6441, 66002, 71551, 70205, 38991, 63853, 82189, 59393, 80821]),
  (2598564, [55559, 57393, 59112, 61390, 89337, 51052, 82472, 36607, 71733, 83019, 24837, 78394, 26330, 51542, 59460, 50659, 68701, 66309, 72328, 92807, 67791, 69026, 83169, 76989, 89114, 46213, 74199, 50948, 50914, 123865, 52766, 89918, 61147, 59135, 107544, 18991, 75929, 37295, 81171, 43399]),
  (2719282, [61540, 69050, 102064, 44366, 66669, 44635, 77199, 46805, 56570, 28614, 82642, 90147, 78833, 99232, 93878, 61980, 81814, 90081, 96478, 45160, 85022, 69795, 68583, 66420, 78901, 23297, 91199, 79840, 82648, 37081, 112608, 48958, 8391, 64915, 74064, 62581, 65108, 48866, 68945, 64303]),
  (2797531, [92423, 82163, 35862, 53180, 65912, 95098, 62633, 19329, 88743, 79174, 93206, 83090, 107554, 66311, 55562, 84167, 51256, 86574, 57114, 89804, 62355, 76848, 34974, 47084, 28210, 69267, 57251, 124780, 42363, 74902, 69861, 91380, 55842, 44552, 102979, 90287, 67152, 84370, 90040, 33879]),
  (2743913, [78512, 74102, 44757, 60579, 68233, 92213, 71845, 24569, 79450, 55358, 79682, 70258, 104646, 83443, 50822, 65730, 76230, 77132, 79942, 95234, 50903, 71971, 56898, 45950, 9395, 73414, 48514, 113444, 33714, 65259, 67721, 86099, 67127, 57132, 97595, 93562, 73265, 85802, 81464, 31947])
]
private def row6 : MatrixRow := [
  (2737658, [77255, 71214, 90269, 77273, 83264, 74007, 70521, 61993, 81052, 72837, 55669, 61177, 75128, 71710, 79090, 70075, 62731, 54095, 69615, 72601, 84224, 55843, 51439, 49485, 69171, 75347, 50774, 63651, 75232, 62466, 59066, 75004, 66631, 59468, 57989, 70572, 74352, 55878, 70038, 79452]),
  (2622427, [33599, 69613, 51111, 68675, 83920, 59020, 64753, 54943, 81294, 69664, 46991, 87367, 25657, 71088, 73160, 62931, 79397, 63436, 70739, 79957, 44168, 69197, 103280, 51840, 100471, 71013, 45724, 60868, 66428, 110731, 41751, 65214, 42839, 70052, 91878, 22779, 74933, 45438, 110988, 35520]),
  (2696606, [43509, 38334, 68222, 37114, 95197, 54593, 37328, 107666, 58089, 63918, 73762, 83579, 91303, 66250, 58419, 81462, 81164, 42784, 35080, 90362, 65218, 67489, 42736, 36863, 61583, 82461, 108349, 55252, 69974, 70283, 54174, 48490, 93381, 91740, 105631, 78228, 45124, 68973, 66369, 76153]),
  (2635993, [82465, 42455, 80404, 58637, 45035, 76948, 96237, 95173, 76250, 50858, 61800, 96097, 43176, 37071, 18744, 43920, 39473, 57875, 50603, 46109, 73329, 77718, 59520, 92562, 43291, 82434, 48150, 95090, 120281, 74790, 82759, 70320, 75615, 79835, 57374, 68677, 64255, 56429, 60294, 53940]),
  (2872135, [58162, 68441, 64252, 71372, 106349, 70101, 44951, 65972, 72562, 68183, 80102, 78737, 76201, 66114, 48889, 31976, 104556, 102714, 87717, 60484, 86115, 72055, 63018, 115577, 104000, 55122, 62979, 77155, 48841, 59132, 63385, 81678, 130969, 42429, 51335, 89207, 74553, 41189, 62989, 62572]),
  (2708694, [68296, 81977, 75822, 68759, 66972, 76711, 64235, 61062, 104316, 81851, 84190, 39848, 103204, 61131, 66213, 67442, 57418, 78878, 51832, 41558, 77383, 56998, 79017, 110069, 57521, 39697, 66201, 56497, 73651, 87362, 43921, 11380, 61180, 80105, 63726, 23092, 73786, 106763, 60565, 78065]),
  (2685039, [98137, 101165, 52612, 97725, 30651, 37551, 55556, 73910, 59232, 96873, 21667, 100115, 65644, 70405, 75631, 65671, 87033, 85787, 45079, 79979, 40811, 64873, 70172, 41563, 79511, 61292, 95601, 83786, 88751, 50142, 52244, 52225, 70945, 33799, 39028, 91650, 63306, 104877, 55629, 44411]),
  (2668951, [55392, 58285, 101319, 23254, 64099, 57078, 70039, 54226, 54715, 35845, 79433, 100498, 75690, 89270, 99764, 72430, 74911, 65563, 99052, 46958, 88681, 69836, 72006, 79185, 77886, 24230, 91588, 79439, 80612, 28596, 112122, 60041, 7943, 50262, 72267, 57781, 66977, 56831, 53761, 61086]),
  (3093919, [80287, 91542, 61038, 87918, 97510, 69866, 64884, 65428, 72142, 103410, 70304, 27965, 55053, 116259, 80273, 73184, 66685, 67443, 55034, 83983, 58731, 76531, 78469, 91704, 65096, 66422, 94028, 63762, 111408, 62698, 120838, 118020, 75569, 110193, 67654, 63517, 52053, 74343, 93746, 58929])
]
private def row7 : MatrixRow := [
  (2707118, [84458, 66643, 79969, 64265, 84931, 74039, 58553, 72381, 72664, 65201, 53973, 55710, 51229, 67307, 81345, 73588, 70788, 66951, 80867, 66639, 84973, 58004, 54447, 54718, 52305, 74952, 57068, 70228, 68829, 74181, 63796, 74034, 63603, 53778, 65428, 61890, 71838, 66853, 58719, 85973]),
  (2885797, [79121, 77736, 57817, 52186, 65655, 101239, 120669, 70125, 59969, 93547, 58222, 72963, 53155, 30116, 100635, 82000, 87698, 75476, 52173, 51011, 42830, 96633, 80161, 63011, 81669, 48227, 51105, 48292, 46481, 79336, 93577, 56085, 74181, 76418, 79500, 114777, 44484, 74633, 77533, 115351]),
  (2926741, [67610, 92268, 50468, 65432, 56808, 79970, 83433, 64926, 73800, 46687, 90858, 56460, 90775, 71419, 56661, 85183, 39685, 70089, 90033, 68487, 79176, 105567, 57579, 40717, 118521, 117930, 114202, 62091, 57589, 102373, 68881, 91655, 63702, 74589, 32695, 58499, 95271, 64944, 39842, 79866]),
  (2921943, [82395, 110384, 53424, 79413, 52997, 98371, 87635, 82246, 63306, 29032, 91303, 47209, 79934, 71668, 63214, 83525, 46989, 40587, 95264, 66522, 72117, 104771, 68767, 36275, 121274, 90361, 101472, 71466, 65321, 91550, 63277, 76618, 84994, 81050, 57108, 49663, 91244, 67629, 33760, 67808]),
  (2812810, [74357, 79277, 40426, 56394, 71162, 69219, 117189, 80999, 77568, 86290, 43822, 75116, 60774, 34398, 78203, 123018, 82107, 88275, 66877, 45089, 43100, 101356, 75157, 65072, 80284, 45954, 42146, 49955, 41020, 58074, 88566, 61704, 70073, 76420, 69970, 109556, 42149, 66317, 70198, 105179]),
  (2725256, [52555, 79887, 86087, 65830, 56353, 74536, 50643, 70933, 110597, 90679, 97187, 40014, 94891, 69251, 65402, 84205, 50379, 85972, 42413, 56216, 71061, 69199, 100369, 109415, 40195, 42092, 55441, 51753, 65702, 98026, 50240, 26893, 53383, 65199, 51463, 47388, 85311, 95566, 49746, 72784]),
  (2644558, [27861, 73571, 65426, 57161, 86163, 65607, 97338, 60049, 67476, 83499, 36439, 89812, 28309, 74901, 63864, 67305, 68812, 58498, 73633, 81606, 56975, 51543, 113584, 63060, 90450, 82363, 59034, 49436, 49584, 103320, 34570, 81179, 59064, 51931, 102216, 26058, 81762, 42875, 98320, 19904]),
  (2723069, [59434, 60130, 50577, 114412, 49033, 39915, 50953, 79610, 11490, 65720, 72445, 85428, 77584, 47710, 97281, 56897, 31853, 81869, 88559, 77294, 90315, 51784, 76056, 94570, 60448, 95112, 36112, 61287, 36289, 50071, 71973, 73924, 60051, 110288, 87787, 58606, 70120, 83808, 73309, 82965])
]
private def row8 : MatrixRow := [
  (2758500, [79948, 78004, 89549, 72661, 85316, 75182, 65868, 77866, 82684, 76294, 62434, 63776, 72065, 58285, 76672, 71384, 64252, 67055, 74921, 62728, 75687, 57812, 57217, 47715, 55391, 74704, 57448, 58955, 66709, 57368, 66198, 89495, 67691, 60950, 63455, 56430, 76455, 58851, 73876, 79149]),
  (2850569, [91532, 70242, 47250, 54256, 87570, 94275, 124158, 89210, 66325, 72554, 61796, 66717, 60034, 51892, 74561, 90994, 93872, 72487, 76260, 47663, 39769, 91081, 68589, 71267, 91535, 64367, 37235, 45599, 37594, 67250, 93290, 45118, 42689, 72263, 74054, 107178, 37356, 91501, 68986, 110200]),
  (2848524, [76132, 97208, 29172, 68972, 60956, 81000, 85583, 57612, 60914, 26281, 72921, 64847, 86245, 66814, 63286, 95906, 40871, 62184, 86504, 66041, 66869, 106128, 73535, 41595, 106960, 80432, 112224, 71320, 80707, 75948, 51572, 87316, 86964, 75207, 39075, 49742, 104262, 64056, 41986, 83177]),
  (2857571, [57522, 85955, 47246, 71726, 31907, 85745, 85579, 56697, 71933, 33732, 89129, 54670, 77297, 79251, 68769, 89351, 47676, 62486, 82444, 79720, 61488, 99195, 65693, 46684, 108583, 109610, 97392, 69911, 76669, 82670, 61259, 88957, 86184, 67194, 48687, 36891, 93281, 66430, 27944, 104014]),
  (2891730, [48916, 91164, 61924, 58401, 102893, 68340, 40970, 79631, 66326, 74338, 102913, 86800, 60398, 76427, 57017, 31563, 90358, 103347, 98883, 63138, 77440, 60362, 50479, 102632, 110801, 64643, 51278, 76346, 57323, 65405, 71473, 76770, 133264, 43241, 56878, 92895, 64776, 49555, 59679, 62743]),
  (2639606, [36129, 98524, 78444, 59050, 65786, 64898, 60259, 60069, 86571, 95223, 82000, 33156, 113332, 76555, 53993, 70197, 52116, 67191, 75297, 59931, 69142, 55028, 81781, 99515, 40277, 49215, 51664, 39283, 75256, 104321, 57804, 12672, 55471, 65760, 57045, 48335, 75681, 94642, 39528, 78465]),
  (3106756, [85215, 99274, 68904, 88480, 83405, 69559, 80682, 77623, 74283, 80807, 60904, 16578, 48416, 114988, 79441, 81856, 74363, 61706, 65857, 112631, 79365, 68924, 74513, 107311, 62959, 72650, 94256, 73254, 104349, 63197, 110954, 92464, 80420, 98916, 66482, 71402, 42479, 65114, 95989, 56786])
]
private def row9 : MatrixRow := [
  (2741849, [73416, 76410, 87501, 72786, 85700, 68278, 63002, 65938, 75421, 60775, 42898, 64834, 71392, 62413, 70497, 86735, 72833, 73939, 71013, 67998, 72523, 51828, 60954, 58703, 68764, 75453, 57164, 81751, 74417, 56440, 50637, 80917, 62502, 62149, 59241, 66272, 72403, 61770, 70219, 83963]),
  (2771433, [60547, 58509, 43806, 60670, 58944, 107668, 102841, 58278, 77297, 82107, 57597, 58412, 51221, 27592, 71023, 105732, 91283, 70195, 64015, 50744, 48106, 80999, 65458, 63832, 100931, 56690, 53249, 32772, 52285, 50067, 105781, 59361, 60430, 62998, 88052, 106499, 46232, 90989, 75880, 112341]),
  (2832526, [78169, 102028, 49750, 48131, 40950, 82344, 81593, 66127, 56219, 38054, 91677, 37315, 81738, 59751, 65682, 69260, 48579, 66823, 78041, 64072, 51666, 98734, 95864, 43712, 100527, 96067, 112638, 80685, 63132, 88234, 58472, 103791, 81739, 72747, 44578, 43529, 98447, 57255, 43117, 91289]),
  (2712759, [57869, 42732, 85809, 80286, 43199, 66948, 105817, 94278, 61938, 57171, 61130, 90005, 55830, 39778, 0, 50535, 66756, 52029, 68653, 46815, 72106, 83498, 52852, 88460, 38593, 89529, 38941, 87541, 132186, 88952, 88941, 80853, 66385, 84901, 64398, 66252, 80574, 70180, 52469, 57570]),
  (2899043, [51442, 75016, 42028, 111247, 127197, 81862, 53279, 65141, 45097, 63774, 112193, 82973, 62587, 68496, 55258, 50141, 115481, 92825, 80170, 51307, 76108, 58241, 84483, 91420, 74535, 63224, 64951, 93975, 63375, 69579, 82020, 51064, 117604, 34997, 50656, 83931, 82745, 39044, 61623, 67954]),
  (2811956, [86636, 65978, 47626, 65947, 59314, 91181, 78392, 21338, 80386, 66520, 91264, 73641, 94679, 84213, 59303, 69249, 62122, 73504, 80429, 97513, 61023, 85705, 34649, 47891, 16364, 76115, 52161, 117351, 45447, 70709, 60229, 81963, 67566, 51711, 108778, 93905, 71623, 90486, 89016, 40029])
]
private def row10 : MatrixRow := [
  (2683309, [70237, 86944, 79758, 67782, 71992, 77247, 66439, 76567, 70392, 72942, 59227, 58911, 66897, 52747, 81699, 68590, 68977, 73810, 73411, 69722, 72472, 51684, 59640, 46521, 51842, 68634, 53510, 73128, 74742, 59668, 63832, 83291, 70221, 56258, 64873, 55487, 67531, 49689, 67485, 78510]),
  (2945702, [63144, 68147, 54147, 35721, 72502, 89698, 123612, 83130, 91592, 93578, 47941, 84036, 78729, 37919, 82798, 92319, 90349, 87078, 67241, 51020, 57572, 85105, 64533, 69253, 89373, 72562, 51756, 37237, 33344, 71675, 100051, 74541, 57106, 82218, 65821, 109053, 47138, 90204, 84806, 107653]),
  (2650122, [66262, 31458, 82047, 27300, 94871, 60195, 20969, 98699, 42558, 84269, 58767, 62115, 87915, 79492, 52414, 67491, 61605, 58266, 54843, 90259, 49513, 81680, 56622, 24777, 72049, 67996, 88778, 77431, 70904, 67428, 58745, 40393, 89366, 104024, 101806, 68372, 37813, 72775, 56883, 80972]),
  (2818858, [73367, 27019, 82552, 66586, 44194, 75016, 78117, 92180, 65770, 98626, 79574, 100375, 59295, 50526, 19330, 78420, 72490, 49690, 63367, 38576, 64864, 80910, 59132, 92352, 55095, 81247, 45431, 92898, 134285, 88786, 72607, 109864, 58370, 94489, 40314, 68475, 73360, 65246, 68304, 57759]),
  (2792874, [69317, 58489, 109989, 23987, 67324, 40519, 79255, 52440, 62701, 49309, 95373, 100690, 70452, 98306, 93486, 74957, 69292, 80401, 96730, 50038, 94887, 60424, 72290, 63067, 81250, 30897, 89868, 87952, 74875, 48773, 118697, 56775, 23861, 60070, 75575, 62646, 74870, 53108, 57348, 62586])
]
private def row11 : MatrixRow := [
  (2748447, [82458, 74857, 89076, 77113, 90609, 79380, 61295, 71665, 73653, 68935, 53404, 61416, 76861, 60783, 82445, 68326, 71664, 54967, 76935, 67207, 67839, 68050, 63867, 57271, 63269, 78089, 55374, 65736, 79065, 55153, 57438, 79626, 54527, 52007, 65544, 63260, 70893, 61759, 67651, 78980]),
  (2584806, [34283, 58446, 48282, 69136, 74105, 44097, 83103, 47010, 74343, 87773, 40965, 84515, 38085, 80499, 72260, 73071, 70877, 49295, 62871, 73915, 50362, 62659, 89877, 59264, 102562, 71010, 48822, 48372, 64822, 113050, 49995, 79909, 64275, 51043, 106490, 19870, 73385, 32996, 98802, 30310]),
  (2606037, [40416, 8179, 74394, 36512, 95951, 71413, 19306, 95860, 49196, 63943, 60691, 49112, 71661, 70080, 55045, 71385, 64743, 54882, 39404, 82079, 45804, 72209, 69442, 33938, 75781, 77693, 106350, 78065, 72441, 57363, 60213, 46198, 81880, 93075, 107526, 91500, 49231, 75911, 57402, 79763]),
  (2741677, [96623, 78679, 70585, 103940, 41812, 36469, 67847, 66435, 73627, 102012, 44892, 97892, 52191, 66570, 65881, 53723, 76744, 78036, 62440, 82291, 53292, 47572, 72342, 37500, 80093, 70834, 116990, 63312, 75743, 57594, 62029, 49158, 69445, 41171, 33537, 99414, 73771, 116444, 59407, 43340])
]
private def row12 : MatrixRow := [
  (2743263, [75695, 83348, 76687, 77386, 78133, 89330, 64516, 83045, 68100, 74609, 66795, 63836, 48596, 56463, 85487, 76022, 62983, 65019, 80042, 74199, 80886, 64043, 50892, 55238, 49610, 69133, 62875, 73565, 69074, 69334, 66849, 65841, 61332, 53575, 71421, 61550, 66389, 56514, 69793, 75058]),
  (2870435, [88083, 64127, 61658, 23850, 61405, 89235, 128670, 56237, 70551, 91594, 54197, 71858, 57604, 43844, 96543, 78799, 98967, 41861, 69624, 67056, 36018, 69826, 61880, 78411, 87684, 68977, 45618, 45631, 37773, 78133, 89825, 40256, 85775, 90137, 60418, 109305, 72063, 82589, 96097, 118256]),
  (2774821, [65933, 74474, 63606, 56456, 57718, 72724, 47530, 78936, 106479, 107973, 91726, 47039, 101887, 77485, 72425, 76585, 61870, 51555, 63749, 67738, 77235, 70463, 108841, 122257, 46657, 41113, 62999, 60537, 65509, 92222, 37498, 32053, 43543, 52406, 58362, 51132, 82594, 91459, 50516, 83537])
]
private def row13 : MatrixRow := [
  (2766087, [71238, 71528, 84141, 86024, 72016, 70893, 62568, 70393, 81705, 59722, 49534, 59642, 69180, 64488, 70207, 63930, 72576, 73740, 88681, 73045, 50308, 71339, 64072, 53311, 50117, 69824, 60610, 61765, 76550, 53827, 77246, 78007, 73464, 67965, 71961, 62726, 89926, 65640, 73878, 78300]),
  (2827488, [57383, 74675, 70282, 81630, 78631, 63591, 43458, 77459, 98296, 64208, 118494, 84047, 56983, 88127, 54562, 31387, 123335, 68005, 72382, 63355, 75029, 76746, 56376, 101426, 104282, 70050, 38427, 69721, 40758, 42310, 58968, 71182, 132839, 53467, 48596, 78706, 61661, 41336, 63138, 72180])
]
private def row14 : MatrixRow := [
  (2774844, [69466, 77518, 87026, 84027, 86291, 78458, 62404, 80940, 79248, 63657, 61493, 67138, 63280, 60855, 91022, 78345, 69873, 59403, 70612, 56282, 73867, 57413, 59842, 57393, 55169, 69291, 64528, 69674, 76696, 67504, 51407, 84829, 62395, 63198, 72390, 78550, 73601, 57722, 59456, 72581])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69288 (40 * (69288 * 69288)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69288 (40 * (69288 * 69288)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 69288 (40 * (69288 * 69288)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x011ffe5 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011ffe5 : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011ffe5 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011ffe5 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011ffe5 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011ffe5 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 69288 40 certificate certificateShape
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

end Mask11FFE5

namespace Mask11FFE6

private def points : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20]
private def shifts : List (List Nat) := mkShTbl points
private def wK : List Nat := [40000, 40000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def bK : List Nat := [20000, 20000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000, 15000]

/-! Shift 5. -/
private def E2 : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 15]
private def I2 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (12, 14)]
private def A2 : List (List Int) := [
  [], [], [-2679, -7788], [-703, -1692],
  [2233, 831], [7953, 928], [18492, 1336, 6546], [9907, 11772, -1413, 5676],
  [1638, -2726, 22511, -7176, -5714], [7101, -26087, -3056], [], [],
  [696, 1334], [585, 330], [1940, 19], [22755, 1551, 7800],
  [-3562, -9944], [1121, -1191, 16549, -4725, -4699], [2004, -9647, 8386, 265], [20203, 16115, 6514],
  [], [], [-2799, -1599, -4422], [4668, 5910, -1590, 3281],
  [-17, -1521, 5022, -1697, -1183], [1348, -7545, 6789, 137], [9730, -1841, -10047], [3478, -183],
  [4998, -17551, -2279], [-5586, 8701], [], [],
  [], [370, -907, 4875, -1915, -646], [1147, -8831, 8390, 385], [6238, -1029, -6084],
  [-4805, -3559, -8440], [3750, -15431, -2023], [11343, 9109, 3416], [2580, 3945],
  [], [], [], [],
  [4200, -1498, -5138], [-5052, -3721, -8891], [8767, 9951, -2050, 4356], [16378, 13240, 5184],
  [-276, -11890], [-6955, 4861], [], [],
  [], [], [], [3817, 4562, -2620, 2179],
  [893, 323, 11366, -3148, -3236], [-96, -5914], [244, -17], [],
  [], [], [], [],
  [], [], [701, -6196, 5565, 207], [-4344, -1772],
  [968, -289], [], [], [],
  [], [], [], [],
  [], [-2386, 3496], [4219, 6951], [],
  [], [], [], [],
  [], [], [], [],
  [562, -1106], [], [], [],
  [], [], [], [],
  [], [], [], [11183, 787, 3818]]
private def B2 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-20720, 4069], [12221, 6257, 2132, -5006, -8922, 1191, -24804], [],
  [], [], [], [],
  [], [], [], [-13459, 17726],
  [6113, 703, -10171, 11699, -26666], [-12926, -20013, -853, -16587], [], [],
  [], [-6173, -20288, 2044, 14672, 8185], [11192, 3348, -1506, -4820, -11611, 3131, -23223], [],
  [], [], [-22670, -7416, -13458, -2812, 5718], [6503, 643, -9104, 10051, -24516],
  [8981, -654, -6441, -5438, -16268, 6834, -17182], [], [], [],
  [-6838, -19798, 2026, 14387, 8555], [], [], [],
  [-14741, 9548, 19187, 12062], [-26749, -7404, -14038, -5399, 5028], [-7620, -20099, 1796, 14901, 7756], [9691, 165, -5239, -7031, -17733, 7308, -15878],
  [], [], [], [],
  [], [], [-3510, 8430, 15452, -14926], [-13830, 8853, 17003, 10751],
  [], [-5266, -20538, 2128, 14763, 9012], [11699, 3364, -928, -7808, -11663, 2748, -21440], [],
  [], [], [], [],
  [-10029, -15264, -665, -12983], [15, -148, 12534, -18163], [], [],
  [1489, -21758, 2332, 14879, 6817], [8926, -1394, -6884, -6979, -16501, 6972, -15581], [], [],
  [], [], [2736, -15849, 10710], [4112, -5738],
  [-24360, -5301, -7026, -954, 1021], [8442, -156, -5814, 9914, -20328], [-10705, -16450, -674, -14084], [-3810, 5296, 22095, -19630],
  [-15074, 9664, 19181, 11946], [], [], [],
  [3420, -2137], [1827, -10236, 6945], [-13066, 8433, 16700, 10652], [-19964, -5390, -10364, -4606, 4328],
  [2237, 596, -9873, 7964, -20033], [-12601, -18856, -1108, -16433], [-1522, -583, 20393, -24029], [12419, 5137, 1073, -6575, -8287, 524, -25252],
  [], [], [], [],
  [3796, -2192], [2383, -13949, 9341], [5403, -7438], [-13969, 18420],
  [-26308, 5420], [-25565, -7004, -12465, -4522, 4375], [7645, 373, -11166, 12785, -28947], []]
private def w2 : List Nat := [45000, 74281, 67145, 80299, 78611, 89546, 75541, 87781, 89134, 60690, 0, 45000, 77713, 78594, 68719, 57230, 90070, 101457, 103805, 59717, 0, 0, 43502, 78562, 81033, 77946, 67754, 85752, 71379, 113693, 0, 0, 0, 43557, 72965, 78488, 78500, 76355, 80085, 104512, 0, 0, 0, 0, 42684, 73415, 72598, 67278, 84547, 112173, 0, 0, 0, 0, 0, 42648, 75406, 72445, 80716, 93278, 0, 0, 0, 0, 0, 0, 41503, 77337, 70152, 83925, 0, 0, 0, 0, 0, 0, 0, 44104, 70112, 75120, 0, 0, 0, 0, 0, 0, 0, 0, 44922, 60767, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37986]
private theorem index2 : shiftIndexOk points E2 I2 5 = true := by decide
private theorem lengths2 : SevenPointCertificate.shiftCheck E2 A2 B2 w2 7 = true := by decide
private theorem dominant2 : (SevenPointCertificate.pairsList E2.length).all
    (SevenPointCertificate.shiftRow E2 A2 B2 w2) = true := by decide +kernel

/-! Shift 6. -/
private def E3 : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 14, 20]
private def I3 : List (Nat × Nat) := [(0, 4), (1, 5), (2, 8), (3, 9), (4, 10), (5, 11), (6, 7), (7, 13), (11, 12), (14, 0)]
private def A3 : List (List Int) := [
  [-1632, 1143], [-6099, -2249], [-2084, 8196], [-2405, -5567],
  [-3466, 3612], [2042, 18970, -8161], [19984, 2103, -1399], [-10884, -3107, -12290, 1677, 4745],
  [-16937, -1880, -6177, -1749], [], [], [-720, -1481],
  [-27, 23], [-1537, 1600], [1146, 10044, -4469], [14716, 1980, -524],
  [-3339, 13255], [3823, 1232, 11851, 1957], [-16376, -4839, -18536, 1415, 8065], [],
  [], [], [-5244, 754, -1680, 1080], [-5063, -1405, -6886, -208, 3826],
  [3927, 1117, 11843, 1806], [3657, 2533, 4507], [5135, 11389, 3718], [-7491, 5816, -12423],
  [473, -10512], [], [], [],
  [], [3890, -529, 5123, 1536], [6197, 3694, 9409], [3950, 8821, 3399],
  [-11380, -838, -3987, -745], [1257, -6783], [-8691, 6727, -14486], [],
  [], [], [], [],
  [2098, 4786, 2437], [-10303, -246, -3770, 88], [-3187, -323, -5878, -2693, 4940], [1271, 2161],
  [1592, -8659], [-3578, 3214], [], [],
  [], [], [], [-2619, -917, -3529, -430, 2162],
  [4607, 711, 10577, 2339], [2401, -182], [365, 2000], [-4926, -1893],
  [], [], [], [],
  [], [], [6705, 5034, 6272], [159, -2776],
  [4154, -387], [1784, -715], [], [],
  [], [], [], [],
  [], [], [], [24393, 2835, -1403],
  [], [], [], [],
  [], [], [], [],
  [], [2143, 21041, -8861], [], [],
  [], [], [], [],
  [], [], [], [-2850, 2261, -4311]]
private def B3 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [-21735, 7941, -20680, -2059, 550], [10145, 7864, -9923, -1411, -3712, 6179, 24675], [],
  [], [], [], [],
  [], [], [], [-28403, -15395, -5461, 7795, 5134],
  [-2635, 1635, -28495, 1485], [-9003, 312, 564, 25968], [], [],
  [], [-2418, -11140, 14022, 17584, -9591], [8187, 8835, -9646, -3152, -3098, 7432, 21976], [],
  [], [3125, 27210], [11893, -1830, -15572, 21313], [-2806, 2763, -29231, 1954],
  [5130, 13319, -11029, -8162, -1607, 10862, 16270], [], [], [],
  [814, -12675, 12431, 15804, -10860], [], [], [-2379, -29109],
  [-18714, 4756, -16698, -513, -692], [10232, -1532, -12698, 17950], [-1496, -11140, 13391, 18550, -10226], [11346, 9094, -10711, -1041, -3028, 4364, 22351],
  [], [], [], [],
  [], [-9961, 18093], [-19718, -13202, -3046, 4937, 491], [-16417, 6442, -16126, -1487, 413],
  [], [-1917, -12155, 14390, 17543, -10687], [7395, 13498, -11744, -6723, -1534, 8620, 16085], [],
  [], [], [], [4934, 12807, -6200],
  [-7789, 631, 416, 21621], [-19839, -7892, -5667, 6113, 7134], [], [],
  [-3107, -10942, 14054, 17049, -9259], [5743, 13814, -11318, -7396, -1344, 9854, 16177], [], [],
  [], [-6274, 12018], [-4829, 9055], [5134, 12194, -5634],
  [10447, -1658, -13607, 18684], [-1983, 2225, -24201, 1502], [-9625, 755, 1126, 28290], [-25000, -12811, -5585, 6905, 5186],
  [-20984, 8844, -20980, -2305, 1008], [], [9706, 7674, -9189, -837, -3547, 5181, 24306], [],
  [5716, 14328, -6764], [-8149, 15477], [-2921, 1144, -24377, -69], [-7557, 350, 435, 21561],
  [-24441, -12191, -3285, 6976, 6081], [-18883, 7075, -19430, -906, 463], [12105, -1806, -15788, 21638], [],
  [], [], [], [],
  [], [], [], [],
  [], [3139, 25805], [-2223, -23783], []]
private def w3 : List Nat := [44800, 71584, 75234, 76083, 86126, 68618, 73276, 99508, 89230, 71616, 0, 44863, 82208, 76064, 84366, 80288, 81844, 101637, 69589, 61966, 0, 0, 43393, 76649, 74272, 81606, 71711, 75478, 84259, 82492, 0, 0, 0, 42797, 70218, 75727, 78486, 87778, 77352, 77350, 0, 0, 0, 0, 43336, 76206, 81009, 74945, 74003, 97513, 0, 0, 0, 0, 0, 43747, 74683, 74965, 80533, 107266, 0, 0, 0, 0, 0, 0, 39516, 71361, 75766, 110624, 0, 0, 0, 0, 0, 0, 0, 45000, 76577, 55960, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 65178, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43407]
private theorem index3 : shiftIndexOk points E3 I3 6 = true := by decide
private theorem lengths3 : SevenPointCertificate.shiftCheck E3 A3 B3 w3 7 = true := by decide
private theorem dominant3 : (SevenPointCertificate.pairsList E3.length).all
    (SevenPointCertificate.shiftRow E3 A3 B3 w3) = true := by decide +kernel

/-! Shift 7. -/
private def E4 : List Nat := [1, 2, 5, 6, 7, 8, 9, 13, 14, 20]
private def I4 : List (Nat × Nat) := [(0, 5), (1, 6), (2, 9), (3, 10), (4, 11), (5, 7), (6, 8), (10, 12), (11, 13), (14, 1)]
private def A4 : List (List Int) := [
  [-2639, -2319], [4532, -1059], [4312, 3011], [6528, -5064],
  [-10181, 517, -3403], [1900, -3474, 7964], [-4742, -504], [5340, -3724, -3995, -169],
  [-1948, -2351, 1063, -1315, -2599], [-111, 155], [], [59, 206],
  [6530, -4861], [-7833, 444, -2765], [1525, -3468, 6678], [-8790, -304],
  [3011, 1894], [-3888, -3353, 2094, -2562, -4131], [-2524, 2012, 856, 3022], [-4509, -4903],
  [], [], [-3088, -1844, 1473, -1397, -4359], [-4896, 6917, 3874, 9721],
  [7317, -2289, 175], [3659, 530, -7462], [8704, -4384, -5708, -1556], [6739, -3143],
  [6054, -2963], [], [], [],
  [], [6979, -2590, 363], [5752, 736, -11182], [5931, -5297, -3719, 1180],
  [-6634, -7127, 4166, -5217, -5886], [4897, -2454], [-5478, -1390, -4335], [],
  [], [], [], [],
  [4311, -4125, -2681, 1252], [-4573, -3801, 2283, -2870, -5526], [-5591, 6316, 3450, 7608], [-4437, -870, -3336],
  [-796, -1379], [-2141, -726], [], [],
  [], [], [], [-995, 1716, 1108, 2059],
  [10979, -3986, 662], [46, 79], [256, 2881], [3602, -804],
  [], [], [], [],
  [], [], [3205, 206, -6017], [309, 3469],
  [7424, -3471], [853, 441], [], [],
  [], [], [], [],
  [], [1331, -4475], [-6644, -7227], [-1782, 37, -583],
  [], [], [], [],
  [], [], [], [],
  [], [1684, -3326, 7319], [], [],
  [], [], [], [],
  [], [], [], [-1324, -339, -1043]]
private def B4 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [1848, 1348, -6318, -26504, -10012], [-2707, 2298, -3009, 16466, -3528, -16311, 15042], [],
  [], [], [], [],
  [], [], [], [-17050, -4094, -15584, -13545, -8202],
  [-7567, -5122, -23441, -13631], [-15772, -18922, -15390, 2690], [], [],
  [], [-13895, 7195, -9067, -10577, 18398], [-1863, 2845, -1648, 12924, -5836, -19601, 13682], [],
  [], [], [5087, -24864, 9085, 6088], [-6957, -4691, -21591, -12501],
  [-3513, 899, -4048, 19258, -1628, -12445, 15289], [], [], [],
  [-13131, 7738, -8092, -9877, 17029], [], [], [8103, -21758, -16829],
  [1478, 622, -5624, -25156, -8672], [5090, -24442, 8714, 6172], [-13188, 7209, -8503, -10117, 17838], [-2686, 1732, -2812, 15810, -3800, -15628, 14089],
  [], [], [], [],
  [], [4494, -24632, 11756, 656], [-16573, -4169, -15379, -13050, -7640], [1840, -1719, -7284, -25397, -8377],
  [], [-13650, 7705, -8468, -10256, 17860], [-2761, 2412, -3130, 16635, -3001, -15272, 14739], [],
  [], [], [], [25000, 6235],
  [-14605, -17982, -14720, 3245], [-16812, -3652, -15831, -13620, -8177], [], [],
  [-13097, 8328, -8286, -10222, 18187], [-2841, 2862, -3714, 17098, -1694, -14155, 15744], [], [],
  [], [], [4391, -24984, 11917, 707], [8512, -21385, -16413],
  [-13205, -17020, -13897, 4813], [-16944, -3919, -14553, -12941, -8159], [2665, 343, -7378, -24562, -10102], [5299, -25462, 9377, 5999],
  [-7416, -4753, -22915, -13016], [], [], [],
  [26019, 6241], [4090, -23605, 11377, 603], [-7214, -4647, -22278, -12788], [-14487, -18592, -15252, 4888],
  [-15976, -3074, -16932, -13843, -8133], [2242, 3196, -5906, -25683, -11096], [4993, -24658, 8809, 6393], [-3140, 2185, -3754, 18287, -2394, -15142, 16164],
  [], [], [], [],
  [], [], [], [],
  [], [4441, -25383, 12315, 571], [8444, -20768, -15893], []]
private def w4 : List Nat := [44382, 79039, 77677, 78402, 77111, 78181, 80668, 77780, 83255, 77605, 0, 44997, 74142, 81895, 80184, 77402, 79418, 77321, 83798, 77727, 0, 0, 43196, 71348, 81121, 77660, 74161, 83217, 81053, 120000, 0, 0, 0, 42221, 75802, 78997, 77030, 81084, 76860, 78885, 0, 0, 0, 0, 42780, 78058, 75712, 80070, 79415, 81465, 0, 0, 0, 0, 0, 44529, 74481, 79983, 77938, 86125, 0, 0, 0, 0, 0, 0, 42673, 80787, 79070, 119953, 0, 0, 0, 0, 0, 0, 0, 43909, 72208, 79022, 0, 0, 0, 0, 0, 0, 0, 0, 45000, 78866, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44851]
private theorem index4 : shiftIndexOk points E4 I4 7 = true := by decide
private theorem lengths4 : SevenPointCertificate.shiftCheck E4 A4 B4 w4 7 = true := by decide
private theorem dominant4 : (SevenPointCertificate.pairsList E4.length).all
    (SevenPointCertificate.shiftRow E4 A4 B4 w4) = true := by decide +kernel

/-! Shift 8. -/
private def E5 : List Nat := [1, 2, 5, 6, 7, 8, 9, 12, 13]
private def I5 : List (Nat × Nat) := [(0, 6), (1, 2), (2, 10), (3, 11), (4, 7), (5, 8), (6, 9), (9, 12), (10, 13)]
private def A5 : List (List Int) := [
  [], [], [-3045, 3932], [2084, -239],
  [-599, -5446], [-3082, 4767], [-4366, -1230], [15722, -5174, 8653, 18511],
  [14491, 7442, 4242, 14312, 3124], [], [], [1270, -101],
  [-552, -4277], [-1487, 1539], [908, 424], [-3116, 3914],
  [13652, 7284, 3951, 13228, 3249], [-6100, 3529, -21307, -726], [], [],
  [-1036, 788, -6106, 699], [-6762, -4937, -2046], [-4872, 1433, -3810], [4164, -938, 2000, 5449],
  [9471, 5580, 3390, 7822, 1475], [-1714, 2731], [-1894, -274], [],
  [], [], [-4256, 549, -3507], [5583, -1440, 2786, 6612],
  [5633, 4168, 282, 6067, -5], [-1514, 1102, -6354, -423], [-2346, -321], [-3602, 1123],
  [], [], [], [],
  [3309, 922, 3064, 1686, 1918], [-3587, 1952, -11231, -810], [-7630, -5900, -2352], [-3672, 1140],
  [576, 619], [], [], [],
  [], [], [-2467, -1679, -752], [-6562, 1435, -5395],
  [962, 956], [33, -1036], [], [],
  [], [], [], [],
  [4920, -1052, 2136, 5449], [-1282, 3709], [-2821, 4346], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  []]
private def B5 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [17249, -8732, -9320, -4319, 22923, -1505, -6841], [], [],
  [], [], [], [],
  [], [], [24757, -3619, 1313, 5796], [4197, 24549, 2624, -6698],
  [], [], [], [-9631, -18321, -10239, 1179, 14345],
  [15835, -8989, -7579, -2844, 18840, -337, -11279], [], [], [-4979, 3158, -2145, -24924],
  [26752, -3415, 1492, 6731], [14136, -6106, -9942, -4192, 20201, -2424, -1034], [], [],
  [], [-9193, -17659, -10089, 1298, 14141], [], [],
  [-7279, 17115, 8871, -16720], [-5767, 4680, -2195, -24991], [-9694, -17736, -9739, 2045, 14381], [12393, -5784, -11018, -1998, 20933, -2859, -6659],
  [], [], [], [],
  [], [-3887, -10780, -16207, -19395], [-7116, 16592, 8534, -16225], [],
  [-9586, -18516, -11078, 1879, 15774], [17236, -8206, -9089, -5133, 17968, -1202, -2315], [], [],
  [], [], [3508, 22922, 2754, -6924], [-4053, -10027, -15389, -18746],
  [], [], [-10637, -18674, -9606, 1679, 14312], [15145, -6873, -7909, -5310, 19578, -1195, 119],
  [], [], [], [5909, -4535],
  [], [-3398, -9887, -14701, -17790], [-6520, 16289, 8384, -15805], [-6048, 4916, -2058, -25812],
  [26422, -3944, 1539, 6557], [3798, 22964, 3654, -6944], [], [],
  [], [5664, -5769], [4030, 24002, 2793, -7143], [-4073, -10525, -15974, -19146],
  [-7098, 17268, 8808, -16550], [-4954, 3389, -2132, -24069], [24726, -3610, 1668, 7149], [17915, -8868, -10605, -4490, 22758, -1740, -6307],
  []]
private def w5 : List Nat := [45000, 67308, 85697, 86751, 83290, 79879, 89307, 82650, 95099, 0, 45000, 86317, 80326, 85542, 86848, 83488, 97968, 91521, 0, 0, 43025, 77857, 82264, 80382, 66245, 87383, 87258, 0, 0, 0, 43463, 75605, 75207, 82806, 88322, 81832, 0, 0, 0, 0, 43612, 72673, 76981, 82697, 84960, 0, 0, 0, 0, 0, 44524, 78683, 81954, 88950, 0, 0, 0, 0, 0, 0, 42020, 89061, 84741, 0, 0, 0, 0, 0, 0, 0, 45000, 65352, 0, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index5 : shiftIndexOk points E5 I5 8 = true := by decide
private theorem lengths5 : SevenPointCertificate.shiftCheck E5 A5 B5 w5 7 = true := by decide
private theorem dominant5 : (SevenPointCertificate.pairsList E5.length).all
    (SevenPointCertificate.shiftRow E5 A5 B5 w5) = true := by decide +kernel

/-! Shift 9. -/
private def E6 : List Nat := [1, 2, 5, 6, 7, 8, 9, 11, 12, 16]
private def I6 : List (Nat × Nat) := [(0, 2), (1, 3), (2, 11), (3, 7), (4, 8), (5, 9), (6, 10), (8, 12), (9, 13), (13, 14)]
private def A6 : List (List Int) := [
  [1597, 1072], [2529, 10246], [-69, -1902], [4494, 2019, 1918],
  [-644, -1193], [-2167, 2918], [4929, -4657], [6545, -4080, 1700, -634],
  [2441, -118, -4533, 6177, 112], [1138, -969, 2738], [], [],
  [7420, 2929, 3129], [-1030, -1437], [-518, 662], [4724, -4435],
  [-112, -2909], [1401, 128, -1355, 2624, 160], [1081, 2001, 2639, -3060], [9756, 1028, -2605],
  [], [], [5408, 1441, -598], [-4856, 8065, -949],
  [6227, -3967, 1353, -356], [4216, 343, -8662, 8273, 691], [2621, 5129, 6700, -9172], [186, 9145],
  [2672, -2303, 6676], [], [], [],
  [], [4200, -3419, 1725, 135], [3967, 118, -4162, 8449, -9], [1520, 4147, 5405, -5285],
  [7287, 659, -1150], [4435, -3312, 10941], [4870, -127, -1343], [-395, -879],
  [], [], [], [],
  [506, 1667, 2164, -2490], [9681, 2667, -1223], [-2817, 5422, -1445], [11078, 1589, -2875],
  [6347, 7235], [831, 2115], [], [],
  [], [], [], [-3033, 4970, -428],
  [8609, -4845, 2482, -1776], [3548, 3760], [-2273, -3047], [823, -1804],
  [], [], [], [],
  [], [], [1896, 145, -1136, 3885, -337], [-3670, -4983],
  [-324, 8199], [], [], [],
  [], [], [], [],
  [], [1016, -615], [1271, 3287], [281, 273],
  [], [], [], [],
  [], [], [], [],
  [407, -810], [1977, 8108], [], [],
  [], [], [], [],
  [], [], [], [1759, 834, 786]]
private def B6 : List (List Int) := [
  [], [], [], [],
  [], [], [], [],
  [], [10271, -3248, -18788, -18528], [-6763, -21118, 15329, 5075, -5539, -4706, 5678], [],
  [], [], [], [],
  [], [], [], [-5684, 25972, 7519],
  [-13425, 23288, -2222, 7782, -3033], [12282, 21630, -14021, -2807], [], [],
  [], [1755, -6283, -7780, -16265, -19491], [-2819, -22349, 14310, 5853, -7067, -4666, 3919], [],
  [], [], [-2806, 19395, 2657, 17814, 6079], [-13569, 22714, -2058, 7097, -2069],
  [-6673, -19006, 14658, 4020, -4699, -5302, 6156], [], [], [],
  [1518, -6290, -7850, -15923, -19702], [], [], [],
  [2505, 22550, -14148, -7868], [-3666, 19560, 2444, 20269, 4379], [1430, -6555, -8191, -16404, -18922], [-5965, -20186, 15271, 4311, -5109, -5829, 6242],
  [], [], [], [],
  [], [], [14000, -9398, 7227, 20678], [2410, 23306, -14760, -8191],
  [], [1679, -6522, -8130, -16714, -18765], [-8480, -19418, 14691, 4865, -4524, -2713, 6509], [],
  [], [], [], [],
  [10489, 20833, -13326, -1682], [13801, -9484, 7196, 20678], [], [],
  [1522, -6718, -8387, -16966, -19001], [-12454, -18114, 15243, 3709, -3273, -5721, 5259], [], [],
  [], [], [9461, -3858, -18727, -18228], [-12917, -22586],
  [2281, 21421, -14294, -7819], [-1819, 19891, 1934, 18765, 4176], [-13031, 23145, -2253, 7395, -3801], [11700, 20103, -13807, -3075],
  [14233, -9842, 7436, 21393], [], [], [],
  [-5424, 25308, 6789], [9730, -3071, -17916, -17609], [13155, -8660, 6729, 19721], [2340, 22504, -13933, -8039],
  [-3050, 19083, 2924, 17819, 6859], [-13116, 22678, -2220, 7743, -2621], [13398, 20389, -14565, -4095], [-10128, -19488, 15275, 4768, -4163, -3191, 6585],
  [], [], [], [],
  [-5457, 27031, 6515], [9106, -4064, -18553, -18006], [-12435, -21626], [],
  [], [-3899, 19287, 2370, 20616, 4232], [-13938, 23972, -2353, 7702, -2631], []]
private def w6 : List Nat := [44814, 72554, 79955, 81331, 81064, 81132, 81477, 77491, 80962, 78896, 0, 45000, 75169, 81896, 78363, 76203, 81587, 85612, 82164, 76679, 0, 0, 43413, 79278, 80211, 74527, 70211, 79340, 83036, 79855, 0, 0, 0, 43381, 75079, 79017, 79995, 73868, 80189, 81559, 0, 0, 0, 0, 44300, 76948, 79693, 74338, 78039, 88625, 0, 0, 0, 0, 0, 43295, 74631, 81608, 81372, 119803, 0, 0, 0, 0, 0, 0, 43993, 77463, 75426, 120000, 0, 0, 0, 0, 0, 0, 0, 44928, 78913, 78204, 0, 0, 0, 0, 0, 0, 0, 0, 44958, 74481, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44778]
private theorem index6 : shiftIndexOk points E6 I6 9 = true := by decide
private theorem lengths6 : SevenPointCertificate.shiftCheck E6 A6 B6 w6 7 = true := by decide
private theorem dominant6 : (SevenPointCertificate.pairsList E6.length).all
    (SevenPointCertificate.shiftRow E6 A6 B6 w6) = true := by decide +kernel

/-! Shift 10. -/
private def E7 : List Nat := [1, 2, 5, 6, 10, 16, 20]
private def I7 : List (Nat × Nat) := [(0, 8), (1, 9), (2, 12), (3, 13), (7, 14), (13, 0), (14, 2)]
private def A7 : List (List Int) := [
  [], [], [], [-5693, -20199, 802],
  [18395, 8350, -24082], [], [-2998, 3851], [],
  [], [-7177, -26430, 895], [], [-7543, -61],
  [], [-11170, -2812], [], [],
  [], [11646, 5462, -15144], [-11547, -12985], [-2798, 3753],
  [], [], [], [],
  [-1436, -195], [], [-5703, -1381], [2820, -989],
  [], [], [], [],
  [], [2553, -806], [], [],
  [], [], [], [],
  [-1367, -4932, 183], [12501, 5687, -16314], [], [],
  [], [], [], [],
  [-2725, -3470]]
private def B7 : List (List Int) := [
  [], [], [], [],
  [], [-1214, -6555, -2890, -25610], [-13848, -3787], [-5214, -17008],
  [], [], [], [],
  [13924, 21981, -10211], [], [16575, -21245, -1759, 2817], [],
  [], [], [], [],
  [608, -7913, -5165, -24691], [-11079, -7248], [18084, -22379, -1932, 3898], [-3428, -12766],
  [], [], [], [10478, 16560, -7873],
  [], [], [-14814, -10250], [16466, -21368, -1775, 2503],
  [], [], [], [],
  [], [11632, 18515, -8885], [-1869, -5626, -1944, -25291], [-13313, -3686],
  [], [], [], [],
  [], [], [-829, -7069, -3594, -26304], [20027, -25025, -2160, 4037],
  []]
private def w7 : List Nat := [45000, 104177, 83144, 89182, 70596, 84566, 108503, 0, 45000, 82456, 77661, 117154, 80934, 113365, 0, 0, 45000, 91521, 88676, 91051, 85034, 0, 0, 0, 44894, 83143, 84349, 97252, 0, 0, 0, 0, 45000, 110100, 82226, 0, 0, 0, 0, 0, 43687, 44845, 0, 0, 0, 0, 0, 0, 44026]
private theorem index7 : shiftIndexOk points E7 I7 10 = true := by decide
private theorem lengths7 : SevenPointCertificate.shiftCheck E7 A7 B7 w7 4 = true := by decide
private theorem dominant7 : (SevenPointCertificate.pairsList E7.length).all
    (SevenPointCertificate.shiftRow E7 A7 B7 w7) = true := by decide +kernel

/-! Shift 11. -/
private def E8 : List Nat := [1, 2, 5, 9, 14, 15, 16, 20]
private def I8 : List (Nat × Nat) := [(0, 9), (1, 10), (2, 13), (6, 12), (11, 14), (12, 0), (13, 1), (14, 3)]
private def A8 : List (List Int) := [
  [], [], [9106, 5479, -5758], [2327, -628],
  [12988, -25194, -17665], [], [929, -7182], [-14473, 17639],
  [], [-2712, -2963, 3062], [-3572, -1266], [9443, 5721, -5876],
  [-526, 4087], [1687, -9006], [-6830, -2578], [],
  [], [], [1972, -3651, -2203], [],
  [], [-2061, 6957], [-5198, 6284], [5255, -777],
  [], [], [], [],
  [-20622, -8038], [], [-2473, 7835], [-13460, -21375, 20770],
  [], [], [], [],
  [], [-8712, -14477, 13967], [3610, -534], [],
  [], [], [], [],
  [], [-1780, 559], [6584, 3504, -3021], [8339, -16159, -11472],
  [], [], [], [],
  [], [], [1693, 605], [-448, 3317],
  [], [], [], [],
  [], [], [], []]
private def B8 : List (List Int) := [
  [], [], [], [],
  [], [-8272, 332, 11874, -24078, 4355], [15528, -12173, 17138], [-2449, 8707],
  [-17595, 16933, 19328], [], [], [],
  [], [-6732, -7394, -24032], [-8159, 1314, 12028, -24041, 2809], [24963, 6393, 2507],
  [24398, 5114, -948], [14107, -15435], [], [-17541, 16785, 19370],
  [], [], [], [15791, -12268, 17222],
  [15512, -17025], [23572, 6467, 2707], [], [],
  [], [], [], [],
  [], [-9153, -6788, -24089], [25181, 5389, -1660], [-9157, 3738],
  [], [], [], [],
  [], [], [15216, -12373, 17839], [-8202, 1686, 12113, -24196, 2218],
  [-1694, 5872], [], [], [],
  [], [], [-8669, 571, 12355, -24056, 2986], [-7752, -7349, -24582],
  [28292, 7713, 3196], [-13181, 12509, 14910], [], [],
  [], [], [], [],
  [-8650, 829, 12474, -24627, 3159], [-5325, 2176], [28368, 6016, -1458], []]
private def w8 : List Nat := [45000, 71505, 81578, 93185, 64224, 79587, 83227, 89877, 0, 43723, 97419, 81938, 83644, 81925, 77393, 86484, 0, 0, 43895, 71769, 86706, 82224, 75886, 83766, 0, 0, 0, 45000, 90614, 79639, 80705, 66525, 0, 0, 0, 0, 45000, 94103, 75826, 77621, 0, 0, 0, 0, 0, 44825, 89135, 95231, 0, 0, 0, 0, 0, 0, 44837, 77286, 0, 0, 0, 0, 0, 0, 0, 45000]
private theorem index8 : shiftIndexOk points E8 I8 11 = true := by decide
private theorem lengths8 : SevenPointCertificate.shiftCheck E8 A8 B8 w8 5 = true := by decide
private theorem dominant8 : (SevenPointCertificate.pairsList E8.length).all
    (SevenPointCertificate.shiftRow E8 A8 B8 w8) = true := by decide +kernel

/-! Shift 12. -/
private def E9 : List Nat := [1, 2, 8, 9, 13, 15, 20]
private def I9 : List (Nat × Nat) := [(0, 10), (1, 11), (5, 12), (6, 13), (10, 14), (12, 1), (14, 4)]
private def A9 : List (List Int) := [
  [], [-12727, -15987, 267], [], [21159, 7515, -13019],
  [], [-3329, -802], [-13821, -7156], [],
  [-72, 63], [14440, 5178, -8846], [], [4831, -2134],
  [-8102, 1761], [], [], [],
  [], [], [-4893, -906], [],
  [-19677, -24232, 209], [], [], [],
  [], [-31522, 7689], [], [-6606, -38],
  [], [], [], [],
  [-3543, -1415], [-11712, -14507, 154], [], [],
  [], [], [], [],
  [5342, 1911, -3487], [5219, -3586], [], [],
  [], [], [], [],
  []]
private def B9 : List (List Int) := [
  [], [], [], [],
  [], [21367, 7299, -7698], [10475, 9308], [5369, 13147],
  [], [], [], [],
  [-15717, 5386, -21530, -4021], [-16729, -21297, 525, -8289], [-17354, -22198, 427, -8380], [6711, 6342],
  [], [], [], [],
  [], [], [-15645, -21815, 564, -8795], [8232, 20269],
  [], [], [], [],
  [-16072, 5633, -22370, -3888], [16500, 5562, -5926], [20446, -368], [],
  [], [], [], [],
  [], [-15889, 5447, -17129, -8520], [23260, 8761, -8609], [-16654, -22943, 833, -9781],
  [], [], [], [],
  [], [], [-15614, 5253, -19580, -5755], [17447, -280],
  []]
private def w9 : List Nat := [45000, 89032, 76784, 86315, 79721, 90959, 98069, 0, 44999, 100056, 80083, 101689, 78774, 79879, 0, 0, 45000, 96070, 97852, 87593, 71275, 0, 0, 0, 45000, 67361, 85405, 117817, 0, 0, 0, 0, 44271, 57610, 85605, 0, 0, 0, 0, 0, 42781, 102771, 0, 0, 0, 0, 0, 0, 45000]
private theorem index9 : shiftIndexOk points E9 I9 12 = true := by decide
private theorem lengths9 : SevenPointCertificate.shiftCheck E9 A9 B9 w9 4 = true := by decide
private theorem dominant9 : (SevenPointCertificate.pairsList E9.length).all
    (SevenPointCertificate.shiftRow E9 A9 B9 w9) = true := by decide +kernel

/-! Shift 13. -/
private def E10 : List Nat := [1, 2, 7, 8, 12, 20]
private def I10 : List (Nat × Nat) := [(0, 11), (1, 7), (4, 12), (5, 13), (9, 14), (14, 5)]
private def A10 : List (List Int) := [
  [-774, 92], [2690, 6681], [], [-11786, -4314],
  [], [], [], [],
  [-13257, -5084], [], [24287, 5805], [],
  [], [], [2308, 816], [],
  [], [-662, -807], [], [],
  [], [], [36544, 9124], [461, 1013],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [10136, 2533]]
private def B10 : List (List Int) := [
  [], [], [], [],
  [], [8010, -8896, -27261], [-13796, -15384], [],
  [], [], [], [20263, -10813],
  [9249, -9050, -23659], [-4972, -22787], [], [],
  [], [], [20922, -11367], [10179, -10878, -31798],
  [-15312, -17270], [], [], [-16066, 8340],
  [], [], [-6421, -31039], [],
  [], [], [], [],
  [], [], [-19926, 10354], []]
private def w10 : List Nat := [44969, 96055, 83640, 83776, 120000, 75676, 0, 45000, 82721, 58347, 88822, 93624, 0, 0, 44700, 93364, 69767, 119945, 0, 0, 0, 45000, 49064, 103553, 0, 0, 0, 0, 45000, 94787, 0, 0, 0, 0, 0, 39542]
private theorem index10 : shiftIndexOk points E10 I10 13 = true := by decide
private theorem lengths10 : SevenPointCertificate.shiftCheck E10 A10 B10 w10 3 = true := by decide
private theorem dominant10 : (SevenPointCertificate.pairsList E10.length).all
    (SevenPointCertificate.shiftRow E10 A10 B10 w10) = true := by decide +kernel

/-! Shift 14. -/
private def E11 : List Nat := [1, 2, 6, 7, 11, 20]
private def I11 : List (Nat × Nat) := [(0, 7), (1, 8), (3, 12), (4, 13), (8, 14), (14, 6)]
private def A11 : List (List Int) := [
  [15, 2566], [], [], [11163, 13692],
  [1021, 1888], [], [], [],
  [10214, 12712], [], [-2212, 3312], [16508, -34956],
  [], [], [-2145, -4634], [-10552, 14018],
  [], [], [], [],
  [], [], [], [4716, 24211],
  [], [], [], [],
  [4369, -9086], [], [], [],
  [], [], [], []]
private def B11 : List (List Int) := [
  [], [], [], [],
  [], [10764, 29464], [20919, 254], [],
  [], [], [], [],
  [24621, -7781, 11633], [-7594, 21841], [], [],
  [], [], [8092, 22085], [31192, -10208, 14104],
  [14361, 165], [], [], [],
  [], [-18802, 1229], [24995, -8101, 11389], [-7175, 20730],
  [], [], [], [],
  [], [], [-21727, 1415], []]
private def w11 : List Nat := [44670, 98116, 79896, 76733, 119768, 70800, 0, 45000, 79968, 56196, 101455, 45277, 0, 0, 43695, 94293, 78995, 120000, 0, 0, 0, 45000, 95939, 89578, 0, 0, 0, 0, 39917, 96296, 0, 0, 0, 0, 0, 45000]
private theorem index11 : shiftIndexOk points E11 I11 14 = true := by decide
private theorem lengths11 : SevenPointCertificate.shiftCheck E11 A11 B11 w11 3 = true := by decide
private theorem dominant11 : (SevenPointCertificate.pairsList E11.length).all
    (SevenPointCertificate.shiftRow E11 A11 B11 w11) = true := by decide +kernel

private def hitList : List (Nat × Nat × Nat × Nat × Nat) :=
  shiftHits I2 w2 ++ shiftHits I3 w3 ++ shiftHits I4 w4 ++ shiftHits I5 w5 ++ shiftHits I6 w6 ++ shiftHits I7 w7 ++ shiftHits I8 w8 ++ shiftHits I9 w9 ++ shiftHits I10 w10 ++ shiftHits I11 w11
private def hits : List (List (Nat × Nat × Nat × Nat)) := bucketsOf hitList

private abbrev MatrixRow := List (Nat × List Nat)
private def row0 : MatrixRow := [
  (2954879, [62059, 80873, 69918, 80899, 70729, 100058, 80981, 90669, 78355, 74150, 70553, 59722, 72842, 68561, 65309, 77183, 73703, 97680, 77810, 73967, 65044, 70410, 75664, 72712, 74374, 67986, 63614, 66285, 84468, 52656, 83935, 72957, 73211, 63999, 82761, 87617, 59683, 62368, 73496, 75618]),
  (3033835, [56678, 101766, 110644, 72183, 67048, 43953, 47888, 79733, 103307, 120936, 83073, 60506, 82342, 63666, 86376, 76940, 59304, 77364, 91730, 80309, 93302, 81436, 70346, 39098, 104237, 72041, 77122, 74329, 62772, 42606, 49023, 34614, 95798, 109847, 44611, 75898, 80022, 66015, 115991, 78981]),
  (3276750, [71409, 62684, 40293, 51154, 98441, 50204, 105141, 97619, 94699, 67441, 83755, 65174, 99180, 108635, 92561, 55925, 63838, 110676, 64970, 111285, 81284, 107216, 54946, 75001, 93532, 61836, 115100, 88241, 91643, 105462, 77417, 83270, 72144, 68488, 51746, 126458, 73354, 92678, 77409, 84441]),
  (2912964, [56962, 34666, 69433, 70053, 98462, 101403, 53763, 63788, 86722, 74228, 91575, 100666, 94758, 98205, 42475, 103587, 78979, 63595, 70963, 58226, 99476, 92244, 103428, 54224, 57185, 96933, 87331, 67512, 64585, 55668, 53775, 89184, 86847, 27151, 27376, 50437, 72451, 76475, 57730, 80443]),
  (2933966, [93868, 49464, 58935, 35165, 50127, 49472, 86214, 111415, 90608, 75849, 66070, 84408, 55587, 48102, 97064, 55009, 108959, 66157, 91193, 71748, 50679, 56804, 76346, 76441, 85338, 89185, 59102, 85659, 91363, 56346, 59336, 93248, 108003, 95421, 81593, 44838, 59137, 105096, 34868, 79749]),
  (2836190, [95909, 102058, 76926, 48387, 24361, 76907, 47284, 82525, 47018, 40042, 96923, 74665, 67378, 66989, 73522, 91856, 38056, 47109, 58959, 71486, 53903, 69223, 76603, 57461, 53638, 57105, 53770, 74814, 56281, 101887, 96774, 84682, 80208, 58730, 51681, 108874, 87505, 100220, 81222, 103249]),
  (2984013, [69476, 63637, 60906, 114817, 69517, 73161, 88161, 38434, 45581, 104021, 99568, 66373, 88946, 73321, 72744, 61296, 55927, 23576, 70144, 95413, 74515, 56818, 51041, 89316, 88776, 54799, 92977, 63701, 103668, 51022, 67376, 135132, 94834, 76587, 94376, 63900, 89372, 45119, 71929, 83736]),
  (3437367, [98334, 89472, 98094, 78633, 108921, 97818, 79338, 112686, 45637, 82233, 69100, 74144, 93310, 106292, 65838, 51512, 102210, 92227, 95410, 86262, 92737, 78258, 111399, 68177, 44633, 93733, 76015, 48408, 54833, 92315, 79572, 90554, 96796, 111315, 117547, 76237, 115543, 81085, 84985, 95754]),
  (2811929, [74812, 66504, 90860, 55177, 68352, 68461, 101598, 45542, 63999, 69752, 96053, 51459, 56070, 58162, 65052, 71399, 84454, 82806, 46083, 42325, 77434, 63346, 85638, 98804, 49553, 66160, 108419, 70310, 96849, 57250, 61056, 32442, 15430, 96106, 82487, 75580, 127636, 83590, 53013, 51906]),
  (3088782, [103388, 86516, 96673, 83370, 75800, 71195, 109014, 43910, 73704, 75054, 43945, 72025, 83700, 47186, 115528, 99374, 106900, 90714, 56796, 86583, 100737, 65981, 74576, 82532, 42494, 97921, 40872, 65976, 88964, 108816, 84915, 94685, 77083, 66618, 34524, 79518, 60111, 51353, 99715, 50016]),
  (3024281, [43062, 100236, 43506, 73262, 68078, 106211, 26538, 54505, 51642, 72171, 59520, 95640, 56485, 85609, 82253, 78391, 132773, 86995, 89282, 87761, 63989, 87458, 64892, 104366, 105420, 73362, 74767, 95193, 63214, 96870, 64630, 87111, 27454, 105212, 60963, 44879, 62430, 69674, 90630, 87847]),
  (3018977, [84825, 72630, 41405, 96483, 77955, 34296, 87786, 66587, 87776, 65488, 41824, 84128, 78268, 90437, 47957, 128329, 75461, 52225, 87409, 74431, 75971, 94282, 81389, 89795, 97495, 71387, 74975, 26517, 63100, 69569, 120984, 45250, 71997, 80361, 101677, 54542, 65263, 106710, 93945, 58068]),
  (3002260, [95214, 85335, 93605, 100076, 68592, 56530, 99753, 40391, 74257, 78728, 53714, 62226, 87299, 65545, 142117, 84217, 103596, 93252, 46418, 59528, 94496, 57018, 77103, 49803, 39594, 94645, 61173, 66490, 86623, 106951, 96289, 97025, 63312, 55277, 58524, 64896, 43055, 55812, 91422, 52359]),
  (2949109, [47427, 81567, 96793, 54465, 65758, 72361, 115567, 65216, 58921, 81676, 79136, 82503, 60534, 57260, 74710, 71919, 66089, 75896, 38886, 43844, 78410, 66996, 120188, 117706, 59077, 58763, 116816, 80146, 87190, 63323, 68868, 46876, 35097, 90454, 79329, 77747, 114115, 87084, 57534, 52862]),
  (2887502, [78245, 43527, 63134, 42849, 65286, 56883, 64591, 93118, 106687, 67435, 87140, 102368, 55063, 20735, 74312, 42138, 101536, 52765, 98677, 78921, 70419, 47841, 76704, 58240, 69102, 95170, 68274, 98536, 80885, 69156, 48497, 81933, 110569, 96037, 112876, 82743, 31280, 102889, 45620, 45321])
]
private def row1 : MatrixRow := [
  (2993862, [67233, 96241, 76740, 81667, 61861, 85676, 72289, 88033, 75266, 73505, 62006, 81977, 82960, 76406, 74962, 69376, 69175, 96956, 65676, 68976, 69053, 87757, 75306, 85209, 76853, 67519, 58184, 59510, 92508, 56969, 79723, 73823, 74360, 68168, 84415, 78856, 67654, 68456, 62509, 80049]),
  (3115244, [89459, 77797, 50872, 107262, 56419, 86863, 94038, 44428, 64662, 100632, 107191, 94389, 89729, 82620, 71021, 51356, 47814, 29610, 84585, 85282, 70393, 66331, 61027, 65414, 98595, 70356, 111285, 63955, 113215, 62780, 88178, 121438, 90605, 76774, 97574, 51201, 88630, 40846, 89688, 70930]),
  (3230499, [92304, 70991, 35479, 45421, 87331, 65534, 84578, 96043, 97963, 74362, 85881, 62060, 88489, 107556, 113432, 76584, 76737, 96273, 45476, 106232, 101369, 106501, 58382, 88891, 107927, 60051, 113640, 97366, 55016, 73558, 75201, 87469, 68516, 58157, 74270, 116016, 73971, 74281, 73420, 57771]),
  (2857817, [70228, 59944, 77081, 65348, 94160, 93319, 50162, 72864, 89011, 71608, 81178, 86411, 99826, 99291, 34982, 84013, 93344, 55864, 73705, 56594, 96396, 78026, 88876, 74997, 42085, 78795, 92282, 68697, 62128, 62458, 70635, 80194, 97243, 29977, 11434, 48955, 72315, 66194, 36456, 90741]),
  (2866930, [87157, 35116, 66727, 63326, 70263, 45144, 85652, 95303, 57828, 62517, 89102, 88826, 65944, 37883, 80835, 71793, 115033, 68998, 93497, 66267, 45047, 71871, 50560, 58740, 75546, 81363, 68728, 78157, 83167, 61788, 64108, 74736, 109249, 114790, 83082, 84523, 41127, 88428, 16093, 68616]),
  (2886764, [104228, 82041, 55022, 70855, 26333, 102148, 31812, 75940, 56281, 44729, 101182, 55712, 61591, 63180, 94638, 102683, 31755, 52898, 78510, 82246, 46553, 68935, 92383, 69176, 58355, 74389, 54560, 58441, 53100, 102912, 80811, 71827, 85519, 72883, 61288, 106405, 90382, 98133, 86106, 80822]),
  (2940228, [71299, 56642, 42093, 82692, 92251, 42575, 88765, 59167, 84805, 76558, 31343, 82931, 76132, 97550, 43747, 118625, 71593, 47542, 78887, 76732, 71391, 74706, 68964, 88273, 80277, 69251, 62940, 42056, 56991, 60654, 126680, 47204, 64118, 77209, 105877, 66526, 67594, 118154, 107379, 62055]),
  (3363928, [90655, 79293, 91678, 69793, 107814, 85212, 80093, 121206, 47905, 99318, 68952, 65395, 81802, 89985, 60332, 52843, 94255, 96994, 99183, 84051, 90285, 78024, 113164, 71737, 34644, 92099, 81642, 47289, 52543, 97877, 77350, 104540, 96688, 102418, 114276, 85455, 114408, 70837, 92833, 79060]),
  (2834474, [72993, 66311, 87315, 66910, 54293, 65715, 113794, 45979, 72323, 64977, 107855, 55095, 58822, 58104, 56456, 62686, 87747, 91276, 47168, 42611, 68516, 67842, 98093, 91848, 44127, 69378, 113124, 74898, 92879, 56102, 55211, 38884, 13615, 96304, 73494, 80936, 118130, 82775, 63057, 56831]),
  (2958178, [98062, 93038, 100071, 83457, 85818, 58272, 103493, 37469, 71673, 72648, 49709, 54449, 74971, 48966, 120623, 77869, 92344, 94721, 41629, 56209, 87699, 61061, 63841, 52389, 50050, 110304, 66335, 65163, 77095, 110852, 108189, 98583, 71943, 60248, 49742, 69283, 38884, 60827, 84999, 55200]),
  (2977836, [40430, 96328, 45123, 71464, 70034, 114819, 52368, 42472, 51946, 66304, 67979, 91115, 46689, 94156, 90725, 64718, 125193, 89571, 87609, 72520, 69480, 84491, 65030, 83751, 99400, 69300, 66570, 107535, 37684, 95581, 72619, 79096, 45649, 99299, 76136, 22723, 71132, 76032, 86010, 88755]),
  (2902209, [19612, 101782, 47528, 89538, 66299, 112099, 63968, 62217, 54507, 67567, 45544, 86764, 43896, 68752, 66188, 63986, 111304, 78789, 76830, 77761, 64296, 69945, 79753, 79953, 100200, 58526, 89956, 99485, 33043, 116373, 55819, 82946, 50152, 102499, 72462, 50383, 58051, 73559, 83951, 75926]),
  (3155432, [91862, 78719, 115414, 91803, 61326, 65225, 120889, 36050, 56929, 70832, 67657, 52954, 100166, 54973, 107345, 89839, 109450, 103554, 67103, 99232, 97082, 50002, 90476, 85299, 63023, 89501, 45996, 80457, 87115, 104854, 100221, 96273, 80508, 48474, 49295, 61835, 40383, 76566, 103534, 63216]),
  (2970053, [75974, 83925, 78751, 42473, 42177, 98287, 37002, 100442, 67082, 19025, 104686, 71010, 93449, 69262, 108999, 111822, 18164, 25853, 78991, 62620, 79170, 58726, 73359, 89431, 67381, 68534, 54892, 70675, 83182, 119394, 64486, 61252, 86078, 81356, 76599, 84953, 89411, 86586, 93623, 90971])
]
private def row2 : MatrixRow := [
  (2971817, [63459, 101238, 76421, 72708, 77241, 86635, 90268, 82837, 80366, 61691, 73257, 83803, 77893, 79317, 75717, 80366, 72528, 88933, 78971, 78225, 55543, 77373, 66671, 83162, 66667, 72570, 64957, 59438, 75475, 59704, 66740, 67812, 75868, 64429, 88017, 78727, 64233, 55414, 75394, 71749]),
  (2919391, [60577, 77928, 112728, 64459, 84037, 50441, 39363, 75376, 71033, 120550, 70180, 71499, 69121, 65110, 81286, 68023, 57790, 86374, 70930, 91089, 65059, 75243, 51051, 31199, 91449, 86212, 82968, 78483, 71769, 37130, 55055, 31953, 88802, 92334, 51706, 75135, 81419, 75948, 129673, 78909]),
  (3143041, [108548, 57609, 97280, 83668, 92337, 68775, 62268, 48657, 108865, 107727, 60942, 85100, 46031, 101959, 62986, 100798, 55418, 87791, 78519, 57888, 60330, 78456, 77048, 79576, 92779, 71769, 47234, 126804, 72290, 99961, 69639, 73352, 72541, 62737, 111194, 101127, 91288, 42020, 46711, 93019]),
  (3222446, [100470, 55620, 113565, 115000, 86302, 66672, 64493, 67516, 97245, 101559, 71019, 98760, 46507, 97462, 69110, 87966, 66641, 72613, 92430, 69934, 61894, 91930, 77943, 98461, 89388, 85234, 38944, 117779, 78771, 110123, 68972, 64041, 60471, 55136, 94560, 107732, 97919, 48701, 51082, 82481]),
  (3007695, [73043, 76922, 121308, 73716, 89033, 73421, 50857, 79207, 76500, 109134, 54406, 56606, 58294, 52600, 87637, 70970, 60801, 77430, 91126, 77828, 63774, 79502, 52467, 61318, 112436, 73008, 93140, 64523, 74739, 37929, 51087, 44616, 88917, 93481, 37098, 80859, 84004, 80959, 136551, 86448]),
  (2789778, [60741, 62773, 72668, 77404, 91387, 81520, 46010, 68638, 74795, 60826, 59844, 92467, 102948, 89227, 37178, 90191, 84513, 67644, 84030, 56512, 99844, 68018, 73503, 61568, 47727, 85971, 100748, 73917, 59312, 66903, 37295, 84201, 99735, 10881, 26844, 45858, 87375, 83716, 38841, 76205]),
  (2897870, [85637, 36844, 61881, 48016, 57469, 51502, 84256, 94513, 98658, 63180, 77199, 95216, 49737, 28007, 87291, 52554, 112198, 65878, 92024, 69356, 50955, 53367, 71905, 59491, 74409, 95481, 72238, 87284, 79778, 55924, 60181, 89141, 109654, 94104, 99933, 81621, 37025, 101991, 38466, 73506]),
  (2892389, [83832, 86762, 78557, 55188, 28337, 100631, 28403, 90503, 59409, 33682, 107292, 66590, 92946, 59607, 98403, 104563, 38701, 32542, 57768, 77635, 60797, 55427, 90727, 70448, 69761, 64408, 63336, 63727, 59912, 115406, 83099, 55963, 77428, 75160, 65005, 100465, 81624, 86617, 78006, 93722]),
  (3031880, [70262, 60735, 74186, 115257, 47664, 84496, 97648, 53910, 56332, 95851, 107919, 79036, 87637, 88775, 76514, 62668, 61287, 30843, 67293, 91023, 72315, 52117, 61757, 69019, 100258, 44859, 94890, 65636, 119826, 54547, 76337, 135675, 90956, 77015, 85579, 52618, 78576, 42241, 80991, 67332]),
  (3118923, [86923, 65462, 32680, 48884, 79901, 50766, 90877, 110156, 68288, 56233, 81649, 62288, 76559, 104907, 90804, 60600, 71123, 93151, 51456, 118215, 111908, 113662, 62141, 77003, 110133, 71410, 100614, 97121, 68101, 80985, 62556, 78119, 67415, 51396, 58295, 123773, 69638, 68709, 81692, 63330]),
  (2843831, [65351, 81911, 89740, 77747, 71463, 60079, 105746, 46174, 63574, 60976, 103505, 41112, 67247, 48039, 60508, 65402, 70042, 82412, 51628, 48024, 87957, 59499, 95959, 106837, 61942, 74987, 100124, 74002, 100242, 56125, 42875, 37088, 13849, 98629, 78478, 76658, 116705, 99464, 44224, 57507]),
  (3023403, [96303, 97884, 90272, 81261, 89891, 62267, 84570, 37591, 72729, 79278, 59796, 50199, 86159, 41339, 120330, 82564, 87544, 96596, 42746, 49222, 108181, 62060, 73290, 78358, 54026, 111794, 60000, 73022, 80100, 110879, 105174, 97868, 86167, 57326, 57677, 66125, 39903, 57095, 95467, 40350]),
  (2814238, [64622, 58349, 81591, 56331, 61383, 69843, 104780, 52771, 91367, 55794, 97444, 45758, 53435, 63163, 46119, 56463, 95695, 81853, 52529, 44270, 88000, 60081, 86970, 95401, 42461, 64232, 97832, 79586, 92008, 48658, 79529, 46506, 16986, 97214, 66551, 82412, 126583, 65067, 76802, 67799])
]
private def row3 : MatrixRow := [
  (2923395, [64628, 94324, 72791, 69465, 73025, 90570, 84142, 91336, 78038, 83231, 69633, 83103, 74018, 76081, 70785, 73201, 61643, 90706, 65498, 73888, 67497, 71929, 68086, 80119, 69337, 66029, 53299, 58013, 82657, 62148, 75275, 72171, 72150, 57073, 86781, 74496, 63737, 61886, 67312, 73294]),
  (3025289, [56622, 82836, 118502, 70901, 72303, 71166, 61822, 83544, 75364, 139263, 58708, 52000, 83495, 57158, 84215, 71916, 76871, 66107, 79775, 87373, 62267, 83344, 65458, 49030, 103703, 74702, 66284, 90219, 69801, 35191, 62254, 35403, 95179, 91357, 36853, 84946, 92909, 83549, 115255, 77644]),
  (3206503, [111946, 71240, 113745, 100617, 84705, 60438, 57702, 69436, 116337, 80102, 51250, 85298, 42768, 100243, 65454, 94065, 73589, 71001, 92266, 58433, 63910, 70735, 83237, 97729, 101564, 73589, 57093, 120130, 86626, 95283, 67453, 74035, 64285, 64668, 93674, 100985, 88666, 39618, 56763, 105825]),
  (3127535, [113594, 70015, 102086, 87882, 96571, 44510, 65315, 53653, 95596, 81541, 66828, 74703, 60576, 93009, 57396, 87977, 58518, 82917, 93209, 53186, 44205, 93224, 68871, 90354, 89169, 90134, 62874, 122146, 79850, 111528, 66160, 62587, 75072, 56583, 105032, 83530, 82354, 35313, 53825, 115642]),
  (3089486, [71526, 59125, 39102, 52047, 92007, 63363, 85078, 92240, 92002, 69538, 74872, 51067, 75317, 110587, 125268, 51235, 61345, 87732, 58574, 109407, 103508, 95981, 58355, 75026, 100870, 69906, 117311, 81736, 54334, 89497, 79439, 70922, 67635, 48500, 76600, 117797, 73000, 77166, 54994, 55477]),
  (2907453, [45567, 50335, 76337, 79143, 93319, 98998, 52168, 62923, 84764, 68512, 83350, 91365, 105876, 82909, 28957, 87065, 76540, 76560, 78530, 54122, 85709, 83435, 104016, 71055, 56118, 97295, 103474, 82264, 57928, 55644, 57316, 84474, 104225, 27822, 25692, 65750, 71405, 78910, 48062, 69519]),
  (2962394, [94823, 47581, 67984, 34990, 79482, 61370, 68250, 93953, 90727, 56675, 80879, 108084, 57780, 34131, 88494, 59652, 108758, 71527, 94016, 75428, 60324, 51174, 70234, 72760, 94681, 82506, 59749, 74362, 98241, 55011, 65214, 86990, 107231, 110465, 82797, 75871, 54809, 105224, 28425, 51742]),
  (2846781, [103966, 95286, 72009, 62111, 38593, 95312, 48173, 97129, 50786, 26943, 107594, 68805, 69120, 65453, 93020, 86812, 43318, 26232, 70249, 65276, 46690, 66250, 89813, 67101, 59261, 70271, 52273, 68277, 41932, 98193, 77543, 74328, 72949, 67594, 51844, 102928, 93720, 87138, 88937, 83552]),
  (2977737, [77130, 64691, 57965, 106109, 62581, 63562, 79282, 50711, 49724, 99489, 91307, 73721, 74694, 76566, 74650, 46191, 58883, 33068, 80856, 94634, 76285, 48961, 41697, 93373, 80011, 58467, 98068, 69829, 108591, 58014, 76344, 137353, 85554, 60266, 88972, 54509, 105125, 58555, 87793, 74156]),
  (3443022, [106719, 88879, 97813, 78726, 94579, 100170, 70120, 111538, 60273, 87307, 73867, 67671, 92844, 110829, 48582, 52937, 87734, 113810, 99755, 86499, 88663, 63183, 103347, 69947, 50634, 101236, 94070, 43433, 63101, 99239, 77805, 100674, 86668, 111024, 117050, 74488, 108809, 94118, 94184, 70697]),
  (2948286, [57869, 70010, 83381, 58505, 63206, 69301, 113513, 51703, 58147, 73478, 105243, 50796, 73337, 64611, 66476, 78845, 76897, 87300, 51782, 31689, 86545, 65923, 96090, 106286, 60121, 69996, 104693, 80707, 112980, 66811, 57251, 29753, 32465, 100839, 87988, 80097, 116031, 88354, 59417, 59850]),
  (2995032, [102268, 77792, 102233, 76127, 91105, 75462, 91058, 35858, 73646, 69901, 47436, 56256, 97746, 37914, 119217, 70613, 90365, 81898, 58980, 75706, 104542, 83523, 90651, 66689, 44851, 91314, 56092, 78251, 87816, 102368, 116431, 86314, 69732, 71608, 48575, 50119, 32412, 35059, 100586, 46518])
]
private def row4 : MatrixRow := [
  (2986436, [71031, 92497, 74050, 78261, 73370, 94055, 74560, 89411, 78338, 68558, 67430, 78944, 85296, 70341, 69511, 71594, 77058, 95796, 86252, 71338, 69293, 74294, 59429, 86213, 77601, 63219, 60228, 61003, 87792, 57581, 80067, 75742, 65424, 69321, 79408, 88591, 64518, 60917, 67967, 70137]),
  (3073483, [61160, 86705, 121059, 64000, 85489, 56918, 59928, 62363, 86728, 116037, 77226, 65476, 92289, 50043, 81435, 66395, 63581, 84160, 91757, 75510, 54725, 84925, 55503, 63126, 108129, 80763, 87112, 67502, 62379, 43439, 56912, 42143, 99760, 100728, 41997, 80992, 83490, 84406, 128950, 98243]),
  (3072534, [115596, 58563, 100879, 94814, 82329, 68670, 64916, 46017, 94354, 87436, 63774, 84403, 47075, 115838, 62385, 67359, 64590, 79539, 85220, 62391, 55268, 77569, 60942, 73410, 88832, 93472, 49165, 120642, 84095, 100653, 78697, 43584, 68025, 57875, 107415, 83327, 85959, 42166, 49033, 106257]),
  (3023952, [53948, 76654, 72060, 113805, 50233, 81606, 94173, 56660, 66061, 99619, 80593, 95501, 74199, 82884, 69273, 44210, 43999, 22858, 59646, 85132, 70936, 52928, 68719, 93476, 97036, 63742, 108603, 61626, 94871, 72659, 76210, 129526, 101074, 79388, 88106, 68912, 90567, 41945, 80097, 60417]),
  (3259205, [86088, 61281, 53701, 55945, 80490, 74733, 100959, 105894, 81830, 54519, 86299, 62138, 84408, 111001, 101648, 59897, 66901, 91251, 52521, 127414, 106985, 100276, 58201, 77066, 115013, 89661, 117175, 106078, 63952, 72374, 89934, 72398, 61799, 53901, 63795, 113462, 71358, 87581, 68526, 70752]),
  (2855870, [52021, 60662, 70220, 71282, 106729, 87044, 57268, 55218, 74038, 43720, 64088, 88372, 95288, 97473, 55470, 95198, 67253, 80104, 88480, 38381, 90612, 74620, 90006, 68031, 57438, 97499, 102675, 67315, 60530, 52255, 34419, 88496, 106347, 24365, 34703, 64117, 81003, 78329, 52452, 82349]),
  (2879848, [95352, 57595, 70477, 30488, 55119, 38280, 77354, 87532, 85336, 65308, 66815, 115701, 48282, 50397, 88694, 45783, 116988, 60316, 95691, 86850, 50821, 39862, 84895, 78382, 70672, 88064, 66210, 80104, 94823, 56119, 43357, 77920, 107009, 77948, 89907, 70582, 49108, 106103, 50981, 58623]),
  (2795698, [86988, 75676, 55467, 76468, 43159, 92067, 31043, 91621, 56550, 45411, 91378, 66144, 78754, 66622, 107533, 86894, 34622, 45020, 71881, 62029, 34773, 53085, 71778, 63792, 53433, 71744, 56324, 65062, 53264, 114152, 79204, 67856, 71289, 62311, 59315, 106649, 98509, 99622, 85747, 62462]),
  (2993424, [77561, 63460, 32553, 87067, 80539, 43040, 103577, 56660, 80324, 75160, 39585, 88205, 74983, 95593, 49699, 122523, 61254, 54936, 93968, 79758, 90581, 85733, 81054, 86887, 83136, 64297, 64582, 32405, 69783, 61988, 116529, 32823, 77424, 77728, 104804, 54793, 64947, 118373, 96735, 68377]),
  (3448941, [102248, 93128, 96632, 88688, 116279, 88469, 70211, 128598, 47603, 84078, 83708, 61851, 87578, 105803, 61293, 60443, 99496, 98360, 89353, 73899, 85401, 74791, 106102, 55639, 53815, 84250, 87849, 54470, 62760, 91194, 83766, 101353, 91510, 107372, 120971, 70322, 117954, 97427, 88414, 75863]),
  (2972262, [12878, 92019, 46890, 78538, 75538, 95984, 42639, 59011, 57645, 65688, 72004, 95876, 43788, 71312, 72862, 78901, 111497, 87749, 83609, 97548, 70495, 107272, 71883, 72904, 84893, 60630, 68712, 110821, 53313, 113956, 69422, 96967, 34586, 115011, 63231, 29093, 58390, 72851, 86986, 88870])
]
private def row5 : MatrixRow := [
  (2958010, [69212, 88844, 70195, 69351, 71147, 95430, 79078, 82141, 79433, 63954, 74120, 83754, 79602, 75688, 73693, 67454, 66045, 102212, 72605, 78005, 69181, 75861, 62971, 75680, 74961, 81480, 55754, 65706, 81338, 53022, 80820, 64576, 68430, 67573, 88514, 73981, 70599, 57347, 69684, 78569]),
  (2887482, [55766, 84399, 119693, 56692, 78457, 65122, 56839, 73921, 74968, 142255, 59065, 69558, 70480, 63959, 73897, 62969, 53991, 75811, 83002, 81898, 71182, 73532, 48951, 30560, 85414, 53572, 76228, 76682, 64586, 50278, 65215, 36161, 92266, 99617, 41627, 83971, 80803, 75314, 112572, 66209]),
  (2871751, [94020, 80941, 73448, 61075, 24748, 106121, 33238, 79594, 54979, 42716, 109126, 51564, 66649, 59535, 94082, 98938, 41549, 39130, 67069, 75987, 54884, 74214, 85302, 89772, 64443, 64286, 49032, 54396, 47297, 99558, 79738, 68952, 95802, 67726, 65723, 105461, 87609, 91655, 86552, 84840]),
  (3014013, [79157, 88226, 48809, 119842, 64173, 84371, 99025, 49713, 53532, 91934, 93011, 85851, 77142, 80853, 71600, 55823, 53893, 24147, 85453, 90049, 75701, 51636, 50692, 66198, 87755, 56589, 108742, 68308, 108756, 58331, 74169, 121711, 90233, 74625, 88528, 63525, 90364, 34311, 79523, 67712]),
  (3147882, [87858, 67348, 47059, 47778, 90706, 53105, 95690, 90449, 86611, 67445, 93466, 63715, 83935, 117560, 113713, 46371, 71858, 87302, 56314, 122716, 94804, 95134, 60042, 82937, 85424, 61263, 122361, 104744, 50264, 85074, 70707, 59986, 73700, 42400, 81005, 107775, 56570, 80906, 81314, 60473]),
  (2875144, [53763, 43825, 72641, 81369, 98522, 104442, 52187, 62428, 89060, 65618, 78070, 81277, 102952, 92991, 43498, 99947, 78511, 77591, 84519, 52662, 81196, 68001, 86517, 72165, 42698, 102227, 109732, 85897, 53096, 59808, 53073, 78361, 98039, 22999, 29725, 54015, 66488, 72747, 49926, 72561]),
  (2903029, [81466, 46460, 70207, 49203, 49105, 55086, 74774, 98618, 85170, 67522, 64678, 109102, 56059, 25546, 85482, 55753, 114781, 56247, 83802, 65595, 65399, 52941, 76502, 70702, 87274, 88759, 72645, 85256, 79136, 54752, 60010, 84354, 112913, 98827, 95926, 87559, 38844, 97068, 33471, 66035]),
  (3011668, [36032, 110136, 32544, 78036, 70031, 98684, 51965, 64474, 57456, 87736, 78644, 79327, 41621, 87671, 74182, 77392, 113691, 92246, 81629, 80589, 70319, 97354, 65777, 82741, 102981, 59996, 64406, 109801, 49904, 109005, 59519, 94426, 47144, 99407, 62221, 19796, 60009, 98741, 78494, 85541]),
  (2874433, [72443, 56500, 34704, 98395, 88035, 23437, 83955, 64206, 73667, 61914, 32220, 88214, 77821, 86188, 57337, 102420, 58924, 52741, 96149, 70844, 80958, 86680, 85642, 82862, 89648, 66025, 56369, 31819, 56449, 59466, 118133, 44336, 67735, 66829, 98754, 53937, 73939, 112958, 97093, 64687]),
  (2901362, [66504, 60547, 37794, 90104, 91547, 34760, 86867, 66431, 81522, 61965, 25096, 71829, 90383, 83948, 45555, 109946, 62829, 43700, 79430, 81531, 81948, 81845, 89045, 80401, 93903, 59473, 53637, 40788, 64046, 57173, 121267, 51304, 66765, 75091, 104313, 62137, 71469, 115133, 92018, 67318])
]
private def row6 : MatrixRow := [
  (2963039, [60911, 86858, 77304, 81257, 73320, 86170, 78294, 95638, 77987, 67787, 71000, 82855, 74258, 66551, 82707, 76072, 72907, 85597, 82093, 78852, 78756, 87604, 64767, 88137, 64247, 68475, 52431, 59348, 78250, 60119, 72121, 70474, 68090, 65911, 82336, 80178, 72840, 50004, 67456, 73077]),
  (2966294, [86014, 50239, 66461, 47026, 65134, 59697, 88032, 89783, 91640, 53216, 73968, 103490, 46342, 39912, 97689, 61061, 109756, 64793, 105761, 78181, 54937, 48474, 83919, 65725, 77857, 87520, 75935, 86488, 82971, 55348, 60367, 79652, 115503, 93462, 93993, 73105, 41345, 100145, 44852, 66501]),
  (2923679, [93519, 100350, 65699, 75719, 39719, 90569, 49002, 77791, 69018, 35142, 105290, 61815, 81284, 74738, 100823, 84404, 57266, 34694, 68691, 74506, 42602, 58437, 79671, 71641, 44096, 61324, 49523, 80232, 46947, 97491, 74101, 65825, 88488, 62143, 62851, 103287, 101845, 103583, 96823, 92730]),
  (2993665, [56548, 67980, 53602, 111429, 65186, 62107, 83351, 52384, 49336, 112051, 107811, 90058, 74102, 72471, 68392, 53776, 43038, 48079, 65003, 86398, 67231, 41602, 55149, 87615, 86070, 76298, 94490, 63944, 99882, 62756, 86090, 140889, 92194, 68029, 88367, 75587, 84423, 46089, 83639, 70219]),
  (3179443, [74111, 59781, 43965, 48156, 74576, 76898, 97135, 105932, 74398, 69771, 73011, 71823, 80422, 95933, 98288, 58873, 58703, 87089, 33073, 127889, 102831, 111203, 70982, 72081, 110351, 85448, 122901, 105084, 69162, 87383, 79121, 60349, 73071, 55751, 72826, 116971, 65998, 72233, 70071, 65799]),
  (2952607, [59202, 60163, 73776, 77003, 90047, 95550, 59603, 73646, 89734, 74842, 77737, 97360, 93243, 91992, 36220, 98158, 83255, 74191, 81050, 59008, 88094, 71423, 82811, 80344, 54741, 97454, 95634, 75242, 67364, 63377, 72886, 86414, 96504, 38288, 0, 56615, 82851, 81180, 33862, 81743]),
  (3098004, [106884, 93952, 103941, 83780, 94531, 66678, 107978, 32520, 67438, 71919, 62348, 72455, 88198, 34850, 113097, 87265, 87962, 95456, 56677, 82369, 114454, 65667, 88829, 53768, 69149, 93442, 45208, 75927, 79513, 108777, 99272, 98078, 65761, 56957, 47620, 60208, 45584, 70811, 90446, 58235]),
  (2975406, [32288, 97315, 34247, 78014, 62432, 101744, 49836, 57225, 64425, 76636, 69033, 85264, 49638, 88426, 81484, 72054, 116429, 94439, 85137, 74009, 64428, 91286, 64189, 87160, 99804, 60037, 74597, 107223, 49206, 115028, 59635, 90316, 49508, 102151, 65570, 19343, 59927, 80869, 85837, 79217]),
  (3430098, [94885, 75474, 109110, 77085, 109103, 96733, 61470, 125707, 49896, 79307, 72489, 66104, 119445, 108891, 58541, 48347, 107934, 94105, 82005, 76488, 89588, 77047, 111660, 57061, 63231, 85813, 79582, 48788, 58390, 84345, 86445, 110610, 83419, 120939, 124416, 74960, 114568, 86455, 81897, 77765])
]
private def row7 : MatrixRow := [
  (2951452, [67404, 78149, 80140, 88544, 79176, 92075, 76457, 97960, 88527, 66819, 81581, 77899, 80752, 67111, 72845, 63644, 56774, 84784, 76607, 72774, 73514, 80950, 63788, 72417, 66260, 70957, 58244, 67322, 81155, 60341, 76573, 77473, 52660, 67992, 86276, 68014, 60506, 74746, 69165, 73077]),
  (3020537, [56959, 97586, 107593, 59275, 65555, 48510, 51130, 72930, 101392, 125791, 87034, 71915, 97357, 70064, 70986, 71215, 53974, 89967, 87314, 80569, 83252, 66822, 58298, 33986, 99568, 75858, 73521, 77668, 64026, 47554, 57310, 37918, 93776, 117369, 47943, 82344, 74789, 75661, 111424, 74334]),
  (3250883, [111706, 56841, 102459, 89877, 91158, 66502, 60464, 59656, 98742, 75887, 77320, 77821, 66035, 99539, 68250, 95333, 52915, 81297, 92254, 45014, 74186, 95169, 84321, 98973, 105670, 76812, 45916, 132068, 104881, 103879, 67564, 60158, 87245, 66202, 109641, 76577, 92648, 40956, 61700, 97247]),
  (3204297, [111407, 69476, 105453, 101307, 108217, 52380, 75287, 68649, 98423, 81650, 89118, 78941, 35449, 93796, 52484, 88478, 56308, 85078, 86703, 69362, 47872, 78044, 78512, 89037, 107050, 79584, 48289, 120392, 94553, 109822, 85205, 61105, 86543, 58233, 87899, 76382, 94544, 45933, 51627, 95705]),
  (2991682, [51107, 90498, 120233, 58078, 80802, 40153, 55947, 84956, 73573, 118802, 82350, 58832, 83675, 68393, 89800, 73640, 54047, 73649, 111527, 69598, 79635, 81536, 55345, 40826, 98071, 67905, 81740, 81275, 59855, 44697, 61367, 46082, 86622, 97124, 45479, 67444, 76028, 78271, 117579, 85141]),
  (2845739, [61031, 48223, 73192, 62114, 88050, 97523, 58553, 61107, 97656, 58201, 77720, 92705, 91372, 90341, 21081, 75386, 89511, 75159, 76254, 41656, 103622, 63406, 69965, 77894, 43402, 86275, 103156, 67041, 67067, 70686, 62425, 71686, 101434, 30345, 19734, 62878, 79193, 73618, 63877, 91200]),
  (2984855, [96718, 49533, 58570, 30100, 76561, 60564, 78185, 87252, 85812, 71920, 73699, 106569, 74503, 20348, 77707, 59599, 114228, 59384, 79086, 72747, 61360, 63403, 58874, 68254, 78317, 82807, 74552, 89311, 97715, 71752, 59373, 82764, 110101, 94661, 107528, 75676, 45947, 110128, 46208, 73039]),
  (2790004, [71028, 74414, 79203, 71122, 60282, 52631, 105113, 59718, 49008, 77129, 92796, 45837, 62197, 47269, 60521, 81909, 90321, 83946, 45258, 43259, 71556, 76603, 108161, 93979, 48462, 64807, 110170, 76777, 101443, 52729, 42596, 33569, 10204, 98688, 71500, 87950, 110825, 66021, 54896, 56107])
]
private def row8 : MatrixRow := [
  (3019499, [67406, 80131, 74271, 78572, 76537, 93031, 81478, 99937, 80960, 72508, 78236, 91382, 83158, 64382, 77561, 74221, 56688, 86021, 71302, 69729, 81092, 80348, 63907, 93269, 65961, 71657, 59669, 66539, 88067, 67501, 72665, 65176, 67566, 71376, 83580, 70005, 62161, 66203, 75713, 89533]),
  (3096227, [55053, 104042, 139877, 65023, 80759, 48493, 67856, 93455, 90132, 109364, 84931, 73966, 60427, 72723, 84124, 84648, 62667, 70381, 92175, 76662, 76357, 88515, 54903, 38518, 109967, 68895, 79094, 71952, 79591, 42632, 64864, 51375, 95909, 95503, 36919, 59933, 89790, 79135, 123073, 72544]),
  (3130716, [91891, 55050, 99073, 89611, 100415, 46364, 58409, 65669, 89818, 80704, 81681, 76258, 54686, 87279, 59475, 85660, 70031, 82203, 118161, 62364, 69751, 76994, 80631, 80386, 115859, 71690, 38012, 111043, 89291, 114391, 78103, 65560, 58022, 40817, 102383, 100134, 95641, 38601, 57189, 91416]),
  (3065372, [96349, 62563, 112059, 91797, 100603, 59044, 66202, 48372, 101120, 85400, 60523, 65557, 54120, 108396, 56442, 64219, 46823, 74496, 97757, 64023, 54271, 83911, 83258, 84496, 98389, 77110, 41713, 110028, 86262, 114073, 62940, 65947, 69005, 60537, 98623, 93586, 75832, 52773, 39268, 97485]),
  (3119490, [98268, 67764, 48048, 31905, 99711, 65118, 77781, 96400, 81951, 62747, 80948, 65039, 84012, 111396, 98054, 55944, 80625, 64581, 42110, 107697, 94264, 129865, 60107, 91768, 84340, 63368, 106988, 103698, 78083, 76174, 75545, 73507, 69772, 58329, 68941, 106190, 59490, 64038, 91798, 43126]),
  (3004477, [36106, 39948, 70663, 64905, 117244, 106353, 48566, 55966, 79722, 68547, 89989, 91683, 84423, 98924, 53625, 120925, 83726, 69931, 76309, 66464, 84328, 79510, 101290, 66337, 52343, 96273, 87452, 78288, 77769, 47955, 60657, 98343, 99539, 41610, 32825, 74505, 73881, 79903, 58198, 89452]),
  (3357128, [98875, 80570, 89442, 71224, 89926, 82421, 69173, 131545, 43875, 97780, 57169, 59819, 92236, 101962, 62017, 55883, 95427, 107942, 93258, 76258, 73674, 75811, 110496, 71167, 42107, 86384, 91895, 43828, 69501, 102309, 78583, 109266, 92868, 108248, 105856, 79867, 110639, 75107, 84853, 87867])
]
private def row9 : MatrixRow := [
  (2960998, [76653, 86619, 67074, 76361, 87613, 91276, 83779, 93366, 74639, 74612, 73491, 69615, 70354, 58901, 74278, 72139, 66168, 81334, 91741, 74416, 76064, 72617, 76444, 74542, 72247, 61239, 61327, 70234, 80845, 58008, 74350, 74956, 52330, 56358, 83174, 75602, 58857, 69288, 79603, 88484]),
  (2930553, [49222, 112206, 128711, 56234, 81412, 43832, 64301, 68886, 84326, 116337, 58016, 58128, 85752, 73717, 72829, 73101, 35403, 54396, 99801, 86395, 83773, 75862, 52410, 44576, 87813, 76963, 72469, 93256, 47283, 46044, 48560, 62741, 69423, 112733, 57236, 71384, 80813, 83915, 99675, 60619]),
  (3109209, [111507, 65639, 90075, 92489, 95034, 57973, 51115, 51438, 102754, 93617, 67658, 78721, 38867, 87465, 47010, 78162, 46373, 84521, 79444, 61276, 67249, 81658, 87455, 72323, 86270, 96138, 53857, 126167, 87690, 113710, 74578, 57111, 81690, 65029, 113899, 91290, 78693, 41124, 58679, 93461]),
  (3049747, [60319, 53144, 48620, 105224, 74204, 77239, 90492, 43830, 50102, 107910, 115485, 85428, 71434, 78633, 76324, 59873, 62102, 23156, 74229, 100963, 75033, 58559, 51035, 78191, 87379, 71907, 82533, 57281, 110736, 63009, 84342, 133652, 89026, 82364, 86301, 69559, 97426, 38398, 84257, 90048]),
  (3183201, [72767, 70998, 36143, 46008, 88826, 54093, 99182, 112028, 89765, 67761, 82669, 48425, 77118, 121521, 99249, 61019, 66908, 76865, 62649, 121016, 107453, 106055, 64327, 72159, 99766, 83067, 108765, 86826, 85446, 93500, 85275, 71023, 64567, 66958, 54742, 114646, 68221, 70477, 57997, 66921]),
  (2907447, [68552, 44732, 38248, 107389, 49826, 41894, 89008, 71269, 77028, 80650, 23801, 79868, 83710, 90501, 45378, 122927, 76955, 56170, 84510, 69466, 70115, 92299, 72862, 85819, 86664, 70086, 71679, 30508, 61320, 58779, 126139, 36283, 75355, 78578, 102412, 65353, 63975, 103357, 95614, 58368])
]
private def row10 : MatrixRow := [
  (3007743, [71711, 82890, 72495, 94331, 81486, 82792, 75601, 84549, 83597, 70526, 82426, 88261, 78044, 69756, 80414, 55066, 56720, 95186, 76673, 76791, 82956, 76281, 78187, 81789, 61660, 67334, 59895, 67502, 73809, 60772, 69912, 70254, 67125, 72407, 85152, 75305, 53679, 74386, 79960, 90063]),
  (3069905, [51118, 99681, 115002, 47501, 67260, 61919, 54028, 76688, 93646, 121791, 75975, 84725, 90888, 63969, 88473, 96045, 40912, 69140, 89072, 79397, 87608, 81602, 41368, 54067, 89417, 88794, 76794, 88208, 71708, 55116, 52998, 38759, 97537, 107509, 57325, 66730, 83710, 74086, 124415, 64924]),
  (2865726, [95088, 89804, 51631, 78615, 48728, 89815, 40544, 84447, 74837, 46686, 96841, 46189, 98936, 59080, 92162, 87065, 62103, 21989, 53846, 71247, 45335, 64039, 85979, 58320, 62167, 65051, 35206, 71738, 45400, 95781, 78054, 61342, 83799, 66253, 72714, 97981, 104669, 95673, 88213, 98359]),
  (3029099, [85672, 72238, 61990, 105120, 52952, 82286, 82100, 41768, 59202, 91841, 96982, 89144, 96203, 85127, 75553, 54303, 51690, 41436, 75079, 84050, 67930, 53548, 61352, 66069, 101393, 55575, 106125, 53871, 101043, 55027, 78978, 139234, 81824, 84779, 95980, 68635, 96733, 31291, 75330, 69646]),
  (2989511, [36696, 105233, 37827, 84221, 46647, 106615, 50873, 72136, 72192, 91575, 62789, 60545, 47049, 85185, 79467, 65785, 111026, 106598, 80940, 66104, 60064, 97083, 65072, 85812, 104251, 52296, 62472, 102489, 58182, 107071, 83119, 91568, 64699, 105346, 57608, 17711, 73061, 94309, 56837, 80958])
]
private def row11 : MatrixRow := [
  (2999202, [69035, 87260, 75401, 83429, 88730, 94973, 84336, 97880, 83882, 67146, 88162, 82709, 70317, 57331, 73368, 68087, 62742, 86188, 74186, 67110, 78307, 81146, 62699, 77699, 74948, 66452, 62707, 63772, 83356, 64694, 79369, 70316, 66237, 61025, 85656, 68167, 65000, 69324, 75087, 80969]),
  (3015998, [98234, 50775, 77337, 45429, 68340, 66011, 98091, 93757, 94730, 45199, 57362, 104301, 78639, 40108, 89972, 64596, 116738, 55918, 96135, 75974, 45741, 52901, 58718, 53472, 79835, 82523, 81158, 89494, 90226, 61253, 54259, 84694, 106947, 109458, 102629, 75338, 54004, 101569, 37773, 76360]),
  (2827368, [98385, 93007, 66880, 73275, 42391, 89694, 51652, 76349, 69778, 28913, 110565, 68795, 87791, 72975, 72806, 68685, 51146, 39383, 60333, 70263, 32172, 49896, 74509, 52930, 47590, 68907, 50327, 82118, 50027, 108137, 84861, 64512, 63600, 75229, 54899, 104223, 89831, 108056, 94914, 77564]),
  (3069352, [72040, 83143, 109107, 98423, 66374, 61308, 113829, 40277, 68642, 75120, 52750, 43831, 93406, 42234, 113400, 98899, 102472, 101609, 52709, 78583, 109029, 59701, 83224, 41002, 55044, 81676, 45038, 73566, 96130, 112255, 105293, 96876, 80307, 58541, 53954, 80972, 50021, 64411, 77765, 76391])
]
private def row12 : MatrixRow := [
  (2987462, [62092, 70542, 80231, 89599, 75123, 77155, 75453, 103899, 75433, 67394, 83368, 79952, 74319, 59818, 73278, 67866, 63254, 86153, 73595, 69964, 79381, 92601, 78279, 81369, 60257, 67903, 62878, 73573, 75077, 61995, 88464, 77266, 68865, 77827, 81347, 73408, 55315, 63480, 71452, 88237]),
  (2990417, [51330, 80532, 124956, 67193, 70155, 48640, 45381, 70453, 94301, 115831, 56348, 66694, 85795, 51277, 73741, 72043, 61844, 80585, 81068, 100604, 57557, 91452, 57674, 35331, 91124, 78508, 89533, 72824, 74206, 53699, 67170, 44553, 84078, 110018, 39981, 83740, 92399, 66844, 115191, 85764]),
  (2854764, [58510, 50365, 85658, 81420, 82340, 85836, 43685, 70778, 73735, 68988, 70209, 81951, 94562, 89115, 54258, 102151, 76821, 93513, 88206, 58441, 72525, 64010, 84010, 91675, 65582, 83007, 105311, 72990, 55288, 44258, 52328, 88935, 114693, 5001, 15772, 58347, 82845, 76343, 33374, 77928])
]
private def row13 : MatrixRow := [
  (2950716, [70965, 74927, 79500, 82177, 77058, 92144, 83219, 91848, 90558, 74030, 80201, 71188, 76223, 63080, 59368, 71479, 59888, 82802, 71561, 78666, 78200, 84310, 71046, 74482, 61365, 68567, 65334, 67475, 74668, 67249, 73546, 76032, 55373, 73934, 88228, 70635, 47079, 62149, 75092, 85070]),
  (3073784, [96859, 60127, 46069, 68093, 62334, 89353, 88342, 99421, 61377, 70100, 58831, 69176, 71427, 118080, 105315, 47916, 63039, 91767, 37417, 139467, 103788, 98112, 54066, 68488, 109726, 105355, 98241, 98298, 59804, 52911, 70869, 45521, 70901, 47394, 62798, 105955, 72720, 73904, 57848, 72575])
]
private def row14 : MatrixRow := [
  (3116226, [87311, 99744, 77665, 76423, 87776, 91919, 93925, 67454, 81415, 73600, 94818, 92006, 64909, 82040, 72945, 81941, 74723, 86395, 69833, 75170, 67042, 73589, 68253, 85299, 69130, 76638, 78873, 59948, 75346, 71387, 71533, 75532, 74353, 68313, 83306, 74956, 57491, 92257, 82859, 78109])
]
private def certificate : List MatrixRow :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14]

private theorem certificateShape : freeMeta points shifts 65536 40 certificate = true := by decide
private theorem certificateSlice0 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75353 (40 * (75353 * 75353)) certificate 0 2 = true := by decide +kernel
private theorem certificateSlice1 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75353 (40 * (75353 * 75353)) certificate 2 3 = true := by decide +kernel
private theorem certificateSlice2 :
    s105Hoist shifts wK bK hits (65536 * 65536) 75353 (40 * (75353 * 75353)) certificate 5 10 = true := by decide +kernel

private theorem maskSpec (i : Fin 25) :
    (0x011ffe6 : Nat).testBit i.val = true ↔ i.val ∈ points :=
  (by decide : ∀ i : Fin 25, (0x011ffe6 : Nat).testBit i.val = true ↔ i.val ∈ points) i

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
    (hmask : ∀ x : F2, !(0x011ffe6 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hvalid : ∀ p ∈ points, p < 25 := by decide
  have hsupport : ∀ x : F2, x ∉ setOfPts points → ψ x = 0 := by
    intro x hx
    have hbit : (0x011ffe6 : Nat).testBit (natOfF2 x) = false := by
      cases h : (0x011ffe6 : Nat).testBit (natOfF2 x) with
      | false => rfl
      | true =>
        exact (hx ((mem_setOfPts_iff points hvalid x).2
          ((maskSpec ⟨natOfF2 x, natOfF2_lt x⟩).1 h))).elim
    apply hmask x
    change (!decide ((0x011ffe6 : Nat).testBit (natOfF2 x) = true)) = true
    simp [hbit]
  refine sos105_sound_free points shifts wK bK hits 65536 75353 40 certificate certificateShape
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

end Mask11FFE6

end PuritySupport15

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro ψ hψ ⟨m, hm, hmask⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact PuritySupport15.Mask11FFE5.bound ψ hψ hmask
  · exact PuritySupport15.Mask11FFE6.bound ψ hψ hmask
