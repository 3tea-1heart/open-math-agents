import OMAReductions.R_nonchalant_words_three_letters_R2
import Mathlib

namespace NonchalantH1
open OMA.S_nonchalant_words_three_letters

private def target : List (Fin 3) :=
  [0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1]

private def pack : List (Fin 3) → Nat
  | [] => 0
  | c :: cs => c.val * 4 ^ cs.length + pack cs

private def ins (r s c : Nat) : Nat :=
  let b := 4 ^ s
  ((r / b) * 4 + c) * b + r % b

private def insWord (w : List (Fin 3)) (s : Nat) (c : Fin 3) : List (Fin 3) :=
  w.take (w.length - s) ++ c :: w.drop (w.length - s)

private def checkLoop (u q : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if (u - u / q) % q == 0 then false
    else checkLoop u (4 * q) k

private def checkEnds (r n s : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    let e := n + 1 - d
    let pmin := (s - d + 2) / 2
    let pmax := e / 2
    if checkLoop (r / 4 ^ d) (4 ^ pmin) (pmax + 1 - pmin) then
      checkEnds r n s d
    else false

private def checkFails (r n idx : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (d, p) :: rest =>
    let r' := ins r (idx / 3) (idx % 3)
    let q := 4 ^ p
    let u := r' / 4 ^ d
    if 0 < p && d + 2 * p ≤ n + 1 && (u - u / q) % q == 0 then
      checkFails r n (idx + 1) rest
    else false

private def replay (r n : Nat) : List (Nat × Nat × List (Nat × Nat)) → Bool
  | [] => n == 768 && (r / 4 ^ 7) % 4 ^ 44 == pack target
  | (s, c, fails) :: rest =>
    if s ≤ n && c < 3 && fails.length == 3 * s + c && checkFails r n 0 fails then
      let r' := ins r s c
      if checkEnds r' n s (s + 1) then
        replay r' (n + 1) rest
      else false
    else false

private lemma pack_append (u v : List (Fin 3)) :
    pack (u ++ v) = pack u * 4 ^ v.length + pack v := by
  induction u with
  | nil => simp [pack]
  | cons a u ih =>
    simp only [List.cons_append, pack, List.length_append, ih, Nat.pow_add]
    ring

private lemma pack_lt (u : List (Fin 3)) : pack u < 4 ^ u.length := by
  induction u with
  | nil => simp [pack]
  | cons a u ih =>
    simp only [pack, List.length_cons, Nat.pow_succ]
    have ha : a.val ≤ 2 := Nat.le_of_lt_succ a.isLt
    have hmul : a.val * 4 ^ u.length ≤ 2 * 4 ^ u.length := Nat.mul_le_mul_right _ ha
    omega

private lemma pack_inj : ∀ {u v : List (Fin 3)}, u.length = v.length → pack u = pack v → u = v
  | [], [], _, _ => rfl
  | a :: u, b :: v, hlen, hpack => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [pack, hlen] at hpack
    have hu := pack_lt u
    have hv := pack_lt v
    rw [hlen] at hu
    have hab : a.val = b.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 : (a.val + 1) * 4 ^ v.length ≤ b.val * 4 ^ v.length :=
          Nat.mul_le_mul_right _ h
        linarith
      · have h1 : (b.val + 1) * 4 ^ v.length ≤ a.val * 4 ^ v.length :=
          Nat.mul_le_mul_right _ h
        linarith
    have hpuv : pack u = pack v := by
      rw [hab] at hpack
      omega
    exact congrArg₂ List.cons (Fin.ext hab) (pack_inj hlen hpuv)

private lemma pack_append_div (u v : List (Fin 3)) :
    pack (u ++ v) / 4 ^ v.length = pack u := by
  rw [pack_append, Nat.mul_comm (pack u), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (pack_lt v), Nat.add_zero]

private lemma pack_append_mod (u v : List (Fin 3)) :
    pack (u ++ v) % 4 ^ v.length = pack v := by
  rw [pack_append, Nat.mul_comm (pack u), Nat.mul_add_mod, Nat.mod_eq_of_lt (pack_lt v)]

private lemma pack_slice (w : List (Fin 3)) (a p d : Nat) (h : a + p + d = w.length) :
    (pack w / 4 ^ d) % 4 ^ p = pack ((w.drop a).take p) := by
  have h1 : w = (w.take a ++ (w.drop a).take p) ++ w.drop (a + p) := by
    have htake : w.take (a + p) = w.take a ++ (w.drop a).take p := by
      conv_lhs => rw [← List.take_append_drop a w]
      rw [List.take_append, List.length_take_of_le (by omega),
        List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
    rw [← htake, List.take_append_drop]
  have hd : (w.drop (a + p)).length = d := by simp; omega
  have hp : ((w.drop a).take p).length = p := by simp; omega
  have hdiv : pack w / 4 ^ d = pack (w.take a ++ (w.drop a).take p) := by
    calc pack w / 4 ^ d
        = pack ((w.take a ++ (w.drop a).take p) ++ w.drop (a + p)) / 4 ^ (w.drop (a + p)).length := by
            rw [← h1, hd]
      _ = pack (w.take a ++ (w.drop a).take p) := pack_append_div _ _
  calc (pack w / 4 ^ d) % 4 ^ p
      = pack (w.take a ++ (w.drop a).take p) % 4 ^ ((w.drop a).take p).length := by
          rw [hdiv, hp]
    _ = pack ((w.drop a).take p) := pack_append_mod _ _

private lemma pack_insert (w : List (Fin 3)) (s : Nat) (hs : s ≤ w.length) (c : Fin 3) :
    pack (insWord w s c) = ins (pack w) s c.val := by
  have hlen : (w.drop (w.length - s)).length = s := by simp; omega
  have hdiv : pack w / 4 ^ s = pack (w.take (w.length - s)) := by
    calc pack w / 4 ^ s
        = pack (w.take (w.length - s) ++ w.drop (w.length - s)) / 4 ^ (w.drop (w.length - s)).length := by
            rw [List.take_append_drop, hlen]
      _ = pack (w.take (w.length - s)) := pack_append_div _ _
  have hmod : pack w % 4 ^ s = pack (w.drop (w.length - s)) := by
    calc pack w % 4 ^ s
        = pack (w.take (w.length - s) ++ w.drop (w.length - s)) % 4 ^ (w.drop (w.length - s)).length := by
            rw [List.take_append_drop, hlen]
      _ = pack (w.drop (w.length - s)) := pack_append_mod _ _
  simp only [insWord, ins, hdiv, hmod]
  rw [pack_append]
  simp only [pack, List.length_cons, hlen, Nat.pow_succ]
  ring

private lemma mod_sub_div_eq_zero_iff (u q : Nat) (hq : 0 < q) :
    (u - u / q) % q = 0 ↔ (u / q) % q = u % q := by
  have hle : u / q ≤ u := Nat.div_le_self u q
  have hsum : u - u / q + u / q = u := Nat.sub_add_cancel hle
  constructor
  · intro h
    conv_rhs => rw [← hsum]
    rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]
  · intro h
    have hlt1 : (u - u / q) % q < q := Nat.mod_lt _ hq
    have hlt2 : (u / q) % q < q := Nat.mod_lt _ hq
    have hmod : ((u - u / q) % q + (u / q) % q) % q = (u / q) % q := by
      rw [← Nat.add_mod, hsum, h]
    by_cases hsumlt : (u - u / q) % q + (u / q) % q < q
    · rw [Nat.mod_eq_of_lt hsumlt] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega

private lemma block_eq_iff_pack (w : List (Fin 3)) (a p d : Nat) (h : a + 2 * p + d = w.length) :
    (w.drop a).take p = (w.drop (a + p)).take p ↔
      ((pack w / 4 ^ d) - (pack w / 4 ^ d) / 4 ^ p) % 4 ^ p = 0 := by
  have hq : 0 < 4 ^ p := by positivity
  rw [mod_sub_div_eq_zero_iff _ _ hq]
  have hr : (pack w / 4 ^ d) % 4 ^ p = pack ((w.drop (a + p)).take p) :=
    pack_slice w (a + p) p d (by omega)
  have hl : (pack w / 4 ^ d) / 4 ^ p % 4 ^ p = pack ((w.drop a).take p) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact pack_slice w a p (d + p) (by omega)
  rw [hl, hr]
  constructor
  · intro heq; rw [heq]
  · intro hpack
    exact pack_inj (by simp; omega) hpack

private lemma squareFree_iff (w : List (Fin 3)) :
    squareFree w = true ↔
      ∀ a p : Nat, 0 < p → a + 2 * p ≤ w.length →
        (w.drop a).take p ≠ (w.drop (a + p)).take p := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · intro h a p hp he
    have h1 := h (w.drop a) (List.drop_suffix a w) (p - 1) (by simp; omega)
    rw [show p - 1 + 1 = p by omega, List.drop_drop] at h1
    exact h1
  · intro h s hs i hi
    have hlen := hs.length_le
    rw [List.suffix_iff_eq_drop.mp hs, List.drop_drop]
    exact h (w.length - s.length) (i + 1) (by omega) (by omega)

private lemma not_squareFree_of_pack (w : List (Fin 3)) (d p : Nat)
    (hp : 0 < p) (hd : d + 2 * p ≤ w.length)
    (hmod : ((pack w / 4 ^ d) - (pack w / 4 ^ d) / 4 ^ p) % 4 ^ p = 0) :
    squareFree w = false := by
  by_contra h
  have ht : squareFree w = true := Bool.eq_true_of_not_eq_false h
  have heq := (block_eq_iff_pack w (w.length - d - 2 * p) p d (by omega)).mpr hmod
  exact (squareFree_iff w).mp ht (w.length - d - 2 * p) p hp (by omega) heq

private lemma checkLoop_sound (u p0 k : Nat)
    (h : checkLoop u (4 ^ p0) k = true) :
    ∀ p, p0 ≤ p → p < p0 + k → (u - u / 4 ^ p) % 4 ^ p ≠ 0 := by
  induction k generalizing p0 with
  | zero => intro p hp1 hp2; omega
  | succ k ih =>
    rw [checkLoop] at h
    by_cases hzero : (u - u / 4 ^ p0) % 4 ^ p0 = 0
    · simp [hzero] at h
    · simp [hzero] at h
      intro p hp1 hp2
      by_cases hpeq : p = p0
      · subst hpeq; exact hzero
      · have hnext : 4 * 4 ^ p0 = 4 ^ (p0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hnext] at h
        exact ih (p0 + 1) h p (by omega) (by omega)

private lemma checkEnds_sound (r n s m : Nat)
    (h : checkEnds r n s m = true) :
    ∀ d, d < m → ∀ p, (s - d + 2) / 2 ≤ p → p ≤ (n + 1 - d) / 2 →
      ((r / 4 ^ d) - (r / 4 ^ d) / 4 ^ p) % 4 ^ p ≠ 0 := by
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    rw [checkEnds] at h
    split at h
    · rename_i hloop
      intro d hd p hp1 hp2
      by_cases hdm : d = m
      · subst hdm
        exact checkLoop_sound (r / 4 ^ d) ((s - d + 2) / 2) ((n + 1 - d) / 2 + 1 - (s - d + 2) / 2)
          hloop p hp1 (by omega)
      · exact ih h d (by omega) p hp1 hp2
    · simp at h

private lemma insWord_drop_take_left (w : List (Fin 3)) (i x p : Nat) (c : Fin 3)
    (hi : i ≤ w.length) (hxp : x + p ≤ i) :
    ((w.take i ++ c :: w.drop i).drop x).take p = (w.drop x).take p := by
  have h1 : (w.take i).length = i := List.length_take_of_le hi
  rw [List.drop_append, show x - (w.take i).length = 0 by omega, List.drop_zero]
  rw [List.take_append, List.length_drop, h1, show p - (i - x) = 0 by omega,
    List.take_zero, List.append_nil, List.drop_take, List.take_take,
    Nat.min_eq_left (by omega)]

private lemma insWord_drop_right (w : List (Fin 3)) (i x : Nat) (c : Fin 3)
    (hi : i ≤ w.length) (hix : i < x) :
    (w.take i ++ c :: w.drop i).drop x = w.drop (x - 1) := by
  have h1 : (w.take i).length = i := List.length_take_of_le hi
  rw [List.drop_append, h1, List.drop_eq_nil_of_le (by omega), List.nil_append]
  obtain ⟨k, hk⟩ : ∃ k, x - i = k + 1 := ⟨x - i - 1, by omega⟩
  rw [hk, List.drop_succ_cons, List.drop_drop]
  congr 1; omega

private lemma squareFree_insert_of_checkEnds (w : List (Fin 3)) (s : Nat) (c : Fin 3)
    (hsq : squareFree w = true) (hs : s ≤ w.length)
    (hends : checkEnds (ins (pack w) s c.val) w.length s (s + 1) = true) :
    squareFree (insWord w s c) = true := by
  rw [squareFree_iff]
  intro a p hp hlen
  have hwl : (insWord w s c).length = w.length + 1 := by simp [insWord]; omega
  set i := w.length - s
  by_cases hleft : a + 2 * p ≤ i
  · simp only [insWord]
    rw [insWord_drop_take_left w i a p c (by omega) (by omega),
      insWord_drop_take_left w i (a + p) p c (by omega) (by omega)]
    exact (squareFree_iff w).mp hsq a p hp (by omega)
  · by_cases hright : i < a
    · simp only [insWord]
      rw [insWord_drop_right w i a c (by omega) hright,
        insWord_drop_right w i (a + p) c (by omega) (by omega),
        show a + p - 1 = a - 1 + p by omega]
      exact (squareFree_iff w).mp hsq (a - 1) p hp (by omega)
    · have hcov1 : a ≤ i := by omega
      have hcov2 : i < a + 2 * p := by omega
      set d := w.length + 1 - (a + 2 * p)
      have hdlt : d < s + 1 := by omega
      have hp1 : (s - d + 2) / 2 ≤ p := by omega
      have hp2 : p ≤ (w.length + 1 - d) / 2 := by omega
      have hne := checkEnds_sound (ins (pack w) s c.val) w.length s (s + 1) hends d hdlt p hp1 hp2
      rw [← pack_insert w s hs c] at hne
      intro heq
      exact hne ((block_eq_iff_pack (insWord w s c) a p d (by omega)).mp heq)

private lemma checkFails_sound (w : List (Fin 3)) (idx : Nat) (fails : List (Nat × Nat))
    (h : checkFails (pack w) w.length idx fails = true) :
    ∀ k, idx ≤ k → k < idx + fails.length →
      k / 3 ≤ w.length →
      squareFree (insWord w (k / 3) ⟨k % 3, Nat.mod_lt _ (by omega)⟩) = false := by
  induction fails generalizing idx with
  | nil => intro k hk1 hk2; simp at hk2; omega
  | cons hd rest ih =>
    rcases hd with ⟨d, p⟩
    rw [checkFails] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hp, hdp⟩, hmod⟩
      intro k hk1 hk2 hkdiv
      by_cases hkeq : k = idx
      · subst hkeq
        let c : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by omega)⟩
        have hlen : (insWord w (k / 3) c).length = w.length + 1 := by simp [insWord]; omega
        rw [← pack_insert w (k / 3) hkdiv c] at hmod
        exact not_squareFree_of_pack (insWord w (k / 3) c) d p hp (by omega) hmod
      · exact ih (idx + 1) h k (by omega) (by simp at hk2; omega) hkdiv
    · simp at h

private lemma step_eq_some (w : List (Fin 3)) (s : Nat) (c : Fin 3)
    (hs : s ≤ w.length)
    (hprev : ∀ fs < s, ∀ fc : Fin 3, squareFree (insWord w fs fc) = false)
    (hcur : ∀ fc : Fin 3, fc.val < c.val → squareFree (insWord w s fc) = false)
    (hok : squareFree (insWord w s c) = true) :
    step w = some (insWord w s c) := by
  unfold step
  let f : Nat → Option (List (Fin 3)) := fun suffixLength =>
    ((List.finRange 3).map fun a => insWord w suffixLength a).find? squareFree
  change (List.range (w.length + 1)).findSome? f = some (insWord w s c)
  have hfin : List.finRange 3 = [0, 1, 2] := by decide
  have hnone : ∀ fs < s, f fs = none := by
    intro fs hfs
    simp only [f, hfin, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil,
      hprev fs hfs 0, hprev fs hfs 1, hprev fs hfs 2]
  have hsome : f s = some (insWord w s c) := by
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    rcases hc with rfl | rfl | rfl
    · simp only [f, hfin, List.map_cons, List.map_nil, List.find?_cons, hok]
    · simp only [f, hfin, List.map_cons, List.map_nil, List.find?_cons,
        hcur 0 (by decide), hok]
    · simp only [f, hfin, List.map_cons, List.map_nil, List.find?_cons,
        hcur 0 (by decide), hcur 1 (by decide), hok]
  have hrange : List.range (w.length + 1) =
      List.range s ++ (s :: (List.range (w.length - s)).map (· + (s + 1))) := by
    rw [show w.length + 1 = (s + 1) + (w.length - s) by omega,
      List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
    congr 1; congr 1
    exact List.map_congr_left fun x _ => Nat.add_comm _ _
  rw [hrange, List.findSome?_append]
  have hleft : (List.range s).findSome? f = none :=
    List.findSome?_eq_none_iff.mpr fun x hx => hnone x (List.mem_range.mp hx)
  simp [hleft, hsome]

private lemma replay_sound (steps : List (Nat × Nat × List (Nat × Nat))) :
    ∀ (n : Nat) (w : List (Fin 3)),
      word n = some w →
      w.length = n →
      squareFree w = true →
      replay (pack w) n steps = true →
      ∃ w', word (n + steps.length) = some w' ∧
        n + steps.length = 768 ∧
        ∀ t < 44, w'[717 + t]? = target[t]? := by
  induction steps with
  | nil =>
    intro n w hw hlen _ hrep
    simp only [replay, Bool.and_eq_true, beq_iff_eq] at hrep
    rcases hrep with ⟨hn, hpack⟩
    refine ⟨w, hw, by omega, ?_⟩
    have hslice : (pack w / 4 ^ 7) % 4 ^ 44 = pack ((w.drop 717).take 44) :=
      pack_slice w 717 44 7 (by omega)
    rw [hslice] at hpack
    have heq : (w.drop 717).take 44 = target :=
      pack_inj (by simp [target]; omega) hpack
    intro t ht
    have hget : ((w.drop 717).take 44)[t]? = w[717 + t]? := by
      rw [List.getElem?_take_of_lt ht, List.getElem?_drop]
    rw [← hget, heq]
  | cons entry rest ih =>
    rcases entry with ⟨s, c, fails⟩
    intro n w hw hlen hsq hrep
    rw [replay] at hrep
    dsimp only at hrep
    split at hrep
    · rename_i hcond
      split at hrep
      · rename_i hends
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hs, hc⟩, hflen⟩, hfails⟩
        let cf : Fin 3 := ⟨c, hc⟩
        let w' := insWord w s cf
        have hs' : s ≤ w.length := by omega
        have hw'len : w'.length = n + 1 := by simp [w', insWord]; omega
        have hw'pack : pack w' = ins (pack w) s c := pack_insert w s hs' cf
        have hsq' : squareFree w' = true := by
          rw [← hlen] at hends
          exact squareFree_insert_of_checkEnds w s cf hsq hs' hends
        have hfsound := checkFails_sound w 0 fails (by rw [hlen]; exact hfails)
        have hprev : ∀ fs < s, ∀ fc : Fin 3, squareFree (insWord w fs fc) = false := by
          intro fs hfs fc
          have h1 := hfsound (3 * fs + fc.val) (by omega) (by omega) (by omega)
          have harg : insWord w fs fc =
              insWord w ((3 * fs + fc.val) / 3) ⟨(3 * fs + fc.val) % 3, Nat.mod_lt _ (by omega)⟩ := by
            congr 1
            · omega
            · exact Fin.ext (by dsimp only; have := fc.isLt; omega)
          rw [harg]
          exact h1
        have hcur : ∀ fc : Fin 3, fc.val < cf.val → squareFree (insWord w s fc) = false := by
          intro fc hfc
          change fc.val < c at hfc
          have h1 := hfsound (3 * s + fc.val) (by omega) (by omega) (by omega)
          have harg : insWord w s fc =
              insWord w ((3 * s + fc.val) / 3) ⟨(3 * s + fc.val) % 3, Nat.mod_lt _ (by omega)⟩ := by
            congr 1
            · have := fc.isLt; omega
            · exact Fin.ext (by dsimp only; have := fc.isLt; omega)
          rw [harg]
          exact h1
        have hstep : step w = some w' := step_eq_some w s cf hs' hprev hcur hsq'
        have hword' : word (n + 1) = some w' := by
          rw [word, hw, Option.bind_some, hstep]
        rw [← hw'pack] at hrep
        obtain ⟨wf, hwf, h768, hmatch⟩ := ih (n + 1) w' hword' hw'len hsq' hrep
        refine ⟨wf, ?_, ?_, hmatch⟩
        · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hwf
        · simp only [List.length_cons]; omega
      · simp at hrep
    · simp at hrep

private def trace : List (Nat × Nat × List (Nat × Nat)) := [
  (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (1,2,[(0,1),(0,2),(0,4),(0,1),(1,1)]),
  (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,13),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]),
  (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (1,1,[(0,1),(0,11),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (1,2,[(0,8),(0,1),(0,3),(1,1),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,11),(0,2),(0,1)]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (1,2,[(0,8),(0,1),(0,3),(1,1),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (15,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1),(2,71),(3,2),(2,1),(3,1),(4,1),(3,3),(3,1),(4,1),(1,3),(5,1),(6,2),(6,1),(5,1),(7,1),(6,1),(7,3),(7,1),(8,1),(4,3),(8,11),(8,1),(9,1),(10,1),(10,2),(9,1),(10,1),(11,1),(11,3),(12,1),(11,1),(8,3),(12,1),(13,4),(13,1),(14,2),(14,1),(13,1),(15,1),(14,1)]),
  (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,11),(0,2),(0,1)]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (1,2,[(0,8),(0,1),(0,3),(1,1),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]),
  (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (4,1,[(0,71),(0,1),(0,2),(1,13),(0,1),(1,1),(2,4),(2,1),(1,1),(3,1),(2,1),(3,2),(3,1)]), (0,0,[]),
  (0,2,[(0,1),(0,4)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,1,[(0,4)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (2,1,[(0,4),(0,1),(0,13),(1,1),(0,1),(1,2),(1,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,8)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,11),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (1,2,[(0,8),(0,1),(0,3),(1,1),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]),
  (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]),
  (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,71),(0,2),(0,1)]), (0,1,[(0,1)]),
  (0,2,[(0,2),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,8)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,60)]),
  (4,1,[(0,11),(0,1),(0,2),(1,60),(0,1),(1,1),(2,4),(2,1),(1,1),(3,1),(2,1),(3,2),(3,1)]), (0,0,[]), (0,2,[(0,1),(0,4)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,1,[(0,4)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (2,1,[(0,4),(0,1),(0,13),(1,1),(0,1),(1,2),(1,1)]), (0,2,[(0,2),(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,8)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,11),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (1,2,[(0,8),(0,1),(0,3),(1,1),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (1,1,[(0,1),(0,3),(0,11),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]),
  (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]),
  (1,1,[(0,1),(0,71),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,8)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]),
  (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,210),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (2,1,[(0,4),(0,1),(0,13),(1,1),(0,1),(1,2),(1,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,8)]), (0,1,[(0,2)]), (0,0,[]),
  (0,1,[(0,1)]), (2,2,[(0,2),(0,1),(0,6),(1,1),(0,1),(0,3),(1,1),(2,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]),
  (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]), (0,1,[(0,2)]), (0,2,[(0,13),(0,1)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,57),(0,1)]), (0,1,[(0,3)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,0,[]), (0,2,[(0,1),(0,3)]),
  (0,1,[(0,2)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]), (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]),
  (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,4),(0,1)]), (0,1,[(0,13)]), (0,0,[]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[]),
  (0,1,[(0,1)]), (0,0,[]), (0,2,[(0,1),(0,2)]), (0,0,[]), (1,1,[(0,1),(0,11),(0,2),(0,1)]), (0,1,[(0,1)]), (0,2,[(0,2),(0,1)]), (0,0,[])
]

private theorem trace_ok : replay (pack []) 0 trace = true := by
  decide +kernel

end NonchalantH1

theorem OMA.solution : OMA.R_nonchalant_words_three_letters_R2.H1 := by
  obtain ⟨w, hw, h768, hmatch⟩ :=
    NonchalantH1.replay_sound NonchalantH1.trace 0 [] rfl rfl (by decide) NonchalantH1.trace_ok
  rw [h768] at hw
  exact ⟨w, hw, hmatch⟩
