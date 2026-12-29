import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Proof oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
-- Every surviving (m, r) pair with 300 < m ≤ 600 fails to be a 5th power modulo at least
-- one of {11, 31, 41, 61, 71, 101, 131}, using the division-free identity
--   concat((range' 1 m).rotate r) + pref r * (plen m - 1) = pref m * plen r.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1

open OMA.S_oeis_a352991

private def dlen (k : ℕ) : ℕ :=
  if k < 10 then 1 else if k < 100 then 2 else 3

private lemma digits_len_eq {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 600) :
    (Nat.digits 10 k).length = dlen k := by
  unfold dlen
  have h10 : 1 < 10 := by decide
  have hk0 : k ≠ 0 := by omega
  by_cases h1 : k < 10
  · rw [if_pos h1, Nat.length_digits 10 k h10 hk0]
    have hlog : Nat.log 10 k = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    omega
  · rw [if_neg h1]
    by_cases h2 : k < 100
    · rw [if_pos h2, Nat.length_digits 10 k h10 hk0]
      have hlog : Nat.log 10 k = 1 :=
        (Nat.log_eq_iff (Or.inr ⟨by decide, hk0⟩)).mpr ⟨by omega, by omega⟩
      omega
    · rw [if_neg h2, Nat.length_digits 10 k h10 hk0]
      have hlog : Nat.log 10 k = 2 :=
        (Nat.log_eq_iff (Or.inr ⟨by decide, hk0⟩)).mpr ⟨by omega, by omega⟩
      omega

private def dlenPow (p k : ℕ) : ℕ :=
  if k < 10 then 10 % p else if k < 100 then 100 % p else 1000 % p

private lemma ten_pow_dlen_mod (p k : ℕ) : 10 ^ dlen k % p = dlenPow p k := by
  unfold dlen dlenPow
  split_ifs <;> simp

private def dlenList (l : List ℕ) : ℕ :=
  (l.flatMap (Nat.digits 10)).length

private lemma concat_append (A B : List ℕ) :
    concat (A ++ B) = concat A * 10 ^ dlenList B + concat B := by
  unfold concat dlenList
  rw [List.reverse_append, List.flatMap_append, Nat.ofDigits_append]
  rw [List.length_flatMap, List.length_flatMap, List.map_reverse, List.sum_reverse]
  ring

private lemma dlenList_append (A B : List ℕ) :
    dlenList (A ++ B) = dlenList A + dlenList B := by
  unfold dlenList
  rw [List.flatMap_append, List.length_append]

private lemma concat_singleton (k : ℕ) : concat [k] = k := by
  unfold concat
  simp [Nat.ofDigits_digits]

private lemma dlenList_singleton (k : ℕ) : dlenList [k] = (Nat.digits 10 k).length := by
  unfold dlenList
  simp

private def pref (k : ℕ) : ℕ := concat (List.range' 1 k)
private def plen (k : ℕ) : ℕ := 10 ^ dlenList (List.range' 1 k)

private lemma range'_split {m r : ℕ} (hr : r ≤ m) :
    List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
  have := List.range'_append (s := 1) (m := r) (n := m - r) (step := 1)
  simp only [Nat.one_mul, Nat.add_sub_of_le hr] at this
  exact this.symm

private lemma rotate_range' {m r : ℕ} (hr : r ≤ m) :
    (List.range' 1 m).rotate r = List.range' (1 + r) (m - r) ++ List.range' 1 r := by
  rw [range'_split hr]
  have h := List.rotate_append_length_eq (List.range' 1 r) (List.range' (1 + r) (m - r))
  simpa [List.length_range'] using h

private lemma rot_identity {m r : ℕ} (hr : r ≤ m) :
    concat ((List.range' 1 m).rotate r) + pref r * (plen m - 1) = pref m * plen r := by
  have hsplit := range'_split hr
  have hrot := rotate_range' hr
  set A := List.range' 1 r
  set B := List.range' (1 + r) (m - r)
  have hpm : pref m = concat A * 10 ^ dlenList B + concat B := by
    unfold pref; rw [hsplit, concat_append]
  have hlm : plen m = plen r * 10 ^ dlenList B := by
    unfold plen; rw [hsplit, dlenList_append, pow_add]
  have hcr : concat ((List.range' 1 m).rotate r) = concat B * plen r + concat A := by
    rw [hrot, concat_append]; rfl
  have hpos : 1 ≤ plen m := Nat.one_le_pow _ _ (by decide)
  change concat ((List.range' 1 m).rotate r) + concat A * (plen m - 1) = pref m * plen r
  rw [hcr, hpm, hlm]
  have h1 : 1 ≤ plen r * 10 ^ dlenList B := by rwa [← hlm]
  zify [h1]
  ring

private lemma pref_succ (k : ℕ) :
    pref (k + 1) = pref k * 10 ^ (Nat.digits 10 (k + 1)).length + (k + 1) := by
  unfold pref
  have h : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
    have := List.range'_append (s := 1) (m := k) (n := 1) (step := 1)
    simp only [Nat.one_mul, List.range'_one, Nat.add_comm 1 k] at this
    exact this.symm
  rw [h, concat_append, dlenList_singleton, concat_singleton]

private lemma plen_succ (k : ℕ) :
    plen (k + 1) = plen k * 10 ^ (Nat.digits 10 (k + 1)).length := by
  unfold plen
  have h : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
    have := List.range'_append (s := 1) (m := k) (n := 1) (step := 1)
    simp only [Nat.one_mul, List.range'_one, Nat.add_comm 1 k] at this
    exact this.symm
  rw [h, dlenList_append, dlenList_singleton, pow_add]

-- Compute (pref k % p, plen k % p) for k = 0..n as a reversed list (head is k=n)
private def buildRev (p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1 % p)]
  | k + 1 =>
    match buildRev p k with
    | [] => []
    | (pr, pl) :: rest =>
      let pw := dlenPow p (k + 1)
      ((pr * pw + (k + 1)) % p, (pl * pw) % p) :: (pr, pl) :: rest

private lemma buildRev_len (p n : ℕ) : (buildRev p n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold buildRev
    cases h : buildRev p k with
    | nil => simp [h] at ih
    | cons hd tl => simp [h] at ih; simp [ih]

private lemma buildRev_get (p n k : ℕ) (hkn : k ≤ n) (hn : n ≤ 600) :
    (buildRev p n)[n - k]? = some (pref k % p, plen k % p) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [buildRev, pref, plen, concat, dlenList]
  | succ n ih =>
    unfold buildRev
    have hhead : (buildRev p n)[0]? = some (pref n % p, plen n % p) := by
      have := ih n le_rfl (by omega)
      simpa using this
    cases h : buildRev p n with
    | nil => simp [h] at hhead
    | cons hd tl =>
      rw [h] at hhead
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead
      by_cases heq : k = n + 1
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, hhead, Prod.mk.injEq]
        rw [pref_succ, plen_succ, digits_len_eq (by omega) hn]
        have hpw := ten_pow_dlen_mod p (n + 1)
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← hpw, Nat.mul_mod, Nat.mod_mod]
          simp [Nat.add_mod, Nat.mul_mod]
        · rw [Nat.mul_mod, Nat.mod_mod, ← hpw, Nat.mul_mod, Nat.mod_mod]
          simp [Nat.mul_mod]
      · have hidx : n + 1 - k = (n - k) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ, ← h]
        exact ih k (by omega) (by omega)

private def buildTab (p : ℕ) : Array (ℕ × ℕ) :=
  (buildRev p 600).reverse.toArray

private lemma buildTab_get (p k : ℕ) (hk : k ≤ 600) :
    (buildTab p)[k]? = some (pref k % p, plen k % p) := by
  unfold buildTab
  have hlen := buildRev_len p 600
  rw [List.getElem?_toArray, List.getElem?_reverse (by omega)]
  have hidx : (buildRev p 600).length - 1 - k = 600 - k := by omega
  rw [hidx]
  exact buildRev_get p 600 k hk le_rfl

private def rotModTab (t : Array (ℕ × ℕ)) (p m r : ℕ) : ℕ :=
  let (pm, lm) := t.getD m (0, 0)
  let (pr, lr) := t.getD r (0, 0)
  (pm * lr + p * p - pr * ((lm + p - 1) % p)) % p

private lemma getD_eq_of_get? {α : Type*} (a : Array α) (i : ℕ) (d v : α) (h : a[i]? = some v) :
    a.getD i d = v := by
  unfold Array.getD
  by_cases hi : i < a.size
  · rw [dif_pos hi]
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at h
    exact h
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
    cases h

private lemma rotModTab_eq {p m r : ℕ} (hp : 0 < p) (hm : m ≤ 600) (hr : r ≤ m) :
    rotModTab (buildTab p) p m r = concat ((List.range' 1 m).rotate r) % p := by
  have hm' := buildTab_get p m hm
  have hr' := buildTab_get p r (le_trans hr hm)
  unfold rotModTab
  rw [getD_eq_of_get? _ _ _ _ hm', getD_eq_of_get? _ _ _ _ hr']
  dsimp only
  have hid := rot_identity hr
  have hpl_pos : 1 ≤ plen m := Nat.one_le_pow _ _ (by decide)
  have hle : pref r % p * ((plen m % p + p - 1) % p) ≤ pref m % p * (plen r % p) + p * p := by
    have a : pref r % p < p := Nat.mod_lt _ hp
    have b : (plen m % p + p - 1) % p < p := Nat.mod_lt _ hp
    have hmul : pref r % p * ((plen m % p + p - 1) % p) ≤ p * p :=
      Nat.mul_le_mul a.le b.le
    omega
  have hz :
      ((pref m % p * (plen r % p) + p * p - pref r % p * ((plen m % p + p - 1) % p) : ℕ) : ZMod p) =
        ((concat ((List.range' 1 m).rotate r) : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    simp only [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_mod]
    have hlm : (((plen m % p + p - 1 : ℕ) : ZMod p)) = (plen m : ZMod p) - 1 := by
      have h1 : 1 ≤ plen m % p + p := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [hlm]
    have hidZ : (concat ((List.range' 1 m).rotate r) : ZMod p) + (pref r : ZMod p) * ((plen m : ZMod p) - 1) =
        (pref m : ZMod p) * (plen r : ZMod p) := by
      have := congrArg (Nat.cast (R := ZMod p)) hid
      push_cast [hpl_pos] at this
      exact this
    linear_combination -hidZ
  have hval := congrArg ZMod.val hz
  simpa [ZMod.val_natCast] using hval

private def pow5Set : ℕ → List ℕ
  | 11 => [0, 1, 10]
  | 31 => [0, 1, 5, 6, 25, 26, 30]
  | 41 => [0, 1, 3, 9, 14, 27, 32, 38, 40]
  | 61 => [0, 1, 11, 13, 14, 21, 29, 32, 40, 47, 48, 50, 60]
  | 71 => [0, 1, 20, 23, 26, 30, 32, 34, 37, 39, 41, 45, 48, 51, 70]
  | 101 => [0, 1, 6, 10, 14, 17, 32, 36, 39, 41, 44, 57, 60, 62, 65, 69, 84, 87, 91, 95, 100]
  | 131 => [0, 1, 18, 19, 24, 32, 39, 45, 47, 51, 52, 60, 62, 63, 68, 69, 71, 79, 80, 84, 86, 92, 99, 107, 112, 113, 130]
  | _ => []

private def p5List : List ℕ := [11, 31, 41, 61, 71, 101, 131]

private lemma pow5Set_spec :
    p5List.all (fun p => (List.range p).all fun a => (pow5Set p).contains ((a ^ 5) % p)) = true := by
  decide

private lemma not_eq_pow5_of_not_mem {p N b : ℕ} (hp_mem : p ∈ p5List) (hp : 0 < p)
    (h : (pow5Set p).contains (N % p) = false) : N ≠ b ^ 5 := by
  intro heq
  subst heq
  have h1 := (List.all_eq_true.mp pow5Set_spec) p hp_mem
  have h2 := (List.all_eq_true.mp h1) (b % p) (List.mem_range.mpr (Nat.mod_lt b hp))
  have hmod : ((b % p) ^ 5) % p = (b ^ 5) % p := by simp [Nat.pow_mod]
  rw [hmod] at h2
  rw [h] at h2
  cases h2

private def okX (x : ℕ) : Bool :=
  if x < 10 then [1, 2, 3, 6, 7, 9].contains x
  else
    x % 4 != 2 && (x % 25 == 0 || x % 5 != 0) &&
    [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99].contains (x % 100) &&
    (if 100 ≤ x then (x % 8 == 0 || x % 2 == 1) && (x % 125 == 0 || x % 5 != 0) else true)

private def okM (m : ℕ) : Bool :=
  [0, 1, 4, 7, 8].contains (m % 9)

private def okPair (tabs : List (ℕ × Array (ℕ × ℕ))) (m r : ℕ) : Bool :=
  tabs.any fun (p, t) => !(pow5Set p).contains (rotModTab t p m r)

private def allTabs : List (ℕ × Array (ℕ × ℕ)) :=
  p5List.map fun p => (p, buildTab p)

private def checkRange (start len : ℕ) : Bool :=
  let tabs := allTabs
  let ms := (List.range' start len).filter okM
  let xs := (List.range' 1 600).filter okX
  ms.all fun m =>
    (!okX m || okPair tabs m 0) &&
    xs.all fun r => (!(r < m) || okPair tabs m r)

set_option maxRecDepth 8000 in
private lemma check_0 : checkRange 301 50 = true := by decide
set_option maxRecDepth 8000 in
private lemma check_1 : checkRange 351 50 = true := by decide
set_option maxRecDepth 8000 in
private lemma check_2 : checkRange 401 50 = true := by decide
set_option maxRecDepth 8000 in
private lemma check_3 : checkRange 451 50 = true := by decide
set_option maxRecDepth 8000 in
private lemma check_4 : checkRange 501 50 = true := by decide
set_option maxRecDepth 8000 in
private lemma check_5 : checkRange 551 50 = true := by decide

private lemma checkAll (m : ℕ) (hlo : 300 < m) (hhi : m ≤ 600) (hm : okM m = true) :
    (!okX m || okPair allTabs m 0) = true ∧
    ∀ r, r ∈ (List.range' 1 600).filter okX → r < m → okPair allTabs m r = true := by
  have helper : ∀ start len, checkRange start len = true → start ≤ m → m < start + len →
      (!okX m || okPair allTabs m 0) = true ∧
      ∀ r, r ∈ (List.range' 1 600).filter okX → r < m → okPair allTabs m r = true := by
    intro start len hchk h1 h2
    unfold checkRange at hchk
    have hm_mem : m ∈ (List.range' start len).filter okM :=
      List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨m - start, by omega, by omega⟩, hm⟩
    have hm_ok := (List.all_eq_true.mp hchk) m hm_mem
    simp only [Bool.and_eq_true] at hm_ok
    refine ⟨hm_ok.1, fun r hr hrm => ?_⟩
    have hr_ok := (List.all_eq_true.mp hm_ok.2) r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr_ok
    exact hr_ok.resolve_left (not_not.mpr hrm)
  by_cases c0 : m < 351
  · exact helper 301 50 check_0 (by omega) c0
  · by_cases c1 : m < 401
    · exact helper 351 50 check_1 (by omega) c1
    · by_cases c2 : m < 451
      · exact helper 401 50 check_2 (by omega) c2
      · by_cases c3 : m < 501
        · exact helper 451 50 check_3 (by omega) c3
        · by_cases c4 : m < 551
          · exact helper 501 50 check_4 (by omega) c4
          · exact helper 551 50 check_5 (by omega) (by omega)

end OMA.P_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1

open OMA.P_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m r x b hlo hhi _ hrm hx hm9 hx1 hx2 hx3 _ hx4 heq
  have hokM : okM m = true := by
    unfold okM
    simpa [List.contains_iff_mem] using hm9
  have hokX : okX x = true := by
    unfold okX
    by_cases h10 : x < 10
    · simp only [h10, ↓reduceIte, List.contains_iff_mem]
      exact hx3 h10
    · have h10' : 10 ≤ x := by omega
      simp only [h10, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true,
        List.contains_iff_mem]
      refine ⟨⟨⟨(hx1 h10').1, ?_⟩, hx4 h10'⟩, ?_⟩
      · rcases (hx1 h10').2 with h | h <;> [exact Or.inl h; exact Or.inr h]
      · by_cases h100 : 100 ≤ x
        · simp only [h100, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
          exact hx2 h100
        · simp [h100]
  have hall := checkAll m hlo hhi hokM
  have hpair : okPair allTabs m r = true := by
    by_cases hr0 : r = 0
    · rw [if_pos hr0] at hx
      rw [hx] at hokX
      have h0 := hall.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', hokX] at h0
      rw [hr0]
      exact h0.resolve_left (by decide)
    · rw [if_neg hr0] at hx
      rw [hx] at hokX
      have hr_mem : r ∈ (List.range' 1 600).filter okX :=
        List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩, hokX⟩
      exact hall.2 r hr_mem hrm
  unfold okPair allTabs at hpair
  obtain ⟨⟨p, t⟩, hpt_mem, hnot⟩ := List.any_eq_true.mp hpair
  obtain ⟨p', hp'_mem, hpair_eq⟩ := List.mem_map.mp hpt_mem
  have hp_eq : p = p' := by cases hpair_eq; rfl
  have ht_eq : t = buildTab p' := by cases hpair_eq; rfl
  subst hp_eq ht_eq
  have hp_pos : 0 < p := by
    have : p ∈ [11, 31, 41, 61, 71, 101, 131] := hp'_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  simp only [Bool.not_eq_true'] at hnot
  rw [rotModTab_eq hp_pos hhi hrm.le] at hnot
  exact not_eq_pow5_of_not_mem hp'_mem hp_pos hnot heq
