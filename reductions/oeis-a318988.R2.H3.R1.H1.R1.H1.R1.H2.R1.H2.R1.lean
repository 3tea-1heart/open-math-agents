import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

lemma jointRatio (P Q : Finset ℕ) (dis : Disjoint P Q)
    (ra : 2*(∏ p ∈ P, (p-1)) < (∏ p ∈ P, p))
    (rb : 2*(∏ p ∈ Q, (p-1)) < (∏ p ∈ Q, p)) :
    4*(∏ p ∈ P ∪ Q, (p-1)) < (∏ p ∈ P ∪ Q, p) := by
  rw [Finset.prod_union dis, Finset.prod_union dis]
  calc
    _ = (2*(∏ p ∈ P, (p-1)))*(2*(∏ p ∈ Q, (p-1))) := by ring
    _ ≤ (∏ p ∈ P, p)*(2*(∏ p ∈ Q, (p-1))) := Nat.mul_le_mul_right _ ra.le
    _ < _ := Nat.mul_lt_mul_of_pos_left rb (lt_of_le_of_lt (Nat.zero_le _) ra)

lemma recoverRight (P Q U : Finset ℕ) (dis : Disjoint P Q) (eq : P ∪ Q = U) :
    P ⊆ U ∧ U \ P = Q := by
  rw [← eq]
  constructor
  · intro p hp
    exact Finset.mem_union.mpr (Or.inl hp)
  · ext p
    rw [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h, fun hp => Finset.disjoint_left.mp dis hp h⟩⟩

lemma splitSupport (U : Finset ℕ) (size : U.card = 21)
    (req : ∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ U)
    (allow : ∀ p ∈ U, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (ratio : 4*(∏ p ∈ U, (p-1)) < (∏ p ∈ U, p)) :
    ∃ R : Finset ℕ, R ⊆ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ) ∧
      R.card = 4 ∧
      6164217593856000 * (∏ p ∈ R, (p-1)) < 5855632691117327 * (∏ p ∈ R, p) ∧
      U = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ R := by
  let B : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}
  let T : Finset ℕ := {67,71,73,79,83,89,97,101,103,107,109,113}
  have small : ∀ p ∈ B, Nat.Prime p ∧ 2 < p ∧ p ≤ 61 := by
    unfold B
    decide +kernel
  have sub : B ⊆ U := by
    intro p hp
    obtain ⟨prime,gt,le⟩ := small p hp
    exact req p prime gt le
  have classify : ∀ i : Fin 114, Nat.Prime i.val → 2 < i.val → i.val ∈ B ∨ i.val ∈ T := by
    unfold B T
    decide +kernel
  let R := U \ B
  have rest : R ⊆ T := by
    intro p hp
    obtain ⟨pu,pb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨prime,gt,le⟩ := allow p pu
    exact (classify ⟨p,Nat.lt_succ_of_le le⟩ prime gt).resolve_left pb
  have bc : B.card = 17 := by
    unfold B
    decide +kernel
  have rc : R.card = 4 := by
    calc
      R.card = U.card - B.card := Finset.card_sdiff_of_subset sub
      _ = 4 := by simp [size, bc]
  have back : U = B ∪ R := by
    ext p
    simp only [R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro pu
      by_cases pb : p ∈ B
      · exact Or.inl pb
      · exact Or.inr ⟨pu,pb⟩
    · rintro (pb | ⟨pu,_⟩)
      · exact sub pb
      · exact pu
  refine ⟨R,rest,rc,?_,back⟩
  have left : 4*(∏ p ∈ B, (p-1)) = 10015005*6164217593856000 := by
    unfold B
    decide +kernel
  have right : (∏ p ∈ B, p) = 10015005*5855632691117327 := by
    unfold B
    decide +kernel
  have pred : (∏ p ∈ R, (p-1)) * (∏ p ∈ B, (p-1)) = ∏ p ∈ U, (p-1) :=
    Finset.prod_sdiff sub
  have orig : (∏ p ∈ R, p) * (∏ p ∈ B, p) = ∏ p ∈ U, p :=
    Finset.prod_sdiff sub
  have scaled :
      10015005 * (6164217593856000 * (∏ p ∈ R, (p-1))) <
      10015005 * (5855632691117327 * (∏ p ∈ R, p)) := by
    calc
      _ = 4*(∏ p ∈ U, (p-1)) := by
        rw [← Nat.mul_assoc, ← left, Nat.mul_assoc, Nat.mul_comm (∏ p ∈ B, (p-1)), pred]
      _ < (∏ p ∈ U, p) := ratio
      _ = _ := by
        rw [← orig, ← Nat.mul_assoc, ← right]
        exact Nat.mul_comm _ _
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_left 10015005 h)) scaled)

lemma tailList (R : Finset ℕ)
    (sub : R ⊆ ({67,71,73,79,83,89,97,101,103,107,109,113} : Finset ℕ))
    (card : R.card = 4)
    (good : 6164217593856000 * (∏ p ∈ R, (p-1)) < 5855632691117327 * (∏ p ∈ R, p)) :
    ∃ L ∈ ([[67,71,73,79], [67,71,73,83], [67,71,73,89], [67,71,73,97],
        [67,71,73,101], [67,71,73,103], [67,71,73,107], [67,71,73,109],
        [67,71,73,113], [67,71,79,83], [67,71,79,89], [67,71,79,97],
        [67,71,79,101], [67,71,79,103], [67,71,83,89], [67,71,83,97],
        [67,73,79,83], [67,73,79,89], [67,73,79,97], [67,73,79,101],
        [67,73,83,89], [71,73,79,83], [71,73,79,89], [71,73,83,89]] : List (List ℕ)),
      R = L.toFinset := by
  let pool : List ℕ := [67,71,73,79,83,89,97,101,103,107,109,113]
  let T := pool.filter (fun p => decide (p ∈ R))
  have eq : T.toFinset = R := by
    ext p
    simp only [T, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hp
      exact ⟨by simpa [pool] using sub hp, hp⟩
  have ht : List.Sublist T pool := by
    unfold T
    apply List.filter_sublist
  have hn : T.Nodup := by
    have h : pool.Nodup := by
      unfold pool
      decide +kernel
    exact h.sublist ht
  have len : T.length = 4 := by
    rw [← List.toFinset_card_of_nodup hn, eq, card]
  have mem : T ∈ pool.sublistsLen 4 := by
    rw [List.mem_sublistsLen]
    simp [ht, len]
  have prodEq (f : ℕ → ℕ) (l : List ℕ) (h : l.Nodup) :
      (∏ p ∈ l.toFinset, f p) = (l.map f).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      have ha' : a ∉ l.toFinset := by simpa using ha
      simp only [List.toFinset_cons, Finset.prod_insert ha', ih hl, List.map_cons,
        List.prod_cons]
  let valid := fun L : List ℕ => decide
    (6164217593856000 * (L.map (fun p => p-1)).prod <
     5855632691117327 * (L.map (fun p => p)).prod)
  have accept : valid T = true := by
    rw [← eq, prodEq (fun p => p-1) T hn, prodEq (fun p => p) T hn] at good
    exact decide_eq_true good
  have byCheck (rows : List (List ℕ))
      (h : ((pool.sublistsLen 4).filter valid).all (fun L => decide (L ∈ rows)) = true) :
      T ∈ rows := by
    exact of_decide_eq_true (List.all_eq_true.mp h T (List.mem_filter.mpr ⟨mem, accept⟩))
  refine ⟨T, byCheck _ ?_, eq.symm⟩
  dsimp only [pool, valid]
  decide +kernel

-- The prime list is explicit. Character values below are powers in the naturals.
theorem inOddPrimes (p : ℕ) (pr : p.Prime) (low : 2 < p) (high : p ≤ 113) :
    p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ) := by
  have t : (List.range 114).all (fun n => decide (n.Prime → 2 < n →
      n ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t p (List.mem_range.mpr (by omega))) pr low

-- The certificate checks the two signs, the nonzero squares and reciprocity.
theorem allCharacters :
    ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ).all (fun p =>
      decide (2 < p ∧ (p-1)*(p-1)%p = 1 ∧
        (p-1)^((p-1)/2)%p = (if decide (p%4=3) then p-1 else 1) ∧
        2^((p-1)/2)%p = (if decide (p%8=3 ∨ p%8=5) then p-1 else 1)) &&
      (List.range p).all (fun w => decide (0 < w → (w^2)^((p-1)/2)%p = 1)) &&
      ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ).all (fun q =>
        decide (q ≠ p →
          q^((p-1)/2)%p = (if decide (q^((p-1)/2)%p = p-1) then p-1 else 1) ∧
          Bool.xor (decide (q^((p-1)/2)%p = p-1)) (decide (p^((q-1)/2)%q = q-1)) =
            (decide (p%4=3) && decide (q%4=3))))) = true := by
  decide +kernel

theorem characterRow (p : ℕ)
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ)) :
    (2 < p ∧ (p-1)*(p-1)%p = 1 ∧
      (p-1)^((p-1)/2)%p = (if decide (p%4=3) then p-1 else 1) ∧
      2^((p-1)/2)%p = (if decide (p%8=3 ∨ p%8=5) then p-1 else 1)) ∧
    (∀ w : ℕ, w < p → 0 < w → (w^2)^((p-1)/2)%p = 1) ∧
    (∀ q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ), q ≠ p →
      q^((p-1)/2)%p = (if decide (q^((p-1)/2)%p = p-1) then p-1 else 1) ∧
      Bool.xor (decide (q^((p-1)/2)%p = p-1)) (decide (p^((q-1)/2)%q = q-1)) =
        (decide (p%4=3) && decide (q%4=3))) := by
  have row := List.all_eq_true.mp allCharacters p hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at row
  exact ⟨of_decide_eq_true row.1.1,
    fun w hw => of_decide_eq_true (List.all_eq_true.mp row.1.2 w (List.mem_range.mpr hw)),
    fun q hq => of_decide_eq_true (List.all_eq_true.mp row.2 q hq)⟩

theorem signMul {p x y : ℕ} {a b : Bool}
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ))
    (hx : x^((p-1)/2)%p = (if a then p-1 else 1))
    (hy : y^((p-1)/2)%p = (if b then p-1 else 1)) :
    (x*y)^((p-1)/2)%p = (if Bool.xor a b then p-1 else 1) := by
  obtain ⟨⟨low, sqr, _, _⟩, _, _⟩ := characterRow p hp
  have one : 1%p = 1 := Nat.mod_eq_of_lt (by omega)
  have neg : (p-1)%p = p-1 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.mul_pow, Nat.mul_mod, hx, hy]
  cases a <;> cases b <;> simp [sqr, one, neg]

theorem signUnique {p x y : ℕ} {a b : Bool}
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ))
    (hx : x^((p-1)/2)%p = (if a then p-1 else 1))
    (hy : y^((p-1)/2)%p = (if b then p-1 else 1))
    (eq : x%p = y%p) : a = b := by
  have low := (characterRow p hp).1.1
  rw [Nat.pow_mod, eq, ← Nat.pow_mod] at hx
  cases a <;> cases b <;> simp at hx hy ⊢ <;> omega

-- Multiplication adds the selected character bits modulo two.
theorem productSign {p : ℕ}
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ)) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ) ∧ q ≠ p) :
    (∏ q ∈ S, q)^((p-1)/2)%p =
      (if decide ((∑ q ∈ S, (decide (q^((p-1)/2)%p = p-1)).toNat)%2 = 1)
       then p-1 else 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have low := (characterRow p hp).1.1
    simp [Nat.mod_eq_of_lt (show 1 < p by omega)]
  | @insert q S fresh ih =>
    obtain ⟨inv, ne⟩ := hs q (Finset.mem_insert_self _ _)
    have hq := ((characterRow p hp).2.2 q inv ne).1
    have hS := ih (fun r hr => hs r (Finset.mem_insert.mpr (Or.inr hr)))
    have join := signMul (a := decide (q^((p-1)/2)%p = p-1))
      (b := decide ((∑ r ∈ S, (decide (r^((p-1)/2)%p = p-1)).toNat)%2 = 1)) hp hq hS
    have flip (b : Bool) (k : ℕ) :
        decide ((b.toNat+k)%2=1) = Bool.xor b (decide (k%2=1)) := by
      have alt : k%2=0 ∨ k%2=1 := by omega
      rcases alt with h | h
      · have hk : (1+k)%2=1 := by omega
        cases b <;> simp [h, hk]
      · have hk : (1+k)%2=0 := by omega
        cases b <;> simp [h, hk]
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, flip]
    exact join

-- The nonzero square has character bit false in either local test.
theorem positiveTwo {p x w : ℕ} {a : Bool}
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ))
    (hx : x^((p-1)/2)%p = (if a then p-1 else 1))
    (lt : w < p) (hit : x*w^2%p = 2%p) : a = decide (p%8=3 ∨ p%8=5) := by
  obtain ⟨⟨low, _, _, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    rw [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
    simp at hit
  have hv := signMul (a := a) (b := false) hp hx (units w lt pos)
  simpa using signUnique (a := Bool.xor a false) (b := decide (p%8=3 ∨ p%8=5)) hp hv two hit

theorem negativeTwo {p x w : ℕ} {a : Bool}
    (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ))
    (hx : x^((p-1)/2)%p = (if a then p-1 else 1))
    (lt : w < p) (hit : (x*w^2+2)%p = 0) :
    a = Bool.xor (decide (p%4=3)) (decide (p%8=3 ∨ p%8=5)) := by
  obtain ⟨⟨low, _, neg, two⟩, units, _⟩ := characterRow p hp
  have pos : 0 < w := by
    by_contra h
    simp [show w = 0 by omega, Nat.mod_eq_of_lt low] at hit
  have hv := signMul (a := a) (b := false) hp hx (units w lt pos)
  have both : Nat.ModEq p (x*w^2+2) ((p-1)*2+2) := by
    change (x*w^2+2)%p = ((p-1)*2+2)%p
    rw [hit, show (p-1)*2+2 = p*2 by omega, Nat.mul_mod_right]
  have eq : Nat.ModEq p (x*w^2) ((p-1)*2) := Nat.ModEq.add_right_cancel' 2 both
  have target := signMul (a := decide (p%4=3)) (b := decide (p%8=3 ∨ p%8=5)) hp neg two
  simpa using signUnique (a := Bool.xor a false)
    (b := Bool.xor (decide (p%4=3)) (decide (p%8=3 ∨ p%8=5))) hp hv target eq

-- Allocate each prime to the divisor or to its complementary factor.
lemma primeDivisorSubset (P : Finset ℕ) (f : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p) (dv : f ∣ ∏ p ∈ P, p) :
    ∃ S : Finset ℕ, S ⊆ P ∧ f = ∏ p ∈ S, p := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.prod_empty] at dv ⊢
    exact Nat.eq_one_of_dvd_one dv
  | @insert p P fresh ih =>
    have hp : Nat.Prime p := pr p (Finset.mem_insert_self _ _)
    have rest : ∀ q ∈ P, Nat.Prime q :=
      fun q h => pr q (Finset.mem_insert.mpr (Or.inr h))
    rw [Finset.prod_insert fresh] at dv
    obtain ⟨k, hk⟩ := dv
    have pk : p ∣ f*k := ⟨∏ q ∈ P, q, hk.symm⟩
    rcases hp.dvd_mul.mp pk with ⟨r, hr⟩ | ⟨r, hr⟩
    · have rd : r ∣ ∏ q ∈ P, q := by
        refine ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_assoc p r k]
      obtain ⟨S, sub, eq⟩ := ih r rest rd
      refine ⟨insert p S, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (sub h))
      · rw [Finset.prod_insert (show p ∉ S from fun h => fresh (sub h)), hr, eq]
    · have fd : f ∣ ∏ q ∈ P, q := by
        refine ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
        rw [hk, hr, mul_left_comm f p r]
      obtain ⟨S, sub, eq⟩ := ih f rest fd
      exact ⟨S, fun _ h => Finset.mem_insert.mpr (Or.inr (sub h)), eq⟩

-- A prime repeated in the divisor contributes the same bit twice.
lemma doubledFactors {p : ℕ} (hp : p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
      61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ)) (P S : Finset ℕ)
    (pr : ∀ q ∈ P, q ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
      61,67,71,73,79,83,89,97,101,103,107,109,113] : List ℕ) ∧ q ≠ p) (sub : S ⊆ P) :
    ((∏ q ∈ P, q)*(∏ q ∈ S, q))^((p-1)/2)%p =
      if decide ((∑ q ∈ P \ S, (decide (q^((p-1)/2)%p = p-1)).toNat)%2 = 1)
      then p-1 else 1 := by
  have hs := productSign hp S (fun q h => pr q (sub h))
  have hr := productSign hp (P \ S) (fun q h => pr q (Finset.mem_sdiff.mp h).1)
  have both := signMul hp (signMul hp hr hs) hs
  rw [Finset.prod_sdiff sub] at both
  have cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
    cases a <;> cases b <;> rfl
  rw [cancel] at both
  exact both

-- The two local root tests give parity equations on the complementary supports.
lemma linearChoices (P Q : Finset ℕ) (dis : Disjoint P Q) (three : 3 ∈ P)
    (pr : ∀ p ∈ P ∪ Q, Nat.Prime p ∧ 2 < p ∧ p ≤ 113)
    (f g : ℕ) (fd : f ∣ ∏ p ∈ P, p) (gd : g ∣ ∏ p ∈ Q, p)
    (rp : ∀ p ∈ P, ∃ w : ℕ, w < p ∧ (∏ q ∈ Q, q)*g*w^2%p = 2%p)
    (rq : ∀ q ∈ Q, ∃ w : ℕ, w < q ∧ (3*(∏ p ∈ P, p)*f*w^2+2)%q = 0) :
    ∃ S T : Finset ℕ, S ⊆ P ∧ T ⊆ Q ∧ f = (∏ p ∈ S, p) ∧ g = (∏ p ∈ T, p) ∧
      (∀ p ∈ P, decide ((∑ q ∈ Q \ T, (decide (q^((p-1)/2)%p = p-1)).toNat)%2 = 1) =
        decide (p%8=3 ∨ p%8=5)) ∧
      (∀ q ∈ Q, Bool.xor (decide (3^((q-1)/2)%q = q-1))
        (decide ((∑ p ∈ P \ S, (decide (p^((q-1)/2)%q = q-1)).toNat)%2 = 1)) =
        Bool.xor (decide (q%4=3)) (decide (q%8=3 ∨ q%8=5))) := by
  have lp (p : ℕ) (h : p ∈ P) := pr p (Finset.mem_union.mpr (Or.inl h))
  have lq (q : ℕ) (h : q ∈ Q) := pr q (Finset.mem_union.mpr (Or.inr h))
  have mp (p : ℕ) (h : p ∈ P) :=
    inOddPrimes p (lp p h).1 (lp p h).2.1 (lp p h).2.2
  have mq (q : ℕ) (h : q ∈ Q) :=
    inOddPrimes q (lq q h).1 (lq q h).2.1 (lq q h).2.2
  have sep (p q : ℕ) (h : p ∈ P) (k : q ∈ Q) : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp dis h k
  obtain ⟨S, sub, fs⟩ := primeDivisorSubset P f (fun p h => (lp p h).1) fd
  obtain ⟨T, inc, gt⟩ := primeDivisorSubset Q g (fun q h => (lq q h).1) gd
  refine ⟨S,T,sub,inc,fs,gt,?_,?_⟩
  · intro p h
    obtain ⟨w, lt, hit⟩ := rp p h
    have rhs := doubledFactors (mp p h) Q T
      (fun q k => ⟨mq q k, (sep p q h k).symm⟩) inc
    rw [← gt] at rhs
    exact positiveTwo (mp p h) rhs lt hit
  · intro q k
    obtain ⟨w, lt, hit⟩ := rq q k
    have lhs := doubledFactors (mq q k) P S (fun p h => ⟨mp p h, sep p q h k⟩) sub
    rw [← fs] at lhs
    have h3 := ((characterRow q (mq q k)).2.2 3 (mp 3 three) (sep 3 q three k)).1
    have coeff := signMul (mq q k) h3 lhs
    rw [← Nat.mul_assoc] at coeff
    exact negativeTwo (mq q k) coeff lt hit

lemma traceCutBelow (n A t z d q : ℤ)
    (pa : 0 < A) (small : A ≤ n) (nt : n ≤ t) (dt : t^2 < d)
    (norm : A*q = z^2-d) (bound : -n ≤ q)
    (left : A-t ≤ z) (right : z ≤ t-A) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ t-A-z by omega) (show 0 ≤ t-A+z by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t-A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

lemma traceCutAbove (n A t z d q : ℤ)
    (pa : 0 < A) (pn : 0 < n) (nt : n ≤ t) (dt : d < t^2)
    (norm : A*q = z^2-d) (bound : q ≤ n)
    (right : t+A ≤ z) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ z-t-A by omega) (show 0 ≤ z+t+A by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t+A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

lemma traceBracket (D n A p C b u v : ℤ)
    (pn : 0 < n) (lower : n^2 < D) (upper : D < (n+1)^2)
    (pa : 0 < A) (pp : p ≤ n) (dis : p^2+A*C = D)
    (lo : A*b ≤ n+p) (hi : n+p < A*(b+1))
    (vp : 0 < v) (uv : v ≤ u)
    (sm : -n ≤ (A*u^2-2*p*u*v-C*v^2)) (bg : (A*u^2-2*p*u*v-C*v^2) ≤ n) :
    0 ≤ u-b*v ∧ u-b*v ≤ v := by
  have id : A*(A*u^2-2*p*u*v-C*v^2) = (A*u-p*v)^2-D*v^2 := by
    rw [← dis]
    ring
  have nn := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) pn.le
  rw [mul_one] at nn
  have vv : 0 < v^2 := pow_pos vp _
  constructor
  · by_contra! h
    have big : 2 ≤ b := by
      by_contra! e
      have := mul_le_mul_of_nonneg_right (show b ≤ 1 by omega) vp.le
      linarith only [this,h,uv]
    have an : A ≤ n := by
      have := mul_le_mul_of_nonneg_left big pa.le
      linarith only [this,lo,pp]
    have dt : (n*v)^2 < D*v^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right lower vv
    apply traceCutBelow n A (n*v) (A*u-p*v) (D*v^2) _ pa an nn dt id sm
    · linarith only [mul_le_mul_of_nonneg_right pp vp.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) pa.le]
    · linarith only [mul_le_mul_of_nonneg_right lo vp.le,
        mul_le_mul_of_nonneg_left (show u+1 ≤ b*v by omega) pa.le]
  · by_contra! h
    have dt : D*v^2 < ((n+1)*v)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right upper vv
    apply traceCutAbove n A ((n+1)*v) (A*u-p*v) (D*v^2) _ pa pn (by linarith only [nn,vp]) dt id bg
    linarith only [mul_le_mul_of_nonneg_right (show n+p+1 ≤ A*(b+1) by omega) vp.le,
      mul_le_mul_of_nonneg_left (show b*v+v+1 ≤ u by omega) pa.le]

lemma shiftedCover (D n : ℤ) (m : ℕ) (A p C r t e b h k : ℕ → ℤ)
    (pn : 2 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (init : A 0 = 2 ∧ p 0 = -1 ∧ C 0 = (D-1)/2 ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1 ∧ h 0 = 2 ∧ k 0 = 1)
    (run : ∀ i < m, 0 < A i ∧ p i ≤ n ∧ (p i)^2 + A i*C i = D ∧ 0 < b i ∧
      A i*b i ≤ n+p i ∧ n+p i < A i*(b i+1) ∧
      A (i+1) = C i+2*p i*b i-A i*(b i)^2 ∧ p (i+1) = A i*b i-p i ∧
      C (i+1) = A i ∧ r (i+1) = r i*b i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*b i+k i ∧ k (i+1) = h i)
    (x y : ℤ) (yn : 0 < y) (yx : y ≤ x) (yw : y < r m)
    (bez : ∃ a b : ℤ, a*x+b*y=1) (sm : -n ≤ 2*x^2+2*x*y-((D-1)/2)*y^2) (bg : 2*x^2+2*x*y-((D-1)/2)*y^2 ≤ n) :
    ∃ j < m, 2*x^2+2*x*y-((D-1)/2)*y^2 = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
  have descend : ∀ (z i : ℕ), i+z = m → 0 ≤ r i → 0 ≤ t i →
      ∀ u v : ℤ, 0 < u → 0 ≤ v → v ≤ u → (∃ c d : ℤ, c*u+d*v = 1) →
      r i*u+t i*v = y → h i*u+k i*v = 2*x+y →
      -n ≤ A i*u^2-2*p i*u*v-C i*v^2 → A i*u^2-2*p i*u*v-C i*v^2 ≤ n →
      ∃ j < m, e i*(A i*u^2-2*p i*u*v-C i*v^2) = e j*A j ∧ y = r j ∧ 2*x+y = h j := by
    intro z
    induction z with
    | zero =>
      intro i rem rn tn u v up vp _ _ lim _ _ _
      have low := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) rn
      rw [mul_one] at low
      have pos := mul_nonneg tn vp
      rw [show i = m by omega] at low lim pos
      omega
    | succ z ih =>
      intro i rem rn tn u v up vp uv prim lim top small large
      have im : i < m := by omega
      obtain ⟨pa,pp,dis,bp,bl,bh,anext,pnext,cnext,rnext,tnext,enext,hnext,knext⟩ := run i im
      obtain ⟨c,d,cd⟩ := prim
      by_cases zero : v = 0
      · subst v
        rw [mul_zero,add_zero] at cd
        have cp : 0 < c := by
          by_contra! h
          have := mul_nonpos_of_nonpos_of_nonneg h up.le
          omega
        have ue : u = 1 := by
          have := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) up.le
          rw [one_mul] at this
          omega
        simp only [ue, mul_one, mul_zero, add_zero] at lim top
        exact ⟨i,im,by simp [ue],lim.symm,top.symm⟩
      have step := traceBracket D n (A i) (p i) (C i) (b i) u v
        (by omega) lo hi pa pp dis bl bh (by omega) uv small large
      have nd : ∃ c' d' : ℤ, c'*v+d'*(u-b i*v) = 1 :=
        ⟨d+c*b i,c,by linarith only [cd]⟩
      have flip :
          A (i+1)*v^2-2*p (i+1)*v*(u-b i*v)-C (i+1)*(u-b i*v)^2 =
            -(A i*u^2-2*p i*u*v-C i*v^2) := by
        rw [anext,pnext,cnext]
        ring
      obtain ⟨j,hj,he,yr,hh⟩ := ih (i+1) (by omega)
        (by rw [rnext]; exact add_nonneg (mul_nonneg rn bp.le) tn)
        (by rw [tnext]; exact rn) v (u-b i*v) (by omega) step.1 step.2 nd
        (by rw [rnext,tnext]; linarith only [lim])
        (by rw [hnext,knext]; linarith only [top])
        (by rw [flip]; omega) (by rw [flip]; omega)
      rw [enext,flip,neg_mul_neg] at he
      exact ⟨j,hj,he,yr,hh⟩
  obtain ⟨a0,p0,c0,r0,t0,e0,h0,k0⟩ := init
  have val : A 0*x^2-2*p 0*x*y-C 0*y^2 = 2*x^2+2*x*y-((D-1)/2)*y^2 := by
    rw [a0,p0,c0]
    ring
  obtain ⟨j,hj,he,yr,hh⟩ := descend m 0 (by omega) (by simp [r0]) (by simp [t0])
    x y (by omega) yn.le yx bez (by simp [r0,t0]) (by simp [h0,k0])
    (by rwa [val]) (by rwa [val])
  rw [e0,one_mul,val] at he
  exact ⟨j,hj,he,yr,hh⟩

lemma openShift (m M t q s : ℤ) (lo : 3 ≤ m) (gap : m < M)
    (odd : m%2=1) (odd' : M%2=1) (sign : s=1 ∨ s= -1)
    (tp : 0 < t) (qp : 0 < q) (hit : m*t^2-M*q^2=2*s) :
    ∃ x : ℤ, q ≤ x ∧ m ∣ 2*x+q ∧ (∃ h k : ℤ, h*x+k*q=1) ∧
      2*x^2+2*x*q-((m*M-1)/2)*q^2=s*m := by
  have tq : q ≤ t := by
    by_contra bad
    have lt : t^2 < q^2 := by
      have h := mul_pos (show 0 < q-t by omega) (show 0 < q+t by omega)
      rw [show (q-t)*(q+t) = q^2-t^2 by ring] at h
      omega
    have a := mul_le_mul_of_nonneg_left (show t^2+1 ≤ q^2 by omega)
      (show 0 ≤ m by omega)
    rw [mul_add, mul_one] at a
    have b := mul_le_mul_of_nonneg_right gap.le (sq_nonneg q)
    omega
  have rem (a z : ℤ) (ha : a%2=1) : (a*z)%2=z%2 := by
    rw [Int.mul_emod, ha, one_mul]
    omega
  have sqrem (z : ℤ) : (z^2)%2=z%2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show z%2=0 ∨ z%2=1 by omega) with h | h <;> rw [h] <;> decide
  have ht := rem m (t^2) odd
  have hq := rem M (q^2) odd'
  rw [sqrem] at ht hq
  have mt := rem m t odd
  have Mq := rem M q odd'
  have mM := rem m M odd
  obtain ⟨x,hx⟩ : ∃ x : ℤ, 2*x+q=m*t := ⟨(m*t-q)/2, by omega⟩
  obtain ⟨y,hy⟩ : ∃ y : ℤ, 2*y+M*q=t := ⟨(t-M*q)/2, by omega⟩
  have hd : 2*((m*M-1)/2)+1=m*M := by omega
  refine ⟨x, ?_, ⟨t,hx⟩, ⟨s*t,s*y,?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right lo tp.le
    omega
  · have e : 2*(t*x+y*q)=2*s := by
      calc
        _ = (2*x+q)*t+(2*y+M*q)*q-t*q-M*q^2 := by ring
        _ = 2*s := by rw [hx, hy, ← hit]; ring
    have bez : t*x+y*q=s := by omega
    calc
      _ = s*(t*x+y*q) := by ring
      _ = 1 := by rw [bez]; rcases sign with h | h <;> rw [h] <;> decide
  · have e : 2*(2*x^2+2*x*q-((m*M-1)/2)*q^2)=2*(s*m) := by
      calc
        _ = (2*x+q)^2-(2*((m*M-1)/2)+1)*q^2 := by ring
        _ = m*(m*t^2-M*q^2) := by rw [hx, hd]; ring
        _ = 2*(s*m) := by rw [hit]; ring
    omega

-- Track both the denominator and twice the numerator plus the denominator.
-- Keeping the latter coordinate retains divisibility even at repeated primes.
lemma traceExclusion (m M s t q : ℤ) (A B T V K : ℕ)
    (low : 3 ≤ m) (gap : m < M) (odd : m%2=1) (odd' : M%2=1)
    (sign : s=1 ∨ s= -1) (tp : 0 < t) (qp : 0 < q)
    (hit : m*t^2-M*q^2=2*s) (height : (K:ℤ) = M*q^2+(2+s))
    (cap : K ≤ (2^108)^(2^17))
    (lt : ∀ i : ℕ, i ≤ 17 → ¬ 2^(i+3) ∣ T → K ≤ (18*A)^(2^i))
    (rt : ∀ i : ℕ, i ≤ 17 → ¬ 2^(i+2) ∣ V → K ≤ (18*B)^(2^i))
    (cert :
      let D := m*M
      ∃ (Z N : ℕ) (n : ℤ) (F p C r t e d h k : ℕ → ℤ),
        (Z = (2^108)^(2^17) ∨
          (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
          (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
        m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
        F 0=2 ∧ p 0= -1 ∧ C 0=(D-1)/2 ∧ r 0=0 ∧ t 0=1 ∧ e 0=1 ∧ h 0=2 ∧ k 0=1 ∧
        (∀ i<N, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
          F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
          F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
          C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
          h (i+1)=h i*d i+k i ∧ k (i+1)=h i) ∧
        0<r N ∧ (Z:ℤ)<M*(r N)^2+(2+s) ∧
        (∀ i<N, m ∣ h i → e i*F i ≠ s*m)) : False := by
  obtain ⟨Z,N,n,F,p,C,r,v,e,d,h,k,opt,mn,lo,hi,
    f0,p0,c0,r0,t0,e0,h0,k0,run,pos,far,skip⟩ := cert
  have KZ : K ≤ Z := by
    rcases opt with eq | ⟨i,hi,miss,eq⟩ | ⟨i,hi,miss,eq⟩
    · exact eq.symm ▸ cap
    · exact eq.symm ▸ lt i hi miss
    · exact eq.symm ▸ rt i hi miss
  have below : q < r N := by
    by_contra! hle
    have le : (r N)^2 ≤ q^2 := by
      rw [sq,sq]
      exact mul_le_mul hle hle pos.le qp.le
    have comp := mul_le_mul_of_nonneg_left le (show 0 ≤ M by omega)
    omega
  obtain ⟨x,xy,dv,bez,val⟩ := openShift m M t q s low gap odd odd' sign tp qp hit
  have range : -n ≤ s*m ∧ s*m ≤ n := by
    rcases sign with i | i <;> rw [i] <;> omega
  obtain ⟨i,mem,eq,_,num⟩ := shiftedCover (m*M) n N F p C r v e d h k
    (by omega) lo hi ⟨f0,p0,c0,r0,t0,e0,h0,k0⟩ run x q qp xy below bez
    (by rw [val]; exact range.1) (by rw [val]; exact range.2)
  exact skip i mem (num ▸ dv) (eq.symm.trans val)

-- The joint product inequality leaves exactly 24 possible tails.
-- The two groups separate those containing all of 67, 71 and 73.
-- S and R select the extra copies of the prime factors. The sums test
-- their complementary supports using the two local character equations.
-- The final trace follows the continued fraction of (sqrt(m*M)-1)/2.
-- The test at each step needs only the signed coefficient and divisibility
-- of the transformed numerator. One admissible height cap suffices.
def H1 : Prop :=
  ∀ L ∈ ([[67,71,73,79],[67,71,73,83],[67,71,73,89],[67,71,73,97],[67,71,73,101],[67,71,73,103],[67,71,73,107],[67,71,73,109],[67,71,73,113]] : List (List ℕ)),
  let U : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset
  ∀ P ⊆ U, 3 ∈ P →
  let Q := U \ P
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let T := ∏ p ∈ P, (p-1)
  let V := ∏ p ∈ Q, (p-1)
  2*T<A → 2*V<B →
  ∀ S ⊆ P, ∀ R ⊆ Q,
  let a := 3*A*(∏ p ∈ S, p)
  let b := B*(∏ p ∈ R, p)
  (A*(∏ p ∈ S, p))%8=7 → b%8=7 →
  let c := fun p q : ℕ => decide (q^((p-1)/2)%p = p-1)
  let β := fun p : ℕ => decide (p%8=3 ∨ p%8=5)
  (∀ p ∈ P, decide ((∑ q ∈ Q \ R, (c p q).toNat)%2=1) = β p) →
  (∀ q ∈ Q, Bool.xor (c q 3) (decide ((∑ p ∈ P \ S, (c q p).toNat)%2=1)) =
    Bool.xor (decide (q%4=3)) (β q)) →
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let s : ℤ := if a<b then -1 else 1
  let D := m*M
  ∃ (Z N : ℕ) (n : ℤ) (F p C r t e d h k : ℕ → ℤ),
    (Z = (2^108)^(2^17) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    F 0=2 ∧ p 0= -1 ∧ C 0=(D-1)/2 ∧ r 0=0 ∧ t 0=1 ∧ e 0=1 ∧ h 0=2 ∧ k 0=1 ∧
    (∀ i<N, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
      F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i) ∧
    0<r N ∧ (Z:ℤ)<M*(r N)^2+(2+s) ∧
    (∀ i<N, m ∣ h i → e i*F i ≠ s*m)

def H2 : Prop :=
  ∀ L ∈ ([[67,71,79,83],[67,71,79,89],[67,71,79,97],[67,71,79,101],[67,71,79,103],[67,71,83,89],[67,71,83,97],[67,73,79,83],[67,73,79,89],[67,73,79,97],[67,73,79,101],[67,73,83,89],[71,73,79,83],[71,73,79,89],[71,73,83,89]] : List (List ℕ)),
  let U : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset
  ∀ P ⊆ U, 3 ∈ P →
  let Q := U \ P
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let T := ∏ p ∈ P, (p-1)
  let V := ∏ p ∈ Q, (p-1)
  2*T<A → 2*V<B →
  ∀ S ⊆ P, ∀ R ⊆ Q,
  let a := 3*A*(∏ p ∈ S, p)
  let b := B*(∏ p ∈ R, p)
  (A*(∏ p ∈ S, p))%8=7 → b%8=7 →
  let c := fun p q : ℕ => decide (q^((p-1)/2)%p = p-1)
  let β := fun p : ℕ => decide (p%8=3 ∨ p%8=5)
  (∀ p ∈ P, decide ((∑ q ∈ Q \ R, (c p q).toNat)%2=1) = β p) →
  (∀ q ∈ Q, Bool.xor (c q 3) (decide ((∑ p ∈ P \ S, (c q p).toNat)%2=1)) =
    Bool.xor (decide (q%4=3)) (β q)) →
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let s : ℤ := if a<b then -1 else 1
  let D := m*M
  ∃ (Z N : ℕ) (n : ℤ) (F p C r t e d h k : ℕ → ℤ),
    (Z = (2^108)^(2^17) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    F 0=2 ∧ p 0= -1 ∧ C 0=(D-1)/2 ∧ r 0=0 ∧ t 0=1 ∧ e 0=1 ∧ h 0=2 ∧ k 0=1 ∧
    (∀ i<N, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
      F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i) ∧
    0<r N ∧ (Z:ℤ)<M*(r N)^2+(2+s) ∧
    (∀ i<N, m ∣ h i → e i*F i ≠ s*m)

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro first rest P Q dis three card req all A B T V ra rb f g fd gd af bg a b rp rq u v up vp K maxK ta tb hit
  obtain ⟨R,sub,size,cut,recover⟩ :=
    splitSupport (P ∪ Q) card req all (jointRatio P Q dis ra rb)
  obtain ⟨L,mem,eq⟩ := tailList R sub size cut
  rw [eq] at recover
  obtain ⟨ps,qr⟩ := recoverRight P Q _ dis recover
  obtain ⟨S,Y,sp,yq,fs,gy,testP,testQ⟩ :=
    linearChoices P Q dis three all f g fd gd rp rq
  have cert :
      let m := min (a:ℤ) (b:ℤ)
      let M := max (a:ℤ) (b:ℤ)
      let s : ℤ := if a<b then -1 else 1
      let D := m*M
      ∃ (Z N : ℕ) (n : ℤ) (F p C r t e d h k : ℕ → ℤ),
        (Z = (2^108)^(2^17) ∨
          (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
          (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
        m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
        F 0=2 ∧ p 0= -1 ∧ C 0=(D-1)/2 ∧ r 0=0 ∧ t 0=1 ∧ e 0=1 ∧ h 0=2 ∧ k 0=1 ∧
        (∀ i<N, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
          F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
          F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
          C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
          h (i+1)=h i*d i+k i ∧ k (i+1)=h i) ∧
        0<r N ∧ (Z:ℤ)<M*(r N)^2+(2+s) ∧
        (∀ i<N, m ∣ h i → e i*F i ≠ s*m) := by
    have choices : L ∈ ([[67,71,73,79],[67,71,73,83],[67,71,73,89],[67,71,73,97],[67,71,73,101],[67,71,73,103],[67,71,73,107],[67,71,73,109],[67,71,73,113]] : List (List ℕ)) ++ ([[67,71,79,83],[67,71,79,89],[67,71,79,97],[67,71,79,101],[67,71,79,103],[67,71,83,89],[67,71,83,97],[67,73,79,83],[67,73,79,89],[67,73,79,97],[67,73,79,101],[67,73,83,89],[71,73,79,83],[71,73,79,89],[71,73,83,89]] : List (List ℕ)) := mem
    rcases List.mem_append.mp choices with small | large
    · have h := first L small P ps three
      rw [qr] at h
      rw [fs] at af
      rw [gy] at bg
      have c := h ra rb S sp Y yq af bg testP testQ
      rw [← fs, ← gy] at c
      exact c
    · have h := rest L large P ps three
      rw [qr] at h
      rw [fs] at af
      rw [gy] at bg
      have c := h ra rb S sp Y yq af bg testP testQ
      rw [← fs, ← gy] at c
      exact c
  have ar : a = 3*(A*f) := Nat.mul_assoc 3 A f
  have br : b%8 = 7 := bg
  have am : a%8 = 5 := by omega
  have ap : 3 ≤ a := by omega
  have bp : 3 ≤ b := by omega
  have diff : a ≠ b := by omega
  have hz : (a:ℤ)*(u:ℤ)^2+2=(b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  have ht : (K:ℤ)=(b:ℤ)*(v:ℤ)^2+1 := by exact_mod_cast (rfl : K = b*v^2+1)
  by_cases order : a < b
  · have less : (a:ℤ) < b := by omega
    rw [min_eq_left less.le, max_eq_right less.le, if_pos order] at cert
    exact traceExclusion a b (-1) u v A B T V K (by omega) less (by omega) (by omega)
      (Or.inr rfl) (by omega) (by omega) (by linarith only [hz]) (by linarith only [ht])
      maxK ta tb cert
  · have less : (b:ℤ) < a := by omega
    rw [min_eq_right less.le, max_eq_left less.le, if_neg order] at cert
    exact traceExclusion b a 1 v u A B T V K (by omega) less (by omega) (by omega)
      (Or.inl rfl) (by omega) (by omega) (by linarith only [hz]) (by linarith only [ht,hz])
      maxK ta tb cert

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
