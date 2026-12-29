import OMAReductions.R_oeis_a057702_R1

-- Reduction oeis-a057702.R1.H1.R1 of step oeis-a057702.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a057702_R1_H1_R1

open OMA.S_oeis_a057702

open OMA.S_oeis_a057702

/-- At a doubling of the number of rows, bound the sum of two-residue
incidences on the first coordinate. Ranks continue to be counted after a hit,
so even repeated incidences are charged. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ j, A 0 j = 2*j+1) →
    (∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) →
    ∀ h : ℕ, 8192 ≤ h → ∀ k : ℕ,
    let i := 4*2^k
    let s := fun r => A (i+r) (i+r+1)
    let T := ((Finset.range (3*h+2)) ×ˢ (Finset.range (3*h+2))).filter fun p =>
      A i p.1 + A i p.2 = 6*h+2 ∧ A i (p.1+1) = A i p.1+2 ∧
      A i (p.2+1) = A i p.2+2
    A i (2*s 0-1) ≤ 6*h+3 → ∀ P : ℕ → ℕ → ℕ, (∀ j, P 0 j = j+1) →
    (∀ r j, P (r+1) j = P r j - P r j / s r) →
    20 * (∑ r ∈ Finset.range i, (T.filter fun p =>
      P r p.1 % s r = 0 ∨ (P r p.1+1) % s r = 0).card) ≤ 9 * T.card

/-- In the last window, bound intersections of first coordinates with
two translates of the increasing sequence of shifted step sizes. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ j, A 0 j = 2*j+1) →
    (∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) →
    ∀ h : ℕ, 8192 ≤ h → ∀ k : ℕ,
    let i := 4*2^k
    let s := fun r => A (i+r) (i+r+1)
    let T := ((Finset.range (3*h+2)) ×ˢ (Finset.range (3*h+2))).filter fun p =>
      A i p.1 + A i p.2 = 6*h+2 ∧ A i (p.1+1) = A i p.1+2 ∧
      A i (p.2+1) = A i p.2+2
    A i (s 0-1) ≤ 6*h+3 → 6*h+3 < A i (2*s 0-1) →
    3 * (∑ r ∈ Finset.range ((s 0+2)/3), (T.filter fun p =>
      p.1+1 = s r+r ∨ p.1+2 = s r+r).card) ≤ T.card

/- Positions in the deletion test start at one. For the infinite rows A,
indices start at zero. The j-th retained entry came from index j+j/(s-1). -/
theorem keptLength (s : ℕ) (L : List ℕ) :
    ((L.zipIdx 1).filterMap fun (n, p) =>
      if p % s = 0 then none else some n).length = L.length - L.length / s := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [List.zipIdx_append, List.filterMap_append, List.length_append, ih]
    by_cases h : s ∣ L.length + 1
    · have e := Nat.mod_eq_zero_of_dvd h
      simp [Nat.add_comm 1 L.length, e, Nat.succ_div,h]
    · have e : (L.length+1) % s ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      have le := Nat.div_le_self L.length s
      simp [Nat.add_comm 1 L.length, e, Nat.succ_div,h]
      omega

theorem skip (s j : ℕ) (h : 2 ≤ s) :
    let t := j+j/(s-1)
    t - t/s = j ∧ (t+1)%s ≠ 0 := by
  intro t
  let q := j/(s-1)
  let r := j%(s-1)
  have e : r+(s-1)*q = j := Nat.mod_add_div j (s-1)
  have lt : r < s-1 := Nat.mod_lt j (show 0 < s-1 by omega)
  have eq : t = r+s*q := by
    rw [Nat.sub_mul,one_mul] at e
    have hq : q ≤ s*q := Nat.le_mul_of_pos_left _ (by omega)
    change j+q = _
    omega
  rw [eq, Nat.add_mul_div_left r q (by omega), Nat.div_eq_of_lt (show r < s by omega)]
  rw [show r+s*q+1 = r+1+s*q by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show r+1 < s by omega)]
  rw [Nat.sub_mul,one_mul] at e
  have hq : q ≤ s*q := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem retained (L : List ℕ) (s j : ℕ) (hs : 2 ≤ s) :
    ((L.zipIdx 1).filterMap fun (n, p) =>
      if p % s = 0 then none else some n)[j]? = L[j+j/(s-1)]? := by
  let t := j+j/(s-1)
  obtain ⟨e,ok⟩ := skip s j hs
  change t - t/s = j at e
  change (t+1)%s ≠ 0 at ok
  by_cases h : t < L.length
  · have split : L = L.take t ++ (L[t] :: L.drop (t+1)) := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    have len : (L.take t).length = t := by simp [h.le]
    conv => lhs; rw [split, List.zipIdx_append, List.filterMap_append]
    rw [List.getElem?_append_right (by rw [keptLength,len,e]), keptLength,len,e,Nat.sub_self]
    have hx : L[j+j/(s-1)]? = some L[t] := List.getElem?_eq_some_iff.mpr ⟨h,rfl⟩
    rw [hx, List.zipIdx_cons, List.filterMap_cons]
    simp [Nat.add_comm 1 t,ok]
  · have mono : Monotone (fun i : ℕ => i - i/s) := by
      apply monotone_nat_of_le_succ
      intro i
      simp only [Nat.succ_div]
      split <;> omega
    have lim : L.length - L.length/s ≤ j := (mono (show L.length ≤ t by omega)).trans e.le
    rw [List.getElem?_eq_none (by rw [keptLength];exact lim), List.getElem?_eq_none (le_of_not_gt h)]

theorem oddsList (N : ℕ) :
    ((List.range N).map Nat.succ).filter (fun n => n%2 == 1) =
      (List.range ((N+1)/2)).map (fun j => 2*j+1) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.filter_append, ih]
    by_cases h : (N+1)%2=1
    · have e : (N.succ+1)/2 = (N+1)/2+1 := by omega
      rw [e, List.range_succ, List.map_append]
      simp [h, show 2*((N+1)/2)+1=N+1 by omega]
    · have e : (N.succ+1)/2 = (N+1)/2 := by omega
      rw [e]
      simp [h]

theorem startRow (N j : ℕ) :
    (((List.range N).map Nat.succ).filter (fun n => n%2 == 1))[j]? =
    if 2*j+1 ≤ N then some (2*j+1) else none := by
  rw [oddsList, List.getElem?_map]
  split
  · rw [List.getElem?_range (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simpa using (show (N+1)/2 ≤ j by omega))]
    rfl

theorem rowStrict {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) (i : ℕ) :
    StrictMono (A i) := by
  induction i with
  | zero =>
    intro a b h
    rw [beg,beg]
    omega
  | succ i ih =>
    intro a b h
    rw [recA,recA]
    exact ih (Nat.add_lt_add_of_lt_of_le h (Nat.div_le_div_right h.le))

theorem largeRow {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) (i j : ℕ) :
    2*j+1 ≤ A i j := by
  induction i generalizing j with
  | zero => exact (beg j).ge
  | succ i ih =>
    rw [recA]
    exact (ih j).trans ((rowStrict beg recA i).monotone (Nat.le_add_right j _))

theorem stepGrows {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) :
    StrictMono (fun i => A i (i+1)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change A i (i+1) < A (i+1) (i+2)
  rw [recA i (i+2)]
  exact rowStrict beg recA i (lt_of_lt_of_le (Nat.lt_succ_self (i+1)) (Nat.le_add_right (i+2) _))

/- Transfer survival in arithmetic rows to the finite list used by the statement. -/
theorem allRowsLucky {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) (m : ℕ)
    (hm : ∀ i, ∃ j, A i j = m) : IsLucky m := by
  have aux (fuel i : ℕ) (L : List ℕ)
      (hL : ∀ j, L[j]? = if A i j ≤ m then some (A i j) else none) :
      m ∈ luckySieveAux fuel (i+1) L := by
    induction fuel generalizing i L with
    | zero =>
      rw [luckySieveAux]
      obtain ⟨j,hj⟩ := hm i
      exact List.mem_iff_getElem?.mpr ⟨j, by rw [hL,hj,if_pos le_rfl]⟩
    | succ f ih =>
      rw [luckySieveAux, hL]
      by_cases live : A i (i+1) ≤ m
      · rw [if_pos live]
        refine ih (i+1) _ ?_
        intro j
        have lo := largeRow beg recA i (i+1)
        rw [retained _ _ _ (by omega), hL, recA]
      · rw [if_neg live]
        change m ∈ L
        obtain ⟨j,hj⟩ := hm i
        exact List.mem_iff_getElem?.mpr ⟨j, by rw [hL,hj,if_pos le_rfl]⟩
  exact aux m 0 _ (by intro j; rw [beg]; exact startRow m j)

theorem safe {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (i j : ℕ) (h : j+1 < A i (i+1)) : IsLucky (A i j) := by
  apply allRowsLucky beg recA
  intro k
  rcases le_total i k with lo|lo
  · refine ⟨j,?_⟩
    induction k, lo using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hl : A i (i+1) ≤ A k (k+1) := (stepGrows beg recA).monotone hk
      rw [recA k j, Nat.div_eq_of_lt (by omega), Nat.add_zero, ih]
  · clear h
    induction i, lo using Nat.le_induction generalizing j with
    | base => exact ⟨j,rfl⟩
    | succ i _ ih =>
      rw [recA i j]
      exact ih _

/- Both ends of each adjacent pair can be used, giving all three even targets. -/
theorem triple (n h x y : ℕ)
    (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6)
    (sum : x+y = 6*h+2)
    (x₁ : IsLucky x) (x₂ : IsLucky (x+2)) (y₁ : IsLucky y) (y₂ : IsLucky (y+2)) :
    IsSumOfTwoTwinLucky n := by
  have xh : IsTwinLucky x := ⟨x₁, Or.inl x₂⟩
  have xt : IsTwinLucky (x+2) := ⟨x₂, Or.inr ⟨by omega,by simpa⟩⟩
  have yh : IsTwinLucky y := ⟨y₁, Or.inl y₂⟩
  have yt : IsTwinLucky (y+2) := ⟨y₂, Or.inr ⟨by omega,by simpa⟩⟩
  rcases form with hn|hn|hn
  · exact ⟨x,y,by omega,xh,yh⟩
  · exact ⟨x,y+2,by omega,xh,yt⟩
  · exact ⟨x+2,y+2,by omega,xt,yt⟩

theorem pickBit (xs : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (h : ℕ)
    (hh : (xs.foldr (fun p acc => f p ||| acc) 0).testBit h = true) :
    ∃ p ∈ xs, (f p).testBit h = true := by
  induction xs with
  | nil => simp at hh
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with hx|hx
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨p,hp,he⟩ := ih hx
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

set_option maxHeartbeats 2400000 in
theorem exceptional (n h : ℕ) (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6)
    (hole : 15 = h ∨ 18 = h ∨ 25 = h ∨ 31 = h ∨ 35 = h ∨ 38 = h ∨ 46 = h ∨ 57 = h ∨ 62 = h ∨ 63 = h ∨ 95 = h ∨ 116 = h ∨ 127 = h ∨ 137 = h ∨ 138 = h ∨ 140 = h ∨ 290 = h ∨ 361 = h ∨ 424 = h ∨ 991 = h ∨ 1172 = h) :
    n ∈ a057702Terms := by
  simp only [a057702Terms,Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases hole with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;>
    subst h <;> rcases form with e|e|e <;> subst n <;> decide +kernel

/- Below the second multiple there is just one deletion before a
vulnerable entry. At offset r, its original position therefore has to
avoid the next step plus r. Once the position is below the step it stays safe. -/
theorem late {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (i j : ℕ) (h : j+1 < 2 * A i (i+1))
    (miss : ∀ r : ℕ, j+1 ≠ A (i+r) (i+r+1) + r) : IsLucky (A i j) := by
  induction j generalizing i with
  | zero =>
    have := largeRow beg recA i (i+1)
    exact safe beg recA i 0 (by omega)
  | succ j ih =>
    by_cases hsmall : j+2 < A i (i+1)
    · exact safe beg recA i (j+1) hsmall
    have hneq : j+2 ≠ A i (i+1) := miss 0
    have inc : A i (i+1) < A (i+1) (i+1+1) := stepGrows beg recA (Nat.lt_succ_self i)
    have eq : j / (A i (i+1) - 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have e : A (i+1) j = A i (j+1) := by rw [recA i j,eq]
    rw [← e]
    refine ih (i+1) (by omega) ?_
    intro r he
    apply miss (r+1)
    rw [show i + (r+1) = i+1+r by omega]
    omega

/- Check every recorded head by its rank. An OR of shifted copies of the
head mask encodes all pairwise sums. Only the 21 listed triples may be missing. -/
theorem finiteCover {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (n h i bound : ℕ) (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6)
    (lt : h < bound) (ps : List (ℕ × ℕ))
    (ok : ps.all (fun (p : ℕ × ℕ) => (Nat.ble (p.1 + 3) (A i (i+1)) &&
      A i p.1 == 6*p.2+1 && A i (p.1+1) == 6*p.2+3)) = true)
    (cov : let B := ps.foldr (fun p (acc:ℕ) => (2^p.2) ||| acc) 0
           let V := ps.foldr (fun p (acc:ℕ) => (B <<< p.2) ||| acc) 0
           let E : ℕ := 2^15 ||| 2^18 ||| 2^25 ||| 2^31 ||| 2^35 ||| 2^38 ||| 2^46 ||| 2^57 ||| 2^62 ||| 2^63 ||| 2^95 ||| 2^116 ||| 2^127 ||| 2^137 ||| 2^138 ||| 2^140 ||| 2^290 ||| 2^361 ||| 2^424 ||| 2^991 ||| 2^1172
           (V ||| E) &&& (2^bound-1) = 2^bound-1) :
    IsSumOfTwoTwinLucky n ∨ n ∈ a057702Terms := by
  have good (p : ℕ × ℕ) (hp : p ∈ ps) :
      IsLucky (6*p.2+1) ∧ IsLucky (6*p.2+1+2) := by
    have valid := List.all_eq_true.mp ok p hp
    simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at valid
    rw [← valid.1.2,show A i p.1+2 = A i (p.1+1) by omega]
    exact ⟨safe beg recA _ _ (by omega),safe beg recA _ _ (by omega)⟩
  have hit := congrArg (fun z : ℕ => z.testBit h) cov
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,lt,
    decide_true,Bool.and_true,Bool.or_eq_true] at hit
  rcases hit with useful|hole
  · left
    obtain ⟨p,hp,atp⟩ := pickBit _ _ _ useful
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at atp
    obtain ⟨q,hq,atq⟩ := pickBit _ _ _ atp.2
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at atq
    exact triple n h (6*p.2+1) (6*q.2+1) form (by omega)
      (good p hp).1 (good p hp).2 (good q hq).1 (good q hq).2
  · right
    apply exceptional n h form
    simpa only [Nat.testBit_two_pow,decide_eq_true_eq,or_assoc] using hole

/- A union bound on the first coordinate suffices by symmetry under swapping. -/
theorem choosePair (T : Finset (ℕ × ℕ))
    (flip : ∀ p ∈ T, p.swap ∈ T)
    (u : ℕ) (D : ℕ → ℕ → Prop) [∀ r j, Decidable (D r j)]
    (few : 2 * (∑ r ∈ Finset.range u, (T.filter fun p => D r p.1).card) < T.card) :
    ∃ p ∈ T, ∀ r < u, ¬ D r p.1 ∧ ¬ D r p.2 := by
  let B := (Finset.range u).biUnion (fun r => T.filter fun p => D r p.1)
  have small : B.card ≤ ∑ r ∈ Finset.range u, (T.filter fun p => D r p.1).card :=
    Finset.card_biUnion_le
  have small' : (B ∪ B.image Prod.swap).card < T.card := by
    have a := Finset.card_union_le B (B.image Prod.swap)
    have b : (B.image Prod.swap).card ≤ B.card := Finset.card_image_le
    omega
  obtain ⟨p,hp,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card small'
  refine ⟨p,hp,?_⟩
  intro r hr
  constructor
  · intro hit
    apply avoid
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_range.mpr hr,Finset.mem_filter.mpr ⟨hp,hit⟩⟩)
  · intro hit
    apply avoid
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨p.swap,Finset.mem_biUnion.mpr
        ⟨r,Finset.mem_range.mpr hr,Finset.mem_filter.mpr ⟨flip p hp,hit⟩⟩,rfl⟩)

theorem keepRank (s t : ℕ) (hs : 2 ≤ s)
    (pass : t%s ≠ 0) :
    0 < t-t/s ∧ (t-t/s-1) + (t-t/s-1)/(s-1) = t-1 := by
  let q := t/s
  let r := t%s
  have l : r<s := Nat.mod_lt t (by omega)
  have p : r ≠ 0 := pass
  have e : r+s*q=t := Nat.mod_add_div _ _
  have b : q ≤ s*q := Nat.le_mul_of_pos_left _ (by omega)
  have h : t-t/s-1 = r-1 + (s-1)*q := by
    rw [Nat.sub_mul,one_mul]
    change t-q-1 = _
    omega
  rw [h,Nat.add_mul_div_left (r-1) q (by omega),
    Nat.div_eq_of_lt (show r-1<s-1 by omega)]
  rw [← h]
  change 0 < t-q ∧ t-q-1+(0+q)=_
  omega

/- Advance a surviving adjacent pair using only the rank of the first element. -/
theorem moveHead {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (P : ℕ → ℕ → ℕ) (i j u : ℕ)
    (init : ∀ z, P 0 z = z+1)
    (step : ∀ r z, P (r+1) z = P r z - P r z / A (i+r) (i+r+1))
    (pass : ∀ r < u, ¬ (P r j % A (i+r) (i+r+1) = 0 ∨
      (P r j+1) % A (i+r) (i+r+1) = 0)) :
    0 < P u j ∧ A (i+u) (P u j-1) = A i j ∧ A (i+u) (P u j) = A i (j+1) := by
  induction u with
  | zero => simp [init]
  | succ u ih =>
    obtain ⟨pos,a,b⟩ := ih (fun r hr => pass r (by omega))
    obtain ⟨h₁,h₂⟩ := not_or.mp (pass u (by omega))
    have hs : 2 ≤ A (i+u) (i+u+1) := by
      have := largeRow beg recA (i+u) (i+u+1)
      omega
    obtain ⟨lower,e₁⟩ := keepRank _ _ hs h₁
    have hnd : ¬ A (i+u) (i+u+1) ∣ P u j+1 := fun t => h₂ (Nat.mod_eq_zero_of_dvd t)
    have e₂ := (keepRank _ _ hs h₂).2
    have eq : P u j+1-(P u j+1)/A (i+u) (i+u+1)-1 =
        P u j-P u j/A (i+u) (i+u+1) := by
      rw [Nat.succ_div,if_neg hnd]
      omega
    rw [eq] at e₂
    rw [step, ← Nat.add_assoc i u 1]
    refine ⟨lower,?_,?_⟩
    · rw [recA (i+u),e₁,a]
    · rw [recA (i+u),e₂,Nat.add_sub_cancel,b]

/- After four deletion rounds the ranks repeat with additive periods 384 and 1638. -/
theorem period {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1))) (j : ℕ) :
    A 4 (j+384) = A 4 j+1638 := by
  have first (j : ℕ) : A 1 j = 2*(j+j/2)+1 := by rw [recA 0,beg,beg]
  have second (j : ℕ) : A 2 j = A 1 (j+j/6) := by rw [recA 1,first 2]
  have third (j : ℕ) : A 3 j = A 2 (j+j/8) := by rw [recA 2,second 3,first]
  have fourth (j : ℕ) : A 4 j = A 3 (j+j/12) := by rw [recA 3,third 4,second,first]
  rw [fourth,fourth,third,third,second,second,first,first]
  omega

/- Seed all large targets. Check one period with the smaller head index below
15 in the 6x+1 parametrization, then translate the other head by full periods. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem wheel {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (h : ℕ) (lo : 273 ≤ h) :
    ∃ j k, A 4 j + A 4 k = 6*h+2 ∧
      A 4 (j+1) = A 4 j+2 ∧ A 4 (k+1) = A 4 k+2 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases big : 546 ≤ h
    · obtain ⟨j,k,sum,l,r⟩ := ih (h-273) (by omega) (by omega)
      refine ⟨j,k+384,?_,l,?_⟩
      · rw [period beg recA k]
        omega
      · rw [show k+384+1=k+1+384 by omega,period beg recA (k+1),
          period beg recA k,r]
    let F : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => 2*j+1)
      (fun i f j => f (j+j/(f (i+1)-1)))
    have ident (i : ℕ) : A i = F i := by
      induction i with
      | zero => exact funext beg
      | succ i hi =>
        funext j
        rw [recA i j,hi]
    let pos := fun (x : ℕ) =>
      let p := 2*x+1
      let q := p-p/7
      let r := q-q/9
      r-r/13-1
    have certificate : ∀ t : Fin 273, ∃ x : Fin 15,
        let a := pos x.val
        let b := pos (273+t.val-x.val)
        F 4 a + F 4 b = 6*(273+t.val)+2 ∧ F 4 (a+1) = F 4 a+2 ∧
          F 4 (b+1) = F 4 b+2 := by
      dsimp only [F,pos]
      decide +kernel
    obtain ⟨x,hx⟩ := certificate ⟨h-273,by omega⟩
    dsimp only at hx
    rw [show 273+(h-273)=h by omega] at hx
    rw [ident 4]
    exact ⟨_,_,hx⟩

/- Odd entries make successive step sizes increase by at least two.
After shifting by r, a hit below twice the first step requires 3*r < s 0. -/
theorem stepGap {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (i r : ℕ) : A i (i+1) + 2*r ≤ A (i+r) (i+r+1) := by
  have oddRow (u j : ℕ) : A u j % 2 = 1 := by
    induction u generalizing j with
    | zero => rw [beg]; omega
    | succ u ih => rw [recA]; exact ih _
  induction r with
  | zero => simp
  | succ r ih =>
    have gt : A (i+r) (i+r+1) < A (i+r+1) (i+r+1+1) :=
      stepGrows beg recA (Nat.lt_succ_self (i+r))
    have x := oddRow (i+r) (i+r+1)
    have y := oddRow (i+r+1) (i+r+1+1)
    rw [← Nat.add_assoc i r 1]
    omega

/- One dyadic block either finishes in the one-deletion window or gives
an ordered pair of adjacent heads for the next block. -/
theorem advance {A : ℕ → ℕ → ℕ} (beg : ∀ j, A 0 j = 2*j+1)
    (recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)))
    (c₁ : H1) (c₂ : H2) (n h : ℕ) (large : 8192 ≤ h)
    (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6)
    (k : ℕ) :
    let i := 4*2^k
    (∃ j l, A i j + A i l = 6*h+2 ∧
      A i (j+1) = A i j+2 ∧ A i (l+1) = A i l+2) →
    IsSumOfTwoTwinLucky n ∨
    (A i (2*A i (i+1)-1) ≤ 6*h+3 ∧ ∃ j l, A (i+i) j + A (i+i) l = 6*h+2 ∧
      A (i+i) (j+1) = A (i+i) j+2 ∧ A (i+i) (l+1) = A (i+i) l+2) := by
  intro i alive
  let s := fun r => A (i+r) (i+r+1)
  let T := ((Finset.range (3*h+2)) ×ˢ (Finset.range (3*h+2))).filter fun p =>
      A i p.1 + A i p.2 = 6*h+2 ∧ A i (p.1+1) = A i p.1+2 ∧
      A i (p.2+1) = A i p.2+2
  have pos : 0 < T.card := by
    obtain ⟨j,l,a,b,c⟩ := alive
    have x := largeRow beg recA i j
    have y := largeRow beg recA i l
    exact Finset.card_pos.mpr ⟨(j,l),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩,a,b,c⟩⟩
  have flip : ∀ p ∈ T, p.swap ∈ T := by
    rintro ⟨j,l⟩ hp
    obtain ⟨hmem,a,b,c⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,y⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨y,x⟩,
      (Nat.add_comm _ _).trans a,c,b⟩
  by_cases full : A i (2*s 0-1) ≤ 6*h+3
  · right
    refine ⟨full,?_⟩
    let P : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun j => j+1) (fun r f j => f j - f j / s r)
    have budget := c₁ A beg recA h large k full P (fun _ => rfl) (fun _ _ => rfl)
    let D := fun (r j : ℕ) => P r j % s r = 0 ∨ (P r j+1) % s r = 0
    change 20 * (∑ r ∈ Finset.range i, (T.filter fun p => D r p.1).card) ≤ 9 * T.card at budget
    obtain ⟨⟨j,l⟩,hp,pass⟩ := choosePair T flip i D (by omega)
    obtain ⟨_,a,b,c⟩ := Finset.mem_filter.mp hp
    dsimp only at a b c
    have one := moveHead beg recA P i j i (fun _ => rfl) (fun _ _ => rfl)
      (fun r hr => (pass r hr).1)
    have two := moveHead beg recA P i l i (fun _ => rfl) (fun _ _ => rfl)
      (fun r hr => (pass r hr).2)
    refine ⟨P i j-1,P i l-1,?_,?_,?_⟩
    · rw [one.2.1,two.2.1,a]
    · rw [Nat.sub_add_cancel one.1,one.2.2,one.2.1,b]
    · rw [Nat.sub_add_cancel two.1,two.2.2,two.2.1,c]
  · left
    have bound := lt_of_not_ge full
    by_cases allSafe : 6*h+3 < A i (s 0-1)
    · obtain ⟨j,l,a,b,c⟩ := alive
      have x := largeRow beg recA i j
      have y := largeRow beg recA i l
      have endL : j+1 < s 0-1 :=
        (rowStrict beg recA i).lt_iff_lt.mp (lt_of_le_of_lt (by omega) allSafe)
      have endR : l+1 < s 0-1 :=
        (rowStrict beg recA i).lt_iff_lt.mp (lt_of_le_of_lt (by omega) allSafe)
      apply triple n h (A i j) (A i l) form a
      · exact safe beg recA i j (show j+1 < s 0 by omega)
      · rw [← b]
        exact safe beg recA i (j+1) (show j+2 < s 0 by omega)
      · exact safe beg recA i l (show l+1 < s 0 by omega)
      · rw [← c]
        exact safe beg recA i (l+1) (show l+2 < s 0 by omega)
    let D := fun (r j : ℕ) => j+1 = s r+r ∨ j+2 = s r+r
    have budget := c₂ A beg recA h large k (le_of_not_gt allSafe) bound
    change 3 * (∑ r ∈ Finset.range ((s 0+2)/3), (T.filter fun p => D r p.1).card) ≤ T.card at budget
    obtain ⟨⟨j,l⟩,hp,pass⟩ := choosePair T flip ((s 0+2)/3) D (by omega)
    obtain ⟨_,a,b,c⟩ := Finset.mem_filter.mp hp
    dsimp only at a b c
    have x := largeRow beg recA i j
    have y := largeRow beg recA i l
    have finish (z : ℕ) (maxZ : A i (z+1) ≤ 6*h+3)
        (free : ∀ r < (s 0+2)/3, ¬ D r z) :
        IsLucky (A i z) ∧ IsLucky (A i (z+1)) := by
      have upper : z+1 < 2*s 0-1 :=
        (rowStrict beg recA i).lt_iff_lt.mp (lt_of_le_of_lt maxZ bound)
      have lo : z+2 < 2*A i (i+1) := show z+2 < 2*s 0 by omega
      constructor
      · apply late beg recA i z (by omega)
        intro r hit
        change z+1 = s r+r at hit
        have gap : s 0 + 2*r ≤ s r := stepGap beg recA i r
        exact free r (by omega) (Or.inl hit)
      · apply late beg recA i (z+1) lo
        intro r hit
        change z+2 = s r+r at hit
        have gap : s 0 + 2*r ≤ s r := stepGap beg recA i r
        exact free r (by omega) (Or.inr hit)
    obtain ⟨j₁,j₂⟩ := finish j (by omega) (fun r hr => (pass r hr).1)
    obtain ⟨l₁,l₂⟩ := finish l (by omega) (fun r hr => (pass r hr).2)
    rw [b] at j₂
    rw [c] at l₂
    exact triple n h (A i j) (A i l) form a j₁ j₂ l₁ l₂

/- An infinite sequence of doublings below the stopping threshold is impossible. -/
theorem big (c₁ : H1) (c₂ : H2) (n h : ℕ) (large : 8192 ≤ h)
    (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6) :
    IsSumOfTwoTwinLucky n := by
  let A : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => 2*j+1)
      (fun i f j => f (j+j/(f (i+1)-1)))
  have beg : ∀ j, A 0 j = 2*j+1 := fun _ => rfl
  have recA : ∀ i j, A (i+1) j = A i (j + j/(A i (i+1)-1)) := fun _ _ => rfl
  by_contra fail
  have live (k : ℕ) :
      let i := 4*2^k
      ∃ j l, A i j + A i l = 6*h+2 ∧
        A i (j+1) = A i j+2 ∧ A i (l+1) = A i l+2 := by
    induction k with
    | zero => exact wheel beg recA h (by omega)
    | succ k ih =>
      have next := ((advance beg recA c₁ c₂ n h large form k ih).resolve_left fail).2
      rw [show 4*2^(k+1) = 4*2^k + 4*2^k by rw [pow_succ]; ring]
      exact next
  let i := 4*2^h
  have b : A i (2*A i (i+1)-1) ≤ 6*h+3 :=
    ((advance beg recA c₁ c₂ n h large form h (live h)).resolve_left fail).1
  have t := largeRow beg recA i (i+1)
  have w := largeRow beg recA i (2*A i (i+1)-1)
  have gt : h < 2^h := Nat.lt_two_pow_self
  have gt' : h < i := by unfold i; omega
  omega

/- Each entry records a rank j and a head index x, with A 566 j = 6*x+1.
The following rank gives the second endpoint of that twin. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem small (n h : ℕ) (form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6)
    (lt : h < 8192) : IsSumOfTwoTwinLucky n ∨ n ∈ a057702Terms := by
  let A : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun j => 2*j+1)
      (fun i f j => f (j+j/(f (i+1)-1)))
  let ps : List (ℕ × ℕ) := [(0, 0),(2, 1),(4, 2),(8, 5),(12, 8),(15, 11),(17, 12),(26, 21),
      (28, 22),(34, 28),(37, 32),(45, 39),(48, 43),(52, 47),(58, 53),(68, 65),
      (74, 71),(79, 79),(82, 81),(86, 86),(89, 89),(94, 96),(99, 102),(101, 103),
      (105, 107),(116, 121),(119, 123),(135, 147),(137, 149),(140, 154),(142, 155),(148, 163),
      (150, 165),(153, 168),(155, 170),(158, 173),(163, 182),(166, 184),(177, 200),(181, 205),
      (184, 208),(186, 210),(200, 231),(204, 236),(210, 245),(214, 249),(216, 250),(220, 257),
      (226, 264),(228, 266),(231, 273),(245, 294),(247, 295),(255, 305),(264, 320),(270, 327),
      (282, 344),(285, 347),(288, 352),(291, 354),(297, 368),(299, 369),(303, 375),(308, 380),
      (321, 401),(332, 415),(343, 431),(350, 441),(364, 464),(367, 469),(369, 470),(378, 483),
      (386, 495),(394, 506),(398, 512),(401, 516),(403, 518),(405, 520),(420, 543),(433, 567),
      (435, 568),(440, 575),(445, 581),(454, 599),(463, 610),(467, 614),(480, 632),(484, 641),
      (489, 648),(506, 672),(514, 684),(516, 688),(524, 700),(530, 709),(534, 714),(547, 740),
      (552, 747),(556, 753),(561, 761),(565, 768),(567, 770),(570, 774),(591, 806),(602, 827),
      (606, 831),(609, 833),(614, 840),(621, 856),(623, 858),(627, 863),(633, 872),(639, 882),
      (644, 890),(647, 896),(668, 931),(679, 945),(690, 961),(705, 985),(709, 994),(711, 995),
      (731, 1029),(740, 1045),(750, 1061),(759, 1072),(764, 1079),(780, 1110),(782, 1111),(791, 1124),
      (795, 1127),(798, 1131),(809, 1155),(820, 1174),(832, 1195),(836, 1199),(840, 1205),(851, 1223),
      (854, 1226),(862, 1239),(869, 1250),(872, 1255),(874, 1258),(880, 1265),(889, 1281),(899, 1300),
      (908, 1316),(918, 1328),(921, 1334),(926, 1345),(930, 1351),(938, 1362),(940, 1365),(942, 1370),
      (957, 1394),(966, 1412),(974, 1425),(976, 1429),(984, 1439),(1000, 1471),(1002, 1472),(1005, 1478),
      (1014, 1496),(1017, 1499),(1020, 1505),(1022, 1510),(1024, 1512),(1028, 1519),(1030, 1520),(1038, 1535),
      (1060, 1570),(1068, 1580),(1072, 1589),(1075, 1591),(1086, 1610),(1094, 1625),(1097, 1631),(1102, 1635),
      (1114, 1664),(1116, 1666),(1124, 1678),(1127, 1681),(1135, 1691),(1140, 1699),(1150, 1719),(1154, 1727),
      (1161, 1740),(1163, 1743),(1167, 1751),(1170, 1755),(1176, 1764),(1178, 1766),(1183, 1775),(1188, 1787),
      (1192, 1792),(1206, 1818),(1208, 1820),(1213, 1829),(1223, 1848),(1239, 1874),(1248, 1890),(1250, 1895),
      (1253, 1898),(1258, 1904),(1260, 1906),(1269, 1923),(1272, 1930),(1278, 1940),(1282, 1946),(1296, 1972),
      (1298, 1974),(1309, 1993),(1326, 2023),(1330, 2027),(1338, 2044),(1345, 2053),(1371, 2101),(1376, 2108),
      (1381, 2118),(1390, 2133),(1408, 2168),(1411, 2171),(1419, 2186),(1426, 2196),(1432, 2207),(1436, 2213),
      (1445, 2224),(1452, 2240),(1458, 2252),(1462, 2255),(1476, 2282),(1479, 2287),(1482, 2290),(1485, 2300),
      (1488, 2305),(1490, 2308),(1504, 2339),(1514, 2352),(1519, 2363),(1524, 2368),(1528, 2374),(1538, 2391),
      (1546, 2406),(1553, 2415),(1556, 2420),(1558, 2423),(1563, 2433),(1569, 2448),(1571, 2452),(1575, 2458),
      (1586, 2480),(1600, 2501),(1620, 2531),(1626, 2538),(1628, 2539),(1632, 2543),(1640, 2563),(1647, 2578),
      (1650, 2581),(1667, 2612),(1678, 2636),(1700, 2674),(1711, 2699),(1732, 2731),(1734, 2732),(1738, 2738),
      (1740, 2741),(1753, 2769),(1766, 2795),(1770, 2804),(1776, 2819),(1783, 2826),(1785, 2828),(1791, 2836),
      (1797, 2847),(1802, 2854),(1808, 2868),(1811, 2870),(1814, 2875),(1826, 2898),(1830, 2905),(1841, 2924),
      (1843, 2927),(1859, 2961),(1888, 3014),(1892, 3024),(1894, 3025),(1899, 3031),(1908, 3047),(1916, 3066),
      (1927, 3082),(1934, 3098),(1938, 3103),(1946, 3119),(1949, 3124),(1951, 3126),(1954, 3129),(1958, 3136),
      (1964, 3145),(1971, 3161),(1977, 3169),(1986, 3192),(1988, 3193),(1991, 3199),(1996, 3210),(2002, 3221),
      (2009, 3227),(2020, 3246),(2027, 3263),(2032, 3271),(2034, 3276),(2038, 3284),(2042, 3287),(2048, 3295),
      (2075, 3350),(2079, 3358),(2096, 3392),(2110, 3414),(2112, 3418),(2117, 3430),(2121, 3435),(2128, 3455),
      (2139, 3470),(2141, 3472),(2147, 3481),(2158, 3502),(2163, 3508),(2166, 3512),(2175, 3529),(2184, 3542),
      (2186, 3551),(2196, 3568),(2201, 3575),(2203, 3578),(2208, 3588),(2217, 3602),(2231, 3626),(2242, 3652),
      (2244, 3654),(2246, 3655),(2258, 3682),(2266, 3694),(2271, 3704),(2280, 3728),(2284, 3733),(2291, 3745),
      (2297, 3754),(2302, 3764),(2308, 3771),(2312, 3781),(2318, 3798),(2328, 3813),(2360, 3865),(2364, 3878),
      (2366, 3882),(2370, 3890),(2372, 3892),(2379, 3903),(2383, 3908),(2394, 3927),(2396, 3928),(2426, 3992),
      (2430, 3995),(2433, 4002),(2446, 4030),(2461, 4055),(2468, 4067),(2478, 4095),(2485, 4106),(2487, 4107),
      (2492, 4118),(2494, 4121),(2497, 4123),(2506, 4138),(2514, 4151),(2522, 4169),(2531, 4186),(2542, 4202),
      (2548, 4214),(2572, 4261),(2575, 4265),(2578, 4270),(2580, 4274),(2589, 4295),(2593, 4303),(2612, 4334),
      (2626, 4361),(2630, 4369),(2637, 4382),(2670, 4449),(2673, 4453),(2678, 4459),(2684, 4474),(2686, 4480),
      (2689, 4484),(2692, 4487),(2698, 4501),(2702, 4505),(2704, 4506),(2706, 4510),(2710, 4515),(2718, 4533),
      (2720, 4534),(2732, 4555),(2740, 4569),(2747, 4579),(2758, 4599),(2764, 4615),(2774, 4634),(2777, 4638),
      (2784, 4652),(2787, 4660),(2790, 4670),(2794, 4678),(2797, 4681),(2803, 4688),(2827, 4739),(2852, 4800),
      (2855, 4804),(2859, 4809),(2861, 4811),(2866, 4820),(2872, 4831),(2874, 4832),(2883, 4848),(2896, 4867),
      (2900, 4880),(2905, 4886),(2918, 4914),(2922, 4919),(2925, 4922),(2932, 4935),(2934, 4937),(2937, 4943),
      (2948, 4963),(2955, 4974),(2966, 4995),(2974, 5012),(2985, 5038),(2987, 5040),(2993, 5048),(2999, 5061),
      (3004, 5068),(3010, 5079),(3018, 5090),(3022, 5094),(3034, 5129),(3043, 5145),(3050, 5157),(3054, 5166),
      (3062, 5178),(3065, 5182),(3068, 5189),(3072, 5198),(3077, 5206),(3079, 5208),(3082, 5210),(3091, 5230),
      (3093, 5231),(3103, 5248),(3112, 5273),(3115, 5283),(3140, 5329),(3144, 5335),(3148, 5342),(3150, 5346),
      (3155, 5353),(3164, 5374),(3167, 5378),(3182, 5409),(3193, 5432),(3195, 5434),(3198, 5439),(3200, 5440),
      (3213, 5471),(3222, 5486),(3230, 5503),(3243, 5525),(3246, 5530),(3253, 5541),(3266, 5563),(3270, 5572),
      (3274, 5577),(3285, 5600),(3301, 5639),(3307, 5649),(3309, 5651),(3318, 5665),(3320, 5667),(3328, 5684),
      (3332, 5688),(3348, 5720),(3350, 5726),(3355, 5733),(3375, 5770),(3377, 5773),(3382, 5786),(3384, 5787),
      (3392, 5801),(3396, 5812),(3398, 5814),(3402, 5819),(3422, 5861),(3426, 5867),(3428, 5870),(3434, 5888),
      (3442, 5903),(3446, 5908),(3466, 5950),(3468, 5951),(3481, 5986),(3483, 5990),(3490, 6006),(3495, 6014),
      (3522, 6062),(3526, 6069),(3529, 6071),(3535, 6083),(3540, 6091),(3547, 6102),(3552, 6112),(3554, 6113),
      (3565, 6137),(3587, 6179),(3590, 6181),(3606, 6214),(3615, 6232),(3617, 6239),(3624, 6251),(3628, 6255),
      (3633, 6266),(3645, 6291),(3651, 6302),(3660, 6323),(3662, 6326),(3669, 6339),(3675, 6353),(3684, 6374),
      (3688, 6384),(3694, 6392),(3696, 6398),(3717, 6437),(3728, 6458),(3736, 6466),(3742, 6475),(3748, 6487),
      (3756, 6507),(3774, 6547),(3796, 6595),(3801, 6601),(3829, 6648),(3835, 6659),(3852, 6694),(3854, 6699),
      (3866, 6720),(3868, 6722),(3870, 6725),(3876, 6734),(3878, 6741),(3880, 6742),(3884, 6746),(3904, 6794),
      (3917, 6820),(3922, 6830),(3927, 6837),(3935, 6853),(3943, 6874),(3968, 6921),(3970, 6923),(3978, 6942),
      (3990, 6963),(3992, 6965),(3995, 6967),(3998, 6974),(4006, 6991),(4040, 7067),(4046, 7078),(4055, 7093),
      (4066, 7110),(4080, 7141),(4085, 7147),(4111, 7201),(4113, 7204),(4115, 7205),(4126, 7224),(4134, 7240),
      (4136, 7243),(4143, 7252),(4147, 7257),(4169, 7305),(4183, 7329),(4185, 7330),(4189, 7337),(4203, 7373),
      (4206, 7382),(4208, 7385),(4212, 7392),(4215, 7397),(4221, 7403),(4224, 7414),(4231, 7424),(4238, 7439),
      (4260, 7488),(4262, 7492),(4272, 7518),(4281, 7530),(4288, 7546),(4295, 7558),(4298, 7562),(4317, 7603),
      (4324, 7620),(4332, 7635),(4344, 7662),(4349, 7670),(4358, 7688),(4364, 7700),(4370, 7707),(4372, 7709),
      (4376, 7718),(4378, 7721),(4380, 7723),(4385, 7733),(4402, 7775),(4408, 7784),(4412, 7789),(4418, 7799),
      (4421, 7802),(4437, 7833),(4443, 7845),(4446, 7851),(4449, 7854),(4451, 7859),(4458, 7872),(4471, 7897),
      (4473, 7903),(4475, 7904),(4480, 7910),(4490, 7935),(4492, 7938),(4502, 7957),(4515, 7985),(4518, 7991),
      (4534, 8019),(4536, 8022),(4543, 8038),(4550, 8057),(4555, 8062),(4564, 8083),(4569, 8097),(4576, 8113),
      (4584, 8125),(4591, 8141),(4594, 8149),(4597, 8153),(4602, 8160),(4611, 8183),(4613, 8185),(4618, 8191)]
  have ok : ps.all (fun (p : ℕ × ℕ) => (Nat.ble (p.1 + 3) (A 566 (566+1)) && A 566 p.1 == 6*p.2+1 && A 566 (p.1+1) == 6*p.2+3)) = true := by decide +kernel +revert
  let B := ps.foldr (fun p (acc:ℕ) => (2^p.2) ||| acc) 0
  let V := ps.foldr (fun p (acc:ℕ) => (B <<< p.2) ||| acc) 0
  let E : ℕ := 2^15 ||| 2^18 ||| 2^25 ||| 2^31 ||| 2^35 ||| 2^38 ||| 2^46 ||| 2^57 ||| 2^62 ||| 2^63 ||| 2^95 ||| 2^116 ||| 2^127 ||| 2^137 ||| 2^138 ||| 2^140 ||| 2^290 ||| 2^361 ||| 2^424 ||| 2^991 ||| 2^1172
  have cov : (V ||| E) &&& (2^8192-1) = 2^8192-1 := by decide +kernel +revert
  exact finiteCover (A := A) (by intro j; rfl) (by intro i j; rfl)
    n h 566 8192 form lt ps ok cov

theorem main : H1 → H2 → OMA.R_oeis_a057702_R1.H1 := by
  intro c₁ c₂ n hn
  obtain ⟨pos,ev,fail⟩ := hn
  let h := (n-2)/6
  have form : n = 6*h+2 ∨ n = 6*h+4 ∨ n = 6*h+6 := by
    obtain ⟨r,hr⟩ := ev
    unfold h
    omega
  by_cases lo : h < 8192
  · exact (small n h form lo).resolve_left fail
  · exact (fail (big c₁ c₂ n h (le_of_not_gt lo) form)).elim

end OMA.R_oeis_a057702_R1_H1_R1
