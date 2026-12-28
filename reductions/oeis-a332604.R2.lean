import OMAStatements.S_oeis_a332604

-- Credit: @bjquinn using Codex (GPT-6).
-- Source: https://oeis.org/A332603 and https://oeis.org/A332604
-- Grytczuk, Kordulewski and Niewiadomski's process. Statement by @mradon1337.
-- The initial run certificates below are from @Cameron-Lyons, A332604.R1
-- (PR #333472). The two hypotheses and the continuation argument are new here.
-- See @bobjones523's A332604 note #3210073 for separation of long blockers
-- near an endpoint. Here the end of the *smaller* witness bounds the next
-- period. This lets a prefix certificate protect an entire doubling interval.

namespace OMA.R_oeis_a332604_R2

open OMA.S_oeis_a332604

/-!
At times 100, 200, 400, ... inspect only the first four fifths of the
word (rounding relative to the number of insertions). Three distinct
cuts in its first quarter, legal in this prefix, suffice to protect
every square-free continuation up to twice the checkpoint time.
Two witnesses outside the prefix must have different periods. For
p < q and the p-square starting at s, we prove s + 2p ≤ q + m.
This uses the endpoint, even when s is well away from the left edge.

H1 tests these short prefixes only at the checkpoints.
H2 concerns changes made by successful moves only. It gives no move
at a stopped state. Neither hypothesis requires a bound on periods.
-/

def H1 : Prop := ∀ r : ℕ, ∀ w : List ℕ,
  let m := 20 * 2^r
  run (5*m) = some w →
  ∃ i j k a b c : ℕ, i < j ∧ j < k ∧ k ≤ m ∧
    a ∈ [1,2,3] ∧ b ∈ [1,2,3] ∧ c ∈ [1,2,3] ∧
    SqFree ((w.take (4*m)).insertIdx i a) ∧
    SqFree ((w.take (4*m)).insertIdx j b) ∧
    SqFree ((w.take (4*m)).insertIdx k c)

def H2 : Prop := ∀ r n : ℕ, ∀ w v : List ℕ,
  let m := 20 * 2^r
  5*m ≤ n → n+1 < 10*m → run n = some w → step w = some v →
  v.take (4*m) = w.take (4*m)

lemma agree_slice {u v : List ℕ} {a p : ℕ}
    (h : ∀ t, a ≤ t → t < a+p → u[t]? = v[t]?) :
    (u.drop a).take p = (v.drop a).take p := by
  apply List.ext_getElem?
  intro k
  by_cases l : k < p
  · rw [List.getElem?_take_of_lt l, List.getElem?_take_of_lt l,
        List.getElem?_drop, List.getElem?_drop]
    exact h _ (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

lemma no_echo {w : List ℕ} (hw : SqFree w) {a p : ℕ}
    (pos : 0 < p) (bound : a+2*p ≤ w.length)
    (same : ∀ k < p, w[a+k]? = w[a+p+k]?) : False := by
  apply hw a (by omega) p (by omega) pos bound
  apply List.ext_getElem?
  intro k
  by_cases h : k < p
  · rw [List.getElem?_take_of_lt h, List.getElem?_take_of_lt h,
        List.getElem?_drop, List.getElem?_drop, same k h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

lemma prefix_agree {w : List ℕ} {i c m t : ℕ} (hi : i ≤ m)
    (hm : 4*m ≤ w.length) (ht : t < 4*m+1) :
    (w.insertIdx i c)[t]? = ((w.take (4*m)).insertIdx i c)[t]? := by
  rcases lt_trichotomy t i with h|h|h
  · rw [List.getElem?_insertIdx_of_lt h, List.getElem?_insertIdx_of_lt h,
        List.getElem?_take_of_lt (by omega)]
  · subst t
    rw [List.getElem?_insertIdx_self, List.getElem?_insertIdx_self,
        if_pos (by omega), if_pos (by simp; omega)]
  · rw [List.getElem?_insertIdx_of_gt h, List.getElem?_insertIdx_of_gt h,
        List.getElem?_take_of_lt (by omega)]

/-- A prefix-legal trial that fails later produces two matches in the old
word. Its inserted letter has a twin, and the following letters agree
up to the midpoint. -/
lemma remote {w : List ℕ} {i c m : ℕ} (hi : i ≤ m)
    (hm : 4*m ≤ w.length) (hw : SqFree w)
    (localOK : SqFree ((w.take (4*m)).insertIdx i c))
    (bad : ¬SqFree (w.insertIdx i c)) :
    ∃ s p : ℕ, s ≤ i ∧ 4*m+1 < s+2*p ∧ s+2*p ≤ w.length+1 ∧
    w[i+p-1]? = some c ∧ (0 < i → w[i-1]? ≠ some c) ∧
    ∀ t : ℕ, i ≤ t → t+1 < s+p → w[t]? = w[t+p]? := by
  have hiw : i ≤ w.length := by omega
  have hz := List.length_insertIdx_of_le_length hiw c
  have hu : ((w.take (4*m)).insertIdx i c).length = 4*m+1 := by
    rw [List.length_insertIdx_of_le_length (by simp; omega), List.length_take, min_eq_left hm]
  unfold SqFree at bad
  push Not at bad
  obtain ⟨s,_,p,_,hp,fit,eq⟩ := bad
  have matchAt : ∀ t, s ≤ t → t < s+p →
      (w.insertIdx i c)[t]? = (w.insertIdx i c)[t+p]? := by
    intro t lo up
    have h := congrArg (fun u : List ℕ => u[t-s]?) eq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_drop, List.getElem?_drop,
        show s+(t-s)=t by omega, show s+p+(t-s)=t+p by omega] at h
    exact h
  have hs : s ≤ i := by
    by_contra! gt
    refine no_echo hw (a:=s-1) hp (by omega) ?_
    intro k hk
    have h := matchAt (s+k) (by omega) (by omega)
    rw [List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_gt (by omega),
        show s+k-1 = s-1+k by omega, show s+k+p-1 = s-1+p+k by omega] at h
    exact h
  have long : 4*m+1 < s+2*p := by
    by_contra! h
    apply localOK s (by omega) p (by omega) hp (by omega)
    rw [← agree_slice (u:=w.insertIdx i c) (a:=s) (p:=p)
        (v:=(w.take (4*m)).insertIdx i c) (fun t _ ht => prefix_agree hi hm (by omega)),
        ← agree_slice (u:=w.insertIdx i c) (a:=s+p) (p:=p)
        (v:=(w.take (4*m)).insertIdx i c) (fun t _ ht => prefix_agree hi hm (by omega)), eq]
  refine ⟨s,p,hs,long,by omega,?_,?_,?_⟩
  · have h := matchAt i (by omega) (by omega)
    rw [List.getElem?_insertIdx_self, if_pos hiw,
        List.getElem?_insertIdx_of_gt (by omega)] at h
    exact h.symm
  · intro pos eqc
    refine no_echo localOK (a:=i-1) (p:=1) (by omega) (by omega) ?_
    intro k hk
    rw [show i-1+k=i-1 by omega, show i-1+1+k=i by omega,
        List.getElem?_insertIdx_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_insertIdx_self, if_pos (by simp; omega), eqc]
  · intro t lo up
    have h := matchAt (t+1) (by omega) up
    rw [List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_gt (by omega),
        show t+1+p-1=t+p by omega] at h
    exact h

/-- If the witnesses have different periods p < q, the whole p-square
must end by q + m. Otherwise their matches beyond the two cuts overlap
in at least q-p letters, giving a square in the unmodified word. -/
lemma separated {w : List ℕ} (hw : SqFree w) {s p a q m : ℕ}
    (lt : p < q) (large : m < p) (fit : a+2*q ≤ w.length+1)
    (one : ∀ t : ℕ, m ≤ t → t+1 < s+p → w[t]? = w[t+p]?)
    (two : ∀ t : ℕ, m ≤ t → t+1 < a+q → w[t]? = w[t+q]?) :
    s+2*p ≤ q+m := by
  by_contra! h
  refine no_echo hw (a:=m+p) (p:=q-p) (by omega) (by omega) ?_
  intro k hk
  have e₁ := one (m+k) (by omega) (by omega)
  have e₂ := two (m+k) (by omega) (by omega)
  rw [show m+p+k=m+k+p by omega, show m+p+(q-p)+k=m+k+q by omega]
  exact e₁.symm.trans e₂

lemma distinct_period {w : List ℕ} {i j m s p q b : ℕ}
    (ij : i < j) (jm : j ≤ m) (long : 4*m+1 < s+2*p)
    (left : ∀ t : ℕ, i ≤ t → t+1 < s+p → w[t]? = w[t+p]?)
    (right : w[j+q-1]? = some b) (diff : 0 < j → w[j-1]? ≠ some b) :
    p ≠ q := by
  intro h
  subst q
  apply diff (by omega)
  rw [left (j-1) (by omega) (by omega), show j-1+p=j+p-1 by omega, right]

lemma triple {w : List ℕ} (hw : SqFree w) {m i j k a b c : ℕ}
    (len : 4*m ≤ w.length) (bound : w.length ≤ 10*m)
    (ij : i < j) (jk : j < k) (km : k ≤ m)
    (A : SqFree ((w.take (4*m)).insertIdx i a))
    (B : SqFree ((w.take (4*m)).insertIdx j b))
    (C : SqFree ((w.take (4*m)).insertIdx k c)) :
    SqFree (w.insertIdx i a) ∨ SqFree (w.insertIdx j b) ∨ SqFree (w.insertIdx k c) := by
  by_contra! bad
  obtain ⟨s,p,si,sp,fp,_,_,E⟩ := remote (by omega) len hw A bad.1
  obtain ⟨t,q,tj,tq,fq,y,dy,F⟩ := remote (by omega) len hw B bad.2.1
  obtain ⟨u,r,uk,ur,fr,z,dz,G⟩ := remote km len hw C bad.2.2
  have pq := distinct_period (m:=m) ij (by omega) sp E y dy
  have pr := distinct_period (ij.trans jk) km sp E z dz
  have qr := distinct_period jk km tq F z dz
  have P := fun l : ℕ => fun (h : m ≤ l) => E l (by omega)
  have Q := fun l : ℕ => fun (h : m ≤ l) => F l (by omega)
  have R := fun l : ℕ => fun (h : m ≤ l) => G l (by omega)
  have pq' := fun h : p < q => separated (m:=m) hw h (by omega) fq P Q
  have qp' := fun h : q < p => separated (m:=m) hw h (by omega) fp Q P
  have pr' := fun h : p < r => separated (m:=m) hw h (by omega) fr P R
  have rp' := fun h : r < p => separated (m:=m) hw h (by omega) fp R P
  have qr' := fun h : q < r => separated (m:=m) hw h (by omega) fr Q R
  have rq' := fun h : r < q => separated (m:=m) hw h (by omega) fq R Q
  rcases lt_or_gt_of_ne pq with h|h
  · have x := pq' h
    rcases lt_or_gt_of_ne qr with l|l
    · have y' := qr' l; omega
    · rcases lt_or_gt_of_ne pr with g|g
      · have y' := pr' g; have z' := rq' l; omega
      · have y' := rp' g; omega
  · have x := qp' h
    rcases lt_or_gt_of_ne pr with l|l
    · have y' := pr' l; omega
    · rcases lt_or_gt_of_ne qr with g|g
      · have y' := qr' g; have z' := rp' l; omega
      · have y' := rq' g; omega

-- Credit: @Cameron-Lyons (A332604.R1, PR #333472), initial certificates through step 100.
lemma inside (a : List ℕ) (j i p : ℕ) (h : i + p ≤ j) :
    ((a.take j).drop i).take p = (a.drop i).take p := by
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]

/-- A witness for every earlier rejected candidate specifies its
square's starting index and period. -/
lemma skip (cert : List (ℕ × ℕ)) {xs : List (List ℕ)} {y : List ℕ} (hy : SqFree y)
    (first : xs[cert.length]? = some y)
    (bad : ∀ k < cert.length,
      let z := xs[k]?.getD []
      let t := cert[k]?.getD (0,0)
      0 < t.2 ∧ t.1 + 2*t.2 ≤ z.length ∧
        (z.drop t.1).take t.2 = (z.drop (t.1+t.2)).take t.2) :
    (xs.find? fun v => decide (SqFree v)) = some y := by
  induction cert generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at first
    | cons x xs =>
      have h : x = y := by simpa using first
      subst x
      simp only [List.find?_cons, decide_eq_true hy]
  | cons t tail ih =>
    cases xs with
    | nil => simp at first
    | cons x xs =>
      have h : ¬ SqFree x := by
        intro free
        have b := bad 0 (by simp)
        change 0 < t.2 ∧ t.1 + 2*t.2 ≤ x.length ∧
          (x.drop t.1).take t.2 = (x.drop (t.1+t.2)).take t.2 at b
        exact free t.1 (by omega) t.2 (by omega) b.1 b.2.1 b.2.2
      simp only [List.find?_cons, decide_eq_false h]
      exact ih (xs := xs) (by simpa using first)
        (fun k hk => bad (k+1) (by simpa using hk))

/-- To certify an accepted candidate, only check the suffix squares
ending past the common initial segment. -/
lemma advance {n : ℕ} {w : List ℕ} (hw : run n = some w ∧ SqFree w)
    (y : List ℕ) (j : ℕ) (cert : List (ℕ × ℕ))
    (check : (cands w)[cert.length]? = some y ∧
      (∀ k < cert.length,
        let z := (cands w)[k]?.getD []
        let t := cert[k]?.getD (0,0)
        0 < t.2 ∧ t.1 + 2*t.2 ≤ z.length ∧
        (z.drop t.1).take t.2 = (z.drop (t.1+t.2)).take t.2) ∧
      j ≤ w.length ∧ w.take j = y.take j ∧
      ∀ b < y.length - j, ∀ k < (y.length-b)/2,
        let p := k+1
        let i := y.length-b-2*p
        (y.drop i).take p ≠ (y.drop (i+p)).take p) :
    run (n+1) = some y ∧ SqFree y := by
  obtain ⟨first,bad,bound,pre,last⟩ := check
  have hy : SqFree y := by
    intro i hi p hp pos endp eq
    by_cases h : i + 2*p ≤ j
    · apply hw.2 i (by omega) p (by omega) pos (by omega)
      rw [← inside w j i p (by omega), ← inside w j (i+p) p (by omega),
        pre, inside y j i p (by omega), inside y j (i+p) p (by omega), eq]
    · have q := last (y.length-(i+2*p)) (by omega) (p-1) (by omega)
      dsimp only at q
      rw [show p-1+1=p by omega, show y.length-(y.length-(i+2*p))-2*p=i by omega] at q
      exact q eq
  refine ⟨?_,hy⟩
  rw [run, hw.1]
  exact skip cert hy first bad

lemma start : run 0 = some [1] ∧ SqFree [1] := by
  exact ⟨rfl, by decide⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through16 : run 16 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3] := by
  have h1 := advance start [1,2] 1 [(0,1)] (by decide +kernel)
  have h2 := advance h1 [1,2,1] 2 [] (by decide +kernel)
  have h3 := advance h2 [1,2,1,3] 3 [(2,1),(0,2)] (by decide +kernel)
  have h4 := advance h3 [1,2,1,3,1] 4 [] (by decide +kernel)
  have h5 := advance h4 [1,2,1,3,1,2] 5 [(4,1)] (by decide +kernel)
  have h6 := advance h5 [1,2,1,3,1,2,1] 6 [] (by decide +kernel)
  have h7 := advance h6 [1,2,1,3,1,2,3,1] 6 [(6,1),(4,2),(0,4),(6,1),(5,1)] (by decide +kernel)
  have h8 := advance h7 [1,2,1,3,1,2,3,1,3] 8 [(7,1),(3,3)] (by decide +kernel)
  have h9 := advance h8 [1,2,1,3,1,2,3,1,3,2] 9 [(6,2)] (by decide +kernel)
  have h10 := advance h9 [1,2,1,3,1,2,3,1,3,2,1] 10 [] (by decide +kernel)
  have h11 := advance h10 [1,2,1,3,1,2,3,1,3,2,1,2] 11 [(10,1)] (by decide +kernel)
  have h12 := advance h11 [1,2,1,3,1,2,3,1,3,2,1,2,3] 12 [(9,2),(11,1)] (by decide +kernel)
  have h13 := advance h12 [1,2,1,3,1,2,3,1,3,2,1,2,3,1] 13 [] (by decide +kernel)
  have h14 := advance h13 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2] 14 [(13,1)] (by decide +kernel)
  have h15 := advance h14 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1] 15 [] (by decide +kernel)
  exact advance h15 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3] 16 [(15,1),(13,2)] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through32 : run 32 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1] := by
  have h17 := advance through16 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1] 17 [] (by decide +kernel)
  have h18 := advance h17 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2] 18 [(17,1)] (by decide +kernel)
  have h19 := advance h18 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3] 19 [(12,4),(18,1)] (by decide +kernel)
  have h20 := advance h19 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1] 20 [] (by decide +kernel)
  have h21 := advance h20 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3] 21 [(20,1),(16,3)] (by decide +kernel)
  have h22 := advance h21 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2] 22 [(19,2)] (by decide +kernel)
  have h23 := advance h22 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1] 23 [] (by decide +kernel)
  have h24 := advance h23 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2] 24 [(23,1)] (by decide +kernel)
  have h25 := advance h24 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2] 23 [(22,2),(24,1),(0,13),(23,1),(24,1),(20,3),(23,1),(22,1)] (by decide +kernel)
  have h26 := advance h25 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1] 26 [] (by decide +kernel)
  have h27 := advance h26 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3] 27 [(26,1),(24,2)] (by decide +kernel)
  have h28 := advance h27 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1] 28 [] (by decide +kernel)
  have h29 := advance h28 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2] 29 [(28,1)] (by decide +kernel)
  have h30 := advance h29 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3] 30 [(23,4),(29,1)] (by decide +kernel)
  have h31 := advance h30 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1] 31 [] (by decide +kernel)
  exact advance h31 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1] 31 [(31,1),(27,3),(11,11),(31,1)] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through48 : run 48 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1] := by
  have h33 := advance through32 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2] 33 [(32,1)] (by decide +kernel)
  have h34 := advance h33 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3] 34 [(31,2),(33,1)] (by decide +kernel)
  have h35 := advance h34 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1] 35 [] (by decide +kernel)
  have h36 := advance h35 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2] 36 [(35,1)] (by decide +kernel)
  have h37 := advance h36 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1] 37 [] (by decide +kernel)
  have h38 := advance h37 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3] 38 [(37,1),(35,2)] (by decide +kernel)
  have h39 := advance h38 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1] 39 [] (by decide +kernel)
  have h40 := advance h39 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2] 40 [(39,1)] (by decide +kernel)
  have h41 := advance h40 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3] 41 [(34,4),(40,1)] (by decide +kernel)
  have h42 := advance h41 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1] 42 [] (by decide +kernel)
  have h43 := advance h42 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3] 43 [(42,1),(38,3)] (by decide +kernel)
  have h44 := advance h43 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2] 44 [(41,2)] (by decide +kernel)
  have h45 := advance h44 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1] 45 [] (by decide +kernel)
  have h46 := advance h45 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2] 46 [(45,1)] (by decide +kernel)
  have h47 := advance h46 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3] 47 [(44,2),(46,1)] (by decide +kernel)
  exact advance h47 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1] 48 [] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through64 : run 64 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1] := by
  have h49 := advance through48 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2] 49 [(48,1)] (by decide +kernel)
  have h50 := advance h49 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1] 50 [] (by decide +kernel)
  have h51 := advance h50 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3] 51 [(50,1),(48,2)] (by decide +kernel)
  have h52 := advance h51 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1] 52 [] (by decide +kernel)
  have h53 := advance h52 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2] 53 [(52,1)] (by decide +kernel)
  have h54 := advance h53 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3] 54 [(47,4),(53,1)] (by decide +kernel)
  have h55 := advance h54 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2] 55 [(30,13)] (by decide +kernel)
  have h56 := advance h55 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1] 56 [] (by decide +kernel)
  have h57 := advance h56 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2] 57 [(56,1)] (by decide +kernel)
  have h58 := advance h57 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3] 58 [(55,2),(57,1)] (by decide +kernel)
  have h59 := advance h58 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1] 59 [] (by decide +kernel)
  have h60 := advance h59 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2] 60 [(59,1)] (by decide +kernel)
  have h61 := advance h60 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1] 61 [] (by decide +kernel)
  have h62 := advance h61 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3] 62 [(61,1),(59,2)] (by decide +kernel)
  have h63 := advance h62 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1] 63 [] (by decide +kernel)
  exact advance h63 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1] 63 [(63,1),(43,11),(61,2),(63,1)] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through80 : run 80 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2] := by
  have h65 := advance through64 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2] 65 [(64,1)] (by decide +kernel)
  have h66 := advance h65 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3] 66 [(63,2),(65,1)] (by decide +kernel)
  have h67 := advance h66 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1] 67 [] (by decide +kernel)
  have h68 := advance h67 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,2] 68 [(67,1)] (by decide +kernel)
  have h69 := advance h68 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2] 68 [(54,8),(68,1),(64,3),(67,1),(68,1)] (by decide +kernel)
  have h70 := advance h69 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,1] 70 [] (by decide +kernel)
  have h71 := advance h70 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,1,2] 71 [(70,1)] (by decide +kernel)
  have h72 := advance h71 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2] 70 [(69,2),(71,1),(61,6),(70,1),(71,1),(67,3),(70,1),(69,1)] (by decide +kernel)
  have h73 := advance h72 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1] 73 [] (by decide +kernel)
  have h74 := advance h73 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3] 74 [(73,1),(71,2)] (by decide +kernel)
  have h75 := advance h74 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1] 75 [] (by decide +kernel)
  have h76 := advance h75 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2] 76 [(75,1)] (by decide +kernel)
  have h77 := advance h76 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3] 77 [(70,4),(76,1)] (by decide +kernel)
  have h78 := advance h77 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1] 78 [] (by decide +kernel)
  have h79 := advance h78 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3] 79 [(78,1),(74,3)] (by decide +kernel)
  exact advance h79 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2] 80 [(77,2)] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma through96 : run 96 = some [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2] ∧ SqFree [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2] := by
  have h81 := advance through80 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1] 81 [] (by decide +kernel)
  have h82 := advance h81 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2] 82 [(81,1)] (by decide +kernel)
  have h83 := advance h82 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3] 83 [(80,2),(82,1)] (by decide +kernel)
  have h84 := advance h83 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1] 84 [] (by decide +kernel)
  have h85 := advance h84 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2] 85 [(84,1)] (by decide +kernel)
  have h86 := advance h85 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1] 86 [] (by decide +kernel)
  have h87 := advance h86 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3] 87 [(86,1),(84,2)] (by decide +kernel)
  have h88 := advance h87 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1] 88 [] (by decide +kernel)
  have h89 := advance h88 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2] 89 [(88,1)] (by decide +kernel)
  have h90 := advance h89 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3] 90 [(83,4),(89,1)] (by decide +kernel)
  have h91 := advance h90 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1] 91 [] (by decide +kernel)
  have h92 := advance h91 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3] 92 [(91,1),(87,3)] (by decide +kernel)
  have h93 := advance h92 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2] 93 [(90,2)] (by decide +kernel)
  have h94 := advance h93 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3] 94 [(69,13),(93,1)] (by decide +kernel)
  have h95 := advance h94 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1] 95 [] (by decide +kernel)
  exact advance h95 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2] 96 [(95,1)] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma seed : run 100 ≠ none := by
  have h97 := advance through96 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1] 97 [] (by decide +kernel)
  have h98 := advance h97 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3] 98 [(97,1),(95,2)] (by decide +kernel)
  have h99 := advance h98 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1] 99 [] (by decide +kernel)
  have h100 := advance h99 [1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2,1,2,3,1,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,1,3,2,3,1,2,1,3,1,2] 100 [(99,1)] (by decide +kernel)
  rw [h100.1]
  exact Option.some_ne_none _

lemma ins_form {w : List ℕ} {i : ℕ} (c : ℕ) (hi : i ≤ w.length) :
    w.insertIdx i c = w.take i ++ [c] ++ w.drop i := by
  induction w generalizing i with
  | nil => simp at hi; simp [hi]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih (by simpa using hi)]

lemma legal_move {w : List ℕ} {i c : ℕ} (iok : i ≤ w.length)
    (cok : c ∈ [1,2,3]) (good : SqFree (w.insertIdx i c)) :
    step w ≠ none := by
  have mem : w.insertIdx i c ∈ cands w := by
    refine List.mem_flatMap.mpr ⟨w.length-i, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨c,cok,by rw [show w.length-(w.length-i)=i by omega,
      ins_form c iok]⟩
  intro bad
  exact List.find?_eq_none.mp bad _ mem (decide_eq_true good)

lemma valid {n : ℕ} {w : List ℕ} (h : run n = some w) :
    SqFree w ∧ w.length = n+1 := by
  induction n generalizing w with
  | zero =>
    simp only [run, Option.some.injEq] at h
    subst w
    exact ⟨by decide, rfl⟩
  | succ n ih =>
    rw [run] at h
    cases hr : run n with
    | none => simp [hr] at h
    | some v =>
      have hstep : step v = some w := by simpa [hr] using h
      have length := (ih hr).2
      unfold step at hstep
      have ok := List.find?_some hstep
      refine ⟨of_decide_eq_true ok, ?_⟩
      obtain ⟨k, _, mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hstep)
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp mem
      simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_nil]
      omega

lemma checkpoint (stable : H2) (r : ℕ) :
    let m := 20 * 2^r
    ∀ n : ℕ, ∀ w, 5*m ≤ n → n < 10*m → run n = some w →
    ∃ u, run (5*m) = some u ∧ w.take (4*m) = u.take (4*m) := by
  let m := 20 * 2^r
  change ∀ n : ℕ, ∀ w, 5*m ≤ n → n < 10*m → run n = some w →
    ∃ u, run (5*m) = some u ∧ w.take (4*m) = u.take (4*m)
  intro n
  induction n with
  | zero =>
    intro w lo hi
    omega
  | succ n ih =>
    intro w lo hi h
    by_cases atStart : 5*m = n+1
    · exact ⟨w,by rwa [atStart],rfl⟩
    rw [run] at h
    cases hr : run n with
    | none => simp [hr] at h
    | some v =>
      have hv : step v = some w := by simpa [hr] using h
      obtain ⟨u, hu, eq⟩ := ih v (by omega) (by omega) hr
      exact ⟨u,hu,(stable r n v w (show 5*m ≤ n by omega) hi hr hv).trans eq⟩

lemma interval {n : ℕ} (hn : 100 ≤ n) :
    ∃ r : ℕ, 5*(20*2^r) ≤ n ∧ n < 10*(20*2^r) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ n _ ih =>
    obtain ⟨r,lo,hi⟩ := ih
    by_cases h : n+1 < 10*(20*2^r)
    · exact ⟨r, by omega, h⟩
    · refine ⟨r+1, ?_⟩
      rw [pow_succ]
      omega

lemma protected_step (supply : H1) (stable : H2) (n : ℕ)
    (hn : 100 ≤ n) (w : List ℕ) (reached : run n = some w) : step w ≠ none := by
  obtain ⟨r,lo,hi⟩ := interval hn
  obtain ⟨u,hu,eq⟩ := checkpoint stable r n w lo hi reached
  obtain ⟨i,j,k,a,b,c,ij,jk,km,ca,cb,cc,A,B,C⟩ := supply r u hu
  obtain ⟨hw,len⟩ := valid reached
  rw [← eq] at A B C
  rcases triple (m:=20*2^r) hw (by omega) (by omega) ij jk km A B C with good|good|good
  · exact legal_move (by omega) ca good
  · exact legal_move (by omega) cb good
  · exact legal_move (by omega) cc good

lemma persists {n : ℕ} (h : run n = none) (k : ℕ) : run (n+k) = none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [show n+k.succ=n+k+1 by omega,run,ih]; rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332604.main := by
  intro supply stable n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    by_cases h : 100 ≤ n
    · rw [run]
      cases e : run n with
      | none => exact (ih e).elim
      | some w => exact protected_step supply stable n h w e
    · intro stop
      apply seed
      simpa only [show n+1+(100-(n+1))=100 by omega] using persists stop (100-(n+1))

end OMA.R_oeis_a332604_R2
