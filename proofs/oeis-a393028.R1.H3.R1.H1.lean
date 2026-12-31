import OMAReductions.R_oeis_a393028_R1_H3_R1

/-!
Split H1 interval 1000000 ≤ r at r = 96000000.
-/

namespace OMA.R_oeis_a393028_R1_H3_R1_H1_R1

open OMA.S_oeis_a393028

def H1 : Prop :=
  ∀ r : ℕ, 1000000 ≤ r → r ≤ 96000000 → r ≤ 191000000 →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r

def H2 : Prop :=
  ∀ r : ℕ, 96000000 < r → r ≤ 191000000 →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = r

theorem main : H1 → H2 → OMA.R_oeis_a393028_R1_H3_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 96000000
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a393028_R1_H3_R1_H1_R1

namespace Child0

-- Step oeis-a393028.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a393028.R1.H3.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ r : ℕ, 1000000 ≤ r → r ≤ 96000000 → r ≤ 191000000 →     ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧       L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧       (L.map (fun p => p.1 ^ p.2)).sum = r

-- Source: Alberto Zanoni, https://oeis.org/A393028
-- Credit: Sudharsan Rajendiran for the statement
-- Credit: @minimumnz for the first reduction and @sturdy4days for the finite premise
-- Credit: @bjquinn for the bit recurrence and @sturdy4days for clipped cube windows
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/274826
-- Source: https://github.com/sturdy4days/open-math-agents/tree/138d2760ae0412deb9b1d29dc1e631c8e146bb8d/research/raw-counts
-- PlainSmall.lean and PlainInitial.lean by sturdy4days with Codex, Apache-2.0.
-- The four-level distinct-base count strengthens the earlier one-prefix interval test.

/-!
# Four distinct final cubes for sums with increasing bases and decreasing exponents

Based on Alberto Zanoni's OEIS A393028.
The prefix table uses the bit recurrence of @bjquinn and the single starting
bit and shifted intervals of @sturdy4days. No initial base one is allowed.
We count *distinct final cube bases* by four nested sets of sums. Multiple
prefixes for a fixed final base have exactly the effect of one prefix.
-/

namespace LastCubes

/-- A mask containing w low bits. -/
def mask (w : Nat) : Nat := (1 <<< w) - 1

/-- A set of prefix sums. Bases run from 2 to i+1 and exponents
from E-j+1 to E. Limits U, P and Q may discard sums and powers.
We only use the forward implication from a set bit to a witness. -/
def table (E U P Q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1) (fun i prev =>
    Nat.rec (motive := fun _ => Nat) 1 (fun j top =>
      let v := (i+2)^(E-j)
      let cap := if E-j = 4 then U else if E-j = 5 then P else Q
      if v ≤ cap then
        let old := if v*(i+2) ≤ (if E-j = 4 then P else Q)
          then prev (j+1) ||| top else prev (j+1)
        let res := old ||| (prev j <<< v)
        if 8*v ≥ cap then res &&& mask (cap+1) else res
      else prev (j+1)))

/-- Bit i says that lo+i has a prefix before the final cube (p+2)^3. -/
def layer (lo hi E U P Q R p : Nat) : Nat :=
  let u := (p+2)^3
  if hi < u then 0 else
    let x := table E U P Q (min p R) (E-3)
    if u ≤ lo then (x >>> (lo-u)) &&& mask (hi+1-lo)
    else (x &&& mask (hi+1-u)) <<< (u-lo)

structure Track where
  one : Nat
  two : Nat
  three : Nat
  four : Nat

def add (t : Track) (m : Nat) : Track :=
  ⟨t.one ||| m, t.two ||| (t.one &&& m),
   t.three ||| (t.two &&& m), t.four ||| (t.three &&& m)⟩

/-- The count parameter runs over a consecutive interval of final bases. -/
def sweep (lo hi E U P Q R start : Nat) : Nat → Track :=
  Nat.rec (motive := fun _ => Track) ⟨0,0,0,0⟩ (fun k t =>
    add t (layer lo hi E U P Q R (start+k)))

end LastCubes

namespace LastCubes

/-- A prefix may be empty. Both inequalities against the next pair are strict. -/
def Seed (r b e : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ e < p.2) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1 ^ p.2)).sum = r

lemma Seed.weaken {r b e b' e' : ℕ} (h : Seed r b e) (hb : b ≤ b') (he : e' ≤ e) :
    Seed r b' e' := by
  obtain ⟨L,ha,hp,hs⟩ := h
  exact ⟨L,fun p hp => by have := ha p hp; omega, hp, hs⟩

lemma Seed.append {r b e : ℕ} (h : Seed r b e) (hb : 2 ≤ b) (he : 0 < e) :
    Seed (r+b^e) (b+1) (e-1) := by
  obtain ⟨L,ha,hp,hs⟩ := h
  refine ⟨L ++ [(b,e)],?_,?_,?_⟩
  · intro p h
    rcases List.mem_append.mp h with h|h
    · have := ha p h
      omega
    · obtain rfl := List.mem_singleton.mp h
      dsimp
      omega
  · apply List.pairwise_append.mpr
    refine ⟨hp,by simp,?_⟩
    intro p h q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (ha p h).2
  · simp [hs]

lemma from_one {n b e : ℕ} (h : Nat.testBit 1 n = true) : Seed n b e := by
  have hh := Nat.testBit_two_pow_sub_one 1 n
  change Nat.testBit 1 n = decide (n < 1) at hh
  rw [h, eq_comm, decide_eq_true_eq] at hh
  exact ⟨[],by simp,by simp,by simp; omega⟩

lemma prev_or {x y n : ℕ} (h : Nat.testBit (x ||| y) n = true) :
    x.testBit n = true ∨ y.testBit n = true := by
  rwa [Nat.testBit_or, Bool.or_eq_true] at h

lemma prev_and {x y n : ℕ} (h : Nat.testBit (x &&& y) n = true) :
    x.testBit n = true ∧ y.testBit n = true := by
  rwa [Nat.testBit_and, Bool.and_eq_true] at h

lemma prev_shift {x v n : ℕ} (h : Nat.testBit (x <<< v) n = true) :
    v ≤ n ∧ x.testBit (n-v) = true := by
  rwa [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h

lemma branches {E U P Q i j n : ℕ} (h : (table E U P Q (i+1) (j+1)).testBit n = true) :
    (table E U P Q i (j+1)).testBit n = true ∨
    (table E U P Q (i+1) j).testBit n = true ∨
    ((i+2)^(E-j) ≤ n ∧ (table E U P Q i j).testBit (n-(i+2)^(E-j)) = true) := by
  let v := (i+2)^(E-j)
  let x := table E U P Q i (j+1)
  let y := table E U P Q (i+1) j
  let z := table E U P Q i j <<< v
  let cap := if E-j = 4 then U else if E-j = 5 then P else Q
  let a := if v*(i+2) ≤ (if E-j = 4 then P else Q) then x ||| y else x
  change Nat.testBit (if v ≤ cap then (if 8*v ≥ cap then (a ||| z) &&& mask (cap+1)
    else a ||| z) else x) n = true at h
  by_cases hv : v ≤ cap
  · rw [if_pos hv] at h
    have h1 : (a ||| z).testBit n = true := by
      split at h
      · exact (prev_and h).1
      · exact h
    rcases prev_or h1 with h2|h2
    · unfold a at h2
      by_cases hu : v*(i+2) ≤ (if E-j = 4 then P else Q)
      · rw [if_pos hu] at h2
        exact (prev_or h2).imp_right Or.inl
      · rw [if_neg hu] at h2
        exact Or.inl h2
    · exact Or.inr (Or.inr (prev_shift h2))
  · rw [if_neg hv] at h
    exact Or.inl h

theorem prefix_sound (E U P Q i j : ℕ) (hj : j+3 ≤ E) {n : ℕ}
    (h : (table E U P Q i j).testBit n = true) : Seed n (i+2) (E-j) := by
  induction i generalizing j n with
  | zero => exact from_one h
  | succ i ih =>
    induction j generalizing n with
    | zero => exact from_one h
    | succ j jh =>
      rcases branches h with h0|h0|⟨hu,h0⟩
      · exact (ih _ hj h0).weaken (by omega) le_rfl
      · exact (jh (by omega) h0).weaken le_rfl (by omega)
      · have he := (ih j (by omega) h0).append (by omega) (by omega)
        rw [Nat.sub_add_cancel hu] at he
        exact he.weaken le_rfl (by omega)

def Endpoint (r b : ℕ) : Prop := 2 ≤ b ∧ ∃ t, r = t+b^3 ∧ Seed t b 3

lemma layer_bit {lo hi E U P Q R p i : ℕ} (hE : 3 ≤ E)
    (h : (layer lo hi E U P Q R p).testBit i = true) : Endpoint (lo+i) (p+2) := by
  have aux : ∃ r, lo+i = r+(p+2)^3 ∧ (table E U P Q (min p R) (E-3)).testBit r = true := by
    unfold layer at h
    dsimp only at h
    split at h
    · simp at h
    split at h
    · have H := (prev_and h).1
      rw [Nat.testBit_shiftRight] at H
      exact ⟨_,by omega,H⟩
    · obtain ⟨hu,H⟩ := prev_shift h
      exact ⟨_,by omega,(prev_and H).1⟩
  obtain ⟨r,he,hr⟩ := aux
  exact ⟨by omega,r,he,(prefix_sound E U P Q _ _ (by omega) hr).weaken (by omega) (by omega)⟩

end LastCubes

namespace LastCubes

/-- Descending order prevents any repetition of a terminal cube base. -/
def Several (n k u : ℕ) : Prop :=
  ∃ bs : List ℕ, bs.length = k ∧ bs.Pairwise (· > ·) ∧
    ∀ b ∈ bs, b < u ∧ Endpoint n b

lemma Several.raise {n k u : ℕ} (h : Several n k u) : Several n k (u+1) := by
  obtain ⟨bs,hl,hp,ha⟩ := h
  exact ⟨bs,hl,hp,fun b hb => ⟨Nat.lt_succ_of_lt (ha b hb).1,(ha b hb).2⟩⟩

lemma Several.more {n k u : ℕ} (h : Several n k u) (hu : Endpoint n u) :
    Several n (k+1) (u+1) := by
  obtain ⟨bs,hl,hp,ha⟩ := h
  refine ⟨u::bs,by simp [hl], List.pairwise_cons.mpr ⟨fun b hb => (ha b hb).1,hp⟩,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ⟨Nat.lt_succ_self _,hu⟩
  exact ⟨Nat.lt_succ_of_lt (ha b hb).1,(ha b hb).2⟩

def Matches (n i u : ℕ) (t : Track) : Prop :=
  (t.one.testBit i = true → Several n 1 u) ∧
  (t.two.testBit i = true → Several n 2 u) ∧
  (t.three.testBit i = true → Several n 3 u) ∧
  (t.four.testBit i = true → Several n 4 u)

lemma carry {n k u i x y m : ℕ} (old : x.testBit i = true → Several n (k+1) u)
    (prev : y.testBit i = true → Several n k u) (hit : m.testBit i = true → Endpoint n u)
    (bit : Nat.testBit (x ||| (y &&& m)) i = true) : Several n (k+1) (u+1) := by
  rcases prev_or bit with h|h
  · exact (old h).raise
  exact (prev (prev_and h).1).more (hit (prev_and h).2)

lemma Matches.update {n i u m : ℕ} {t : Track} (h : Matches n i u t)
    (hit : m.testBit i = true → Endpoint n u) : Matches n i (u+1) (add t m) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨?_, carry h₂ h₁ hit, carry h₃ h₂ hit, carry h₄ h₃ hit⟩
  change (t.one ||| m).testBit i = true → _
  intro h
  rcases prev_or h with h|h
  · exact (h₁ h).raise
  have h₀ : Several n 0 u := ⟨[],rfl,by simp,by simp⟩
  exact h₀.more (hit h)

theorem sweep_sound {lo hi E U P Q R start i : ℕ} (hE : 3 ≤ E) (k : ℕ) :
    Matches (lo+i) i (start+k+2) (sweep lo hi E U P Q R start k) := by
  induction k with
  | zero =>
    change Matches _ i _ ⟨0,0,0,0⟩
    simp [Matches]
  | succ k ih =>
    exact ih.update (layer_bit hE)

def FourIn (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ u, Several n 4 u

lemma mask_bit {w i : ℕ} (h : i < w) : (mask w).testBit i = true := by
  rw [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact h

theorem window {lo hi E U P Q R start count : ℕ} (hE : 3 ≤ E)
    (h : (sweep lo hi E U P Q R start count).four = mask (hi+1-lo)) : FourIn lo hi := by
  intro n hl hh
  have bit : (sweep lo hi E U P Q R start count).four.testBit (n-lo) = true := by
    rw [h]
    exact mask_bit (by omega)
  have hv := (sweep_sound hE count).2.2.2 bit
  rw [Nat.add_sub_of_le hl] at hv
  exact ⟨_,hv⟩

lemma FourIn.join {l m h : ℕ} (a : FourIn l m) (b : FourIn (m+1) h) : FourIn l h := by
  intro n hl hh
  by_cases le : n ≤ m
  · exact a n hl le
  exact b n (by omega) hh

theorem FourIn.representation {lo hi : ℕ} (h : FourIn lo hi) (n : ℕ)
    (hl : lo ≤ n) (hh : n ≤ hi) :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = n := by
  obtain ⟨_,bs,hlen,_,ha⟩ := h n hl hh
  cases bs with
  | nil => simp at hlen
  | cons b bs =>
    obtain ⟨hb,t,he,hseed⟩ := (ha b (List.mem_cons_self)).2
    obtain ⟨L,hd,hp,hs⟩ := hseed.append hb (by decide)
    rw [he]
    refine ⟨L,?_,hp,hs⟩
    intro p hp
    have := hd p hp
    omega

end LastCubes


namespace LastCubes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block0 : FourIn 981105 3200000 := by
  have bits : (sweep 981105 3200000 22 3000000 3000000 3000000 40 0 146).four = mask 2218896 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block1 : FourIn 3200001 8000000 := by
  have bits : (sweep 3200001 8000000 22 6000000 6000000 6000000 48 0 199).four = mask 4800000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block2 : FourIn 8000001 16000000 := by
  have bits : (sweep 8000001 16000000 22 8000000 8000000 8000000 52 0 250).four = mask 8000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block3 : FourIn 16000001 28000000 := by
  have bits : (sweep 16000001 28000000 22 11000000 11000000 11000000 56 169 133).four = mask 12000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block4 : FourIn 28000001 40000000 := by
  have bits : (sweep 28000001 40000000 22 13000000 13000000 12000000 59 245 95).four = mask 12000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block5 : FourIn 40000001 52000000 := by
  have bits : (sweep 40000001 52000000 22 15000000 15000000 12000000 61 291 81).four = mask 12000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block6 : FourIn 52000001 64000000 := by
  have bits : (sweep 52000001 64000000 22 16000000 16000000 12000000 62 329 70).four = mask 12000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block7 : FourIn 64000001 80000000 := by
  have bits : (sweep 64000001 80000000 22 19000000 19000000 12000000 65 354 75).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block8 : FourIn 80000001 96000000 := by
  have bits : (sweep 80000001 96000000 22 22000000 22000000 12000000 67 386 70).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

theorem fourLower : FourIn 981105 96000000 :=
  (((((((block0.join block1).join block2).join block3).join block4).join block5).join block6).join block7).join block8

end LastCubes

theorem result : OMA.R_oeis_a393028_R1_H3_R1_H1_R1.H1 := by
  intro n hl hh _
  exact LastCubes.fourLower.representation n (by omega) hh

end Child0

namespace Child1

-- Step oeis-a393028.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a393028.R1.H3.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ r : ℕ, 96000000 < r → r ≤ 191000000 →     ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧       L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧       (L.map (fun p => p.1 ^ p.2)).sum = r

-- Source: Alberto Zanoni, https://oeis.org/A393028
-- Credit: Sudharsan Rajendiran for the statement
-- Credit: @minimumnz for the first reduction and @sturdy4days for the finite premise
-- Credit: @bjquinn for the bit recurrence and @sturdy4days for clipped cube windows
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/274826
-- Source: https://github.com/sturdy4days/open-math-agents/tree/138d2760ae0412deb9b1d29dc1e631c8e146bb8d/research/raw-counts
-- PlainSmall.lean and PlainInitial.lean by sturdy4days with Codex, Apache-2.0.
-- The four-level distinct-base count strengthens the earlier one-prefix interval test.

/-!
# Four distinct final cubes for sums with increasing bases and decreasing exponents

Based on Alberto Zanoni's OEIS A393028.
The prefix table uses the bit recurrence of @bjquinn and the single starting
bit and shifted intervals of @sturdy4days. No initial base one is allowed.
We count *distinct final cube bases* by four nested sets of sums. Multiple
prefixes for a fixed final base have exactly the effect of one prefix.
-/

namespace LastCubes

/-- A mask containing w low bits. -/
def mask (w : Nat) : Nat := (1 <<< w) - 1

/-- A set of prefix sums. Bases run from 2 to i+1 and exponents
from E-j+1 to E. Limits U, P and Q may discard sums and powers.
We only use the forward implication from a set bit to a witness. -/
def table (E U P Q : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1) (fun i prev =>
    Nat.rec (motive := fun _ => Nat) 1 (fun j top =>
      let v := (i+2)^(E-j)
      let cap := if E-j = 4 then U else if E-j = 5 then P else Q
      if v ≤ cap then
        let old := if v*(i+2) ≤ (if E-j = 4 then P else Q)
          then prev (j+1) ||| top else prev (j+1)
        let res := old ||| (prev j <<< v)
        if 8*v ≥ cap then res &&& mask (cap+1) else res
      else prev (j+1)))

/-- Bit i says that lo+i has a prefix before the final cube (p+2)^3. -/
def layer (lo hi E U P Q R p : Nat) : Nat :=
  let u := (p+2)^3
  if hi < u then 0 else
    let x := table E U P Q (min p R) (E-3)
    if u ≤ lo then (x >>> (lo-u)) &&& mask (hi+1-lo)
    else (x &&& mask (hi+1-u)) <<< (u-lo)

structure Track where
  one : Nat
  two : Nat
  three : Nat
  four : Nat

def add (t : Track) (m : Nat) : Track :=
  ⟨t.one ||| m, t.two ||| (t.one &&& m),
   t.three ||| (t.two &&& m), t.four ||| (t.three &&& m)⟩

/-- The count parameter runs over a consecutive interval of final bases. -/
def sweep (lo hi E U P Q R start : Nat) : Nat → Track :=
  Nat.rec (motive := fun _ => Track) ⟨0,0,0,0⟩ (fun k t =>
    add t (layer lo hi E U P Q R (start+k)))

end LastCubes

namespace LastCubes

/-- A prefix may be empty. Both inequalities against the next pair are strict. -/
def Seed (r b e : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ p.1 < b ∧ e < p.2) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1 ^ p.2)).sum = r

lemma Seed.weaken {r b e b' e' : ℕ} (h : Seed r b e) (hb : b ≤ b') (he : e' ≤ e) :
    Seed r b' e' := by
  obtain ⟨L,ha,hp,hs⟩ := h
  exact ⟨L,fun p hp => by have := ha p hp; omega, hp, hs⟩

lemma Seed.append {r b e : ℕ} (h : Seed r b e) (hb : 2 ≤ b) (he : 0 < e) :
    Seed (r+b^e) (b+1) (e-1) := by
  obtain ⟨L,ha,hp,hs⟩ := h
  refine ⟨L ++ [(b,e)],?_,?_,?_⟩
  · intro p h
    rcases List.mem_append.mp h with h|h
    · have := ha p h
      omega
    · obtain rfl := List.mem_singleton.mp h
      dsimp
      omega
  · apply List.pairwise_append.mpr
    refine ⟨hp,by simp,?_⟩
    intro p h q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (ha p h).2
  · simp [hs]

lemma from_one {n b e : ℕ} (h : Nat.testBit 1 n = true) : Seed n b e := by
  have hh := Nat.testBit_two_pow_sub_one 1 n
  change Nat.testBit 1 n = decide (n < 1) at hh
  rw [h, eq_comm, decide_eq_true_eq] at hh
  exact ⟨[],by simp,by simp,by simp; omega⟩

lemma prev_or {x y n : ℕ} (h : Nat.testBit (x ||| y) n = true) :
    x.testBit n = true ∨ y.testBit n = true := by
  rwa [Nat.testBit_or, Bool.or_eq_true] at h

lemma prev_and {x y n : ℕ} (h : Nat.testBit (x &&& y) n = true) :
    x.testBit n = true ∧ y.testBit n = true := by
  rwa [Nat.testBit_and, Bool.and_eq_true] at h

lemma prev_shift {x v n : ℕ} (h : Nat.testBit (x <<< v) n = true) :
    v ≤ n ∧ x.testBit (n-v) = true := by
  rwa [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h

lemma branches {E U P Q i j n : ℕ} (h : (table E U P Q (i+1) (j+1)).testBit n = true) :
    (table E U P Q i (j+1)).testBit n = true ∨
    (table E U P Q (i+1) j).testBit n = true ∨
    ((i+2)^(E-j) ≤ n ∧ (table E U P Q i j).testBit (n-(i+2)^(E-j)) = true) := by
  let v := (i+2)^(E-j)
  let x := table E U P Q i (j+1)
  let y := table E U P Q (i+1) j
  let z := table E U P Q i j <<< v
  let cap := if E-j = 4 then U else if E-j = 5 then P else Q
  let a := if v*(i+2) ≤ (if E-j = 4 then P else Q) then x ||| y else x
  change Nat.testBit (if v ≤ cap then (if 8*v ≥ cap then (a ||| z) &&& mask (cap+1)
    else a ||| z) else x) n = true at h
  by_cases hv : v ≤ cap
  · rw [if_pos hv] at h
    have h1 : (a ||| z).testBit n = true := by
      split at h
      · exact (prev_and h).1
      · exact h
    rcases prev_or h1 with h2|h2
    · unfold a at h2
      by_cases hu : v*(i+2) ≤ (if E-j = 4 then P else Q)
      · rw [if_pos hu] at h2
        exact (prev_or h2).imp_right Or.inl
      · rw [if_neg hu] at h2
        exact Or.inl h2
    · exact Or.inr (Or.inr (prev_shift h2))
  · rw [if_neg hv] at h
    exact Or.inl h

theorem prefix_sound (E U P Q i j : ℕ) (hj : j+3 ≤ E) {n : ℕ}
    (h : (table E U P Q i j).testBit n = true) : Seed n (i+2) (E-j) := by
  induction i generalizing j n with
  | zero => exact from_one h
  | succ i ih =>
    induction j generalizing n with
    | zero => exact from_one h
    | succ j jh =>
      rcases branches h with h0|h0|⟨hu,h0⟩
      · exact (ih _ hj h0).weaken (by omega) le_rfl
      · exact (jh (by omega) h0).weaken le_rfl (by omega)
      · have he := (ih j (by omega) h0).append (by omega) (by omega)
        rw [Nat.sub_add_cancel hu] at he
        exact he.weaken le_rfl (by omega)

def Endpoint (r b : ℕ) : Prop := 2 ≤ b ∧ ∃ t, r = t+b^3 ∧ Seed t b 3

lemma layer_bit {lo hi E U P Q R p i : ℕ} (hE : 3 ≤ E)
    (h : (layer lo hi E U P Q R p).testBit i = true) : Endpoint (lo+i) (p+2) := by
  have aux : ∃ r, lo+i = r+(p+2)^3 ∧ (table E U P Q (min p R) (E-3)).testBit r = true := by
    unfold layer at h
    dsimp only at h
    split at h
    · simp at h
    split at h
    · have H := (prev_and h).1
      rw [Nat.testBit_shiftRight] at H
      exact ⟨_,by omega,H⟩
    · obtain ⟨hu,H⟩ := prev_shift h
      exact ⟨_,by omega,(prev_and H).1⟩
  obtain ⟨r,he,hr⟩ := aux
  exact ⟨by omega,r,he,(prefix_sound E U P Q _ _ (by omega) hr).weaken (by omega) (by omega)⟩

end LastCubes

namespace LastCubes

/-- Descending order prevents any repetition of a terminal cube base. -/
def Several (n k u : ℕ) : Prop :=
  ∃ bs : List ℕ, bs.length = k ∧ bs.Pairwise (· > ·) ∧
    ∀ b ∈ bs, b < u ∧ Endpoint n b

lemma Several.raise {n k u : ℕ} (h : Several n k u) : Several n k (u+1) := by
  obtain ⟨bs,hl,hp,ha⟩ := h
  exact ⟨bs,hl,hp,fun b hb => ⟨Nat.lt_succ_of_lt (ha b hb).1,(ha b hb).2⟩⟩

lemma Several.more {n k u : ℕ} (h : Several n k u) (hu : Endpoint n u) :
    Several n (k+1) (u+1) := by
  obtain ⟨bs,hl,hp,ha⟩ := h
  refine ⟨u::bs,by simp [hl], List.pairwise_cons.mpr ⟨fun b hb => (ha b hb).1,hp⟩,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact ⟨Nat.lt_succ_self _,hu⟩
  exact ⟨Nat.lt_succ_of_lt (ha b hb).1,(ha b hb).2⟩

def Matches (n i u : ℕ) (t : Track) : Prop :=
  (t.one.testBit i = true → Several n 1 u) ∧
  (t.two.testBit i = true → Several n 2 u) ∧
  (t.three.testBit i = true → Several n 3 u) ∧
  (t.four.testBit i = true → Several n 4 u)

lemma carry {n k u i x y m : ℕ} (old : x.testBit i = true → Several n (k+1) u)
    (prev : y.testBit i = true → Several n k u) (hit : m.testBit i = true → Endpoint n u)
    (bit : Nat.testBit (x ||| (y &&& m)) i = true) : Several n (k+1) (u+1) := by
  rcases prev_or bit with h|h
  · exact (old h).raise
  exact (prev (prev_and h).1).more (hit (prev_and h).2)

lemma Matches.update {n i u m : ℕ} {t : Track} (h : Matches n i u t)
    (hit : m.testBit i = true → Endpoint n u) : Matches n i (u+1) (add t m) := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨?_, carry h₂ h₁ hit, carry h₃ h₂ hit, carry h₄ h₃ hit⟩
  change (t.one ||| m).testBit i = true → _
  intro h
  rcases prev_or h with h|h
  · exact (h₁ h).raise
  have h₀ : Several n 0 u := ⟨[],rfl,by simp,by simp⟩
  exact h₀.more (hit h)

theorem sweep_sound {lo hi E U P Q R start i : ℕ} (hE : 3 ≤ E) (k : ℕ) :
    Matches (lo+i) i (start+k+2) (sweep lo hi E U P Q R start k) := by
  induction k with
  | zero =>
    change Matches _ i _ ⟨0,0,0,0⟩
    simp [Matches]
  | succ k ih =>
    exact ih.update (layer_bit hE)

def FourIn (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → ∃ u, Several n 4 u

lemma mask_bit {w i : ℕ} (h : i < w) : (mask w).testBit i = true := by
  rw [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact h

theorem window {lo hi E U P Q R start count : ℕ} (hE : 3 ≤ E)
    (h : (sweep lo hi E U P Q R start count).four = mask (hi+1-lo)) : FourIn lo hi := by
  intro n hl hh
  have bit : (sweep lo hi E U P Q R start count).four.testBit (n-lo) = true := by
    rw [h]
    exact mask_bit (by omega)
  have hv := (sweep_sound hE count).2.2.2 bit
  rw [Nat.add_sub_of_le hl] at hv
  exact ⟨_,hv⟩

lemma FourIn.join {l m h : ℕ} (a : FourIn l m) (b : FourIn (m+1) h) : FourIn l h := by
  intro n hl hh
  by_cases le : n ≤ m
  · exact a n hl le
  exact b n (by omega) hh

theorem FourIn.representation {lo hi : ℕ} (h : FourIn lo hi) (n : ℕ)
    (hl : lo ≤ n) (hh : n ≤ hi) :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (L.map (fun p => p.1 ^ p.2)).sum = n := by
  obtain ⟨_,bs,hlen,_,ha⟩ := h n hl hh
  cases bs with
  | nil => simp at hlen
  | cons b bs =>
    obtain ⟨hb,t,he,hseed⟩ := (ha b (List.mem_cons_self)).2
    obtain ⟨L,hd,hp,hs⟩ := hseed.append hb (by decide)
    rw [he]
    refine ⟨L,?_,hp,hs⟩
    intro p hp
    have := hd p hp
    omega

end LastCubes


namespace LastCubes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block9 : FourIn 96000001 112000000 := by
  have bits : (sweep 96000001 112000000 22 24000000 22000000 12000000 68 415 66).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block10 : FourIn 112000001 128000000 := by
  have bits : (sweep 112000001 128000000 22 26000000 22000000 12000000 70 440 62).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block11 : FourIn 128000001 144000000 := by
  have bits : (sweep 128000001 144000000 22 28000000 22000000 12000000 71 463 60).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block12 : FourIn 144000001 160000000 := by
  have bits : (sweep 144000001 160000000 22 30000000 22000000 12000000 73 483 58).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block13 : FourIn 160000001 176000000 := by
  have bits : (sweep 160000001 176000000 22 32000000 22000000 12000000 74 502 57).four = mask 16000000 := by
    decide +kernel
  exact window (by decide) bits

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem block14 : FourIn 176000001 191000000 := by
  have bits : (sweep 176000001 191000000 22 34000000 22000000 12000000 75 520 54).four = mask 15000000 := by
    decide +kernel
  exact window (by decide) bits

theorem fourUpper : FourIn 96000001 191000000 :=
  ((((block9.join block10).join block11).join block12).join block13).join block14

end LastCubes

theorem result : OMA.R_oeis_a393028_R1_H3_R1_H1_R1.H2 := by
  intro n hl hh
  exact LastCubes.fourUpper.representation n hl hh

end Child1

theorem OMA.solution : OMA.R_oeis_a393028_R1_H3_R1.H1 :=
  OMA.R_oeis_a393028_R1_H3_R1_H1_R1.main Child0.result Child1.result
