import OMAReductions.R_kolakoski_recurrent_R1_H1_R1

/-!
A positive copy of 1221 surrounds an odd run j of length two, with
copy position r = s j - 1. Its even iterates correspond to odd iterates
of j, with one extra odd term at the start. Exclude the fixed point
s 1 = 1, which would otherwise supply spurious paths of every length.

At an interior level we separate gaining one term of an odd orbit
from choosing a starting run of length two at the new level.
The converse below shows that neither condition strengthens the goal.
-/

namespace OMA.R_kolakoski_recurrent_R1_H1_R1_H1_R1

open OMA.R_kolakoski_recurrent_R1_H1_R1 (facts)

/-- Gain one odd term, with no restriction on the new initial letter. -/
def H1 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let path := fun h j : ℕ => 1 < j ∧ ∀ i < h, (s^[i] j) % 2 = 1
    ∀ k, (∃ b, b % 2 = 1 ∧ b < A k ∧ 4*A k < 3*(s b+1)) →
      (∃ j, path (k+2) j ∧ K j = 2) → ∃ j, path (k+3) j

/-- At fixed length, replace a start of length one by one of length two. -/
def H2 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let path := fun h j : ℕ => 1 < j ∧ ∀ i < h, (s^[i] j) % 2 = 1
    ∀ k, (∃ b, b % 2 = 1 ∧ b < A k ∧ 4*A k < 3*(s b+1)) →
      (∃ j, path (k+3) j ∧ K j = 1) → ∃ j, path (k+3) j ∧ K j = 2

variable {K s : ℕ → ℕ}

/-- The two middle letters of a copy fill one entire odd run. -/
lemma double_run (val : ∀ j, K j = 1 ∨ K j = 2) (first : K 0 = 1)
    (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (r : ℕ) (pos : 0 < r) :
    (∀ t < 4, K (r+t) = K t) ↔ ∃ j, 1 < j ∧ j % 2 = 1 ∧ K j = 2 ∧ s j = r+1 := by
  obtain ⟨mono,cover,_⟩ := facts K s val first h0 hs hr
  have inc (j : ℕ) : s j < s (j+1) := mono (by omega)
  have s1 : s 1 = 1 := by rw [hs 0,h0,first]
  have k1 : K 1 = 2 := hr 1 1 s1.le (by have := inc 1; omega)
  have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
  have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
  have k3 : K 3 = 1 := hr 2 3 s2.le (by have := inc 2; omega)
  constructor
  · intro cp
    obtain ⟨j,lo,hi⟩ := cover (r+1)
    have odd : j % 2 = 1 := by
      have h := (cp 1 (by decide)).trans k1
      rw [hr j _ lo hi] at h
      split at h <;> omega
    have eq : s j = r+1 := by
      by_contra ne
      have h : K r = 1 := (cp 0 (by decide)).trans first
      rw [hr j r (by omega) (by omega),if_neg (by omega : j % 2 ≠ 0)] at h
      contradiction
    have later : 1 < j := mono.lt_iff_lt.mp (by omega)
    refine ⟨j,later,odd,?_,eq⟩
    rcases val j with one | two
    · have h := (cp 2 (by decide)).trans k2
      have e : s (j+1) = r+2 := by rw [hs,one,eq]
      rw [← e,hr (j+1) _ le_rfl (inc _),if_pos (by omega : (j+1)%2 = 0)] at h
      contradiction
    · exact two
  · rintro ⟨j,large,odd,two,eq⟩ t ht
    have prev : s (j-1) ≤ r := by
      have := mono (show j-1 < j by omega)
      omega
    have e : s (j+1) = r+3 := by rw [hs,two,eq]
    interval_cases t
    · rw [Nat.add_zero,first,hr (j-1) _ prev (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; omega),
        if_pos (by omega : (j-1)%2 = 0)]
    · rw [k1,hr j _ eq.le (by omega),if_neg (by omega : j%2 ≠ 0)]
    · rw [k2,hr j _ (by omega) (by omega),if_neg (by omega : j%2 ≠ 0)]
    · rw [k3,hr (j+1) _ e.le (by have := inc (j+1); omega),if_pos (by omega : (j+1)%2 = 0)]

/-- A position carrying a one shifts by exactly one under the boundary
map when its input is increased by one. Even indices map to ones. -/
lemma parity_shift (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (mono : StrictMono s) (r m : ℕ) (one : K r = 1) :
    (∀ i < m, (s^[i] r) % 2 = 0) ↔ ∀ i < m, (s^[i] (r+1)) % 2 = 1 := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have step : s (r+1) = s r + 1 := by rw [hs,one]
    have tail (x : ℕ) (b : ℕ) :
        (∀ i < m+1, (s^[i] x) % 2 = b) ↔
          x % 2 = b ∧ ∀ i < m, (s^[i] (s x)) % 2 = b := by
      constructor
      · intro w
        exact ⟨w 0 (by omega),fun i hi => w (i+1) (by omega)⟩
      · rintro ⟨a,w⟩ (_ | i) hi
        · exact a
        · exact w i (by omega)
    rw [tail,tail,step]
    have pass (h : r % 2 = 0) : K (s r) = 1 := by
      rw [hr r _ le_rfl (mono (by omega : r < r+1)),if_pos h]
    constructor
    · rintro ⟨h,w⟩
      exact ⟨by omega,(ih _ (pass h)).mp w⟩
    · rintro ⟨h,w⟩
      exact ⟨by omega,(ih _ (pass (by omega))).mpr w⟩

lemma seed_iff (val : ∀ j, K j = 1 ∨ K j = 2) (first : K 0 = 1)
    (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (m : ℕ) :
    (∃ r, 0 < r ∧ (∀ t < 4, K (r+t) = K t) ∧ ∀ i < m, (s^[i] r) % 2 = 0) ↔
      ∃ j, (1 < j ∧ ∀ i < m+1, (s^[i] j) % 2 = 1) ∧ K j = 2 := by
  have mono := (facts K s val first h0 hs hr).1
  constructor
  · rintro ⟨r,pos,copy,even⟩
    obtain ⟨j,hj,odd,two,eq⟩ := (double_run val first h0 hs hr r pos).mp copy
    have tail := (parity_shift hs hr mono r m ((copy 0 (by decide)).trans first)).mp even
    rw [← eq] at tail
    refine ⟨j,⟨hj,?_⟩,two⟩
    rintro (_ | i) hi
    · exact odd
    · exact tail i (by omega)
  · rintro ⟨j,⟨hj,path⟩,two⟩
    have odd : j % 2 = 1 := path 0 (by omega)
    have s1 : s 1 = 1 := by rw [hs 0,h0,first]
    have := mono hj
    let r := s j - 1
    have pos : 0 < r := by omega
    have eq : s j = r+1 := by omega
    have copy := (double_run val first h0 hs hr r pos).mpr ⟨j,hj,odd,two,eq⟩
    refine ⟨r,pos,copy,(parity_shift hs hr mono r m ((copy 0 (by decide)).trans first)).mpr ?_⟩
    rw [← eq]
    exact fun i hi => path (i+1) (by omega)

/-- Shifting a path once loses one term but guarantees initial letter two. -/
lemma converse (goal : OMA.R_kolakoski_recurrent_R1_H1_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro K s val first h0 hs hr A path k interior start
    obtain ⟨j,hj,_⟩ := (seed_iff val first h0 hs hr (k+2)).mp
      (goal K s val first h0 hs hr k interior ((seed_iff val first h0 hs hr (k+1)).mpr start))
    exact ⟨j,hj⟩
  · intro K s val first h0 hs hr A path k interior start
    obtain ⟨j,⟨hj,odd⟩,_⟩ := start
    have mono := (facts K s val first h0 hs hr).1
    have s1 : s 1 = 1 := by rw [hs 0,h0,first]
    have two : K (s j) = 2 := by
      have h : j % 2 = 1 := odd 0 (by omega)
      rw [hr j _ le_rfl (mono (by omega : j < j+1)),if_neg (by omega : j % 2 ≠ 0)]
    apply (seed_iff val first h0 hs hr (k+2)).mp
    apply goal K s val first h0 hs hr k interior
    apply (seed_iff val first h0 hs hr (k+1)).mpr
    exact ⟨s j,⟨by have := mono hj; omega,fun i hi => odd (i+1) (by omega)⟩,two⟩

theorem main : H1 → H2 → OMA.R_kolakoski_recurrent_R1_H1_R1.H1 := by
  intro grow changeStart K s val first h0 hs hr A seed k interior start
  obtain ⟨j,hj⟩ := grow K s val first h0 hs hr k interior
    ((seed_iff val first h0 hs hr (k+1)).mp start)
  apply (seed_iff val first h0 hs hr (k+2)).mpr
  rcases val j with one | two
  · exact changeStart K s val first h0 hs hr k interior ⟨j,hj,one⟩
  · exact ⟨j,hj,two⟩

end OMA.R_kolakoski_recurrent_R1_H1_R1_H1_R1
