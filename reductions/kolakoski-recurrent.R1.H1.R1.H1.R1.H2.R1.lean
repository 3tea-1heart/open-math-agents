import OMAReductions.R_kolakoski_recurrent_R1_H1_R1_H1_R1

/-!
Following the odd path formulation of ckpxgfnksd-max (#390289).
Two run expansions encode the initial letter in the fourth digit.
Split the source by whether the final run of twos is short or long.
-/

namespace OMA.R_kolakoski_recurrent_R1_H1_R1_H1_R1_H2_R1

open OMA.R_kolakoski_recurrent_R1_H1_R1 (facts)

private theorem decode {K s : ℕ → ℕ} (val : ∀ j, K j = 1 ∨ K j = 2)
    (first : K 0 = 1) (h0 : s 0 = 0) (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    (y : ℕ) (pos : 1 < y) (a : K y = 2) (b : K (y+1) = 2) :
    ∃ x, 1 < x ∧ x % 2 = 1 ∧ K x = 2 ∧ s x = y := by
  obtain ⟨mono,cover,_⟩ := facts K s val first h0 hs hr
  have inc (j : ℕ) : s j < s (j+1) := mono (by omega)
  have s1 : s 1 = 1 := by rw [hs 0,h0,first]
  obtain ⟨x,lo,hi⟩ := cover y
  have odd : x % 2 = 1 := by
    have h := hr x y lo hi
    split at h <;> omega
  have hi2 : y+1 < s (x+1) := by
    by_contra! bad
    have h := hr (x+1) (y+1) bad (by have := inc (x+1); omega)
    rw [if_pos (by omega : (x+1) % 2 = 0)] at h
    omega
  have len := hs x
  have bound := val x
  have eq : s x = y := by omega
  exact ⟨x, mono.lt_iff_lt.mp (by omega), odd, by omega, eq⟩

def H1 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let path := fun h j : ℕ => 1 < j ∧ ∀ i < h, (s^[i] j) % 2 = 1
    ∀ k, (∃ b, b % 2 = 1 ∧ b < A k ∧ 4*A k < 3*(s b+1)) →
      (∃ z, path (k+1) z ∧ K z = 2 ∧ K (z+1) = 2 ∧ K (z+2) = 1 ∧
        K (z+3) = 2 ∧ K (z+4) = 1) →
      ∃ y, path (k+1) y ∧ K y = 2 ∧ K (y+1) = 2 ∧ K (y+2) = 1 ∧ K (y+3) = 1

def H2 : Prop :=
  ∀ K s : ℕ → ℕ, (∀ j, K j = 1 ∨ K j = 2) → K 0 = 1 → s 0 = 0 →
    (∀ j, s (j+1) = s j + K j) →
    (∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2) →
    let A := fun k : ℕ => (fun t => s t + 1)^[k] 4
    let path := fun h j : ℕ => 1 < j ∧ ∀ i < h, (s^[i] j) % 2 = 1
    ∀ k, (∃ b, b % 2 = 1 ∧ b < A k ∧ 4*A k < 3*(s b+1)) →
      (∃ z, path (k+1) z ∧ K z = 2 ∧ K (z+1) = 2 ∧ K (z+2) = 1 ∧
        K (z+3) = 2 ∧ K (z+4) = 2) →
      ∃ y, path (k+1) y ∧ K y = 2 ∧ K (y+1) = 2 ∧ K (y+2) = 1 ∧ K (y+3) = 1

theorem main : H1 → H2 → OMA.R_kolakoski_recurrent_R1_H1_R1_H1_R1.H2 := by
  intro left right K s val first h0 hs hr A path k interior start
  obtain ⟨mono,_,_⟩ := facts K s val first h0 hs hr
  have inc (j : ℕ) : s j < s (j+1) := mono (by omega)
  have s1 : s 1 = 1 := by rw [hs 0,h0,first]
  have down (h u : ℕ) (p : path (h+1) u) : path h (s u) := by
    have t := mono p.1
    exact ⟨by omega, fun i hi => p.2 (i+1) (by omega)⟩
  have up (h u : ℕ) (pos : 1 < u) (odd : u % 2 = 1)
      (p : path h (s u)) : path (h+1) u := by
    refine ⟨pos, ?_⟩
    rintro (_ | i) hi
    · exact odd
    · exact p.2 i (by omega)
  have digit (u : ℕ) : K (s u) = if u % 2 = 0 then 1 else 2 :=
    hr u _ le_rfl (inc u)
  obtain ⟨j,pj,one⟩ := start
  have oj : j % 2 = 1 := pj.2 0 (by omega)
  let x := s j
  have px : path (k+2) x := down (k+2) j pj
  have ox : x % 2 = 1 := px.2 0 (by omega)
  have a : K x = 2 := (digit j).trans (if_neg (by omega))
  have b : K (x+1) = 1 := by
    have e : s (j+1) = x+1 := by rw [hs j,one]
    rw [← e,digit,if_pos (by omega : (j+1) % 2 = 0)]
  let z := s x
  have pz : path (k+1) z := down (k+1) x px
  have e1 : s (x+1) = z+2 := by rw [hs x,a]
  have e2 : s (x+2) = z+3 := by rw [hs (x+1),e1,b]
  have c : K z = 2 := (digit x).trans (if_neg (by omega))
  have d : K (z+1) = 2 :=
    (hr x (z+1) (Nat.le_succ _) (by omega)).trans (if_neg (by omega))
  have e : K (z+2) = 1 := by rw [← e1,digit,if_pos (by omega : (x+1) % 2 = 0)]
  have f : K (z+3) = 2 := by rw [← e2,digit,if_neg (by omega : (x+2) % 2 ≠ 0)]
  have target : ∃ y, path (k+1) y ∧ K y = 2 ∧ K (y+1) = 2 ∧
      K (y+2) = 1 ∧ K (y+3) = 1 := by
    rcases val (z+4) with h | h
    · exact left K s val first h0 hs hr k interior ⟨z,pz,c,d,e,f,h⟩
    · exact right K s val first h0 hs hr k interior ⟨z,pz,c,d,e,f,h⟩
  obtain ⟨y,py,ya,yb,_,yd⟩ := target
  obtain ⟨u,pu,ou,ku,su⟩ := decode val first h0 hs hr y py.1 ya yb
  have next : K (u+1) = 2 := by
    rcases val (u+1) with h | h
    · have eq : s (u+2) = y+3 := by rw [hs (u+1),hs u,su,ku,h]
      rw [← eq,digit,if_neg (by omega : (u+2) % 2 ≠ 0)] at yd
      contradiction
    · exact h
  obtain ⟨v,pv,ov,kv,sv⟩ := decode val first h0 hs hr u pu ku next
  refine ⟨v,up (k+2) v pv ov ?_,kv⟩
  rw [sv]
  apply up (k+1) u pu ou
  rw [su]
  exact py

end OMA.R_kolakoski_recurrent_R1_H1_R1_H1_R1_H2_R1
