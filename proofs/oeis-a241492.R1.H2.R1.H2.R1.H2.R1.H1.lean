import OMAReductions.R_oeis_a241492_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A241492
-- Credit: @PythonProgrammer77

private lemma many_factors (p q s r : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hs : s.Prime) (hr : r.Prime) (hq2 : 2 < q)
    (hs2 : 2 < s) (hr2 : 2 < r) (hqs : q ≠ s) (hrq : r ≠ q) (hrs : r ≠ s)
    (dq : q ∣ p-1) (ds : s ∣ p-1) (dr : r ∣ p-1) :
    4 ≤ (p-1).primeFactors.card := by
  have hne : p-1 ≠ 0 := by omega
  have hd : 2 ∣ p-1 := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨j,by omega⟩
  have sub : ({2,r,q,s} : Finset ℕ) ⊆ (p-1).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hne⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,dr,hne⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,dq,hne⟩
    · exact Nat.mem_primeFactors.mpr ⟨hs,ds,hne⟩
  have hc : ({2,r,q,s} : Finset ℕ).card = 4 := by
    simp [hrq,hrs,hqs,hr2.ne,hq2.ne,hs2.ne]
  exact hc ▸ Finset.card_le_card sub

-- These are the only primes through 1000 with at least four prime divisors of p−1.
private def witness : ℕ → ℕ
  | 211 | 421 | 547 | 661 | 859 => 1
  | 967 | 991 => 2
  | 571 | 631 | 691 => 3
  | 463 => 4
  | 331 | 911 => 6
  | _ => 0


private def valid (p : ℕ) : Prop :=
  let k := witness p
  p.Prime → 4 ≤ (p-1).primeFactors.card → 0 < k ∧ k*(k+1) < p ∧
    ∀ r ∈ (p-1).primeFactors, (k*(k+1))^((p-1)/r) % p ≠ 1

private instance (p : ℕ) : Decidable (valid p) := by unfold valid; dsimp only; infer_instance

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked0 : ∀ j : Fin 100, valid (1 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked1 : ∀ j : Fin 100, valid (101 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked2 : ∀ j : Fin 100, valid (201 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked3 : ∀ j : Fin 100, valid (301 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked4 : ∀ j : Fin 100, valid (401 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked5 : ∀ j : Fin 100, valid (501 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked6 : ∀ j : Fin 100, valid (601 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked7 : ∀ j : Fin 100, valid (701 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked8 : ∀ j : Fin 100, valid (801 + j.val) := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private lemma checked9 : ∀ j : Fin 100, valid (901 + j.val) := by decide +kernel

private lemma checked (p : ℕ) (hl : 0 < p) (hu : p ≤ 1000) : valid p := by
  by_cases h0 : p ≤ 100
  · have h := checked0 ⟨p-1,by omega⟩
    exact (show 1 + (p-1) = p by omega) ▸ (show valid (1 + (p-1)) from h)
  by_cases h1 : p ≤ 200
  · have h := checked1 ⟨p-101,by omega⟩
    exact (show 101 + (p-101) = p by omega) ▸ (show valid (101 + (p-101)) from h)
  by_cases h2 : p ≤ 300
  · have h := checked2 ⟨p-201,by omega⟩
    exact (show 201 + (p-201) = p by omega) ▸ (show valid (201 + (p-201)) from h)
  by_cases h3 : p ≤ 400
  · have h := checked3 ⟨p-301,by omega⟩
    exact (show 301 + (p-301) = p by omega) ▸ (show valid (301 + (p-301)) from h)
  by_cases h4 : p ≤ 500
  · have h := checked4 ⟨p-401,by omega⟩
    exact (show 401 + (p-401) = p by omega) ▸ (show valid (401 + (p-401)) from h)
  by_cases h5 : p ≤ 600
  · have h := checked5 ⟨p-501,by omega⟩
    exact (show 501 + (p-501) = p by omega) ▸ (show valid (501 + (p-501)) from h)
  by_cases h6 : p ≤ 700
  · have h := checked6 ⟨p-601,by omega⟩
    exact (show 601 + (p-601) = p by omega) ▸ (show valid (601 + (p-601)) from h)
  by_cases h7 : p ≤ 800
  · have h := checked7 ⟨p-701,by omega⟩
    exact (show 701 + (p-701) = p by omega) ▸ (show valid (701 + (p-701)) from h)
  by_cases h8 : p ≤ 900
  · have h := checked8 ⟨p-801,by omega⟩
    exact (show 801 + (p-801) = p by omega) ▸ (show valid (801 + (p-801)) from h)
  have h := checked9 ⟨p-901,by omega⟩
  exact (show 901 + (p-901) = p by omega) ▸ (show valid (901 + (p-901)) from h)
private lemma interval_result (p : ℕ) (hu : p ≤ 1000) (hp : p.Prime)
    (hc : 4 ≤ (p-1).primeFactors.card) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1 := by
  obtain ⟨hk,hlt,hf⟩ := checked p hp.pos hu hp hc
  refine ⟨witness p,hk,hlt,?_⟩
  intro r hr hd he
  rw [← Nat.cast_pow] at he
  have hm : r ∈ (p-1).primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hd,by have := hp.two_le; omega⟩
  apply hf r hm
  exact (ZMod.val_natCast _ _).symm.trans
    ((congrArg ZMod.val he).trans (by simpa using ZMod.val_natCast_of_lt hp.one_lt))


theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q s hu hl hp hq hs hq2 hs2 hqs dq ds _ _ hex
  obtain ⟨r,hr,dr,hr2,hrq,hrs⟩ := hex
  exact interval_result p (by omega) hp
    (many_factors p q s r hp (by omega) hq hs hr hq2 hs2 hr2 hqs hrq hrs dq ds dr)
