import OMAReductions.R_OeisA195441_conjecture_R4
import Mathlib

/-! 表格覆盖 26 到 50 次根。各段同时对表中允许的全部次数有效。 -/
namespace OMA.R_OeisA195441_conjecture_R4_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 35 → ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) →
    123401525^(k+2) ≤ n → n < 260000000^(k+2) → False

def H2 : Prop :=
  ∀ k : ℕ, k ≤ 48 → ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) →
    156144496^(k+2) ≤ n → n < 200000000^(k+2) → False

def H3 : Prop :=
  ∀ k : ℕ, k ≤ 48 → ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) →
    200000000^(k+2) ≤ n → n < 260000000^(k+2) → False

theorem glue (ha : H2) (hb : H3) (k : ℕ) (hk : k ≤ 48) (n : ℕ)
    (hd : ∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1)
    (hl : 156144496^(k+2) ≤ n) (hr : n < 260000000^(k+2)) : False := by
  rcases lt_or_ge n (200000000^(k+2)) with h|h
  · exact ha k hk n hd hl h
  · exact hb k hk n hd h hr

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA195441_conjecture_R4.H2 := by
  intro h1 h2 h3 n hl hu hd
  have h := glue h2 h3
  rcases lt_or_ge n (260000000^26) with h26|hl
  · exact h1 24 (by decide) n hd (le_trans (by decide : 123401525^26 ≤ 260000000^25) hl) h26
  rcases lt_or_ge n (260000000^27) with h27|hl
  · exact h1 25 (by decide) n hd (le_trans (by decide : 123401525^27 ≤ 260000000^26) hl) h27
  rcases lt_or_ge n (260000000^28) with h28|hl
  · exact h1 26 (by decide) n hd (le_trans (by decide : 123401525^28 ≤ 260000000^27) hl) h28
  rcases lt_or_ge n (260000000^29) with h29|hl
  · exact h1 27 (by decide) n hd (le_trans (by decide : 123401525^29 ≤ 260000000^28) hl) h29
  rcases lt_or_ge n (260000000^30) with h30|hl
  · exact h1 28 (by decide) n hd (le_trans (by decide : 123401525^30 ≤ 260000000^29) hl) h30
  rcases lt_or_ge n (260000000^31) with h31|hl
  · exact h1 29 (by decide) n hd (le_trans (by decide : 123401525^31 ≤ 260000000^30) hl) h31
  rcases lt_or_ge n (260000000^32) with h32|hl
  · exact h1 30 (by decide) n hd (le_trans (by decide : 123401525^32 ≤ 260000000^31) hl) h32
  rcases lt_or_ge n (260000000^33) with h33|hl
  · exact h1 31 (by decide) n hd (le_trans (by decide : 123401525^33 ≤ 260000000^32) hl) h33
  rcases lt_or_ge n (260000000^34) with h34|hl
  · exact h1 32 (by decide) n hd (le_trans (by decide : 123401525^34 ≤ 260000000^33) hl) h34
  rcases lt_or_ge n (260000000^35) with h35|hl
  · exact h1 33 (by decide) n hd (le_trans (by decide : 123401525^35 ≤ 260000000^34) hl) h35
  rcases lt_or_ge n (260000000^36) with h36|hl
  · exact h1 34 (by decide) n hd (le_trans (by decide : 123401525^36 ≤ 260000000^35) hl) h36
  rcases lt_or_ge n (260000000^37) with h37|hl
  · exact h1 35 (by decide) n hd (le_trans (by decide : 123401525^37 ≤ 260000000^36) hl) h37
  rcases lt_or_ge n (260000000^38) with h38|hl
  · exact h 36 (by decide) n hd (le_trans (by decide : 156144496^38 ≤ 260000000^37) hl) h38
  rcases lt_or_ge n (260000000^39) with h39|hl
  · exact h 37 (by decide) n hd (le_trans (by decide : 156144496^39 ≤ 260000000^38) hl) h39
  rcases lt_or_ge n (260000000^40) with h40|hl
  · exact h 38 (by decide) n hd (le_trans (by decide : 156144496^40 ≤ 260000000^39) hl) h40
  rcases lt_or_ge n (260000000^41) with h41|hl
  · exact h 39 (by decide) n hd (le_trans (by decide : 156144496^41 ≤ 260000000^40) hl) h41
  rcases lt_or_ge n (260000000^42) with h42|hl
  · exact h 40 (by decide) n hd (le_trans (by decide : 156144496^42 ≤ 260000000^41) hl) h42
  rcases lt_or_ge n (260000000^43) with h43|hl
  · exact h 41 (by decide) n hd (le_trans (by decide : 156144496^43 ≤ 260000000^42) hl) h43
  rcases lt_or_ge n (260000000^44) with h44|hl
  · exact h 42 (by decide) n hd (le_trans (by decide : 156144496^44 ≤ 260000000^43) hl) h44
  rcases lt_or_ge n (260000000^45) with h45|hl
  · exact h 43 (by decide) n hd (le_trans (by decide : 156144496^45 ≤ 260000000^44) hl) h45
  rcases lt_or_ge n (260000000^46) with h46|hl
  · exact h 44 (by decide) n hd (le_trans (by decide : 156144496^46 ≤ 260000000^45) hl) h46
  rcases lt_or_ge n (260000000^47) with h47|hl
  · exact h 45 (by decide) n hd (le_trans (by decide : 156144496^47 ≤ 260000000^46) hl) h47
  rcases lt_or_ge n (260000000^48) with h48|hl
  · exact h 46 (by decide) n hd (le_trans (by decide : 156144496^48 ≤ 260000000^47) hl) h48
  rcases lt_or_ge n (260000000^49) with h49|hl
  · exact h 47 (by decide) n hd (le_trans (by decide : 156144496^49 ≤ 260000000^48) hl) h49
  exact h 48 (by decide) n hd (le_trans (by decide : 156144496^50 ≤ 260000000^49) hl) hu

end OMA.R_OeisA195441_conjecture_R4_H2_R1
