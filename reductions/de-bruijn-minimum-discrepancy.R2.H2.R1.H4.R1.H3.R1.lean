import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1

-- Credit: @inho6019-star
-- This separates the proof-ready positive even orders from the odd-order frontier.
-- For odd orders, one bounded range of prefix scores per ordered pair replaces
-- the two independently variable block endpoints. Two periods suffice even across a wrap.
namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1
open OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

def H1 : Prop := ∀ k m : ℕ, 6 ≤ k → ∃ w : ℕ → Fin k,
    IsDeBruijn (2*(m+1)) k w ∧
    ∀ s L (a b : Fin k), occ w a s L ≤ occ w b s L + 2*(m+1)

def H2 : Prop := ∀ n k : ℕ, 3 ≤ n → 6 ≤ k → n % 2 = 1 → ∃ w : ℕ → Fin k,
    IsDeBruijn n k w ∧ ∀ a b : Fin k, ∃ c : ℤ, ∀ t ≤ 2*k^n,
      c ≤ (occ w a 0 t : ℤ) - occ w b 0 t ∧
      (occ w a 0 t : ℤ) - occ w b 0 t ≤ c+n

theorem append_occ {k : ℕ} (w : ℕ → Fin k) (a : Fin k) (s L : ℕ) :
    occ w a 0 (s+L) = occ w a 0 s + occ w a s L := by
  induction L with
  | zero => simp [occ]
  | succ L ih =>
    rw [←Nat.add_assoc,occ_succ,occ_succ w a s,ih]
    simp [Nat.add_assoc]

theorem periodic_occ {k N : ℕ} (w : ℕ → Fin k) (hw : Function.Periodic w N)
    (a : Fin k) (L : ℕ) : Function.Periodic (fun s => occ w a s L) N := by
  intro s
  induction L with
  | zero => rfl
  | succ L ih =>
    change occ w a (s+N) (L+1) = occ w a s (L+1)
    change occ w a (s+N) L = occ w a s L at ih
    rw [occ_succ,occ_succ,ih,show s+N+L=s+L+N by omega,hw]

theorem main : H1 → H2 → OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1.H3 := by
  intro he ho n k hn hk _
  by_cases h : n%2 = 0
  · obtain ⟨w,hw,hb⟩ := he k (n/2-1) hk
    have hn' : 2*(n/2-1+1) = n := by omega
    rw [hn'] at hw hb
    exact ⟨w,hw,fun s L a b _ => hb s L a b⟩
  · obtain ⟨w,hw,bounds⟩ := ho n k hn hk (by omega)
    refine ⟨w,hw,?_⟩
    intro s L a b hL
    let u := s % k^n
    have hu : u < k^n := Nat.mod_lt _ (pow_pos (by omega) _)
    obtain ⟨c,range⟩ := bounds a b
    have lower := (range u (by omega)).1
    have upper := (range (u+L) (by omega)).2
    rw [append_occ w a u L,append_occ w b u L] at upper
    have pa := (periodic_occ w hw.1 a L).map_mod_nat s
    have pb := (periodic_occ w hw.1 b L).map_mod_nat s
    change occ w a u L = occ w a s L at pa
    change occ w b u L = occ w b s L at pb
    omega

end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1
