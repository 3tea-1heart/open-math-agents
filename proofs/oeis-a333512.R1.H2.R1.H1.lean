import OMAReductions.R_oeis_a333512_R1_H2_R1

-- Credit: @yi908478-oss
-- OEIS A333512, the finite variable-length branch of @perturbedmuffin's reduction.
-- The computation only uses *three* palindromes. No primality test is needed.
namespace ThreeBases300

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem triples :
    ∀ n < 285, ∀ b < 3,
      ¬ ((Nat.digits (b+2) (n+16)).reverse = Nat.digits (b+2) (n+16) ∧
         (Nat.digits (b+2+1) (n+16)).reverse = Nat.digits (b+2+1) (n+16) ∧
         (Nat.digits (b+2+2) (n+16)).reverse = Nat.digits (b+2+2) (n+16)) := by
  decide +kernel

theorem exclude (n b : ℕ) (hn : n ≤ 300) (hb : 2 ≤ b)
    (hlen : 5 ≤ (Nat.digits b n).length) :
    ¬ ∀ i < 3, (Nat.digits (b+i) n).reverse = Nat.digits (b+i) n := by
  have hp : b ^ 4 ≤ n := (Nat.lt_digits_length_iff hb n).mp hlen
  have lo : 16 ≤ n := (Nat.pow_le_pow_left hb 4).trans hp
  have hi : b < 5 := by
    by_contra! h
    have h' := (Nat.pow_le_pow_left h 4).trans hp
    omega
  intro h
  have bad := triples (n-16) (by omega) (b-2) (by omega)
  rw [Nat.sub_add_cancel lo, Nat.sub_add_cancel hb] at bad
  exact bad ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

end ThreeBases300

theorem OMA.solution : OMA.R_oeis_a333512_R1_H2_R1.H1 := by
  intro n b hn _ hb hlen _ _ _ h
  exact ThreeBases300.exclude n b hn hb hlen (fun i hi => h i (by omega))
