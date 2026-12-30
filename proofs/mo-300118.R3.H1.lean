import OMAReductions.R_mo_300118_R3

/-!
# Proof of H1 for MathOverflow 300118 (Reduction R3)

Credit: @bigdegenenergy
-/

open OMA.S_mo_300118 in
theorem OMA.solution : OMA.R_mo_300118_R3.H1 := by
  intro S _ hS ⟨d, u, v, hd, _, hv, _, hdu, _, hrel⟩ p
  obtain ⟨r, hpr, hr⟩ := wellFounded_lt.has_min {q | (affineGraph S).Reachable p q} ⟨p, .refl p⟩
  let R := v * r.1 + u
  have hR : v + u < R := by have := r.2.two_le; dsimp [R]; nlinarith
  let M := S.sup Prod.fst
  let K := (v + u) * ∏ j ∈ Finset.Icc 1 M, (d ^ j * R - u).totient
  have hA : ∀ j, v < d ^ j * R - u := fun j => by
    have : R ≤ d ^ j * R := Nat.le_mul_of_pos_left _ (pow_pos (by omega) j)
    omega
  have hstep : ∀ x y : ℕ, (∃ ab ∈ S, ab.1 * x + ab.2 = y) →
      ∃ m ≤ M, v * y + u = d ^ m * (v * x + u) := by
    rintro x _ ⟨ab, hab, rfl⟩
    obtain ⟨hc, m, _, ha⟩ := hrel ab hab
    refine ⟨m, (Nat.lt_pow_self hd).le.trans (ha ▸ Finset.le_sup (f := Prod.fst) hab), ?_⟩
    have := Nat.sub_add_cancel (hS ab hab).1.le
    rw [← ha]
    linear_combination hc + u * this
  have hmoat : ∀ j ∈ Finset.Icc 1 M, ∀ q : {q : ℕ // q.Prime}, v * q.1 + u ≠ d ^ (K + j) * R := by
    intro j hj q hq
    have := hA j
    have hX : u ≤ d ^ j * R := by omega
    have hco : d.Coprime (d ^ j * R - u) := Nat.coprime_of_dvd' fun k _ h1 h2 => by
      have := Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_pow h1 (by simp at hj; omega : j ≠ 0)) R) h2
      rw [Nat.sub_sub_self hX] at this
      exact hdu ▸ Nat.dvd_gcd h1 this
    obtain ⟨c, hc⟩ : (d ^ j * R - u).totient ∣ K :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (d ^ j * R - u).totient) hj) _
    have h1 : d ^ K ≡ 1 [MOD d ^ j * R - u] := by
      simpa only [hc, pow_mul, one_pow] using (Nat.ModEq.pow_totient hco).pow c
    have h2 : u ≡ d ^ (K + j) * R [MOD d ^ j * R - u] := by
      rw [pow_add, mul_assoc]
      exact ((Nat.modEq_iff_dvd' hX).2 dvd_rfl).trans (by simpa using (h1.mul_right (d ^ j * R)).symm)
    rw [Nat.modEq_iff_dvd' (by omega), ← hq, Nat.add_sub_cancel] at h2
    have hK : v + u < d ^ K := (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ =>
      Nat.totient_pos.2 ((Nat.zero_le v).trans_lt (hA j)))).trans_lt (Nat.lt_pow_self hd)
    have : (v + u) * (d ^ j * R) < d ^ (K + j) * R := by
      rw [pow_add, mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hK (by omega)
    have hlt : d ^ j * R - u < q.1 := by
      refine Nat.lt_of_mul_lt_mul_left (a := v) ?_
      have := Nat.mul_le_mul_left v (Nat.sub_le (d ^ j * R) u)
      have := Nat.le_mul_of_pos_right u (show 0 < d ^ j * R by omega)
      nlinarith
    have := Nat.le_of_dvd hv
      ((Nat.coprime_of_lt_prime (by omega) hlt q.2).symm.dvd_of_dvd_mul_right h2)
    omega
  have hmain : ∀ q, (affineGraph S).Reachable r q → ∃ n ≤ K, v * q.1 + u = d ^ n * R := by
    intro q h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨0, K.zero_le, by simp [R]⟩
    | @tail x y hx hadj ih =>
      obtain ⟨n, hn, hx'⟩ := ih
      rcases hadj.2.imp (hstep _ _) (hstep _ _) with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
      · rw [hx', ← mul_assoc, ← pow_add] at h
        refine ⟨m + n, ?_, h⟩
        by_contra! hK
        refine hmoat (m + n - K) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) y ?_
        rwa [Nat.add_sub_of_le hK.le]
      · rw [hx'] at h
        have hy := not_lt.1 (hr _ (hpr.trans
          (((affineGraph S).reachable_iff_reflTransGen _ _).2 (hx.tail hadj))))
        have : d ^ m * R ≤ d ^ n * R := by
          rw [h]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _)
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le
          ((Nat.pow_le_pow_iff_right hd).1 (Nat.le_of_mul_le_mul_right this (by omega)))
        rw [pow_add, mul_assoc] at h
        exact ⟨c, by omega, (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) m) h).symm⟩
  refine ((Set.finite_Iic (d ^ K * R)).preimage Subtype.val_injective.injOn).subset fun q hq => ?_
  obtain ⟨n, hn, h⟩ := hmain q (hpr.symm.trans hq)
  have := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega : 0 < d) hn)
  have := Nat.le_mul_of_pos_left q.1 hv
  show q.1 ≤ d ^ K * R
  omega
