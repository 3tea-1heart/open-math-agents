import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Deplete the sequence at all primes dividing M*T. Multiplicities in the
product only affect the level. Outside these primes, multiplying by p
or removing a factor of p leaves the coprimality test unchanged.
-/

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro Φ step M T hm h3 ht a ha a1 recu
  let clean (m n : ℕ) := if m.Coprime n then a n else 0
  have lift (m : ℕ) (pos : 0 < m) : Φ (M*m^2) (clean m) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases one : m = 1
      · subst m
        simpa [clean] using ha
      obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨t,rfl⟩ := d
      have pt : 0 < t := by
        by_contra! h
        have : t = 0 := by omega
        simp [this] at pos
      have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pt
      have next := step (M*t^2) p (by positivity) (dvd_mul_of_dvd_left h3 _) hp _ (ih t lt pt)
      rw [show M*(p*t)^2 = M*t^2*p^2 by ring]
      convert next using 1
      funext n
      simp only [clean, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
      by_cases h : p ∣ n <;> simp [h]
  let D := M*T
  have pos : 0 < D := Nat.mul_pos hm ht
  have good (p : ℕ) (hp : p.Prime) : D.Coprime p ↔ ¬ p ∣ D := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  have same (p : ℕ) (hp : p.Prime) : p ∣ M*D^2 ↔ p ∣ D := by
    rw [hp.dvd_mul]
    exact ⟨fun h => h.elim (fun hd => dvd_mul_of_dvd_left hd T) hp.dvd_of_dvd_pow,
      fun h => Or.inr (dvd_pow h (by decide : (2 : ℕ) ≠ 0))⟩
  refine ⟨M*D^2, clean D, by positivity, dvd_mul_of_dvd_left h3 _, lift D pos,
    by simp [clean,a1], ?_, ?_⟩
  · intro p hp n
    simp only [same p hp]
    split
    · rename_i h
      simp [clean, Nat.coprime_mul_iff_right, good p hp, h]
    · rename_i h
      have cp := (good p hp).mpr h
      have nt : ¬ p ∣ T := fun t => h (dvd_mul_of_dvd_right t M)
      by_cases cn : D.Coprime n
      · have full := cp.mul_right cn
        by_cases pd : p ∣ n
        · have cd := cn.of_dvd_right (Nat.div_dvd_of_dvd pd)
          simpa only [clean, if_pos full, if_pos cp, if_pos cn, if_pos pd, if_pos cd] using recu p hp nt n
        · simpa only [clean, if_pos full, if_pos cp, if_pos cn, if_neg pd] using recu p hp nt n
      · by_cases pd : p ∣ n
        · have cd : ¬ D.Coprime (n/p) := by
            intro cd
            apply cn
            simpa [Nat.mul_div_cancel' pd] using cp.mul_right cd
          simp [clean, Nat.coprime_mul_iff_right, cn, pd, cd]
        · simp [clean, Nat.coprime_mul_iff_right, cn, pd]
  · intro p hp gt
    have cop := (good p hp).mpr (fun h => (Nat.le_of_dvd pos h).not_gt gt)
    simp only [clean, if_pos cop]
