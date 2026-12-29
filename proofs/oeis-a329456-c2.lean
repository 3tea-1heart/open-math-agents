import OMAStatements.S_oeis_a329456_c2

open OMA.S_oeis_a329456_c2

namespace OMA.P_oeis_a329456_c2

def residue (n : ℕ) : ℕ :=
  (![0, 1, 4, 3, 2, 5] : Fin 6 → ℕ) ⟨n % 6, Nat.mod_lt _ (by decide)⟩

theorem residue_shift (n d : ℕ) : residue (n + d) = residue (n % 6 + d) := by
  simp only [residue, Nat.mod_add_mod]

theorem adjacent_coprime (n : ℕ) : (residue n + residue (n + 1)).Coprime 6 := by
  have h : ∀ k : Fin 6, (residue k.val + residue (k.val + 1)).Coprime 6 := by
    decide +kernel
  rw [residue_shift n 1, show residue n = residue (n % 6) from by simp [residue]]
  exact h ⟨n % 6, Nat.mod_lt _ (by decide)⟩

theorem distant_dvd (n d : ℕ) (hd : 2 ≤ d) (hd' : d < 5) :
    2 ∣ residue n + residue (n + d) ∨ 3 ∣ residue n + residue (n + d) := by
  have h : ∀ (k : Fin 6) (e : Fin 5), 2 ≤ e.val →
      2 ∣ residue k.val + residue (k.val + e.val) ∨
        3 ∣ residue k.val + residue (k.val + e.val) := by
    decide +kernel
  rw [residue_shift n d, show residue n = residue (n % 6) from by simp [residue]]
  exact h ⟨n % 6, Nat.mod_lt _ (by decide)⟩ ⟨d, hd'⟩ hd

theorem step (n x : ℕ) (hx : x ≡ residue n [MOD 6]) :
    ∃ y > x, y ≡ residue (n + 1) [MOD 6] ∧ Nat.Prime (x + y) := by
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * x) (by decide) (adjacent_coprime n)
  have heq : x + (p - x) = p := Nat.add_sub_of_le (by omega)
  have hc := hx.add_right (p - x)
  rw [heq] at hc
  refine ⟨p - x, by omega, ?_, by rwa [heq]⟩
  exact (Nat.ModEq.refl (residue n)).add_left_cancel (hc.symm.trans hmod)

theorem distant_composite (a : ℕ → ℕ) (ha : ∀ n, a n ≡ residue n [MOD 6])
    (hb : ∀ n, 6 ≤ a n) (n d : ℕ) (hd : 2 ≤ d) (hd' : d < 5) :
    ¬ Nat.Prime (a n + a (n + d)) := by
  intro hp
  have h := (ha n).add (ha (n + d))
  have hlarge := hb n
  rcases distant_dvd n d hd hd' with h₂ | h₃
  · have hdiv := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (by decide : 2 ∣ 6)).trans h₂.modEq_zero_nat)
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp hdiv
    omega
  · have hdiv := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (by decide : 3 ∣ 6)).trans h₃.modEq_zero_nat)
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hdiv
    omega

end OMA.P_oeis_a329456_c2

open OMA.P_oeis_a329456_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a329456_c2.main := by
  choose next hgt hres hprime using step
  let s : (n : ℕ) → {x : ℕ // x ≡ residue n [MOD 6]} :=
    fun n => Nat.rec ⟨6, by decide⟩
      (fun k x => ⟨next k x.val x.property, hres k x.val x.property⟩) n
  let a : ℕ → ℕ := fun n => (s n).val
  have hmono : StrictMono a :=
    strictMono_nat_of_lt_succ fun n => hgt n (s n).val (s n).property
  have ha (n : ℕ) : a n ≡ residue n [MOD 6] := (s n).property
  have hb (n : ℕ) : 6 ≤ a n := hmono.monotone (Nat.zero_le n)
  have hadj (n : ℕ) : Nat.Prime (a n + a (n + 1)) :=
    hprime n (s n).val (s n).property
  refine ⟨a, hmono.injective, fun n => ?_⟩
  unfold primeSumCount
  suffices h :
      (Finset.univ : Finset (Fin 5 × Fin 5)).filter
          (fun ij => ij.1 < ij.2 ∧ Nat.Prime (a (n + ij.1.val) + a (n + ij.2.val))) =
        Finset.univ.filter (fun ij : Fin 5 × Fin 5 => ij.2.val = ij.1.val + 1) by
    rw [h]
    decide +kernel
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (i.val < j.val ∧ Nat.Prime (a (n + i.val) + a (n + j.val))) ↔
    j.val = i.val + 1
  have hj := j.isLt
  constructor
  · rintro ⟨hlt, hp⟩
    by_contra hne
    have he : n + i.val + (j.val - i.val) = n + j.val := by omega
    exact distant_composite a ha hb (n + i.val) (j.val - i.val) (by omega) (by omega)
      (by rwa [he])
  · intro he
    exact ⟨by omega, by simpa only [he, ← Nat.add_assoc] using hadj (n + i.val)⟩
