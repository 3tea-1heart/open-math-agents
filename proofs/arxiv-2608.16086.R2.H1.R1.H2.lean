import OMAReductions.R_arxiv_2608_16086_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! For a fixed sum, each start supports at most one segment. If every
start worked, moving one place forward could never decrease the length.
Thus every matching segment would have the same length. -/

open Finset OMA.S_arxiv_2608_16086

theorem OMA.solution : OMA.R_arxiv_2608_16086_R2_H1_R1.H2 := by
  intro a b _ ha _ cop j pos tot i hi
  let w (v s : ℕ) := ∑ h ∈ range s, j ((v + h) % a)
  have strict (v : ℕ) : StrictMono (w v) := by
    apply strictMono_nat_of_lt_succ
    intro s
    dsimp [w]
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_right (pos _ (Nat.mod_lt _ ha))
  have step (v s : ℕ) : w v (s+1) = w (v+1) s + j (v%a) := by
    dsimp [w]
    rw [sum_range_succ']
    simp only [add_zero, add_assoc, add_comm 1]
  have full (v : ℕ) : w v a = a+b := by
    induction v with
    | zero =>
      refine Eq.trans ?_ tot
      apply sum_congr rfl
      intro h hh
      rw [zero_add, Nat.mod_eq_of_lt (mem_range.mp hh)]
    | succ v ih =>
      have e := step v a
      have h : w v (a+1) = w v a + j (v%a) := by
        dsimp only [w]
        rw [sum_range_succ, Nat.add_mod_right]
      omega
  let T := ((Ico 1 a) ×ˢ range a).filter (fun p => w p.2 p.1 % (a+b) = i % (a+b))
  have mem {s v : ℕ} (h : (s,v) ∈ T) :
      0 < s ∧ s < a ∧ v < a ∧ w v s = i := by
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨hs,hv⟩ := mem_product.mp hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hs
    have lt := (strict v hu).trans_eq (full v)
    exact ⟨hl,hu,mem_range.mp hv, (Nat.mod_eq_of_lt lt).symm.trans
      (he.trans (Nat.mod_eq_of_lt hi))⟩
  change 0 ≤ (a : ℤ) - 1 - (if a+b ∣ i then (a : ℤ) - 1 else 0) - T.card
  by_cases hd : a+b ∣ i
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨s,v⟩ h
      obtain ⟨hs,_,_,e⟩ := mem h
      have hp := strict v hs
      have hz : w v 0 = 0 := by simp [w]
      exact hi.not_ge (Nat.le_of_dvd (by omega) hd)
    simp [hd, ht]
  rw [if_neg hd]
  suffices T.card < a by omega
  by_contra! many
  have onto : Set.SurjOn Prod.snd (T : Set (ℕ × ℕ)) (range a : Set ℕ) := by
    refine surjOn_of_injOn_of_card_le Prod.snd ?_ ?_ (by simpa using many)
    · rintro ⟨s,v⟩ h
      exact mem_range.mpr (mem h).2.2.1
    · rintro ⟨s,v⟩ h ⟨t,u⟩ g (e : v = u)
      subst u
      have := (strict v).injective ((mem h).2.2.2.trans (mem g).2.2.2.symm)
      exact Prod.ext this rfl
  have exists_len (v : ℕ) : ∃ s, 0 < s ∧ s < a ∧ w v s = i := by
    obtain ⟨⟨s,u⟩,hm,(hu : u = v%a)⟩ := onto
      (show v%a ∈ (range a : Set ℕ) from mem_range.mpr (Nat.mod_lt _ ha))
    subst u
    obtain ⟨hs,ht,_,e⟩ := mem hm
    refine ⟨s, hs, ht, ?_⟩
    simpa only [w, Nat.mod_add_mod] using e
  choose L hL using exists_len
  have mono : Monotone L := by
    apply monotone_nat_of_le_succ
    intro v
    have less : w v (L v) < w v (L (v+1)+1) := by
      rw [step, (hL v).2.2, (hL (v+1)).2.2]
      exact Nat.lt_add_of_pos_right (pos _ (Nat.mod_lt _ ha))
    exact Nat.le_of_lt_succ ((strict v).lt_iff_lt.mp less)
  have wrap : L a = L 0 := by
    apply (strict 0).injective
    rw [(hL 0).2.2]
    simpa only [w, zero_add, Nat.add_mod_left] using (hL a).2.2
  have count : a * i = L 0 * (a+b) := by
    calc
      _ = ∑ v ∈ range a, w v (L 0) := by
        rw [← card_range a, ← smul_eq_mul, ← sum_const]
        simp only [card_range]
        refine sum_congr rfl fun v hv => ?_
        have eq : L 0 = L v := le_antisymm (mono (Nat.zero_le v))
          ((mono (mem_range.mp hv).le).trans_eq wrap)
        rw [eq, (hL v).2.2]
      _ = ∑ h ∈ range (L 0), w h a := by
        unfold w
        rw [sum_comm]
        exact sum_congr rfl fun h _ => sum_congr rfl fun v _ => by rw [add_comm v h]
      _ = _ := by simp [full]
  have dv := (Nat.coprime_self_add_right.mpr cop).dvd_of_dvd_mul_right
    (show a ∣ L 0 * (a+b) from ⟨i,count.symm⟩)
  exact (hL 0).2.1.not_ge (Nat.le_of_dvd (hL 0).1 dv)
