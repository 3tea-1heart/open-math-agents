import OMAReductions.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

theorem ckd1 (ν0 : _) (h : Nat.Prime ν0 := by norm_num) :
    Nat.Prime ν0 := h

private def hp_26553413 := ckd1 26553413
private def hp_27133781 := ckd1 27133781
private def hp_27384353 := ckd1 27384353
private def hp_27804629 := ckd1 27804629
private def hp_27888997 := ckd1 27888997
private def hp_28058213 := ckd1 28058213
private def hp_29084513 := ckd1 29084513
private def hp_29344673 := ckd1 29344673
private def hp_29604517 := ckd1 29604517
private def hp_29691617 := ckd1 29691617

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hp hm
  have hk1 : 644 ≤ n / 8 := by omega
  have hk2 : n / 8 ≤ 681 := by omega
  have hneq : n = 8 * (n / 8) + 1 := by omega
  rw [hneq] at hp ⊢
  set k := n / 8
  clear_value k
  interval_cases k
  · exact ⟨2, by omega, by omega, hp_26553413⟩
  iterate 6 norm_num at hp
  · exact ⟨10, by omega, by omega, hp_27133781⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨8, by omega, by omega, hp_27384353⟩
  iterate 4 norm_num at hp
  · exact ⟨10, by omega, by omega, hp_27804629⟩
  · exact ⟨6, by omega, by omega, hp_27888997⟩
  · norm_num at hp
  · exact ⟨2, by omega, by omega, hp_28058213⟩
  iterate 11 norm_num at hp
  · exact ⟨8, by omega, by omega, hp_29084513⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨28, by omega, by omega, hp_29344673⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by omega, by omega, hp_29604517⟩
  · exact ⟨4, by omega, by omega, hp_29691617⟩
