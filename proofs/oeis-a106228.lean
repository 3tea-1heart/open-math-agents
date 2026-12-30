import OMAStatements.S_oeis_a106228
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

-- Source: https://oeis.org/A106228
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Shortening of the proof of the Martinez–Savage conjecture 2.21.
-- Keep the split at the first value smaller than the initial one. The
-- resulting recurrences are identities in a second formal variable, so
-- specialization uses a single ring homomorphism.

open OMA.S_oeis_a106228 PowerSeries

private def G (n : ℕ) (b : ℕ → ℕ) : Type :=
  {e : (i : Fin n) → Fin (b i) //
    ∀ i j k : Fin n, i < j → j < k → ¬ ((e j : ℕ) < e i ∧ (e i : ℕ) ≤ e k)}

private noncomputable instance instFintypeG (n : ℕ) (b : ℕ → ℕ) : Fintype (G n b) := by
  unfold G
  infer_instance

private lemma card_G_zero (b : ℕ → ℕ) : Fintype.card (G 0 b) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun e => ?_⟩
  exact Subtype.ext (funext fun i => Fin.elim0 i)

private lemma card_G_congr (n : ℕ) {b1 b2 : ℕ → ℕ} (h : ∀ j < n, b1 j = b2 j) :
    Fintype.card (G n b1) = Fintype.card (G n b2) := by
  refine Fintype.card_congr
    { toFun := fun e =>
        ⟨fun i => ⟨(e.1 i : ℕ), by rw [← h i i.2]; exact (e.1 i).2⟩, fun i j k hij hjk => e.2 i j k hij hjk⟩
      invFun := fun e =>
        ⟨fun i => ⟨(e.1 i : ℕ), by rw [h i i.2]; exact (e.1 i).2⟩, fun i j k hij hjk => e.2 i j k hij hjk⟩
      left_inv := fun e => Subtype.ext (funext fun i => Fin.ext rfl)
      right_inv := fun e => Subtype.ext (funext fun i => Fin.ext rfl) }

private noncomputable def splitIdx {n : ℕ} {b : ℕ → ℕ} (e : G (n + 1) b) : Fin (n + 1) :=
  let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n => (e.1 t.succ : ℕ) < (e.1 0 : ℕ)
  if h : S.Nonempty then (S.min' h).castSucc else Fin.last n

private lemma splitIdx_left {n : ℕ} {b : ℕ → ℕ} (e : G (n + 1) b)
    (t : Fin (splitIdx e)) :
    (e.1 0 : ℕ) ≤ (e.1 ⟨(t : ℕ) + 1, by omega⟩ : ℕ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (e.1 u.succ : ℕ) < (e.1 0 : ℕ)
  have ht_lt_n : (t : ℕ) < n := by
    have h1 : (t : ℕ) < (splitIdx e : ℕ) := t.2
    have h2 : (splitIdx e : ℕ) ≤ n := Nat.lt_succ_iff.mp (splitIdx e).2
    omega
  let t' : Fin n := ⟨(t : ℕ), ht_lt_n⟩
  have hnot : t' ∉ S := by
    intro hmem
    have hne : S.Nonempty := ⟨t', hmem⟩
    have hmin : S.min' hne ≤ t' := Finset.min'_le S t' hmem
    have hsp : (splitIdx e : ℕ) = (S.min' hne : ℕ) := by
      simp [splitIdx, S, hne]
    have htlt : (t : ℕ) < (splitIdx e : ℕ) := t.2
    have hle : (S.min' hne : ℕ) ≤ (t : ℕ) := hmin
    omega
  have hnotlt : ¬ ((e.1 t'.succ : ℕ) < (e.1 0 : ℕ)) := by
    intro hlt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t', hlt⟩)
  have heq : t'.succ = ⟨(t : ℕ) + 1, by omega⟩ := Fin.ext rfl
  rw [heq] at hnotlt
  omega

private lemma splitIdx_drop {n : ℕ} {b : ℕ → ℕ} (e : G (n + 1) b)
    (hi : (splitIdx e : ℕ) < n) :
    (e.1 ⟨(splitIdx e : ℕ) + 1, by omega⟩ : ℕ) < (e.1 0 : ℕ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (e.1 u.succ : ℕ) < (e.1 0 : ℕ)
  by_cases hne : S.Nonempty
  · have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hlt : (e.1 (S.min' hne).succ : ℕ) < (e.1 0 : ℕ) := (Finset.mem_filter.mp hmem).2
    have hsp : (splitIdx e : ℕ) = (S.min' hne : ℕ) := by
      simp [splitIdx, S, hne]
    have heq : (S.min' hne).succ = ⟨(splitIdx e : ℕ) + 1, by omega⟩ := Fin.ext (by simp [hsp])
    rw [heq] at hlt
    exact hlt
  · have hsp : (splitIdx e : ℕ) = n := by
      simp [splitIdx, S, hne]
    omega

private lemma splitIdx_right {n : ℕ} {b : ℕ → ℕ} (e : G (n + 1) b)
    (s : Fin (n - (splitIdx e : ℕ))) :
    (e.1 ⟨(splitIdx e : ℕ) + 1 + (s : ℕ), by omega⟩ : ℕ) < (e.1 0 : ℕ) := by
  have hs2 : (s : ℕ) < n - (splitIdx e : ℕ) := s.2
  have hi : (splitIdx e : ℕ) < n := by omega
  have hdrop := splitIdx_drop e hi
  by_cases hs : (s : ℕ) = 0
  · have heq : (⟨(splitIdx e : ℕ) + 1 + (s : ℕ), by omega⟩ : Fin (n + 1)) =
        ⟨(splitIdx e : ℕ) + 1, by omega⟩ := Fin.ext (by simp [hs])
    rw [heq]
    exact hdrop
  · have hlt1 : (0 : Fin (n + 1)) < ⟨(splitIdx e : ℕ) + 1, by omega⟩ := by
      change 0 < (splitIdx e : ℕ) + 1
      omega
    have hlt2 : (⟨(splitIdx e : ℕ) + 1, by omega⟩ : Fin (n + 1)) <
        ⟨(splitIdx e : ℕ) + 1 + (s : ℕ), by omega⟩ := by
      change (splitIdx e : ℕ) + 1 < (splitIdx e : ℕ) + 1 + (s : ℕ)
      omega
    have havoid := e.2 0 ⟨(splitIdx e : ℕ) + 1, by omega⟩
      ⟨(splitIdx e : ℕ) + 1 + (s : ℕ), by omega⟩ hlt1 hlt2
    by_contra hge
    exact havoid ⟨hdrop, by omega⟩

private noncomputable def decompToFun {n : ℕ} {b : ℕ → ℕ} (e : G (n + 1) b) :
    Σ (c : Fin (b 0)) (i : Fin (n + 1)),
      G i (fun t => b (t + 1) - c) × G (n - i) (fun _ => c) :=
  let c : Fin (b 0) := e.1 0
  let i : Fin (n + 1) := splitIdx e
  let eL : G i (fun t => b (t + 1) - c) :=
    ⟨fun t => ⟨(e.1 ⟨(t : ℕ) + 1, by omega⟩ : ℕ) - (c : ℕ), by
      have hlt : (e.1 ⟨(t : ℕ) + 1, by omega⟩ : ℕ) < b ((t : ℕ) + 1) :=
        (e.1 ⟨(t : ℕ) + 1, by omega⟩).2
      have hge := splitIdx_left e t
      change (e.1 ⟨(t : ℕ) + 1, by omega⟩ : ℕ) - (c : ℕ) < b ((t : ℕ) + 1) - (c : ℕ)
      omega⟩,
    fun u v w huv hvw hbad => by
      have hgeu := splitIdx_left e u
      have hgev := splitIdx_left e v
      have hgew := splitIdx_left e w
      have h1 : (⟨(u : ℕ) + 1, by omega⟩ : Fin (n + 1)) < ⟨(v : ℕ) + 1, by omega⟩ := by
        change (u : ℕ) + 1 < (v : ℕ) + 1
        exact Nat.add_lt_add_right huv 1
      have h2 : (⟨(v : ℕ) + 1, by omega⟩ : Fin (n + 1)) < ⟨(w : ℕ) + 1, by omega⟩ := by
        change (v : ℕ) + 1 < (w : ℕ) + 1
        exact Nat.add_lt_add_right hvw 1
      dsimp only at hbad
      exact e.2 ⟨(u : ℕ) + 1, by omega⟩ ⟨(v : ℕ) + 1, by omega⟩ ⟨(w : ℕ) + 1, by omega⟩
        h1 h2 ⟨by omega, by omega⟩⟩
  let eR : G (n - i) (fun _ => c) :=
    ⟨fun s => ⟨(e.1 ⟨(i : ℕ) + 1 + (s : ℕ), by omega⟩ : ℕ), splitIdx_right e s⟩,
    fun u v w huv hvw hbad => by
      have h1 : (⟨(i : ℕ) + 1 + (u : ℕ), by omega⟩ : Fin (n + 1)) <
          ⟨(i : ℕ) + 1 + (v : ℕ), by omega⟩ := by
        change (i : ℕ) + 1 + (u : ℕ) < (i : ℕ) + 1 + (v : ℕ)
        omega
      have h2 : (⟨(i : ℕ) + 1 + (v : ℕ), by omega⟩ : Fin (n + 1)) <
          ⟨(i : ℕ) + 1 + (w : ℕ), by omega⟩ := by
        change (i : ℕ) + 1 + (v : ℕ) < (i : ℕ) + 1 + (w : ℕ)
        omega
      exact e.2 ⟨(i : ℕ) + 1 + (u : ℕ), by omega⟩ ⟨(i : ℕ) + 1 + (v : ℕ), by omega⟩
        ⟨(i : ℕ) + 1 + (w : ℕ), by omega⟩ h1 h2 hbad⟩
  ⟨c, i, eL, eR⟩

private def invFunVal {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b)
    (c : Fin (b 0)) (i : Fin (n + 1))
    (eL : G i (fun t => b (t + 1) - c)) (eR : G (n - i) (fun _ => c))
    (j : Fin (n + 1)) : Fin (b j) :=
  if hj0 : (j : ℕ) = 0 then
    ⟨(c : ℕ), by rw [hj0]; exact c.2⟩
  else if hji : (j : ℕ) ≤ (i : ℕ) then
    ⟨(eL.1 ⟨(j : ℕ) - 1, by omega⟩ : ℕ) + (c : ℕ), by
      have hlt : (eL.1 ⟨(j : ℕ) - 1, by omega⟩ : ℕ) < b ((j : ℕ) - 1 + 1) - (c : ℕ) :=
        (eL.1 ⟨(j : ℕ) - 1, by omega⟩).2
      have hsub : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
      rw [hsub] at hlt
      have hcb : (c : ℕ) < b j := lt_of_lt_of_le c.2 (hb (Nat.zero_le j))
      omega⟩
  else
    ⟨(eR.1 ⟨(j : ℕ) - (i : ℕ) - 1, by omega⟩ : ℕ), by
      have hlt : (eR.1 ⟨(j : ℕ) - (i : ℕ) - 1, by omega⟩ : ℕ) < (c : ℕ) :=
        (eR.1 ⟨(j : ℕ) - (i : ℕ) - 1, by omega⟩).2
      have hcb : (c : ℕ) < b j := lt_of_lt_of_le c.2 (hb (Nat.zero_le j))
      omega⟩

private lemma invFunVal_zero {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b)
    (c : Fin (b 0)) (i : Fin (n + 1))
    (eL : G i (fun t => b (t + 1) - c)) (eR : G (n - i) (fun _ => c))
    (j : Fin (n + 1)) (hj0 : (j : ℕ) = 0) :
    (invFunVal hb c i eL eR j : ℕ) = (c : ℕ) := by
  simp [invFunVal, hj0]

private lemma invFunVal_left {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b)
    (c : Fin (b 0)) (i : Fin (n + 1))
    (eL : G i (fun t => b (t + 1) - c)) (eR : G (n - i) (fun _ => c))
    (j : Fin (n + 1)) (hj0 : (j : ℕ) ≠ 0) (hji : (j : ℕ) ≤ (i : ℕ)) :
    (invFunVal hb c i eL eR j : ℕ) = (eL.1 ⟨(j : ℕ) - 1, by omega⟩ : ℕ) + (c : ℕ) := by
  simp [invFunVal, hj0, hji]

private lemma invFunVal_right {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b)
    (c : Fin (b 0)) (i : Fin (n + 1))
    (eL : G i (fun t => b (t + 1) - c)) (eR : G (n - i) (fun _ => c))
    (j : Fin (n + 1)) (hji : (i : ℕ) < (j : ℕ)) :
    (invFunVal hb c i eL eR j : ℕ) = (eR.1 ⟨(j : ℕ) - (i : ℕ) - 1, by omega⟩ : ℕ) := by
  have hj0 : (j : ℕ) ≠ 0 := by omega
  have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := by omega
  simp [invFunVal, hj0, hnot]

private def decompInvFun {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b) :
    (Σ (c : Fin (b 0)) (i : Fin (n + 1)),
      G i (fun t => b (t + 1) - c) × G (n - i) (fun _ => c)) → G (n + 1) b
  | ⟨c, i, eL, eR⟩ =>
    ⟨invFunVal hb c i eL eR, fun u v w huv hvw hbad => by
      have huvn : (u : ℕ) < (v : ℕ) := huv
      have hvwn : (v : ℕ) < (w : ℕ) := hvw
      by_cases hwi : (w : ℕ) ≤ (i : ℕ)
      · have hvi : (v : ℕ) ≤ (i : ℕ) := by omega
        have hv0 : (v : ℕ) ≠ 0 := by omega
        have hw0 : (w : ℕ) ≠ 0 := by omega
        have hvv := invFunVal_left hb c i eL eR v hv0 hvi
        have hww := invFunVal_left hb c i eL eR w hw0 hwi
        by_cases hu0 : (u : ℕ) = 0
        · have huu := invFunVal_zero hb c i eL eR u hu0
          omega
        · have hui : (u : ℕ) ≤ (i : ℕ) := by omega
          have huu := invFunVal_left hb c i eL eR u hu0 hui
          have h1 : (⟨(u : ℕ) - 1, by omega⟩ : Fin i) < ⟨(v : ℕ) - 1, by omega⟩ := by
            change (u : ℕ) - 1 < (v : ℕ) - 1
            omega
          have h2 : (⟨(v : ℕ) - 1, by omega⟩ : Fin i) < ⟨(w : ℕ) - 1, by omega⟩ := by
            change (v : ℕ) - 1 < (w : ℕ) - 1
            omega
          exact eL.2 ⟨(u : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - 1, by omega⟩ ⟨(w : ℕ) - 1, by omega⟩
            h1 h2 ⟨by omega, by omega⟩
      · have hwi' : (i : ℕ) < (w : ℕ) := by omega
        have hww := invFunVal_right hb c i eL eR w hwi'
        have hwlt : (invFunVal hb c i eL eR w : ℕ) < (c : ℕ) := by
          rw [hww]
          exact (eR.1 ⟨(w : ℕ) - (i : ℕ) - 1, by omega⟩).2
        have hui' : (i : ℕ) < (u : ℕ) := by
          by_contra hle
          have hle' : (u : ℕ) ≤ (i : ℕ) := by omega
          by_cases hu0 : (u : ℕ) = 0
          · have huu := invFunVal_zero hb c i eL eR u hu0
            omega
          · have huu := invFunVal_left hb c i eL eR u hu0 hle'
            omega
        have hvi' : (i : ℕ) < (v : ℕ) := by omega
        have huu := invFunVal_right hb c i eL eR u hui'
        have hvv := invFunVal_right hb c i eL eR v hvi'
        have h1 : (⟨(u : ℕ) - (i : ℕ) - 1, by omega⟩ : Fin (n - i)) <
            ⟨(v : ℕ) - (i : ℕ) - 1, by omega⟩ := by
          change (u : ℕ) - (i : ℕ) - 1 < (v : ℕ) - (i : ℕ) - 1
          omega
        have h2 : (⟨(v : ℕ) - (i : ℕ) - 1, by omega⟩ : Fin (n - i)) <
            ⟨(w : ℕ) - (i : ℕ) - 1, by omega⟩ := by
          change (v : ℕ) - (i : ℕ) - 1 < (w : ℕ) - (i : ℕ) - 1
          omega
        exact eR.2 ⟨(u : ℕ) - (i : ℕ) - 1, by omega⟩ ⟨(v : ℕ) - (i : ℕ) - 1, by omega⟩
          ⟨(w : ℕ) - (i : ℕ) - 1, by omega⟩ h1 h2 ⟨by omega, by omega⟩⟩

private lemma splitIdx_decompInvFun {n : ℕ} {b : ℕ → ℕ} (hb : Monotone b)
    (c : Fin (b 0)) (i : Fin (n + 1))
    (eL : G i (fun t => b (t + 1) - c)) (eR : G (n - i) (fun _ => c)) :
    splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) = i := by
  let e := decompInvFun hb ⟨c, i, eL, eR⟩
  let S : Finset (Fin n) := Finset.univ.filter fun t : Fin n => (e.1 t.succ : ℕ) < (e.1 0 : ℕ)
  have he0 : (e.1 0 : ℕ) = (c : ℕ) := invFunVal_zero hb c i eL eR 0 rfl
  have hmem_iff : ∀ t : Fin n, t ∈ S ↔ (i : ℕ) ≤ (t : ℕ) := by
    intro t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, he0]
    constructor
    · intro hlt
      by_contra hlti
      have hts : (t.succ : ℕ) ≠ 0 := by simp
      have hti : (t.succ : ℕ) ≤ (i : ℕ) := by simp; omega
      have hv := invFunVal_left hb c i eL eR t.succ hts hti
      change (invFunVal hb c i eL eR t.succ : ℕ) < (c : ℕ) at hlt
      omega
    · intro hle
      have hti : (i : ℕ) < (t.succ : ℕ) := by simp; omega
      have hv := invFunVal_right hb c i eL eR t.succ hti
      change (invFunVal hb c i eL eR t.succ : ℕ) < (c : ℕ)
      rw [hv]
      exact (eR.1 ⟨(t.succ : ℕ) - (i : ℕ) - 1, by omega⟩).2
  apply Fin.ext
  by_cases hin : (i : ℕ) < n
  · let i' : Fin n := ⟨(i : ℕ), hin⟩
    have hi'mem : i' ∈ S := (hmem_iff i').mpr (le_refl _)
    have hne : S.Nonempty := ⟨i', hi'mem⟩
    have hmin_eq : S.min' hne = i' := by
      apply le_antisymm
      · exact Finset.min'_le S i' hi'mem
      · exact (hmem_iff (S.min' hne)).mp (Finset.min'_mem S hne)
    change (splitIdx e : ℕ) = (i : ℕ)
    simp [splitIdx, S, hne, hmin_eq, i']
  · have hnot : ¬ S.Nonempty := by
      rintro ⟨t, ht⟩
      have hle := (hmem_iff t).mp ht
      omega
    change (splitIdx e : ℕ) = (i : ℕ)
    have hieq : (i : ℕ) = n := by omega
    simp [splitIdx, S, hnot, hieq]

private lemma sigma_decomp_ext {n : ℕ} {b : ℕ → ℕ}
    {c1 c2 : Fin (b 0)} {i1 i2 : Fin (n + 1)}
    {p1 : G i1 (fun t => b (t + 1) - c1) × G (n - i1) (fun _ => c1)}
    {p2 : G i2 (fun t => b (t + 1) - c2) × G (n - i2) (fun _ => c2)}
    (hc : c1 = c2) (hi : i1 = i2)
    (hL : ∀ (t : ℕ) (ht1 : t < (i1 : ℕ)) (ht2 : t < (i2 : ℕ)),
      (p1.1.1 ⟨t, ht1⟩ : ℕ) = (p2.1.1 ⟨t, ht2⟩ : ℕ))
    (hR : ∀ (s : ℕ) (hs1 : s < n - (i1 : ℕ)) (hs2 : s < n - (i2 : ℕ)),
      (p1.2.1 ⟨s, hs1⟩ : ℕ) = (p2.2.1 ⟨s, hs2⟩ : ℕ)) :
    (⟨c1, i1, p1⟩ : Σ (c : Fin (b 0)) (i : Fin (n + 1)),
      G i (fun t => b (t + 1) - c) × G (n - i) (fun _ => c)) = ⟨c2, i2, p2⟩ := by
  subst hc
  subst hi
  congr 1
  congr 1
  ext1
  · exact Subtype.ext (funext fun t => Fin.ext (hL t t.2 t.2))
  · exact Subtype.ext (funext fun s => Fin.ext (hR s s.2 s.2))

private lemma card_G_succ (n : ℕ) (b : ℕ → ℕ) (hb : Monotone b) :
    Fintype.card (G (n + 1) b) =
    ∑ c ∈ Finset.range (b 0), ∑ i ∈ Finset.range (n + 1),
      Fintype.card (G i (fun t => b (t + 1) - c)) *
        Fintype.card (G (n - i) (fun _ => c)) := by
  have heq : Fintype.card (G (n + 1) b) =
      Fintype.card (Σ (c : Fin (b 0)) (i : Fin (n + 1)),
        G i (fun t => b (t + 1) - c) × G (n - i) (fun _ => c)) := by
    refine Fintype.card_congr
      { toFun := decompToFun
        invFun := decompInvFun hb
        left_inv := fun e => by
          apply Subtype.ext
          funext j
          apply Fin.ext
          by_cases hj0 : (j : ℕ) = 0
          · have hv := invFunVal_zero hb (e.1 0) (splitIdx e)
              (decompToFun e).2.2.1 (decompToFun e).2.2.2 j hj0
            have hj : j = 0 := Fin.ext hj0
            change (invFunVal hb (e.1 0) (splitIdx e)
              (decompToFun e).2.2.1 (decompToFun e).2.2.2 j : ℕ) = (e.1 j : ℕ)
            rw [hv, hj]
          · by_cases hji : (j : ℕ) ≤ (splitIdx e : ℕ)
            · have hv := invFunVal_left hb (e.1 0) (splitIdx e)
                (decompToFun e).2.2.1 (decompToFun e).2.2.2 j hj0 hji
              change (invFunVal hb (e.1 0) (splitIdx e)
                (decompToFun e).2.2.1 (decompToFun e).2.2.2 j : ℕ) = (e.1 j : ℕ)
              rw [hv]
              have hge := splitIdx_left e ⟨(j : ℕ) - 1, by omega⟩
              have hidx : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (n + 1)) = j :=
                Fin.ext (by dsimp only; omega)
              change (e.1 ⟨(j : ℕ) - 1 + 1, by omega⟩ : ℕ) - (e.1 0 : ℕ) + (e.1 0 : ℕ) = (e.1 j : ℕ)
              rw [hidx] at hge ⊢
              omega
            · have hji' : (splitIdx e : ℕ) < (j : ℕ) := by omega
              have hv := invFunVal_right hb (e.1 0) (splitIdx e)
                (decompToFun e).2.2.1 (decompToFun e).2.2.2 j hji'
              change (invFunVal hb (e.1 0) (splitIdx e)
                (decompToFun e).2.2.1 (decompToFun e).2.2.2 j : ℕ) = (e.1 j : ℕ)
              rw [hv]
              have hidx : (⟨(splitIdx e : ℕ) + 1 + ((j : ℕ) - (splitIdx e : ℕ) - 1), by omega⟩ :
                  Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
              change (e.1 ⟨(splitIdx e : ℕ) + 1 + ((j : ℕ) - (splitIdx e : ℕ) - 1), by omega⟩ : ℕ) =
                (e.1 j : ℕ)
              rw [hidx]
        right_inv := fun ⟨c, i, eL, eR⟩ => by
          have hc : (decompInvFun hb ⟨c, i, eL, eR⟩).1 0 = c :=
            Fin.ext (invFunVal_zero hb c i eL eR 0 rfl)
          have hi : splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) = i :=
            splitIdx_decompInvFun hb c i eL eR
          refine sigma_decomp_ext hc hi ?_ ?_
          · intro t ht1 ht2
            have h0 : (⟨t + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 := by simp
            have hle : (⟨t + 1, by omega⟩ : Fin (n + 1)).val ≤ (i : ℕ) := by simp; omega
            have hv := invFunVal_left hb c i eL eR ⟨t + 1, by omega⟩ h0 hle
            have hv0 := invFunVal_zero hb c i eL eR 0 rfl
            change (invFunVal hb c i eL eR ⟨t + 1, by omega⟩ : ℕ) -
                (invFunVal hb c i eL eR 0 : ℕ) = (eL.1 ⟨t, ht2⟩ : ℕ)
            rw [hv, hv0]
            have hsub : (⟨t + 1 - 1, by omega⟩ : Fin i) = ⟨t, ht2⟩ := Fin.ext (by simp)
            rw [hsub]
            omega
          · intro s hs1 hs2
            have hi_val : (splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) : ℕ) = (i : ℕ) :=
              congrArg Fin.val hi
            have hlt : (i : ℕ) < (⟨(splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) : ℕ) + 1 + s,
                by omega⟩ : Fin (n + 1)).val := by
              dsimp only
              omega
            have hv := invFunVal_right hb c i eL eR
              ⟨(splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) : ℕ) + 1 + s, by omega⟩ hlt
            change (invFunVal hb c i eL eR
              ⟨(splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) : ℕ) + 1 + s, by omega⟩ : ℕ) =
              (eR.1 ⟨s, hs2⟩ : ℕ)
            rw [hv]
            have hsub : (⟨(splitIdx (decompInvFun hb ⟨c, i, eL, eR⟩) : ℕ) + 1 + s - (i : ℕ) - 1,
                by omega⟩ : Fin (n - i)) = ⟨s, hs2⟩ := Fin.ext (by dsimp only; omega)
            rw [hsub] }
  rw [heq, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_prod]
  rw [Fin.sum_univ_eq_sum_range (fun c => ∑ i : Fin (n + 1),
    Fintype.card (G i (fun t => b (t + 1) - c)) * Fintype.card (G (n - i) (fun _ => c)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    Fintype.card (G i (fun t => b (t + 1) - c)) * Fintype.card (G (n - i) (fun _ => c)))]

private noncomputable def countU (n r : ℕ) : ℕ :=
  Fintype.card (G n (fun _ => r))

private noncomputable def countS (n k : ℕ) : ℕ :=
  Fintype.card (G n (fun j => j + k + 1))

private lemma countS_zero_eq_count (n : ℕ) : countS n 0 = count n := by
  unfold countS G count
  exact Fintype.card_of_subtype _ (fun _ => by simp)

private lemma countU_zero (r : ℕ) : countU 0 r = 1 :=
  card_G_zero (fun _ => r)

private lemma countS_zero (k : ℕ) : countS 0 k = 1 :=
  card_G_zero (fun j => j + k + 1)

private lemma countU_succ (n r : ℕ) :
    countU (n + 1) r =
    ∑ c ∈ Finset.range r, ∑ i ∈ Finset.range (n + 1), countU i (r - c) * countU (n - i) c := by
  exact card_G_succ n (fun _ => r) monotone_const

private lemma countS_succ (n k : ℕ) :
    countS (n + 1) k =
    ∑ c ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (n + 1),
      countS i (k + 1 - c) * countU (n - i) c := by
  have hmono : Monotone (fun j : ℕ => j + k + 1) := fun a b hab => by
    dsimp only
    omega
  have h := card_G_succ n (fun j => j + k + 1) hmono
  change countS (n + 1) k = _ at h
  rw [Nat.zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hck : c ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact card_G_congr i fun t _ => by omega

private noncomputable def U (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (countU n r : ℤ)

private noncomputable def S (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (countS n k : ℤ)

private lemma coeff_mul_eq_sum_range {R : Type*} [CommRing R] (φ ψ : PowerSeries R) (n : ℕ) :
    coeff n (φ * ψ) = ∑ k ∈ Finset.range (n + 1), coeff k φ * coeff (n - k) ψ := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i φ * coeff j ψ) n]

private lemma U_zero : U 0 = 1 := by
  ext n
  cases n with
  | zero =>
    rw [U, PowerSeries.coeff_mk, PowerSeries.coeff_one, countU_zero]
    simp
  | succ n =>
    rw [U, PowerSeries.coeff_mk, PowerSeries.coeff_one, countU_succ]
    simp

private lemma U_eq (r : ℕ) :
    U r = 1 + PowerSeries.X * ∑ c ∈ Finset.range r, U (r - c) * U c := by
  ext n
  cases n with
  | zero =>
    rw [U, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, coeff_zero_X_mul, countU_zero]
    simp
  | succ n =>
    rw [U, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, coeff_succ_X_mul, map_sum]
    have h1 : (if n + 1 = 0 then (1 : ℤ) else 0) = 0 := by simp
    rw [h1, zero_add]
    have hnat : countU (n + 1) r =
        ∑ c ∈ Finset.range r, ∑ i ∈ Finset.range (n + 1), countU i (r - c) * countU (n - i) c :=
      countU_succ n r
    have hint : (countU (n + 1) r : ℤ) =
        ∑ c ∈ Finset.range r, ∑ i ∈ Finset.range (n + 1),
          (countU i (r - c) : ℤ) * (countU (n - i) c : ℤ) := by
      exact_mod_cast hnat
    rw [hint]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [U]

private lemma S_eq (k : ℕ) :
    S k = 1 + PowerSeries.X * ∑ r ∈ Finset.range (k + 1), S (k + 1 - r) * U r := by
  ext n
  cases n with
  | zero =>
    rw [S, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, coeff_zero_X_mul, countS_zero]
    simp
  | succ n =>
    rw [S, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, coeff_succ_X_mul, map_sum]
    have h1 : (if n + 1 = 0 then (1 : ℤ) else 0) = 0 := by simp
    rw [h1, zero_add]
    have hnat : countS (n + 1) k =
        ∑ r ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (n + 1),
          countS i (k + 1 - r) * countU (n - i) r :=
      countS_succ n k
    have hint : (countS (n + 1) k : ℤ) =
        ∑ r ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (n + 1),
          (countS i (k + 1 - r) : ℤ) * (countU (n - i) r : ℤ) := by
      exact_mod_cast hnat
    rw [hint]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [S, U]


-- The outer variable marks the bound parameter. Its coefficients are
-- ordinary length generating functions, elements of ℤ⟦X⟧.
private noncomputable def geom : PowerSeries (PowerSeries ℤ) := mk fun _ => 1

private lemma geom_inv : (1 - X) * geom = 1 := by
  rw [sub_mul, one_mul]
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => rw [map_sub, coeff_zero_X_mul, geom, coeff_mk, coeff_one]; simp
  | succ n => rw [map_sub, coeff_succ_X_mul, geom, coeff_mk, coeff_mk, coeff_one]; simp

private lemma convolution (F G : ℕ → PowerSeries ℤ) (r : ℕ) :
    coeff r ((mk F - C (F 0)) * mk G) =
      ∑ c ∈ Finset.range r, F (r - c) * G c := by
  rw [sub_mul, map_sub, coeff_C_mul, coeff_mk, mul_comm (mk F) (mk G),
    coeff_mul_eq_sum_range, Finset.sum_range_succ]
  simp only [coeff_mk, Nat.sub_self]
  rw [mul_comm (G r) (F 0), add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma outer_U :
    mk U = geom + C X * ((mk U - C (U 0)) * mk U) := by
  refine PowerSeries.ext fun r => ?_
  rw [map_add, coeff_C_mul, convolution, geom, coeff_mk, coeff_mk]
  exact U_eq r

private lemma outer_S :
    X * mk S = X * geom + C X * ((mk S - C (S 0)) * mk U) := by
  refine PowerSeries.ext fun r => ?_
  rw [map_add, coeff_C_mul, convolution]
  cases r with
  | zero => simp [coeff_zero_X_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, geom, coeff_mk, coeff_mk]
    exact S_eq k

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_oeis_a106228.main := by
  intro A hA0 hAeq
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X * A ^ 2) = ((1 : ℤˣ) : ℤ) := by
    simp [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X]
  let W : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X * A ^ 2) 1
  let Y : PowerSeries ℤ := PowerSeries.X * W
  have hW_inv : W * (1 - PowerSeries.X * A ^ 2) = 1 :=
    PowerSeries.invOfUnit_mul (1 - PowerSeries.X * A ^ 2) 1 hconst
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, map_mul, PowerSeries.constantCoeff_X]
  have hW_sub : W - 1 = PowerSeries.X * A ^ 2 * W := by
    linear_combination hW_inv
  have hA_sub : A - 1 = PowerSeries.X * A * W := by
    have hmul := congrArg (fun z => W * z) hAeq
    linear_combination hmul - A * hW_inv + hW_inv
  have hA_one_sub_Y : A * (1 - Y) = 1 := by
    have hY : Y = PowerSeries.X * W := rfl
    linear_combination hA_sub + A * hY
  have hW_quad : W = A + PowerSeries.X * (W - 1) * W := by
    linear_combination hW_sub - hA_sub + PowerSeries.X * A * W * hA_sub -
      PowerSeries.X * W * hW_sub

  -- Substitution at Y = XW is valid because its constant coefficient vanishes.
  let _ : UniformSpace ℤ := ⊥
  have hy : HasEval Y :=
    PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hY0
  let E : PowerSeries (PowerSeries ℤ) →+* PowerSeries ℤ :=
    eval₂Hom (φ := RingHom.id (PowerSeries ℤ)) continuous_id hy
  have ex : E X = Y := by simp [E, coe_eval₂Hom]
  have ec (r : PowerSeries ℤ) : E (C r) = r := by simp [E, coe_eval₂Hom]
  have eg : E geom = A := by
    have inv := congrArg E geom_inv
    rw [map_mul, map_sub, map_one, ex] at inv
    calc
      E geom = A * ((1 - Y) * E geom) := by rw [← mul_assoc, hA_one_sub_Y, one_mul]
      _ = A := by rw [inv, mul_one]
  have eu : E (mk U) = W := by
    have hu := congrArg E outer_U
    simp only [map_add, map_mul, map_sub, ec, eg, U_zero] at hu
    -- The difference of the two quadratic equations has a unit factor.
    have unit : IsUnit (1 - X * (E (mk U) + W - 1)) :=
      isUnit_iff_constantCoeff.mpr (by simp)
    apply unit.mul_left_cancel
    linear_combination hu - hW_quad
  have hs := congrArg E outer_S
  simp only [map_add, map_mul, map_sub, ec, ex, eg, eu] at hs
  have result : A = S 0 := by
    apply X_mul_cancel
    dsimp only [Y] at hs
    linear_combination -(1 - X * A ^ 2) * hs - X * (A - S 0) * hW_inv
  intro n
  rw [result, S, coeff_mk, countS_zero_eq_count]
