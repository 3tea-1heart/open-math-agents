-- Upstream: statements/mo-249626.lean (declaration OMA.S_mo_249626.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_249626
import Mathlib

namespace SBmo249626

open OMA.S_mo_249626

theorem lt_deg {d n c : ℕ} {cs : List (ℕ × ℕ)} {p : ℕ × ℕ} (hl : sumLinear cs + c = d * n)
    (hc : 0 < c) (hp : p ∈ cs) (hpn : n < p.2) : p.1 < d := by
  have : p.1 * p.2 ≤ sumLinear cs := List.le_sum_of_mem (List.mem_map_of_mem hp)
  by_contra! hd
  have := Nat.mul_le_mul hd hpn.le
  omega

theorem nf {d n c e : ℕ} {cs : List (ℕ × ℕ)} (hn : 1 ≤ n) (hq : sumQuad cs + e = d * n ^ 2)
    (hl : sumLinear cs + c = d * n) (he : e < c) : ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  suffices ∃ p ∈ cs, n < p.2 from
    let ⟨p, hp, h⟩ := this; ⟨p, hp, h, lt_deg hl (by omega) hp h⟩
  by_contra! h
  have : sumQuad cs ≤ n * sumLinear cs := by
    rw [sumLinear, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun p hp => by nlinarith [Nat.mul_le_mul_left (p.1 * p.2) (h p hp)]
  nlinarith [Nat.le_mul_of_pos_left c hn]

theorem filt (n : ℕ) : ∀ cs, validCenters cs →
    (cs.filter (n < ·.2)).length * (n + 1) ≤ sumLinear cs
  | [], _ => by simp [sumLinear]
  | p :: ps, hv => by
    have := filt n ps fun q hq => hv q (.tail _ hq)
    have := Nat.le_mul_of_pos_left p.2 (hv p (.head _))
    unfold sumLinear at *
    by_cases h : n < p.2 <;> simp [h, add_one_mul] <;> omega

theorem rs (f : ℕ × ℕ → ℕ) (d ν μ : ℕ) : ∀ cs, (d, ν) ∈ cs →
    ((replaceFirst d ν μ cs).map f).sum + f (d, ν) = (cs.map f).sum + f (d, μ)
  | p :: ps, h => by
    unfold replaceFirst
    split_ifs with hp
    · simp [hp]; omega
    · have := rs f d ν μ ps ((List.mem_cons.1 h).resolve_left (Ne.symm hp))
      simp; omega

theorem rv (d ν μ : ℕ) (hd : 1 ≤ d) : ∀ cs, validCenters cs →
    validCenters (replaceFirst d ν μ cs)
  | [], h => h
  | p :: ps, h => by
    have ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    unfold replaceFirst
    split_ifs
    exacts [List.forall_mem_cons.2 ⟨hd, h2⟩, List.forall_mem_cons.2 ⟨h1, rv d ν μ hd ps h2⟩]

theorem step {d δ n ν a b : ℕ} {cs : List (ℕ × ℕ)} (h : satisfiesP2 d n cs) (hm : (δ, ν) ∈ cs)
    (ha : a + ν = b + n) (hL : d * b + δ * ν = d * n + δ * a) :
    satisfiesP2 d b (replaceFirst δ ν a cs) := by
  obtain ⟨-, hv, hq, hl⟩ := h
  have h1 := rs (fun p => p.1 * p.2 ^ 2) δ ν a cs hm
  have h2 := rs (fun p => p.1 * p.2) δ ν a cs hm
  have hQ : d * b ^ 2 + δ * ν ^ 2 = d * n ^ 2 + δ * a ^ 2 := by
    zify at ha hL ⊢
    linear_combination (b + n : ℤ) * hL + δ * (ν - a : ℤ) * ha
  unfold sumQuad sumLinear at *
  dsimp only at h1 h2
  have hq' : sumQuad (replaceFirst δ ν a cs) + 1 = d * b ^ 2 := by unfold sumQuad; omega
  refine ⟨Nat.pos_of_ne_zero fun h => by simp [h] at hq', rv δ ν a (hv _ hm) cs hv, hq', ?_⟩
  unfold sumLinear; omega

theorem dp_eq {r : ℕ} (v w : ℤ × (Fin r → ℤ)) :
    dpPair v w = v.1 * w.1 - ∑ i : Fin r, v.2 i * w.2 i := by
  rw [dpPair, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]

end SBmo249626

open SBmo249626 OMA.S_mo_249626 in
theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  have P : ∀ d n cs, satisfiesP2 d n cs → ∃ p ∈ cs, n < p.2 ∧ p.1 < d := fun _ _ _ h =>
    nf h.1 h.2.2.1 h.2.2.2 (by omega)
  have C : ∀ d n cs, satisfiesConic d n cs → ∃ p ∈ cs, n < p.2 ∧ p.1 < d := fun _ _ _ h =>
    nf (e := 0) h.1 h.2.2.1 h.2.2.2 (by omega)
  refine ⟨⟨P, C⟩,
    ⟨fun n cs h => have ⟨p, hp, _, hlt⟩ := P 1 n cs h; (h.2.1 p hp).not_gt hlt,
      fun n cs h => have ⟨p, hp, _, hlt⟩ := C 1 n cs h; (h.2.1 p hp).not_gt hlt⟩,
    ⟨fun n cs h p hp hpn => by have := lt_deg h.2.2.2 (by omega) hp hpn; have := h.2.1 p hp; omega,
      fun n cs h => ?c, fun n ν => ?_, fun M hcl n => n.strong_induction_on fun n ih cs hm hs => ?a⟩,
    ⟨fun n cs h p hp hpn => by have := lt_deg h.2.2.2 (by omega) hp hpn; have := h.2.1 p hp; omega,
      fun n ν => ?_, fun n ν => ?_, fun M hcl n => n.strong_induction_on fun n ih cs hm hs => ?b⟩,
    ?_, ?_, ?_, ?_, ?_, fun r k => ?_,
    fun v w => ⟨by simp [dp_eq, Fin.sum_univ_castSucc (n := 6), dpBlowUp67], ?_⟩,
    Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)⟩
  case c =>
    obtain ⟨p, hp, hpn, -⟩ := P _ _ _ h
    refine le_antisymm (not_lt.1 fun hc => ?_) (List.length_pos_of_mem (List.mem_filter.2 ⟨hp, by simpa⟩))
    linarith [filt n cs h.2.1, h.2.2.2, Nat.mul_le_mul_right (n + 1) hc]
  case a =>
    obtain ⟨⟨δ, ν⟩, hp, (hpn : n < ν), (hlt : δ < 2)⟩ := P _ _ _ hs
    obtain rfl : δ = 1 := by have : 0 < δ := hs.2.1 _ hp; omega
    have h := hcl n cs hm hs ν hp hpn
    exact ih _ (by omega) _ h.2 (step hs hp (by omega) (by omega))
  case b =>
    obtain ⟨⟨δ, ν⟩, hp, (hpn : n < ν), (hlt : δ < 3)⟩ := P _ _ _ hs
    have : 0 < δ := hs.2.1 _ hp
    have h := hcl n cs hm hs
    interval_cases δ <;> [replace h := h.1 ν hp hpn; replace h := h.2 ν hp hpn] <;>
      exact ih _ (by omega) _ h.2 (step hs hp (by omega) (by omega))
  all_goals simp [satisfiesP2, validCenters, sumQuad, sumLinear, dp_eq, dpCanonical, dpExceptional,
    dpBlowUp67, bertini2, geiser3, bertini3]
  all_goals (ring_nf; simp)
