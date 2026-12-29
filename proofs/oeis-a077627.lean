import OMAStatements.S_oeis_a077627
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_oeis_a077627

namespace CubicExponentCheck

-- A block advances the ordinary continued fraction by 2^depth digits.
def jump (D h : ℕ) : ℕ → State → State
  | 0, s => step D h s
  | k+1, s => jump D h k (jump D h k s)

lemma state_jump (D start depth : ℕ) :
    state D (start+2^depth) = jump D (Nat.sqrt D) depth (state D start) := by
  induction depth generalizing start with
  | zero => simp [state, jump]
  | succ k ih =>
    rw [show start+2^(k+1)=start+2^k+2^k by ring, ih (start+2^k), ih start, jump]

abbrev D : ℕ := 68630377364882

lemma root_D : Nat.sqrt D = 8284345 := (Nat.eq_sqrt.mpr (by decide)).symm

-- Infer the input state and index directly from the preceding certificate.
lemma advance {start : ℕ} {left : State} (hs : state D start = left)
    (depth : ℕ) (right : State) (work : jump D 8284345 depth left = right := by decide +kernel) :
    state D (start+2^depth) = right := by
  rw [state_jump, hs, root_D, work]

-- Each displayed endpoint is independently recomputed by the Lean kernel.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
lemma trace_endpoint : state D 722190 = (8284345,1) := by
  have h0 : state D 0 = (0,1) := rfl
  have h1 := advance h0 15 (8130119,1113337)
  have h2 := advance h1 15 (5239812,6942601)
  have h3 := advance h2 15 (8237586,7395553)
  have h4 := advance h3 15 (8191607,1018721)
  have h5 := advance h4 15 (3981738,5393017)
  have h6 := advance h5 15 (6818997,1559809)
  have h7 := advance h6 15 (7344177,2750407)
  have h8 := advance h7 15 (7486306,7869182)
  have h9 := advance h8 15 (8069178,697207)
  have h10 := advance h9 15 (7876282,4819714)
  have h11 := advance h10 15 (7510892,1166329)
  have h12 := advance h11 15 (5531710,4253102)
  have h13 := advance h12 15 (6114407,12059719)
  have h14 := advance h13 15 (780029,8968057)
  have h15 := advance h14 15 (4492381,8612023)
  have h16 := advance h15 15 (1526740,9063778)
  have h17 := advance h16 15 (4207870,10609106)
  have h18 := advance h17 15 (7097914,3700354)
  have h19 := advance h18 15 (4283666,4851854)
  have h20 := advance h19 15 (6039594,7614127)
  have h21 := advance h20 15 (5711112,8616082)
  have h22 := advance h21 15 (5426886,6165074)
  have h23 := advance h22 10 (5251472,11677106)
  have h24 := advance h23 8 (5967838,4491679)
  have h25 := advance h24 3 (5975062,2724802)
  have h26 := advance h25 2 (7360280,2133358)
  have h27 := advance h26 1 (8284345,1)
  exact h27

lemma table_digit : (16568690 : ℤ) ∈ periodTerms (3^29-1) := by
  rw [show (3:ℕ)^29-1=D by decide]
  refine ⟨722189, ?_⟩
  change partialQuotient D 722190 = _
  rw [partialQuotient, trace_endpoint, root_D]
  decide

end CubicExponentCheck

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077627.main) := by
  intro claim
  obtain ⟨z, hg, _, _, _, plain⟩ := claim 29 (by decide)
  have noPower : ¬ ∃ k : ℕ, 29=3^(k+1) := by
    rintro ⟨k, hk⟩
    have hd : 3 ∣ (29:ℕ) := hk ▸ dvd_pow_self _ (by omega)
    omega
  have hmax := hg.2 CubicExponentCheck.table_digit
  have upper : ⌈comparison 29⌉ ≤ 16568689 := by
    apply Int.ceil_le.mpr
    have hi : Real.sqrt ((3:ℝ)^29) ≤ 16568691/2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num [comparison]
    linarith
  rw [plain noPower] at hmax
  omega
