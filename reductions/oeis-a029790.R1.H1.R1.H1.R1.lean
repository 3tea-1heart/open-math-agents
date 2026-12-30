import OMAReductions.R_oeis_a029790_R1_H1_R1
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.GetD

-- Reduction oeis-a029790.R1.H1.R1.H1.R1 of step oeis-a029790.R1.H1.R1.H1
-- Credit: @winsid96
-- Source: https://oeis.org/A029790

/-!
A constant run of d from decimal place i through place 3i+32 forces
d to occur in the cube, for each d from zero to eight. Number the
places from zero at the right. Write d/9 = f/b in lowest terms,
P = 10^i, M = 10^(3i+33), A = M/10^30 and x = n mod P.
Then b n is congruent to C = b x - f P modulo M. With Z = n³ mod M,

    b³ Z = C³ + M K,    |C³| < A.

For positive d the carry K is congruent to f³ modulo 9, so K times
10^30 cannot be divisible by b³. Thus Z div A is exactly
(K times 10^30) div b³. For d = 0 the carry vanishes. A small table
checks that all these 30-place blocks contain d, including padding.

A separate suffix induction checks inputs below 10^22 for the 14
pairs in the parent. The remaining tests concern binary words with
both letters in every full interval of positions [i,3i+32].
-/

namespace OMA.R_oeis_a029790_R1_H1_R1_H1_R1

open OMA.S_oeis_a029790 OMA.R_oeis_a029790_R1

section

/-- Choose f/b = d/9 with common factors removed. -/
lemma parameters (d : ℕ) (hd : d ≤ 8) :
    ∃ b f : ℕ, (d,b,f) ∈ [(0,1,0),(1,9,1),(2,9,2),(3,3,1),(4,9,4),
      (5,9,5),(6,3,2),(7,9,7),(8,9,8)] ∧
      9*f = b*d ∧ 1 ≤ b ∧ b ≤ 9 ∧ f < b ∧
      (b = 1 ∧ f = 0 ∨ 3 ∣ b ∧ 0 < f^3 % 9) := by
  interval_cases d
  · exact ⟨1, 0, by decide⟩
  · exact ⟨9, 1, by decide⟩
  · exact ⟨9, 2, by decide⟩
  · exact ⟨3, 1, by decide⟩
  · exact ⟨9, 4, by decide⟩
  · exact ⟨9, 5, by decide⟩
  · exact ⟨3, 2, by decide⟩
  · exact ⟨9, 7, by decide⟩
  · exact ⟨9, 8, by decide⟩

/- The fixed-width block of the cube contains d. The residue condition
leaves only 81 cases for each digit coprime to 3. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma table_digit (d b f k : ℕ) (h : (d,b,f) ∈ [(0,1,0),(1,9,1),(2,9,2),(3,3,1),(4,9,4),
      (5,9,5),(6,3,2),(7,9,7),(8,9,8)])
    (hk : k < b^3) (hr : k % 9 = f^3 % 9) :
    ∃ j < 30, k * 10^30 / b^3 / 10^j % 10 = d := by
  have check : ([(0,1,0),(1,9,1),(2,9,2),(3,3,1),(4,9,4),
      (5,9,5),(6,3,2),(7,9,7),(8,9,8)] : List (ℕ × ℕ × ℕ)).all
      (fun p => (List.range (p.2.1^3)).all (fun r =>
        r % 9 != p.2.2^3 % 9 || (List.range 30).any (fun j =>
          r * 10^30 / p.2.1^3 / 10^j % 10 == p.1))) = true := by
    decide +kernel
  have step := List.all_eq_true.mp check (d,b,f) h
  have row := List.all_eq_true.mp step k (List.mem_range.mpr hk)
  simp only [hr, bne_self_eq_false, Bool.false_or, List.any_eq_true, List.mem_range,
    beq_iff_eq] at row
  exact row

end

section

/-- An error strictly smaller than the scaling unit cannot change
the quotient, unless the rational part is on a division boundary. -/
lemma stable_quotient {A E T Z C K : ℤ}
    (ha : 0 < A) (he : 0 < E) (hc : -A < C ∧ C < A)
    (hz : E*Z = C + A*T*K)
    (edge : 0 ≤ C ∨ ¬ E ∣ K*T) :
    Z / A = K*T / E := by
  suffices hh : ∀ q : ℤ, q ≤ Z / A ↔ q ≤ K*T / E from
    le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)
  intro q
  rw [Int.le_ediv_iff_mul_le ha,Int.le_ediv_iff_mul_le he]
  constructor
  · intro hq
    by_contra! hlt
    have h₁ := mul_le_mul_of_nonneg_left hq he.le
    have h₂ := mul_le_mul_of_nonneg_left (show K*T+1 ≤ q*E by omega) ha.le
    linarith only [h₁,h₂,hz,hc.2]
  · intro hq
    by_contra! hlt
    have h₁ := mul_lt_mul_of_pos_left hlt he
    rcases edge with pos | notdvd
    · have h₂ := mul_le_mul_of_nonneg_left hq ha.le
      linarith only [h₁,h₂,hz,pos]
    · have ne : q*E ≠ K*T := fun h => notdvd ⟨q,by rw [← h,mul_comm]⟩
      have h₂ := mul_le_mul_of_nonneg_left (show q*E+1 ≤ K*T by omega) ha.le
      linarith only [h₁,h₂,hz,hc.1]

lemma carry_bounds {A E T Z C K : ℤ}
    (ha : 0 < A) (ht : 1 ≤ T) (he : 0 < E) (hc : -A < C ∧ C < A)
    (hlo : 0 ≤ Z) (hhi : Z < A*T) (hz : E*Z = C + A*T*K) :
    0 ≤ K ∧ K ≤ E := by
  have hat : A ≤ A*T := by simpa using mul_le_mul_of_nonneg_left ht ha.le
  constructor
  · by_contra! neg
    have h := mul_le_mul_of_nonneg_left (show K ≤ -1 by omega) (show 0 ≤ A*T by omega)
    linarith only [h,hat,hc.2,hz,mul_nonneg he.le hlo]
  · by_contra! big
    have h := mul_le_mul_of_nonneg_left (show E+1 ≤ K by omega) (show 0 ≤ A*T by omega)
    linarith only [h,hat,hc.1,hz,mul_lt_mul_of_pos_left hhi he]

end

section

lemma carry_of_congruence {b f : ℕ} {A Z C K : ℤ}
    (hb : 1 ≤ b) (ha : 0 < A)
    (ha9 : A ≡ 1 [ZMOD 9]) (hc3 : 3 ∣ b → C ≡ -(f : ℤ) [ZMOD 3])
    (hc : -A < C^3 ∧ C^3 < A) (hc0 : f = 0 → 0 ≤ C)
    (hlo : 0 ≤ Z) (hhi : Z < A*10^30)
    (hcase : b = 1 ∧ f = 0 ∨ 3 ∣ b ∧ 0 < f^3 % 9)
    (hz : (b : ℤ)^3*Z = C^3 + A*10^30*K) :
    0 ≤ K ∧ K < (b : ℤ)^3 ∧ K % 9 = (f : ℤ)^3 % 9 ∧
      Z/A = K*10^30/(b : ℤ)^3 := by
  have he : 0 < (b : ℤ)^3 := by have : 0 < b := hb; positivity
  obtain ⟨hK,hKe⟩ := carry_bounds ha (by norm_num) he hc hlo hhi hz
  rcases hcase with ⟨rfl,rfl⟩ | ⟨hb3,hf⟩
  · have hp := pow_nonneg (hc0 rfl) 3
    have h1 : K < 1 := by
      by_contra! hn
      have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ A*10^30 by positivity)
      norm_num at hz
      linarith
    refine ⟨hK, by norm_num; exact h1, ?_, stable_quotient ha he hc hz (Or.inl hp)⟩
    have : K = 0 := by omega
    simp [this]
  · have h9 : (9 : ℤ) ∣ (b : ℤ)^3 := by
      obtain ⟨x,hx⟩ := hb3
      exact ⟨3*(x : ℤ)^3,by rw [hx]; push_cast; ring⟩
    have hc9 : C^3 ≡ -(f : ℤ)^3 [ZMOD 9] := by
      obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp (hc3 hb3).symm
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(f : ℤ)*3*v^2 - (f : ℤ)^2*v - 3*v^3, ?_⟩
      rw [hv]
      ring
    have hm : A*10^30 ≡ 1 [ZMOD 9] := by
      simpa using ha9.mul (show (10 : ℤ)^30 ≡ 1 [ZMOD 9] by decide)
    have h0 : C^3 + A*10^30*K ≡ 0 [ZMOD 9] := by
      rw [← hz]
      exact (dvd_mul_of_dvd_left h9 Z).modEq_zero_int
    have hv := (hc9.add (hm.mul_right K)).symm.trans h0
    rw [one_mul, neg_add_eq_sub] at hv
    have hr : K ≡ (f : ℤ)^3 [ZMOD 9] := by
      apply Int.modEq_iff_dvd.mpr
      rw [← neg_sub]
      exact dvd_neg.mpr (Int.modEq_zero_iff_dvd.mp hv)
    have hpos : 0 < (f : ℤ)^3 % 9 := by exact_mod_cast hf
    have hn : ¬(9 : ℤ) ∣ K := by
      intro h
      have hu := hr.symm.trans h.modEq_zero_int
      change (f : ℤ)^3 % 9 = 0 % 9 at hu
      omega
    have hnot : ¬ (b : ℤ)^3 ∣ K*10^30 := by
      intro h
      apply hn
      apply Int.modEq_zero_iff_dvd.mp
      have hw := (show (10 : ℤ)^30 ≡ 1 [ZMOD 9] by decide).mul_left K
      rw [mul_one] at hw
      exact hw.symm.trans (h9.trans h).modEq_zero_int
    exact ⟨hK,lt_of_le_of_ne hKe (fun e => hn (e.symm ▸ h9)),hr,
      stable_quotient ha he hc hz (Or.inr hnot)⟩

end

section

/-- Sum a run of identical digits without dividing by nine. -/
lemma run_mod (n d b f i r : ℕ) (hpar : 9*f = b*d)
    (run : ∀ j : ℕ, i ≤ j → j < i+r → n/10^j%10 = d) :
    b*(n % 10^(i+r)) + f*10^i = b*(n % 10^i) + f*10^(i+r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have last := run (i+r) (by omega) (by omega)
    have prev := ih (fun j h jlt => run j h (by omega))
    rw [Nat.add_succ, pow_succ, Nat.mod_mul, last]
    calc
      _ = (b*(n % 10^(i+r)) + f*10^i) + (b*d)*10^(i+r) := by ring
      _ = _ := by rw [prev,← hpar]; ring

lemma small_error {P b f x : ℤ} (hp : 0 < P) (hb : 1 ≤ b) (hb9 : b ≤ 9)
    (hf : 0 ≤ f) (hf' : f < b) (hx : 0 ≤ x) (hx' : x < P) :
    -(P^3*1000) < (b*x-f*P)^3 ∧ (b*x-f*P)^3 < P^3*1000 := by
  have h₁ : -(10*P) < b*x - f*P := by
    nlinarith [mul_nonneg (show 0 ≤ b by omega) hx]
  have h₂ : b*x - f*P < 10*P := by nlinarith
  have h : |b*x-f*P| < 10*P := abs_lt.mpr ⟨h₁,h₂⟩
  have hs := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (3 : ℕ) ≠ 0)
  rw [← abs_pow, mul_pow] at hs
  rw [show (10:ℤ)^3 * P^3 = P^3*1000 by ring] at hs
  exact abs_lt.mp hs

end

section

set_option maxHeartbeats 1200000 in
lemma run_forces_cube (n d i : ℕ) (hd : d ≤ 8) (hlen : 10^(3*i+32) ≤ n)
    (run : ∀ j : ℕ, i ≤ j → j < 3*i+33 → n / 10^j % 10 = d) :
    d ∈ Nat.digits 10 (n^3) := by
  obtain ⟨b,f,ht,hpar,hb,hb9,hf,hcase⟩ := parameters d hd
  let P := 10^i
  let A := 10^(3*i+3)
  let M := A*10^30
  let x := n % P
  let C := (b : ℤ)*x - (f : ℤ)*P
  let Z := n^3 % M
  have hP : 0 < P := by unfold P; positivity
  have hA : 0 < A := by unfold A; positivity
  have hM : M = 10^(3*i+33) := by
    unfold M A
    rw [← pow_add, show 3*i+3+30 = 3*i+33 by omega]
  have hbase : b * (n % M) + f*P = b*x + f*M := by
    rw [hM,show 3*i+33 = i+(2*i+33) by omega]
    exact run_mod n d b f i (2*i+33) hpar (fun j h h' => run j h (by omega))
  have heq : C ≡ (b : ℤ)*n [ZMOD (M : ℤ)] := by
    have hl : (b:ℤ)*(n%M : ℕ) + (f:ℤ)*P = (b:ℤ)*x + (f:ℤ)*M := by
      exact_mod_cast hbase
    have hm : ((n%M : ℕ) : ℤ) ≡ n [ZMOD (M : ℤ)] := by
      rw [Int.natCast_mod]
      exact Int.mod_modEq _ _
    refine Int.ModEq.trans ?_ (hm.mul_left b)
    apply Int.modEq_iff_add_fac.mpr
    exact ⟨f, by unfold C; linarith⟩
  have hZ : (Z : ℤ) ≡ (n : ℤ)^3 [ZMOD (M : ℤ)] := by
    unfold Z
    rw [Int.natCast_mod, Nat.cast_pow]
    exact Int.mod_modEq _ _
  have he3 := heq.pow 3
  rw [mul_pow] at he3
  obtain ⟨K,hK⟩ := Int.modEq_iff_add_fac.mp
    (he3.trans (hZ.mul_left ((b : ℤ)^3)).symm)
  have hx : x < P := Nat.mod_lt _ hP
  have hAc : (A:ℤ) = (P:ℤ)^3*1000 := by
    unfold A P
    push_cast
    rw [pow_add, mul_comm 3 i, pow_mul]
    norm_num
  have hc : -(A:ℤ) < C^3 ∧ C^3 < (A:ℤ) := by
    rw [hAc]
    apply small_error <;> omega
  have h3 : 3 ∣ b → C ≡ -(f:ℤ) [ZMOD 3] := by
    intro h
    have hb3 : (b:ℤ) ≡ 0 [ZMOD 3] :=
      (show (3:ℤ) ∣ b by exact_mod_cast h).modEq_zero_int
    have hp3 : (P:ℤ) ≡ 1 [ZMOD 3] := by
      unfold P
      push_cast
      simpa using (show (10:ℤ) ≡ 1 [ZMOD 3] by decide).pow i
    simpa [C] using (hb3.mul_right x).sub (hp3.mul_left f)
  have ha9 : (A:ℤ) ≡ 1 [ZMOD 9] := by
    unfold A
    push_cast
    simpa using (show (10:ℤ) ≡ 1 [ZMOD 9] by decide).pow (3*i+3)
  have hc0 : f = 0 → 0 ≤ C := by
    intro h
    unfold C
    rw [h]
    simp
    exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hlt : Z < M := Nat.mod_lt _ (by unfold M; positivity)
  unfold M at hK hlt
  push_cast at hK
  obtain ⟨hklo,hkhi,hr,hq⟩ := carry_of_congruence hb (by omega : 0 < (A:ℤ))
    ha9 h3 hc hc0 (by omega : 0 ≤ (Z:ℤ)) (by exact_mod_cast hlt) hcase hK
  let k := K.toNat
  have he : K = (k:ℤ) := (Int.toNat_of_nonneg hklo).symm
  rw [he] at hkhi hr hq
  have hq' : Z/A = k*10^30/b^3 := by exact_mod_cast hq
  obtain ⟨j,hj,digit⟩ := table_digit d b f k ht (by exact_mod_cast hkhi) (by exact_mod_cast hr)
  rw [← hq',Nat.div_div_eq_div_mul] at digit
  have hplace : A * 10^j = 10^(3*i+3+j) := (pow_add _ _ _).symm
  rw [hplace] at digit
  have hs : 10^(3*i+3+j)*10 ∣ M := by
    rw [hM, ← pow_succ]
    exact pow_dvd_pow _ (by omega)
  have heqd : Z / 10^(3*i+3+j) % 10 = n^3 / 10^(3*i+3+j) % 10 := by
    simpa only [Nat.mod_mul_right_div_self] using
      congrArg (fun y : ℕ => y / 10^(3*i+3+j)) (Nat.mod_mod_of_dvd (n^3) hs)
  rw [heqd] at digit
  rw [← digit]
  exact digit_at_mem _ _ ((Nat.pow_le_pow_right (by decide : 0 < 10)
    (show 3*i+3+j ≤ 3*i+32 by omega)).trans (hlen.trans (Nat.le_pow (by decide))))

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6a5d04557fee186bc2b82d9cf35ed2e58c670ad/reductions/oeis-a029790.R1.lean (via LTS Wiki)
-- Credit: @physbuzz for the digit lemmas and suffix induction.
-- Here all leaves at depth 22 are allowed. Earlier termination must be in the list.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
lemma short_pairs (n : ℕ) (hq : qualifies n)
    (scope : (List.range 10).filter (fun d => (Nat.digits 10 n).contains d) ∈ [
  [0, 7], [0, 8], [1, 2], [1, 7], [1, 8],
  [2, 5], [2, 6], [2, 7], [3, 8], [4, 7],
  [5, 7], [5, 8], [6, 8], [7, 8]]) :
    n ∈ ([2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558, 577, 707,
   772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588] : List ℕ) ∨ 10^22 ≤ n := by
  let known := ([2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558, 577, 707,
   772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588] : List ℕ)
  let hit (D : List ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false) (fun _ next a => a != 0 && (D.contains (a%10) || next (a/10)))
  have hit_mem (D : List ℕ) (f a : ℕ) (h : hit D f a = true) :
      ∃ d ∈ D, d ∈ Nat.digits 10 a := by
    induction f generalizing a with
    | zero => exact Bool.noConfusion (show false = true from h)
    | succ f ih =>
      change (a != 0 && (D.contains (a%10) || hit D f (a/10))) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨nz, yes⟩ := h
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero (bne_iff_ne.mp nz))]
      rcases Bool.or_eq_true_iff.mp yes with first | later
      · exact ⟨_, List.contains_iff_mem.mp first, List.mem_cons_self⟩
      · obtain ⟨d,hd,ha⟩ := ih _ later
        exact ⟨d,hd,List.mem_cons_of_mem _ ha⟩
  let scan (D : List ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ next place residue => D.all fun d =>
      let v := residue + place*d
      D.contains (v^2 / place % 10) || D.contains (v^3 / place % 10) ||
        ((hit D 44 (v^2 / (place*10)) || hit D 44 (v^3 / (place*10)) ||
          known.contains v) && next (place*10) v))
  have certificate : ([
  [0, 7], [0, 8], [1, 2], [1, 7], [1, 8],
  [2, 5], [2, 6], [2, 7], [3, 8], [4, 7],
  [5, 7], [5, 8], [6, 8], [7, 8]] : List (List ℕ)).all
      (fun D => scan D 22 1 0) = true := by
    apply all_halves 8
    all_goals apply all_halves 4
    all_goals apply all_halves 2
    all_goals apply all_halves 1
    all_goals dsimp only [known, scan, hit]
    all_goals as_aux_lemma => decide +kernel
  let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
  have membership (d : ℕ) : d ∈ D ↔ d ∈ Nat.digits 10 n := by
    simp only [D, List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨And.right, fun h => ⟨Nat.digits_lt_base (by decide) h,h⟩⟩
  have valid := List.all_eq_true.mp certificate D scope
  have descend (fuel j : ℕ) (lower : 10^j ≤ n)
      (success : scan D fuel (10^j) (n % (10^j)) = true) :
      n ∈ known ∨ 10^(j+fuel) ≤ n := by
    induction fuel generalizing j with
    | zero => exact Or.inr lower
    | succ f ih =>
      let d := n / 10^j % 10
      let v := n % (10^j * 10)
      have digit : d ∈ D := (membership d).mpr (digit_at_mem j n lower)
      have entry := List.all_eq_true.mp success d digit
      have expand : n % 10^j + 10^j * d = v := Nat.mod_mul.symm
      change (D.contains ((n % 10^j + 10^j*d)^2 / 10^j % 10) ||
        D.contains ((n % 10^j + 10^j*d)^3 / 10^j % 10) ||
        ((hit D 44 ((n % 10^j + 10^j*d)^2 / (10^j*10)) ||
          hit D 44 ((n % 10^j + 10^j*d)^3 / (10^j*10)) || known.contains (n % 10^j + 10^j*d)) &&
        scan D f (10^j*10) (n % 10^j + 10^j*d))) = true at entry
      rw [expand] at entry
      have noSq : (v^2 / 10^j % 10) ∉ D := by
        rw [show v^2 / 10^j % 10 = n^2 / 10^j % 10 from suffix_digit n j 2, membership]
        intro bad
        exact (hq.2 _ bad).1 (digit_at_mem j (n^2) (lower.trans (Nat.le_pow (by decide))))
      have noCube : (v^3 / 10^j % 10) ∉ D := by
        rw [show v^3 / 10^j % 10 = n^3 / 10^j % 10 from suffix_digit n j 3, membership]
        intro bad
        exact (hq.2 _ bad).2 (digit_at_mem j (n^3) (lower.trans (Nat.le_pow (by decide))))
      simp only [List.contains_eq_mem, decide_eq_false noSq, decide_eq_false noCube, Bool.false_or,
        Bool.and_eq_true] at entry
      by_cases short : n < 10^j*10
      · have vn : v = n := Nat.mod_eq_of_lt short
        rw [vn] at entry
        rcases Bool.or_eq_true_iff.mp entry.1 with collision | listed
        · have avoid (e : ℕ) (he : ∀ c ∈ D, c ∉ Nat.digits 10 (n^e)) :
              hit D 44 (n^e / (10^j*10)) ≠ true := by
            intro yes
            obtain ⟨c, inside, seen⟩ := hit_mem D 44 (n^e / (10^j*10)) yes
            apply he c inside
            apply (digits_after (n^e) (j+1)).subset
            simpa only [show 10^(j+1) = 10^j*10 by rw [pow_succ]] using seen
          rcases Bool.or_eq_true_iff.mp collision with sq | cube
          · exact (avoid 2 (fun c hc => (hq.2 _ ((membership c).mp hc)).1) sq).elim
          · exact (avoid 3 (fun c hc => (hq.2 _ ((membership c).mp hc)).2) cube).elim
        · exact Or.inl (of_decide_eq_true listed)
      · simpa only [Nat.succ_add, Nat.add_succ] using ih (j+1) (by simpa [pow_succ] using Nat.le_of_not_gt short)
          (by simpa [pow_succ,v] using entry.2)
  exact descend 22 0 (by rw [pow_zero]; exact hq.1) (by rw [pow_zero,Nat.mod_one]; exact valid)

end

section

/-- Strip the constant digit a. What remains is b-a times a decimal
number with digits in {0,1}, in least-significant-first order. -/
lemma pair_value (a b : ℕ) (hab : a < b) (L : List ℕ)
    (letters : ∀ c ∈ L, c = a ∨ c = b) :
    Nat.ofDigits 10 L = a * Nat.ofDigits 10 (List.replicate L.length 1) +
      (b-a) * Nat.ofDigits 10 (L.map fun c => if c = a then 0 else 1) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.map_cons, Nat.ofDigits_cons,
      Nat.ofDigits_cons, Nat.ofDigits_cons, ih (fun x h => letters x (List.mem_cons_of_mem _ h))]
    rcases letters c List.mem_cons_self with heq | heq
    · rw [heq,if_pos rfl]
      ring
    · rw [heq,if_neg (ne_of_gt hab)]
      have he := Nat.sub_add_cancel hab.le
      rw [mul_add (b-a),mul_one]
      conv_lhs => lhs; rw [← he]
      ring

/-- Every full interval [i,3i+32] has both letters, in the binary encoding. -/
lemma both_letters (n a b : ℕ) (hq : qualifies n) (ha : a < b) (hb : b ≤ 8)
    (letters : ∀ c ∈ Nat.digits 10 n, c = a ∨ c = b) :
    let w := (Nat.digits 10 n).map fun c => if c = a then 0 else 1
    ∀ i : ℕ, 3*i+32 < w.length → ∀ u : ℕ, u ≤ 1 →
      ∃ j : ℕ, i ≤ j ∧ j < 3*i+33 ∧ w.getD j 0 = u := by
  intro w i hi u hu
  have hi' : 3*i+32 < (Nat.digits 10 n).length := by simpa [w] using hi
  have hlen := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp hi'
  have hp (j : ℕ) (hj : j < 3*i+33) : 10^j ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show j ≤ 3*i+32 by omega)).trans hlen
  by_contra hnone
  let d := if u = 0 then b else a
  have hd : d ≤ 8 := by unfold d; split <;> omega
  have run (j : ℕ) (hij : i ≤ j) (hj : j < 3*i+33) : n / 10^j % 10 = d := by
    have hm : w.getD j 0 ≠ u := fun h => hnone ⟨j,hij,hj,h⟩
    have hj' : j < (Nat.digits 10 n).length := by omega
    have he : w.getD j 0 = if n / 10^j % 10 = a then 0 else 1 := by
      rw [List.getD_eq_getElem _ _ (show j < w.length by omega),← Nat.getD_digits n j
        (by decide : 2 ≤ 10),List.getD_eq_getElem _ _ hj']
      unfold w
      rw [List.getElem_map]
    have hletters := letters _ (digit_at_mem j n (hp j hj))
    unfold d
    split at he <;> split <;> omega
  have hmem := digit_at_mem i n (hp i (by omega))
  rw [run i le_rfl (by omega)] at hmem
  exact (hq.2 d hmem).2 (run_forces_cube n d i hd hlen run)

end

/-- With a zero digit the candidates are 7 or 8 times the value of a
word of zeros and ones read in base ten. -/
def H1 : Prop :=
  ∀ b ∈ ([7,8] : List ℕ), ∀ w : List ℕ,
    (∀ v ∈ w, v ≤ 1) → 23 ≤ w.length →
    (∀ i : ℕ, 3*i+32 < w.length → ∀ u : ℕ, u ≤ 1 →
      ∃ j : ℕ, i ≤ j ∧ j < 3*i+33 ∧ w.getD j 0 = u) →
    let n := b * Nat.ofDigits 10 w
    10^(w.length-1) ≤ n →
    ∃ d ∈ [0,b], d ∈ Nat.digits 10 (n^2) ∨ d ∈ Nat.digits 10 (n^3)

/-- With two positive digits the small digit contributes a multiple
of the repunit, and the word selects positions of the large digit. -/
def H2 : Prop :=
  ∀ a b : ℕ, [a,b] ∈ [[1, 2], [1, 7], [1, 8], [2, 5], [2, 6], [2, 7],
      [3, 8], [4, 7], [5, 7], [5, 8], [6, 8], [7, 8]] → ∀ w : List ℕ,
    (∀ v ∈ w, v ≤ 1) → 23 ≤ w.length →
    (∀ i : ℕ, 3*i+32 < w.length → ∀ u : ℕ, u ≤ 1 →
      ∃ j : ℕ, i ≤ j ∧ j < 3*i+33 ∧ w.getD j 0 = u) →
    let n := a * Nat.ofDigits 10 (List.replicate w.length 1) + (b-a)*Nat.ofDigits 10 w
    10^(w.length-1) ≤ n →
    ∃ d ∈ [a,b], d ∈ Nat.digits 10 (n^2) ∨ d ∈ Nat.digits 10 (n^3)

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1_H1_R1.H1 := by
  intro zero pos n hq hs
  rcases short_pairs n hq hs with known | big
  · exact known
  let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
  have classify : ∀ V ∈ ([
  [0, 7], [0, 8], [1, 2], [1, 7], [1, 8],
  [2, 5], [2, 6], [2, 7], [3, 8], [4, 7],
  [5, 7], [5, 8], [6, 8], [7, 8]] : List (List ℕ)),
      let a := V.getD 0 0
      let b := V.getD 1 0
      V = [a,b] ∧ a < b ∧ b ≤ 8 ∧
        ((a = 0 ∧ b ∈ [7,8]) ∨ [a,b] ∈ [[1, 2], [1, 7], [1, 8], [2, 5], [2, 6], [2, 7],
      [3, 8], [4, 7], [5, 7], [5, 8], [6, 8], [7, 8]]) := by
    decide +kernel
  let a := D.getD 0 0
  let b := D.getD 1 0
  obtain ⟨he,ha,hb,hclass⟩ := classify D hs
  have membership (d : ℕ) : d ∈ [a,b] ↔ d ∈ Nat.digits 10 n := by
    change d ∈ [D.getD 0 0,D.getD 1 0] ↔ _
    rw [← he]
    simp only [D,List.mem_filter,List.mem_range,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨Nat.digits_lt_base (by decide) h,h⟩⟩
  have letters (d : ℕ) (h : d ∈ Nat.digits 10 n) : d = a ∨ d = b := by
    simpa using (membership d).mpr h
  let w := (Nat.digits 10 n).map fun c => if c = a then 0 else 1
  have binary (v : ℕ) (hv : v ∈ w) : v ≤ 1 := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    split <;> decide
  have length : 23 ≤ w.length := by
    rw [show w.length = (Nat.digits 10 n).length by simp [w]]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr big
  have lower : 10^(w.length-1) ≤ n := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp
    have : w.length = (Nat.digits 10 n).length := by simp [w]
    omega
  have both := both_letters n a b hq ha hb letters
  have value : a * Nat.ofDigits 10 (List.replicate w.length 1) +
      (b-a)*Nat.ofDigits 10 w = n := by
    rw [show w.length = (Nat.digits 10 n).length by simp [w]]
    exact (pair_value a b ha _ letters).symm.trans (Nat.ofDigits_digits 10 n)
  have hit : ∃ d ∈ [a,b], d ∈ Nat.digits 10 (n^2) ∨ d ∈ Nat.digits 10 (n^3) := by
    rcases hclass with ⟨h0,hm⟩ | hm
    · have h : a = 0 := h0
      rw [h,zero_mul,zero_add,Nat.sub_zero] at value
      have r := zero b hm w binary length both
      dsimp only at r
      rw [value] at r
      rw [h]
      exact r lower
    · have r := pos a b hm w binary length both
      dsimp only at r
      rw [value] at r
      exact r lower
  obtain ⟨d,hd,hor⟩ := hit
  obtain ⟨hsq,hcu⟩ := hq.2 d ((membership d).mp hd)
  exact (hor.elim hsq hcu).elim

end OMA.R_oeis_a029790_R1_H1_R1_H1_R1
