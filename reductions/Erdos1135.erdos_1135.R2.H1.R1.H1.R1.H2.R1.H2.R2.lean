import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H2.R2 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @everysinglething
--
-- Refine the 13 depth-ten resistant 7 (mod 8) classes modulo 1024 to modulo 2^18 = 262144.
-- Survivors of the depth-18 search are grouped into four hypotheses as 64-bit word lists;
-- all other subclasses satisfy T^[j] b < b and 3^t * 2^(18-j) <= 2^18 for some j <= 18,
-- giving T^[j] (2^18 * x + b) < 2^18 * x + b by residue_affine (kernel-checked).

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R2

open Function

/-- Depth-18 resistant subclasses, group 1. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [1225050983799722305, 1243276209368871281, 1243346857285923185, 18367758639047025]
  let b := [4616277958087149660, 4917948764377318480, 4922505070769605724, 4922522732748868700]
  let c := [11565279717616025616, 13297018777700438024, 13297054373844127768, 13297054511828340760]
  let d := [3324263627957085190, 2891319929404006404, 3324254694425109506, 3324263593461031942]
  (∀ n : ℕ, 2048 < n → n % 1024 = 47 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 207 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 303 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 463 →
    (d.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 2. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [18428728571371421423, 18392699774357700263, 18356224575617859310, 18428728499435962095]
  let b := [5189351888562438160, 6360287791678771264, 6360278978405879888, 6360287757117427792]
  let c := [588883189329043464, 2315978462121042464, 2894726198610240040, 2894726181396816424]
  (∀ n : ℕ, 2048 < n → n % 1024 = 239 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 623 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 879 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 3. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [10746140226940171665, 13084598530604924317, 13093641531633302941, 2717347991240685725]
  let b := [6115846346401339805, 6115846355112775837, 5790373321138723225, 6115704754369681821]
  let c := [14142714622205264069, 14142715726078968005, 288517372380446853, 14142429853055746117]
  (∀ n : ℕ, 2048 < n → n % 1024 = 111 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 495 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 1007 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

/-- Depth-18 resistant subclasses, group 4. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let a := [11235111402734302122, 11239642347747357610, 11239642626513310634, 824505539343627050]
  let b := [9429498421690682570, 12032149887538351338, 12033282623791615210, 12033282693483103466]
  let c := [15806332155616092121, 1322755754059389833, 15659613324072771417, 15805766968051818457]
  (∀ n : ℕ, 2048 < n → n % 1024 = 559 →
    (a.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 719 →
    (b.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n) ∧
  (∀ n : ℕ, 2048 < n → n % 1024 = 751 →
    (c.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true →
    ∃ k : ℕ, T^[k] n < n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn _h8 hres
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  change ∃ k : ℕ, T^[k] n < n

  have lift (b x : ℕ) (j : Fin 19) (hdrop : T^[j.val] b < b)
      (hslope : T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      T^[j.val] (262144 * x + b) < 262144 * x + b := by
    let d : ℕ := 2 ^ (18 - j.val)
    have hj : j.val ≤ 18 := Nat.le_of_lt_succ j.isLt
    have hd : 2 ^ j.val * d = 262144 := by
      dsimp [d]
      rw [← pow_add, show j.val + (18 - j.val) = 18 by omega] <;> decide
    obtain ⟨a, ha⟩ :=
      OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1.residue_affine
        T (fun _ => rfl) j.val b
    have hs := ha d
    rw [hd] at hs
    have had : a * d ≤ 262144 := by omega
    have hcalc : T^[j.val] (262144 * x + b) = a * d * x + T^[j.val] b := by
      calc
        T^[j.val] (262144 * x + b) =
            T^[j.val] (2 ^ j.val * (d * x) + b) := by rw [← Nat.mul_assoc, hd]
        _ = _ := by rw [ha, Nat.mul_assoc]
    rw [hcalc]
    have hmul := Nat.mul_le_mul_right x had
    omega

  have finish (r : ℕ) (hr : n % 1024 = r) (words : List ℕ)
      (hcore : (words.getD (((n / 1024) % 256) / 64) 0).testBit (((n / 1024) % 256) % 64) = true → ∃ k : ℕ, T^[k] n < n)
      (hcert : ∀ q : Fin 256, (words.getD (q.val / 64) 0).testBit (q.val % 64) ≠ true →
        let b := 1024 * q.val + r
        ∃ j : Fin 19, T^[j.val] b < b ∧
          T^[j.val] (262144 + b) ≤ 262144 + T^[j.val] b) :
      ∃ k : ℕ, T^[k] n < n := by
    let q : Fin 256 := ⟨(n / 1024) % 256, Nat.mod_lt _ (by decide)⟩
    let x : ℕ := (n / 1024) / 256
    let b := 1024 * q.val + r
    by_cases hm : (words.getD (q.val / 64) 0).testBit (q.val % 64) = true
    · exact hcore hm
    · obtain ⟨j, hdrop, hslope⟩ := hcert q hm
      have hnq : n = 262144 * x + b := by
        have hq := Nat.mod_add_div (n / 1024) 256
        have hn' := Nat.mod_add_div n 1024
        dsimp [x, b, q]
        omega
      refine ⟨j.val, ?_⟩
      rw [hnq]
      exact lift b x j hdrop hslope

  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  rcases hres with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · refine finish 47 hr [1225050983799722305, 1243276209368871281, 1243346857285923185, 18367758639047025] (h1.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 111 hr [10746140226940171665, 13084598530604924317, 13093641531633302941, 2717347991240685725] (h3.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 207 hr [4616277958087149660, 4917948764377318480, 4922505070769605724, 4922522732748868700] (h1.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 239 hr [18428728571371421423, 18392699774357700263, 18356224575617859310, 18428728499435962095] (h2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 303 hr [11565279717616025616, 13297018777700438024, 13297054373844127768, 13297054511828340760] (h1.2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 463 hr [3324263627957085190, 2891319929404006404, 3324254694425109506, 3324263593461031942] (h1.2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 495 hr [6115846346401339805, 6115846355112775837, 5790373321138723225, 6115704754369681821] (h3.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 559 hr [11235111402734302122, 11239642347747357610, 11239642626513310634, 824505539343627050] (h4.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 623 hr [5189351888562438160, 6360287791678771264, 6360278978405879888, 6360287757117427792] (h2.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 719 hr [9429498421690682570, 12032149887538351338, 12033282623791615210, 12033282693483103466] (h4.2.1 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 751 hr [15806332155616092121, 1322755754059389833, 15659613324072771417, 15805766968051818457] (h4.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 879 hr [588883189329043464, 2315978462121042464, 2894726198610240040, 2894726181396816424] (h2.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel
  · refine finish 1007 hr [14142714622205264069, 14142715726078968005, 288517372380446853, 14142429853055746117] (h3.2.2 n hn hr) ?_
    dsimp only [T]
    decide +kernel

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H2_R2
