import OMAReductions.R_oeis_a117846_R3
open OMA.S_oeis_a117846

namespace A117846Proof

def checkFrom (i x : ℕ) : ℕ → Bool
  | 0 => x % 410 == 0 || x > 41000
  | k+1 => if x > 41000 then true else checkFrom (i+1) (x + x % (i+1)) k

theorem sound (n i k : ℕ) (h : checkFrom i (seqB n i) k = true) :
    seqB n (i+k) ≤ 41000 → seqB n (i+k) % 410 = 0 := by
  induction k generalizing i with
  | zero =>
    simp only [checkFrom, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simpa using (fun (h' : seqB n i ≤ 41000) => h.resolve_right (by omega))
  | succ k ih =>
    by_cases hx : seqB n i > 41000
    · have mono : ∀ j, seqB n i ≤ seqB n (i+j) := by
        intro j
        induction j with
        | zero => simp
        | succ j hj =>
          exact hj.trans (by change seqB n (i+j) ≤ seqB n (i+j) + seqB n (i+j) % (i+j+1); omega)
      have hm := mono (k+1)
      omega
    · have ht : checkFrom (i+1) (seqB n (i+1)) k = true := by
        simpa only [checkFrom, if_neg hx, seqB] using h
      simpa only [show i + (k+1) = (i+1)+k by omega] using ih (i+1) ht

def checkN (n : ℕ) : Bool := checkFrom 0 (2*n-1) 408

theorem soundN (n : ℕ) (h : checkN n = true) :
    seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0 := by
  change checkFrom 0 (seqB n 0) 408 = true at h
  exact sound n 0 408 h

set_option maxRecDepth 100000 in
theorem checked0 : (List.range' 1 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked500 : (List.range' 501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked1000 : (List.range' 1001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked1500 : (List.range' 1501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked2000 : (List.range' 2001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked2500 : (List.range' 2501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked3000 : (List.range' 3001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked3500 : (List.range' 3501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked4000 : (List.range' 4001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked4500 : (List.range' 4501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked5000 : (List.range' 5001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked5500 : (List.range' 5501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked6000 : (List.range' 6001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked6500 : (List.range' 6501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked7000 : (List.range' 7001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked7500 : (List.range' 7501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked8000 : (List.range' 8001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked8500 : (List.range' 8501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked9000 : (List.range' 9001 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked9500 : (List.range' 9501 500).all checkN = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem checked10000 : (List.range' 10001 100).all checkN = true := by
  decide +kernel

theorem allChecked (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10100) : checkN n = true := by
  by_cases h0 : n ≤ 500
  · have hm : n ∈ List.range' 1 500 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
    exact List.all_eq_true.mp checked0 n hm
  by_cases h500 : n ≤ 1000
  · have hm : n ∈ List.range' 501 500 := List.mem_range'.mpr ⟨n - 501, by omega, by omega⟩
    exact List.all_eq_true.mp checked500 n hm
  by_cases h1000 : n ≤ 1500
  · have hm : n ∈ List.range' 1001 500 := List.mem_range'.mpr ⟨n - 1001, by omega, by omega⟩
    exact List.all_eq_true.mp checked1000 n hm
  by_cases h1500 : n ≤ 2000
  · have hm : n ∈ List.range' 1501 500 := List.mem_range'.mpr ⟨n - 1501, by omega, by omega⟩
    exact List.all_eq_true.mp checked1500 n hm
  by_cases h2000 : n ≤ 2500
  · have hm : n ∈ List.range' 2001 500 := List.mem_range'.mpr ⟨n - 2001, by omega, by omega⟩
    exact List.all_eq_true.mp checked2000 n hm
  by_cases h2500 : n ≤ 3000
  · have hm : n ∈ List.range' 2501 500 := List.mem_range'.mpr ⟨n - 2501, by omega, by omega⟩
    exact List.all_eq_true.mp checked2500 n hm
  by_cases h3000 : n ≤ 3500
  · have hm : n ∈ List.range' 3001 500 := List.mem_range'.mpr ⟨n - 3001, by omega, by omega⟩
    exact List.all_eq_true.mp checked3000 n hm
  by_cases h3500 : n ≤ 4000
  · have hm : n ∈ List.range' 3501 500 := List.mem_range'.mpr ⟨n - 3501, by omega, by omega⟩
    exact List.all_eq_true.mp checked3500 n hm
  by_cases h4000 : n ≤ 4500
  · have hm : n ∈ List.range' 4001 500 := List.mem_range'.mpr ⟨n - 4001, by omega, by omega⟩
    exact List.all_eq_true.mp checked4000 n hm
  by_cases h4500 : n ≤ 5000
  · have hm : n ∈ List.range' 4501 500 := List.mem_range'.mpr ⟨n - 4501, by omega, by omega⟩
    exact List.all_eq_true.mp checked4500 n hm
  by_cases h5000 : n ≤ 5500
  · have hm : n ∈ List.range' 5001 500 := List.mem_range'.mpr ⟨n - 5001, by omega, by omega⟩
    exact List.all_eq_true.mp checked5000 n hm
  by_cases h5500 : n ≤ 6000
  · have hm : n ∈ List.range' 5501 500 := List.mem_range'.mpr ⟨n - 5501, by omega, by omega⟩
    exact List.all_eq_true.mp checked5500 n hm
  by_cases h6000 : n ≤ 6500
  · have hm : n ∈ List.range' 6001 500 := List.mem_range'.mpr ⟨n - 6001, by omega, by omega⟩
    exact List.all_eq_true.mp checked6000 n hm
  by_cases h6500 : n ≤ 7000
  · have hm : n ∈ List.range' 6501 500 := List.mem_range'.mpr ⟨n - 6501, by omega, by omega⟩
    exact List.all_eq_true.mp checked6500 n hm
  by_cases h7000 : n ≤ 7500
  · have hm : n ∈ List.range' 7001 500 := List.mem_range'.mpr ⟨n - 7001, by omega, by omega⟩
    exact List.all_eq_true.mp checked7000 n hm
  by_cases h7500 : n ≤ 8000
  · have hm : n ∈ List.range' 7501 500 := List.mem_range'.mpr ⟨n - 7501, by omega, by omega⟩
    exact List.all_eq_true.mp checked7500 n hm
  by_cases h8000 : n ≤ 8500
  · have hm : n ∈ List.range' 8001 500 := List.mem_range'.mpr ⟨n - 8001, by omega, by omega⟩
    exact List.all_eq_true.mp checked8000 n hm
  by_cases h8500 : n ≤ 9000
  · have hm : n ∈ List.range' 8501 500 := List.mem_range'.mpr ⟨n - 8501, by omega, by omega⟩
    exact List.all_eq_true.mp checked8500 n hm
  by_cases h9000 : n ≤ 9500
  · have hm : n ∈ List.range' 9001 500 := List.mem_range'.mpr ⟨n - 9001, by omega, by omega⟩
    exact List.all_eq_true.mp checked9000 n hm
  by_cases h9500 : n ≤ 10000
  · have hm : n ∈ List.range' 9501 500 := List.mem_range'.mpr ⟨n - 9501, by omega, by omega⟩
    exact List.all_eq_true.mp checked9500 n hm
  by_cases h10000 : n ≤ 10100
  · have hm : n ∈ List.range' 10001 100 := List.mem_range'.mpr ⟨n - 10001, by omega, by omega⟩
    exact List.all_eq_true.mp checked10000 n hm
  · omega

end A117846Proof

-- Credit: @dchaplinsky
-- Source: https://oeis.org/A117846
theorem OMA.solution : OMA.R_oeis_a117846_R3.H1 := by
  intro n hn hu
  apply A117846Proof.soundN n
  exact A117846Proof.allChecked n hn hu

