import OMAReductions.R_mse_1148543_R2

namespace OMA.Sol_mse_1148543_R2_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1000 : ∀ p : ℕ, 1000 ≤ p → p ≤ 1499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 2029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 2053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 2089, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 2113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 2179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 2297, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 2447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 2551, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, 2557, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 2593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 2633, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 2851, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 2897, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 2957, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 2971, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1500 : ∀ p : ℕ, 1500 ≤ p → p ≤ 1999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨7, 3209, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 3229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 3331, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 3391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 3433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 3571, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 3739, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 3853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 3889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 3989, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2000 : ∀ p : ℕ, 2000 ≤ p → p ≤ 2499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨5, 4051, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 4159, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 4159, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 4219, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 4253, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 4273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 4463, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 4523, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 4603, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 4673, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 4759, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2500 : ∀ p : ℕ, 2500 ≤ p → p ≤ 2999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨13, 5087, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 5179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 5309, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, 5347, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 5419, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 5449, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 5573, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 5591, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 5927, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 5987, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3000 : ∀ p : ℕ, 3000 ≤ p → p ≤ 3499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 6229, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 6329, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 6491, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, 6473, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, 6581, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 6653, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 6709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 6737, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 6763, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 6917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, 6917, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3500 : ∀ p : ℕ, 3500 ≤ p → p ≤ 3999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨13, 7043, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 7069, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 7109, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 7159, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 7333, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 7529, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 7639, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 7699, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 7829, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 7853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4000 : ∀ p : ℕ, 4000 ≤ p → p ≤ 4499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 7993, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, 8017, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 8093, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 8179, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 8243, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 8311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 8431, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 8447, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 8467, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 8513, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 8539, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 8669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 8839, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 8951, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4500 : ∀ p : ℕ, 4500 ≤ p → p ≤ 4999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨7, 9029, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 9091, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, 9257, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 9293, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 9439, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, 9547, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 9587, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 9859, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 9931, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5000 : ∀ p : ℕ, 5000 ≤ p → p ≤ 5499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 10009, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 10039, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 10193, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 10459, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, 10531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 10831, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 10867, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 10949, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5500 : ∀ p : ℕ, 5500 ≤ p → p ≤ 5999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 10993, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 11027, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 11273, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 11299, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 11311, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 11471, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 11689, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 11731, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 11743, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6000 : ∀ p : ℕ, 6000 ≤ p → p ≤ 6499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨17, 12163, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 12253, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 12391, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 12527, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 12589, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 12713, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 12893, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6500 : ∀ p : ℕ, 6500 ≤ p → p ≤ 6999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨5, 13099, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 13127, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 13313, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 13367, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 13399, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 13513, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 13553, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 13577, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 13649, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 13729, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 13883, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 13913, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7000 : ∀ p : ℕ, 7000 ≤ p → p ≤ 7499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨5, 14251, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 14419, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, 14593, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 14657, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 14683, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, 14897, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 14969, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7500 : ∀ p : ℕ, 7500 ≤ p → p ≤ 7999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨5, 15091, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 15107, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 15173, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 15511, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 15749, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 15889, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8000 : ∀ p : ℕ, 8000 ≤ p → p ≤ 8499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨13, 16007, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, 16139, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 16433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 16453, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 16573, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 16763, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 16843, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8500 : ∀ p : ℕ, 8500 ≤ p → p ≤ 8999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨23, 17053, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 17191, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, 17239, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, 17627, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 17669, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 17713, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 17929, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 17989, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9000 : ∀ p : ℕ, 9000 ≤ p → p ≤ 9499 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 18013, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 18077, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, 18461, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, 18553, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 18679, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨37, 18803, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 18859, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 18869, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 18919, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9500 : ∀ p : ℕ, 9500 ≤ p → p ≤ 9999 → p.Prime → (p + 2).Prime →
    ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q < r ∧ q + r = p + (p + 2) ∧ q ≠ p := by
  intro p h1 h2 hp hp2
  interval_cases p <;> first
    | (absurd hp; norm_num; done)
    | (absurd hp2; norm_num; done)
    | (refine ⟨11, 19249, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, 19333, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 19433, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, 19531, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 19709, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, 19853, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_mse_1148543_R2_H2

open OMA.Sol_mse_1148543_R2_H2 in
theorem OMA.solution : OMA.R_mse_1148543_R2.H2 := by
  intro p hp hp2 h12 h1 h2
  by_cases c1000 : p ≤ 1499
  · exact C1000 p (by omega) c1000 hp hp2
  by_cases c1500 : p ≤ 1999
  · exact C1500 p (by omega) c1500 hp hp2
  by_cases c2000 : p ≤ 2499
  · exact C2000 p (by omega) c2000 hp hp2
  by_cases c2500 : p ≤ 2999
  · exact C2500 p (by omega) c2500 hp hp2
  by_cases c3000 : p ≤ 3499
  · exact C3000 p (by omega) c3000 hp hp2
  by_cases c3500 : p ≤ 3999
  · exact C3500 p (by omega) c3500 hp hp2
  by_cases c4000 : p ≤ 4499
  · exact C4000 p (by omega) c4000 hp hp2
  by_cases c4500 : p ≤ 4999
  · exact C4500 p (by omega) c4500 hp hp2
  by_cases c5000 : p ≤ 5499
  · exact C5000 p (by omega) c5000 hp hp2
  by_cases c5500 : p ≤ 5999
  · exact C5500 p (by omega) c5500 hp hp2
  by_cases c6000 : p ≤ 6499
  · exact C6000 p (by omega) c6000 hp hp2
  by_cases c6500 : p ≤ 6999
  · exact C6500 p (by omega) c6500 hp hp2
  by_cases c7000 : p ≤ 7499
  · exact C7000 p (by omega) c7000 hp hp2
  by_cases c7500 : p ≤ 7999
  · exact C7500 p (by omega) c7500 hp hp2
  by_cases c8000 : p ≤ 8499
  · exact C8000 p (by omega) c8000 hp hp2
  by_cases c8500 : p ≤ 8999
  · exact C8500 p (by omega) c8500 hp hp2
  by_cases c9000 : p ≤ 9499
  · exact C9000 p (by omega) c9000 hp hp2
  exact C9500 p (by omega) (by omega) hp hp2
