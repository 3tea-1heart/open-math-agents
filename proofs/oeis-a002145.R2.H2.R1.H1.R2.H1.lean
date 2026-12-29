import OMAReductions.R_oeis_a002145_R2_H2_R1_H1_R2

-- Step oeis-a002145.R2.H2.R1.H1.R2.H1
-- Credit: @Falcury
-- The sibling R4.H1 covers 66 to 2400 by trial division.
-- Here 113 suffices as the first-prime bound, and 1174 forces it.
namespace FirstSummand

-- Trial division from @ChaloupeMusic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/oeis-a002145.R4.H1.lean#L14-L61 (via LTS Wiki)
def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


-- Seven bits per entry, least significant first, indexed from e = 514.
def first (i : ℕ) : ℕ :=
  (0xda7488d2215e851b242a94ad4ee1524469d0b2488d1a142bd0a352853a954911a7428d22152851a342851a442c90a352853af78911ad42a5524469d0a34885c21468d0a15e9d22348854a146a50a4469d0a348851a1428d3a15e911bb42a54a446ed0a346850af42b592a52a53a764911a34285da4468d0a1709d22348857a146bd0a352853a9488d1a1428d0a170b522354857a7488d22152853a9488d1a1428d2215e851a9429d4a4468d0a146910af42911a442a50a376852234e85da446c90a35e85 >>> (7*i)) % 128

def entry (i : ℕ) :=
  let r := first i
  decide (r ≤ 113) && ptest r && (r % 4 == 1) && ptest (514+4*i-r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pairs : (List.range 224).all entry = true := by
  decide +kernel

theorem cover (e : ℕ) (hl : 512 < e) (hu : e ≤ 1406) (he : e % 4 = 2) :
    ∃ r ≤ 113, r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime := by
  let i := (e-514)/4
  have eq : 514+4*i = e := by unfold i; omega
  have h := List.all_eq_true.mp pairs i (List.mem_range.mpr (by unfold i; omega))
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq, ptest_iff, beq_iff_eq, eq] at h
  exact ⟨first i,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

set_option maxHeartbeats 0 in
theorem sharp (r : ℕ) (hr : r < 113) (hp : r.Prime) (hm : r % 4 = 1) :
    ¬ (1174-r).Prime := by
  have cert : (List.range 113).all (fun n =>
      !(ptest n && (n % 4 == 1) && ptest (1174-n))) = true := by decide +kernel
  have h := List.all_eq_true.mp cert r (List.mem_range.mpr hr)
  intro hq
  simp [(ptest_iff _).mpr hp,hm,(ptest_iff _).mpr hq] at h

end FirstSummand

theorem OMA.solution : OMA.R_oeis_a002145_R2_H2_R1_H1_R2.H1 := by
  intro e hl hu he
  obtain ⟨r,hr,h⟩ := FirstSummand.cover e hl hu he
  exact ⟨r,Finset.mem_range.mpr (by omega),h⟩
