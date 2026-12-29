import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H1_R1

-- Step DubnerConjecture.dubner_conjecture.R1.H2.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction DubnerConjecture.dubner_conjecture.R1.H2.R2.H1.R1.H1.R1
-- Credit: @koganei
-- H2 := ∀ n : ℕ, 30500 < n → n ≤ 31000 → Even n → n % 6 = 0 →     ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n


def OMA_nd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p, d => decide (p < d * d) || ((p % d != 0) && OMA_nd f p (d + 1))

theorem OMA_nd_spec (p : ℕ) : ∀ f d : ℕ, p + 2 ≤ f + d →
    (OMA_nd f p d = true ↔ ∀ m : ℕ, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro f
  induction f with
  | zero =>
    intro d hf
    simp only [OMA_nd, true_iff]
    intro m hm hmm hdvd
    have h1 : p + 2 ≤ m := le_trans (by omega) hm
    nlinarith
  | succ f ih =>
    intro d hf
    rw [OMA_nd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      ih (d + 1) (by omega)]
    constructor
    · rintro (hlt | ⟨hne, hall⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt2
        · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hall m (by omega) hmm hdvd
    · intro hall
      by_cases hlt : p < d * d
      · exact Or.inl hlt
      · refine Or.inr ⟨fun hmod => hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hmod),
          fun m hm hmm hdvd => hall m (by omega) hmm hdvd⟩

def OMA_pr (p : ℕ) : Bool := decide (2 ≤ p) && OMA_nd p p 2

theorem OMA_pr_iff (p : ℕ) : OMA_pr p = true ↔ p.Prime := by
  rw [OMA_pr, Bool.and_eq_true, decide_eq_true_eq, OMA_nd_spec p p 2 (by omega),
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hms => h m hm2 (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hmm => h m hm2 (Nat.le_sqrt.mpr hmm)⟩

def OMA_pi : ℕ → ℕ
  | 0 => 0
  | n + 1 => OMA_pi n + (if OMA_pr n then 1 else 0)

theorem OMA_pi_succ (n : ℕ) : OMA_pi (n + 1) = OMA_pi n + (if OMA_pr n then 1 else 0) := rfl

theorem OMA_count_eq : ∀ n : ℕ, Nat.count Nat.Prime n = OMA_pi n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.count_succ, OMA_count_eq n, OMA_pi]
    congr 1
    by_cases h : Nat.Prime n
    · rw [if_pos h, if_pos ((OMA_pr_iff n).mpr h)]
    · rw [if_neg h, if_neg (by simpa [OMA_pr_iff] using h)]

theorem OMA_pi_eq (n : ℕ) : Nat.primeCounting n = OMA_pi (n + 1) :=
  (OMA_count_eq (n + 1)).symm ▸ rfl


def OMA_tw (p : ℕ) : Bool := OMA_pr p && (OMA_pr (p + 2) || OMA_pr (p - 2))

theorem OMA_tw_imp (p : ℕ) (h : OMA_tw p = true) : DubnerConjecture.IsTwinPrime p := by
  rw [OMA_tw, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [OMA_pr_iff] at h1
  rcases h2 with h2 | h2 <;> rw [OMA_pr_iff] at h2 <;>
    simp only [DubnerConjecture.IsTwinPrime] <;> tauto

def OMA_wit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, n, p => if OMA_tw p && OMA_tw (n - p) then p else OMA_wit f n (p + 1)

def OMA_ok (n : ℕ) : Bool :=
  OMA_tw (OMA_wit 6000 n 3) && OMA_tw (n - OMA_wit 6000 n 3)
    && decide (OMA_wit 6000 n 3 + (n - OMA_wit 6000 n 3) = n)

def OMA_scan : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, n => (if n % 6 == 0 then OMA_ok n else true) && OMA_scan f (n + 1)

theorem OMA_scan_spec : ∀ f n : ℕ, OMA_scan f n = true →
    ∀ z : ℕ, n ≤ z → z < n + f → z % 6 = 0 → OMA_ok z = true := by
  intro f
  induction f with
  | zero => intro n _ z h1 h2; exfalso; omega
  | succ f ih =>
    intro n h z h1 h2 h3
    rw [OMA_scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hh := h.1
      rw [if_pos (by simp [h3])] at hh
      exact hh
    · exact ih (n + 1) h.2 z (by omega) (by omega) h3

theorem OMA_facts1 : OMA_scan 125 30501 = true := by decide +kernel

theorem OMA_facts2 : OMA_scan 125 30626 = true := by decide +kernel

theorem OMA_facts3 : OMA_scan 125 30751 = true := by decide +kernel

theorem OMA_facts4 : OMA_scan 125 30876 = true := by decide +kernel

theorem OMA.solution : OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro n h1 h2 _ h6
  have hok : OMA_ok n = true := by
    rcases (show n < 30626 ∨ (30626 ≤ n ∧ n < 30751) ∨ (30751 ≤ n ∧ n < 30876) ∨ 30876 ≤ n by omega)
      with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exact OMA_scan_spec 125 30501 OMA_facts1 n (by omega) (by omega) h6
    · exact OMA_scan_spec 125 30626 OMA_facts2 n (by omega) (by omega) h6
    · exact OMA_scan_spec 125 30751 OMA_facts3 n (by omega) (by omega) h6
    · exact OMA_scan_spec 125 30876 OMA_facts4 n (by omega) (by omega) h6
  rw [OMA_ok, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨OMA_wit 6000 n 3, n - OMA_wit 6000 n 3, OMA_tw_imp _ hok.1.1, OMA_tw_imp _ hok.1.2, hok.2⟩
