import OMAStatements.S_oeis_a135936
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

open OMA.S_oeis_a135936 Polynomial

lemma topB (n k : ℕ) (h : n≤k) : (boubaker n).coeff k=if k=n then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases n with _|_|_|n
    · simp [boubaker,coeff_one]
    · simp [boubaker,coeff_X,eq_comm]
    · cases k with
      | zero => omega
      | succ k => simp [boubaker,coeff_X_pow,coeff_ofNat_succ]
    cases k with
    | zero => omega
    | succ k =>
      rw [boubaker,coeff_sub,coeff_X_mul,ih (n+2) (by omega) k (by omega),
        ih (n+1) (by omega) (k+1) (by omega),if_neg (by omega : k+1≠n+1)]
      simp

-- Index by the remaining degree. Pascal's rule now has no truncated
-- arguments except at the two boundary values of m.
def W (d m : ℕ) : ℤ := (-1)^m*((↑((d+m).choose m):ℤ) -
    if m=0 then 0 else 3*((d+m-1).choose (m-1):ℤ))

lemma entry (m d : ℕ) : (boubaker (d+2*m)).coeff d=W d m := by
  induction m generalizing d with
  | zero => simp [W,topB _ _ le_rfl]
  | succ m ih =>
    induction d with
    | zero =>
      cases m with
      | zero => simp [W,boubaker,coeff_ofNat_zero]
      | succ m =>
        rw [show 0+2*(m+1+1)=2*m+1+3 by omega,boubaker,coeff_sub,coeff_X_mul_zero,
          show 2*m+1+1=0+2*(m+1) by omega,ih 0]
        simp [W,pow_succ]
    | succ d hd =>
      rw [show d+1+2*(m+1)=d+2*m+3 by omega,boubaker,coeff_sub,coeff_X_mul,
        show d+2*m+2=d+2*(m+1) by omega,show d+2*m+1=d+1+2*m by omega,hd,ih]
      have e (t : ℕ) : d+1+t=d+t+1 := by omega
      cases m <;> simp [W,← Nat.add_assoc,e,Nat.choose_succ_succ',pow_succ] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a135936.main := by
  intro n m h
  have e : a135936 n m=W (n-2*m) m := by
    rw [a135936,← entry,show n-2*m+2*m=n by omega]
  rw [e,W,show n-2*m+m=n-m by omega]
  refine ⟨rfl,?_⟩
  simp only [a115139,a132460,Nat.add_sub_cancel]
  split <;> ring
