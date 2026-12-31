import OMAReductions.R_oeis_a397619_R1_H2_R1
import Mathlib

/-
# A397619: prime neighbors and a count of normalized factor pairs

Credit: @retiredrats
Source: https://oeis.org/A397619
The odd-label step is due to @i-qedaudit. We separate an extended
certified range and convert the tail to an exact lattice-point count.
A composite candidate has a unique decomposition uv, with u prime
and no prime below u dividing v. Its product is 1 modulo twice the
label. The strict hyperbola bound enforces both endpoint bounds.
-/
namespace OMA.R_oeis_a397619_R1_H2_R1_H2_R2

/-- The least factor selects a single pair even for prime powers. -/
theorem recover {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (order : p ≤ q.minFac) :
    ¬(p*q).Prime ∧ (p*q).minFac = p ∧ p*q/(p*q).minFac = q := by
  have lt : p < p*q := by
    have := Nat.mul_le_mul_left p hq
    have := hp.pos
    omega
  have comp : ¬(p*q).Prime := by
    intro pr
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp pr).mp (dvd_mul_right _ _))
  have minp := Nat.minFac_prime (show p*q ≠ 1 by have := hp.two_le; omega)
  have eq : (p*q).minFac = p := by
    apply Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
    rcases minp.dvd_mul.mp (Nat.minFac_dvd (p*q)) with d|d
    · exact ((Nat.prime_dvd_prime_iff_eq minp hp).mp d).symm.le
    · exact order.trans (Nat.minFac_le_of_dvd minp.two_le d)
  exact ⟨comp,eq,by rw [eq,Nat.mul_div_cancel_left _ hp.pos]⟩

theorem split_composite {x m : ℕ} (lo : 2 ≤ x) (hi : x < m^2)
    (comp : ¬x.Prime) :
    x.minFac < m ∧ x/x.minFac < m^2 ∧ x.minFac.Prime ∧ 2 ≤ x/x.minFac ∧
    x.minFac ≤ (x/x.minFac).minFac ∧ x.minFac*(x/x.minFac) = x := by
  have pr := Nat.minFac_prime (show x ≠ 1 by omega)
  have small : x.minFac < m := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have := Nat.minFac_sq_le_self (by omega : 0 < x) comp
    omega
  have le := Nat.minFac_le_div (show 0 < x by omega) comp
  have q := pr.two_le.trans le
  refine ⟨small, lt_of_le_of_lt (Nat.div_le_self _ _) hi,pr,q,?_,
    Nat.mul_div_cancel' (Nat.minFac_dvd x)⟩
  apply Nat.minFac_le_of_dvd (Nat.minFac_prime (show x / x.minFac ≠ 1 by omega)).two_le
  exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd x))

/-- This parameterization includes the last allowed multiplier, 2n. -/
lemma decode {m n x : ℕ} (hm : m=2*n+1) (lo : 2 ≤ x) (hi : x < m^2)
    (cong : x%(2*m)=1) :
    x/(2*m)-1 < n ∧ m*(2*(x/(2*m)-1)+2)+1 = x := by
  have eq := Nat.mod_add_div x (2*m)
  rw [cong] at eq
  have pos : 1 ≤ x/(2*m) := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad), mul_zero] at eq
    omega
  have ub : x/(2*m) ≤ n := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2*m) (show n+1 ≤ x/(2*m) by omega)
    have h' : m^2 < 2*m*(n+1)+1 := by rw [hm]; nlinarith
    omega
  refine ⟨by omega,?_⟩
  rw [show 2*(x/(2*m)-1)+2=2*(x/(2*m)) by omega]
  nlinarith

theorem bad_count {n m : ℕ} (hm : m=2*n+1) :
    ((Finset.range n).filter fun i => ¬(m*(2*i+2)+1).Prime).card =
    (((Finset.range m) ×ˢ (Finset.range (m^2))).filter fun z =>
      z.1.Prime ∧ 2 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧
      z.1*z.2 < m^2 ∧ (z.1*z.2)%(2*m)=1).card := by
  let f := fun i : ℕ => m*(2*i+2)+1
  have bounds (i : ℕ) (hi : i < n) : 2 ≤ f i ∧ f i < m^2 ∧ f i%(2*m) = 1 := by
    dsimp only [f]
    have mp : 0 < m := by omega
    have lo := Nat.mul_le_mul_left m (show 1 ≤ 2*i+2 by omega)
    have up := Nat.mul_le_mul_left m (show 2*i+2 ≤ m-1 by omega)
    refine ⟨by omega,?_,?_⟩
    · have e : m*(m-1)+m=m^2 := by
        rw [show m*(m-1)+m=m*((m-1)+1) by ring, Nat.sub_add_cancel mp, pow_two]
      omega
    · rw [show m*(2*i+2)+1=1+2*m*(i+1) by ring,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
  refine Finset.card_bij' (fun i _ => ((f i).minFac,f i/(f i).minFac))
    (fun z _ => (z.1*z.2)/(2*m)-1) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨iLt,comp⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,up,modu⟩ := bounds i (Finset.mem_range.mp iLt)
    obtain ⟨a,b,c,d,e,g⟩ := split_composite lo up comp
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨a,b⟩,c,d,e,by rw [g]; exact up,by rw [g]; exact modu⟩
  · rintro ⟨p,q⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h ⊢
    obtain ⟨_,pr,two,small,lt,cong⟩ := h
    have lo : 2 ≤ p*q := by nlinarith [pr.two_le]
    obtain ⟨ok,eq⟩ := decode hm lo lt cong
    rw [eq]
    exact ⟨ok,(recover pr two small).1⟩
  · intro i hi
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    obtain ⟨lo,up,modu⟩ := bounds i lt
    have eq := (decode hm lo up modu).2
    have t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_right_cancel eq)
    change (f i).minFac*(f i/(f i).minFac)/(2*m)-1=i
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    omega
  · rintro ⟨p,q⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    obtain ⟨_,pr,two,small,lt,cong⟩ := h
    have lo : 2 ≤ p*q := by nlinarith [pr.two_le]
    have eq := (decode hm lo lt cong).2
    have res := recover pr two small
    change ((f (p*q/(2*m)-1)).minFac,f (p*q/(2*m)-1)/(f (p*q/(2*m)-1)).minFac)=(p,q)
    rw [show f (p*q/(2*m)-1)=p*q from eq,res.2.2,res.2.1]


/-- We actually have an equivalence for every odd label, including
the small labels where two neighbors need not exist. -/
theorem pair_iff (n m : ℕ) (hm : m=2*n+1) :
    (∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
      Nat.Prime (m*(2*a+2)+1) ∧ Nat.Prime (m*(2*b+2)+1)) ↔
    (((Finset.range m) ×ˢ (Finset.range (m^2))).filter fun z =>
      z.1.Prime ∧ 2 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧
      z.1*z.2 < m^2 ∧ (z.1*z.2)%(2*m)=1).card + 2 ≤ n := by
  rw [← bad_count hm]
  let good := fun i : ℕ => Nat.Prime (m*(2*i+2)+1)
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range n) good
  rw [Finset.card_range] at total
  have e : (∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧ good a ∧ good b) ↔
      1 < ((Finset.range n).filter good).card := by
    rw [Finset.one_lt_card_iff]
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨a,b,ha,hb,d,pa,pb⟩
      exact ⟨a,b,⟨ha,pa⟩,⟨hb,pb⟩,d⟩
    · rintro ⟨a,b,⟨ha,pa⟩,⟨hb,pb⟩,d⟩
      exact ⟨a,b,ha,hb,d,pa,pb⟩
  apply e.trans
  change _ ↔ ((Finset.range n).filter fun i => ¬good i).card + 2 ≤ n
  omega

/-- Two distinct even neighbors at every odd label in the window. -/
def H1 : Prop :=
  ∀ n : ℕ, 2500 ≤ n → n < 65536 → ∃ a b : ℕ, a < n ∧ b < n ∧ a ≠ b ∧
    Nat.Prime ((2*n+1)*(2*a+2)+1) ∧ Nat.Prime ((2*n+1)*(2*b+2)+1)

/-- The remaining upper bound counts pairs once without testing
primality of any of the large candidates 2mj+1. -/
def H2 : Prop :=
  ∀ n : ℕ, 65536 ≤ n →
    let m := 2*n+1
    (((Finset.range m) ×ˢ (Finset.range (m^2))).filter fun z =>
      z.1.Prime ∧ 2 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧
      z.1*z.2 < m^2 ∧ (z.1*z.2)%(2*m)=1).card + 2 ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1.H2 := by
  intro first tail n hn
  rcases lt_or_ge n 65536 with h|h
  · exact first n (by omega) h
  · exact (pair_iff n (2*n+1) rfl).mpr (tail n h)

end OMA.R_oeis_a397619_R1_H2_R1_H2_R2
