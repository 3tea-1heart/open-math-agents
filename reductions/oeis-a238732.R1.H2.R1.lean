import OMAReductions.R_oeis_a238732_R1

namespace OMA.R_oeis_a238732_R1_H2_R1

private theorem witness_in_next_band {m n t : ℕ} (hm : 2 < m) (hn : 2 < n)
    (hq : (n-2)/m=t^2+1) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m) := by
  by_cases ht : t=0
  · refine ⟨2,by decide,hn,?_⟩
    rw [hq,ht]
    exact ⟨1,by decide⟩
  let r := (n-2)%m
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hn' : n=m*t^2+(m+r+2) := by
    have hd := Nat.mod_add_div (n-2) m
    change r+m*((n-2)/m)=n-2 at hd
    rw [hq,Nat.mul_add,mul_one] at hd
    omega
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (r+2) (by omega)
  have hpstrict : p < 2*(r+2) := by
    by_contra! hle
    have h := hp.eq_two_or_odd
    omega
  have hpb : p ≤ m+r+2 := by omega
  have hnstrict : p < n := by
    have hm0 : 0 < m := by omega
    have ht0 : 0 < t := by omega
    have hmul : 0 < m*t^2 := by positivity
    omega
  have hdivlo : t^2 ≤ (n-p)/m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [Nat.mul_comm]; omega)
  have hdivhi : (n-p)/m < t^2+1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by rw [Nat.mul_comm,Nat.mul_add,mul_one]; omega)
  have hrq : (n-p)/m=t^2 := by omega
  refine ⟨p,hp,hnstrict,?_⟩
  rw [hrq]
  exact ⟨t,by rw [pow_two]⟩

private theorem witness_for_large_width {m n : ℕ} (hm : 2 < m) (hn : 2 < n)
    (hwidth : n ≤ 4*m) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m) := by
  let x := (n-1)/2
  have hx : x ≠ 0 := by dsimp [x]; omega
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  have hpPar := hp.eq_two_or_odd
  have hpn : p < n := by dsimp [x] at hpu; omega
  have hgap : n-p < 2*m := by dsimp [x] at hpl; omega
  have hq : (n-p)/m < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hgap
  refine ⟨p,hp,hpn,?_⟩
  rcases Nat.eq_zero_or_pos ((n-p)/m) with he | hpos
  · rw [he]
    exact ⟨0,rfl⟩
  · have he : (n-p)/m=1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq) hpos
    rw [he]
    exact ⟨1,rfl⟩

/-- A predecessor witness can disappear only at an exact band boundary. -/
private theorem expired_bound {m n p : ℕ} (hm : 0 < m) (hp : p < n-1)
    (hne : (n-p)/m ≠ (n-1-p)/m) :
    n = p + m * (((n-1-p)/m)+1) := by
  let q := (n-1-p)/m
  let r := (n-1-p)%m
  have hr : r < m := Nat.mod_lt _ hm
  have hqr : r + m*q = n-1-p := Nat.mod_add_div _ _
  have hlow : q ≤ (n-p)/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
  by_cases h : r+1 < m
  · have hhi : (n-p)/m < q+1 :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm,Nat.mul_add,mul_one]; omega)
    exact (hne (by change (n-p)/m = q; omega)).elim
  · change n = p + m * (q+1)
    rw [Nat.mul_add,mul_one]
    omega

/-- General result: no first-failure index shares a nontrivial factor with
the window width, for an arbitrary admissible quotient predicate. -/
private theorem first_failure_coprime {m n : ℕ} (Q : ℕ → Prop)
    (hm : 2 < m) (hn : 2 < n)
    (hprev : ∃ p : ℕ, p.Prime ∧ p < n-1 ∧ Q ((n-1-p)/m))
    (hfail : ¬ ∃ p : ℕ, p.Prime ∧ p < n ∧ Q ((n-p)/m)) :
    Nat.Coprime m n := by
  obtain ⟨p,hp,hpn,hQ⟩ := hprev
  have hne : (n-p)/m ≠ (n-1-p)/m := by
    intro he
    refine hfail ⟨p,hp,by omega,?_⟩
    rw [he]
    exact hQ
  have hm0 : 0 < m := by omega
  have he := expired_bound hm0 hpn hne
  by_contra hcop
  obtain ⟨a,ha,ham,han⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  let k := (n-1-p)/m
  change n = p + m*(k+1) at he
  have hmul : a ∣ m*(k+1) := dvd_mul_of_dvd_left ham _
  have hdvd : a ∣ p := by
    have hh := Nat.dvd_sub han hmul
    have hs : n - m*(k+1) = p := by omega
    rwa [hs] at hh
  have haeq : a = p := (Nat.prime_dvd_prime_iff_eq ha hp).mp hdvd
  have hpm : p ≤ m := Nat.le_of_dvd hm0 (haeq ▸ ham)
  have hp2 := hp.two_le
  obtain ⟨p',hp',hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hpstrict : p' < 2*p := by
    by_contra! hle
    have h := hp'.eq_two_or_odd
    omega
  have hbe : p' < n := by
    have hmul0 : m ≤ m*(k+1) := by
      rw [Nat.mul_add,mul_one]
      omega
    omega
  have hq2 : (n-p')/m = k := by
    have hlo : k ≤ (n-p')/m :=
      (Nat.le_div_iff_mul_le hm0).mpr (by rw [Nat.mul_comm]; rw [Nat.mul_add,mul_one] at he; omega)
    have hhi : (n-p')/m < k+1 :=
      (Nat.div_lt_iff_lt_mul hm0).mpr (by rw [Nat.mul_comm]; omega)
    omega
  exact hfail ⟨p',hp',hbe,hq2.symm ▸ hQ⟩

/-- Residual coprime pairs with even width. -/
def H1 : Prop := ∀ m n : ℕ, 4 ≤ m → Even m → Nat.Coprime m n → 4*m < n →
  ¬ IsSquare ((n-2)/m) → ¬ IsSquare (((n-2)/m)-1) →
  (∀ p : ℕ, p.Prime → p < n → m ≤ n-p) →
  ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m)

/-- Residual coprime pairs with odd width. -/
def H2 : Prop := ∀ m n : ℕ, 4 ≤ m → Odd m → Nat.Coprime m n → 4*m < n →
  ¬ IsSquare ((n-2)/m) → ¬ IsSquare (((n-2)/m)-1) →
  (∀ p : ℕ, p.Prime → p < n → m ≤ n-p) →
  ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m)

/- The following two elementary cases are reproduced from
   @parton69's merged R1 (with source credit), because its lemmas are private. -/
theorem main : H1 → H2 → OMA.R_oeis_a238732_R1.H2 := by
  intro hEven hOdd
  have all (m : ℕ) (hm : 4 ≤ m) : ∀ n : ℕ, 2 < n →
      ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare ((n-p)/m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hwidth : n ≤ 4*m
      · exact witness_for_large_width (by omega) hn hwidth
      by_cases hs : IsSquare ((n-2)/m)
      · exact ⟨2,by decide,hn,hs⟩
      have hpos : 0 < (n-2)/m := by
        rcases Nat.eq_zero_or_pos ((n-2)/m) with he | hpos
        · rw [he] at hs
          exact False.elim (hs ⟨0,rfl⟩)
        · exact hpos
      by_cases ht : IsSquare (((n-2)/m)-1)
      · obtain ⟨t,ht⟩ := ht
        have hq : (n-2)/m=t^2+1 := by
          calc
            _ = ((n-2)/m)-1+1 := (Nat.sub_add_cancel hpos).symm
            _ = _ := by rw [ht,pow_two]
        exact witness_in_next_band (by omega) hn hq
      by_cases hw : ∃ p : ℕ, p.Prime ∧ p < n ∧ n - p < m
      · obtain ⟨p,hp,hpn,hp'⟩ := hw
        have hzero : (n-p)/m=0 := Nat.div_eq_of_lt hp'
        refine ⟨p,hp,hpn,?_⟩
        rw [hzero]
        exact ⟨0,rfl⟩
      have hw' : ∀ p : ℕ, p.Prime → p < n → m ≤ n-p := by
        intro p hp hl
        by_contra! he
        exact hw ⟨p,hp,hl,he⟩
      by_contra hfail
      have hprev := ih (n-1) (by omega) (by omega)
      have hc := first_failure_coprime IsSquare (by omega : 2 < m) hn hprev hfail
      rcases Nat.even_or_odd m with hev|hod
      · exact hfail (hEven m n hm hev hc (by omega) hs ht hw')
      · exact hfail (hOdd m n hm hod hc (by omega) hs ht hw')
  intro m n hm hn _ _ _
  exact all m hm n (by omega)

end OMA.R_oeis_a238732_R1_H2_R1
