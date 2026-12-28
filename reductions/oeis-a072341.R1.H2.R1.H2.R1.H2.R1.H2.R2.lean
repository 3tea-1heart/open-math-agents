import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a072341 Finset

/-!
A sieve and two ways to count its composite survivors.

Write q = σ(n). First discard any n for which an earlier m > 380 has
σ(m) = c q with c m ≤ n. Scaling the witness for m by c works for n.
For example, σ(55440) = 232128 = 2 σ(114131) and 2 · 55440 < 114131.

Sieve k = 1,...,n by removing the single forbidden class k q = -1
for each prime up to n. The right sides of both strict inequalities
count survivors by coprimality with n!. If a survivor is composite, it
is a product a b of two primes with n < a ≤ b < q. Each possible a
uses at most one index k since q is invertible modulo a and n < a.

When q ≤ 2n, reflect both factors about q. Then u = q-a and v = q-b
satisfy u v = 1 + j q for a strictly earlier positive index j < k.
Here j ≤ (q-n-1)²/q and u+v ≥ q-n+j. The missing endpoint j = 0
would force a=b=q-1 and q=n+2, impossible for a divisor sum here.
H1 compares the survivor count to a count of factors u at these
smaller indices. In particular no such j exists for q-n-1 < √q,
which includes primes and squares of primes.

For q > 2n the reflection window can be too long. Instead recover b
as the least nonnegative inverse of a modulo q. H2 compares the sieve
count with the number of prime inverse pairs below the hyperbola
a b ≤ n q + 1, counted once by their smaller member.

These are open counting inequalities. The argument proves sufficiency
by injecting all survivors into the corresponding set in the absence
of a prime witness.
-/

private lemma bounds {n : ℕ} (hn : 380 < n) :
    n+1 ≤ sigma n ∧ sigma n ≤ n*n ∧ sigma n ≠ n+2 := by
  have h0 : n ≠ 0 := by omega
  have hsmall : ({n,1} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,h0⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,h0⟩
  have bd := sum_le_sum_of_subset (f:=fun i => i) hsmall
  rw [sum_pair (by omega)] at bd
  refine ⟨bd,?_,?_⟩
  · have hs : n.divisors ⊆ Icc 1 n := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (by omega)
        (Nat.mem_divisors.mp hd).1⟩
    calc
      _ ≤ ∑ _d ∈ Icc 1 n, n := by
        refine le_trans (sum_le_sum_of_subset (f:=fun i => i) hs) ?_
        exact sum_le_sum fun i hi => (mem_Icc.mp hi).2
      _ = n*n := by simp
  · by_cases hp : n.Prime
    · unfold sigma
      rw [Nat.Prime.divisors hp,sum_pair (by omega)]
      omega
    have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega : n≠1)).two_le
    have hlt : n.minFac < n := by
      have := Nat.minFac_sq_le_self (by omega : 0<n) hp
      nlinarith
    have hs : ({n.minFac,n,1} : Finset ℕ) ⊆ n.divisors :=
      insert_subset (Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,h0⟩) hsmall
    have h := sum_le_sum_of_subset (f:=fun i => i) hs
    rw [sum_insert (by simp;omega),sum_pair (by omega)] at h
    unfold sigma
    omega

private lemma survivor {q n k : ℕ} (hn : 380 < n) (hx : n+1≤q) (hu : q≤n*n)
    (hk : k ∈ Icc 1 n) (hs : (k*q+1).Coprime n.factorial) (hc : ¬ (k*q+1).Prime) :
    let a := (k*q+1).minFac
    ∃ b, n < a ∧ a ≤ b ∧ b < q ∧ a.Prime ∧ b.Prime ∧ a*b=k*q+1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  let a := (k*q+1).minFac
  let b := (k*q+1)/a
  have h0 : 0 < k*q := by exact Nat.mul_pos h1 (by omega)
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have da : a ∣ k*q+1 := Nat.minFac_dvd _
  have hna : n < a := by
    by_contra! h
    have hne := (Nat.Coprime.of_dvd_left da hs).eq_one_of_dvd (Nat.dvd_factorial ha.pos h)
    exact ha.ne_one hne
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hc
  have he : a*b=k*q+1 := Nat.mul_div_cancel' da
  have hbq : b < q := by
    by_contra! h
    have ht := Nat.mul_le_mul (by omega : k+1 ≤ a) h
    nlinarith
  have hb : b.Prime := by
    by_contra h
    have h1 := Nat.minFac_sq_le_self (by omega : 0 < b) h
    have dm : b.minFac ∣ k*q+1 := (Nat.minFac_dvd b).trans ⟨a,he.symm.trans (mul_comm _ _)⟩
    have hm : a ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b≠1)).two_le dm
    have := Nat.mul_le_mul (by omega : n≤b.minFac) (by omega : n≤b.minFac)
    rw [sq] at h1
    omega
  exact ⟨b,hna,hab,hbq,ha,hb,he⟩

private lemma unique_index {n q k l a : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (ha : n < a) (hd : a ∣ k*q+1) (he : a ∣ l*q+1) : k=l := by
  have cp : a.Coprime q := Nat.Coprime.of_dvd_left hd (by
    rw [add_comm,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _)
  have m : k*q+1 ≡ l*q+1 [MOD a] := (Nat.modEq_zero_iff_dvd.mpr hd).trans
    (Nat.modEq_zero_iff_dvd.mpr he).symm
  exact (Nat.ModEq.cancel_right_of_coprime cp (m.add_right_cancel' 1)).eq_of_lt_of_lt
    (by omega) (by omega)

private lemma reflected {a b q n k : ℕ} (hn : 380 < n) (hx : n+1 ≤ q) (hm : q ≤ 2*n)
    (hne : q ≠ n+2) (hk : k ≤ n) (ha : n < a) (hab : a ≤ b) (hb : b < q)
    (ep : a*b=k*q+1) :
    ∃ j, 1 ≤ j ∧ j ≤ (q-n-1)^2/q ∧ j < k ∧
      j*q+1=(q-a)*(q-b) ∧ q+j = k+(q-a)+(q-b) ∧ 2 ≤ q-a := by
  let u := q-a
  let v := q-b
  have h1 : u+a=q := by unfold u;omega
  have h2 : v+b=q := by unfold v;omega
  have hv : 1 ≤ v := by unfold v;omega
  have huv : v ≤ u := by unfold u v;omega
  have he : u*v+(a+b)*q = (q+k)*q+1 := by
    calc
      _ = (u+a)*v+b*q+a*b := by rw [add_mul,add_mul];nlinarith [congrArg (a*·) h2]
      _ = (q+k)*q+1 := by rw [h1,ep];nlinarith [congrArg (q*·) h2]
  have hj : a+b ≤ q+k := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show q+k+1 ≤ a+b by omega)
    rw [add_mul,one_mul] at this
    omega
  let j := q+k-(a+b)
  have rel : j*q+1 = u*v := by
    unfold j
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right q hj
    omega
  have hjk : q+j = k+u+v := by unfold j;omega
  have hj0 : 1 ≤ j := by
    by_contra! h
    have h0 : j=0 := by omega
    rw [h0,zero_mul,zero_add] at rel
    have hsmall : u ≤ u*v := Nat.le_mul_of_pos_right _ hv
    omega
  have hdu : u ≤ q-n-1 := by omega
  have hd : j ≤ (q-n-1)^2/q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    have h := Nat.mul_le_mul hdu (huv.trans hdu)
    rw [sq]
    omega
  have h2u : 2 ≤ u := by
    by_contra! h
    have hu1 : u=1 := by omega
    rw [hu1,one_mul] at rel
    have := Nat.le_mul_of_pos_left q hj0
    omega
  exact ⟨j,hj0,hd,by unfold j;omega,rel,hjk,h2u⟩

private lemma inverse {a b k q : ℕ} (hb : b < q) (he : a*b=k*q+1) :
    ((a:ZMod q)⁻¹).val=b := by
  have h : (a:ZMod q)*b=1 := by
    rw [← Nat.cast_mul,he]
    simp
  rw [ZMod.inv_eq_of_mul_eq_one q _ _ h, ZMod.val_natCast_of_lt hb]

private lemma transfer {q n m c : ℕ} (hx : sigma m=c*q) (h : c*m ≤ n)
    (hw : ∃ k : ℕ, k ≤ m ∧ Nat.Prime (k * sigma m + 1)) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k*q+1) := by
  obtain ⟨k,hl,hp⟩ := hw
  rw [hx,← mul_assoc,mul_comm k c] at hp
  exact ⟨c*k,(Nat.mul_le_mul_left c hl).trans h,hp⟩

/-- Compare the sieve count to the number of possible larger reflected factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 380 < n →
    let q := sigma n
    q ≤ 2*n →
    (∀ m : ℕ, 380 < m → m < n → ∀ c : ℕ, c*m ≤ n → sigma m ≠ c*q) →
    let d := q-n-1
    let U := (Icc 2 d).filter fun (u : ℕ) =>
      ((Icc 1 (d^2/q)).filter fun (j : ℕ) =>
        let v := (j*q+1)/u
        u ∣ j*q+1 ∧ v ≤ u ∧ q+j ≤ n+u+v ∧ u+v < q ∧
        (q-u).Coprime q.sqrt.factorial ∧ (q-v).Coprime q.sqrt.factorial).Nonempty
    U.card < ((Icc 1 n).filter fun k => (k*q+1).Coprime n.factorial).card

/-- Compare the sieve count to the number of possible small inverse partners. -/
def H2 : Prop :=
  ∀ n : ℕ, 380 < n →
    let q := sigma n
    2*n < q →
    (∀ m : ℕ, 380 < m → m < n → ∀ c : ℕ, c*m ≤ n → sigma m ≠ c*q) →
    let P := (Icc (n+1) (n*q+1).sqrt).filter fun (a : ℕ) =>
      let b := ((a : ZMod q)⁻¹).val
      a.Prime ∧ a.Coprime q ∧ a ≤ b ∧ a*b ≤ n*q+1 ∧ b.Prime
    P.card < ((Icc 1 n).filter fun k => (k*q+1).Coprime n.factorial).card

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro small large n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn _
    let q := sigma n
    obtain ⟨hx,hu,hne⟩ := bounds hn
    change n+1 ≤ q at hx
    change q ≤ n*n at hu
    change q ≠ n+2 at hne
    by_cases prim : ∀ m : ℕ, 380 < m → m < n → ∀ c : ℕ, c*m ≤ n → sigma m ≠ c*q
    case neg =>
      push Not at prim
      obtain ⟨m,hm,hlt,c,hcm,eq⟩ := prim
      exact transfer eq hcm (ih m hlt hm (by omega))
    by_contra H
    let S := (Icc 1 n).filter fun k => (k*q+1).Coprime n.factorial
    let f := fun k : ℕ => (k*q+1).minFac
    have facts (k : ℕ) (hk : k ∈ S) :
        ∃ b, n < f k ∧ f k ≤ b ∧ b < q ∧ (f k).Prime ∧ b.Prime ∧ f k*b=k*q+1 := by
      obtain ⟨hmem,hcp⟩ := mem_filter.mp hk
      exact survivor hn hx hu hmem hcp fun e => H ⟨k,(mem_Icc.mp hmem).2,e⟩
    have kl (k : ℕ) (hk : k ∈ S) : k ≤ n := (mem_Icc.mp (mem_filter.mp hk).1).2
    have inj : Set.InjOn f ↑S := by
      intro k hk l hl eq
      obtain ⟨_,ha,_⟩ := facts k hk
      exact unique_index (kl k hk) (kl l hl) ha (Nat.minFac_dvd _)
        (by rw [eq];exact Nat.minFac_dvd _)
    rcases le_or_gt q (2*n) with hq|hq
    · have lt := small n hn hq prim
      apply (not_le_of_gt lt)
      refine card_le_card_of_injOn (fun k => q - f k) ?_ ?_
      · intro k hk
        obtain ⟨b,ha,hab,hb,hpa,hpb,he⟩ := facts k hk
        obtain ⟨j,hj,hd,hjk,hrel,hkq,hu2⟩ :=
          reflected hn hx hq hne (kl k hk) ha hab hb he
        have kl' := kl k hk
        have eq : (j*q+1)/(q-f k) = q-b :=
          Nat.div_eq_of_eq_mul_right (by omega) hrel
        have hr := Nat.sqrt_lt.mpr (show q < (n+1)*(n+1) by nlinarith)
        have ha' : (f k).Coprime q.sqrt.factorial := by
          rw [hpa.coprime_iff_not_dvd, hpa.dvd_factorial]
          omega
        have hb' : b.Coprime q.sqrt.factorial := by
          rw [hpb.coprime_iff_not_dvd, hpb.dvd_factorial]
          omega
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hu2,show q-f k ≤ q-n-1 by omega⟩,j,mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hj,hd⟩,?_⟩⟩
        dsimp only
        rw [eq,Nat.sub_sub_self (by omega : f k ≤ q),Nat.sub_sub_self hb.le]
        exact ⟨⟨_,hrel⟩,by omega,by omega,by omega,ha',hb'⟩
      · intro k hk l hl eq
        apply inj hk hl
        obtain ⟨b,_,hab,hb,_⟩ := facts k hk
        obtain ⟨c,_,hac,hc,_⟩ := facts l hl
        change q-f k=q-f l at eq
        omega
    · have lt := large n hn hq prim
      apply (not_le_of_gt lt)
      refine card_le_card_of_injOn f ?_ inj
      intro k hk
      obtain ⟨b,ha,hab,hb,hpa,hpb,he⟩ := facts k hk
      have bd : f k*b ≤ n*q+1 := by
        rw [he]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right q (kl k hk)) 1
      have hcp : (f k).Coprime q := Nat.Coprime.of_dvd_left
        (show f k ∣ k*q+1 from Nat.minFac_dvd _) (by
          rw [add_comm,Nat.coprime_add_mul_right_left];exact Nat.coprime_one_left _)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left _ hab).trans bd)⟩,?_⟩
      dsimp only
      rw [inverse hb he]
      exact ⟨hpa,hcp,hab,bd,hpb⟩

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R2
