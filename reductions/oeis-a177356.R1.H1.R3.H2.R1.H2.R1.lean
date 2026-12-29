import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1

-- Reduction oeis-a177356.R1.H1.R3.H2.R1.H2.R1 of step oeis-a177356.R1.H1.R3.H2.R1.H2
-- Credit: @HenryHe520

/-!
At a fixed starting row, all coalescences that are ever going to
happen are over by some finite time. The induction hypothesis is
equivalent to the extinction of the even seeds of this row.

With at least two positive image values left, any strict decrease
of the image suffices. With just one, the reflected seed must already
have died. Its first separation from the upper seed produces an odd
unit start. Both residual problems have only bounded tests on the
input. Times below are step counts, so the absolute row at h is n+h.
-/

namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)

/-- With a second nonzero value, any two presently distinct values may merge. -/
def H1 : Prop :=
  ∀ n a r h : Nat, 32 ≤ n → n % 8 = 6 → 4*a = n+2 →
    r < n → r % 2 = 1 → 2*a ≤ r → r < 3*a → n ≤ h →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y h = 0) →
    (∀ y < n, (y < r ∨ y % 2 = 0) → rumorSeq 2 n r h ≠ rumorSeq 2 n y h) →
    (∃ s < n, rumorSeq 2 n s h ≠ 0 ∧ rumorSeq 2 n s h ≠ rumorSeq 2 n r h) →
    ∃ x < n, ∃ y < n, rumorSeq 2 n x h ≠ rumorSeq 2 n y h ∧
      ∃ d > h, rumorSeq 2 n x d = rumorSeq 2 n y d

/-- A first split, and a single positive value supported only on large odd seeds. -/
def H2 : Prop :=
  ∀ n a r j h : Nat, 32 ≤ n → n % 8 = 6 → 4*a = n+2 →
    r < n → r % 2 = 1 → 2*a ≤ r → r < 3*a → n ≤ h →
    0 < j → j ≤ h → (n+j) % 2 = 0 →
    (∀ i < j, 2 < rumorSeq 2 n r i) →
    rumorSeq 2 n r j = 2 → rumorSeq 2 n (n+2-r) j = 0 →
    rumorSeq 2 n r h ≠ 0 →
    (∀ y < n, (y < r ∨ y % 2 = 0) → rumorSeq 2 n y h = 0) →
    (∀ y < n, rumorSeq 2 n y h = 0 ∨ rumorSeq 2 n y h = rumorSeq 2 n r h) →
    ∃ t : Nat, rumorSeq 2 (n+j-1) 1 t = 0

theorem advance (n x i j : Nat) :
    rumorSeq 2 n x (i+j) = rumorSeq 2 (n+i) (rumorSeq 2 n x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, rumorSeq, ih, rumorSeq, show i+j+1+n = j+1+(n+i) by omega]

theorem coincide {n x y i : Nat} (e : rumorSeq 2 n x i = rumorSeq 2 n y i)
    {j : Nat} (hj : i ≤ j) : rumorSeq 2 n x j = rumorSeq 2 n y j := by
  rw [show j = i+(j-i) by omega, advance, advance n y, e]

theorem from_zero (n d : Nat) : rumorSeq 2 n 0 d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rumorSeq, ih]

theorem keep_zero {n x i : Nat} (e : rumorSeq 2 n x i = 0)
    {j : Nat} (hj : i ≤ j) : rumorSeq 2 n x j = 0 := by
  rw [show j = i+(j-i) by omega, advance, e, from_zero]

theorem even_hit {n y : Nat} (hn : 32 ≤ n)
    (ih : ∀ k < n, ∀ x < k, ∃ t, rumorSeq 2 k x t = 0)
    (hy : y < n) (ev : y % 2 = 0) : ∃ t, rumorSeq 2 n y t = 0 := by
  obtain ⟨t,ht⟩ := ih (n-1) (by omega) (y/2) (by omega)
  have hz : rumorSeq 2 (n-1) (y/2) (t+1) = 0 := keep_zero ht (Nat.le_succ t)
  rw [Nat.add_comm t 1, advance, show n-1+1 = n by omega] at hz
  have first : rumorSeq 2 (n-1) (y/2) 1 = y := by
    change 2*(y/2) % (1+(n-1)) = y
    rw [show 2*(y/2) = y by omega, Nat.mod_eq_of_lt (by omega)]
  exact ⟨t, by rw [first] at hz; exact hz⟩

/-- Take a common bound for finitely many eventual statements. -/
theorem together (P : Nat → Nat → Prop) (bound : Nat)
    (mono : ∀ i t u, t ≤ u → P i t → P i u)
    (eventually : ∀ i < bound, ∃ t, P i t) :
    ∃ t, ∀ i < bound, P i t := by
  induction bound with
  | zero => exact ⟨0, by intro i hi; omega⟩
  | succ b ih =>
    obtain ⟨t,ht⟩ := ih fun i hi => eventually i (by omega)
    obtain ⟨u,hu⟩ := eventually b (by omega)
    refine ⟨t+u, ?_⟩
    intro i hi
    by_cases e : i = b
    · subst i; exact mono b u _ (by omega) hu
    · exact mono i t _ (by omega) (ht i (by omega))

theorem even_extinct (n : Nat) (hn : 32 ≤ n)
    (ih : ∀ k < n, ∀ x < k, ∃ t, rumorSeq 2 k x t = 0) :
    ∃ h ≥ n, ∀ y < n, y % 2 = 0 → rumorSeq 2 n y h = 0 := by
  have mono : ∀ i t u : Nat, t ≤ u → (i % 2 = 0 → rumorSeq 2 n i t = 0) →
      (i % 2 = 0 → rumorSeq 2 n i u = 0) :=
    fun _ _ _ h p he => keep_zero (p he) h
  obtain ⟨t,ht⟩ := together (fun i t => i % 2 = 0 → rumorSeq 2 n i t = 0) n mono
    (by
      intro i hi
      by_cases e : i % 2 = 0
      · obtain ⟨u,hu⟩ := even_hit hn ih hi e
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun he => (e he).elim⟩)
  exact ⟨n+t,by omega,fun y hy he => keep_zero (ht y hy he) (by omega)⟩

/-- A late snapshot separates precisely the trajectories which never meet. -/
theorem stabilize (n L : Nat) :
    ∃ h ≥ L, ∀ x < n, ∀ y < n, ∀ d : Nat,
      rumorSeq 2 n x d = rumorSeq 2 n y d → rumorSeq 2 n x h = rumorSeq 2 n y h := by
  let P := fun x y t => ∀ d : Nat,
    rumorSeq 2 n x d = rumorSeq 2 n y d → rumorSeq 2 n x t = rumorSeq 2 n y t
  have mono (x y t u : Nat) (htu : t ≤ u) (p : P x y t) : P x y u :=
    fun d e => coincide (p d e) htu
  have single (x y : Nat) : ∃ t, P x y t := by
    by_cases e : ∃ d, rumorSeq 2 n x d = rumorSeq 2 n y d
    · obtain ⟨d,hd⟩ := e
      exact ⟨d,fun _ _ => hd⟩
    · exact ⟨0,fun d hd => (e ⟨d,hd⟩).elim⟩
  have row (x : Nat) : ∃ t, ∀ y < n, P x y t :=
    together (P x) n (mono x) (fun y _ => single x y)
  obtain ⟨t,ht⟩ := together (fun x t => ∀ y < n, P x y t) n
    (fun x i u hi p y hy => mono x y i u hi (p y hy)) (fun x _ => row x)
  exact ⟨L+t,by omega,fun x hx y hy d he => coincide (ht x hx y hy d he) (by omega)⟩

theorem strict {n x : Nat} (hx : x < n) (k : Nat) : rumorSeq 2 n x k < n+k := by
  cases k with
  | zero => exact hx
  | succ k =>
    rw [rumorSeq, show n+k.succ = k+1+n by omega]
    exact Nat.mod_lt _ (by omega)

theorem unit_restart (n r j : Nat) (hn : 32 ≤ n) (e : rumorSeq 2 n r j = 2) (t : Nat) :
    rumorSeq 2 n r (j+t) = rumorSeq 2 (n+j-1) 1 (1+t) := by
  have first : rumorSeq 2 (n+j-1) 1 1 = 2 := by
    change 2*1 % (1+(n+j-1)) = 2
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [advance, advance (n+j-1), first, e, show n+j-1+1 = n+j by omega]

theorem next_value {n x : Nat} (hx : x < n) (k : Nat) :
    rumorSeq 2 n x (k+1) =
      if 2*rumorSeq 2 n x k < k+1+n then 2*rumorSeq 2 n x k
      else 2*rumorSeq 2 n x k - (k+1+n) := by
  have h := strict hx k
  rw [rumorSeq]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Up to a first small value, the reflected seed has the opposite orientation. -/
theorem reflected (n r : Nat) (hr : r < n) (hu : n+2 < 2*r) (k : Nat)
    (live : ∀ i ≤ k, 2 < rumorSeq 2 n r i) :
    rumorSeq 2 n r k + rumorSeq 2 n (n+2-r) k = n+k+2 := by
  have hy : n+2-r < n := by omega
  induction k with
  | zero => simp only [rumorSeq]; omega
  | succ k ih =>
    have e := ih (fun i hi => live i (by omega))
    have h := live (k+1) le_rfl
    rw [next_value hr] at h
    rw [next_value hr, next_value hy]
    split_ifs at h ⊢ <;> omega

/-- The reflected seed died, but the original seed is still positive.
The very first small value is a direct arrival at two in an even row. -/
theorem first_two {n r h : Nat} (hr : r < n) (hu : n+2 < 2*r)
    (hz : rumorSeq 2 n (n+2-r) h = 0) (live : rumorSeq 2 n r h ≠ 0) :
    ∃ j, 0 < j ∧ j ≤ h ∧ (n+j) % 2 = 0 ∧ (∀ i < j, 2 < rumorSeq 2 n r i) ∧
      rumorSeq 2 n r j = 2 ∧ rumorSeq 2 n (n+2-r) j = 0 := by
  have hy : n+2-r < n := by omega
  have small : ∃ i, i ≤ h ∧ rumorSeq 2 n r i ≤ 2 := by
    by_contra none
    have e := reflected n r hr hu h (fun i hi => Nat.lt_of_not_ge
      (fun a => none ⟨i,hi,a⟩))
    have := strict hr h
    omega
  obtain ⟨j,⟨hj,hv⟩,first⟩ := Nat.findX small
  have earlier (i : Nat) (hi : i < j) : 2 < rumorSeq 2 n r i :=
    Nat.lt_of_not_ge (fun le => first i hi ⟨by omega,le⟩)
  cases j with
  | zero => simp only [rumorSeq] at hv; omega
  | succ k =>
    have e := reflected n r hr hu k (fun i hi => earlier i (by omega))
    have prev := earlier k (Nat.lt_succ_self k)
    have nz : rumorSeq 2 n r (k+1) ≠ 0 := fun z => live (keep_zero z hj)
    have ne : rumorSeq 2 n r (k+1) ≠ rumorSeq 2 n (n+2-r) (k+1) :=
      fun eq => live ((coincide eq hj).trans hz)
    have proof : (n+(k+1)) % 2 = 0 ∧ rumorSeq 2 n r (k+1) = 2 ∧
        rumorSeq 2 n (n+2-r) (k+1) = 0 := by
      rw [next_value hr, next_value hy] at ne ⊢
      rw [next_value hr] at nz hv
      split_ifs at ne nz hv ⊢ <;> omega
    exact ⟨k+1, by omega, hj, proof.1, earlier, proof.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1.H2 := by
  intro many one n a r hn h8 ha hr ho hl hu ih _
  by_contra fail
  obtain ⟨L,hL,dead⟩ := even_extinct n hn ih
  obtain ⟨h,hh,stable⟩ := stabilize n L
  have nh : n ≤ h := by omega
  have ev (y : Nat) (hy : y < n) (e : y % 2 = 0) : rumorSeq 2 n y h = 0 :=
    keep_zero (dead y hy e) hh
  have sep (y : Nat) (hy : y < n) (old : y < r ∨ y % 2 = 0) :
      rumorSeq 2 n r h ≠ rumorSeq 2 n y h :=
    fun e => fail ⟨y,hy,old,h+1,by omega,coincide e (by omega)⟩
  have pos : rumorSeq 2 n r h ≠ 0 := by
    have e := sep 0 (by omega) (Or.inr rfl)
    rw [from_zero] at e
    exact e
  have only (y : Nat) (hy : y < n) :
      rumorSeq 2 n y h = 0 ∨ rumorSeq 2 n y h = rumorSeq 2 n r h := by
    by_cases z : rumorSeq 2 n y h = 0
    · exact Or.inl z
    right
    by_contra different
    obtain ⟨x,hx,w,hw,ne,d,_,eq⟩ :=
      many n a r h hn h8 ha hr ho hl hu nh ev sep ⟨y,hy,z,different⟩
    exact ne (stable x hx w hw d eq)
  have old_zero (y : Nat) (hy : y < n) (old : y < r ∨ y % 2 = 0) :
      rumorSeq 2 n y h = 0 :=
    (only y hy).resolve_right (Ne.symm (sep y hy old))
  have big : n+2 < 2*r := by omega
  obtain ⟨j,hj,jh,je,first,two,zero⟩ :=
    first_two hr big (old_zero (n+2-r) (by omega) (Or.inl (by omega))) pos
  obtain ⟨t,ht⟩ := one n a r j h hn h8 ha hr ho hl hu nh hj jh je first two zero pos old_zero only
  have death : rumorSeq 2 n r (j+t) = 0 :=
    (unit_restart n r j hn two t).trans (keep_zero ht (by omega))
  exact fail ⟨0,by omega,Or.inr rfl,j+t+n+1,by omega,
    (keep_zero death (by omega)).trans (from_zero n _).symm⟩

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1
