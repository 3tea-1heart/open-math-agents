import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1

-- Credit: @ckpxgfnksd-max
-- Source: https://oeis.org/A177356, binary recurrence.
-- Parent: @HenryHe520, #393375.

namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1
  (coincide keep_zero from_zero stabilize strict next_value)

/-- Either the distinguished seed joins an earlier class, or the image
eventually fits in the three classes represented by 0, r and some s. -/
def H1 : Prop :=
  ∀ n a r h : ℕ, 32 ≤ n → n % 8 = 6 → 4*a = n+2 →
    r < n → r % 2 = 1 → 2*a ≤ r → r < 3*a → n ≤ h →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y h = 0) →
    ∃ d ≥ h, (∃ y < r, rumorSeq 2 n r d = rumorSeq 2 n y d) ∨
      ∃ s < n, ∀ y < n, rumorSeq 2 n y d = 0 ∨
        rumorSeq 2 n y d = rumorSeq 2 n r d ∨ rumorSeq 2 n y d = rumorSeq 2 n s d

/-- With exactly two positive classes it suffices to find a spacing
among three trajectories, sampled only at even times. -/
def H2 : Prop :=
  ∀ n a r s h : ℕ, 32 ≤ n → n % 8 = 6 → 4*a = n+2 →
    r < n → r % 2 = 1 → 2*a ≤ r → r < 3*a → n ≤ h → h % 2 = 0 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y h = 0) →
    (∀ y < r, rumorSeq 2 n r h ≠ rumorSeq 2 n y h) →
    s < n → rumorSeq 2 n s h ≠ 0 → rumorSeq 2 n s h ≠ rumorSeq 2 n r h →
    (∀ y < n, rumorSeq 2 n y h = 0 ∨
        rumorSeq 2 n y h = rumorSeq 2 n r h ∨ rumorSeq 2 n y h = rumorSeq 2 n s h) →
    ∃ t ≥ h, t % 2 = 0 ∧ ∃ x ∈ ({0,r,s} : Set ℕ), ∃ y ∈ ({0,r,s} : Set ℕ),
      let u := rumorSeq 2 n x t
      let v := rumorSeq 2 n y t
      let m := n+t
      u < v ∧ (((2*v ≤ m ∨ m < 2*u) ∧ 4*(v-u) = m+2) ∨
        (2*u ≤ m ∧ m < 2*v ∧ (4*(v-u) = m ∨ 4*(v-u) = 3*m+4)))

/-- The intermediate modulus m+1 is odd. Doubling crosses that modulus
for neither, both, or just the larger of the two states. In the last
case the two possible gaps come from opposite orders after the wrap. -/
private theorem twoSteps {n x y t : ℕ} (hx : x < n) (hy : y < n)
    (even : (n+t) % 2 = 0) (lt : rumorSeq 2 n x t < rumorSeq 2 n y t) :
    let u := rumorSeq 2 n x t
    let v := rumorSeq 2 n y t
    let m := n+t
    rumorSeq 2 n x (t+2) = rumorSeq 2 n y (t+2) ↔
      ((2*v ≤ m ∨ m < 2*u) ∧ 4*(v-u) = m+2) ∨
      (2*u ≤ m ∧ m < 2*v ∧ (4*(v-u) = m ∨ 4*(v-u) = 3*m+4)) := by
  dsimp only
  have bx := strict hx t
  have by' := strict hy t
  rw [next_value hx (t+1), next_value hy (t+1), next_value hx t, next_value hy t]
  split_ifs <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro small gaps n a r h hn h8 ha hr ho hl hu nh ev sep extra
  by_contra fail
  have inject (x y : ℕ) (hx : x < n) (hy : y < n) (d : ℕ) (hd : h ≤ d)
      (e : rumorSeq 2 n x d = rumorSeq 2 n y d) :
      rumorSeq 2 n x h = rumorSeq 2 n y h := by
    rcases hd.eq_or_lt with rfl | lt
    · exact e
    · exact Classical.byContradiction fun ne => fail ⟨x,hx,y,hy,ne,d,lt,e⟩
  obtain ⟨d,hd,old | ⟨s,hs,cover⟩⟩ := small n a r h hn h8 ha hr ho hl hu nh ev
  · obtain ⟨y,hy,e⟩ := old
    exact sep y (by omega) (.inl hy) (inject r y hr (by omega) d hd e)
  let k := 2*d
  have dk : d ≤ k := by unfold k; omega
  have hk := hd.trans dk
  have zero (y : ℕ) (hy : y < n) (e : rumorSeq 2 n y k = 0) :
      rumorSeq 2 n y h = 0 := by
    rw [← from_zero n h]
    exact inject y 0 hy (by omega) k hk (e.trans (from_zero n k).symm)
  have covers (y : ℕ) (hy : y < n) :
      rumorSeq 2 n y k = 0 ∨ rumorSeq 2 n y k = rumorSeq 2 n r k ∨
        rumorSeq 2 n y k = rumorSeq 2 n s k := by
    rcases cover y hy with e | e | e
    · exact .inl (keep_zero e dk)
    · exact .inr (.inl (coincide e dk))
    · exact .inr (.inr (coincide e dk))
  obtain ⟨z,hz,nz,nr⟩ := extra
  have zs : rumorSeq 2 n z k = rumorSeq 2 n s k :=
    ((covers z hz).resolve_left (fun e => nz (zero z hz e))).resolve_left
      (fun e => nr (inject z r hz hr k hk e))
  obtain ⟨t,kt,ht,x,hx,y,hy,lt,spacing⟩ :=
    gaps n a r s k hn h8 ha hr ho hl hu (nh.trans hk) (by unfold k; omega)
      (fun y hy ey => keep_zero (ev y hy ey) hk)
      (fun y hy e => sep y (by omega) (.inl hy) (inject r y hr (by omega) k hk e))
      hs (fun e => nz (zero z hz (zs.trans e)))
      (fun e => nr (inject z r hz hr k hk (zs.trans e))) covers
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have xn : x < n := by omega
  have yn : y < n := by omega
  have meet := (twoSteps xn yn (by omega : (n+t) % 2 = 0) lt).mpr spacing
  exact lt.ne (coincide (inject x y xn yn (t+2) (by omega) meet) (hk.trans kt))

/-- Both tasks follow from the parent step. In particular the spacing
test imposes no extra conjecture about particular trajectories. -/
theorem converse (parent : OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1.H1) :
    H1 ∧ H2 := by
  constructor
  · intro n a r h hn h8 ha hr ho hl hu nh ev
    obtain ⟨d,hd,stable⟩ := stabilize n h
    refine ⟨d,hd,?_⟩
    by_cases old : ∃ y < r, rumorSeq 2 n r d = rumorSeq 2 n y d
    · exact .inl old
    have ed (y : ℕ) (hy : y < n) (ey : y % 2 = 0) := keep_zero (ev y hy ey) hd
    have sep (y : ℕ) (hy : y < n) (below : y < r ∨ y % 2 = 0)
        (e : rumorSeq 2 n r d = rumorSeq 2 n y d) : False := by
      rcases below with lt | even
      · exact old ⟨y,lt,e⟩
      · exact old ⟨0,by omega,e.trans ((ed y hy even).trans (from_zero n d).symm)⟩
    refine .inr ⟨0,by omega,fun y hy => ?_⟩
    by_cases zero : rumorSeq 2 n y d = 0
    · exact .inl zero
    by_cases same : rumorSeq 2 n y d = rumorSeq 2 n r d
    · exact .inr (.inl same)
    obtain ⟨i,hi,j,hj,diff,t,_,e⟩ :=
      parent n a r d hn h8 ha hr ho hl hu (nh.trans hd) ed sep ⟨y,hy,zero,same⟩
    exact (diff (stable i hi j hj t e)).elim
  · intro n a r s h hn h8 ha hr ho hl hu nh eh ev earlier hs nz nr cover
    have sep (y : ℕ) (hy : y < n) (below : y < r ∨ y % 2 = 0)
        (e : rumorSeq 2 n r h = rumorSeq 2 n y h) : False := by
      rcases below with lt | even
      · exact earlier y lt e
      · exact earlier 0 (by omega) (e.trans ((ev y hy even).trans (from_zero n h).symm))
    obtain ⟨i,hi,j,hj,diff,d,_,eq⟩ :=
      parent n a r h hn h8 ha hr ho hl hu nh ev sep ⟨s,hs,nz,nr⟩
    have rep (l : ℕ) (hl' : l < n) :
        ∃ x ∈ ({0,r,s} : Set ℕ), rumorSeq 2 n l h = rumorSeq 2 n x h := by
      rcases cover l hl' with e | e | e
      · exact ⟨0, by simp, e.trans (from_zero n h).symm⟩
      · exact ⟨r, by simp, e⟩
      · exact ⟨s, by simp, e⟩
    obtain ⟨x,hx,ex⟩ := rep i hi
    obtain ⟨y,hy,ey⟩ := rep j hj
    have pair : ∃ k : ℕ, rumorSeq 2 n x (h+2*k) = rumorSeq 2 n y (h+2*k) :=
      ⟨d, (coincide ex.symm (by omega)).trans
        ((coincide eq (by omega)).trans (coincide ey (by omega)))⟩
    classical
    have first := Nat.find_spec pair
    cases e : Nat.find pair with
    | zero =>
      rw [e] at first
      simp only [Nat.mul_zero, Nat.add_zero] at first
      exact (diff (ex.trans (first.trans ey.symm))).elim
    | succ k =>
      have ne := Nat.find_min pair (show k < Nat.find pair by omega)
      rw [e, show h+2*(k+1) = h+2*k+2 by omega] at first
      refine ⟨h+2*k,by omega,by omega,?_⟩
      have xn : x < n := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; omega
      have yn : y < n := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy; omega
      have even : (n+(h+2*k)) % 2 = 0 := by omega
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨x,hx,y,hy,lt,(twoSteps xn yn even lt).mp first⟩
      · exact ⟨y,hy,x,hx,gt,(twoSteps yn xn even gt).mp first.symm⟩

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H1_R1
