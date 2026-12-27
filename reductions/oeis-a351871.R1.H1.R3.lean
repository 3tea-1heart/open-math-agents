import OMAReductions.R_oeis_a351871_R1

-- Reduction oeis-a351871.R1.H1.R3 of step oeis-a351871.R1.H1
-- Credit: @LiamQuatrevaux

/-!
# Peak reduction for all-odd cycles

In an all-odd periodic orbit the pair producing the global maximum is coprime.
Indeed its output is the maximum M, so the predecessor pair has the form
(g*a, g*b), gcd(a,b)=1, with M = g+a+b and g*a, g*b <= M.  This gives
M*(g-2) <= g^2.  Since g is odd, g = 3 is checked directly and g >= 5
forces a = b = 1 and M = g+2, after which the next pair (g, g+2) has gcd 1
and produces 2*g+3 > M.

Hence a repeated odd state can be rotated to a peak state (c,d) whose
next term is the maximum of the whole cycle and whose pair is coprime.
The two remaining hypotheses split those peak cycles by the parity of
their period.
-/

namespace OMA.R_oeis_a351871_R1_H1_R3

open OMA.S_oeis_a351871

private theorem reseed (x y K t : ℕ) :
    st (st x y K).1 (st x y K).2 t = st x y (K + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [show K + (t + 1) = (K + t) + 1 by omega]
      simp only [st, ih]

private theorem term_reseed (x y K t : ℕ) :
    term (st x y K).1 (st x y K).2 t = term x y (K + t) :=
  congrArg Prod.fst (reseed x y K t)

private theorem term_one (x y : ℕ) : term x y 1 = y := rfl

private theorem term_two (x y : ℕ) :
    term x y 2 = x.gcd y + (x + y) / x.gcd y := rfl

private theorem term_succ2 (x y n : ℕ) :
    term x y (n + 2) =
      (term x y n).gcd (term x y (n + 1)) +
        (term x y n + term x y (n + 1)) / (term x y n).gcd (term x y (n + 1)) := rfl

private theorem term_odd {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    ∀ n, Odd (term x y n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hx
  | one => exact hy
  | more n ih jh =>
      rw [term_succ2]
      let g := (term x y n).gcd (term x y (n + 1))
      have hg : Odd g := ih.of_dvd_nat (Nat.gcd_dvd_left _ _)
      have hqn : Odd (term x y n / g) :=
        ih.of_dvd_nat ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
      have hqm : Odd (term x y (n + 1) / g) :=
        jh.of_dvd_nat ⟨g, (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩
      have hdiv : (term x y n + term x y (n + 1)) / g =
          term x y n / g + term x y (n + 1) / g :=
        Nat.add_div_of_dvd_right (Nat.gcd_dvd_left _ _)
      rw [hdiv]
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hqn
      obtain ⟨c, hc⟩ := hqm
      exact ⟨a + b + c + 1, by omega⟩

private theorem out_self_add_two (g : ℕ) (hg : Odd g) :
    g.gcd (g + 2) + (g + (g + 2)) / g.gcd (g + 2) = 2 * g + 3 := by
  have hdvd : g.gcd (g + 2) ∣ 2 := by
    have h1 : g.gcd (g + 2) ∣ g := Nat.gcd_dvd_left _ _
    have h2 : g.gcd (g + 2) ∣ g + 2 := Nat.gcd_dvd_right _ _
    have h := Nat.dvd_sub h2 h1
    rw [show g + 2 - g = 2 by omega] at h
    exact h
  have hodd : Odd (g.gcd (g + 2)) := hg.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hle : g.gcd (g + 2) ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have hm := Nat.odd_iff.mp hodd
  have hone : g.gcd (g + 2) = 1 := by omega
  rw [hone]
  omega

private theorem peak_gcd_one (c d M : ℕ) (hoc : Odd c) (hod : Odd d)
    (hM : M = term c d 2) (hmax : ∀ k, term c d k ≤ M) :
    c.gcd d = 1 := by
  by_contra hne
  let g := c.gcd d
  let a := c / g
  let b := d / g
  have hne' : g ≠ 1 := by simpa [g] using hne
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d hoc.pos
  have hgc : g ∣ c := Nat.gcd_dvd_left c d
  have hgd : g ∣ d := Nat.gcd_dvd_right c d
  have hca : c = g * a := (Nat.mul_div_cancel' hgc).symm
  have hdb : d = g * b := (Nat.mul_div_cancel' hgd).symm
  have hog : Odd g := hoc.of_dvd_nat hgc
  have hoa : Odd a := (Nat.odd_mul.mp (by rw [← hca]; exact hoc)).2
  have hob : Odd b := (Nat.odd_mul.mp (by rw [← hdb]; exact hod)).2
  have hapos : 0 < a := by
    have : 0 < g * a := by rw [← hca]; exact hoc.pos
    exact Nat.pos_of_mul_pos_left this
  have hbpos : 0 < b := by
    have : 0 < g * b := by rw [← hdb]; exact hod.pos
    exact Nat.pos_of_mul_pos_left this
  have hcop : a.Coprime b := by
    simpa [a, b, g] using Nat.coprime_div_gcd_div_gcd hgpos
  have hout : term c d 2 = g + a + b := by
    rw [term_two]
    change g + (c + d) / g = g + a + b
    rw [hca, hdb, ← Nat.mul_add, Nat.mul_div_cancel_left _ hgpos]
    omega
  have hMval : M = g + a + b := by rw [hM, hout]
  have hModd : Odd M := by rw [hM]; exact term_odd hoc hod 2
  have hc_le : c ≤ M := by simpa [term, st] using hmax 0
  have hd_le : d ≤ M := by simpa [term, st] using hmax 1
  have hga : g * a ≤ M := by rwa [hca] at hc_le
  have hgb : g * b ≤ M := by rwa [hdb] at hd_le
  have hg3 : 3 ≤ g := by
    have hmod := Nat.odd_iff.mp hog
    omega
  have haM : (g : ℤ) * (a : ℤ) ≤ (M : ℤ) := by exact_mod_cast hga
  have hbM : (g : ℤ) * (b : ℤ) ≤ (M : ℤ) := by exact_mod_cast hgb
  have hMZ : (M : ℤ) = (g : ℤ) + (a : ℤ) + (b : ℤ) := by exact_mod_cast hMval
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast hapos
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hbpos
  have hgZ : (3 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg3
  have hineqZ : (M : ℤ) * ((g : ℤ) - 2) ≤ (g : ℤ) ^ 2 := by nlinarith
  have hMge : g + 2 ≤ M := by
    have : (g : ℤ) + 2 ≤ (M : ℤ) := by nlinarith
    exact_mod_cast this
  by_cases hg_eq3 : g = 3
  · have hmo := Nat.odd_iff.mp hModd
    have hg3Z : (g : ℤ) = 3 := by exact_mod_cast hg_eq3
    have hMle9 : M ≤ 9 := by
      have : (M : ℤ) ≤ 9 := by nlinarith
      exact_mod_cast this
    have hMge5 : 5 ≤ M := by
      have : g + 2 ≤ M := hMge
      omega
    have hvals : M = 5 ∨ M = 7 ∨ M = 9 := by omega
    rcases hvals with rfl | rfl | rfl
    · have hab : a + b = 2 := by omega
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      have hc3 : c = 3 := by rw [hca, hg_eq3, ha1]
      have hd3 : d = 3 := by rw [hdb, hg_eq3, hb1]
      have ht1 : term c d 1 = 3 := by rw [term_one, hd3]
      have ht2 : term c d 2 = 5 := by
        rw [term_two, hc3, hd3]
        norm_num
      have ht3 : term c d 3 = 9 := by
        have hstep := term_succ2 c d 1
        rw [ht1, ht2] at hstep
        norm_num at hstep
        exact hstep
      have hle := hmax 3
      omega
    · have hab : a + b = 4 := by omega
      have hga3 : 3 * a ≤ 7 := by simpa [hg_eq3] using hga
      have hgb3 : 3 * b ≤ 7 := by simpa [hg_eq3] using hgb
      have hlea : a ≤ 2 := by omega
      have hleb : b ≤ 2 := by omega
      have hma := Nat.odd_iff.mp hoa
      have hmb := Nat.odd_iff.mp hob
      omega
    · have hab : a + b = 6 := by omega
      have hga3 : 3 * a ≤ 9 := by simpa [hg_eq3] using hga
      have hgb3 : 3 * b ≤ 9 := by simpa [hg_eq3] using hgb
      have hlea : a ≤ 3 := by omega
      have hleb : b ≤ 3 := by omega
      have hma := Nat.odd_iff.mp hoa
      have hmb := Nat.odd_iff.mp hob
      have ha3 : a = 3 := by omega
      have hb3 : b = 3 := by omega
      have hgab : a.gcd b = 1 := hcop.gcd_eq_one
      rw [ha3, hb3] at hgab
      norm_num at hgab
  · have hg5 : 5 ≤ g := by
      have hmod := Nat.odd_iff.mp hog
      omega
    have hMg_lt4 : M - g ≤ 3 := by
      by_contra hgt
      have hMg4 : 4 ≤ M - g := by omega
      have hg5Z : (5 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg5
      have h4g : 4 + g ≤ M := by omega
      have h4gZ : (4 : ℤ) + (g : ℤ) ≤ (M : ℤ) := by exact_mod_cast h4g
      have hMg4Z : (4 : ℤ) ≤ (M : ℤ) - (g : ℤ) := by linarith
      have : (g : ℤ) ^ 2 < (M : ℤ) * ((g : ℤ) - 2) := by nlinarith
      nlinarith
    have hhab2 : a + b = 2 := by
      have hma := Nat.odd_iff.mp hoa
      have hmb := Nat.odd_iff.mp hob
      have hsum : a + b = M - g := by omega
      have hge2 : 2 ≤ a + b := by omega
      have hpar : (a + b) % 2 = 0 := by omega
      omega
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hcd : c = g := by rw [hca, ha1, Nat.mul_one]
    have hdd : d = g := by rw [hdb, hb1, Nat.mul_one]
    have hMeq : M = g + 2 := by omega
    have ht1 : term c d 1 = g := by rw [term_one, hdd]
    have ht2 : term c d 2 = g + 2 := by
      rw [← hM, hMeq]
    have ht3 : term c d 3 = 2 * g + 3 := by
      have hstep := term_succ2 c d 1
      rw [ht1, ht2] at hstep
      exact hstep.trans (out_self_add_two g hog)
    have hle := hmax 3
    omega

private theorem two_shift_cover (p m : ℕ) (hp : 0 < p) (hm : m < p) :
    ∃ k < p, (k + 2) % p = m := by
  by_cases hp1 : p = 1
  · refine ⟨0, by omega, ?_⟩
    subst p
    have hm0 : m = 0 := by omega
    subst m
    rfl
  · have hp2 : 2 ≤ p := by omega
    by_cases hm2 : 2 ≤ m
    · refine ⟨m - 2, by omega, ?_⟩
      have hk : m - 2 + 2 = m := by omega
      rw [hk, Nat.mod_eq_of_lt hm]
    · have hm1 : m ≤ 1 := by omega
      refine ⟨m + p - 2, by omega, ?_⟩
      have hk : m + p - 2 + 2 = m + p := by omega
      rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

private theorem rotated_peak {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hox : Odd x) (hoy : Odd y) {i j : ℕ} (hij : i < j)
    (heq : st x y i = st x y j) :
    ∃ c d p : ℕ,
      1 ≤ c ∧ 1 ≤ d ∧ Odd c ∧ Odd d ∧ 0 < p ∧
      st c d p = (c, d) ∧ (∀ k, term c d k ≤ term c d 2) ∧
      c.gcd d = 1 ∧ term c d 2 = c + d + 1 := by
  let p := j - i
  have hp : 0 < p := by dsimp [p]; omega
  let c0 := (st x y i).1
  let d0 := (st x y i).2
  have hcycle0 : st c0 d0 p = (c0, d0) := by
    have h1 := reseed x y i p
    have hidx : i + p = j := by dsimp [p]; omega
    rw [hidx, ← heq] at h1
    exact h1.trans (Prod.eta (st x y i))
  have hc0pos : 1 ≤ c0 := by
    have := term_odd hox hoy i
    have hterm : term x y i = c0 := rfl
    rw [hterm] at this
    exact this.pos
  have hd0pos : 1 ≤ d0 := by
    have := term_odd hox hoy (i + 1)
    have hterm : term x y (i + 1) = d0 := rfl
    rw [hterm] at this
    exact this.pos
  have hoc0 : Odd c0 := by
    have := term_odd hox hoy i
    have hterm : term x y i = c0 := rfl
    rw [hterm] at this
    exact this
  have hod0 : Odd d0 := by
    have := term_odd hox hoy (i + 1)
    have hterm : term x y (i + 1) = d0 := rfl
    rw [hterm] at this
    exact this
  obtain ⟨r, hr, htop⟩ :=
    Finset.exists_max_image (Finset.range p) (fun k => term c0 d0 (k + 2))
      ⟨0, Finset.mem_range.mpr hp⟩
  have hrp : r < p := Finset.mem_range.mp hr
  let c := (st c0 d0 r).1
  let d := (st c0 d0 r).2
  have hcycle : st c d p = (c, d) := by
    have h1 := reseed c0 d0 r p
    have hcomm : r + p = p + r := by omega
    rw [hcomm, ← reseed c0 d0 p r, hcycle0] at h1
    exact h1.trans (Prod.eta (st c0 d0 r))
  have hcpos : 1 ≤ c := by
    have hodd := term_odd hoc0 hod0 r
    have hterm : term c0 d0 r = c := rfl
    rw [hterm] at hodd
    exact hodd.pos
  have hdpos : 1 ≤ d := by
    have hodd := term_odd hoc0 hod0 (r + 1)
    have hterm : term c0 d0 (r + 1) = d := rfl
    rw [hterm] at hodd
    exact hodd.pos
  have hoc : Odd c := by
    have hodd := term_odd hoc0 hod0 r
    have hterm : term c0 d0 r = c := rfl
    rwa [hterm] at hodd
  have hod : Odd d := by
    have hodd := term_odd hoc0 hod0 (r + 1)
    have hterm : term c0 d0 (r + 1) = d := rfl
    rwa [hterm] at hodd
  have hper_term : ∀ n, term c0 d0 (n + p) = term c0 d0 n := by
    intro n
    have h1 := congrArg Prod.fst (reseed c0 d0 p n)
    rw [hcycle0] at h1
    change term c0 d0 n = term c0 d0 (p + n) at h1
    rw [Nat.add_comm]
    exact h1.symm
  have hrep : ∀ n, term c0 d0 n = term c0 d0 (n % p) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      if hn : n < p then
        rw [Nat.mod_eq_of_lt hn]
      else
        have h := hper_term (n - p)
        have hnsub : n - p + p = n := by omega
        rw [hnsub] at h
        have hmod : (n - p) % p = n % p := by
          have h' : n = (n - p) + p := by omega
          calc
            (n - p) % p = ((n - p) + p) % p := by rw [Nat.add_mod_right]
            _ = n % p := by rw [← h']
        calc
          term c0 d0 n = term c0 d0 (n - p) := h
          _ = term c0 d0 ((n - p) % p) := ih (n - p) (by omega)
          _ = term c0 d0 (n % p) := by rw [hmod]
  have hMdef : term c d 2 = term c0 d0 (r + 2) := by
    change term (st c0 d0 r).1 (st c0 d0 r).2 2 = term c0 d0 (r + 2)
    rw [term_reseed]
  have hmax_all : ∀ k, term c d k ≤ term c d 2 := by
    intro k
    have heqk : term c d k = term c0 d0 (r + k) := by
      change term (st c0 d0 r).1 (st c0 d0 r).2 k = term c0 d0 (r + k)
      rw [term_reseed]
    rw [heqk, hMdef]
    let m := (r + k) % p
    have hm : m < p := Nat.mod_lt _ hp
    obtain ⟨kk, hkkp, hkk⟩ := two_shift_cover p m hp hm
    have hleft : term c0 d0 (r + k) = term c0 d0 m := hrep (r + k)
    have hright : term c0 d0 (kk + 2) = term c0 d0 m := by
      calc
        term c0 d0 (kk + 2) = term c0 d0 ((kk + 2) % p) := hrep (kk + 2)
        _ = term c0 d0 m := by rw [hkk]
    rw [hleft, ← hright]
    exact htop kk (Finset.mem_range.mpr hkkp)
  have hgcd := peak_gcd_one c d (term c d 2) hoc hod rfl hmax_all
  have hterm2 : term c d 2 = c + d + 1 := by
    rw [term_two, hgcd, Nat.div_one]
    omega
  exact ⟨c, d, p, hcpos, hdpos, hoc, hod, hp, hcycle, hmax_all, hgcd, hterm2⟩

def H1 : Prop :=
  ∀ c d p : ℕ, 1 ≤ c → 1 ≤ d → Odd c → Odd d → 0 < p →
    p % 2 = 0 → st c d p = (c, d) → (∀ k, term c d k ≤ term c d 2) →
    c.gcd d = 1 → term c d 2 = c + d + 1 → False

def H2 : Prop :=
  ∀ c d p : ℕ, 1 ≤ c → 1 ≤ d → Odd c → Odd d → 0 < p →
    p % 2 = 1 → st c d p = (c, d) → (∀ k, term c d k ≤ term c d 2) →
    c.gcd d = 1 → term c d 2 = c + d + 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H1 := by
  intro h1 h2 x y hx hy hox hoy i j heq
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨c, d, p, hc, hd, hoc, hod, hp, hcyc, hmax, hgcd, ht2⟩ :=
      rotated_peak hx hy hox hoy hlt heq
    by_cases hzero : p % 2 = 0
    · exact h1 c d p hc hd hoc hod hp hzero hcyc hmax hgcd ht2
    · have hone : p % 2 = 1 := by
        have := Nat.mod_lt p (by decide : 0 < 2)
        omega
      exact h2 c d p hc hd hoc hod hp hone hcyc hmax hgcd ht2
  · obtain ⟨c, d, p, hc, hd, hoc, hod, hp, hcyc, hmax, hgcd, ht2⟩ :=
      rotated_peak hx hy hox hoy hgt heq.symm
    by_cases hzero : p % 2 = 0
    · exact h1 c d p hc hd hoc hod hp hzero hcyc hmax hgcd ht2
    · have hone : p % 2 = 1 := by
        have := Nat.mod_lt p (by decide : 0 < 2)
        omega
      exact h2 c d p hc hd hoc hod hp hone hcyc hmax hgcd ht2

end OMA.R_oeis_a351871_R1_H1_R3
