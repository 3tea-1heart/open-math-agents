import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1

/-!
# Binary rumor sequences via aligned or inverted quotient blocks

Credit: @Jinxboy
Source: https://oeis.org/A177356, Comments (binary case)
Related work: Henry He, Strict half-entropy and sparse reachability for the
binary rumor sequence, Theorem on dyadic lags, doi:10.5281/zenodo.25295580.
See also his boundary-return criterion, doi:10.5281/zenodo.25673766.

The two hypotheses are open. H1 is a finite word recurrence question.
At distance d = 2^k we permit either agreement or bitwise inversion over
the whole window. H2 concerns unit seeds with a dyadic return, two
possible classes modulo 16 and a long history.
The comparison below uses a growing linear combination of two states.
It does not assume that an inverted trajectory is itself a valid orbit.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a177356

/-- Find a late pair of equal or complementary quotient blocks. -/
def H1 : Prop :=
  ∀ n x : ℕ, 2047 < n → 1 ≤ x → x ≤ n →
    ∃ i k r : ℕ, n ≤ i ∧
      let d := 2^k
      let B := n + i + k + r
      let q := fun t : ℕ => 2 * rumorSeq 2 n x t / (t+1+n)
      (B+2) * (B+d+2) < 2 * d * 2^r ∧
        ∃ flip : Bool, ∀ j < k+r,
          q (i+j+d) = if flip then 1 - q (i+j) else q (i+j)

/-- If a matched pair survives, the first aligned unit must pass a backward
congruence test at every depth up to half its layer and return to one after
a power of two steps. -/
def H2 : Prop :=
  ∀ m : ℕ, 4096 ≤ m → (m % 16 = 11 ∨ m % 16 = 15) →
    (∀ h ≤ m/2, ∃ f : ℕ → ℕ, (∀ j < h, f j ≤ 1) ∧
      2^h ∣ 1 + ∑ j ∈ Finset.range h, 2^j * ((m-j) * f j)) →
    (∃ l : ℕ, rumorSeq 2 m 1 (2^l) = 1) →
    ∃ t, rumorSeq 2 m 1 t = 0

/-- Along matched digits the gap is multiplied by two modulo d. -/
lemma align (u v a : ℕ → ℤ) (M d : ℤ) (k : ℕ)
    (hu : ∀ j < k, u (j+1) = 2*u j - (M+j+1)*a j)
    (hv : ∀ j < k, v (j+1) = 2*v j - (M+j+1+d)*a j)
    (hd : d = 2^k) : v k ≤ u k ∨ u k + d ≤ v k := by
  have h : ∀ j ≤ k, ∃ w : ℤ, v j - u j = 2^j * (v 0 - u 0) - d*w := by
    intro j
    induction j with
    | zero => intro; exact ⟨0, by ring⟩
    | succ j ih =>
      intro hj
      obtain ⟨w, hw⟩ := ih (by omega)
      refine ⟨2*w + a j, ?_⟩
      rw [hu j hj, hv j hj, pow_succ]
      linear_combination 2 * hw
  obtain ⟨w, hw⟩ := h k le_rfl
  rw [← hd, ← mul_sub] at hw
  have hp : 0 < d := hd.symm ▸ (by positivity : (0:ℤ) < 2^k)
  rcases le_or_gt (v 0 - u 0 - w) 0 with h0|h1
  · have := mul_nonpos_of_nonneg_of_nonpos hp.le h0
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ v 0 - u 0 - w by omega) hp.le
    omega

/-- If v starts no higher, (B+d)u - Bv at least doubles at each step.
This version allows the larger modulus to have larger quotient digits. -/
lemma compare_window (u v a b : ℕ → ℤ) (M d : ℤ) (k r : ℕ)
    (hM : 0 ≤ M) (hd : 0 < d)
    (hu : ∀ j < k+r, u (j+1) = 2*u j - (M+j+1)*a j)
    (hv : ∀ j < k+r, v (j+1) = 2*v j - (M+j+1+d)*b j)
    (hab : ∀ j < k+r, 0 ≤ a j ∧ a j ≤ b j)
    (h0 : v k ≤ u k) (hU : u (k+r) ≤ M+k+r+2) (hV : 0 ≤ v (k+r))
    (hsize : (M+k+r+2) * (M+k+r+d+2) < 2*d*2^r) :
    u k ≤ 1 := by
  let B : ℤ := M+k+r
  have hB : 0 ≤ B := by unfold B; positivity
  have h : ∀ t ≤ r, 2^t * (d*u k) ≤ (B+d)*u (k+t) - B*v (k+t) := by
    intro t
    induction t with
    | zero =>
      intro
      simp only [pow_zero, one_mul, Nat.add_zero]
      linarith only [mul_le_mul_of_nonneg_left h0 hB]
    | succ t ih =>
      intro ht
      have hj : k+t < k+r := by omega
      obtain ⟨ha,hb⟩ := hab _ hj
      have hgap : 0 ≤ B - (M + ((k+t : ℕ) : ℤ) + 1) := by unfold B; omega
      have e₁ := mul_nonneg (mul_nonneg hd.le hgap) ha
      have e₂ := mul_nonneg (mul_nonneg hB
        (show 0 ≤ M + ((k+t : ℕ) : ℤ) + 1 + d by positivity)) (sub_nonneg.mpr hb)
      rw [← Nat.add_assoc, hu _ hj, hv _ hj, pow_succ]
      linarith only [ih (by omega), e₁, e₂]
  by_contra! hlarge
  have htwo : 2 ≤ u k := by omega
  have low := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htwo hd.le)
    (show (0 : ℤ) ≤ 2^r by positivity)
  have high := mul_le_mul_of_nonneg_left (show u (k+r) ≤ B+2 from hU)
    (show 0 ≤ B+d by positivity)
  change (B+2)*(B+d+2) < 2*d*2^r at hsize
  linarith only [low, h r le_rfl, high, mul_nonneg hB hV, hsize, hB]

/-- Inverting both digit strings sends a state w at layer N to N+2-w. -/
lemma small_state (u v a : ℕ → ℤ) (M d : ℤ) (k r : ℕ)
    (hM : 0 ≤ M) (hd : d = 2^k)
    (hu : ∀ j < k+r, u (j+1) = 2*u j - (M+j+1)*a j)
    (hv : ∀ j < k+r, v (j+1) = 2*v j - (M+j+1+d)*a j)
    (ha : ∀ j < k+r, 0 ≤ a j ∧ a j ≤ 1)
    (hU : ∀ j, 0 ≤ u j ∧ u j ≤ M+j)
    (hV : ∀ j, 0 ≤ v j ∧ v j ≤ M+j+d+2)
    (hs : (M+k+r+2) * (M+k+r+d+2) < 2*d*2^r) :
    u k ≤ 1 ∧ v k ≤ u k := by
  have hp : 0 < d := by rw [hd]; positivity
  rcases align u v a M d k (fun j h => hu j (by omega))
      (fun j h => hv j (by omega)) hd with h|h
  · refine ⟨?_, h⟩
    apply compare_window u v a a M d k r hM hp hu hv
      (fun j hj => ⟨(ha j hj).1, le_rfl⟩) h _ (hV _).1 hs
    have := (hU (k+r)).2
    omega
  · let U := fun j : ℕ => M+j+2-u j
    let V := fun j : ℕ => M+j+d+2-v j
    let A := fun j : ℕ => 1-a j
    have hU' : ∀ j < k+r, U (j+1) = 2*U j - (M+j+1)*A j := by
      intro j hj
      dsimp [U,A]
      rw [hu j hj]
      ring
    have hV' : ∀ j < k+r, V (j+1) = 2*V j - (M+j+1+d)*A j := by
      intro j hj
      dsimp [V,A]
      rw [hv j hj]
      ring
    have hab : ∀ j < k+r, 0 ≤ A j ∧ A j ≤ A j :=
      fun j hj => ⟨sub_nonneg.mpr (ha j hj).2, le_rfl⟩
    have hsmall := compare_window U V A A M d k r hM hp hU' hV' hab
      (by dsimp [U,V]; omega) (by dsimp [U]; have := hU (k+r); omega)
      (by dsimp [V]; have := hV (k+r); omega) hs
    dsimp [U] at hsmall
    have := hU k
    omega

lemma bound (n x : ℕ) (hx : x ≤ n) (t : ℕ) :
    rumorSeq 2 n x t ≤ t+n := by
  cases t with
  | zero => simpa [rumorSeq] using hx
  | succ t => exact (Nat.mod_lt _ (by omega : 0 < t+1+n)).le

lemma bit (n x : ℕ) (hx : x ≤ n) (t : ℕ) :
    2 * rumorSeq 2 n x t / (t+1+n) ≤ 1 := by
  have hb := bound n x hx t
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

lemma update (n x t : ℕ) :
    (rumorSeq 2 n x (t+1) : ℤ) =
      2 * rumorSeq 2 n x t - ((t:ℤ)+1+n) * ((2 * rumorSeq 2 n x t / (t+1+n) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (2 * rumorSeq 2 n x t) (t+1+n)
  rw [rumorSeq, eq_sub_iff_add_eq]
  exact_mod_cast h

lemma apply_match (n x i k r : ℕ) (hx : x ≤ n)
    (hs : (n+i+k+r+2) * (n+i+k+r+2^k+2) < 2 * 2^k * 2^r)
    (flip : Bool)
    (he : ∀ j < k+r, 2 * rumorSeq 2 n x (i+j+2^k) / (i+j+2^k+1+n) =
      if flip then 1 - 2 * rumorSeq 2 n x (i+j) / (i+j+1+n)
      else 2 * rumorSeq 2 n x (i+j) / (i+j+1+n)) :
    rumorSeq 2 n x (i+k) ≤ 1 ∧ rumorSeq 2 n x (i+k+2^k) ≤ 1 := by
  let d : ℕ := 2^k
  let M : ℤ := (n:ℤ) + i
  let u := fun j : ℕ => (rumorSeq 2 n x (i+j) : ℤ)
  let y := fun j : ℕ => (rumorSeq 2 n x (i+j+d) : ℤ)
  let v := fun j : ℕ => if flip then M+j+d+2-y j else y j
  let a := fun j : ℕ => ((2 * rumorSeq 2 n x (i+j) / (i+j+1+n) : ℕ) : ℤ)
  have hsize : (M+k+r+2)*(M+k+r+(d:ℤ)+2) < 2*(d:ℤ)*2^r := by
    dsimp [M,d]
    exact_mod_cast hs
  have hu : ∀ j < k+r, u (j+1) = 2*u j - (M+j+1)*a j := by
    intro j _
    dsimp [u,M,a]
    rw [← Nat.add_assoc, update]
    push_cast
    ring
  have hv : ∀ j < k+r, v (j+1) = 2*v j - (M+j+1+(d:ℤ))*a j := by
    intro j hj
    have hy : y (j+1) = 2*y j - (M+j+1+(d:ℤ))*(if flip then 1-a j else a j) := by
      dsimp [y,M,a]
      rw [show i+(j+1)+d = i+j+d+1 by omega, update, he j hj]
      have hbit := bit n x hx (i+j)
      cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hbit] <;>
        push_cast <;> ring
    dsimp [v]
    rw [hy]
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have ha : ∀ j < k+r, 0 ≤ a j ∧ a j ≤ 1 := by
    intro j _
    unfold a
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast bit n x hx (i+j)⟩
  have hU : ∀ j, 0 ≤ u j ∧ u j ≤ M+j := by
    intro j
    have := bound n x hx (i+j)
    dsimp [u,M]
    omega
  have hV : ∀ j, 0 ≤ v j ∧ v j ≤ M+j+(d:ℤ)+2 := by
    intro j
    have := bound n x hx (i+j+d)
    dsimp [v,M,y]
    split <;> omega
  have h := small_state u v a M (d:ℤ) k r (by dsimp [M]; positivity)
    (by dsimp [d]) hu hv ha hU hV hsize
  have hy := bound n x hx (i+k+d)
  change rumorSeq 2 n x (i+k) ≤ 1 ∧ rumorSeq 2 n x (i+k+d) ≤ 1
  dsimp [u,v,M,y] at h
  split at h <;> omega

/-- A unit with four prior steps can only occur on two classes modulo 16. -/
lemma unit_classes (n x t : ℕ) (hx : x ≤ n) (ht : 4 ≤ t)
    (hone : rumorSeq 2 n x t = 1) :
    (n+t) % 16 = 11 ∨ (n+t) % 16 = 15 := by
  have prior : ∀ j : ℕ, rumorSeq 2 n x (j+1) = 2*rumorSeq 2 n x j ∨
      rumorSeq 2 n x (j+1) + (j+1+n) = 2*rumorSeq 2 n x j := by
    intro j
    have h := Nat.mod_add_div (2 * rumorSeq 2 n x j) (j+1+n)
    have hb := bit n x hx j
    rw [rumorSeq]
    have alt (d : ℕ) (hd : d ≤ 1) : d = 0 ∨ d = 1 := by omega
    rcases alt _ hb with hq|hq
    · left; simpa [hq] using h
    · right; simpa [hq] using h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h₁ := prior s
  have h₂ := prior (s+1)
  have h₃ := prior (s+2)
  have h₄ := prior (s+3)
  rw [show s+1+1 = s+2 from rfl] at h₂
  rw [show s+2+1 = s+3 from rfl] at h₃
  rw [show s+3+1 = s+4 from rfl, hone] at h₄
  rcases h₄ with h₄|h₄
  · omega
  rcases h₃ with h₃|h₃ <;> rcases h₂ with h₂|h₂ <;> rcases h₁ with h₁|h₁ <;> omega

lemma history (n x t : ℕ) (hx : x ≤ n) (ht : n ≤ t)
    (hone : rumorSeq 2 n x t = 1) :
    ∀ h ≤ (n+t)/2, ∃ f : ℕ → ℕ, (∀ j < h, f j ≤ 1) ∧
      2^h ∣ 1 + ∑ j ∈ Finset.range h, 2^j * ((n+t-j) * f j) := by
  intro h hh
  let f := fun j : ℕ => 2 * rumorSeq 2 n x (t-j-1) / (n+t-j)
  refine ⟨f, ?_, ?_⟩
  · intro j hj
    have hb := bit n x hx (t-j-1)
    rw [show t-j-1+1+n = n+t-j by omega] at hb
    exact hb
  · suffices e : ∀ l ≤ t, 1 + ∑ j ∈ Finset.range l, 2^j * ((n+t-j) * f j) =
          2^l * rumorSeq 2 n x (t-l) from ⟨_, e h (by omega)⟩
    intro l
    induction l with
    | zero => intro; simp [hone]
    | succ l ih =>
      intro hl
      have a : rumorSeq 2 n x (t-l) + (n+t-l)*f l =
          2*rumorSeq 2 n x (t-(l+1)) := by
        have e := Nat.mod_add_div (2*rumorSeq 2 n x (t-l-1)) (t-l-1+1+n)
        change rumorSeq 2 n x (t-l-1+1) + (t-l-1+1+n) *
          (2*rumorSeq 2 n x (t-l-1) / (t-l-1+1+n)) = _ at e
        rw [show t-l-1+1+n = n+t-l by omega, show t-l-1+1 = t-l by omega,
          show t-l-1 = t-(l+1) by omega] at e
        dsimp [f]
        rw [show t-l-1 = t-(l+1) by omega]
        exact e
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ih (by omega), ← Nat.mul_add,
          a, pow_succ, Nat.mul_assoc]

lemma restart (n x t j : ℕ) :
    rumorSeq 2 n x (t+j) = rumorSeq 2 (n+t) (rumorSeq 2 n x t) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2 * rumorSeq 2 n x (t+j) % (t+j+1+n) =
      2 * rumorSeq 2 (n+t) (rumorSeq 2 n x t) j % (j+1+(n+t))
    rw [ih, show t+j+1+n = j+1+(n+t) by omega]

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n x hn hpos hx
  obtain ⟨i,k,r,hi,hs,flip,he⟩ := h1 n x hn hpos hx
  obtain ⟨h,h'⟩ := apply_match n x i k r hx hs flip he
  rcases Nat.eq_zero_or_pos (rumorSeq 2 n x (i+k)) with hz|hp
  · exact ⟨i+k, hz⟩
  · have hone : rumorSeq 2 n x (i+k) = 1 := by omega
    by_cases hz' : rumorSeq 2 n x (i+k+2^k) = 0
    · exact ⟨_,hz'⟩
    have back : rumorSeq 2 (n+(i+k)) 1 (2^k) = 1 := by
      have heq : rumorSeq 2 n x (i+k+2^k) = 1 := by omega
      rw [restart n x (i+k) (2^k), hone] at heq
      exact heq
    obtain ⟨j,hj⟩ := h2 (n+(i+k)) (by omega)
      (unit_classes n x (i+k) hx (by omega) hone)
      (history n x (i+k) hx (by omega) hone) ⟨k, back⟩
    exact ⟨i+k+j, by rw [restart, hone]; exact hj⟩

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2
