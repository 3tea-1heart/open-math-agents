import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1

-- Credit: @mjkang-estrella
-- Erdős and Szekeres, https://www.erdosproblems.com/699 and Formal Conjectures.
-- Cubic endpoint conditions and discriminant idea from @tsalderton-source,
-- following Plasma AI, Van Doorn and Rocca
-- https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic
-- The height-59 step was isolated by @RainRat
-- https://lefttosolve.com/p/Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H1
--
-- Use the endpoint conditions to show that X = 9 j (n-j) / (u² (n-1))
-- and Y = X² (u² X - 9) / (n-2)² are integers. The gap X³ - 2^118 Y
-- is strictly positive but very small. Only Y ≤ 1400 matters, so a
-- certificate locating each cube root between consecutive integers
-- suffices. This does not require factoring any n-1.

private lemma factors {u j c : ℕ} (hu : Odd u) (hj : 3 < j)
    (hn : u ∣ j+c) (h : u ∣ 3*j*c) (h' : u ∣ j*(j-1)*(j-2)) :
    u ∣ 3*j ∧ u ∣ 3*c := by
  have hsq : u ∣ 3*j*j := by
    apply (Nat.dvd_add_right h).mp
    rw [← mul_add,add_comm c j]
    exact dvd_mul_of_dvd_right hn (3*j)
  have hj2 : u ∣ 2 * (3*j) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hsq j)).mp
    convert Nat.dvd_add (dvd_mul_of_dvd_left h' 3) (dvd_mul_of_dvd_left hsq 3) using 1
    zify [show 1 ≤ j by omega, show 2 ≤ j by omega]
    ring
  have hj3 := hu.coprime_two_right.dvd_of_dvd_mul_left hj2
  refine ⟨hj3,(Nat.dvd_add_right hj3).mp ?_⟩
  rw [← mul_add]
  exact dvd_mul_of_dvd_right hn 3

private lemma offset {u j c n : ℕ} (hu : Odd u) (hj : 3 < j)
    (hn : n = j+c) (hd : u ∣ n)
    (ha : u*(n-1) ∣ 3*j*c) (hb : u*(n-1)*(n-2) ∣ j*(j-1)*(j-2)) :
    ∃ x, u^2 * (n-1) * x = 9*j*c := by
  have cp : u.Coprime (n-1) := by
    apply Nat.Coprime.of_dvd_left hd
    exact (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  obtain ⟨hj',hc'⟩ := factors hu hj (hn ▸ hd) ((dvd_mul_right _ _).trans ha)
    ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hb))
  have h : u^2*(n-1) ∣ 9*j*c := by
    apply (cp.pow_left 2).mul_dvd_of_dvd_of_dvd
    · rw [pow_two]
      convert Nat.mul_dvd_mul hj' hc' using 1
      ring
    · rw [show 9*j*c = 3*j*c*3 by ring]
      exact dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans ha) 3
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx.symm⟩

private lemma gapFactor {u j c n x : ℕ} (hu : Odd u) (hj : 3 < j) (hc : 3 < c)
    (hn : n = j+c) (hd : u ∣ n)
    (hx : u^2 * (n-1) * x = 9*j*c) (hb : n-2 ∣ j*(j-1)*(j-2)) :
    ∃ y, y * (n-2)^2 + 9*x^2 = u^2*x^3 := by
  have cp : u.Coprime (n-2) := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hp'
    have hp2 : p ∣ 2 := by
      convert Nat.dvd_sub (hp.trans hd) hp' using 1
      omega
    simpa [hu.coprime_two_right.gcd_eq_one] using Nat.dvd_gcd hp hp2
  have cp' : (n-1).Coprime (n-2) := by
    rw [show n-2 = (n-1)-1 by omega]
    exact (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have h1 : n-2 ∣ j*c*(j-1) := by
    apply (Nat.dvd_add_right hb).mp
    rw [show j*(j-1)*(j-2) + j*c*(j-1) = j*(j-1)*(n-2) by
      rw [show j*c*(j-1) = j*(j-1)*c by ring,←mul_add,show j-2+c=n-2 by omega]]
    exact dvd_mul_left _ _
  have h2 : n-2 ∣ j*c*(c-1) := by
    apply (Nat.dvd_add_right h1).mp
    rw [← mul_add,show j-1+(c-1) = n-2 by omega]
    exact dvd_mul_left _ _
  have trans (a : ℕ) (ha : n-2 ∣ j*c*a) : n-2 ∣ x*a := by
    apply ((cp.pow_left 2).mul_left cp').symm.dvd_of_dvd_mul_left
    rw [← mul_assoc,hx]
    rw [show 9*j*c*a=j*c*a*9 by ring]
    exact dvd_mul_of_dvd_left ha 9
  have h3 : (n-2)^2 ∣ 9*x^2*((j-1)*(c-1)) := by
    rw [pow_two]
    rw [show 9*x^2*((j-1)*(c-1)) = x*(j-1)*(x*(c-1))*9 by ring]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (trans _ h1) (trans _ h2)) 9
  obtain ⟨a,ha⟩ := h3
  have e : (j-1)*(c-1) + (n-1) = j*c := by
    zify [show 1 ≤ j by omega,show 1 ≤ c by omega,show 1 ≤ n by omega]
    rw [hn]
    push_cast
    ring
  have h4 : (n-1) ∣ a := by
    apply (cp'.pow_right 2).dvd_of_dvd_mul_left
    rw [← ha,show 9*x^2*((j-1)*(c-1)) = x^2*(9*j*c)-9*x^2*(n-1) by
      rw [show x^2*(9*j*c)=9*x^2*(j*c) by ring,← Nat.mul_sub]
      rw [← e, Nat.add_sub_cancel]]
    apply Nat.dvd_sub
    · rw [← hx]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_left _ _
  obtain ⟨y,hy⟩ := h4
  refine ⟨y,Nat.eq_of_mul_eq_mul_left (by omega : 0<n-1) ?_⟩
  rw [hy] at ha
  linear_combination (norm := ring) -ha + 9*x^2 * e - x^2 * hx

private lemma strictAM {j c n : ℕ} (hn : n=j+c) (hn' : 101 ≤ n)
    (ha : n-1 ∣ 3*j*c) : 4*j*c < n^2 := by
  have hne : j ≠ c := by
    rintro rfl
    have h : n-1 ∣ 3*n^2 := by
      rw [hn,show 3*(j+j)^2 = 3*j*j*4 by ring]
      rw [hn] at ha
      exact dvd_mul_of_dvd_left ha 4
    have cp := (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr (by simp)
    have hle := Nat.le_of_dvd (by decide : 0<3) ((cp.pow_right 2).dvd_of_dvd_mul_right h)
    omega
  rcases hne.lt_or_gt with hj|hj
  · nlinarith only [congrArg (· ^ 2) hn, Nat.mul_le_mul hj hj]
  · nlinarith only [congrArg (· ^ 2) hn, Nat.mul_le_mul hj hj]

private abbrev row : ℕ := 576460752303423488

private lemma strictGap {j c n u x y : ℕ} (hq : 4*j*c < n^2) (h : n=row*u)
    (hn : 101 ≤ n) (hx : u^2*(n-1)*x=9*j*c)
    (hy : y*(n-2)^2+9*x^2 = u^2*x^3) (hxp : 0<x) :
    row^2*y < x^3 := by
  have hs : 4*(u^2*(n-1)*x) < 9*n^2 := by rw [hx]; linarith only [hq]
  have hs' := Nat.mul_lt_mul_of_pos_right hs (pow_pos hxp 2)
  have he : n^2 = row^2*u^2 := by rw [h,mul_pow]
  apply Nat.lt_of_mul_lt_mul_left (a:=u^2*(n-2)^2)
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at he hs' hy ⊢
  linear_combination hs' + (n:ℤ)^2 * hy - ((y:ℤ) * (n-2:ℤ)^2) * he

private lemma size {j c n u x : ℕ} (hq : 4*j*c < n^2) (h : n=row*u)
    (hn : 101 ≤ n) (hu : 173473 ≤ u) (hx : u^2*(n-1)*x=9*j*c) :
    x ≤ 7600000000000 := by
  have hs : 4*(u^2*(n-1)*x) < 9*n^2 := by rw [hx]; linarith only [hq]
  have h' : 400*u*x < 909*row := by
    apply Nat.lt_of_mul_lt_mul_right (a:=n*u)
    have hle := Nat.mul_le_mul_left (4*u^2*x) (show 100*n ≤ 101*(n-1) by omega)
    have he : row*(n*u)=n^2 := by rw [h]; ring
    linarith only [hle,hs,he]
  unfold row at h'
  nlinarith only [h',Nat.mul_le_mul_right x hu]

-- The witness finder need not be trusted. Both inequalities are tested.
private def lowerCube (t : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i =>
    let z := i + 2^k
    lowerCube t k (if z^3 ≤ t then z else i)

private def checked (y : ℕ) : Bool :=
  let t := row^2*y
  let i := lowerCube t 43 0
  decide (i^3 ≤ t ∧ 1000*t < (1000*(i+1)-1)*(i+1)^2)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private lemma verified : (List.range 1401).all checked = true := by decide +kernel

private lemma separation {x y : ℕ} (h : row^2*y < x^3) (hx : x ≤ 7600000000000) :
    1000*(row^2*y) + x^2 < 1000*x^3 := by
  have hy : y < 1401 := by
    have hl := h.trans_le (Nat.pow_le_pow_left hx 3)
    unfold row at hl
    omega
  have hc := List.all_eq_true.mp verified y (List.mem_range.mpr hy)
  unfold checked at hc
  obtain ⟨hi,hg⟩ := of_decide_eq_true hc
  have hix : lowerCube (row^2*y) 43 0 + 1 ≤ x := by
    apply Nat.lt_of_not_ge
    intro hx
    exact (hi.trans_lt h).not_ge (Nat.pow_le_pow_left hx 3)
  have hh := hg.trans_le (Nat.mul_le_mul
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 1000 hix) 1)
    (Nat.pow_le_pow_left hix 2))
  rw [Nat.sub_mul,one_mul] at hh
  have hp : 1000*x*x^2 = 1000*x^3 := by ring
  omega

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h u j tall he
  subst h
  obtain ⟨_,hu,_,hn,hj,hjc,ha,hb⟩ := tall
  let n := row*u
  let c := n-j
  change 10^23 < n at hn
  change 2*j ≤ n at hjc
  change u*(n-1) ∣ 3*j*c at ha
  change u*(n-1)*(n-2) ∣ j*(j-1)*(j-2) at hb
  have hc : 3 < c := by dsimp [c]; omega
  have hsum : n=j+c := by dsimp [c]; omega
  have hd : u ∣ n := dvd_mul_left _ _
  have hrow : n = row*u := rfl
  have hu' : 173473 ≤ u := by unfold row at hrow; omega
  obtain ⟨x,hx⟩ := offset hu hj hsum hd ha hb
  have hp : 0 < x := by
    by_contra! h
    rw [show x=0 by omega, mul_zero] at hx
    exact (show 0 < 9*j*c by positivity).ne hx
  obtain ⟨y,hy⟩ := gapFactor hu hj hc hsum hd hx ((dvd_mul_left _ _).trans hb)
  have hq := strictAM hsum (by omega) ((dvd_mul_left _ _).trans ha)
  have hg := strictGap hq hrow (by omega) hx hy hp
  have hs := size hq hrow (by omega) hu' hx
  have hl := Nat.mul_lt_mul_of_pos_right (separation hg hs) (show 0<u^2 by positivity)
  have hb' : y*(n-2)^2 ≤ y*(row^2*u^2) := by
    rw [← mul_pow,← hrow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hb'' := Nat.mul_le_mul_right (x^2) (show 9000 ≤ u^2 by nlinarith only [hu'])
  exfalso
  linarith only [hl,hb',hb'',hy]
