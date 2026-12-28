import OMAReductions.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1

-- Reduction oeis-a370394.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step oeis-a370394.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a370394
/-!
# Exact and unbounded first-descent times for A370394

The earlier finite branch has sharp first-descent bound 35. For every base point
the exact time persists on a full arithmetic progression, including inputs far beyond the finite range. On the other hand each of the four
residues modulo 81 contains progressions with arbitrarily long delays.

The earlier reduction by @lee-pedri follows the intercept and slope
of a progression. Here a certificate also controls the entire prefix
before the first drop. After 19 steps every class has odd intercept
and slope 781250. We exploit 3 ∣ 781251 to force arbitrarily many pairs
of steps of growth from this point.
The reduction removes the first 19 steps and any alternating growth
burst. Off the first burst, two fast decreases settle the question
unless the orbit has begun a second burst three steps later. Thus
there are two remaining problems, both on odd inputs prime to three.
The finite sibling was independently filed by @parton69 in PR 387125.
-/


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem paths :
    (∀ q : ℕ, q ≤ 300 → (q%81 = 16 ∨ q%81 = 52 ∨ q%81 = 67 ∨ q%81 = 73) →
      let p : ℕ × ℕ := if q = 148 then (35,14)
        else if q = 97 then (30,11)
        else if q = 52 ∨ q = 154 ∨ q = 295 then (28,10)
        else if q = 67 ∨ q = 73 ∨ q = 133 ∨ q = 214 then (25,8)
        else (23,7)
      ∀ t : ℕ, let n := 4374*(q + 3^p.2*t)+4275
               f^[p.1] n < n ∧ (∀ i < p.1, n ≤ f^[i] n) ∧ p.1 ≤ 35) ∧
    (∀ r : ℕ, r = 16 ∨ r = 52 ∨ r = 67 ∨ r = 73 →
      ∃ y : ℕ, y%2 = 1 ∧ (4374*r+4275) ≤ y ∧ y < 3*(4374*r+4275) ∧ ∀ t : ℕ,
        f^[19] (4374*(r+81*t)+4275) = 781250*t+y ∧
        ∀ i < 19, 4374*(r+81*t)+4275 ≤ f^[i] (4374*(r+81*t)+4275)) := by
  let seed (q : ℕ) := 4374*q+4275
  let advance (a b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
    if a ≤ p.1 ∧ b ≤ p.2 then
      if p.2%2 = 1 then (5*p.1,5*p.2+1)
      else if p.1%3 = 0 then (p.1/3,p.2/3) else (0,0)
    else (0,0)
  let cert (a b : ℕ) (test : ℕ → ℕ → Bool) (k u v : ℕ) :=
    let w := (advance a b)^[k] (u,v)
    decide (0 < w.1) && test w.1 w.2
  have recstep (a b : ℕ) (test : ℕ → ℕ → Bool) (k u v : ℕ) :
      cert a b test (k+1) u v =
      (decide (a ≤ u ∧ b ≤ v) &&
        if v % 2 = 1 then cert a b test k (5*u) (5*v+1)
        else decide (u % 3 = 0) && cert a b test k (u/3) (v/3)) := by
    have e : advance a b (0,0) = (0,0) := by
      simp [advance]
    have kill : (advance a b)^[k] (0,0) = (0,0) := Function.iterate_fixed e k
    unfold cert
    rw [Function.iterate_succ_apply]
    by_cases ok : a ≤ u ∧ b ≤ v
    · by_cases oddV : v%2 = 1
      · have j : advance a b (u,v) = (5*u,5*v+1) := by simp [advance,ok.1,ok.2,oddV]
        simp only [j,decide_eq_true ok, Bool.true_and, if_pos oddV]
      · by_cases goodU : u%3 = 0
        · have j : advance a b (u,v) = (u/3,v/3) := by simp [advance,ok.1,ok.2,oddV,goodU]
          simp only [j,decide_eq_true ok, Bool.true_and, if_neg oddV, decide_eq_true goodU]
        · have j : advance a b (u,v) = (0,0) := by simp [advance,ok.1,ok.2,oddV,goodU]
          simp [j,kill,oddV,goodU]
    · have j : advance a b (u,v) = (0,0) := by simp [advance,ok]
      simp [j,kill,ok]
  have cert_ok {a b k u v : ℕ} {test : ℕ → ℕ → Bool}
      (hc : cert a b test k u v = true) :
      ∃ x y : ℕ, test x y = true ∧ ∀ t : ℕ,
      f^[k] (2*u*t+v) = 2*x*t+y ∧
      ∀ i < k, 2*a*t+b ≤ f^[i] (2*u*t+v) := by
    induction k generalizing u v with
    | zero => exact ⟨u,v,by simp only [cert, Function.iterate_zero_apply, Bool.and_eq_true] at hc; exact hc.2,fun _ => ⟨rfl,fun i hi => by omega⟩⟩
    | succ k ih =>
      rw [recstep, Bool.and_eq_true, decide_eq_true_eq] at hc
      have par (t : ℕ) : (2*u*t+v)%2 = v%2 := by rw [Nat.mul_assoc]; omega
      obtain ⟨u',v',hc',hs⟩ : ∃ u' v', cert a b test k u' v' = true ∧
          ∀ t : ℕ, f (2*u*t+v) = 2*u'*t+v' := by
        by_cases h : v%2 = 1
        · rw [if_pos h] at hc
          refine ⟨_, _, hc.2, ?_⟩
          intro t
          rw [f, par, if_pos h]
          ring
        · rw [if_neg h, Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨_, _, hc.2.2, ?_⟩
          intro t
          rw [f, par, if_neg h]
          have e : 2*u*t+v = v + 3*(2*(u/3)*t) := by
            have hu : u = 3*(u/3) := by omega
            calc
              _ = 2*(3*(u/3))*t+v := by rw [← hu]
              _ = _ := by ring
          rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_comm]
      obtain ⟨x,y,hxy,h⟩ := ih hc'
      refine ⟨x,y,hxy,fun t => ⟨?_,?_⟩⟩
      · rw [Function.iterate_succ_apply, hs]
        exact (h t).1
      · rintro (_|i) hi
        · exact Nat.add_le_add (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hc.1.1)) hc.1.2
        · rw [Function.iterate_succ_apply, hs]
          exact (h t).2 i (by omega)


  constructor
  · intro q hq hs
    let profile (q : ℕ) : ℕ × ℕ :=
      if q = 148 then (35,14)
      else if q = 97 then (30,11)
      else if q = 52 ∨ q = 154 ∨ q = 295 then (28,10)
      else if q = 67 ∨ q = 73 ∨ q = 133 ∨ q = 214 then (25,8)
      else (23,7)

    let startSlope (q : ℕ) := 2187*3^(profile q).2

    let check (q : ℕ) : Bool :=
      let a := startSlope q
      let b := seed q
      cert a b (fun u v => decide (u ≤ a ∧ v < b)) (profile q).1 a b


    have good : check q = true ∧ (profile q).1 ≤ 35 := by
      have c : ∀ j : Fin 301, (j.val%81 = 16 ∨ j.val%81 = 52 ∨
          j.val%81 = 67 ∨ j.val%81 = 73) →
          check j.val = true ∧ (profile j.val).1 ≤ 35 := by decide +kernel
      exact c ⟨q,by omega⟩ hs
    intro p t n
    change f^[(profile q).1] (seed (q+3^(profile q).2*t)) < seed (q+3^(profile q).2*t) ∧
      (∀ i < (profile q).1, seed (q+3^(profile q).2*t) ≤ f^[i] (seed (q+3^(profile q).2*t))) ∧
      (profile q).1 ≤ 35
    obtain ⟨hc,ht⟩ := good
    unfold check at hc
    obtain ⟨x,y,hxy,h⟩ := cert_ok (a:=startSlope q) (b:=seed q)
      (test:=fun u v => decide (u ≤ startSlope q ∧ v < seed q))
      (k:=(profile q).1) (u:=startSlope q) (v:=seed q) hc
    simp only [decide_eq_true_eq] at hxy
    have he : seed (q + 3^(profile q).2*t) = 2*startSlope q*t + seed q := by
      unfold seed startSlope
      ring
    rw [he]
    refine ⟨?_, (h t).2, ht⟩
    rw [(h t).1]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t
      (Nat.mul_le_mul_left 2 hxy.1)) hxy.2


  · intro r hr
    have c : cert 177147 (seed r)
        (fun x y => decide (x = 390625 ∧ y%2 = 1 ∧ seed r ≤ y ∧ y < 3*seed r))
        19 177147 (seed r) = true := by
      rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨x,y,hxy,h⟩ := cert_ok (a:=177147) (b:=seed r)
      (test:=fun x y => decide (x = 390625 ∧ y%2 = 1 ∧ seed r ≤ y ∧ y < 3*seed r))
      (k:=19) (u:=177147) (v:=seed r) c
    simp only [decide_eq_true_eq] at hxy
    obtain ⟨rfl,ho,hy,hlt⟩ := hxy
    refine ⟨y,ho,hy,hlt,fun t => ?_⟩
    rw [show 4374*(r+81*t)+4275 = 2*177147*t+seed r by unfold seed; ring]
    exact h t


theorem sharp (t : ℕ) :
    let n := 4374*(148+3^14*t)+4275
    f^[35] n < n ∧ ∀ i < 35, n ≤ f^[i] n := by
  have h := paths.1 148 (by decide) (by decide) t
  exact ⟨h.1,h.2.1⟩
/-- Dividing out a factor of three from an odd seed costs two steps
and replaces it by a factor of five. -/
private lemma growth {n : ℕ} (ho : n%2 = 1) (d : ℕ) (hd : 3^d ∣ n) :
    ∀ i ≤ 2*d, n ≤ f^[i] n := by
  induction d generalizing n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact le_rfl
  | succ d ih =>
    obtain ⟨z,hz⟩ := hd
    let w := 3^d*z
    have hn : n = 3*w := by rw [hz, pow_succ]; unfold w; ring
    have e : f (f n) = 5*w := by
      have he : (5*n+1)%2 ≠ 1 := by omega
      have hf : f n = 5*n+1 := if_pos ho
      rw [hf, f, if_neg he]
      omega
    have hw : 3^d ∣ 5*w := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rintro (_|(_|i)) hi
    · exact le_rfl
    · change n ≤ f n
      rw [f, if_pos ho]
      omega
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      exact le_trans (by omega : n ≤ 5*w) (ih (by omega) hw i (by omega))

private lemma steer (y d : ℕ) : ∃ t : ℕ, 3^d ∣ 781250*t+y := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+(781250*t+y), ?_⟩
    have e : 781250*(t+(781250*t+y))+y = (781250*t+y)*3*260417 := by ring
    rw [e, pow_succ]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right ht 3) _

/-- Within each exceptional class, there are complete arithmetic
progressions with no drop through any prescribed number of steps. -/
theorem long_delay {r : ℕ} (hr : r = 16 ∨ r = 52 ∨ r = 67 ∨ r = 73) (d : ℕ) :
    ∃ t : ℕ, ∀ s : ℕ,
      let n := (4374*(r+81*(t+3^d*s))+4275)
      ∀ i ≤ 19+2*d, n ≤ f^[i] n := by
  obtain ⟨y,ho,hy,_,h⟩ := paths.2 r hr
  obtain ⟨t,ht⟩ := steer y d
  refine ⟨t,?_⟩
  intro s
  let u := t+3^d*s
  change ∀ i ≤ 19+2*d, (4374*(r+81*u)+4275) ≤ f^[i] ((4374*(r+81*u)+4275))
  have hd : 3^d ∣ 781250*u+y := by
    rw [show 781250*u+y = (781250*t+y)+3^d*(781250*s) by unfold u; ring]
    exact Nat.dvd_add ht (dvd_mul_right _ _)
  intro i hi
  by_cases hlt : i < 19
  · exact (h u).2 i hlt
  rw [show i = i-19+19 by omega, Function.iterate_add_apply, (h u).1]
  apply le_trans _ (growth (n:=781250*u+y) (by omega) d hd (i-19) (by omega))
  omega

/-- To continue alternating odd and even for d pairs starting at
an odd number, exactly d factors of three are needed in the sense
of divisibility. The statement allows additional factors. -/
private theorem alternating (d n : ℕ) (ho : n%2 = 1) :
    (∀ j ≤ d, f^[2*j] n % 2 = 1) ↔ 3^d ∣ n := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.le_zero, forall_eq, Nat.mul_zero, Function.iterate_zero_apply,
      ho, pow_zero, one_dvd]
  | succ d ih =>
    have h2 : f (f n) = (5*n+1)/3 := by
      have hf : f n = 5*n+1 := if_pos ho
      rw [hf, f, if_neg (by omega : (5*n+1)%2 ≠ 1)]
    have pair (i : ℕ) : f^[2*(i+1)] n = f^[2*i] ((5*n+1)/3) := by
      rw [Nat.mul_add, Nat.mul_one, Function.iterate_add_apply, ← h2]
      rfl
    have hc : Nat.Coprime (3^d) 5 := (show Nat.Coprime 3 5 by decide).pow_left d
    constructor
    · intro h
      have h' (j : ℕ) (hj : j ≤ d) : f^[2*j] ((5*n+1)/3) % 2 = 1 := by
        rw [← pair]; exact h _ (by omega)
      have hh : ((5*n+1)/3)%2 = 1 := h' 0 (by omega)
      have he : n = 3*(n/3) := by omega
      have hd := (ih _ hh).mp h'
      rw [show (5*n+1)/3 = 5*(n/3) by omega] at hd
      rw [pow_succ', he]
      exact Nat.mul_dvd_mul_left 3 (hc.dvd_of_dvd_mul_left hd)
    · intro h
      rw [pow_succ'] at h
      obtain ⟨u,hu⟩ := h
      have he : n = 3*(3^d*u) := by rw [hu, Nat.mul_assoc]
      have hh : ((5*n+1)/3)%2 = 1 := by omega
      have hd : 3^d ∣ (5*n+1)/3 :=
        ⟨5*u, by rw [show 3^d*(5*u) = 5*(3^d*u) by ring]; omega⟩
      rintro (_|j) hj
      · exact ho
      rw [pair]
      exact (ih _ hh).mpr hd _ (by omega)

/-- Among the indices t giving q = r+81t, exactly one class modulo
3^d has odd iterates at times 19,21,...,19+2d. -/
theorem unique_class {r : ℕ} (hr : r = 16 ∨ r = 52 ∨ r = 67 ∨ r = 73) (d : ℕ) :
    ∃ a < 3^d, ∀ t : ℕ,
      (∀ j ≤ d, f^[19+2*j] ((4374*(r+81*t)+4275)) % 2 = 1) ↔ t%3^d = a := by
  obtain ⟨y,ho,_,_,h⟩ := paths.2 r hr
  obtain ⟨u,hu⟩ := steer y d
  have he : 781250*u+y ≡ 0 [MOD 3^d] := Nat.modEq_zero_iff_dvd.mpr hu
  refine ⟨u%3^d, Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  intro t
  have step (i : ℕ) : f^[19+2*i] ((4374*(r+81*t)+4275)) = f^[2*i] (781250*t+y) := by
    rw [Nat.add_comm 19, Function.iterate_add_apply, (h t).1]
  simp only [step]
  rw [alternating d _ (by omega), ← Nat.modEq_zero_iff_dvd]
  change _ ↔ t ≡ u [MOD 3^d]
  have hp : Nat.Coprime (3^d) 781250 := (show Nat.Coprime 3 781250 by decide).pow_left d
  constructor
  · intro e
    exact Nat.ModEq.cancel_left_of_coprime hp (Nat.ModEq.add_right_cancel' y (e.trans he.symm))
  · intro e
    exact ((e.mul_left 781250).add_right y).trans he

private theorem factor3 (n : ℕ) (hn : n%2 = 1) :
    ∃ d u : ℕ, n = 3^d*u ∧ u%2 = 1 ∧ ¬3 ∣ u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : 3 ∣ n
    · obtain ⟨d,u,hd,hu,h3⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨d+1,u,?_,hu,h3⟩
      rw [pow_succ', Nat.mul_assoc, ← hd]
      omega
    · exact ⟨0,n,by simp,hn,e⟩

private theorem compress (d u : ℕ) (hu : u%2 = 1) :
    f^[2*d] (3^d*u) = 5^d*u := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    have ho : (3^d*u)%2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, show 3%2 = 1 by decide, one_pow, hu]
      decide
    have e : f (f (3^(d+1)*u)) = 3^d*(5*u) := by
      rw [pow_succ', Nat.mul_assoc, show 3^d*(5*u) = 5*(3^d*u) by ring]
      unfold f
      split_ifs <;> omega
    rw [Nat.mul_add, Nat.mul_one, Function.iterate_add_apply,
      show f^[2] (3^(d+1)*u) = 3^d*(5*u) from e, ih _ (by omega), pow_succ, Nat.mul_assoc]

private theorem fast {n : ℕ} (h : n%2 = 1) (hc : ¬3 ∣ n) :
    f^[3] n = (5*n+1)/9 := by
  change f (f (f n)) = _
  unfold f
  split_ifs <;> omega

private theorem escape {n a : ℕ} (ho : n%2 = 1) (hd : 3 ∣ n)
    (h : ∀ d u : ℕ, 0 < d → u%2 = 1 → ¬3 ∣ u → n = 3^d*u →
      ∃ k : ℕ, f^[k] (5^d*u) < a) : ∃ k : ℕ, f^[k] n < a := by
  obtain ⟨d,u,he,hu,h3⟩ := factor3 n ho
  have hp : 0 < d := by
    by_contra! hh
    rw [show d = 0 by omega, pow_zero, one_mul] at he
    exact h3 (he ▸ hd)
  obtain ⟨k,hk⟩ := h d u hp hu h3 he
  exact ⟨k+2*d, by rw [Function.iterate_add_apply, he, compress d u hu]; exact hk⟩

/-- The first alternating growth phase begins immediately after step 19. -/
def H1 : Prop :=
  ∀ q : ℕ, 300 < q → (q%81 = 16 ∨ q%81 = 52 ∨ q%81 = 67 ∨ q%81 = 73) →
    ∀ d u : ℕ, 0 < d → u%2 = 1 → ¬3 ∣ u →
    f^[19] (4374*q+4275) = 3^d*u →
    ∃ k : ℕ, f^[k] (5^d*u) < 4374*q+4275

/-- A fast three-step decrease is followed by an alternating phase. -/
def H2 : Prop :=
  ∀ q : ℕ, 300 < q → (q%81 = 16 ∨ q%81 = 52 ∨ q%81 = 67 ∨ q%81 = 73) →
    ¬3 ∣ f^[19] (4374*q+4275) →
    ∀ d u : ℕ, 0 < d → u%2 = 1 → ¬3 ∣ u →
    (5*f^[19] (4374*q+4275)+1)/9 = 3^d*u →
    ∃ k : ℕ, f^[k] (5^d*u) < 4374*q+4275

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 q hq hr
  let n := 4374*q+4275
  let y := f^[19] n
  have e : y%2 = 1 ∧ y < 3*n := by
    obtain ⟨w,ho,_,hw,h⟩ := paths.2 (q%81) hr
    have hy : y = 781250*(q/81)+w := by
      unfold y n
      exact (by simpa only [Nat.mod_add_div] using (h (q/81)).1)
    unfold n
    omega
  have hy : ∃ k : ℕ, f^[k] y < n := by
    by_cases h : 3 ∣ y
    · exact escape e.1 h (h1 q hq hr)
    let z := (5*y+1)/9
    have hz : f^[3] y = z := fast e.1 h
    have hz' : ∃ k : ℕ, f^[k] z < n := by
      by_cases he : z%2 = 1
      · by_cases hc : 3 ∣ z
        · exact escape he hc (h2 q hq hr h)
        · refine ⟨3,?_⟩
          rw [fast he hc]
          unfold z
          omega
      · refine ⟨1,?_⟩
        change f z < n
        rw [f, if_neg he]
        unfold z
        omega
    obtain ⟨k,hk⟩ := hz'
    exact ⟨k+3, by rw [Function.iterate_add_apply, hz]; exact hk⟩
  obtain ⟨k,hk⟩ := hy
  exact ⟨k+19, by rw [Function.iterate_add_apply]; exact hk⟩

end OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H2_R1_H2_R1
