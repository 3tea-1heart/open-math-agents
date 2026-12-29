import OMAReductions.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1

/-!
-- Credit: @qtyan0721 with OpenAI Codex (GPT-6).
The owner chose OEIS A085807. Codex developed and formalized the proof.

Eliminate both unknown diagonal scalings from the small-order cubic step.
H1 asks for integer approximations. H2 through H4 have only algebraic tests
on auxiliary vectors, edge contacts and a quadratic form. They use neither
scaling equations nor logarithms. The split reflects different finite
certificate sizes. At order 20 the conclusion before weakening has factor
12/8 instead of 14/8. The bound on the normalized displacement is not needed.
-/
namespace OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
open Finset Real OMA.S_oeis_a085807

def H1 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 7 ≤ n → n ≤ 10 → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d-d)+(d-f d))^2
    0 < S → 3*(n-1)*(n-2)*S < 5*n*(n^2+S) →
    let W (p : Fin n → ℕ) (g : ℕ → ℕ) (i j : Fin n) :=
      p i*p j*g ((i.val:ℤ)-j.val).natAbs
    let good (p : Fin n → ℕ) (g : ℕ → ℕ) :=
      (∀ i, 2^27 ≤ p i) ∧
      (∀ i, (2^23-1)*n*2^37 ≤ ∑ j, W p g i j ∧ ∑ j, W p g i j ≤ (2^23+1)*n*2^37)
    let score (p : Fin n → ℕ) (g : ℕ → ℕ) (s : ℕ) :=
      ∑ i, ∑ j, ((s:ℤ)*W p g i j-2^75)^3
    ∃ p q : Fin n → ℕ, good p id ∧ good q f ∧
      8*(score p id 32769-score q f 32767) ≤ ((n-8:ℕ):ℤ)*2^225*S

def H2 : Prop :=
  ∀ (n : ℕ), 11 ≤ n → n ≤ 13 → ∀ (f : ℕ → ℕ), f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2
    0 < S → 3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    let E := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
    let W (u : Fin n → ℝ) (g : ℕ → ℕ) (e : Fin n × Fin n) :=
      u e.1*u e.2*g ((e.1.val:ℤ)-e.2.val).natAbs
    let B (u : Fin n → ℝ) (e : Fin n × Fin n) := u e.1+u e.2
    ∃ (m a p : Fin n → ℝ) (t : Fin n × Fin n → ℝ) (L H : ℝ),
      (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1/64 ≤ W m id (i,j)) ∧
      (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, W m id (i,j) ∧
        ∑ j, W m id (i,j) ≤ (n:ℝ)*(1+1/8388608)) ∧
      (∀ i, 0 < a i) ∧ (∀ i, a i.rev = a i) ∧ 2 ≤ L ∧ 0 ≤ H ∧
      (∀ e ∈ E, 0 < t e ∧
        2*t e*(t e+2*W a f e)*(B p e-3*(t e-1)^2) ≤
          L*(t e-W a f e)*(5*t e+W a f e)) ∧
      (∀ z : Fin n → ℝ, (∀ i, z i.rev = z i) →
        ∃ A : ℝ, 0 ≤ A ∧ (∀ e ∈ E, -(21/25*A) ≤ H*B z e) ∧
          2*n*(∑ i, z i)-(∑ e ∈ E, W a f e*B z e) ≤ 2*H*A ∧
          2*A^2 ≤ ∑ e ∈ E, W a f e*(B z e)^2) ∧
      (∑ e ∈ E, (((1+1/32768)*W m id e-1)^3+(t e-1)^2*(2*t e+1)-L*(W a f e-t e))) -
        2*n*(∑ i, p i)+L*(391/250*H^2) ≤ ((n-8:ℕ):ℝ)/8*S

def H3 : Prop :=
  ∀ (n : ℕ), 14 ≤ n → n ≤ 17 → ∀ (f : ℕ → ℕ), f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2
    0 < S → 3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    let E := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
    let W (u : Fin n → ℝ) (g : ℕ → ℕ) (e : Fin n × Fin n) :=
      u e.1*u e.2*g ((e.1.val:ℤ)-e.2.val).natAbs
    let B (u : Fin n → ℝ) (e : Fin n × Fin n) := u e.1+u e.2
    ∃ (m a p : Fin n → ℝ) (t : Fin n × Fin n → ℝ) (L H : ℝ),
      (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1/64 ≤ W m id (i,j)) ∧
      (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, W m id (i,j) ∧
        ∑ j, W m id (i,j) ≤ (n:ℝ)*(1+1/8388608)) ∧
      (∀ i, 0 < a i) ∧ (∀ i, a i.rev = a i) ∧ 2 ≤ L ∧ 0 ≤ H ∧
      (∀ e ∈ E, 0 < t e ∧
        2*t e*(t e+2*W a f e)*(B p e-3*(t e-1)^2) ≤
          L*(t e-W a f e)*(5*t e+W a f e)) ∧
      (∀ z : Fin n → ℝ, (∀ i, z i.rev = z i) →
        ∃ A : ℝ, 0 ≤ A ∧ (∀ e ∈ E, -(21/25*A) ≤ H*B z e) ∧
          2*n*(∑ i, z i)-(∑ e ∈ E, W a f e*B z e) ≤ 2*H*A ∧
          2*A^2 ≤ ∑ e ∈ E, W a f e*(B z e)^2) ∧
      (∑ e ∈ E, (((1+1/32768)*W m id e-1)^3+(t e-1)^2*(2*t e+1)-L*(W a f e-t e))) -
        2*n*(∑ i, p i)+L*(391/250*H^2) ≤ ((n-8:ℕ):ℝ)/8*S

def H4 : Prop :=
  ∀ (n : ℕ), 18 ≤ n → n ≤ 20 → ∀ (f : ℕ → ℕ), f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    let S := ∑ d ∈ Ico 1 n, ((f d:ℝ)-d)^2
    0 < S → 3*((n:ℝ)-1)*(n-2:ℝ)*S < 5*n*((n:ℝ)^2+S) →
    let E := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
    let W (u : Fin n → ℝ) (g : ℕ → ℕ) (e : Fin n × Fin n) :=
      u e.1*u e.2*g ((e.1.val:ℤ)-e.2.val).natAbs
    let B (u : Fin n → ℝ) (e : Fin n × Fin n) := u e.1+u e.2
    ∃ (m a p : Fin n → ℝ) (t : Fin n × Fin n → ℝ) (L H : ℝ),
      (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1/64 ≤ W m id (i,j)) ∧
      (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, W m id (i,j) ∧
        ∑ j, W m id (i,j) ≤ (n:ℝ)*(1+1/8388608)) ∧
      (∀ i, 0 < a i) ∧ (∀ i, a i.rev = a i) ∧ 2 ≤ L ∧ 0 ≤ H ∧
      (∀ e ∈ E, 0 < t e ∧
        2*t e*(t e+2*W a f e)*(B p e-3*(t e-1)^2) ≤
          L*(t e-W a f e)*(5*t e+W a f e)) ∧
      (∀ z : Fin n → ℝ, (∀ i, z i.rev = z i) →
        ∃ A : ℝ, 0 ≤ A ∧ (∀ e ∈ E, -(21/25*A) ≤ H*B z e) ∧
          2*n*(∑ i, z i)-(∑ e ∈ E, W a f e*B z e) ≤ 2*H*A ∧
          2*A^2 ≤ ∑ e ∈ E, W a f e*(B z e)^2) ∧
      (∑ e ∈ E, (((1+1/32768)*W m id e-1)^3+(t e-1)^2*(2*t e+1)-L*(W a f e-t e))) -
        2*n*(∑ i, p i)+L*(391/250*H^2) ≤ ((n-8:ℕ):ℝ)/8*S

set_option maxHeartbeats 2000000 in
lemma ratio (l u : ℝ) (lp : 0 < l) (lu : l ≤ u)
    (pl : 1 ≤ l*u*(1+1/8388608)) (pu : l*u*(1-1/8388608) ≤ 1)
    (gap : 1/l-1/u ≤ (1+1/8388608)*u-(1-1/8388608)*l-(u-l)/100) :
    1-1/32768 ≤ l^2 ∧ u^2 ≤ 1+1/32768 := by
  have up : 0 < u := lp.trans_le lu
  have a : (1-1/8388608)*(u-l) ≤ 1/l-1/u := by
    apply le_of_mul_le_mul_left _ (mul_pos lp up)
    have h : l*u*(1/l-1/u) = u-l := by field_simp
    rw [h]
    linarith only [mul_le_mul_of_nonneg_right pu (sub_nonneg.mpr lu)]
  have b : (1-1/40000)*u ≤ l := by linarith only [up,gap,a]
  constructor
  · linarith only [pl,lp,mul_le_mul_of_nonneg_left b lp.le]
  · linarith only [pu,mul_le_mul_of_nonneg_right b up.le]

set_option maxHeartbeats 3000000 in
lemma enclose {n : ℕ} (hn : 7 ≤ n) (A : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i) (ha : ∀ i j, 0 ≤ A i j)
    (hb : ∀ i j, i ≠ j → 1/64 ≤ A i j)
    (approx : ∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, A i j ∧ ∑ j, A i j ≤ (n:ℝ)*(1+1/8388608))
    (exactRow : ∀ i, z i*(∑ j, A i j*z j) = n) (i j : Fin n) :
    1-1/32768 ≤ z i*z j ∧ z i*z j ≤ 1+1/32768 := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨a,_,ma⟩ := exists_max_image univ z ne
  obtain ⟨b,_,mi⟩ := exists_min_image univ z ne
  have lo (k) := mi k (mem_univ _)
  have hi (k) := ma k (mem_univ _)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let E := fun k => (if k=a ∨ k=b then (0:ℝ) else 1/64)
  have ep (k) : 0 ≤ E k := by unfold E;split <;> norm_num
  have ec (k) : E k ≤ A a k ∧ E k ≤ A b k := by
    unfold E
    split
    · exact ⟨ha _ _,ha _ _⟩
    next h => exact ⟨hb _ _ (fun e => h (.inl e.symm)),hb _ _ (fun e => h (.inr e.symm))⟩
  have total : (n:ℝ)/100 ≤ ∑ k, E k := by
    have e : ∀ k, 1/64-(if k=a then 1/64 else 0)-(if k=b then 1/64 else 0) ≤ E k :=
      fun k => by unfold E;split_ifs <;> norm_num; tauto
    have u := sum_le_sum (s:=univ) fun k _ => e k
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      sum_ite_eq',mem_univ,if_true] at u
    linarith only [u,(show (7:ℝ) ≤ n by exact_mod_cast hn)]
  have one : z b*((n:ℝ)*(1-1/8388608)) + ∑ k, E k*(z k-z b) ≤ (n:ℝ)/z a := by
    have l := sum_le_sum (s:=univ) fun k _ => mul_le_mul_of_nonneg_right
      (ec k).1 (sub_nonneg.mpr (lo k))
    have eq : (n:ℝ)/z a = ∑ j, A a j*z j := (div_eq_iff (hz _).ne').mpr (by rw [mul_comm,exactRow])
    rw [eq]
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at l ⊢
    linarith only [l,mul_le_mul_of_nonneg_left (approx a).1 (hz b).le]
  have two : (n:ℝ)/z b + ∑ k, E k*(z a-z k) ≤ z a*((n:ℝ)*(1+1/8388608)) := by
    have l := sum_le_sum (s:=univ) fun k _ => mul_le_mul_of_nonneg_right
      (ec k).2 (sub_nonneg.mpr (hi k))
    have eq : (n:ℝ)/z b = ∑ j, A b j*z j := (div_eq_iff (hz _).ne').mpr (by rw [mul_comm,exactRow])
    rw [eq]
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at l ⊢
    linarith only [l,mul_le_mul_of_nonneg_left (approx b).2 (hz a).le]
  have m : 1 ≤ z b*z a*(1+1/8388608) := by
    have l := sum_nonneg (s:=univ) fun k _ => mul_nonneg (ep k) (sub_nonneg.mpr (hi k))
    have t := (div_le_iff₀ (hz b)).mp ((le_add_of_nonneg_right l).trans two)
    apply le_of_mul_le_mul_left _ np
    linarith only [t]
  have u : z b*z a*(1-1/8388608) ≤ 1 := by
    have l := sum_nonneg (s:=univ) fun k _ => mul_nonneg (ep k) (sub_nonneg.mpr (lo k))
    have t := (le_div_iff₀ (hz a)).mp ((le_add_of_nonneg_right l).trans one)
    apply le_of_mul_le_mul_left _ np
    linarith only [t]
  have gap : 1/z b - 1/z a ≤ (1+1/8388608)*z a - (1-1/8388608)*z b - (z a-z b)/100 := by
    apply le_of_mul_le_mul_left _ np
    simp only [mul_sub,sum_sub_distrib,←sum_mul,mul_one_div] at one two ⊢
    linarith only [one,two,mul_le_mul_of_nonneg_right total (sub_nonneg.mpr (lo a))]
  obtain ⟨l,h⟩ := ratio _ _ (hz b) (lo a) m u gap
  rw [sq] at l h
  exact ⟨l.trans (mul_le_mul (lo i) (lo j) (hz b).le (hz i).le),
    (mul_le_mul (hi i) (hi j) (hz j).le (hz a).le).trans h⟩

/- A simultaneous lower support for the cubic and an upper budget for the
relative entropy. The logarithms disappear from all certificate tests. -/
set_option maxHeartbeats 20500000 in
set_option maxRecDepth 8192 in
lemma dual {ι : Type*} (s : Finset ι) (v w t U P z : ι → ℝ) (L H A : ℝ)
    (hL : 2 ≤ L) (hH : 0 ≤ H) (_hA : 0 ≤ A)
    (hv : ∀ i ∈ s, 0 < v i) (hw : ∀ i ∈ s, 0 < w i)
    (hz : ∀ i ∈ s, z i = log (v i / w i))
    (hc : ∀ i ∈ s, -(21/25*A) ≤ H*z i)
    (hl : ∑ i ∈ s, (v i-w i)*z i ≤ 2*H*A)
    (hq : 2*A^2 ≤ ∑ i ∈ s, w i*(z i)^2)
    (hp : ∀ i ∈ s, 0 < t i ∧
      2*t i*(t i+2*w i)*(P i-3*(t i-1)^2) ≤ L*(t i-w i)*(5*t i+w i)) :
    (∑ i ∈ s, (U i-1)^3)-(∑ i ∈ s, (v i-1)^3) ≤
      (∑ i ∈ s, ((U i-1)^3+(t i-1)^2*(2*t i+1)-L*(w i-t i))) -
        (∑ i ∈ s, v i*P i)+L*(391/250*H^2) := by
  let d (x : ℝ) : ℝ := x * log x - x + 1

  have pos {x : ℝ} (h : 0 < x) : 0 ≤ d x := by
    have y := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at y
    have z := mul_le_mul_of_nonneg_left y h.le
    rw [mul_sub,mul_inv_cancel₀ h.ne'] at z
    unfold d
    linarith only [z]

  have upper {x : ℝ} (h : 0 < x) : d x ≤ (x-1)^2 := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le]

  have split {q : ℝ} (_hq : 0 < q) : d (q^2) = 2*q*d q + (q-1)^2 := by
    unfold d
    rw [Real.log_pow]
    push_cast
    ring

  let Lower (c : ℝ) := ∀ x : ℝ, 0 < x → c*(x-1)^2 ≤ (x+2)*d x

  have raise {a b : ℝ} (ha : Lower a)
      (h : ∀ q : ℝ, 0 < q → b*(q+2)*(q+1)^2 ≤ (q+2+2*q*a)*(q^2+2)) : Lower b := by
    intro x hx
    let q := √x
    have hq : 0 < q := Real.sqrt_pos.mpr hx
    have eq : q^2 = x := Real.sq_sqrt hx.le
    rw [←eq,split hq]
    apply le_of_mul_le_mul_left _ (show 0 < q+2 by positivity)
    have t := mul_le_mul_of_nonneg_right (h q hq) (sq_nonneg (q-1))
    have u := mul_le_mul_of_nonneg_left (ha q hq) (show 0 ≤ 2*q*(q^2+2) by positivity)
    linarith only [t,u]

  have lower : Lower (9/8) := by
    have h0 : Lower 0 := by
      intro x hx
      rw [zero_mul]
      exact mul_nonneg (by positivity) (pos hx)
    have h1 : Lower (2/3) := by
      apply raise h0
      intro q hq
      linarith only [sq_nonneg (q-2),mul_nonneg hq.le (sq_nonneg (q-2))]
    have h2 : Lower 1 := by
      apply raise h1
      intro q hq
      linarith only [sq_nonneg (q-1-1/4),mul_nonneg hq.le (sq_nonneg (q-1))]
    apply raise h2
    intro q hq
    linarith only [sq_nonneg (q-1+2/5),mul_nonneg hq.le (sq_nonneg (q-1))]

  let Cap (z c : ℝ) := ∀ x : ℝ, 0 < x → z ≤ x → d x ≤ c*(x-1)^2
  have start : Cap 0 1 := by
    intro x hx _
    simpa only [one_mul] using upper hx

  have shrink {z y c b : ℝ} (h : Cap y c) (hy : 0 ≤ y) (hzy : y^2 ≤ z)
      (hc : c ≤ 1) (bound : 1+2*c*y ≤ b*(1+y)^2) : Cap z b := by
    intro x hx hz
    let q := √x
    have hq : 0 < q := Real.sqrt_pos.mpr hx
    have e : q^2 = x := Real.sq_sqrt hx.le
    have yq : y ≤ q := by
      by_contra! h'
      linarith only [hzy,hz,e,mul_pos (sub_pos.mpr h') (add_pos_of_pos_of_nonneg hq hy)]
    have step : 1+2*c*q ≤ b*(1+q)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < (1+y)^2 by positivity)
      have A := mul_le_mul_of_nonneg_right bound (sq_nonneg (1+q))
      have B := mul_nonneg (sub_nonneg.mpr yq)
        (show 0 ≤ 2*(1-c)+q+y+2*c*q*y by
          by_cases c0 : 0 ≤ c
          · exact add_nonneg (add_nonneg (add_nonneg (by linarith) hq.le) hy) (by positivity)
          · exfalso
            have t := h (q+2) (by positivity) (by linarith only [yq])
            have u := pos (show 0 < q+2 by positivity)
            linarith only [t,u,mul_neg_of_neg_of_pos (lt_of_not_ge c0)
              (sq_pos_of_pos (show 0 < q+2-1 by linarith))])
      linarith only [A,B]
    rw [←e,split hq]
    linarith only [mul_le_mul_of_nonneg_left (h q hq yq) hq.le,
      mul_le_mul_of_nonneg_right step (sq_nonneg (q-1))]
  have halve (F : ℝ → ℝ) (upperF : ∀ x : ℝ, 0 < x → F x ≤ x-1)
      (stepF : ∀ x : ℝ, 0 < x → F (x^2) ≤ 2*F x) (x : ℝ) (hx : 0 < x) :
      F x ≤ log x := by
    let V (q : ℝ) := q+q⁻¹-2
    have expan (q : ℝ) (hq : 0 < q) : 4*V q ≤ V (q^2) := by
      have a : V (q^2)-4*V q = (q-1)^4/q^2 := by
        unfold V
        field_simp
        ring
      exact sub_nonneg.mp (a.symm ▸ (show 0 ≤ (q-1)^4/q^2 by positivity))
    have iter (k : ℕ) : ∀ q : ℝ, 0 < q → 2^k*(F q-log q) ≤ V q := by
      induction k with
      | zero =>
        intro q hq
        have l := log_le_sub_one_of_pos (inv_pos.mpr hq)
        rw [log_inv] at l
        rw [pow_zero,one_mul]
        unfold V
        linarith only [l,upperF q hq]
      | succ k ih =>
        intro q hq
        have u := sqrt_pos.mpr hq
        have s := mul_le_mul_of_nonneg_left (stepF _ u) (show 0 ≤ (2:ℝ)^k by positivity)
        rw [pow_succ,←Real.sq_sqrt hq.le,log_pow,Nat.cast_ofNat]
        linarith only [s,ih _ u,expan _ u]
    by_contra h
    have z := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (V x/(F x-log x)) (by norm_num : (1:ℝ) < 2)
    exact (not_lt_of_ge (iter k x hx)) ((div_lt_iff₀ z).mp hk)

  let rat2 (x : ℝ) := (x-1)*(5*x+1)/(2*x*(x+2))

  have rat2log (x : ℝ) (hx : 0 < x) : rat2 x ≤ log x := by
    apply halve rat2 _ _ x hx
    · intro t ht
      unfold rat2
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ 2*t+1 by positivity)]
    intro t ht
    unfold rat2
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ 2*t*(t-1)^4*(5*t+2) by positivity]
  have crossLog {v w a : ℝ} (hv : 0 < v) (hw : 0 < w)
      (h : 2*v*(v+2*w)*a ≤ (v-w)*(5*v+w)) : a ≤ log (v/w) := by
    apply le_trans _ (rat2log _ (div_pos hv hw))
    unfold rat2
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    linarith only [h]
  let kl (v w : ℝ) := v * log (v/w) - v + w
  have norm {v w : ℝ} (hw : 0 < w) : kl v w = w * d (v/w) := by
    unfold kl d
    field_simp
  have nonneg {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : 0 ≤ kl v w := by
    rw [norm hw]
    exact mul_nonneg hw.le (pos (div_pos hv hw))

  have loss {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
      (9/8)*(v-r)^2 ≤ (v+2*r)*kl v r := by
    have h := lower (v/r) (div_pos hv hr)
    rw [norm hr]
    calc
      _ = 9/8 * (v/r-1)^2*r^2 := by field_simp
      _ ≤ (v/r+2)*d (v/r)*r^2 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
      _ = _ := by field_simp

  have remainder {v r L : ℝ} (hv : 0 < v) (hr : 0 < r) (hl : 2 ≤ L) :
      0 ≤ (v-r)^2*(v+2*r-3) + L*kl v r := by
    have t := mul_le_mul_of_nonneg_right hl (nonneg hv hr)
    apply nonneg_of_mul_nonneg_left _ (show 0 < v+2*r by positivity)
    linarith only [loss hv hr,mul_le_mul_of_nonneg_left t (show 0 ≤ v+2*r by positivity),
      mul_nonneg (sq_nonneg (v+2*r-3/2)) (sq_nonneg (v-r))]

  have relative {v r w : ℝ} (hv : 0 < v) (hr : 0 < r) (hw : 0 < w) :
      kl v w = kl v r + v*log (r/w) + w-r := by
    unfold kl
    rw [log_div hv.ne' hw.ne',log_div hv.ne' hr.ne',log_div hr.ne' hw.ne']
    ring


  have support {v r w L P a : ℝ} (hv : 0 < v) (hr : 0 < r) (hw : 0 < w)
      (hl : 2 ≤ L) (ha : a ≤ log (r/w)) :
      -(r-1)^2*(2*r+1)+L*(w-r) + (3*(r-1)^2-P+L*a)*v ≤
        (v-1)^3-P*v+L*kl v w := by
    rw [relative hv hr hw]
    linarith only [remainder hv hr hl,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ L)) hv.le]
  have minor {v w t u z c : ℝ} (hv : 0 < v) (hw : 0 < w)
      (ht : t = log (v/w)) (hu : 0 < 1+u) (he : 1-z ≤ 1+u) (h : Cap (1-z) c) :
      (u*t-c*u^2)*w ≤ v-w-w*t := by
    have a := nonneg (mul_pos hw hu) hv
    have q : log (w * (1+u) / v) = log (1+u) - t := by
      rw [log_div (mul_pos hw hu).ne' hv.ne',log_mul hw.ne' hu.ne',ht,log_div hv.ne' hw.ne']
      ring
    unfold kl at a
    rw [q] at a
    have b := mul_le_mul_of_nonneg_left (h (1+u) hu he) hw.le
    unfold d at b
    linarith only [a,b]


  have projection (s : Finset ι) (v w t : ι → ℝ) {H A z c : ℝ}
      (hv : ∀ i ∈ s, 0 < v i) (hw : ∀ i ∈ s, 0 < w i)
      (ht : ∀ i ∈ s, t i = log (v i / w i))
      (hH : 0 ≤ H) (hc : 0 ≤ c)
      (hz : z < 1) (cap : Cap (1-z) c)
      (coord : ∀ i ∈ s, -(z*A) ≤ H*t i)
      (linear : ∑ i ∈ s, (v i-w i)*t i ≤ 2*H*A)
      (quad : 2*A^2 ≤ ∑ i ∈ s, w i*(t i)^2) :
      ∑ i ∈ s, kl (v i) (w i) ≤ 2*c*H^2 := by
    by_cases small : A ≤ c*H
    · have e : ∑ i ∈ s, kl (v i) (w i) ≤ ∑ i ∈ s, (v i-w i)*t i := by
        apply sum_le_sum
        intro i hi
        have b := Real.log_le_sub_one_of_pos (div_pos (hv i hi) (hw i hi))
        have g := (le_div_iff₀ (hw i hi)).mp (show log (v i/w i) + 1 ≤ v i/w i by linarith only [b])
        rw [ht i hi]
        unfold kl
        linarith only [g]
      exact e.trans (linear.trans (by linarith only [mul_le_mul_of_nonneg_left small hH]))
    have cmp := lt_of_not_ge small
    have ap : 0 < A := (mul_nonneg hc hH).trans_lt cmp
    let k := H/A
    have kh : k*A = H := div_mul_cancel₀ H ap.ne'
    have kn : 0 ≤ k := div_nonneg hH ap.le
    have cn : c*k ≤ 1 := by
      dsimp only [k]
      rw [←mul_div_assoc]
      exact (div_le_one ap).mpr cmp.le
    have kp : 0 ≤ k-c*k^2 := by
      linarith only [mul_le_mul_of_nonneg_right cn kn]
    have e : ∑ i ∈ s, kl (v i) (w i) ≤
        ∑ i ∈ s, ((v i-w i)*t i-(k-c*k^2)*(w i*(t i)^2)) := by
      apply sum_le_sum
      intro i hi
      have hy : 1-z ≤ 1+k*t i := by
        apply le_of_mul_le_mul_right _ ap
        linarith only [coord i hi,congrArg (fun r => r * t i) kh]
      have a := minor (hv i hi) (hw i hi) (ht i hi)
        (lt_of_lt_of_le (sub_pos.mpr hz) hy) hy cap
      unfold kl
      rw [← ht i hi]
      linarith only [a]
    rw [sum_sub_distrib,←mul_sum] at e
    have f := mul_le_mul_of_nonneg_left quad kp
    have j : 2*k*A^2-2*c*k^2*A^2 = 2*H*A-2*c*H^2 := by
      calc
        _ = 2*(k*A)*A-2*c*(k*A)^2 := by ring
        _ = _ := by rw [kh]
    linarith only [e,j,linear,f]
  have uniform : Cap (1-21/25) (391/500) := by
    have e0 : Cap (971/1000) 1 := by
      intro x hx _
      simpa only [one_mul] using upper hx
    have e1 : Cap (943/1000) (758/1000) := by apply shrink e0 <;> norm_num
    have e2 : Cap (891/1000) (644/1000) := by apply shrink e1 <;> norm_num
    have e3 : Cap (794/1000) (601/1000) := by apply shrink e2 <;> norm_num
    have e4 : Cap (632/1000) (608/1000) := by apply shrink e3 <;> norm_num
    have e5 : Cap (400/1000) (664/1000) := by apply shrink e4 <;> norm_num
    apply shrink e5 <;> norm_num


  have constantBudget (s : Finset ι) (v w t : ι → ℝ) {H A : ℝ}
      (hv : ∀ i ∈ s, 0 < v i) (hw : ∀ i ∈ s, 0 < w i)
      (ht : ∀ i ∈ s, t i = log (v i / w i))
      (hH : 0 ≤ H) (coord : ∀ i ∈ s, -(21/25*A) ≤ H*t i)
      (linear : ∑ i ∈ s, (v i-w i)*t i ≤ 2*H*A)
      (quad : 2*A^2 ≤ ∑ i ∈ s, w i*(t i)^2) :
      ∑ i ∈ s, kl (v i) (w i) ≤ 391/250*H^2 := by
    have a := projection (c:=391/500) (z:=21/25) s v w t hv hw ht hH (by norm_num) (by norm_num) uniform coord linear quad
    linarith only [a]
  have lp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have e := constantBudget s v w z hv hw hz hH hc hl hq
  have b (i : ι) (hi : i ∈ s) :
      (U i-1)^3-(v i-1)^3 ≤
        ((U i-1)^3+(t i-1)^2*(2*t i+1)-L*(w i-t i))-v i*P i+L*kl (v i) (w i) := by
    have ra := (hp i hi).1
    have a := (hp i hi).2
    have q : (P i-3*(t i-1)^2)/L ≤ log (t i/w i) := by
      apply crossLog ra (hw i hi)
      rw [←mul_div_assoc,div_le_iff₀ lp]
      linarith only [a]
    have g := support (P:=P i) (hv i hi) ra (hw i hi) hL q
    rw [mul_div_cancel₀ _ lp.ne'] at g
    linarith only [g]
  have u := sum_le_sum b
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at u ⊢
  linarith only [u,mul_le_mul_of_nonneg_left e lp.le]

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro low first second third n f hn ht hz hf s hs _ sc x y hx hy X Y xr _ yr _
  let dis (i j : Fin n) := ((i.val:ℤ)-j.val).natAbs
  have distance_lt (i j : Fin n) : dis i j < n := by unfold dis; omega
  have distance_symm (i j : Fin n) : dis i j = dis j i := by unfold dis; omega
  let weighted (v : Fin n → ℝ) (g : ℕ → ℕ) (i j : Fin n) := v i*v j*g (dis i j)
  let cube (A : Fin n → Fin n → ℝ) := ∑ i, ∑ j, (A i j - 1)^3
  let S (g : ℕ → ℕ) := ∑ d ∈ Ico 1 n, ((g d:ℝ)-d)^2
  have xx (i) : ∑ j, weighted x id i j = (n:ℝ) := by
    simpa only [X,weighted,dis,toeplitzMatrix,Int.cast_natCast,sum_sub_distrib,sum_const,
      nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,sub_eq_zero] using xr i
  have yy (i) : ∑ j, weighted y f i j = (n:ℝ) := by
    simpa only [Y,weighted,dis,toeplitzMatrix,Int.cast_natCast,sum_sub_distrib,sum_const,
      nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,sub_eq_zero] using yr i
  suffices h : cube (weighted x id)-cube (weighted y f) ≤ ((n-8:ℕ):ℝ)/8*S f by
    have k : ((n-8:ℕ):ℝ)/8 ≤ (↑(if n ≤ 19 then n-8 else n-6):ℝ)/8 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n - 8 ≤ (if n ≤ 19 then n-8 else n-6) by split <;> omega)
    simpa only [cube,weighted,dis,toeplitzMatrix,Int.cast_natCast,X,Y,s,S] using
      h.trans (mul_le_mul_of_nonneg_right k (show 0 ≤ S f from hs.le))
  by_cases sm : n ≤ 10
  · let N (g : ℕ → ℕ) := ∑ d ∈ Ico 1 n, ((g d-d)+(d-g d))^2
    have count_eq (g) : (N g:ℝ) = S g := by
      unfold N S
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.cast_pow, Nat.cast_add]
      rcases le_total (g i) i with l|l
      · rw [Nat.sub_eq_zero_of_le l, Nat.cast_zero, Nat.cast_sub l]
        ring
      rw [Nat.sub_eq_zero_of_le l, Nat.cast_zero, Nat.cast_sub l]
      ring
    let center (p : Fin n → ℕ) (i : Fin n) : ℝ := (p i:ℝ)/1073741824

    let Good (p : Fin n → ℕ) (f : ℕ → ℕ) : Prop :=
      (∀ i, 1/8 ≤ center p i) ∧
      (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, weighted (center p) f i j ∧
        ∑ j, weighted (center p) f i j ≤ (n:ℝ)*(1+1/8388608))

    let hull (p : Fin n → ℕ) (f : ℕ → ℕ) (factor : ℝ) :=
      ∑ i, ∑ j, (factor * weighted (center p) f i j - 1)^3

    have mono3 (a b : ℝ) (h : a ≤ b) : a^3 ≤ b^3 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg (sq_nonneg (a+b)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

    have isolate (hn : 7 ≤ n) (p : Fin n → ℕ) (f : ℕ → ℕ)
        (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
        (good : Good p f) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
        (row : ∀ i, ∑ j, weighted x f i j = (n:ℝ)) :
        hull p f (1-1/32768) ≤ cube (weighted x f) ∧
        cube (weighted x f) ≤ hull p f (1+1/32768) := by
      let A := weighted (center p) f
      let z := fun i => x i / center p i
      have cp (i) : 0 < center p i := lt_of_lt_of_le (by norm_num) (good.1 i)
      have hz (i) : 0 < z i := div_pos (hx _) (cp _)
      have ha (i j) : 0 ≤ A i j := mul_nonneg (mul_pos (cp i) (cp j)).le (Nat.cast_nonneg _)
      have hb (i j) (ne : i ≠ j) : 1/64 ≤ A i j := by
        have v : i.val ≠ j.val := fun e => ne (Fin.ext e)
        have hd : dis i j ∈ Set.Ico 1 n := ⟨by unfold dis;omega,distance_lt i j⟩
        have g : (1:ℝ) ≤ f (dis i j) := by exact_mod_cast (hf.mapsTo hd).1
        have m := mul_le_mul (good.1 i) (good.1 j) (by norm_num) (cp i).le
        exact le_trans (by norm_num : (1:ℝ)/64 ≤ 1/8*(1/8)*1)
          (mul_le_mul m g (by norm_num) (mul_pos (cp i) (cp j)).le)
      have eq (i j) : z i*(A i j*z j) = weighted x f i j := by
        unfold A weighted z
        have pi := cp i
        have pj := cp j
        field_simp
      have exactRow (i) : z i*(∑ j, A i j*z j) = n := by
        simpa only [mul_sum,eq] using (show z i*(∑ j, A i j*z j) = n by
          rw [mul_sum];simp only [eq];exact row i)
      have point (i j) : (1-1/32768)*A i j ≤ weighted x f i j ∧
          weighted x f i j ≤ (1+1/32768)*A i j := by
        have v := enclose hn A z hz ha hb good.2 exactRow i j
        rw [←eq]
        constructor <;> linarith only [mul_le_mul_of_nonneg_right v.1 (ha i j),
          mul_le_mul_of_nonneg_right v.2 (ha i j)]
      constructor
      · exact sum_le_sum fun i _ => sum_le_sum fun j _ => mono3 _ _ (sub_le_sub (point i j).1 le_rfl)
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => mono3 _ _ (sub_le_sub (point i j).2 le_rfl)

    let Witnesses (f : ℕ → ℕ) : Prop :=
      ∃ p q : Fin n → ℕ, Good p id ∧ Good q f ∧
        hull p id (1+1/32768) - hull q f (1-1/32768) ≤ ((n-8:ℕ):ℝ)/8*S f

    have compare (hn : 7 ≤ n) (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
        (cert : Witnesses f) (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
        (xr : ∀ i, ∑ j, weighted x id i j = (n:ℝ))
        (yr : ∀ i, ∑ j, weighted y f i j = (n:ℝ)) :
        cube (weighted x id) - cube (weighted y f) ≤ ((n-8:ℕ):ℝ)/8*S f := by
      obtain ⟨p,q,hp,hq,c⟩ := cert
      exact (sub_le_sub (isolate hn p id (Set.bijOn_id _) hp x hx xr).2
        (isolate hn q f hf hq y hy yr).1).trans c
    let raw (p : Fin n → ℕ) (f : ℕ → ℕ) (i j : Fin n) := p i*p j*f (((i.val : ℤ) - (j.val : ℤ)).natAbs)


    let accepted (p : Fin n → ℕ) (f : ℕ → ℕ) :=
      (∀ i, 2^27 ≤ p i) ∧
      (∀ i, (2^23-1)*n*2^37 ≤ ∑ j, raw p f i j ∧
        ∑ j, raw p f i j ≤ (2^23+1)*n*2^37)

    let score (p : Fin n → ℕ) (f : ℕ → ℕ) (s : ℕ) : ℤ :=
      ∑ i, ∑ j, ((s:ℤ)*raw p f i j-2^75)^3

    let Check (f : ℕ → ℕ) : Prop :=
      ∃ p q : Fin n → ℕ, accepted p id ∧ accepted q f ∧
        8*(score p id 32769-score q f 32767) ≤ ((n-8:ℕ):ℤ)*2^225*N f

    have castRaw (p : Fin n → ℕ) (f : ℕ → ℕ) (i j : Fin n) :
        (raw p f i j:ℝ) = 2^60 * weighted (center p) f i j := by
      simp only [raw,Nat.cast_mul,weighted,center,dis]
      ring

    have valid (p : Fin n → ℕ) (f : ℕ → ℕ) (ok : accepted p f) : Good p f := by
      constructor
      · intro i
        have t : (2:ℝ)^27 ≤ p i := by exact_mod_cast ok.1 i
        unfold center
        linarith
      intro i
      have t : ((8388607:ℝ)*n*2^37 ≤ ∑ j, (raw p f i j:ℝ)) ∧
          (∑ j, (raw p f i j:ℝ)) ≤ 8388609*n*2^37 := by
        have e : 8388607*n*2^37 ≤ ∑ j, raw p f i j ∧
            ∑ j, raw p f i j ≤ 8388609*n*2^37 := ok.2 i
        exact_mod_cast e
      simp only [castRaw,←mul_sum] at t
      constructor <;> linarith only [t.1,t.2]

    have scale (p : Fin n → ℕ) (f : ℕ → ℕ) (s : ℕ) :
        (score p f s:ℝ) = 2^225 * hull p f (s/32768:ℝ) := by
      simp only [score,Int.cast_sum,Int.cast_pow,Int.cast_sub,Int.cast_mul,
        Int.cast_natCast,Int.cast_ofNat,hull,mul_sum,castRaw]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring

    have witness (f : ℕ → ℕ) (cert : Check f) : Witnesses f := by
      obtain ⟨p,q,hp,hq,cmp⟩ := cert
      refine ⟨p,q,valid p id hp,valid q f hq,?_⟩
      have v := (Int.cast_le (R:=ℝ)).mpr cmp
      simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_sub,
        Int.cast_natCast,scale,count_eq] at v
      rw [show (↑(32769:ℕ):ℝ)/32768 = (1:ℝ)+1/32768 by norm_num,
          show (↑(32767:ℕ):ℝ)/32768 = (1:ℝ)-1/32768 by norm_num] at v
      linarith only [v]
    have h : 0 < S f := hs
    have g : 3*((n:ℝ)-1)*(n-2:ℝ)*S f < 5*n*((n:ℝ)^2+S f) := sc
    rw [←count_eq] at h g
    have r : 3*((↑(n-1:ℕ):ℝ))*(↑(n-2:ℕ):ℝ)*N f < 5*n*((n:ℝ)^2+N f) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      exact g
    exact compare hn f hf (witness f (low n f hn sm hz hf
      (by exact_mod_cast h) (by exact_mod_cast r))) x y hx hy xx yy
  let pairs := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
  let W (m : Fin n → ℝ) (g : ℕ → ℕ) (e : Fin n × Fin n) := weighted m g e.1 e.2
  let twin (p : Fin n → ℝ) (e : Fin n × Fin n) := p e.1+p e.2
  let top (m : Fin n → ℝ) (e : Fin n × Fin n) := (1+1/32768)*W m id e
  have data :
      ∃ (m a p : Fin n → ℝ) (t : Fin n × Fin n → ℝ) (L H : ℝ),
            (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1/64 ≤ W m id (i,j)) ∧
            (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, W m id (i,j) ∧
              ∑ j, W m id (i,j) ≤ (n:ℝ)*(1+1/8388608)) ∧
            (∀ i, 0 < a i) ∧ (∀ i, a i.rev = a i) ∧ 2 ≤ L ∧ 0 ≤ H ∧
            (∀ e ∈ pairs, 0 < t e ∧
              2*t e*(t e+2*W a f e)*(twin p e-3*(t e-1)^2) ≤
                L*(t e-W a f e)*(5*t e+W a f e)) ∧
            (∀ z : Fin n → ℝ, (∀ i, z i.rev = z i) →
              ∃ A : ℝ, 0 ≤ A ∧ (∀ e ∈ pairs, -(21/25*A) ≤ H*twin z e) ∧
                2*n*(∑ i, z i)-(∑ e ∈ pairs, W a f e*twin z e) ≤ 2*H*A ∧
                2*A^2 ≤ ∑ e ∈ pairs, W a f e*(twin z e)^2) ∧
            (∑ e ∈ pairs, (((1+1/32768)*W m id e-1)^3+(t e-1)^2*(2*t e+1)-L*(W a f e-t e))) -
              2*n*(∑ i, p i)+L*(391/250*H^2) ≤ ((n-8:ℕ):ℝ)/8*S f := by
    by_cases h : n ≤ 13
    · exact first n (by omega) h f hz hf hs sc
    by_cases k : n ≤ 17
    · exact second n (by omega) k f hz hf hs sc
    exact third n (by omega) ht f hz hf hs sc
  obtain ⟨m,a,p,t,L,H,hm,hb,hr,ha,ar,hL,hH,gates,test,cost⟩ := data
  have reverse_any (hn : 3 ≤ n) (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
      (hr : ∀ i, x i*(∑ j, (f (dis i j):ℝ)*x j) = n) : ∀ j, x j.rev = x j := by
    have row (i : Fin n) : x i.rev*(∑ j : Fin n, (f (dis i j):ℝ)*x j.rev) = n := by
      rw [←hr i.rev]
      congr 1
      apply sum_nbij Fin.rev
      · exact fun _ _ => mem_univ _
      · intro j _ k _ e
        simpa using congrArg Fin.rev e
      · refine fun j _ => ⟨j.rev,mem_univ _,by simp⟩
      · intro j _
        have e : dis i j = dis i.rev j.rev := by
          simp only [dis, Fin.val_rev]
          omega
        rw [e]
    obtain ⟨a,_,ha⟩ := exists_max_image univ (fun i : Fin n => x i / x i.rev)
      ⟨⟨0,by omega⟩,mem_univ _⟩
    have cmp (j : Fin n) : x a.rev*x j.rev ≤ x a*x j := by
      have t := ha j.rev (mem_univ _)
      simp only [Fin.rev_rev] at t
      rw [mul_comm]
      exact (div_le_div_iff₀ (hx _) (hx _)).mp t
    have eq (j : Fin n) (ne : j ≠ a) : x a.rev*x j.rev = x a*x j := by
      have t := row a
      rw [←hr a,mul_sum,mul_sum] at t
      have same := (sum_eq_sum_iff_of_le (s:=univ)
        (f:=fun k => x a.rev*((f (dis a k):ℝ)*x k.rev))
        (g:=fun k => x a*((f (dis a k):ℝ)*x k))
        (fun k _ => by
          linarith only [mul_le_mul_of_nonneg_right (cmp k) (Nat.cast_nonneg (α:=ℝ) (f (dis a k)))])).mp t
      have pos : 0 < (f (dis a j):ℝ) := by
        have : j.val ≠ a.val := fun e => ne (Fin.ext e)
        have l : dis a j ∈ Set.Ico 1 n := ⟨by unfold dis;omega, distance_lt a j⟩
        exact_mod_cast (show 0 < f (dis a j) from (hf.mapsTo l).1)
      apply mul_left_cancel₀ pos.ne'
      linarith only [same j (mem_univ _)]
    obtain ⟨k,hk,hk'⟩ : ∃ k : Fin n, k ≠ a ∧ k.rev ≠ a := by
      by_cases h : a.val=0 ∨ a.val=n-1
      · refine ⟨⟨1,by omega⟩,?_,?_⟩ <;> intro e <;> have l := congrArg Fin.val e <;>
          simp only [Fin.val_rev] at l <;> omega
      · refine ⟨⟨0,by omega⟩,?_,?_⟩ <;> intro e <;> have l := congrArg Fin.val e <;>
          simp only [Fin.val_rev] at l <;> omega
    have rev := eq k.rev hk'
    rw [Fin.rev_rev] at rev
    have fixed : x a.rev = x a := by
      apply mul_right_cancel₀ (add_pos (hx k) (hx k.rev)).ne'
      linarith only [eq k hk,rev]
    intro j
    by_cases e : j = a
    · rw [e,fixed]
    · have l := eq j e
      rw [fixed] at l
      exact mul_left_cancel₀ (hx a).ne' l
  have pairsum (g : Fin n × Fin n → ℝ) (h : ∀ i, g (i,i) = 0) :
      (∑ k ∈ pairs, g k) = ∑ i, ∑ j, g (i,j) := by
    unfold pairs
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp
    by_cases e : i=j
    · subst j; simp [h]
    simp [e]

  have linear (y : Fin n → ℝ) (f : ℕ → ℕ) (h0 : f 0 = 0)
      (hr : ∀ i, ∑ j, weighted y f i j = (n:ℝ)) (p : Fin n → ℝ) :
      ∑ e ∈ pairs, W y f e * twin p e = 2*n*∑ i, p i := by
    have hc (j) : ∑ i, weighted y f i j = (n:ℝ) := by
      rw [←hr j]
      exact sum_congr rfl fun i _ => by simp only [weighted,distance_symm i j,mul_comm (y i)]
    rw [pairsum _ (by intro i;simp [W,weighted,dis,h0])]
    simp only [W,twin,mul_add,sum_add_distrib]
    have b : ∑ i, ∑ j, weighted y f i j * p j = (n:ℝ)*∑ i, p i := by
      rw [sum_comm]
      simp only [←sum_mul,hc,mul_sum]
    rw [b]
    simp only [←sum_mul,hr,←mul_sum]
    ring
  have posW (a : Fin n → ℝ) (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
      (ha : ∀ i, 0 < a i) (e : Fin n × Fin n) (he : e ∈ pairs) : 0 < W a f e := by
    have v : e.1.val ≠ e.2.val := fun h => (mem_filter.mp he).2 (Fin.ext h)
    have d : dis e.1 e.2 ∈ Set.Ico 1 n := ⟨by unfold dis;omega,distance_lt _ _⟩
    have l : 0 < (f (dis e.1 e.2):ℝ) := by exact_mod_cast (hf.mapsTo d).1
    exact mul_pos (mul_pos (ha _) (ha _)) l

  let Approx (m : Fin n → ℝ) :=
    (∀ i, 0 < m i) ∧ (∀ i j, i ≠ j → 1/64 ≤ weighted m id i j) ∧
    (∀ i, (n:ℝ)*(1-1/8388608) ≤ ∑ j, weighted m id i j ∧
        ∑ j, weighted m id i j ≤ (n:ℝ)*(1+1/8388608))
  have enclosure (hn : 7 ≤ n) (m x : Fin n → ℝ) (hm : Approx m)
      (hx : ∀ i, 0 < x i) (hr : ∀ i, ∑ j, weighted x id i j = (n:ℝ)) (e : Fin n × Fin n) :
      W x id e ≤ top m e := by
    let z i := x i / m i
    have eq (i j) : z i*(weighted m id i j*z j) = weighted x id i j := by
      have a := hm.1 i
      have b := hm.1 j
      unfold z weighted
      field_simp
    have row (i) : z i * (∑ j, weighted m id i j*z j) = n := by
      rw [mul_sum]
      simp only [eq,hr]
    have nn (i j) : 0 ≤ weighted m id i j := mul_nonneg (mul_pos (hm.1 i) (hm.1 j)).le (Nat.cast_nonneg _)
    have w := enclose hn (weighted m id) z (fun i => div_pos (hx i) (hm.1 i))
      nn hm.2.1 hm.2.2 row e.1 e.2
    unfold top W
    rw [←eq]
    linarith only [mul_le_mul_of_nonneg_right w.2 (nn e.1 e.2)]

  let z (i : Fin n) := log (y i/a i)
  have yr' (i : Fin n) : y i*(∑ j, (f (dis i j):ℝ)*y j) = n := by
    rw [←yy i,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [weighted]; ring
  have zr (i : Fin n) : z i.rev = z i := by
    simp only [z,reverse_any (by omega) f hf y hy yr' i,ar]
  have ratioZ (e : Fin n × Fin n) (he : e ∈ pairs) :
      twin z e = log (W y f e/W a f e) := by
    have eq : W y f e/W a f e = y e.1/a e.1*(y e.2/a e.2) := by
      apply (div_eq_iff (posW a f hf ha e he).ne').mpr
      have hp := ha e.1
      have hq := ha e.2
      unfold W weighted
      field_simp
    rw [eq,log_mul (div_pos (hy _) (ha _)).ne' (div_pos (hy _) (ha _)).ne']
  obtain ⟨A,hA,hc,hl,hq⟩ := test z zr
  have g : ∑ e ∈ pairs, (W y f e-W a f e)*twin z e ≤ 2*H*A := by
    simp only [sub_mul,sum_sub_distrib,linear y f hz yy z]
    exact hl
  have q := dual pairs (W y f) (W a f) t (top m) (twin p) (twin z) L H A hL hH hA
    (posW y f hf hy) (posW a f hf ha) ratioZ hc g hq gates
  rw [linear y f hz yy p] at q
  have cmp : (∑ e ∈ pairs, (W x id e-1)^3) ≤ ∑ e ∈ pairs, (top m e-1)^3 := by
    refine sum_le_sum fun e _ => ?_
    have he := enclosure hn m x ⟨hm,hb,hr⟩ hx xx e
    linarith only [mul_nonneg (sub_nonneg.mpr he)
      (add_nonneg (sq_nonneg (W x id e+top m e-2))
        (add_nonneg (sq_nonneg (W x id e-1)) (sq_nonneg (top m e-1))))]
  have eq : cube (weighted x id)-cube (weighted y f) =
      (∑ e ∈ pairs, (W x id e-1)^3)-(∑ e ∈ pairs, (W y f e-1)^3) := by
    conv_rhs => rw [←sum_sub_distrib,pairsum _ (by intro i;simp [W,weighted,dis,hz])]
    simp only [cube,W,sum_sub_distrib]
  rw [eq]
  exact (sub_le_sub cmp le_rfl).trans (q.trans cost)

end OMA.R_oeis_a085807_R2_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
