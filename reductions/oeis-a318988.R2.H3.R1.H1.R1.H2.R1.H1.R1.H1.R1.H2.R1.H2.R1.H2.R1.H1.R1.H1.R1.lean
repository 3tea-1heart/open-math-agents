import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Bracket a solution by the two consecutive slopes certified for its form.
lemma bracket (A P C b u v e : ℤ)
    (a : 0 < A) (c : 0 < C) (digit : 1 ≤ b) (vp : 0 < v) (vu : v ≤ u)
    (left : A*b^2-2*P*b-C < 0) (right : 0 < A*(b+1)^2-2*P*(b+1)-C)
    (sign : e = 1 ∨ e = -1) (eq : A*u^2-2*P*u*v-C*v^2 = e) :
    0 ≤ u-b*v ∧ u-b*v ≤ v := by
  have slope : 0 < A*(b+1)-2*P := by
    have r : 0 < (A*(b+1)-2*P)*(b+1) := by
      rw [show (A*(b+1)-2*P)*(b+1) = A*(b+1)^2-2*P*(b+1) by ring]
      omega
    exact pos_of_mul_pos_left r (by omega)
  have vs : 1 ≤ v^2 := by nlinarith
  have pos (d : ℤ) (h : b ≤ d) : 0 < A*(d*v+u)-2*P*v := by
    have m : (b+1)*v ≤ d*v+u := by
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right h vp.le) vu
    have l := mul_le_mul_of_nonneg_left m a.le
    have k := mul_pos slope vp
    linarith only [l,k]
  constructor
  · by_contra! h
    have k := mul_pos (show 0 < b*v-u by omega) (pos b le_rfl)
    have low := mul_le_mul_of_nonneg_right (show A*b^2-2*P*b-C ≤ -1 by omega)
      (sq_nonneg v)
    have r : -1 ≤ e := by omega
    linarith only [r,eq,k,low,vs]
  · by_contra! h
    have k := mul_pos (show 0 < u-(b+1)*v by rw [add_mul, one_mul]; omega)
      (pos (b+1) (by omega))
    have high := mul_le_mul_of_nonneg_right (show 1 ≤ A*(b+1)^2-2*P*(b+1)-C by omega)
      (sq_nonneg v)
    have r : e ≤ 1 := by omega
    linarith only [r,eq,k,high,vs]

-- Change variables by (u,v) = (b*t+w,t). The new form has opposite sign.
lemma turnForm (A P C b t w : ℤ) :
    (-(A*b^2-2*P*b-C))*t^2 - 2*(A*b-P)*t*w - A*w^2 =
    -(A*(b*t+w)^2 - 2*P*(b*t+w)*t - C*t^2) := by ring

-- A unit on the boundary of the cone.
lemma onAxis (A u e : ℤ) (a : 0 < A) (h : 0 < u)
    (s : e = 1 ∨ e = -1) (eq : A*u^2 = e) : u = 1 ∧ A = e := by
  have b : 1 ≤ A := by omega
  have m := mul_le_mul_of_nonneg_right b (sq_nonneg u)
  have c : u = 1 := by
    have t : u^2 ≤ 1 := by rw [one_mul] at m; omega
    nlinarith
  rw [c,one_pow,mul_one] at eq
  exact ⟨c,eq⟩

-- Minimality only needs comparisons in a coordinate rectangle. Moving one
-- step backwards makes the first coordinate strictly smaller.
lemma carryMin (A P C b u v e : ℤ) (i : ℕ) (digit : 1 ≤ b)
    (tiny : ∀ t w : ℤ, 0 < t → 0 ≤ w → w ≤ t → (0 < i ∨ 0 < w) → t ≤ u → w ≤ v →
      (t < u ∨ (0 < i ∧ w < v)) → A*t^2-2*P*t*w-C*w^2 ≠ e) :
    ∀ t w : ℤ, 0 < t → 0 ≤ w → w ≤ t → (0 < i+1 ∨ 0 < w) → t ≤ v → w ≤ u-b*v →
      (t < v ∨ (0 < i+1 ∧ w < u-b*v)) →
      (-(A*b^2-2*P*b-C))*t^2-2*(A*b-P)*t*w-A*w^2 ≠ -e := by
  intro t w tp wp _ _ tv wu lt
  have bet : t ≤ b*t := by simpa using mul_le_mul_of_nonneg_right digit tp.le
  have l : b*t+w < u := by
    rcases lt with z|z
    · have h := mul_lt_mul_of_pos_left z (show 0 < b by omega)
      omega
    · have h := mul_le_mul_of_nonneg_left tv (show 0 ≤ b by omega)
      omega
  rw [turnForm,ne_eq,neg_inj]
  exact tiny (b*t+w) t (by omega) tp.le (by omega) (Or.inr tp) l.le tv (Or.inl l)

-- R and S can be rounded down by multiples of the modulus M.
lemma carryEstimate (x u v R S T U b M : ℤ) (vp : 0 ≤ v) (np : 0 ≤ u-b*v)
    (low : R*u+S*v ≤ x) (eq : M ∣ x-(R*u+S*v))
    (h : T ≤ b*R+S) (k : U ≤ R)
    (dt : M ∣ b*R+S-T) (du : M ∣ R-U) :
    T*v+U*(u-b*v) ≤ x ∧ M ∣ x-(T*v+U*(u-b*v)) := by
  constructor
  · have l := mul_le_mul_of_nonneg_right h vp
    have r := mul_le_mul_of_nonneg_right k np
    linarith only [l,r,low]
  · obtain ⟨a,ha⟩ := eq
    obtain ⟨c,hc⟩ := dt
    obtain ⟨d,hd⟩ := du
    refine ⟨a+c*v+d*(u-b*v), ?_⟩
    rw [mul_add,mul_add,← mul_assoc M c,← mul_assoc M d,← ha,← hc,← hd]
    ring

-- A small Bezout value controls all common divisors at once.
lemma endGcd (B : ℕ) (x s R : ℤ)
    (res : (↑(B^21) : ℤ) ∣ x-R)
    (cert : ∃ d : ℕ, 0 < d ∧ d ≤ 2^75 ∧ d ∣ B^20 ∧
      ∃ a b : ℤ, a*(R-s)+b*↑(B^21 : ℕ) = (d : ℤ)) :
    Nat.gcd (x-s).natAbs (B^20) = Nat.gcd (x-s).natAbs (B^21) ∧
    Nat.gcd (x-s).natAbs (B^20) ≤ 2^75 := by
  obtain ⟨d,pos,lim,dv,a,b,h⟩ := cert
  let g := Nat.gcd (x-s).natAbs (B^21)
  have left : (g : ℤ) ∣ x-s := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have right : (g : ℤ) ∣ ↑(B^21 : ℕ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have proj := dvd_trans right res
  have gd : g ∣ d := by
    apply Int.natCast_dvd_natCast.mp
    obtain ⟨u,hu⟩ := left
    obtain ⟨v,hv⟩ := proj
    obtain ⟨w,hw⟩ := right
    refine ⟨a*(u-v)+b*w, ?_⟩
    rw [← h, show R-s = x-s-(x-R) by ring,hu,hv,hw]
    ring
  have eq : Nat.gcd (x-s).natAbs (B^20) = g := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact dvd_trans (Nat.gcd_dvd_right _ _) (by
        rw [show 21 = 20+1 by decide, pow_succ]
        exact dvd_mul_right _ _)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans gd dv)
  exact ⟨eq,eq.symm ▸ (le_trans (Nat.le_of_dvd pos gd) lim : g ≤ 2^75)⟩

-- An arbitrary finite path with certified consecutive slopes is enough.
-- A surviving minimal root either dominates the lower estimate or has
-- exactly the computed residue when the first boundary unit is reached.
lemma followPath (D x y M : ℤ) (n : ℕ) (A P C e b R S : ℕ → ℤ)
    (dx : 0 < D) (hx : 1 < x) (hy : 0 < y) (le : y ≤ x)
    (norm : x^2-D*y^2 = 1)
    (first : ∀ t w : ℤ, 1 < t → t < x → 0 < w → w ≤ t → t^2-D*w^2 ≠ 1)
    (path : 0 < n ∧ A 0 = 1 ∧ P 0 = 0 ∧ C 0 = D ∧ e 0 = 1 ∧ R 0 = 1 ∧ S 0 = 0 ∧
    (∀ i ≤ n, 0 < A i ∧ 0 < C i) ∧
    (∀ i < n,
      (0 < i → A i ≠ e i) ∧ 1 ≤ b i ∧
      A i*(b i)^2-2*P i*b i-C i < 0 ∧
      0 < A i*(b i+1)^2-2*P i*(b i+1)-C i ∧
      A (i+1) = -(A i*(b i)^2-2*P i*b i-C i) ∧
      P (i+1) = A i*b i-P i ∧ C (i+1) = A i ∧ e (i+1) = -e i ∧
      R (i+1) ≤ b i*R i+S i ∧ S (i+1) ≤ R i ∧
      M ∣ b i*R i+S i-R (i+1) ∧ M ∣ R i-S (i+1))) :
    (0 ≤ S n → R n ≤ x) ∧ (A n = e n → M ∣ x-R n) := by
  obtain ⟨len,aa,pp,cc,ee,rr,ss,positive,step⟩ := path
  have inv : ∀ i ≤ n, ∃ u v : ℤ,
      0 < u ∧ 0 ≤ v ∧ v ≤ u ∧ (0 < i ∨ 0 < v) ∧ (e i = 1 ∨ e i = -1) ∧
      A i*u^2-2*P i*u*v-C i*v^2 = e i ∧
      (∀ t w : ℤ, 0 < t → 0 ≤ w → w ≤ t → (0 < i ∨ 0 < w) → t ≤ u → w ≤ v →
        (t < u ∨ (0 < i ∧ w < v)) → A i*t^2-2*P i*t*w-C i*w^2 ≠ e i) ∧
      R i*u+S i*v ≤ x ∧ M ∣ x-(R i*u+S i*v) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨x,y,by omega,hy.le,le,Or.inr hy,Or.inl ee,?_,?_,?_,?_⟩
      · simpa only [aa,pp,cc,ee,one_mul,mul_zero,zero_mul,sub_zero] using norm
      · intro t w tp _ wt alt _ _ lt eq
        simp only [aa,pp,cc,ee,one_mul,mul_zero,zero_mul,sub_zero] at eq
        have wp : 0 < w := by omega
        have h : 0 < D*w^2 := mul_pos dx (by nlinarith)
        have t1 : 1 < t := by nlinarith
        exact first t w t1 (by omega) wp wt eq
      · simp [rr,ss]
      · simp [rr,ss]
    | succ i ih =>
      intro nxt
      have inside : i < n := nxt
      obtain ⟨u,v,up,vp,vu,init,sign,eq,tiny,low,res⟩ := ih inside.le
      obtain ⟨a,c⟩ := positive i inside.le
      obtain ⟨early,digit,neg,pos,na,np,nc,ne,h,k,dt,du⟩ := step i inside
      have live : 0 < v := by
        by_contra! h0
        have z : v = 0 := by omega
        rw [z] at eq
        simp at eq
        obtain ⟨o,hit⟩ := onAxis _ _ _ a up sign eq
        exact early (by omega) hit
      obtain ⟨l,r⟩ := bracket _ _ _ _ _ _ _ a c digit live vu neg pos sign eq
      refine ⟨v,u-b i*v,live,l,r,Or.inl (Nat.zero_lt_succ i),?_,?_,?_,carryEstimate _ _ _ _ _ _ _ _ _ vp l low res h k dt du⟩
      · rw [ne]; omega
      · rw [na,np,nc,ne,turnForm,show b i*v+(u-b i*v) = u by ring,eq]
      · rw [na,np,nc,ne]
        exact carryMin _ _ _ _ _ _ _ _ digit tiny
  obtain ⟨u,v,up,vp,vu,_,sign,eq,tiny,low,res⟩ := inv n le_rfl
  constructor
  · intro hn
    by_cases h : 0 ≤ R n
    · have h1 := mul_nonneg hn vp
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) h
      rw [mul_one] at h2
      omega
    · omega
  · intro hit
    have z : v = 0 := by
      by_contra! nz
      apply tiny 1 0 (by decide) le_rfl (by decide) (Or.inl len) (by omega)
        vp (Or.inr ⟨len, by omega⟩)
      simp [hit]
    rw [z] at eq
    simp at eq
    have o := (onAxis _ _ _ (positive n le_rfl).1 up sign eq).1
    simpa [o,z] using res

-- The path has at most 2L+2 steps. Its integer forms bracket the
-- quotient by sign tests alone. At each step R and S may be rounded
-- down modulo M. End by a lower bound or by a small Bezout value.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card = 9 → (∀ p ∈ C, p.Prime ∧ 5 ≤ p ∧ p ≤ 239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V < B →
  ∀ Y : Finset ℕ, Y.card = 12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2 < q) → (∀ q ∈ C ∪ Y, q ≤ 113) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*4095 ≤
      400000000000001*(∏ q ∈ Y,q)*4096 →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ Y,q) → g ∣ B →
    (3*f*g)%4 = 3 →
    ((s = 1 ∧ f%4 = 1 ∧ g%4 = 1 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s = -1 ∧ f%4 = 3 ∧ g%4 = 3 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  let D := 3*(f : ℤ)*g
  let L := (12+8*Nat.log 2 B)*2^(V.factorization 2 - 2)
  ∃ (n : ℕ) (M : ℤ) (A P C e b R S : ℕ → ℤ), n ≤ 2*L+2 ∧
    (0 < n ∧ A 0 = 1 ∧ P 0 = 0 ∧ C 0 = D ∧ e 0 = 1 ∧ R 0 = 1 ∧ S 0 = 0 ∧
    (∀ i ≤ n, 0 < A i ∧ 0 < C i) ∧
    (∀ i < n,
      (0 < i → A i ≠ e i) ∧ 1 ≤ b i ∧
      A i*(b i)^2-2*P i*b i-C i < 0 ∧
      0 < A i*(b i+1)^2-2*P i*(b i+1)-C i ∧
      A (i+1) = -(A i*(b i)^2-2*P i*b i-C i) ∧
      P (i+1) = A i*b i-P i ∧ C (i+1) = A i ∧ e (i+1) = -e i ∧
      R (i+1) ≤ b i*R i+S i ∧ S (i+1) ≤ R i ∧
      M ∣ b i*R i+S i-R (i+1) ∧ M ∣ R i-S (i+1))) ∧
    ((M = 1 ∧ 0 ≤ S n ∧ (↑(2^L : ℕ) : ℤ) < R n) ∨
     (M = ↑(B^21 : ℕ) ∧ A n = e n ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ 2^75 ∧ d ∣ B^20 ∧
       ∃ a b : ℤ, a*(R n-s)+b*↑(B^21 : ℕ) = (d : ℤ)))

-- A separate bounded divisor test. No minimality or period data.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card = 9 → (∀ p ∈ C, p.Prime ∧ 5 ≤ p ∧ p ≤ 239) →
    let B := ∏ p ∈ C,p
    let V := ∏ p ∈ C,(p-1)
    2*V < B →
  ∀ Y : Finset ℕ, Y.card = 12 → 3∈Y → Disjoint C Y →
    (∀ q ∈ Y, q.Prime ∧ 2 < q) → (∀ q ∈ C ∪ Y, q ≤ 113) →
    2*400000000000000*(∏ q ∈ Y, (q-1))*4095 ≤
      400000000000001*(∏ q ∈ Y,q)*4096 →
  ∀ (f g : ℕ) (s : ℤ), f ∣ (∏ q ∈ Y,q) → g ∣ B →
    (3*f*g)%4 = 3 →
    ((s = 1 ∧ f%4 = 1 ∧ g%4 = 1 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2+2*g) 0) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2) (6*f))) ∨
      (s = -1 ∧ f%4 = 3 ∧ g%4 = 3 ∧
        (∀ q ∈ Y, ∃ w : ℕ, w < q ∧ Nat.ModEq q (w^2) (2*g)) ∧
        (∀ p ∈ C, ∃ w : ℕ, w < p ∧ Nat.ModEq p (w^2+6*f) 0))) →
  ∀ d : ℕ, d ≤ 2^75 → d ∣ B^20 → 1 < (d : ℤ)+s →
    ∀ w : ℤ, 0 < w → w ≤ (d : ℤ)+s →
    (d : ℤ)*(d+2*s) ≠ 3*(f : ℤ)*g*w^2

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro long short C nine cp B V ratio Y twelve three dis yp top shrink
    f g s fd gd parity filter x y hx hy le height norm first
  obtain ⟨n,M,A,P,F,e,b,R,S,_,path,stop⟩ :=
    long C nine cp ratio Y twelve three dis yp top shrink f g s fd gd parity filter
  have pos : 0 < 3*(f : ℤ)*g := by
    have q := (path.2.2.2.2.2.2.2.1 0 (Nat.zero_le n)).2
    rwa [path.2.2.2.1] at q
  have done := followPath _ x y M n A P F e b R S pos hx hy le norm first path
  rcases stop with ⟨_,nn,gt⟩|⟨modulus,hit,cert⟩
  · exact False.elim ((not_le_of_gt gt) ((done.1 nn).trans height))
  subst M
  obtain ⟨eq,bound⟩ := endGcd B x s (R n) (done.2 hit) cert
  refine ⟨?_, eq⟩
  have signs : s = 1 ∨ s = -1 := filter.imp (fun h => h.1) (fun h => h.1)
  have absx := Int.natAbs_of_nonneg (show 0 ≤ x-s by omega)
  by_contra! h
  have sm : (x-s).natAbs ≤ 2^75 := h.trans bound
  have hn : 0 < (x-s).natAbs := by omega
  have same := Nat.le_antisymm h (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ (B^20)))
  have div : (x-s).natAbs ∣ B^20 := same.symm ▸ (Nat.gcd_dvd_right (x-s).natAbs (B^20))
  apply short C nine cp ratio Y twelve three dis yp top shrink f g s fd gd parity filter
    (x-s).natAbs sm div (by omega) y hy (by omega)
  rw [absx]
  rcases signs with rfl|rfl <;> linarith only [norm]

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
