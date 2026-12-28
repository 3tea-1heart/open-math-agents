import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (oddData orbitInfo)

-- This supplies the missing strict bound at every successor, including 1.
lemma successorGap (D n F p G q d : ℤ) (lo : n^2 < D)
    (fp : 0 < F) (gp : 0 < G) (top : p ≤ n) (dp : 0 < d)
    (turn : q = F*d-p) (disc : q^2+G*F=D) : n-G < q := by
  have first := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
  rw [mul_one] at first
  have bound : F ≤ n+q := by omega
  by_contra! h
  have a := mul_le_mul_of_nonneg_left bound gp.le
  have b := mul_le_mul_of_nonneg_right (show G ≤ n-q by omega)
    (show 0 ≤ n+q by omega)
  linarith only [lo, disc, a, b]

-- The residue of n+q on division by F is precisely n-p.
lemma inverseDigit (n F p q d : ℤ) (fp : 0 < F)
    (gap : n-F < p) (top : p ≤ n) (turn : q = F*d-p) :
    (n+q)/F = d := by
  have low := Int.emod_nonneg (n+q) fp.ne'
  have high := Int.emod_lt_of_pos (n+q) fp
  have split := Int.emod_add_mul_ediv (n+q) F
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have le := mul_le_mul_of_nonneg_left (show (n+q)/F+1 ≤ d by omega) fp.le
    rw [mul_add, mul_one] at le
    omega
  · have le := mul_le_mul_of_nonneg_left (show d+1 ≤ (n+q)/F by omega) fp.le
    rw [mul_add, mul_one] at le
    omega

lemma hitPoint (n F p m : ℤ) (mp : 0 < m) (gap : n-F < p)
    (top : p ≤ n) (hit : F = m) (dv : m ∣ p) :
    p = m*(n/m) := by
  subst F
  obtain ⟨k, hk⟩ := dv
  have digit := inverseDigit n m p 0 k mp gap top (by omega)
  rw [add_zero] at digit
  rw [digit]
  exact hk

lemma energy (r t d : ℤ) (hr : 0 ≤ r) (ht : 0 ≤ t) (htr : t ≤ r)
    (hd : 1 ≤ d) :
    (2:ℤ)^((d.toNat^2/2 + d.toNat + 1).log2) * (r^2+t^2) ≤ (r*d+t)^2+r^2 := by
  by_cases one : d = 1
  · subst d
    have factor : (2:ℤ)^(((1:ℤ).toNat^2/2 + (1:ℤ).toNat + 1).log2) = 2 := by decide
    rw [factor]
    have gain := mul_nonneg ht (show 0 ≤ 2*r-t by omega)
    linarith only [gain]
  have dn : 0 ≤ d := by omega
  have low : 2^((d.toNat^2/2 + d.toNat + 1).log2) ≤ d.toNat^2/2 + d.toNat + 1 := by
    apply Nat.log2_self_le
    omega
  have floor : 2*(2:ℕ)^((d.toNat^2/2 + d.toNat + 1).log2) ≤
      d.toNat^2+2*d.toNat+2 := by omega
  have bound : 2*(2:ℤ)^((d.toNat^2/2 + d.toNat + 1).log2) ≤
      (d.toNat:ℤ)^2+2*(d.toNat:ℤ)+2 := by exact_mod_cast floor
  rw [Int.toNat_of_nonneg dn] at bound
  have a := mul_le_mul_of_nonneg_right bound (add_nonneg (pow_nonneg hr 2) (sq_nonneg t))
  have b := mul_nonneg (mul_nonneg dn (show 0 ≤ d-2 by omega))
    (sub_nonneg.mpr (pow_le_pow_left₀ ht htr 2))
  have c := mul_nonneg (mul_nonneg dn ht) (sub_nonneg.mpr htr)
  linarith only [a,b,c]

lemma weightPos (d : ℤ) (hd : 1 ≤ d) :
    1 ≤ (d.toNat^2/2 + d.toNat + 1).log2 := by
  have ge : 2 ≤ d.toNat^2/2 + d.toNat + 1 := by omega
  rw [Nat.log2_def]
  split <;> omega

-- Only a hypothetical hit justifies adding the reverse score.
-- If it happens late enough, even a partial rewind pays for the cap.
lemma meetBound (x y : ℕ → (ℤ × ℤ) × ℕ) (K j : ℕ)
    (mono : Monotone (fun k => (x k).2))
    (back : ∀ a k : ℕ, (x (a+1)).1 = (y k).1 →
      (x a).1 = (y (k+1)).1 ∧
      (x (a+1)).2 + (y k).2 = (x a).2 + (y (k+1)).2)
    (zero : (y 0).2 = 0)
    (miss : ∀ k<K, (x k).1 ≠ (y k).1)
    (hit : (x (2*j)).1 = (y 0).1) :
    (x K).2 + (y K).2 ≤ (x (2*j)).2 := by
  have rewind (k a : ℕ) (sum : a+k=2*j) :
      (x a).1 = (y k).1 ∧ (x (2*j)).2 = (x a).2 + (y k).2 := by
    induction k generalizing a with
    | zero =>
      rw [show a=2*j by omega, zero, Nat.add_zero]
      exact ⟨hit,rfl⟩
    | succ k ih =>
      obtain ⟨pair,score⟩ := ih (a+1) (by omega)
      obtain ⟨prev,gain⟩ := back a k pair
      exact ⟨prev,score.trans gain⟩
  by_cases small : j < K
  · exact (miss j small (rewind j j (by omega)).1).elim
  have eq := (rewind K (2*j-K) (by omega)).2
  have le : (x K).2 ≤ (x (2*j-K)).2 := mono (by omega : K ≤ 2*j-K)
  exact (Nat.add_le_add_right le _).trans eq.ge

-- The first positive-index state already has denominators (1,0).
-- Each weight buys that many binary digits of squared norm.
lemma normBound (r t d : ℕ → ℤ) (X : ℕ → ℕ)
    (r1 : r 1=1) (t1 : t 1=0) (start : X 0=0)
    (step : ∀ i, r (i+1)=r i*d i+t i ∧ t (i+1)=r i)
    (pos : ∀ i, 0<d i)
    (gain : ∀ k, X (k+1) = X k +
      ((d (k+1)).toNat^2/2 + (d (k+1)).toNat + 1).log2) :
    Monotone X ∧ ∀ k, k ≤ X k ∧ 0 < r (k+1) ∧ (2:ℤ)^X k ≤ 2*r (k+1)^2 := by
  have inc (k : ℕ) : X k < X (k+1) := by
    rw [gain k]
    have h := weightPos (d (k+1)) (pos _)
    omega
  have strict := strictMono_nat_of_lt_succ inc
  refine ⟨strict.monotone,?_⟩
  have inv (k : ℕ) : 0 < r (k+1) ∧ 0 ≤ t (k+1) ∧ t (k+1) ≤ r (k+1) ∧
      (2:ℤ)^X k ≤ r (k+1)^2+t (k+1)^2 := by
    induction k with
    | zero => rw [Nat.zero_add,r1,t1,start]; decide
    | succ k ih =>
      obtain ⟨rp,tn,tr,low⟩ := ih
      have dp : 1 ≤ d (k+1) := pos _
      have ge := mul_le_mul_of_nonneg_left dp rp.le
      rw [mul_one] at ge
      have bound := energy (r (k+1)) (t (k+1)) (d (k+1)) rp.le tn tr dp
      rw [(step (k+1)).1,(step (k+1)).2,gain k,pow_add,mul_comm ((2:ℤ)^X k)]
      exact ⟨by omega,rp.le,by omega,
        (mul_le_mul_of_nonneg_left low (by positivity)).trans bound⟩
  intro k
  obtain ⟨rp,tn,tr,low⟩ := inv k
  refine ⟨strict.id_le k,rp,low.trans ?_⟩
  rw [two_mul]
  exact add_le_add_right (pow_le_pow_left₀ tn tr 2) _

lemma capBits (A i l E : ℕ) (size : 18*A ≤ 2^l) (many : l*2^i ≤ E) :
    (18*A)^(2^i) ≤ 2^E := by
  calc
    (18*A)^(2^i) ≤ (2^l)^(2^i) := Nat.pow_le_pow_left size _
    _ = 2^(l*2^i) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^E := Nat.pow_le_pow_right (by decide) many

-- Work with the ordinary orbit only in the proof. Neither the large
-- denominators nor the height itself are part of the two finite tests.
lemma recover (A B T V : ℕ) (m M D : ℤ)
    (mp : 3 ≤ m) (big : 2 ≤ M) (od : D%2=1)
    (data : ∃ (K : ℕ) (n : ℤ),
    let w := fun d : ℤ => (d.toNat^2/2 + d.toNat + 1).log2
    let u := 2*((n+(-1))/2)-(-1)
    let x : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) (((D-u^2)/2,u),0)
        (fun _ z =>
          let d := (n+z.1.2)/z.1.1
          let p := z.1.1*d-z.1.2
          (((D-p^2)/z.1.1,p),z.2+w d))
    let y : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) ((m,m*(n/m)),0)
        (fun _ z =>
          let F := (D-z.1.2^2)/z.1.1
          let d := (n+z.1.2)/F
          ((F,F*d-z.1.2),z.2+w d))
    let E := (x K).2 + (y K).2
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    ((∃ i l : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ 18*A ≤ 2^l ∧ l*2^i ≤ E) ∨
     (∃ i l : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ 18*B ≤ 2^l ∧ l*2^i ≤ E)) ∧
    (∀ k<K, (x k).1 ≠ (y k).1)) : ∃ (Z N : ℕ) (n : ℤ),
    let z : ℕ → ℤ × ℤ × ℤ × ℤ :=
      Nat.rec (motive := fun _ => ℤ × ℤ × ℤ × ℤ) (2,-1,0,1)
        (fun _ x =>
          let d := (n+x.2.1)/x.1
          let p := x.1*d-x.2.1
          ((D-p^2)/x.1, p, x.2.2.1*d+x.2.2.2, x.2.2.1))
    ((∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
     (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    0 < (z N).2.2.1 ∧ (Z:ℤ) < M*((z N).2.2.1)^2+(2+(-1:ℤ)) ∧
    (∀ i<N, i%2=1 → (z i).1=m → ¬ m ∣ (z i).2.1) := by
  obtain ⟨K,n,data⟩ := data
  let w := fun d : ℤ => (d.toNat^2/2 + d.toNat + 1).log2
  let u := 2*((n+(-1))/2)-(-1)
  let x : ℕ → (ℤ × ℤ) × ℕ :=
    Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) (((D-u^2)/2,u),0)
      (fun _ z =>
        let d := (n+z.1.2)/z.1.1
        let p := z.1.1*d-z.1.2
        (((D-p^2)/z.1.1,p),z.2+w d))
  let y : ℕ → (ℤ × ℤ) × ℕ :=
    Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) ((m,m*(n/m)),0)
      (fun _ z =>
        let F := (D-z.1.2^2)/z.1.1
        let d := (n+z.1.2)/F
        ((F,F*d-z.1.2),z.2+w d))
  let E := (x K).2 + (y K).2
  obtain ⟨mn,lo,hi,cap,skip⟩ := data
  let z : ℕ → ℤ × ℤ × ℤ × ℤ :=
    Nat.rec (motive := fun _ => ℤ × ℤ × ℤ × ℤ) (2,-1,0,1)
      (fun _ x =>
        let q := (n+x.2.1)/x.1
        let p := x.1*q-x.2.1
        ((D-p^2)/x.1,p,x.2.2.1*q+x.2.2.2,x.2.2.1))
  let F (i : ℕ) := (z i).1
  let p (i : ℕ) := (z i).2.1
  let r (i : ℕ) := (z i).2.2.1
  let t (i : ℕ) := (z i).2.2.2
  let C : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) ((D-1)/2) (fun i _ => F i)
  let d (i : ℕ) := (n+p i)/F i
  have inv := orbitInfo D n F p C d (mp.trans mn) lo hi od rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have disc (i : ℕ) : p (i+1)^2+F (i+1)*F i=D :=
    (inv (i+1)).2.2.1
  have gap (i : ℕ) : n-F (i+1) < p (i+1) :=
    successorGap D n (F i) (p i) (F (i+1)) (p (i+1)) (d i)
      lo (inv i).1 (inv (i+1)).1 (inv i).2.1 (inv i).2.2.2.1 rfl (disc i)
  have nextX (k : ℕ) :
      let q := (n+(x k).1.2)/(x k).1.1
      let v := (x k).1.1*q-(x k).1.2
      x (k+1) = (((D-v^2)/(x k).1.1,v),(x k).2+w q) := rfl
  have link (k : ℕ) : (x k).1 = (F (k+1),p (k+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [nextX k,ih]
  have gain (k : ℕ) : (x (k+1)).2 = (x k).2+w (d (k+1)) := by
    rw [nextX k,link k]
  have back (a k : ℕ) (eq : (x (a+1)).1 = (y k).1) :
      (x a).1 = (y (k+1)).1 ∧
      (x (a+1)).2+(y k).2 = (x a).2+(y (k+1)).2 := by
    let i := a+1
    have coeff : (D-p (i+1)^2)/F (i+1) = F i := by
      rw [← disc i, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (inv (i+1)).1.ne']
    have digit := inverseDigit n (F i) (p i) (p (i+1)) (d i)
      (inv i).1 (gap a) (inv i).2.1 rfl
    have turn : F i*d i-p (i+1)=p i := by
      have h : p (i+1)=F i*d i-p i := rfl
      omega
    have nextY :
        let G := (D-(y k).1.2^2)/(y k).1.1
        let q := (n+(y k).1.2)/G
        y (k+1) = ((G,G*q-(y k).1.2),(y k).2+w q) := rfl
    have prev : y (k+1) = ((F i,p i),(y k).2+w (d i)) := by
      rw [nextY,← eq,link (a+1)]
      change (((D-p (i+1)^2)/F (i+1), ((D-p (i+1)^2)/F (i+1))*
        ((n+p (i+1))/((D-p (i+1)^2)/F (i+1)))-p (i+1)),
        (y k).2+w ((n+p (i+1))/((D-p (i+1)^2)/F (i+1)))) = _
      rw [coeff,digit,turn]
    rw [prev,link a,gain a]
    exact ⟨rfl,Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _)⟩
  have bounds := normBound r t d (fun k => (x k).2) (by change (0:ℤ)*d 0+1=1; ring)
    rfl rfl (fun _ => ⟨rfl,rfl⟩) (fun i => (inv i).2.2.2.1) gain
  have paid : ∃ Z : ℕ,
      ((∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
       (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧ Z ≤ 2^E := by
    rcases cap with ⟨i,l,small,valid,size,many⟩ | ⟨i,l,small,valid,size,many⟩
    · exact ⟨_,Or.inl ⟨i,small,valid,rfl⟩,capBits A i l E size many⟩
    · exact ⟨_,Or.inr ⟨i,small,valid,rfl⟩,capBits B i l E size many⟩
  obtain ⟨Z,valid,limit⟩ := paid
  have existsN : ∃ k, E ≤ (x k).2 := ⟨E,(bounds.2 E).1⟩
  let N := Nat.find existsN
  have enough : E ≤ (x N).2 := Nat.find_spec existsN
  obtain ⟨_,rp,norm⟩ := bounds.2 N
  refine ⟨Z,N+1,n,valid,mn,lo,hi,rp,?_,?_⟩
  · have le : Z ≤ 2^(x N).2 := limit.trans (Nat.pow_le_pow_right (by decide) enough)
    have h : (Z:ℤ) ≤ (2:ℤ)^(x N).2 := by exact_mod_cast le
    have cost := (h.trans norm).trans (mul_le_mul_of_nonneg_right big (sq_nonneg _))
    change (Z:ℤ) < M*r (N+1)^2+(2+(-1:ℤ))
    omega
  · intro i lt odd eq dvd
    obtain ⟨j,rfl⟩ : ∃ j, i=2*j+1 := ⟨i/2, by omega⟩
    have point := hitPoint n (F (2*j+1)) (p (2*j+1)) m
      (by omega) (gap (2*j)) (inv (2*j+1)).2.1 eq dvd
    have collision : (x (2*j)).1 = (y 0).1 := by
      rw [link (2*j)]
      exact Prod.ext eq point
    have early : E ≤ (x (2*j)).2 := meetBound x y K j bounds.1 back rfl skip collision
    have minN : N ≤ 2*j := Nat.find_min' existsN early
    omega

-- Both scans store only a pair of integers and a score on each side.
-- When 2^19 divides V, the right cap cannot occur for i ≤ 17.
-- Otherwise either cap may be used, so one can take the cheaper one.
def H1 : Prop :=
  ∀ L ∈ ([[67,71,73,79],[67,71,73,83],[67,71,73,89],[67,71,73,97],[67,71,73,101],[67,71,73,103],[67,71,73,107],[67,71,73,109],[67,71,73,113]] : List (List ℕ)),
  let U : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset
  ∀ P ⊆ U, 3 ∈ P →
  let Q := U \ P
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let T := ∏ p ∈ P, (p-1)
  let V := ∏ p ∈ Q, (p-1)
  2*T<A → 2*V<B →
  ∀ S ⊆ P, ∀ R ⊆ Q,
  let a := 3*A*(∏ p ∈ S, p)
  let b := B*(∏ p ∈ R, p)
  (A*(∏ p ∈ S, p))%8=7 → b%8=7 →
  let c := fun p q : ℕ => decide (q^((p-1)/2)%p = p-1)
  let β := fun p : ℕ => decide (p%8=3 ∨ p%8=5)
  (∀ p ∈ P, decide ((∑ q ∈ Q \ R, (c p q).toNat)%2=1) = β p) →
  (∀ q ∈ Q, Bool.xor (c q 3) (decide ((∑ p ∈ P \ S, (c q p).toNat)%2=1)) =
    Bool.xor (decide (q%4=3)) (β q)) →
  a < b →
  2^19 ∣ V →
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let D := m*M
  ∃ (K : ℕ) (n : ℤ),
    let w := fun d : ℤ => (d.toNat^2/2 + d.toNat + 1).log2
    let u := 2*((n+(-1))/2)-(-1)
    let x : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) (((D-u^2)/2,u),0)
        (fun _ z =>
          let d := (n+z.1.2)/z.1.1
          let p := z.1.1*d-z.1.2
          (((D-p^2)/z.1.1,p),z.2+w d))
    let y : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) ((m,m*(n/m)),0)
        (fun _ z =>
          let F := (D-z.1.2^2)/z.1.1
          let d := (n+z.1.2)/F
          ((F,F*d-z.1.2),z.2+w d))
    let E := (x K).2 + (y K).2
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    (∃ i l : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ 18*A ≤ 2^l ∧ l*2^i ≤ E) ∧
    (∀ k<K, (x k).1 ≠ (y k).1)

def H2 : Prop :=
  ∀ L ∈ ([[67,71,73,79],[67,71,73,83],[67,71,73,89],[67,71,73,97],[67,71,73,101],[67,71,73,103],[67,71,73,107],[67,71,73,109],[67,71,73,113]] : List (List ℕ)),
  let U : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} ∪ L.toFinset
  ∀ P ⊆ U, 3 ∈ P →
  let Q := U \ P
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ Q, p
  let T := ∏ p ∈ P, (p-1)
  let V := ∏ p ∈ Q, (p-1)
  2*T<A → 2*V<B →
  ∀ S ⊆ P, ∀ R ⊆ Q,
  let a := 3*A*(∏ p ∈ S, p)
  let b := B*(∏ p ∈ R, p)
  (A*(∏ p ∈ S, p))%8=7 → b%8=7 →
  let c := fun p q : ℕ => decide (q^((p-1)/2)%p = p-1)
  let β := fun p : ℕ => decide (p%8=3 ∨ p%8=5)
  (∀ p ∈ P, decide ((∑ q ∈ Q \ R, (c p q).toNat)%2=1) = β p) →
  (∀ q ∈ Q, Bool.xor (c q 3) (decide ((∑ p ∈ P \ S, (c q p).toNat)%2=1)) =
    Bool.xor (decide (q%4=3)) (β q)) →
  a < b →
  ¬ 2^19 ∣ V →
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let D := m*M
  ∃ (K : ℕ) (n : ℤ),
    let w := fun d : ℤ => (d.toNat^2/2 + d.toNat + 1).log2
    let u := 2*((n+(-1))/2)-(-1)
    let x : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) (((D-u^2)/2,u),0)
        (fun _ z =>
          let d := (n+z.1.2)/z.1.1
          let p := z.1.1*d-z.1.2
          (((D-p^2)/z.1.1,p),z.2+w d))
    let y : ℕ → (ℤ × ℤ) × ℕ :=
      Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) ((m,m*(n/m)),0)
        (fun _ z =>
          let F := (D-z.1.2^2)/z.1.1
          let d := (n+z.1.2)/F
          ((F,F*d-z.1.2),z.2+w d))
    let E := (x K).2 + (y K).2
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    ((∃ i l : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ 18*A ≤ 2^l ∧ l*2^i ≤ E) ∨
     (∃ i l : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ 18*B ≤ 2^l ∧ l*2^i ≤ E)) ∧
    (∀ k<K, (x k).1 ≠ (y k).1)

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro first second L mem U P sub three Q A B T V ra rb S hs R hr a b af bg c beta parP parQ lt m M D
  have ha : a%8=5 := by
    unfold a
    rw [Nat.mul_assoc]
    omega
  obtain ⟨mp,_,od⟩ := oddData a b ha bg
  have big : 2 ≤ M := by unfold M; omega
  apply recover A B T V m M D mp big od
  by_cases gate : 2^19 ∣ V
  · obtain ⟨K,n,mn,lo,hi,cap,skip⟩ :=
      first L mem P sub three ra rb S hs R hr af bg parP parQ lt gate
    exact ⟨K,n,mn,lo,hi,Or.inl cap,skip⟩
  · exact second L mem P sub three ra rb S hs R hr af bg parP parQ lt gate

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
