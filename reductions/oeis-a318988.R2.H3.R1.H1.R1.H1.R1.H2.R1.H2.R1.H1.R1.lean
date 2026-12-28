import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

lemma reducedStep (D n F p C d : ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (fp : 0 < F) (bound : F ≤ n+p) (pp : p ≤ n)
    (disc : p^2+F*C=D) (dp : 0<d) (floor : F*d ≤ n+p)
    (next : n+p < F*(d+1)) :
    0 < F*d-p ∧ F*d-p ≤ n ∧ 0 < C+2*p*d-F*d^2 ∧
    C+2*p*d-F*d^2 ≤ n+(F*d-p) ∧ (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
  rw [mul_add, mul_one] at next
  have gap : n-(F*d-p) < F := by omega
  have pos : 0 < F*d-p := by
    have first := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) fp.le
    rw [mul_one] at first
    omega
  have up : F*d-p ≤ n := by omega
  have eq : (F*d-p)^2+(C+2*p*d-F*d^2)*F = D := by
    rw [← disc]
    ring
  have positive : 0 < C+2*p*d-F*d^2 := by
    have sq := mul_nonneg (sub_nonneg.mpr up)
      (show 0 ≤ n+(F*d-p) by linarith only [fp, bound, pp, pos])
    by_contra! h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg h fp.le
    linarith only [eq, lo, sq, nonpos]
  have cap : C+2*p*d-F*d^2 ≤ n+(F*d-p) := by
    by_contra! h
    have left := mul_le_mul_of_nonneg_left (show n+1-(F*d-p) ≤ F by omega)
      (show 0 ≤ n+1+(F*d-p) by linarith only [nn, pos])
    have right := mul_le_mul_of_nonneg_right
      (show n+1+(F*d-p) ≤ C+2*p*d-F*d^2 by omega) fp.le
    linarith only [left, right, eq, hi]
  exact ⟨pos, up, positive, cap, eq⟩

lemma divAtMatch (m F p r t h k e s : ℤ)
    (odd : m%2=1) (sg : s=1 ∨ s= -1) (even : e=1 ∨ e= -1)
    (matchF : e*F=s*m) (hx : h=F*t+p*r) (det : h*t-k*r=2*e) :
    m ∣ h ↔ m ∣ p := by
  have ee : e*e = 1 := by
    rcases even with rfl | rfl <;> ring
  have mf : m ∣ F := by
    have eq : F = e*(s*m) := by
      rw [← matchF, ← mul_assoc, ee, one_mul]
    rw [eq]
    rcases sg with rfl | rfl
    · exact ⟨e, by ring⟩
    · exact ⟨-e, by ring⟩
  obtain ⟨u, hu⟩ := mf
  constructor
  · rintro ⟨v, hv⟩
    let w := (v*(p*t-k)+k*u*t)*e
    have two : p*2 = m*w := by
      calc
        p*2 = p*2*(e*e) := by rw [ee, mul_one]
        _ = p*(h*t-k*r)*e := by rw [det]; ring
        _ = (h*(p*t-k)+k*F*t)*e := by rw [hx]; ring
        _ = m*w := by unfold w; rw [hv, hu]; ring
    refine ⟨p-(m/2)*w, ?_⟩
    calc
      p = p*(m-2*(m/2)) := by rw [show m-2*(m/2) = 1 by omega, mul_one]
      _ = m*p-(m/2)*(p*2) := by ring
      _ = m*(p-(m/2)*w) := by rw [two]; ring
  · rintro ⟨v, hv⟩
    exact ⟨u*t+v*r, by rw [hx, hu, hv]; ring⟩

lemma traceLink (F p C r t h k e : ℕ → ℤ) (d : ℕ → ℤ) (N : ℕ)
    (init : F 0 = 2 ∧ p 0 = -1 ∧ r 0 = 0 ∧ t 0 = 1 ∧
      h 0 = 2 ∧ k 0 = 1 ∧ e 0 = 1)
    (run : ∀ i < N, F (i+1) = C i+2*p i*d i-F i*(d i)^2 ∧
      p (i+1) = F i*d i-p i ∧ C (i+1) = F i ∧
      r (i+1) = r i*d i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i ∧
      h (i+1) = h i*d i+k i ∧ k (i+1) = h i) :
    ∀ i ≤ N, h i = F i*t i+p i*r i ∧ k i = C i*r i-p i*t i ∧
      h i*t i-k i*r i = 2*e i ∧ (e i = 1 ∨ e i = -1) := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨f0,p0,r0,t0,h0,k0,e0⟩ := init
    simp [f0,p0,r0,t0,h0,k0,e0]
  | succ i ih =>
    intro hi
    have lt : i < N := hi
    obtain ⟨hh,kk,det,sign⟩ := ih lt.le
    obtain ⟨ff,pp,cc,rr,tt,ee,hu,ku⟩ := run i lt
    refine ⟨?_,?_,?_,?_⟩
    · rw [hu,ff,tt,pp,rr,hh,kk]
      ring
    · rw [ku,cc,rr,pp,tt,hh]
      ring
    · rw [hu,tt,ku,rr,ee]
      calc
        _ = -(h i*t i-k i*r i) := by ring
        _ = 2*(-e i) := by rw [det]; ring
    · rw [ee]
      rcases sign with q | q <;> simp [q]

lemma continuants (d : ℕ → ℤ) (x y : ℤ) :
    ∃ f g : ℕ → ℤ, f 0=x ∧ g 0=y ∧ (∀ i, f (i+1)=f i*d i+g i ∧ g (i+1)=f i) := by
  let h : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (x,y)
    (fun i z => (z.1*d i+z.2,z.1))
  exact ⟨fun i => (h i).1, fun i => (h i).2, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩

lemma orbitInfo (D n : ℤ) (F p C d : ℕ → ℤ)
    (nn : 3 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2) (odd : D%2=1)
    (fi : F 0=2) (pi : p 0= -1) (ci : C 0=(D-1)/2)
    (digits : ∀ i, d i=(n+p i)/F i)
    (turn : ∀ i, p (i+1)=F i*d i-p i)
    (form : ∀ i, F (i+1)=(D-p (i+1)^2)/F i)
    (carry : ∀ i, C (i+1)=F i) :
    ∀ i, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
      F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 := by
  let Good (i : ℕ) := 0 < F i ∧ F i ≤ n+p i ∧ p i ≤ n ∧ (p i)^2+F i*C i=D
  have start : Good 0 := by
    unfold Good
    rw [fi,pi,ci,show (-1:ℤ)^2 = 1 by decide]
    omega
  have advance (i : ℕ) (g : Good i) :
      Good (i+1) ∧ 0<d i ∧ F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
        F (i+1)=C i+2*p i*d i-F i*(d i)^2 := by
    obtain ⟨fp,bound,pp,disc⟩ := g
    have floors : 0<d i ∧ F i*d i≤n+p i ∧ n+p i<F i*(d i+1) := by
      have low := Int.emod_nonneg (n+p i) fp.ne'
      have high := Int.emod_lt_of_pos (n+p i) fp
      rw [Int.emod_def] at low high
      rw [digits i]
      refine ⟨?_, by linarith only [low], by linarith only [high]⟩
      by_contra! h
      have nonpos := mul_nonpos_of_nonneg_of_nonpos fp.le h
      linarith only [nonpos,high,bound]
    obtain ⟨dp,floor,next⟩ := floors
    obtain ⟨_,top,pos,cap,eq⟩ := reducedStep D n (F i) (p i) (C i) (d i)
      nn lo hi fp bound pp disc dp floor next
    have step : F (i+1)=C i+2*p i*d i-F i*(d i)^2 := by
      rw [form i,turn i,← eq,add_sub_cancel_left,mul_comm _ (F i),
        Int.mul_ediv_cancel_left _ fp.ne']
    refine ⟨?_,dp,floor,next,step⟩
    unfold Good
    rw [step,turn i,carry i]
    exact ⟨pos,cap,top,eq⟩
  have inv : ∀ i, Good i := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih => exact (advance i ih).1
  intro i
  have g := inv i
  exact ⟨g.1,g.2.2.1,g.2.2.2,(advance i g).2⟩

lemma atSign (i : ℕ) (F m s : ℤ) (fp : 0 < F) (mp : 3 ≤ m)
    (sg : s=1 ∨ s= -1) (eq : (-1:ℤ)^i*F=s*m) :
    F=m ∧ (if i%2=0 then (1:ℤ) else -1)=s := by
  have parity : (-1:ℤ)^i = (-1:ℤ)^(i%2) := by
    calc
      (-1:ℤ)^i = (-1:ℤ)^(2*(i/2)+i%2) := by rw [Nat.div_add_mod]
      _ = (-1:ℤ)^(i%2) := by
        rw [pow_add, pow_mul, show (-1:ℤ)^2 = 1 by decide, one_pow, one_mul]
  rw [parity] at eq
  rcases (show i%2=0 ∨ i%2=1 by omega) with h | h <;>
    rcases sg with rfl | rfl <;> simp [h] at eq ⊢ <;> omega

-- When F is a target, the determinant exchanges m ∣ h for m ∣ p.
-- The four coordinates therefore suffice to reconstruct the whole trace.
lemma rebuild (A B T V : ℕ) (m M D s : ℤ) (par : ℕ)
    (mp : 3 ≤ m) (odd : m%2=1) (od : D%2=1)
    (sg : s=1 ∨ s= -1) (index : par = if s=1 then 0 else 1)
    (data : ∃ (Z N : ℕ) (n : ℤ),
    let z : ℕ → ℤ × ℤ × ℤ × ℤ :=
      Nat.rec (motive := fun _ => ℤ × ℤ × ℤ × ℤ) (2,-1,0,1)
        (fun _ x =>
          let d := (n+x.2.1)/x.1
          let p := x.1*d-x.2.1
          ((D-p^2)/x.1, p, x.2.2.1*d+x.2.2.2, x.2.2.1))
    ((∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
     (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    0 < (z N).2.2.1 ∧ (Z:ℤ) < M*((z N).2.2.1)^2+(2+s) ∧
    (∀ i<N, i%2=par → (z i).1=m → ¬ m ∣ (z i).2.1)) :
    ∃ (Z N : ℕ) (n : ℤ) (F p C r t e d h k : ℕ → ℤ),
    (Z = (2^108)^(2^17) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
      (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    F 0=2 ∧ p 0= -1 ∧ C 0=(D-1)/2 ∧ r 0=0 ∧ t 0=1 ∧ e 0=1 ∧ h 0=2 ∧ k 0=1 ∧
    (∀ i<N, 0<F i ∧ p i≤n ∧ (p i)^2+F i*C i=D ∧ 0<d i ∧
      F i*d i≤n+p i ∧ n+p i<F i*(d i+1) ∧
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i) ∧
    0<r N ∧ (Z:ℤ)<M*(r N)^2+(2+s) ∧
    (∀ i<N, m ∣ h i → e i*F i ≠ s*m) := by
  obtain ⟨Z,N,n,data⟩ := data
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
  let e (i : ℕ) := (-1:ℤ)^i
  let d (i : ℕ) := (n+p i)/F i
  obtain ⟨cap,mn,lo,hi,rp,cross,skip⟩ := data
  have inv := orbitInfo D n F p C d (mp.trans mn) lo hi od rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨h,k,h0,k0,both⟩ := continuants d 2 1
  have move (i : ℕ) :
      F (i+1)=C i+2*p i*d i-F i*(d i)^2 ∧ p (i+1)=F i*d i-p i ∧
      C (i+1)=F i ∧ r (i+1)=r i*d i+t i ∧ t (i+1)=r i ∧ e (i+1)= -e i ∧
      h (i+1)=h i*d i+k i ∧ k (i+1)=h i := by
    obtain ⟨_,_,_,_,_,_,step⟩ := inv i
    refine ⟨step,rfl,rfl,rfl,rfl,?_,both i⟩
    unfold e
    rw [pow_succ,mul_neg_one]
  have link := traceLink F p C r t h k e d N ⟨rfl,rfl,rfl,rfl,h0,k0,rfl⟩ (fun i _ => move i)
  refine ⟨Z,N,n,F,p,C,r,t,e,d,h,k,Or.inr cap,mn,lo,hi,rfl,rfl,rfl,rfl,rfl,rfl,h0,k0,
    ?_,rp,cross,?_⟩
  · intro i _
    obtain ⟨a,b,c,u,l,w,_⟩ := inv i
    exact ⟨a,b,c,u,l,w,move i⟩
  intro i lt dv eq
  obtain ⟨hx,_,det,es⟩ := link i lt.le
  have dvd := (divAtMatch m (F i) (p i) (r i) (t i) (h i) (k i) (e i) s
    odd sg es eq hx det).mp dv
  obtain ⟨matchF,sign⟩ := atSign i (F i) m s (inv i).1 mp sg eq
  have parity : i%2=par := by
    rw [index,← sign]
    rcases (show i%2=0 ∨ i%2=1 by omega) with hz|ho
    · simp [hz]
    · simp [ho]
  exact skip i lt parity matchF dvd

lemma oddData (a b : ℕ) (ha : a%8=5) (hb : b%8=7) :
    3 ≤ min (a:ℤ) (b:ℤ) ∧ min (a:ℤ) (b:ℤ)%2=1 ∧
    (min (a:ℤ) (b:ℤ)*max (a:ℤ) (b:ℤ))%2=1 := by
  have m : min (a:ℤ) (b:ℤ)%2=1 := by omega
  have n : max (a:ℤ) (b:ℤ)%2=1 := by omega
  refine ⟨by omega,m,?_⟩
  rw [Int.mul_emod, m, n]
  decide

-- In the first sign only odd indices can hit. In the other sign only
-- even indices can hit. Each hypothesis asks for a finite prefix of a
-- deterministic orbit, with no function witnesses or global height cap.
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
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let D := m*M
  ∃ (Z N : ℕ) (n : ℤ),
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
    (∀ i<N, i%2=1 → (z i).1=m → ¬ m ∣ (z i).2.1)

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
  b ≤ a →
  let m := min (a:ℤ) (b:ℤ)
  let M := max (a:ℤ) (b:ℤ)
  let D := m*M
  ∃ (Z N : ℕ) (n : ℤ),
    let z : ℕ → ℤ × ℤ × ℤ × ℤ :=
      Nat.rec (motive := fun _ => ℤ × ℤ × ℤ × ℤ) (2,-1,0,1)
        (fun _ x =>
          let d := (n+x.2.1)/x.1
          let p := x.1*d-x.2.1
          ((D-p^2)/x.1, p, x.2.2.1*d+x.2.2.2, x.2.2.1))
    ((∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+3) ∣ T ∧ Z = (18*A)^(2^i)) ∨
     (∃ i : ℕ, i ≤ 17 ∧ ¬ 2^(i+2) ∣ V ∧ Z = (18*B)^(2^i))) ∧
    m ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
    0 < (z N).2.2.1 ∧ (Z:ℤ) < M*((z N).2.2.1)^2+(2+(1:ℤ)) ∧
    (∀ i<N, i%2=0 → (z i).1=m → ¬ m ∣ (z i).2.1)

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro first second L mem U P sub three Q A B T V ra rb S hs R hr a b af bg c beta parP parQ m M s D
  have ha : a%8=5 := by
    unfold a
    rw [Nat.mul_assoc]
    omega
  obtain ⟨mp,odd,od⟩ := oddData a b ha bg
  by_cases lt : a < b
  · have eq : s = -1 := if_pos lt
    rw [eq]
    exact rebuild A B T V m M D (-1) 1 mp odd od (Or.inr rfl) (by decide)
      (first L mem P sub three ra rb S hs R hr af bg parP parQ lt)
  · have eq : s = 1 := if_neg lt
    rw [eq]
    exact rebuild A B T V m M D 1 0 mp odd od (Or.inl rfl) (by decide)
      (second L mem P sub three ra rb S hs R hr af bg parP parQ (le_of_not_gt lt))

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
