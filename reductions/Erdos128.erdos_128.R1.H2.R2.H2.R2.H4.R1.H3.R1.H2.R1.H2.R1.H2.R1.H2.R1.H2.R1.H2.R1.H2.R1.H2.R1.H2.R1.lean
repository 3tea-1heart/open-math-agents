import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduce the half-cut problem to exact mass and pairwise adjacent fractional blocks. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (B : Type) [Fintype B] (a : B → ℚ) (p : B → B → ℚ) (x : B → ℚ) (M : ℚ),
    (∀ i, 0 ≤ x i ∧ x i ≤ a i) → (∀ i j, 0 ≤ p i j) → (∀ i, p i i = 0) →
    0 ≤ M → M ≤ ∑ i, x i →
    ∃ y : B → ℚ, (∀ i, 0 ≤ y i ∧ y i ≤ a i) ∧ (∑ i, y i) = M ∧
      (∑ i, ∑ j, p i j * y i * y j) ≤ (∑ i, ∑ j, p i j * x i * x j) ∧
      ∀ i j, i ≠ j → p i j = 0 → p j i = 0 →
        y i = 0 ∨ y i = a i ∨ y j = 0 ∨ y j = a j

def H2 : Prop :=
  ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
    (c:G.Coloring (Fin 3)) (u v:V),
    let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
    let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
    let k:=n/2+1
    let S (i:Fin 3×Fin 3):=
      univ.filter fun x=>c x=i.1∧(if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2
    let A i:=#(S i);let m i z:=#((S i).filter fun x=>G.Adj x z)
    let p i j:=∑ z∈S j,m i z;let Q (w:_→ℚ):=∑ i,∑ j,↑(p i j)*w i*w j
    let t (T:Finset V):=∑ x∈T,d x;let L:=23*n/200+1
    let U:=fun (i:Fin 3×Fin 3)=>
      if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (d u+d v-L)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
    C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
    (∀ I:Set V,G.IsIndepSet I→5*I.ncard<2*n)→
    (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x+1=f y ∨ f y+1=f x)→
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n)→
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
    (∀ x y,G.Adj x y→n≤2*(d x+d y))→
    n*e≤2*(∑ x,d x^2)→10*n*e<6*(∑ x,d x^2)+n^3→
    3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
    11240*(∑ x,d x^2)+931*n^3<14163*n*e→
    (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
    G.Adj u v→c u=0→c v=2→500*(d u+d v)<361*n→
    (∀ x y,G.Adj x y→d x+d y≤d u+d v)→
    1000*E (Set.univ \ (N u∪N v))<43*n^2→
    (∃ a b z,¬ G.Adj a b∧¬ G.Adj a z∧¬ G.Adj b z ∧
      n≤2*(N a∪N b∪N z).ncard)→
    (16≤n→∃ a b c d,a ≠ c∧b ≠ d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a)→
    (∀ i j,
      let a:=A i;let b:=A j;let p₀:=p j i;let q:=#(S i∩S j)+p₀;
      let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
      a*b*k+n*q+b*t (S i)+a*t (S j)≤n*(a*b)+q*k+t (S i∩S j)+W i j+W j i+
        (∑ l,min (A l*(a*b-p₀)) (min (b*p i l) (a*p j l))))→
    (∀ w:_→ℚ,(∀ i,w i∈Set.Icc 0 1)→↑(n/2)≤∑ i,↑(A i)*w i→
      ∃ y:_→ℚ,(∀ i,y i∈Set.Icc 0 1)∧(∑ i,↑(A i)*y i)=↑(n/2)∧
      (∀ i j,i≠j→p i j+p j i=0→y i=0∨y i=1∨y j=0∨y j=1)∧
      (n:ℚ)^2<25*Q y∧Q y≤Q w)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound hcut
  refine h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound ?_
  intro w hw hmass
  let B := Fin 3 × Fin 3
  let S (i : B) : Finset V :=
    univ.filter fun x => c x = i.1 ∧
      (if G.Adj u x then 0 else if G.Adj v x then 1 else 2) = i.2
  let A (i : B) : ℚ := ↑(#(S i))
  let p (i j : B) : ℕ := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
  let q (i j : B) : ℚ := ↑(p i j) * (A i)⁻¹ * (A j)⁻¹
  let M : ℚ := ↑(Fintype.card V / 2 : ℕ)
  let x (i : B) := A i * w i
  have hA (i : B) : 0 ≤ A i := by dsimp [A]; positivity
  have hx (i : B) : 0 ≤ x i ∧ x i ≤ A i :=
    ⟨mul_nonneg (hA i) (hw i).1, mul_le_of_le_one_right (hA i) (hw i).2⟩
  have hq (i j : B) : 0 ≤ q i j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (hA i))) (inv_nonneg.mpr (hA j))
  have hpDiag (i : B) : p i i = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hzColor : c z = i.1 := (Finset.mem_filter.mp hz).2.1
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, haz⟩ := Finset.mem_filter.mp ha
    have haColor : c a = i.1 := (Finset.mem_filter.mp ha).2.1
    exact c.valid haz (haColor.trans hzColor.symm)
  have hqDiag (i : B) : q i i = 0 := by simp [q, hpDiag]
  obtain ⟨z, hz, hzMass, hzValue, hzPair⟩ :=
    h1 B A q x M hx hq hqDiag (Nat.cast_nonneg _) hmass
  let y (i : B) := z i / A i
  have hy (i : B) : y i ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (hz i).1 (hA i), ?_⟩
    rcases (hA i).eq_or_lt with hzero | hpos
    · simp [y, ← hzero]
    · exact (div_le_one hpos).mpr (hz i).2
  have hRecover (i : B) : A i * y i = z i := by
    by_cases ha : A i = 0
    · have hz0 : z i = 0 := le_antisymm (ha ▸ (hz i).2) (hz i).1
      simp [ha, hz0]
    · rw [mul_comm]
      exact div_mul_cancel₀ _ ha
  have hyMass : (∑ i, A i * y i) = M := by simpa only [hRecover] using hzMass
  have hPair (i j : B) (hij : i ≠ j) (hp : p i j + p j i = 0) :
      y i = 0 ∨ y i = 1 ∨ y j = 0 ∨ y j = 1 := by
    have hp₁ : p i j = 0 := by omega
    have hp₂ : p j i = 0 := by omega
    have endWeight (k : B) (hk : z k = A k) : y k = 0 ∨ y k = 1 := by
      by_cases ha : A k = 0
      · exact Or.inl (by simp [y, ha])
      · exact Or.inr (by simp [y, hk, ha])
    rcases hzPair i j hij (by simp [q, hp₁]) (by simp [q, hp₂]) with h | h | h | h
    · exact Or.inl (by simp [y, h])
    · rcases endWeight i h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by simp [y, h])))
    · exact Or.inr (Or.inr (endWeight j h))
  have hpLeft (i j : B) (ha : A i = 0) : p i j = 0 := by
    have hs : S i = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp ha)
    simp [p, hs]
  have hpRight (i j : B) (ha : A j = 0) : p i j = 0 := by
    have hs : S j = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp ha)
    simp [p, hs]
  have hValue : (∑ i, ∑ j, (↑(p i j) : ℚ) * y i * y j) ≤
      (∑ i, ∑ j, (↑(p i j) : ℚ) * w i * w j) := by
    have leftTerm (i j : B) : (↑(p i j) : ℚ) * y i * y j = q i j * z i * z j := by
      dsimp only [q, y]
      simp only [div_eq_mul_inv]
      ring
    have rightTerm (i j : B) : q i j * x i * x j = (↑(p i j) : ℚ) * w i * w j := by
      by_cases hi : A i = 0
      · simp [q, hpLeft _ _ hi]
      by_cases hj : A j = 0
      · simp [q, hpRight _ _ hj]
      dsimp only [q, x]
      calc
        _ = (↑(p i j) : ℚ) * ((A i)⁻¹ * A i) * ((A j)⁻¹ * A j) * w i * w j := by ring
        _ = _ := by simp [hi, hj]
    simpa only [← leftTerm, rightTerm] using hzValue
  exact ⟨y, hy, hyMass, hPair, hcut y hy (le_of_eq hyMass.symm), hValue⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
