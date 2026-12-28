import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Reduce the quota inequalities to endpoints and the least interior minimum. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Express a scaled sample weight as a polynomial for each feasible intersection size. -/
def H1 : Prop :=
  ∀ (r k j : ℕ), j ≤ min r 2 →
    ((k.descFactorial j * (r-j).descFactorial (min r 2-j) : ℕ) : ℤ) =
      match j with
      | 0 => r.descFactorial (min r 2)
      | 1 => (k : ℤ) * max ((r : ℤ)-1) 1
      | _ + 2 => (k : ℤ) * ((k : ℤ)-1)

/-- Check only endpoints and interior minima of the quota polynomial. -/

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V),
    let n:=Fintype.card V
    let N:=G.neighborSet
    let F:=fun v=>(N v).toFinset
    let d:=fun v=>(N v).ncard
    let J:=G.Adj
    let m:=∑ v, d v^2
    let e:=G.edgeSet.ncard
    let E:=fun S:Set V=>(G.induce S).edgeSet.ncard
    let w:=fun (r:ℕ) (k:ℤ) (j:ℕ)=>match j with
    | 0=>(r.descFactorial (min r 2):ℤ)
    | 1=>k*max ((r:ℤ)-1) 1
    | _+2=>k*(k-1)
    let R:=fun u v=>Set.univ \ (N u∪N v)
    G.CliqueFree 3 → 16≤n → ¬ G.Colorable 4 →
    934*n^2<10000*e → 8*e≤n^2 →
    2*m≤n*e → 11240*m+931*n^3<14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard<3*n ∧ 2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e) →
    (¬ ∃ φ:V → Fin 5, ∀ x y, J x y → φ x+1=φ y ∨ φ y+1=φ x) →
    (∀ x y, ¬ J x y → 2*(N x∪N y).ncard<n) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ J a b ∧ ¬ J a c ∧ ¬ J b c ∧ n≤2*(N a∪N b∪N c).ncard) →
    10*n*e<6*m+n^3 →
    3*n*m+8*e^2<2*n^2*e+6*(∑ v, d v^3) →
    (∀ v, 4*E (Set.univ \ N v)<(n-1-d v)*(n-2*d v)) →
    (∀ v, 16*d v<5*n) → (∃ v, 4*d v≤n) →
    (∀ x y, J x y → 2*(d x+d y)≤n) →
    (∀ S, n≤2*S.ncard → 2*S.ncard^2<25*E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, J u v ∧ d u≤d v ∧ 41*n<250*d u ∧ 4*e≤n*(d u+d v) ∧
    (∀ x y, J x y → d x+d y≤d u+d v) ∧ 625*(R u v).ncard<392*n ∧
    1000*E (R u v)<47*n^2 ∧ 3*n^2<400*E (N u∪N v) ∧ 250*E (N u∪N v)<11*n^2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ J a b ∧ J b c ∧ J c z ∧ J z a ∧
    n≤8*(N a∩N c).ncard ∧
    ∀ A ∈ ({F a∪F c, F b∪F z, F a∩F c, F a, F c}:Finset _),
    ∀ P∈({F a∪F c,F b∪F z,∅}:Finset _),
    let B:=P\A
    let C:=univ\(A∪B)
    let t:ℤ:=(n/2:ℕ)-(#A:ℤ)
    let l:=max 0 (t-#C)
    let h:=min (#B:ℤ) t
    let p:=fun (k:ℤ)=> ∑ f ∈ G.edgeFinset, w #B k #(f.toFinset∩B)*w #C (t-k) #(f.toFinset∩C)
    ∀ k, l≤k → k≤h →
    (k=l ∨ k=h ∨ (p k<p (k-1) ∧ p k≤p (k+1))) →
    ((n^2/50+1:ℕ):ℤ)*(w #B 0 0*w #C 0 0)≤p k) →
    ∃ S:Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

/-- The two pool intersections of an edge contain at most two vertices in total.
    Thus the signed sum in the quota test has degree at most two. -/
theorem quota_quadratic {V : Type} [DecidableEq V] (edges : Finset (Sym2 V))
    (B C : Finset V) (hBC : Disjoint B C) (t : ℤ) :
    let w := fun (r : ℕ) (k : ℤ) (j : ℕ) => match j with
      | 0 => (r.descFactorial (min r 2) : ℤ)
      | 1 => k * max ((r : ℤ)-1) 1
      | _+2 => k*(k-1)
    ∃ a b c : ℤ, ∀ k : ℤ,
      (∑ f ∈ edges, w #B k #(f.toFinset ∩ B) * w #C (t-k) #(f.toFinset ∩ C)) =
        a*k^2 + b*k + c := by
  classical
  dsimp only
  let u : ℤ := (#B).descFactorial (min #B 2)
  let v : ℤ := (#C).descFactorial (min #C 2)
  let b₁ : ℤ := max ((#B : ℤ)-1) 1
  let c₁ : ℤ := max ((#C : ℤ)-1) 1
  let weight := fun (x q₀ q₁ : ℤ) (j : ℕ) => match j with
    | 0 => q₀
    | 1 => x*q₁
    | _+2 => x*(x-1)
  have term (i j : ℕ) (hij : i+j ≤ 2) :
      ∃ a b c : ℤ, ∀ k : ℤ,
        weight k u b₁ i * weight (t-k) v c₁ j =
          a*k^2 + b*k + c := by
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> try omega
    · exact ⟨0, 0, u*v, fun k => by ring⟩
    · exact ⟨0, -(u*c₁), u*t*c₁, fun k => by ring⟩
    · exact ⟨u, u*(1-2*t), u*t*(t-1), fun k => by ring⟩
    · exact ⟨0, b₁*v, 0, fun k => by ring⟩
    · exact ⟨-(b₁*c₁), b₁*c₁*t, 0, fun k => by ring⟩
    · exact ⟨v, -v, 0, fun k => by ring⟩
  induction edges using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | @insert f edges hf ih =>
    have hDisjoint : Disjoint (f.toFinset ∩ B) (f.toFinset ∩ C) :=
      hBC.mono inter_subset_right inter_subset_right
    have hTotal : #(f.toFinset ∩ B) + #(f.toFinset ∩ C) ≤ 2 := by
      rw [← card_union_of_disjoint hDisjoint, ← inter_union_distrib_left]
      refine (card_le_card inter_subset_left).trans ?_
      rw [Sym2.card_toFinset]
      split <;> decide
    obtain ⟨a, b, c, hTerm⟩ := term _ _ hTotal
    obtain ⟨d, e, g, hSum⟩ := ih
    refine ⟨a+d, b+e, c+g, fun k => ?_⟩
    rw [sum_insert hf, hSum]
    change weight k u b₁ _ * weight (t-k) v c₁ _ + _ = _
    rw [hTerm]
    ring

/-- A quadratic has at most one integer with strict descent on its left
    and weak ascent on its right. -/
theorem quota_interior_unique (a b c : ℤ) :
    Set.Subsingleton {k : ℤ |
      let p := fun x => a*x^2 + b*x + c
      p k < p (k-1) ∧ p k ≤ p (k+1)} := by
  suffices h : ∀ i j : ℤ, i < j →
      a*i^2+b*i+c < a*(i-1)^2+b*(i-1)+c →
      a*i^2+b*i+c ≤ a*(i+1)^2+b*(i+1)+c →
      a*j^2+b*j+c < a*(j-1)^2+b*(j-1)+c → False by
    intro i hi j hj
    obtain ⟨hiL, hiR⟩ := hi
    obtain ⟨hjL, hjR⟩ := hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (h i j hij hiL hiR hjL).elim
    · rfl
    · exact (h j i hji hjL hjR hiL).elim
  intro i j hij hiL hiR hjL
  have ha : 0 ≤ a := by nlinarith only [hiL, hiR]
  have hgap : 0 ≤ j-i-1 := by omega
  nlinarith only [hiR, hjL, mul_nonneg ha hgap]

/-- On a finite interval, the selected tests are equivalent to all quota tests. -/
theorem quota_checks_iff (q : ℤ → ℤ) (lo hi bound : ℤ) :
    (∀ k, lo ≤ k → k ≤ hi →
      (k = lo ∨ k = hi ∨ (q k < q (k-1) ∧ q k ≤ q (k+1))) → bound ≤ q k) ↔
    (∀ k, lo ≤ k → k ≤ hi → bound ≤ q k) := by
  refine ⟨?_, fun h k hl hh _ => h k hl hh⟩
  intro h k hklo hkhi
  classical
  let I := Icc lo hi
  have hk : k ∈ I := mem_Icc.mpr ⟨hklo, hkhi⟩
  obtain ⟨m, hm, hMin⟩ := exists_min_image I q ⟨k, hk⟩
  let M := I.filter fun i => q i = q m
  have hmM : m ∈ M := mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨j, hj, hFirst⟩ := exists_min_image M (fun i => i) ⟨m, hmM⟩
  obtain ⟨hjI, hjq⟩ := mem_filter.mp hj
  obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hjI
  have hSelected : j = lo ∨ j = hi ∨ (q j < q (j-1) ∧ q j ≤ q (j+1)) := by
    by_cases hl : j = lo
    · exact Or.inl hl
    by_cases hr : j = hi
    · exact Or.inr (Or.inl hr)
    have hLeft : j-1 ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
    have hRight : j+1 ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
    have hLeftStrict : q j < q (j-1) := by
      have hBound := hMin (j-1) hLeft
      by_contra! hn
      have hEqual : q (j-1) = q m := by omega
      have hEarlier : j ≤ j-1 := hFirst (j-1) (mem_filter.mpr ⟨hLeft, hEqual⟩)
      omega
    exact Or.inr (Or.inr ⟨hLeftStrict, by simpa only [hjq] using hMin (j+1) hRight⟩)
  have hBound := h j hjlo hjhi hSelected
  rw [hjq] at hBound
  exact hBound.trans (hMin k hk)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hCast hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hBound⟩ := hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  intro A hA P hP
  dsimp only
  intro k hlo hhi _
  let B := P \ A
  let C := (univ : Finset V) \ (A ∪ B)
  let t : ℤ := (Fintype.card V / 2 : ℕ) - (#A : ℤ)
  change max 0 (t - #C) ≤ k at hlo
  change k ≤ min (#B : ℤ) t at hhi
  have hk0 : 0 ≤ k := (le_max_left _ _).trans hlo
  have hkB : k ≤ #B := hhi.trans (min_le_left _ _)
  have hkt : k ≤ t := hhi.trans (min_le_right _ _)
  have htC : t - #C ≤ k := (le_max_right _ _).trans hlo
  have hkCast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hlCast : ((Fintype.card V / 2 - (#A+k.toNat) : ℕ) : ℤ) = t-k := by
    dsimp [t] at hkt ⊢
    omega
  have hHalf : #A+k.toNat ≤ Fintype.card V / 2 := by dsimp [t] at hkt; omega
  have hk' : k.toNat ≤ #B := by omega
  have hl' : Fintype.card V / 2 - (#A+k.toNat) ≤ #C := by omega
  have hSmall (f : Sym2 V) (D : Finset V) : #(f.toFinset ∩ D) ≤ min #D 2 := by
    refine le_min (card_le_card inter_subset_right) ((card_le_card inter_subset_left).trans ?_)
    rw [Sym2.card_toFinset]
    split <;> decide
  have hOld := hBound A hA P hP k.toNat hHalf hk' hl'
  simp only [Nat.descFactorial_zero, Nat.sub_zero, one_mul] at hOld
  change (Fintype.card V^2/50+1) *
      ((#B).descFactorial (min #B 2) * (#C).descFactorial (min #C 2)) ≤
    ∑ f ∈ G.edgeFinset,
      (k.toNat.descFactorial #(f.toFinset ∩ B) *
        (#B-#(f.toFinset ∩ B)).descFactorial (min #B 2-#(f.toFinset ∩ B))) *
      ((Fintype.card V/2-(#A+k.toNat)).descFactorial #(f.toFinset ∩ C) *
        (#C-#(f.toFinset ∩ C)).descFactorial (min #C 2-#(f.toFinset ∩ C))) at hOld
  have hInt := Int.ofNat_le.mpr hOld
  simp only [Nat.cast_mul, Nat.cast_sum] at hInt
  refine hInt.trans_eq (Finset.sum_congr rfl fun f _ => ?_)
  rw [← Nat.cast_mul _ ((#B-#(f.toFinset ∩ B)).descFactorial _),
    ← Nat.cast_mul _ ((#C-#(f.toFinset ∩ C)).descFactorial _),
    hCast _ _ _ (hSmall f B), hCast _ _ _ (hSmall f C), hkCast, hlCast]

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
