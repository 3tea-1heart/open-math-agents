import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
Separate a shortest residual odd cycle of length nine from longer cycles.
A residual walk between two cycle vertices cannot close a shorter odd walk
with either of the two cycle arcs.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 let k := 9
 k+d u+d v≤n → ∀ f : ℕ→R,
 let A := (G.induce R).Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m + (j-i)) then k ≤ m + (j-i) else j-i ≤ m) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+d u+d v≤n → ∀ f : ℕ→R,
 let A := (G.induce R).Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m + (j-i)) then k ≤ m + (j-i) else j-i ≤ m) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

section Helpers

private lemma join_segments {W : Type} {J : SimpleGraph W}
    {p q : ℕ} {g h : ℕ → W} (hg : ∀ i < p, J.Adj (g i) (g (i+1)))
    (hh : ∀ i < q, J.Adj (h i) (h (i+1)))
    (hgh : g p = h 0) (hhg : h q = g 0) (hp : 0 < p) :
    ∃ w : ℕ → W, w (p+q) = w 0 ∧ ∀ i < p+q, J.Adj (w i) (w (i+1)) := by
  let w (i : ℕ) := if i < p then g i else h (i-p)
  refine ⟨w, ?_, ?_⟩
  · simpa [w, if_neg (show ¬ p+q < p by omega), if_pos hp] using hhg
  · intro i hi
    by_cases hnext : i+1 < p
    · simpa [w, if_pos (show i < p by omega), if_pos hnext] using hg i (by omega)
    · by_cases hcur : i < p
      · simpa [w, if_pos hcur, if_neg hnext, show i+1-p=0 by omega,
          show i+1=p by omega, hgh] using hg i hcur
      · simpa [w, if_neg hcur, if_neg hnext, show i+1-p=i-p+1 by omega]
          using hh (i-p) (by omega)

private lemma allowed_gap {W : Type} {J : SimpleGraph W} {k : ℕ}
    {f : ℕ → W} (hf : f k = f 0)
    (he : ∀ i < k, J.Adj (f i) (f (i+1)))
    (hmin : ∀ l < k, Odd l → ¬ ∃ g : ℕ → W, g l = g 0 ∧ ∀ i < l, J.Adj (g i) (g (i+1)))
    {i j m : ℕ} (hij : i ≤ j) (hj : j < k)
    {p : ℕ → W} (hp : ∀ t < m, J.Adj (p t) (p (t+1)))
    (hpi : p 0 = f i) (hpj : p m = f j) :
    (Odd (m + (j-i)) → k ≤ m + (j-i)) ∧
    (Odd (m + (k-(j-i))) → k ≤ m + (k-(j-i))) := by
  constructor
  · intro hodd
    by_contra! hlt
    let g (t : ℕ) := p (m-t)
    have hg : ∀ t < m, J.Adj (g t) (g (t+1)) := by
      intro t ht
      simpa [g, show m-(t+1)+1=m-t by omega] using (hp (m-(t+1)) (by omega)).symm
    by_cases hm : m = 0
    · have hret : f j = f i := by simpa [hm, hpi] using hpj.symm
      apply hmin (j-i) (by omega) (by simpa [hm] using hodd)
      refine ⟨fun t => f (i+t), ?_, ?_⟩
      · simpa [show i+(j-i)=j by omega] using hret
      · intro t ht
        simpa [Nat.add_assoc] using he (i+t) (by omega)
    · apply hmin (m+(j-i)) hlt hodd
      exact join_segments hg (h := fun t => f (i+t))
        (fun t ht => by simpa [Nat.add_assoc] using he (i+t) (by omega))
        (by simpa [g] using hpi)
        (by simpa [g, show i+(j-i)=j by omega] using hpj.symm)
        (by omega)
  · intro hodd
    by_contra! hlt
    let g (t : ℕ) := if t < k-j then f (j+t) else f (t-(k-j))
    have hg : ∀ t < k-(j-i), J.Adj (g t) (g (t+1)) := by
      intro t ht
      by_cases hn : t+1 < k-j
      · simpa [g, if_pos hn, if_pos (show t < k-j by omega), Nat.add_assoc]
          using he (j+t) (by omega)
      · by_cases hc : t < k-j
        · simpa [g, if_neg hn, if_pos hc, show t+1-(k-j)=0 by omega,
            show j+t+1=k by omega, hf] using he (j+t) (by omega)
        · simpa [g, if_neg hn, if_neg hc, show t+1-(k-j)=t-(k-j)+1 by omega]
            using he (t-(k-j)) (by omega)
    have hlen : 0 < k-(j-i) := by omega
    have hodd' : Odd (k-(j-i)+m) := by rwa [Nat.add_comm]
    apply hmin (k-(j-i)+m) (by omega) hodd'
    exact join_segments hg hp
      (by simpa [g, if_neg (show ¬ k-(j-i) < k-j by omega),
        show k-(j-i)-(k-j)=i by omega] using hpi.symm)
      (by simpa [g, if_pos (show 0 < k-j by omega)] using hpj) hlen

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h9 hlong V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees _ _ hweights
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let A := (G.induce R).Adj
  have hgap (i j m : ℕ) (g : ℕ → R) (hij : i ≤ j) (hj : j < k)
      (hgi : g 0 = f i) (hgj : g m = f j) (hg : ∀ t < m, A (g t) (g (t+1))) :
      if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m := by
    have ⟨hdir, hwrap⟩ := @allowed_gap _ (G.induce R) k f hclosed hadj hmin i j m
      hij hj g hg hgi hgj
    split
    · exact hdir ‹_›
    · rename_i heven
      have hreverse : Odd (m+(k-(j-i))) := by
        simp only [Nat.odd_iff] at hodd heven ⊢
        omega
      have := hwrap hreverse
      omega
  by_cases h : k = 9
  · subst k
    exact h9 V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize f
      hclosed hadj hinj hchord hmin htwo hdegrees hgap hweights
  · have hk' : 11 ≤ k := by
      have := Nat.odd_iff.mp hodd
      omega
    exact hlong V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres k hk' hodd hsize f
      hclosed hadj hinj hchord hmin htwo hdegrees hgap hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
