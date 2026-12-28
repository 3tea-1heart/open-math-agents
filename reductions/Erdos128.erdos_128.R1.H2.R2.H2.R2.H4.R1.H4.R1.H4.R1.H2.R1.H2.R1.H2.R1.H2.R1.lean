import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
Delete the chosen shortest residual odd cycle. Its complement inside the
remainder is bipartite or contains a vertex-disjoint odd cycle of at least
the same length. The latter case uses at least twice as many residual vertices.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- A shortest odd closed walk is a cycle. Removing a proper closed subwalk
gives two shorter closed walks, one of which must have odd length. -/
private lemma odd_cycle_of_not_two_colorable {W : Type} (G : SimpleGraph W)
    (h : ¬ G.Colorable 2) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length := by
  classical
  have hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨a, w, hw⟩ := h
    exact ⟨w.length, a, w, Nat.not_even_iff_odd.mp hw, rfl⟩
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  exact ⟨a, w, hwCycle, hwOdd⟩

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
 ∀ k : ℕ, 11≤k → Odd k → k+d u+d v≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m + (j-i)) then k ≤ m + (j-i) else j-i ≤ m) →
 let T := (f '' Set.Iio k)ᶜ
 (J.induce T).Colorable 2 →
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
 let J := G.induce R
 let A := J.Adj
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f (Set.Iio k) →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => G.Adj x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m + (j-i)) then k ≤ m + (j-i) else j-i ≤ m) →
 let T := (f '' Set.Iio k)ᶜ
 2*k≤R.ncard →
 (∃ a,∃ w : (J.induce T).Walk a a,w.IsCycle ∧ Odd w.length ∧ k≤w.length) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hb hn V _ G _ u v
  dsimp only
  intro ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hweights
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let J := G.induce R
  let T : Set R := (f '' Set.Iio k)ᶜ
  by_cases hT : (J.induce T).Colorable 2
  · exact hb V G u v ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres k hk hodd hsize f
      hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hweights
  · obtain ⟨a, w, hw, ho⟩ := odd_cycle_of_not_two_colorable (J.induce T) hT
    have hlen : k ≤ w.length := by
      by_contra! hlt
      apply hmin w.length hlt ho
      exact ⟨fun i => (w.getVert i).1, by simp, fun i hi => w.adj_getVert_succ hi⟩
    have hcard : w.length ≤ T.ncard := by
      let g (i : Fin w.length) := w.getVert i
      have hindex (i : Fin w.length) : (i : ℕ) ≤ w.length - 1 := by
        have := i.isLt
        omega
      have hg : Function.Injective g := fun i j hij =>
        Fin.ext (hw.getVert_injOn' (hindex i) (hindex j) hij)
      simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective g hg
    have himage : (f '' Set.Iio k).ncard = k := by
      rw [hinj.ncard_image, Set.ncard_Iio_nat]
    have hsumR := Set.ncard_add_ncard_compl (f '' Set.Iio k)
    change (f '' Set.Iio k).ncard + T.ncard = R.ncard at hsumR
    have hr : 2*k ≤ R.ncard := by omega
    exact hn V G u v ht hnV hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres k hk hodd hsize f
      hclosed hadj hinj hchord hmin htwo hdegrees hgap hr ⟨a,w,hw,ho,hlen⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
