import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
If deleting a cycle vertex leaves a bipartite residual graph, each anchor
side has a two-edge path from that vertex into each residual color class.
Otherwise, every cycle vertex can be avoided by another long odd cycle.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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

private lemma recolor_missing_class {V : Type} {G : SimpleGraph V}
    {R : Set V} {u v : V} (ht : G.CliqueFree 3) (z : R)
    (hR : ∀ x, ¬ G.Adj u x → ¬ G.Adj v x → x ∈ R)
    (c : ((G.induce R).induce {x | x ≠ z}).Coloring (Fin 2)) (j : Fin 2)
    (hmiss : ¬ ∃ x y, c x = j ∧ G.Adj u y ∧ G.Adj z.1 y ∧ G.Adj x.1.1 y) :
    G.Colorable 4 := by
  classical
  let Fill := {x : R // x ≠ z}
  let P : Fin 2 ⊕ Fin 2 → V → Prop
    | .inl i, x =>
        if i = 0 then x = z.1 ∨ (G.Adj u x ∧ ¬ G.Adj z.1 x) else G.Adj v x
    | .inr i, x =>
        (∃ b : Fill, b.1.1 = x ∧ c b = i) ∨ (i = j ∧ G.Adj u x ∧ G.Adj z.1 x)
  have hU {x y : V} (hx : G.Adj u x) (hy : G.Adj u y) (he : G.Adj x y) : False :=
    (G.isIndepSet_neighborSet_of_triangleFree ht u) hx hy he.ne he
  have hV {x y : V} (hx : G.Adj v x) (hy : G.Adj v y) (he : G.Adj x y) : False :=
    (G.isIndepSet_neighborSet_of_triangleFree ht v) hx hy he.ne he
  have independent (i : Fin 2 ⊕ Fin 2) {x y : V} (hx : P i x) (hy : P i y)
      (he : G.Adj x y) : False := by
    cases i with
    | inl i =>
        by_cases hi : i = 0
        · simp only [P, if_pos hi] at hx hy
          rcases hx with rfl | ⟨hx, hnx⟩ <;> rcases hy with rfl | ⟨hy, hny⟩
          · exact G.irrefl he
          · exact hny he
          · exact hnx he.symm
          · exact hU hx hy he
        · simp only [P, if_neg hi] at hx hy
          exact hV hx hy he
    | inr i =>
        change (∃ b : Fill, b.1.1 = x ∧ c b = i) ∨ _ at hx
        change (∃ b : Fill, b.1.1 = y ∧ c b = i) ∨ _ at hy
        rcases hx with ⟨X, rfl, hcX⟩ | ⟨rfl, huX, hzX⟩
        · rcases hy with ⟨Y, rfl, hcY⟩ | ⟨rfl, huY, hzY⟩
          · exact c.valid he (hcX.trans hcY.symm)
          · exact hmiss ⟨X, y, hcX, huY, hzY, he⟩
        · rcases hy with ⟨Y, rfl, hcY⟩ | ⟨_, huY, hzY⟩
          · exact hmiss ⟨Y, x, hcY, huX, hzX, he.symm⟩
          · exact hU huX huY he
  have cover (x : V) : ∃ i, P i x := by
    by_cases hx : x = z.1
    · exact ⟨.inl 0, by simp [P, hx]⟩
    by_cases hu : G.Adj u x
    · by_cases hz : G.Adj z.1 x
      · exact ⟨.inr j, Or.inr ⟨rfl, hu, hz⟩⟩
      · exact ⟨.inl 0, by simpa [P, hx, hu] using hz⟩
    by_cases hv : G.Adj v x
    · exact ⟨.inl 1, by simpa [P] using hv⟩
    let X : Fill := ⟨⟨x, hR x hu hv⟩, fun h => hx (congrArg Subtype.val h)⟩
    exact ⟨.inr (c X), Or.inl ⟨X, rfl, rfl⟩⟩
  let color (x : V) := (cover x).choose
  have proper {x y : V} (he : G.Adj x y) : color x ≠ color y := by
    intro h
    have hx := (cover x).choose_spec
    have hy := (cover y).choose_spec
    change P (color x) x at hx
    change P (color y) y at hy
    rw [← h] at hy
    exact independent _ hx hy he
  simpa using (SimpleGraph.Coloring.mk color proper).colorable

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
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
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 (∃ i<k,(L i).Colorable 2 ∧ ∀ (c : (L i).Coloring (Fin 2)) (j : Fin 2) b,
   (b=u ∨ b=v) → ∃ x y,c x=j ∧ a b y ∧ a (f i).1 y ∧ a x.1.1 y) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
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
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 (∀ i<k,∃ x,∃ w : (L i).Walk x x,w.IsCycle ∧ Odd w.length ∧ k≤w.length) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hcolor havoid V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hall hweights
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let J := G.induce R
  let L (i : ℕ) := J.induce {z | z ≠ f i}
  by_cases h : ∃ i < k, (L i).Colorable 2
  · obtain ⟨i, hik, hb⟩ := h
    have hpaths (c : (L i).Coloring (Fin 2)) (j : Fin 2) (b : V) (hb' : b = u ∨ b = v) :
        ∃ x y, c x = j ∧ G.Adj b y ∧ G.Adj (f i).1 y ∧ G.Adj x.1.1 y := by
      by_contra hmiss
      apply h4
      rcases hb' with rfl | rfl
      · exact recolor_missing_class ht (f i)
          (v := v) (fun x hx hy => ⟨Set.mem_univ x, fun H => H.elim hx hy⟩) c j hmiss
      · exact recolor_missing_class ht (f i)
          (v := u) (fun x hx hy => ⟨Set.mem_univ x, fun H => H.elim hy hx⟩) c j hmiss
    exact hcolor V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub
      hcomp hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip
      hres k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hT hall
      ⟨i, hik, hb, hpaths⟩ hweights
  · have hcycles (i : ℕ) (hik : i < k) :
        ∃ x, ∃ w : (L i).Walk x x, w.IsCycle ∧ Odd w.length ∧ k ≤ w.length := by
      obtain ⟨x, w, hw, ho⟩ := odd_cycle_of_not_two_colorable _ (fun hb => h ⟨i, hik, hb⟩)
      have hlen : k ≤ w.length := by
        by_contra! hlt
        apply hmin w.length hlt ho
        exact ⟨fun j => (w.getVert j).1, by simp, fun j hj => w.adj_getVert_succ hj⟩
      exact ⟨x, w, hw, ho, hlen⟩
    exact havoid V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub
      hcomp hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip
      hres k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hT hall
      hcycles hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
