import OMAReductions.R_erdos_576_R1

-- Reduction erdos-576.R1.H2.R1 of step erdos-576.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_erdos_576_R1_H2_R1

open Filter OMA.S_erdos_576 Finset
open scoped Classical

/- A sufficient array criterion for the lower bound in the cube problem.

Each occupied cell (i,j) supplies a perfect matching u ↦ u * F i j between
two fibres. In a cube, vertices of each colour have pairwise common
neighbours. Thus even after projection the four rows are distinct and
the four columns are distinct. The cube is K₄,₄ minus a matching.

Number one opposite pair by 0. Once the other six vertices are fixed
relative to this pair, all six entries away from row and column 0
normalize to the same group element. No commutativity is needed.

H1 asks for a dense partial array and a short list of six-cell sets.
Each normalized configuration needs just ONE of its four hexagons on
the list. The same hexagon can cover many configurations, regardless of
the choice of the opposite pair, group element or lift. H1 is the open
construction input. The allowed interval of scales includes powers of two.

H2 is an independent finite alteration bound. A route to it is to sample
points at rate 1/r and strike one point per surviving six-set. Their
expected number is at most |B|/r^6, at most half the expected sample size.

Thinning the base cells loses only a constant. Each retained cell then
gives q^2 distinct edges on 2*q^5 vertices, plus isolated vertices to
reach any large n. The proof keeps these constants explicit. -/

private lemma common : ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k := by decide

private lemma cube_sides {V : Type} {G : SimpleGraph V} (cube : ContainsQ3 G) :
    ∃ x y : Fin 4 → V, Function.Injective x ∧ Function.Injective y ∧
      ∀ i j, i ≠ j → G.Adj (x i) (y j) := by
  obtain ⟨f,inj,adj⟩ := cube
  let a : Fin 4 → Fin 3 → Bool :=
    ![![false,false,false],![false,true,true],![true,false,true],![true,true,false]]
  let b : Fin 4 → Fin 3 → Bool :=
    ![![true,true,true],![true,false,false],![false,true,false],![false,false,true]]
  have ai : ∀ i j, a i = a j → i = j := by decide +revert
  have bi : ∀ i j, b i = b j → i = j := by decide +revert
  have edges : ∀ i j, i ≠ j →
      (univ.filter fun k => a i k ≠ b j k).card = 1 := by decide +revert
  refine ⟨f ∘ a,f ∘ b,inj.comp (fun {i j} => ai i j),inj.comp (fun {i j} => bi i j),?_⟩
  intro i j h
  apply adj
  rw [Q3,SimpleGraph.fromRel_adj]
  have t := edges i j h
  exact ⟨fun eq => by rw [eq] at t; simp at t, Or.inl t⟩

-- Use the common neighbours to orient every required edge consistently.
private lemma directed {V : Type} (R : V → V → Prop)
    (sep : ∀ u v w, R u v → R v w → False)
    (cube : ContainsQ3 (SimpleGraph.fromRel R)) :
    ∃ x y : Fin 4 → V, Function.Injective x ∧ Function.Injective y ∧
      ∀ i j, i ≠ j → R (x i) (y j) := by
  obtain ⟨x,y,xi,yi,e⟩ := cube_sides cube
  have h (i j) (ne : i ≠ j) := ((SimpleGraph.fromRel_adj _ _ _).mp (e i j ne)).2
  by_cases left : ∃ v, R (x 0) v
  · obtain ⟨v,hv⟩ := left
    refine ⟨x,y,xi,yi,?_⟩
    intro i j ne
    obtain ⟨k,m,n⟩ := common 0 i
    have a := (h 0 k m).resolve_right (fun p => sep _ _ _ p hv)
    have b := (h i k n).resolve_right (fun p => sep _ _ _ a p)
    exact (h i j ne).resolve_right (fun p => sep _ _ _ p b)
  · refine ⟨y,x,yi,xi,?_⟩
    intro i j ne
    obtain ⟨k,m,n⟩ := common 0 j
    have a := (h 0 k m).resolve_left (fun p => left ⟨_,p⟩)
    have b := (h j k n).resolve_left (fun p => sep _ _ _ p a)
    exact (h j i ne.symm).resolve_left (fun p => sep _ _ _ b p)

private lemma decode {I A V : Type} [Group A] (S : Finset (I × I))
    (F : I → I → A) (f : (Bool × I × A) ↪ V)
    (cube : ContainsQ3 (SimpleGraph.fromRel (fun x y =>
      ∃ i j u, (i,j) ∈ S ∧ f (false,i,u) = x ∧ f (true,j,u * F i j) = y))) :
    ∃ r c : Fin 4 → I, Function.Injective r ∧ Function.Injective c ∧
      (∀ i j, i ≠ j → (r i,c j) ∈ S) ∧
      ∃ z : A, ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        (F (r i) (c 0))⁻¹ * F (r i) (c j) * (F (r 0) (c j))⁻¹ = z := by
  let R (x y : V) := ∃ i j u, (i,j) ∈ S ∧ f (false,i,u) = x ∧ f (true,j,u * F i j) = y
  have sep : ∀ u v w, R u v → R v w → False := by
    rintro _ _ _ ⟨i,j,u,_,rfl,rfl⟩ ⟨k,l,v,_,he,_⟩
    have := f.injective he
    simp at this
  obtain ⟨x,y,hx,hy,h⟩ := directed R sep cube
  have lx (i) : ∃ r u, f (false,r,u) = x i := by
    obtain ⟨j,m,_⟩ := common i i
    obtain ⟨r,_,u,_,h,_⟩ := h i j m
    exact ⟨r,u,h⟩
  have ly (j) : ∃ c v, f (true,c,v) = y j := by
    obtain ⟨i,m,_⟩ := common j j
    obtain ⟨_,c,_,_,_,h⟩ := h i j m.symm
    exact ⟨c,_,h⟩
  choose r u hu using lx
  choose c v hv using ly
  have val (i j) (ne : i ≠ j) :
      (r i,c j) ∈ S ∧ u i * F (r i) (c j) = v j := by
    obtain ⟨s,t,w,mem,l,k⟩ := h i j ne
    have a := f.injective (l.trans (hu i).symm)
    have b := f.injective (k.trans (hv j).symm)
    simp only [Prod.mk.injEq,true_and] at a b
    exact ⟨by rwa [← a.1,← b.1],by rw [← a.1,← b.1,← a.2,b.2]⟩
  refine ⟨r,c,?_,?_,fun i j ne => (val i j ne).1, (v 0)⁻¹ * u 0,?_⟩
  · intro i k h
    obtain ⟨j,a,b⟩ := common i k
    have z := (val i j a).2.trans (val k j b).2.symm
    rw [h] at z
    apply hx
    rw [← hu,← hu,h,mul_right_cancel z]
  · intro j k h
    obtain ⟨i,a,b⟩ := common j k
    have z := (val i j a.symm).2
    rw [h,(val i k b.symm).2] at z
    apply hy
    rw [← hv,← hv,h,z]
  · intro i j hi hj hij
    rw [show F (r i) (c j) = (u i)⁻¹ * v j from eq_inv_mul_of_mul_eq (val i j hij).2,
      show F (r i) (c 0) = (u i)⁻¹ * v 0 from eq_inv_mul_of_mul_eq (val i 0 hi).2,
      show F (r 0) (c j) = (u 0)⁻¹ * v j from eq_inv_mul_of_mul_eq (val 0 j hj.symm).2]
    simp [mul_assoc]

-- Inject cell-fibre pairs into unordered edges. Swapping endpoints
-- is impossible because their first coordinates have opposite colours.
private lemma lift_count {I A V : Type} [Group A] [Fintype A] [Finite V]
    (S : Finset (I × I)) (F : I → I → A) (f : (Bool × I × A) ↪ V) :
    S.card * Fintype.card A ≤ Nat.card (SimpleGraph.fromRel (fun x y =>
      ∃ i j u, (i,j) ∈ S ∧ f (false,i,u) = x ∧ f (true,j,u * F i j) = y)).edgeSet := by
  let G := SimpleGraph.fromRel (fun x y =>
      ∃ i j u, (i,j) ∈ S ∧ f (false,i,u) = x ∧ f (true,j,u * F i j) = y)
  let l (t : S × A) := f (false,t.1.val.1,t.2)
  let r (t : S × A) := f (true,t.1.val.2,t.2 * F t.1.val.1 t.1.val.2)
  have dis (s t : S × A) : l s ≠ r t := by
    intro h
    have := f.injective h
    simp at this
  have ed (t : S × A) : s(l t,r t) ∈ G.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨dis t t,Or.inl ⟨_,_,_,t.1.property,rfl,rfl⟩⟩
  let e (t : S × A) : G.edgeSet := ⟨_,ed t⟩
  have ei : Function.Injective e := by
    intro t u h
    have eq : s(l t,r t) = s(l u,r u) := congrArg Subtype.val h
    obtain ⟨a,b⟩ := (Sym2.eq_iff.mp eq).resolve_right (fun h => dis t u h.1)
    have c := f.injective a
    have d := f.injective b
    simp only [Prod.mk.injEq,true_and] at c d
    exact Prod.ext (Subtype.ext (Prod.ext c.1 d.1)) c.2
  change S.card * Fintype.card A ≤ Nat.card G.edgeSet
  simpa only [Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective e ei

private lemma admissible {n : ℕ} (G : SimpleGraph (Fin n)) (h : ¬ ContainsQ3 G) :
    Nat.card G.edgeSet ≤ ex n := by
  apply le_csSup _ (show Nat.card G.edgeSet ∈ {k : ℕ | ∃ G : SimpleGraph (Fin n),
      ¬ ContainsQ3 G ∧ Nat.card G.edgeSet = k} from ⟨G,h,rfl⟩)
  refine ⟨Nat.card (Sym2 (Fin n)),?_⟩
  rintro k ⟨H,_,rfl⟩
  exact Nat.card_le_card_of_injective (fun x : H.edgeSet => x.val) Subtype.val_injective

-- Leave room for an array at any q in [m,2*m].
private lemma scale {N n : ℕ} (h : 64*(N+1)^5 ≤ n) :
    ∃ q : ℕ, N ≤ q ∧ 0 < q ∧ 64*q^5 ≤ n ∧ n ≤ (8*q)^5 := by
  have ex : ∃ q : ℕ, n < 64*q^5 := by
    refine ⟨n+1,?_⟩
    have := Nat.le_self_pow (show 5 ≠ 0 by decide) (n+1)
    omega
  let m := Nat.find ex
  have hm : n < 64*m^5 := Nat.find_spec ex
  have low : N+1 < m := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 5
    omega
  let q := m-1
  have q₀ : 0 < q := by unfold q;omega
  have sm : q < m := by unfold q;omega
  have no : ¬ n < 64*q^5 := Nat.find_min ex sm
  refine ⟨q,by unfold q;omega,q₀,by omega,?_⟩
  have hle := Nat.pow_le_pow_left (show m ≤ 2*q by unfold q;omega) 5
  nlinarith only [hm,hle,Nat.zero_le (q^5)]

private lemma power_scale {n q : ℕ} (h : n ≤ (8*q)^5) :
    (n:ℝ)^((8:ℝ)/5) ≤ (8:ℝ)^8 * (q:ℝ)^8 := by
  have hr : (n:ℝ) ≤ (8*(q:ℝ))^5 := by exact_mod_cast h
  apply (Real.rpow_le_rpow (by positivity) hr (by positivity : 0 ≤ (8:ℝ)/5)).trans
  rw [← Real.rpow_natCast_mul (by positivity), show (↑(5:ℕ):ℝ)*(8/5) = ↑(8:ℕ) by norm_num,
    Real.rpow_natCast, mul_pow]

def H1 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∃ q : ℕ, m ≤ q ∧ q ≤ 2*m ∧
    ∃ (A : Type) (_ : Group A) (_ : Fintype A), Fintype.card A = q^2 ∧
    ∃ (P : Finset (Fin (q^3) × Fin (q^3))) (F : Fin (q^3) → Fin (q^3) → A)
      (B : Finset (Finset (Fin (q^3) × Fin (q^3)))),
    q^6 ≤ D * P.card ∧ B.card ≤ D * q^6 ∧
    ∀ r c : Fin 4 → Fin (q^3), Function.Injective r → Function.Injective c →
      (∀ i j, i ≠ j → (r i,c j) ∈ P) →
      (∃ z : A, ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        (F (r i) (c 0))⁻¹ * F (r i) (c j) * (F (r 0) (c j))⁻¹ = z) →
      ∃ k : Fin 4, ((univ.filter fun ij : Fin 4 × Fin 4 =>
        ij.1 ≠ k ∧ ij.2 ≠ k ∧ ij.1 ≠ ij.2).image (Prod.map r c)) ∈ B

def H2 : Prop :=
  ∀ (α : Type) (X : Finset α) (B : Finset (Finset α)) (r : ℕ), 0 < r →
    (∀ b ∈ B, b.card = 6) → 2 * B.card ≤ r^5 * X.card →
    ∃ S ⊆ X, X.card ≤ 2*r*S.card ∧ ∀ b ∈ B, ¬ b ⊆ S

theorem main : H1 → H2 → OMA.R_erdos_576_R1.H2 := by
  rintro ⟨D,hD,ha⟩ thin
  let t := 2*D^2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  refine ⟨((8:ℝ)^8 * (D:ℝ) * (2*(t:ℝ)))⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (64*(N+1)^5)] with n hn
  obtain ⟨m,hm,_,hs,hu⟩ := scale hn
  obtain ⟨q,hq,hq',A,g,w,hA,P,F,B,hP,hB,cover⟩ := hN m hm
  let C := B.filter fun b => b.card = 6
  have lim : 2*C.card ≤ t^5 * P.card := by
    calc
      _ ≤ 2*(D*q^6) := Nat.mul_le_mul_left _ ((card_filter_le _ _).trans hB)
      _ ≤ 2*(D*(D*P.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
      _ = t*P.card := by unfold t;ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow (show 5 ≠ 0 by decide) t)
  obtain ⟨S,hS,dense,clean⟩ := thin _ P C t ht (fun _ h => (mem_filter.mp h).2) lim
  have sz : Fintype.card (Bool × Fin (q^3) × A) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,hA]
    have := Nat.pow_le_pow_left hq' 5
    nlinarith only [hs,this]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
  have mass : S.card * q^2 ≤ ex n := by
    rw [← hA]
    apply (lift_count S F f).trans
    apply admissible
    intro cube
    obtain ⟨r,c,ri,ci,h,lab⟩ := decode S F f cube
    obtain ⟨k,b⟩ := cover r c ri ci (fun i j ne => hS (h i j ne)) lab
    apply clean _ (mem_filter.mpr ⟨b,?_⟩)
    · intro x hx
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp hx
      exact h _ _ (mem_filter.mp hij).2.2.2
    · rw [Finset.card_image_iff.mpr (ri.prodMap ci).injOn]
      fin_cases k <;> decide
  have total : m^8 ≤ D * (2*t) * ex n := by
    calc
      _ ≤ q^8 := Nat.pow_le_pow_left hq 8
      _ = q^6 * q^2 := by ring
      _ ≤ (D * (2*t*S.card)) * q^2 :=
        Nat.mul_le_mul_right _ (hP.trans (Nat.mul_le_mul_left _ dense))
      _ = D * (2*t) * (S.card * q^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ mass
  rw [inv_mul_le_iff₀ (by positivity)]
  apply (power_scale hu).trans
  rw [mul_assoc, mul_assoc]
  rw [mul_assoc D] at total
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast total) (by positivity)

end OMA.R_erdos_576_R1_H2_R1
