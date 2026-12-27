import OMAReductions.R_Erdos600_erdos_600_parts_i_R1

-- Reduction Erdos600.erdos_600.parts.i.R1.H2.R2 of step Erdos600.erdos_600.parts.i.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos600_erdos_600_parts_i_R1_H2_R2

/-!
## Erdős 600(i) via the growth of a single extremal function

Fix r. Write f(n) for the maximum number of edges on n vertices when
every edge lies in at least one and fewer than r triangles. Set
b(n) = f(n)/n, half the maximum average degree.

**Unconditional result.** For every prescribed gain M there are
arbitrarily large sizes at which relaxing the triangle bound by one
permits M extra edges. See the lemma often, independent of H1 and H2.

Copying a maximum-degree vertex of an extremizer on m vertices adds
at least 2 b(m) edges. Every book gains at most one page. Thus the
available gain at size m+1 is at least

  b(m) - (m+1) (b(m+1) - b(m)).

If this expression stays below M then (f(m)-M m)/(m(m+1)) cannot
decrease on that tail. Ternary Hamming graphs give a positive starting
value, contradicting the subquadratic bound from triangle removal.

**Upgrade to every sufficiently large size.** The separate dyadic
quantity X(k) = 2 b(k) - b(2k) also takes arbitrarily large values.
The two open estimates concern f at the original r only.

* H1 is concavity of b across k, 2k, 4k for large k. It keeps a large
  X(k) from decreasing under any number of doublings.
* H2 compares a one-step slope to the secant from k when 2k ≤ m < 4k.
  The permitted error after multiplying by m-k is C + max(0,X(k))/4.

On a block starting at 2k the second estimate bounds successive
corrected secant slopes by the first one. The resulting gain throughout
the block is at least X(k)/4 - 3C - 2 when X(k) is positive. The blocks
from successive doublings are consecutive and exhaust a tail.

These are sufficient estimates. Neither is assumed in often.
-/

open Finset SimpleGraph
open scoped Classical
/-- Count the preimage under the projection identifying the new vertex with v. -/
lemma transfer {n : ℕ} (v : Fin n) (p : Fin n → Prop) [DecidablePred p] :
    #(univ.filter fun w : Fin (n+1) => p (Fin.cases v id w)) =
      #(univ.filter p) + if p v then 1 else 0 := by
  rw [card_filter,card_filter,Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,id_eq]
  exact add_comm _ _

/-- The new vertex contributes exactly its original degree. -/
lemma twin_count {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    #(G.comap (Fin.cases v id)).edgeFinset =
      #G.edgeFinset + G.degree v := by
  let p : Fin (n+1) → Fin n := Fin.cases v id
  let H := G.comap p
  have deg (x : Fin (n+1)) : H.degree x =
      G.degree (p x) + if G.Adj (p x) v then 1 else 0 := by
    rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree]
    have a : H.neighborFinset x = univ.filter (fun w => G.Adj (p x) (p w)) := by
      ext w
      simp [H]
    have b : G.neighborFinset (p x) = univ.filter (G.Adj (p x)) := by
      ext w
      simp
    rw [a,b]
    exact transfer v (G.Adj (p x))
  have nv : #(univ.filter (fun w => G.Adj w v)) = G.degree v := by
    rw [←card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [adj_comm]
  rw [card_filter] at nv
  have zero : H.degree 0 = G.degree v := by
    have t : H.degree 0 = G.degree v + if G.Adj v v then 1 else 0 := deg 0
    simpa using t
  have su (x : Fin n) : H.degree x.succ =
      G.degree x + if G.Adj x v then 1 else 0 := deg _
  have e := H.sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_succ,zero] at e
  simp only [su,sum_add_distrib] at e
  have eg := G.sum_degrees_eq_twice_card_edges
  change #H.edgeFinset = #G.edgeFinset + G.degree v
  omega

/-- The projection keeps every witness and adds at most one common neighbor. -/
lemma twin_good {n r : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (h : ∀ x y, G.Adj x y →
      #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) :
    let H := G.comap (Fin.cases v id)
    ∀ x y, H.Adj x y → #(univ.filter fun w => H.Adj x w ∧ H.Adj y w) ∈ Ico 1 (r+1) := by
  intro H x y e
  let p : Fin (n+1) → Fin n := Fin.cases v id
  have b := mem_Ico.mp (h (p x) (p y) e)
  have t := transfer v (fun w => G.Adj (p x) w ∧ G.Adj (p y) w)
  have s : #(univ.filter fun w => H.Adj x w ∧ H.Adj y w) =
      #(univ.filter fun w => G.Adj (p x) w ∧ G.Adj (p y) w) +
        if G.Adj (p x) v ∧ G.Adj (p y) v then 1 else 0 := t
  rw [s,mem_Ico]
  split <;> omega

/-- A vertex of at least average degree exists. -/
lemma large_link {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    ∃ x, 2 * #G.edgeFinset ≤ n * G.degree x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun v => G.degree v) ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨x,?_⟩
  rw [←G.sum_degrees_eq_twice_card_edges]
  simpa using sum_le_card_nsmul _ _ _ hx

/-- Count triangles through any edge set meeting all triangles. -/
lemma count_books {n r : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ x y, G.Adj x y →
      #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r)
    (D : Finset (Sym2 (Fin n))) (sub : D ⊆ G.edgeFinset)
    (hit : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      s(a,b) ∈ D ∨ s(a,c) ∈ D ∨ s(b,c) ∈ D) :
    #(G.cliqueFinset 3) ≤ #D * r := by
  let page (x y : Fin n) :=
    (univ.filter fun w => G.Adj x w ∧ G.Adj y w).image fun w => ({x,y,w} : Finset (Fin n))
  have sym (x y : Fin n) : page x y = page y x := by
    unfold page
    rw [show (univ.filter fun w => G.Adj x w ∧ G.Adj y w) =
        (univ.filter fun w => G.Adj y w ∧ G.Adj x w) by ext; simp [and_comm]]
    exact image_congr fun _ _ => insert_comm _ _ _
  let pages := Sym2.lift ⟨page,sym⟩
  have bound : ∀ e ∈ D, #(pages e) ≤ r := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro m
      have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp (sub m))
      exact card_image_le.trans (mem_Ico.mp (h x y adj)).2.le
  have cover : G.cliqueFinset 3 ⊆ D.biUnion pages := by
    intro t m
    obtain ⟨x,y,z,a,b,c,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp m)
    rcases hit x y z a b c with q|q|q
    · exact mem_biUnion.mpr ⟨_,q,mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,b,c⟩,rfl⟩⟩
    · refine mem_biUnion.mpr ⟨_,q,mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,a,c.symm⟩,?_⟩⟩
      ext; simp;tauto
    · refine mem_biUnion.mpr ⟨_,q,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,a.symm,b.symm⟩,?_⟩⟩
      ext; simp;tauto
  exact (card_le_card cover).trans (card_biUnion_le.trans (by
    simpa using sum_le_card_nsmul D (fun e => #(pages e)) r bound))

/-- Bound the number of edges by counting pairs of vertices in triangles. -/
lemma every_book {n r : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ x y, G.Adj x y →
      #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) :
    #G.edgeFinset ≤ #(G.cliqueFinset 3) * 9 := by
  let pairs (t : Finset (Fin n)) := (t ×ˢ t).image fun w => s(w.1,w.2)
  have bound (t) (m : t ∈ G.cliqueFinset 3) : #(pairs t) ≤ 9 := by
    have p := (mem_cliqueFinset_iff.mp m).card_eq
    exact card_image_le.trans (by rw [card_product,p])
  have sub : G.edgeFinset ⊆ (G.cliqueFinset 3).biUnion pairs := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro m
      have a := G.mem_edgeSet.mp (mem_edgeFinset.mp m)
      obtain ⟨z,t⟩ := card_pos.mp (mem_Ico.mp (h x y a)).1
      obtain ⟨_,b,c⟩ := mem_filter.mp t
      refine mem_biUnion.mpr ⟨{x,y,z},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨a,b,c⟩),?_⟩
      exact mem_image.mpr ⟨(x,y),by simp,rfl⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simpa using sum_le_card_nsmul (G.cliqueFinset 3) (fun t => #(pairs t)) 9 bound))

/-- Triangle removal yields a uniform subquadratic bound at fixed r. -/
lemma thin (r : ℕ) (hr : 2 ≤ r) (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      (∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) →
      (#G.edgeFinset : ℝ) < δ * (n:ℝ)^2 := by
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  let ε := δ / (r*9)
  have he : 0 < ε := by unfold ε;positivity
  have hb := triangleRemovalBound_pos he
  obtain ⟨N,hN⟩ := exists_nat_gt ((r:ℝ) / triangleRemovalBound ε)
  refine ⟨N+1,?_⟩
  intro n hn G h
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have b : (r:ℝ) < n * triangleRemovalBound ε := (div_lt_iff₀ hb).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have small : (#(G.cliqueFinset 3):ℝ) < triangleRemovalBound ε * (Fintype.card (Fin n):ℝ)^3 := by
    have x := count_books G h G.edgeFinset (Subset.refl _) (fun _ _ _ a _ _ =>
      Or.inl (mem_edgeFinset.mpr (G.mem_edgeSet.mpr a)))
    have y : #G.edgeFinset ≤ n^2 := card_edgeFinset_le_card_choose_two.trans
      (by simpa using Nat.choose_le_pow (Fintype.card (Fin n)) 2)
    rw [Fintype.card_fin]
    calc
      _ ≤ (n:ℝ)^2*r := by exact_mod_cast x.trans (Nat.mul_le_mul_right r y)
      _ < (n:ℝ)^2*(n*triangleRemovalBound ε) := by gcongr
      _ = _ := by ring
  obtain ⟨F,le,dec,loss,free⟩ := triangle_removal small
  let _ := dec
  rw [Fintype.card_fin,Nat.cast_pow] at loss
  let D := G.edgeFinset \ F.edgeFinset
  have hit : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      s(a,b) ∈ D ∨ s(a,c) ∈ D ∨ s(b,c) ∈ D := by
    intro a b c x y z
    by_contra! p
    apply free {a,b,c}
    apply is3Clique_triple_iff.mpr
    simp only [D,mem_sdiff,mem_edgeFinset,mem_edgeSet,x,y,z,true_and,not_not] at p
    exact p
  have cnt := count_books G h D sdiff_subset hit
  have e : (#D:ℝ) < ε * (n:ℝ)^2 := by
    unfold D
    rw [card_sdiff_of_subset (edgeFinset_mono le),Nat.cast_sub (card_le_card (edgeFinset_mono le))]
    exact loss
  calc
    _ ≤ (#D:ℝ)*r*9 := by
      exact_mod_cast (every_book G h).trans (Nat.mul_le_mul_right 9 cnt)
    _ < ε * (n:ℝ)^2*r*9 := by gcongr
    _ = _ := by unfold ε;field_simp

/-- Ternary strings with Hamming-distance-one edges have one triangle per edge and unbounded average degree. -/
lemma rich (r : ℕ) (hr : 2 ≤ r) (M N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ ∃ G : SimpleGraph (Fin n), M*n < #G.edgeFinset ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r := by
  let k := 2*M+N+1
  let V := Fin k → Fin 3
  obtain ⟨n,⟨f⟩⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ V) :=
    ⟨Fintype.card V,⟨(Fintype.equivFin V).symm⟩⟩
  let R (x y : Fin n) := ∃ i, f x i ≠ f y i ∧ ∀ j, j ≠ i → f x j=f y j
  let K : SimpleGraph (Fin n) :=
    { Adj := R
      symm := by
        constructor
        rintro x y ⟨i,a,b⟩
        exact ⟨i,Ne.symm a,fun j h => (b j h).symm⟩
      loopless := by
        constructor
        rintro x ⟨_,q,_⟩
        exact q rfl }
  obtain ⟨G,hG⟩ : ∃ G : SimpleGraph (Fin n), ∀ x y, G.Adj x y ↔ R x y := ⟨K, fun _ _ => Iff.rfl⟩
  have nk : k < n := by
    have e : n=3^k := by simpa [V] using Fintype.card_congr f
    rw [e]
    exact (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide) k)
  have nn : 0 < n := by omega
  refine ⟨n,by unfold k at nk; omega,nn,G,?_,?_⟩
  · have deg (x : Fin n) : k ≤ G.degree x := by
      let t (i : Fin k) := f.symm (Function.update (f x) i (f x i+1))
      have alter (i : Fin k) : f (t i) i ≠ f x i := by
        simp [t]
      have keep (i j : Fin k) (h : j ≠ i) : f (t i) j = f x j := by
        simp [t,h]
      rw [←card_neighborFinset_eq_degree]
      refine le_trans (b:=#(univ : Finset (Fin k))) (by simp) ?_
      apply card_le_card_of_injOn t
      · intro i _
        apply (mem_neighborFinset G x (t i)).mpr
        exact (hG _ _).mpr ⟨i,(alter i).symm,fun j h => (keep i j h).symm⟩
      · intro i _ j _ e
        by_contra h
        exact alter i ((congrArg (fun z => f z i) e).trans (keep j i h))
    have bound : n*k ≤ 2*#G.edgeFinset := by
      rw [←G.sum_degrees_eq_twice_card_edges]
      simpa using sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ => deg i)
    have := Nat.mul_lt_mul_of_pos_left (show 2*M < k by unfold k;omega) nn
    rw [show n*(2*M)=2*(M*n) by ring] at this
    exact Nat.lt_of_mul_lt_mul_left (this.trans_le bound)
  · intro x y a
    obtain ⟨i,p,q⟩ := (hG _ _).mp a
    obtain ⟨z,sz⟩ : ∃! z : Fin 3, z ≠ f x i ∧ z ≠ f y i := by
      have three : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, (c ≠ a ∧ c ≠ b) ∧ ∀ w : Fin 3, w ≠ a ∧ w ≠ b → w=c := by decide
      exact three _ _ p
    let w := f.symm (Function.update (f x) i z)
    have wa : f w i = z := by simp [w]
    have wb (j : Fin k) (h : j ≠ i) : f w j=f x j := by simp [w,h]
    have eq : (univ.filter fun u => G.Adj x u ∧ G.Adj y u) = {w} := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_singleton,hG]
      constructor
      · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
        have ai : a=i := by
          by_contra h
          have bi : b=i := by
            by_contra t
            exact p ((ea i (Ne.symm h)).trans (eb i (Ne.symm t)).symm)
          exact ha ((q a h).trans (eb a (by rwa [bi])))
        have bi : b=i := by
          by_contra h
          exact hb ((q b h).symm.trans (ea b (by rwa [ai])))
        subst a b
        apply f.injective
        funext j
        by_cases t : j=i
        · subst j
          exact (sz.2 _ ⟨ha.symm,hb.symm⟩).trans wa.symm
        · exact (ea j t).symm.trans (wb j t).symm
      · rintro rfl
        exact ⟨⟨i,by rw [wa];exact sz.1.1.symm,fun j h => (wb j h).symm⟩,
          ⟨i,by rw [wa];exact sz.1.2.symm,fun j h => (q j h).symm.trans (wb j h).symm⟩⟩
    have b : #({w} : Finset (Fin n)) ∈ Ico 1 r := by rw [card_singleton,mem_Ico];omega
    exact (congrArg (fun t : Finset (Fin n) => #t ∈ Ico 1 r) eq).mpr b

/-- Choose the extremal edge count at every order. -/
lemma envelope (r : ℕ) :
    ∃ f : ℕ → ℕ, ∀ n, (∃ G : SimpleGraph (Fin n), #G.edgeFinset=f n ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ f n := by
  let P (n m : ℕ) : Prop := (∃ G : SimpleGraph (Fin n), #G.edgeFinset=m ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ m
  refine Classical.axiomOfChoice (r:=P) ?_
  intro n
  let S := univ.filter fun G : SimpleGraph (Fin n) =>
    ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r
  have nonempty : S.Nonempty := ⟨⊥,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  obtain ⟨G,m,b⟩ := exists_max_image S (fun G => #G.edgeFinset) nonempty
  exact ⟨#G.edgeFinset,⟨G,rfl,(mem_filter.mp m).2⟩,fun H p => b H (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

/-- The single-step lower bound from copying exceeds every threshold arbitrarily late. -/
lemma peaks {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℕ)
    (best : ∀ n, (∃ G : SimpleGraph (Fin n), #G.edgeFinset=f n ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ f n)
    (M N : ℕ) : ∃ n ≥ N, 0 < n ∧ n*(f (n+1)+M) ≤ (n+2)*f n := by
  obtain ⟨a,an,ap,G,c,g⟩ := rich r hr M N
  have b : (M:ℝ)*a < f a := by exact_mod_cast c.trans_le ((best a).2 G g)
  have pa : (0:ℝ)<a := by exact_mod_cast ap
  let δ : ℝ := (f a - M*(a:ℝ)) / (a*(a+1:ℝ))
  have hd : 0 < δ := div_pos (sub_pos.mpr b) (by positivity)
  obtain ⟨T,ht⟩ := thin r hr δ hd
  by_contra! no
  have force (n : ℕ) (hn : a ≤ n) :
      δ*n*(n+1) + (M:ℝ)*n ≤ f n := by
    induction n,hn using Nat.le_induction with
    | base =>
      unfold δ
      rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
      exact le_of_eq (sub_add_cancel _ _)
    | succ n hn ih =>
      have pos : 0 < n := ap.trans_le hn
      have pos' : (0:ℝ) < n := by exact_mod_cast pos
      have j : ((n:ℝ)+2)*f n ≤ n*((f (n+1):ℝ)+M) := by
        exact_mod_cast (no n (an.trans hn) pos).le
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_left _ pos'
      calc
        _ = ((n:ℝ)+2)*(δ*n*(n+1) + (M:ℝ)*n) - n*M := by ring
        _ ≤ ((n:ℝ)+2)*f n - n*M := by gcongr
        _ ≤ _ := by linarith
  let n := max a T
  obtain ⟨H,count,p⟩ := (best n).1
  have small := ht n (le_max_right _ _) H p
  rw [count] at small
  have t := force n (le_max_left _ _)
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (Nat.cast_nonneg (α:=ℝ) n)]

/-- Realize the lower bound by pulling back along the projection. -/
lemma insert_twin {r n M : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n))
    (h : ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r)
    (b : n*M ≤ (n+2)*#G.edgeFinset) :
    ∃ H : SimpleGraph (Fin (n+1)), M ≤ #H.edgeFinset ∧
      ∀ x y, H.Adj x y → #(univ.filter fun w => H.Adj x w ∧ H.Adj y w) ∈ Ico 1 (r+1) := by
  obtain ⟨v,e⟩ := large_link hn G
  refine ⟨G.comap (Fin.cases v id),?_,twin_good G v h⟩
  suffices k : M ≤ #G.edgeFinset + G.degree v by
    rw [←twin_count G v] at k
    convert k using 2
    congr 1
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_add]
  exact b.trans (by rw [Nat.add_mul];exact Nat.add_le_add_left e _)

/-- Unconditional infinitely-often version of the requested improvement. -/
lemma often (r M N : ℕ) (hr : 2 ≤ r) : ∃ n ≥ N, ∀ e : ℕ,
    (∃ G : SimpleGraph (Fin n), e ≤ #G.edgeFinset ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) →
    ∃ H : SimpleGraph (Fin n), e+M ≤ #H.edgeFinset ∧
      ∀ x y, H.Adj x y → #(univ.filter fun w => H.Adj x w ∧ H.Adj y w) ∈ Ico 1 (r+1) := by
  obtain ⟨f,b⟩ := envelope r
  obtain ⟨n,hn,p,s⟩ := peaks hr f b M N
  obtain ⟨G,g,q⟩ := (b n).1
  rw [←g] at s
  obtain ⟨H,h,t⟩ := insert_twin p G q s
  refine ⟨n+1,by omega,?_⟩
  rintro e ⟨A,x,y⟩
  exact ⟨H,(Nat.add_le_add_right (x.trans ((b _).2 A y)) _).trans h,t⟩

/-- The dyadic deficit in half the maximum average degree has arbitrarily high peaks. -/
lemma wide {r : ℕ} (hr : 2 ≤ r) (f : ℕ → ℕ)
    (best : ∀ n, (∃ G : SimpleGraph (Fin n), #G.edgeFinset=f n ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ f n)
    (b : ℕ → ℝ) (eq : ∀ n, b n = (f n : ℝ)/n) (M N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ M ≤ 2*b n - b (2*n) := by
  obtain ⟨a,an,ap,G,c,g⟩ := rich r hr M N
  have pa : (0:ℝ) < a := by exact_mod_cast ap
  have base : M < b a := by
    rw [eq,lt_div_iff₀ pa]
    exact_mod_cast c.trans_le ((best a).2 G g)
  let δ := (b a - M) / a
  have hd : 0 < δ := div_pos (sub_pos.mpr base) pa
  obtain ⟨T,ht⟩ := thin r hr δ hd
  by_contra! no
  have force (i : ℕ) : (M:ℝ) + δ*(↑(2^i*a : ℕ) : ℝ) ≤ b (2^i*a) := by
    induction i with
    | zero =>
      simp only [pow_zero,one_mul]
      unfold δ
      rw [div_mul_cancel₀ _ pa.ne']
      linarith
    | succ i ih =>
      have h : a ≤ 2^i*a := Nat.le_mul_of_pos_left _ (by positivity)
      have t := no _ (an.trans h) (ap.trans_le h)
      rw [show 2^(i+1)*a=2*(2^i*a) by ring,Nat.cast_mul,Nat.cast_ofNat]
      linarith
  let n := 2^T*a
  have tn : T ≤ n := (Nat.lt_two_pow_self (n:=T)).le.trans (Nat.le_mul_of_pos_right _ ap)
  have np : (0:ℝ)<n := by unfold n; positivity
  obtain ⟨H,e,t⟩ := (best n).1
  have upper : b n < δ*n := by
    rw [eq,div_lt_iff₀ np,←e, mul_assoc,←sq]
    exact ht n tn H t
  have lower : M+δ*(n:ℝ) ≤ b n := force T
  linarith [Nat.cast_nonneg (α:=ℝ) M]

/-- The corrected secant slopes from k are nonincreasing across this block. -/
lemma secant (b : ℕ → ℝ) (C : ℝ) {k : ℕ} (_p : 0 < k)
    (smooth : ∀ m : ℕ, 2*k ≤ m → m < 4*k →
      ((m:ℝ)-k)*(b (m+1)-b m) ≤ b m-b k+C)
    (m : ℕ) (lo : 2*k ≤ m) (hi : m ≤ 4*k) :
    (k:ℝ)*(b m-b k+C) ≤ ((m:ℝ)-k)*(b (2*k)-b k+C) := by
  induction m,lo using Nat.le_induction with
  | base => push_cast; linarith
  | succ m lo ih =>
    have d : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < m by omega))
    have old := ih (by omega)
    have next := mul_le_mul_of_nonneg_left (smooth m lo (by omega)) (Nat.cast_nonneg (α:=ℝ) k)
    have step : (k:ℝ)*(b (m+1)-b m) ≤ b (2*k)-b k+C := by
      apply le_of_mul_le_mul_left _ d
      linarith
    rw [Nat.cast_succ]
    linarith

/-- Convert a bound on the corrected slopes into a lower bound for the gain. -/
lemma full_block (b : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) {k : ℕ} (p : 0 < k)
    (nonneg : 0 ≤ b k) (cap : b (2*k) ≤ 2*(k:ℝ))
    (smooth : ∀ m : ℕ, 2*k ≤ m → m < 4*k →
      ((m:ℝ)-k)*(b (m+1)-b m) ≤ b m-b k+C)
    (m : ℕ) (lo : 2*k ≤ m) (hi : m < 4*k) :
    2*b k-b (2*k)-3*C-2 ≤ b m-((m:ℝ)+1)*(b (m+1)-b m) := by
  have d : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < m by omega))
  have pos : (1:ℝ) ≤ k := by exact_mod_cast p
  have one := smooth m lo hi
  have two := secant b C p smooth m lo hi.le
  have step : (k:ℝ)*(b (m+1)-b m) ≤ b (2*k)-b k+C := by
    apply le_of_mul_le_mul_left _ d
    linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) k)]
  have small : b (m+1)-b m ≤ 2+C := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k by linarith)
    nlinarith
  linarith

/-- Dyadic concavity of half the maximum average degree. -/
def H1 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ f : ℕ → ℕ,
    (∀ n, (∃ G : SimpleGraph (Fin n), #G.edgeFinset=f n ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ f n) →
    let b (k : ℕ) := (f k : ℝ) / k
    ∃ N : ℕ, ∀ k ≥ N, b (4*k) - b (2*k) ≤ 2*(b (2*k) - b k)

/-- Control the final one-step slope by an earlier secant with a quarter of the dyadic deficit as extra slack. -/
def H2 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ f : ℕ → ℕ,
    (∀ n, (∃ G : SimpleGraph (Fin n), #G.edgeFinset=f n ∧
      ∀ x y, G.Adj x y → #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) ∧
      ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y →
        #(univ.filter fun w => G.Adj x w ∧ G.Adj y w) ∈ Ico 1 r) → #G.edgeFinset ≤ f n) →
    let b (k : ℕ) := (f k : ℝ) / k
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ m : ℕ, 2*k ≤ m → m < 4*k →
      ((m:ℝ)-k)*(b (m+1)-b m) ≤ b m-b k+(C + max 0 (2*b k-b (2*k))/4)

/-- Propagate one sufficiently large dyadic deficit to a full tail of consecutive orders. -/
lemma blocks (b : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C) (M : ℕ)
    (nonneg : ∀ k : ℕ, 0 ≤ b k) (cap : ∀ k : ℕ, b (2*k) ≤ 2*(k:ℝ))
    {N : ℕ} (dyad : ∀ k ≥ N, b (4*k) - b (2*k) ≤ 2*(b (2*k) - b k))
    (smooth : ∀ k ≥ N, ∀ m : ℕ, 2*k ≤ m → m < 4*k →
      ((m:ℝ)-k)*(b (m+1)-b m) ≤ b m-b k+(C + max 0 (2*b k-b (2*k))/4))
    (a : ℕ) (p : 0 < a) (lo : N ≤ a)
    (h : 4*(M+3*C+2) ≤ 2*b a-b (2*a)) :
    ∀ m ≥ 2*a, M ≤ b m-((m:ℝ)+1)*(b (m+1)-b m) := by
  have bound (k : ℕ) (pk : 0 < k) (hk : N ≤ k) (g : 4*(M+3*C+2) ≤ 2*b k-b (2*k))
      (m : ℕ) (l : 2*k ≤ m) (u : m < 4*k) :
      M ≤ b m-((m:ℝ)+1)*(b (m+1)-b m) := by
    have a : 0 ≤ 2*b k-b (2*k) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
    have hC : 0 ≤ C + max 0 (2*b k-b (2*k))/4 :=
      add_nonneg hc (div_nonneg (le_max_left _ _) (by norm_num))
    have z := full_block b _ hC pk (nonneg k) (cap k) (smooth k hk) m l u
    rw [max_eq_right a] at z
    linarith
  have extend (i : ℕ) : ∀ m ≥ 2*a, m < 4*(2^i*a) →
      M ≤ b m-((m:ℝ)+1)*(b (m+1)-b m) := by
    have gain (j : ℕ) : 4*(M+3*C+2) ≤ 2*b (2^j*a)-b (2*(2^j*a)) := by
      induction j with
      | zero => simpa using h
      | succ j ih =>
        have d := dyad (2^j*a) (lo.trans (Nat.le_mul_of_pos_left _ (by positivity)))
        rw [show 2^(j+1)*a=2*(2^j*a) by ring,show 2*(2*(2^j*a))=4*(2^j*a) by ring]
        linarith
    induction i with
    | zero =>
      intro m l t
      simp only [pow_zero,one_mul] at t
      exact bound a p lo h m l t
    | succ i ih =>
      intro m l t
      by_cases z : m < 4*(2^i*a)
      · exact ih m l z
      · have u : 2*(2^(i+1)*a) ≤ m := by
          rw [show 2*(2^(i+1)*a)=4*(2^i*a) by ring]
          omega
        have g : N ≤ 2^(i+1)*a := lo.trans (Nat.le_mul_of_pos_left _ (by positivity))
        exact bound _ (by positivity) g (gain (i+1)) m u t
  intro m z
  have k : m < 2^m*a := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ p)
  exact extend m m z (by omega)

/-- Translate the real-valued slope condition back into an integer edge bound. -/
lemma rise_bound (f : ℕ → ℕ) (b : ℕ → ℝ) (eq : ∀ n, b n=(f n:ℝ)/n)
    (m M : ℕ) (p : 0 < m) (h : M ≤ b m-((m:ℝ)+1)*(b (m+1)-b m)) :
    m*(f (m+1)+M) ≤ (m+2)*f m := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have e : (m:ℝ)*b m=f m := by rw [eq,mul_div_cancel₀ _ mp.ne']
  have d : ((m:ℝ)+1)*b (m+1)=f (m+1) := by
    rw [eq,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  have t : (m:ℝ)*((f (m+1):ℝ)+M) ≤ ((m:ℝ)+2)*f m := by
    rw [←e,←d]
    linarith [mul_le_mul_of_nonneg_left h mp.le]
  exact_mod_cast t

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_i_R1.H2 := by
  intro h1 h2 r M hr
  obtain ⟨f,best⟩ := envelope r
  let b (k : ℕ) := (f k:ℝ)/k
  obtain ⟨U,d⟩ := h1 r hr f best
  obtain ⟨C,hc,V,s⟩ := h2 r hr f best
  obtain ⟨L,p⟩ := exists_nat_gt (4*((M:ℝ)+3*C+2))
  obtain ⟨a,an,ap,t⟩ := wide hr f best b (fun _ => rfl) L (max U V)
  have cap (k : ℕ) : b (2*k) ≤ 2*(k:ℝ) := by
    by_cases hk : k=0
    · simp [hk,b]
    obtain ⟨G,c,_⟩ := (best (2*k)).1
    have v : #G.edgeFinset ≤ (2*k)^2 := card_edgeFinset_le_card_choose_two.trans
      (by simpa using Nat.choose_le_pow (Fintype.card (Fin (2*k))) 2)
    unfold b
    rw [←c,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity),←sq]
    exact_mod_cast v
  have all := blocks b C hc M (fun k => by unfold b;positivity) cap (N:=max U V)
    (fun k h => d k ((le_max_left _ _).trans h)) (fun k h => s k ((le_max_right _ _).trans h))
    a ap an (p.le.trans t)
  refine ⟨2*a+1,?_⟩
  rintro (_|m) hn e ⟨G,count,g⟩
  · omega
  have lim := rise_bound f b (fun _ => rfl) m M (by omega) (all m (by omega))
  obtain ⟨A,c,q⟩ := (best m).1
  rw [←c] at lim
  obtain ⟨H,v,w⟩ := insert_twin (by omega) A q lim
  have old := (best (m+1)).2 G (fun x y h => mem_Ico.mpr (g x y h))
  exact ⟨H,(Nat.add_le_add_right (count.trans old) _).trans v,fun x y h => mem_Ico.mp (w x y h)⟩
end OMA.R_Erdos600_erdos_600_parts_i_R1_H2_R2
