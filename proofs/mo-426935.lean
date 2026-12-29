import OMAStatements.S_mo_426935

/-!
# Graphic imbalance sequences under a local condition

We only require positive imbalance on the edges touching a neighbour
of one maximum-degree vertex. Other components may even be regular.

For the Erdős–Gallai criterion use Choudum's double decrement
(https://doi.org/10.1017/S0004972700002872). We avoid sorting by working
directly with arbitrary subsets. In the only delicate case, adding the
maximum element gives a strict estimate via a scaled comparison of two
truncated sums. The edge operations, parity proof, and the capacity bound
are adapted from the prior formalization by @ChimdinduDenalexOrakwue.
The latter argument is due to Schreib and Yavari, see also
https://arxiv.org/abs/2608.09191.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a17f7792f170d5775e6ffc9ea53dc3a0b49373c1/proofs/mo-426935.lean (via LTS Wiki)

namespace MO426935Proof

open OMA.S_mo_426935
open Classical Finset

private def addEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    SimpleGraph (Fin n) where
  Adj a b := H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (H.symm.symm _ _ h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a h
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact H.loopless.irrefl a h
    · exact huv h
    · exact huv h.symm⟩

private def delEdge {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph (Fin n) where
  Adj a b := H.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨by
    intro a b ⟨h, hne⟩
    refine ⟨H.symm.symm _ _ h, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (Or.inr ⟨rfl, rfl⟩)
    · exact hne (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨by
    intro a ⟨h, _⟩
    exact H.loopless.irrefl a h⟩

private lemma neighborFinset_addEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hn : ¬ H.Adj u v) (x : Fin n) :
    (addEdge H u v huv).neighborFinset x =
      if x = u then insert v (H.neighborFinset u)
      else if x = v then insert u (H.neighborFinset v)
      else H.neighborFinset x := by
  ext y
  split_ifs with hxu hxv
  · subst hxu
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    change (H.Adj x y ∨ (x = x ∧ y = v) ∨ (x = v ∧ y = x)) ↔ y = v ∨ H.Adj x y
    constructor
    · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
      · exact absurd h1 huv
    · rintro (rfl | h)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl h
  · subst hxv
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
    change (H.Adj x y ∨ (x = u ∧ y = x) ∨ (x = x ∧ y = u)) ↔ y = u ∨ H.Adj x y
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact Or.inr h
      · exact absurd h1.symm huv
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl h
  · simp only [SimpleGraph.mem_neighborFinset]
    change (H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔ H.Adj x y
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h
      · exact absurd h1 hxu
      · exact absurd h1 hxv
    · exact Or.inl

private lemma degree_addEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hn : ¬ H.Adj u v) (x : Fin n) :
    (addEdge H u v huv).degree x =
      H.degree x + (if x = u ∨ x = v then 1 else 0) := by
  simp only [SimpleGraph.degree, neighborFinset_addEdge H huv hn]
  by_cases hxu : x = u
  · subst hxu
    have hv : v ∉ H.neighborFinset x := by simpa using hn
    simp [Finset.card_insert_of_notMem hv]
  · by_cases hxv : x = v
    · subst hxv
      have hu : u ∉ H.neighborFinset x := by simpa [SimpleGraph.adj_comm] using hn
      simp [hxu, Finset.card_insert_of_notMem hu]
    · simp [hxu, hxv]

private lemma neighborFinset_delEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : H.Adj u v) (x : Fin n) :
    (delEdge H u v).neighborFinset x =
      if x = u then (H.neighborFinset u).erase v
      else if x = v then (H.neighborFinset v).erase u
      else H.neighborFinset x := by
  have huv : u ≠ v := H.ne_of_adj hadj
  ext y
  split_ifs with hxu hxv
  · subst hxu
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    change (H.Adj x y ∧ ¬ ((x = x ∧ y = v) ∨ (x = v ∧ y = x))) ↔ y ≠ v ∧ H.Adj x y
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨fun hy => hne (Or.inl ⟨rfl, hy⟩), h⟩
    · rintro ⟨hy, h⟩
      refine ⟨h, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact hy rfl
      · exact huv h1
  · subst hxv
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    change (H.Adj x y ∧ ¬ ((x = u ∧ y = x) ∨ (x = x ∧ y = u))) ↔ y ≠ u ∧ H.Adj x y
    constructor
    · rintro ⟨h, hne⟩
      exact ⟨fun hy => hne (Or.inr ⟨rfl, hy⟩), h⟩
    · rintro ⟨hy, h⟩
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
      · exact huv h1.symm
      · exact hy rfl
  · simp only [SimpleGraph.mem_neighborFinset]
    change (H.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) ↔ H.Adj x y
    constructor
    · exact And.left
    · intro h
      refine ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hxu h1
      · exact hxv h1

private lemma degree_delEdge {n : ℕ} (H : SimpleGraph (Fin n)) {u v : Fin n}
    (hadj : H.Adj u v) (x : Fin n) :
    (delEdge H u v).degree x =
      H.degree x - (if x = u ∨ x = v then 1 else 0) := by
  simp only [SimpleGraph.degree, neighborFinset_delEdge H hadj]
  by_cases hxu : x = u
  · subst hxu
    have hv : v ∈ H.neighborFinset x := by simpa using hadj
    simp [Finset.card_erase_of_mem hv]
  · by_cases hxv : x = v
    · subst hxv
      have hu : u ∈ H.neighborFinset x := by simpa [SimpleGraph.adj_comm] using hadj
      simp [hxu, Finset.card_erase_of_mem hu]
    · simp [hxu, hxv]

variable {n : ℕ}

def Capacity (d : Fin n → ℕ) : Prop :=
  ∀ A : Finset (Fin n), ∑ i ∈ A, d i ≤
    A.card * (A.card - 1) + ∑ i ∈ Aᶜ, min A.card (d i)

private def cut (x y : Fin n) (d : Fin n → ℕ) (i : Fin n) :=
  d i - if i = x ∨ i = y then 1 else 0

private lemma drop_two {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (px : 0 < d x) (py : 0 < d y) :
    (∑ i, cut x y d i) + 2 = ∑ i, d i := by
  have exact_drop (i : Fin n) : d i = cut x y d i +
      (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
    by_cases ex : i = x
    · subst i
      simp [cut,xy, Nat.sub_add_cancel px]
    by_cases ey : i = y
    · subst i
      simp [cut,xy.symm,Nat.sub_add_cancel py]
    simp [cut,ex,ey]
  conv_rhs => arg 2; ext i; rw [exact_drop i]
  simp [sum_add_distrib,add_assoc]

private lemma reduce_capacity {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (even : Even (∑ i, d i)) (cap : Capacity d)
    (mx : ∀ i, d i ≤ d x) (py : 0 < d y) :
    Capacity (cut x y d) := by
  classical
  let f := cut x y d
  intro A
  let k := A.card
  change (∑ i ∈ A, f i) ≤ k * (k - 1) + ∑ i ∈ Aᶜ, min k (f i)
  have total : (∑ i ∈ A, f i) + (∑ i ∈ Aᶜ, f i) + 2 =
      (∑ i ∈ A, d i) + ∑ i ∈ Aᶜ, d i := by
    rw [sum_add_sum_compl, sum_add_sum_compl]
    exact drop_two xy (py.trans_le (mx y)) py
  have le (i : Fin n) : f i ≤ d i := Nat.sub_le _ _
  have tail := sum_le_sum (s := Aᶜ) fun i _ =>
    show (min k (d i)) + f i ≤ min k (f i) + d i by have := le i; omega
  rw [sum_add_distrib,sum_add_distrib] at tail
  have orig : (∑ i ∈ A, d i) ≤ k * (k - 1) + ∑ i ∈ Aᶜ, min k (d i) := cap A
  by_cases hit : x ∈ A ∨ y ∈ A
  · have dec : (∑ i ∈ A, f i) < ∑ i ∈ A, d i := by
      apply sum_lt_sum (fun i _ => le i)
      have px := py.trans_le (mx y)
      rcases hit with hx | hy
      · exact ⟨x,hx,by simp [f,cut];omega⟩
      · exact ⟨y,hy,by simp [f,cut];omega⟩
    omega
  push Not at hit
  obtain ⟨hx,hy⟩ := hit
  have sa : (∑ i ∈ A, f i) = ∑ i ∈ A, d i := by
    apply sum_congr rfl
    intro i hi
    simp [f,cut,show i ≠ x from fun h => hx (h ▸ hi),show i ≠ y from fun h => hy (h ▸ hi)]
  have maxsum : (∑ i ∈ A, d i) ≤ k * d x := by
    simpa [k] using sum_le_sum (s := A) (fun i _ => mx i)
  have xc : x ∈ Aᶜ := mem_compl.mpr hx
  have yc : y ∈ Aᶜ := mem_compl.mpr hy
  by_cases big : d x ≤ k
  · have tt : (∑ i ∈ Aᶜ, min k (f i)) = ∑ i ∈ Aᶜ, f i :=
      sum_congr rfl fun i _ => min_eq_right ((le i).trans ((mx i).trans big))
    rw [tt]
    have extra : d x + d y ≤ ∑ i ∈ Aᶜ, d i := by
      have h := sum_le_sum_of_subset (show ({x,y} : Finset _) ⊆ Aᶜ from by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact xc
        · exact yc) (f := d)
      simpa [xy] using h
    have E : Even ((∑ i ∈ A, d i) + ∑ i ∈ Aᶜ, d i) := by rwa [sum_add_sum_compl]
    have Ep : Even (k * (k-1)) := by
      rcases Nat.even_or_odd k with h|h
      · exact h.mul_right _
      · obtain ⟨j,hj⟩ := h
        exact (show Even (k-1) from ⟨j,by omega⟩).mul_left _
    obtain ⟨w,hw⟩ := E
    obtain ⟨v,hv⟩ := Ep
    have small : (∑ i ∈ A, d i) ≤ k * (k-1) + d x := by
      have h := Nat.mul_le_mul_left (k-1) big
      have p : k = k-1+1 := by have := mx y; omega
      nlinarith only [maxsum,h,congrArg (fun z => z*d x) p]
    omega
  have tx : min k (f x) = k := by simp [f,cut];omega
  let T := Aᶜ.erase x
  have yt : y ∈ T := mem_erase.mpr ⟨xy.symm,yc⟩
  have part (g : Fin n → ℕ) : (∑ i ∈ Aᶜ, g i) = (∑ i ∈ T, g i) + g x :=
    (sum_erase_add _ _ xc).symm
  rw [part,tx]
  rw [part,min_eq_left (by omega : k ≤ d x)] at orig
  by_cases hi : k < d y
  · have eq : (∑ i ∈ T, min k (f i)) = ∑ i ∈ T, min k (d i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hx' : i = x
      · subst i;omega
      by_cases hy' : i = y
      · subst i;simp [f,cut];omega
      simp [f,cut,hx',hy']
    omega
  have better := cap (insert x A)
  rw [sum_insert hx,card_insert_of_notMem hx,show (insert x A)ᶜ = T by ext i; simp [T]] at better
  change d x + (∑ i ∈ A, d i) ≤ (k+1) * (k+1-1) + ∑ i ∈ T, min (k+1) (d i) at better
  rw [Nat.add_sub_cancel] at better
  have scaled : k * (∑ i ∈ T, min (k+1) (d i)) < (k+1) * ∑ i ∈ T, min k (d i) := by
    rw [mul_sum,mul_sum]
    apply sum_lt_sum
    · intro i _
      by_cases low : d i ≤ k
      · rw [min_eq_right (by omega : d i ≤ k+1),min_eq_right low]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [min_eq_left (by omega : k+1 ≤ d i),min_eq_left (by omega : k ≤ d i),mul_comm]
    · refine ⟨y,yt,?_⟩
      rw [min_eq_right (by omega : d y ≤ k+1),min_eq_right (by omega : d y ≤ k)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) py
  have strict : (∑ i ∈ A, d i) < k * (k-1) + ((∑ i ∈ T, min k (d i)) + k) := by
    by_contra! h
    have kk : k*(k-1)+k = k*k := by rw [← Nat.mul_succ];congr 1;omega
    have h' : k*k + (∑ i ∈ T, min k (d i)) ≤ ∑ i ∈ A, d i := by omega
    nlinarith only [maxsum,scaled,Nat.mul_le_mul_left k better,Nat.mul_le_mul_left (k+1) h']
  have bound : (∑ i ∈ T, min k (d i)) ≤ (∑ i ∈ T, min k (f i)) + 1 := by
    have h := sum_le_sum (s := T) (f := fun i => min k (d i))
      (g := fun i => min k (f i) + if i = y then 1 else 0) (by
        intro i hi'
        have ne := (mem_erase.mp hi').1
        by_cases eq : i = y
        · subst i;simp [f,cut];omega
        simp [f,cut,eq,ne])
    simpa [sum_add_distrib,yt] using h
  omega

private lemma support_bound (d : Fin n → ℕ) (cap : Capacity d) (x : Fin n) :
    d x ≤ (({x}ᶜ : Finset (Fin n)).filter (fun i => 0 < d i)).card := by
  have h := cap {x}
  have he (i : Fin n) : min 1 (d i) = if 0 < d i then 1 else 0 := by split <;> omega
  rw [card_filter]
  simpa only [sum_singleton,card_singleton,Nat.sub_self,mul_zero,zero_add,he] using h

/-- Restore the pair of decrements, performing one edge switch if necessary. -/
private lemma restore {x y : Fin n} (xy : x ≠ y) {d : Fin n → ℕ}
    (cap : Capacity d) (p : 0 < d x) (py : 0 < d y)
    (mn : ∀ i, 0 < d i → d y ≤ d i)
    (H : SimpleGraph (Fin n)) (hh : ∀ i, H.degree i = cut x y d i) :
    ∃ J : SimpleGraph (Fin n), ∀ i, J.degree i = d i := by
  by_cases e : H.Adj x y
  case neg =>
    refine ⟨addEdge H x y xy,fun i => ?_⟩
    rw [degree_addEdge H xy e,hh]
    unfold cut
    split
    · rename_i h
      rcases h with rfl|rfl <;> omega
    · simp
  obtain ⟨z,zx,pz,nxz⟩ : ∃ z, z ≠ x ∧ 0 < d z ∧ ¬ H.Adj x z := by
    by_contra! no
    have hle : ({x}ᶜ : Finset (Fin n)).filter (fun i => 0 < d i) ⊆ H.neighborFinset x := by
      intro i hi
      simp only [mem_filter,mem_compl,mem_singleton] at hi
      exact (H.mem_neighborFinset _ _).mpr (no i hi.1 hi.2)
    have := (support_bound d cap x).trans (card_le_card hle)
    rw [SimpleGraph.card_neighborFinset_eq_degree,hh] at this
    simp [cut] at this
    omega
  have zy : z ≠ y := fun he => nxz (he ▸ e)
  have hx : x ∈ H.neighborFinset y := (H.mem_neighborFinset _ _).mpr e.symm
  obtain ⟨w,zw,wy,nyw⟩ : ∃ w, H.Adj z w ∧ w ≠ y ∧ ¬ H.Adj y w := by
    by_contra! no
    have sub : H.neighborFinset z ⊆ insert y ((H.neighborFinset y).erase x) := by
      intro i hi
      have hzi := (H.mem_neighborFinset _ _).mp hi
      by_cases hi' : i = y
      · exact mem_insert.mpr (Or.inl hi')
      exact mem_insert.mpr (Or.inr (mem_erase.mpr
        ⟨fun he => nxz (he ▸ hzi.symm), (H.mem_neighborFinset _ _).mpr (no i hzi hi')⟩))
    have hle := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_erase_add_one hx,SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree,hh,hh] at hle
    simp only [cut,zx,zy,false_or,or_true,if_false,if_true,Nat.sub_zero] at hle
    have := mn z pz
    omega
  have wx : w ≠ x := fun he => nxz (he ▸ zw.symm)
  let D := delEdge H z w
  have dx : ¬ D.Adj x z := fun h => nxz h.1
  let P := addEdge D x z zx.symm
  have dy : ¬ P.Adj y w := by
    rintro (h|⟨h,_⟩|⟨h,_⟩)
    · exact nyw h.1
    · exact xy h.symm
    · exact zy h.symm
  have pw : 0 < d w := by
    have h : 0 < (H.neighborFinset w).card := card_pos.mpr ⟨z,(H.mem_neighborFinset _ _).mpr zw.symm⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree,hh] at h
    simpa [cut,wx,wy] using h
  refine ⟨addEdge P y w wy.symm,fun i => ?_⟩
  rw [degree_addEdge P wy.symm dy,degree_addEdge D zx.symm dx,degree_delEdge H zw,hh]
  unfold cut
  by_cases ix : i = x
  · subst i;simp [xy,zx.symm,wx.symm,Nat.sub_add_cancel p]
  by_cases iy : i = y
  · subst i;simp [xy.symm,zy.symm,wy.symm,Nat.sub_add_cancel py]
  by_cases iz : i = z
  · subst i;simp [zx,zy,zw.ne,Nat.sub_add_cancel pz]
  by_cases iw : i = w
  · subst i;simp [wx,wy,zw.ne.symm,Nat.sub_add_cancel pw]
  simp [ix,iy,iz,iw]

/-- Unordered Erdős–Gallai criterion, sufficiency. -/
theorem erdos_gallai (d : Fin n → ℕ) (even : Even (∑ i, d i)) (cap : Capacity d) :
    ∃ H : SimpleGraph (Fin n), ∀ i, H.degree i = d i := by
  generalize hsize : (∑ i, d i) = t
  induction t using Nat.strong_induction_on generalizing d with
  | h t ih =>
    by_cases zero : ∀ i, d i = 0
    · exact ⟨⊥,fun i => by simp [zero i]⟩
    push Not at zero
    obtain ⟨a,ha⟩ := zero
    obtain ⟨x,_,mx⟩ := exists_max_image univ d ⟨a,mem_univ _⟩
    have maxd (i : Fin n) : d i ≤ d x := mx i (mem_univ i)
    have px : 0 < d x := (Nat.pos_of_ne_zero ha).trans_le (maxd a)
    obtain ⟨y,hy,my⟩ := exists_min_image _ d (card_pos.mp (px.trans_le (support_bound d cap x)))
    simp only [mem_filter,mem_compl,mem_singleton] at hy
    have xy : x ≠ y := Ne.symm hy.1
    have py := hy.2
    have miny (i : Fin n) (hi : 0 < d i) : d y ≤ d i := by
      by_cases he : i = x
      · exact he.symm ▸ maxd y
      exact my i (by simp [he,hi])
    have total := drop_two xy px py
    have small : (∑ i, cut x y d i) < t := by omega
    have even' : Even (∑ i, cut x y d i) := by
      obtain ⟨s,hs⟩ := even
      exact ⟨s-1,by omega⟩
    obtain ⟨H,hH⟩ := ih _ small _ even' (reduce_capacity xy even cap maxd py) rfl
    exact restore xy cap px py miny H hH
/- Local form of the Schreib–Yavari capacity bound and parity of imbalances. -/

private lemma capacity_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : V) (himb : ∀ e ∈ G.edgeSet, (∃ z ∈ e, G.Adj x z) → 1 ≤ imb G e)
    (A : Finset (Sym2 V)) :
    let Δ := G.degree x
    A.card * (Δ - A.card) ≤ ∑ e ∈ G.edgeFinset \ A, min A.card (imb G e) := by
  intro Δ
  set k := A.card
  by_cases hk : k = 0 ∨ Δ ≤ k
  · rcases hk with hk0 | hΔk
    · simp [hk0]
    · have : Δ - k = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
  push Not at hk
  rcases hk with ⟨hk0, hkΔ⟩
  set r := Δ - k
  have hr_pos : 1 ≤ r := by omega
  have hdx : G.degree x = Δ := rfl
  -- Edges incident to x
  set Ex := G.incidenceFinset x
  have hEx_sub : Ex ⊆ G.edgeFinset := fun e he => by
    rw [SimpleGraph.mem_edgeFinset]
    exact (G.mem_incidenceFinset x e).mp he |>.1
  have hEx_card : Ex.card = Δ := by rw [G.card_incidenceFinset_eq_degree, hdx]
  set a := (Ex ∩ A).card
  have ha_le_k : a ≤ k := Finset.card_le_card Finset.inter_subset_right
  set W := (G.neighborFinset x).filter (fun z => s(x, z) ∉ A)
  have hW_card : W.card = Δ - a := by
    have hbij : W.card = (Ex \ A).card := by
      refine Finset.card_bij (fun z _ => s(x, z)) ?_ ?_ ?_
      · intro z hz
        simp only [W, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
        rw [Finset.mem_sdiff]
        exact ⟨(G.mem_incidenceFinset x _).mpr ⟨hz.1, Sym2.mem_mk_left x z⟩, hz.2⟩
      · intro z₁ _ z₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · rw [← h1, h2]
      · intro e he
        rw [Finset.mem_sdiff, G.mem_incidenceFinset] at he
        rcases he.1 with ⟨heE, hxe⟩
        rcases Sym2.mem_iff_exists.mp hxe with ⟨z, rfl⟩
        have hadj : G.Adj x z := heE
        refine ⟨z, ?_, rfl⟩
        simp only [W, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj, he.2⟩
    rw [hbij, Finset.card_sdiff, hEx_card]
    have hcomm : A ∩ Ex = Ex ∩ A := Finset.inter_comm A Ex
    rw [hcomm]
  have hr_le_W : r ≤ W.card := by omega
  rcases Finset.exists_subset_card_eq hr_le_W with ⟨R, hRW, hRcard⟩
  set X := W \ R
  have hXcard : X.card = k - a := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRW, hW_card, hRcard]
    omega
  have hx_not_R : x ∉ R := fun hxR => by
    have hxW := hRW hxR
    simp only [W, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hxW
    exact G.loopless.irrefl x hxW.1
  -- Set of edges from x to R, from x to X, and escape edges F \ A
  set ER := R.image (fun z => s(x, z))
  set EX := X.image (fun z => s(x, z))
  set F := G.edgeFinset.filter (fun e => ∃ z ∈ R, ∃ y, y ∉ insert x R ∧ e = s(z, y))
  have hER_sub : ER ⊆ G.edgeFinset \ A := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hzR, rfl⟩
    have hzW := hRW hzR
    simp only [W, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hzW
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    exact ⟨hzW.1, hzW.2⟩
  have hEX_sub : EX ⊆ G.edgeFinset \ A := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨z, hzX, rfl⟩
    have hzW := (Finset.mem_sdiff.mp hzX).1
    simp only [W, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hzW
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    exact ⟨hzW.1, hzW.2⟩
  have hFA_sub : F \ A ⊆ G.edgeFinset \ A :=
    Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
  have hdisj_ER_EX : Disjoint ER EX := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨z₂, hz₂, heq⟩
    have hz12 : z₁ = z₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h.symm
      · rw [← h1, ← h2]
    exact (Finset.mem_sdiff.mp hz₂).2 (hz12 ▸ hz₁)
  have hF_not_x : ∀ e ∈ F, x ∉ e := by
    intro e he hxe
    rcases (Finset.mem_filter.mp he).2 with ⟨z, hzR, y, hy, rfl⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hx_not_R hzR
    · exact hy (Finset.mem_insert_self x R)
  have hdisj_ER_FA : Disjoint ER (F \ A) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
    exact hF_not_x _ (Finset.mem_sdiff.mp h2).1 (Sym2.mem_mk_left x z)
  have hdisj_EX_FA : Disjoint EX (F \ A) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨z, _, rfl⟩
    exact hF_not_x _ (Finset.mem_sdiff.mp h2).1 (Sym2.mem_mk_left x z)
  -- Sum over ER ∪ EX ∪ (F \ A) ≤ sum over G.edgeFinset \ A
  have hunion_sub : ER ∪ EX ∪ (F \ A) ⊆ G.edgeFinset \ A :=
    Finset.union_subset (Finset.union_subset hER_sub hEX_sub) hFA_sub
  have hsum_le : (∑ e ∈ ER, min k (imb G e)) + (∑ e ∈ EX, min k (imb G e)) +
      (∑ e ∈ F \ A, min k (imb G e)) ≤ ∑ e ∈ G.edgeFinset \ A, min k (imb G e) := by
    have hdisj12 : Disjoint (ER ∪ EX) (F \ A) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_ER_FA, hdisj_EX_FA⟩
    rw [← Finset.sum_union hdisj_ER_EX, ← Finset.sum_union hdisj12]
    exact Finset.sum_le_sum_of_subset hunion_sub
  -- 1. Contribution of ER
  set ρ := ∑ z ∈ R, (G.degree z - r)
  have hER_sum : (∑ e ∈ ER, min k (imb G e)) + ρ ≥ r * k := by
    have hinj : Set.InjOn (fun z => s(x, z)) (R : Set V) := by
      intro z₁ _ z₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
    rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
    rw [show r * k = ∑ _z ∈ R, k by simp [hRcard]]
    apply Finset.sum_le_sum
    intro z _
    simp only [imb,Sym2.lift_mk,hdx,Nat.dist]
    omega
  -- 2. Contribution of EX
  have hEX_sum : k - a ≤ ∑ e ∈ EX, min k (imb G e) := by
    have hEX_card : EX.card = k - a := by
      rw [Finset.card_image_of_injOn]
      · exact hXcard
      · intro z₁ _ z₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · rw [← h1, h2]
    have h1 : EX.card = ∑ _e ∈ EX, 1 := by simp
    rw [← hEX_card, h1]
    refine Finset.sum_le_sum fun e he => ?_
    have heE : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hEX_sub he)).1)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    have hxz := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hge1 := himb _ heE ⟨z,Sym2.mem_mk_right x z,(G.mem_neighborFinset _ _).mp hxz⟩
    omega
  -- 3. Card of F ≥ ρ
  have hF_card : ρ ≤ F.card := by
    set P := R.biUnion (fun z => ((G.neighborFinset z) \ insert x R).image (fun y => (z, y)))
    have hP_card : P.card = ∑ z ∈ R, ((G.neighborFinset z) \ insert x R).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ => ?_
        exact Finset.card_image_of_injective _ fun y₁ y₂ h => (Prod.mk.inj h).2
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    have hP_ge : ρ ≤ P.card := by
      rw [hP_card]
      refine Finset.sum_le_sum fun z hzR => ?_
      have hsub_deg : ((G.neighborFinset z) ∩ insert x R).card ≤ r := by
        have hsub : (G.neighborFinset z) ∩ insert x R ⊆ (insert x R).erase z := by
          intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
        have hle := Finset.card_le_card hsub
        have hz_in : z ∈ insert x R := Finset.mem_insert_of_mem hzR
        rw [Finset.card_erase_of_mem hz_in, Finset.card_insert_of_notMem hx_not_R, hRcard] at hle
        omega
      have hcard_sdiff : ((G.neighborFinset z) \ insert x R).card =
          G.degree z - ((G.neighborFinset z) ∩ insert x R).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, SimpleGraph.degree]
      omega
    have hP_le_F : P.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_biUnion] at hp
        rcases hp with ⟨z, hzR, hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨y, hy, rfl⟩
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hy.1, z, hzR, y, hy.2, rfl⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_biUnion] at hp₁ hp₂
        rcases hp₁ with ⟨z₁, hz₁, hp₁'⟩
        rcases Finset.mem_image.mp hp₁' with ⟨y₁, hy₁, rfl⟩
        rcases hp₂ with ⟨z₂, hz₂, hp₂'⟩
        rcases Finset.mem_image.mp hp₂' with ⟨y₂, hy₂, rfl⟩
        rw [Finset.mem_sdiff] at hy₁ hy₂
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (Finset.mem_insert_of_mem hz₂) hy₁.2
    omega
  -- 4. Card of F ∩ A ≤ k - a (since F is disjoint from Ex)
  have hFA_card : ρ - (k - a) ≤ (F \ A).card := by
    have hdisj_FA_Ex : Disjoint (F ∩ A) (Ex ∩ A) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hxe : x ∈ e := ((G.mem_incidenceFinset x e).mp (Finset.mem_inter.mp h2).1).2
      exact hF_not_x e (Finset.mem_inter.mp h1).1 hxe
    have hunion_A : (F ∩ A) ∪ (Ex ∩ A) ⊆ A :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hFA_le : (F ∩ A).card + a ≤ k := by
      have := Finset.card_le_card hunion_A
      rwa [Finset.card_union_of_disjoint hdisj_FA_Ex] at this
    have hsdiff : (F \ A).card = F.card - (F ∩ A).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    omega
  -- 5. Contribution of F \ A
  have hFA_sum : ρ - (k - a) ≤ ∑ e ∈ F \ A, min k (imb G e) := by
    have h1 : (F \ A).card = ∑ _e ∈ F \ A, 1 := by simp
    have hge : (F \ A).card ≤ ∑ e ∈ F \ A, min k (imb G e) := by
      rw [h1]
      refine Finset.sum_le_sum fun e he => ?_
      have heE : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (hFA_sub he)).1
      obtain ⟨z,hz,w,_,rfl⟩ := (mem_filter.mp (mem_sdiff.mp he).1).2
      have hxz := (mem_filter.mp (hRW hz)).1
      have hge1 := himb _ heE ⟨z,Sym2.mem_mk_left z w,(G.mem_neighborFinset _ _).mp hxz⟩
      omega
    omega
  -- Combine all three disjoint pieces!
  have hcombine : r * k ≤ (∑ e ∈ ER, min k (imb G e)) + (∑ e ∈ EX, min k (imb G e)) +
      (∑ e ∈ F \ A, min k (imb G e)) := by
    omega
  have hrk_comm : k * r = r * k := Nat.mul_comm k r
  omega

private lemma parity_imb {V : Type} [Fintype V] (G : SimpleGraph V) :
    Even (∑ e ∈ G.edgeFinset, imb G e) := by
  have hmod : (∑ e ∈ G.edgeFinset, imb G e) % 2 =
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => G.degree u + G.degree v, fun _ _ => Nat.add_comm _ _⟩ e) % 2 := by
    rw [Finset.sum_nat_mod]
    symm
    rw [Finset.sum_nat_mod]
    symm
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
        simp only [imb, Sym2.lift_mk]
        rcases le_total (G.degree u) (G.degree v) with h | h
        · rw [Nat.dist_eq_sub_of_le h]
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
          rw [ht]; omega
        · rw [Nat.dist_eq_sub_of_le_right h]
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
          rw [ht]; omega
  have hsum_deg_sq : (∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => G.degree u + G.degree v, fun _ _ => Nat.add_comm _ _⟩ e) =
      ∑ v : V, G.degree v * G.degree v := by
    have h1 : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => G.degree u + G.degree v, fun _ _ => Nat.add_comm _ _⟩ e =
        ∑ v : V, if v ∈ e then G.degree v else 0 := by
      intro e he
      have heE : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := G.ne_of_adj heE
          simp only [Sym2.lift_mk]
          have hflt : Finset.univ.filter (fun w : V => w ∈ s(u, v)) = {u, v} := by
            ext w
            simp [Sym2.mem_iff]
          rw [← Finset.sum_filter, hflt, Finset.sum_pair huv]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    have heq : G.edgeFinset.filter (fun e => v ∈ e) = G.incidenceFinset v := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
      rfl
    rw [heq, G.card_incidenceFinset_eq_degree]
  have hsq_mod : (∑ v : V, G.degree v * G.degree v) % 2 = (∑ v : V, G.degree v) % 2 := by
    rw [Finset.sum_nat_mod]
    symm
    rw [Finset.sum_nat_mod]
    symm
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have : G.degree v % 2 = 0 ∨ G.degree v % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have h2m : (∑ v : V, G.degree v) % 2 = 0 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    omega
  rw [Nat.even_iff, hmod, hsum_deg_sq, hsq_mod, h2m]

/-- Positive imbalance is only needed on edges touching the neighbours of
one vertex whose degree exceeds every edge imbalance. -/
theorem local_imbalance {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)
    (maxGap : ∀ e ∈ G.edgeSet, imb G e ≤ G.degree x - 1)
    (pos : ∀ e ∈ G.edgeSet, (∃ z ∈ e, G.Adj x z) → 1 ≤ imb G e) :
    IsGraphic (M G) := by
  classical
  let m := G.edgeFinset.card
  let E : Fin m ≃ G.edgeFinset := G.edgeFinset.equivFin.symm
  let f (i : Fin m) := (E i).val
  let d (i : Fin m) := imb G (f i)
  have inj : Function.Injective f := fun _ _ h => E.injective (Subtype.ext h)
  have mem (i : Fin m) : f i ∈ G.edgeFinset := (E i).property
  have onto : univ.image f = G.edgeFinset := by
    ext e
    constructor
    · rintro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mem i
    · intro he
      exact mem_image.mpr ⟨E.symm ⟨e,he⟩,mem_univ _,by simp [f]⟩
  have repr : univ.val.map d = M G := by
    have eq : univ.val.map f = G.edgeFinset.val := by
      rw [← onto]
      exact congrArg Finset.val (Finset.map_eq_image (⟨f, inj⟩ : Fin m ↪ _) univ)
    unfold M
    rw [← eq,Multiset.map_map]
    rfl
  have even : Even (∑ i, d i) := by
    change Even (univ.val.map d).sum
    rw [repr]
    exact parity_imb G
  have cap : Capacity d := by
    intro K
    have comp : G.edgeFinset \ K.image f = Kᶜ.image f := by
      rw [← onto,← image_sdiff _ _ inj]
      rfl
    have h := capacity_bound G x pos (K.image f)
    dsimp only at h
    rw [card_image_of_injective _ inj,comp,sum_image inj.injOn] at h
    have small : (∑ i ∈ K, d i) ≤ K.card * (G.degree x - 1) := by
      simpa using sum_le_sum (s := K) (fun i _ =>
        show d i ≤ G.degree x - 1 from maxGap (f i) (SimpleGraph.mem_edgeFinset.mp (mem i)))
    have mid := Nat.mul_le_mul_left K.card
      (show G.degree x - 1 ≤ K.card - 1 + (G.degree x - K.card) by omega)
    rw [Nat.mul_add] at mid
    exact small.trans (mid.trans (Nat.add_le_add_left h _))
  obtain ⟨H,hs⟩ := erdos_gallai d even cap
  refine ⟨m,H,?_⟩
  rw [← repr]
  exact Multiset.map_congr rfl fun i _ => hs i

/-- For a maximum-degree vertex the estimate on the largest imbalance is automatic. -/
theorem max_degree_local {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)
    (mx : ∀ v, G.degree v ≤ G.degree x)
    (pos : ∀ e ∈ G.edgeSet, (∃ z ∈ e, G.Adj x z) → 1 ≤ imb G e) :
    IsGraphic (M G) := by
  apply local_imbalance G x _ pos
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have pu : 1 ≤ G.degree u := card_pos.mpr ⟨v,by simpa using he⟩
    have pv : 1 ≤ G.degree v := card_pos.mpr ⟨u,by simpa [SimpleGraph.adj_comm] using he⟩
    have := mx u
    have := mx v
    simp only [imb,Sym2.lift_mk,Nat.dist]
    omega

end MO426935Proof

theorem OMA.solution : type_of% @OMA.S_mo_426935.main := by
  classical
  intro V _ G pos
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨0,⊥,?_⟩
    have hE : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact isEmptyElim u
    simp [OMA.S_mo_426935.M,hE]
  | inr h =>
    obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
    exact MO426935Proof.max_degree_local G x (fun v => hx v (Finset.mem_univ v))
      (fun e he _ => pos e he)
