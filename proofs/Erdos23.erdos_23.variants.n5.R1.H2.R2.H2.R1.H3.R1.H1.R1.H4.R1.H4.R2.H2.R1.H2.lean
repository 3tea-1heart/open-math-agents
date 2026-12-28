import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

-- Credit: @Aranduil
/-!
A potential for cut gains in triangle-free graphs.

Selecting a vertex of largest gain a consumes a units of budget. For
each neighbour the remaining gain drops by two, down to zero. Since
its neighbours are independent, their total old gain is at most the
budget. The table covers this recurrence for budgets up to ten.
The underlying cut inequality move_bound is from @AvPrince26.
The contradiction uses the two common neighbours and does not
require the permutation witnessing Hall’s condition.
-/
namespace SevenDouble

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

def potential (x : ℕ) : ℕ := [0,2,8,17,28,42,56][x]?.getD 0

def rate (a : ℕ) : ℕ := if a ≤ 1 then 2 else if a = 2 then 4 else 5

def table (m a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = 1 then m*(m+3) else if a = 2 then m*(m+6)
  else if a = 3 then [0,4,16,32,41,58,79,93,115,141,160][m]?.getD 0
  else if a = 4 then [0,4,16,32,48,58,79,95,116,141,160][m]?.getD 0
  else if a = 5 then [0,4,16,32,48,67,79,95,116,141,160][m]?.getD 0
  else [0,4,16,32,48,67,86,95,116,141,160][m]?.getD 0

theorem charge (w a : ℕ) (h : w ≤ a) (ha : a ≤ 6) :
    potential w ≤ potential (w-2) + rate a * w := by
  have t : ∀ i j : Fin 7, i.val ≤ j.val →
      potential i.val ≤ potential (i.val-2) + rate j.val * i.val := by decide +kernel
  exact t ⟨w, by omega⟩ ⟨a, by omega⟩ h

theorem transition (m a b : ℕ) (hm : m ≤ 10) (ha : a ≤ m) (hab : a ≤ b) (hb : b ≤ 6)
    (pos : 0 < a) : potential a + table (m-a) a + rate a * m ≤ table m b := by
  have t : ∀ i : Fin 11, ∀ j k : Fin 7, j.val ≤ i.val → j.val ≤ k.val → 0 < j.val →
      potential j.val + table (i.val-j.val) j.val + rate j.val * i.val ≤ table i.val k.val := by
    decide +kernel
  exact t ⟨m, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab pos

theorem point (s d : ℕ) (lo : 1 ≤ s) (hi : s ≤ 6) (le : s ≤ d) (cap : d ≤ 8) :
    8*s + 18*(d-s) ≤ 49 + 3*(s*(d-s)) + s*(d+2-2*s) + potential (d-2*s) := by
  have t : ∀ i : Fin 7, ∀ j : Fin 9, 1 ≤ i.val → i.val ≤ j.val →
      8*i.val + 18*(j.val-i.val) ≤ 49 + 3*(i.val*(j.val-i.val)) +
        i.val*(j.val+2-2*i.val) + potential (j.val-2*i.val) := by decide +kernel
  exact t ⟨s, by omega⟩ ⟨d, by omega⟩ lo le

/-- We only need the bound on subsets of positive gain. -/
def Allowed (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (V : Finset (Fin 25)) (w : Fin 25 → ℕ) (m : ℕ) : Prop :=
  ∀ S ⊆ V, (∀ x ∈ S, 0 < w x) →
    ∑ x ∈ S, w x ≤ m + ∑ x ∈ S, (G.neighborFinset x ∩ S).card

lemma insert_cost (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (v : Fin 25) (S : Finset (Fin 25)) (hs : v ∉ S) :
    (∑ x ∈ insert v S, (G.neighborFinset x ∩ insert v S).card) =
      (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
        ∑ x ∈ S, (if G.Adj v x then 2 else 0) := by
  have one (x : Fin 25) :
      (G.neighborFinset x ∩ insert v S).card =
      (G.neighborFinset x ∩ S).card + if G.Adj v x then 1 else 0 := by
    by_cases h : G.Adj v x
    · have eq : G.neighborFinset x ∩ insert v S = insert v (G.neighborFinset x ∩ S) := by
        ext u
        by_cases e : u = v
        · subst u; simp [h.symm]
        · simp [e]
      rw [eq,card_insert_of_notMem (by simp [hs]),if_pos h]
    · have eq : G.neighborFinset x ∩ insert v S = G.neighborFinset x ∩ S := by
        ext u
        by_cases e : u = v
        · subst u; simp [G.adj_comm x v,h]
        · simp [e]
      rw [eq,if_neg h,add_zero]
  have count : (G.neighborFinset v ∩ S).card = ∑ x ∈ S, (if G.Adj v x then 1 else 0) := by
    rw [inter_comm,← filter_mem_eq_inter,← sum_filter]
    simp
  rw [sum_insert hs,one,if_neg (G.loopless.irrefl v),add_zero,count,
    sum_congr rfl (fun x (_ : x ∈ S) => one x),sum_add_distrib,add_left_comm,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split <;> rfl

lemma descend (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (V : Finset (Fin 25)) (w : Fin 25 → ℕ) (m : ℕ)
    (bound : Allowed G V w m) (v : Fin 25) (hv : v ∈ V) (pos : 0 < w v) :
    Allowed G (V.erase v) (fun x => w x - if G.Adj v x then 2 else 0) (m-w v) := by
  intro S hs hp
  have out : v ∉ S := fun h => notMem_erase v V (hs h)
  have old := bound (insert v S) (insert_subset hv (hs.trans (erase_subset _ _))) (by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact pos
    · have : 0 < w x - (if G.Adj v x then 2 else 0) := hp x hx
      omega)
  rw [sum_insert out,insert_cost G v S out] at old
  have eq : (∑ x ∈ S, (w x - if G.Adj v x then 2 else 0)) +
      (∑ x ∈ S, (if G.Adj v x then 2 else 0)) = ∑ x ∈ S, w x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have : 0 < w x - (if G.Adj v x then 2 else 0) := hp x hx
    omega
  change (∑ x ∈ S, (w x - if G.Adj v x then 2 else 0)) ≤ _
  omega

/-- Control the sum of potentials over the entire vertex set. -/
theorem ceiling (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (V : Finset (Fin 25)) (w : Fin 25 → ℕ) (m b : ℕ)
    (bound : Allowed G V w m) (hm : m ≤ 10) (hb : b ≤ 6) (cap : ∀ x ∈ V, w x ≤ b) :
    (∑ x ∈ V, potential (w x)) ≤ table m b := by
  induction V using Finset.strongInductionOn generalizing w m b with
  | _ V ih =>
  by_cases ne : V.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    exact Nat.zero_le _
  obtain ⟨v,hv,mx⟩ := exists_max_image V w ne
  by_cases pos : 0 < w v
  swap
  · have zero (x) (hx : x ∈ V) : potential (w x) = 0 := by
      have := mx x hx
      rw [show w x = 0 by omega]
      rfl
    rw [sum_eq_zero zero]
    exact Nat.zero_le _
  have small : w v ≤ 6 := (cap v hv).trans hb
  have ave : w v ≤ m := by
    have single := bound {v} (singleton_subset_iff.mpr hv) (by simpa using pos)
    simpa using single
  let R := V.erase v
  let w' (x : Fin 25) := w x - if G.Adj v x then 2 else 0
  have sub : R ⊆ V := erase_subset _ _
  have recBound : (∑ x ∈ R, potential (w' x)) ≤ table (m-w v) (w v) :=
    ih R (erase_ssubset hv) w' (m-w v) (w v) (descend G V w m bound v hv pos)
      (by omega) small (fun x hx => (Nat.sub_le _ _).trans (mx x (sub hx)))
  let N := R.filter fun x => G.Adj v x ∧ 0 < w x
  have nc : ∑ x ∈ N, w x ≤ m := by
    have nn : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := by
      intro x hx y hy
      exact independent_neighbors G tf v x
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.1) y
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1)
    have z := bound N ((filter_subset _ _).trans sub) (fun _ hx => (mem_filter.mp hx).2.2)
    rwa [inside_zero G N nn,add_zero] at z
  have spent : (∑ x ∈ R, potential (w x)) ≤
      (∑ x ∈ R, potential (w' x)) + rate (w v) * ∑ x ∈ N, w x := by
    unfold N
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    by_cases h : G.Adj v x
    · by_cases p : 0 < w x
      · simpa only [w',if_pos h,if_pos (And.intro h p)] using charge (w x) (w v) (mx x (sub hx)) small
      · simp [w',Nat.eq_zero_of_not_pos p]
    · simp [w',h]
  have cost := Nat.mul_le_mul_left (rate (w v)) nc
  have step := transition m (w v) b hm ave (cap v hv) hb pos
  have total : (∑ x ∈ R, potential (w x)) + potential (w v) = ∑ x ∈ V, potential (w x) :=
    sum_erase_add _ _ hv
  omega

end SevenDouble

open SimpleGraph Finset SevenDouble
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1_H4_R2_H2_R1.H2 := by
  intro G inst tf sat bot top degree ind bad sep lim H size K T card nt labels small
    s ss ds every upper f fi onto edge each misses
  change H.card = 7 at size
  have nine (a) (ha : a ∈ H) : G.degree a = 9 := (mem_filter.mp ha).2
  have hi (x) (hx : x ∈ H) (y) (hy : y ∈ H) : ¬ G.Adj x y := by
    intro e
    have := sep x y e (nine x hx)
    have := nine y hy
    omega
  have cap (y) (hy : y ∈ Hᶜ) : G.degree y ≤ 8 := by
    have ne : G.degree y ≠ 9 := fun h => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := (degree y).2
    omega
  have wt : (∑ x ∈ H, G.degree x) = 63 := by
    rw [sum_congr rfl nine,sum_const,smul_eq_mul,size]
  have ks (v) (hv : v ∈ K) : G.neighborFinset v = H := (mem_filter.mp hv).2
  have ts : T ⊆ Hᶜ := sdiff_subset
  let m := G.edgeFinset.card - 89
  let w (x) := G.degree x - 2*s x
  let g (x) := G.degree x + 2 - 2*s x
  let q (x) := G.degree x - s x
  have big : m + 89 = G.edgeFinset.card := Nat.sub_add_cancel (by omega)
  have lims : 8 ≤ m ∧ m ≤ 10 := by omega
  have le (x) : s x ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have low (x) (hx : x ∈ T) : 1 ≤ s x := (labels x hx).1
  have allow : Allowed G T w m := by
    intro S hs hp
    have d : Disjoint H S := disjoint_left.mpr fun _ h h' => mem_compl.mp (ts (hs h')) h
    have b := move_bound G H hi bad ∅ S (empty_subset _) d
    simp only [wt, inter_empty,card_empty,mul_zero,add_zero,sum_empty,sum_add_distrib] at b
    have eq : (∑ x ∈ S, w x) + (∑ x ∈ S, 2 * s x) = ∑ x ∈ S, G.degree x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => Nat.sub_add_cancel (Nat.sub_pos_iff_lt.mp (hp x hx)).le
    change 63 + 26 + (∑ x ∈ S, G.degree x) ≤ G.edgeFinset.card +
      ((∑ x ∈ S, 2*s x) + ∑ x ∈ S, (G.neighborFinset x ∩ S).card) at b
    omega
  have bound := ceiling G tf T w m 6 allow lims.2 le_rfl (by
    intro x hx
    unfold w
    have := cap x (ts hx)
    have := low x hx
    omega)
  have high (v) (hv : v ∈ H) :
      ∑ x ∈ G.neighborFinset v ∩ T, g x ≤ m + 9 := by
    have ok : ∀ x ∈ G.neighborFinset v ∩ T, ∀ y ∈ G.neighborFinset v ∩ T, ¬ G.Adj x y :=
      fun x hx y hy => independent_neighbors G tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have z := every _ inter_subset_right ok {v} (singleton_subset_iff.mpr hv)
    have one (x) (hx : x ∈ G.neighborFinset v ∩ T) :
        (G.neighborFinset x ∩ {v}).card = 1 := by
      have e : v ∈ G.neighborFinset x := by
        exact (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp (mem_inter.mp hx).1).symm
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr e),card_singleton]
    have eq (x) (hx : x ∈ G.neighborFinset v ∩ T) :
        G.degree x + 2 * (G.neighborFinset x ∩ {v}).card - 2*s x = g x := by
      rw [one x hx, mul_one]
    rw [card_singleton, sum_congr rfl eq] at z
    change (G.neighborFinset v ∩ T).sum g ≤ _
    omega
  have residual (v) (hv : v ∈ H) :
      ∑ x ∈ G.neighborFinset v ∩ T, q x ≤ m + 19 := by
    let I := G.neighborFinset v ∩ T
    have kh : K ⊆ G.neighborFinset v := by
      intro x hx
      rw [mem_neighborFinset, G.adj_comm, ← mem_neighborFinset,ks x hx]
      exact hv
    have dis : Disjoint K I :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_inter.mp h').2).2 h
    have u : K ∪ I ⊆ G.neighborFinset v := union_subset kh inter_subset_left
    have cost := sum_le_sum_of_subset_of_nonneg (f := fun x => G.degree x) u (fun _ _ _ => Nat.zero_le _)
    have kdeg (x) (hx : x ∈ K) : G.degree x = 7 := by
      rw [← G.card_neighborFinset_eq_degree x, ks x hx, size]
    rw [sum_union dis, sum_congr rfl kdeg, sum_const, smul_eq_mul,card] at cost
    have r := cost.trans (show (∑ x ∈ G.neighborFinset v, G.degree x) ≤ m+58 by
      have := (lim v).1 (nine v hv)
      omega)
    have p : ∀ x ∈ I, 2 * q x + 2 ≤ G.degree x + g x := by
      intro x _
      unfold q g
      have := le x
      omega
    have z := sum_le_sum p
    have ni : I.card = 7 := each v hv
    rw [sum_add_distrib,← mul_sum,sum_add_distrib, sum_const,smul_eq_mul,ni] at z
    have c : (∑ x ∈ I, g x) ≤ m + 9 := high v hv
    change (∑ x ∈ I, q x) ≤ _
    omega
  have a := sum_le_sum high
  have b := sum_le_sum residual
  rw [sum_incidence,sum_const,smul_eq_mul,size] at a b
  change (∑ x ∈ T, s x * g x) ≤ _ at a
  change (∑ x ∈ T, s x * q x) ≤ _ at b
  have line (x) (hx : x ∈ T) : 8*s x + 18*q x ≤
      49 + 3*(s x*q x) + s x*g x + potential (w x) :=
    point (s x) (G.degree x) (low x hx) (labels x hx).2 (le x) (cap x (ts hx))
  have c := sum_le_sum line
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,nt,ss] at c
  have sumq : (∑ x ∈ T, q x) + (∑ x ∈ T, s x) = ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (le x)
  have last : table m 6 < 82 + 8*m := by
    have options : m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases options with e|e|e <;> rw [e] <;> decide
  omega
