import OMAReductions.R_opg_acyclic_edge_coloring_R1_H2_R1_H1_R1

-- Source: https://www.openproblemgarden.org/op/acyclic_edge_coloring
-- Credit: @PythonProgrammer77
open SimpleGraph Finset
namespace SmallBipartite
variable {V : Type}

-- Label one finite set injectively using a prescribed palette.
private theorem number (s : Finset V) (P : Finset ℕ) (h : s.card ≤ P.card) :
    ∃ f : V → ℕ, (∀ v ∈ s, f v ∈ P) ∧ Set.InjOn f (s : Set V) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥s) (β := ↥P) (by simpa using h)
  let f := fun v => if hv : v ∈ s then (e ⟨v,hv⟩).val else 0
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    simp only [f, dif_pos hv]
    exact (e ⟨v,hv⟩).property
  · intro a ha b hb eq
    change a ∈ s at ha
    change b ∈ s at hb
    simp only [f, dif_pos ha, dif_pos hb] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))

-- Two sets can share a palette of size max(|A|, |B|). Keep the labels
-- on their intersection fixed and assign unused labels on B ∖ A.
private theorem number_two (A B : Finset V) (ha : A.card ≤ 7) (hb : B.card ≤ 7) :
    ∃ f : V → ℕ, (∀ v, f v < 7) ∧ Set.InjOn f (A : Set V) ∧ Set.InjOn f (B : Set V) := by
  classical
  obtain ⟨f, hf, inj⟩ := number A (range 7) (by simpa using ha)
  let used := (B ∩ A).image f
  have sub : used ⊆ range 7 := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact hf v (mem_inter.mp hv).2
  have left : (B \ A).card ≤ (range 7 \ used).card := by
    rw [card_sdiff_of_subset sub, card_range]
    have l : used.card ≤ (B ∩ A).card := card_image_le
    have := card_sdiff_add_card_inter B A
    omega
  obtain ⟨g,hg,gi⟩ := number (B \ A) (range 7 \ used) left
  let F := fun v => if v ∈ A then f v else if v ∈ B then g v else 0
  have onA (v) (h : v ∈ A) : F v = f v := if_pos h
  have offA (v) (h : v ∈ B) (k : v ∉ A) : F v = g v := by simp [F,k,h]
  have sep (v) (hv : v ∈ B) (w) (hw : w ∈ B) (va : v ∈ A) (wa : w ∉ A) : F v ≠ F w := by
    rw [onA v va, offA w hw wa]
    intro e
    exact (mem_sdiff.mp (hg w (mem_sdiff.mpr ⟨hw,wa⟩))).2
      (mem_image.mpr ⟨v,mem_inter.mpr ⟨hv,va⟩,e⟩)
  have ia : Set.InjOn F (A : Set V) := by
    intro a h b k e
    rw [onA a h, onA b k] at e
    exact inj h k e
  refine ⟨F, ?_, ia, ?_⟩
  · intro v
    unfold F
    split
    · exact mem_range.mp (hf _ ‹_›)
    split
    · exact mem_range.mp (mem_sdiff.mp (hg _ (mem_sdiff.mpr ⟨by assumption,by assumption⟩))).1
    · decide
  · intro v hv w hw e
    change v ∈ B at hv
    change w ∈ B at hw
    by_cases va : v ∈ A
    · by_cases wa : w ∈ A
      · exact ia va wa e
      exact (sep v hv w hw va wa e).elim
    by_cases wa : w ∈ A
    · exact (sep w hw v hv wa va e.symm).elim
    rw [offA v hv va, offA w hw wa] at e
    exact gi (mem_sdiff.mpr ⟨hv,va⟩) (mem_sdiff.mpr ⟨hw,wa⟩) e

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
private theorem cover [Nonempty V] (s : Finset V) (h : s.card ≤ 2) :
    ∃ a b : V, ∀ v ∈ s, v = a ∨ v = b := by
  classical
  let z : V := Classical.arbitrary V
  by_cases ne : s.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have small : (s.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
    by_cases other : (s.erase a).Nonempty
    · obtain ⟨b,hb⟩ := other
      exact ⟨a,b,fun v hv => or_iff_not_imp_left.mpr fun hne =>
        card_le_one.mp small v (mem_erase.mpr ⟨hne,hv⟩) b hb⟩
    · exact ⟨a,a,fun v hv => or_iff_not_imp_left.mpr fun hne =>
        (other ⟨v,mem_erase.mpr ⟨hne,hv⟩⟩).elim⟩
  exact ⟨z,z,fun v hv => (ne ⟨v,hv⟩).elim⟩

private def part (C : G.Coloring (Fin 2)) (i : Fin 2) : Finset V :=
  univ.filter (fun v => C v = i)

private def width (d n : ℕ) := if d < 7 then 7 else n

-- A side too large for seven labels has at most two vertices across
-- from it. In that case only their two neighbourhoods need injections.
private theorem side [Nonempty V] (size : Fintype.card V ≤ 10)
    (C : G.Coloring (Fin 2)) (i : Fin 2) :
    ∃ f : V → ℕ, (∀ v, C v = i → f v < width G.maxDegree (part C i).card) ∧
      ∀ u v w, G.Adj u v → G.Adj u w → C v = i → C w = i → f v = f w → v = w := by
  classical
  by_cases fits : (part C i).card ≤ width G.maxDegree (part C i).card
  · obtain ⟨f,hf,inj⟩ := number (part C i) (range (width G.maxDegree (part C i).card))
      (by simpa using fits)
    have mem (v) (h : C v = i) : v ∈ part C i := mem_filter.mpr ⟨mem_univ _,h⟩
    exact ⟨f,fun v h => mem_range.mp (hf v (mem v h)),
      fun _ v w _ _ hv hw => inj (mem v hv) (mem w hw)⟩
  have low : G.maxDegree < 7 := by
    by_contra h
    simp [width, h] at fits
  rw [width, if_pos low] at fits ⊢
  let T := univ.filter (fun v => ¬ C v = i)
  have sum : (part C i).card + T.card = Fintype.card V := by
    simpa only [part,T,card_univ] using
      (card_filter_add_card_filter_not (s := univ) (fun v => C v = i))
  obtain ⟨a,b,ab⟩ := cover T (by omega)
  have cap (v : V) : (G.neighborFinset v).card ≤ 7 := by
    rw [card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree _).trans low.le
  obtain ⟨f,hf,ia,ib⟩ := number_two _ _ (cap a) (cap b)
  refine ⟨f,fun v _ => hf v,?_⟩
  intro u v w uv uw hv _ e
  have ut : u ∈ T := mem_filter.mpr ⟨mem_univ _,fun h => C.valid uv (h.trans hv.symm)⟩
  rcases ab u ut with rfl|rfl
  · exact ia ((G.mem_neighborFinset _ _).mpr uv) ((G.mem_neighborFinset _ _).mpr uw) e
  · exact ib ((G.mem_neighborFinset _ _).mpr uv) ((G.mem_neighborFinset _ _).mpr uw) e

private theorem labeling [Nonempty V] (size : Fintype.card V ≤ 10)
    (C : G.Coloring (Fin 2)) :
    ∃ f : V → ℕ, (∀ u v w, G.Adj u v → G.Adj u w → f v = f w → v = w) ∧
      (∀ v, f v < if G.maxDegree < 7 then 7 else 11) ∧
      (7 ≤ G.maxDegree → ∀ u v, G.Adj u v → f u + f v ≤ 8) := by
  classical
  choose g bound inject using fun i => side size C i
  let f := fun v => g (C v) v
  have cap (v : V) : f v < width G.maxDegree (part C (C v)).card :=
    bound (C v) v rfl
  refine ⟨f,?_,?_,?_⟩
  · intro u v w hv hw h
    have h₁ := C.valid hv
    have h₂ := C.valid hw
    have h₃ : C w = C v := by omega
    unfold f at h
    rw [h₃] at h
    exact inject (C v) u v w hv hw rfl h₃ h
  · intro v
    have hv := cap v
    have := card_le_univ (part C (C v))
    unfold width at hv
    split_ifs at * <;> omega
  · intro high u v uv
    have h₁ := cap u
    have h₂ := cap v
    simp only [width,if_neg (not_lt_of_ge high)] at h₁ h₂
    have dis : Disjoint (part C (C u)) (part C (C v)) := by
      apply Finset.disjoint_left.mpr
      intro w h k
      exact C.valid uv ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
    have t := card_le_univ (part C (C u) ∪ part C (C v))
    rw [card_union_of_disjoint dis] at t
    omega
end SmallBipartite

namespace SmallBipartite
variable {V : Type} {G : SimpleGraph V}

private theorem half_length [Fintype V] (size : Fintype.card V ≤ 10)
    (C : G.Coloring (Fin 2)) {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 5 ∧ p.length = 2*m := by
  have upper := Fintype.card_le_of_injective (fun i : Fin p.length => p.getVert i)
    (fun i j h => Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show j.val ≤ p.length - 1 by omega) h))
  rw [Fintype.card_fin] at upper
  have lb := hp.three_le_length
  have same (i : ℕ) (hi : 2*i ≤ p.length) : C (p.getVert (2*i)) = C x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := C.valid (p.adj_getVert_succ (i := 2*i) (by omega))
      have b := C.valid (p.adj_getVert_succ (i := 2*i+1) (by omega))
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      specialize ih (by omega)
      omega
  refine ⟨p.length / 2, by omega, by omega, ?_⟩
  by_contra bad
  have a := C.valid (p.adj_getVert_succ (i := 2*(p.length/2)) (by omega))
  rw [same _ (by omega),show 2*(p.length/2)+1 = p.length by omega,Walk.getVert_length] at a
  exact a rfl

-- In a proper coloring with at most two colors on the cycle, the
-- sequence must alternate between its first two entries.
private theorem alternate {α : Type} [DecidableEq α] (s : Finset α) (small : s.card ≤ 2)
    (d : ℕ → α) (n : ℕ) (hn : 2 ≤ n) (mem : ∀ i < n, d i ∈ s)
    (diff : ∀ i, i+1 < n → d i ≠ d (i+1)) (i : ℕ) (hi : i < n) :
    d i = if i % 2 = 0 then d 0 else d 1 := by
  have pair : {d 0,d 1} = s := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem 0 (by omega),mem 1 (by omega)⟩
    rw [card_pair (diff 0 (by omega))]
    exact small
  induction i with
  | zero => simp
  | succ i ih =>
    have val := mem (i+1) hi
    rw [← pair,mem_insert,mem_singleton] at val
    have ne := diff i hi
    specialize ih (by omega)
    split_ifs at ih ⊢ <;> first | omega | grind

-- With sum labels in the prime field, each pair of steps of an
-- alternating cycle translates the vertex label by the same amount.
private theorem no_alternation {q : ℕ} [Fact q.Prime] (qbig : 5 < q)
    {m : ℕ} (mp : 0 < m) (ms : m ≤ 5) (z : ℕ → ZMod q)
    (close : z (2*m) = z 0)
    (alt : ∀ i < 2*m, z i + z (i+1) =
      if i % 2 = 0 then z 0 + z 1 else z 1 + z 2) :
    z 0 = z 2 := by
  have step (j) (hj : j ≤ m) :
      z (2*j) = z 0 + (j : ZMod q) * (z 2 - z 0) := by
    induction j with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have a := alt (2*i) (by omega)
      have b := alt (2*i+1) (by omega)
      rw [if_pos (by omega)] at a
      rw [if_neg (by omega)] at b
      rw [show 2*(i+1) = 2*i+1+1 by omega,Nat.cast_succ]
      linear_combination b - a + ih
  have vanish : (m : ZMod q) * (z 2 - z 0) = 0 := by
    exact add_left_cancel (a := z 0) ((step m le_rfl).symm.trans (close.trans (add_zero _).symm))
  have mn : (m : ZMod q) ≠ 0 := fun h =>
    not_le_of_gt (by omega : m < q) (Nat.le_of_dvd mp ((ZMod.natCast_eq_zero_iff m q).mp h))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left mn)).symm

variable [Fintype V] [DecidableRel G.Adj]

private theorem paint (size : Fintype.card V ≤ 10) (C : G.Coloring (Fin 2))
    (q : ℕ) [Fact q.Prime] (qbig : 5 < q)
    (f : V → ℕ) (loc : ∀ u v w, G.Adj u v → G.Adj u w → f v = f w → v = w)
    (bound : ∀ v, f v < q)
    (cap : ∀ u v, G.Adj u v → ((f u : ZMod q) + f v).val < G.maxDegree + 2) :
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u,v) ≠ c s(u,w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card := by
  classical
  let z := fun v => (f v : ZMod q)
  let sum : Sym2 V → ZMod q := Sym2.lift ⟨fun u v => z u + z v, fun _ _ => add_comm _ _⟩
  let c : Sym2 V → Fin (G.maxDegree + 2) := fun e =>
    ⟨(sum e).val % (G.maxDegree + 2), Nat.mod_lt _ (by omega)⟩
  have read (u v) (h : G.Adj u v) : (c s(u,v)).val = (z u + z v).val :=
    Nat.mod_eq_of_lt (cap u v h)
  have zi (u v w) (uv : G.Adj u v) (uw : G.Adj u w) (h : z v = z w) : v = w := by
    apply loc u v w uv uw
    have := congrArg ZMod.val h
    simpa only [z,ZMod.val_natCast_of_lt (bound v),ZMod.val_natCast_of_lt (bound w)] using this
  have proper (u v w) (uv : G.Adj u v) (uw : G.Adj u w) (ne : v ≠ w) :
      c s(u,v) ≠ c s(u,w) := by
    intro eq
    have a := congrArg Fin.val eq
    rw [read _ _ uv,read _ _ uw] at a
    exact ne (zi u v w uv uw (add_left_cancel (ZMod.val_injective q a)))
  refine ⟨c,proper,?_⟩
  intro x p hp
  obtain ⟨m,mp,ms,len⟩ := half_length size C p hp
  by_contra! bad
  let d := fun i => c s(p.getVert i,p.getVert (i+1))
  have mem (i) (h : i < p.length) : d i ∈ (p.edges.map c).toFinset := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨_, p.mk_mem_edges_iff_exists.mpr ⟨i,h,rfl⟩, rfl⟩
  have gap (i) (h : i+1 < p.length) : p.getVert i ≠ p.getVert (i+1+1) :=
    hp.getVert_sub_one_ne_getVert_add_one (i := i+1) h.le
  have diff (i) (h : i+1 < p.length) : d i ≠ d (i+1) := by
    unfold d
    rw [Sym2.eq_swap (a := p.getVert i) (b := p.getVert (i+1))]
    exact proper _ _ _ (p.adj_getVert_succ (by omega : i < p.length)).symm
        (p.adj_getVert_succ h) (gap i h)
  have alt := alternate _ (show (p.edges.map c).toFinset.card ≤ 2 by omega)
    d p.length (by omega) mem diff
  have readD (i) (hi : i < p.length) :
      (d i).val = (z (p.getVert i) + z (p.getVert (i+1))).val :=
    read _ _ (p.adj_getVert_succ hi)
  have eq : z (p.getVert 0) = z (p.getVert 2) := by
    apply no_alternation qbig mp ms (fun i => z (p.getVert i))
    · rw [← len,Walk.getVert_length,Walk.getVert_zero]
    intro i hi
    have t := congrArg Fin.val (alt i (by omega))
    rw [readD i (by omega)] at t
    split_ifs at t ⊢
    · rw [readD 0 (by omega)] at t
      exact ZMod.val_injective q t
    · rw [readD 1 (by omega)] at t
      exact ZMod.val_injective q t
  exact gap 0 (by omega) (zi _ _ _ (p.adj_getVert_succ (i := 0) (by omega)).symm
    (p.adj_getVert_succ (i := 1) (by omega)) eq)

end SmallBipartite

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ size _ high nonempty bip _
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C⟩ := bip
  obtain ⟨f,loc,bound,small⟩ := SmallBipartite.labeling size C
  by_cases h : G.maxDegree < 7
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    apply SmallBipartite.paint size C 7 (by decide) f loc (by simpa [h] using bound)
    intro u v _
    exact lt_of_lt_of_le (ZMod.val_lt _) (by omega)
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    apply SmallBipartite.paint size C 11 (by decide) f loc (by simpa [h] using bound)
    intro u v uv
    have t := small (by omega) u v uv
    rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
    omega
