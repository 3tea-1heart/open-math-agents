import OMAStatements.S_arxiv_2004_10840

/-!
# Disjoint compact families and the additivity of the splitting-tree ideal

Credit to the earlier x2 agent of this account for the compact representation,
fusion, parameter construction, delayed coordinate cuts, greedy recursion and
cardinal bounds. See Hein and Spinas, *Antichains of perfect and splitting trees*,
and Laguzzi, Mildenberger and Stuber-Rousselle, arXiv:2004.10840, §3.
The proof uses no absolute amoeba assumption.

We keep the individual bounds in the Baire parameter argument and isolate two
different synchronization problems at the end of the file. Empty cells are
allowed throughout. All rates on contacts are pointwise bounds.
-/

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology

private abbrev X := ℕ → Bool
private abbrev Word := List Bool

private def node (x : X) (n : ℕ) : Word := List.ofFn (fun i : Fin n => x i.val)
private def gate (s : Word) : Set X := {x | node x s.length=s}

private theorem node_len (x : X) (n : ℕ) : (node x n).length=n := List.length_ofFn

private theorem node_get (x : X) {i n : ℕ} (hi : i<n) : (node x n)[i]?=some (x i) := by
  simp [node,hi]

private theorem node_pre (x : X) {n m : ℕ} (h : n ≤ m) : node x n <+: node x m := by
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have hi' : i<n := by simpa [node] using hi
  simp [node,hi'.trans_le h]

private theorem gate_iff {s : Word} {x : X} :
    x ∈ gate s ↔ ∀ i (h : i<s.length), x i=s[i] := by
  constructor
  · intro h i hi
    have he := congrArg (fun z : Word => z[i]?) h
    simpa only [node_get x hi,List.getElem?_eq_getElem hi,Option.some.injEq] using he
  · intro h
    apply List.ext_getElem
    · exact node_len ..
    · intro i _ hi; simpa [node] using h i hi

private theorem node_gate (x : X) (n : ℕ) : x ∈ gate (node x n) := by simp [gate,node]
private theorem gate_anti {s t : Word} (h : s <+: t) : gate t ⊆ gate s := by
  intro x hx
  apply gate_iff.mpr
  intro i hi
  have ht := hi.trans_le h.length_le
  exact (gate_iff.mp hx i ht).trans (Option.some.inj ((List.getElem?_eq_getElem ht).symm.trans (List.prefix_iff_getElem?.mp h i hi)))

private theorem gate_closed (s : Word) : IsClosed (gate s) := by
  have he : gate s = ⋂ i : Fin s.length, {x : X | x i.val=s[i.val]} := by
    ext x; simp only [gate_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const

private def level (T : Set Word) (n : ℕ) := {x : X | node x n ∈ T}

private theorem level_closed (T : Set Word) (n : ℕ) : IsClosed (level T n) := by
  let f := fun (x : X) (i : Fin n) => x i.val
  have hc : Continuous f := continuous_pi fun i => continuous_apply i.val
  exact (isClosed_discrete {b : Fin n → Bool | List.ofFn b ∈ T}).preimage hc

private theorem branch_closed (T : Set Word) : IsClosed (branches T) := by
  have he : branches T=⋂ n, level T n := by ext x; simp [branches,level,node]
  rw [he]; exact isClosed_iInter (level_closed T)

private def pad (s : Word) : X := fun i => s[i]?.getD false

private theorem pad_gate (s : Word) : pad s ∈ gate s := by
  apply gate_iff.mpr; intro i hi; simp [pad,List.getElem?_eq_getElem hi]

private theorem branch_through {T : Set Word} (hT : IsSplittingTree T) {s : Word} (hs : s ∈ T) :
    (branches T ∩ gate s).Nonempty := by
  let P := fun n => level T n ∩ gate s
  have hd n : P (n+1) ⊆ P n := fun x hx => ⟨hT.2.1 _ _ hx.1 (node_pre x (Nat.le_succ n)),hx.2⟩
  have hc n : IsClosed (P n) := (level_closed T n).inter (gate_closed s)
  obtain ⟨k,hk⟩ := hT.2.2 s hs
  have hn (n : ℕ) : (P n).Nonempty := by
    obtain ⟨t,ht,hp,hj⟩ := hk (max k n) (le_max_left ..) false
    obtain ⟨hl,-⟩ := List.getElem?_eq_some_iff.mp hj
    have hnt : n ≤ t.length := (le_max_right k n).trans hl.le
    have hu : node (pad t) n <+: t := by
      have H := node_pre (pad t) hnt
      rwa [show node (pad t) t.length=t from pad_gate t] at H
    exact ⟨pad t,hT.2.1 _ _ ht hu,gate_anti hp (pad_gate t)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed P hd hn (hc 0).isCompact hc
  exact ⟨x,fun n => (mem_iInter.mp hx n).1,(mem_iInter.mp hx 0).2⟩

private def covers (K : Set X) (s : Word) (k : ℕ) : Prop :=
  ∀ n ≥ k, ∀ b : Bool, ∃ x ∈ K ∩ gate s, x n=b

private structure Cond where
  K : Set X
  closed : IsClosed K
  nonempty : K.Nonempty
  rich : ∀ s, (K ∩ gate s).Nonempty → ∃ k, covers K s k

private def toCond (T : Set Word) (hT : IsSplittingTree T) : Cond where
  K := branches T
  closed := branch_closed T
  nonempty := by obtain ⟨s,hs⟩ := hT.1; exact (branch_through hT hs).mono inter_subset_left
  rich := by
    rintro s ⟨x,hx,hxs⟩
    have hs : s ∈ T := (show node x s.length=s from hxs) ▸ hx _
    obtain ⟨k,hk⟩ := hT.2.2 s hs
    refine ⟨k,?_⟩
    intro n hn b
    obtain ⟨t,ht,hp,hv⟩ := hk n hn b
    obtain ⟨y,hy,hyt⟩ := branch_through hT ht
    obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp hv
    exact ⟨y,⟨hy,gate_anti hp hyt⟩,(gate_iff.mp hyt n hl).trans he⟩

private def Cond.tree (P : Cond) : Set Word := {s | (P.K ∩ gate s).Nonempty}

private theorem Cond.tree_split (P : Cond) : IsSplittingTree P.tree := by
  obtain ⟨x,hx⟩ := P.nonempty
  refine ⟨⟨node x 0,x,hx,node_gate ..⟩,?_,?_⟩
  · rintro s t ⟨y,hy,ht⟩ hp; exact ⟨y,hy,gate_anti hp ht⟩
  · intro s hs
    obtain ⟨k,hk⟩ := P.rich s hs
    refine ⟨max k s.length,?_⟩
    intro n hn b
    obtain ⟨y,⟨hy,hys⟩,he⟩ := hk n ((le_max_left ..).trans hn) b
    refine ⟨node y (n+1),⟨y,hy,node_gate ..⟩,?_,(node_get y (Nat.lt_succ_self n)).trans (congrArg some he)⟩
    have hp := node_pre y (show s.length ≤ n+1 by omega)
    exact (show node y s.length=s from hys) ▸ hp

private theorem Cond.paths (P : Cond) : branches P.tree=P.K := by
  ext x
  constructor
  · intro hx
    by_contra h
    obtain ⟨V,⟨z,n,rfl⟩,hv,hs⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open h P.closed.isOpen_compl
    obtain ⟨y,hy,hg⟩ := hx n
    exact hs (show y ∈ PiNat.cylinder z n from fun i hi => by
      have he := gate_iff.mp hg i (by simpa [node] using hi)
      exact (by simpa [node] using he : y i=x i).trans (hv i hi)) hy
  · intro hx n; exact ⟨x,hx,node_gate ..⟩

private theorem tree_toCond_subset {T : Set Word} (h : IsSplittingTree T) : (toCond T h).tree ⊆ T := by
  rintro s ⟨x,hx,hxs⟩
  exact (show node x s.length=s from hxs) ▸ hx _

end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology
noncomputable section

/-! ### Fusion with finitely many coverage requirements -/

private theorem covers_mono {P Q : Set X} {s k} (h : P ⊆ Q) (c : covers P s k) : covers Q s k :=
  fun n hn b => by obtain ⟨x,⟨hx,hs⟩,hv⟩ := c n hn b; exact ⟨x,⟨h hx,hs⟩,hv⟩

private theorem gate_common {x : X} {s : Word} (h : x ∈ gate s) {k : ℕ} (hk : s.length ≤ k) :
    gate (node x k) ⊆ gate s := by
  exact gate_anti ((show node x s.length = s from h) ▸ node_pre x hk)

private def Cond.restrict (P : Cond) (s : Word) (hs : (P.K ∩ gate s).Nonempty) : Cond where
  K := P.K ∩ gate s
  nonempty := hs
  closed := P.closed.inter (gate_closed s)
  rich := by
    rintro t ⟨x,⟨hx,hxs⟩,hxt⟩
    let L := max s.length t.length
    obtain ⟨k,hk⟩ := P.rich (node x L) ⟨x,hx,node_gate ..⟩
    refine ⟨k,fun n hn b => ?_⟩
    obtain ⟨y,⟨hy,hyl⟩,hvb⟩ := hk n hn b
    exact ⟨y,⟨⟨hy,gate_common hxs (le_max_left ..) hyl⟩,gate_common hxt (le_max_right ..) hyl⟩,hvb⟩

private def Cond.join {ι : Type} [Finite ι] [Nonempty ι] (P : ι → Cond) : Cond where
  K := ⋃ i, (P i).K
  closed := isClosed_iUnion_of_finite fun i => (P i).closed
  nonempty := (P (Classical.arbitrary ι)).nonempty.mono (subset_iUnion _ _)
  rich := by
    rintro s ⟨x,hx,hxs⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := (P i).rich s ⟨x,hi,hxs⟩
    exact ⟨k,covers_mono (subset_iUnion _ _) hk⟩

private def Cond.Avoids (P : Cond) (A : Set X) := Disjoint P.K A

private def Avoidable (A : Set X) : Prop := ∀ P : Cond, ∃ Q : Cond, Q.K ⊆ P.K ∧ Q.Avoids A

private theorem avoidable_iff (A : Set X) : Avoidable A ↔ IsSPNowhereDense A := by
  constructor
  · intro h T hT
    obtain ⟨Q,hQ,ha⟩ := h (toCond T hT)
    refine ⟨Q.tree,Q.tree_split,?_,Q.paths ▸ ha⟩
    rintro s ⟨x,hx,hs⟩
    exact tree_toCond_subset hT ⟨x,hQ hx,hs⟩
  · intro h P
    obtain ⟨T,hT,ht,ha⟩ := h _ P.tree_split
    refine ⟨toCond T hT,?_,ha⟩
    intro x hx
    rw [← P.paths]
    exact fun n => ht (hx n)

private theorem restrict_bit (P : Cond) {s : Word} {n : ℕ} {b : Bool}
    (h : ∃ x ∈ P.K ∩ gate s, x n=b) :
    ∃ Q : Cond, Q.K ⊆ P.K ∩ gate s ∧ ∀ y ∈ Q.K, y n=b := by
  obtain ⟨x,⟨hx,hxs⟩,he⟩ := h
  let L := max s.length (n+1)
  refine ⟨P.restrict (node x L) ⟨x,hx,node_gate ..⟩,fun y hy => ⟨hy.1,gate_common hxs (le_max_left ..) hy.2⟩,?_⟩
  intro y hy
  have hv := gate_iff.mp hy.2 n (show n < (node x L).length by rw [node_len]; dsimp [L]; omega)
  exact (by simpa [node] using hv : y n=x n).trans he

private def DenseAvoid (P : Cond) (A : Set X) : Prop :=
  ∀ s : Word, (P.K ∩ gate s).Nonempty → ∃ Q : Cond, Q.K ⊆ P.K ∩ gate s ∧ Q.Avoids A

private theorem local_avoid {A : Set X} (h : Avoidable A) (P : Cond) : DenseAvoid P A :=
  fun s hs => h (P.restrict s hs)

private theorem refine_mark (P : Cond) {A : Set X} (ha : DenseAvoid P A) {s : Word} {k : ℕ}
    (hc : covers P.K s k) : ∃ Q : Cond, Q.K ⊆ P.K ∧ Q.Avoids A ∧ covers Q.K s k := by
  classical
  obtain ⟨a,has,-⟩ := hc k le_rfl false
  obtain ⟨R,hr,hrA⟩ := ha s ⟨a,has⟩
  obtain ⟨x,hx⟩ := R.nonempty
  obtain ⟨l,hl⟩ := R.rich s ⟨x,hx,(hr hx).2⟩
  have aux (n : Fin l) (b : Bool) : ∃ S : Cond, S.K ⊆ P.K ∧ S.Avoids A ∧
      (k ≤ n.val → ∃ y ∈ S.K ∩ gate s, y n.val=b) := by
    by_cases hn : k ≤ n.val
    · obtain ⟨w,⟨hw,hws⟩,hwb⟩ := hc n.val hn b
      let L := max s.length (n.val+1)
      obtain ⟨S,hs,hsA⟩ := ha (node w L) ⟨w,hw,node_gate ..⟩
      obtain ⟨y,hy⟩ := S.nonempty
      have hf := gate_iff.mp (hs hy).2 n.val (show n.val<(node w L).length by rw [node_len]; dsimp [L]; omega)
      exact ⟨S,hs.trans inter_subset_left,hsA,fun _ => ⟨y,⟨hy,gate_common hws (le_max_left ..) (hs hy).2⟩,
        (by simpa [node] using hf : y n.val=w n.val).trans hwb⟩⟩
    · exact ⟨R,hr.trans inter_subset_left,hrA,fun h => (hn h).elim⟩
  choose S hS hSA hSb using aux
  let D : Option (Fin l × Bool) → Cond := fun i => i.elim R fun k => S k.1 k.2
  have hs (i) : (D i).K ⊆ P.K ∧ (D i).Avoids A := by
    cases i with
    | none => exact ⟨hr.trans inter_subset_left,hrA⟩
    | some i => exact ⟨hS i.1 i.2,hSA i.1 i.2⟩
  refine ⟨Cond.join D, iUnion_subset fun i => (hs i).1,Set.disjoint_iUnion_left.mpr fun i => (hs i).2,?_⟩
  intro n hn b
  by_cases hn' : l ≤ n
  · exact covers_mono (subset_iUnion (fun i => (D i).K) none) hl n hn' b
  · let u : Fin l := ⟨n,lt_of_not_ge hn'⟩
    obtain ⟨y,⟨hy,hys⟩,he⟩ := hSb u b hn
    exact ⟨y,⟨mem_iUnion.mpr ⟨some (u,b),hy⟩,hys⟩,he⟩

private def Valid (P : Cond) (m : Finset (Word × ℕ)) := ∀ w ∈ m, covers P.K w.1 w.2

private theorem refine_many (P : Cond) {A : Set X} (ha : DenseAvoid P A) (m : Finset (Word × ℕ)) (hm : Valid P m) :
    ∃ Q : Cond, Q.K ⊆ P.K ∧ Q.Avoids A ∧ Valid Q m := by
  classical
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨D,hD0,hDA⟩ := ha [] ⟨x,hx,rfl⟩
  have hD := hD0.trans inter_subset_left
  have one (w : m) := refine_mark P ha (hm w.val w.property)
  choose S hS hSA hSc using one
  let C : Option m → Cond := fun i => i.elim D S
  have h (i) : (C i).K ⊆ P.K ∧ (C i).Avoids A := by cases i <;> first | exact ⟨hD,hDA⟩ | exact ⟨hS _,hSA _⟩
  refine ⟨Cond.join C,iUnion_subset fun i => (h i).1,Set.disjoint_iUnion_left.mpr fun i => (h i).2,?_⟩
  intro w hw
  exact covers_mono (subset_iUnion (fun i => (C i).K) (some ⟨w,hw⟩)) (hSc ⟨w,hw⟩)

open scoped Classical in
private def Cond.transcript (P : Cond) (s : Word) : ℕ := if h : (P.K ∩ gate s).Nonempty then Nat.find (P.rich s h) else 0

private theorem Cond.transcript_ok (P : Cond) {s : Word} (hs : (P.K ∩ gate s).Nonempty) : covers P.K s (P.transcript s) := by
  classical
  simp only [transcript,dif_pos hs]
  exact Nat.find_spec (P.rich s hs)

private def Cond.mark (P : Cond) (n : ℕ) : Finset (Word × ℕ) := by
  classical
  let f := fun b : Fin n → Bool => List.ofFn b
  let W := (Finset.univ.image f).filter fun s => (P.K ∩ gate s).Nonempty
  exact W.image (fun s => (s,P.transcript s))

private theorem Cond.mark_valid (P : Cond) (n : ℕ) : Valid P (P.mark n) := by
  classical
  intro w hw
  simp only [mark,Finset.mem_image,Finset.mem_filter] at hw
  obtain ⟨s,⟨-,hs⟩,rfl⟩ := hw
  exact P.transcript_ok hs

private theorem Cond.mark_mem (P : Cond) {s : Word} (hs : (P.K ∩ gate s).Nonempty) :
    (s,P.transcript s) ∈ P.mark s.length := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(fun i : Fin s.length => s[i.val]),Finset.mem_univ _,?_⟩,hs⟩,rfl⟩
  exact List.ofFn_getElem

private structure Stage where
  P : Cond
  marks : Finset (Word × ℕ)
  valid : Valid P marks

private theorem Stage.extend (Z : Stage) (n : ℕ) {A : Set X} (ha : Avoidable A) :
    ∃ W : Stage, W.P.K ⊆ Z.P.K ∧ W.P.Avoids A ∧ Z.marks ∪ Z.P.mark n ⊆ W.marks := by
  classical
  let m := Z.marks ∪ Z.P.mark n
  have hm : Valid Z.P m := by
    intro w hw
    rcases Finset.mem_union.mp hw with h|h
    · exact Z.valid w h
    · exact Z.P.mark_valid n w h
  obtain ⟨Q,hQ,hA,hmQ⟩ := refine_many Z.P (local_avoid ha _) m hm
  exact ⟨⟨Q,m,hmQ⟩,hQ,hA,Finset.Subset.rfl⟩

private def fusion (P : Cond) (A : ℕ → Set X) (ha : ∀ i, Avoidable (A i)) : ℕ → Stage
  | 0 => ⟨P,∅,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | i+1 => Classical.choose ((fusion P A ha i).extend i (ha i))

private def limitSet (Z : ℕ → Stage) := ⋂ i, (Z i).P.K

private theorem limit_condition (Z : ℕ → Stage) (hdec : ∀ i, (Z (i+1)).P.K ⊆ (Z i).P.K)
    (hmark : ∀ i, (Z i).marks ∪ (Z i).P.mark i ⊆ (Z (i+1)).marks) :
    ∃ Q : Cond, Q.K=limitSet Z := by
  classical
  have dec : Antitone (fun i => (Z i).P.K) := antitone_nat_of_succ_le fun i => hdec i
  have inc : Monotone (fun i => (Z i).marks) := monotone_nat_of_le_succ fun i => (Finset.subset_union_left).trans (hmark i)
  let K := ⋂ i, (Z i).P.K
  have hsub i : K ⊆ (Z i).P.K := iInter_subset _ i
  have hclosed : IsClosed K := isClosed_iInter fun i => (Z i).P.closed
  have hne : K.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun i => hdec i) (fun i => (Z i).P.nonempty) (Z 0).P.closed.isCompact (fun i => (Z i).P.closed)
  refine ⟨⟨K,hclosed,hne,?_⟩,rfl⟩
  rintro s ⟨x,hx,hs⟩
  let l := s.length
  let k := (Z l).P.transcript s
  have hm := (Z l).P.mark_mem (s := s) ⟨x,hsub l hx,hs⟩
  have hm' : (s,k) ∈ (Z (l+1)).marks := (hmark l) (Finset.mem_union_right _ hm)
  refine ⟨k,?_⟩
  intro n hn b
  let D := fun i => ((Z i).P.K ∩ gate s) ∩ {y : X | y n=b}
  have hc i : IsClosed (D i) := ((Z i).P.closed.inter (gate_closed s)).inter (isClosed_eq (continuous_apply n) continuous_const)
  have hd {i j : ℕ} (h : i≤j) : D j ⊆ D i := fun y hy => ⟨⟨dec h hy.1.1,hy.1.2⟩,hy.2⟩
  have hD (i : ℕ) : (D i).Nonempty := by
    let j := max i (l+1)
    obtain ⟨y,hy,he⟩ := (Z j).valid (s,k) (inc (le_max_right ..) hm') n hn b
    exact ⟨y,hd (le_max_left i (l+1)) ⟨hy,he⟩⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun i => hd (Nat.le_succ i)) hD (hc 0).isCompact hc
  have hh := mem_iInter.mp hy
  exact ⟨y,⟨mem_iInter.mpr fun i => (hh i).1.1,(hh 0).1.2⟩,(hh 0).2⟩

private theorem fuse {P : Cond} {A : ℕ → Set X} (ha : ∀ i, Avoidable (A i)) :
    ∃ Q : Cond, Q.K ⊆ P.K ∧ Q.Avoids (⋃ i, A i) := by
  classical
  let Z := fusion P A ha
  have step i : (Z (i+1)).P.K ⊆ (Z i).P.K ∧ (Z (i+1)).P.Avoids (A i) ∧
      (Z i).marks ∪ (Z i).P.mark i ⊆ (Z (i+1)).marks := Classical.choose_spec ((Z i).extend i (ha i))
  obtain ⟨Q,hQ⟩ := limit_condition Z (fun i => (step i).1) (fun i => (step i).2.2)
  have hsub i : Q.K ⊆ (Z i).P.K := hQ ▸ iInter_subset _ i
  exact ⟨Q,hsub 0,Set.disjoint_iUnion_right.mpr fun i => (step i).2.1.mono_left (hsub (i+1))⟩

private theorem meager_iff (A : Set X) : IsSPMeager A ↔ Avoidable A := by
  constructor
  · rintro ⟨B,hB,hA⟩ P
    obtain ⟨Q,hQ,h⟩ := fuse (P := P) fun i => (avoidable_iff _).2 (hB i)
    exact ⟨Q,hQ,h.mono_right hA⟩
  · intro h
    exact ⟨fun _ => A,fun _ => (avoidable_iff _).1 h,subset_iUnion (fun _ : ℕ => A) 0⟩

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology
noncomputable section

private theorem point_avoidable (x : X) : Avoidable {x} := by
  intro P
  obtain ⟨u,hu⟩ := P.nonempty
  have hg : u ∈ gate [] := rfl
  obtain ⟨k,hk⟩ := P.rich [] ⟨u,hu,hg⟩
  obtain ⟨Q,hQ,hb⟩ := restrict_bit P (hk k le_rfl (!(x k)))
  refine ⟨Q,hQ.trans inter_subset_left,Set.disjoint_singleton_right.mpr ?_⟩
  intro hx
  have h := hb x hx
  cases ha : x k <;> simp [ha] at h

private theorem avoid_range {ι : Type} [Countable ι] (f : ι → X) : Avoidable (Set.range f) := by
  classical
  rcases isEmpty_or_nonempty ι with h|h
  · intro P; exact ⟨P,Subset.rfl,Set.disjoint_left.mpr fun _ _ ⟨i,_⟩ => h.false i⟩
  · obtain ⟨v,hv⟩ := exists_surjective_nat ι
    have eqn : (Set.range f) = ⋃ n : ℕ, {f (v n)} := by
      ext x; simp only [mem_range,mem_iUnion,mem_singleton_iff]
      constructor
      · rintro ⟨i,rfl⟩; obtain ⟨n,rfl⟩ := hv i; exact ⟨n,rfl⟩
      · rintro ⟨n,rfl⟩; exact ⟨_,rfl⟩
    intro P; rw [eqn]; exact fuse fun i => point_avoidable (f (v i))

private theorem countable_avoidable {A : Set X} (hc : A.Countable) : Avoidable A := by
  let : Countable A := hc.to_subtype
  simpa only [Subtype.range_coe] using avoid_range (Subtype.val : A → X)

private def Cond.pick (P : Cond) (s : Word) : X := by
  classical
  exact if h : (P.K ∩ gate s).Nonempty then h.choose else P.nonempty.choose

private theorem Cond.pick_mem (P : Cond) {s : Word} (h : (P.K ∩ gate s).Nonempty) :
    P.pick s ∈ P.K ∩ gate s := by
  classical
  simpa [Cond.pick,h] using h.choose_spec

private theorem Cond.gate_basis (P : Cond) {x : X} (hx : x ∉ P.K) :
    ∃ l : ℕ, Disjoint (gate (node x l)) P.K := by
  obtain ⟨V,⟨z,l,rfl⟩,hv,hs⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx P.closed.isOpen_compl
  refine ⟨l,Set.disjoint_left.mpr fun y hy => hs ?_⟩
  intro i hi
  have e := gate_iff.mp hy i (by simpa [node] using hi)
  exact (by simpa [node] using e : y i=x i).trans (hv i hi)

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### Continuum many disjoint refinements -/

private theorem skip_first (P R : Cond) (h : R.Avoids (Set.range P.pick)) : DenseAvoid P R.K := by
  intro s hs
  let x := P.pick s
  have hx : x ∈ P.K ∩ gate s := P.pick_mem hs
  have ho : x ∉ R.K := fun hr => Set.disjoint_left.mp h hr ⟨s,rfl⟩
  obtain ⟨n,hn⟩ := R.gate_basis ho
  let L := max s.length n
  refine ⟨P.restrict (node x L) ⟨x,hx.1,node_gate ..⟩,fun y hy => ⟨hy.1,gate_common hx.2 (le_max_left ..) hy.2⟩,?_⟩
  exact hn.mono_left (inter_subset_right.trans (gate_anti (node_pre x (le_max_right ..))))

private theorem Stage.fork (Z : Stage) (n : ℕ) :
    ∃ W : Bool → Stage, (∀ b, (W b).P.K ⊆ Z.P.K ∧ Z.marks ∪ Z.P.mark n ⊆ (W b).marks) ∧
      Disjoint (W false).P.K (W true).P.K := by
  classical
  let m := Z.marks ∪ Z.P.mark n
  have hm : Valid Z.P m := by
    intro w hw; rcases Finset.mem_union.mp hw with h|h
    · exact Z.valid w h
    · exact Z.P.mark_valid n w h
  obtain ⟨R,hr,ha,hmr⟩ := refine_many Z.P (local_avoid (avoid_range Z.P.pick) _) m hm
  obtain ⟨S,hs,hd,hms⟩ := refine_many Z.P (skip_first Z.P R ha) m hm
  let W : Bool → Stage := fun b => if b then ⟨S,m,hms⟩ else ⟨R,m,hmr⟩
  exact ⟨W,fun b => by cases b <;> first | exact ⟨hr,Finset.Subset.rfl⟩ | exact ⟨hs,Finset.Subset.rfl⟩,hd.symm⟩

private def child (Y : Stage) (i : ℕ) := (Y.fork i).choose
private def path (P : Cond) (x : X) : ℕ → Stage
  | 0 => ⟨P,∅,fun _ hw => (Finset.notMem_empty _ hw).elim⟩
  | i+1 => child (path P x i) i (x i)

private theorem path_same (P : Cond) (x y : X) {n : ℕ} (h : ∀ i<n, x i=y i) : path P x n=path P y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))),h n (Nat.lt_succ_self n)]

private theorem split_continuum (P : Cond) : ∃ R : X → Cond, (∀ x, (R x).K ⊆ P.K) ∧
    Pairwise fun x y => Disjoint (R x).K (R y).K := by
  have h (x : X) (i : ℕ) := ((path P x i).fork i).choose_spec.1 (x i)
  choose R hR using fun x : X => limit_condition (path P x) (fun i => (h x i).1) (fun i => (h x i).2)
  have sub (x : X) (i : ℕ) : (R x).K ⊆ (path P x i).P.K := hR x ▸ iInter_subset _ i
  refine ⟨R,fun x => sub x 0,?_⟩
  intro x y hh
  let d := PiNat.firstDiff x y
  have eqn := path_same P x y (n := d) (fun i hi => PiNat.apply_eq_of_lt_firstDiff hi)
  have ne : x d ≠ y d := PiNat.apply_firstDiff_ne hh
  have hd := ((path P y d).fork d).choose_spec.2
  refine Disjoint.mono (sub x (d+1)) (sub y (d+1)) ?_
  simp only [path,eqn]
  cases hx : x d <;> cases hy : y d <;> first | exact hd | exact hd.symm | exact (ne (hx.trans hy.symm)).elim

private theorem small_avoidable {A : Set X} (h : Cardinal.mk A < Cardinal.mk X) : Avoidable A := by
  classical
  intro P
  obtain ⟨R,hR,hd⟩ := split_continuum P
  by_contra! bad
  have hx (x : X) : ((R x).K ∩ A).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp (bad (R x) (hR x))
  choose f hf using hx
  let g : X → A := fun x => ⟨f x,(hf x).2⟩
  have hg : Function.Injective g := by
    intro x y he
    by_contra hne
    have eqn : f x=f y := congrArg Subtype.val he
    exact Set.disjoint_left.mp (hd hne) (hf x).1 (eqn ▸ (hf y).1)
  exact h.not_ge (Cardinal.mk_le_of_injective hg)

private def full : Cond where
  K := Set.univ
  closed := isClosed_univ
  nonempty := univ_nonempty
  rich := by
    rintro s ⟨x,-,hx⟩
    refine ⟨s.length,fun n hn b => ⟨Function.update x n b,⟨trivial,gate_iff.mpr ?_⟩,Function.update_self ..⟩⟩
    intro i hi
    simpa [Function.update_of_ne (hi.trans_le hn).ne] using gate_iff.mp hx i hi

private theorem univ_positive : ¬ IsSPMeager (Set.univ : Set X) := by
  intro h
  obtain ⟨Q,-,hh⟩ := (meager_iff _).mp h full
  obtain ⟨x,hx⟩ := Q.nonempty
  exact Set.disjoint_left.mp hh hx trivial

private theorem small_cover {ι : Type} (A : ι → Set X) (hA : ∀ i, Cardinal.mk (A i)<Cardinal.mk X)
    (h : (⋃ i, A i)=Set.univ) : (∀ i, IsSPMeager (A i)) ∧ ¬ IsSPMeager (⋃ i, A i) :=
  ⟨fun i => (meager_iff _).2 (small_avoidable (hA i)),h ▸ univ_positive⟩

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Filter Set OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### The dominating bound -/

private def stepSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (stepSeq f n+1) (f (stepSeq f n))

private theorem step_grows (f : ℕ → ℕ) (n : ℕ) : n ≤ stepSeq f n := by
  induction n with
  | zero => simp [stepSeq]
  | succ n ih => exact (Nat.succ_le_succ ih).trans (le_max_left ..)

private def zerosAfter (f : ℕ → ℕ) (m : ℕ) := {x : X | ∀ i ≥ m, x (stepSeq f i)=false}
private def zerosOften (f : ℕ → ℕ) := ⋃ m, zerosAfter f m

private theorem zero_omission (f : ℕ → ℕ) (m : ℕ) : Avoidable (zerosAfter f m) := by
  intro P
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨k,hk⟩ := P.rich [] ⟨x,hx,rfl⟩
  let i := max k m
  obtain ⟨Q,hQ,hb⟩ := restrict_bit P (hk (stepSeq f i) ((le_max_left ..).trans (step_grows ..)) true)
  refine ⟨Q,hQ.trans inter_subset_left,Set.disjoint_left.mpr fun y hy hz => ?_⟩
  have h := hz i (le_max_right ..)
  exact Bool.noConfusion ((hb y hy).symm.trans h)

private theorem zeros_meager (f : ℕ → ℕ) : IsSPMeager (zerosOften f) :=
  ⟨zerosAfter f,fun n => (avoidable_iff _).1 (zero_omission f n),Subset.rfl⟩

private def Cond.bound (P : Cond) (n : ℕ) := Finset.univ.sup fun v : Fin (n+1) → Bool => P.transcript (List.ofFn v)

private theorem Cond.bounded_rich (P : Cond) (x : X) (hx : x ∈ P.K) (n : ℕ) :
    covers P.K (node x (n+1)) (P.bound n) := by
  have hs := P.transcript_ok (s := node x (n+1)) ⟨x,hx,node_gate ..⟩
  have h : P.transcript (node x (n+1)) ≤ P.bound n := Finset.le_sup
    (f := fun v : Fin (n+1) → Bool => P.transcript (List.ofFn v)) (Finset.mem_univ (fun i : Fin (n+1) => x i.val))
  exact fun k hk => hs k (h.trans hk)

private theorem dominating_hit (P : Cond) (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, P.bound n ≤ f n) :
    (P.K ∩ zerosOften f).Nonempty := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  obtain ⟨u,hu⟩ := P.nonempty
  obtain ⟨r,hr⟩ := P.rich [] ⟨u,hu,rfl⟩
  let m := max r a
  let D := fun z : ℕ => P.K ∩ {x : X | ∀ i, m ≤ i → i ≤ m+z → x (stepSeq f i)=false}
  have hd z : D (z+1) ⊆ D z := fun x h => ⟨h.1,fun i hi hp => h.2 i hi (by omega)⟩
  have hc z : IsClosed (D z) := by
    refine P.closed.inter ?_
    have eqn : {x : X | ∀ i, m ≤ i → i ≤ m+z → x (stepSeq f i)=false} =
        ⋂ i : Set.Icc m (m+z), {x : X | x (stepSeq f i.val)=false} := by
      ext x; simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun h i => h i i.2.1 i.2.2,fun h i hi hj => h ⟨i,hi,hj⟩⟩
    rw [eqn]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const
  have sm : Monotone (stepSeq f) := monotone_nat_of_le_succ fun n => by change _ ≤ max _ _; omega
  have hn (z : ℕ) : (D z).Nonempty := by
    induction z with
    | zero =>
      obtain ⟨x,⟨hx,-⟩,he⟩ := hr (stepSeq f m) ((le_max_left ..).trans (step_grows ..)) false
      refine ⟨x,hx,fun i hi hj => ?_⟩
      have hh : i=m := by omega
      exact hh ▸ he
    | succ z ih =>
      obtain ⟨x,hx,hprev⟩ := ih
      let j := m+z
      let n := stepSeq f j
      have han : a ≤ n := (le_max_right r a).trans ((Nat.le_add_right m z).trans (step_grows ..))
      have hNk : P.bound n ≤ stepSeq f (j+1) := (ha n han).trans (le_max_right ..)
      obtain ⟨y,⟨hy,hyg⟩,he⟩ := P.bounded_rich x hx n (stepSeq f (j+1)) hNk false
      refine ⟨y,hy,fun i hi hp => ?_⟩
      by_cases heq : i=j+1
      · simpa [heq] using he
      · have hi' : i ≤ j := by dsimp [j] at *; omega
        have hl : stepSeq f i<(node x (n+1)).length := by rw [node_len]; exact Nat.lt_succ_of_le (sm hi')
        have e := gate_iff.mp hyg (stepSeq f i) hl
        have hv : (node x (n+1))[stepSeq f i]=x (stepSeq f i) :=
          Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (node_get x (Nat.lt_succ_of_le (sm hi'))))
        exact (e.trans hv).trans (hprev i hi hi')
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hd hn (hc 0).isCompact hc
  have hh := mem_iInter.mp hx
  exact ⟨x,(hh 0).1,mem_iUnion.mpr ⟨m,fun i hi => (hh i).2 i hi (by omega)⟩⟩

private theorem dominating_suffices (U : Set (ℕ → ℕ)) (D : U → ℕ → ℕ)
    (hu : ∀ h : ℕ → ℕ, ∃ f, ∀ᶠ n in atTop, h n ≤ D f n) :
    ∃ A : U → Set X, (∀ i, IsSPMeager (A i)) ∧ ¬ IsSPMeager (⋃ i, A i) := by
  refine ⟨fun f => zerosOften (D f),fun f => zeros_meager _,?_⟩
  intro h
  obtain ⟨Q,-,hd⟩ := (meager_iff _).mp h full
  obtain ⟨f,hdom⟩ := hu Q.bound
  obtain ⟨x,hx,hz⟩ := dominating_hit Q (D f) hdom
  exact Set.disjoint_left.mp hd hx (mem_iUnion.mpr ⟨f,hz⟩)

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### Compact witnesses inside a dense sample -/

private def DenseOn (K D : Set X) : Prop :=
  ∀ s, (K ∩ gate s).Nonempty → ((K ∩ D) ∩ gate s).Nonempty

private theorem agree_node {x y : X} {m : ℕ} (hy : y ∈ gate (node x m)) {i : ℕ} (hi : i < m) :
    y i=x i := by
  have hl : i<(node x m).length := (node_len x m).symm ▸ hi
  exact (gate_iff.mp hy i hl).trans (Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (node_get x hi)))

private theorem dense_preserves {K D : Set X} (hd : DenseOn K D) {s k} (hc : covers K s k) :
    covers (K ∩ D) s k := by
  intro n hn b
  obtain ⟨x,⟨hx,hs⟩,he⟩ := hc n hn b
  let l := max s.length (n+1)
  obtain ⟨y,hy,hyz⟩ := hd (node x l) ⟨x,hx,node_gate ..⟩
  exact ⟨y,⟨hy,gate_common hs (le_max_left ..) hyz⟩,(agree_node hyz (Nat.lt_of_succ_le (le_max_right ..))).trans he⟩

private theorem skeleton_mark (P : Cond) {D : Set X} (hd : DenseOn P.K D) {s k} (hc : covers P.K s k) :
    ∃ C : Set X, C ⊆ P.K ∩ D ∧ C.Nonempty ∧ IsCompact C ∧ C.Countable ∧ covers C s k := by
  classical
  obtain ⟨_,hx,-⟩ := hc k le_rfl false
  obtain ⟨d,hdm,hds⟩ := hd s ⟨_,hx⟩
  let w := fun j : ℕ => node d (max s.length j)
  let L := fun j : ℕ => P.transcript (w j)
  have rich j : covers (P.K ∩ D) (w j) (L j) :=
    dense_preserves hd (P.transcript_ok ⟨d,hdm.1,node_gate ..⟩)
  have chooseOne (b : Bool) (n : ℕ) : ∃ x ∈ P.K ∩ D, x ∈ gate s ∧ (k ≤ n → x n=b) ∧
      ∀ j ≤ n, L j ≤ n → x ∈ gate (node d j) := by
    by_cases hkn : k ≤ n
    · by_cases h : ∃ j ≤ n, L j ≤ n
      · obtain ⟨j,hj,hl⟩ := h
        let m := Nat.findGreatest (fun j => L j ≤ n) n
        obtain ⟨x,⟨hx,hxs⟩,he⟩ := rich m n (Nat.findGreatest_spec (P := fun t => L t ≤ n) hj hl) b
        refine ⟨x,hx,gate_common hds (le_max_left ..) hxs,fun _ => he,fun i hi hiL => ?_⟩
        exact gate_anti (node_pre d ((Nat.le_findGreatest (P := fun t => L t ≤ n) hi hiL).trans (le_max_right ..))) hxs
      · obtain ⟨x,⟨hx,hxs⟩,he⟩ := dense_preserves hd hc n hkn b
        exact ⟨x,hx,hxs,fun _ => he,fun j hj hl => (h ⟨j,hj,hl⟩).elim⟩
    · exact ⟨d,hdm,hds,fun hn => (hkn hn).elim,fun _ _ _ => node_gate ..⟩
  choose f hf hfs hfb hfn using chooseOne
  have tends (b : Bool) : Tendsto (f b) atTop (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (i+1) (L (i+1)))] with n hn
    exact (agree_node (hfn b n (i+1) ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)) (Nat.lt_succ_self i)).symm
  let C : Bool → Set X := fun b => insert d (Set.range (f b))
  have hsub b : C b ⊆ P.K ∩ D := by rintro x (rfl|⟨i,rfl⟩); exact hdm; exact hf b i
  refine ⟨⋃ b, C b,iUnion_subset hsub,⟨d,mem_iUnion.mpr ⟨false,mem_insert ..⟩⟩,
    isCompact_iUnion (fun b => (tends b).isCompact_insert_range),
    countable_iUnion fun b => (countable_range (f b)).insert _,?_⟩
  intro n hn b
  exact ⟨f b n,⟨mem_iUnion.mpr ⟨b,mem_insert_of_mem _ (mem_range_self n)⟩,hfs b n⟩,hfb b n hn⟩

private theorem skeleton_marks (Z : Stage) (n : ℕ) {D : Set X} (hd : DenseOn Z.P.K D) :
    ∃ C : Set X, C ⊆ Z.P.K ∩ D ∧ C.Nonempty ∧ IsCompact C ∧ C.Countable ∧
      ∀ w ∈ Z.marks ∪ Z.P.mark n, covers C w.1 w.2 := by
  classical
  let m := Z.marks ∪ Z.P.mark n
  have valid : Valid Z.P m := by
    intro w hw; rcases Finset.mem_union.mp hw with h|h
    · exact Z.valid w h
    · exact Z.P.mark_valid n w h
  choose F hF hnF hcF hcount hcov using fun w : m => skeleton_mark Z.P hd (valid w w.property)
  obtain ⟨x,hx⟩ := Z.P.nonempty
  obtain ⟨d,hdm,-⟩ := hd [] ⟨x,hx,rfl⟩
  refine ⟨insert d (⋃ w, F w),insert_subset hdm (iUnion_subset hF),insert_nonempty ..,
    (isCompact_iUnion hcF).insert _,(countable_iUnion hcount).insert _,?_⟩
  intro w hw
  exact covers_mono ((subset_iUnion F (⟨w,hw⟩ : m)).trans (subset_insert ..)) (hcov ⟨w,hw⟩)

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840 Cardinal
open scoped Topology Cardinal Ordinal
noncomputable section

private theorem size_cantor : Cardinal.mk X=𝔠 := by
  change Cardinal.mk (ℕ → Bool)=_
  rw [Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_nat]
  simp only [Cardinal.lift_id,Cardinal.two_power_aleph0]

private theorem size_conditions : Cardinal.mk Cond=Cardinal.mk X := by
  classical
  obtain ⟨v,hv⟩ := exists_surjective_nat Word
  let enc : Cond → X := fun P n => decide (v n ∈ P.tree)
  apply le_antisymm
  · refine Cardinal.mk_le_of_injective (f := enc) ?_
    intro P Q h
    have hT : P.tree=Q.tree := by
      ext s; obtain ⟨n,rfl⟩ := hv s
      simpa [enc] using congrFun h n
    have he := P.paths.symm.trans ((congrArg branches hT).trans Q.paths)
    cases P; cases Q; cases he; rfl
  · obtain ⟨R,-,hd⟩ := split_continuum full
    refine Cardinal.mk_le_of_injective (f := R) ?_
    intro x y he
    by_contra hh
    obtain ⟨z,hz⟩ := (R x).nonempty
    exact Set.disjoint_left.mp (hd hh) hz (he ▸ hz)

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### Delayed cuts with a separate coordinate for each word -/

private def Fast (P : Cond) (h : ℕ → ℕ) := ∀ x ∈ P.K, ∀ n, covers P.K (node x n) (h n)

private theorem every_fast (P : Cond) : ∃ h, Fast P h := by
  refine ⟨fun n => Finset.univ.sup (fun v : Fin n → Bool => P.transcript (List.ofFn v)),?_⟩
  intro x hx n
  have c := P.transcript_ok (s := node x n) ⟨x,hx,node_gate ..⟩
  have h : P.transcript (node x n) ≤ Finset.univ.sup (fun v : Fin n → Bool => P.transcript (List.ofFn v)) :=
    Finset.le_sup (f := fun v : Fin n → Bool => P.transcript (List.ofFn v)) (Finset.mem_univ (fun i : Fin n => x i.val))
  exact fun j hj => c j (h.trans hj)

private def PrefixSet (V : Set X) (L : ℕ) := ∀ x ∈ V, gate (node x L) ⊆ V

private theorem prefix_closed {V : Set X} {L : ℕ} (hp : PrefixSet V L) : IsClosed V := by
  let A := {v : Fin L → Bool | (V ∩ gate (List.ofFn v)).Nonempty}
  have eqn : V=⋃ v : A, gate (List.ofFn v.val) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨fun i : Fin L => x i.val, x,hx,node_gate x L⟩,node_gate ..⟩
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      obtain ⟨y,hy,hyg⟩ := v.property
      have hz : node y L=List.ofFn v.val := by simpa only [gate,mem_ofPred_eq,List.length_ofFn] using hyg
      exact hp y hy (hz.symm ▸ hv)
  rw [eqn]
  exact isClosed_iUnion_of_finite fun i => gate_closed _

private def clause (s : Word) (q : ℕ) (b : Bool) : Set X := {x | x ∈ gate s → x q=b}

private theorem same_gate {x y : X} {l : ℕ} (hy : y ∈ gate (node x l)) :
    node y l=node x l := by simpa only [gate,mem_ofPred_eq,node_len] using hy

private theorem clause_prefix (s : Word) (q : ℕ) (b : Bool) : PrefixSet (clause s q b) (max s.length (q+1)) := by
  intro x hx y hy hys
  let L := max s.length (q+1)
  have hxy : x ∈ gate (node y L) := (same_gate hy) ▸ node_gate x L
  have hxs := gate_common hys (le_max_left ..) hxy
  exact (agree_node hy (Nat.lt_of_succ_le (le_max_right ..))).trans (hx hxs)

private theorem prefix_inter {V W : Set X} {l m} (hv : PrefixSet V l) (hw : PrefixSet W m) :
    PrefixSet (V ∩ W) (max l m) := by
  intro x hx y hy
  exact ⟨hv x hx.1 (gate_anti (node_pre x (le_max_left ..)) hy),
    hw x hx.2 (gate_anti (node_pre x (le_max_right ..)) hy)⟩

private def Cond.clip (P : Cond) {V : Set X} {L : ℕ} (hp : PrefixSet V L) (hne : (P.K ∩ V).Nonempty) : Cond where
  K := P.K ∩ V
  closed := P.closed.inter (prefix_closed hp)
  nonempty := hne
  rich := by
    rintro s ⟨x,⟨hx,hv⟩,hxs⟩
    let m := max s.length L
    obtain ⟨k,hk⟩ := P.rich (node x m) ⟨x,hx,node_gate ..⟩
    refine ⟨k,fun n hn b => ?_⟩
    obtain ⟨y,⟨hy,hyg⟩,hbit⟩ := hk n hn b
    exact ⟨y,⟨⟨hy,hp x hv (gate_anti (node_pre x (le_max_right ..)) hyg)⟩,gate_common hxs (le_max_left ..) hyg⟩,hbit⟩

private theorem fast_clip {P : Cond} {h : ℕ → ℕ} (hf : Fast P h) {V : Set X} {L : ℕ}
    (hp : PrefixSet V L) (hne : (P.K ∩ V).Nonempty) : Fast (P.clip hp hne) (fun k => h (max k L)) := by
  intro x hx k n hn b
  obtain ⟨y,⟨hy,hg⟩,hb⟩ := hf x hx.1 (max k L) n hn b
  exact ⟨y,⟨⟨hy,hp x hx.2 (gate_anti (node_pre x (le_max_right ..)) hg)⟩,
    gate_anti (node_pre x (le_max_left ..)) hg⟩,hb⟩

private theorem cut_keeps_level {P : Cond} {h : ℕ → ℕ} (hf : Fast P h) {q L : ℕ} (hq : h L ≤ q)
    (s : Word) (b : Bool) (x : X) (hx : x ∈ P.K) :
    ((P.K ∩ clause s q b) ∩ gate (node x L)).Nonempty := by
  obtain ⟨y,⟨hy,hg⟩,hb⟩ := hf x hx L q hq b
  exact ⟨y,⟨hy,fun _ => hb⟩,hg⟩

private theorem keep_mark_cut_uniform {P : Cond} {h : ℕ → ℕ} (hf : Fast P h) (s t : Word) {k : ℕ}
    (hc : covers P.K t k) (z : X) (hz : z ∈ P.K ∩ gate t) (hout : z ∉ gate s) :
    ∀ q ≥ h (max t.length (h (max t.length s.length)+1)), ∀ b, covers (P.K ∩ clause s q b) t k := by
  let L := max t.length s.length
  let l := h L
  let M := max t.length (l+1)
  intro q hq b n hn j
  by_cases hl : l ≤ n
  · obtain ⟨x,⟨hx,hg⟩,hb⟩ := hf z hz.1 L n hl j
    have neq : x ∉ gate s := by
      intro hxs
      have hh : z ∈ gate (node x L) := (same_gate hg) ▸ node_gate z L
      exact hout (gate_common hxs (le_max_right ..) hh)
    exact ⟨x,⟨⟨hx,fun hmem => (neq hmem).elim⟩,gate_common hz.2 (le_max_left ..) hg⟩,hb⟩
  · obtain ⟨x,⟨hx,hxt⟩,hb⟩ := hc n hn j
    obtain ⟨y,⟨hy,hg⟩,hfq⟩ := hf x hx M q hq b
    have hnm : n < M := lt_of_lt_of_le (Nat.lt_succ_of_lt (lt_of_not_ge hl)) (le_max_right ..)
    exact ⟨y,⟨⟨hy,fun _ => hfq⟩,gate_common hxt (le_max_left ..) hg⟩,(agree_node hg hnm).trans hb⟩

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

private def clockBase (h f : ℕ → ℕ) (s : ℕ → Word) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let C := max (clockBase h f s i) (max i (s i).length)
    let D := max C (h C) + 2
    max (f (s i).length) (max D (h D)) + 1

private structure Clock where
  h : ℕ → ℕ
  mono : Monotone h
  f : ℕ → ℕ
  s : ℕ → Word

private def Clock.L (c : Clock) := clockBase c.h c.f c.s
private def Clock.C (c : Clock) (i : ℕ) := max (c.L i) (max i (c.s i).length)
private def Clock.D (c : Clock) (i : ℕ) := max (c.C i) (c.h (c.C i)) + 2
private def Clock.q (c : Clock) (i : ℕ) := max (c.f (c.s i).length) (max (c.D i) (c.h (c.D i)))

private theorem Clock.next (c : Clock) (i : ℕ) : c.L (i+1)=c.q i+1 := rfl

private theorem Clock.protect (c : Clock) (i : ℕ) :
    c.L i ≤ c.C i ∧ i ≤ c.C i ∧ (c.s i).length ≤ c.C i ∧ c.C i < c.D i ∧
    c.h (c.C i) + 1 ≤ c.D i ∧ c.D i ≤ c.q i ∧ c.h (c.D i) ≤ c.q i := by
  dsimp [C,D,q]
  omega

private theorem Clock.inc (c : Clock) : Monotone c.D := monotone_nat_of_le_succ fun i => by
  obtain ⟨-,-,-,-,-,h,-⟩ := c.protect i
  obtain ⟨hL,-,-,hD,-⟩ := c.protect (i+1)
  rw [c.next] at hL
  omega

private def Clock.allowed (c : Clock) (b : ℕ → Bool) : ℕ → Set X
  | 0 => Set.univ
  | i+1 => c.allowed b i ∩ clause (c.s i) (c.q i) (b i)

private theorem prefix_extend {V : Set X} {n m : ℕ} (h : PrefixSet V n) (hn : n ≤ m) : PrefixSet V m :=
  fun x hx => (gate_anti (node_pre x hn)).trans (h x hx)

private theorem Clock.prefix_allowed (c : Clock) (b : ℕ → Bool) (i : ℕ) : PrefixSet (c.allowed b i) (c.L i) := by
  induction i with
  | zero => exact fun _ _ _ _ => trivial
  | succ i ih =>
    refine prefix_extend (prefix_inter ih (clause_prefix (c.s i) (c.q i) (b i))) ?_
    obtain ⟨hL,-,hs,hCD,-,hD,-⟩ := c.protect i
    rw [c.next]
    omega

private def Clock.slice (c : Clock) (P : Cond) (b : ℕ → Bool) (i : ℕ) := P.K ∩ c.allowed b i

private theorem Clock.keeps (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool)
    {i d : ℕ} (hD : d ≤ c.D i) {x : X} (hx : x ∈ c.slice P b i) :
    (c.slice P b (i+1) ∩ gate (node x d)).Nonempty := by
  let L := max d (c.L i)
  have hL : L ≤ c.D i := max_le hD ((c.protect i).1.trans (c.protect i).2.2.2.1.le)
  have hq : c.h L ≤ c.q i := (c.mono hL).trans (c.protect i).2.2.2.2.2.2
  obtain ⟨y,⟨hy,hg⟩,hb⟩ := hf x hx.1 L (c.q i) hq (b i)
  refine ⟨y,⟨hy,⟨c.prefix_allowed b i x hx.2 (gate_anti (node_pre x (le_max_right ..)) hg),fun _ => hb⟩⟩,?_⟩
  exact gate_anti (node_pre x (le_max_left ..)) hg

private theorem Clock.survive (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) {u : Word}
    {i j : ℕ} (hij : i ≤ j) (hu : u.length ≤ c.D i) (he : (c.slice P b i ∩ gate u).Nonempty) :
    (c.slice P b j ∩ gate u).Nonempty := by
  induction j, hij using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    obtain ⟨x,hx,hxu⟩ := ih
    obtain ⟨y,hy,hyg⟩ := c.keeps hf b (hu.trans (c.inc hj)) hx
    exact ⟨y,hy,gate_common hxu le_rfl hyg⟩

private theorem Clock.slice_ne (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) (i : ℕ) :
    (c.slice P b i).Nonempty := by
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨y,hy,-⟩ := c.survive hf b (u := []) (Nat.zero_le i) (Nat.zero_le _) ⟨x,⟨hx,trivial⟩,rfl⟩
  exact ⟨y,hy⟩

private def Clock.condition (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) (i : ℕ) :=
  P.clip (c.prefix_allowed b i) (c.slice_ne hf b i)

private theorem Clock.fast (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) (i : ℕ) :
    Fast (c.condition hf b i) (fun k => c.h (max k (c.L i))) :=
  fast_clip hf (c.prefix_allowed b i) _

private theorem Clock.repair (c : Clock) {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool)
    {i k : ℕ} {t : Word} (ht : t.length ≤ i) (hcov : covers (c.slice P b i) t k)
    (z : X) (hz : z ∈ c.slice P b i ∩ gate t) (hout : z ∉ gate (c.s i)) :
    covers (c.slice P b (i+1)) t k := by
  have h := keep_mark_cut_uniform (c.fast hf b i) (c.s i) t hcov z hz hout (c.q i)
  obtain ⟨hL,hi,hs,hCD,hh,-,hq⟩ := c.protect i
  have h1 : max (max t.length (c.s i).length) (c.L i) ≤ c.C i := max_le (max_le (ht.trans hi) hs) hL
  have h2 : max (max t.length (c.h (max (max t.length (c.s i).length) (c.L i))+1)) (c.L i) ≤ c.D i := by
    have he := c.mono h1
    omega
  have h3 := h ((c.mono h2).trans hq) (b i)
  exact covers_mono (fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩) h3

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

private theorem Clock.slice_anti (c : Clock) (P : Cond) (b : ℕ → Bool) : Antitone (c.slice P b) :=
  antitone_nat_of_succ_le fun _ _ h => ⟨h.1,h.2.1⟩

private theorem Clock.persistent (c : Clock) (htail : Tendsto (fun i => (c.s i).length) atTop atTop)
    {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) (t : Word) (x : X)
    (hx : ∀ i, x ∈ c.slice P b i) (hxt : x ∈ gate t) :
    ∃ k, ∀ i, covers (c.slice P b i) t k := by
  let m := t.length
  let l := max m (c.h (max m (c.L m)))
  let e := l+1
  obtain ⟨hL,hi,-,hCD,hh,-⟩ := c.protect m
  have he : e ≤ c.D m := by
    have heh := c.mono (max_le hi hL)
    dsimp [e,l]
    omega
  have ht (j : Bool) : ∃ y ∈ c.slice P b m ∩ gate t, y l=j := by
    have h := c.fast hf b m x (hx m) m l (le_max_right ..) j
    simpa only [condition,Cond.clip,slice,show node x m=t from hxt] using h
  choose u hu hub using ht
  have after (i : ℕ) (hmi : m ≤ i) (j : Bool) :
      (c.slice P b i ∩ gate (node (u j) e)).Nonempty :=
    c.survive hf b hmi ((node_len ..).trans_le he) ⟨u j,(hu j).1,node_gate ..⟩
  obtain ⟨time,htime⟩ := eventually_atTop.mp (htail.eventually_ge_atTop e)
  let a := max m time
  let k := c.h (max m (c.L a))
  have future (i : ℕ) (hai : a ≤ i) : covers (c.slice P b i) t k := by
    induction i, hai using Nat.le_induction with
    | base =>
      have h := c.fast hf b a x (hx a) m
      simpa only [condition,Cond.clip,slice,k,show node x m=t from hxt] using h
    | succ i hai ih =>
      have hmi : m ≤ i := (le_max_left ..).trans hai
      have hsl : e ≤ (c.s i).length := htime i ((le_max_right ..).trans hai)
      have hll : l < (c.s i).length := hsl
      let j := !((c.s i)[l]'hll)
      obtain ⟨z,hz,hg⟩ := after i hmi j
      have hzbit : z l=j := (agree_node hg (Nat.lt_succ_self l)).trans (hub j)
      have hzout : z ∉ gate (c.s i) := by
        intro h
        have hc := gate_iff.mp h l hll
        have H : (!((c.s i)[l]))=(c.s i)[l] := hzbit.symm.trans hc
        cases e : (c.s i)[l] <;> simp [e] at H
      exact c.repair hf b hmi ih z ⟨hz,gate_common (hu j).2 (by dsimp [e,l]; omega) hg⟩ hzout
  refine ⟨k,fun i => covers_mono (c.slice_anti P b (le_max_left i a)) (future (max i a) (le_max_right ..))⟩

private def Clock.region (c : Clock) (b : ℕ → Bool) := ⋂ i, c.allowed b i

private theorem Clock.region_contains (c : Clock) (htail : Tendsto (fun i => (c.s i).length) atTop atTop)
    {P : Cond} (hf : Fast P c.h) (b : ℕ → Bool) : ∃ Q : Cond, Q.K=P.K ∩ c.region b := by
  let K := ⋂ i, c.slice P b i
  have ss i : K ⊆ c.slice P b i := iInter_subset _ i
  have closed i : IsClosed (c.slice P b i) := (c.condition hf b i).closed
  have hc : IsClosed K := isClosed_iInter closed
  have dec := c.slice_anti P b
  have hne : K.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun i => dec (Nat.le_succ i)) (c.slice_ne hf b) (closed 0).isCompact closed
  have rich (t : Word) (hne : (K ∩ gate t).Nonempty) : ∃ k, covers K t k := by
    obtain ⟨x,hx,hxt⟩ := hne
    obtain ⟨k,hk⟩ := c.persistent htail hf b t x (fun i => ss i hx) hxt
    refine ⟨k,fun n hn j => ?_⟩
    let V i := (c.slice P b i ∩ gate t) ∩ {y : X | y n=j}
    have hcV i : IsClosed (V i) := ((closed i).inter (gate_closed t)).inter (isClosed_eq (continuous_apply _) continuous_const)
    have hnV (i : ℕ) : (V i).Nonempty := by
      obtain ⟨y,hy,hb⟩ := hk i n hn j
      exact ⟨y,hy,hb⟩
    have hd i : V (i+1) ⊆ V i := fun _ hy => ⟨⟨dec (Nat.le_succ i) hy.1.1,hy.1.2⟩,hy.2⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V hd hnV (hcV 0).isCompact hcV
    have hy' := mem_iInter.mp hy
    exact ⟨y,⟨mem_iInter.mpr fun i => (hy' i).1.1,(hy' 0).1.2⟩,(hy' 0).2⟩
  refine ⟨⟨K,hc,hne,rich⟩,?_⟩
  ext x
  exact ⟨fun hx => ⟨(ss 0 hx).1,mem_iInter.mpr fun i => (ss i hx).2⟩,
    fun hx => mem_iInter.mpr fun i => ⟨hx.1,mem_iInter.mp hx.2 i⟩⟩

private theorem Clock.mem_clause (c : Clock) {b : ℕ → Bool} {x : X} (hx : x ∈ c.region b) (i : ℕ) :
    x ∈ clause (c.s i) (c.q i) (b i) := (mem_iInter.mp hx (i+1)).2

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

private def words : ℕ ≃ Word := Classical.choice nonempty_equiv_of_countable

private theorem words_tend : Tendsto (fun i => (words i).length) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have fin : (words ⁻¹' {s : Word | s.length < n}).Finite :=
    (List.finite_length_lt Bool n).preimage words.injective.injOn
  obtain ⟨a,ha⟩ := fin.bddAbove
  filter_upwards [eventually_ge_atTop (a+1)] with i hi
  by_contra! h
  exact (Nat.not_succ_le_self a) (hi.trans (ha h))

private theorem fast_mono {P : Cond} {h h' : ℕ → ℕ} (hh : h ≤ h') (hf : Fast P h) : Fast P h' :=
  fun x hx m n hn => hf x hx m n ((hh m).trans hn)

private def thick (C : Set X) (j : ℕ) : Set X := {x | ∃ y ∈ C, node x j=node y j}

private theorem subset_thick (C : Set X) (j : ℕ) : C ⊆ thick C j := fun x hx => ⟨x,hx,rfl⟩

private theorem thick_prefix (C : Set X) (j : ℕ) : PrefixSet (thick C j) j := by
  rintro x ⟨z,hz,he⟩ y hy
  exact ⟨z,hz,(same_gate hy).trans he⟩

private theorem thick_anti (C : Set X) : Antitone (thick C) := by
  rintro i j hij x ⟨z,hz,eqn⟩
  refine ⟨z,hz,same_gate (gate_anti (node_pre z hij) ?_)⟩
  simpa only [gate,mem_ofPred_eq,node_len] using eqn

private theorem closed_gate_basis {C : Set X} (hc : IsClosed C) {x : X} (hx : x ∉ C) :
    ∃ l : ℕ, Disjoint (gate (node x l)) C := by
  obtain ⟨V,⟨z,l,rfl⟩,hv,hs⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hc.isOpen_compl
  exact ⟨l,Set.disjoint_left.mpr fun y hy => hs (fun i hi => (agree_node hy hi).trans (hv i hi))⟩

private theorem thick_separate {C B : Set X} (hc : IsClosed C) (hb : IsClosed B) (hd : Disjoint C B) :
    ∃ l, Disjoint (thick C l) B := by
  classical
  by_contra! h
  let V n := thick C n ∩ B
  have hV n : IsClosed (V n) := (prefix_closed (thick_prefix C n)).inter hb
  have hdV n : V (n+1) ⊆ V n := fun _ hy => ⟨thick_anti C (Nat.le_succ n) hy.1,hy.2⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V hdV
    (fun n => Set.not_disjoint_iff_nonempty_inter.mp (h n)) (hV 0).isCompact hV
  have hb' : x ∈ B := (mem_iInter.mp hx 0).2
  obtain ⟨l,ho⟩ := closed_gate_basis hc (fun h => Set.disjoint_left.mp hd h hb')
  obtain ⟨z,hz,hzg⟩ := (mem_iInter.mp hx l).1
  exact Set.disjoint_left.mp ho (show z ∈ gate (node x l) by simpa only [gate,mem_ofPred_eq,node_len] using hzg.symm) hz

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### Clopen approximation and the parameter tree -/

private def RelClip (P Q : Cond) := ∃ V L, PrefixSet V L ∧ Q.K=P.K ∩ V
private def NoCone (P : Cond) (B : Set X) := ∀ t, (P.K ∩ gate t).Nonempty → ¬ P.K ∩ gate t ⊆ B

/-! ### Clopen approximation and the parameter tree -/

private theorem RelClip.refl (P : Cond) : RelClip P P :=
  ⟨Set.univ,0,fun _ _ _ _ => trivial,(Set.inter_univ _).symm⟩

/-! ### Clopen approximation and the parameter tree -/

private theorem RelClip.trans {P Q R : Cond} (h : RelClip P Q) (g : RelClip Q R) : RelClip P R := by
  obtain ⟨V,L,hV,hP⟩ := h
  obtain ⟨W,M,hW,hQ⟩ := g
  exact ⟨V ∩ W,max L M,prefix_inter hV hW,by rw [hQ,hP,Set.inter_assoc]⟩

/-! ### Clopen approximation and the parameter tree -/

private theorem RelClip.sub {P Q : Cond} (h : RelClip P Q) : Q.K ⊆ P.K := by
  obtain ⟨V,L,hV,e⟩ := h; rw [e]; exact inter_subset_left

/-! ### Clopen approximation and the parameter tree -/

private theorem RelClip.dense {P Q : Cond} (h : RelClip P Q) {D : Set X} (hd : DenseOn P.K D) :
    DenseOn Q.K D := by
  obtain ⟨V,L,hV,he⟩ := h
  rintro s ⟨x,hx,hxs⟩
  have hx' : x ∈ P.K ∩ V := he ▸ hx
  let m := max s.length L
  obtain ⟨y,⟨hy,hd⟩,hg⟩ := hd (node x m) ⟨x,hx'.1,node_gate ..⟩
  exact ⟨y,⟨he ▸ And.intro hy (hV x hx'.2 (gate_anti (node_pre x (le_max_right ..)) hg)),hd⟩,gate_common hxs (le_max_left ..) hg⟩

/-! ### Clopen approximation and the parameter tree -/

private theorem RelClip.noCone {P Q : Cond} (h : RelClip P Q) {B : Set X} (hn : NoCone P B) : NoCone Q B := by
  obtain ⟨V,L,hV,he⟩ := h
  rintro s ⟨x,hx,hxs⟩ hsub
  have hx' : x ∈ P.K ∩ V := he ▸ hx
  let m := max s.length L
  apply hn (node x m) ⟨x,hx'.1,node_gate ..⟩
  intro y hy
  exact hsub ⟨he ▸ And.intro hy.1 (hV x hx'.2 (gate_anti (node_pre x (le_max_right ..)) hy.2)),
    gate_common hxs (le_max_left ..) hy.2⟩

private theorem denseAvoid_noCone {P : Cond} {B : Set X} (hn : NoCone P B) (hc : IsClosed B) : DenseAvoid P B := by
  intro s hs
  obtain ⟨x,⟨hx,hxs⟩,hne⟩ := Set.not_subset.mp (hn s hs)
  obtain ⟨l,hl⟩ := closed_gate_basis hc hne
  let m := max s.length l
  refine ⟨P.restrict (node x m) ⟨x,hx,node_gate ..⟩,?_,?_⟩
  · intro y hy; exact ⟨hy.1,gate_common hxs (le_max_left ..) hy.2⟩
  · exact hl.mono_left (inter_subset_right.trans (gate_anti (node_pre x (le_max_right ..))))

private theorem prefix_compl {V : Set X} {m : ℕ} (h : PrefixSet V m) : PrefixSet Vᶜ m := by
  intro x hx y hy hy'
  exact hx (h y hy' ((same_gate hy) ▸ node_gate x m))

private theorem stage_window (Z : Stage) (n : ℕ) (m : Finset (Word × ℕ)) (C : Set X)
    (hc : C ⊆ Z.P.K) (hne : C.Nonempty) (hm : ∀ w ∈ m, covers C w.1 w.2)
    {B : Set X} (hB : IsClosed B) (hn : NoCone Z.P B) :
    ∃ Q : Cond, RelClip Z.P Q ∧ Q.K ⊆ thick C n ∧ Q.Avoids B ∧ Valid Q m := by
  let V := thick C n
  have hcn : C ⊆ Z.P.K ∩ V := fun _ hx => ⟨hc hx,subset_thick C n hx⟩
  let P := Z.P.clip (thick_prefix C n) (hne.mono hcn)
  have hP : RelClip Z.P P := ⟨V,n,thick_prefix C n,rfl⟩
  have vld : Valid P m := fun w hw => covers_mono hcn (hm w hw)
  obtain ⟨R,hR,hrA,hrv⟩ := refine_many P (denseAvoid_noCone (hP.noCone hn) hB) m vld
  obtain ⟨j,hj⟩ := thick_separate R.closed hB hrA
  let Q := P.clip (thick_prefix R.K j) (R.nonempty.mono (fun _ hx => ⟨hR hx,subset_thick R.K j hx⟩))
  have hQ : RelClip P Q := ⟨thick R.K j,j,thick_prefix R.K j,rfl⟩
  refine ⟨Q,hP.trans hQ,hQ.sub.trans inter_subset_right,hj.mono_left inter_subset_right,?_⟩
  exact fun w hw => covers_mono (fun _ hx => ⟨hR hx,subset_thick R.K j hx⟩) (hrv w hw)

private structure BStage (base : Cond) extends Stage where
  clipped : RelClip base toStage.P

private theorem bstage_fork {P : Cond} {D B : Set X} (hd : DenseOn P.K D) (hB : IsClosed B)
    (hn : NoCone P B) (Z : BStage P) (n : ℕ) :
    ∃ (C : Set X) (W : ℕ → BStage P), C ⊆ D ∧ IsCompact C ∧
    ∀ j, (W j).toStage.P.K ⊆ Z.toStage.P.K ∧ Z.marks ∪ Z.toStage.P.mark n ⊆ (W j).marks ∧
      (W j).toStage.P.K ⊆ thick C j ∧ (W j).toStage.P.Avoids B := by
  classical
  obtain ⟨C,hC,hne,hc,-,hcov⟩ := skeleton_marks Z.toStage n (Z.clipped.dense hd)
  let m := Z.marks ∪ Z.toStage.P.mark n
  choose R hclip hwin ha hvld using fun j => stage_window Z.toStage j m C (hC.trans inter_subset_left)
    hne hcov hB (Z.clipped.noCone hn)
  exact ⟨C,fun j => ⟨⟨R j,m,hvld j⟩,Z.clipped.trans (hclip j)⟩,hC.trans inter_subset_right,hc,
    fun j => ⟨(hclip j).sub,Finset.Subset.rfl,hwin j,ha j⟩⟩

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

private def BaireSmall (I : Type) := ∀ f : I → ℕ → ℕ, ∃ g : ℕ → ℕ,
  ∀ i, ¬ ∀ᶠ n in atTop, g n ≤ f i n

private def paramPrefix (g : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => g n :: paramPrefix g n

private def boundedLevel (limit : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (boundedLevel limit n).biUnion (fun s => (Finset.range (limit s)).image (fun j => j::s))

private theorem bound_paths (limit : List ℕ → ℕ) :
    ∃ f : ℕ → ℕ, ∀ g : ℕ → ℕ, (∀ n, g n < limit (paramPrefix g n)) → ∀ n, g n ≤ f n := by
  refine ⟨fun n => (boundedLevel limit n).sup limit,fun g hg => ?_⟩
  have mem (n : ℕ) : paramPrefix g n ∈ boundedLevel limit n := by
    induction n with
    | zero => simp [paramPrefix,boundedLevel]
    | succ n ih => exact Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image.mpr ⟨g n,Finset.mem_range.mpr (hg n),rfl⟩⟩
  exact fun n => (hg n).le.trans (Finset.le_sup (f := limit) (mem n))

/-! ### Pointwise bounds without a restriction on family size -/

private theorem local_rates {I : Type} (P : Cond) (B : I → Set X)
    (hc : ∀ i, IsClosed (B i)) (hn : ∀ i, NoCone P (B i))
    (hd : DenseOn P.K {x | {i : I | x ∈ B i}.Countable}) :
    ∃ F : I → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ R : Cond, R.K ⊆ P.K ∧
      ∀ i, (R.K ∩ B i).Nonempty → g ≤ F i := by
  classical
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨fun _ _ => 0,fun _ => ⟨P,Subset.rfl,fun i => isEmptyElim i⟩⟩
  let good := {x : X | {i : I | x ∈ B i}.Countable}
  have hzero : (P.K ∩ gate []).Nonempty := by obtain ⟨x,hx⟩ := P.nonempty; exact ⟨x,hx,rfl⟩
  let d (s : Word) := if hs : (P.K ∩ gate s).Nonempty then (hd s hs).choose else (hd [] hzero).choose
  have dd (s : Word) : d s ∈ good := by
    by_cases hs : (P.K ∩ gate s).Nonempty
    · simpa only [d,dif_pos hs] using (hd s hs).choose_spec.1.2
    · simpa only [d,dif_neg hs] using (hd [] hzero).choose_spec.1.2
  let D := Set.range d
  have hdense : DenseOn P.K D := by
    intro s hs
    refine ⟨d s,⟨?_,⟨s,rfl⟩⟩,?_⟩
    · simpa only [d,dif_pos hs] using (hd s hs).choose_spec.1.1
    · simpa only [d,dif_pos hs] using (hd s hs).choose_spec.2
  let touched := ⋃ s : Word, {i : I | d s ∈ B i}
  have hcount : touched.Countable := countable_iUnion dd
  obtain ⟨pick,hpick⟩ := countable_iff_exists_subset_range.mp hcount
  have chosen {i : I} : (∃ x ∈ D, x ∈ B i) → ∃ n, pick n=i := by
    rintro ⟨x,⟨s,rfl⟩,hx⟩; exact hpick (mem_iUnion.mpr ⟨s,hx⟩)
  choose C W subC compactC step using fun (Z : BStage P) (n : ℕ) =>
    bstage_fork hdense (hc (pick n)) (hn (pick n)) Z n
  let initial : BStage P := ⟨⟨P,∅,fun _ hw => (Finset.notMem_empty _ hw).elim⟩,RelClip.refl P⟩
  let stage : List ℕ → BStage P := List.rec initial fun j s z => W z s.length j
  have step' (s : List ℕ) (j : ℕ) : (stage (j::s)).P.K ⊆ (stage s).P.K ∧
      (stage s).marks ∪ (stage s).P.mark s.length ⊆ (stage (j::s)).marks ∧
      (stage (j::s)).P.K ⊆ thick (C (stage s) s.length) j ∧
      (stage (j::s)).P.Avoids (B (pick s.length)) := step (stage s) s.length j
  have len (g : ℕ → ℕ) (n : ℕ) : (paramPrefix g n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [paramPrefix,ih]
  have split (g : ℕ → ℕ) : ∃ Q : Cond, Q.K=⋂ n, (stage (paramPrefix g n)).P.K := by
    apply limit_condition (fun n => (stage (paramPrefix g n)).toStage)
    · exact fun n => (step' (paramPrefix g n) (g n)).1
    · intro n; rw [paramPrefix]; simpa only [len] using (step' (paramPrefix g n) (g n)).2.1
  choose Q hQ using split
  have hsub (g : ℕ → ℕ) (n : ℕ) : (Q g).K ⊆ (stage (paramPrefix g n)).P.K := hQ g ▸ iInter_subset _ n
  have skip_selected (g : ℕ → ℕ) (n : ℕ) : (Q g).Avoids (B (pick n)) := by
    have h := (step' (paramPrefix g n) (g n)).2.2.2
    rw [len] at h
    exact h.mono_left (hsub g (n+1))
  have bounded (i : I) : ∃ f : ℕ → ℕ, ∀ g : ℕ → ℕ, ¬(Q g).Avoids (B i) → ∀ n, g n ≤ f n := by
    by_cases hi : ∃ n, pick n=i
    · obtain ⟨n,rfl⟩ := hi
      exact ⟨fun _ => 0,fun g h => (h (skip_selected g n)).elim⟩
    · have dis (s : List ℕ) : Disjoint (C (stage s) s.length) (B i) :=
        (Set.disjoint_left.mpr (fun y hy hb => hi (chosen (⟨y,hy,hb⟩)))).mono_left
          (subC (stage s) s.length)
      choose L hL using fun s : List ℕ => thick_separate (compactC (stage s) s.length).isClosed (hc i) (dis s)
      obtain ⟨f,hf⟩ := bound_paths L
      refine ⟨f,fun g h => hf g fun n => ?_⟩
      by_contra! hge
      let s := paramPrefix g n
      have sub := (hsub g (n+1)).trans ((step' s (g n)).2.2.1.trans (thick_anti _ hge))
      exact h ((hL s).mono_left sub)
  choose F hF using bounded
  exact ⟨F,fun g => ⟨Q g,hsub g 0,fun i hi => hF i g
    (Set.not_disjoint_iff_nonempty_inter.mpr hi)⟩⟩

private theorem disjoint_rates {I : Type} (P : Cond) (B : I → Set X)
    (hc : ∀ i, IsClosed (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hn : ∀ i, NoCone P (B i)) :
    ∃ F : I → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ R : Cond, R.K ⊆ P.K ∧
      ∀ i, (R.K ∩ B i).Nonempty → g ≤ F i := by
  apply local_rates P B hc hn
  rintro s ⟨x,hx,hs⟩
  refine ⟨x,⟨hx,Set.Subsingleton.countable ?_⟩,hs⟩
  intro i hi j hj
  exact Classical.byContradiction fun hne => Set.disjoint_left.mp (hd hne) hi hj

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### The greedy sequence of disjoint slow cells -/

private abbrev Date := (Cardinal.mk X).ord.ToType

private def enumerateConds : Date ≃ Cond :=
  Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType _).trans size_conditions.symm))

private theorem earlier_small (a : Date) : Cardinal.mk (Set.Iio a) < Cardinal.mk X := by
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt a (by simp)

private theorem through_small (a : Date) : Cardinal.mk (Set.Iic a) < Cardinal.mk X := by
  have h0 : ℵ₀ ≤ Cardinal.mk Date := by rw [Cardinal.mk_ord_toType,size_cantor]; exact Cardinal.aleph0_le_continuum
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iic_lt a (by simp) h0

private def Slow (f : ℕ → ℕ) (B : Set X) :=
  ∀ s : Word, ∃ q ≥ f s.length, ∀ x ∈ B ∩ gate s, x q = false

private theorem slow_refine (f : ℕ → ℕ) (P : Cond) : ∃ S : Cond, S.K ⊆ P.K ∧ Slow f S.K := by
  obtain ⟨h,hp⟩ := every_fast P
  let H n := (Finset.range (n+1)).sup h
  have hm : Monotone H := fun i j hij => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij))
  have leH : h ≤ H := fun n => Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  let c : Clock := ⟨H,hm,f,words⟩
  obtain ⟨S,he⟩ := c.region_contains words_tend (fast_mono leH hp) (fun _ => false)
  refine ⟨S,he ▸ inter_subset_left,fun s => ?_⟩
  obtain ⟨i,hi⟩ := words.surjective s
  have eq : c.s i = s := hi
  refine ⟨c.q i,?_,fun x hx => ?_⟩
  · rw [← eq]; exact le_max_left _ _
  · have hz : x ∈ P.K ∩ c.region (fun _ => false) := he ▸ hx.1
    exact c.mem_clause hz.2 i (eq.symm ▸ hx.2)

private def cellSet : Option Cond → Set X
  | none => ∅
  | some P => P.K

private theorem cell_closed (S : Option Cond) : IsClosed (cellSet S) := by
  cases S with
  | none => exact isClosed_empty
  | some P => exact P.closed

private def Compatible (P : Cond) (B : Set X) := ∃ R : Cond, R.K ⊆ P.K ∧ R.K ⊆ B

private theorem noCone_of_incompat {P : Cond} {B : Set X} (h : ¬ Compatible P B) : NoCone P B :=
  fun s hn sub => h ⟨P.restrict s hn,inter_subset_left,sub⟩

private def NewCell (f : ℕ → ℕ) (a : Date) (old : (j : Date) → j < a → Option Cond) (S : Cond) :=
  S.K ⊆ (enumerateConds a).K ∧ Slow f S.K ∧ ∀ j (hj : j < a), S.Avoids (cellSet (old j hj))

open scoped Classical in
private def generateCell (f : ℕ → ℕ) (a : Date) (old : (j : Date) → j < a → Option Cond) : Option Cond :=
  if h : ∃ S, NewCell f a old S then some h.choose else none

private def ledger (f : ℕ → ℕ) := (wellFounded_lt : WellFounded ((· < ·) : Date → Date → Prop)).fix (generateCell f)

private theorem ledger_eq (f : ℕ → ℕ) (a : Date) :
    ledger f a=generateCell f a (fun j _ => ledger f j) :=
  WellFounded.fix_eq ..

private theorem ledger_law (f : ℕ → ℕ) (a : Date) : ∀ S : Cond, ledger f a=some S →
    NewCell f a (fun j _ => ledger f j) S := by
  classical
  rw [ledger_eq,generateCell]
  split_ifs with he
  · intro S hs; exact Option.some.inj hs ▸ he.choose_spec
  · simp

private theorem ledger_disjoint (f : ℕ → ℕ) : Pairwise fun i j => Disjoint (cellSet (ledger f i)) (cellSet (ledger f j)) := by
  have one (i j : Date) (h : i < j) : Disjoint (cellSet (ledger f j)) (cellSet (ledger f i)) := by
    cases he : ledger f j with
    | none => exact Set.empty_disjoint _
    | some S => exact (ledger_law f j S he).2.2 i h
  intro i j h
  rcases lt_or_gt_of_ne h with hh|hh
  · exact (one i j hh).symm
  · exact one j i hh

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### The reaping and cofinality bounds -/

private def constantTail (a : ℕ → ℕ) (b : Bool) (k : ℕ) := {x : X | ∀ n ≥ k, x (a n)=b}

private theorem constantTail_avoidable {a : ℕ → ℕ} (ha : StrictMono a) (b : Bool) (k : ℕ) :
    Avoidable (constantTail a b k) := by
  intro P
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨l,hl⟩ := P.rich [] ⟨x,hx,rfl⟩
  let j := max l k
  have hlj : l ≤ a j := (le_max_left l k).trans (ha.id_le j)
  obtain ⟨Q,hQ,hb⟩ := restrict_bit P (hl (a j) hlj (!b))
  refine ⟨Q,hQ.trans inter_subset_left,Set.disjoint_left.mpr fun y hy hz => ?_⟩
  have H := (hb y hy).symm.trans (hz j (le_max_right ..))
  cases b <;> simp at H

private def unsplit (a : ℕ → ℕ) := ⋃ b : Bool, ⋃ k : ℕ, constantTail a b k

private theorem reaping_suffices {I : Type} (a : I → ℕ → ℕ) (ha : ∀ i, StrictMono (a i))
    (h : ∀ x : X, ∃ i b k, ∀ n ≥ k, x (a i n)=b) :
    ∃ A : I → Set X, (∀ i, IsSPMeager (A i)) ∧ ¬ IsSPMeager (⋃ i, A i) := by
  have equiv : Nonempty ((Bool × ℕ) ≃ ℕ) := nonempty_equiv_of_countable
  let e := equiv.some
  refine ⟨fun i => unsplit (a i),fun i => ?_,?_⟩
  · let B := fun n => constantTail (a i) (e.symm n).1 (e.symm n).2
    refine ⟨B,fun n => (avoidable_iff _).1 (constantTail_avoidable (ha i) (e.symm n).1 (e.symm n).2),?_⟩
    intro x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨e (b,k),by simpa [B] using hk⟩
  · have eqn : (⋃ i, unsplit (a i))=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i,b,k,hk⟩ := h x
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨k,hk⟩⟩⟩
    rw [eqn]
    exact univ_positive

private theorem cofinal_dates_suffice {I : Type} (a : I → Date) (h : ∀ w, ∃ i, w ≤ a i) :
    ∃ A : I → Set X, (∀ i, IsSPMeager (A i)) ∧ ¬ IsSPMeager (⋃ i, A i) := by
  let e : Date ≃ X := Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType _))
  let A := fun i => e '' Set.Iic (a i)
  refine ⟨A,small_cover A (fun i => Cardinal.mk_image_le.trans_lt (through_small _)) ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := h (e.symm x)
  exact mem_iUnion.mpr ⟨i,e.symm x,hi,e.apply_symm_apply x⟩

end
end OMA.R_arxiv_2004_10840_R2

namespace OMA.R_arxiv_2004_10840_R2

open Set Filter OMA.S_arxiv_2004_10840
open scoped Topology Cardinal
noncomputable section

/-! ### Two compact-family problems

The public hypotheses use ordinary sets of sequences. Body is the compact form
of the splitting property. The contact rate is allowed to depend on Q.
-/

private def Body (K : Set X) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ ∀ s, (K ∩ gate s).Nonempty → ∃ k, covers K s k

private theorem body (P : Cond) : Body P.K := ⟨P.closed,P.nonempty,P.rich⟩

private def pack {K : Set X} (h : Body K) : Cond := ⟨K,h.1,h.2.1,h.2.2⟩

private def Rates {I : Type} (Q : Set X) (B : I → Set X) : Prop :=
  ∃ F : I → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ R : Set X, Body R ∧ R ⊆ Q ∧
    ∀ i, (R ∩ B i).Nonempty → g ≤ F i

private def Hollow {I : Type} (Q : Set X) (B : I → Set X) : Prop :=
  ∀ i s, (Q ∩ gate s).Nonempty → ¬ Q ∩ gate s ⊆ B i

private theorem rates_of_hollow {I : Type} {Q : Set X} {B : I → Set X}
    (hb : Body Q) (hc : ∀ i, IsClosed (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hn : Hollow Q B) : Rates Q B := by
  obtain ⟨F,hF⟩ := disjoint_rates (pack hb) B hc hd hn
  refine ⟨F,fun g => ?_⟩
  obtain ⟨R,hR,h⟩ := hF g
  exact ⟨R.K,body R,hR,h⟩

/-- Local domination on contacts implies the full dominating lower bound
as soon as every subcondition has a contact. -/
private theorem large_of_rates {I : Type} {P : Set X} {B : I → Set X}
    (hr : Rates P B) (hit : ∀ Q, Body Q → Q ⊆ P → (Q ∩ ⋃ i, B i).Nonempty) :
    ¬ BaireSmall I := by
  intro small
  obtain ⟨F,hf⟩ := hr
  obtain ⟨g,hg⟩ := small F
  obtain ⟨Q,hq,sub,h⟩ := hf g
  obtain ⟨x,hx,hu⟩ := hit Q hq sub
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  exact hg i (Eventually.of_forall (h i ⟨x,hx,hi⟩))

/-- An unbounded family smaller than the dominating number, the reaping
number and the cofinality of the continuum, in elementary formulations. -/
private def Difficult (U : Set (ℕ → ℕ)) : Prop :=
  (¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) ∧ BaireSmall U ∧
  (∀ a : U → ℕ → ℕ, (∀ i, StrictMono (a i)) →
    ∃ x : X, ∀ i b k, ∃ n ≥ k, x (a i n) ≠ b) ∧
  (∀ a : U → Date, ∃ w, ∀ i, a i < w)

private def ThinFamily {I : Type} (B : I → Set X) : Prop :=
  (∀ i, IsClosed (B i)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    ∀ i K, Body K → ¬ K ⊆ B i

private def Divided {I : Type} (P : Set X) (B : I → Set X) : Prop :=
  (∀ i, IsClosed (B i)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
  P ⊆ ⋃ i, B i

/-- Synchronize local rates on a positive selection of points of a minimal
disjoint family. The synchronized rates may depend on the point. Each requested
eventual lower bound may have fewer than continuum many exceptions on a refinement. -/
def H1 : Prop :=
  ∀ (U : Set (ℕ → ℕ)), Difficult U →
  ∀ (I : Type) (B : I → Set X) (P : Set X),
    Cardinal.mk I < Cardinal.mk X → ¬ BaireSmall I → ThinFamily B → Body P →
    (∀ Q, Body Q → Q ⊆ P → (Q ∩ ⋃ i, B i).Nonempty ∧ Rates Q B) →
    (∀ J : Set I, Cardinal.mk J < Cardinal.mk I → IsSPNowhereDense (⋃ j : J, B j.val)) →
    (∀ J : U → Set I, (∀ f, Cardinal.mk (J f) < Cardinal.mk I) → ¬ univ ⊆ ⋃ f, J f) →
    ∃ (T Y : Set X) (L : X → ℕ → ℕ), Body T ∧ T ⊆ P ∧ Y ⊆ ⋃ i, B i ∧
      (∀ Q, Body Q → Q ⊆ T → (Q ∩ Y).Nonempty) ∧
      ∀ (f : U) Q, Body Q → Q ⊆ T → ∃ R, Body R ∧ R ⊆ Q ∧
        Cardinal.mk {x ∈ R ∩ Y | ¬ ∀ᶠ n in atTop, f.val n ≤ L x n} < Cardinal.mk X

/-- Refine the rows of a matrix of compact partitions. In every cell keep a
dense family of conditions, with a point missing from some refined row in
every subcondition of T. The cells have prescribed late zeros in each cone. -/
def H2 : Prop :=
  ∀ (U : Set (ℕ → ℕ)), Difficult U →
  ∀ (I : Type) (B : U → I → Set X) (P : Set X),
    Cardinal.mk I < Cardinal.mk X → ¬ BaireSmall I → Body P →
    (∀ (J : Type) (C : J → Set X), Cardinal.mk J < Cardinal.mk X →
      ThinFamily C → IsSPNowhereDense (⋃ j, C j)) →
    (∀ f, Divided P (B f)) →
    (∀ (f : U) i (s : Word), ∃ q ≥ f.val s.length, ∀ x ∈ B f i ∩ gate s, x q = false) →
    (∀ Q, Body Q → Q ⊆ P →
      (∀ f, ∃ i R, Body R ∧ R ⊆ Q ∧ R ⊆ B f i) ∧
      (∃ f, Hollow Q (B f)) ∧ (∀ f, Hollow Q (B f) → Rates Q (B f))) →
    ∃ (T : Set X) (D : U → Set (Set X)), Body T ∧ T ⊆ P ∧
      (∀ f i Q, Body Q → Q ⊆ T → Q ⊆ B f i → ∃ R ∈ D f, Body R ∧ R ⊆ Q) ∧
      ∀ Q, Body Q → Q ⊆ T → ∃ x ∈ Q, ∃ f, x ∉ ⋃₀ D f

end

noncomputable section

private def ClosedUnder (U : Set (ℕ → ℕ)) : Prop :=
  ∀ A : U → Set X, (∀ i, Avoidable (A i)) → Avoidable (⋃ i, A i)

private theorem no_example {U : Set (ℕ → ℕ)} (hu : ClosedUnder U)
    (h : ∃ A : U → Set X, (∀ i, IsSPMeager (A i)) ∧ ¬ IsSPMeager (⋃ i, A i)) : False := by
  obtain ⟨A,ha,hb⟩ := h
  exact hb ((meager_iff _).mpr (hu A (fun i => (meager_iff _).mp (ha i))))

private theorem difficult_of_closed {U : Set (ℕ → ℕ)} (hu : ClosedUnder U)
    (h : ¬ ∃ g : ℕ → ℕ, ∀ f ∈ U, ∀ᶠ n in atTop, f n ≤ g n) : Difficult U := by
  classical
  refine ⟨h,fun d => ?_,fun a ha => ?_,fun a => ?_⟩
  · by_contra hn
    apply no_example hu (dominating_suffices U d ?_)
    exact fun g => Classical.byContradiction fun bad => hn ⟨g,fun i hi => bad ⟨i,hi⟩⟩
  · by_contra! hn
    exact no_example hu (reaping_suffices a ha hn)
  · by_contra! hn
    exact no_example hu (cofinal_dates_suffice a hn)

/-- Avoidance below the support suffices for a set contained in it. -/
private theorem supported {T A : Set X} (ht : IsClosed T) (hs : A ⊆ T)
    (h : ∀ Q, Body Q → Q ⊆ T → ∃ R, Body R ∧ R ⊆ Q ∧ Disjoint R A) : Avoidable A := by
  intro P
  by_cases sub : P.K ⊆ T
  · obtain ⟨R,hr,hrp,hd⟩ := h _ (body P) sub
    exact ⟨pack hr,hrp,hd⟩
  obtain ⟨x,hx,hxt⟩ := Set.not_subset.mp sub
  obtain ⟨l,hl⟩ := closed_gate_basis ht hxt
  exact ⟨P.restrict (node x l) ⟨x,hx,node_gate ..⟩,inter_subset_left,hl.mono inter_subset_right hs⟩

private theorem impossible_selection {U : Set (ℕ → ℕ)} (hu : ClosedUnder U)
    (hd : Difficult U) {T Y : Set X} (ht : Body T) (L : X → ℕ → ℕ)
    (hy : ∀ Q, Body Q → Q ⊆ T → (Q ∩ Y).Nonempty)
    (hl : ∀ (f : U) Q, Body Q → Q ⊆ T → ∃ R, Body R ∧ R ⊆ Q ∧
        Cardinal.mk {x ∈ R ∩ Y | ¬ ∀ᶠ n in atTop, f.val n ≤ L x n} < Cardinal.mk X) : False := by
  let A := fun f : U => {x ∈ T ∩ Y | ¬ ∀ᶠ n in atTop, f.val n ≤ L x n}
  have ha (f : U) : Avoidable (A f) := by
    apply supported ht.1 (fun _ hx => hx.1.1)
    intro Q hq hqt
    obtain ⟨R,hr,hrq,hs⟩ := hl f Q hq hqt
    obtain ⟨S,hsr,hsa⟩ := small_avoidable hs (pack hr)
    refine ⟨S.K,body S,hsr.trans hrq,Set.disjoint_left.mpr ?_⟩
    exact fun _ hx hxa => Set.disjoint_left.mp hsa hx ⟨⟨hsr hx,hxa.1.2⟩,hxa.2⟩
  obtain ⟨Q,hq,haq⟩ := hu A ha (pack ht)
  obtain ⟨x,hx,hxy⟩ := hy Q.K (body Q) hq
  apply hd.1
  refine ⟨L x,fun f hf => ?_⟩
  by_contra hbad
  exact Set.disjoint_left.mp haq hx (mem_iUnion.mpr ⟨⟨f,hf⟩,⟨hq hx,hxy⟩,hbad⟩)

/-! ### Minimal obstruction to avoiding disjoint closed traces -/

private def Failures : Set Cardinal.{0} :=
  {k | ∃ (I : Type) (B : I → Set X), Cardinal.mk I = k ∧ ThinFamily B ∧ ¬ Avoidable (⋃ i, B i)}

private theorem thin_subfamily {I : Type} {B : I → Set X} (hb : ThinFamily B) (J : Set I) :
    ThinFamily (fun j : J => B j.val) :=
  ⟨fun j => hb.1 j.val, fun _ _ ne => hb.2.1 (Subtype.coe_injective.ne ne),
    fun j => hb.2.2 j.val⟩

private theorem no_small_failure (h₁ : H1) {U : Set (ℕ → ℕ)}
    (hu : ClosedUnder U) (hd : Difficult U) {k : Cardinal.{0}} (hk : k ∈ Failures)
    (hlt : k < Cardinal.mk X) : False := by
  classical
  let wf := (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{0} → Cardinal.{0} → Prop))
  let m := wf.min Failures ⟨k,hk⟩
  have hm : m ≤ k := le_of_not_gt (wf.not_lt_min Failures hk)
  obtain ⟨I,B,he,hb,hbad⟩ := wf.min_mem Failures ⟨k,hk⟩
  have hi : Cardinal.mk I < Cardinal.mk X := he.trans_lt (hm.trans_lt hlt)
  have small (J : Set I) (hj : Cardinal.mk J < Cardinal.mk I) :
      Avoidable (⋃ j : J, B j.val) := by
    by_contra bad
    have fail : Cardinal.mk J ∈ Failures := ⟨J,_,rfl,thin_subfamily hb J,bad⟩
    exact wf.not_lt_min Failures fail (hj.trans_eq he)
  have large (J : U → Set I) (hj : ∀ f, Cardinal.mk (J f) < Cardinal.mk I) :
      ¬ univ ⊆ ⋃ f, J f := by
    intro cov
    have sub : (⋃ i, B i) ⊆ ⋃ f, ⋃ j : J f, B j.val := by
      intro x hx
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      obtain ⟨f,hf⟩ := mem_iUnion.mp (cov (mem_univ i))
      exact mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨⟨i,hf⟩,hx⟩⟩
    apply hbad
    intro P
    obtain ⟨Q,hq,ha⟩ := hu _ (fun f => small (J f) (hj f)) P
    exact ⟨Q,hq,ha.mono_right sub⟩
  unfold Avoidable at hbad
  push Not at hbad
  obtain ⟨P,hp⟩ := hbad
  have allQ (Q : Set X) (hq : Body Q) (hs : Q ⊆ P.K) :
      (Q ∩ ⋃ i, B i).Nonempty ∧ Rates Q B := by
    refine ⟨Set.not_disjoint_iff_nonempty_inter.mp (hp (pack hq) hs),
      rates_of_hollow hq hb.1 hb.2.1 ?_⟩
    intro i s hn
    exact hb.2.2 i _ (body ((pack hq).restrict s hn))
  have big := large_of_rates (allQ _ (body P) Subset.rfl).2
    (fun Q hq hs => (allQ Q hq hs).1)
  obtain ⟨T,Y,L,ht,_,_,hy,hl⟩ := h₁ U hd I B P.K hi big hb (body P) allQ
    (fun J hj => (avoidable_iff _).mp (small J hj)) large
  exact impossible_selection hu hd ht L hy hl

/-- If no small failure exists, a short disjoint compact family can be
avoided on P unless some member contains a subcondition of P. -/
private theorem reach_or_miss (h₁ : H1) {U : Set (ℕ → ℕ)}
    (hu : ClosedUnder U) (hd : Difficult U) {I : Type} (hi : Cardinal.mk I < Cardinal.mk X)
    (P : Cond) (B : I → Set X) (hc : ∀ i, IsClosed (B i))
    (hp : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∃ i, Compatible P (B i)) ∨ ∃ Q : Cond, Q.K ⊆ P.K ∧ Q.Avoids (⋃ i, B i) := by
  classical
  by_cases hit : ∃ i, Compatible P (B i)
  · exact Or.inl hit
  right
  let C := fun i => P.K ∩ B i
  have thin : ThinFamily C := by
    refine ⟨fun i => P.closed.inter (hc i),fun _ _ hne =>
      (hp hne).mono inter_subset_right inter_subset_right,?_⟩
    intro i K hk hks
    exact hit ⟨i,pack hk,hks.trans inter_subset_left,hks.trans inter_subset_right⟩
  have av : Avoidable (⋃ i, C i) := by
    by_contra h
    exact no_small_failure h₁ hu hd ⟨I,C,rfl,thin,h⟩ hi
  obtain ⟨Q,hq,ha⟩ := av P
  refine ⟨Q,hq,Set.disjoint_left.mpr ?_⟩
  intro x hx hxb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxb
  exact Set.disjoint_left.mp ha hx (mem_iUnion.mpr ⟨i,hq hx,hi⟩)

/-! ### A common initial segment of all rows -/

private def row (f : ℕ → ℕ) (a : Date) (j : Iio a) := cellSet (ledger f j.val)

private theorem row_sep (f : ℕ → ℕ) (a : Date) :
    Pairwise fun i j => Disjoint (row f a i) (row f a j) :=
  fun _ _ hne => ledger_disjoint f (Subtype.coe_injective.ne hne)

private theorem row_slow (f : ℕ → ℕ) (a : Date) (j : Iio a) : Slow f (row f a j) := by
  unfold row
  cases eq : ledger f j.val with
  | none => exact fun s => ⟨_,le_rfl,fun _ hx => False.elim hx.1⟩
  | some S => exact (ledger_law f j.val S eq).2.1

private theorem reaches (h₁ : H1) {U : Set (ℕ → ℕ)} (hu : ClosedUnder U)
    (hd : Difficult U) (f : ℕ → ℕ) (a : Date) :
    ∃ j ≤ a, Compatible (enumerateConds a) (cellSet (ledger f j)) := by
  classical
  rcases reach_or_miss h₁ hu hd (earlier_small a) (enumerateConds a) (row f a)
      (fun _ => cell_closed _) (row_sep f a) with ⟨i,hi⟩ | ⟨R,hR,hmiss⟩
  · exact ⟨i.val,i.property.le,hi⟩
  obtain ⟨S,hS,hs⟩ := slow_refine f R
  have ex : ∃ W, NewCell f a (fun j _ => ledger f j) W :=
    ⟨S,hS.trans hR,hs,fun j hj =>
      (Set.disjoint_iUnion_right.mp hmiss (⟨j,hj⟩ : Iio a)).mono_left hS⟩
  have he : ledger f a = some ex.choose := by rw [ledger_eq,generateCell,dif_pos ex]
  refine ⟨a,le_rfl,ex.choose,ex.choose_spec.1,?_⟩
  rw [he]
  exact Subset.rfl

private theorem common_date (h₁ : H1) {U : Set (ℕ → ℕ)} (hu : ClosedUnder U)
    (hd : Difficult U) :
    ∃ a : Date, ∀ f : U, (enumerateConds a).K ⊆ ⋃ j, row f.val a j := by
  classical
  by_contra h
  have escape (a : Date) : ∃ (f : U) (x : X), x ∈ (enumerateConds a).K ∧
      x ∉ ⋃ j, row f.val a j := by
    by_contra no
    exact h ⟨a,fun f x hx => Classical.byContradiction fun hn => no ⟨f,x,hx,hn⟩⟩
  choose f x hx hm using escape
  let A := fun z : U => x '' {a | f a = z}
  have avoid (z : U) : Avoidable (A z) := by
    intro P
    let w := enumerateConds.symm P
    have hw : enumerateConds w = P := enumerateConds.apply_symm_apply _
    obtain ⟨j,hj,R,hR,hr⟩ := reaches h₁ hu hd z.val w
    have hs : Cardinal.mk (x '' Iic w) < Cardinal.mk X :=
      Cardinal.mk_image_le.trans_lt (through_small w)
    obtain ⟨S,hS,ha⟩ := small_avoidable hs R
    refine ⟨S,hS.trans (hw ▸ hR),Set.disjoint_left.mpr ?_⟩
    rintro _ hy ⟨v,hv,rfl⟩
    rcases le_or_gt v w with hvw | hwv
    · exact Set.disjoint_left.mp ha hy ⟨v,hvw,rfl⟩
    apply hm v
    refine mem_iUnion.mpr ⟨⟨j,hj.trans_lt hwv⟩,?_⟩
    rw [show f v = z from hv]
    exact hr (hS hy)
  obtain ⟨Q,_,hQ⟩ := hu A avoid full
  let a := enumerateConds.symm Q
  have ha : enumerateConds a = Q := enumerateConds.apply_symm_apply _
  exact Set.disjoint_left.mp hQ (ha ▸ hx a) (mem_iUnion.mpr ⟨f a,a,rfl,rfl⟩)

private theorem some_hollow {U : Set (ℕ → ℕ)} (hd : Difficult U)
    (a : Date) (Q : Cond) : ∃ f : U, Hollow Q.K (row f.val a) := by
  obtain ⟨h,hq⟩ := every_fast Q
  by_contra no
  apply hd.1
  refine ⟨h,fun f hf => ?_⟩
  let z : U := ⟨f,hf⟩
  have bad : ¬ Hollow Q.K (row z.val a) := fun hh => no ⟨z,hh⟩
  unfold Hollow at bad
  push Not at bad
  obtain ⟨i,s,⟨x,hx,hxs⟩,sub⟩ := bad
  filter_upwards [eventually_ge_atTop s.length] with n hn
  obtain ⟨q,hf',hz⟩ := row_slow z.val a i (node x n)
  rw [node_len] at hf'
  by_contra! h
  obtain ⟨y,⟨hy,hyg⟩,hyq⟩ := hq x hx n q (h.le.trans hf') true
  exact Bool.noConfusion (hyq.symm.trans (hz y ⟨sub ⟨hy,gate_common hxs hn hyg⟩,hyg⟩))

private theorem partition_case (h₁ : H1) (h₂ : H2) {U : Set (ℕ → ℕ)}
    (hu : ClosedUnder U) (hd : Difficult U) : False := by
  obtain ⟨a,cov⟩ := common_date h₁ hu hd
  let P := enumerateConds a
  let B := fun f : U => row f.val a
  have part (f : U) : Divided P.K (B f) :=
    ⟨fun _ => cell_closed _,row_sep _ _,cov f⟩
  have dense (Q : Set X) (hq : Body Q) (hs : Q ⊆ P.K) (f : U) :
      ∃ i R, Body R ∧ R ⊆ Q ∧ R ⊆ B f i := by
    rcases reach_or_miss h₁ hu hd (earlier_small a) (pack hq) (B f)
        (part f).1 (part f).2.1 with ⟨i,R,hr,hrb⟩ | ⟨R,hr,ha⟩
    · exact ⟨i,R.K,body R,hr,hrb⟩
    obtain ⟨x,hx⟩ := R.nonempty
    exact (Set.disjoint_left.mp ha hx (cov f (hs (hr hx)))).elim
  have clear (J : Type) (C : J → Set X) (hj : Cardinal.mk J < Cardinal.mk X)
      (hc : ThinFamily C) : IsSPNowhereDense (⋃ j, C j) := by
    apply (avoidable_iff _).mp
    exact Classical.byContradiction fun bad => no_small_failure h₁ hu hd ⟨J,C,rfl,hc,bad⟩ hj
  obtain ⟨f,hf⟩ := some_hollow hd a P
  have big : ¬ BaireSmall (Iio a) := by
    apply large_of_rates (rates_of_hollow (body P) (part f).1 (part f).2.1 hf)
    intro Q hq sub
    obtain ⟨x,hx⟩ := hq.2.1
    exact ⟨x,hx,cov f (sub hx)⟩
  obtain ⟨T,D,ht,htp,hdense,hole⟩ := h₂ U hd (Iio a) B P.K (earlier_small a) big
    (body P) clear part (fun f i => row_slow f.val a i)
    (fun Q hq hs => ⟨dense Q hq hs,some_hollow hd a (pack hq),
      fun f => rates_of_hollow hq (part f).1 (part f).2.1⟩)
  let A := fun f => T \ ⋃₀ D f
  have av (f : U) : Avoidable (A f) := by
    apply supported ht.1 sdiff_subset
    intro Q hq hs
    obtain ⟨i,R,hr,hrq,hrb⟩ := dense Q hq (hs.trans htp) f
    obtain ⟨S,hsd,hsb,hsr⟩ := hdense f i R hr (hrq.trans hs) hrb
    exact ⟨S,hsb,hsr.trans hrq,Set.disjoint_left.mpr fun x hx hxa => hxa.2 ⟨S,hsd,hx⟩⟩
  obtain ⟨Q,hq,hqa⟩ := hu A av (pack ht)
  obtain ⟨x,hx,f,hf⟩ := hole Q.K (body Q) hq
  exact Set.disjoint_left.mp hqa hx (mem_iUnion.mpr ⟨f,hq hx,hf⟩)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_10840.main := by
  intro h₁ h₂ U h
  by_contra no
  have hu : ClosedUnder U := by
    intro A ha
    by_contra bad
    exact no ⟨A,fun i => (meager_iff _).mpr (ha i),fun hm => bad ((meager_iff _).mp hm)⟩
  exact partition_case h₁ h₂ hu (difficult_of_closed hu h)

end
end OMA.R_arxiv_2004_10840_R2
