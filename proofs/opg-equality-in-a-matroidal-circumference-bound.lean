import OMAStatements.S_opg_equality_in_a_matroidal_circumference_bound

/- 参考 Lemos 与 Oxley 的 Bounding the size of a connected matroid (2026)。
   Joined.root 用包含指定元素的回路和余回路建立乘积上界。
   对最大回路 C，收缩 C 后的每个分量都可通过 C 上的一对点来检测。
   在极小检测集上，Layer.peel 同时从各个选定的分量扣除一个回路的大小。
   等号迫使这些回路在 C 上的支撑固定，从而在多分量情形产生二分离。
   单分量情形中，用 Grid 对基本回路诱导的等分划分作双重计数，
   推出 |C| = c(M✶) = 4，最后使用已有的八元素分类。 -/
namespace CubeBound
open Matroid Set OMA.S_opg_equality_in_a_matroidal_circumference_bound
variable {α : Type} {M : Matroid α} {X Y Z C D U B : Set α} {e f x y : α}

def Cut (M : Matroid α) (X : Set α) : Prop :=
  ∀ ⦃C⦄, M.IsCircuit C → ∀ ⦃x⦄, x ∈ C → x ∈ X → C ⊆ X

def Joined (M : Matroid α) : Prop :=
  ∀ ⦃X⦄, Cut M X → ∀ ⦃x⦄, x ∈ M.E → x ∈ X → M.E ⊆ X

lemma Cut.compl (h : Cut M X) : Cut M Xᶜ := by
  intro C hc x hx hx' y hy hy'
  exact hx' (h hc hy hy' hx)

lemma contract_piece (hc : M.IsCircuit C) (hx : x ∈ C) (hn : x ∉ X) :
    ∃ A ⊆ C \ X, (M ／ X).IsCircuit A ∧ x ∈ A := by
  have hh : x ∈ (M ／ X).closure ((C \ X) \ {x}) := by
    rw [contract_closure_eq]
    exact ⟨M.closure_mono (show C \ {x} ⊆ _ by grind) (hc.mem_closure_sdiff_singleton_of_mem hx), hn⟩
  obtain ⟨A, ha, hA, hxa⟩ := exists_isCircuit_of_mem_closure hh (by simp)
  exact ⟨A, ha.trans (by grind), hA, hxa⟩

set_option maxHeartbeats 800000 in
lemma Cut.through (hm : Joined M) (he : e ∈ M.E) (h : Cut (M ／ {e}) X)
    (hx : x ∈ M.E \ {e}) (hxx : x ∈ X) :
    ∃ A, M.IsCircuit A ∧ e ∈ A ∧ (A \ {e}).Nonempty ∧ A \ {e} ⊆ X := by
  by_contra hh
  have hk : Cut M (X \ {e}) := by
    intro C hc y hy hy'
    obtain ⟨A, ha, hA, hya⟩ := contract_piece hc hy hy'.2
    have has := h hA hya hy'.1
    obtain ⟨L, hl, al, la⟩ := hA.exists_subset_isCircuit_of_contract
    by_cases he : e ∈ L
    · exact (hh ⟨L,hl,he,⟨y, al hya,hy'.2⟩, by grind⟩).elim
    have eq := hl.eq_of_subset_isCircuit hc (by grind)
    rw [← eq]
    grind
  exact (hm hk hx.1 ⟨hxx,hx.2⟩ he).2 rfl

set_option maxHeartbeats 800000 in
lemma cross_union (ha : M.IsCircuit X) (hb : M.IsCircuit Y)
    (he : e ∈ X) (he' : e ∈ Y) (hx : x ∈ X) (hxy : x ∉ Y)
    (hcut : Cut (M ／ {e}) Z) (ha' : X \ {e} ⊆ Z) (hb' : Y \ {e} ⊆ Zᶜ) :
    M.IsCircuit ((X ∪ Y) \ {e}) := by
  obtain ⟨R,hr,hrc,hxr⟩ := ha.strong_elimination hb he he' hx hxy
  suffices (X ∪ Y) \ {e} ⊆ R by rwa [Subset.antisymm hr this] at hrc
  have aux : ∀ {A B : Set α}, M.IsCircuit A → M.IsCircuit B → e ∈ A →
      e ∈ B → R ⊆ (A ∪ B) \ {e} → ∀ {T : Set α}, Cut (M ／ {e}) T →
      A \ {e} ⊆ T → B \ {e} ⊆ Tᶜ → A \ {e} ⊆ R := by
    intro A B ac bc ea eb rs T ht at' bt
    have rn : ¬ R ⊆ B := by
      intro r
      have := (hrc.eq_of_subset_isCircuit bc r).symm.subset eb
      exact (rs this).2 rfl
    obtain ⟨y,yr,yb⟩ := not_subset.mp rn
    obtain ⟨K,ks,kc,yk⟩ := contract_piece hrc yr (rs yr).2
    have kt := ht kc yk (at' ⟨(rs yr).1.resolve_right yb,(rs yr).2⟩)
    have an : A.Nontrivial := ⟨y,(rs yr).1.resolve_right yb,e,ea,by simpa using (rs yr).2⟩
    have := kc.eq_of_subset_isCircuit (ac.contractElem_isCircuit an ea) (fun z zk => ⟨(rs (ks zk).1).1.resolve_right
      (fun zb => bt ⟨zb,(ks zk).2⟩ (kt zk)), (ks zk).2⟩)
    rw [← this]
    exact ks.trans sdiff_subset
  have h1 := aux ha hb he he' hr hcut ha' hb'
  have h2 := aux hb ha he' he (by grind) hcut.compl hb' (by rw [compl_compl]; exact ha')
  grind

set_option maxHeartbeats 800000 in
lemma Joined.step (hm : Joined M) (he : e ∈ M.E) :
    Joined (M ＼ {e}) ∨ Joined (M ／ {e}) := by
  by_cases hc : Joined (M ／ {e})
  · exact .inr hc
  left
  unfold Joined at hc
  push Not at hc
  obtain ⟨Z,hz,x,hx,hxz,hn⟩ := hc
  obtain ⟨y,hy,hyz⟩ := not_subset.mp hn
  obtain ⟨A,ha,ea,⟨a,aa⟩,az⟩ := hz.through hm he hx hxz
  obtain ⟨B,hb,eb,⟨b,bb⟩,bz⟩ := hz.compl.through hm he hy hyz
  have jp : ∀ {T : Set α}, Cut (M ＼ {e}) T → a ∈ T → M.E \ {e} ⊆ T := by
    intro T ht hat
    have cr := cross_union ha hb ea eb aa.1 (fun ab => bz ⟨ab,aa.2⟩ (az aa)) hz az bz
    have dt := ht (delete_isCircuit_iff.mpr ⟨cr,disjoint_sdiff_left⟩) ⟨.inl aa.1,aa.2⟩ hat
    have hbt : b ∈ T := dt ⟨.inr bb.1,bb.2⟩
    suffices Cut M (insert e T) by
      have := hm this he (mem_insert _ _)
      grind
    intro R hr r hrr hrt
    by_cases er : e ∈ R
    · by_cases sub : R ⊆ {e}
      · grind
      obtain ⟨s,hs,hs'⟩ := not_subset.mp sub
      have rt := hr.contractElem_isCircuit (show R.Nontrivial from
        ⟨s,hs,e,er,by simpa using hs'⟩) er
      by_cases sz : s ∈ Z
      · have rz := hz rt ⟨hs,hs'⟩ sz
        have h := cross_union hr hb er eb hs (fun sb => bz ⟨sb,hs'⟩ sz) hz rz bz
        have := ht (delete_isCircuit_iff.mpr ⟨h,disjoint_sdiff_left⟩) ⟨.inr bb.1,bb.2⟩ hbt
        grind
      · have rz := hz.compl rt ⟨hs,hs'⟩ sz
        have h := cross_union ha hr ea er aa.1 (fun ar => rz ⟨ar,aa.2⟩ (az aa)) hz az rz
        have := ht (delete_isCircuit_iff.mpr ⟨h,disjoint_sdiff_left⟩) ⟨.inl aa.1,aa.2⟩ hat
        grind
    · have dr := (delete_isCircuit_iff (D := {e})).mpr ⟨hr,by simpa using er⟩
      exact (ht dr hrr ((mem_insert_iff.mp hrt).resolve_left (by grind))).trans (subset_insert _ _)
  intro T ht t hte htt
  by_cases h : a ∈ T
  · exact jp ht h
  · exact (jp ht.compl h hte htt).elim


def Lift (N M : Matroid α) : Prop :=
  ∀ ⦃C⦄, N.IsCircuit C → ∃ L, M.IsCircuit L ∧ C ⊆ L ∧ L ∩ N.E ⊆ C

lemma Lift.trans {N P : Matroid α} (h : Lift N M) (g : Lift M P) (hs : N.E ⊆ M.E) :
    Lift N P := by
  intro C hc
  obtain ⟨A,ha,ca,ac⟩ := h hc
  obtain ⟨L,hl,al,la⟩ := g ha
  exact ⟨L,hl,ca.trans al,by grind⟩

lemma delLift : Lift (M ＼ X) M :=
  fun C hc => ⟨C,hc.of_delete,Subset.rfl,inter_subset_left⟩

lemma conLift : Lift (M ／ X) M := by
  intro C hc
  obtain ⟨A,ha,ca,ac⟩ := hc.exists_subset_isCircuit_of_contract
  exact ⟨A,ha,ca,by rw [contract_ground]; grind⟩

set_option maxHeartbeats 800000 in
lemma Joined.trim (hm : Joined M) (hX : X.Finite) (hs : X ⊆ M.E) :
    ∃ N : Matroid α, N.E = M.E \ X ∧ Joined N ∧ Lift N M ∧ Lift N✶ M✶ := by
  induction X, hX using Set.Finite.induction_on generalizing M with
  | empty =>
    exact ⟨M, by simp, hm, fun C h => ⟨C,h,Subset.rfl,inter_subset_left⟩,
      fun C h => ⟨C,h,Subset.rfl,inter_subset_left⟩⟩
  | @insert x X hx hf ih =>
    obtain ⟨P,pe,pj,pl,pd⟩ : ∃ P : Matroid α, P.E = M.E \ {x} ∧ Joined P ∧
        Lift P M ∧ Lift P✶ M✶ := by
      rcases hm.step (hs (mem_insert x X)) with g|g
      · exact ⟨_,rfl,g,delLift,by rw [dual_delete]; exact conLift⟩
      · exact ⟨_,rfl,g,conLift,by rw [dual_contract]; exact delLift⟩
    obtain ⟨N,ne,nj,nl,nd⟩ := ih pj (by rw [pe]; grind)
    have sub : N.E ⊆ P.E := ne.subset.trans sdiff_subset
    exact ⟨N,by rw [ne,pe]; grind, nj,nl.trans pl sub, nd.trans pd (by simpa using sub)⟩

def RootBound (M : Matroid α) (e : α) (a : ℕ) : Prop :=
  ∀ ⦃C⦄, M.IsCircuit C → e ∈ C → C.ncard ≤ a+1

set_option maxHeartbeats 800000 in
lemma Lift.drop [M.Finite] {N : Matroid α} {a : ℕ} (hl : Lift N M)
    (hd : M.IsCocircuit D) (he : e ∈ D) (hn : D ∩ N.E ⊆ {e})
    (hb : RootBound M e a) : RootBound N e (a-1) := by
  intro C hc ec
  obtain ⟨L,hL,cl,lc⟩ := hl hc
  have ss : C ⊂ L := cl.ssubset_of_ne (by
    rintro rfl
    have := hc.subset_ground
    exact hL.inter_isCocircuit_ne_singleton (e := e) hd (by grind))
  have := ncard_lt_ncard ss hL.finite
  have := hb hL (cl ec)
  omega

set_option maxHeartbeats 800000 in
lemma Joined.pair (hm : Joined M) (he : e ∈ M.E) (hf : f ∈ M.E) (hne : f ≠ e) :
    (∃ C, M.IsCircuit C ∧ e ∈ C ∧ C.Nontrivial) ∧
    (∃ D, M.IsCocircuit D ∧ e ∈ D ∧ D.Nontrivial) := by
  have ex : ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C.Nontrivial := by
    by_contra h
    have ct : Cut M {e} := by
      intro C hc x hx hxe y hy
      obtain rfl : x = e := hxe
      exact Classical.byContradiction fun g => h ⟨C,hc,hx,y,hy,x,hx,g⟩
    exact hne (hm ct he rfl hf)
  obtain ⟨C,hc,ec,nt⟩ := ex
  obtain ⟨x,hx,ne⟩ := nt.exists_ne e
  obtain ⟨D,hd,hde⟩ := (hc.sdiff_singleton_indep hx).exists_isCocircuit_inter_eq_mem
    (show e ∈ C \ {x} from ⟨ec,Ne.symm ne⟩)
  have ed : e ∈ D := (hde.symm.subset rfl).1
  exact ⟨⟨C,hc,ec,nt⟩, D,hd,ed,(hc.isCocircuit_inter_nontrivial hd
    ⟨e,ec,ed⟩).mono inter_subset_right⟩



set_option maxHeartbeats 800000 in
lemma Joined.root [M.Finite] (hm : Joined M) (he : e ∈ M.E) {a b : ℕ}
    (ha : RootBound M e a) (hb : RootBound M✶ e b) :
    M.E.ncard ≤ a*b+1 ∧ (M.E.ncard = a*b+1 → 1 < M.E.ncard →
      (∀ ⦃C⦄, M.IsCircuit C → e ∈ C → C.ncard = a+1) ∧
      (∀ ⦃D⦄, M.IsCocircuit D → e ∈ D → D.ncard = b+1)) := by
  induction a using Nat.strong_induction_on generalizing M b with
  | h a ih =>
    by_cases sm : M.E.ncard ≤ 1
    · exact ⟨by omega,by omega⟩
    obtain ⟨f,hf,ne⟩ := (one_lt_ncard_iff_nontrivial_and_finite.mp (show 1 < M.E.ncard by omega)).1.exists_ne e
    obtain ⟨⟨C,hc,ec,ct⟩,⟨D,hd,ed,dt⟩⟩ := hm.pair he hf ne
    have pa : 0 < a := by
      have := one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨ct,hc.finite⟩
      have := ha hc ec
      omega
    have pb : 0 < b := by
      have := one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨dt,hd.finite⟩
      have := hb hd ed
      omega
    have aux : ∀ {R S}, M.IsCircuit R → e ∈ R → M.IsCocircuit S → e ∈ S →
        M.E.ncard + (a+1) + (b+1) ≤ a*b+1 + R.ncard + S.ncard := by
      intro R S hr er hs es
      have uf := hr.finite.union hs.finite
      have us : R ∪ S ⊆ M.E := union_subset hr.subset_ground (IsCocircuit.subset_ground hs)
      obtain ⟨N,hn,nj,nl,nd⟩ := hm.trim (uf.sdiff (t := {e})) (sdiff_subset.trans us)
      have : N.Finite := ⟨M.ground_finite.subset (hn.subset.trans sdiff_subset)⟩
      have np := (ih (a-1) (by omega) nj (show e ∈ N.E by rw [hn]; simp [he])
        (nl.drop hs es (by rw [hn]; grind) ha)
        (nd.drop hr.isCocircuit er (by rw [dual_ground,hn]; grind) hb)).1
      rw [hn] at np
      have t1 := ncard_sdiff_add_ncard_of_subset (sdiff_subset.trans us :
        (R ∪ S) \ {e} ⊆ M.E) M.ground_finite
      have t2 := ncard_sdiff_singleton_add_one (show e ∈ R ∪ S from .inl er) uf
      have t3 := ncard_union_add_ncard_inter R S hr.finite hs.finite
      have t4 := one_lt_ncard_iff_nontrivial_and_finite.mpr
        ⟨hr.isCocircuit_inter_nontrivial hs ⟨e,er,es⟩, hr.finite.inter_of_left S⟩
      have eq : (a-1)*(b-1)+a+b = a*b+1 := by
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pb.ne'
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
      omega
    refine ⟨?_,fun eq _ => ⟨?_,?_⟩⟩
    · have := aux hc ec hd ed
      have := ha hc ec
      have := hb hd ed
      omega
    · intro R hr er
      have := aux hr er hd ed
      have := ha hr er
      have := hb hd ed
      omega
    · intro S hs es
      have := aux hc ec hs es
      have := ha hc ec
      have := hb hs es
      omega




structure Block (M : Matroid α) (U : Set α) : Prop where
  sub : U ⊆ M.E
  ne : U.Nonempty
  cut : Cut M U
  conn : Joined (M ↾ U)

set_option maxHeartbeats 800000 in
lemma hasBlock (he : e ∈ M.E) : ∃ U, Block M U ∧ e ∈ U := by
  let U := {z | z ∈ M.E ∧ ∀ T, Cut M T → e ∈ T → z ∈ T}
  have eu : e ∈ U := ⟨he,fun _ _ h => h⟩
  have su : U ⊆ M.E := fun _ h => h.1
  have cu : Cut M U := by
    intro C hc x hx hu y hy
    exact ⟨hc.subset_ground hy,fun T ht et => ht hc hx (hu.2 T ht et) hy⟩
  refine ⟨U,⟨su,⟨e,eu⟩,cu,?_⟩,eu⟩
  have aux : ∀ {T : Set α}, Cut (M ↾ U) T → e ∈ T → U ⊆ T := by
    intro T ht et
    have k : Cut M (T ∩ U) := by
      intro A ha z hz hzu
      have s := cu ha hz hzu.2
      exact subset_inter (ht (ha.isCircuit_restrict_of_subset s) hz hzu.1) s
    exact fun _ h => (h.2 _ k ⟨et,eu⟩).1
  intro T ht x hx xt
  by_cases et : e ∈ T
  · exact aux ht et
  exact (aux ht.compl et hx xt).elim

lemma Block.eq (h : Block M U) (g : Block M X) (hu : e ∈ U) (hx : e ∈ X) : U = X := by
  have aux : ∀ {A B}, Block M A → Block M B → e ∈ A → e ∈ B → A ⊆ B := by
    intro A B a b ea eb
    exact a.conn (X := B) (fun _ h => b.cut ((restrict_isCircuit_iff a.sub).mp h).1) ea eb
  exact Subset.antisymm (aux h g hu hx) (aux g h hx hu)

noncomputable def blocks (M : Matroid α) [M.Finite] : Finset (Set α) :=
  (show {U | Block M U}.Finite from M.ground_finite.powerset.subset
    (fun _ h => (show Block M _ from h).sub)).toFinset

lemma mem_blocks [M.Finite] : U ∈ blocks M ↔ Block M U := by
  exact Set.Finite.mem_toFinset _

lemma blocks_disj [M.Finite] : (blocks M : Set (Set α)).PairwiseDisjoint id := by
  intro A ha B hb ne
  exact disjoint_left.mpr fun x xa xb => ne ((mem_blocks.mp ha).eq (mem_blocks.mp hb) xa xb)

lemma blocks_all [M.Finite] : (⋃ U ∈ blocks M, U) = M.E := by
  ext x
  simp only [mem_iUnion,mem_blocks]
  exact ⟨fun ⟨_,h,hx⟩ => h.sub hx,fun h => by obtain ⟨U,hu,hx⟩ := hasBlock h; exact ⟨U,hu,hx⟩⟩

variable {A P Q R S : Set α}
structure Tr (M : Matroid α) (C A P : Set α) : Prop where
  arc : (M ／ C).IsCircuit A
  sub : P ⊆ C
  cir : M.IsCircuit (A ∪ P)

lemma Tr.out (h : Tr M C A P) : A ⊆ M.E \ C := h.arc.subset_ground

set_option maxHeartbeats 800000 in
lemma Tr.uniq (h : Tr M C A P) (k : Tr M C A Q) (hc : M.IsCircuit C)
    (hy : y ∈ C) (yp : y ∉ P) (yq : y ∉ Q) : P = Q := by
  obtain ⟨e,ea⟩ := h.arc.nonempty
  have hi := ((hc.sdiff_singleton_isBasis hy).contract_indep_iff.mp
    (h.arc.sdiff_singleton_indep ea)).1
  have ps := h.sub
  have qs := k.sub
  have u := h.cir.eq_fundCircuit_of_subset (e := e) hi (by grind)
  have v := k.cir.eq_fundCircuit_of_subset (e := e) hi (by grind)
  have eq := u.trans v.symm
  have := h.out
  ext w
  have m : w ∈ A ∪ P ↔ w ∈ A ∪ Q := by rw [eq]
  simp only [mem_union] at m
  grind

set_option maxHeartbeats 800000 in
lemma trace_at (hc : M.IsCircuit C) (ha : (M ／ C).IsCircuit A) (hy : y ∈ C) :
    ∃ P, Tr M C A P ∧ y ∉ P := by
  have h := ((hc.sdiff_singleton_isBasis hy).contract_dep_iff.mp ha.dep).1
  obtain ⟨L,ls,hl⟩ := h.exists_isCircuit_subset
  have ao : A ⊆ M.E \ C := ha.subset_ground
  have n : ¬ L ⊆ C := fun lc => hl.not_indep ((hc.sdiff_singleton_indep hy).subset (by grind))
  obtain ⟨K,ks,hk⟩ := (hl.contract_dep_of_not_subset n).exists_isCircuit_subset
  have eq := hk.eq_of_subset_isCircuit ha (by grind)
  refine ⟨L ∩ C,⟨ha,inter_subset_right,?_⟩,by grind⟩
  rwa [show A ∪ L ∩ C = L by grind]

set_option maxHeartbeats 800000 in
lemma Tr.flip (h : Tr M C A P) (hc : M.IsCircuit C)
    (xp : x ∈ P) (hy : y ∈ C) (yp : y ∉ P) :
    ∃ Q, Tr M C A Q ∧ y ∈ Q ∧ x ∉ Q ∧ C ⊆ P ∪ Q := by
  obtain ⟨Q,k,xq⟩ := trace_at hc h.arc (h.sub xp)
  have t : C ⊆ P ∪ Q := by
    intro z hz
    by_contra nz
    have := h.uniq k hc hz (by grind) (by grind)
    grind
  exact ⟨Q,k,(t hy).resolve_left yp,xq,t⟩

def Hit (M : Matroid α) (C U : Set α) (x y : α) (A : Set α) : Prop :=
  A ⊆ U ∧ ∃ P, Tr M C A P ∧ x ∈ P ∧ y ∉ P

lemma Hit.rev (h : Hit M C U x y A) (hc : M.IsCircuit C) (hy : y ∈ C) :
    Hit M C U y x A := by
  obtain ⟨s,P,p,xp,yp⟩ := h
  obtain ⟨Q,q,yq,xq,_⟩ := p.flip hc xp hy yp
  exact ⟨s,Q,q,yq,xq⟩

def Long (M : Matroid α) (C : Set α) : Prop :=
  M.IsCircuit C ∧ ∀ ⦃L⦄, M.IsCircuit L → L.ncard ≤ C.ncard

lemma Tr.size [M.Finite] (h : Tr M C A P) (hc : Long M C) :
    A.ncard + P.ncard ≤ C.ncard := by
  have hd : Disjoint A P := disjoint_left.mpr fun z za zp => (h.out za).2 (h.sub zp)
  simpa only [ncard_union_eq hd h.arc.finite (hc.1.finite.subset h.sub)] using hc.2 h.cir

set_option maxHeartbeats 800000 in
lemma Tr.lower [M.Finite] (h : Tr M C A P) (hc : Long M C)
    (xp : x ∈ P) (hy : y ∈ C) (yp : y ∉ P) :
    A.ncard ≤ P.ncard ∧ (P.ncard ≤ A.ncard → Tr M C A (C \ P)) := by
  obtain ⟨Q,q,yq,xq,t⟩ := h.flip hc.1 xp hy yp
  have qs := q.size hc
  have sub : C \ P ⊆ Q := fun z hz => (t hz.1).resolve_left hz.2
  have qf := hc.1.finite.subset q.sub
  have := ncard_le_ncard sub qf
  have := ncard_sdiff_add_ncard_of_subset h.sub hc.1.finite
  refine ⟨by omega,fun g => ?_⟩
  rwa [Set.eq_of_subset_of_ncard_le sub (by omega) qf]

lemma Hit.half [M.Finite] (h : Hit M C U x y A) (hc : Long M C) (hy : y ∈ C) :
    2*A.ncard ≤ C.ncard := by
  obtain ⟨_,P,p,xp,yp⟩ := h
  have := (p.lower hc xp hy yp).1
  have := p.size hc
  omega


noncomputable def port (M : Matroid α) (C U : Set α) (x y : α) :=
  (M ／ (C \ {x,y})) ↾ (insert x U)

structure Link (M : Matroid α) (C U : Set α) (x y : α) : Prop where
  c : M.IsCircuit C
  u : Block (M ／ C) U
  xc : x ∈ C
  yc : y ∈ C
  xy : x ≠ y

namespace Link
variable (h : Link M C U x y)
include h

lemma out : U ⊆ M.E \ C := h.u.sub
lemma xu : x ∉ U := fun a => (h.out a).2 h.xc
lemma sub : insert x U ⊆ (M ／ (C \ {x,y})).E := by
  have := h.out
  have := h.c.subset_ground h.xc
  rw [contract_ground]; grind

set_option maxHeartbeats 800000 in
lemma ind (s : A ⊆ U) :
    (port M C U x y).Indep (insert x A) ↔ (M ／ C).Indep A := by
  have xo := h.xu
  have ao := s.trans h.out
  have xy := h.xy
  have xc := h.xc
  have hi := h.c.ssubset_indep (show C \ {x,y} ⊂ C from ⟨sdiff_subset,by grind⟩)
  rw [port,restrict_indep_iff,hi.contract_indep_iff,
    (h.c.sdiff_singleton_isBasis h.yc).contract_indep_iff,
    show insert x A ∪ (C \ {x,y}) = A ∪ (C \ {y}) by grind]
  simp only [Set.disjoint_left]
  grind

lemma pc : (port M C U x y) ／ {x} = (M ／ C) ↾ U := by
  have xo := h.xu
  have ix : (port M C U x y).Indep {x} := by simpa using (h.ind (empty_subset U)).mpr (empty_indep _)
  apply Matroid.ext_indep (by simp [port,xo])
  intro I hi
  have si : I ⊆ U := by simpa [port,xo] using hi
  rw [ix.contract_indep_iff,restrict_indep_iff,union_singleton,h.ind si]
  simp [si,show x ∉ I from fun z => xo (si z)]

set_option maxHeartbeats 800000 in
lemma hit (hc : (port M C U x y).IsCircuit R) (xr : x ∈ R) :
    Hit M C U x y (R \ {x}) := by
  have rs : R ⊆ insert x U := hc.subset_ground
  have hi : (port M C U x y).Indep {x} := by simpa using (h.ind (empty_subset U)).mpr (empty_indep _)
  have nt : R.Nontrivial := by
    rw [nontrivial_iff_ne_singleton xr]
    exact fun eq => hc.not_indep (eq.symm ▸ hi)
  have hr := hc.contractElem_isCircuit nt xr
  rw [h.pc,restrict_isCircuit_iff h.u.sub] at hr
  obtain ⟨L,hl,rl,ls⟩ := ((restrict_isCircuit_iff h.sub).mp hc).1.exists_subset_isCircuit_of_contract
  have xo := h.xu
  have yc := h.yc
  have xy := h.xy
  have ao := h.out
  have xc := h.xc
  exact ⟨hr.2,L ∩ C,⟨hr.1,inter_subset_right,by rwa [show R \ {x} ∪ L ∩ C = L by grind]⟩,
    ⟨rl xr,h.xc⟩,by grind⟩

set_option maxHeartbeats 800000 in
lemma of_hit (g : Hit M C U x y A) : (port M C U x y).IsCircuit (insert x A) := by
  obtain ⟨s,P,t,xp,yp⟩ := g
  have ps := t.sub
  have xo := h.xu
  have ao := s.trans h.out
  have xc := h.xc
  have xy := h.xy
  obtain ⟨L,ls,lc,xl⟩ := contract_piece t.cir (show x ∈ A ∪ P from Or.inr xp)
    (show x ∉ C \ {x,y} by simp)
  have li : L ⊆ insert x A := by
    intro b hb
    have := ls hb
    simp only [mem_union,mem_sdiff,mem_insert_iff,mem_singleton_iff] at this ⊢
    grind
  have pl : (port M C U x y).IsCircuit L :=
    lc.isCircuit_restrict_of_subset (li.trans (insert_subset_insert s))
  have ah := h.hit pl xl
  obtain ⟨_,Q,q,_⟩ := ah
  have eq := q.arc.eq_of_subset_isCircuit t.arc (by grind)
  rwa [show insert x A = L by grind]

set_option maxHeartbeats 800000 in
lemma join (g : Hit M C U x y A) : Joined (port M C U x y) := by
  have aj := h.of_hit g
  obtain ⟨_,p,t,_⟩ := g
  obtain ⟨z,za⟩ := t.arc.nonempty
  have xo := h.xu
  have anu : A ⊆ U := by
    have := aj.subset_ground
    have zc := t.out
    have xc := h.xc
    change insert x A ⊆ insert x U at this
    grind
  have jj : Joined ((port M C U x y) ／ {x}) := h.pc.symm ▸ h.u.conn
  have aux : ∀ {T}, Cut (port M C U x y) T → x ∈ T → insert x U ⊆ T := by
    intro T k xt
    have k' : Cut ((port M C U x y) ／ {x}) T := by
      intro L lc a al at'
      obtain ⟨J,jc,lj,_⟩ := lc.exists_subset_isCircuit_of_contract
      exact lj.trans (k jc (lj al) at')
    have zt := k aj (mem_insert x A) xt (mem_insert_of_mem _ za)
    have us : U ⊆ ((port M C U x y) ／ {x}).E := by simp [port,xo]
    exact insert_subset xt (us.trans (jj k' (us (anu za)) zt))
  intro T k a ae at'
  by_cases xt : x ∈ T
  · exact aux k xt
  exact (aux k.compl xt ae at').elim

end Link



lemma maxSub {p : Set α → Prop} (hf : U.Finite) (hs : ∀ A, p A → A ⊆ U)
    (ex : ∃ A, p A) :
    ∃ A, p A ∧ ∀ B, p B → B.ncard ≤ A.ncard :=
  Set.exists_max_image {A | p A} Set.ncard
    (hf.powerset.subset fun A h => hs A h) ex

def Pack (M : Matroid α) (C U : Set α) (x y : α) (T : Set α) : Prop :=
  T ⊆ U ∧ ∃ S ⊆ U, (M ／ C).Indep S ∧ Disjoint T S ∧
    ∀ t ∈ T, ∃ A, Hit M C U x y A ∧ A ⊆ insert t S

lemma packMax [M.Finite] (hu : Block (M ／ C) U) (x y : α) :
    ∃ T, Pack M C U x y T ∧ ∀ V, Pack M C U x y V → V.ncard ≤ T.ncard :=
  maxSub ((M ／ C).ground_finite.subset hu.sub) (fun _ h => h.1)
    ⟨∅,empty_subset _,∅,empty_subset _,empty_indep _,by simp⟩

lemma coc_base (hd : M.IsCocircuit D) (ed : e ∈ D) :
    ∃ B, M.IsBase B ∧ e ∈ B ∧ D ∩ B = {e} := by
  obtain ⟨B,b,ds⟩ := (hd.sdiff_singleton_indep ed).exists_isBase_superset
  have eb : e ∉ B := fun eb => hd.not_indep (b.indep.subset (by grind))
  have he := IsCocircuit.subset_ground hd ed
  exact ⟨_,(dual_isBase_iff'.mp b).1,⟨he,eb⟩,by grind⟩

lemma orth (h : M.IsCircuit C) (g : M.IsCocircuit D) (ec : e ∈ C) (ed : e ∈ D) :
    ∃ f, f ∈ C ∧ f ∈ D ∧ f ≠ e := by
  obtain ⟨f,hf,ne⟩ := (h.isCocircuit_inter_nontrivial g ⟨e,ec,ed⟩).exists_ne e
  exact ⟨f,hf.1,hf.2,ne⟩

set_option maxHeartbeats 800000 in
lemma Link.pack (h : Link M C U x y)
    (hd : (port M C U x y).IsCocircuit D) (xd : x ∈ D) :
    Pack M C U x y (D \ {x}) := by
  obtain ⟨B,b,xb,eq⟩ := coc_base hd xd
  have ds : D ⊆ insert x U := IsCocircuit.subset_ground hd
  have bs : B ⊆ insert x U := b.subset_ground
  have sub : B \ {x} ⊆ U := by grind
  have ex := eq.subset
  refine ⟨by grind,B \ {x},sub,(h.ind sub).mp (by rw [insert_sdiff_singleton,insert_eq_of_mem xb]; exact b.indep),disjoint_left.mpr (by grind),?_⟩
  intro t ht
  have tb : t ∉ B := by grind
  have tc := b.fundCircuit_isCircuit (IsCocircuit.subset_ground hd ht.1) tb
  have ts := (port M C U x y).fundCircuit_subset_insert t B
  obtain ⟨f,hf,fd,ne⟩ := orth tc hd (mem_fundCircuit _ _ _) ht.1
  have fx : f = x := by grind
  subst f
  exact ⟨_,h.hit tc hf,by grind⟩

set_option maxHeartbeats 800000 in
lemma Link.root [M.Finite] (h : Link M C U x y)
    (g : Hit M C U x y A) {b : ℕ}
    (maxa : ∀ S, Hit M C U x y S → S.ncard ≤ A.ncard)
    (maxb : ∀ T, Pack M C U x y T → T.ncard ≤ b) :
    U.ncard ≤ A.ncard*b ∧ (U.ncard = A.ncard*b →
      (∀ S, Hit M C U x y S → S.ncard = A.ncard) ∧
      (∀ D, (port M C U x y).IsCocircuit D → x ∈ D → D.ncard = b+1)) := by
  have uf := (M ／ C).ground_finite.subset h.u.sub
  have fin : (port M C U x y).Finite := ⟨uf.insert _⟩
  have e : (port M C U x y).E.ncard = U.ncard+1 := ncard_insert_of_notMem h.xu uf
  have xE : x ∈ (port M C U x y).E := mem_insert _ _
  have p := (h.join g).root xE (a := A.ncard) (b := b) (by
    intro R r xr
    have := maxa _ (h.hit r xr)
    have := ncard_sdiff_singleton_add_one xr r.finite
    omega) (by
    intro D d xd
    have := maxb _ (h.pack d xd)
    have := ncard_sdiff_singleton_add_one xd d.finite
    omega)
  have := (ncard_pos uf).mpr h.u.ne
  refine ⟨by omega,fun eq => ?_⟩
  obtain ⟨r,s⟩ := p.2 (by omega) (by omega)
  refine ⟨fun S hs => ?_,fun _ hd xd => s hd xd⟩
  have q := r (h.of_hit hs) (mem_insert _ _)
  rwa [ncard_insert_of_notMem (show x ∉ S from fun a => h.xu (hs.1 a))
    (uf.subset hs.1),Nat.add_right_cancel_iff] at q



set_option maxHeartbeats 800000 in
lemma blockCombine {ι : Type} {s : Finset ι} {u t : ι → Set α}
    (hu : ∀ i ∈ s, Block M (u i)) (hd : Set.PairwiseDisjoint (s : Set ι) u)
    (ht : ∀ i ∈ s, t i ⊆ u i) (hi : ∀ i ∈ s, M.Indep (t i)) :
    M.Indep (⋃ i ∈ s, t i) := by
  apply (indep_iff_forall_subset_not_isCircuit
    (iUnion₂_subset fun i h => (ht i h).trans (hu i h).sub)).mpr
  intro A sub ha
  obtain ⟨a,aa⟩ := ha.nonempty
  obtain ⟨i,si,ai⟩ := mem_iUnion₂.mp (sub aa)
  have au := (hu i si).cut ha aa (ht i si ai)
  apply ha.not_indep
  apply (hi i si).subset
  intro b ba
  obtain ⟨j,sj,bj⟩ := mem_iUnion₂.mp (sub ba)
  have eq : i = j := by
    by_contra ne
    exact disjoint_left.mp (hd si sj ne) (au ba) (ht j sj bj)
  rwa [eq]

lemma sum_card {ι : Type} {s : Finset ι} {t : ι → Set α}
    (hf : ∀ i ∈ s, (t i).Finite) (hd : (s : Set ι).PairwiseDisjoint t) :
    (∑ i ∈ s, (t i).ncard) = (⋃ i ∈ s, t i).ncard := by
  classical
  have tt := (s.finite_toSet.ncard_biUnion hf hd).symm
  rw [finsum_mem_eq_finite_toFinset_sum _ s.finite_toSet] at tt
  simpa using tt

set_option maxHeartbeats 800000 in
lemma pack_sum [M.Finite] {d : ℕ} (hc : M.IsCircuit C)
    (hd : ∀ ⦃K⦄, M.IsCocircuit K → K.ncard ≤ d+2)
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    {T : Set α → Set α} (ht : ∀ U ∈ blocks (M ／ C), Pack M C U x y (T U)) :
    ∑ U ∈ blocks (M ／ C), (T U).ncard ≤ d := by
  classical
  let bs := blocks (M ／ C)
  choose! S ss si sd sh using fun U h => (ht U h).2
  have ib := blockCombine (M := M ／ C) (s := bs) (u := id) (t := S)
    (fun _ h => mem_blocks.mp h) blocks_disj ss si
  have bi := ((hc.sdiff_singleton_isBasis hy).contract_indep_iff.mp ib).1
  obtain ⟨K,k,ki⟩ := bi.exists_isCocircuit_inter_eq_mem (e := x) (Or.inr ⟨hx,ne⟩)
  have xk := (ki.symm.subset rfl).1
  obtain ⟨z,zc,zk,zx⟩ := orth hc k hx xk
  have yk : y ∈ K := by
    by_contra yn
    exact zx (ki.subset ⟨zk,.inr ⟨zc,fun ey => yn ((show z = y from ey) ▸ zk)⟩⟩)
  have all : (⋃ U ∈ bs, T U) ⊆ K \ {x,y} := by
    intro t tm
    obtain ⟨U,bu,tu⟩ := mem_iUnion₂.mp tm
    have tc := ((mem_blocks.mp bu).sub ((ht U bu).1 tu)).2
    obtain ⟨A,⟨au,P,p,xp,yp⟩,sa⟩ := sh U bu t tu
    obtain ⟨w,wp,wk,wx⟩ := orth p.cir k (Or.inr xp) xk
    have wo : w ∉ (⋃ U ∈ bs, S U) ∪ (C \ {y}) := fun m => wx (ki.subset ⟨wk,m⟩)
    have wa := wp.resolve_right fun h => wo (.inr ⟨p.sub h,fun eq => yp ((show w = y from eq) ▸ h)⟩)
    have wt := (mem_insert_iff.mp (sa wa)).resolve_right fun h => wo (.inl (mem_iUnion₂.mpr ⟨U,bu,h⟩))
    exact ⟨wt ▸ wk,fun m => tc ((insert_subset hx (singleton_subset_iff.mpr hy)) m)⟩
  have kf := k.isCircuit.finite
  have sub : ({x,y} : Set α) ⊆ K := insert_subset xk (singleton_subset_iff.mpr yk)
  have card := ncard_sdiff_add_ncard_of_subset sub kf
  rw [ncard_pair ne] at card
  have kle := hd k
  have tf : ∀ U ∈ bs, (T U).Finite := fun U h =>
    (M ／ C).ground_finite.subset ((ht U h).1.trans (mem_blocks.mp h).sub)
  have td : (bs : Set (Set α)).PairwiseDisjoint T :=
    fun U h V g f => (blocks_disj h g f).mono (ht U h).1 (ht V g).1
  rw [sum_card tf td]
  have := ncard_le_ncard all kf.sdiff
  omega


structure Fan (M : Matroid α) (C D : Set α) (u a p : α → Set α) : Prop where
  c : Long M C
  dc : D ⊆ C
  nt : D.Nontrivial
  bl : ∀ i ∈ D, Block (M ／ C) (u i)
  inj : InjOn u D
  tr : ∀ i ∈ D, Tr M C (a i) (p i)
  au : ∀ i ∈ D, a i ⊆ u i
  own : ∀ i ∈ D, i ∈ p i
  excl : ∀ i ∈ D, ∀ j ∈ D, j ∈ p i → j = i

def petals (D : Set α) (a : α → Set α) := ⋃ i ∈ D, a i

namespace Fan
variable {u a p : α → Set α} (g : Fan M C D u a p) {i j z : α}
include g

lemma outside (hx : x ∈ petals D a) : x ∉ C := by
  obtain ⟨k,kd,kx⟩ := mem_iUnion₂.mp hx
  exact ((g.tr k kd).out kx).2

lemma index (hi : i ∈ D) (hj : j ∈ D) (hx : x ∈ a i) (hu : x ∈ u j) : i = j :=
  g.inj hi hj ((g.bl i hi).eq (g.bl j hj) (g.au i hi hx) hu)

lemma index' (hi : i ∈ D) (hj : j ∈ D) (hx : x ∈ a i) (hy : x ∈ a j) : i = j :=
  g.index hi hj hx (g.au j hj hy)

set_option maxHeartbeats 800000 in
lemma whole (hr : M.IsCircuit R) (rs : R ⊆ C ∪ petals D a)
    (hi : i ∈ D) (hx : x ∈ a i) (xr : x ∈ R) : a i ⊆ R := by
  obtain ⟨L,ls,lc,xl⟩ := contract_piece hr xr ((g.tr i hi).out hx).2
  have lu := (g.bl i hi).cut lc xl (g.au i hi hx)
  have la : L ⊆ a i := by
    intro z zl
    obtain ⟨j,jd,ja⟩ := mem_iUnion₂.mp ((rs (ls zl).1).resolve_left (ls zl).2)
    rwa [← g.index jd hi ja (lu zl)]
  rw [← lc.eq_of_subset_isCircuit (g.tr i hi).arc la]
  exact ls.trans sdiff_subset

-- 若一个回路使用第 i 块而避开 i，其他各块的支撑必须覆盖缺失的坐标。
set_option maxHeartbeats 800000 in
lemma cover [M.Finite] (hr : M.IsCircuit R) (rs : R ⊆ C ∪ petals D a)
    (hi : i ∈ D) (ir : i ∉ R) (hx : x ∈ a i) (xr : x ∈ R)
    (hz : z ∈ C) (zr : z ∉ R) : ∃ j ∈ D, z ∈ p j ∧ a j ⊆ R := by
  classical
  by_contra! hn
  let F := (g.c.1.finite.subset g.dc).toFinset
  have fm : ∀ k, k ∈ F ↔ k ∈ D := fun _ => Set.Finite.mem_toFinset _
  have : Nonempty α := ⟨x⟩
  choose! t ht using fun k h => (g.tr k h).arc.nonempty
  let w := fun j => a j \ {t j}
  have ib : (M ／ C).Indep (⋃ j ∈ F, w j) :=
    blockCombine (s := F) (u := u) (fun j h => g.bl j ((fm j).mp h))
      (by
        intro j hj k hk ne
        have jd := (fm j).mp hj
        have kd := (fm k).mp hk
        exact disjoint_left.mpr fun l lj lk =>
          ne (g.inj jd kd ((g.bl j jd).eq (g.bl k kd) lj lk)))
      (fun j h => sdiff_subset.trans (g.au j ((fm j).mp h)))
      (fun j h => (g.tr j ((fm j).mp h)).arc.sdiff_singleton_indep (ht j ((fm j).mp h)))
  have hd := g.whole hr rs hi hx xr
  have zi : z ∉ p i := fun q => hn i hi q hd
  have ii := ((g.c.1.sdiff_singleton_isBasis hz).contract_indep_iff.mp ib).1
  obtain ⟨K,hk,eq⟩ := ii.exists_isCocircuit_inter_eq_mem
    (e := i) (.inr ⟨g.dc hi,show i ≠ z from fun e => zi (e ▸ g.own i hi)⟩)
  have ik := (eq.symm.subset rfl).1
  have kC : ∀ {y}, y ∈ K → y ∈ C → y ≠ z → y = i :=
    fun yk yc yn => eq.subset ⟨yk,.inr ⟨yc,yn⟩⟩
  have kA : ∀ {j y}, j ∈ D → y ∈ K → y ∈ a j → y = t j := by
    intro j y jd yk ya
    by_contra yn
    have yi : y = i := eq.subset ⟨yk,.inl (mem_iUnion₂.mpr ⟨j,(fm j).mpr jd,ya,yn⟩)⟩
    exact ((g.tr j jd).out ya).2 (yi.symm ▸ g.dc hi)
  obtain ⟨b,bp,bk,bi⟩ := orth (g.tr i hi).cir hk (Or.inr (g.own i hi)) ik
  have ba := bp.resolve_right fun q => bi (kC bk ((g.tr i hi).sub q) (by grind))
  obtain ⟨y,yr,yk,yb⟩ := orth hr hk (hd ba) bk
  have fl := (rs yr).resolve_left fun yc => ir ((kC yk yc (by grind)) ▸ yr)
  obtain ⟨j,jd,ya⟩ := mem_iUnion₂.mp fl
  have ji : j ≠ i := by
    rintro rfl
    exact yb ((kA jd yk ya).trans (kA jd bk ba).symm)
  obtain ⟨l,lp,lk,ly⟩ := orth (g.tr j jd).cir hk (Or.inl ya) yk
  have pq := lp.resolve_left fun m => ly ((kA jd lk m).trans (kA jd yk ya).symm)
  have lz : l ≠ z := by
    rintro rfl
    exact hn j jd pq (g.whole hr rs jd ya yr)
  have li := kC lk ((g.tr j jd).sub pq) lz
  exact ji (g.excl j jd i hi (li ▸ pq)).symm



lemma full [M.Finite] (hr : M.IsCircuit R) (rs : R ⊆ C ∪ petals D a)
    (hi : i ∈ D) (ir : i ∉ R) (hx : x ∈ a i) (xr : x ∈ R)
    (hj : j ∈ D) (jr : j ∉ R) : a j ⊆ R := by
  obtain ⟨k,kd,kp,kr⟩ := g.cover hr rs hi ir hx xr (g.dc hj) jr
  rwa [g.excl k kd j hj kp]

lemma pet (hi : i ∈ D) : a i ⊆ petals D a :=
  fun _ h => mem_iUnion₂.mpr ⟨i,hi,h⟩

set_option maxHeartbeats 800000 in
lemma dep : M.Dep ((C \ D) ∪ petals D a) := by
  have ce := g.c.1.subset_ground
  refine ⟨fun h => ?_,union_subset (sdiff_subset.trans ce)
    (iUnion₂_subset fun i hi => (g.tr i hi).out.trans sdiff_subset)⟩
  obtain ⟨i,hi⟩ := g.nt.nonempty
  obtain ⟨x,hx⟩ := (g.tr i hi).arc.nonempty
  obtain ⟨K,hk,ke⟩ := h.exists_isCocircuit_inter_eq_mem (e := x) (.inr (g.pet hi hx))
  have xk := (ke.symm.subset rfl).1
  have xn := g.outside (g.pet hi hx)
  have kc : ∀ z ∈ C, z ∈ K → z ∈ D := by
    intro z zc zk
    by_contra zn
    have zx : z = x := ke.subset ⟨zk,.inl ⟨zc,zn⟩⟩
    exact xn (zx ▸ zc)
  obtain ⟨b,bp,bk,bx⟩ := orth (g.tr i hi).cir hk (.inl hx) xk
  have bi := bp.resolve_left fun m => bx (ke.subset ⟨bk,.inr (g.pet hi m)⟩)
  have bc := (g.tr i hi).sub bi
  have be := g.excl i hi b (kc b bc bk) bi
  subst b
  obtain ⟨j,jc,jk,ji⟩ := orth g.c.1 hk bc bk
  have jd := kc j jc jk
  obtain ⟨l,lp,lk,lj⟩ := orth (g.tr j jd).cir hk (.inr (g.own j jd)) jk
  rcases lp with la|la
  · have lx : l = x := ke.subset ⟨lk,.inr (g.pet jd la)⟩
    exact ji (g.index' jd hi la (lx.symm ▸ hx))
  exact lj (g.excl j jd l (kc l ((g.tr j jd).sub la) lk) la)

set_option maxHeartbeats 800000 in
lemma total [M.Finite] : (petals D a).ncard ≤ C.ncard ∧
    ((petals D a).ncard = C.ncard → M.IsCircuit (petals D a)) := by
  obtain ⟨R,rs,hr⟩ := g.dep.exists_isCircuit_subset
  obtain ⟨j,jd⟩ := g.nt.nonempty
  have dn : ∀ i ∈ D, i ∉ R := fun i hi r =>
    ((rs r).elim (fun m => m.2 hi) (fun m => g.outside m (g.dc hi)))
  have rc : ¬ R ⊆ C := fun m => dn j jd ((hr.eq_of_subset_isCircuit g.c.1 m).symm.subset (g.dc jd))
  obtain ⟨x,xr,xn⟩ := not_subset.mp rc
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp ((rs xr).resolve_left (fun a => xn a.1))
  have sr : petals D a ⊆ R := iUnion₂_subset fun k hk =>
    g.full hr (rs.trans (union_subset_union sdiff_subset Subset.rfl)) hi (dn i hi) hx xr hk (dn k hk)
  have le := g.c.2 hr
  exact ⟨(ncard_le_ncard sr hr.finite).trans le,fun eq => by
    rwa [eq_of_subset_of_ncard_le sr (by omega) hr.finite]⟩

set_option maxHeartbeats 800000 in
lemma exchange [M.Finite] (hf : M.IsCircuit (petals D a)) (hi : i ∈ D) :
    M.IsCircuit ((petals D a \ a i) ∪ p i) := by
  obtain ⟨j,jd,ji⟩ := g.nt.exists_ne i
  obtain ⟨y,ya⟩ := (g.tr j jd).arc.nonempty
  obtain ⟨x,xa⟩ := (g.tr i hi).arc.nonempty
  have ps := (g.tr i hi).sub
  have jf := g.pet jd ya
  have yn : y ∉ a i ∪ p i :=
    fun m => m.elim (fun b => ji (g.index' jd hi ya b)) (fun b => g.outside jf (ps b))
  obtain ⟨L,ls,hl,yl⟩ := hf.strong_elimination (g.tr i hi).cir (g.pet hi xa) (.inl xa) jf yn
  have af := g.pet hi
  have lu : L ⊆ C ∪ petals D a := by grind
  have xp : x ∉ L := fun h => (ls h).2 rfl
  have aln : ∀ z ∈ a i, z ∉ L := fun z za zl => xp (g.whole hl lu hi za zl xa)
  have lp : ∀ z ∈ L, z ∈ C → z ∈ p i := by
    intro z zl zc
    have zf : z ∉ petals D a := fun m => g.outside m zc
    grind
  have ld : ∀ k ∈ D, k ∈ L → k = i := fun k h l => g.excl i hi k h (lp k l (g.dc h))
  have ad : petals D a \ a i ⊆ L := by
    intro z zz
    obtain ⟨k,kd,za⟩ := mem_iUnion₂.mp zz.1
    exact g.full hl lu jd (fun l => ji (ld j jd l)) ya yl kd
      (fun l => zz.2 ((ld k kd l) ▸ za)) za
  have il : i ∈ L := by
    by_contra q
    exact xp (g.full hl lu jd (fun l => ji (ld j jd l)) ya yl hi q xa)
  obtain ⟨W,ws,hw,iw⟩ := hl.strong_elimination hf yl jf il (fun q => g.outside q (g.dc hi))
  have wu : W ⊆ C ∪ petals D a := by grind
  have wd : ∀ k ∈ D, k ∈ W → k = i :=
    fun k h w => ld k h ((ws w).1.resolve_right (fun q => g.outside q (g.dc h)))
  have sub : W ⊆ a i ∪ p i := by
    intro z zw
    by_cases zc : z ∈ C
    · exact .inr (lp z ((ws zw).1.resolve_right (fun q => g.outside q zc)) zc)
    obtain ⟨k,kd,ka⟩ := mem_iUnion₂.mp ((wu zw).resolve_left zc)
    by_cases ki : k = i
    · exact .inl (ki ▸ ka)
    exact ((ws (g.full hw wu kd (fun m => ki (wd k kd m)) ka zw jd
      (fun m => ji (wd j jd m)) ya)).2 rfl).elim
  have eq := hw.eq_of_subset_isCircuit (g.tr i hi).cir sub
  have pl : p i ⊆ L := fun z m =>
    (ws (eq.symm.subset (.inr m))).1.resolve_right (fun q => g.outside q (ps m))
  have sl : L ⊆ (petals D a \ a i) ∪ p i := by
    intro z zl
    exact (lu zl).elim (fun c => .inr (lp z zl c)) (fun f => .inl ⟨f,fun a => aln z a zl⟩)
  rwa [← Subset.antisymm sl (union_subset ad pl)]

set_option maxHeartbeats 800000 in
lemma equal [M.Finite] (he : (petals D a).ncard = C.ncard) (hi : i ∈ D) :
    (p i).ncard = (a i).ncard ∧ Tr M C (a i) (C \ p i) := by
  have hf := g.total.2 he
  have le := g.c.2 (g.exchange hf hi)
  have dp : Disjoint (petals D a \ a i) (p i) :=
    disjoint_left.mpr fun z m n => g.outside m.1 ((g.tr i hi).sub n)
  rw [ncard_union_eq dp hf.finite.sdiff (g.c.1.finite.subset (g.tr i hi).sub)] at le
  have := ncard_sdiff_add_ncard_of_subset (g.pet hi) hf.finite
  obtain ⟨j,jd,ji⟩ := g.nt.exists_ne i
  obtain ⟨m,w⟩ := (g.tr i hi).lower g.c (g.own i hi) (g.dc jd) (fun a => ji (g.excl i hi j jd a))
  exact ⟨by omega,w (by omega)⟩



lemma count [M.Finite] (s : Finset α) (hs : (s : Set α) = D) :
    (∑ i ∈ s, (a i).ncard) = (petals D a).ncard := by
  subst D
  apply sum_card (t := a) (s := s) (fun i h => (g.tr i h).arc.finite)
  intro i hi j hj ne
  exact disjoint_left.mpr fun z zi zj => ne (g.index' hi hj zi zj)

set_option maxHeartbeats 800000 in
lemma core [M.Finite] (he : (petals D a).ncard = C.ncard) (hi : i ∈ D) :
    p i = C \ petals (D \ {i}) p := by
  classical
  let F := (g.c.1.finite.subset g.dc).toFinset
  have fd : (F : Set α) = D := Set.Finite.coe_toFinset _
  have fi : i ∈ F := fd.symm.subset hi
  have fe : (↑(F.erase i) : Set α) = D \ {i} := by rw [Finset.coe_erase,fd]
  have su : C \ petals (D \ {i}) p ⊆ p i := by
    intro z hz
    obtain ⟨j,jd,jp,_⟩ := g.cover (g.total.2 he) subset_union_right hi
      (fun m => g.outside m (g.dc hi)) (g.tr i hi).arc.nonempty.choose_spec
      (g.pet hi (g.tr i hi).arc.nonempty.choose_spec) hz.1 (fun m => g.outside m hz.1)
    by_cases ji : j = i
    · exact ji ▸ jp
    exact (hz.2 (mem_iUnion₂.mpr ⟨j,⟨jd,ji⟩,jp⟩)).elim
  have cnt : ∑ j ∈ F, (p j).ncard = C.ncard :=
    (Finset.sum_congr rfl fun j hj => (g.equal he (fd.subset hj)).1).trans ((g.count F fd).trans he)
  have le : (petals (D \ {i}) p).ncard ≤ ∑ j ∈ F.erase i, (p j).ncard := by
    rw [← fe]; exact Finset.set_ncard_biUnion_le _ _
  rw [← Finset.add_sum_erase _ _ fi] at cnt
  have oth : petals (D \ {i}) p ⊆ C := iUnion₂_subset fun j hj => (g.tr j hj.1).sub
  have := ncard_sdiff_add_ncard_of_subset oth g.c.1.finite
  exact (eq_of_subset_of_ncard_le su (by omega) (g.c.1.finite.subset (g.tr i hi).sub)).symm

set_option maxHeartbeats 800000 in
lemma rigid [M.Finite] (he : (petals D a).ncard = C.ncard) (hi : i ∈ D)
    (t : Tr M C A P) (au : A ⊆ u i) (ip : i ∈ P)
    (ex : ∀ j ∈ D, j ∈ P → j = i) (eq : A.ncard = (a i).ncard) :
    P = p i := by
  classical
  let b := Function.update a i A
  let q := Function.update p i P
  have h : Fan M C D u b q := by
    refine ⟨g.c,g.dc,g.nt,g.bl,g.inj,?_,?_,?_,?_⟩
    · intro k hk
      by_cases e : k = i
      · simpa [b,q,e] using t
      simpa [b,q,e] using g.tr k hk
    · intro k hk
      by_cases e : k = i
      · simpa [b,e] using au
      simpa [b,e] using g.au k hk
    · intro k hk
      by_cases e : k = i
      · simpa [q,e] using ip
      simpa [q,e] using g.own k hk
    · intro k hk
      by_cases e : k = i
      · simpa [q,e] using ex
      simpa [q,e] using g.excl k hk
  let F := (g.c.1.finite.subset g.dc).toFinset
  have fd : (F : Set α) = D := Set.Finite.coe_toFinset _
  have hb : (petals D b).ncard = C.ncard := by
    rw [← h.count F fd,← he,← g.count F fd]
    apply Finset.sum_congr rfl
    intro k _
    by_cases e : k = i <;> simp [b,e,eq]
  have qp : petals (D \ {i}) q = petals (D \ {i}) p :=
    iUnion₂_congr fun k hk => Function.update_of_ne (show k ≠ i from hk.2) _ _
  simpa only [show q i = P from Function.update_self _ _ _,qp,← g.core he hi] using h.core hb hi

end Fan



set_option maxHeartbeats 800000 in
lemma Link.miss (h : Link M C U x y) (hr : (M ／ C).IsCircuit R)
    (su : R ⊆ U) (no : ¬ Hit M C U x y R) : (port M C U x y).IsCircuit R := by
  have xo := h.xu
  have r := hr.isCircuit_restrict_of_subset su
  rw [← h.pc] at r
  obtain ⟨L,hl,rl,ls⟩ := r.exists_subset_isCircuit_of_contract
  by_cases xl : x ∈ L
  · exact (no (by rw [show R = L \ {x} by grind]; exact h.hit hl xl)).elim
  rwa [show R = L from Subset.antisymm rl (by grind)]

set_option maxHeartbeats 800000 in
lemma Link.adj [M.Finite] (h : Link M C U x y) (hr : (M ／ C).IsCircuit R)
    (su : R ⊆ U) (no : ¬ Hit M C U x y R)
    (ex : ∃ A, Hit M C U x y A ∧ (A ∩ R).Nonempty) :
    ∃ A B z, Hit M C U x y A ∧ Hit M C U x y B ∧ R ⊆ A ∪ B ∧
      z ∈ A ∩ B ∧ (B \ A).Nonempty ∧
      ∀ L, (M ／ C).IsCircuit L → L ⊆ (A ∪ B) \ {z} → L = R := by
  let s := {A | Hit M C U x y A ∧ (A ∩ R).Nonempty}
  have uf := (M ／ C).ground_finite.subset h.u.sub
  have sf : s.Finite := uf.powerset.subset fun A ha => ha.1.1
  obtain ⟨A,⟨ha,⟨t,ta,tr⟩⟩,mn⟩ := Set.exists_min_image s (fun W => (W \ R).ncard) sf ex
  have ac := ha.2.choose_spec.1.arc
  have xo := h.xu
  have ax := ha.1
  have sub : ∀ B, Hit M C U x y B → B ⊆ A ∪ R → A \ R ⊆ B := by
    intro B hb bs
    have le : (A \ R).ncard ≤ (B \ R).ncard := by
      by_cases b : B ⊆ A
      · rw [hb.2.choose_spec.1.arc.eq_of_subset_isCircuit ac b]
      obtain ⟨z,zb,za⟩ := not_subset.mp b
      exact mn B ⟨hb,z,zb,(bs zb).resolve_left za⟩
    have eq := eq_of_subset_of_ncard_le (show B \ R ⊆ A \ R by grind) le ac.finite.sdiff
    exact eq.symm.subset.trans sdiff_subset
  have nx : x ∉ R := fun m => xo (su m)
  have aux : ∀ {L}, (M ／ C).IsCircuit L → L ⊆ A ∪ R →
      (∃ z, z ∈ A \ R ∧ z ∉ L) → L = R := by
    intro L lc ls omitZ
    obtain ⟨z,za,zl⟩ := omitZ
    by_cases lr : L ⊆ R
    · exact lc.eq_of_subset_isCircuit hr lr
    obtain ⟨l,ll,ln⟩ := not_subset.mp lr
    have ml := h.miss lc (ls.trans (union_subset ax su)) (fun g => zl (sub L g ls za))
    obtain ⟨W,ws,wc,xw⟩ := (h.of_hit ha).strong_elimination ml
      (mem_insert_of_mem x ((ls ll).resolve_right ln)) ll (mem_insert _ _) (fun lx => xo ((ls.trans (union_subset ax su)) lx))
    exact ((ws (sub _ (h.hit wc xw) (by grind) ⟨(ls ll).resolve_right ln,ln⟩).1).2 rfl).elim
  have n : ¬ A ⊆ R := fun a => no (ac.eq_of_subset_isCircuit hr a ▸ ha)
  obtain ⟨z,za,zr⟩ := not_subset.mp n
  obtain ⟨W,ws,wc,xw⟩ := (h.of_hit ha).strong_elimination (h.miss hr su no)
    (mem_insert_of_mem x ta) tr (mem_insert _ _) nx
  have hb := h.hit wc xw
  have bs : W \ {x} ⊆ A ∪ R := by grind
  have zb := sub _ hb bs ⟨za,zr⟩
  have bc := hb.2.choose_spec.1.arc
  have nb : W \ {x} ≠ A := fun eq => (ws (eq.symm.subset ta).1).2 rfl
  obtain ⟨l,lb,la⟩ := not_subset.mp (show ¬ W \ {x} ⊆ A from fun g => nb (bc.eq_of_subset_isCircuit ac g))
  obtain ⟨L,ls,lc,ll⟩ := bc.strong_elimination ac zb za lb la
  have eq := aux lc (by grind) ⟨z,⟨za,zr⟩,fun m => (ls m).2 rfl⟩
  exact ⟨A,_,z,ha,hb,eq.symm.subset.trans (ls.trans (by grind)),⟨za,zb⟩,⟨l,lb,la⟩,
    fun K kc ks => aux kc (by grind) ⟨z,⟨za,zr⟩,fun m => (ks m).2 rfl⟩⟩

set_option maxHeartbeats 800000 in
lemma Link.touches [M.Finite] (h : Link M C U x y) (ex : ∃ A, Hit M C U x y A)
    (hr : (M ／ C).IsCircuit R) (su : R ⊆ U) :
    ∃ A, Hit M C U x y A ∧ (A ∩ R).Nonempty := by
  let W := {z | ∃ A, Hit M C U x y A ∧ z ∈ A}
  have ct : Cut ((M ／ C) ↾ U) W := by
    intro L hl z zl zw
    obtain ⟨lc,lu⟩ := (restrict_isCircuit_iff h.u.sub).mp hl
    by_cases hit : Hit M C U x y L
    · exact fun b bl => ⟨L,hit,bl⟩
    obtain ⟨A,ha,za⟩ := zw
    obtain ⟨P,Q,_,hp,hq,ls,_⟩ := h.adj lc lu hit ⟨A,ha,z,za,zl⟩
    intro b bl
    exact (ls bl).elim (fun m => ⟨P,hp,m⟩) (fun m => ⟨Q,hq,m⟩)
  obtain ⟨A,ha⟩ := ex
  obtain ⟨t,ta⟩ := ha.2.choose_spec.1.arc.nonempty
  obtain ⟨z,zr⟩ := hr.nonempty
  obtain ⟨B,hb,zb⟩ := h.u.conn ct (ha.1 ta) ⟨A,ha,ta⟩ (su zr)
  exact ⟨B,hb,z,zb,zr⟩

set_option maxHeartbeats 800000 in
lemma Link.plain [M.Finite] (h : Link M C U x y) (ex : ∃ A, Hit M C U x y A)
    (xp : x ∈ P) (yp : y ∉ P) (rig : ∀ A, Hit M C U x y A → Tr M C A P ∧ Tr M C A (C \ P))
    (hr : (M ／ C).IsCircuit R) (su : R ⊆ U) (no : ¬ Hit M C U x y R) :
    M.IsCircuit R := by
  obtain ⟨A,B,z,ha,hb,rs,⟨za,zb⟩,⟨l,lb,la⟩,uniq⟩ := h.adj hr su no (h.touches ex hr su)
  have asu := ha.1
  have bsu := hb.1
  have out := h.out
  have ln := (h.out (bsu lb)).2
  have aux : ∀ T, Tr M C A T → Tr M C B T → ∃ S ⊆ T, Tr M C R S := by
    intro T at' bt
    have ts := at'.sub
    obtain ⟨W,ws,wc,lw⟩ := bt.cir.strong_elimination at'.cir (.inl zb) (.inl za)
      (.inl lb) (fun m => m.elim la (fun g => ln (ts g)))
    have wr : ∀ b ∈ W, b ∉ C → b ∈ R := by
      intro b bw bn
      obtain ⟨L,ls,lc,bl⟩ := contract_piece wc bw bn
      exact (uniq L lc (by grind)) ▸ bl
    obtain ⟨L,ls,lc,bl⟩ := contract_piece wc lw ln
    have rw' : R ⊆ W := (uniq L lc (by grind)).symm.subset.trans (ls.trans sdiff_subset)
    have st : W ∩ C ⊆ T := by grind
    exact ⟨W ∩ C,st,⟨hr,inter_subset_right,by rwa [show R ∪ W ∩ C = W by grind]⟩⟩
  obtain ⟨S,sp,s⟩ := aux P (rig A ha).1 (rig B hb).1
  obtain ⟨T,tp,t⟩ := aux (C \ P) (rig A ha).2 (rig B hb).2
  have xq := xp
  have xs : x ∉ S := fun m => no ⟨su,S,s,m,by grind⟩
  have eq := s.uniq t h.c h.xc xs (by grind)
  have se : S = ∅ := by grind
  simpa [se] using s.cir


set_option maxHeartbeats 800000 in
lemma Link.from_cir (h : Link M C U x y) (hw : M.IsCircuit R)
    (rs : R ⊆ C ∪ U) (xr : x ∈ R) (yr : y ∉ R) :
    ∃ A, Hit M C U x y A ∧ A ⊆ R := by
  obtain ⟨L,ls,lc,xl⟩ := contract_piece hw xr (show x ∉ C \ {x,y} by simp)
  have su : L ⊆ insert x U := by
    intro z zl
    obtain ⟨zr,zn⟩ := ls zl
    have := rs zr
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff] at zn ⊢
    grind
  exact ⟨_,h.hit (lc.isCircuit_restrict_of_subset su) xl,sdiff_subset.trans (ls.trans sdiff_subset)⟩

set_option maxHeartbeats 800000 in
lemma Block.rank (hu : Block (M ／ C) U) (hc : M.IsCircuit C) :
    (M ／ C).eRk U + M.eRk (M.E \ U) ≤ M.eRank := by
  obtain ⟨x,xc⟩ := hc.nonempty
  have uc : U ⊆ M.E \ C := hu.sub
  have ce := hc.subset_ground
  obtain ⟨B,b⟩ := (M ／ C).exists_isBasis U hu.sub
  obtain ⟨S,s,cs⟩ := (hc.sdiff_singleton_indep xc).subset_isBasis_of_subset
    (show C \ {x} ⊆ M.E \ U by grind) sdiff_subset
  have bs := b.subset
  have ss := s.subset
  have sx : x ∉ S := fun q => hc.not_indep (s.indep.subset (by grind))
  have ia : (M ／ C).Indep (S \ C) :=
    (hc.sdiff_singleton_isBasis xc).contract_indep_iff.mpr
      ⟨s.indep.subset (by grind),disjoint_sdiff_right⟩
  have ii : (M ／ C).Indep (B ∪ (S \ C)) := by
    apply (indep_iff_forall_subset_not_isCircuit (union_subset b.indep.subset_ground ia.subset_ground)).mpr
    intro L ls lc
    by_cases lu : L ⊆ U
    · exact lc.not_indep (b.indep.subset fun w wl => (ls wl).resolve_right (fun t => (ss t.1).2 (lu wl)))
    obtain ⟨z,zl,zn⟩ := not_subset.mp lu
    exact lc.not_indep (ia.subset fun w m => (ls m).resolve_left
      (fun t => zn (hu.cut lc m (bs t) zl)))
  have im := ((hc.sdiff_singleton_isBasis xc).contract_indep_iff.mp ii).1
  have mi : M.Indep (B ∪ S) := im.subset (by grind)
  have dis : Disjoint B S := disjoint_left.mpr (by grind)
  rw [← b.encard_eq_eRk,← s.encard_eq_eRk,← encard_union_eq dis]
  exact mi.encard_le_eRank

set_option maxHeartbeats 800000 in
lemma Block.detect [M.Finite] (hu : Block (M ／ C) U) (hc : M.IsCircuit C)
    (hm : ThreeConnected M) : ∃ x ∈ C, ∃ y ∈ C, ∃ A, Hit M C U x y A := by
  have uc : U ⊆ M.E \ C := hu.sub
  have ue := uc.trans sdiff_subset
  obtain ⟨I,hi⟩ := M.exists_isBasis U ue
  have ni : ¬ (M ／ C).Indep I := by
    intro g
    have le := hu.rank hc
    have le' := g.encard_le_eRk_of_subset hi.subset
    rw [hi.encard_eq_eRk] at le'
    have cc : C ⊆ M.E \ U := fun z hz => ⟨hc.subset_ground hz,fun m => (uc m).2 hz⟩
    exact hm.1 ⟨U,ue,by simpa using one_le_encard_iff_nonempty.mpr hu.ne,
      by simpa using one_le_encard_iff_nonempty.mpr (hc.nonempty.mono cc),
      (add_le_add le' le_rfl |>.trans le).trans_lt (by
        rw [Nat.cast_one]
        exact (ENat.lt_add_one_iff ((M.eRank_lt_top_iff).mpr inferInstance).ne).mpr le_rfl)⟩
  obtain ⟨R,rs,hr⟩ := ((M ／ C).not_indep_iff (hi.subset.trans hu.sub)).mp ni |>.exists_isCircuit_subset
  obtain ⟨y,yc⟩ := hc.nonempty
  obtain ⟨P,t,yp⟩ := trace_at hc hr yc
  have np : P.Nonempty := by
    by_contra! m
    have : M.IsCircuit R := by simpa [m] using t.cir
    exact this.not_indep (hi.indep.subset rs)
  obtain ⟨x,xp⟩ := np
  exact ⟨x,t.sub xp,y,yc,R,rs.trans hi.subset,P,t,xp,yp⟩

set_option maxHeartbeats 800000 in
lemma Link.drop_rank [M.Finite] (h : Link M C U x y) (ex : ∃ A, Hit M C U x y A)
    (xp : x ∈ P) (yp : y ∉ P) (rig : ∀ A, Hit M C U x y A → Tr M C A P ∧ Tr M C A (C \ P)) :
    M.eRk U ≤ (M ／ C).eRk U + 1 := by
  have uo := h.out
  obtain ⟨I,b⟩ := M.exists_isBasis U (uo.trans sdiff_subset)
  have is := b.subset
  have hits : ∀ R ⊆ I, (M ／ C).IsCircuit R → Hit M C U x y R := by
    intro R rs hr
    exact Classical.byContradiction fun no =>
      (h.plain ex xp yp rig hr (rs.trans is) no).not_indep (b.indep.subset rs)
  rw [← b.encard_eq_eRk]
  by_cases i : (M ／ C).Indep I
  · exact (i.encard_le_eRk_of_subset is).trans le_self_add
  obtain ⟨A,as',ac⟩ := (((M ／ C).not_indep_iff (is.trans h.u.sub)).mp i).exists_isCircuit_subset
  obtain ⟨z,za⟩ := ac.nonempty
  have ix : (M ／ C).Indep (I \ {z}) := by
    apply (indep_iff_forall_subset_not_isCircuit (sdiff_subset.trans (is.trans h.u.sub))).mpr
    intro B bs bc
    have pa := (rig A (hits A as' ac)).1
    have pb := (rig B (hits B (bs.trans sdiff_subset) bc)).1
    have ps := pa.sub
    have zc := (pa.out za).2
    obtain ⟨W,ws,wc,zw⟩ := pa.cir.strong_elimination pb.cir (.inr xp) (.inr xp) (.inl za)
      (by grind)
    apply wc.not_indep
    apply b.indep.subset
    intro w wh
    by_contra wn
    have wp : w ∈ P := by grind
    have wx : w ≠ x := (ws wh).2
    have l : Link M C U w x := ⟨h.c,h.u,ps wp,h.xc,wx⟩
    obtain ⟨R,⟨rs,T,t,wt,xt⟩,rw'⟩ := l.from_cir wc (by grind) wh (by grind)
    have ri : R ⊆ I := by
      have := t.out
      grind
    have g := (rig R (hits R ri t.arc)).2
    have eq := t.uniq g h.c h.xc xt (by grind)
    exact (eq.subset wt).2 wp
  rw [← encard_sdiff_singleton_add_one (as' za)]
  exact add_le_add (ix.encard_le_eRk_of_subset (sdiff_subset.trans is)) le_rfl



set_option maxHeartbeats 800000 in
lemma Link.split [M.Finite] (h : Link M C U x y) (ex : ∃ A, Hit M C U x y A)
    (xp : x ∈ P) (yp : y ∉ P) (rig : ∀ A, Hit M C U x y A → Tr M C A P ∧ Tr M C A (C \ P))
    (hu : 2 ≤ U.ncard) (hm : ThreeConnected M) : False := by
  have ue := h.out.trans sdiff_subset
  have ce : C ⊆ M.E \ U := fun z hz => ⟨h.c.subset_ground hz,fun m => (h.out m).2 hz⟩
  have v := h.drop_rank ex xp yp rig
  have le := h.u.rank h.c
  have e : M.eRk U + M.eRk (M.E \ U) ≤ M.eRank + 1 :=
    calc
      _ ≤ (M ／ C).eRk U + 1 + M.eRk (M.E \ U) := add_le_add v le_rfl
      _ = (M ／ C).eRk U + M.eRk (M.E \ U) + 1 := add_right_comm ..
      _ ≤ _ := add_le_add le le_rfl
  apply hm.2
  refine ⟨U,ue,?_,?_,e.trans_lt ?_⟩
  · rw [← (M.ground_finite.subset ue).cast_ncard_eq]
    exact_mod_cast hu
  · apply le_trans _ (encard_mono (show ({x,y} : Set α) ⊆ M.E \ U from
      insert_subset (ce h.xc) (singleton_subset_iff.mpr (ce h.yc))))
    rw [← (Set.toFinite ({x,y} : Set α)).cast_ncard_eq,ncard_pair h.xy]
  exact (ENat.add_lt_add_iff_left ((M.eRank_lt_top_iff).mpr inferInstance).ne).mpr (by norm_num)

def Seen (M : Matroid α) (C U D : Set α) (A : Set α) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, Hit M C U x y A

def Exclusive (M : Matroid α) (C U D : Set α) (i : α) : Prop :=
  ¬ ∃ A, Seen M C U (D \ {i}) A

set_option maxHeartbeats 800000 in
lemma chooseTrace (hc : M.IsCircuit C) (dc : D ⊆ C) (hi : x ∈ D)
    (g : Exclusive M C U D x) (h : Seen M C U D A) :
    A ⊆ U ∧ ∃ P, Tr M C A P ∧ x ∈ P ∧ ∀ j ∈ D, j ∈ P → j = x := by
  obtain ⟨r,rd,s,sd,h⟩ := h
  have q : ∃ t ∈ D, t ≠ x ∧ Hit M C U x t A := by
    by_cases rx : r = x
    · subst r
      refine ⟨s,sd,?_,h⟩
      obtain ⟨P,p,rp,sp⟩ := h.2
      grind
    by_cases sx : s = x
    · subst s
      exact ⟨r,rd,rx,h.rev hc (dc sd)⟩
    exact (g ⟨A,r,⟨rd,rx⟩,s,⟨sd,sx⟩,h⟩).elim
  obtain ⟨t,td,tn,su,P,p,xp,tp⟩ := q
  exact ⟨su,P,p,xp,fun j jd jp => Classical.byContradiction fun jn =>
    g ⟨A,j,⟨jd,jn⟩,t,⟨td,tn⟩,su,P,p,jp,tp⟩⟩

variable {s : Finset (Set α)} {n : Set α → ℕ} {b : α → α → Set α → ℕ} {d : ℕ}
def TestSet (M : Matroid α) (C : Set α) (s : Finset (Set α)) (n : Set α → ℕ) (D : Set α) :=
  ∀ U ∈ s, 0 < n U → ∃ A, Seen M C U D A

structure Bill (M : Matroid α) (C : Set α) (s : Finset (Set α)) (n : Set α → ℕ)
    (b : α → α → Set α → ℕ) (D : Set α) (d : ℕ) : Prop where
  dc : D ⊆ C
  test : TestSet M C s n D
  cap : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∑ U ∈ s, b x y U ≤ d
  pay : ∀ x ∈ D, ∀ y ∈ D, ∀ U ∈ s, (∃ A, Hit M C U x y A) →
    ∃ A, Hit M C U x y A ∧ n U ≤ A.ncard * b x y U

structure Layer (M : Matroid α) (C : Set α) (s : Finset (Set α)) (n : Set α → ℕ)
    (D : Set α) (u a p : α → Set α) : Prop extends Fan M C D u a p where
  mem : ∀ i ∈ D, u i ∈ s
  pos : ∀ i ∈ D, 0 < n (u i)
  exc : ∀ i ∈ D, Exclusive M C (u i) D i
  max : ∀ i ∈ D, ∀ W, Seen M C (u i) D W → W.ncard ≤ (a i).ncard

set_option maxHeartbeats 800000 in
lemma Bill.minimize (h : Bill M C s n b D d) [M.Finite] (hc : Long M C) :
    ∃ T ⊆ D, Bill M C s n b T d ∧ ∀ i ∈ T, ¬ TestSet M C s n (T \ {i}) := by
  let w := {T | T ⊆ D ∧ TestSet M C s n T}
  have wf : w.Finite := (hc.1.finite.subset h.dc).powerset.subset fun _ ht => ht.1
  obtain ⟨T,⟨td,tt⟩,minT⟩ := Set.exists_min_image w Set.ncard wf ⟨D,Subset.rfl,h.test⟩
  refine ⟨T,td,⟨td.trans h.dc,tt,fun i hi j hj => h.cap i (td hi) j (td hj),
    fun i hi j hj => h.pay i (td hi) j (td hj)⟩,?_⟩
  intro i hi t
  exact (ncard_sdiff_singleton_lt_of_mem hi (hc.1.finite.subset (td.trans h.dc))).not_ge
    (minT _ ⟨sdiff_subset.trans td,t⟩)

set_option maxHeartbeats 800000 in
lemma Bill.make [M.Finite] (h : Bill M C s n b D d) (hc : Long M C)
    (bl : ∀ U ∈ s, Block (M ／ C) U)
    (mi : ∀ i ∈ D, ¬ TestSet M C s n (D \ {i}))
    (two : ∃ U ∈ s, ∃ V ∈ s, U ≠ V ∧ 0 < n U ∧ 0 < n V) :
    ∃ u a p, Layer M C s n D u a p := by
  classical
  obtain ⟨U,us,V,vs,uv,up,vp⟩ := two
  obtain ⟨A,x,xd,y,yd,hh⟩ := h.test U us up
  have xy : x ≠ y := by
    obtain ⟨P,t,xp,yp⟩ := hh.2
    grind
  have nt : D.Nontrivial := ⟨x,xd,y,yd,xy⟩
  have sel : ∃ u : α → Set α, InjOn u D ∧
      ∀ i ∈ D, u i ∈ s ∧ 0 < n (u i) ∧ Exclusive M C (u i) D i := by
    by_cases pair : D ⊆ {x,y}
    · have aux : ∀ i ∈ D, ∀ W : Set α, Exclusive M C W D i := by
        rintro i id' W ⟨T,j,jd,k,kd,_,P,p,jp,kp⟩
        have := pair id'
        have := pair jd.1
        have := pair kd.1
        grind
      refine ⟨fun i => if i = x then U else V,?_,?_⟩
      · intro i hi j hj e
        have := pair hi
        have := pair hj
        dsimp only at e
        split_ifs at e <;> grind
      · intro i hi
        dsimp only
        split_ifs <;> exact ⟨by assumption,by assumption,aux i hi _⟩
    have ex : ∀ i ∈ D, ∃ W ∈ s, 0 < n W ∧ Exclusive M C W D i := by
      intro i id'
      by_contra n'
      apply mi i id'
      intro W ws wp
      exact Classical.byContradiction fun no => n' ⟨W,ws,wp,no⟩
    choose! u hu using ex
    refine ⟨u,?_,hu⟩
    intro i hi j hj eq
    by_contra ij
    obtain ⟨B,bh⟩ := h.test _ (hu i hi).1 (hu i hi).2.1
    obtain ⟨su,P,p,ip,px⟩ := chooseTrace hc.1 h.dc hi (hu i hi).2.2 bh
    have sub : D ⊆ {i,j} := by
      intro k kd
      by_cases ki : k = i
      · exact .inl ki
      by_cases kj : k = j
      · exact .inr kj
      exact ((hu j hj).2.2 ⟨B,i,⟨hi,ij⟩,k,⟨kd,kj⟩,eq ▸ su,P,p,ip,fun m => ki (px k kd m)⟩).elim
    have := sub xd
    have := sub yd
    apply pair
    intro k hk
    have := sub hk
    grind
  obtain ⟨u,inj,uok⟩ := sel
  have ex : ∀ i ∈ D, ∃ A, Seen M C (u i) D A ∧
      ∀ W, Seen M C (u i) D W → W.ncard ≤ A.ncard := by
    intro i hi
    have hu := uok i hi
    exact maxSub ((M ／ C).ground_finite.subset (bl _ hu.1).sub)
      (by rintro A ⟨_,_,_,_,g⟩; exact g.1) (h.test _ hu.1 hu.2.1)
  choose! a ha ma using ex
  choose! p tp ip ep using fun i hi =>
    (chooseTrace hc.1 h.dc hi (uok i hi).2.2 (ha i hi)).2
  exact ⟨u,a,p,⟨⟨hc,h.dc,nt,fun i hi => bl _ (uok i hi).1,inj,tp,
    fun i hi => (chooseTrace hc.1 h.dc hi (uok i hi).2.2 (ha i hi)).1,ip,ep⟩,
    fun i hi => (uok i hi).1,fun i hi => (uok i hi).2.1,fun i hi => (uok i hi).2.2,ma⟩⟩


namespace Layer
variable {u a p : α → Set α} (g : Layer M C s n D u a p)
include g

lemma sees (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    Hit M C (u x) x y (a x) :=
  ⟨g.au x hx,p x,g.tr x hx,g.own x hx,fun m => ne (g.excl x hx y hy m).symm⟩

set_option maxHeartbeats 800000 in
lemma peel [M.Finite] (h : Bill M C s n b D d) :
    2 ≤ d ∧ ∃ n' b', Bill M C s n' b' D (d-2) ∧
      (∑ U ∈ s, n U) ≤ (∑ U ∈ s, n' U) + (petals D a).ncard := by
  classical
  let F := (g.c.1.finite.subset g.dc).toFinset
  have fd : (F : Set α) = D := Set.Finite.coe_toFinset _
  let T := F.image u
  have tm : ∀ U, U ∈ T ↔ ∃ i ∈ D, u i = U := by
    intro U
    rw [← fd]; exact Finset.mem_image
  let w := fun U => ∑ i ∈ F, if u i = U then (a i).ncard else 0
  let m := fun U => n U - w U
  let v := fun x y U => if U ∈ T then b x y U - 1 else b x y U
  have ml : ∀ U, m U ≤ n U := fun _ => Nat.sub_le _ _
  have seen : TestSet M C s m D := fun U us up => h.test U us (up.trans_le (ml U))
  have cap : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (∑ U ∈ s, v x y U) + 2 ≤ d := by
    intro x hx y hy ne
    have a1 : 1 ≤ b x y (u x) := by
      obtain ⟨W,_,hw⟩ := h.pay x hx y hy _ (g.mem x hx) ⟨_,g.sees hx hy ne⟩
      have := g.pos x hx
      by_contra! q
      rw [show b x y (u x) = 0 by omega,mul_zero] at hw
      omega
    have a2 : 1 ≤ b x y (u y) := by
      obtain ⟨W,_,hw⟩ := h.pay x hx y hy _ (g.mem y hy)
        ⟨_,(g.sees hy hx ne.symm).rev g.c.1 (g.dc hx)⟩
      have := g.pos y hy
      by_contra! q
      rw [show b x y (u y) = 0 by omega,mul_zero] at hw
      omega
    have tx := (tm _).mpr ⟨x,hx,rfl⟩
    have ty := (tm _).mpr ⟨y,hy,rfl⟩
    have neq : u x ≠ u y := fun e => ne (g.inj hx hy e)
    have hh : ∀ U ∈ s, v x y U + ((if U = u x then 1 else 0) +
        (if U = u y then 1 else 0)) ≤ b x y U := by
      intro U _
      by_cases ex : U = u x
      · subst U
        simp [v,tx,neq]; omega
      by_cases ey : U = u y
      · subst U
        simp [v,ty,neq.symm]; omega
      simp [v,ex,ey]; split <;> omega
    have l := (Finset.sum_le_sum hh).trans (h.cap x hx y hy ne)
    simpa [Finset.sum_add_distrib,g.mem x hx,g.mem y hy] using l
  obtain ⟨x,hx,y,hy,ne⟩ := g.nt
  have := cap x hx y hy ne
  refine ⟨by omega,m,v,⟨g.dc,seen,fun i hi j hj ij => by have := cap i hi j hj ij; omega,?_⟩,?_⟩
  · intro i hi j hj U us ex
    obtain ⟨A,hit,pay⟩ := h.pay i hi j hj U us ex
    refine ⟨A,hit,?_⟩
    by_cases ut : U ∈ T
    · have au : A.ncard ≤ w U := by
        obtain ⟨k,kd,rfl⟩ := (tm _).mp ut
        apply (g.max k kd A ⟨i,hi,j,hj,hit⟩).trans
        simpa using (Finset.single_le_sum (f := fun i => if u i = u k then (a i).ncard else 0)
          (fun _ _ => Nat.zero_le _) (show k ∈ F from fd.symm.subset kd))
      simp only [v,if_pos ut,m,Nat.mul_sub,mul_one]
      omega
    simpa [v,ut] using (ml U).trans pay
  · have wt : (∑ U ∈ s, w U) = (petals D a).ncard := by
      rw [← g.count F fd]
      unfold w
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => by simp [g.mem i (fd.subset hi)]
    rw [← wt,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun U _ => by unfold m; omega
end Layer

set_option maxHeartbeats 800000 in
lemma Bill.bound [M.Finite] (hc : Long M C) (bl : ∀ U ∈ s, Block (M ／ C) U)
    (h : Bill M C s n b D d) : 2 * (∑ U ∈ s, n U) ≤ C.ncard * d := by
  classical
  induction d using Nat.strong_induction_on generalizing n b D with
  | h d ih =>
    by_cases two : ∃ U ∈ s, ∃ V ∈ s, U ≠ V ∧ 0 < n U ∧ 0 < n V
    · obtain ⟨T,_,ht,mi⟩ := h.minimize hc
      obtain ⟨u,a,p,g⟩ := ht.make hc bl mi two
      obtain ⟨d2,m,v,hm,le⟩ := g.peel ht
      have ll := ih _ (show d-2 < d by omega) hm
      rw [Nat.mul_sub] at ll
      have := g.total.1
      have := Nat.mul_le_mul_left C.ncard d2
      omega
    by_cases non : ∃ U ∈ s, 0 < n U
    · obtain ⟨U,us,up⟩ := non
      rw [Finset.sum_eq_single_of_mem U us (fun V vs ne => Nat.eq_zero_of_not_pos
        fun vp => two ⟨V,vs,U,us,ne,vp,up⟩)]
      obtain ⟨A,x,xd,y,yd,hh⟩ := h.test U us up
      obtain ⟨B,hb,pay⟩ := h.pay x xd y yd U us ⟨A,hh⟩
      have le := hb.half hc (h.dc yd)
      have ne : x ≠ y := by obtain ⟨P,t,xp,yp⟩ := hh.2; grind
      have bd := (Finset.single_le_sum (f := b x y) (fun _ _ => Nat.zero_le _) us).trans
        (h.cap x xd y yd ne)
      exact (Nat.mul_le_mul_left 2 pay).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul le bd)
    have ze : ∀ U ∈ s, n U = 0 := fun U us => Nat.eq_zero_of_not_pos fun p => non ⟨U,us,p⟩
    simp [Finset.sum_eq_zero ze]


set_option maxHeartbeats 800000 in
lemma Bill.tight [M.Finite] (hc : Long M C) (bl : ∀ U ∈ s, Block (M ／ C) U)
    (h : Bill M C s n b D d) (he : 2 * (∑ U ∈ s, n U) = C.ncard * d) (us : U ∈ s) (up : 0 < n U) :
    ∃ x ∈ D, ∃ y ∈ D, (∃ A, Hit M C U x y A) ∧
      ∀ A, Hit M C U x y A → A.ncard * b x y U ≤ n U := by
  classical
  by_contra! hn
  let m := fun V => n V + if V = U then 1 else 0
  have ht : Bill M C s m b D d := by
    refine ⟨h.dc,?_,h.cap,?_⟩
    · intro V vs vp
      by_cases e : V = U
      · subst V
        exact h.test U us up
      exact h.test V vs (by simpa [m,e] using vp)
    intro x hx y hy V vs ex
    by_cases e : V = U
    · subst V
      obtain ⟨A,ha,lt⟩ := hn x hx y hy ex
      exact ⟨A,ha,by simp [m]; omega⟩
    simpa [m,e] using h.pay x hx y hy V vs ex
  have l := ht.bound hc bl
  simp [m,Finset.sum_add_distrib,us] at l
  omega

set_option maxHeartbeats 800000 in
lemma Layer.same [M.Finite] {u a p : α → Set α} (g : Layer M C s n D u a p)
    (h : Bill M C s n b D d) (eq : 2 * (∑ U ∈ s, n U) = C.ncard * d)
    (bl : ∀ U ∈ s, Block (M ／ C) U) :
    (petals D a).ncard = C.ncard := by
  obtain ⟨d2,m,v,hm,le⟩ := g.peel h
  have l := hm.bound g.c bl
  rw [Nat.mul_sub] at l
  have := g.total.1
  have := Nat.mul_le_mul_left C.ncard d2
  omega

set_option maxHeartbeats 800000 in
lemma Layer.impossible [M.Finite] {u a p : α → Set α} (g : Layer M C s Set.ncard D u a p)
    (h : Bill M C s Set.ncard b D d) (eq : 2 * (∑ U ∈ s, U.ncard) = C.ncard * d)
    (bl : ∀ U ∈ s, Block (M ／ C) U)
    (mx : ∀ x ∈ D, ∀ y ∈ D, ∀ U ∈ s, ∀ V, Pack M C U x y V → V.ncard ≤ b x y U)
    (hm : ThreeConnected M) (simple : ∀ ⦃R⦄, M.IsCircuit R → 3 ≤ R.ncard) : False := by
  have he := g.same h eq bl
  obtain ⟨i,hi⟩ := g.nt.nonempty
  obtain ⟨x,hx,y,hy,⟨A,ha⟩,le⟩ := h.tight g.c bl eq (g.mem i hi) (g.pos i hi)
  have xy : x ≠ y := by obtain ⟨P,t,xp,yp⟩ := ha.2; grind
  have l : Link M C (u i) x y := ⟨g.c.1,g.bl i hi,g.dc hx,g.dc hy,xy⟩
  have has : ∀ B, Seen M C (u i) D B → Hit M C (u i) x y B := by
    intro B bh
    obtain ⟨su,P,t,ip,px⟩ := chooseTrace g.c.1 g.dc hi (g.exc i hi) bh
    by_cases xi : x = i
    · subst x
      exact ⟨su,P,t,ip,fun m => xy (px y hy m).symm⟩
    have yi : y = i := by
      by_contra yn
      exact g.exc i hi ⟨A,x,⟨hx,xi⟩,y,⟨hy,yn⟩,ha⟩
    subst y
    exact Hit.rev ⟨su,P,t,ip,fun m => xi (px x hx m)⟩ g.c.1 (g.dc hx)
  obtain ⟨j,jd,ji⟩ := g.nt.exists_ne i
  have seen : Seen M C (u i) D (a i) := ⟨i,hi,j,jd,g.sees hi jd ji.symm⟩
  have ma : ∀ B, Hit M C (u i) x y B → B.ncard ≤ (a i).ncard :=
    fun B hit => g.max i hi B ⟨x,hx,y,hy,hit⟩
  obtain ⟨low,rig⟩ := l.root (has _ seen) ma (mx x hx y hy _ (g.mem i hi))
  have all := (rig (low.antisymm (le _ (has _ seen)))).1
  have link : Link M C (u i) i j := ⟨g.c.1,g.bl i hi,g.dc hi,g.dc jd,ji.symm⟩
  have ge : 2 ≤ (u i).ncard := by
    have t := g.tr i hi
    have r := simple t.cir
    have := (g.equal he hi).1
    have := ncard_union_le (a i) (p i)
    have := ncard_le_ncard (g.au i hi) ((M ／ C).ground_finite.subset (g.bl i hi).sub)
    omega
  apply link.split ⟨_,g.sees hi jd ji.symm⟩ (g.own i hi) (fun m => ji (g.excl i hi j jd m)) _ ge hm
  intro B hit
  have sb : Seen M C (u i) D B := ⟨i,hi,j,jd,hit⟩
  obtain ⟨su,P,t,ip,px⟩ := chooseTrace g.c.1 g.dc hi (g.exc i hi) sb
  have eqb := all B (has B sb)
  have pt := g.rigid he hi t su ip px eqb
  subst P
  have cmp := (t.lower g.c ip (g.dc jd) (fun m => ji (px j jd m))).2
  exact ⟨t,cmp ((g.equal he hi).1.trans eqb.symm).le⟩


structure Exact (M : Matroid α) (C : Set α) (d : ℕ) : Prop where
  c : Long M C
  hm : ThreeConnected M
  four : 4 ≤ M.E.ncard
  simple : ∀ ⦃R⦄, M.IsCircuit R → 3 ≤ R.ncard
  hd : ∀ ⦃K⦄, M.IsCocircuit K → K.ncard ≤ d+2
  eq : 2 * (M.E \ C).ncard = C.ncard*d
  le : C.ncard ≤ d+2

namespace Exact
variable [M.Finite] (g : Exact M C d)
include g

lemma pos : 0 < d ∧ 0 < (M.E \ C).ncard := by
  have := g.simple g.c.1
  have := g.le
  have := g.eq
  exact ⟨by omega,by nlinarith⟩

set_option maxHeartbeats 800000 in
lemma oneBlock : Block (M ／ C) (M.E \ C) := by
  classical
  let s := blocks (M ／ C)
  have bl : ∀ U ∈ s, Block (M ／ C) U := fun _ h => mem_blocks.mp h
  have up : ∀ U ∈ s, 0 < U.ncard := fun U h =>
    (ncard_pos ((M ／ C).ground_finite.subset (bl U h).sub)).mpr (bl U h).ne
  have sum : (∑ U ∈ s, U.ncard) = (M.E \ C).ncard := by
    rw [sum_card (t := fun U : Set α => U) (fun U h => (M ／ C).ground_finite.subset (bl U h).sub)
      (blocks_disj (M := M ／ C))]
    exact congrArg Set.ncard blocks_all
  have eq : 2 * (∑ U ∈ s, U.ncard) = C.ncard * d := by rw [sum,g.eq]
  choose! T ht mx using fun (x y : α) U (hu : U ∈ s) => packMax (bl U hu) x y
  let cost := fun x y U => (T x y U).ncard
  have bill : Bill M C s Set.ncard cost C d := by
    refine ⟨Subset.rfl,?_,fun x hx y hy ne => pack_sum g.c.1 g.hd hx hy ne (ht x y),?_⟩
    · intro U us _
      obtain ⟨x,hx,y,hy,A,h⟩ := (bl U us).detect g.c.1 g.hm
      exact ⟨A,x,hx,y,hy,h⟩
    intro x hx y hy U us ex
    obtain ⟨A,ha,ma⟩ := maxSub ((M ／ C).ground_finite.subset (bl U us).sub)
      (p := Hit M C U x y) (fun _ h => h.1) ex
    have ne : x ≠ y := by obtain ⟨P,t,xp,yp⟩ := ha.2; grind
    have link : Link M C U x y := ⟨g.c.1,bl U us,hx,hy,ne⟩
    exact ⟨A,ha,(link.root ha ma (mx x y U us)).1⟩
  obtain ⟨x,hx⟩ := (ncard_pos M.ground_finite.sdiff).mp g.pos.2
  obtain ⟨U,bu,xu⟩ := hasBlock (M := M ／ C) hx
  have us : U ∈ s := mem_blocks.mpr bu
  by_cases eu : U = M.E \ C
  · rwa [← eu]
  obtain ⟨y,hy,yu⟩ := not_subset.mp (show ¬ M.E \ C ⊆ U from
    fun r => eu (Subset.antisymm bu.sub r))
  obtain ⟨V,bv,yv⟩ := hasBlock (M := M ／ C) hy
  have vs : V ∈ s := mem_blocks.mpr bv
  have uv : U ≠ V := fun e => yu (e.symm ▸ yv)
  obtain ⟨D,_,h,mi⟩ := bill.minimize g.c
  obtain ⟨u,a,p,f⟩ := h.make g.c bl mi ⟨U,us,V,vs,uv,up U us,up V vs⟩
  exact (f.impossible h eq bl (fun x _ y _ => mx x y) g.hm g.simple).elim

set_option maxHeartbeats 800000 in
lemma existsHit (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    ∃ A, Hit M C (M.E \ C) x y A := by
  let V := ({x,y} : Set α)
  have ve : V ⊆ M.E := insert_subset (g.c.1.subset_ground hx)
    (singleton_subset_iff.mpr (g.c.1.subset_ground hy))
  have vf := M.ground_finite.subset ve
  have sz : V.ncard = 2 := ncard_pair ne
  have vs : V.encard = 2 := by rw [← vf.cast_ncard_eq,sz]; norm_num
  have ge : 2 ≤ (M.E \ V).encard := by
    have := ncard_sdiff_add_ncard_of_subset ve M.ground_finite
    have := g.four
    rw [← M.ground_finite.sdiff.cast_ncard_eq]
    exact_mod_cast (show 2 ≤ (M.E \ V).ncard by omega)
  have sp : M.Spanning (M.E \ V) := by
    apply (spanning_iff_eRk_le sdiff_subset).mpr
    by_contra! l
    apply g.hm.2
    refine ⟨V,ve,by simpa [vs],by simpa using ge,?_⟩
    have vl := M.eRk_le_encard V
    rw [vs] at vl
    rw [Nat.cast_ofNat,add_comm (M.eRk V)]
    exact ENat.add_lt_add_of_lt_of_le (by simp) l vl
  have xn : x ∉ M.E \ V := fun m => m.2 (mem_insert _ _)
  obtain ⟨R,rs,hr,xr⟩ := exists_isCircuit_of_mem_closure (show x ∈ M.closure (M.E \ V) by
    rw [sp.closure_eq]; exact g.c.1.subset_ground hx) xn
  have l : Link M C (M.E \ C) x y := ⟨g.c.1,g.oneBlock,hx,hy,ne⟩
  have yr : y ∉ R := fun m => ((mem_insert_iff.mp (rs m)).resolve_left ne.symm).2 (by simp [V])
  obtain ⟨A,ha,_⟩ := l.from_cir hr (by have := hr.subset_ground; grind) xr yr
  exact ⟨A,ha⟩

set_option maxHeartbeats 800000 in
lemma roots (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    (∀ A, Hit M C (M.E \ C) x y A → 2*A.ncard = C.ncard) ∧
    ∀ D, (port M C (M.E \ C) x y).IsCocircuit D → x ∈ D → D.ncard = d+1 := by
  have l : Link M C (M.E \ C) x y := ⟨g.c.1,g.oneBlock,hx,hy,ne⟩
  obtain ⟨A,ha,ma⟩ := maxSub M.ground_finite.sdiff
    (p := Hit M C (M.E \ C) x y) (fun _ h => h.1) (g.existsHit hx hy ne)
  have cap : ∀ T, Pack M C (M.E \ C) x y T → T.ncard ≤ d := by
    intro T ht
    have u : blocks (M ／ C) = {M.E \ C} := by
      ext U
      rw [mem_blocks,Finset.mem_singleton]
      exact ⟨fun hu => hu.eq g.oneBlock hu.ne.choose_spec (hu.sub hu.ne.choose_spec),
        fun h => h.symm ▸ g.oneBlock⟩
    have r := pack_sum (T := fun _ => T) g.c.1 g.hd hx hy ne (by simpa [u])
    simpa [u] using r
  obtain ⟨le,eq⟩ := l.root ha ma cap
  have v := ha.half g.c hy
  have p := g.pos.1
  have q := g.eq
  have same : 2 * A.ncard = C.ncard := by nlinarith
  rw [← same] at q
  obtain ⟨ac,dc⟩ := eq (by nlinarith)
  exact ⟨fun B h => by rw [ac B h,same],dc⟩
end Exact


set_option maxHeartbeats 800000 in
lemma two_supports (hb : M.Indep B) {i j : α} (ne : i ≠ j)
    (hr : M.IsCircuit R) (hs : M.IsCircuit S)
    (ir : i ∈ R) (js : j ∈ S) (ib : i ∉ B) (jb : j ∉ B)
    (rs : R ⊆ insert i B) (ss : S ⊆ insert j B) (it : (R ∩ S).Nonempty) :
    ∃ L, M.IsCircuit L ∧ (R \ S) ∪ (S \ R) ⊆ L := by
  obtain ⟨t,tr,ts⟩ := it
  have ins : i ∉ S := by grind
  have jnr : j ∉ R := by grind
  obtain ⟨L,ls,hl,il⟩ := hr.strong_elimination hs tr ts ir ins
  have jl : j ∈ L := by
    by_contra jn
    have eq := (hl.eq_fundCircuit_of_subset (e := i) hb (by grind)).trans
      (hr.eq_fundCircuit_of_subset hb rs).symm
    exact (ls (eq.symm.subset tr)).2 rfl
  obtain ⟨K,ks,hk,ik⟩ := hl.strong_elimination hs jl js il ins
  have eq := (hk.eq_fundCircuit_of_subset (e := i) hb (by
    intro v hv
    obtain ⟨vl,vn⟩ := ks hv
    have m : v ∈ R ∪ S := vl.elim (fun q => (ls q).1) Or.inr
    exact m.elim (fun vr => rs vr) fun vs => Or.inr ((mem_insert_iff.mp (ss vs)).resolve_left vn))).trans
    (hr.eq_fundCircuit_of_subset hb rs).symm
  obtain ⟨W,ws,hw,jw⟩ := hl.strong_elimination hr il ir jl jnr
  have eq' := (hw.eq_fundCircuit_of_subset (e := j) hb (by
    intro v hv
    obtain ⟨vl,vn⟩ := ws hv
    have m : v ∈ R ∪ S := vl.elim (fun q => (ls q).1) Or.inl
    exact m.elim (fun vr => Or.inr ((mem_insert_iff.mp (rs vr)).resolve_left vn)) (fun vs => ss vs))).trans
    (hs.eq_fundCircuit_of_subset hb ss).symm
  subst K W
  exact ⟨L,hl,fun z m => m.elim (fun a => (ks a.1).1.resolve_right a.2)
    (fun a => (ws a.1).1.resolve_right a.2)⟩

set_option maxHeartbeats 800000 in
lemma cross_size [M.Finite] (hc : Long M C) {h : ℕ} (sz : C.ncard = 2*h)
    {i j : α} (ne : i ≠ j) (ib : i ∉ B) (jb : j ∉ B)
    (hb : (M ／ C).Indep B)
    (ta : Tr M C A P) (tb : Tr M C R Q)
    (ia : i ∈ A) (jr : j ∈ R) (as' : A ⊆ insert i B) (rs : R ⊆ insert j B)
    (ac : A.ncard = h) (rc : R.ncard = h) (pc : P.ncard = h) (qc : Q.ncard = h)
    (lo : 0 < (P ∩ Q).ncard) :
    h ≤ (A ∩ R).ncard + (P ∩ Q).ncard := by
  have pf := hc.1.finite.subset ta.sub
  have qf := hc.1.finite.subset tb.sub
  have t := ncard_union_add_ncard_inter P Q pf qf
  have ns : ¬ C ⊆ P ∪ Q := fun s => by have := ncard_le_ncard s (pf.union qf); omega
  obtain ⟨z,zc,zn⟩ := not_subset.mp ns
  have ii := ((hc.1.sdiff_singleton_isBasis zc).contract_indep_iff.mp hb).1
  have ao := ta.out
  have ro := tb.out
  have ps := ta.sub
  have qs := tb.sub
  obtain ⟨v,vp,vq⟩ := (ncard_pos (pf.inter_of_left Q)).mp lo
  obtain ⟨L,hl,ls⟩ := two_supports ii ne ta.cir tb.cir (.inl ia) (.inl jr)
    (by grind) (by grind) (by grind) (by grind) ⟨v,.inr vp,.inr vq⟩
  have ll := (ncard_le_ncard ls hl.finite).trans (hc.2 hl)
  have f := ta.cir.finite
  have g := tb.cir.finite
  rw [ncard_union_eq (show Disjoint ((A ∪ P) \ (R ∪ Q)) ((R ∪ Q) \ (A ∪ P))
    from disjoint_left.mpr fun _ h k => h.2 k.1) f.sdiff g.sdiff] at ll
  have t1 := ncard_inter_add_ncard_sdiff_eq_ncard (A ∪ P) (R ∪ Q) f
  have t2 := ncard_inter_add_ncard_sdiff_eq_ncard (R ∪ Q) (A ∪ P) g
  rw [inter_comm] at t2
  rw [ncard_union_eq (show Disjoint A P from disjoint_left.mpr (by grind)) ta.arc.finite pf] at t1
  rw [ncard_union_eq (show Disjoint R Q from disjoint_left.mpr (by grind)) tb.arc.finite qf] at t2
  have t3 := ncard_le_ncard (show (A ∪ P) ∩ (R ∪ Q) ⊆ (A ∩ R) ∪ (P ∩ Q) by grind)
    ((ta.arc.finite.inter_of_left R).union (pf.inter_of_left Q))
  have := t3.trans (ncard_union_le _ _)
  omega

set_option maxHeartbeats 800000 in
lemma crossing [M.Finite] (hc : Long M C) {h : ℕ} (sz : C.ncard = 2*h)
    {i j : α} (ne : i ≠ j) (ib : i ∉ B) (jb : j ∉ B)
    (hb : (M ／ C).Indep B)
    (ta : Tr M C A P) (tb : Tr M C R Q) (tb' : Tr M C R (C \ Q))
    (ia : i ∈ A) (jr : j ∈ R) (as' : A ⊆ insert i B) (rs : R ⊆ insert j B)
    (ac : A.ncard = h) (rc : R.ncard = h) (pc : P.ncard = h) (qc : Q.ncard = h)
    (pq : P ≠ Q) (zz : ∃ z ∈ C, z ∉ P ∧ z ∉ Q) :
    h ≤ 2 * (A ∩ R).ncard := by
  have pf := hc.1.finite.subset ta.sub
  have qf := hc.1.finite.subset tb.sub
  have t := ncard_union_add_ncard_inter P Q pf qf
  obtain ⟨z,zc,zp,zq⟩ := zz
  have lt := ncard_lt_ncard (show P ∪ Q ⊂ C from ⟨union_subset ta.sub tb.sub,
    fun s => (s zc).elim zp zq⟩) hc.1.finite
  have t1 := cross_size hc sz ne ib jb hb ta tb ia jr as' rs ac rc pc qc (by omega)
  have dm := ncard_sdiff_add_ncard_of_subset tb.sub hc.1.finite
  have tp := ta.sub
  have q : P ∩ (C \ Q) = P \ Q := by grind
  have np : ¬ P ⊆ Q := fun s => pq (eq_of_subset_of_ncard_le s (by omega) qf)
  have l : 0 < (P ∩ (C \ Q)).ncard := by
    rw [q,ncard_pos pf.sdiff]
    exact not_subset.mp np
  have t2 := cross_size hc sz ne ib jb hb ta tb' ia jr as' rs ac rc pc (by omega) l
  rw [q] at t2
  have := ncard_inter_add_ncard_sdiff_eq_ncard P Q pf
  omega



open scoped Classical
def Apart (P : Set α) (x y : α) := (x ∈ P ∧ y ∉ P) ∨ (y ∈ P ∧ x ∉ P)

lemma Exact.partition [M.Finite] (g : Exact M C d) (t : Tr M C A P) (pn : P.Nonempty)
    (zc : x ∈ C) (zp : x ∉ P) :
    2*A.ncard = C.ncard ∧ P.ncard = A.ncard ∧ Tr M C A (C \ P) := by
  obtain ⟨y,yp⟩ := pn
  have e := (g.roots (t.sub yp) zc (show y ≠ x by grind)).1 A ⟨t.out,P,t,yp,zp⟩
  obtain ⟨le,cmp⟩ := t.lower g.c yp zc zp
  have := t.size g.c
  exact ⟨e,by omega,cmp (by omega)⟩

set_option maxHeartbeats 800000 in
lemma Exact.hit_iff [M.Finite] (g : Exact M C d) (t : Tr M C A P)
    {z : α} (zc : z ∈ C) (zp : z ∉ P) (hx : x ∈ C) (hy : y ∈ C) :
    Hit M C (M.E \ C) x y A ↔ Apart P x y := by
  constructor
  · rintro ⟨_,Q,q,xq,yq⟩
    by_cases yp : y ∈ P
    · have cmp := (g.partition t ⟨y,yp⟩ zc zp).2.2
      have eq := q.uniq cmp g.c.1 hy yq (by grind)
      exact .inr ⟨yp,(eq.subset xq).2⟩
    have eq := q.uniq t g.c.1 hy yq yp
    exact .inl ⟨eq.subset xq,yp⟩
  rintro (⟨xp,yp⟩|⟨yp,xp⟩)
  · exact ⟨t.out,P,t,xp,yp⟩
  exact Hit.rev ⟨t.out,P,t,yp,xp⟩ g.c.1 hx

structure Grid (C B : Set α) (J : Finset α) (a p : α → Set α) (h d : ℕ) : Prop where
  cf : C.Finite
  cc : C.ncard = 2*h
  big : 2 ≤ h
  pos : 0 < d
  ps : ∀ i ∈ J, p i ⊆ C
  pc : ∀ i ∈ J, (p i).ncard = h
  af : ∀ i ∈ J, (a i).Finite
  ac : ∀ i ∈ J, (a i).ncard = h
  ai : ∀ i ∈ J, i ∈ a i
  ab : ∀ i ∈ J, a i ⊆ insert i B
  out : ∀ i ∈ J, i ∉ B
  dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (J.filter fun i => Apart (p i) x y).card = d
  deg : ∀ x ∈ B, (J.filter fun i => x ∈ a i).card ≤ d+1
  meet : ∀ i ∈ J, ∀ j ∈ J, p i ≠ p j → h ≤ 2*(a i ∩ a j).ncard

set_option maxHeartbeats 800000 in
lemma Exact.grid [M.Finite] (g : Exact M C d) :
    ∃ B J a p h, Grid C B J a p h d := by
  obtain ⟨z,zc⟩ := g.c.1.nonempty
  let N := M ／ C
  obtain ⟨B,b⟩ := N.exists_isBase
  let a := fun i => N.fundCircuit i B
  have ac : ∀ i ∈ N.E \ B, N.IsCircuit (a i) :=
    fun _ hi => b.fundCircuit_isCircuit hi.1 hi.2
  choose! p tr nz using fun i hi => trace_at g.c.1 (ac i hi) zc
  let J := (N.ground_finite.sdiff (t := B)).toFinset.filter (fun i => (p i).Nonempty)
  have jm : ∀ i, i ∈ J ↔ i ∈ N.E \ B ∧ (p i).Nonempty := by
    intro i; simp [J]
  have jr : ∀ i ∈ J, i ∈ N.E \ B := fun i h => ((jm i).mp h).1
  have t : ∀ i ∈ J, Tr M C (a i) (p i) := fun i h => tr i (jr i h)
  have cp := fun i h => g.partition (t i h) ((jm i).mp h).2 zc (nz i (jr i h))
  obtain ⟨x,xc,y,yc,xy⟩ := (one_lt_ncard_iff_nontrivial_and_finite.mp
    (show 1 < C.ncard by have := g.simple g.c.1; omega)).1
  obtain ⟨S,hs⟩ := g.existsHit xc yc xy
  let m := S.ncard
  have sz : C.ncard = 2*m := ((g.roots xc yc xy).1 _ hs).symm
  have ca : ∀ i ∈ J, (a i).ncard = m := by
    intro i h
    have := (cp i h).1
    omega
  have pc : ∀ i ∈ J, (p i).ncard = m := fun i h => (cp i h).2.1.trans (ca i h)
  have mb : 2 ≤ m := by have := g.simple g.c.1; omega
  have ia : ∀ i, i ∈ a i := fun _ => mem_fundCircuit _ _ _
  have as' : ∀ i, a i ⊆ insert i B := fun _ => fundCircuit_subset_insert _ _ _
  refine ⟨B,J,a,p,m,g.c.1.finite,sz,mb,g.pos.1,fun i hi => (t i hi).sub,pc,
    fun i hi => (t i hi).arc.finite,ca,fun i _ => ia i,fun i _ => as' i,fun i hi => (jr i hi).2,?_,?_,?_⟩
  · intro r rc s sc ne
    have l : Link M C (M.E \ C) r s := ⟨g.c.1,g.oneBlock,rc,sc,ne⟩
    let P := port M C (M.E \ C) r s
    have ro : r ∉ N.E := fun h => h.2 rc
    have rb : r ∉ B := fun h => ro (b.subset_ground h)
    have pi : P.Indep {r} := by simpa using (l.ind (empty_subset _)).mpr (empty_indep _)
    have pb : P.IsBase (insert r B) := by
      have k : (P ／ {r}).IsBase B := by
        unfold P; rw [l.pc]; exact (isBase_restrict_iff (M := N) Subset.rfl).mpr b.isBasis_ground
      simpa using (pi.contract_isBase_iff.mp k).1
    let K := P.fundCocircuit r (insert r B)
    have kc : P.IsCocircuit K := fundCocircuit_isCocircuit (mem_insert _ _) pb
    have rk : r ∈ K := mem_fundCocircuit _ _ _
    have kk := (g.roots rc sc ne).2 K kc rk
    have kf : K.Finite := (M.ground_finite.sdiff.insert r).subset (IsCocircuit.subset_ground kc)
    have ksub : K ⊆ insert r (insert r N.E \ insert r B) := P.fundCocircuit_subset_insert_compl _ _
    have cut : ∀ i ∈ N.E \ B, i ∈ K ↔ Apart (p i) r s := by
      intro i h
      have eq := g.hit_iff (tr i h) zc (nz i h) rc sc
      have sub := as' i
      change i ∈ P.fundCocircuit r (insert r B) ↔ _
      rw [pb.mem_fundCocircuit_iff_mem_fundCircuit,← eq]
      by_cases hit : Hit M C (M.E \ C) r s (a i)
      · have pe := (l.of_hit hit).eq_fundCircuit_of_subset (e := i) pb.indep (by grind)
        exact iff_of_true (pe.subset (mem_insert _ _)) hit
      have suba : a i ⊆ N.E := (ac i h).subset_ground
      have pe := (l.miss (ac i h) suba hit).eq_fundCircuit_of_subset (e := i) pb.indep (by grind)
      exact iff_of_false (fun m => ro (suba (pe.symm.subset m))) hit
    have e : ↑(J.filter fun i => Apart (p i) r s) = K \ {r} := by
      ext i
      simp only [Finset.mem_coe,Finset.mem_filter,jm,mem_sdiff,mem_singleton_iff]
      constructor
      · exact fun h => ⟨(cut _ h.1.1).mpr h.2,fun e => ro (e ▸ h.1.1.1)⟩
      rintro ⟨ik,ir⟩
      have hi : i ∈ N.E \ B := by grind
      have ap := (cut i hi).mp ik
      exact ⟨⟨hi,ap.elim (fun h => ⟨r,h.1⟩) (fun h => ⟨s,h.1⟩)⟩,ap⟩
    have cd := ncard_sdiff_singleton_add_one rk kf
    rw [← e,Set.ncard_coe_finset] at cd
    omega
  · intro r rb
    let K := N.fundCocircuit r B
    have hk : N.IsCocircuit K := fundCocircuit_isCocircuit rb b
    have le := g.hd hk.of_contract
    have sub : ↑(J.filter fun i => r ∈ a i) ⊆ K \ {r} := by
      intro i h
      obtain ⟨hi,ri⟩ := Finset.mem_filter.mp h
      exact ⟨b.mem_fundCocircuit_iff_mem_fundCircuit.mpr ri,fun e => (jr i hi).2 ((show i = r from e).symm ▸ rb)⟩
    have kf := hk.isCircuit.finite
    have := ncard_sdiff_singleton_add_one (show r ∈ K from mem_fundCocircuit _ _ _) kf
    have ll := ncard_le_ncard sub kf.sdiff
    rw [ncard_coe_finset] at ll
    omega
  intro i hi j hj pq
  exact crossing g.c sz (show i ≠ j from fun e => pq (congrArg p e)) (jr i hi).2 (jr j hj).2
    b.indep (t i hi) (t j hj) (cp j hj).2.2 (ia i) (ia j) (as' i) (as' j)
    (ca i hi) (ca j hj) (pc i hi) (pc j hj) pq ⟨z,zc,nz i (jr i hi),nz j (jr j hj)⟩


noncomputable def mass (X P : Set α) := 2 * (X ∩ P).ncard * (X \ P).ncard

lemma filter_card (hf : X.Finite) (P : Set α) :
    (hf.toFinset.filter (· ∈ P)).card = (X ∩ P).ncard := by
  rw [← ncard_coe_finset]
  congr 1
  ext x
  simp

set_option maxHeartbeats 800000 in
lemma mass_count (hf : X.Finite) (P : Set α) :
    mass X P = ∑ x ∈ hf.toFinset, ∑ y ∈ hf.toFinset, if Apart P x y then 1 else 0 := by
  let F := hf.toFinset
  have a := filter_card hf P
  have b : (F.filter fun y => y ∉ P).card = (X \ P).ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext x
    simp [F]
  have one : ∀ x, (∑ y ∈ F, if Apart P x y then 1 else 0) =
      (if x ∈ P then (X \ P).ncard else 0) + (if x ∉ P then (X ∩ P).ncard else 0) := by
    intro x
    by_cases xp : x ∈ P
    · simp only [Apart,xp,true_and,not_true_eq_false,and_false,or_false,ite_true,ite_false,add_zero]
      rw [Finset.sum_boole]; exact b
    simpa [xp,Apart,Finset.sum_boole,F] using a
  change _ = ∑ x ∈ F, ∑ y ∈ F, _
  simp_rw [one]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,a,b]
  unfold mass; ring

namespace Grid
variable {J : Finset α} {a p : α → Set α} {h : ℕ} {i j : α}
variable (G : Grid C B J a p h d)
include G

set_option maxHeartbeats 800000 in
lemma sum_mass (xs : X ⊆ C) :
    (∑ j ∈ J, mass X (p j)) = X.ncard * ((X.ncard-1)*d) := by
  have xf := G.cf.subset xs
  let F := xf.toFinset
  have fm : ∀ x, x ∈ F ↔ x ∈ X := fun _ => xf.mem_toFinset
  have fc : F.card = X.ncard := (ncard_eq_toFinset_card X xf).symm
  have row : ∀ x ∈ F, (∑ y ∈ F, ∑ j ∈ J, if Apart (p j) x y then 1 else 0)
      = (X.ncard-1)*d := by
    intro x hx
    have r : ∀ y ∈ F, (∑ j ∈ J, if Apart (p j) x y then 1 else 0) =
        if y ≠ x then d else 0 := by
      intro y hy
      by_cases ne : y = x
      · subst y; simp [Apart]
      simpa [ne,Finset.sum_boole] using G.dist x (xs ((fm _).mp hx)) y (xs ((fm _).mp hy)) (Ne.symm ne)
    rw [Finset.sum_congr rfl r,← Finset.sum_filter,show (F.filter fun y => y ≠ x) = F.erase x
        by ext y; simp [and_comm],Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx,fc]
  simp_rw [mass_count xf]
  rw [Finset.sum_comm]
  change (∑ x ∈ F, ∑ j ∈ J, ∑ y ∈ F, _) = _
  calc
    _ = ∑ _x ∈ F, (X.ncard - 1)*d := Finset.sum_congr rfl fun x hx => by
      rw [Finset.sum_comm]; exact row x hx
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,fc]

set_option maxHeartbeats 800000 in
lemma total : J.card*h = (2*h-1)*d := by
  have eq := G.sum_mass (Subset.rfl : C ⊆ C)
  have e : ∀ i ∈ J, mass C (p i) = 2*h*h := by
    intro i hi
    have := ncard_sdiff_add_ncard_of_subset (G.ps i hi) G.cf
    have := G.pc i hi
    have := G.cc
    rw [mass,inter_eq_self_of_subset_right (G.ps i hi),G.pc i hi,show (C \ p i).ncard = h by omega]
  rw [Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul,G.cc] at eq
  have := G.big
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*h by omega)
  rw [← eq]; ring

set_option maxHeartbeats 800000 in
lemma deg_sum (hi : i ∈ J) :
    (∑ j ∈ J.erase i, (a i ∩ a j).ncard) ≤ (h-1)*d := by
  have fi := G.af i hi
  let F := (fi.sdiff (t := {i})).toFinset
  have fe : ∀ x, x ∈ F ↔ x ∈ a i ∧ x ≠ i := by intro x; simp [F]
  have fc : F.card = h-1 := by
    rw [show F.card = (a i \ {i}).ncard from (ncard_eq_toFinset_card _ fi.sdiff).symm,
      ncard_sdiff_singleton_of_mem (G.ai i hi),G.ac i hi]
  have col : ∀ j ∈ J.erase i, (a i ∩ a j).ncard =
      ∑ x ∈ F, if x ∈ a j then 1 else 0 := by
    intro j hj
    obtain ⟨ne,jm⟩ := Finset.mem_erase.mp hj
    have ij : i ∉ a j := fun m => G.out i hi ((mem_insert_iff.mp (G.ab j jm m)).resolve_left ne.symm)
    have e : (a i \ {i}) ∩ a j = a i ∩ a j := by grind
    rw [Finset.sum_boole,← e]
    exact (filter_card fi.sdiff (a j)).symm
  have row : ∀ x ∈ F, (∑ j ∈ J.erase i, if x ∈ a j then 1 else 0) ≤ d := by
    intro x hx
    obtain ⟨xa,ne⟩ := (fe x).mp hx
    have xb := (mem_insert_iff.mp (G.ab i hi xa)).resolve_left ne
    have := G.deg x xb
    rw [Finset.sum_boole,Finset.filter_erase,Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi,xa⟩)]
    exact_mod_cast Nat.sub_le_iff_le_add.mpr this
  rw [Finset.sum_congr rfl col,Finset.sum_comm]
  simpa only [Finset.sum_const,smul_eq_mul,fc] using Finset.sum_le_sum row

set_option maxHeartbeats 800000 in
lemma point (hi : i ∈ J) (hj : j ∈ J) :
    mass (p i) (p j) ≤ h * (a i ∩ a j).ncard := by
  by_cases eq : p i = p j
  · simp [mass,eq]
  have meet := G.meet _ hi _ hj eq
  have e := ncard_inter_add_ncard_sdiff_eq_ncard (p i) (p j) (G.cf.subset (G.ps i hi))
  rw [G.pc i hi] at e
  unfold mass
  have bound := four_mul_le_sq_add (p i ∩ p j).ncard (p i \ p j).ncard
  rw [e] at bound
  nlinarith [Nat.mul_le_mul_left h meet]

set_option maxHeartbeats 800000 in
lemma sat (hi : i ∈ J) :
    ∀ j ∈ J.erase i, mass (p i) (p j) = h * (a i ∩ a j).ncard := by
  have low : (∑ j ∈ J.erase i, mass (p i) (p j)) = h*((h-1)*d) := by
    have := G.sum_mass (G.ps i hi)
    rw [← Finset.add_sum_erase _ _ hi,G.pc i hi] at this
    simpa [mass] using this
  intro j hj
  refine (G.point hi (Finset.mem_erase.mp hj).2).eq_of_not_lt fun lt => ?_
  have l := Finset.sum_lt_sum (s := J.erase i)
    (f := fun k => mass (p i) (p k)) (g := fun k => h*(a i ∩ a k).ncard)
    (fun k hk => G.point hi (Finset.mem_erase.mp hk).2) ⟨j,hj,lt⟩
  rw [low,← Finset.mul_sum] at l
  exact l.not_ge (Nat.mul_le_mul_left h (G.deg_sum hi))



set_option maxHeartbeats 800000 in
lemma inj : Set.InjOn p J := by
  intro i hi j hj eq
  by_contra ne
  have z := G.sat hi j (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩)
  have hp : 0 < h := by have := G.big; omega
  have ze : (a i ∩ a j).ncard = 0 := by
    have l : h*(a i ∩ a j).ncard = 0 := by rw [← z]; simp [eq,mass]
    exact (mul_eq_zero.mp l).resolve_left hp.ne'
  have dis := (ncard_eq_zero ((G.af i hi).inter_of_left (a j))).mp ze
  obtain ⟨x,px,y,py,xy⟩ := (one_lt_ncard_iff_nontrivial_and_finite.mp
    (show 1 < (p i).ncard by rw [G.pc i hi]; have := G.big; omega)).1
  have dist := G.dist x (G.ps i hi px) y (G.ps i hi py) xy
  obtain ⟨k,km⟩ := Finset.card_pos.mp (dist.symm ▸ G.pos : 0 < (J.filter fun t => Apart (p t) x y).card)
  obtain ⟨hk,ap⟩ := Finset.mem_filter.mp km
  have ik : p i ≠ p k := by
    intro e
    rw [← e] at ap
    exact ap.elim (fun a => a.2 py) (fun a => a.2 px)
  have jk : p j ≠ p k := eq ▸ ik
  have ink : i ≠ k := fun f => ik (congrArg p f)
  have jnk : j ≠ k := fun f => jk (congrArg p f)
  have kb := G.out k hk
  have k1 : k ∉ a i := fun m => kb ((mem_insert_iff.mp (G.ab i hi m)).resolve_left ink.symm)
  have k2 : k ∉ a j := fun m => kb ((mem_insert_iff.mp (G.ab j hj m)).resolve_left jnk.symm)
  have sum := ncard_le_ncard (show (a i ∩ a k) ∪ (a j ∩ a k) ⊆ a k \ {k} by grind) (G.af k hk).sdiff
  have dj : Disjoint (a i ∩ a k) (a j ∩ a k) :=
    (disjoint_iff_inter_eq_empty.mpr dis).mono inter_subset_left inter_subset_left
  rw [ncard_union_eq dj ((G.af i hi).inter_of_left _) ((G.af j hj).inter_of_left _),
    ncard_sdiff_singleton_of_mem (G.ai k hk),G.ac k hk] at sum
  have := G.meet i hi k hk ik
  have := G.meet j hj k hk jk
  omega

set_option maxHeartbeats 800000 in
lemma small : d ≤ h := by
  have big := G.big
  have pos := G.pos
  have tot := G.total
  have jp : 0 < J.card := by
    by_contra! j0
    rw [show J.card = 0 by omega,zero_mul] at tot
    have := Nat.mul_pos (show 0 < 2*h-1 by omega) pos
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp jp
  have each : ∀ j ∈ J.erase i, h*h ≤ 2*mass (p i) (p j) := by
    intro j hj
    obtain ⟨ne,jm⟩ := Finset.mem_erase.mp hj
    have n : p i ≠ p j := fun e => ne (G.inj hi jm e).symm
    have l := Nat.mul_le_mul_left h (G.meet i hi j jm n)
    rw [G.sat hi j hj]
    nlinarith
  have sm := Finset.sum_le_sum each
  have tm := G.sum_mass (G.ps i hi)
  rw [← Finset.add_sum_erase _ _ hi,G.pc i hi,show mass (p i) (p i) = 0 by simp [mass],
    zero_add] at tm
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hi,← Finset.mul_sum,tm,
    Nat.sub_mul,one_mul,← mul_assoc] at sm
  have le : (J.card*h)*h ≤ 2*(h*((h-1)*d)) + h*h := by omega
  rw [tot] at le
  apply le_of_mul_le_mul_left _ (show 0 < h by omega)
  rw [Nat.sub_mul,one_mul] at le
  have eq : (2*h*d - d)*h + d*h = 2*h*d*h := by
    rw [← add_mul,Nat.sub_add_cancel (by nlinarith)]
  have sub : (h-1)*d + d = h*d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  nlinarith [congrArg (fun z => h*z) sub]

end Grid

set_option maxHeartbeats 800000 in
lemma Exact.sizes [M.Finite] (g : Exact M C d) : C.ncard = 4 ∧ d = 2 ∧ M.E.ncard = 8 := by
  obtain ⟨B,J,a,p,h,G⟩ := g.grid
  have := G.small
  have := G.cc
  have := G.big
  have := g.le
  have := ncard_sdiff_add_ncard_of_subset g.c.1.subset_ground M.ground_finite
  have eq := g.eq
  rw [show d = 2 by omega] at eq
  omega

end CubeBound




/- 八元素情形的引理摘自 @Cameron-Lyons 的上游 R1.H1 证明。
   lefttosolve2/open-math-agents, 2ba958218c85945e8a19307aa663f5479b57b7b2
   proofs/opg-equality-in-a-matroidal-circumference-bound.R1.H1.lean
   省略了周长为三的独立分支以及原文件末尾的分类讨论。 -/
open Finset renaming mem_filter → 𝒪,mem_image → 𝒵,card_insert_of_notMem → 𝒶,sum_filter_add_sum_filter_not → 𝒷,sum_insert → 𝒽,card_insert_le → 𝒿,sum_eq_zero → 𝓁,mem_attach → 𝓂,sum_congr → 𝓃,eq_of_subset_of_card_le → 𝓅,univ → 𝓆,card_pos → 𝓇,mem_singleton → 𝓌,card_eq_two → 𝓎,mem_insert → 𝓏,sum_image → 𝓑,sum_pair → 𝓒,sum_singleton → 𝓠,sum_const → 𝓢,sum_bij → 𝓣,sum_add_distrib → 𝓥,notMem_erase → 𝓦,mem_univ → 𝓧,mem_insert_self → 𝓨,insert_subset → 𝓩,erase_subset → 𝓪,coe_singleton → 𝓫,coe_insert → 𝓬,card_singleton → 𝓭,card_le_card → 𝓮,card_image_of_injective → 𝓯,card_image_of_injOn → 𝓰,card_erase_of_mem → 𝓱,card_bij → 𝓲
open Nat renaming dvd_of_mod_eq_zero → 𝓍,succ_le_succ → 𝓗
open Set renaming mem_singleton_iff → 𝒜,mem_insert_iff → 𝒞,insert_subset → 𝒢,singleton_subset_iff → 𝒥,sdiff_subset → 𝒦,union_subset → 𝒩,subset_insert → 𝒬,inter_subset_right → 𝒱,sdiff_sdiff_cancel_left → 𝒲,inter_subset_left → 𝒳,exists_of_ssubset → 𝒴,mem_sdiff → 𝒸,disjoint_iff_inter_eq_empty → 𝒹,empty_subset → 𝒻,subset_sdiff_singleton → 𝒾,encard_le_encard → 𝓀,eq_empty_iff_forall_notMem → 𝓈,not_nonempty_iff_eq_empty → 𝓉,mem_empty_iff_false → 𝓋,singleton_union → 𝓐,mem_inter_iff → 𝓓,disjoint_left → 𝓔,diff_eq_empty → 𝓖,union_comm → 𝓘
open Set.Subset renaming antisymm → 𝒯,rfl → 𝒰
open ZMod renaming natCast_eq_zero_iff → 𝓊

namespace MatroidCircEq

open Set OMA.S_opg_equality_in_a_matroidal_circumference_bound

/- ### Part 1: Natural-Number Rank and Cardinality Helpers -/

private noncomputable def rkN {α : Type} (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

private noncomputable def cardN {α : Type} (X : Set α) : ℕ :=
  X.encard.toNat

private lemma encard_ne_top_of_sub {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : X.encard ≠ ⊤ :=
  (M.ground_finite.subset hX).encard_lt_top.ne

private lemma eRk_ne_top {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    M.eRk X ≠ ⊤ :=
  ((M.eRk_le_eRank X).trans_lt (M.eRank_le_encard_ground.trans_lt M.ground_finite.encard_lt_top)).ne

private lemma coe_cardN {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : (cardN X : ℕ∞) = X.encard :=
  ENat.natCast_toNat (encard_ne_top_of_sub hX)

private lemma coe_rkN {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    (rkN M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (eRk_ne_top M X)

private lemma coe_rkN_ground {α : Type} (M : Matroid α) [M.Finite] :
    (rkN M M.E : ℕ∞) = M.eRank := by
  rw [coe_rkN, Matroid.eRk_ground]

private lemma cardN_mono {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊆ Y) (hY : Y ⊆ M.E) : cardN X ≤ cardN Y := by
  have h1 : (cardN X : ℕ∞) ≤ (cardN Y : ℕ∞) := by
    rw [coe_cardN (hXY.trans hY), coe_cardN hY]
    exact 𝓀                    hXY
  exact_mod_cast h1

private lemma cardN_lt_of_ssubset {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊂ Y) (hY : Y ⊆ M.E) : cardN X < cardN Y := by
  have hfin : X.Finite := M.ground_finite.subset (hXY.subset.trans hY)
  have h1 : X.encard < Y.encard := hfin.encard_lt_encard hXY
  rw [← coe_cardN (hXY.subset.trans hY), ← coe_cardN hY] at h1
  exact_mod_cast h1

private lemma cardN_eq_zero_iff {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) : cardN X = 0 ↔ X = ∅ := by
  rw [← Set.encard_eq_zero, ← coe_cardN hX]
  exact_mod_cast Iff.rfl

private lemma cardN_insert_of_notMem {α : Type} {M : Matroid α} [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) (heX : e ∉ X) (hX : X ⊆ M.E) :
    cardN (insert e X) = cardN X + 1 := by
  have hsub : insert e X ⊆ M.E := 𝒢                 he hX
  have h1 : (cardN (insert e X) : ℕ∞) = (cardN X : ℕ∞) + 1 := by
    rw [coe_cardN hsub, coe_cardN hX, Set.encard_insert_of_notMem heX]
  exact_mod_cast h1

private lemma cardN_sdiff_add {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊆ Y) (hY : Y ⊆ M.E) :
    cardN (Y \ X) + cardN X = cardN Y := by
  have h1 : ((cardN (Y \ X) : ℕ∞) + (cardN X : ℕ∞)) = (cardN Y : ℕ∞) := by
    rw [coe_cardN (𝒦.trans               hY), coe_cardN (hXY.trans hY), coe_cardN hY,
      Set.encard_sdiff_add_encard_of_subset hXY]
  exact_mod_cast h1

private lemma cardN_union_add_inter {α : Type} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    cardN (X ∪ Y) + cardN (X ∩ Y) = cardN X + cardN Y := by
  have h1 : ((cardN (X ∪ Y) : ℕ∞) + (cardN (X ∩ Y) : ℕ∞)) =
      (cardN X : ℕ∞) + (cardN Y : ℕ∞) := by
    rw [coe_cardN (𝒩                hX hY), coe_cardN (𝒳.trans                     hX),
      coe_cardN hX, coe_cardN hY, Set.encard_union_add_encard_inter]
  exact_mod_cast h1

private lemma cardN_singleton {α : Type} {M : Matroid α} [M.Finite]
    {e : α} (he : e ∈ M.E) : cardN ({e} : Set α) = 1 := by
  have h1 : (cardN ({e} : Set α) : ℕ∞) = 1 := by
    rw [coe_cardN (𝒥.mpr                        he), Set.encard_singleton]
  exact_mod_cast h1

private lemma cardN_pair {α : Type} {M : Matroid α} [M.Finite]
    {a b : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hab : a ≠ b) :
    cardN ({a, b} : Set α) = 2 := by
  rw [cardN_insert_of_notMem ha (by simp [hab]) (𝒥.mpr                        hb),
    cardN_singleton hb]

private lemma cardN_triple {α : Type} {M : Matroid α} [M.Finite]
    {a b c : α} (ha : a ∈ M.E) (hb : b ∈ M.E) (hc : c ∈ M.E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cardN ({a, b, c} : Set α) = 3 := by
  rw [cardN_insert_of_notMem ha (by simp [hab, hac])
    (𝒢                 hb (𝒥.mpr                        hc)),
    cardN_pair hb hc hbc]

private lemma rkN_mono {α : Type} (M : Matroid α) [M.Finite] {X Y : Set α} (hXY : X ⊆ Y) :
    rkN M X ≤ rkN M Y := by
  have h1 : (rkN M X : ℕ∞) ≤ (rkN M Y : ℕ∞) := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_mono hXY
  exact_mod_cast h1

private lemma rkN_le_cardN {α : Type} (M : Matroid α) [M.Finite] {X : Set α} (hX : X ⊆ M.E) :
    rkN M X ≤ cardN X := by
  have h1 : (rkN M X : ℕ∞) ≤ (cardN X : ℕ∞) := by
    rw [coe_rkN, coe_cardN hX]
    exact M.eRk_le_encard X
  exact_mod_cast h1

private lemma rkN_le_rankN {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    rkN M X ≤ rkN M M.E := by
  have h1 : (rkN M X : ℕ∞) ≤ (rkN M M.E : ℕ∞) := by
    rw [coe_rkN, coe_rkN_ground]
    exact M.eRk_le_eRank X
  exact_mod_cast h1

private lemma rkN_closure {α : Type} (M : Matroid α) [M.Finite] (X : Set α) :
    rkN M (M.closure X) = rkN M X := by
  have h1 : (rkN M (M.closure X) : ℕ∞) = (rkN M X : ℕ∞) := by
    rw [coe_rkN, coe_rkN, M.eRk_closure_eq]
  exact_mod_cast h1

private lemma rkN_submod {α : Type} (M : Matroid α) [M.Finite] (X Y : Set α) :
    rkN M (X ∩ Y) + rkN M (X ∪ Y) ≤ rkN M X + rkN M Y := by
  have h1 : (rkN M (X ∩ Y) : ℕ∞) + (rkN M (X ∪ Y) : ℕ∞) ≤
      (rkN M X : ℕ∞) + (rkN M Y : ℕ∞) := by
    rw [coe_rkN, coe_rkN, coe_rkN, coe_rkN]
    exact M.eRk_inter_add_eRk_union_le X Y
  exact_mod_cast h1

private lemma rkN_insert_le {α : Type} (M : Matroid α) [M.Finite] (e : α) (X : Set α) :
    rkN M (insert e X) ≤ rkN M X + 1 := by
  have h1 : (rkN M (insert e X) : ℕ∞) ≤ (rkN M X : ℕ∞) + 1 := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_insert_le_add_one e X
  exact_mod_cast h1

private lemma rkN_insert_of_notMem_closure {α : Type} (M : Matroid α) [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) (hecl : e ∉ M.closure X) :
    rkN M (insert e X) = rkN M X + 1 := by
  have h1 : (rkN M (insert e X) : ℕ∞) = (rkN M X : ℕ∞) + 1 := by
    rw [coe_rkN, coe_rkN]
    exact M.eRk_insert_eq_add_one ⟨he, hecl⟩
  exact_mod_cast h1

private lemma mem_closure_of_mem {α : Type} (M : Matroid α) {X : Set α} {x : α}
    (hx : x ∈ X) (hxE : x ∈ M.E) : x ∈ M.closure X :=
  M.closure_subset_closure (𝒥.mpr                        hx)
    (M.subset_closure {x} (𝒥.mpr                        hxE) rfl)

private lemma mem_closure_iff_rkN_insert {α : Type} (M : Matroid α) [M.Finite]
    {e : α} {X : Set α} (he : e ∈ M.E) :
    e ∈ M.closure X ↔ rkN M (insert e X) = rkN M X := by
  constructor
  · intro hmem
    have h1 : M.eRk (insert e X) = M.eRk (insert e (X ∩ M.E)) := by
      rw [← M.eRk_inter_ground (insert e X), Set.insert_inter_of_mem he]
    have hsub : insert e (X ∩ M.E) ⊆ M.closure (X ∩ M.E) :=
      𝒢                 (by simpa [Matroid.closure_inter_ground] using hmem) (M.subset_closure (X ∩ M.E))
    have hle : rkN M (insert e X) ≤ rkN M X := by
      have h2 : M.eRk (insert e X) ≤ M.eRk X := by
        rw [h1]
        exact (M.eRk_mono hsub).trans (by rw [M.eRk_closure_eq, M.eRk_inter_ground])
      rw [← coe_rkN, ← coe_rkN] at h2
      exact_mod_cast h2
    exact le_antisymm hle (rkN_mono M (𝒬                 e X))
  · intro heq
    by_contra hnot
    have h1 := rkN_insert_of_notMem_closure M he hnot
    omega

private lemma rkN_indep_iff {α : Type} (M : Matroid α) [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) :
    M.Indep X ↔ rkN M X = cardN X := by
  constructor
  · intro hI
    have h1 : (rkN M X : ℕ∞) = (cardN X : ℕ∞) := by
      rw [coe_rkN, coe_cardN hX, hI.eRk_eq_encard]
    exact_mod_cast h1
  · intro heq
    obtain ⟨I, hI⟩ := M.exists_isBasis X
    have hIX : I ⊆ X := hI.subset
    have hIcard : cardN I = rkN M X := by
      have h1 : (cardN I : ℕ∞) = (rkN M X : ℕ∞) := by
        rw [coe_cardN (hIX.trans hX), coe_rkN, hI.encard_eq_eRk]
      exact_mod_cast h1
    have hIeq : I = X := by
      by_contra hne
      have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hIX, hne⟩) hX
      omega
    exact hIeq ▸ hI.indep

private lemma rkN_circuit {α : Type} (M : Matroid α) [M.Finite]
    {C : Set α} (hC : M.IsCircuit C) :
    rkN M C + 1 = cardN C := by
  have h1 : (rkN M C : ℕ∞) + 1 = (cardN C : ℕ∞) := by
    rw [coe_rkN, coe_cardN hC.subset_ground, hC.eRk_add_one_eq]
  exact_mod_cast h1

private lemma rkN_dual {α : Type} (M : Matroid α) [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) :
    rkN M✶ X + rkN M M.E = rkN M (M.E \ X) + cardN X := by
  have h1 : (rkN M✶ X : ℕ∞) + (rkN M M.E : ℕ∞) =
      (rkN M (M.E \ X) : ℕ∞) + (cardN X : ℕ∞) := by
    rw [coe_rkN, coe_rkN_ground, coe_rkN, coe_cardN hX]
    exact Matroid.eRk_dual_add_eRank M X hX
  exact_mod_cast h1

private lemma rkN_total_dual {α : Type} (M : Matroid α) [M.Finite] :
    rkN M M.E + rkN M✶ M.E = cardN M.E := by
  have h := rkN_dual M (𝒰              : M.E ⊆ M.E)
  have hempty : rkN M (M.E \ M.E) = 0 := by
    simp [rkN]
  rw [hempty, zero_add] at h
  omega

private lemma rkN_closure_union {α : Type} (M : Matroid α) [M.Finite] (X Y : Set α) :
    rkN M (M.closure X ∪ Y) = rkN M (X ∪ Y) := by
  have h1 : M.closure (M.closure X ∪ Y) = M.closure (X ∪ Y) := by
    rw [Matroid.closure_union_closure_left_eq]
  rw [← rkN_closure M (M.closure X ∪ Y), h1, rkN_closure]

private lemma cardN_circuit_le_circ {α : Type} (M : Matroid α) [M.Finite]
    {c : ℕ} (hc : circumference M = c) {C : Set α} (hC : M.IsCircuit C) :
    cardN C ≤ c := by
  have hle : C.encard ≤ circumference M :=
    le_iSup₂ (f := fun (S : Set α) (_ : S ∈ {S : Set α | M.IsCircuit S}) => S.encard) C hC
  rw [hc, ← coe_cardN hC.subset_ground] at hle
  exact_mod_cast hle

private lemma exists_circuit_of_circ {α : Type} (M : Matroid α) [M.Finite]
    {c : ℕ} (hc : circumference M = c) (hcpos : 0 < c) :
    ∃ C : Set α, M.IsCircuit C ∧ cardN C = c := by
  by_contra hno
  have hlt : ∀ C : Set α, M.IsCircuit C → C.encard ≤ ((c - 1 : ℕ) : ℕ∞) := by
    intro C hC
    have hle := cardN_circuit_le_circ M hc hC
    have hne : cardN C ≠ c := fun h => hno ⟨C, hC, h⟩
    rw [← coe_cardN hC.subset_ground]
    exact_mod_cast (show cardN C ≤ c - 1 by omega)
  have hsup : circumference M ≤ ((c - 1 : ℕ) : ℕ∞) := iSup₂_le hlt
  rw [hc] at hsup
  have hle' : c ≤ c - 1 := by exact_mod_cast hsup
  omega

private lemma threeConnected_rkN_one {α : Type} (M : Matroid α) [M.Finite]
    (h3c : ThreeConnected M) {X : Set α} (hX : X ⊆ M.E)
    (h1 : 1 ≤ cardN X) (h2 : 1 ≤ cardN (M.E \ X)) :
    rkN M M.E + 1 ≤ rkN M X + rkN M (M.E \ X) := by
  by_contra hlt
  apply h3c.1
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · rw [← coe_cardN hX]; exact_mod_cast h1
  · rw [← coe_cardN 𝒦              ]; exact_mod_cast h2
  · rw [← coe_rkN, ← coe_rkN, ← coe_rkN_ground]; exact_mod_cast (show rkN M X + rkN M (M.E \ X) < rkN M M.E + 1 by omega)

private lemma threeConnected_rkN_two {α : Type} (M : Matroid α) [M.Finite]
    (h3c : ThreeConnected M) {X : Set α} (hX : X ⊆ M.E)
    (h1 : 2 ≤ cardN X) (h2 : 2 ≤ cardN (M.E \ X)) :
    rkN M M.E + 2 ≤ rkN M X + rkN M (M.E \ X) := by
  by_contra hlt
  apply h3c.2
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · rw [← coe_cardN hX]; exact_mod_cast h1
  · rw [← coe_cardN 𝒦              ]; exact_mod_cast h2
  · rw [← coe_rkN, ← coe_rkN, ← coe_rkN_ground]; exact_mod_cast (show rkN M X + rkN M (M.E \ X) < rkN M M.E + 2 by omega)

private lemma three_le_cardN_circuit {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M) {C : Set α} (hC : M.IsCircuit C) :
    3 ≤ cardN C := by
  have hsub := hC.subset_ground
  have hrkC := rkN_circuit M hC
  have hne : 1 ≤ cardN C := by
    by_contra h0
    have hC0 : C = ∅ := (cardN_eq_zero_iff hsub).mp (by omega)
    exact hC.nonempty.ne_empty hC0
  have hpart := cardN_sdiff_add hsub 𝒰
  have hrkCompl := rkN_le_rankN M (M.E \ C)
  by_contra hlt3
  have h12 : cardN C = 1 ∨ cardN C = 2 := by omega
  rcases h12 with hc1 | hc2
  · have := threeConnected_rkN_one M h3c hsub (by omega) (by omega)
    omega
  · have := threeConnected_rkN_two M h3c hsub (by omega) (by omega)
    omega

private lemma indep_of_cardN_le_two {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M)
    {X : Set α} (hX : X ⊆ M.E) (hcard : cardN X ≤ 2) :
    M.Indep X := by
  by_contra hdep
  obtain ⟨C, hCX, hC⟩ := (M.not_indep_iff hX).mp hdep |>.exists_isCircuit_subset
  have h3 := three_le_cardN_circuit M h4 h3c hC
  have hle := cardN_mono hCX hX
  omega

private lemma rkN_eq_cardN_of_le_two {α : Type} (M : Matroid α) [M.Finite]
    (h4 : 4 ≤ cardN M.E) (h3c : ThreeConnected M)
    {X : Set α} (hX : X ⊆ M.E) (hcard : cardN X ≤ 2) :
    rkN M X = cardN X :=
  (rkN_indep_iff M hX).mp (indep_of_cardN_le_two M h4 h3c hX hcard)

private lemma exists_two_mem_sdiff {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) (hcard : 2 ≤ cardN X) :
    ∃ a b : α, a ∈ X ∧ b ∈ X ∧ a ≠ b := by
  have hne : X.Nonempty := by
    by_contra hemp
    rw [𝓉                            ] at hemp
    have := (cardN_eq_zero_iff hX).mpr hemp
    omega
  obtain ⟨a, ha⟩ := hne
  have hne2 : (X \ {a}).Nonempty := by
    by_contra hemp
    rw [𝓉                            ] at hemp
    have h1 := cardN_sdiff_add (𝒥.mpr                        ha) hX
    rw [hemp, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, cardN_singleton (hX ha)] at h1
    omega
  obtain ⟨b, hbX, hba⟩ := hne2
  exact ⟨a, b, ha, hbX, Ne.symm hba⟩

private lemma exists_mem_of_cardN_pos {α : Type} {M : Matroid α} [M.Finite]
    {X : Set α} (hX : X ⊆ M.E) (hcard : 1 ≤ cardN X) :
    ∃ a : α, a ∈ X := by
  by_contra hno
  have hemp : X = ∅ := 𝓈.mpr                              fun a ha => hno ⟨a, ha⟩
  have := (cardN_eq_zero_iff hX).mpr hemp
  omega

/- ### Part 3: Rank Determination on `|E| = 8` (`r(M) = r(M✶) = 4`) -/

private lemma rkN_ge_four_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (h3c : ThreeConnected M)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    4 ≤ rkN M M.E := by
  have h4 : 4 ≤ cardN M.E := by omega
  obtain ⟨C₄, hC₄, hC₄card⟩ := exists_circuit_of_circ M (c := 4) hc4 (by omega)
  have hC₄rk : rkN M C₄ = 3 := by have := rkN_circuit M hC₄; omega
  have hge3 : 3 ≤ rkN M M.E := by rw [← hC₄rk]; exact rkN_le_rankN M C₄
  by_contra hlt4
  have hrk3 : rkN M M.E = 3 := by omega
  -- Every line `L = M.closure {a, b}` (`a ≠ b`) has `rkN M L = 2`, hence `M.E \ L` is a cocircuit, hence `cardN L ≥ 4`!
  have hline_ge4 : ∀ a b : α, a ∈ M.E → b ∈ M.E → a ≠ b →
      4 ≤ cardN (M.closure {a, b}) := by
    intro a b ha hb hab
    let L : Set α := M.closure {a, b}
    have hLsub : L ⊆ M.E := M.closure_subset_ground _
    have hLrk : rkN M L = 2 := by
      rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
        (𝒢                 ha (𝒥.mpr                        hb))
        (by rw [cardN_pair ha hb hab]), cardN_pair ha hb hab]
    let D : Set α := M.E \ L
    have hDsub : D ⊆ M.E := 𝒦
    have hDrk : rkN M✶ D + 1 = cardN D := by
      have h1 := rkN_dual M hDsub
      have hdiff : M.E \ D = L := 𝒲                         hLsub
      rw [hdiff, hrk3, hLrk] at h1
      omega
    have hDdep : M✶.Dep D := (M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hDsub)).mp fun hind => by
      have := (rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hDsub)).mp hind
      omega
    have hDssub : ∀ x ∈ D, M✶.Indep (D \ {x}) := by
      intro x hxD
      have hxsub : D \ {x} ⊆ M.E := 𝒦.trans               hDsub
      rw [rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hxsub)]
      have hdiff : M.E \ (D \ {x}) = insert x L := by
        ext z; simp only [D, 𝒸           , 𝒞                 ]
        constructor
        · intro ⟨hzE, hnot⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzL : z ∈ L
            · exact Or.inr hzL
            · exact absurd ⟨⟨hzE, hzL⟩, hzx⟩ hnot
        · rintro (rfl | hzL)
          · exact ⟨hDsub hxD, fun h => h.2 rfl⟩
          · exact ⟨hLsub hzL, fun h => h.1.2 hzL⟩
      have h1 := rkN_dual M hxsub
      have hins_rk : rkN M (insert x L) = 3 := by
        have hnotcl : x ∉ M.closure L := by simpa [L] using hxD.2
        rw [rkN_insert_of_notMem_closure M (hDsub hxD) hnotcl, hLrk]
      rw [hdiff, hrk3, hins_rk] at h1
      omega
    have hDcirc : M✶.IsCircuit D := by
      obtain ⟨C', hC'sub, hC'⟩ := hDdep.exists_isCircuit_subset
      have hC'eq : C' = D := by
        by_contra hne
        obtain ⟨x, hxD, hxC'⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hC'sub, hne⟩)
        exact hC'.dep.not_indep ((hDssub x hxD).subset (𝒾                         hC'sub hxC'))
      rwa [← hC'eq]
    have hDle4 : cardN D ≤ 4 := cardN_circuit_le_circ M✶ hcd4 hDcirc
    have hpart := cardN_sdiff_add hLsub 𝒰
    change cardN D + cardN L = cardN M.E at hpart
    change 4 ≤ cardN L
    omega
  -- Pick a line `L` (`cardN L ≥ 4`) and a point `p ∈ M.E \ L`; the lines `M.closure {p, x}` (`x ∈ L`) force `≥ 13` points!
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_mem_sdiff 𝒰              (by omega : 2 ≤ cardN M.E)
  let L : Set α := M.closure {a, b}
  have hLsub : L ⊆ M.E := M.closure_subset_ground _
  have hLrk : rkN M L = 2 := by
    rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
      (𝒢                 ha (𝒥.mpr                        hb))
      (by rw [cardN_pair ha hb hab]), cardN_pair ha hb hab]
  have hLge4 : 4 ≤ cardN L := hline_ge4 a b ha hb hab
  have hLne : L ≠ M.E := fun h => by rw [h] at hLrk; omega
  obtain ⟨p, hpE, hpL⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hLsub, hLne⟩)
  -- Pick 3 distinct points `x₁, x₂, x₃ ∈ L` (even 3 points give `cardN ≥ 5 + 3 * 2 = 11 > 8`!)
  obtain ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂⟩ := exists_two_mem_sdiff hLsub (by omega : 2 ≤ cardN L)
  have hLrem : 2 ≤ cardN (L \ {x₁, x₂}) := by
    have hsub : ({x₁, x₂} : Set α) ⊆ L := fun z hz => by rcases hz with rfl | rfl; exact hx₁L; exact hx₂L
    have h1 := cardN_sdiff_add hsub hLsub
    rw [cardN_pair (hLsub hx₁L) (hLsub hx₂L) hx₁₂] at h1
    omega
  obtain ⟨x₃, _, ⟨hx₃L, hx₃not⟩, _, _⟩ := exists_two_mem_sdiff (𝒦.trans               hLsub) hLrem
  have hx₁₃ : x₁ ≠ x₃ := fun h => hx₃not (Or.inl h.symm)
  have hx₂₃ : x₂ ≠ x₃ := fun h => hx₃not (Or.inr h.symm)
  have hpx_ne : ∀ x ∈ L, p ≠ x := fun x hx h => hpL (h ▸ hx)
  -- For any `x ∈ L`, `L_x \ {p, x}` is disjoint from `insert p L` and has size `≥ 2`
  have hdisj_base : ∀ x ∈ L, Disjoint (M.closure {p, x} \ {p, x}) (insert p L) := by
    intro x hxL
    rw [𝓔                ]
    intro z ⟨hzcl, hzpx⟩ hz_in
    rcases hz_in with rfl | hzL
    · exact hzpx (Or.inl rfl)
    · have hzx : z ≠ x := fun h => hzpx (Or.inr h)
      have hxz_sub : ({x, z} : Set α) ⊆ M.closure {p, x} := fun w hw => by
        rcases hw with rfl | rfl
        · exact mem_closure_of_mem M (Or.inr rfl) (hLsub hxL)
        · exact hzcl
      have hxz_L : M.closure {x, z} = L := by
        have hsubL : ({x, z} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hxL; exact hzL
        refine 𝒯                   (by simpa [L] using M.closure_subset_closure hsubL) fun w hwL => ?_
        rw [mem_closure_iff_rkN_insert M (hLsub hwL)]
        have hle := rkN_mono M (𝒢                 hwL hsubL)
        have hge := rkN_mono M (𝒬                 w ({x, z} : Set α))
        have hrk2 : rkN M ({x, z} : Set α) = 2 := by
          rw [rkN_eq_cardN_of_le_two M h4 h3c (hsubL.trans hLsub)
            (by rw [cardN_pair (hLsub hxL) (hLsub hzL) (Ne.symm hzx)]),
            cardN_pair (hLsub hxL) (hLsub hzL) (Ne.symm hzx)]
        omega
      have hp_rk : rkN M (insert p L) ≤ 2 := by
        have hsub : insert p L ⊆ M.closure {p, x} := 𝒢                 (mem_closure_of_mem M (Or.inl rfl) hpE)
          (by rw [← hxz_L]; simpa using M.closure_subset_closure hxz_sub)
        have hle := rkN_mono M hsub
        rw [rkN_closure] at hle
        have h2 := rkN_le_cardN M (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))
        rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)] at h2
        omega
      have hp_rk3 := rkN_insert_of_notMem_closure M hpE
        (show p ∉ M.closure L from by rwa [show M.closure L = L from M.closure_closure {a, b}])
      rw [hLrk] at hp_rk3
      omega
  have hdisj_pair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      Disjoint (M.closure {p, x} \ {p, x}) (M.closure {p, y} \ {p, y}) := by
    intro x hxL y hyL hxy
    rw [𝓔                ]
    intro z ⟨hzx, hzpx⟩ ⟨hzy, _⟩
    have hzp : z ≠ p := fun h => hzpx (Or.inl h)
    have hpz_sub : ({p, z} : Set α) ⊆ M.closure {p, x} := fun w hw => by
      rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) hpE; exact hzx
    have hpx_rk : rkN M (M.closure {p, x}) = 2 := by
      rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
        (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))
        (by rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)]),
        cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)]
    have hpz_rk : rkN M ({p, z} : Set α) = 2 := by
      have hzE := M.closure_subset_ground _ hzx
      rw [rkN_eq_cardN_of_le_two M h4 h3c (𝒢                 hpE (𝒥.mpr                        hzE))
        (by rw [cardN_pair hpE hzE (Ne.symm hzp)]),
        cardN_pair hpE hzE (Ne.symm hzp)]
    have hcl_eq1 : M.closure {p, z} = M.closure {p, x} := by
      refine 𝒯                   (by simpa using M.closure_subset_closure hpz_sub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M (M.closure_subset_ground _ hw)]
      have hle := rkN_mono M (𝒢                 hw hpz_sub)
      have hge := rkN_mono M (𝒬                 w ({p, z} : Set α))
      omega
    have hcl_eq2 : M.closure {p, z} = M.closure {p, y} := by
      have hpz_sub2 : ({p, z} : Set α) ⊆ M.closure {p, y} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) hpE; exact hzy
      have hpy_rk : rkN M (M.closure {p, y}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M h4 h3c
          (𝒢                 hpE (𝒥.mpr                        (hLsub hyL)))
          (by rw [cardN_pair hpE (hLsub hyL) (hpx_ne y hyL)]),
          cardN_pair hpE (hLsub hyL) (hpx_ne y hyL)]
      refine 𝒯                   (by simpa using M.closure_subset_closure hpz_sub2) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M (M.closure_subset_ground _ hw)]
      have hle := rkN_mono M (𝒢                 hw hpz_sub2)
      have hge := rkN_mono M (𝒬                 w ({p, z} : Set α))
      omega
    have hy_in_x : y ∈ M.closure {p, x} := by
      rw [← hcl_eq1, hcl_eq2]; exact mem_closure_of_mem M (Or.inr rfl) (hLsub hyL)
    have hxy_sub : ({x, y} : Set α) ⊆ M.closure {p, x} := fun w hw => by
      rcases hw with rfl | rfl; exact mem_closure_of_mem M (Or.inr rfl) (hLsub hxL); exact hy_in_x
    have hxy_L : M.closure {x, y} = L := by
      have hsubL : ({x, y} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hxL; exact hyL
      refine 𝒯                   (by simpa [L] using M.closure_subset_closure hsubL) fun w hwL => ?_
      rw [mem_closure_iff_rkN_insert M (hLsub hwL)]
      have hle := rkN_mono M (𝒢                 hwL hsubL)
      have hge := rkN_mono M (𝒬                 w ({x, y} : Set α))
      have hrk2 : rkN M ({x, y} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hsubL.trans hLsub)
          (by rw [cardN_pair (hLsub hxL) (hLsub hyL) hxy]),
          cardN_pair (hLsub hxL) (hLsub hyL) hxy]
      omega
    have hp_rk : rkN M (insert p L) ≤ 2 := by
      have hsub : insert p L ⊆ M.closure {p, x} := 𝒢                 (mem_closure_of_mem M (Or.inl rfl) hpE)
        (by rw [← hxy_L]; simpa using M.closure_subset_closure hxy_sub)
      have hle := rkN_mono M hsub
      omega
    have hp_rk3 := rkN_insert_of_notMem_closure M hpE
      (show p ∉ M.closure L from by rwa [show M.closure L = L from M.closure_closure {a, b}])
    rw [hLrk] at hp_rk3
    omega
  have hbranch_ge2 : ∀ x ∈ L, 2 ≤ cardN (M.closure {p, x} \ {p, x}) := by
    intro x hxL
    have hge4 := hline_ge4 p x hpE (hLsub hxL) (hpx_ne x hxL)
    have h1 := cardN_sdiff_add (M.subset_closure {p, x} (𝒢                 hpE (𝒥.mpr                        (hLsub hxL)))) (M.closure_subset_ground _)
    rw [cardN_pair hpE (hLsub hxL) (hpx_ne x hxL)] at h1
    omega
  -- Sum cardinalities of `insert p L`, `B₁`, `B₂` (`5 + 2 + 2 = 9 > 8`)!
  let B₀ : Set α := insert p L
  let B₁ : Set α := M.closure {p, x₁} \ {p, x₁}
  let B₂ : Set α := M.closure {p, x₂} \ {p, x₂}
  have hB₀sub : B₀ ⊆ M.E := 𝒢                 hpE hLsub
  have hB₁sub : B₁ ⊆ M.E := 𝒦.trans               (M.closure_subset_ground _)
  have hB₂sub : B₂ ⊆ M.E := 𝒦.trans               (M.closure_subset_ground _)
  have hB₀card : 5 ≤ cardN B₀ := by
    rw [cardN_insert_of_notMem hpE hpL hLsub]; omega
  have hB₁card : 2 ≤ cardN B₁ := hbranch_ge2 x₁ hx₁L
  have hB₂card : 2 ≤ cardN B₂ := hbranch_ge2 x₂ hx₂L
  have hd01 : B₀ ∩ B₁ = ∅ := 𝒹.mp                               (hdisj_base x₁ hx₁L).symm
  have hd01_2 : (B₀ ∪ B₁) ∩ B₂ = ∅ := by
    rw [Set.union_inter_distrib_right,
      𝒹.mp                               (hdisj_base x₂ hx₂L).symm,
      𝒹.mp                               (hdisj_pair x₁ hx₁L x₂ hx₂L hx₁₂), Set.empty_union]
  have hu1 := cardN_union_add_inter hB₀sub hB₁sub
  rw [hd01, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero] at hu1
  have hu2 := cardN_union_add_inter (𝒩                hB₀sub hB₁sub) hB₂sub
  rw [hd01_2, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero] at hu2
  have hle8 := cardN_mono (𝒩                (𝒩                hB₀sub hB₁sub) hB₂sub) 𝒰
  omega

private lemma rank_eq_four_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    rkN M M.E = 4 ∧ rkN M✶ M.E = 4 := by
  have h1 := rkN_ge_four_of_eight M h8 h3c hc4 hcd4
  have h8d : cardN M✶.E = 8 := by simpa [Matroid.dual_ground] using h8
  have h2 := rkN_ge_four_of_eight M✶ h8d h3cd hcd4 (by simpa [Matroid.dual_dual] using hc4)
  rw [Matroid.dual_ground] at h2
  have htot := rkN_total_dual M
  omega

/- ### Part 4: Elimination of 3-Circuits on `|E| = 8` -/

private lemma no_three_circuit_of_eight {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4) :
    ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3 := by
  have h4 : 4 ≤ cardN M.E := by omega
  have h4d : 4 ≤ cardN M✶.E := by simpa [Matroid.dual_ground] using h4
  intro T hT hT3
  have hTrk : rkN M T = 2 := by have := rkN_circuit M hT; omega
  let F : Set α := M.closure T
  have hFsub : F ⊆ M.E := M.closure_subset_ground T
  have hFrk : rkN M F = 2 := by rw [rkN_closure, hTrk]
  have hFge3 : 3 ≤ cardN F := by rw [← hT3]; exact cardN_mono (M.subset_closure T) hFsub
  let Y : Set α := M.E \ F
  have hYsub : Y ⊆ M.E := 𝒦
  have hFY_sum : cardN Y + cardN F = 8 := by
    have h1 := cardN_sdiff_add hFsub 𝒰
    change cardN Y + cardN F = cardN M.E at h1
    omega
  -- `cardN F ≤ 4` by 3-connectivity!
  have hFle4 : cardN F ≤ 4 := by
    by_contra hge5
    have hYle3 : cardN Y ≤ 3 := by omega
    by_cases hYge2 : 2 ≤ cardN Y
    · have hsep := threeConnected_rkN_two M h3c hFsub (by omega) hYge2
      change rkN M M.E + 2 ≤ rkN M F + rkN M Y at hsep
      have hYrk := rkN_le_cardN M hYsub
      omega
    · -- `cardN Y ≤ 1`: then `rkN M M.E ≤ rkN M F + cardN Y ≤ 3 < 4`!
      have hYrk := rkN_le_cardN M hYsub
      have hsubm := rkN_submod M F Y
      have hu : F ∪ Y = M.E := Set.union_sdiff_cancel hFsub
      rw [hu] at hsubm
      omega
  -- `rkN M Y = 4` by 3-connectivity!
  have hYrk4 : rkN M Y = 4 := by
    have hsep := threeConnected_rkN_two M h3c hFsub (by omega) (show 2 ≤ cardN (M.E \ F) by change 2 ≤ cardN Y; omega)
    change rkN M M.E + 2 ≤ rkN M F + rkN M Y at hsep
    have hle := rkN_le_rankN M Y
    omega
  -- Key lemma: for any independent triple `S ⊆ Y`, some `s ∈ S` puts `Y \ S ∪ {s}` dependent in `M✶`!
  have hkey : ∀ S : Set α, S ⊆ Y → cardN S = 3 → M.Indep S →
      ∃ s ∈ S, rkN M✶ ((Y \ S) ∪ {s}) < cardN ((Y \ S) ∪ {s}) := by
    intro S hSY hS3 hSind
    have hSsub : S ⊆ M.E := hSY.trans hYsub
    have hSrk : rkN M S = 3 := by rw [(rkN_indep_iff M hSsub).mp hSind, hS3]
    -- At most one element of `F` lies in `M.closure S`
    have hFcl_le1 : cardN (F ∩ M.closure S) ≤ 1 := by
      by_contra hge2
      obtain ⟨a, b, ⟨haF, hacl⟩, ⟨hbF, hbcl⟩, hab⟩ :=
        exists_two_mem_sdiff (𝒳.trans                     hFsub) (by omega : 2 ≤ cardN (F ∩ M.closure S))
      have hab_sub : ({a, b} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact haF; exact hbF
      have hab_rk : rkN M ({a, b} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hab_sub.trans hFsub)
          (by rw [cardN_pair (hFsub haF) (hFsub hbF) hab]),
          cardN_pair (hFsub haF) (hFsub hbF) hab]
      have hF_eq : F = M.closure {a, b} := by
        refine 𝒯                   (fun z hzF => ?_) (by simpa [F] using M.closure_subset_closure hab_sub)
        rw [mem_closure_iff_rkN_insert M (hFsub hzF)]
        have hle := rkN_mono M (𝒢                 hzF hab_sub)
        have hge := rkN_mono M (𝒬                 z ({a, b} : Set α))
        omega
      have hFS_sub : F ∪ S ⊆ M.closure S := 𝒩
        (by
          rw [hF_eq]
          exact (M.closure_subset_closure (fun z hz => by rcases hz with rfl | rfl; exact hacl; exact hbcl)).trans
            (M.closure_closure S).subset)
        (M.subset_closure S hSsub)
      have hFS_rk : rkN M (F ∪ S) ≤ 3 := by
        have hle := rkN_mono M hFS_sub
        rw [rkN_closure] at hle; omega
      have hdisjFS : F ∩ S = ∅ := by
        ext z; simp only [𝓓                , 𝓋                      , iff_false]
        rintro ⟨hzF, hzS⟩; exact (hSY hzS).2 hzF
      have hFScard : cardN (F ∪ S) = cardN F + 3 := by
        have h1 := cardN_union_add_inter hFsub hSsub
        rw [hdisjFS, (cardN_eq_zero_iff (𝒻                M.E)).mpr rfl, add_zero, hS3] at h1
        exact h1
      have hCcard : cardN (M.E \ (F ∪ S)) ≤ 2 := by
        have h1 := cardN_sdiff_add (𝒩                hFsub hSsub) 𝒰
        omega
      have hCrk_d : rkN M✶ (M.E \ (F ∪ S)) = cardN (M.E \ (F ∪ S)) :=
        rkN_eq_cardN_of_le_two M✶ h4d h3cd (by simpa [Matroid.dual_ground] using 𝒦              ) hCcard
      have hdu := rkN_dual M (𝒦               : M.E \ (F ∪ S) ⊆ M.E)
      rw [𝒲                         (𝒩                hFsub hSsub), hrk4, hCrk_d] at hdu
      omega
    -- Pick two distinct `a, b ∈ F \ M.closure S`
    have hFrem : 2 ≤ cardN (F \ M.closure S) := by
      have h1 := cardN_sdiff_add (𝒳                     : F ∩ M.closure S ⊆ F) hFsub
      have hdiff : F \ (F ∩ M.closure S) = F \ M.closure S := by ext z; simp
      rw [hdiff] at h1
      omega
    obtain ⟨a, b, ⟨haF, hacl⟩, ⟨hbF, hbcl⟩, hab⟩ :=
      exists_two_mem_sdiff (𝒦.trans               hFsub) hFrem
    have haS : a ∉ S := fun h => hacl (mem_closure_of_mem M h (hSsub h))
    have hbS : b ∉ S := fun h => hbcl (mem_closure_of_mem M h (hSsub h))
    let U : Set α := insert a (insert b S)
    have hUsub : U ⊆ M.E := 𝒢                 (hFsub haF) (𝒢                 (hFsub hbF) hSsub)
    have hUcard : cardN U = 5 := by
      rw [cardN_insert_of_notMem (hFsub haF) (by simp [hab, haS]) (𝒢                 (hFsub hbF) hSsub),
        cardN_insert_of_notMem (hFsub hbF) hbS hSsub, hS3]
    have hUdep : M.Dep U := (M.not_indep_iff hUsub).mp fun hind => by
      have := (rkN_indep_iff M hUsub).mp hind
      have := rkN_le_rankN M U
      omega
    obtain ⟨C, hCU, hC⟩ := hUdep.exists_isCircuit_subset
    have hCle4 : cardN C ≤ 4 := cardN_circuit_le_circ M hc4 hC
    have hCne : C ≠ U := fun h => by rw [h, hUcard] at hCle4; omega
    obtain ⟨w, hwU, hwC⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hCU, hCne⟩)
    have hw_not_a : w ≠ a := by
      rintro rfl
      have hsub : C ⊆ insert b S := fun z hz => by
        rcases hCU hz with rfl | hz'
        · exact absurd hz hwC
        · exact hz'
      have hind : M.Indep (insert b S) := by
        rw [rkN_indep_iff M (𝒢                 (hFsub hbF) hSsub),
          rkN_insert_of_notMem_closure M (hFsub hbF) hbcl,
          cardN_insert_of_notMem (hFsub hbF) hbS hSsub, hSrk, hS3]
      exact hC.dep.not_indep (hind.subset hsub)
    have hw_not_b : w ≠ b := by
      rintro rfl
      have hsub : C ⊆ insert a S := fun z hz => by
        rcases hCU hz with rfl | rfl | hz'
        · exact Or.inl rfl
        · exact absurd hz hwC
        · exact Or.inr hz'
      have hind : M.Indep (insert a S) := by
        rw [rkN_indep_iff M (𝒢                 (hFsub haF) hSsub),
          rkN_insert_of_notMem_closure M (hFsub haF) hacl,
          cardN_insert_of_notMem (hFsub haF) haS hSsub, hSrk, hS3]
      exact hC.dep.not_indep (hind.subset hsub)
    have hwS : w ∈ S := by
      rcases hwU with rfl | rfl | hwS'
      · exact absurd rfl hw_not_a
      · exact absurd rfl hw_not_b
      · exact hwS'
    -- So `C ⊆ insert a (insert b (S \ {w}))`, hence `rkN M (F ∪ (S \ {w})) ≤ 3`!
    have hVsub : insert a (insert b (S \ {w})) ⊆ M.E :=
      𝒢                 (hFsub haF) (𝒢                 (hFsub hbF) (𝒦.trans               hSsub))
    have hVdep : ¬ M.Indep (insert a (insert b (S \ {w}))) := fun hind =>
      hC.dep.not_indep (hind.subset fun z hz => by
        rcases hCU hz with rfl | rfl | hzS
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hzS, fun hzw => hwC (hzw ▸ hz)⟩))
    have hVcard : cardN (insert a (insert b (S \ {w}))) = 4 := by
      have hSw : cardN (S \ {w}) = 2 := by
        have h1 := cardN_sdiff_add (𝒥.mpr                        hwS) hSsub
        rw [cardN_singleton (hSsub hwS), hS3] at h1; omega
      rw [cardN_insert_of_notMem (hFsub haF) (by simp [hab, haS])
        (𝒢                 (hFsub hbF) (𝒦.trans               hSsub)),
        cardN_insert_of_notMem (hFsub hbF) (fun h => hbS h.1) (𝒦.trans               hSsub), hSw]
    have hVrk : rkN M (insert a (insert b (S \ {w}))) ≤ 3 := by
      have hle := rkN_le_cardN M hVsub
      have hne : rkN M (insert a (insert b (S \ {w}))) ≠ 4 := fun h =>
        hVdep ((rkN_indep_iff M hVsub).mpr (by omega))
      omega
    have hF_eq : F = M.closure {a, b} := by
      have hab_sub : ({a, b} : Set α) ⊆ F := fun z hz => by rcases hz with rfl | rfl; exact haF; exact hbF
      have hab_rk : rkN M ({a, b} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M h4 h3c (hab_sub.trans hFsub)
          (by rw [cardN_pair (hFsub haF) (hFsub hbF) hab]),
          cardN_pair (hFsub haF) (hFsub hbF) hab]
      refine 𝒯                   (fun z hzF => ?_) (by simpa [F] using M.closure_subset_closure hab_sub)
      rw [mem_closure_iff_rkN_insert M (hFsub hzF)]
      have hle := rkN_mono M (𝒢                 hzF hab_sub)
      have hge := rkN_mono M (𝒬                 z ({a, b} : Set α))
      omega
    have hFSw_rk : rkN M (F ∪ (S \ {w})) ≤ 3 := by
      have heq1 : insert a (insert b (S \ {w})) = ({a, b} : Set α) ∪ (S \ {w}) := by
        ext z; simp [or_assoc]
      rw [hF_eq, rkN_closure_union, ← heq1]
      exact hVrk
    -- Take the complement `W := (Y \ S) ∪ {w} = M.E \ (F ∪ (S \ {w}))`
    refine ⟨w, hwS, ?_⟩
    have hWsub : (Y \ S) ∪ {w} ⊆ M.E :=
      𝒩                (𝒦.trans               hYsub) (𝒥.mpr                        (hSsub hwS))
    have hcomp : M.E \ ((Y \ S) ∪ {w}) = F ∪ (S \ {w}) := by
      ext z
      simp only [Y, 𝒸           , Set.mem_union, 𝒜                    ]
      constructor
      · intro ⟨hzE, hnot⟩
        by_cases hzF : z ∈ F
        · exact Or.inl hzF
        · by_cases hzS : z ∈ S
          · exact Or.inr ⟨hzS, fun hzw => hnot (Or.inr hzw)⟩
          · exact absurd (Or.inl ⟨⟨hzE, hzF⟩, hzS⟩) hnot
      · rintro (hzF | ⟨hzS, hzw⟩)
        · refine ⟨hFsub hzF, ?_⟩
          rintro (⟨⟨_, hnotF⟩, _⟩ | rfl)
          · exact hnotF hzF
          · exact (hSY hwS).2 hzF
        · refine ⟨hSsub hzS, ?_⟩
          rintro (⟨_, hnotS⟩ | rfl)
          · exact hnotS hzS
          · exact hzw rfl
    have hdu := rkN_dual M hWsub
    rw [hcomp, hrk4] at hdu
    omega
  -- Split into `cardN F = 4` (immediate!) and `cardN F = 3` (5-point rank-3 dual counting!)
  by_cases hF4 : cardN F = 4
  · have hY4 : cardN Y = 4 := by omega
    have hYind : M.Indep Y := (rkN_indep_iff M hYsub).mpr (by omega)
    obtain ⟨y₀, hy₀⟩ := exists_mem_of_cardN_pos hYsub (by omega : 1 ≤ cardN Y)
    let S : Set α := Y \ {y₀}
    have hS3 : cardN S = 3 := by
      have h1 := cardN_sdiff_add (𝒥.mpr                        hy₀) hYsub
      rw [cardN_singleton (hYsub hy₀), hY4] at h1
      change cardN S + 1 = 4 at h1; omega
    obtain ⟨s, hsS, hdepW⟩ := hkey S 𝒦               hS3 (hYind.subset 𝒦              )
    have hYS : Y \ S = {y₀} := 𝒲                         (𝒥.mpr                        hy₀)
    have hWsub : (Y \ S) ∪ {s} ⊆ M.E :=
      𝒩                (𝒦.trans               hYsub) (𝒥.mpr                        (hYsub hsS.1))
    have hWcard : cardN ((Y \ S) ∪ {s}) = 2 := by
      rw [hYS, 𝓘             , 𝓐                  ]
      exact cardN_pair (hYsub hsS.1) (hYsub hy₀) hsS.2
    have hWrk := rkN_eq_cardN_of_le_two M✶ h4d h3cd (X := (Y \ S) ∪ {s})
      (by simpa [Matroid.dual_ground] using hWsub) (le_of_eq hWcard)
    omega
  · have hF3 : cardN F = 3 := by omega
    have hY5 : cardN Y = 5 := by omega
    -- At most ONE 3-subset `S ⊆ Y` is dependent in `M` (since `rkN M Y = 4` and `cardN Y = 5`)!
    have huniq_dep3 : ∀ S₁ S₂ : Set α, S₁ ⊆ Y → S₂ ⊆ Y → cardN S₁ = 3 → cardN S₂ = 3 →
        ¬ M.Indep S₁ → ¬ M.Indep S₂ → S₁ = S₂ := by
      intro S₁ S₂ h1Y h2Y h1c h2c h1d h2d
      by_contra hne
      have h1sub := h1Y.trans hYsub
      have h2sub := h2Y.trans hYsub
      have h1rk : rkN M S₁ = 2 := by
        obtain ⟨C, hCS, hC⟩ := ((M.not_indep_iff h1sub).mp h1d).exists_isCircuit_subset
        have h3 := three_le_cardN_circuit M h4 h3c hC
        have hle := cardN_mono hCS h1sub
        have hCeq : C = S₁ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCS, h⟩) h1sub
          omega
        rw [← hCeq]; have := rkN_circuit M hC; omega
      have h2rk : rkN M S₂ = 2 := by
        obtain ⟨C, hCS, hC⟩ := ((M.not_indep_iff h2sub).mp h2d).exists_isCircuit_subset
        have h3 := three_le_cardN_circuit M h4 h3c hC
        have hle := cardN_mono hCS h2sub
        have hCeq : C = S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCS, h⟩) h2sub
          omega
        rw [← hCeq]; have := rkN_circuit M hC; omega
      have hUsum := cardN_union_add_inter h1sub h2sub
      have hUle5 : cardN (S₁ ∪ S₂) ≤ 5 := by
        rw [← hY5]; exact cardN_mono (𝒩                h1Y h2Y) hYsub
      have hUge4 : 4 ≤ cardN (S₁ ∪ S₂) := by
        by_contra hlt4
        have hS1eq : S₁ = S₁ ∪ S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, h⟩)
            (𝒩                h1sub h2sub)
          omega
        have hS2eq : S₂ = S₁ ∪ S₂ := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨Set.subset_union_right, h⟩)
            (𝒩                h1sub h2sub)
          omega
        exact hne (hS1eq.trans hS2eq.symm)
      have hinter_ge1 : 1 ≤ cardN (S₁ ∩ S₂) := by omega
      have hinter_le2 : cardN (S₁ ∩ S₂) ≤ 2 := by omega
      have hinter_rk : rkN M (S₁ ∩ S₂) = cardN (S₁ ∩ S₂) :=
        rkN_eq_cardN_of_le_two M h4 h3c (𝒳.trans                     h1sub) hinter_le2
      have hsubm := rkN_submod M S₁ S₂
      -- If `cardN (S₁ ∪ S₂) = 5`, then `S₁ ∪ S₂ = Y`, giving `rkN M Y ≤ 3 < 4`!
      -- If `cardN (S₁ ∪ S₂) = 4`, then `rkN M (S₁ ∪ S₂) = 2`, so `rkN M Y ≤ 2 + 1 = 3 < 4`!
      by_cases hU5 : cardN (S₁ ∪ S₂) = 5
      · have hUY : S₁ ∪ S₂ = Y := by
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨𝒩                h1Y h2Y, h⟩) hYsub
          omega
        rw [hUY] at hsubm; omega
      · have hU4 : cardN (S₁ ∪ S₂) = 4 := by omega
        have hUrk2 : rkN M (S₁ ∪ S₂) ≤ 2 := by omega
        have hrem1 : cardN (Y \ (S₁ ∪ S₂)) = 1 := by
          have := cardN_sdiff_add (𝒩                h1Y h2Y) hYsub; omega
        obtain ⟨y₀, hy₀⟩ := exists_mem_of_cardN_pos (M := M) (X := Y \ (S₁ ∪ S₂)) (𝒦.trans               hYsub) (by omega)
        have hYeq : insert y₀ (S₁ ∪ S₂) = Y := by
          have hsub : insert y₀ (S₁ ∪ S₂) ⊆ Y := 𝒢                 hy₀.1 (𝒩                h1Y h2Y)
          have hc5 : cardN (insert y₀ (S₁ ∪ S₂)) = 5 := by
            rw [cardN_insert_of_notMem (hYsub hy₀.1) hy₀.2 (𝒩                h1sub h2sub), hU4]
          by_contra h
          have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, h⟩) hYsub
          omega
        have hle := rkN_insert_le M y₀ (S₁ ∪ S₂)
        rw [hYeq] at hle
        omega
    -- In `M✶`, `rkN M✶ Y = 3`, and for every pair `P ⊆ Y` with `M.Indep (Y \ P)`, `cardN (M✶.closure P ∩ Y) ≥ 3`!
    have hYrk_d : rkN M✶ Y = 3 := by
      have h1 := rkN_dual M hYsub
      rw [𝒲                         hFsub, hrk4, hFrk, hY5] at h1
      omega
    have hpair_line : ∀ u v : α, u ∈ Y → v ∈ Y → u ≠ v → M.Indep (Y \ {u, v}) →
        3 ≤ cardN (M✶.closure {u, v} ∩ Y) := by
      intro u v huY hvY huv hind
      have huv_sub : ({u, v} : Set α) ⊆ Y := fun z hz => by rcases hz with rfl | rfl; exact huY; exact hvY
      have hS3 : cardN (Y \ {u, v}) = 3 := by
        have h1 := cardN_sdiff_add huv_sub hYsub
        rw [cardN_pair (hYsub huY) (hYsub hvY) huv, hY5] at h1; omega
      obtain ⟨s, hsS, hdepW⟩ := hkey (Y \ {u, v}) 𝒦               hS3 hind
      have hYS : Y \ (Y \ {u, v}) = {u, v} := 𝒲                         huv_sub
      rw [hYS, 𝓘             , 𝓐                  ] at hdepW
      have hsnot : s ∉ ({u, v} : Set α) := hsS.2
      have hcard3 : cardN (insert s ({u, v} : Set α)) = 3 := by
        rw [cardN_insert_of_notMem (hYsub hsS.1) hsnot (huv_sub.trans hYsub),
          cardN_pair (hYsub huY) (hYsub hvY) huv]
      have huv_rk : rkN M✶ ({u, v} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd (by simpa [Matroid.dual_ground] using huv_sub.trans hYsub)
          (by rw [cardN_pair (hYsub huY) (hYsub hvY) huv]),
          cardN_pair (hYsub huY) (hYsub hvY) huv]
      have hs_rk : rkN M✶ (insert s ({u, v} : Set α)) = 2 := by
        have hge := rkN_mono M✶ (𝒬                 s ({u, v} : Set α))
        omega
      have hs_cl : s ∈ M✶.closure {u, v} :=
        (mem_closure_iff_rkN_insert M✶ (by simpa [Matroid.dual_ground] using hYsub hsS.1)).mpr (by omega)
      have hsub3 : insert s ({u, v} : Set α) ⊆ M✶.closure {u, v} ∩ Y :=
        𝒢                 ⟨hs_cl, hsS.1⟩ (fun z hz => ⟨mem_closure_of_mem M✶ hz (by simpa [Matroid.dual_ground] using hYsub (huv_sub hz)), huv_sub hz⟩)
      rw [← hcard3]
      exact cardN_mono hsub3 (𝒱.trans                      hYsub)
    -- Pick a pair `{u₀, v₀} ⊆ Y` with `M.Indep (Y \ {u₀, v₀})` (any basis of `Y` has size 4, so drop 1 element!)
    obtain ⟨B, hB⟩ := M.exists_isBasis Y hYsub
    have hBcard : cardN B = 4 := by
      have h1 : (cardN B : ℕ∞) = (rkN M Y : ℕ∞) := by
        rw [coe_cardN (hB.subset.trans hYsub), coe_rkN, hB.encard_eq_eRk]
      have : cardN B = rkN M Y := by exact_mod_cast h1
      omega
    have hBrem : cardN (Y \ B) = 1 := by
      have := cardN_sdiff_add hB.subset hYsub; omega
    obtain ⟨u₀, hu₀Y, hu₀B⟩ := exists_mem_of_cardN_pos (M := M) (X := Y \ B) (𝒦.trans               hYsub) (by omega)
    obtain ⟨v₀, hv₀B⟩ := exists_mem_of_cardN_pos (hB.subset.trans hYsub) (by omega : 1 ≤ cardN B)
    have hu₀v₀ : u₀ ≠ v₀ := fun h => hu₀B (h ▸ hv₀B)
    have hind0 : M.Indep (Y \ {u₀, v₀}) := by
      refine hB.indep.subset fun z ⟨hzY, hznot⟩ => ?_
      by_contra hzB
      have hzu : z = u₀ := by
        have hsub : ({u₀, z} : Set α) ⊆ Y \ B := fun w hw => by
          rcases hw with rfl | rfl; exact ⟨hu₀Y, hu₀B⟩; exact ⟨hzY, hzB⟩
        by_contra hne
        have hle := cardN_mono hsub (𝒦.trans               hYsub)
        rw [cardN_pair (hYsub hu₀Y) (hYsub hzY) (Ne.symm hne)] at hle; omega
      exact hznot (Or.inl hzu)
    let L : Set α := M✶.closure {u₀, v₀} ∩ Y
    have hLY : L ⊆ Y := 𝒱
    have hLsub : L ⊆ M.E := hLY.trans hYsub
    have hLge3 : 3 ≤ cardN L := hpair_line u₀ v₀ hu₀Y (hB.subset hv₀B) hu₀v₀ hind0
    have hLrk2 : rkN M✶ L = 2 := by
      have hle : rkN M✶ L ≤ rkN M✶ (M✶.closure {u₀, v₀}) := rkN_mono M✶ 𝒳
      rw [rkN_closure] at hle
      have huv_sub : ({u₀, v₀} : Set α) ⊆ L := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hu₀Y⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hB.subset hv₀B⟩
      have hge := rkN_mono M✶ huv_sub
      have huv_rk : rkN M✶ ({u₀, v₀} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using huv_sub.trans hLsub)
          (by rw [cardN_pair (hYsub hu₀Y) (hYsub (hB.subset hv₀B)) hu₀v₀]),
          cardN_pair (hYsub hu₀Y) (hYsub (hB.subset hv₀B)) hu₀v₀]
      omega
    have hLneY : L ≠ Y := fun h => by rw [h] at hLrk2; omega
    obtain ⟨q, hqY, hqL⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hLY, hLneY⟩)
    -- Pick 3 distinct elements `x₁, x₂, x₃ ∈ L`!
    obtain ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂⟩ := exists_two_mem_sdiff hLsub (by omega : 2 ≤ cardN L)
    have hLrem3 : 1 ≤ cardN (L \ {x₁, x₂}) := by
      have hsub : ({x₁, x₂} : Set α) ⊆ L := fun z hz => by rcases hz with rfl | rfl; exact hx₁L; exact hx₂L
      have h1 := cardN_sdiff_add hsub hLsub
      rw [cardN_pair (hLsub hx₁L) (hLsub hx₂L) hx₁₂] at h1; omega
    obtain ⟨x₃, hx₃L, hx₃not⟩ := exists_mem_of_cardN_pos (𝒦.trans               hLsub) hLrem3
    have hx₁₃ : x₁ ≠ x₃ := fun h => hx₃not (Or.inl h.symm)
    have hx₂₃ : x₂ ≠ x₃ := fun h => hx₃not (Or.inr h.symm)
    have hqx_ne : ∀ x ∈ L, q ≠ x := fun x hx h => hqL (h ▸ hx)
    -- Among the 3 pairs `{q, x₁}, {q, x₂}, {q, x₃}`, at most ONE has `Y \ {q, x_i}` dependent in `M` (by `huniq_dep3`)!
    have hex_two_ind : ∃ y₁ y₂ : α, y₁ ∈ L ∧ y₂ ∈ L ∧ y₁ ≠ y₂ ∧
        M.Indep (Y \ {q, y₁}) ∧ M.Indep (Y \ {q, y₂}) := by
      by_cases h1 : M.Indep (Y \ {q, x₁})
      · by_cases h2 : M.Indep (Y \ {q, x₂})
        · exact ⟨x₁, x₂, hx₁L, hx₂L, hx₁₂, h1, h2⟩
        · refine ⟨x₁, x₃, hx₁L, hx₃L, hx₁₃, h1, ?_⟩
          by_contra h3
          have h2c : cardN (Y \ {q, x₂}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₂}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₂L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₂L) (hqx_ne x₂ hx₂L), hY5] at this; omega
          have h3c' : cardN (Y \ {q, x₃}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₃}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₃L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₃L) (hqx_ne x₃ hx₃L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h2c h3c' h2 h3
          have hx₂_in : x₂ ∈ Y \ {q, x₃} := ⟨hLY hx₂L, by simp [Ne.symm (hqx_ne x₂ hx₂L), hx₂₃]⟩
          rw [← heq] at hx₂_in; exact hx₂_in.2 (Or.inr rfl)
      · refine ⟨x₂, x₃, hx₂L, hx₃L, hx₂₃, ?_, ?_⟩
        · by_contra h2
          have h1c : cardN (Y \ {q, x₁}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₁}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₁L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₁L) (hqx_ne x₁ hx₁L), hY5] at this; omega
          have h2c : cardN (Y \ {q, x₂}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₂}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₂L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₂L) (hqx_ne x₂ hx₂L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h1c h2c h1 h2
          have hx₁_in : x₁ ∈ Y \ {q, x₂} := ⟨hLY hx₁L, by simp [Ne.symm (hqx_ne x₁ hx₁L), hx₁₂]⟩
          rw [← heq] at hx₁_in; exact hx₁_in.2 (Or.inr rfl)
        · by_contra h3
          have h1c : cardN (Y \ {q, x₁}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₁}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₁L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₁L) (hqx_ne x₁ hx₁L), hY5] at this; omega
          have h3c' : cardN (Y \ {q, x₃}) = 3 := by
            have := cardN_sdiff_add (X := {q, x₃}) (fun z hz => by rcases hz with rfl | rfl; exact hqY; exact hLY hx₃L) hYsub
            rw [cardN_pair (hYsub hqY) (hLsub hx₃L) (hqx_ne x₃ hx₃L), hY5] at this; omega
          have heq := huniq_dep3 _ _ 𝒦               𝒦               h1c h3c' h1 h3
          have hx₁_in : x₁ ∈ Y \ {q, x₃} := ⟨hLY hx₁L, by simp [Ne.symm (hqx_ne x₁ hx₁L), hx₁₃]⟩
          rw [← heq] at hx₁_in; exact hx₁_in.2 (Or.inr rfl)
    obtain ⟨y₁, y₂, hy₁L, hy₂L, hy₁₂, hind1, hind2⟩ := hex_two_ind
    -- Both `M✶.closure {q, y₁} ∩ Y` and `M✶.closure {q, y₂} ∩ Y` have size `≥ 3`, so each has a 3rd point `z₁, z₂ ∈ Y \ insert q L`!
    have h1ge3 := hpair_line q y₁ hqY (hLY hy₁L) (hqx_ne y₁ hy₁L) hind1
    have h2ge3 := hpair_line q y₂ hqY (hLY hy₂L) (hqx_ne y₂ hy₂L) hind2
    have hrem1 : 1 ≤ cardN ((M✶.closure {q, y₁} ∩ Y) \ {q, y₁}) := by
      have hsub : ({q, y₁} : Set α) ⊆ M✶.closure {q, y₁} ∩ Y := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hqY⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hLY hy₁L⟩
      have h1 := cardN_sdiff_add hsub (𝒱.trans                      hYsub)
      rw [cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)] at h1; omega
    have hrem2 : 1 ≤ cardN ((M✶.closure {q, y₂} ∩ Y) \ {q, y₂}) := by
      have hsub : ({q, y₂} : Set α) ⊆ M✶.closure {q, y₂} ∩ Y := fun z hz => by
        rcases hz with rfl | rfl
        · exact ⟨mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)), hqY⟩
        · exact ⟨mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)), hLY hy₂L⟩
      have h1 := cardN_sdiff_add hsub (𝒱.trans                      hYsub)
      rw [cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)] at h1; omega
    obtain ⟨z₁, ⟨hz₁cl, hz₁Y⟩, hz₁not⟩ :=
      exists_mem_of_cardN_pos (𝒦.trans               (𝒱.trans                      hYsub)) hrem1
    obtain ⟨z₂, ⟨hz₂cl, hz₂Y⟩, hz₂not⟩ :=
      exists_mem_of_cardN_pos (𝒦.trans               (𝒱.trans                      hYsub)) hrem2
    -- Neither `z₁` nor `z₂` lies in `L` (else `L ⊆ M✶.closure {q, y_i}`, contradicting `q ∉ L`)
    have hnotL : ∀ y ∈ L, ∀ z ∈ Y, z ∈ M✶.closure {q, y} → z ∉ ({q, y} : Set α) → z ∉ L := by
      intro y hyL z hzY hzcl hznot hzL
      have hzy : z ≠ y := fun h => hznot (Or.inr h)
      have hyz_sub : ({y, z} : Set α) ⊆ L := fun w hw => by rcases hw with rfl | rfl; exact hyL; exact hzL
      have hyz_rk : rkN M✶ ({y, z} : Set α) = 2 := by
        rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using hyz_sub.trans hLsub)
          (by rw [cardN_pair (hLsub hyL) (hLsub hzL) (Ne.symm hzy)]),
          cardN_pair (hLsub hyL) (hLsub hzL) (Ne.symm hzy)]
      have hq_rk_le : rkN M✶ (insert q L) ≤ 2 := by
        have hL_cl : L ⊆ M✶.closure {y, z} := fun w hwL => by
          rw [mem_closure_iff_rkN_insert M✶ (by simpa [Matroid.dual_ground] using hLsub hwL)]
          have hle := rkN_mono M✶ (𝒢                 hwL hyz_sub)
          have hge := rkN_mono M✶ (𝒬                 w ({y, z} : Set α))
          omega
        have hyz_in : ({y, z} : Set α) ⊆ M✶.closure {q, y} := fun w hw => by
          rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL)); exact hzcl
        have hsub : insert q L ⊆ M✶.closure {q, y} :=
          𝒢                 (mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)))
            (hL_cl.trans (by simpa using M✶.closure_subset_closure hyz_in))
        have hle := rkN_mono M✶ hsub
        rw [rkN_closure] at hle
        have h2 := rkN_le_cardN M✶ (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hyL)))
        rw [cardN_pair (hYsub hqY) (hLsub hyL) (hqx_ne y hyL)] at h2
        omega
      have hq_not_cl : q ∉ M✶.closure L := fun h => hqL ⟨by
        have hsub : L ⊆ M✶.closure {u₀, v₀} := 𝒳
        simpa using M✶.closure_subset_closure hsub h, hqY⟩
      have hq_rk3 := rkN_insert_of_notMem_closure M✶ (by simpa [Matroid.dual_ground] using hYsub hqY) hq_not_cl
      omega
    have hz₁L : z₁ ∉ L := hnotL y₁ hy₁L z₁ hz₁Y hz₁cl hz₁not
    have hz₂L : z₂ ∉ L := hnotL y₂ hy₂L z₂ hz₂Y hz₂cl hz₂not
    -- And `Y \ insert q L` has size `≤ 5 - 4 = 1`, so `z₁ = z₂`!
    have hz12 : z₁ = z₂ := by
      have hcard_in : cardN (insert q L) ≥ 4 := by
        rw [cardN_insert_of_notMem (hYsub hqY) hqL hLsub]; omega
      have hrem_le1 : cardN (Y \ insert q L) ≤ 1 := by
        have := cardN_sdiff_add (𝒢                 hqY hLY) hYsub; omega
      by_contra hne
      have hsub : ({z₁, z₂} : Set α) ⊆ Y \ insert q L := fun w hw => by
        rcases hw with rfl | rfl
        · exact ⟨hz₁Y, fun h => by rcases h with rfl | hL; exact hz₁not (Or.inl rfl); exact hz₁L hL⟩
        · exact ⟨hz₂Y, fun h => by rcases h with rfl | hL; exact hz₂not (Or.inl rfl); exact hz₂L hL⟩
      have hle := cardN_mono hsub (𝒦.trans               hYsub)
      rw [cardN_pair (hYsub hz₁Y) (hYsub hz₂Y) hne] at hle; omega
    -- But `z₁ = z₂ ∈ M✶.closure {q, y₁} ∩ M✶.closure {q, y₂}` with `z₁ ≠ q` forces `y₂ ∈ M✶.closure {q, y₁}`, hence `q ∈ L`, contradiction!
    subst hz12
    have hzq : z₁ ≠ q := fun h => hz₁not (Or.inl h)
    have hqz_rk : rkN M✶ ({q, z₁} : Set α) = 2 := by
      rw [rkN_eq_cardN_of_le_two M✶ h4d h3cd
        (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hYsub hz₁Y)))
        (by rw [cardN_pair (hYsub hqY) (hYsub hz₁Y) (Ne.symm hzq)]),
        cardN_pair (hYsub hqY) (hYsub hz₁Y) (Ne.symm hzq)]
    have hcl1 : M✶.closure {q, z₁} = M✶.closure {q, y₁} := by
      have hsub : ({q, z₁} : Set α) ⊆ M✶.closure {q, y₁} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)); exact hz₁cl
      have hrk2 : rkN M✶ (M✶.closure {q, y₁}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hy₁L)))
          (by rw [cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)]),
          cardN_pair (hYsub hqY) (hLsub hy₁L) (hqx_ne y₁ hy₁L)]
      refine 𝒯                   (by simpa using M✶.closure_subset_closure hsub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M✶ (M✶.closure_subset_ground _ hw)]
      have hle := rkN_mono M✶ (𝒢                 hw hsub)
      have hge := rkN_mono M✶ (𝒬                 w ({q, z₁} : Set α))
      omega
    have hcl2 : M✶.closure {q, z₁} = M✶.closure {q, y₂} := by
      have hsub : ({q, z₁} : Set α) ⊆ M✶.closure {q, y₂} := fun w hw => by
        rcases hw with rfl | rfl; exact mem_closure_of_mem M✶ (Or.inl rfl) (by rw [Matroid.dual_ground]; exact hYsub (by assumption)); exact hz₂cl
      have hrk2 : rkN M✶ (M✶.closure {q, y₂}) = 2 := by
        rw [rkN_closure, rkN_eq_cardN_of_le_two M✶ h4d h3cd
          (by simpa [Matroid.dual_ground] using 𝒢                 (hYsub hqY) (𝒥.mpr                        (hLsub hy₂L)))
          (by rw [cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)]),
          cardN_pair (hYsub hqY) (hLsub hy₂L) (hqx_ne y₂ hy₂L)]
      refine 𝒯                   (by simpa using M✶.closure_subset_closure hsub) fun w hw => ?_
      rw [mem_closure_iff_rkN_insert M✶ (M✶.closure_subset_ground _ hw)]
      have hle := rkN_mono M✶ (𝒢                 hw hsub)
      have hge := rkN_mono M✶ (𝒬                 w ({q, z₁} : Set α))
      omega
    have hy₂_in : y₂ ∈ M✶.closure {q, y₁} := by
      rw [← hcl1, hcl2]; exact mem_closure_of_mem M✶ (Or.inr rfl) (by rw [Matroid.dual_ground]; exact hYsub (by first | assumption | exact hB.subset hv₀B | exact hLY hy₁L | exact hLY hy₂L | exact hLY hyL))
    exact hnotL y₁ hy₁L y₂ (hLY hy₂L) hy₂_in (by simp [Ne.symm (hqx_ne y₂ hy₂L), Ne.symm hy₁₂]) hy₂L

/- ### Part 5: Explicit Isomorphism with `AG(3, 2)` -/

private lemma zmod2_finset_even_sum_iff :
    ∀ S : Finset (Fin 3 → ZMod 2),
      (∀ T ⊆ S, T.card % 2 = 0 → T.Nonempty → ∑ x ∈ T, x ≠ 0) ↔
        S.card ≤ 3 ∨ (S.card = 4 ∧ ∑ x ∈ S, x ≠ 0) := by
  intro S
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hadd_self : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by
    ext i; rcases h01 (v i) with h | h <;> simp [h]; rfl
  constructor
  · intro hno
    by_cases hle3 : S.card ≤ 3
    · exact Or.inl hle3
    · by_cases h4 : S.card = 4
      · refine Or.inr ⟨h4, hno S (Finset.Subset.refl S) (by omega) ?_⟩
        exact 𝓇.mp               (by omega)
      · exfalso
        have hge5 : 5 ≤ S.card := by omega
        obtain ⟨a₀, ha₀⟩ := 𝓇.mp               (by omega : 0 < S.card)
        let S' : Finset (Fin 3 → ZMod 2) := S.erase a₀
        have hS'card : 4 ≤ S'.card := by
          have h1 := 𝓱                        ha₀
          change S'.card = S.card - 1 at h1
          omega
        have hdep : ¬ LinearIndependent (ZMod 2) (fun x : S' => (x : Fin 3 → ZMod 2) - a₀) := by
          intro hli
          have hle := hli.fintype_card_le_finrank
          simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
          omega
        rw [Fintype.not_linearIndependent_iff] at hdep
        obtain ⟨c, hsum, x₀, hx₀⟩ := hdep
        let U : Finset (Fin 3 → ZMod 2) := (𝓆.filter           fun x : S' => c x = 1).image Subtype.val
        have hUS' : U ⊆ S' := fun y hy => by
          obtain ⟨x, _, rfl⟩ := 𝒵.mp                hy; exact x.2
        have hUS : U ⊆ S := hUS'.trans (𝓪                   a₀ S)
        have ha₀U : a₀ ∉ U := fun h => (𝓦                   a₀ S) (hUS' h)
        have hUne : U.Nonempty := ⟨x₀.1, 𝒵.mpr
          ⟨x₀, 𝒪.mpr                 ⟨𝓧               _, (h01 (c x₀)).resolve_left hx₀⟩, rfl⟩⟩
        have hUsum : ∑ y ∈ U, (y - a₀) = 0 := by
          rw [← 𝒷                                    𝓆           (fun x : S' => c x = 1)] at hsum
          have h0 : ∑ x ∈ 𝓆.filter           (fun x : S' => ¬ c x = 1), c x • ((x : Fin 3 → ZMod 2) - a₀) = 0 := by
            refine 𝓁                  fun x hx => ?_
            rw [(h01 (c x)).resolve_right (𝒪.mp                 hx).2, zero_smul]
          rw [h0, add_zero] at hsum
          have heq : ∑ y ∈ U, (y - a₀) = ∑ x ∈ 𝓆.filter           (fun x : S' => c x = 1),
              c x • ((x : Fin 3 → ZMod 2) - a₀) := by
            rw [𝓑                (fun _ _ _ _ h => Subtype.ext h)]
            refine 𝓃                rfl fun x hx => ?_
            rw [(𝒪.mp                 hx).2, one_smul]
          rw [heq, hsum]
        have hsub_eq : ∀ y : Fin 3 → ZMod 2, y - a₀ = y + a₀ := fun y => by
          ext i; rcases h01 (y i) with hy | hy <;> rcases h01 (a₀ i) with ha | ha <;> simp [hy, ha] <;> decide
        have hUadd : (∑ y ∈ U, y) + U.card • a₀ = 0 := by
          have : ∑ y ∈ U, (y + a₀) = 0 := by
            simpa only [← hsub_eq] using hUsum
          simpa [𝓥                     ] using this
        have h2k : ∀ k : ℕ, (2 * k) • a₀ = 0 := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, add_nsmul, ih, zero_add, two_nsmul, hadd_self]
        by_cases hev : U.card % 2 = 0
        · have hcard0 : U.card • a₀ = 0 := by
            rcases 𝓍                      hev with ⟨k, hk⟩
            rw [hk, h2k k]
          rw [hcard0, add_zero] at hUadd
          exact hno U hUS hev hUne hUadd
        · have hodd : U.card % 2 = 1 := by omega
          have hcard1 : U.card • a₀ = a₀ := by
            have hk : U.card = 2 * (U.card / 2) + 1 := by omega
            rw [hk, add_nsmul, h2k (U.card / 2), zero_add, one_nsmul]
          rw [hcard1] at hUadd
          have hins_sub : insert a₀ U ⊆ S := 𝓩                    ha₀ hUS
          have hins_even : (insert a₀ U).card % 2 = 0 := by
            rw [𝒶                            ha₀U]; omega
          have hins_sum : ∑ y ∈ insert a₀ U, y = 0 := by
            rw [𝒽                 ha₀U, add_comm]; exact hUadd
          exact hno (insert a₀ U) hins_sub hins_even ⟨a₀, 𝓨                      a₀ U⟩ hins_sum
  · intro hS T hTS hTev hTne
    have hTle : T.card ≤ S.card := 𝓮                   hTS
    have hTpos : 0 < T.card := 𝓇.mpr               hTne
    rcases hS with hle3 | ⟨h4, hSsum⟩
    · have hT2 : T.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := 𝓎.mp                  hT2
      rw [𝓒               hab]
      intro h0
      apply hab
      calc a = a + (a + b) := by rw [h0, add_zero]
        _ = (a + a) + b := by abel
        _ = b := by rw [hadd_self, zero_add]
    · have hT24 : T.card = 2 ∨ T.card = 4 := by omega
      rcases hT24 with hT2 | hT4
      · obtain ⟨a, b, hab, rfl⟩ := 𝓎.mp                  hT2
        rw [𝓒               hab]
        intro h0
        apply hab
        calc a = a + (a + b) := by rw [h0, add_zero]
          _ = (a + a) + b := by abel
          _ = b := by rw [hadd_self, zero_add]
      · have hTeq : T = S := 𝓅                              hTS (by omega)
        rw [hTeq]; exact hSsum

private lemma affineIndependent_zmod2_iff (S : Finset (Fin 3 → ZMod 2)) :
    AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) ↔
      S.card ≤ 3 ∨ (S.card = 4 ∧ ∑ x ∈ S, x ≠ 0) := by
  -- Characterize `AffineIndependent (ZMod 2)` via even-cardinality zero-sum sub-finsets!
  have hchar : AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) ↔
      ∀ T ⊆ S, T.card % 2 = 0 → T.Nonempty → ∑ x ∈ T, x ≠ 0 := by
    rw [affineIndependent_iff]
    constructor
    · intro haff T hTS hTeven hTne hsum
      let s : Finset S := S.attach.filter fun x => x.1 ∈ T
      let w : S → ZMod 2 := fun _ => 1
      have hs_card : s.card = T.card := by
        refine 𝓲               (fun x _ => x.1) (fun x hx => (𝒪.mp                 hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hTS hy⟩, 𝒪.mpr                 ⟨𝓂                 _ _, hy⟩, rfl⟩)
      have hw_sum : ∑ x ∈ s, w x = 0 := by
        simp only [w, 𝓢               , nsmul_eq_mul, mul_one, hs_card]
        exact (𝓊                        T.card 2).mpr (𝓍                      hTeven)
      have hw_vsub : ∑ x ∈ s, w x • (x : Fin 3 → ZMod 2) = 0 := by
        have heq : (∑ x ∈ s, w x • (x : Fin 3 → ZMod 2)) = ∑ y ∈ T, y := by
          refine 𝓣              (fun x _ => x.1) (fun x hx => (𝒪.mp                 hx).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, hTS hy⟩, 𝒪.mpr                 ⟨𝓂                 _ _, hy⟩, rfl⟩)
            (fun x _ => by simp [w])
        rw [heq, hsum]
      obtain ⟨y, hyT⟩ := hTne
      have hy_s : (⟨y, hTS hyT⟩ : S) ∈ s := 𝒪.mpr                 ⟨𝓂                 _ _, hyT⟩
      have h10 := haff s w hw_sum hw_vsub ⟨y, hTS hyT⟩ hy_s
      exact one_ne_zero h10
    · intro hno s w hw_sum hw_vsub i hi
      by_contra hwi
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hwi1 : w i = 1 := (h01 (w i)).resolve_left hwi
      let t : Finset S := s.filter fun x => w x = 1
      let T : Finset (Fin 3 → ZMod 2) := t.image Subtype.val
      have hTS : T ⊆ S := fun y hy => by
        obtain ⟨x, _, rfl⟩ := 𝒵.mp                hy
        exact x.2
      have ht_card : T.card = t.card :=
        𝓯                              t Subtype.val_injective
      have hw_t : ∑ x ∈ s, w x = (t.card : ZMod 2) := by
        rw [← 𝒷                                    s (fun x => w x = 1)]
        have h0 : ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x = 0 := by
          refine 𝓁                  fun x hx => (h01 (w x)).resolve_right (𝒪.mp                 hx).2
        have h1 : ∑ x ∈ s.filter (fun x => w x = 1), w x = (t.card : ZMod 2) := by
          calc ∑ x ∈ t, w x = ∑ _x ∈ t, (1 : ZMod 2) :=
                𝓃                rfl fun x hx => (𝒪.mp                 hx).2
            _ = (t.card : ZMod 2) := by simp
        rw [h0, add_zero]; exact h1
      have hTeven : T.card % 2 = 0 := by
        rw [ht_card]
        have h0 : (t.card : ZMod 2) = 0 := by rw [← hw_t, hw_sum]
        exact Nat.mod_eq_zero_of_dvd ((𝓊                        t.card 2).mp h0)
      have hTne : T.Nonempty := ⟨i.1, 𝒵.mpr                ⟨i, 𝒪.mpr                 ⟨hi, hwi1⟩, rfl⟩⟩
      have hTsum : ∑ y ∈ T, y = 0 := by
        rw [← 𝒷                                    s (fun x => w x = 1)] at hw_vsub
        have h0 : ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x • (x : Fin 3 → ZMod 2) = 0 := by
          refine 𝓁                  fun x hx => ?_
          rw [(h01 (w x)).resolve_right (𝒪.mp                 hx).2, zero_smul]
        rw [h0, add_zero] at hw_vsub
        have heq : ∑ y ∈ T, y = ∑ x ∈ t, w x • (x : Fin 3 → ZMod 2) := by
          rw [𝓑                (fun _ _ _ _ h => Subtype.ext h)]
          refine 𝓃                rfl fun x hx => ?_
          rw [(𝒪.mp                 hx).2, one_smul]
        rw [heq, hw_vsub]
      exact hno T hTS hTeven hTne hTsum
  rw [hchar]
  exact zmod2_finset_even_sum_iff S

private lemma zmod2_vec_cases (v : Fin 3 → ZMod 2) :
    v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 1, 0] ∨ v = ![0, 0, 1] ∨
    v = ![1, 1, 0] ∨ v = ![1, 0, 1] ∨ v = ![0, 1, 1] ∨ v = ![1, 1, 1] := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by fin_cases c; exact Or.inl rfl; exact Or.inr rfl
  rcases h01 (v 0) with h0 | h0 <;> rcases h01 (v 1) with h1 | h1 <;> rcases h01 (v 2) with h2 | h2
  · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma zmod2_cross_zero (x₀ x₁ x₂ y₀ y₁ y₂ : ZMod 2)
    (hx : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0) (hy : y₀ ≠ 0 ∨ y₁ ≠ 0 ∨ y₂ ≠ 0)
    (h0 : x₁ * y₂ + x₂ * y₁ = 0) (h1 : x₂ * y₀ + x₀ * y₂ = 0) (h2 : x₀ * y₁ + x₁ * y₀ = 0) :
    x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by fin_cases c; exact Or.inl rfl; exact Or.inr rfl
  have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp_all
  rcases h01 x₀ with rfl | rfl
  · rcases h01 x₁ with rfl | rfl
    · have hx2 : x₂ = 1 := (h01 x₂).resolve_left (by rcases hx with h | h | h; exact absurd rfl h; exact absurd rfl h; exact h)
      subst hx2
      have hy0 : y₀ = 0 := by simpa using h1
      have hy1 : y₁ = 0 := by simpa using h0
      have hy2 : y₂ = 1 := (h01 y₂).resolve_left (by rcases hy with h | h | h; exact absurd hy0 h; exact absurd hy1 h; exact h)
      exact ⟨hy0.symm, hy1.symm, hy2.symm⟩
    · have hy0 : y₀ = 0 := by simpa using h2
      subst hy0
      have hy2 : y₂ = x₂ * y₁ := heq _ _ (by simpa using h0)
      have hy1 : y₁ = 1 := (h01 y₁).resolve_left fun h => by
        subst h; simp at hy2; rcases hy with h | h | h; exact h rfl; exact h rfl; exact h hy2
      subst hy1
      exact ⟨rfl, rfl, by simpa using hy2.symm⟩
  · have hy1 : y₁ = x₁ * y₀ := heq _ _ (by simpa using h2)
    have hy2 : y₂ = x₂ * y₀ := heq _ _ (by simpa [add_comm] using h1)
    have hy0 : y₀ = 1 := (h01 y₀).resolve_left fun h => by
      subst h; simp at hy1 hy2; rcases hy with h | h | h; exact h rfl; exact h hy1; exact h hy2
    subst hy0
    exact ⟨rfl, by simpa using hy1.symm, by simpa using hy2.symm⟩

private lemma zmod2_plane_mem_of_decide (b₀ b₁ b₂ d : ZMod 2) (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2)
    (h : ∀ x : Fin 3 → ZMod 2, b₀ * x 0 + b₁ * x 1 + b₂ * x 2 = d →
      x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄)
    (x : Fin 3 → ZMod 2) (hx : b₀ * x 0 + b₁ * x 1 + b₂ * x 2 = d) :
    x ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin 3 → ZMod 2)) := by
  rcases h x hx with rfl | rfl | rfl | rfl <;> simp

private lemma zmod2_three_in_14_planes (u v w : Fin 3 → ZMod 2)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![0, 0, 1], ![1, 1, 0], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![0, 0, 1], ![1, 1, 0], ![0, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 1, 0], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]} ∨
    ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  have h4card : ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)).card = 4 := by
    have hu4 : u ≠ u + v + w := fun h => hvw (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : v i + w i = 0 := by
        calc v i + w i = (u i + u i) + (v i + w i) := by rw [h2, zero_add]
          _ = u i + (u i + v i + w i) := by ring
          _ = u i + u i := by rw [← hi]
          _ = 0 := h2 _
      calc v i = v i + 0 := (add_zero _).symm
        _ = v i + (v i + w i) := by rw [h1]
        _ = (v i + v i) + w i := by ring
        _ = w i := by rw [h2, zero_add])
    have hv4 : v ≠ u + v + w := fun h => huw (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : u i + w i = 0 := by
        calc u i + w i = (v i + v i) + (u i + w i) := by rw [h2, zero_add]
          _ = v i + (u i + v i + w i) := by ring
          _ = v i + v i := by rw [← hi]
          _ = 0 := h2 _
      calc u i = u i + 0 := (add_zero _).symm
        _ = u i + (u i + w i) := by rw [h1]
        _ = (u i + u i) + w i := by ring
        _ = w i := by rw [h2, zero_add])
    have hw4 : w ≠ u + v + w := fun h => huv (by
      ext i; have hi := congr_fun h i; simp only [Pi.add_apply] at hi
      have h1 : u i + v i = 0 := by
        calc u i + v i = (w i + w i) + (u i + v i) := by rw [h2, zero_add]
          _ = w i + (u i + v i + w i) := by ring
          _ = w i + w i := by rw [← hi]
          _ = 0 := h2 _
      calc u i = u i + 0 := (add_zero _).symm
        _ = u i + (u i + v i) := by rw [h1]
        _ = (u i + u i) + v i := by ring
        _ = v i := by rw [h2, zero_add])
    rw [𝒶                            (by simp [huv, huw, hu4]),
      𝒶                            (by simp [hvw, hv4]),
      𝒶                            (by simp [hw4]), 𝓭                    ]
  -- Helper: if `ℓ` is linear over `ZMod 2` and `P` has 4 elements with `ℓ x = c → x ∈ P`, then `{u,v,w,u+v+w} = P`!
  have hmatch : ∀ (a₀ a₁ a₂ c : ZMod 2) (P : Finset (Fin 3 → ZMod 2)),
      P.card ≤ 4 →
      (∀ x : Fin 3 → ZMod 2, a₀ * x 0 + a₁ * x 1 + a₂ * x 2 = c → x ∈ P) →
      a₀ * u 0 + a₁ * u 1 + a₂ * u 2 = c →
      a₀ * v 0 + a₁ * v 1 + a₂ * v 2 = c →
      a₀ * w 0 + a₁ * w 1 + a₂ * w 2 = c →
      ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = P := by
    intro a₀ a₁ a₂ c P hPcard hP hu hv hw
    refine 𝓅                              (fun x hx => ?_) (by omega)
    simp only [𝓏                , 𝓌                   ] at hx
    rcases hx with hx | hx | hx | hx <;> subst x
    · exact hP u hu
    · exact hP v hv
    · exact hP w hw
    · refine hP (u + v + w) ?_
      simp only [Pi.add_apply]
      calc a₀ * (u 0 + v 0 + w 0) + a₁ * (u 1 + v 1 + w 1) + a₂ * (u 2 + v 2 + w 2)
          = (a₀ * u 0 + a₁ * u 1 + a₂ * u 2) + (a₀ * v 0 + a₁ * v 1 + a₂ * v 2) +
            (a₀ * w 0 + a₁ * w 1 + a₂ * w 2) := by ring
        _ = c + c + c := by rw [hu, hv, hw]
        _ = c := by rw [h2 c, zero_add]
  -- Cross product `a = (v + u) × (w + u)` is orthogonal to `v + u` and `w + u` and is nonzero!
  let du0 := v 0 + u 0; let du1 := v 1 + u 1; let du2 := v 2 + u 2
  let dw0 := w 0 + u 0; let dw1 := w 1 + u 1; let dw2 := w 2 + u 2
  let a0 := du1 * dw2 + du2 * dw1
  let a1 := du2 * dw0 + du0 * dw2
  let a2 := du0 * dw1 + du1 * dw0
  have hne0 : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra hall0
    have ha0 : a0 = 0 := by by_contra h; exact hall0 (Or.inl h)
    have ha1 : a1 = 0 := by by_contra h; exact hall0 (Or.inr (Or.inl h))
    have ha2 : a2 = 0 := by by_contra h; exact hall0 (Or.inr (Or.inr h))
    have hdu_ne : du0 ≠ 0 ∨ du1 ≠ 0 ∨ du2 ≠ 0 := by
      by_contra h
      have h0 : v 0 + u 0 = 0 := by by_contra hn; exact h (Or.inl hn)
      have h1 : v 1 + u 1 = 0 := by by_contra hn; exact h (Or.inr (Or.inl hn))
      have h2' : v 2 + u 2 = 0 := by by_contra hn; exact h (Or.inr (Or.inr hn))
      apply huv; ext i; fin_cases i
      · calc u 0 = u 0 + 0 := (add_zero _).symm
          _ = u 0 + (v 0 + u 0) := by rw [h0]
          _ = (u 0 + u 0) + v 0 := by ring
          _ = v 0 := by rw [h2, zero_add]
      · calc u 1 = u 1 + 0 := (add_zero _).symm
          _ = u 1 + (v 1 + u 1) := by rw [h1]
          _ = (u 1 + u 1) + v 1 := by ring
          _ = v 1 := by rw [h2, zero_add]
      · calc u 2 = u 2 + 0 := (add_zero _).symm
          _ = u 2 + (v 2 + u 2) := by rw [h2']
          _ = (u 2 + u 2) + v 2 := by ring
          _ = v 2 := by rw [h2, zero_add]
    have hdw_ne : dw0 ≠ 0 ∨ dw1 ≠ 0 ∨ dw2 ≠ 0 := by
      by_contra h
      have h0 : w 0 + u 0 = 0 := by by_contra hn; exact h (Or.inl hn)
      have h1 : w 1 + u 1 = 0 := by by_contra hn; exact h (Or.inr (Or.inl hn))
      have h2' : w 2 + u 2 = 0 := by by_contra hn; exact h (Or.inr (Or.inr hn))
      apply huw; ext i; fin_cases i
      · calc u 0 = u 0 + 0 := (add_zero _).symm
          _ = u 0 + (w 0 + u 0) := by rw [h0]
          _ = (u 0 + u 0) + w 0 := by ring
          _ = w 0 := by rw [h2, zero_add]
      · calc u 1 = u 1 + 0 := (add_zero _).symm
          _ = u 1 + (w 1 + u 1) := by rw [h1]
          _ = (u 1 + u 1) + w 1 := by ring
          _ = w 1 := by rw [h2, zero_add]
      · calc u 2 = u 2 + 0 := (add_zero _).symm
          _ = u 2 + (w 2 + u 2) := by rw [h2']
          _ = (u 2 + u 2) + w 2 := by ring
          _ = w 2 := by rw [h2, zero_add]
    have hdu_eq_dw : du0 = dw0 ∧ du1 = dw1 ∧ du2 = dw2 :=
      zmod2_cross_zero du0 du1 du2 dw0 dw1 dw2 hdu_ne hdw_ne ha0 ha1 ha2
    apply hvw; ext i; fin_cases i
    · have h : v 0 + u 0 = w 0 + u 0 := hdu_eq_dw.1
      calc v 0 = (v 0 + u 0) + u 0 := by rw [add_assoc, h2, add_zero]
        _ = (w 0 + u 0) + u 0 := by rw [h]
        _ = w 0 := by rw [add_assoc, h2, add_zero]
    · have h : v 1 + u 1 = w 1 + u 1 := hdu_eq_dw.2.1
      calc v 1 = (v 1 + u 1) + u 1 := by rw [add_assoc, h2, add_zero]
        _ = (w 1 + u 1) + u 1 := by rw [h]
        _ = w 1 := by rw [add_assoc, h2, add_zero]
    · have h : v 2 + u 2 = w 2 + u 2 := hdu_eq_dw.2.2
      calc v 2 = (v 2 + u 2) + u 2 := by rw [add_assoc, h2, add_zero]
        _ = (w 2 + u 2) + u 2 := by rw [h]
        _ = w 2 := by rw [add_assoc, h2, add_zero]
  have hdot_v : a0 * v 0 + a1 * v 1 + a2 * v 2 = a0 * u 0 + a1 * u 1 + a2 * u 2 := by
    have h0 : a0 * du0 + a1 * du1 + a2 * du2 = 0 := by
      dsimp only [a0, a1, a2]
      calc (du1 * dw2 + du2 * dw1) * du0 + (du2 * dw0 + du0 * dw2) * du1 + (du0 * dw1 + du1 * dw0) * du2
          = (du0 * du1 * dw2 + du0 * du1 * dw2) + (du0 * du2 * dw1 + du0 * du2 * dw1) +
            (du1 * du2 * dw0 + du1 * du2 * dw0) := by ring
        _ = 0 := by simp only [h2, add_zero]
    calc a0 * v 0 + a1 * v 1 + a2 * v 2
        = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * du0 + a1 * du1 + a2 * du2) := by
            dsimp only [du0, du1, du2]
            calc a0 * v 0 + a1 * v 1 + a2 * v 2
                = a0 * v 0 + a1 * v 1 + a2 * v 2 + (a0 * u 0 + a0 * u 0) + (a1 * u 1 + a1 * u 1) + (a2 * u 2 + a2 * u 2) := by
                    rw [h2, h2, h2, add_zero, add_zero, add_zero]
              _ = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * (v 0 + u 0) + a1 * (v 1 + u 1) + a2 * (v 2 + u 2)) := by ring
      _ = a0 * u 0 + a1 * u 1 + a2 * u 2 := by rw [h0, add_zero]
  have hdot_w : a0 * w 0 + a1 * w 1 + a2 * w 2 = a0 * u 0 + a1 * u 1 + a2 * u 2 := by
    have h0 : a0 * dw0 + a1 * dw1 + a2 * dw2 = 0 := by
      dsimp only [a0, a1, a2]
      calc (du1 * dw2 + du2 * dw1) * dw0 + (du2 * dw0 + du0 * dw2) * dw1 + (du0 * dw1 + du1 * dw0) * dw2
          = (dw0 * dw1 * du2 + dw0 * dw1 * du2) + (dw0 * dw2 * du1 + dw0 * dw2 * du1) +
            (dw1 * dw2 * du0 + dw1 * dw2 * du0) := by ring
        _ = 0 := by simp only [h2, add_zero]
    calc a0 * w 0 + a1 * w 1 + a2 * w 2
        = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * dw0 + a1 * dw1 + a2 * dw2) := by
            dsimp only [dw0, dw1, dw2]
            calc a0 * w 0 + a1 * w 1 + a2 * w 2
                = a0 * w 0 + a1 * w 1 + a2 * w 2 + (a0 * u 0 + a0 * u 0) + (a1 * u 1 + a1 * u 1) + (a2 * u 2 + a2 * u 2) := by
                    rw [h2, h2, h2, add_zero, add_zero, add_zero]
              _ = (a0 * u 0 + a1 * u 1 + a2 * u 2) + (a0 * (w 0 + u 0) + a1 * (w 1 + u 1) + a2 * (w 2 + u 2)) := by ring
      _ = a0 * u 0 + a1 * u 1 + a2 * u 2 := by rw [h0, add_zero]
  set c := a0 * u 0 + a1 * u 1 + a2 * u 2 with hc_def
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by fin_cases x; exact Or.inl rfl; exact Or.inr rfl
  have hcard4 : ∀ (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2), ({x₁, x₂, x₃, x₄} : Finset (Fin 3 → ZMod 2)).card ≤ 4 :=
    fun x₁ x₂ x₃ x₄ => (𝒿                     _ _).trans (𝓗
      ((𝒿                     _ _).trans (𝓗
        ((𝒿                     _ _).trans (by simp)))))
  rcases h01 a0 with ha0 | ha0 <;> rcases h01 a1 with ha1 | ha1 <;> rcases h01 a2 with ha2 | ha2 <;>
    rcases h01 c with hc | hc
  · exfalso; rcases hne0 with h | h | h <;> exact h (by assumption)
  · exfalso; rcases hne0 with h | h | h <;> exact h (by assumption)
  · left
    exact hmatch 0 0 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 0 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 0 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 0 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; left
    exact hmatch 0 1 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 1 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; left
    exact hmatch 0 1 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; left
    exact hmatch 0 1 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 0 1 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; left
    exact hmatch 1 0 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; left
    exact hmatch 1 0 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; left
    exact hmatch 1 0 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; left
    exact hmatch 1 0 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 0 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; left
    exact hmatch 1 1 0 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 0 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; left
    exact hmatch 1 1 0 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 0 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    exact hmatch 1 1 1 0 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 1 0 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)
  · right; right; right; left
    exact hmatch 1 1 1 1 _ (hcard4 _ _ _ _) (zmod2_plane_mem_of_decide 1 1 1 1 _ _ _ _ (by decide))
      (by simpa [ha0, ha1, ha2, hc] using hc_def.symm)
      (by simpa [ha0, ha1, ha2, hc] using hdot_v) (by simpa [ha0, ha1, ha2, hc] using hdot_w)

private structure AG32Frame {α : Type} (M : Matroid α) where
  e₀ : α
  e₁ : α
  e₂ : α
  e₃ : α
  e₁₂ : α
  e₁₃ : α
  e₂₃ : α
  e₁₂₃ : α
  he₀E : e₀ ∈ M.E
  he₁E : e₁ ∈ M.E
  he₂E : e₂ ∈ M.E
  he₃E : e₃ ∈ M.E
  he₁₂E : e₁₂ ∈ M.E
  he₁₃E : e₁₃ ∈ M.E
  he₂₃E : e₂₃ ∈ M.E
  he₁₂₃E : e₁₂₃ ∈ M.E
  h01 : e₀ ≠ e₁
  h02 : e₀ ≠ e₂
  h03 : e₀ ≠ e₃
  h12 : e₁ ≠ e₂
  h13 : e₁ ≠ e₃
  h23 : e₂ ≠ e₃
  h12_0 : e₁₂ ≠ e₀
  h12_1 : e₁₂ ≠ e₁
  h12_2 : e₁₂ ≠ e₂
  h12_3 : e₁₂ ≠ e₃
  h13_0 : e₁₃ ≠ e₀
  h13_1 : e₁₃ ≠ e₁
  h13_2 : e₁₃ ≠ e₂
  h13_3 : e₁₃ ≠ e₃
  h23_0 : e₂₃ ≠ e₀
  h23_1 : e₂₃ ≠ e₁
  h23_2 : e₂₃ ≠ e₂
  h23_3 : e₂₃ ≠ e₃
  h12_13 : e₁₂ ≠ e₁₃
  h12_23 : e₁₂ ≠ e₂₃
  h13_23 : e₁₃ ≠ e₂₃
  h123_0 : e₁₂₃ ≠ e₀
  h123_1 : e₁₂₃ ≠ e₁
  h123_2 : e₁₂₃ ≠ e₂
  h123_3 : e₁₂₃ ≠ e₃
  h123_12 : e₁₂₃ ≠ e₁₂
  h123_13 : e₁₂₃ ≠ e₁₃
  h123_23 : e₁₂₃ ≠ e₂₃
  hE_eq : M.E = {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃}
  hind3 : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M.Indep X
  hcl3_card4 : ∀ X : Set α, X ⊆ M.E → cardN X = 3 → cardN (M.closure X) = 4
  hcl_eq_of_sub3 : ∀ (X Y : Set α), X ⊆ M.E → Y ⊆ M.closure X → cardN X = 3 → cardN Y = 3 → M.closure Y = M.closure X
  hcl012 : M.closure {e₀, e₁, e₂} = {e₀, e₁, e₂, e₁₂}
  hcl013 : M.closure {e₀, e₁, e₃} = {e₀, e₁, e₃, e₁₃}
  hcl023 : M.closure {e₀, e₂, e₃} = {e₀, e₂, e₃, e₂₃}
  hcl123 : M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃}
  hcl01_23 : M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃}
  hcl02_13 : M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃}
  hcl03_12 : M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃}
  hcl12_13 : M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃}
  hcl13_12 : M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃}
  hcl23_12 : M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃}
  hcl1_12_13 : M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃}
  hcl2_12_23 : M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃}
  hcl3_13_23 : M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃}
  hcl0_12_13 : M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃}

private lemma exists_ag32_frame {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4)
    (hno3 : ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3)
    (hno3d : ∀ T : Set α, M✶.IsCircuit T → cardN T ≠ 3) :
    Nonempty (AG32Frame M) := by
  classical
  have h4 : 4 ≤ cardN M.E := by omega
  have h4d : 4 ≤ cardN M✶.E := by simpa [Matroid.dual_ground] using h4
  -- Every subset of size `≤ 3` is independent in `M` (and `M✶`)
  have hind3 : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M.Indep X := fun X hX hle => by
    by_contra hdep
    obtain ⟨C, hCX, hC⟩ := ((M.not_indep_iff hX).mp hdep).exists_isCircuit_subset
    have hge3 := three_le_cardN_circuit M h4 h3c hC
    have hCle := cardN_mono hCX hX
    exact hno3 C hC (by omega)
  have hind3d : ∀ X : Set α, X ⊆ M.E → cardN X ≤ 3 → M✶.Indep X := fun X hX hle => by
    by_contra hdep
    obtain ⟨C, hCX, hC⟩ := ((M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hX)).mp hdep).exists_isCircuit_subset
    have hge3 := three_le_cardN_circuit M✶ h4d h3cd hC
    have hCle := cardN_mono hCX hX
    exact hno3d C hC (by omega)
  -- Every 3-subset `X ⊆ M.E` has `cardN (M.closure X) = 4`!
  have hcl3_card4 : ∀ X : Set α, X ⊆ M.E → cardN X = 3 → cardN (M.closure X) = 4 := by
    intro X hX hX3
    let H : Set α := M.closure X
    have hHsub : H ⊆ M.E := M.closure_subset_ground X
    have hHrk : rkN M H = 3 := by
      rw [rkN_closure, (rkN_indep_iff M hX).mp (hind3 X hX (by omega)), hX3]
    let D : Set α := M.E \ H
    have hDsub : D ⊆ M.E := 𝒦
    have hDrk : rkN M✶ D + 1 = cardN D := by
      have h1 := rkN_dual M hDsub
      rw [𝒲                         hHsub, hrk4, hHrk] at h1
      omega
    have hDdep : M✶.Dep D := (M✶.not_indep_iff (by simpa [Matroid.dual_ground] using hDsub)).mp fun hind => by
      have := (rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hDsub)).mp hind
      omega
    have hDssub : ∀ x ∈ D, M✶.Indep (D \ {x}) := by
      intro x hxD
      have hxsub : D \ {x} ⊆ M.E := 𝒦.trans               hDsub
      rw [rkN_indep_iff M✶ (by simpa [Matroid.dual_ground] using hxsub)]
      have hdiff : M.E \ (D \ {x}) = insert x H := by
        ext z; simp only [D, 𝒸           , 𝒞                 ]
        constructor
        · intro ⟨hzE, hnot⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzH : z ∈ H
            · exact Or.inr hzH
            · exact absurd ⟨⟨hzE, hzH⟩, hzx⟩ hnot
        · rintro (rfl | hzH)
          · exact ⟨hDsub hxD, fun h => h.2 rfl⟩
          · exact ⟨hHsub hzH, fun h => h.1.2 hzH⟩
      have h1 := rkN_dual M hxsub
      have hins_rk : rkN M (insert x H) = 4 := by
        rw [rkN_insert_of_notMem_closure M (hDsub hxD) (by simpa [H] using hxD.2), hHrk]
      rw [hdiff, hrk4, hins_rk] at h1
      omega
    have hDcirc : M✶.IsCircuit D := by
      obtain ⟨C', hC'sub, hC'⟩ := hDdep.exists_isCircuit_subset
      have hC'eq : C' = D := by
        by_contra hne
        obtain ⟨x, hxD, hxC'⟩ := 𝒴                     (ssubset_iff_subset_ne.mpr ⟨hC'sub, hne⟩)
        exact hC'.dep.not_indep ((hDssub x hxD).subset (𝒾                         hC'sub hxC'))
      rwa [← hC'eq]
    have hDge3 : 3 ≤ cardN D := three_le_cardN_circuit M✶ h4d h3cd hDcirc
    have hDne3 : cardN D ≠ 3 := hno3d D hDcirc
    have hDle4 : cardN D ≤ 4 := cardN_circuit_le_circ M✶ hcd4 hDcirc
    have hD4 : cardN D = 4 := by omega
    have hpart := cardN_sdiff_add hHsub 𝒰
    change cardN D + cardN H = cardN M.E at hpart
    change cardN H = 4
    omega
  -- Helper: any 3 distinct elements of a 4-element hyperplane `H = M.closure X` span `H`!
  have hcl_eq_of_sub3 : ∀ (X Y : Set α), X ⊆ M.E → Y ⊆ M.closure X →
      cardN X = 3 → cardN Y = 3 → M.closure Y = M.closure X := by
    intro X Y hX hY hX3 hY3
    have hYsub : Y ⊆ M.E := hY.trans (M.closure_subset_ground X)
    have hsub : M.closure Y ⊆ M.closure X := by simpa using M.closure_subset_closure hY
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (M.closure_subset_ground X)
    rw [hcl3_card4 X hX hX3, hcl3_card4 Y hYsub hY3] at hlt
    omega
  -- Helper: for any 3 distinct elements `a, b, c ∈ M.E`, there is a unique 4th element `d ∈ M.closure {a, b, c} \ {a, b, c}`
  have hex_fourth : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      ∃ d ∈ M.E, d ∉ ({a, b, c} : Set α) ∧ M.closure {a, b, c} = {a, b, c, d} := by
    intro a b c ha hb hc hab hac hbc
    have hsub : ({a, b, c} : Set α) ⊆ M.E := fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : cardN ({a, b, c} : Set α) = 3 := cardN_triple ha hb hc hab hac hbc
    have hcl4 : cardN (M.closure {a, b, c}) = 4 := hcl3_card4 _ hsub hcard3
    have hrem1 : cardN (M.closure {a, b, c} \ {a, b, c}) = 1 := by
      have := cardN_sdiff_add (M.subset_closure {a, b, c} hsub) (M.closure_subset_ground _); omega
    obtain ⟨d, hdcl, hdnot⟩ := exists_mem_of_cardN_pos (M := M) (X := M.closure {a, b, c} \ {a, b, c}) (𝒦.trans               (M.closure_subset_ground _)) (by omega)
    have hdE : d ∈ M.E := M.closure_subset_ground _ hdcl
    refine ⟨d, hdE, hdnot, ?_⟩
    have h4sub : ({a, b, c, d} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
      · exact hdcl
    have h4card : cardN ({a, b, c, d} : Set α) = 4 := by
      have heq : ({a, b, c, d} : Set α) = insert d {a, b, c} := by ext z; simp [or_comm, or_left_comm]
      rw [heq, cardN_insert_of_notMem hdE hdnot hsub, hcard3]
    by_contra hne
    have hlt := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨h4sub, Ne.symm hne⟩) (M.closure_subset_ground _)
    omega
  -- Pick a basis `B = {e₀, e₁, e₂, e₃}` of `M`!
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBsub : B ⊆ M.E := hB.subset_ground
  have hBcard : cardN B = 4 := by
    have h1 : (cardN B : ℕ∞) = (rkN M M.E : ℕ∞) := by
      rw [coe_cardN hBsub, coe_rkN_ground, hB.encard_eq_eRank]
    have : cardN B = rkN M M.E := by exact_mod_cast h1
    omega
  obtain ⟨e₀, e₁, he₀B, he₁B, h01⟩ := exists_two_mem_sdiff hBsub (by omega : 2 ≤ cardN B)
  have hBrem2 : cardN (B \ {e₀, e₁}) = 2 := by
    have hsub : ({e₀, e₁} : Set α) ⊆ B := fun z hz => by rcases hz with rfl | rfl; exact he₀B; exact he₁B
    have h1 := cardN_sdiff_add hsub hBsub
    rw [cardN_pair (hBsub he₀B) (hBsub he₁B) h01, hBcard] at h1; omega
  obtain ⟨e₂, e₃, ⟨he₂B, h2not⟩, ⟨he₃B, h3not⟩, h23⟩ :=
    exists_two_mem_sdiff (M := M) (X := B \ {e₀, e₁}) (𝒦.trans               hBsub) (by omega)
  have h02 : e₀ ≠ e₂ := fun h => h2not (Or.inl h.symm)
  have h12 : e₁ ≠ e₂ := fun h => h2not (Or.inr h.symm)
  have h03 : e₀ ≠ e₃ := fun h => h3not (Or.inl h.symm)
  have h13 : e₁ ≠ e₃ := fun h => h3not (Or.inr h.symm)
  have he₀E : e₀ ∈ M.E := hBsub he₀B
  have he₁E : e₁ ∈ M.E := hBsub he₁B
  have he₂E : e₂ ∈ M.E := hBsub he₂B
  have he₃E : e₃ ∈ M.E := hBsub he₃B
  have hBeq : B = {e₀, e₁, e₂, e₃} := by
    have hsub : ({e₀, e₁, e₂, e₃} : Set α) ⊆ B := fun z hz => by rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have h4c : cardN ({e₀, e₁, e₂, e₃} : Set α) = 4 := by
      rw [cardN_insert_of_notMem he₀E (by simp [h01, h02, h03])
        (𝒢                 he₁E (𝒢                 he₂E (𝒥.mpr                        he₃E))),
        cardN_triple he₁E he₂E he₃E h12 h13 h23]
    by_contra hne
    have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) hBsub
    omega
  have hBind : M.Indep ({e₀, e₁, e₂, e₃} : Set α) := hBeq ▸ hB.indep
  -- Useful: no 4th element of `{e₀, e₁, e₂, e₃}` lies in the closure of the other 3!
  have hnot_in_cl : ∀ a b c d : α, ({a, b, c, d} : Set α) = {e₀, e₁, e₂, e₃} →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → d ∉ M.closure {a, b, c} := by
    intro a b c d heq hab hac had hbc hbd hcd hdcl
    have hind4 : M.Indep ({a, b, c, d} : Set α) := heq ▸ hBind
    have hsub4 : ({a, b, c, d} : Set α) ⊆ M.E := hind4.subset_ground
    have hcard4 : cardN ({a, b, c, d} : Set α) = 4 := by
      rw [cardN_insert_of_notMem (hsub4 (Or.inl rfl)) (by simp [hab, hac, had])
        (fun z hz => hsub4 (Or.inr hz)),
        cardN_triple (hsub4 (Or.inr (Or.inl rfl))) (hsub4 (Or.inr (Or.inr (Or.inl rfl))))
          (hsub4 (Or.inr (Or.inr (Or.inr rfl)))) hbc hbd hcd]
    have hsub_cl : ({a, b, c, d} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) (hsub4 (Or.inl rfl))
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (hsub4 (Or.inr (Or.inl rfl)))
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (hsub4 (Or.inr (Or.inr (Or.inl rfl))))
      · exact hdcl
    have hrk4' := (rkN_indep_iff M hsub4).mp hind4
    have hle := rkN_mono M hsub_cl
    rw [rkN_closure] at hle
    have h3 := rkN_le_cardN M (X := {a, b, c}) (fun z hz => hsub4 (by rcases hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))))
    rw [cardN_triple (hsub4 (Or.inl rfl)) (hsub4 (Or.inr (Or.inl rfl))) (hsub4 (Or.inr (Or.inr (Or.inl rfl)))) hab hac hbc] at h3
    omega
  -- Define `e₁₂, e₁₃, e₂₃` as the unique 4th points of `cl{e₀,e₁,e₂}`, `cl{e₀,e₁,e₃}`, `cl{e₀,e₂,e₃}`!
  obtain ⟨e₁₂, he₁₂E, h12not, hcl012⟩ := hex_fourth e₀ e₁ e₂ he₀E he₁E he₂E h01 h02 h12
  obtain ⟨e₁₃, he₁₃E, h13not, hcl013⟩ := hex_fourth e₀ e₁ e₃ he₀E he₁E he₃E h01 h03 h13
  obtain ⟨e₂₃, he₂₃E, h23not, hcl023⟩ := hex_fourth e₀ e₂ e₃ he₀E he₂E he₃E h02 h03 h23
  -- Check pairwise distinctness of `{e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃}`!
  have h12_0 : e₁₂ ≠ e₀ := fun h => h12not (Or.inl h)
  have h12_1 : e₁₂ ≠ e₁ := fun h => h12not (Or.inr (Or.inl h))
  have h12_2 : e₁₂ ≠ e₂ := fun h => h12not (Or.inr (Or.inr h))
  have h12_3 : e₁₂ ≠ e₃ := fun h => hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 (by rw [hcl012, ← h]; simp)
  have h13_0 : e₁₃ ≠ e₀ := fun h => h13not (Or.inl h)
  have h13_1 : e₁₃ ≠ e₁ := fun h => h13not (Or.inr (Or.inl h))
  have h13_3 : e₁₃ ≠ e₃ := fun h => h13not (Or.inr (Or.inr h))
  have h13_2 : e₁₃ ≠ e₂ := fun h => hnot_in_cl e₀ e₁ e₃ e₂ (by ext z; simp [or_comm, or_left_comm])
    h01 h03 h02 h13 h12 h23.symm (by rw [hcl013, ← h]; simp)
  have h23_0 : e₂₃ ≠ e₀ := fun h => h23not (Or.inl h)
  have h23_2 : e₂₃ ≠ e₂ := fun h => h23not (Or.inr (Or.inl h))
  have h23_3 : e₂₃ ≠ e₃ := fun h => h23not (Or.inr (Or.inr h))
  have h23_1 : e₂₃ ≠ e₁ := fun h => hnot_in_cl e₀ e₂ e₃ e₁ (by ext z; simp [or_comm, or_left_comm])
    h02 h03 h01 h23 h12.symm h13.symm (by rw [hcl023, ← h]; simp)
  have h12_13 : e₁₂ ≠ e₁₃ := by
    intro heq
    have hsub : ({e₀, e₁, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl013]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₁, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₂} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl012]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₁, e₃} {e₀, e₁, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₁E he₃E h01 h03 h13) (cardN_triple he₀E he₁E he₁₂E h01 h12_0.symm h12_1.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₂} {e₀, e₁, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₂E h01 h02 h12) (cardN_triple he₀E he₁E he₁₂E h01 h12_0.symm h12_1.symm)
    have h3in : e₃ ∈ M.closure {e₀, e₁, e₂} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 h3in
  have h12_23 : e₁₂ ≠ e₂₃ := by
    intro heq
    have hsub : ({e₀, e₂, e₁₂} : Set α) ⊆ M.closure {e₀, e₂, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl023]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₂, e₁₂} : Set α) ⊆ M.closure {e₀, e₁, e₂} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl012]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₂, e₃} {e₀, e₂, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₂E he₃E h02 h03 h23) (cardN_triple he₀E he₂E he₁₂E h02 h12_0.symm h12_2.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₂} {e₀, e₂, e₁₂}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₂E h01 h02 h12) (cardN_triple he₀E he₂E he₁₂E h02 h12_0.symm h12_2.symm)
    have h3in : e₃ ∈ M.closure {e₀, e₁, e₂} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₂ e₃ rfl h01 h02 h03 h12 h13 h23 h3in
  have h13_23 : e₁₃ ≠ e₂₃ := by
    intro heq
    have hsub : ({e₀, e₃, e₁₃} : Set α) ⊆ M.closure {e₀, e₂, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl023]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [heq]; exact Or.inr (Or.inr (Or.inr rfl))
    have hsub2 : ({e₀, e₃, e₁₃} : Set α) ⊆ M.closure {e₀, e₁, e₃} := fun z hz => by
      rcases hz with rfl | rfl | rfl <;> rw [hcl013]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have heq_cl1 := hcl_eq_of_sub3 {e₀, e₂, e₃} {e₀, e₃, e₁₃}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub
      (cardN_triple he₀E he₂E he₃E h02 h03 h23) (cardN_triple he₀E he₃E he₁₃E h03 h13_0.symm h13_3.symm)
    have heq_cl2 := hcl_eq_of_sub3 {e₀, e₁, e₃} {e₀, e₃, e₁₃}
      (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption) hsub2
      (cardN_triple he₀E he₁E he₃E h01 h03 h13) (cardN_triple he₀E he₃E he₁₃E h03 h13_0.symm h13_3.symm)
    have h2in : e₂ ∈ M.closure {e₀, e₁, e₃} := by rw [← heq_cl2, heq_cl1]; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    exact hnot_in_cl e₀ e₁ e₃ e₂ (by ext z; simp [or_comm, or_left_comm])
      h01 h03 h02 h13 h12 h23.symm h2in
  -- Define `e₁₂₃` as the unique 8th element of `M.E`!
  let S7 : Set α := {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃}
  have hS7sub : S7 ⊆ M.E := fun z hz => by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS7card : cardN S7 = 7 := by
    rw [cardN_insert_of_notMem he₀E (by simp [h01, h02, h03, h12_0.symm, h13_0.symm, h23_0.symm]) (fun z hz => hS7sub (Or.inr hz)),
      cardN_insert_of_notMem he₁E (by simp [h12, h13, h12_1.symm, h13_1.symm, h23_1.symm]) (fun z hz => hS7sub (Or.inr (Or.inr hz))),
      cardN_insert_of_notMem he₂E (by simp [h23, h12_2.symm, h13_2.symm, h23_2.symm]) (fun z hz => hS7sub (Or.inr (Or.inr (Or.inr hz)))),
      cardN_insert_of_notMem he₃E (by simp [h12_3.symm, h13_3.symm, h23_3.symm]) (fun z hz => hS7sub (Or.inr (Or.inr (Or.inr (Or.inr hz))))),
      cardN_triple he₁₂E he₁₃E he₂₃E h12_13 h12_23 h13_23]
  have hrem8 : cardN (M.E \ S7) = 1 := by
    have := cardN_sdiff_add hS7sub 𝒰             ; omega
  obtain ⟨e₁₂₃, he₁₂₃E, h123not⟩ := exists_mem_of_cardN_pos (M := M) (X := M.E \ S7) 𝒦               (by omega)
  have h123_0 : e₁₂₃ ≠ e₀ := fun h => h123not (Or.inl h)
  have h123_1 : e₁₂₃ ≠ e₁ := fun h => h123not (Or.inr (Or.inl h))
  have h123_2 : e₁₂₃ ≠ e₂ := fun h => h123not (Or.inr (Or.inr (Or.inl h)))
  have h123_3 : e₁₂₃ ≠ e₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h123_12 : e₁₂₃ ≠ e₁₂ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h123_13 : e₁₂₃ ≠ e₁₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have h123_23 : e₁₂₃ ≠ e₂₃ := fun h => h123not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hE_eq : M.E = {e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} := by
    have hsub : ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) ⊆ M.E :=
      fun z hz => by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard8 : cardN ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) = 8 := by
      have heq : ({e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃} : Set α) = insert e₁₂₃ S7 := by
        ext z; simp only [S7, 𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
      rw [heq, cardN_insert_of_notMem he₁₂₃E h123not hS7sub, hS7card]
    by_contra hne
    have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) 𝒰
    omega
  -- Helper to force a 4th hyperplane point by eliminating the other 4 points of `M.E`:
  have hcl_force : ∀ (a b c d : α), a ∈ M.E → b ∈ M.E → c ∈ M.E → d ∈ M.E →
      a ≠ b → a ≠ c → b ≠ c → d ∉ ({a, b, c} : Set α) →
      (∀ z ∈ M.E, z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ∉ M.closure {a, b, c}) →
      M.closure {a, b, c} = {a, b, c, d} := by
    intro a b c d ha hb hc hd hab hac hbc hdnot hkill
    obtain ⟨w, hwE, hwnot, hclw⟩ := hex_fourth a b c ha hb hc hab hac hbc
    have hwd : w = d := by
      by_contra hne
      have hwa : w ≠ a := fun h => hwnot (Or.inl h)
      have hwb : w ≠ b := fun h => hwnot (Or.inr (Or.inl h))
      have hwc : w ≠ c := fun h => hwnot (Or.inr (Or.inr h))
      exact hkill w hwE hwa hwb hwc hne (by rw [hclw]; simp)
    rw [hclw, hwd]
  -- Helper: if `z ∈ cl{a, b, c}` and `u, v, w ∈ cl{a, b, c}` (3 distinct) then `cl{u, v, w} = cl{a, b, c}`!
  -- Now force the remaining 11 hyperplanes of `AG(3, 2)`!
  -- Convenience: given `hcl : M.closure {p, q, r} = {p, q, r, s}`, `z ∈ cl{a, b, c}` cannot hold if 3 elements of `{p, q, r, s}` lie in `{a, b, c, z}` and the 4th is not in `cl{a, b, c}`!
  have hcl_mem_contra : ∀ (p q r s a b c z : α),
      p ∈ M.E → q ∈ M.E → r ∈ M.E →
      p ≠ q → p ≠ r → q ≠ r →
      M.closure {p, q, r} = {p, q, r, s} →
      ∀ (u v w t : α), ({u, v, w, t} : Set α) = {p, q, r, s} →
      u ≠ v → u ≠ w → v ≠ w →
      u ∈ ({a, b, c, z} : Set α) → v ∈ ({a, b, c, z} : Set α) → w ∈ ({a, b, c, z} : Set α) →
      z ∈ M.closure {a, b, c} → t ∈ M.closure {a, b, c} := by
    intro p q r s a b c z hp hq hr hpq hpr hqr hcl u v w t hset huv huw hvw hu hv hw hzcl
    have hsub_pqr : ({u, v, w} : Set α) ⊆ M.closure {p, q, r} := by
      rw [hcl, ← hset]; intro x hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
    have hsub_abc : ({u, v, w} : Set α) ⊆ M.closure {a, b, c} := fun x hx => by
      have hxE : x ∈ M.E := M.closure_subset_ground _ (hsub_pqr hx)
      have hx4 : x ∈ ({a, b, c, z} : Set α) := by rcases hx with rfl | rfl | rfl; exact hu; exact hv; exact hw
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact mem_closure_of_mem M (Or.inl rfl) hxE
      · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) hxE
      · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) hxE
      · exact hzcl
    have hpqr_sub : ({p, q, r} : Set α) ⊆ M.E := fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption
    have huvw_sub : ({u, v, w} : Set α) ⊆ M.E := hsub_pqr.trans (M.closure_subset_ground _)
    have heq_cl := hcl_eq_of_sub3 {p, q, r} {u, v, w} hpqr_sub hsub_pqr
      (cardN_triple hp hq hr hpq hpr hqr)
      (cardN_triple (huvw_sub (Or.inl rfl)) (huvw_sub (Or.inr (Or.inl rfl))) (huvw_sub (Or.inr (Or.inr rfl))) huv huw hvw)
    have ht_in : t ∈ M.closure {u, v, w} := by
      rw [heq_cl, hcl, ← hset]; exact Or.inr (Or.inr (Or.inr rfl))
    have hcl_sub : M.closure {u, v, w} ⊆ M.closure {a, b, c} :=
      (M.closure_subset_closure hsub_abc).trans (M.closure_closure _).subset
    exact hcl_sub ht_in
  -- Hyperplane 4: `M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃}`
  have hcl123 : M.closure {e₁, e₂, e₃} = {e₁, e₂, e₃, e₁₂₃} := by
    refine hcl_force e₁ e₂ e₃ e₁₂₃ he₁E he₂E he₃E he₁₂₃E h12 h13 h23
      (by simp [h123_1, h123_2, h123_3]) fun z hzE h1 h2 h3 h123 hzcl => ?_
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm hzcl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₂ e₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
          e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
          (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₃ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
          e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
          (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact hnot_in_cl e₁ e₂ e₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h13 h01.symm h23 h02.symm h03.symm
        (hcl_mem_contra e₀ e₂ e₃ e₂₃ e₁ e₂ e₃ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
          e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl)
    · exact h123 rfl
  -- Helper: `{e₀, e₁, e₂, e₃}` cannot be contained in any 3-element closure `M.closure {a, b, c}`!
  have hnot_B_sub : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      ¬ ({e₀, e₁, e₂, e₃} : Set α) ⊆ M.closure {a, b, c} := by
    intro a b c ha hb hc hab hac hbc hsub
    have hrk := rkN_mono M hsub
    rw [rkN_closure, (rkN_indep_iff M hBind.subset_ground).mp hBind] at hrk
    have hB4 : cardN ({e₀, e₁, e₂, e₃} : Set α) = 4 := by rw [← hBeq]; exact hBcard
    have h3 := rkN_le_cardN M (X := {a, b, c}) (fun z hz => by rcases hz with rfl | rfl | rfl <;> assumption)
    rw [cardN_triple ha hb hc hab hac hbc] at h3
    omega
  -- Hyperplane 5: `M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃}`
  have hcl01_23 : M.closure {e₀, e₁, e₂₃} = {e₀, e₁, e₂₃, e₁₂₃} := by
    refine hcl_force e₀ e₁ e₂₃ e₁₂₃ he₀E he₁E he₂₃E he₁₂₃E h01 h23_0.symm h23_1.symm
      (by simp [h123_0, h123_1, h123_23]) fun z hzE h0 h1 h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₁ e₂₃ he₀E he₁E he₂₃E h01 h23_0.symm h23_1.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · exact h1 rfl
    · have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl; exact h3in
    · have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact hzcl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁ e₂₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h2in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact h3in
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁ e₂₃ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₁ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h3in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h2in; exact h3in
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 6: `M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃}`
  have hcl02_13 : M.closure {e₀, e₂, e₁₃} = {e₀, e₂, e₁₃, e₁₂₃} := by
    refine hcl_force e₀ e₂ e₁₃ e₁₂₃ he₀E he₂E he₁₃E he₁₂₃E h02 h13_0.symm h13_2.symm
      (by simp [h123_0, h123_2, h123_13]) fun z hzE h0 h2 h13' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₂ e₁₃ he₀E he₂E he₁₃E h02 h13_0.symm h13_2.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h2 rfl
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₂ e₁₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h13' rfl
    · have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₂ e₁₃ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h3in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h123 rfl
  -- Hyperplane 7: `M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃}`
  have hcl03_12 : M.closure {e₀, e₃, e₁₂} = {e₀, e₃, e₁₂, e₁₂₃} := by
    refine hcl_force e₀ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E he₁₂₃E h03 h12_0.symm h12_3.symm
      (by simp [h123_0, h123_3, h123_12]) fun z hzE h0 h3 h12' h123 hzcl => ?_
    have hBno := hnot_B_sub e₀ e₃ e₁₂ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h3 rfl
    · exact h12' rfl
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₃ e₁₂ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₀ e₃ e₁₂ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h2in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h123 rfl
  -- Hyperplane 8: `M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃}`
  have hcl12_13 : M.closure {e₁, e₂, e₁₃} = {e₁, e₂, e₁₃, e₂₃} := by
    refine hcl_force e₁ e₂ e₁₃ e₂₃ he₁E he₂E he₁₃E he₂₃E h12 h13_1.symm h13_2.symm
      (by simp [h23_1, h23_2, h13_23.symm]) fun z hzE h1 h2 h13' h23' hzcl => ?_
    have hBno := hnot_B_sub e₁ e₂ e₁₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h1 rfl
    · exact h2 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact hzcl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₂ e₁₃ e₁₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
    · exact h13' rfl
    · exact h23' rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₁₃ e₁₂₃ e₁ e₂ e₁₃ e₁₂₃ he₀E he₂E he₁₃E h02 h13_0.symm h13_2.symm hcl02_13
        e₂ e₁₃ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_2.symm h123_2.symm h123_13.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption); exact h3in
  -- Hyperplane 9: `M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃}`
  have hcl13_12 : M.closure {e₁, e₃, e₁₂} = {e₁, e₃, e₁₂, e₂₃} := by
    refine hcl_force e₁ e₃ e₁₂ e₂₃ he₁E he₃E he₁₂E he₂₃E h13 h12_1.symm h12_3.symm
      (by simp [h23_1, h23_3, h12_23.symm]) fun z hzE h1 h3 h12' h23' hzcl => ?_
    have hBno := hnot_B_sub e₁ e₃ e₁₂ he₁E he₃E he₁₂E h13 h12_1.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h1 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h3 rfl
    · exact h12' rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₃ e₁₂ e₁₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h23' rfl
    · have h0in := hcl_mem_contra e₀ e₃ e₁₂ e₁₂₃ e₁ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm hcl03_12
        e₃ e₁₂ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h123_3.symm h123_12.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
  -- Hyperplane 10: `M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃}`
  have hcl23_12 : M.closure {e₂, e₃, e₁₂} = {e₂, e₃, e₁₂, e₁₃} := by
    refine hcl_force e₂ e₃ e₁₂ e₁₃ he₂E he₃E he₁₂E he₁₃E h23 h12_2.symm h12_3.symm
      (by simp [h13_2, h13_3, h12_13.symm]) fun z hzE h2 h3 h12' h13' hzcl => ?_
    have hBno := hnot_B_sub e₂ e₃ e₁₂ he₂E he₃E he₁₂E h23 h12_2.symm h12_3.symm
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · exact h2 rfl
    · exact h3 rfl
    · exact h12' rfl
    · exact h13' rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₃ e₁₂ e₂₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₃ e₁₂ e₁₂₃ e₂ e₃ e₁₂ e₁₂₃ he₀E he₃E he₁₂E h03 h12_0.symm h12_3.symm hcl03_12
        e₃ e₁₂ e₁₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h123_3.symm h123_12.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₃ e₁₂ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (by assumption)
  -- Hyperplane 11: `M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃}`
  have hcl1_12_13 : M.closure {e₁, e₁₂, e₁₃} = {e₁, e₁₂, e₁₃, e₁₂₃} := by
    refine hcl_force e₁ e₁₂ e₁₃ e₁₂₃ he₁E he₁₂E he₁₃E he₁₂₃E h12_1.symm h13_1.symm h12_13
      (by simp [h123_1, h123_12, h123_13]) fun z hzE h1 h12' h13' h123 hzcl => ?_
    have hBno := hnot_B_sub e₁ e₁₂ e₁₃ he₁E he₁₂E he₁₃E h12_1.symm h13_1.symm h12_13
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact h3in
    · exact h1 rfl
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h3in
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact hzcl
    · exact h12' rfl
    · exact h13' rfl
    · have h2in := hcl_mem_contra e₁ e₂ e₁₃ e₂₃ e₁ e₁₂ e₁₃ e₂₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm hcl12_13
        e₁ e₁₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_1.symm h23_1.symm h13_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₁ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h2in
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₁ e₁₂ e₁₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h2in; exact h3in
    · exact h123 rfl
  -- Hyperplane 12: `M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃}`
  have hcl2_12_23 : M.closure {e₂, e₁₂, e₂₃} = {e₂, e₁₂, e₂₃, e₁₂₃} := by
    refine hcl_force e₂ e₁₂ e₂₃ e₁₂₃ he₂E he₁₂E he₂₃E he₁₂₃E h12_2.symm h23_2.symm h12_23
      (by simp [h123_2, h123_12, h123_23]) fun z hzE h2 h12' h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₂ e₁₂ e₂₃ he₂E he₁₂E he₂₃E h12_2.symm h23_2.symm h12_23
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · exact h2 rfl
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₃ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₀ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl
    · exact h12' rfl
    · have h1in := hcl_mem_contra e₁ e₂ e₁₃ e₂₃ e₂ e₁₂ e₂₃ e₁₃ he₁E he₂E he₁₃E h12 h13_1.symm h13_2.symm hcl12_13
        e₂ e₁₃ e₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13_2.symm h23_2.symm h13_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₂ e₁₂ e₂₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₁ e₂ e₁₂ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12 h12_1.symm h12_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h1in
      have h3in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₂ e₁₂ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₂ e₂₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h23_0.symm h23_2.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h3in
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 13: `M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃}`
  have hcl3_13_23 : M.closure {e₃, e₁₃, e₂₃} = {e₃, e₁₃, e₂₃, e₁₂₃} := by
    refine hcl_force e₃ e₁₃ e₂₃ e₁₂₃ he₃E he₁₃E he₂₃E he₁₂₃E h13_3.symm h23_3.symm h13_23
      (by simp [h123_3, h123_13, h123_23]) fun z hzE h3 h13' h23' h123 hzcl => ?_
    have hBno := hnot_B_sub e₃ e₁₃ e₂₃ he₃E he₁₃E he₂₃E h13_3.symm h23_3.symm h13_23
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact hzcl; exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) hzcl
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact hzcl; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · have h0in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₂ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₂ e₃ e₂₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h23 h23_2.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₀ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact hzcl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · exact h3 rfl
    · have h1in := hcl_mem_contra e₁ e₃ e₁₂ e₂₃ e₃ e₁₃ e₂₃ e₁₂ he₁E he₃E he₁₂E h13 h12_1.symm h12_3.symm hcl13_12
        e₃ e₁₂ e₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_3.symm h23_3.symm h12_23
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h0in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₃ e₁₃ e₂₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₁ e₃ e₁₃ e₀ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h13 h13_1.symm h13_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl)) h1in
      have h2in := hcl_mem_contra e₀ e₂ e₃ e₂₃ e₃ e₁₃ e₂₃ e₀ he₀E he₂E he₃E h02 h03 h23 hcl023
        e₀ e₃ e₂₃ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h23_0.symm h23_3.symm
        (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) h0in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact h0in; exact h1in; exact h2in; exact mem_closure_of_mem M (Or.inl rfl) (by assumption)
    · exact h13' rfl
    · exact h23' rfl
    · exact h123 rfl
  -- Hyperplane 14: `M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃}`
  have hcl0_12_13 : M.closure {e₀, e₁₂, e₁₃} = {e₀, e₁₂, e₁₃, e₂₃} := by
    refine hcl_force e₀ e₁₂ e₁₃ e₂₃ he₀E he₁₂E he₁₃E he₂₃E h12_0.symm h13_0.symm h12_13
      (by simp [h23_0, h12_23.symm, h13_23.symm]) fun z hzE h0 h12' h13' h23' hzcl => ?_
    have hBno := hnot_B_sub e₀ e₁₂ e₁₃ he₀E he₁₂E he₁₃E h12_0.symm h13_0.symm h12_13
    rw [hE_eq] at hzE
    rcases hzE with hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact h0 rfl
    · have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact hzcl; exact h2in; exact h3in
    · have h1in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₂ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₂ e₁₂ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h02 h12_0.symm h12_2.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) hzcl
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact hzcl; exact h3in
    · have h1in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₃ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₃ e₁₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h03 h13_0.symm h13_3.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact hzcl
    · exact h12' rfl
    · exact h13' rfl
    · exact h23' rfl
    · have h1in := hcl_mem_contra e₁ e₁₂ e₁₃ e₁₂₃ e₀ e₁₂ e₁₃ e₁₂₃ he₁E he₁₂E he₁₃E h12_1.symm h13_1.symm h12_13 hcl1_12_13
        e₁₂ e₁₃ e₁₂₃ e₁ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h12_13 h123_12.symm h123_13.symm
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hzcl
      have h2in := hcl_mem_contra e₀ e₁ e₂ e₁₂ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₂E h01 h02 h12 hcl012
        e₀ e₁ e₁₂ e₂ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h12_0.symm h12_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) h1in
      have h3in := hcl_mem_contra e₀ e₁ e₃ e₁₃ e₀ e₁₂ e₁₃ e₁ he₀E he₁E he₃E h01 h03 h13 hcl013
        e₀ e₁ e₁₃ e₃ (by ext x; simp only [𝒞                 , 𝒜                    ]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])) h01 h13_0.symm h13_1.symm
        (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) h1in
      exact hBno fun x hx => by rcases hx with rfl | rfl | rfl | rfl; exact mem_closure_of_mem M (Or.inl rfl) (by assumption); exact h1in; exact h2in; exact h3in
  exact ⟨⟨e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃, he₀E, he₁E, he₂E, he₃E, he₁₂E, he₁₃E, he₂₃E, he₁₂₃E,
    h01, h02, h03, h12, h13, h23, h12_0, h12_1, h12_2, h12_3, h13_0, h13_1, h13_2, h13_3,
    h23_0, h23_1, h23_2, h23_3, h12_13, h12_23, h13_23, h123_0, h123_1, h123_2, h123_3,
    h123_12, h123_13, h123_23, hE_eq, hind3, hcl3_card4, hcl_eq_of_sub3,
    hcl012, hcl013, hcl023, hcl123, hcl01_23, hcl02_13, hcl03_12, hcl12_13,
    hcl13_12, hcl23_12, hcl1_12_13, hcl2_12_23, hcl3_13_23, hcl0_12_13⟩⟩

private lemma isoAG32_of_frame {α : Type} (M : Matroid α) [M.Finite]
    (hrk4 : rkN M M.E = 4) (F : AG32Frame M) :
    IsoAG32 M := by
  classical
  rcases F with ⟨e₀, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃, he₀E, he₁E, he₂E, he₃E, he₁₂E, he₁₃E, he₂₃E, he₁₂₃E,
    h01, h02, h03, h12, h13, h23, h12_0, h12_1, h12_2, h12_3, h13_0, h13_1, h13_2, h13_3,
    h23_0, h23_1, h23_2, h23_3, h12_13, h12_23, h13_23, h123_0, h123_1, h123_2, h123_3,
    h123_12, h123_13, h123_23, hE_eq, hind3, hcl3_card4, hcl_eq_of_sub3,
    hcl012, hcl013, hcl023, hcl123, hcl01_23, hcl02_13, hcl03_12, hcl12_13,
    hcl13_12, hcl23_12, hcl1_12_13, hcl2_12_23, hcl3_13_23, hcl0_12_13⟩
  -- Define the explicit bijection `f : α → (Fin 3 → ZMod 2)`!
  let v₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
  let v₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let v₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let v₃ : Fin 3 → ZMod 2 := ![0, 0, 1]
  let v₁₂ : Fin 3 → ZMod 2 := ![1, 1, 0]
  let v₁₃ : Fin 3 → ZMod 2 := ![1, 0, 1]
  let v₂₃ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let v₁₂₃ : Fin 3 → ZMod 2 := ![1, 1, 1]
  let f : α → (Fin 3 → ZMod 2) := fun x =>
    if x = e₀ then v₀
    else if x = e₁ then v₁
    else if x = e₂ then v₂
    else if x = e₃ then v₃
    else if x = e₁₂ then v₁₂
    else if x = e₁₃ then v₁₃
    else if x = e₂₃ then v₂₃
    else v₁₂₃
  have hf0 : f e₀ = v₀ := by simp [f]
  have hf1 : f e₁ = v₁ := by simp [f, h01.symm]
  have hf2 : f e₂ = v₂ := by simp [f, h02.symm, h12.symm]
  have hf3 : f e₃ = v₃ := by simp [f, h03.symm, h13.symm, h23.symm]
  have hf12 : f e₁₂ = v₁₂ := by simp [f, h12_0, h12_1, h12_2, h12_3]
  have hf13 : f e₁₃ = v₁₃ := by simp [f, h13_0, h13_1, h13_2, h13_3, h12_13.symm]
  have hf23 : f e₂₃ = v₂₃ := by simp [f, h23_0, h23_1, h23_2, h23_3, h12_23.symm, h13_23.symm]
  have hf123 : f e₁₂₃ = v₁₂₃ := by simp [f, h123_0, h123_1, h123_2, h123_3, h123_12, h123_13, h123_23]
  -- Inverse map `g : (Fin 3 → ZMod 2) → α`
  let g : (Fin 3 → ZMod 2) → α := fun v =>
    if v = v₀ then e₀
    else if v = v₁ then e₁
    else if v = v₂ then e₂
    else if v = v₃ then e₃
    else if v = v₁₂ then e₁₂
    else if v = v₁₃ then e₁₃
    else if v = v₂₃ then e₂₃
    else e₁₂₃
  have hg_left : ∀ x ∈ M.E, g (f x) = x := by
    intro x hx
    rw [hE_eq] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0]; simp [g, v₀]
    · rw [hf1]; simp [g, v₀, v₁]
    · rw [hf2]; simp [g, v₀, v₁, v₂]
    · rw [hf3]; simp [g, v₀, v₁, v₂, v₃]
    · rw [hf12]; simp [g, v₀, v₁, v₂, v₃, v₁₂]
    · rw [hf13]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃]
    · rw [hf23]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃]
    · rw [hf123]; simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, v₁₂₃]
  have hg_mem : ∀ v : Fin 3 → ZMod 2, g v ∈ M.E := fun v => by
    dsimp only [g]
    split_ifs <;> assumption
  have hg_right : ∀ v : Fin 3 → ZMod 2, f (g v) = v := by
    intro v
    rcases zmod2_vec_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [g, v₀, hf0]
    · simp [g, v₀, v₁, hf1]
    · simp [g, v₀, v₁, v₂, hf2]
    · simp [g, v₀, v₁, v₂, v₃, hf3]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, hf12]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, hf13]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, hf23]
    · simp [g, v₀, v₁, v₂, v₃, v₁₂, v₁₃, v₂₃, v₁₂₃, hf123]
  have hbij : Set.BijOn f M.E Set.univ := by
    refine ⟨fun _ _ => trivial, fun x hx y hy hxy => ?_, fun v _ => ⟨g v, hg_mem v, hg_right v⟩⟩
    rw [← hg_left x hx, ← hg_left y hy, hxy]
  -- Now prove the closure-sum law: for EVERY 4-subset `I ⊆ M.E`, `M.Indep I ↔ ∑ x ∈ f(I), x ≠ 0`!
  -- First prove: for EVERY 3 distinct elements `a, b, c ∈ M.E`, `M.closure {a, b, c} = {a, b, c, g (f a + f b + f c)}`!
  have hcl_sum_eq : ∀ a b c : α, a ∈ M.E → b ∈ M.E → c ∈ M.E → a ≠ b → a ≠ c → b ≠ c →
      g (f a + f b + f c) ∈ M.closure {a, b, c} := by
    -- Every unordered 3-subset of `(ZMod 2)^3` belongs to one of the 14 affine planes whose 4th point matches!
    have h14 : ∀ u v w : Fin 3 → ZMod 2, u ≠ v → u ≠ w → v ≠ w →
        ∃ (p q r s : α), p ∈ M.E ∧ q ∈ M.E ∧ r ∈ M.E ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
          M.closure {p, q, r} = {p, q, r, s} ∧
          ({g u, g v, g w, g (u + v + w)} : Set α) = {p, q, r, s} := by
      -- List the 14 planes as subsets of `(Fin 3 → ZMod 2)`!
      have hall := zmod2_three_in_14_planes
      have himg : ∀ {A B : Finset (Fin 3 → ZMod 2)}, A = B →
          (g '' (A : Set (Fin 3 → ZMod 2))) = (g '' (B : Set (Fin 3 → ZMod 2))) := fun h => by rw [h]
      have hg0 : g ![0, 0, 0] = e₀ := by change g v₀ = e₀; rw [← hf0, hg_left e₀ he₀E]
      have hg1 : g ![1, 0, 0] = e₁ := by change g v₁ = e₁; rw [← hf1, hg_left e₁ he₁E]
      have hg2 : g ![0, 1, 0] = e₂ := by change g v₂ = e₂; rw [← hf2, hg_left e₂ he₂E]
      have hg3 : g ![0, 0, 1] = e₃ := by change g v₃ = e₃; rw [← hf3, hg_left e₃ he₃E]
      have hg12 : g ![1, 1, 0] = e₁₂ := by change g v₁₂ = e₁₂; rw [← hf12, hg_left e₁₂ he₁₂E]
      have hg13 : g ![1, 0, 1] = e₁₃ := by change g v₁₃ = e₁₃; rw [← hf13, hg_left e₁₃ he₁₃E]
      have hg23 : g ![0, 1, 1] = e₂₃ := by change g v₂₃ = e₂₃; rw [← hf23, hg_left e₂₃ he₂₃E]
      have hg123 : g ![1, 1, 1] = e₁₂₃ := by change g v₁₂₃ = e₁₂₃; rw [← hf123, hg_left e₁₂₃ he₁₂₃E]
      intro u v w huv huw hvw
      have hset_eq : ∀ (x₁ x₂ x₃ x₄ : Fin 3 → ZMod 2),
          ({u, v, w, u + v + w} : Finset (Fin 3 → ZMod 2)) = {x₁, x₂, x₃, x₄} →
          ({g u, g v, g w, g (u + v + w)} : Set α) = {g x₁, g x₂, g x₃, g x₄} := fun x₁ x₂ x₃ x₄ h => by
        have := himg h
        simpa [𝓬                , 𝓫                   , Set.image_insert_eq, Set.image_singleton] using this
      rcases hall u v w huv huw hvw with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨e₀, e₁, e₂, e₁₂, he₀E, he₁E, he₂E, h01, h02, h12, hcl012, by simpa [hg0, hg1, hg2, hg12] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁, e₃, e₁₃, he₀E, he₁E, he₃E, h01, h03, h13, hcl013, by simpa [hg0, hg1, hg3, hg13] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₂, e₃, e₂₃, he₀E, he₂E, he₃E, h02, h03, h23, hcl023, by simpa [hg0, hg2, hg3, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₂, e₃, e₁₂₃, he₁E, he₂E, he₃E, h12, h13, h23, hcl123, by simpa [hg1, hg2, hg3, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁, e₂₃, e₁₂₃, he₀E, he₁E, he₂₃E, h01, h23_0.symm, h23_1.symm, hcl01_23, by simpa [hg0, hg1, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₂, e₁₃, e₁₂₃, he₀E, he₂E, he₁₃E, h02, h13_0.symm, h13_2.symm, hcl02_13, by simpa [hg0, hg2, hg13, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₃, e₁₂, e₁₂₃, he₀E, he₃E, he₁₂E, h03, h12_0.symm, h12_3.symm, hcl03_12, by simpa [hg0, hg3, hg12, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₂, e₁₃, e₂₃, he₁E, he₂E, he₁₃E, h12, h13_1.symm, h13_2.symm, hcl12_13, by simpa [hg1, hg2, hg13, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₃, e₁₂, e₂₃, he₁E, he₃E, he₁₂E, h13, h12_1.symm, h12_3.symm, hcl13_12, by simpa [hg1, hg3, hg12, hg23] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₂, e₃, e₁₂, e₁₃, he₂E, he₃E, he₁₂E, h23, h12_2.symm, h12_3.symm, hcl23_12, by simpa [hg2, hg3, hg12, hg13] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₁, e₁₂, e₁₃, e₁₂₃, he₁E, he₁₂E, he₁₃E, h12_1.symm, h13_1.symm, h12_13, hcl1_12_13, by simpa [hg1, hg12, hg13, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₂, e₁₂, e₂₃, e₁₂₃, he₂E, he₁₂E, he₂₃E, h12_2.symm, h23_2.symm, h12_23, hcl2_12_23, by simpa [hg2, hg12, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₃, e₁₃, e₂₃, e₁₂₃, he₃E, he₁₃E, he₂₃E, h13_3.symm, h23_3.symm, h13_23, hcl3_13_23, by simpa [hg3, hg13, hg23, hg123] using hset_eq _ _ _ _ h⟩
      · exact ⟨e₀, e₁₂, e₁₃, e₂₃, he₀E, he₁₂E, he₁₃E, h12_0.symm, h13_0.symm, h12_13, hcl0_12_13, by simpa [hg0, hg12, hg13, hg23] using hset_eq _ _ _ _ h⟩
    intro a b c ha hb hc hab hac hbc
    have hfab : f a ≠ f b := fun h => hab (hbij.injOn ha hb h)
    have hfac : f a ≠ f c := fun h => hac (hbij.injOn ha hc h)
    have hfbc : f b ≠ f c := fun h => hbc (hbij.injOn hb hc h)
    obtain ⟨p, q, r, s, hp, hq, hr, hpq, hpr, hqr, hcl, hset⟩ := h14 (f a) (f b) (f c) hfab hfac hfbc
    rw [hg_left a ha, hg_left b hb, hg_left c hc] at hset
    have hsub3 : ({a, b, c} : Set α) ⊆ M.closure {p, q, r} := by
      rw [hcl, ← hset]; intro x hx; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
    have heq_cl := hcl_eq_of_sub3 {p, q, r} {a, b, c}
      (fun x hx => by rcases hx with rfl | rfl | rfl <;> assumption) hsub3
      (cardN_triple hp hq hr hpq hpr hqr) (cardN_triple ha hb hc hab hac hbc)
    rw [heq_cl, hcl, ← hset]
    exact Or.inr (Or.inr (Or.inr rfl))
  -- Assemble `IsoAG32 M`!
  refine ⟨f, hbij, ?_⟩
  intro I hI
  have hIfin : I.Finite := M.ground_finite.subset hI
  let Ifin : Finset α := hIfin.toFinset
  let S : Finset (Fin 3 → ZMod 2) := Ifin.image f
  have hI_eq_fin : (Ifin : Set α) = I := hIfin.coe_toFinset
  have hScard : S.card = cardN I := by
    have hinj : Set.InjOn f (Ifin : Set α) := hbij.injOn.mono (by rw [hI_eq_fin]; exact hI)
    rw [𝓰                          hinj]
    have h1 : (Ifin.card : ℕ∞) = (cardN I : ℕ∞) := by
      rw [coe_cardN hI, ← hI_eq_fin, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h1
  -- Bridge `AffineIndependent (ZMod 2) (fun x : I => f x)` to `AffineIndependent (ZMod 2) (fun x : S => x.1)`!
  have haff_equiv : AffineIndependent (ZMod 2) (fun x : I => f x) ↔
      AffineIndependent (ZMod 2) (fun x : S => (x : Fin 3 → ZMod 2)) := by
    let e : I ≃ S :=
      { toFun := fun x => ⟨f x.1, 𝒵.mpr                ⟨x.1, hIfin.mem_toFinset.mpr x.2, rfl⟩⟩
        invFun := fun y => ⟨g y.1, by
          obtain ⟨x, hx, hfx⟩ := 𝒵.mp                y.2
          have hxI : x ∈ I := hIfin.mem_toFinset.mp hx
          rw [← hfx, hg_left x (hI hxI)]; exact hxI⟩
        left_inv := fun x => Subtype.ext (hg_left x.1 (hI x.2))
        right_inv := fun y => Subtype.ext (hg_right y.1) }
    have hcomp : (fun x : I => f x) = (fun x : S => (x : Fin 3 → ZMod 2)) ∘ e := rfl
    rw [hcomp]
    exact affineIndependent_equiv e
  rw [haff_equiv, affineIndependent_zmod2_iff, hScard]
  by_cases hle3 : cardN I ≤ 3
  · exact ⟨fun _ => Or.inl hle3, fun _ => hind3 I hI hle3⟩
  · by_cases h4eq : cardN I = 4
    · -- Extract the 4 distinct elements `a, b, c, d` of `I`!
      obtain ⟨a, b, haI, hbI, hab⟩ := exists_two_mem_sdiff hI (by omega : 2 ≤ cardN I)
      have hrem2 : cardN (I \ {a, b}) = 2 := by
        have hsub : ({a, b} : Set α) ⊆ I := fun z hz => by rcases hz with rfl | rfl; exact haI; exact hbI
        have h1 := cardN_sdiff_add hsub hI
        rw [cardN_pair (hI haI) (hI hbI) hab, h4eq] at h1; omega
      obtain ⟨c, d, ⟨hcI, hcnot⟩, ⟨hdI, hdnot⟩, hcd⟩ :=
        exists_two_mem_sdiff (X := I \ {a, b}) (𝒦.trans               hI) (by omega)
      have hac : a ≠ c := fun h => hcnot (Or.inl h.symm)
      have hbc : b ≠ c := fun h => hcnot (Or.inr h.symm)
      have had : a ≠ d := fun h => hdnot (Or.inl h.symm)
      have hbd : b ≠ d := fun h => hdnot (Or.inr h.symm)
      have hIeq4 : I = {a, b, c, d} := by
        have hsub : ({a, b, c, d} : Set α) ⊆ I := fun z hz => by rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : cardN ({a, b, c, d} : Set α) = 4 := by
          rw [cardN_insert_of_notMem (hI haI) (by simp [hab, hac, had])
            (𝒢                 (hI hbI) (𝒢                 (hI hcI) (𝒥.mpr                        (hI hdI)))),
            cardN_triple (hI hbI) (hI hcI) (hI hdI) hbc hbd hcd]
        by_contra hne
        have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩) hI
        omega
      have hSeq4 : S = {f a, f b, f c, f d} := by
        ext v
        simp only [S, 𝒵               , 𝓏                , 𝓌                   ]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxI : x ∈ I := hIfin.mem_toFinset.mp hx
          rw [hIeq4] at hxI
          rcases hxI with rfl | rfl | rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨a, hIfin.mem_toFinset.mpr haI, rfl⟩
          · exact ⟨b, hIfin.mem_toFinset.mpr hbI, rfl⟩
          · exact ⟨c, hIfin.mem_toFinset.mpr hcI, rfl⟩
          · exact ⟨d, hIfin.mem_toFinset.mpr hdI, rfl⟩
      have hfab : f a ≠ f b := fun h => hab (hbij.injOn (hI haI) (hI hbI) h)
      have hfac : f a ≠ f c := fun h => hac (hbij.injOn (hI haI) (hI hcI) h)
      have hfad : f a ≠ f d := fun h => had (hbij.injOn (hI haI) (hI hdI) h)
      have hfbc : f b ≠ f c := fun h => hbc (hbij.injOn (hI hbI) (hI hcI) h)
      have hfbd : f b ≠ f d := fun h => hbd (hbij.injOn (hI hbI) (hI hdI) h)
      have hfcd : f c ≠ f d := fun h => hcd (hbij.injOn (hI hcI) (hI hdI) h)
      have hSsum : ∑ x ∈ S, x = f a + f b + f c + f d := by
        rw [hSeq4, 𝒽                 (by simp [hfab, hfac, hfad]),
          𝒽                 (by simp [hfbc, hfbd]),
          𝒽                 (by simp [hfcd]), 𝓠                   ]
        abel
      have hchar2 : ∀ v : Fin 3 → ZMod 2, v + v = 0 := fun v => by
        ext i; simp only [Pi.add_apply, Pi.zero_apply]
        have h01 : v i = 0 ∨ v i = 1 := by generalize v i = c; fin_cases c; exact Or.inl rfl; exact Or.inr rfl
        rcases h01 with h | h <;> rw [h] <;> rfl
      have hcancel : ∀ u v : Fin 3 → ZMod 2, u + v = 0 → u = v := fun u v h => by
        calc u = u + (u + v) := by rw [h, add_zero]
          _ = (u + u) + v := (add_assoc _ _ _).symm
          _ = v := by rw [hchar2 u, zero_add]
      have hsum_zero_iff : f a + f b + f c + f d = 0 ↔ d = g (f a + f b + f c) := by
        constructor
        · intro h0
          have hfd : f d = f a + f b + f c := (hcancel (f a + f b + f c) (f d) h0).symm
          rw [← hfd, hg_left d (hI hdI)]
        · intro hd_eq
          rw [hd_eq, hg_right, hchar2]
      have hcl_abc : M.closure {a, b, c} = {a, b, c, g (f a + f b + f c)} := by
        have hmem := hcl_sum_eq a b c (hI haI) (hI hbI) (hI hcI) hab hac hbc
        have hgnot : g (f a + f b + f c) ∉ ({a, b, c} : Set α) := by
          rintro (h | h | h)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hbc0 : f b + f c = 0 := by
              calc f b + f c = (f a + f a) + (f b + f c) := by rw [hchar2, zero_add]
                _ = f a + (f a + f b + f c) := by abel
                _ = f a + f a := by rw [h1]
                _ = 0 := hchar2 (f a)
            exact hfbc (hcancel (f b) (f c) hbc0)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hac0 : f a + f c = 0 := by
              calc f a + f c = (f b + f b) + (f a + f c) := by rw [hchar2, zero_add]
                _ = f b + (f a + f b + f c) := by abel
                _ = f b + f b := by rw [h1]
                _ = 0 := hchar2 (f b)
            exact hfac (hcancel (f a) (f c) hac0)
          · have h1 := congrArg f h; rw [hg_right] at h1
            have hab0 : f a + f b = 0 := by
              calc f a + f b = (f c + f c) + (f a + f b) := by rw [hchar2, zero_add]
                _ = f c + (f a + f b + f c) := by abel
                _ = f c + f c := by rw [h1]
                _ = 0 := hchar2 (f c)
            exact hfab (hcancel (f a) (f b) hab0)
        have h4sub : ({a, b, c, g (f a + f b + f c)} : Set α) ⊆ M.closure {a, b, c} := fun z hz => by
          rcases hz with rfl | rfl | rfl | rfl
          · exact mem_closure_of_mem M (Or.inl rfl) (hI haI)
          · exact mem_closure_of_mem M (Or.inr (Or.inl rfl)) (hI hbI)
          · exact mem_closure_of_mem M (Or.inr (Or.inr rfl)) (hI hcI)
          · exact hmem
        have h4c : cardN ({a, b, c, g (f a + f b + f c)} : Set α) = 4 := by
          have heq : ({a, b, c, g (f a + f b + f c)} : Set α) = insert (g (f a + f b + f c)) {a, b, c} := by
            ext z; simp only [𝒞                 , 𝒜                    ]
            constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])
          rw [heq, cardN_insert_of_notMem (hg_mem _) hgnot
            (fun z hz => by rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI),
            cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc]
        have hcl4 := hcl3_card4 {a, b, c}
          (fun z hz => by rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI)
          (cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc)
        by_contra hne
        have := cardN_lt_of_ssubset (ssubset_iff_subset_ne.mpr ⟨h4sub, Ne.symm hne⟩) (M.closure_subset_ground _)
        omega
      have hind_iff_notcl : M.Indep I ↔ d ∉ M.closure {a, b, c} := by
        have hIins : I = insert d {a, b, c} := by
          rw [hIeq4]; ext z; simp only [𝒞                 , 𝒜                    ]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [or_true, true_or])
        have habc_sub : ({a, b, c} : Set α) ⊆ M.E := fun z hz => by
          rcases hz with rfl | rfl | rfl; exact hI haI; exact hI hbI; exact hI hcI
        have habc_rk : rkN M ({a, b, c} : Set α) = 3 := by
          rw [(rkN_indep_iff M habc_sub).mp (hind3 _ habc_sub (by rw [cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc])),
            cardN_triple (hI haI) (hI hbI) (hI hcI) hab hac hbc]
        rw [rkN_indep_iff M hI, h4eq, hIins]
        constructor
        · intro hrk hdcl
          have := (mem_closure_iff_rkN_insert M (hI hdI)).mp hdcl
          omega
        · intro hdnot
          rw [rkN_insert_of_notMem_closure M (hI hdI) hdnot, habc_rk]
      rw [hind_iff_notcl, hcl_abc, hSsum]
      simp only [h4eq, show ¬ (4 ≤ 3) by omega, false_or, true_and, ne_eq, hsum_zero_iff]
      simp [had.symm, hbd.symm, hcd.symm]
    · -- `cardN I ≥ 5`: neither side holds (`rkN M M.E = 4` so `I` is dependent, and `cardN I > 4`)!
      have hge5 : 5 ≤ cardN I := by omega
      constructor
      · intro hind
        have h1 := (rkN_indep_iff M hI).mp hind
        have h2 := rkN_le_rankN M I
        omega
      · rintro (h | ⟨h, _⟩) <;> omega

private lemma isoAG32_of_eight_no_three_circuits {α : Type} (M : Matroid α) [M.Finite]
    (h8 : cardN M.E = 8) (hrk4 : rkN M M.E = 4)
    (h3c : ThreeConnected M) (h3cd : ThreeConnected M✶)
    (hc4 : circumference M = 4) (hcd4 : circumference M✶ = 4)
    (hno3 : ∀ T : Set α, M.IsCircuit T → cardN T ≠ 3)
    (hno3d : ∀ T : Set α, M✶.IsCircuit T → cardN T ≠ 3) :
    IsoAG32 M := by
  obtain ⟨F⟩ := exists_ag32_frame M h8 hrk4 h3c h3cd hc4 hcd4 hno3 hno3d
  exact isoAG32_of_frame M hrk4 F

end MatroidCircEq

namespace MatroidCircEq
open Set OMA.S_opg_equality_in_a_matroidal_circumference_bound

private lemma dual_three {α : Type} (M : Matroid α) [M.Finite]
    (hm : ThreeConnected M) : ThreeConnected M✶ := by
  have aux : ∀ k, HasSeparation M✶ k → HasSeparation M k := by
    intro k h
    obtain ⟨X,sx,lo,hi,lt⟩ := h
    rw [Matroid.dual_ground] at sx hi
    refine ⟨X,sx,lo,hi,?_⟩
    have s : M.E \ X ⊆ M.E := sdiff_subset
    rw [Matroid.dual_ground,← coe_rkN,← coe_rkN,← coe_rkN_ground] at lt
    have l : rkN M✶ X + rkN M✶ (M.E \ X) < rkN M✶ M.E + k := by exact_mod_cast lt
    have dx := rkN_dual M sx
    have dy := rkN_dual M s
    rw [Set.sdiff_sdiff_cancel_left sx] at dy
    have dt := rkN_total_dual M
    have ds := cardN_sdiff_add sx (Set.Subset.rfl : M.E ⊆ M.E)
    rw [← coe_rkN,← coe_rkN,← coe_rkN_ground]
    exact_mod_cast (show rkN M X + rkN M (M.E \ X) < rkN M M.E + k by omega)
  exact ⟨fun h => hm.1 (aux 1 h),fun h => hm.2 (aux 2 h)⟩

private lemma ordered_case {α : Type} (M : Matroid α) [M.Finite]
    (hf : 4 ≤ M.E.ncard) (hm : ThreeConnected M)
    {c k : ℕ} (hc : circumference M = c) (hk : circumference M✶ = k)
    (le : c ≤ k) (eq : 2*M.E.ncard = c*k) :
    c = 4 ∧ k = 4 ∧ M.E.ncard = 8 := by
  have cp : 0 < c := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at eq; omega
  obtain ⟨C,cc,cs⟩ := exists_circuit_of_circ M hc cp
  change C.ncard = c at cs
  have ge : 3 ≤ C.ncard := three_le_cardN_circuit M hf hm cc
  have sz : k-2+2 = k := by omega
  have g : CubeBound.Exact M C (k-2) := by
    refine ⟨⟨cc,fun _ t => ?_⟩,hm,hf,fun _ t => three_le_cardN_circuit M hf hm t,
      fun _ t => ?_,?_,by omega⟩
    · rw [cs]; exact cardN_circuit_le_circ M hc t
    · rw [sz]; exact cardN_circuit_le_circ M✶ hk t
    have := ncard_sdiff_add_ncard_of_subset cc.subset_ground M.ground_finite
    rw [cs,Nat.mul_sub,← eq]
    omega
  obtain ⟨q,r,t⟩ := g.sizes
  omega

private lemma circ_cast {α : Type} (M : Matroid α) [M.Finite] :
    ∃ c : ℕ, circumference M = c := by
  have le : circumference M ≤ M.E.encard :=
    iSup₂_le fun _ h => Set.encard_le_encard h.subset_ground
  exact ⟨_,(ENat.natCast_toNat (le.trans_lt M.ground_finite.encard_lt_top).ne).symm⟩

end MatroidCircEq

open MatroidCircEq OMA.S_opg_equality_in_a_matroidal_circumference_bound in
theorem OMA.solution : type_of% @OMA.S_opg_equality_in_a_matroidal_circumference_bound.main := by
  intro α M hfin h4 h3c heq
  have : M.Finite := hfin
  have h3cd := dual_three M h3c
  obtain ⟨c,hc⟩ := circ_cast M
  obtain ⟨k,hk⟩ := circ_cast M✶
  rw [← M.ground_finite.cast_ncard_eq,hc,hk] at heq
  rw [← M.ground_finite.cast_ncard_eq] at h4
  have hf : 4 ≤ M.E.ncard := by exact_mod_cast h4
  have eq : 2*M.E.ncard = c*k := by exact_mod_cast heq
  have sizes : c = 4 ∧ k = 4 ∧ M.E.ncard = 8 := by
    rcases le_total c k with le|le
    · exact ordered_case M hf h3c hc hk le eq
    obtain ⟨a,b,e⟩ := ordered_case M✶ hf h3cd hk (by rw [Matroid.dual_dual]; exact hc) le
      (by rw [Matroid.dual_ground,mul_comm k c]; exact eq)
    exact ⟨b,a,e⟩
  obtain ⟨rfl,rfl,h8⟩ := sizes
  have hc4 : circumference M = 4 := by simpa using hc
  have hk4 : circumference M✶ = 4 := by simpa using hk
  obtain ⟨r,s⟩ := rank_eq_four_of_eight M h8 h3c h3cd hc4 hk4
  have nt := no_three_circuit_of_eight M h8 r h3c h3cd hc4 hk4
  have nt' := no_three_circuit_of_eight M✶ h8 s h3cd (by simpa using h3c) hk4 (by simpa using hc4)
  exact isoAG32_of_eight_no_three_circuits M h8 r h3c h3cd hc4 hk4 nt nt'
