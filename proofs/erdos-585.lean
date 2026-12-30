import OMAStatements.S_erdos_585
import Mathlib

/-!
下界部分改编自 lefttosolve2/open-math-agents（Apache-2.0）。
R2 的分层构造与归约由 @dogaozden 给出。
H1 的图论证明来自 @Air-crypto，见 https://github.com/lefttosolve2/open-math-agents/pull/175391
H2 的计数证明来自 @dogaozden，见 https://github.com/lefttosolve2/open-math-agents/pull/214770
此处将两个步骤的命题展开为局部引理，并直接在原问题的定义上合成下界。
-/

section LowerProof
open OMA.S_erdos_585 Filter Asymptotics

namespace Erd585

/-!
The exact bucket certificate from the merged R2. For any left set A and any
right set B whose elements have at least four neighbors in A, the bucket
bounds imply 8 |B| ≤ 7 |A|. An equal-support edge-disjoint pair of cycles
would supply a nonempty balanced A,B.

The R2 construction and its counting outline are by @dogaozden. The
layered bipartite approach is from Pyber, Rödl and Szemerédi,
"Dense graphs without 3-regular subgraphs", JCTB 63 (1995), 41–54.
-/


open Finset SimpleGraph
open scoped Sym2

namespace BucketCertificate

private def bucketGraph {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) : SimpleGraph (Fin n) where
  Adj x y := ∃ a i, (x = u a ∧ y = v (f a i)) ∨ (y = u a ∧ x = v (f a i))
  symm := ⟨by
    intro x y h
    obtain ⟨a,i,h⟩ := h
    exact ⟨a,i,h.symm⟩⟩
  loopless := ⟨fun x ⟨a,i,h⟩ => hu a (f a i) (h.elim (fun h => h.1.symm.trans h.2)
    (fun h => h.1.symm.trans h.2))⟩

private theorem bucket_adj {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i) {a b} :
    (bucketGraph u v hu f).Adj (u a) (v b) ↔ f a (l b) = b := by
  constructor
  · rintro ⟨a', i, h | h⟩
    · obtain rfl := u.injective h.1
      have hb := v.injective h.2
      rw [hb, hl]
    · exact False.elim (hu _ _ h.1.symm)
  · intro h
    exact ⟨a, l b, Or.inl ⟨rfl, congrArg v h.symm⟩⟩

private theorem edge_count {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i) :
    (bucketGraph u v hu f).edgeSet.ncard = N*t := by
  classical
  let G := bucketGraph u v hu f
  have h (a : Fin N) (i : Fin t) : s(u a,v (f a i)) ∈ G.edgeSet :=
    (SimpleGraph.mem_edgeSet (G := G)).mpr ⟨a,i,Or.inl ⟨rfl,rfl⟩⟩
  let e : Fin N × Fin t → G.edgeSet := fun (a,i) => ⟨_, h a i⟩
  have hin : Function.Injective e := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h'
    have h'' := congrArg Subtype.val h'
    change s(u a,v (f a i)) = s(u b,v (f b j)) at h''
    rw [Sym2.eq_iff] at h''
    rcases h'' with ⟨ha,hij⟩ | ⟨hbad,_⟩
    · obtain rfl := u.injective ha
      have hf := congrArg l (v.injective hij)
      simp only [hl] at hf
      rw [hf]
    · exact False.elim (hu _ _ hbad)
  have hsur : Function.Surjective e := by
    rintro ⟨e',he'⟩
    induction e' using Sym2.ind with
    | _ x y =>
      obtain ⟨a,i,ha | ha⟩ := (SimpleGraph.mem_edgeSet (G := G)).mp he'
      · exact ⟨(a,i), Subtype.ext (by simp [e,ha.1,ha.2])⟩
      · exact ⟨(a,i), Subtype.ext (by simp [e,ha.1,ha.2,Sym2.eq_swap])⟩
  change Nat.card G.edgeSet = _
  rw [← Nat.card_congr (Equiv.ofBijective e ⟨hin,hsur⟩)]
  simp

/-- Right vertices with at least four neighbors use at most seven eighths of the left count. -/
theorem layered_capacity {N M t : ℕ} (f : Fin N → Fin t → Fin M)
    (l : Fin M → Fin t) {A : Finset (Fin N)} {B : Finset (Fin M)}
    (hdegree : ∀ b ∈ B, 4 ≤ (A.filter fun a => f a (l b) = b).card)
    (hbound : ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (l b).val < j ∧
        4 ≤ (A.filter fun a => f a (l b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (l b).val)).card ≤ A.card) :
    8 * B.card ≤ 7 * A.card := by
  classical
  obtain ⟨j,hlo,hhi⟩ := hbound
  let L := B.filter (fun b => (l b).val < j)
  let C := B.filter (fun b => (l b).val = j)
  let H := B.filter (fun b => j < (l b).val)
  have hL : 2*L.card ≤ A.card := (Nat.mul_le_mul_left 2 (card_le_card (by
    intro b hb
    obtain ⟨hb,hj⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_univ _,hj,hdegree b hb⟩))).trans hlo
  have hH : 8*H.card ≤ A.card := (Nat.mul_le_mul_left 8 (card_le_card (by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩))).trans hhi
  let I := C.biUnion (fun b => A.filter fun a => f a (l b) = b)
  have hI : I ⊆ A := by
    intro a ha
    obtain ⟨b,hb,ha⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp ha).1
  have hdisj : (C : Set (Fin M)).PairwiseDisjoint (fun b => A.filter fun a => f a (l b) = b) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have hl : l b = l c := Fin.ext ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp ha').2
    rw [hl] at h1
    exact hbc (h1.symm.trans h2)
  have hC : 4*C.card ≤ A.card := by
    calc
      4*C.card = ∑ b ∈ C, 4 := by simp [mul_comm]
      _ ≤ ∑ b ∈ C, (A.filter fun a => f a (l b) = b).card :=
        sum_le_sum (fun b hb => hdegree b (mem_filter.mp hb).1)
      _ = I.card := (card_biUnion hdisj).symm
      _ ≤ A.card := card_le_card hI
  have hsplit : L.card + C.card + H.card = B.card := by
    have h : Disjoint L C := Finset.disjoint_left.mpr (fun b hb hc => by
      have h1 := (mem_filter.mp hb).2
      have h2 := (mem_filter.mp hc).2
      omega)
    have hh : Disjoint (L ∪ C) H := Finset.disjoint_left.mpr (fun b hb hh => by
      have h2 := (mem_filter.mp hh).2
      rcases mem_union.mp hb with h3 | h3
      · have := (mem_filter.mp h3).2
        omega
      · have := (mem_filter.mp h3).2
        omega)
    have hcover : (L ∪ C) ∪ H = B := by
      ext b
      simp only [L,C,H,mem_union,mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hb
        rcases lt_trichotomy (l b).val j with h | h | h
        · exact Or.inl (Or.inl ⟨hb,h⟩)
        · exact Or.inl (Or.inr ⟨hb,h⟩)
        · exact Or.inr ⟨hb,h⟩
    rw [←hcover, card_union_of_disjoint hh,card_union_of_disjoint h]
  omega

private theorem no_twins {n N M t : ℕ} (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n)
    (hu : ∀ a b, u a ≠ v b) (f : Fin N → Fin t → Fin M) (l : Fin M → Fin t)
    (hl : ∀ a i, l (f a i) = i)
    (hbound : ∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (l b).val < j ∧
        4 ≤ (A.filter fun a => f a (l b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (l b).val)).card ≤ A.card)
    {x y : Fin n} (p : (bucketGraph u v hu f).Walk x x) (q : (bucketGraph u v hu f).Walk y y)
    (hp : p.IsCycle) (hq : q.IsCycle)
    (heq : p.support.toFinset = q.support.toFinset) (hd : p.edges.Disjoint q.edges) : False := by
  classical
  let G := bucketGraph u v hu f
  let A : Finset (Fin N) := univ.filter fun a => u a ∈ p.support
  let B : Finset (Fin M) := univ.filter fun b => v b ∈ p.support
  have hA (a : Fin N) : a ∈ A ↔ u a ∈ p.support := by simp [A]
  have hB (b : Fin M) : b ∈ B ↔ v b ∈ p.support := by simp [B]
  have same (z : Fin n) : z ∈ p.support ↔ z ∈ q.support := by
    simpa using Finset.ext_iff.mp heq z
  have hn : A.Nonempty := by
    obtain ⟨a, i, h | h⟩ := p.toSubgraph.adj_sub (p.toSubgraph_adj_snd hp.not_nil)
    · exact ⟨a, (hA a).2 (h.1 ▸ (by simp : x ∈ p.support))⟩
    · exact ⟨a, (hA a).2 (h.1 ▸ p.getVert_mem_support 1)⟩
  let K := p.toSubgraph.spanningCoe
  let L := A.map u
  let R := B.map v
  have bi : K.IsBipartiteWith (L : Set (Fin n)) (R : Set (Fin n)) := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hqz
      obtain ⟨a,ha,hza⟩ := mem_map.mp hz
      obtain ⟨b,hb,hzb⟩ := mem_map.mp hqz
      exact hu a b (hza.trans hzb.symm)
    · intro z w h
      change p.toSubgraph.Adj z w at h
      have hz := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h)
      have hw := p.mem_verts_toSubgraph.mp
        (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm h))
      obtain ⟨a,i,hx | hx⟩ := p.toSubgraph.adj_sub h
      · exact Or.inl ⟨mem_map.mpr ⟨a,(hA a).2 (hx.1 ▸ hz),hx.1.symm⟩,
          mem_map.mpr ⟨f a i, (hB _).2 (hx.2 ▸ hw),hx.2.symm⟩⟩
      · exact Or.inr ⟨mem_map.mpr ⟨f a i, (hB _).2 (hx.2 ▸ hz),hx.2.symm⟩,
          mem_map.mpr ⟨a,(hA a).2 (hx.1 ▸ hw),hx.1.symm⟩⟩
  have hdeg (z : Fin n) (hz : z ∈ p.support) : K.degree z = 2 := by
    rw [SimpleGraph.degree, neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    exact hp.ncard_neighborSet_toSubgraph_eq_two hz
  have hL : ∑ z ∈ L, K.degree z = 2*L.card := by
    rw [show (∑ z ∈ L, K.degree z) = ∑ _z ∈ L, 2 from sum_congr rfl (fun z hz => by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact hdeg _ ((hA a).mp ha))]
    simp [mul_comm]
  have hR : ∑ z ∈ R, K.degree z = 2*R.card := by
    rw [show (∑ z ∈ R, K.degree z) = ∑ _z ∈ R, 2 from sum_congr rfl (fun z hz => by
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
      exact hdeg _ ((hB b).mp hb))]
    simp [mul_comm]
  have bal : B.card = A.card := by
    have hb := isBipartiteWith_sum_degrees_eq bi
    rw [hL, hR, show L.card = A.card from card_map _, show R.card = B.card from card_map _] at hb
    omega
  have four (b : Fin M) (hb : b ∈ B) : 4 ≤ (A.filter fun a => f a (l b) = b).card := by
    let X := p.toSubgraph.neighborSet (v b)
    let Y := q.toSubgraph.neighborSet (v b)
    have hx : X.ncard = 2 := hp.ncard_neighborSet_toSubgraph_eq_two ((hB b).1 hb)
    have hy : Y.ncard = 2 := hq.ncard_neighborSet_toSubgraph_eq_two ((same _).1 ((hB b).1 hb))
    have hxy : Disjoint X Y := by
      apply Set.disjoint_left.mpr
      intro z hx hy
      exact hd (p.adj_toSubgraph_iff_mem_edges.mp hx) (q.adj_toSubgraph_iff_mem_edges.mp hy)
    let Z := A.filter fun a => f a (l b) = b
    have hleft (z : Fin n) (hz : z ∈ p.support) (hadj : G.Adj (v b) z) :
        z ∈ (u : Fin N → Fin n) '' (Z : Set (Fin N)) := by
      obtain ⟨a,i,h | h⟩ := hadj
      · exact False.elim (hu _ b h.1.symm)
      · refine ⟨a, mem_filter.mpr ⟨(hA _).2 (h.1 ▸ hz), ?_⟩, h.1.symm⟩
        apply (bucket_adj u v hu f l hl).mp
        exact ⟨a,i,Or.inl ⟨rfl,h.2⟩⟩
    have hsub : X ∪ Y ⊆ (u : Fin N → Fin n) '' (Z : Set (Fin N)) := by
      intro z hz
      rcases hz with hz | hz
      · exact hleft z (p.mem_verts_toSubgraph.mp
          (p.toSubgraph.edge_vert (p.toSubgraph.adj_symm hz))) (p.toSubgraph.adj_sub hz)
      · exact hleft z ((same _).2 (q.mem_verts_toSubgraph.mp
          (q.toSubgraph.edge_vert (q.toSubgraph.adj_symm hz)))) (q.toSubgraph.adj_sub hz)
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hxy, hx, hy, Set.ncard_image_of_injective _ u.injective] at hh
    rw [Set.ncard_coe_finset] at hh
    exact hh
  have hc := layered_capacity f l four (hbound A hn)
  have hpos := card_pos.mpr hn
  omega

end BucketCertificate

private theorem bucket_bound :
  ∀ (n N M t : ℕ) (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n),
  (∀ a b, u a ≠ v b) → ∀ (f : Fin N → Fin t → Fin M) (ℓ : Fin M → Fin t),
  (∀ a i, ℓ (f a i) = i) →
  (∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
    2 * (Finset.univ.filter (fun b : Fin M => (ℓ b).val < j ∧
      4 ≤ (A.filter fun a => f a (ℓ b) = b).card)).card ≤ A.card ∧
    8 * (Finset.univ.filter (fun b : Fin M => j < (ℓ b).val)).card ≤ A.card) →
  N * t ≤ maxEdges n := by
  classical
  intro n N M t u v hu f l hl hbound
  let G := BucketCertificate.bucketGraph u v hu f
  have hG : ¬ OMA.S_erdos_585.HasTwinCycles G := by
    rintro ⟨x,y,p,q,hp,hq,heq,hd⟩
    exact BucketCertificate.no_twins u v hu f l hl hbound p q hp hq heq hd
  unfold OMA.S_erdos_585.maxEdges
  apply le_csSup
  · refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro m ⟨K,rfl,_⟩
    have h := Set.ncard_le_ncard (Set.subset_univ K.edgeSet)
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using h
  · exact ⟨G, BucketCertificate.edge_count u v hu f l hl, hG⟩

open scoped BigOperators

namespace LTS585

open Classical in
lemma weighted_moment {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z^q * (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ Real.exp (z * ∑ i ∈ S, w i) := by
  have hS : S.powersetCard q ⊆ S.powerset := fun F hF =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hF).1
  calc
    _ = ∑ F ∈ S.powersetCard q, ∏ i ∈ F, z * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun F hF => by
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hF).2]
    _ ≤ ∑ F ∈ S.powerset, ∏ i ∈ F, z * w i := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun F hF _ => Finset.prod_nonneg fun i hi => mul_nonneg hz (hw _ ((Finset.mem_powerset.mp hF) hi)))
    _ = ∏ i ∈ S, (1 + z*w i) := (Finset.prod_one_add S).symm
    _ ≤ ∏ i ∈ S, Real.exp (z*w i) := Finset.prod_le_prod
      (fun i hi => by have := mul_nonneg hz (hw i hi); linarith)
      (fun i hi => by simpa only [add_comm] using Real.add_one_le_exp (z*w i))
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

open Classical in
lemma weighted_sel {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (q : ℕ) (hq : 0 < q) :
    (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ (3 * (∑ i ∈ S, w i) / (q : ℝ))^q := by
  let W := ∑ i ∈ S, w i
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases eq_or_lt_of_le hW with hW | hW
  · have hz : ∀ i ∈ S, w i = 0 := by
      intro i hi
      have hi' : w i ≤ W := Finset.single_le_sum hw hi
      linarith [hw i hi]
    have hg : (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) = 0 := by
      apply Finset.sum_eq_zero
      intro F hF
      obtain ⟨hFS, hFq⟩ := Finset.mem_powersetCard.mp hF
      have hn : F.Nonempty := Finset.card_pos.mp (hFq.symm ▸ hq)
      obtain ⟨i,hi⟩ := hn
      exact Finset.prod_eq_zero hi (hz i (hFS hi))
    rw [hg]
    positivity
  · let z : ℝ := (q : ℝ) / W
    have hz : 0 < z := div_pos hq' hW
    have hc : z * W = (q : ℝ) := div_mul_cancel₀ _ (ne_of_gt hW)
    have hh := weighted_moment S w hw q hz.le
    change z^q * _ ≤ Real.exp (z * W) at hh
    rw [hc] at hh
    have he1 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he : Real.exp (q : ℝ) ≤ 3^q := by
      calc
        _ = (Real.exp 1)^q := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le he1 _
    change _ ≤ (3*W/q)^q
    have hz' : (3*W/q) * z = 3 := by dsimp [z]; field_simp
    have hp : z^q * (∑ F ∈ S.powersetCard q, ∏ i ∈ F, w i) ≤ z^q * (3*W/q)^q := by
      rw [mul_comm (z ^ q) ((3 * W / (q : ℝ)) ^ q), ← mul_pow, hz']
      exact hh.trans he
    exact (mul_le_mul_iff_of_pos_left (pow_pos hz _)).mp hp

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
lemma card_collapse {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (r : I → I) (hr : ∀ a, r (r a) = r a) :
    Fintype.card {f : I → B // ∀ a, f (r a) = f a} =
      (Fintype.card B) ^ Fintype.card {a : I // r a = a} := by
  let J := {a : I // r a = a}
  let m (a : I) : J := ⟨r a, hr a⟩
  let e : {f : I → B // ∀ a, f (r a) = f a} ≃ (J → B) :=
    { toFun := fun f a => f.1 a.1
      invFun := fun g => ⟨fun a => g (m a), fun a => by
        apply congrArg g
        exact Subtype.ext (hr a)⟩
      left_inv := fun f => Subtype.ext (funext f.2)
      right_inv := fun g => funext fun a => by
        apply congrArg g
        exact Subtype.ext a.2 }
  exact (Fintype.card_congr e).trans Fintype.card_fun

open Classical in
lemma card_assignments_by_layer {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (B : L → Type*) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (r : L → I → I)
    (hr : ∀ i a, r i (r i a) = r i a) :
    Fintype.card {f : (∀ i, I → B i) // ∀ i a, f i (r i a) = f i a} =
      ∏ i, (Fintype.card (B i)) ^ Fintype.card {a : I // r i a = a} := by
  let e : {f : (∀ i, I → B i) // ∀ i a, f i (r i a) = f i a} ≃
      (∀ i, {g : I → B i // ∀ a, g (r i a) = g a}) :=
    { toFun := fun f i => ⟨f.1 i, f.2 i⟩
      invFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_collapse (r i) (hr i)

end LTS585

namespace LTS585

open Classical in
lemma retraction_of_quartets {I : Type*} [Fintype I] [DecidableEq I] (S : Finset (Finset I))
    (hdis : (↑S : Set (Finset I)).PairwiseDisjoint id)
    (hs : ∀ Q ∈ S, Q.card = 4) :
    ∃ r : I → I, (∀ a, r (r a) = r a) ∧
      Fintype.card {a : I // r a = a} + 3*S.card = Fintype.card I ∧
      ∀ {B : Type*} (f : I → B),
        (∀ a, f (r a) = f a) ↔ ∀ Q ∈ S, ∀ a ∈ Q, ∀ b ∈ Q, f a = f b := by
  let leader (Q : Finset I) (hQ : Q ∈ S) : I :=
    (Finset.card_pos.mp (show 0 < Q.card by rw [hs Q hQ]; decide)).choose
  have hl (Q : Finset I) (hQ : Q ∈ S) : leader Q hQ ∈ Q := Exists.choose_spec _
  have uniq (Q R : Finset I) (hQ : Q ∈ S) (hR : R ∈ S) (a : I)
      (ha : a ∈ Q) (hb : a ∈ R) : Q = R := by
    by_contra h
    exact Finset.disjoint_left.mp (hdis hQ hR h) ha hb
  let r (a : I) : I := if h : ∃ Q ∈ S, a ∈ Q then leader h.choose h.choose_spec.1 else a
  have hrep (Q : Finset I) (hQ : Q ∈ S) (a : I) (ha : a ∈ Q) : r a = leader Q hQ := by
    have hh : ∃ R ∈ S, a ∈ R := ⟨Q,hQ,ha⟩
    have h : hh.choose = Q := uniq _ _ hh.choose_spec.1 hQ a hh.choose_spec.2 ha
    unfold r
    rw [dif_pos hh]
    cases h
    rfl
  have hr (a : I) : r (r a) = r a := by
    by_cases hh : ∃ Q ∈ S, a ∈ Q
    · rw [hrep hh.choose hh.choose_spec.1 a hh.choose_spec.2]
      exact hrep hh.choose hh.choose_spec.1 _ (hl hh.choose hh.choose_spec.1)
    · have hra : r a = a := dif_neg hh
      exact congrArg r hra
  let D (Q : Finset I) : Finset I := if h : Q ∈ S then Q.erase (leader Q h) else ∅
  let U := S.biUnion D
  have hDQ (Q : Finset I) (hQ : Q ∈ S) : D Q = Q.erase (leader Q hQ) := dif_pos hQ
  have hUD : (↑S : Set (Finset I)).PairwiseDisjoint D := by
    intro Q hQ R hR hQR
    have hQ' : Q ∈ S := hQ
    have hR' : R ∈ S := hR
    change Disjoint (D Q) (D R)
    rw [hDQ Q hQ', hDQ R hR']
    exact (hdis hQ hR hQR).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hcard : U.card = 3*S.card := by
    rw [Finset.card_biUnion hUD]
    calc
      _ = ∑ _Q ∈ S, 3 := Finset.sum_congr rfl fun Q hQ => by
        rw [hDQ Q hQ, Finset.card_erase_of_mem (hl Q hQ), hs Q hQ]
      _ = _ := by simp [Nat.mul_comm]
  have hfix (a : I) : r a = a ↔ a ∉ U := by
    constructor
    · intro hh ha
      obtain ⟨Q,hQ,ha⟩ := Finset.mem_biUnion.mp ha
      rw [hDQ Q hQ] at ha
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp ha
      exact hn (hh.symm.trans (hrep Q hQ a hm))
    · intro hu
      by_cases hh : ∃ Q ∈ S, a ∈ Q
      · obtain ⟨Q,hQ,ha⟩ := hh
        rw [hrep Q hQ a ha]
        by_contra hn
        apply hu
        apply Finset.mem_biUnion.mpr
        exact ⟨Q,hQ,hDQ Q hQ ▸ Finset.mem_erase.mpr ⟨Ne.symm hn,ha⟩⟩
      · exact dif_neg hh
  refine ⟨r,hr,?_ ,?_⟩
  · let e : {a : I // r a = a} ≃ {a : I // a ∉ U} :=
      { toFun := fun a => ⟨a.1,(hfix a.1).mp a.2⟩
        invFun := fun a => ⟨a.1,(hfix a.1).mpr a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ← hcard]
    rw [Fintype.card_subtype_compl (p := fun a => a ∈ U)]
    simpa only [Fintype.card_coe] using Nat.sub_add_cancel
      (show U.card ≤ Fintype.card I from Finset.card_le_univ U)
  · intro B f
    constructor
    · intro hf Q hQ a ha b hb
      rw [← hf a, ← hf b, hrep Q hQ a ha, hrep Q hQ b hb]
    · intro hf a
      by_cases hh : ∃ Q ∈ S, a ∈ Q
      · rw [hrep hh.choose hh.choose_spec.1 a hh.choose_spec.2]
        exact hf hh.choose hh.choose_spec.1 _ (hl hh.choose hh.choose_spec.1) a hh.choose_spec.2
      · have hra : r a = a := dif_neg hh
        rw [hra]

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
noncomputable def weightOf {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

open Classical in
lemma weight_mono {Ω : Type*} [Fintype Ω] {p q : Ω → Prop}
    (h : ∀ u, p u → q u) : weightOf p ≤ weightOf q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (Finset.univ.filter p) ⊆ Finset.univ.filter q := by
    intro u hu
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hm,h u hp⟩
  exact_mod_cast Finset.card_le_card hh

open Classical in
lemma weight_union {Ω I : Type*} [Fintype Ω] (S : Finset I) (p : I → Ω → Prop) :
    weightOf (fun u => ∃ i ∈ S, p i u) ≤ ∑ i ∈ S, weightOf (p i) := by
  let T (i : I) := Finset.univ.filter (p i)
  have hu : (Finset.univ.filter fun u => ∃ i ∈ S, p i u) = S.biUnion T := by
    ext u
    simp [T, Finset.mem_biUnion]
  change ((@Finset.filter Ω (fun u => ∃ i ∈ S, p i u)
    (fun u => Classical.propDecidable _) Finset.univ).card : ℝ) / _ ≤
      ∑ i ∈ S, ((T i).card : ℝ) / _
  have hu' : (@Finset.filter Ω (fun u => ∃ i ∈ S, p i u)
      (fun u => Classical.propDecidable _) Finset.univ) = S.biUnion T := by
    ext u
    simp [T, Finset.mem_biUnion]
  rw [← Finset.sum_div, hu']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_biUnion_le

open Classical in
lemma exists_not_of_weight_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop)
    (h : weightOf p < 1) : ∃ u, ¬ p u := by
  by_contra! hs
  have hh : (Finset.univ.filter p) = Finset.univ := Finset.filter_true_of_mem fun x _ => hs x
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have heq : weightOf p = 1 := by simp [weightOf, hh, ne_of_gt hp]
  linarith

end LTS585

open scoped BigOperators

namespace LTS585

lemma dyadic_parameters (n : ℕ) (hn : 512 ≤ n) :
    ∃ N t L : ℕ, 0 < t ∧ N = 2^L ∧ N ≤ n/2 ∧ n < 4*N ∧
      (8 : ℕ)^t ≤ L ∧ L < 8^(t+1) ∧
      (1/28 : ℝ) * n * Real.log (Real.log n) ≤ (N : ℝ) * t := by
  let L := Nat.log 2 (n/2)
  let N := 2 ^ L
  let t := Nat.log 8 L
  have hd : n/2 ≠ 0 := by omega
  have hL8 : 8 ≤ L := Nat.le_log_of_pow_le (by decide) (show 2^8 ≤ n/2 by omega)
  have hN : N ≤ n/2 := Nat.pow_log_le_self _ hd
  have hN' : n/2 < 2 * N := by
    simpa only [L,N,Nat.pow_succ,Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) (n/2)
  have ht : 0 < t := Nat.log_pos (by decide) hL8
  have hL : 8^t ≤ L := Nat.pow_log_le_self _ (by omega)
  have hL' : L < 8^(t+1) := Nat.lt_pow_succ_log_self (by decide) L
  have hnN : n < 4 * N := by omega
  refine ⟨N,t,L,ht,rfl,hN,hnN,hL,hL',?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
    have hpow : (n : ℝ) ≤ 2^(L+2) := by
      have hn' : n ≤ 2^(L+2) := by
        rw [pow_add, show (2 : ℕ)^2 = 4 by decide, ← mul_comm]
        exact hnN.le
      exact_mod_cast hn'
    have hh := Real.log_le_log hnpos hpow
    rw [Real.log_pow] at hh
    have hl8 : (8 : ℝ) ≤ L := by exact_mod_cast hL8
    have h1 : (L+2 : ℝ) * Real.log 2 ≤ (L+2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    push_cast at hh
    linarith
  have hlognt : Real.log (Real.log (n : ℝ)) ≤ 7*t := by
    have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp' := Real.log_pos hp
    have hLr : (2 : ℝ)*L ≤ 2 * 8^(t+1) := by
      have hh : (L : ℝ) ≤ (8 : ℝ)^(t+1) := by exact_mod_cast hL'.le
      linarith
    have hh := Real.log_le_log hp' (hlogn.trans hLr)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
      norm_num
      linarith
    have h1 : ((t+1 : ℕ) : ℝ) * Real.log 8 ≤ ((t+1 : ℕ) : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left hlog8 (by positivity)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast at hh h1
    linarith
  have hnN' : (n : ℝ) ≤ 4 * N := by exact_mod_cast hnN.le
  calc
    _ ≤ (1/28 : ℝ) * n * (7*t) := mul_le_mul_of_nonneg_left hlognt (by positivity)
    _ ≤ (1/28 : ℝ) * (4*N) * (7*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnN' (by norm_num)) (by positivity)
    _ = _ := by ring

end LTS585

open scoped BigOperators

namespace LTS585

private lemma real_prod_ratio {L : Type*} [Fintype L] (a b : L → ℕ) :
    ((∏ i, a i : ℕ) : ℝ) / ((∏ i, b i : ℕ) : ℝ) = ∏ i, (a i : ℝ) / (b i : ℝ) := by
  simp only [Nat.cast_prod, Finset.prod_div_distrib]

set_option maxHeartbeats 1000000 in
open Classical in
lemma count_collisions {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (S : L → Finset (Finset I))
    (hd : ∀ i, (↑(S i) : Set (Finset I)).PairwiseDisjoint id)
    (hs : ∀ i Q, Q ∈ S i → Q.card = 4) :
    weightOf (fun f : (∀ i, I → Fin (b i)) =>
      ∀ i Q, Q ∈ S i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a') =
    ∏ i, ((b i : ℝ)^3)⁻¹ ^ (S i).card := by
  have hret (i : L) := retraction_of_quartets (S i) (hd i) (hs i)
  choose r hr hc hspec using hret
  let P (f : ∀ i, I → Fin (b i)) :=
    ∀ i Q, Q ∈ S i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a'
  let R (f : ∀ i, I → Fin (b i)) := ∀ i a, f i (r i a) = f i a
  have hPR : ∀ f, P f ↔ R f := by
    intro f
    exact ⟨fun h i => (hspec i (f i)).mpr (h i), fun h i => (hspec i (f i)).mp (h i)⟩
  let A := @Finset.filter _ P (fun x => Classical.propDecidable (P x)) Finset.univ
  have hFil : A.card = Fintype.card {f // R f} := by
    rw [Fintype.card_subtype R]
    congr 1
    ext f
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hPR]
  have hAll : Fintype.card (∀ i, I → Fin (b i)) = ∏ i, (b i) ^ Fintype.card I := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  change (A.card : ℝ) / _ = _
  rw [hFil, hAll]
  have hc' : Fintype.card {f // R f} = ∏ i, b i ^ Fintype.card {a // r i a = a} := by
    let e : {f // R f} ≃ {f : ∀ i, I → Fin (b i) // ∀ i a, f i (r i a) = f i a} :=
      Equiv.subtypeEquivRight (fun _ => Iff.rfl)
    calc
      _ = _ := Fintype.card_congr e
      _ = _ := card_assignments_by_layer (fun i => Fin (b i)) r hr
      _ = _ := Finset.prod_congr rfl fun i _ =>
        congrArg (fun z : ℕ => z ^ Fintype.card {a // r i a = a}) (Fintype.card_fin (b i))
  rw [hc']
  refine (real_prod_ratio (fun i => b i ^ Fintype.card {a // r i a = a})
    (fun i => b i ^ Fintype.card I)).trans ?_
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Nat.cast_pow]
  rw [← hc i, pow_add, pow_mul, inv_pow]
  have hpos : (0:ℝ) < b i := by exact_mod_cast hb i
  field_simp

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
noncomputable def quartets {L I : Type*} [Fintype L] (J : Finset L) (A : Finset I) :
    Finset (L × Finset I) := J ×ˢ A.powersetCard 4

open Classical in
noncomputable def groupAt {L I : Type*} (F : Finset (L × Finset I)) (i : L) : Finset (Finset I) :=
  (F.filter (fun p => p.1 = i)).image Prod.snd

open Classical in
lemma mem_groupAt {L I : Type*} (F : Finset (L × Finset I)) (i : L) (Q : Finset I) :
    Q ∈ groupAt F i ↔ (i,Q) ∈ F := by
  constructor
  · intro h
    obtain ⟨⟨j,R⟩, hp, e⟩ := Finset.mem_image.mp h
    obtain ⟨hF,hj⟩ := Finset.mem_filter.mp hp
    simp only at hj e
    exact hj ▸ e ▸ hF
  · intro h
    exact Finset.mem_image.mpr ⟨(i,Q),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

open Classical in
noncomputable def bucketsBad {L I : Type*} [Fintype L] (b : L → ℕ)
    (J : Finset L) (A : Finset I) (f : ∀ i, I → Fin (b i)) : Finset (Σ i, Fin (b i)) :=
  Finset.univ.filter fun r => r.1 ∈ J ∧ 4 ≤ (A.filter fun a => f r.1 a = r.2).card

open Classical in
lemma extract_bad {L I : Type*} [Fintype L] (b : L → ℕ) (J : Finset L) (A : Finset I) (q : ℕ)
    (f : ∀ i, I → Fin (b i)) (hb : q ≤ (bucketsBad b J A f).card) :
    ∃ F ∈ (quartets J A).powersetCard q,
      (∀ i, (↑(groupAt F i) : Set (Finset I)).PairwiseDisjoint id) ∧
      (∀ i Q, Q ∈ groupAt F i → ∀ a ∈ Q, ∀ a' ∈ Q, f i a = f i a') := by
  obtain ⟨T,hT,hq⟩ := Finset.exists_subset_card_eq hb
  have hstage (r : T) : r.1.1 ∈ J ∧ 4 ≤ (A.filter fun a => f r.1.1 a = r.1.2).card :=
    (Finset.mem_filter.mp (hT r.2)).2
  have hex (r : T) := Finset.exists_subset_card_eq (hstage r).2
  choose Q hQ hQc using hex
  have hQA (r : T) : Q r ⊆ A := fun a ha => (Finset.mem_filter.mp (hQ r ha)).1
  have hEq (r : T) (a : I) (ha : a ∈ Q r) : f r.1.1 a = r.1.2 :=
    (Finset.mem_filter.mp (hQ r ha)).2
  have aux (i j : L) (a : I) (h : i = j) : HEq (f i a) (f j a) := by subst j; rfl
  have same (r s : T) (hi : r.1.1 = s.1.1) (a : I) (ha : a ∈ Q r) (hb : a ∈ Q s) : r = s := by
    apply Subtype.ext
    have hh : HEq (f r.1.1 a) (f s.1.1 a) := aux _ _ a hi
    rw [hEq r a ha, hEq s a hb] at hh
    exact Sigma.ext hi hh
  let e : T ↪ (L × Finset I) :=
    ⟨fun r => (r.1.1,Q r), fun r s he => by
      have hi : r.1.1 = s.1.1 := congrArg Prod.fst he
      have hQe : Q r = Q s := congrArg Prod.snd he
      have hn : (Q r).Nonempty := Finset.card_pos.mp (by rw [hQc r]; decide)
      obtain ⟨a,ha⟩ := hn
      exact same r s hi a ha (hQe ▸ ha)⟩
  let F := T.attach.map e
  refine ⟨F, Finset.mem_powersetCard.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp hp
    subst p
    exact Finset.mem_product.mpr ⟨(hstage r).1,Finset.mem_powersetCard.mpr ⟨hQA r,hQc r⟩⟩
  · simpa [F] using hq
  · intro i U hU V hV hne
    have hU' := (mem_groupAt F i U).mp (show U ∈ groupAt F i from hU)
    have hV' := (mem_groupAt F i V).mp (show V ∈ groupAt F i from hV)
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp hU'
    obtain ⟨s,_,hf⟩ := Finset.mem_map.mp hV'
    have hi : r.1.1 = s.1.1 := (congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm
    have hr : Q r = U := congrArg Prod.snd he
    have hs : Q s = V := congrArg Prod.snd hf
    refine Finset.disjoint_left.mpr fun a ha hb => hne ?_
    have h := same r s hi a (hr.symm ▸ ha) (hs.symm ▸ hb)
    exact hr.symm.trans ((congrArg Q h).trans hs)
  · intro i U hU a ha a' ha'
    obtain ⟨r,_,he⟩ := Finset.mem_map.mp ((mem_groupAt F i U).mp hU)
    have hi : r.1.1 = i := congrArg Prod.fst he
    have hu : Q r = U := congrArg Prod.snd he
    exact hi ▸ (hEq r a (hu.symm ▸ ha)).trans (hEq r a' (hu.symm ▸ ha')).symm

end LTS585

open scoped BigOperators

namespace LTS585

noncomputable def momentMass {L : Type*} (b : L → ℕ) (J : Finset L) (k : ℕ) : ℝ :=
  (k.choose 4 : ℝ) * ∑ i ∈ J, ((b i : ℝ)^3)⁻¹

open Classical in
lemma bad_weight {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (J : Finset L) (A : Finset I) (q : ℕ) (hq : 0 < q) :
    weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤
      (3 * momentMass b J A.card / (q : ℝ))^q := by
  let Q := quartets J A
  let w (p : L × Finset I) : ℝ := ((b p.1 : ℝ)^3)⁻¹
  let viable (F : Finset (L × Finset I)) := ∀ i, (↑(groupAt F i) : Set (Finset I)).PairwiseDisjoint id
  let good (F : Finset (L × Finset I)) (f : ∀ i, I → Fin (b i)) :=
    ∀ i R, R ∈ groupAt F i → ∀ a ∈ R, ∀ a' ∈ R, f i a = f i a'
  let event (F : Finset (L × Finset I)) (f : ∀ i, I → Fin (b i)) := viable F ∧ good F f
  have hF (F : Finset (L × Finset I)) (hF : F ∈ Q.powersetCard q) :
      weightOf (event F) ≤ ∏ p ∈ F, w p := by
    by_cases hv : viable F
    · have hg : weightOf (event F) = weightOf (good F) := by
        apply le_antisymm (weight_mono (fun f hf => hf.2))
        exact weight_mono (fun f hf => ⟨hv,hf⟩)
      have h4 (i : L) (U : Finset I) (hU : U ∈ groupAt F i) : U.card = 4 :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp
          ((Finset.mem_powersetCard.mp hF).1 ((mem_groupAt F i U).mp hU))).2).2
      rw [hg, count_collisions b hb (groupAt F) hv h4]
      rw [← Finset.prod_fiberwise' F Prod.fst (fun i => ((b i : ℝ)^3)⁻¹)]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.prod_const]
      congr 1
      let T := F.filter (fun p => p.1 = i)
      have hT : groupAt F i = T.image Prod.snd := by
        ext R
        rw [mem_groupAt, Finset.mem_image]
        constructor
        · intro h
          exact ⟨(i,R), Finset.mem_filter.mpr ⟨h,rfl⟩, rfl⟩
        · rintro ⟨⟨j,S⟩,hp,rfl⟩
          obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
          change j = i at he
          exact he ▸ hm
      change (groupAt F i).card = T.card
      rw [hT]
      apply Finset.card_image_of_injOn
      intro p hp p' hp' he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) he
    · have he : weightOf (event F) = 0 := by
        have hz : (Finset.univ.filter (event F)) = ∅ := by
          ext f
          simp [event, hv]
        simp [weightOf, event, hv]
      rw [he]
      exact Finset.prod_nonneg fun p _ => by dsimp [w]; positivity
  have hw (p : L × Finset I) (_ : p ∈ Q) : 0 ≤ w p := by dsimp [w]; positivity
  have hsum : ∑ p ∈ Q, w p = (A.card.choose 4 : ℝ) * ∑ i ∈ J, ((b i : ℝ)^3)⁻¹ := by
    simp only [Q,quartets,w,Finset.sum_product,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,
      ← Finset.mul_sum]
  calc
    _ ≤ weightOf (fun f => ∃ F ∈ Q.powersetCard q, event F f) :=
      weight_mono (fun f hf => extract_bad b J A q f hf)
    _ ≤ ∑ F ∈ Q.powersetCard q, weightOf (event F) := weight_union _ _
    _ ≤ ∑ F ∈ Q.powersetCard q, ∏ p ∈ F, w p := Finset.sum_le_sum hF
    _ ≤ _ := by rw [momentMass, ← hsum]; exact weighted_sel Q w hw q hq

open Classical in
lemma bad_weight_le {L I : Type*} [Fintype L] [Fintype I] [DecidableEq L] [DecidableEq I]
    (b : L → ℕ) (hb : ∀ i, 0 < b i) (J : Finset L) (A : Finset I) (q : ℕ) (hq : 0 < q)
    {v : ℝ} (h : (3 * momentMass b J A.card / (q : ℝ))^q ≤ v) :
    weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤ v :=
  (bad_weight b hb J A q hq).trans h

end LTS585

open scoped BigOperators

namespace LTS585

lemma ratio_small (x N p c : ℝ) (hx : 0 < x) (hN : 0 < N) (hp : 0 < p)
    (hc : 0 < c) (hid : p^8 = N^7*c) (hxj : x ≤ 16*c) (hsmall : x/N ≤ 1/2^16) :
    (x/p)^3 / 2 ≤ (x/(12*N))^2 := by
  let d := x/N
  have hd : 0 < d := div_pos hx hN
  have h8 : (x/p)^8 ≤ 16*d^7 := by
    rw [div_pow, hid]
    have hh : x^8 ≤ 16 * x^7 * c := by
      calc
        _ = x^7 * x := by ring
        _ ≤ x^7 * (16*c) := mul_le_mul_of_nonneg_left hxj (by positivity)
        _ = _ := by ring
    apply (div_le_iff₀ (show 0 < N^7*c by positivity)).mpr
    calc
      x^8 ≤ 16*x^7*c := hh
      _ = 16*d^7*(N^7*c) := by dsimp [d]; field_simp
  have h5 : 16*12^16 * d^5 ≤ (1 : ℝ) := by
    calc
      _ ≤ 16*12^16 * (1/(2:ℝ)^16)^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hsmall _) (by positivity)
      _ ≤ _ := by norm_num
  have hh : ((x/p)^3/2)^8 ≤ ((x/(12*N))^2)^8 := by
    calc
      _ = ((x/p)^8)^3 / 2^8 := by ring
      _ ≤ (16*d^7)^3 / 2^8 := by gcongr
      _ = (16*12^16 * d^5) * (d/12)^16 := by ring
      _ ≤ 1 * (d/12)^16 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by dsimp [d]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)).mp hh

lemma choose_estimate (N x : ℕ) (hx : 0 < x) :
    (N.choose x : ℝ) ≤ (3*(N : ℝ)/(x : ℝ))^x := by
  classical
  let S : Finset (Fin N) := Finset.univ
  have hs := weighted_sel S (fun _ => (1 : ℝ)) (by simp) x hx
  simpa [S, Finset.card_powersetCard] using hs

lemma moment_estimate (x N p c : ℝ) (hx : 0 < x) (hN : 0 < N) (hp : 0 < p)
    (hc : 0 < c) (hid : p^8 = N^7*c) (hxj : x ≤ 16*c) (hsmall : x/N ≤ 1/2^16)
    (k q : ℕ) (hk : (k:ℝ)=x) (hq : k ≤ 2*q) (hq' : 0<q)
    {W : ℝ} (hW : 0 ≤ W) (hbound : W ≤ x^4 / (12*p^3)) :
    (3*W/(q:ℝ))^q ≤ (x/(12*N))^k := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq'
  have hq2 : x ≤ 2*(q:ℝ) := by rw [← hk]; exact_mod_cast hq
  have hM : 3*W/(q:ℝ) ≤ (x/p)^3 / 2 := by
    apply (div_le_iff₀ hqr).mpr
    have ht : 0 ≤ x^3/(4*p^3) := by positivity
    calc
      _ ≤ 3*(x^4/(12*p^3)) := by gcongr
      _ = (x^3/(4*p^3))*x := by ring
      _ ≤ (x^3/(4*p^3))*(2*q) := mul_le_mul_of_nonneg_left hq2 ht
      _ = _ := by ring
  have hratio := ratio_small x N p c hx hN hp hc hid hxj hsmall
  have hxN : x/(12*N) ≤ 1 := by
    calc
      _ = (x/N)/12 := by ring
      _ ≤ (1/2^16)/12 := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ ≤ ((x/p)^3 / 2)^q := pow_le_pow_left₀ (by positivity) hM _
    _ ≤ ((x/(12*N))^2)^q := pow_le_pow_left₀ (by positivity) hratio _
    _ = (x/(12*N))^(2*q) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) hxN hq

end LTS585

open scoped BigOperators

namespace LTS585

private def buckets (L i : ℕ) : ℕ := 2^(L-8^(i+1))

private lemma layer_exp_le {L t : ℕ} (ht : 8^t ≤ L) {i : ℕ} (hi : i < t) : 8^(i+1) ≤ L :=
  (Nat.pow_le_pow_right (by decide) (show i+1 ≤ t by omega)).trans ht

private lemma layer_ratio {L t : ℕ} (ht : 8^t ≤ L) {i : ℕ} (hi : i+1 < t) :
    2*buckets L (i+1) ≤ buckets L i := by
  have h1 := layer_exp_le ht hi
  have h2 : (8 : ℕ)^(i+1) + 1 ≤ 8^(i+1+1) := by
    rw [pow_succ]
    have hpos : 0 < (8 : ℕ)^ (i+1) := by positivity
    omega
  change 2 * 2^(L-8^(i+1+1)) ≤ 2^(L-8^(i+1))
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma layer_identity {L t : ℕ} (ht : 8^t ≤ L) {j : ℕ} (hj : j < t) (hp : 0 < j) :
    buckets L (j-1)^8 = (2^L)^7 * buckets L j := by
  have h1 := layer_exp_le ht hj
  have h2 : (8 : ℕ)^(j+1) = 8^j * 8 := pow_succ _ _
  unfold buckets
  rw [show j-1+1 = j by omega, ← pow_mul, ← pow_mul, ← pow_add, h2]
  congr 1
  omega

private lemma tail_capacity {L t j : ℕ} (ht : 8^t ≤ L) :
    ∑ i ∈ Finset.Ico j t, buckets L i ≤ 2*buckets L j := by
  obtain h | h := le_or_gt t j
  · rw [Finset.Ico_eq_empty_of_le h,Finset.sum_empty]; exact Nat.zero_le _
  · obtain ⟨m,hj⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    rw [hj] at ht ⊢
    clear hj h t
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico j (j+(m+1)) = insert j (Finset.Ico (j+1) (j+(m+1))) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      cases m with
      | zero => simp; omega
      | succ m =>
        have hm : j+(m+1+1) = j+1+(m+1) := by omega
        rw [hm] at ht ⊢
        have htail := ih (j := j+1) ht
        have hrat := layer_ratio (L:=L) ht (i:=j) (by omega)
        omega

private lemma low_weight_sum {L t j : ℕ} (ht : 8^t ≤ L) (hj : j < t) :
    ∑ i ∈ Finset.range (j+1), (((buckets L i : ℝ)^3)⁻¹) ≤
      2*(((buckets L j : ℝ)^3)⁻¹) := by
  let w (i : ℕ) : ℝ := (((buckets L i : ℝ)^3)⁻¹)
  change ∑ i ∈ Finset.range (j+1), w i ≤ 2*w j
  induction j with
  | zero =>
    change (∑ i ∈ Finset.range 1, w i) ≤ 2*w 0
    rw [Finset.sum_range_one]
    have : 0 ≤ w 0 := by dsimp [w]; positivity
    linarith
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (show j < t by omega)
    have hr : 2*(buckets L (j+1) : ℝ) ≤ buckets L j := by exact_mod_cast layer_ratio ht hj
    have hb (i : ℕ) : (0:ℝ) < buckets L i := by unfold buckets; positivity
    have hr3 : 2 * (buckets L (j+1) : ℝ)^3 ≤ (buckets L j : ℝ)^3 := by
      calc
        _ ≤ (2*(buckets L (j+1) : ℝ))^3 := by nlinarith [pow_nonneg (hb (j+1)).le 3]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hr _
    have hww : 2*w j ≤ w (j+1) := by
      dsimp [w]
      rw [← div_eq_mul_inv, inv_eq_one_div]
      apply (div_le_div_iff₀ (pow_pos (hb j) 3) (pow_pos (hb (j+1)) 3)).mpr
      simpa using hr3
    linarith

end LTS585

open scoped BigOperators

namespace LTS585

open Classical in
lemma good_table {N t : ℕ} (hN : 0 < N) (b : Fin t → ℕ) (hb : ∀ i, 0 < b i)
    (j : ℕ → ℕ)
    (hbound : ∀ A : Finset (Fin N), A.Nonempty →
      weightOf (fun f => A.card/2+1 ≤ (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card) ≤
        ((A.card : ℝ)/(12*(N:ℝ)))^A.card) :
    ∃ f : (∀ i, Fin N → Fin (b i)), ∀ A : Finset (Fin N), A.Nonempty →
      2 * (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card ≤ A.card := by
  let Ω := ∀ i, Fin N → Fin (b i)
  let : Nonempty Ω := ⟨fun i _ => ⟨0,hb i⟩⟩
  let U : Finset (Finset (Fin N)) := Finset.univ.filter Finset.Nonempty
  let C : Finset ℕ := Finset.Icc 1 N
  let p (A : Finset (Fin N)) (f : Ω) :=
    A.card/2+1 ≤ (bucketsBad b (Finset.univ.filter fun i => i.val < j A.card) A f).card
  let w (x : ℕ) := ((x : ℝ)/(12*(N:ℝ)))^x
  have hx0 (x : ℕ) (hx : x ∈ C) : 0 < x := by
    have := (Finset.mem_Icc.mp hx).1
    omega
  have hu (A : Finset (Fin N)) (hA : A ∈ U) : A.card ∈ C :=
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hA).2, by simpa using Finset.card_le_univ A⟩
  have hf (x : ℕ) (hx : x ∈ C) : (U.filter fun A => A.card = x).card = N.choose x := by
    have hs : (U.filter fun A => A.card = x) = (Finset.univ : Finset (Fin N)).powersetCard x := by
      ext A
      simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.mp (h.symm ▸ hx0 x hx),h⟩⟩
    rw [hs, Finset.card_powersetCard]
    simp
  have hC : ∑ x ∈ C, (N.choose x : ℝ)*w x ≤ (1:ℝ)/3 := by
    have h1 (x : ℕ) (hx : x ∈ C) : (N.choose x : ℝ)*w x ≤ ((1:ℝ)/4)^x := by
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx0 x hx
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      calc
        _ ≤ (3*(N:ℝ)/(x:ℝ))^x*w x := mul_le_mul_of_nonneg_right (choose_estimate N x (hx0 x hx)) (by dsimp [w]; positivity)
        _ = _ := by dsimp [w]; rw [← mul_pow]; congr 1; field_simp; ring
    calc
      _ ≤ ∑ x ∈ C, ((1:ℝ)/4)^x := Finset.sum_le_sum h1
      _ = ∑ k ∈ Finset.range N, ((1:ℝ)/4)^(k+1) := by
        change ∑ x ∈ Finset.Icc 1 N, _ = _
        have he : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by ext i; simp [Finset.mem_Ico,Finset.mem_Icc]
        rw [he, Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      _ ≤ _ := by
        have hgeom (m : ℕ) : (∑ k ∈ Finset.range m, ((1:ℝ)/4)^(k+1)) =
            (1/3)*(1-((1:ℝ)/4)^m) := by
          induction m with
          | zero => norm_num
          | succ m ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
        rw [hgeom]
        have : 0 ≤ ((1:ℝ)/4)^N := by positivity
        linarith
  have hh : weightOf (fun f : Ω => ∃ A ∈ U, p A f) < 1 := by
    calc
      _ ≤ ∑ A ∈ U, weightOf (p A) := weight_union U p
      _ ≤ ∑ A ∈ U, w A.card := Finset.sum_le_sum fun A hA => hbound A (Finset.mem_filter.mp hA).2
      _ = ∑ x ∈ C, (N.choose x : ℝ)*w x := by
        rw [← Finset.sum_fiberwise_of_maps_to' hu w]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_const,nsmul_eq_mul,hf x hx]
      _ ≤ 1/3 := hC
      _ < 1 := by norm_num
  obtain ⟨f,hf⟩ := exists_not_of_weight_lt_one _ hh
  refine ⟨f,fun A hA => ?_⟩
  have ha : ¬ p A f := fun h => hf ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩, h⟩
  dsimp [p] at ha
  omega

end LTS585

open scoped BigOperators

namespace LTS585

private noncomputable def middle (L t x : ℕ) := Nat.findGreatest (fun i => x ≤ 16*buckets L i) (t-1)

private lemma middle_lt {L t x : ℕ} (ht : 0 < t) : middle L t x < t := by
  have h := Nat.findGreatest_le (P := fun i => x ≤ 16*buckets L i) (t-1)
  exact lt_of_le_of_lt h (by omega)

open Classical in
private lemma sum_fin_filter_range (t j : ℕ) (hj : j ≤ t) (w : ℕ → ℝ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin t => i.val < j), w i.val = ∑ i ∈ Finset.range j, w i := by
  have h : (Finset.univ.filter fun i : Fin t => i.val < j).map Fin.valEmbedding = Finset.range j := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range,Fin.valEmbedding_apply]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi, fun ha => ⟨⟨a,ha.trans_le hj⟩,ha,rfl⟩⟩
  rw [← h,Finset.sum_map]
  rfl

open Classical in
private lemma sum_fin_filter_Ico (t j : ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin t => j < i.val), w i.val = ∑ i ∈ Finset.Ico (j+1) t, w i := by
  have h : (Finset.univ.filter fun i : Fin t => j < i.val).map Fin.valEmbedding = Finset.Ico (j+1) t := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico,Fin.valEmbedding_apply]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨e ▸ hi,e ▸ i.isLt⟩, fun ha => ⟨⟨a,ha.2⟩,ha.1,rfl⟩⟩
  rw [← h,Finset.sum_map]
  rfl

open Classical in
private lemma middle_tail {L t x : ℕ} (hL : 8^t ≤ L) (_hx : 0 < x) :
    8 * (∑ i ∈ (Finset.univ.filter fun i : Fin t => middle L t x < i.val), buckets L i.val) ≤ x := by
  rw [sum_fin_filter_Ico]
  let j := middle L t x
  change 8 * (∑ i ∈ Finset.Ico (j+1) t, buckets L i) ≤ x
  by_cases hj : j+1 < t
  · have hj' : ¬ x ≤ 16*buckets L (j+1) := by
      exact Nat.findGreatest_is_greatest (P := fun i => x ≤ 16*buckets L i)
        (show j < j+1 by omega) (by omega)
    have h := tail_capacity (j := j+1) hL
    omega
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero]
    exact Nat.zero_le _

private lemma half_up (x : ℕ) : x ≤ 2*(x/2+1) := by omega

set_option maxHeartbeats 1600000 in
open Classical in
lemma dyadic_bad {L t : ℕ} (ht : 0 < t) (hL : 8^t ≤ L)
    (A : Finset (Fin (2^L))) (hA : A.Nonempty) :
    weightOf (fun f => A.card/2+1 ≤ (bucketsBad (fun i : Fin t => buckets L i.val)
      (Finset.univ.filter fun i => i.val < middle L t A.card) A f).card) ≤
      ((A.card : ℝ)/(12*((2^L : ℕ):ℝ)))^A.card := by
  let x := A.card
  let N : ℕ := 2^L
  let j := middle L t x
  let J := Finset.univ.filter fun i : Fin t => i.val < j
  let q := x/2+1
  have hx : 0 < x := Finset.card_pos.mpr hA
  have hN : 0 < N := by dsimp [N]; positivity
  have hb (i : ℕ) : 0 < buckets L i := by unfold buckets; positivity
  have hj : j < t := middle_lt ht
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 < q := by dsimp [q]; omega
  let b (i : Fin t) := buckets L i.val
  change weightOf (fun f => q ≤ (bucketsBad b J A f).card) ≤ _
  obtain hj0 | hj0 := eq_or_ne j 0
  · have hJ : J = ∅ := by ext i; simp [J,hj0]
    have hz : ∀ f, bucketsBad b J A f = ∅ := by intro f; ext r; simp [bucketsBad,hJ]
    simp [weightOf,hz, show ¬ q ≤ 0 by omega]
    positivity
  · let p : ℝ := buckets L (j-1)
    let c : ℝ := buckets L j
    have hp : 0 < p := by dsimp [p]; exact_mod_cast hb (j-1)
    have hc : 0 < c := by dsimp [c]; exact_mod_cast hb j
    have hxj : x ≤ 16*buckets L j := Nat.findGreatest_of_ne_zero (P := fun i => x ≤ 16*buckets L i) rfl hj0
    have hid : p^8 = (N:ℝ)^7*c := by
      dsimp [p,N,c]
      exact_mod_cast layer_identity hL hj (by omega)
    have hexp : 64 ≤ (8:ℕ)^(j+1) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (8:ℕ)) (show 2 ≤ j+1 by omega)
      exact h
    have hbN : buckets L j * 2^64 ≤ N := by
      change (2:ℕ)^(L-8^(j+1)) * 2^64 ≤ 2^L
      rw [← pow_add]
      have he := layer_exp_le hL hj
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsmall : (x:ℝ)/N ≤ 1/2^16 := by
      have hh : x * 2^16 ≤ N := by
        calc
          _ ≤ (16*buckets L j)*2^16 := Nat.mul_le_mul_right _ hxj
          _ ≤ buckets L j * 2^64 := by
            calc
              _ = buckets L j * (16*2^16) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
          _ ≤ _ := hbN
      apply (div_le_div_iff₀ hN' (by positivity)).mpr
      simpa using (show (x:ℝ)*2^16 ≤ (N:ℝ) by exact_mod_cast hh)
    let W : ℝ := momentMass b J x
    have hW : 0 ≤ W := by
      unfold W momentMass
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hw : ∑ i ∈ J, ((b i:ℝ)^3)⁻¹ ≤ 2*(p^3)⁻¹ := by
      dsimp only [J,b,p]
      rw [sum_fin_filter_range t j (by omega) (fun i => ((buckets L i : ℝ)^3)⁻¹)]
      have h := low_weight_sum hL (j := j-1) (by omega)
      simpa only [show j-1+1 = j by omega] using h
    have hch : (x.choose 4 : ℝ) ≤ (x:ℝ)^4/24 := by
      simpa only [show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat] using (Nat.choose_le_pow_div (α := ℝ) 4 x)
    have hW' : W ≤ (x:ℝ)^4/(12*p^3) := by
      unfold W momentMass
      calc
        _ ≤ ((x:ℝ)^4/24)*(2*(p^3)⁻¹) :=
          mul_le_mul hch hw (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = _ := by field_simp; ring
    have hxjr : (x : ℝ) ≤ 16*c := by
      change (x : ℝ) ≤ 16 * (buckets L j : ℝ)
      exact_mod_cast hxj
    have hq2 : x ≤ 2*q := half_up x
    have h2 : (3*W/(q : ℝ))^q ≤ ((x : ℝ)/(12*(N : ℝ)))^x :=
      moment_estimate (x : ℝ) (N : ℝ) p c hx' hN' hp hc hid hxjr hsmall x q rfl hq2 hq hW hW'
    exact bad_weight_le b (fun i => hb i.val) J A q hq h2

end LTS585

open scoped BigOperators
open Filter

namespace LTS585

open Classical in
private lemma total_capacity {L t : ℕ} (ht : 0 < t) (hL : 8^t ≤ L) :
    (∑ i : Fin t, buckets L i.val) ≤ 2^L := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := tail_capacity (j := 0) hL
  rw [Finset.range_eq_Ico] 
  exact h.trans (by
    have h8 := layer_exp_le hL (i := 0) ht
    unfold buckets
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    norm_num at h8 ⊢
    omega)

end LTS585

open LTS585
open Classical in
private theorem exists_buckets :
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∃ (N M t : ℕ) (u : Fin N ↪ Fin n) (v : Fin M ↪ Fin n),
    (∀ a b, u a ≠ v b) ∧ ∃ (f : Fin N → Fin t → Fin M) (ℓ : Fin M → Fin t),
    (∀ a i, ℓ (f a i) = i) ∧
    (∀ A : Finset (Fin N), A.Nonempty → ∃ j : ℕ,
      2 * (Finset.univ.filter (fun b : Fin M => (ℓ b).val < j ∧
        4 ≤ (A.filter fun a => f a (ℓ b) = b).card)).card ≤ A.card ∧
      8 * (Finset.univ.filter (fun b : Fin M => j < (ℓ b).val)).card ≤ A.card) ∧
    c * n * Real.log (Real.log n) ≤ (N : ℝ) * t := by
  refine ⟨1/28,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (512:ℕ)] with n hn
  obtain ⟨N,t,L,ht,rfl,hN,_,hL,_,hdepth⟩ := dyadic_parameters n hn
  let N : ℕ := 2^L
  let b (i : Fin t) := buckets L i.val
  let B := Σ i : Fin t, Fin (b i)
  let M := Fintype.card B
  let e : B ≃ Fin M := Fintype.equivFin B
  have hB : M = ∑ i : Fin t, b i := by simp [M,B,Fintype.card_sigma]
  have hM : M ≤ N := hB.le.trans (total_capacity ht hL)
  have hnm : N+M ≤ n := by dsimp [N] at *; omega
  let u : Fin N ↪ Fin n := Fin.castLEEmb (by omega)
  let v : Fin M ↪ Fin n := (Fin.natAddEmb N).trans (Fin.castLEEmb hnm)
  have huv : ∀ a z, u a ≠ v z := by
    intro a z h
    have hv := congrArg Fin.val h
    change a.val = N + z.val at hv
    exact (Nat.not_lt_of_ge (by omega)) a.isLt
  have hb (i : Fin t) : 0 < b i := by dsimp [b,buckets]; positivity
  obtain ⟨g,hg⟩ := good_table (by positivity) b hb (middle L t) (dyadic_bad ht hL)
  let f (a : Fin N) (i : Fin t) : Fin M := e ⟨i,g i a⟩
  let ell (z : Fin M) : Fin t := (e.symm z).1
  have hf (a : Fin N) (i : Fin t) : ell (f a i) = i := by simp [ell,f]
  refine ⟨N,M,t,u,v,huv,f,ell,hf,?_,hdepth⟩
  intro A hA
  let j := middle L t A.card
  let J := Finset.univ.filter fun i : Fin t => i.val < j
  refine ⟨j,?_,?_⟩
  · have he : (bucketsBad b J A g).map e.toEmbedding =
        Finset.univ.filter (fun z : Fin M => (ell z).val < j ∧
          4 ≤ (A.filter fun a => f a (ell z) = z).card) := by
      ext z
      obtain ⟨r,rfl⟩ := e.surjective z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
      have hfil : (A.filter fun a => g r.1 a = r.2) = (A.filter fun a => f a r.1 = e r) := by
        cases r with
        | mk i z =>
          ext a
          simp only [Finset.mem_filter, f, e.injective.eq_iff]
          exact and_congr_right fun _ => ⟨fun h => congrArg (Sigma.mk i) h, fun h => @sigma_mk_injective (Fin t) (fun i => Fin (b i)) i _ _ h⟩
      simp only [bucketsBad, Finset.mem_filter, Finset.mem_univ, true_and, J, ell, e.symm_apply_apply]
      rw [hfil]
    rw [← he,Finset.card_map]
    exact hg _ hA
  · let K := Finset.univ.filter fun i : Fin t => j < i.val
    have he : (K.sigma (fun i => (Finset.univ : Finset (Fin (b i))))).map e.toEmbedding =
        Finset.univ.filter (fun z : Fin M => j < (ell z).val) := by
      ext z
      obtain ⟨r,rfl⟩ := e.surjective z
      cases r with
      | mk i z =>
        rw [Finset.mem_map_equiv]
        simp only [Finset.mem_filter,Finset.mem_univ, true_and, ell, e.symm_apply_apply]
        change (Sigma.mk i z ∈ K.sigma (fun k => (Finset.univ : Finset (Fin (b k))))) ↔ j < i.val
        rw [Finset.mem_sigma]
        simp [K]
    rw [← he,Finset.card_map,Finset.card_sigma]
    simp only [Finset.card_univ,Fintype.card_fin]
    exact middle_tail hL (Finset.card_pos.mpr hA)


-- Credit: @dogaozden

theorem lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n * Real.log (Real.log n) ≤ (maxEdges n : ℝ) := by
  obtain ⟨c, hc, ht⟩ := exists_buckets
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨N, M, t, u, v, hu, f, ℓ, hℓ, hcol, hn⟩ := hn
  exact hn.trans (by exact_mod_cast bucket_bound n N M t u v hu f ℓ hℓ hcol)

end Erd585

end LowerProof

/-!
上界的交换网络使用 Wang 与 Yu 的 A Solution to Erdős’s Problem on Edge-Disjoint Cycles
（2612.05410，Lemma 7.2）中偶圈开关的思路。这里在多对数度数下用定长游走连接端口，
再按度数抽样并逐层使用 Hall 定理。每个网络的所有内部顶点都由另一个网络的分层路径覆盖。
-/

/-! 随机游走核、扩张子图及混合估计改编自 lefttosolve2/open-math-agents
Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2（Apache-2.0，
@sjortiz，扩张子图部分 @justusklocke-cloud）。 -/
namespace Erdos642RandomWalkKernel

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniform mass on the neighbors of the starting vertex. -/
noncomputable def step (u v : V) : ℝ :=
  if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0

noncomputable def walkWeight : ℕ → V → V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | n + 1, u, v => ∑ x : V, step G u x * walkWeight n x v

end Erdos642RandomWalkKernel

namespace Twin
open Finset SimpleGraph Erdos642RandomWalkKernel
open scoped Sym2

structure Host {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (L : ℕ) : Prop where
  large : 10^12 ≤ L
  size : L^500 ≤ m
  log_le : Real.log m ≤ L
  deg : ∀ v, L^500 ≤ G.degree v
  reg : ∀ u v, G.degree u ≤ 100 * G.degree v
  mix : ∀ t : ℕ, L ≤ t → ∀ u v : Fin m,
    walkWeight G t u v ≤ 400 / (m : ℝ) ∧
      (((c u).val + (c v).val + t) ≡ 0 [MOD 2] →
        1 / (100 * (m : ℝ)) ≤ walkWeight G t u v)
  cut : ∀ S : Finset (Fin m), 2 * S.card ≤ m →
    (1 / (10 * (L : ℝ))) * (2 * (G.edgeSet.ncard : ℝ) / m) * S.card ≤
      ({e ∈ G.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)

end Twin

/-! 抽取、随机游走及混合引理改编自 lefttosolve2/open-math-agents，
Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.H2，Apache-2.0。
署名：@sjortiz；扩张子图抽取：@justusklocke-cloud。
本文件展开抽取接口，不依赖 OMAReductions 或上游 main。 -/
section Erdos642ExtractionFile

/-
# Erdős 642: dense bipartite expander extraction

Take a half-edge cut, use nested matchings to regularize one bipartite subgraph,
and select a minimum-size induced slice meeting a logarithmic density threshold.
The final slice retains the required average degree and expansion.

Sources: Draganić, Methuku, Munhá Correia, and Sudakov, arXiv:2306.09157,
Lemma 2.4, and Bucić et al., arXiv:1809.01468, for the nested-matching argument.
Credit: @justusklocke-cloud
-/


/- A logarithmic density threshold for extracting an expanding induced subgraph. -/

namespace Erdos642DensityIncrement

open Finset

variable {V : Type*} [DecidableEq V]

private noncomputable def threshold (N m : ℕ) : ℝ :=
  (1 + Real.log m / Real.log N) / 2

private theorem threshold_bounds {N m : ℕ} (hN : 0 < Real.log N) (hm : 0 < m) (hmN : m ≤ N) :
    1 / 2 ≤ threshold N m ∧ threshold N m ≤ 1 := by
  have hA : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have h₁ := div_nonneg (Real.log_nonneg hA) hN.le
  have h₂ : Real.log m / Real.log N ≤ 1 := (div_le_iff₀ hN).mpr
    (by simpa only [one_mul] using Real.log_le_log (show (0 : ℝ) < m by positivity) hB)
  exact ⟨by unfold threshold; linarith only [h₁], by unfold threshold; linarith only [h₂]⟩

private theorem threshold_mono {N u s : ℕ} (hN : 0 < Real.log N) (hu : 0 < u) (hus : u ≤ s) :
    threshold N u ≤ threshold N s := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hus' : (u : ℝ) ≤ s := by exact_mod_cast hus
  have he := div_le_div_of_nonneg_right (Real.log_le_log hu' hus') hN.le
  unfold threshold
  linarith only [he]

private theorem threshold_half {N u s : ℕ}
    (hN : 0 < Real.log N) (hu : 0 < u) (hus : 2 * u ≤ s) (hsN : s ≤ N) :
    threshold N u ≤ (1 - 2 * (1 / (10 * Real.log N))) * threshold N s := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hprod : (2 : ℝ) * u ≤ s := by exact_mod_cast hus
  have he := Real.log_le_log (show (0 : ℝ) < 2 * u by positivity) hprod
  rw [Real.log_mul (by norm_num) hu'.ne'] at he
  have hlog2 : (2 / 5 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith only [h]
  have hlogDiff : (2 / 5 : ℝ) ≤ Real.log s - Real.log u := by linarith only [he,hlog2]
  have hd := div_le_div_of_nonneg_right hlogDiff hN.le
  rw [sub_div] at hd
  have hgap : 2 * (1 / (10 * Real.log N)) ≤ threshold N s - threshold N u := by
    have heq : 2 * (1 / (10 * Real.log N)) = ((2 / 5) / Real.log N) / 2 := by
      field_simp
      ring
    rw [heq]
    unfold threshold
    linarith only [hd]
  have hS := (threshold_bounds hN (show 0 < s by omega) hsN).2
  have hlow := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2 * (1 / (10 * Real.log N)) by positivity)
  linarith only [hgap,hlow]

/-- A nonempty minimal set satisfying a logarithmic density threshold has
minimum degree at least half its average and the stated edge expansion. -/
theorem exists_expanding_subset (A : Finset V) (edges : Finset V → ℝ)
    (degree : Finset V → V → ℝ) (cut : Finset V → Finset V → ℝ)
    {N : ℕ} (hN : 1 ≤ Real.log N) (hAN : A.card ≤ N) (hA : A.Nonempty)
    (hEdges : 0 < edges A)
    (hOne : ∀ v, edges {v} = 0)
    (hErase : ∀ S ⊆ A, ∀ v ∈ S, edges S = edges (S.erase v) + degree S v)
    (hSplit : ∀ S ⊆ A, ∀ U ⊆ S, edges S = edges U + edges (S \ U) + cut S U)
    (hEmptyCut : ∀ S ⊆ A, cut S ∅ = 0) :
    ∃ S ⊆ A, S.Nonempty ∧
      let avg := 2 * edges S / (S.card : ℝ)
      (2 * edges A / (A.card : ℝ)) / 2 ≤ avg ∧
      (∀ v ∈ S, avg / 2 ≤ degree S v) ∧
      (∀ U ⊆ S, 2 * U.card ≤ S.card →
        (1 / (10 * Real.log N)) * avg * (U.card : ℝ) ≤ cut S U) := by
  classical
  let d := 2 * edges A / (A.card : ℝ)
  let ρ := 1 / (10 * Real.log N)
  have hL : 0 < Real.log N := by linarith only [hN]
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₂ : 0 ≤ 1 - 2 * ρ := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 10 * Real.log N by positivity)).mpr
      (show 1 ≤ (1 / 2 : ℝ) * (10 * Real.log N) by linarith only [hN])
    change ρ ≤ (1 / 2 : ℝ) at h
    linarith only [h]
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hd : 0 < d := by dsimp [d]; positivity
  let D : Finset (Finset V) := A.powerset.filter fun S =>
    S.Nonempty ∧ ((S.card : ℝ) * (threshold N S.card * d) ≤ 2 * edges S)
  have hDin : A ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),hA,?_⟩
    have h := mul_le_mul_of_nonneg_right (threshold_bounds hL hA.card_pos hAN).2 hd.le
    calc
      _ ≤ (A.card : ℝ) * d := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h) hApos.le
      _ = _ := by dsimp only [d]; field_simp
  obtain ⟨S,hSD,hMin⟩ := Finset.exists_min_image D Finset.card ⟨A,hDin⟩
  obtain ⟨hSA,hS,hST⟩ := mem_filter.mp hSD
  have hSA' := mem_powerset.mp hSA
  let avg := 2 * edges S / (S.card : ℝ)
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hS0 : 1 < S.card := by
    by_contra! h
    have hScard : S.card = 1 := Nat.le_antisymm h hS.card_pos
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hScard
    have hw := (threshold_bounds hL hS.card_pos ((card_le_card hSA').trans hAN)).1
    have hwPos : 0 < threshold N S.card := by linarith only [hw]
    have hp : 0 < (S.card : ℝ) * (threshold N S.card * d) := by positivity
    have hES : edges S = 0 := hv ▸ hOne v
    rw [hES] at hST
    linarith only [hp,hST]
  have hAvgT : threshold N S.card * d ≤ avg :=
    (le_div_iff₀ hSc).mpr (by simpa only [mul_comm] using hST)
  have hAvg : d / 2 ≤ avg := by
    have h := mul_le_mul_of_nonneg_right
      (threshold_bounds hL hS.card_pos ((card_le_card hSA').trans hAN)).1 hd.le
    exact (by linarith only [h] : d / 2 ≤ threshold N S.card * d).trans hAvgT
  have hEq : (S.card : ℝ) * avg = 2 * edges S := by dsimp [avg]; field_simp
  have hFail (T : Finset V) (hTS : T ⊆ S) (hT : T.Nonempty) (hTlt : T.card < S.card) :
      2 * edges T < (T.card : ℝ) * (threshold N T.card * d) := by
    by_contra! hb
    exact (not_le_of_gt hTlt) (hMin T (mem_filter.mpr
      ⟨mem_powerset.mpr (hTS.trans hSA'), hT, hb⟩))
  refine ⟨S,hSA',hS,hAvg,?_,?_⟩
  · intro v hv
    by_contra! hdeg
    let T := S.erase v
    have hTc : T.card = S.card - 1 := card_erase_of_mem hv
    have hT : T.Nonempty := card_pos.mp (by omega)
    have hTlt : T.card < S.card := by omega
    have hF := hFail T (erase_subset _ _) hT hTlt
    have hM := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (threshold_mono hL hT.card_pos hTlt.le) hd.le).trans hAvgT)
      (Nat.cast_nonneg T.card)
    have hTcR : (T.card : ℝ) = (S.card : ℝ) - 1 := by
      rw [hTc,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one]
    have hE := hErase S hSA' v hv
    change edges S = edges T + degree S v at hE
    rw [hTcR] at hM hF
    linarith only [hF,hM,hE,hEq,hdeg]
  · intro U hUS hUhalf
    change ρ * avg * (U.card : ℝ) ≤ cut S U
    by_cases hU : U.Nonempty
    swap
    · have hz : U = ∅ := not_nonempty_iff_eq_empty.mp hU
      rw [hz,hEmptyCut S hSA']
      simp
    by_contra! hbad
    let W := S \ U
    have hCardW : W.card = S.card - U.card := card_sdiff_of_subset hUS
    have hW : W.Nonempty := card_pos.mp (by have := hU.card_pos; omega)
    have hUlt : U.card < S.card := by have := hU.card_pos; omega
    have hWlt : W.card < S.card := by have := hU.card_pos; omega
    have hWc : (W.card : ℝ) = (S.card : ℝ) - (U.card : ℝ) := by
      rw [hCardW,Nat.cast_sub hUlt.le]
    have hUF := hFail U hUS hU hUlt
    have hWF := hFail W sdiff_subset hW hWlt
    have hWt := (mul_le_mul_of_nonneg_right (threshold_mono hL hW.card_pos hWlt.le) hd.le).trans hAvgT
    have hUt : threshold N U.card * d ≤ (1 - 2 * ρ) * avg := by
      calc
        _ ≤ ((1 - 2 * ρ) * threshold N S.card) * d :=
          mul_le_mul_of_nonneg_right (threshold_half hL hU.card_pos hUhalf
            ((card_le_card hSA').trans hAN)) hd.le
        _ = (1 - 2 * ρ) * (threshold N S.card * d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAvgT hρ₂
    have hWL := hWF.trans_le (mul_le_mul_of_nonneg_left hWt (Nat.cast_nonneg W.card))
    have hUL := hUF.trans_le (mul_le_mul_of_nonneg_left hUt (Nat.cast_nonneg U.card))
    have hSum := hSplit S hSA' U hUS
    change edges S = edges U + edges W + cut S U at hSum
    rw [hWc] at hWL
    linarith only [hWL,hUL,hSum,hEq,hbad]

end Erdos642DensityIncrement



/- Edge, boundary and degree counts for a finite induced graph. -/

namespace Erdos642InducedCounts

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def internalEdges (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset ∩ S.sym2

def degreeWithin (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

noncomputable def cutEdges (S U : Finset V) : Finset (Sym2 V) := by
  classical
  exact (internalEdges G S).filter
    (fun e => ∃ a ∈ U, ∃ b ∈ S \ U, e = s(a,b))

@[simp] theorem mk_mem_internalEdges {S : Finset V} {a b : V} :
    s(a,b) ∈ internalEdges G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  rw [internalEdges,mem_inter,mem_edgeFinset,mem_edgeSet,Finset.mk_mem_sym2_iff]

@[simp] theorem mk_mem_cutEdges {S U : Finset V} {a b : V} :
    s(a,b) ∈ cutEdges G S U ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S ∧
      ((a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U)) := by
  constructor
  · intro h
    obtain ⟨hS,x,hx,y,hy,heq⟩ := mem_filter.mp h
    obtain ⟨he,ha,hb⟩ := (mk_mem_internalEdges G).mp hS
    refine ⟨he,ha,hb,?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hx,(mem_sdiff.mp hy).2⟩
    · exact Or.inr ⟨hx,(mem_sdiff.mp hy).2⟩
  · rintro ⟨he,ha,hb,h⟩
    refine mem_filter.mpr ⟨(mk_mem_internalEdges G).mpr ⟨he,ha,hb⟩,?_⟩
    rcases h with ⟨haU,hbU⟩ | ⟨hbU,haU⟩
    · exact ⟨a,haU,b,mem_sdiff.mpr ⟨hb,hbU⟩,rfl⟩
    · exact ⟨b,hbU,a,mem_sdiff.mpr ⟨ha,haU⟩,Sym2.eq_swap⟩

@[simp] theorem internal_edges_empty : internalEdges G ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b => simp [mk_mem_internalEdges]

@[simp] theorem internal_edges_singleton (v : V) : internalEdges G {v} = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    simp only [mk_mem_internalEdges,mem_singleton,notMem_empty,iff_false]
    rintro ⟨he,rfl,rfl⟩
    exact G.ne_of_adj he rfl

@[simp] theorem cut_edges_empty (S : Finset V) : cutEdges G S ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b => simp [mk_mem_cutEdges]

theorem internal_edges_split {S U : Finset V} (hU : U ⊆ S) :
    internalEdges G S = (internalEdges G U ∪ internalEdges G (S \ U)) ∪ cutEdges G S U := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    have ha : a ∈ U → a ∈ S := fun hm => hU hm
    have hb : b ∈ U → b ∈ S := fun hm => hU hm
    simp only [mk_mem_internalEdges,mk_mem_cutEdges,mem_union,mem_sdiff]
    tauto

theorem card_internalEdges_split {S U : Finset V} (hU : U ⊆ S) :
    (internalEdges G S).card =
      (internalEdges G U).card + (internalEdges G (S \ U)).card + (cutEdges G S U).card := by
  classical
  have hUD : Disjoint (internalEdges G U) (internalEdges G (S \ U)) := by
    rw [Finset.disjoint_left]
    intro e hA hB
    induction e using Sym2.inductionOn with
    | hf a b =>
      exact (mem_sdiff.mp ((mk_mem_internalEdges G).mp hB).2.1).2 ((mk_mem_internalEdges G).mp hA).2.1
  have hCut : Disjoint (internalEdges G U ∪ internalEdges G (S \ U)) (cutEdges G S U) := by
    rw [Finset.disjoint_left]
    intro e hA hB
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [mem_union,mk_mem_internalEdges,mem_sdiff] at hA
      simp only [mk_mem_cutEdges] at hB
      tauto
  rw [internal_edges_split G hU,card_union_of_disjoint hCut,card_union_of_disjoint hUD]

theorem cut_edges_singleton {S : Finset V} {v : V} (hv : v ∈ S) :
    cutEdges G S {v} = (G.neighborFinset v ∩ S).map (Sym2.mkEmbedding v) := by
  ext e
  constructor
  · intro h
    obtain ⟨hS,x,hx,y,hy,rfl⟩ := mem_filter.mp h
    rw [mem_singleton] at hx
    subst x
    have hadj := ((mk_mem_internalEdges G).mp hS).1
    exact mem_map.mpr ⟨y,mem_inter.mpr ⟨(mem_neighborFinset G v y).mpr hadj,(mem_sdiff.mp hy).1⟩,rfl⟩
  · intro he
    obtain ⟨y,hy,rfl⟩ := mem_map.mp he
    obtain ⟨hyG,hyS⟩ := mem_inter.mp hy
    have hadj := (mem_neighborFinset G v y).mp hyG
    exact (mk_mem_cutEdges G).mpr ⟨hadj,hv,hyS,Or.inl
      ⟨mem_singleton_self _, by simpa only [mem_singleton] using G.ne_of_adj hadj |>.symm⟩⟩

theorem card_internalEdges_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    (internalEdges G S).card = (internalEdges G (S.erase v)).card + degreeWithin G S v := by
  have h := card_internalEdges_split G (singleton_subset_iff.mpr hv)
  rw [internal_edges_singleton,card_empty,zero_add,cut_edges_singleton G hv,card_map,
    sdiff_singleton_eq_erase] at h
  exact h

theorem card_induced_edges (S : Finset V) :
    ((G.induce (S : Set V)).edgeFinset).card = (internalEdges G S).card := by
  have h := congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (G := G) (s := (S : Set V)))
  simp only [card_map,Finset.toFinset_coe] at h
  change _ = (internalEdges G S).card at h
  convert h using 2
  ext e
  simp only [mem_edgeFinset]

theorem degree_induced (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = degreeWithin G S v.val := by
  have h := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (G := G) (s := (S : Set V)) v)
  simp only [card_map,Finset.toFinset_coe] at h
  change _ = degreeWithin G S v.val at h
  rw [← card_neighborFinset_eq_degree]
  convert h using 2
  ext x
  simp only [mem_neighborFinset]

theorem degree_within_le (S : Finset V) (v : V) : degreeWithin G S v ≤ G.degree v :=
  (card_le_card inter_subset_left).trans_eq (card_neighborFinset_eq_degree G v)

end Erdos642InducedCounts



/- Nested matchings for the regularization lemma of Bucić, Kwan, Pokrovskiy,
Sudakov, Tran and Wagner. -/

namespace Erdos642AlmostRegular

open Finset

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def row (F : Finset (X × Y)) (x : X) : Finset Y :=
  (F.filter (fun e => e.1 = x)).image Prod.snd

def columns (F : Finset (X × Y)) (S : Finset X) : Finset Y :=
  S.biUnion (row F)

@[simp] theorem mem_row {F : Finset (X × Y)} {x : X} {y : Y} :
    y ∈ row F x ↔ (x, y) ∈ F := by
  simp only [row, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨x, y, ⟨h, rfl⟩, rfl⟩

@[simp] theorem mem_columns {F : Finset (X × Y)} {S : Finset X} {y : Y} :
    y ∈ columns F S ↔ ∃ x ∈ S, (x, y) ∈ F := by
  simp [columns]

theorem columns_mono {F G : Finset (X × Y)} {S T : Finset X}
    (hG : G ⊆ F) (hS : S ⊆ T) : columns G S ⊆ columns F T := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_columns.mp hy
  exact mem_columns.mpr ⟨x, hS hx, hG hxy⟩

/-- A single matching between its two endpoint sets. -/
structure MatchingLayer (X Y : Type*) where
  left : Finset X
  right : Finset Y
  matching : left ≃ right

def MatchingLayer.edges (M : MatchingLayer X Y) : Finset (X × Y) :=
  M.left.attach.image (fun x => (x.1, (M.matching x).1))

theorem MatchingLayer.pair_mem_edges (M : MatchingLayer X Y) (x : M.left) :
    (x.1, (M.matching x).1) ∈ M.edges := mem_image_of_mem _ (mem_attach _ _)

theorem MatchingLayer.edge_ends (M : MatchingLayer X Y) {x : X} {y : Y} (h : (x, y) ∈ M.edges) :
    x ∈ M.left ∧ y ∈ M.right := by
  obtain ⟨a, _, he⟩ := mem_image.mp h
  have hx : a.1 = x := congrArg Prod.fst he
  have hy : (M.matching a).1 = y := congrArg Prod.snd he
  exact ⟨hx ▸ a.2, hy ▸ (M.matching a).2⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem MatchingLayer.card_eq (M : MatchingLayer X Y) : M.left.card = M.right.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr M.matching

theorem MatchingLayer.existsUnique_left (M : MatchingLayer X Y) {x : X} (hx : x ∈ M.left) :
    ∃! y, (x, y) ∈ M.edges := by
  refine ⟨(M.matching ⟨x, hx⟩).1, M.pair_mem_edges ⟨x, hx⟩, ?_⟩
  intro y hy
  obtain ⟨a, _, ha⟩ := mem_image.mp hy
  have hax : a = ⟨x, hx⟩ := Subtype.ext (congrArg Prod.fst ha)
  exact (congrArg Prod.snd ha).symm.trans (congrArg (fun a => (M.matching a).1) hax)

theorem MatchingLayer.existsUnique_right (M : MatchingLayer X Y) {y : Y} (hy : y ∈ M.right) :
    ∃! x, (x, y) ∈ M.edges := by
  let b : M.right := ⟨y, hy⟩
  let a := M.matching.symm b
  have hab : M.matching a = b := M.matching.apply_symm_apply _
  have hEdge : (a.1, y) ∈ M.edges := by
    simpa only [hab] using M.pair_mem_edges a
  refine ⟨a.1, hEdge, ?_⟩
  intro x hx
  obtain ⟨u, _, hu⟩ := mem_image.mp hx
  have hMa : M.matching u = M.matching a :=
    (Subtype.ext (congrArg Prod.snd hu)).trans hab.symm
  exact (congrArg Prod.fst hu).symm.trans (congrArg Subtype.val (M.matching.injective hMa))

private theorem MatchingLayer.right_subset_columns {F : Finset (X × Y)} {S : Finset X}
    (M : MatchingLayer X Y) (hM : M.edges ⊆ F) (hS : M.left ⊆ S) :
    M.right ⊆ columns F S := by
  intro y hy
  obtain ⟨x, hx, _⟩ := M.existsUnique_right hy
  exact mem_columns.mpr ⟨x, hS (M.edge_ends hx).1, hM hx⟩

private theorem MatchingLayer.row_card_le_one (M : MatchingLayer X Y) (x : X) :
    (row M.edges x).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have hax := mem_row.mp ha
  have hbx := mem_row.mp hb
  obtain ⟨y, _, hy⟩ := M.existsUnique_left (M.edge_ends hax).1
  exact (hy a hax).trans (hy b hbx).symm

private theorem card_row_le_sdiff_add_one (F : Finset (X × Y)) (M : MatchingLayer X Y) (x : X) :
    (row F x).card ≤ (row (F \ M.edges) x).card + 1 := by
  classical
  have hsub : row F x ⊆ row (F \ M.edges) x ∪ row M.edges x := by
    intro y hy
    by_cases he : (x, y) ∈ M.edges
    · exact mem_union_right _ (mem_row.mpr he)
    · exact mem_union_left _ (mem_row.mpr (mem_sdiff.mpr ⟨mem_row.mp hy, he⟩))
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (M.row_card_le_one x) _)

/-- A smallest nonexpanding row family has a perfect matching to its neighborhood. -/
theorem exists_matching_layer (F : Finset (X × Y)) (S : Finset X)
    (hS : S.Nonempty) (hpos : ∀ x ∈ S, (row F x).Nonempty)
    (hbal : (columns F S).card ≤ S.card) :
    ∃ M : MatchingLayer X Y, M.left ⊆ S ∧ M.left.Nonempty ∧
      M.right = columns F M.left ∧ M.edges ⊆ F := by
  classical
  let family := S.powerset.filter (fun T => T.Nonempty ∧ (columns F T).card ≤ T.card)
  have hfamily : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hS, hbal⟩
  obtain ⟨T, hT, hMin⟩ := exists_min_image family card ⟨S, hfamily⟩
  obtain ⟨hTS, hTne, hTbal⟩ := mem_filter.mp hT
  have hTS := mem_powerset.mp hTS
  obtain ⟨a, ha⟩ := hTne
  have hNTpos : 0 < (columns F T).card := by
    obtain ⟨b, hb⟩ := hpos a (hTS ha)
    exact card_pos.mpr ⟨b, mem_columns.mpr ⟨a, ha, mem_row.mp hb⟩⟩
  have hTcard : (columns F T).card = T.card := by
    apply le_antisymm hTbal
    by_contra! hlt
    let U := T.erase a
    have hcard : U.card = T.card - 1 := card_erase_of_mem ha
    have hUne : U.Nonempty := card_pos.mp (by omega)
    have hUT : U ⊆ T := erase_subset _ _
    have hNU := card_le_card (columns_mono (F := F) Subset.rfl hUT)
    have hUbal : (columns F U).card ≤ U.card := by omega
    have hUF : U ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr (hUT.trans hTS), hUne, hUbal⟩
    have hmin := hMin U hUF
    omega
  have hHall (U : Finset X) (hUT : U ⊆ T) : U.card ≤ (columns F U).card := by
    by_contra! hcontra
    have hUne : U.Nonempty := card_pos.mp (by omega)
    have hUF : U ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr (hUT.trans hTS), hUne, hcontra.le⟩
    have hEq : U = T := eq_of_subset_of_card_le hUT (hMin U hUF)
    subst U
    exact (not_lt_of_ge hTcard.ge) hcontra
  obtain ⟨f, hf, hfr⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun x : T => row F x.1)).mp
    (by
      intro U
      let I : T ↪ X := Function.Embedding.subtype _
      have hUT : U.map I ⊆ T := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact a.2
      have hC : columns F (U.map I) = U.biUnion (fun x : T => row F x.1) := by
        ext y
        simp only [mem_columns, mem_map, mem_biUnion, mem_row]
        constructor
        · rintro ⟨x, ⟨a, ha, he⟩, hx⟩
          change a.1 = x at he
          subst x
          exact ⟨a, ha, hx⟩
        · rintro ⟨a, ha, h⟩
          exact ⟨a.1, ⟨a, ha, rfl⟩, h⟩
      simpa only [card_map, hC] using hHall _ hUT)
  have hfr' (x : T) : f x ∈ columns F T := mem_columns.mpr ⟨x.1, x.2, mem_row.mp (hfr x)⟩
  let f' (x : T) : columns F T := ⟨f x, hfr' x⟩
  have hfinj : Function.Injective f' := fun _ _ he => hf (congrArg Subtype.val he)
  have hfsurj : Function.Surjective f' := by
    have hCard : Fintype.card T = Fintype.card (columns F T) := by
      simp only [Fintype.card_coe]
      exact le_antisymm (hHall T Subset.rfl) hTbal
    exact (Fintype.bijective_iff_injective_and_card f').mpr ⟨hfinj, hCard⟩ |>.2
  let M : MatchingLayer X Y := ⟨T, columns F T, Equiv.ofBijective f' ⟨hfinj, hfsurj⟩⟩
  refine ⟨M, hTS, ⟨a, ha⟩, rfl, ?_⟩
  intro p hp
  obtain ⟨x, _, rfl⟩ := mem_image.mp hp
  exact mem_row.mp (hfr x)

/-- Starting from a nonempty row family whose neighborhood is no larger,
iterate the Hall step and remove each matching before choosing the next. -/
theorem exists_nested_matchings (F : Finset (X × Y)) (S : Finset X) (δ : ℕ)
    (hS : S.Nonempty) (hdeg : ∀ x ∈ S, δ ≤ (row F x).card)
    (hbal : (columns F S).card ≤ S.card) :
    ∃ M : Fin δ → MatchingLayer X Y,
      (∀ i, (M i).left ⊆ S ∧ (M i).left.Nonempty ∧ (M i).edges ⊆ F) ∧
      ∀ i j, i < j → (M j).left ⊆ (M i).left ∧
        (M j).right ⊆ (M i).right ∧ Disjoint (M i).edges (M j).edges := by
  classical
  induction δ generalizing F S with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨M, hMS, hMpos, hMright, hMF⟩ := exists_matching_layer F S hS
      (fun x hx => card_pos.mp (by have h := hdeg x hx; omega)) hbal
    have hdegs (x : X) (hx : x ∈ M.left) : k ≤ (row (F \ M.edges) x).card := by
      have ha := hdeg x (hMS hx)
      have hb := card_row_le_sdiff_add_one F M x
      omega
    have hbal' : (columns (F \ M.edges) M.left).card ≤ M.left.card := by
      rw [M.card_eq, hMright]
      exact card_le_card (columns_mono sdiff_subset Subset.rfl)
    obtain ⟨L, hL, hnest⟩ := ih (F \ M.edges) M.left hMpos hdegs hbal'
    refine ⟨Fin.cases M L, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun u => ?_) i
      · simpa only [Fin.cases_zero] using And.intro hMS (And.intro hMpos hMF)
      · simp only [Fin.cases_succ]
        exact ⟨(hL u).1.trans hMS, (hL u).2.1, (hL u).2.2.trans sdiff_subset⟩
    · intro i j hij
      have casesIndex (i : Fin (k + 1)) : i = 0 ∨ ∃ u : Fin k, i = u.succ :=
        Fin.cases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) i
      rcases casesIndex i with rfl | ⟨u, rfl⟩ <;> rcases casesIndex j with rfl | ⟨v, rfl⟩
      · exact (lt_irrefl _ hij).elim
      · simp only [Fin.cases_zero, Fin.cases_succ]
        have hR := (L v).right_subset_columns (hL v).2.2 (hL v).1
        rw [hMright]
        refine ⟨(hL v).1, hR.trans (columns_mono sdiff_subset Subset.rfl), ?_⟩
        exact disjoint_left.mpr (fun e he hL' => (mem_sdiff.mp ((hL v).2.2 hL')).2 he)
      · exact (Fin.not_lt_zero _ hij).elim
      · simpa only [Fin.cases_succ] using hnest u v (Fin.succ_lt_succ_iff.mp hij)

/-- A list of positive neighborhood sizes bounded by N cannot decay by a factor
of more than two at every one of k prescribed steps when N < 2^k. -/
theorem exists_dyadic_window {δ N k s : ℕ} (a : Fin δ → ℕ)
    (hpos : ∀ i, 0 < a i) (hbound : ∀ i, a i ≤ N)
    (hk : k * s < δ) (hN : N < 2 ^ k) :
    ∃ p q : Fin δ, q.val = p.val + s ∧ a p ≤ 2 * a q := by
  classical
  let b (j : ℕ) : ℕ := if h : j * s < δ then a ⟨j * s, h⟩ else 0
  have hb (j : ℕ) (hj : j ≤ k) : j * s < δ :=
    (Nat.mul_le_mul_right s hj).trans_lt hk
  have h0 : b 0 ≤ N := by simpa only [b, dif_pos (hb 0 (by omega))] using hbound ⟨_, hb 0 (by omega)⟩
  have h1 : 1 ≤ b k := by simpa only [b, dif_pos hk] using Nat.succ_le_of_lt (hpos ⟨k * s, hk⟩)
  by_contra! hfail
  have hdecay (j : ℕ) (hj : j < k) : 2 * b (j + 1) ≤ b j := by
    have hj' := hb j hj.le
    have hnext := hb (j + 1) (by omega)
    have hs : (j + 1) * s = j * s + s := by rw [Nat.add_mul, Nat.one_mul]
    simpa only [b, dif_pos hj', dif_pos hnext] using
      (hfail ⟨j * s, hj'⟩ ⟨(j + 1) * s, hnext⟩ hs).le
  have hind (j : ℕ) (hj : j ≤ k) : 2 ^ j * b j ≤ b 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (hdecay j (by omega))).trans (ih (by omega))
  have hpow : 2 ^ k ≤ b 0 :=
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ k) h1 : 2 ^ k ≤ 2 ^ k * b k).trans
      (hind k le_rfl)
  omega

def column (F : Finset (X × Y)) (y : Y) : Finset X :=
  (F.filter (fun e => e.2 = y)).image Prod.fst

@[simp] theorem mem_column {F : Finset (X × Y)} {x : X} {y : Y} :
    x ∈ column F y ↔ (x, y) ∈ F := by
  simp only [column, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨x, y, ⟨h, rfl⟩, rfl⟩

/-- Form a bounded-degree bipartite graph by retaining the right endpoint set
of the last matching in a consecutive block. -/
theorem exists_matching_window_graph {δ : ℕ} {F : Finset (X × Y)} {S : Finset X}
    (M : Fin δ → MatchingLayer X Y)
    (hM : ∀ i, (M i).left ⊆ S ∧ (M i).left.Nonempty ∧ (M i).edges ⊆ F)
    (hnest : ∀ i j, i < j → (M j).left ⊆ (M i).left ∧
      (M j).right ⊆ (M i).right ∧ Disjoint (M i).edges (M j).edges)
    (p q : Fin δ) (hpq : p ≤ q) (hsmall : (M p).right.card ≤ 2 * (M q).right.card) :
    ∃ L : Finset X, ∃ R : Finset Y, ∃ E : Finset (X × Y),
      L ⊆ S ∧ L.Nonempty ∧ R.Nonempty ∧ E ⊆ F ∧ E ⊆ L ×ˢ R ∧ L.card ≤ 2 * R.card ∧
      E.card = (q.val + 1 - p.val) * R.card ∧
      (∀ x, (row E x).card ≤ q.val + 1 - p.val) ∧
      ∀ y ∈ R, (column E y).card = q.val + 1 - p.val := by
  classical
  let L := (M p).left
  let R := (M q).right
  let J := Finset.Icc p q
  let parts (i : Fin δ) := (M i).edges.filter fun e => e.2 ∈ R
  let E := J.biUnion parts
  have hJ : J.card = q.val + 1 - p.val := Fin.card_Icc _ _
  have hleft (i : Fin δ) (hi : i ∈ J) : (M i).left ⊆ L := by
    rcases lt_or_eq_of_le (mem_Icc.mp hi).1 with h | rfl
    · exact (hnest _ _ h).1
    · exact Subset.rfl
  have hright (i : Fin δ) (hi : i ∈ J) : R ⊆ (M i).right := by
    rcases lt_or_eq_of_le (mem_Icc.mp hi).2 with h | rfl
    · exact (hnest _ _ h).2.1
    · exact Subset.rfl
  have hR : R.Nonempty := card_pos.mp (by
    change 0 < (M q).right.card
    rw [← (M q).card_eq]
    exact (hM q).2.1.card_pos)
  have hEF : E ⊆ F := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact (hM i).2.2 (mem_filter.mp hi).1
  have hELR : E ⊆ L ×ˢ R := by
    rintro ⟨x, y⟩ he
    obtain ⟨i, hI, hi⟩ := mem_biUnion.mp he
    have h := mem_filter.mp hi
    exact mem_product.mpr ⟨hleft i hI ((M i).edge_ends h.1).1, h.2⟩
  have hRows (x : X) : (row E x).card ≤ J.card := by
    have hE : row E x = J.biUnion (fun i => row (parts i) x) := by
      ext y
      simp only [E, mem_row, mem_biUnion]
    rw [hE]
    have hsingle (i : Fin δ) (_ : i ∈ J) : (row (parts i) x).card ≤ 1 := by
      have hsub : row (parts i) x ⊆ row (M i).edges x := by
        intro y hy
        exact mem_row.mpr (mem_filter.mp (mem_row.mp hy)).1
      exact (card_le_card hsub).trans ((M i).row_card_le_one x)
    simpa only [Nat.mul_one] using card_biUnion_le_card_mul J _ 1 hsingle
  have hCols (y : Y) (hy : y ∈ R) : (column E y).card = J.card := by
    have hE : column E y = J.biUnion (fun i => column (parts i) y) := by
      ext x
      simp only [E, mem_column, mem_biUnion]
    have hOne (i : Fin δ) (hi : i ∈ J) : (column (parts i) y).card = 1 := by
      obtain ⟨x, hx, hUnique⟩ := (M i).existsUnique_right (hright i hi hy)
      apply card_eq_one.mpr
      refine ⟨x, ?_⟩
      ext u
      constructor
      · intro hu
        exact mem_singleton.mpr (hUnique u (mem_filter.mp (mem_column.mp hu)).1)
      · intro hu
        have hux := mem_singleton.mp hu
        subst u
        exact mem_column.mpr (mem_filter.mpr ⟨hx, hy⟩)
    have hDis : (J : Set (Fin δ)).PairwiseDisjoint (fun i => column (parts i) y) := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro x hx hz
      have hi := (mem_filter.mp (mem_column.mp hx)).1
      have hj := (mem_filter.mp (mem_column.mp hz)).1
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_left.mp (hnest i j h).2.2 hi hj
      · exact disjoint_left.mp (hnest j i h).2.2 hj hi
    rw [hE, card_biUnion hDis]
    calc
      (∑ i ∈ J, (column (parts i) y).card) = ∑ _i ∈ J, 1 := sum_congr rfl hOne
      _ = J.card := by simp
  have hEdgeCount : E.card = J.card * R.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := R)
      (fun e he => (mem_product.mp (hELR he)).2)]
    calc
      (∑ y ∈ R, (E.filter (fun e => e.2 = y)).card) = ∑ _y ∈ R, J.card := by
        apply sum_congr rfl
        intro y hy
        rw [← hCols y hy]
        unfold column
        symm
        apply card_image_of_injOn
        intro e he f hf hef
        exact Prod.ext hef ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨L, R, E, (hM p).1, (hM p).2.1, hR, hEF, hELR, ?_, ?_, ?_, ?_⟩
  · exact (M p).card_eq.le.trans hsmall
  · rwa [← hJ]
  · simpa only [← hJ] using hRows
  · simpa only [← hJ] using hCols

/-- The number of consecutive matchings kept by the dyadic argument. -/
def windowWidth (N δ : ℕ) : ℕ :=
  (δ - 1) / (Nat.log 2 N + 1) + 1

/-- The combinatorial part of regularization. The retained edge set has
maximum degree at most the block width and average degree at least two thirds
of the block width. -/
theorem exists_bounded_degree_block (F : Finset (X × Y)) (S : Finset X) (N δ : ℕ)
    (hS : S.Nonempty) (hδ : 0 < δ) (hdeg : ∀ x ∈ S, δ ≤ (row F x).card)
    (hbal : (columns F S).card ≤ S.card) (hN : (columns F S).card ≤ N) :
    ∃ L : Finset X, ∃ R : Finset Y, ∃ E : Finset (X × Y),
      L ⊆ S ∧ R ⊆ columns F S ∧ L.Nonempty ∧ R.Nonempty ∧
      E ⊆ F ∧ E ⊆ L ×ˢ R ∧ L.card ≤ 2 * R.card ∧
      E.card = windowWidth N δ * R.card ∧
      (∀ x, (row E x).card ≤ windowWidth N δ) ∧
      ∀ y ∈ R, (column E y).card = windowWidth N δ := by
  obtain ⟨M, hM, hnest⟩ := exists_nested_matchings F S δ hS hdeg hbal
  let k := Nat.log 2 N + 1
  let s := (δ - 1) / k
  have hks : k * s < δ := by
    have h := Nat.div_mul_le_self (δ - 1) k
    change k * ((δ - 1) / k) < δ
    rw [Nat.mul_comm]
    omega
  have hpow : N < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) N
  have hR (i : Fin δ) : (M i).right ⊆ columns F S :=
    (M i).right_subset_columns (hM i).2.2 (hM i).1
  have hpos (i : Fin δ) : 0 < (M i).right.card := by
    rw [← (M i).card_eq]
    exact (hM i).2.1.card_pos
  obtain ⟨p, q, hq, hRatio⟩ := exists_dyadic_window (fun i => (M i).right.card)
    hpos (fun i => (card_le_card (hR i)).trans hN) hks hpow
  have hpq : p ≤ q := by
    change p.val ≤ q.val
    rw [hq]
    exact Nat.le_add_right _ _
  have hwidth : q.val + 1 - p.val = windowWidth N δ := by
    change q.val + 1 - p.val = s + 1
    rw [hq, Nat.add_assoc, Nat.add_sub_cancel_left]
  -- The explicit witnesses of the matching-window proof are retained
  -- through its endpoint subset conclusions.
  obtain ⟨L, R, E, hLS, hLne, hRne, hEF, hELR, hRatio', hCount, hRow, hCol⟩ :=
    exists_matching_window_graph M hM hnest p q hpq hRatio
  have hRC : R ⊆ columns F S := by
    intro y hy
    have hcol := hCol y hy
    have hpos : 0 < (column E y).card := by
      rw [hcol, hwidth]
      exact Nat.succ_pos _
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hxy := mem_column.mp hx
    exact mem_columns.mpr ⟨x, hLS (mem_product.mp (hELR hxy)).1, hEF hxy⟩
  rw [hwidth] at hCount hRow hCol
  exact ⟨L, R, E, hLS, hRC, hLne, hRne, hEF, hELR, hRatio', hCount, hRow, hCol⟩

/-- Delete low-degree vertices while preserving density, by taking a
cardinality-minimal vertex set with the original edge-to-vertex ratio. -/
theorem exists_min_degree_subset {V : Type*} [DecidableEq V] (A : Finset V)
    (edges : Finset V → ℝ) (degree : Finset V → V → ℝ) (hA : A.Nonempty)
    (hZero : edges ∅ = 0)
    (hErase : ∀ S ⊆ A, ∀ v ∈ S, edges S = edges (S.erase v) + degree S v) :
    ∃ S ⊆ A, S.Nonempty ∧ edges A / (A.card : ℝ) ≤ edges S / (S.card : ℝ) ∧
      ∀ v ∈ S, edges A / (A.card : ℝ) ≤ degree S v := by
  classical
  let d := edges A / (A.card : ℝ)
  let family := A.powerset.filter fun S => S.Nonempty ∧ d * (S.card : ℝ) ≤ edges S
  have hAcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAfam : A ∈ family := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, hA, le_of_eq (div_mul_cancel₀ _ hAcard.ne')⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image family card ⟨A, hAfam⟩
  obtain ⟨hSA, hSne, hSd⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hSA
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  refine ⟨S, hsub, hSne, (le_div_iff₀ hScard).mpr hSd, ?_⟩
  intro v hv
  let T := S.erase v
  have hTle : edges T ≤ d * (T.card : ℝ) := by
    by_cases hT : T.Nonempty
    · by_contra! hb
      have hTsub : T ⊆ A := (erase_subset _ _).trans hsub
      have hTfam : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr hTsub, hT, hb.le⟩
      exact (not_le_of_gt (card_erase_lt_of_mem hv)) (hmin T hTfam)
    · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hT
      simp [he, hZero]
  have hc : (S.card : ℝ) = (T.card : ℝ) + 1 := by
    exact_mod_cast (card_erase_add_one hv).symm
  have h := hErase S hsub v hv
  change d ≤ degree S v
  rw [hc, mul_add, mul_one] at hSd
  linarith only [h, hSd, hTle]

/-- Convert the dyadic width to the natural logarithm used in DMMS24. -/
theorem windowWidth_log_bound {N δ : ℕ} (hN : 2 ≤ Real.log N) (hδ : 0 < δ) :
    (δ : ℝ) / ((5 / 2) * Real.log N) ≤ (windowWidth N δ : ℝ) := by
  have hNne : N ≠ 0 := by
    intro he
    norm_num [he] at hN
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hNne
  have hln := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N by positivity) hpow
  rw [Real.log_pow] at hln
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    convert h using 1; norm_num
  have hNlog : (Nat.log 2 N : ℝ) * (1 / 2) ≤ Real.log N :=
    (mul_le_mul_of_nonneg_left hln2 (by positivity)).trans hln
  have hk : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (5 / 2) * Real.log N := by
    push_cast
    linarith only [hNlog, hN]
  let k := Nat.log 2 N + 1
  have hkpos : 0 < k := Nat.succ_pos _
  have hDiv : δ - 1 < windowWidth N δ * k := by
    exact (Nat.div_lt_iff_lt_mul hkpos).mp (Nat.lt_succ_self ((δ - 1) / k))
  have hNat : δ ≤ k * windowWidth N δ := by
    rw [Nat.mul_comm]
    omega
  have hReal : (δ : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (windowWidth N δ : ℝ) := by
    exact_mod_cast hNat
  apply (div_le_iff₀ (show (0 : ℝ) < (5 / 2) * Real.log N by linarith)).mpr
  calc
    _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (windowWidth N δ : ℝ) := hReal
    _ ≤ ((5 / 2) * Real.log N) * (windowWidth N δ : ℝ) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := mul_comm _ _

end Erdos642AlmostRegular


/- Almost-regular subgraphs of bipartite graphs, using the nested-matching proof. -/

namespace Erdos642Regularization

open Finset SimpleGraph Erdos642AlmostRegular Erdos642InducedCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private def oriented (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V) :
    Finset (V × V) := (L ×ˢ R).filter (fun p => G.Adj p.1 p.2)

private theorem row_oriented {G : SimpleGraph V} [DecidableRel G.Adj] {L R : Finset V}
    {x : V} (hx : x ∈ L) : row (oriented G L R) x = G.neighborFinset x ∩ R := by
  ext y
  simp [oriented, hx, and_comm]

private def ofOriented (E : Finset (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x, y) ∈ E)

private instance (E : Finset (V × V)) : DecidableRel (ofOriented E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ ((_, _) ∈ E ∨ (_, _) ∈ E)))

omit [Fintype V] [DecidableEq V] in
private theorem ofOriented_adj {E : Finset (V × V)} {x y : V} :
    (ofOriented E).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E) := Iff.rfl

omit [Fintype V] [DecidableEq V] in
private theorem ofOriented_le {E : Finset (V × V)} {G : SimpleGraph V}
    (h : ∀ p ∈ E, G.Adj p.1 p.2) : ofOriented E ≤ G := by
  intro x y ha
  rcases (ofOriented_adj.mp ha).2 with he | he
  · exact h (x, y) he
  · exact (h (y, x) he).symm

omit [Fintype V] [DecidableEq V] in
private theorem ofOriented_isBipartiteWith {E : Finset (V × V)} {L R : Finset V}
    (hLR : Disjoint L R) (hE : E ⊆ L ×ˢ R) :
    (ofOriented E).IsBipartiteWith (L : Set V) (R : Set V) := by
  refine ⟨Finset.disjoint_coe.mpr hLR, ?_⟩
  intro x y h
  rcases (ofOriented_adj.mp h).2 with he | he
  · exact Or.inl (mem_product.mp (hE he))
  · exact Or.inr ⟨(mem_product.mp (hE he)).2, (mem_product.mp (hE he)).1⟩

private theorem ofOriented_neighbors_left {E : Finset (V × V)} {L R : Finset V}
    (hLR : Disjoint L R) (hE : E ⊆ L ×ˢ R) {x : V} (hx : x ∈ L) :
    (ofOriented E).neighborFinset x = row E x := by
  ext y
  rw [mem_neighborFinset, mem_row, ofOriented_adj]
  constructor
  · rintro ⟨_, he | he⟩
    · exact he
    · exact (disjoint_left.mp hLR hx (mem_product.mp (hE he)).2).elim
  · intro h
    have hy := (mem_product.mp (hE h)).2
    exact ⟨fun hxy => disjoint_left.mp hLR hx (hxy.symm ▸ hy), Or.inl h⟩

private theorem ofOriented_neighbors_right {E : Finset (V × V)} {L R : Finset V}
    (hLR : Disjoint L R) (hE : E ⊆ L ×ˢ R) {y : V} (hy : y ∈ R) :
    (ofOriented E).neighborFinset y = column E y := by
  ext x
  rw [mem_neighborFinset, mem_column, ofOriented_adj]
  constructor
  · rintro ⟨_, he | he⟩
    · exact (disjoint_left.mp hLR (mem_product.mp (hE he)).1 hy).elim
    · exact he
  · intro h
    have hx := (mem_product.mp (hE h)).1
    exact ⟨fun hyx => disjoint_left.mp hLR hx (hyx ▸ hy), Or.inr h⟩

private theorem ofOriented_internalEdges_card {E : Finset (V × V)} {L R : Finset V}
    (hLR : Disjoint L R) (hE : E ⊆ L ×ˢ R) :
    (Erdos642InducedCounts.internalEdges (ofOriented E) (L ∪ R)).card = E.card := by
  let f (p : V × V) := s(p.1, p.2)
  have hEq : Erdos642InducedCounts.internalEdges (ofOriented E) (L ∪ R) = E.image f := by
    ext e
    induction e using Sym2.inductionOn with
    | hf x y =>
      rw [mk_mem_internalEdges, ofOriented_adj]
      constructor
      · rintro ⟨⟨_, he | he⟩, _, _⟩
        · exact mem_image.mpr ⟨(x, y), he, rfl⟩
        · exact mem_image.mpr ⟨(y, x), he, Sym2.eq_swap⟩
      · intro h
        obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp h
        obtain ⟨hL, hR⟩ := mem_product.mp (hE huv)
        have hne : u ≠ v := fun he => disjoint_left.mp hLR hL (he.symm ▸ hR)
        change s(u, v) = s(x, y) at he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hne, Or.inl huv⟩, mem_union_left _ hL, mem_union_right _ hR⟩
        · exact ⟨⟨hne.symm, Or.inr huv⟩, mem_union_right _ hR, mem_union_left _ hL⟩
  rw [hEq]
  apply card_image_of_injOn
  rintro ⟨a, b⟩ hab ⟨x, y⟩ hxy he
  change s(a, b) = s(x, y) at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (disjoint_left.mp hLR (mem_product.mp (hE hab)).1 (mem_product.mp (hE hxy)).2).elim

/-- The density-preserving minimum-degree trim for an induced finite graph. -/
theorem trim_min_degree (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : A.Nonempty) :
    ∃ S ⊆ A, S.Nonempty ∧
      ((Erdos642InducedCounts.internalEdges G A).card : ℝ) / A.card ≤ ((Erdos642InducedCounts.internalEdges G S).card : ℝ) / S.card ∧
      ∀ x ∈ S, ((Erdos642InducedCounts.internalEdges G A).card : ℝ) / A.card ≤ degreeWithin G S x := by
  apply exists_min_degree_subset A (fun S => ((Erdos642InducedCounts.internalEdges G S).card : ℝ))
    (fun S x => (degreeWithin G S x : ℝ)) hA (by simp)
  intro S _ x hx
  exact_mod_cast card_internalEdges_erase G hx

private theorem regular_core_of_parts
    (G : SimpleGraph V) [DecidableRel G.Adj] (S L R : Finset V) (N δ : ℕ)
    (hLS : L ⊆ S) (hRS : R ⊆ S) (hLR : Disjoint L R) (hL : L.Nonempty)
    (hbal : R.card ≤ L.card) (hN : S.card ≤ N) (hδ : 0 < δ)
    (hNbr : ∀ x ∈ L, G.neighborFinset x ∩ S ⊆ R)
    (hdeg : ∀ x ∈ S, δ ≤ degreeWithin G S x) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), ∃ U ⊆ S, U.Nonempty ∧
      K ≤ G ∧ K.IsBipartite ∧
      (windowWidth N δ : ℝ) / 3 ≤ ((Erdos642InducedCounts.internalEdges K U).card : ℝ) / U.card ∧
      (∀ x ∈ U, (windowWidth N δ : ℝ) / 3 ≤ degreeWithin K U x) ∧
      ∀ x ∈ U, degreeWithin K U x ≤ windowWidth N δ := by
  classical
  let F := oriented G L R
  have hrows (x : V) (hx : x ∈ L) : row F x = G.neighborFinset x ∩ S := by
    rw [row_oriented hx]
    apply Subset.antisymm
    · exact inter_subset_inter Subset.rfl hRS
    · exact subset_inter inter_subset_left (hNbr x hx)
  have hcols : columns F L ⊆ R := by
    intro y hy
    obtain ⟨x, _, hxy⟩ := mem_columns.mp hy
    exact (mem_product.mp (mem_filter.mp hxy).1).2
  obtain ⟨L', R', E, hL', hR', hLne, hRne, hEF, hE, hRatio, hEcard, hxMax, hyReg⟩ :=
    exists_bounded_degree_block F L N δ hL hδ
      (fun x hx => by rw [hrows x hx]; exact hdeg x (hLS hx))
      ((card_le_card hcols).trans hbal) ((card_le_card hcols).trans ((card_le_card hRS).trans hN))
  have hR'' := hR'.trans hcols
  have hdisj : Disjoint L' R' := disjoint_of_subset_left hL' (disjoint_of_subset_right hR'' hLR)
  let K := ofOriented E
  let U := L' ∪ R'
  have hUK : U ⊆ S := union_subset (hL'.trans hLS) (hR''.trans hRS)
  have hU : U.Nonempty := hLne.mono (subset_union_left)
  have hAvg : (windowWidth N δ : ℝ) / 3 ≤ ((Erdos642InducedCounts.internalEdges K U).card : ℝ) / U.card := by
    have hcount : (Erdos642InducedCounts.internalEdges K U).card = windowWidth N δ * R'.card :=
      (ofOriented_internalEdges_card hdisj hE).trans hEcard
    have hsize : U.card ≤ 3 * R'.card := by
      change (L' ∪ R').card ≤ _
      rw [card_union_of_disjoint hdisj]
      omega
    have hsizeR : (U.card : ℝ) ≤ 3 * (R'.card : ℝ) := by exact_mod_cast hsize
    have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    apply (le_div_iff₀ hUpos).mpr
    rw [hcount, Nat.cast_mul]
    calc
      _ ≤ (windowWidth N δ : ℝ) / 3 * (3 * (R'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsizeR (by positivity)
      _ = _ := by ring
  have hK : K ≤ G := ofOriented_le (fun e he => (mem_filter.mp (hEF he)).2)
  have hKbp : K.IsBipartite := (ofOriented_isBipartiteWith hdisj hE).isBipartite
  obtain ⟨W, hWU, hW, hDense, hMin⟩ := trim_min_degree K U hU
  refine ⟨K, inferInstance, W, hWU.trans hUK, hW, hK, hKbp, hAvg.trans hDense,
    fun x hx => hAvg.trans (hMin x hx), ?_⟩
  intro x hx
  have hxU : x ∈ L' ∪ R' := hWU hx
  refine (degree_within_le K W x).trans ?_
  rw [← card_neighborFinset_eq_degree]
  rcases mem_union.mp hxU with hxL | hxR
  · change ((ofOriented E).neighborFinset x).card ≤ _
    rw [ofOriented_neighbors_left hdisj hE hxL]
    exact hxMax x
  · change ((ofOriented E).neighborFinset x).card ≤ _
    rw [ofOriented_neighbors_right hdisj hE hxR, hyReg x hxR]

/-- An initially bipartite graph with minimum degree at least δ on S
has an almost-regular subgraph obtained from a block of nested matchings. -/
theorem regular_core_of_bipartite_min_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (N δ : ℕ)
    (hbip : G.IsBipartite) (hS : S.Nonempty) (hN : S.card ≤ N) (hδ : 0 < δ)
    (hdeg : ∀ x ∈ S, δ ≤ degreeWithin G S x) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), ∃ U ⊆ S, U.Nonempty ∧
      K ≤ G ∧ K.IsBipartite ∧
      (windowWidth N δ : ℝ) / 3 ≤ ((Erdos642InducedCounts.internalEdges K U).card : ℝ) / U.card ∧
      (∀ x ∈ U, (windowWidth N δ : ℝ) / 3 ≤ degreeWithin K U x) ∧
      ∀ x ∈ U, degreeWithin K U x ≤ windowWidth N δ := by
  classical
  obtain ⟨A, B, hab⟩ := hbip.exists_isBipartiteWith
  let L := S.filter fun x => x ∈ A
  let R := S.filter fun x => x ∈ B
  have hLS : L ⊆ S := filter_subset _ _
  have hRS : R ⊆ S := filter_subset _ _
  have hLR : Disjoint L R := disjoint_left.mpr fun _ hL hR =>
    Set.disjoint_left.mp hab.disjoint (mem_filter.mp hL).2 (mem_filter.mp hR).2
  have hNbL (x : V) (hx : x ∈ L) : G.neighborFinset x ∩ S ⊆ R := by
    intro y hy
    obtain ⟨hxy, hyS⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hyS, hab.mem_of_mem_adj (mem_filter.mp hx).2 ((mem_neighborFinset _ _ _).mp hxy)⟩
  have hNbR (x : V) (hx : x ∈ R) : G.neighborFinset x ∩ S ⊆ L := by
    intro y hy
    obtain ⟨hxy, hyS⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hyS, hab.symm.mem_of_mem_adj (mem_filter.mp hx).2 ((mem_neighborFinset _ _ _).mp hxy)⟩
  have hsome : L.Nonempty ∨ R.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    have hxp : 0 < (G.neighborFinset x ∩ S).card := hδ.trans_le (hdeg x hx)
    obtain ⟨y, hy⟩ := card_pos.mp hxp
    have hxy := (mem_neighborFinset G x y).mp (mem_inter.mp hy).1
    rcases hab.mem_of_adj hxy with hl | hr
    · exact Or.inl ⟨x, mem_filter.mpr ⟨hx, hl.1⟩⟩
    · exact Or.inr ⟨x, mem_filter.mpr ⟨hx, hr.1⟩⟩
  by_cases hbal : R.card ≤ L.card
  · have hL : L.Nonempty := hsome.elim id (fun h => card_pos.mp (h.card_pos.trans_le hbal))
    exact regular_core_of_parts G S L R N δ hLS hRS hLR hL hbal hN hδ hNbL hdeg
  · have hbal' : L.card ≤ R.card := Nat.le_of_lt (Nat.lt_of_not_ge hbal)
    have hR : R.Nonempty := hsome.elim (fun h => card_pos.mp (h.card_pos.trans_le hbal')) id
    exact regular_core_of_parts G S R L N δ hRS hLS hLR.symm hR hbal' hN hδ hNbR hdeg

/-- A bipartite input has a nonempty 3-almost-regular subgraph, with degree loss
less than the bound used for the ambient graph in DMMS24. -/
theorem exists_almost_regular_bipartite
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (hN : 2 ≤ Real.log N) (hV : Fintype.card V ≤ N) (hbip : G.IsBipartite)
    (hEdge : 0 < G.edgeFinset.card) :
    ∃ (U : Finset V) (K : SimpleGraph V), U.Nonempty ∧ K ≤ G ∧
      let H := K.induce (U : Set V)
      (2 * (G.edgeSet.ncard : ℝ) / Fintype.card V) / (10 * Real.log N) ≤
        2 * (H.edgeSet.ncard : ℝ) / U.card ∧
      ∀ v w : U, (H.neighborSet v).ncard ≤ 3 * (H.neighborSet w).ncard := by
  classical
  have hA : (univ : Finset V).Nonempty := by
    obtain ⟨e, _⟩ := card_pos.mp hEdge
    induction e using Sym2.inductionOn with
    | hf x y => exact ⟨x, mem_univ _⟩
  have hFull : Erdos642InducedCounts.internalEdges G (univ : Finset V) = G.edgeFinset := by
    simp [Erdos642InducedCounts.internalEdges, Finset.sym2_univ]
  let a : ℝ := (G.edgeFinset.card : ℝ) / Fintype.card V
  let δ : ℕ := ⌈a⌉₊
  have ha : 0 < a := by
    apply div_pos
    · exact_mod_cast hEdge
    · exact_mod_cast (show 0 < Fintype.card V by simpa using hA.card_pos)
  have hδ : 0 < δ := Nat.ceil_pos.mpr ha
  obtain ⟨S, hSsub, hS, _, hm⟩ := trim_min_degree G (univ : Finset V) hA
  have hMin (x : V) (hx : x ∈ S) : δ ≤ degreeWithin G S x :=
    Nat.ceil_le.mpr (by simpa only [a, hFull, card_univ] using hm x hx)
  have hSn : S.card ≤ N := (card_le_card hSsub).trans (by simpa using hV)
  obtain ⟨K, decK, T, _, hT, hKG, _, hRatio, hLow, hHigh⟩ :=
    regular_core_of_bipartite_min_degree G S N δ hbip hS hSn hδ hMin
  let _ : DecidableRel K.Adj := decK
  have hL : 0 < Real.log N := by linarith only [hN]
  have haWidth : a / ((5 / 2) * Real.log N) ≤ (windowWidth N δ : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.le_ceil a) (by positivity)).trans (windowWidth_log_bound hN hδ)
  refine ⟨T, K, hT, hKG, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    change (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) / (10 * Real.log N) ≤
      2 * (((K.induce (T : Set V)).edgeFinset).card : ℝ) / T.card
    rw [card_induced_edges]
    have heq : (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) / (10 * Real.log N) =
        (a / ((5 / 2) * Real.log N)) / 2 := by
      dsimp only [a]
      field_simp
      ring
    rw [heq]
    have hwidth0 : (0 : ℝ) ≤ windowWidth N δ := Nat.cast_nonneg _
    rw [mul_div_assoc]
    linarith only [haWidth, hRatio, hwidth0]
  · intro v w
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    change ((K.induce (T : Set V)).neighborFinset v).card ≤
      3 * ((K.induce (T : Set V)).neighborFinset w).card
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, degree_induced, degree_induced]
    have hv : (degreeWithin K T v.1 : ℝ) ≤ (windowWidth N δ : ℝ) :=
      by exact_mod_cast hHigh v.1 v.2
    have hw := hLow w.1 w.2
    exact_mod_cast (show (degreeWithin K T v.1 : ℝ) ≤ 3 * (degreeWithin K T w.1 : ℝ) by
      linarith only [hv, hw])

end Erdos642Regularization


/- Expansion and near-regularity after the induced cleaning step. -/

namespace Erdos642ExpandingSlice

open Finset SimpleGraph Erdos642InducedCounts
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem internal_edges_univ : Erdos642InducedCounts.internalEdges G (univ : Finset V) = G.edgeFinset := by
  simp [Erdos642InducedCounts.internalEdges, Finset.sym2_univ]

omit [DecidableEq V] in
private theorem degree_le_six_average [Nonempty V]
    (hReg : ∀ v w : V, G.degree v ≤ 6 * G.degree w) (v : V) :
    (G.degree v : ℝ) ≤ 6 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hpos).mpr
  have hSum : (∑ w : V, (G.degree w : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  calc
    _ = ∑ _w : V, (G.degree v : ℝ) := by simp [mul_comm]
    _ ≤ ∑ w : V, 6 * (G.degree w : ℝ) := by
      exact Finset.sum_le_sum fun w _ => by exact_mod_cast hReg v w
    _ = 6 * (2 * (G.edgeFinset.card : ℝ)) := by rw [← Finset.mul_sum,hSum]

/-- The induced cleaning step preserves half the average degree and improves
the absolute bound on the degree ratio to 24. -/
theorem regular_graph_has_expanding_slice [Nonempty V]
    {N : ℕ} (hN : 1 ≤ Real.log N) (hV : Fintype.card V ≤ N)
    (hEdge : 0 < G.edgeFinset.card)
    (hReg : ∀ v w : V, G.degree v ≤ 6 * G.degree w) :
    ∃ S : Finset V, S.Nonempty ∧
      let avg := 2 * ((Erdos642InducedCounts.internalEdges G S).card : ℝ) / (S.card : ℝ)
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) / 2 ≤ avg ∧
      (∀ v ∈ S, ∀ w ∈ S, degreeWithin G S v ≤ 24 * degreeWithin G S w) ∧
      ∀ U ⊆ S, 2 * U.card ≤ S.card →
        (1 / (10 * Real.log N)) * avg * (U.card : ℝ) ≤ (cutEdges G S U).card := by
  classical
  obtain ⟨S,hSU,hS,hAvg,hDegree,hCut⟩ :=
    Erdos642DensityIncrement.exists_expanding_subset (univ : Finset V)
      (fun S => ((Erdos642InducedCounts.internalEdges G S).card : ℝ))
      (fun S v => (degreeWithin G S v : ℝ))
      (fun S U => ((cutEdges G S U).card : ℝ)) hN
      (by simpa only [card_univ] using hV) univ_nonempty
      (by rw [internal_edges_univ]; exact_mod_cast hEdge)
      (by intro v; rw [internal_edges_singleton,card_empty,Nat.cast_zero])
      (by intro S _ v hv; exact_mod_cast card_internalEdges_erase G hv)
      (by intro S _ U hUS; exact_mod_cast card_internalEdges_split G hUS)
      (by intro S _; rw [cut_edges_empty,card_empty,Nat.cast_zero])
  simp only [internal_edges_univ,card_univ] at hAvg
  refine ⟨S,hS,hAvg,?_,hCut⟩
  intro v hv w hw
  have hV₀ := degree_le_six_average G hReg v
  have hV₁ : (degreeWithin G S v : ℝ) ≤ G.degree v := by exact_mod_cast degree_within_le G S v
  have hW := hDegree w hw
  have hRatio : (degreeWithin G S v : ℝ) ≤ 24 * (degreeWithin G S w : ℝ) := by
    linarith only [hV₀,hV₁,hW,hAvg]
  exact_mod_cast hRatio

end Erdos642ExpandingSlice



/- Relabeling a finite induced slice preserves the quantities in the expansion lemma. -/

namespace Erdos642SliceTransport

open Finset SimpleGraph Erdos642InducedCounts

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem cut_ncard_eq {W : Type*} {S : Finset V} (e : W ≃ S) (T : Finset W) :
    let H := (G.induce (S : Set V)).comap e
    let p : W ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
    {a ∈ H.edgeSet | ∃ u v : W, u ∈ T ∧ v ∉ T ∧ a = s(u,v)}.ncard =
      (cutEdges G S (T.map p)).card := by
  classical
  let H := (G.induce (S : Set V)).comap e
  let p : W ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B : Set (Sym2 W) := {a ∈ H.edgeSet | ∃ u v : W, u ∈ T ∧ v ∉ T ∧ a = s(u,v)}
  change B.ncard = (cutEdges G S (T.map p)).card
  have hmem (x : W) : p x ∈ S := (e x).property
  have hmap (x : W) : p x ∈ T.map p ↔ x ∈ T := Finset.mem_map' p
  have himage : Sym2.map p '' B = (cutEdges G S (T.map p) : Set (Sym2 V)) := by
    ext a
    constructor
    · rintro ⟨b, ⟨hb, u, v, hu, hv, rfl⟩, rfl⟩
      rw [Sym2.map_mk]
      exact (mk_mem_cutEdges G).mpr
        ⟨show H.Adj u v from hb, hmem u, hmem v, Or.inl ⟨(hmap _).mpr hu, (hmap _).not.mpr hv⟩⟩
    · intro ha
      induction a using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨hadj, hx, hy, hcut⟩ := (mk_mem_cutEdges G).mp ha
        let u := e.symm ⟨x, hx⟩
        let v := e.symm ⟨y, hy⟩
        have hux : p u = x := by simp [p, u]
        have hvy : p v = y := by simp [p, v]
        have huv : H.Adj u v := by
          change G.Adj (p u) (p v)
          simpa only [hux, hvy] using hadj
        rcases hcut with ⟨hxT, hyT⟩ | ⟨hyT, hxT⟩
        · have hu : u ∈ T := (hmap u).mp (hux ▸ hxT)
          have hv : v ∉ T := (hmap v).not.mp (hvy ▸ hyT)
          refine ⟨s(u,v), ⟨(show s(u,v) ∈ H.edgeSet from huv), u, v, hu, hv, rfl⟩, ?_⟩
          rw [Sym2.map_mk, hux, hvy]
        · have hv : v ∈ T := (hmap v).mp (hvy ▸ hyT)
          have hu : u ∉ T := (hmap u).not.mp (hux ▸ hxT)
          refine ⟨s(v,u), ⟨(show s(v,u) ∈ H.edgeSet from huv.symm), v, u, hv, hu, rfl⟩, ?_⟩
          rw [Sym2.map_mk, hux, hvy, Sym2.eq_swap]
  rw [← Set.ncard_image_of_injective B (Sym2.map.injective p.injective), himage,
    Set.ncard_coe_finset]

/-- Transfer a slice to the exact finite vertex type and preserve its lower average bound. -/
theorem transport_expanding_slice
    {n : ℕ} {K : SimpleGraph (Fin n)} (φ : G →g K) (hφ : Function.Injective φ)
    (hBip : G.IsBipartite) {S : Finset V} (hS : S.Nonempty) {A : ℝ}
    (hAvg : A ≤ 2 * ((Erdos642InducedCounts.internalEdges G S).card : ℝ) / (S.card : ℝ))
    (hReg : ∀ v ∈ S, ∀ w ∈ S, degreeWithin G S v ≤ 24 * degreeWithin G S w)
    (hCut : ∀ U ⊆ S, 2 * U.card ≤ S.card →
      (1 / (10 * Real.log n)) * (2 * ((Erdos642InducedCounts.internalEdges G S).card : ℝ) / (S.card : ℝ)) *
        (U.card : ℝ) ≤ (cutEdges G S U).card) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ H : SimpleGraph (Fin m), ∃ f : H →g K,
      Function.Injective f ∧ H.IsBipartite ∧
      (∀ u v : Fin m, (H.neighborSet u).ncard ≤ 100 * (H.neighborSet v).ncard) ∧
      A ≤ 2 * (H.edgeSet.ncard : ℝ) / m ∧
      (∀ T : Finset (Fin m), 2 * T.card ≤ m →
        (1 / (10 * Real.log n)) * (2 * (H.edgeSet.ncard : ℝ) / m) * T.card ≤
          ({a ∈ H.edgeSet | ∃ u v : Fin m, u ∈ T ∧ v ∉ T ∧ a = s(u,v)}.ncard : ℝ)) := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let p : Fin S.card ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let J := G.induce (S : Set V)
  let H := J.comap e
  let iso : H ≃g J := Iso.comap e J
  let i : H →g G := ⟨p, fun h => h⟩
  have hi : Function.Injective i := p.injective
  let f := φ.comp i
  have hf : Function.Injective f := hφ.comp hi
  have hCard : S.card ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hEdges : H.edgeSet.ncard = (Erdos642InducedCounts.internalEdges G S).card := by
    rw [Set.ncard_eq_toFinset_card']
    exact iso.card_edgeFinset_eq.trans (card_induced_edges G S)
  have hDeg (v : Fin S.card) : (H.neighborSet v).ncard = degreeWithin G S (p v) := by
    rw [Set.ncard_eq_toFinset_card']
    change (H.neighborFinset v).card = _
    rw [card_neighborFinset_eq_degree, ← iso.degree_eq v]
    exact degree_induced G S (e v)
  refine ⟨S.card, hS.card_pos, hCard, H, f, hf, hBip.of_hom i, ?_, ?_, ?_⟩
  · intro u v
    rw [hDeg u, hDeg v]
    exact (hReg (p u) (e u).property (p v) (e v).property).trans (by omega)
  · simpa only [hEdges] using hAvg
  · intro T hT
    let U := T.map p
    have hUS : U ⊆ S := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := mem_map.mp hx
      exact (e v).property
    have hU : U.card = T.card := card_map _
    have hBoundary := cut_ncard_eq G e T
    change {a ∈ H.edgeSet | ∃ u v : Fin S.card, u ∈ T ∧ v ∉ T ∧ a = s(u,v)}.ncard =
      (cutEdges G S U).card at hBoundary
    rw [hEdges, hBoundary]
    simpa only [hU] using hCut U hUS (by simpa only [hU] using hT)

end Erdos642SliceTransport



/- A bipartite spanning subgraph retaining at least half the edges. -/

namespace Erdos642BipartiteCut

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def cutGraph (G : SimpleGraph V) (χ : V → Bool) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromRel (fun a b => χ a ≠ χ b)

omit [Fintype V] [DecidableEq V] in
theorem cut_graph_adj (G : SimpleGraph V) (χ : V → Bool) {a b : V} :
    (cutGraph G χ).Adj a b ↔ G.Adj a b ∧ χ a ≠ χ b := by
  simp only [cutGraph, inf_adj, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h,-,h' | h'⟩
    · exact ⟨h,h'⟩
    · exact ⟨h,h'.symm⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,G.ne_of_adj h,Or.inl h'⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) :
    DecidableRel (cutGraph G χ).Adj :=
  fun _ _ => decidable_of_iff _ (cut_graph_adj G χ).symm

private def toggle (a : V) (χ : V → Bool) (b : V) : Bool :=
  if b = a then !χ b else χ b

omit [Fintype V] in
private theorem toggle_involutive (a : V) : Function.Involutive (toggle a) := by
  intro χ
  funext b
  by_cases hb : b = a <;> simp [toggle,hb]

private theorem not_ne_iff_eq (x y : Bool) : ((!x) ≠ y) ↔ x = y := by
  cases x <;> cases y <;> decide

private theorem edge_half_colorings (G : SimpleGraph V) [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    2 * (((univ : Finset (V → Bool)).filter fun χ => e ∈ (cutGraph G χ).edgeFinset).card) =
      Fintype.card (V → Bool) := by
  classical
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hAdj : G.Adj a b := (mem_edgeSet _).mp (mem_edgeFinset.mp he)
    have hab : a ≠ b := G.ne_of_adj hAdj
    have hMem (χ : V → Bool) : s(a,b) ∈ (cutGraph G χ).edgeFinset ↔ χ a ≠ χ b := by
      rw [mem_edgeFinset,mem_edgeSet,cut_graph_adj]
      exact and_iff_right hAdj
    let U := (univ : Finset (V → Bool))
    let C := U.filter (fun χ => s(a,b) ∈ (cutGraph G χ).edgeFinset)
    let D := U.filter (fun χ => s(a,b) ∉ (cutGraph G χ).edgeFinset)
    have hToggle (χ : V → Bool) :
        s(a,b) ∈ (cutGraph G (toggle a χ)).edgeFinset ↔ s(a,b) ∉ (cutGraph G χ).edgeFinset := by
      simp only [hMem,toggle,if_true,if_neg hab.symm,not_ne_iff_eq,not_ne_iff]
    have hEq : C.card = D.card := by
      apply Finset.card_nbij' (toggle a) (toggle a)
      · intro χ hχ
        have hm := (mem_filter.mp hχ).2
        exact mem_filter.mpr ⟨mem_univ _,fun h => ((hToggle χ).mp h) hm⟩
      · intro χ hχ
        have hm := (mem_filter.mp hχ).2
        exact mem_filter.mpr ⟨mem_univ _,(hToggle χ).mpr hm⟩
      · intro χ _
        exact toggle_involutive a χ
      · intro χ _
        exact toggle_involutive a χ
    have hCD : C.card + D.card = U.card := Finset.card_filter_add_card_filter_not _
    rw [← hEq,card_univ] at hCD
    change 2 * C.card = _
    omega

theorem exists_half_edge_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let U := (univ : Finset (V → Bool))
  let E := G.edgeFinset
  let C (χ : V → Bool) := (cutGraph G χ).edgeFinset
  have hC (χ : V → Bool) : C χ ⊆ E :=
    edgeFinset_mono (show cutGraph G χ ≤ G from inf_le_left)
  have hSum : (∑ χ ∈ U, 2 * (C χ).card) = U.card * E.card := by
    calc
      _ = ∑ χ ∈ U, ∑ e ∈ E, 2 * (if e ∈ C χ then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro χ _
        have hCE : E.filter (fun e => e ∈ C χ) = C χ := by
          ext e
          simp only [mem_filter]
          exact and_iff_right_of_imp (fun h => hC χ h)
        rw [← Finset.mul_sum,← Finset.card_filter,hCE]
      _ = ∑ e ∈ E, ∑ χ ∈ U, 2 * (if e ∈ C χ then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ E, U.card := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.mul_sum,← Finset.card_filter,card_univ]
        exact edge_half_colorings G he
      _ = _ := by simp [Nat.mul_comm]
  have hExists : ∃ χ, E.card ≤ 2 * (C χ).card := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (s := U)
      (show U.Nonempty from ⟨fun _ => false,mem_univ _⟩) (fun χ _ => h χ)
    have : (∑ χ ∈ U, E.card) = U.card * E.card := by simp
    rw [this,hSum] at hlt
    exact (lt_irrefl _) hlt
  obtain ⟨χ,hχ⟩ := hExists
  refine ⟨cutGraph G χ,inf_le_left,?_,?_⟩
  · let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide)
    exact ⟨Coloring.mk (fun v => e (χ v))
      (fun {_ _} h he => ((cut_graph_adj G χ).mp h).2 (e.injective he))⟩
  · rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    exact hχ

end Erdos642BipartiteCut


namespace Erdos642ExpanderGoal

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    Real.log n ^ 2 ≤ 2 * (G.edgeSet.ncard : ℝ) / n →
      ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ H : SimpleGraph (Fin m), ∃ f : H →g G,
        Function.Injective f ∧ H.IsBipartite ∧
        (∀ u v : Fin m, (H.neighborSet u).ncard ≤ 100 * (H.neighborSet v).ncard) ∧
        (2 * (G.edgeSet.ncard : ℝ) / n) / (600 * Real.log n) ≤
          2 * (H.edgeSet.ncard : ℝ) / m ∧
        (∀ S : Finset (Fin m), 2 * S.card ≤ m →
          (1 / (10 * Real.log n)) * (2 * (H.edgeSet.ncard : ℝ) / m) * S.card ≤
            ({e ∈ H.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ))

end Erdos642ExpanderGoal


namespace Erdos642ExpansionH1

open Filter Finset SimpleGraph
open Erdos642BipartiteCut Erdos642ExpandingSlice Erdos642SliceTransport

/-- The regularization input supplies a dense induced slice of a bipartite subgraph. -/
def Regularization : Prop :=
  ∀ n : ℕ, 2 ≤ Real.log n → ∀ B : SimpleGraph (Fin n), B.IsBipartite →
    Real.log n ^ 2 / 2 ≤ 2 * (B.edgeSet.ncard : ℝ) / n →
    ∃ (U : Finset (Fin n)) (K : SimpleGraph (Fin n)), U.Nonempty ∧ K ≤ B ∧
      let H := K.induce (U : Set (Fin n))
      (2 * (B.edgeSet.ncard : ℝ) / n) / (100 * Real.log n) ≤
        2 * (H.edgeSet.ncard : ℝ) / U.card ∧
      ∀ v w : U, (H.neighborSet v).ncard ≤ 6 * (H.neighborSet w).ncard

/-- The bipartite cut, logarithmic cleaning, and transport assemble the exact
extraction statement once the almost-regular subgraph theorem is provided. -/
theorem h1_of_regularization (hReg : Regularization) : Erdos642ExpanderGoal.H1 := by
  have hLarge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hLarge,eventually_ge_atTop (1 : ℕ)] with n hN hn
  intro G hG
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hLog : 0 < Real.log n := by linarith only [hN]
  let avg (H : SimpleGraph (Fin n)) : ℝ := 2 * (H.edgeSet.ncard : ℝ) / n
  have hGpos : 0 < avg G := by
    have h := sq_pos_of_pos hLog
    exact h.trans_le hG
  obtain ⟨B,hBG,hB,hBCount⟩ := exists_half_edge_bipartite G
  have hHalf : avg G / 2 ≤ avg B := by
    have h : (G.edgeSet.ncard : ℝ) ≤ 2 * (B.edgeSet.ncard : ℝ) := by exact_mod_cast hBCount
    have h' := div_le_div_of_nonneg_right h hnR.le
    calc
      avg G / 2 = (G.edgeSet.ncard : ℝ) / n := by dsimp only [avg]; ring
      _ ≤ avg B := h'
  have hBasis : Real.log n ^ 2 / 2 ≤ avg B := (div_le_div_of_nonneg_right hG (by norm_num)).trans hHalf
  obtain ⟨U,K,hU,hKB,hDensity,hRatio⟩ := hReg n hN B hB hBasis
  let J : SimpleGraph U := K.induce (U : Set (Fin n))
  let j : J →g B := ⟨Subtype.val, fun h => hKB h⟩
  let φ : J →g G := (Hom.ofLE hBG).comp j
  have hφ : Function.Injective φ := Subtype.val_injective
  have hJB : J.IsBipartite := hB.of_hom j
  let _ : Nonempty U := ⟨⟨hU.choose,hU.choose_spec⟩⟩
  have hJCard : Fintype.card U ≤ n := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using U.card_le_univ
  have hJEdges : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  change avg B / (100 * Real.log n) ≤ 2 * (J.edgeSet.ncard : ℝ) / U.card at hDensity
  rw [hJEdges] at hDensity
  have hJPos : 0 < J.edgeFinset.card := by
    have hd : 0 < (avg B) / (100 * Real.log n) :=
      div_pos ((show 0 < avg G / 2 by positivity).trans_le hHalf) (by positivity)
    have h := hd.trans_le hDensity
    have hU' : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    have hp := (lt_div_iff₀ hU').mp h
    have hp' : (0 : ℝ) < J.edgeFinset.card := by linarith only [hp]
    exact_mod_cast hp'
  have hJR (v w : U) : J.degree v ≤ 6 * J.degree w := by
    have h := hRatio v w
    rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card'] at h
    exact h
  obtain ⟨S,hS,hAvgS,hR,hCut⟩ := regular_graph_has_expanding_slice J
    (by linarith only [hN]) hJCard hJPos hJR
  have hAvg : avg G / (600 * Real.log n) ≤
      2 * ((Erdos642InducedCounts.internalEdges J S).card : ℝ) / (S.card : ℝ) := by
    have hd : (avg B) / (100 * Real.log n) ≤ 2 * (J.edgeFinset.card : ℝ) / (Fintype.card U : ℝ) := by
      simpa only [Fintype.card_coe] using hDensity
    calc
      _ ≤ avg G / (400 * Real.log n) :=
        div_le_div_of_nonneg_left hGpos.le (by positivity) (by linarith only [hLog])
      _ = ((avg G / 2) / (100 * Real.log n)) / 2 := by ring
      _ ≤ ((avg B) / (100 * Real.log n)) / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hHalf (by positivity)) (by norm_num)
      _ ≤ (2 * (J.edgeFinset.card : ℝ) / (Fintype.card U : ℝ)) / 2 :=
        div_le_div_of_nonneg_right hd (by norm_num)
      _ ≤ _ := hAvgS
  exact transport_expanding_slice J φ hφ hJB hS hAvg hR hCut

theorem regularization : Regularization := by
  intro n hN B hB hInput
  classical
  have hL : 0 < Real.log n := by linarith only [hN]
  have hAvg : 0 < 2 * (B.edgeSet.ncard : ℝ) / n := by
    exact (show 0 < Real.log n ^ 2 / 2 by positivity).trans_le hInput
  have hCard : B.edgeSet.ncard = B.edgeFinset.card := by
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  rw [hCard] at hAvg
  have hEdges : 0 < B.edgeFinset.card := by
    by_contra! h
    have hz : B.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hAvg
  obtain ⟨U,K,hU,hKB,hDensity,hDegrees⟩ :=
    Erdos642Regularization.exists_almost_regular_bipartite B hN
      (by simp) hB hEdges
  have hBound : (2 * (B.edgeSet.ncard : ℝ) / n) / (100 * Real.log n) ≤
      (2 * (B.edgeSet.ncard : ℝ) / n) / (10 * Real.log n) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hL])
  refine ⟨U,K,hU,hKB,hBound.trans (by simpa only [Fintype.card_fin] using hDensity),?_⟩
  intro v w
  exact (hDegrees v w).trans (by omega)

end Erdos642ExpansionH1


theorem Erdos642ExpansionH1.proved_h1 : Erdos642ExpanderGoal.H1 :=
  Erdos642ExpansionH1.h1_of_regularization Erdos642ExpansionH1.regularization

end Erdos642ExtractionFile

namespace Erdos642RandomWalkKernel
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
@[simp] theorem walkWeight_zero (u v : V) :
    walkWeight G 0 u v = if u = v then 1 else 0 := rfl

theorem walkWeight_succ (n : ℕ) (u v : V) :
    walkWeight G (n + 1) u v = ∑ x : V, step G u x * walkWeight G n x v := rfl

omit [DecidableEq V] in
theorem step_nonneg (u v : V) : 0 ≤ step G u v := by
  unfold step
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
theorem sum_step (hPos : ∀ u, 0 < G.degree u) (u : V) :
    ∑ v : V, step G u v = 1 := by
  have hne : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hPos u).ne'
  unfold step
  simp only [← Finset.sum_filter, ← G.neighborFinset_eq_filter,
    Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_inv_cancel₀ hne]

@[simp] theorem walkWeight_one (u v : V) : walkWeight G 1 u v = step G u v := by
  simp [walkWeight_succ, mul_ite]

/-- Chapman–Kolmogorov for the finite homogeneous walk. -/
theorem walkWeight_add (a b : ℕ) (u v : V) :
    walkWeight G (a + b) u v = ∑ x : V, walkWeight G a u x * walkWeight G b x v := by
  induction a generalizing u with
  | zero => simp [ite_mul]
  | succ a ih =>
    simp only [Nat.succ_add, walkWeight_succ, ih, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

theorem walkWeight_succ_right (n : ℕ) (u v : V) :
    walkWeight G (n + 1) u v = ∑ x : V, walkWeight G n u x * step G x v := by
  rw [walkWeight_add]
  simp only [walkWeight_one]

omit [DecidableEq V] in
private theorem step_balance (hPos : ∀ u, 0 < G.degree u) (u v : V) :
    (G.degree u : ℝ) * step G u v = (G.degree v : ℝ) * step G v u := by
  have hu : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hPos u).ne'
  have hv : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hPos v).ne'
  by_cases h : G.Adj u v
  · simp [step, h, h.symm, hu, hv]
  · have hn : ¬ G.Adj v u := fun hRev => h hRev.symm
    simp [step, h, hn]

/-- Detailed balance with the degree measure at every time. -/
theorem walkWeight_balance (hPos : ∀ u, 0 < G.degree u)
    (n : ℕ) (u v : V) :
    (G.degree u : ℝ) * walkWeight G n u v =
      (G.degree v : ℝ) * walkWeight G n v u := by
  induction n generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst v
      rfl
    · simp [h,Ne.symm h]
  | succ n ih =>
    rw [walkWeight_succ, walkWeight_succ_right]
    simp only [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc, step_balance G hPos, mul_right_comm, ih, mul_assoc]

omit [DecidableEq V] in
theorem step_pos_iff_adj (u v : V) : 0 < step G u v ↔ G.Adj u v := by
  by_cases hadj : G.Adj u v
  · have hp : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hp' : 0 < (G.degree u : ℝ) := by exact_mod_cast hp
    simp [step, hadj, hp']
  · simp [step, hadj]

/-- A bipartite walk cannot arrive in the wrong color class for the elapsed parity. -/
theorem walkWeight_zero_of_wrong_parity (C : G.Coloring (Fin 2))
    (n : ℕ) (u v : V) (h : (C u).val + (C v).val + n ≡ 1 [MOD 2]) :
    walkWeight G n u v = 0 := by
  induction n generalizing u v with
  | zero =>
    have huv : u ≠ v := by
      intro he
      subst v
      change ((C u).val + (C u).val + 0) % 2 = 1 % 2 at h
      omega
    simp [huv]
  | succ n ih =>
    rw [walkWeight_succ]
    apply sum_eq_zero
    intro x _
    by_cases ha : G.Adj u x
    · have hne : C u ≠ C x := C.map_adj ha
      have hval : (C u).val ≠ (C x).val := fun he => hne (Fin.ext he)
      have hu := (C u).isLt
      have hx := (C x).isLt
      have hNext : (C x).val + (C v).val + n ≡ 1 [MOD 2] := by
        change ((C u).val + (C v).val + (n + 1)) % 2 = 1 % 2 at h
        change ((C x).val + (C v).val + n) % 2 = 1 % 2
        omega
      rw [ih x v hNext, mul_zero]
    · simp [step, ha]
end Erdos642RandomWalkKernel

section Erdos642FiniteCoareaFile
/- Finite coarea for the variational mixing bound in Erdős Problem 642. -/

namespace Erdos642FiniteCoarea

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Oriented boundary of a finite set in a weighted graph or kernel. -/
def cut (w : V → V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ Sᶜ, w x y

/-- Nonnegative oriented variation evaluated on all ordered pairs. -/
noncomputable def variation (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, w x y * max (f x - f y) 0

private theorem sum_ite_cut (w : V → V → ℝ) (S : Finset V) (a : ℝ) :
    (∑ x : V, ∑ y : V, w x y * (if x ∈ S ∧ y ∉ S then a else 0)) = a * cut w S := by
  classical
  calc
    _ = ∑ x : V, if x ∈ S then ∑ y : V, if y ∉ S then w x y * a else 0 else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx, mul_ite]
    _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, w x y * a := by
      rw [← sum_filter]
      simp_rw [← sum_filter]
      have hc : (univ.filter fun y => y ∉ S) = Sᶜ := by ext y; simp
      rw [hc]
      simp
    _ = _ := by
      simp only [cut, mul_comm a, sum_mul]

private theorem variation_sub_min (w : V → V → ℝ) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) {a : ℝ}
    (ha : 0 ≤ a) (hmin : ∀ x, 0 < f x → a ≤ f x) :
    variation w f =
      variation w (fun x => max (f x - a) 0) +
        a * cut w (univ.filter fun x => 0 < f x) := by
  classical
  let S := univ.filter fun x => 0 < f x
  let g (x : V) := max (f x - a) 0
  have hterm (x y : V) : max (f x - f y) 0 =
      max (g x - g y) 0 + if x ∈ S ∧ y ∉ S then a else 0 := by
    have hS {z : V} : z ∈ S ↔ 0 < f z := by simp [S]
    have hg_pos {z : V} (hz : z ∈ S) : g z = f z - a :=
      max_eq_left (sub_nonneg.mpr (hmin z (hS.mp hz)))
    have hf_zero {z : V} (hz : z ∉ S) : f z = 0 :=
      le_antisymm (le_of_not_gt (hS.not.mp hz)) (hf z)
    have hg_zero {z : V} (hz : z ∉ S) : g z = 0 := by
      simpa only [g, hf_zero hz, zero_sub] using max_eq_right (neg_nonpos.mpr ha)
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [hg_pos hx, hg_pos hy, hx, hy, not_true_eq_false, and_false, if_false,
        add_zero]
      congr 1
      ring
    · rw [hg_pos hx, hg_zero hy, hf_zero hy, sub_zero, sub_zero,
        max_eq_left (hf x), max_eq_left (sub_nonneg.mpr (hmin x (hS.mp hx)))]
      simp [hx, hy]
    · rw [hg_zero hx, hg_pos hy, hf_zero hx, zero_sub, zero_sub,
        max_eq_right (neg_nonpos.mpr (hf y)),
        max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr (hmin y (hS.mp hy))))]
      simp [hx]
    · simp [hg_zero hx, hg_zero hy, hf_zero hx, hf_zero hy, hx]
  change variation w f = variation w g + a * cut w S
  simp only [variation, hterm, mul_add, sum_add_distrib, sum_ite_cut]

/-- Layer-cake inequality when each subset of the positive support satisfies
a common cut lower bound. This proof removes the smallest positive value at
each step, avoiding integration or a real-valued ordering enumeration. -/
theorem weighted_sum_le_variation (w : V → V → ℝ) (d : V → ℝ)
    (A : Finset V) (h : ℝ)
    (hcut : ∀ T : Finset V, T ⊆ A → h * (∑ x ∈ T, d x) ≤ cut w T)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hA : ∀ x, 0 < f x → x ∈ A) :
    h * (∑ x : V, d x * f x) ≤ variation w f := by
  classical
  let support (g : V → ℝ) := univ.filter (fun x => 0 < g x)
  have hsupport (g : V → ℝ) (x : V) : x ∈ support g ↔ 0 < g x := by simp [support]
  generalize hn : (support f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases he : (support f).Nonempty
    · obtain ⟨x, hx, hx_min⟩ := Finset.exists_min_image (support f) f he
      let a := f x
      let g (y : V) := max (f y - a) 0
      have ha : 0 < a := (hsupport f x).mp hx
      have hg (y : V) : 0 ≤ g y := le_max_right _ _
      have hmin (y : V) (hy : 0 < f y) : a ≤ f y := hx_min y ((hsupport f y).mpr hy)
      have hg_subset : support g ⊆ support f := by
        intro y hy
        have hyp := (hsupport g y).mp hy
        simp only [g, lt_max_iff, lt_self_iff_false, or_false] at hyp
        exact (hsupport f y).mpr (by linarith)
      have hgn : (support g).card < n := by
        rw [← hn]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hg_subset, fun heq => ?_⟩
        have hnot : x ∉ support g := by simp [support, g, a]
        exact hnot (heq ▸ hx)
      have hgA (y : V) (hy : 0 < g y) : y ∈ A :=
        hA y ((hsupport f y).mp (hg_subset ((hsupport g y).mpr hy)))
      have hbelow := ih (support g).card hgn g hg hgA rfl
      have hS := hcut (support f) (fun y hy => hA y ((hsupport f y).mp hy))
      have hsplit (y : V) : f y = g y + if y ∈ support f then a else 0 := by
        by_cases hy : y ∈ support f
        · simp [g, hy, max_eq_left (sub_nonneg.mpr (hmin y ((hsupport f y).mp hy)))]
        · have hzero : f y = 0 := le_antisymm (le_of_not_gt ((hsupport f y).not.mp hy)) (hf y)
          simp [g, hy, hzero, ha.le]
      have hsum : (∑ y : V, d y * f y) =
          (∑ y : V, d y * g y) + a * (∑ y ∈ support f, d y) := by
        simp_rw [hsplit, mul_add, mul_ite, mul_zero, sum_add_distrib]
        rw [← sum_filter]
        simp [← sum_mul, mul_comm]
      rw [hsum, mul_add, variation_sub_min w f hf ha.le hmin]
      exact add_le_add hbelow (by
        rw [← mul_assoc, mul_comm h a, mul_assoc]
        exact mul_le_mul_of_nonneg_left hS ha.le)
    · have hzero : f = fun _ => 0 := by
        funext y
        apply le_antisymm _ (hf y)
        by_contra! hy
        exact he ⟨y, (hsupport f y).mpr hy⟩
      simp [hzero, variation]

/-- Ordered-pair Dirichlet energy, twice the unoriented graph convention. -/
def energy (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, w x y * (f x - f y)^2

/-- The finite one-sided Cheeger estimate on a nonnegative function whose
positive support satisfies a common cut lower bound. -/
theorem support_poincare (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    (hd : ∀ x, (∑ y : V, w x y) = d x)
    (A : Finset V) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ T : Finset V, T ⊆ A → h * (∑ x ∈ T, d x) ≤ cut w T)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hA : ∀ x, 0 < f x → x ∈ A) :
    h^2 * (∑ x : V, d x * (f x)^2) ≤ 4 * energy w f := by
  classical
  let D := ∑ x : V, d x * (f x)^2
  have hdpos (x : V) : 0 ≤ d x := by rw [← hd]; exact sum_nonneg fun _ _ => hw _ _
  have hD : 0 ≤ D := sum_nonneg fun x _ => mul_nonneg (hdpos x) (sq_nonneg _)
  have hE : 0 ≤ energy w f := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw _ _) (sq_nonneg _)
  by_cases hzero : D = 0
  · change h^2 * D ≤ _
    rw [hzero, mul_zero]
    positivity
  have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
  let g (p : V × V) := Real.sqrt (w p.1 p.2) * max (f p.1 - f p.2) 0
  let j (p : V × V) := Real.sqrt (w p.1 p.2) * (f p.1 + f p.2)
  have hprod (x y : V) :
      g (x,y) * j (x,y) = w x y * max ((f x)^2 - (f y)^2) 0 := by
    have hfactor : max ((f x)^2 - (f y)^2) 0 =
        max (f x - f y) 0 * (f x + f y) := by
      by_cases hxy : f y ≤ f x
      · rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (hf y) hxy 2)),
          max_eq_left (sub_nonneg.mpr hxy)]
        ring
      · have hyx := le_of_not_ge hxy
        rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ (hf x) hyx 2)),
          max_eq_right (sub_nonpos.mpr hyx), zero_mul]
    rw [hfactor]
    calc
      _ = (Real.sqrt (w x y))^2 * (max (f x - f y) 0 * (f x + f y)) := by
        dsimp only [g, j]
        ring
      _ = _ := by rw [Real.sq_sqrt (hw x y)]
  have hg (x y : V) : (g (x,y))^2 ≤ w x y * (f x - f y)^2 := by
    have hs : (max (f x - f y) 0)^2 ≤ (f x - f y)^2 := by
      by_cases hxy : 0 ≤ f x - f y
      · simp [max_eq_left hxy]
      · simpa only [max_eq_right (le_of_not_ge hxy), zero_pow (by decide : (2 : ℕ) ≠ 0)]
          using sq_nonneg (f x - f y)
    simp only [g, mul_pow, Real.sq_sqrt (hw x y)]
    exact mul_le_mul_of_nonneg_left hs (hw x y)
  have hj (x y : V) : (j (x,y))^2 ≤ w x y * (2 * (f x)^2 + 2 * (f y)^2) := by
    simp only [j, mul_pow, Real.sq_sqrt (hw x y)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x - f y)]) (hw x y)
  have hsum (a : V × V → ℝ) :
      (∑ p : V × V, a p) = ∑ x : V, ∑ y : V, a (x,y) := by
    rw [← univ_product_univ, sum_product]
  have hV : (∑ p : V × V, g p * j p) = variation w (fun x => (f x)^2) := by
    rw [hsum]
    simp only [variation, hprod]
  have hG : (∑ p : V × V, (g p)^2) ≤ energy w f := by
    rw [hsum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hg x y
  have hJ : (∑ p : V × V, (j p)^2) ≤ 4 * D := by
    rw [hsum]
    calc
      _ ≤ ∑ x : V, ∑ y : V, w x y * (2 * (f x)^2 + 2 * (f y)^2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hj x y
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        have left : (∑ x : V, ∑ y : V, w x y * (2 * (f x)^2)) = 2 * D := by
          simp_rw [← sum_mul, hd]
          unfold D
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
        have right : (∑ x : V, ∑ y : V, w x y * (2 * (f y)^2)) = 2 * D := by
          rw [sum_comm]
          refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) left
          rw [hsym y x]
        rw [left, right]
        ring
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) g j
  rw [hV] at hC
  have hco := weighted_sum_le_variation w d A h hcut (fun x => (f x)^2)
    (fun x => sq_nonneg _) (fun x hx => hA x (lt_of_le_of_ne (hf x) (by
      intro hz
      simp [← hz] at hx)))
  change h * D ≤ _ at hco
  have hCV : (h*D)^2 ≤ (variation w (fun x => (f x)^2))^2 :=
    pow_le_pow_left₀ (mul_nonneg hh hD) hco 2
  have hAll : (h*D)^2 ≤ energy w f * (4*D) :=
    (hCV.trans hC).trans (mul_le_mul hG hJ
      (sum_nonneg fun _ _ => sq_nonneg _) hE)
  change h^2 * D ≤ 4 * energy w f
  apply (mul_le_mul_iff_right₀ hDpos).mp
  calc
    D * (h^2 * D) = (h*D)^2 := by ring
    _ ≤ energy w f * (4*D) := hAll
    _ = D * (4 * energy w f) := by ring

omit [DecidableEq V] in
/-- A finite weighted median leaves at most half of the total weight strictly on either side. -/
theorem exists_weighted_median [Nonempty V] (d f : V → ℝ) (hd : ∀ x, 0 ≤ d x) :
    ∃ m : ℝ, 2 * (∑ x with f x < m, d x) ≤ ∑ x : V, d x ∧
      2 * (∑ x with m < f x, d x) ≤ ∑ x : V, d x := by
  classical
  let D := ∑ x : V, d x
  let Q (m : ℝ) := (univ : Finset V).filter (fun x => f x ≤ m)
  let U := ((univ : Finset V).image f).filter (fun m => D ≤ 2 * (∑ x ∈ Q m, d x))
  have hD : 0 ≤ D := sum_nonneg fun x _ => hd x
  have hU : U.Nonempty := by
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (univ : Finset V) f univ_nonempty
    have hpQ : Q (f p) = univ := by
      ext x
      simp [Q, hmax x (mem_univ _)]
    exact ⟨f p, mem_filter.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, by rw [hpQ]; linarith⟩⟩
  obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image U id hU
  have hbelow := (mem_filter.mp hm).2
  refine ⟨m, ?_, ?_⟩
  · let R := (univ : Finset V).filter (fun x => f x < m)
    change 2 * (∑ x ∈ R, d x) ≤ D
    by_cases hR : R.Nonempty
    · obtain ⟨q, hq, hRq⟩ := Finset.exists_max_image R f hR
      have hqm : f q < m := (mem_filter.mp hq).2
      have hqQ : Q (f q) = R := by
        ext x
        simp only [Q, R, mem_filter_univ]
        exact ⟨fun h => h.trans_lt hqm, fun h => hRq x (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
      by_contra! hgt
      have hqU : f q ∈ U :=
        mem_filter.mpr ⟨mem_image.mpr ⟨q, mem_univ _, rfl⟩, by rw [hqQ]; exact hgt.le⟩
      exact (not_lt_of_ge (hm_min _ hqU)) hqm
    · simp only [not_nonempty_iff_eq_empty.mp hR, sum_empty, mul_zero]
      exact hD
  · have hsum : (∑ x ∈ Q m, d x) + (∑ x with m < f x, d x) = D := by
      simpa only [Q, not_le] using
        (sum_filter_add_sum_filter_not (univ : Finset V) (fun x => f x ≤ m) d)
    change 2 * (∑ x with m < f x, d x) ≤ D
    linarith

/-- Conductance controls weighted variance on a finite symmetric kernel.
This form uses only real sums, so it can be applied to graph Laplacians or
to reversible Markov kernels without a spectral definition. -/
theorem conductance_imp_poincare [Nonempty V] (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    (hd : ∀ x, (∑ y : V, w x y) = d x) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset V, h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤ cut w S)
    (f : V → ℝ) (hmean : ∑ x : V, d x * f x = 0) :
    h^2 * (∑ x : V, d x * (f x)^2) ≤ 4 * energy w f := by
  classical
  have hdpos (x : V) : 0 ≤ d x := by rw [← hd]; exact sum_nonneg fun _ _ => hw _ _
  obtain ⟨m, hmedLower, hmedUpper⟩ := exists_weighted_median d f hdpos
  let P := (univ : Finset V).filter fun x => m < f x
  let Q := (univ : Finset V).filter fun x => f x < m
  let p (x : V) := max (f x - m) 0
  let q (x : V) := max (m - f x) 0
  have hsmall (A : Finset V) (hA : 2 * (∑ x ∈ A, d x) ≤ ∑ x : V, d x)
      (T : Finset V) (hTA : T ⊆ A) : h * (∑ x ∈ T, d x) ≤ cut w T := by
    have hle := sum_le_sum_of_subset_of_nonneg hTA (fun x _ _ => hdpos x)
    have hsplit := sum_add_sum_compl T d
    have hmin : (∑ x ∈ T, d x) ≤ ∑ x ∈ Tᶜ, d x := by linarith
    simpa only [min_eq_left hmin] using hcut T
  have hpA (x : V) (hx : 0 < p x) : x ∈ P := by
    simpa only [p, P, lt_max_iff, lt_self_iff_false, or_false, sub_pos, mem_filter_univ] using hx
  have hqA (x : V) (hx : 0 < q x) : x ∈ Q := by
    simpa only [q, Q, lt_max_iff, lt_self_iff_false, or_false, sub_pos, mem_filter_univ] using hx
  have hp := support_poincare w d hw hsym hd P hh (hsmall P hmedUpper) p
    (fun _ => le_max_right _ _) hpA
  have hq := support_poincare w d hw hsym hd Q hh (hsmall Q hmedLower) q
    (fun _ => le_max_right _ _) hqA
  have hparts (x : V) :
      p x - q x = f x - m ∧ (p x)^2 + (q x)^2 = (f x - m)^2 := by
    by_cases hx : m ≤ f x
    · simp only [p, q, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx),
        sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, and_self]
    · have hx' := le_of_not_ge hx
      simp only [p, q, max_eq_left (sub_nonneg.mpr hx'), max_eq_right (sub_nonpos.mpr hx'),
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      constructor <;> ring
  have hmass : (∑ x : V, d x * (f x)^2) ≤
      (∑ x : V, d x * (p x)^2) + ∑ x : V, d x * (q x)^2 := by
    rw [← sum_add_distrib]
    simp only [← mul_add, fun x => (hparts x).2]
    have hrewrite : (∑ x : V, d x * (f x - m)^2) =
        (∑ x : V, d x * (f x)^2) - (2*m) * (∑ x : V, d x * f x) +
          m^2 * (∑ x : V, d x) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hrewrite, hmean, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => hdpos x))
  have hterm (x y : V) : (p x - p y)^2 + (q x - q y)^2 ≤ (f x - f y)^2 := by
    have hprod : (p x - p y) * (q x - q y) ≤ 0 := by
      rcases le_total (f x) (f y) with hxy | hyx
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (max_le_max (sub_le_sub_right hxy _) le_rfl))
          (sub_nonneg.mpr (max_le_max (sub_le_sub_left hxy _) le_rfl))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (max_le_max (sub_le_sub_right hyx _) le_rfl))
          (sub_nonpos.mpr (max_le_max (sub_le_sub_left hyx _) le_rfl))
    have heq : f x - f y = (p x - p y) - (q x - q y) := by
      linarith only [(hparts x).1, (hparts y).1]
    rw [heq]
    nlinarith only [hprod]
  have henergy : energy w p + energy w q ≤ energy w f := by
    simp only [energy, ← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hterm x y) (hw x y)
  calc
    _ ≤ h^2 * ((∑ x : V, d x * (p x)^2) + ∑ x : V, d x * (q x)^2) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg h)
    _ ≤ 4 * (energy w p + energy w q) := by linarith only [hp, hq]
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by norm_num)

end Erdos642FiniteCoarea

end Erdos642FiniteCoareaFile

section Erdos642BipartiteContractionFile

/- Variational contraction of a reversible bipartite finite Markov kernel. -/

namespace Erdos642BipartiteContraction

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

def scalar (d f g : V → ℝ) : ℝ := ∑ x : V, d x * f x * g x

def squareMass (d f : V → ℝ) : ℝ := ∑ x : V, d x * (f x)^2

def applyKernel (K : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, K x y * f y

def centered (d sign f : V → ℝ) : Prop :=
  (∑ x : V, d x * f x) = 0 ∧ (∑ x : V, d x * (sign x * f x)) = 0

theorem applyKernel_add (K : V → V → ℝ) (f g : V → ℝ) (x : V) :
    applyKernel K (fun y => f y + g y) x = applyKernel K f x + applyKernel K g x := by
  simp only [applyKernel, mul_add, sum_add_distrib]

theorem applyKernel_sub (K : V → V → ℝ) (f g : V → ℝ) (x : V) :
    applyKernel K (fun y => f y - g y) x = applyKernel K f x - applyKernel K g x := by
  simp only [applyKernel, mul_sub, sum_sub_distrib]

theorem scalar_symm (d f g : V → ℝ) : scalar d f g = scalar d g f := by
  apply sum_congr rfl
  intro x _
  ring

theorem scalar_self (d f : V → ℝ) : scalar d f f = squareMass d f := by
  apply sum_congr rfl
  intro x _
  ring

theorem scalar_applyKernel_symm (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (f g : V → ℝ) :
    scalar d f (applyKernel K g) = scalar d (applyKernel K f) g := by
  simp only [scalar, applyKernel, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  calc
    d y * f y * (K y x * g x) = (d y * K y x) * (f y * g x) := by ring
    _ = (d x * K x y) * (f y * g x) := by rw [hrev y x]
    _ = d x * (K x y * f y) * g x := by ring

theorem weighted_sum_applyKernel (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (f : V → ℝ) : (∑ x : V, d x * applyKernel K f x) = ∑ x : V, d x * f x := by
  simp only [applyKernel, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y : V, (d x * f x) * K x y := by
      apply sum_congr rfl
      intro y _
      calc
        d y * (K y x * f x) = (d y * K y x) * f x := by ring
        _ = (d x * f x) * K x y := by rw [hrev y x]; ring
    _ = _ := by rw [← mul_sum, hrow, mul_one]

theorem applyKernel_signed (K : V → V → ℝ) (sign f : V → ℝ)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (x : V) :
    applyKernel K (fun y => sign y * f y) x = -sign x * applyKernel K f x := by
  simp only [applyKernel, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases he : K x y = 0
  · simp [he]
  · rw [hflip x y he]
    ring

theorem centered_applyKernel (d : V → ℝ) (K : V → V → ℝ) (sign f : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    (hf : centered d sign f) : centered d sign (applyKernel K f) := by
  refine ⟨(weighted_sum_applyKernel d K hrev hrow f).trans hf.1, ?_⟩
  have he := weighted_sum_applyKernel d K hrev hrow (fun y => sign y * f y)
  simp only [applyKernel_signed K sign f hflip, neg_mul, mul_neg, sum_neg_distrib] at he
  linarith only [he, hf.2]

theorem energy_as_quadratic (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1) (f : V → ℝ) :
    Erdos642FiniteCoarea.energy (fun x y => d x * K x y) f =
      2 * squareMass d f - 2 * scalar d f (applyKernel K f) := by
  unfold Erdos642FiniteCoarea.energy
  have hterm (x y : V) : (d x * K x y) * (f x - f y)^2 =
      (d x * K x y) * (f x)^2 + (d x * K x y) * (f y)^2 -
        2 * (d x * f x * (K x y * f y)) := by ring
  have hleft : (∑ x : V, ∑ y : V, (d x * K x y) * (f x)^2) = squareMass d f := by
    unfold squareMass
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ y : V, (d x * (f x)^2) * K x y := by
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [← mul_sum, hrow, mul_one]
  have hright : (∑ x : V, ∑ y : V, (d x * K x y) * (f y)^2) = squareMass d f := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) hleft
    rw [hrev y x]
  simp only [hterm, sum_sub_distrib, sum_add_distrib, hleft, hright, ← mul_sum]
  change squareMass d f + squareMass d f - 2 * scalar d f (applyKernel K f) =
    2 * squareMass d f - 2 * scalar d f (applyKernel K f)
  ring

theorem signed_squareMass (d sign f : V → ℝ) (hsign : ∀ x, (sign x)^2 = 1) :
    squareMass d (fun x => sign x * f x) = squareMass d f := by
  unfold squareMass
  simp only [mul_pow, hsign, one_mul]

theorem signed_scalar_applyKernel (d : V → ℝ) (K : V → V → ℝ) (sign f : V → ℝ)
    (hsign : ∀ x, (sign x)^2 = 1) (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) :
    scalar d (fun x => sign x * f x) (applyKernel K (fun x => sign x * f x)) =
      -scalar d f (applyKernel K f) := by
  simp only [scalar, applyKernel_signed K sign f hflip, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  calc
    _ = -((sign x)^2 * (d x * f x * applyKernel K f x)) := by ring
    _ = _ := by rw [hsign, one_mul]

variable [DecidableEq V] [Nonempty V]

/-- The quadratic form of a bipartite kernel on vectors whose mean is zero
on each side is bounded in both signs by its conductance. -/
theorem rayleigh_abs_le (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hK : ∀ x y, 0 ≤ K x y)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hsign : ∀ x, (sign x)^2 = 1) (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset V, h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤
      Erdos642FiniteCoarea.cut (fun x y => d x * K x y) S)
    (f : V → ℝ) (hf : centered d sign f) :
    |scalar d f (applyKernel K f)| ≤ (1 - h^2/8) * squareMass d f := by
  have one_sided (g : V → ℝ) (hg : ∑ x : V, d x * g x = 0) :
      scalar d g (applyKernel K g) ≤ (1 - h^2/8) * squareMass d g := by
    have he := Erdos642FiniteCoarea.conductance_imp_poincare (fun x y => d x * K x y) d
      (fun x y => mul_nonneg (hd x) (hK x y)) hrev
      (fun x => by rw [← mul_sum, hrow, mul_one]) hh hcut g hg
    change h^2 * squareMass d g ≤ _ at he
    rw [energy_as_quadratic d K hrev hrow] at he
    linarith only [he]
  refine abs_le.mpr ⟨?_, one_sided f hf.1⟩
  have hneg := one_sided (fun x => sign x * f x) hf.2
  rw [signed_squareMass d sign f hsign, signed_scalar_applyKernel d K sign f hsign hflip] at hneg
  linarith only [hneg]

omit [DecidableEq V] [Nonempty V] in
/-- Polarization yields squared-norm contraction using only finite real sums. -/
theorem squared_norm_contraction (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (f : V → ℝ) (hf : centered d sign f) :
    squareMass d (applyKernel K f) ≤ a * squareMass d f := by
  let g := applyKernel K f
  have hg : centered d sign g := centered_applyKernel d K sign f hrev hrow hflip hf
  have hadd : centered d sign (fun x => f x + g x) := by
    constructor <;> simp only [mul_add, sum_add_distrib, hf.1, hf.2, hg.1, hg.2, zero_add]
  have hsub : centered d sign (fun x => f x - g x) := by
    constructor <;> simp only [mul_sub, sum_sub_distrib, hf.1, hf.2, hg.1, hg.2, sub_zero]
  have hsym : scalar d f (applyKernel K g) = squareMass d g := by
    rw [scalar_applyKernel_symm d K hrev, scalar_self]
  have hquad :
      scalar d (fun x => f x + g x) (applyKernel K (fun x => f x + g x)) -
        scalar d (fun x => f x - g x) (applyKernel K (fun x => f x - g x)) =
      4 * squareMass d g := by
    simp only [applyKernel_add, applyKernel_sub, scalar, ← sum_sub_distrib]
    calc
      _ = 2 * (scalar d f (applyKernel K g) + scalar d g g) := by
        simp only [scalar, mul_add, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by dsimp only [g]; ring
      _ = _ := by rw [hsym, scalar_self]; ring
  have hmass : squareMass d (fun x => f x + g x) + squareMass d (fun x => f x - g x) =
      2 * (squareMass d f + squareMass d g) := by
    simp only [squareMass, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hup := (abs_le.mp (hbound _ hadd)).2
  have hlo := (abs_le.mp (hbound _ hsub)).1
  have hboth : 4 * squareMass d g ≤ 2 * (a * (squareMass d f + squareMass d g)) := by
    rw [← hquad, ← mul_left_comm, ← hmass, mul_add]
    linarith only [hup, hlo]
  have hp : 0 ≤ squareMass d g := sum_nonneg fun x _ => mul_nonneg (hd x) (sq_nonneg _)
  have hscale := mul_le_mul_of_nonneg_right ha hp
  linarith only [hboth, hscale]

omit [DecidableEq V] [Nonempty V] in
/-- The k-step action on a payoff function, with the start vertex as argument. -/
def evolve (K : V → V → ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => f
  | n + 1 => applyKernel K (evolve K f n)

omit [DecidableEq V] [Nonempty V] in
theorem evolve_sub (K : V → V → ℝ) (f g : V → ℝ) (k : ℕ) :
    evolve K (fun x => f x - g x) k = fun x => evolve K f k x - evolve K g k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [evolve, ih, applyKernel_sub]

omit [DecidableEq V] [Nonempty V] in
theorem evolve_centered (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    (f : V → ℝ) (hf : centered d sign f) (k : ℕ) :
    centered d sign (evolve K f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact centered_applyKernel d K sign _ hrev hrow hflip ih

omit [DecidableEq V] [Nonempty V] in
/-- Squared norm after k steps on the simultaneous mean-zero subspace. -/
theorem evolve_squareMass_le (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (f : V → ℝ) (hf : centered d sign f) (k : ℕ) :
    squareMass d (evolve K f k) ≤ a^k * squareMass d f := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    have hcen := evolve_centered d K sign hrev hrow hflip f hf k
    calc
      _ ≤ a * squareMass d (evolve K f k) :=
        squared_norm_contraction d K sign hd hrev hrow hflip ha1 hbound _ hcen
      _ ≤ a * (a^k * squareMass d f) := mul_le_mul_of_nonneg_left ih ha
      _ = _ := by rw [pow_succ]; ring

omit [DecidableEq V] [Nonempty V] in
theorem applyKernel_sign (K : V → V → ℝ) (sign : V → ℝ)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (x : V) :
    applyKernel K sign x = -sign x := by
  have hOne : applyKernel K (fun _ => 1) x = 1 := by simpa only [applyKernel, mul_one] using hrow x
  simpa only [mul_one, hOne] using applyKernel_signed K sign (fun _ => 1) hflip x

omit [DecidableEq V] [Nonempty V] in
theorem weighted_sign_zero (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) :
    (∑ x : V, d x * sign x) = 0 := by
  have he := weighted_sum_applyKernel d K hrev hrow sign
  simp only [applyKernel_sign K sign hrow hflip, mul_neg, sum_neg_distrib] at he
  linarith

omit [DecidableEq V] [Nonempty V] in
theorem evolve_affine_sign (K : V → V → ℝ) (sign : V → ℝ)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (c s : ℝ) (k : ℕ) (u : V) :
    evolve K (fun x => c * (1 + sign x * s)) k u =
      c * (1 + (-1 : ℝ)^k * sign u * s) := by
  induction k generalizing u with
  | zero => simp [evolve]
  | succ k ih =>
    simp only [evolve, applyKernel, ih]
    have hterm (x : V) :
        K u x * (c * (1 + (-1 : ℝ)^k * sign x * s)) =
          c * K u x + c * ((-1 : ℝ)^k * s) * (K u x * sign x) := by ring
    simp only [hterm, sum_add_distrib, ← mul_sum, hrow u, mul_one]
    have hsign : (∑ x : V, K u x * sign x) = -sign u := applyKernel_sign K sign hrow hflip u
    rw [hsign, pow_succ]
    ring

omit [Nonempty V] in
/-- Pointwise mixing around the degree-weighted parity correction. -/
theorem evolve_point_error (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 < d x)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hsign : ∀ x, (sign x)^2 = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (k : ℕ) (u v : V) :
    |evolve K (fun x => if x = v then 1 else 0) k u -
      (d v / ∑ x : V, d x) * (1 + (-1 : ℝ)^k * sign u * sign v)| ≤
        Real.sqrt (a^k * d v / d u) := by
  classical
  let D := ∑ x : V, d x
  let c := d v / D
  let p (x : V) : ℝ := if x = v then 1 else 0
  let b (x : V) := c * (1 + sign x * sign v)
  let f (x : V) := p x - b x
  have hD : 0 < D :=
    (hd v).trans_le (single_le_sum (f := d) (fun x _ => (hd x).le) (mem_univ v))
  have hc : c * D = d v := div_mul_cancel₀ _ hD.ne'
  have hsd := weighted_sign_zero d K sign hrev hrow hflip
  have hpsum : (∑ x : V, d x * p x) = d v := by simp [p, mul_ite]
  have hpSign : (∑ x : V, d x * (sign x * p x)) = d v * sign v := by simp [p, mul_ite]
  have hbTerm (x : V) : d x * b x = c * d x + (c * sign v) * (d x * sign x) := by
    dsimp only [b]
    ring
  have hbsum : (∑ x : V, d x * b x) = d v := by
    simp only [hbTerm, sum_add_distrib, ← mul_sum, hsd, mul_zero, add_zero]
    exact hc
  have hbSignTerm (x : V) : d x * (sign x * b x) =
      c * (d x * sign x) + (c * sign v) * d x := by
    dsimp only [b]
    linear_combination (c * sign v * d x) * hsign x
  have hbSign : (∑ x : V, d x * (sign x * b x)) = d v * sign v := by
    simp only [hbSignTerm, sum_add_distrib, ← mul_sum, hsd, mul_zero, zero_add]
    calc
      c * sign v * D = (c * D) * sign v := by ring
      _ = _ := by rw [hc]
  have hf : centered d sign f := by
    constructor <;> simp only [f, mul_sub, sum_sub_distrib, hpsum, hpSign, hbsum, hbSign, sub_self]
  have horthTerm (x : V) : d x * f x * b x =
      c * (d x * f x) + (c * sign v) * (d x * (sign x * f x)) := by
    dsimp only [b]
    ring
  have horth : scalar d f b = 0 := by
    simp only [scalar, horthTerm, sum_add_distrib, ← mul_sum, hf.1, hf.2, mul_zero, add_zero]
  have hpEq (x : V) : p x = f x + b x := by
    dsimp only [f]
    ring
  have hMassSplit : squareMass d p =
      squareMass d f + 2 * scalar d f b + squareMass d b := by
    simp only [squareMass, scalar, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [hpEq x]
    ring
  have hpMass : squareMass d p = d v := by simp [squareMass, p, ite_pow, mul_ite]
  have hMass : squareMass d f ≤ d v := by
    have hnonneg : 0 ≤ squareMass d b := sum_nonneg fun x _ => mul_nonneg (hd x).le (sq_nonneg _)
    linarith only [hMassSplit, horth, hpMass, hnonneg]
  have he := evolve_squareMass_le d K sign (fun x => (hd x).le) hrev hrow hflip ha ha1
    hbound f hf k
  have hu : d u * (evolve K f k u)^2 ≤ squareMass d (evolve K f k) :=
    single_le_sum (fun x _ => mul_nonneg (hd x).le (sq_nonneg _)) (mem_univ u)
  have hsq : (evolve K f k u)^2 ≤ a^k * d v / d u :=
    (le_div_iff₀ (hd u)).mpr (by
      rw [mul_comm]
      exact hu.trans (he.trans (mul_le_mul_of_nonneg_left hMass (pow_nonneg ha _))))
  have habs := Real.le_sqrt_of_sq_le
    (show |evolve K f k u|^2 ≤ a^k * d v / d u by simpa only [sq_abs] using hsq)
  change |evolve K (fun x => p x - b x) k u| ≤ _ at habs
  simp only [evolve_sub, b, evolve_affine_sign K sign hrow hflip] at habs
  exact habs

end Erdos642BipartiteContraction

end Erdos642BipartiteContractionFile

section Erdos642ExpansionConductanceFile

/- Finite cut conductance for the expanding graphs in Erdős 642. -/

namespace Erdos642ExpansionConductance

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A neighborhood count regarded as a weight. -/
def adjWeight (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The unnormalized degree measure of a vertex set. -/
def degreeVolume (S : Finset V) : ℝ := ∑ v ∈ S, (G.degree v : ℝ)

/-- Every crossing edge is counted once, oriented from the set to its complement. -/
def cutCapacity (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, adjWeight G u v

omit [Fintype V] [DecidableEq V] in
theorem adjWeight_nonneg (u v : V) : 0 ≤ adjWeight G u v := by
  unfold adjWeight
  split <;> positivity

omit [Fintype V] [DecidableEq V] in
theorem adjWeight_symm (u v : V) : adjWeight G u v = adjWeight G v u := by
  simp only [adjWeight, adj_comm (G := G) (u := u) (v := v)]

omit [DecidableEq V] in
theorem sum_adjWeight (u : V) : ∑ v : V, adjWeight G u v = (G.degree u : ℝ) := by
  unfold adjWeight
  simp only [← Finset.sum_filter, ← G.neighborFinset_eq_filter,
    Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_one]

theorem cutCapacity_compl (S : Finset V) : cutCapacity G Sᶜ = cutCapacity G S := by
  unfold cutCapacity
  rw [compl_compl, sum_comm]
  simp only [adjWeight_symm G]

theorem cutCapacity_eq_ncard (S : Finset V) :
    cutCapacity G S =
      ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ) := by
  classical
  let pairs := (S ×ˢ Sᶜ).filter (fun uv : V × V => G.Adj uv.1 uv.2)
  let m (uv : V × V) : Sym2 V := s(uv.1, uv.2)
  have hpairs : cutCapacity G S = (pairs.card : ℝ) := by
    rw [show (pairs.card : ℝ) = ∑ x ∈ pairs, (1 : ℝ) by simp]
    dsimp only [pairs, cutCapacity, adjWeight]
    rw [sum_filter, sum_product]
  have hinj : Set.InjOn m (pairs : Set (V × V)) := by
    rintro ⟨u, v⟩ huv ⟨x, y⟩ hxy heq
    change s(u, v) = s(x, y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have ha := mem_product.mp (mem_filter.mp huv).1
      have hb := mem_product.mp (mem_filter.mp hxy).1
      exact ((mem_compl.mp hb.2) ha.1).elim
  rw [hpairs, ← card_image_of_injOn hinj, Set.ncard_eq_toFinset_card]
  congr 2
  ext e
  simp only [mem_image, Set.Finite.mem_toFinset, Set.mem_sep_iff]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    have hp := mem_product.mp (mem_filter.mp huv).1
    exact ⟨(G.mem_edgeSet).mpr (mem_filter.mp huv).2,
      u, v, hp.1, mem_compl.mp hp.2, rfl⟩
  · rintro ⟨he, u, v, hu, hv, rfl⟩
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_compl.mpr hv⟩,
      (G.mem_edgeSet).mp he⟩, rfl⟩

/-- Cardinal expansion and a uniform degree upper bound imply volume conductance. -/
theorem min_volume_conductance {a D : ℝ} (ha : 0 ≤ a) (hD : 0 < D)
    (hmax : ∀ x, (G.degree x : ℝ) ≤ D)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → a * S.card ≤ cutCapacity G S)
    (S : Finset V) :
    (a / D) * min (degreeVolume G S) (degreeVolume G Sᶜ) ≤ cutCapacity G S := by
  have hvol (T : Finset V) : degreeVolume G T ≤ D * T.card := by
    calc
      degreeVolume G T ≤ ∑ _ ∈ T, D := sum_le_sum fun v _ => hmax v
      _ = _ := by simp [mul_comm]
  have hcoef : 0 ≤ a / D := div_nonneg ha hD.le
  have hcancel (T : Finset V) : (a / D) * (D * T.card) = a * T.card := by
    field_simp
  by_cases hs : 2 * S.card ≤ Fintype.card V
  · exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hvol S)) hcoef).trans
      ((hcancel S).le.trans (hexp S hs))
  · have hsc : 2 * Sᶜ.card ≤ Fintype.card V := by
      rw [card_compl]
      omega
    rw [← cutCapacity_compl G S]
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hvol Sᶜ)) hcoef).trans
      ((hcancel Sᶜ).le.trans (hexp Sᶜ hsc))

/-- The exact conductance form of the average-degree expansion in DMMS. -/
theorem conductance_of_average_degree_expansion [Nonempty V]
    {lam K av : ℝ} (hlam : 0 ≤ lam) (hK : 0 < K) (hav : 0 < av)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hreg : ∀ x y, (G.degree x : ℝ) ≤ K * (G.degree y : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      lam * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ))
    (S : Finset V) :
    (lam / K) * min (degreeVolume G S) (degreeVolume G Sᶜ) ≤ cutCapacity G S := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmax (x : V) : (G.degree x : ℝ) ≤ K * av := by
    calc
      (G.degree x : ℝ) = (∑ _ : V, (G.degree x : ℝ)) / Fintype.card V := by
        simp [hV.ne']
      _ ≤ (∑ y : V, K * (G.degree y : ℝ)) / Fintype.card V :=
        div_le_div_of_nonneg_right (sum_le_sum fun y _ => hreg x y) hV.le
      _ = K * av := by rw [← mul_sum, hMean, mul_div_assoc]
  have hratio : (lam * av) / (K * av) = lam / K := by
    field_simp
  rw [← hratio]
  apply min_volume_conductance G (mul_nonneg hlam hav.le) (mul_pos hK hav) hmax _ S
  intro T hT
  rw [cutCapacity_eq_ncard]
  exact hexp T hT

end Erdos642ExpansionConductance

end Erdos642ExpansionConductanceFile

section Erdos642WalkMixingFile

/- Quantitative mixing of the finite graph walk, including its parity correction. -/

namespace Erdos642WalkMixing

open Finset SimpleGraph
open scoped BigOperators

/-- A conservative integral mixing scale leaves room for rounding. -/
theorem sqrt_error_at_scale {L M r : ℝ} (hL : 1 ≤ L) (hM : 100 ≤ M)
    (hr : 0 ≤ r) (hr100 : r ≤ 100) {t : ℕ}
    (ht : 10^9 * L^2 * Real.log M ≤ (t : ℝ)) :
    Real.sqrt ((1 - (1 / (1000*L))^2/8)^t * r) ≤ 1 / M^2 := by
  let z := (1 / (1000*L))^2 / 8
  have hL₀ : 0 < L := by linarith
  have hM₀ : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hz : z = 1 / (8000000 * L^2) := by
    dsimp only [z]
    field_simp
    ring
  have hden : (0 : ℝ) < 8000000 * L^2 := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz]
    apply (div_le_one hden).mpr
    nlinarith only [hL, sq_nonneg (L - 1)]
  have hzt : 8 * Real.log M ≤ z * (t : ℝ) := by
    rw [hz, one_div_mul_eq_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = 64000000 * L^2 * Real.log M := by ring
      _ ≤ 10^9 * L^2 * Real.log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)) hlog
      _ ≤ _ := ht
  have hpow : (1-z)^t ≤ Real.exp (-(8*Real.log M)) := by
    calc
      _ ≤ Real.exp (-z)^t := pow_le_pow_left₀ (sub_nonneg.mpr hz1) (by
        simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-z)) _
      _ = Real.exp (-(z*(t:ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hzt)
  have hexp : Real.exp (-(8*Real.log M)) = 1 / M^8 := by
    rw [Real.exp_neg, show (8 : ℝ) * Real.log M = (8 : ℕ) * Real.log M from rfl,
      Real.exp_nat_mul, Real.exp_log hM₀, one_div]
  change Real.sqrt ((1-z)^t * r) ≤ 1 / M^2
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ Real.exp (-(8*Real.log M)) * 100 :=
      mul_le_mul hpow hr100 hr (Real.exp_nonneg _)
    _ = 100 / M^8 := by rw [hexp]; ring
    _ ≤ (1 / M^2)^2 := by
      rw [div_pow, one_pow, ← pow_mul]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      norm_num only [Nat.reduceMul, one_mul]
      have hM4 : 100 ≤ M^4 := hM.trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ M by linarith)
          (by decide : (1 : ℕ) ≤ 4)))
      calc
        _ ≤ M^4 * M^4 := mul_le_mul_of_nonneg_right hM4 (by positivity)
        _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem evolve_point_eq_walkWeight (t : ℕ) (u v : V) :
    Erdos642BipartiteContraction.evolve (Erdos642RandomWalkKernel.step G)
      (fun x => if x = v then 1 else 0) t u =
      Erdos642RandomWalkKernel.walkWeight G t u v := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp only [Erdos642BipartiteContraction.evolve,
      Erdos642BipartiteContraction.applyKernel, Erdos642RandomWalkKernel.walkWeight_succ, ih]

lemma sign_of_fin_two (i : Fin 2) : (((-1 : ℝ)^i.val)^2) = 1 := by
  fin_cases i <;> norm_num

lemma sign_flip_of_fin_two {i j : Fin 2} (h : i ≠ j) :
    (-1 : ℝ)^j.val = -((-1 : ℝ)^i.val) := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Pointwise walk mixing on the parity-compatible side of a bipartite graph. -/
theorem parity_walk_error [Nonempty V] (C : G.Coloring (Fin 2)) (hPos : ∀ u, 0 < G.degree u)
    {h : ℝ} (hh : 0 ≤ h) (hupper : h^2 ≤ 8)
    (hcut : ∀ S : Finset V, h * min
        (Erdos642ExpansionConductance.degreeVolume G S)
        (Erdos642ExpansionConductance.degreeVolume G Sᶜ) ≤
      Erdos642ExpansionConductance.cutCapacity G S)
    (t : ℕ) (u v : V) (hparity : ((C u).val + (C v).val + t) ≡ 0 [MOD 2]) :
    |Erdos642RandomWalkKernel.walkWeight G t u v -
        (2 * (G.degree v : ℝ) / ∑ x : V, (G.degree x : ℝ))| ≤
      Real.sqrt ((1 - h^2/8)^t * (G.degree v : ℝ) / (G.degree u : ℝ)) := by
  let d (x : V) := (G.degree x : ℝ)
  let K := Erdos642RandomWalkKernel.step G
  let sign (x : V) := (-1 : ℝ)^(C x).val
  have hd (x : V) : 0 < d x := by
    change (0 : ℝ) < (G.degree x : ℝ)
    exact_mod_cast hPos x
  have hK (x y : V) : 0 ≤ K x y := Erdos642RandomWalkKernel.step_nonneg G x y
  have hrev (x y : V) : d x * K x y = d y * K y x := by
    simpa only [d, K, Erdos642RandomWalkKernel.walkWeight_one] using
      Erdos642RandomWalkKernel.walkWeight_balance G hPos 1 x y
  have hrow (x : V) : ∑ y : V, K x y = 1 := Erdos642RandomWalkKernel.sum_step G hPos x
  have hsign (x : V) : (sign x)^2 = 1 := sign_of_fin_two (C x)
  have hflip (x y : V) (hxy : K x y ≠ 0) : sign y = -sign x := by
    apply sign_flip_of_fin_two
    apply C.map_adj
    exact (Erdos642RandomWalkKernel.step_pos_iff_adj G x y).mp
      (lt_of_le_of_ne (hK x y) (Ne.symm hxy))
  have hw (x y : V) : d x * K x y = Erdos642ExpansionConductance.adjWeight G x y := by
    by_cases ha : G.Adj x y <;>
      simp [d, K, Erdos642RandomWalkKernel.step, Erdos642ExpansionConductance.adjWeight, ha, (hd x).ne']
  have hcut' (S : Finset V) : h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤
      Erdos642FiniteCoarea.cut (fun x y => d x * K x y) S := by
    simpa only [Erdos642FiniteCoarea.cut, hw, Erdos642ExpansionConductance.cutCapacity,
      Erdos642ExpansionConductance.degreeVolume] using hcut S
  have hbound := Erdos642BipartiteContraction.rayleigh_abs_le d K sign
    (fun x => (hd x).le) hK hrev hrow hsign hflip hh hcut'
  have hErr := Erdos642BipartiteContraction.evolve_point_error d K sign hd hrev hrow hsign hflip
    (a := 1 - h^2/8) (by linarith only [hupper]) (by linarith only [sq_nonneg h]) hbound t u v
  rw [evolve_point_eq_walkWeight G] at hErr
  have heven : Even (t + (C u).val + (C v).val) := by
    rw [Nat.even_iff]
    change ((C u).val + (C v).val + t) % 2 = 0 % 2 at hparity
    simpa only [Nat.add_comm t ((C u).val + (C v).val), Nat.add_assoc] using hparity
  have hparity' : (-1 : ℝ)^t * sign u * sign v = 1 := by
    dsimp only [sign]
    rw [← pow_add, ← pow_add, heven.neg_one_pow]
  rw [hparity'] at hErr
  rw [show (d v / ∑ x : V, d x) * (1+1) = 2*d v / ∑ x : V, d x by ring] at hErr
  exact hErr

/-- The endpoint estimates used in the forest and self-avoidance arguments. -/
private theorem uniform_walk_bounds_with_slack [Nonempty V] (C : G.Coloring (Fin 2))
    (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
        (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
          1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v) := by
  classical
  let M := (Fintype.card V : ℝ)
  let d (v : V) := (G.degree v : ℝ)
  let D := ∑ x : V, d x
  let h := 1 / (1000*L)
  have hM : 100 ≤ M := by
    change (100 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hsize
  have hM₀ : 0 < M := by linarith
  have hL₀ : 0 < L := by linarith
  have hd (v : V) : 0 < d v := by
    change (0 : ℝ) < (G.degree v : ℝ)
    exact_mod_cast hPos v
  have hD : 0 < D := by
    inhabit V
    exact (hd default).trans_le (single_le_sum (f := d) (fun x _ => (hd x).le)
      (mem_univ default))
  have hav : 0 < av := by rw [hMean]; exact div_pos hD hM₀
  have hcut (S : Finset V) :
      h * min (Erdos642ExpansionConductance.degreeVolume G S)
          (Erdos642ExpansionConductance.degreeVolume G Sᶜ) ≤
        Erdos642ExpansionConductance.cutCapacity G S := by
    have he := Erdos642ExpansionConductance.conductance_of_average_degree_expansion G
      (lam := 1/(10*L)) (K := 100) (by positivity) (by norm_num) hav hMean hreg hexp S
    rw [show (1 / (10 * L))/100 = h by dsimp only [h]; ring] at he
    exact he
  have hh₀ : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by dsimp only [h]; exact (div_le_one (by positivity)).2 (by linarith)
  have hh8 : h^2 ≤ 8 := by nlinarith [mul_nonneg hh₀.le (sub_nonneg.mpr hh1)]
  have hLog : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le hM₀).2
    linarith only [Real.exp_one_lt_d9, hM]
  let p := 10^9 * L^2 * Real.log M
  let k := ⌈p⌉₊
  have hp : 1 ≤ p := by
    have hl : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L - 1)]
    dsimp only [p]
    have hcoeff : (1:ℝ) ≤ 10^9 * L^2 := by nlinarith only [hl]
    simpa only [mul_one] using mul_le_mul hcoeff hLog (by norm_num) (by positivity)
  have hkreal : p ≤ (k:ℝ) := Nat.le_ceil p
  have hk : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := (by linarith : (0:ℝ) < p).trans_le hkreal
    exact_mod_cast this
  refine ⟨k, hk, ?_, ?_⟩
  · have hceil : (k : ℝ) < p + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ p)
    change (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log M
    have hratio : 2 * 10^9 * L^2 * Real.log M = 2*p := by dsimp only [p]; ring
    rw [hratio]
    linarith
  intro t ht u v
  have ht' : p ≤ (t : ℝ) := hkreal.trans (by exact_mod_cast ht)
  by_cases hp' : ((C u).val + (C v).val + t) ≡ 0 [MOD 2]
  · have hratio : d v / d u ≤ 100 := (div_le_iff₀ (hd u)).2 (hreg v u)
    have he := (parity_walk_error G C hPos hh₀.le hh8 hcut t u v hp').trans (by
      simpa only [h, d, div_eq_mul_inv, mul_assoc] using
        sqrt_error_at_scale hL hM (div_nonneg (hd v).le (hd u).le) hratio ht')
    change |Erdos642RandomWalkKernel.walkWeight G t u v - 2*d v/D| ≤ 1/M^2 at he
    have hlo : D ≤ M * (100 * d v) := by
      calc
        D ≤ ∑ _ : V, 100 * d v := sum_le_sum fun u _ => hreg u v
        _ = _ := by simp [M]
    have hhi : M * d v ≤ 100 * D := by
      calc
        M * d v = ∑ _ : V, d v := by simp [M]
        _ ≤ ∑ x : V, 100 * d x := sum_le_sum fun x _ => hreg v x
        _ = _ := by rw [← mul_sum]
    have hloBase : 2/(100*M) ≤ 2*d v/D :=
      (div_le_div_iff₀ (by positivity) hD).2 (by nlinarith only [hlo])
    have hhiBase : 2*d v/D ≤ 200/M :=
      (div_le_div_iff₀ hD hM₀).2 (by nlinarith only [hhi])
    have hsmall : 1/M^2 ≤ 1/(100*M) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hM hM₀.le]
    have hlarge : 1/(100*M) ≤ 200/M := by
      apply (div_le_div_iff₀ (by positivity) hM₀).2
      linarith
    have hl' : 2/(100*M) = 2*(1/(100*M)) := by ring
    have hh' : 400/M = 2*(200/M) := by ring
    obtain ⟨hleft, hright⟩ := abs_le.mp he
    change Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400/M ∧
      (_ → 1/(100*M) ≤ Erdos642RandomWalkKernel.walkWeight G t u v)
    rw [hh']
    refine ⟨by linarith only [hright, hhiBase, hsmall, hlarge], fun _ => ?_⟩
    linarith only [hleft, hsmall, hl', hloBase]
  · have hwrong : ((C u).val + (C v).val + t) ≡ 1 [MOD 2] := by
      change ((C u).val + (C v).val + t) % 2 ≠ 0 % 2 at hp'
      change ((C u).val + (C v).val + t) % 2 = 1 % 2
      omega
    rw [Erdos642RandomWalkKernel.walkWeight_zero_of_wrong_parity G C t u v hwrong]
    exact ⟨by positivity, fun q => (hp' q).elim⟩

/-- An odd common stride ensures each residue sequence alternates bipartition sides. -/
theorem uniform_walk_bounds_odd [Nonempty V] (C : G.Coloring (Fin 2)) (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ (k : ℝ) ≤ 10^10 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
        (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
          1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v) := by
  obtain ⟨j, hj, hjBound, hjMix⟩ :=
    uniform_walk_bounds_with_slack G C hPos hreg hsize hL hMean hexp
  refine ⟨2*j+1, by omega, ⟨j, rfl⟩, ?_, fun t ht => hjMix t (by omega)⟩
  let M := (Fintype.card V : ℝ)
  have hM : (100 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsize
  have hLog : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le (by dsimp [M]; linarith)).2
    dsimp only [M]
    linarith only [Real.exp_one_lt_d9, hM]
  have hUnit : 1 ≤ 10^9 * L^2 * Real.log M := by
    have hLp : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-1)]
    have hc : (1 : ℝ) ≤ 10^9 * L^2 := by nlinarith only [hLp]
    simpa only [mul_one] using mul_le_mul hc hLog (by norm_num) (by positivity)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  change 2 * (j : ℝ) + 1 ≤ 10^10 * L^2 * Real.log M
  change (j : ℝ) ≤ 2 * 10^9 * L^2 * Real.log M at hjBound
  nlinarith only [hjBound, hUnit]

theorem uniform_walk_bounds [Nonempty V] (C : G.Coloring (Fin 2)) (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 10^10 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
        (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
          1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v) := by
  obtain ⟨k, hk, _, hBound, hMix⟩ :=
    uniform_walk_bounds_odd G C hPos hreg hsize hL hMean hexp
  exact ⟨k, hk, hBound, hMix⟩

end Erdos642WalkMixing

end Erdos642WalkMixingFile

namespace Twin
open Filter Asymptotics Finset SimpleGraph
open scoped BigOperators Sym2

/-- 单射图同态保留同顶点集、边不交的两个圈。 -/
theorem twins_map {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : H →g G) (hf : Function.Injective f)
    (h : OMA.S_erdos_585.HasTwinCycles H) : OMA.S_erdos_585.HasTwinCycles G := by
  classical
  obtain ⟨u,v,p,q,hp,hq,hs,he⟩ := h
  refine ⟨f u,f v,p.map f,q.map f,hp.map hf,hq.map hf,?_,?_⟩
  · have hs' (a : Fin m) : a ∈ p.support ↔ a ∈ q.support := by
      simpa only [List.mem_toFinset] using
        (show a ∈ p.support.toFinset ↔ a ∈ q.support.toFinset by rw [hs])
    ext w
    simp only [Walk.support_map, List.mem_toFinset, List.mem_map, hs']
  · simpa only [Walk.edges_map] using List.disjoint_map (Sym2.map.injective hf) he

/-- 所需三个尺度的显式比较；整数步长采用五次对数的下取整。 -/
private theorem extraction_scales {x : ℝ} (hx : 10^12 ≤ x) :
    let L := ⌊x^5⌋₊
    10^12 ≤ L ∧ x ≤ (L : ℝ) ∧ (L : ℝ) ≤ x^5 ∧
      10^10*x^3 ≤ (L : ℝ) ∧ 100*x^2500 ≤ x^3000/(600*x) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hp : x^5 ≤ (⌊x^5⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (x^5)).le
  have hfloor : (⌊x^5⌋₊ : ℝ) ≤ x^5 := Nat.floor_le (by positivity)
  have hxpow4 : x ≤ x^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ (4 : ℕ))
  have h5 : x^5 = x^4*x := by ring
  have hxfloor : x ≤ (⌊x^5⌋₊ : ℝ) := by
    have hsq : x*x ≤ x^5 := by rw [h5]; exact mul_le_mul_of_nonneg_right hxpow4 hx0
    have htwice : 2*x ≤ x*x := mul_le_mul_of_nonneg_right hx2 hx0
    linarith only [hp, hsq, htwice, hx2]
  have h3 : 1 ≤ x^3 := one_le_pow₀ hx1
  have hsq : 2*10^10 ≤ x^2 := by nlinarith only [hx, sq_nonneg (x-1)]
  have hprod := mul_le_mul_of_nonneg_right hsq (show 0 ≤ x^3 by positivity)
  have h5' : x^2*x^3 = x^5 := by ring
  rw [h5'] at hprod
  refine ⟨?_,hxfloor,hfloor,?_,?_⟩
  · exact_mod_cast (show (10^12 : ℝ) ≤ (⌊x^5⌋₊ : ℝ) from hx.trans hxfloor)
  · nlinarith only [hprod,hp,h3]
  · apply (le_div_iff₀ (show 0 < 600*x by positivity)).2
    have h499 : (60000 : ℝ) ≤ x^499 := by
      have := pow_le_pow_right₀ hx1 (by decide : 1 ≤ (499 : ℕ))
      simp only [pow_one] at this
      linarith only [hx,this]
    have hh := mul_le_mul_of_nonneg_left h499 (show 0 ≤ x^2501 by positivity)
    calc
      100*x^2500*(600*x) = x^2501*60000 := by ring
      _ ≤ x^2501*x^499 := hh
      _ = x^3000 := by rw [← pow_add]

private theorem extraction_degree_average {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] :
    2 * (H.edgeSet.ncard : ℝ) / m =
      (∑ v, (H.degree v : ℝ)) / (Fintype.card (Fin m) : ℝ) := by
  have hsum : (∑ v, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  rw [hsum, ← Set.ncard_coe_finset, H.coe_edgeFinset, Fintype.card_fin]

/-- 从抽取的扩张子图构造本题的 Host。 -/
private theorem host_of_extraction {n m : ℕ} (hn : 10^12 ≤ Real.log n)
    (hm : 0 < m) (hmn : m ≤ n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hb : H.IsBipartite)
    (hr : ∀ u v, (H.neighborSet u).ncard ≤ 100 * (H.neighborSet v).ncard)
    (ha : Real.log n ^ 3000 / (600 * Real.log n) ≤ 2 * (H.edgeSet.ncard : ℝ) / m)
    (hc : ∀ S : Finset (Fin m), 2*S.card ≤ m →
      (1/(10*Real.log n)) * (2*(H.edgeSet.ncard : ℝ)/m) * S.card ≤
        ({e ∈ H.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ c : H.Coloring (Fin 2), Host H c ⌊Real.log n ^ 5⌋₊ := by
  classical
  let x := Real.log n
  let L := ⌊x^5⌋₊
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hxpos : 0 < x := by linarith
  obtain ⟨hLlarge,hxL,hLupper,hmixscale,hdegreeScale⟩ := extraction_scales hn
  change 10^12 ≤ L at hLlarge
  change x ≤ (L : ℝ) at hxL
  change (L : ℝ) ≤ x^5 at hLupper
  change 10^10*x^3 ≤ (L : ℝ) at hmixscale
  change 100*x^2500 ≤ x^3000/(600*x) at hdegreeScale
  change x^3000/(600*x) ≤ 2*(H.edgeSet.ncard : ℝ)/m at ha
  let v₀ : Fin m := ⟨0,hm⟩
  letI : Nonempty (Fin m) := ⟨v₀⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnbr (v : Fin m) : (H.neighborSet v).ncard = H.degree v := by
    rw [Set.ncard_eq_toFinset_card']
    exact H.card_neighborFinset_eq_degree v
  have hreg (u v : Fin m) : H.degree u ≤ 100*H.degree v := by
    simpa only [hnbr] using hr u v
  have hregR (u v : Fin m) : (H.degree u : ℝ) ≤ 100*(H.degree v : ℝ) := by
    exact_mod_cast hreg u v
  have havg := extraction_degree_average H
  have hdeg (v : Fin m) : L^500 ≤ H.degree v := by
    have hsum : (∑ u, (H.degree u : ℝ)) ≤ (m : ℝ)*(100*(H.degree v : ℝ)) := by
      calc
        _ ≤ ∑ _u : Fin m, 100*(H.degree v : ℝ) := sum_le_sum fun u _ => hregR u v
        _ = _ := by simp
    have havgUpper : 2*(H.edgeSet.ncard : ℝ)/m ≤ 100*(H.degree v : ℝ) := by
      rw [havg, Fintype.card_fin]
      exact (div_le_iff₀ hmpos).2 (by simpa only [mul_comm] using hsum)
    have hd : x^2500 ≤ (H.degree v : ℝ) := by
      linarith only [hdegreeScale, ha, havgUpper]
    have hpow : (L : ℝ)^500 ≤ x^2500 := by
      calc
        _ ≤ (x^5)^500 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLupper _
        _ = _ := by rw [← pow_mul]
    exact_mod_cast hpow.trans hd
  have hLpos : 1 ≤ L := by omega
  have hLpow : L ≤ L^500 := by
    simpa only [pow_one] using pow_le_pow_right₀ hLpos (by decide : 1 ≤ (500 : ℕ))
  have hsize : L^500 ≤ m := (hdeg v₀).trans (Nat.le_of_lt (by
    simpa only [Fintype.card_fin] using H.degree_lt_card_verts v₀))
  have hm100 : 100 ≤ Fintype.card (Fin m) := by
    simp only [Fintype.card_fin]
    omega
  have hpos (v : Fin m) : 0 < H.degree v := by
    have := hdeg v
    omega
  have hlog : Real.log m ≤ x := Real.log_le_log hmpos (by exact_mod_cast hmn)
  obtain ⟨c⟩ := hb
  obtain ⟨k,hk,hkBound,hMix⟩ := Erdos642WalkMixing.uniform_walk_bounds H c hpos hregR
    hm100 hx1 havg (by simpa only [Fintype.card_fin] using hc)
  simp only [Fintype.card_fin] at hkBound hMix
  have hkL : k ≤ L := by
    have hk' : (k : ℝ) ≤ (L : ℝ) := calc
      _ ≤ 10^10*x^2*Real.log m := hkBound
      _ ≤ 10^10*x^2*x := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 10^10*x^3 := by ring
      _ ≤ _ := hmixscale
    exact_mod_cast hk'
  refine ⟨c, ⟨hLlarge,hsize,hlog.trans hxL,hdeg,hreg,?_,?_⟩⟩
  · intro t ht
    exact hMix t (hkL.trans ht)
  · intro S hS
    have hcoef : 1/(10*(L : ℝ)) ≤ 1/(10*x) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hxL (by norm_num))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ 2*(H.edgeSet.ncard : ℝ)/m))
      (Nat.cast_nonneg S.card)).trans (hc S hS)

set_option maxHeartbeats 3000000 in
/-- Host 中的双圈强迫性质给出指数为 3000 的全局上界。 -/
theorem upper_of_host
    (h : ∀ {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
      (c : G.Coloring (Fin 2)) (L : ℕ), Host G c L → OMA.S_erdos_585.HasTwinCycles G) :
    ∃ C : ℝ, (fun n : ℕ => (OMA.S_erdos_585.maxEdges n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n ^ C) := by
  classical
  refine ⟨((3000 : ℕ) : ℝ), Asymptotics.IsBigO.of_bound 1 ?_⟩
  have hlogTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Erdos642ExpansionH1.proved_h1, hlogTop.eventually_ge_atTop (10^12),
    eventually_ge_atTop (1 : ℕ)] with n hExtract hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : 1 ≤ Real.log n := by linarith
  have hxpos : 0 < Real.log n := by linarith
  have hbound (G : SimpleGraph (Fin n)) (hNo : ¬ OMA.S_erdos_585.HasTwinCycles G) :
      (G.edgeSet.ncard : ℝ) ≤ (n : ℝ)*Real.log n^3000 := by
    by_contra! he
    have hratio : Real.log n^3000 ≤ (G.edgeSet.ncard : ℝ)/n :=
      (le_div_iff₀ hnpos).2 (by simpa only [mul_comm] using he.le)
    have havg : Real.log n^3000 ≤ 2*(G.edgeSet.ncard : ℝ)/n :=
      hratio.trans (div_le_div_of_nonneg_right
        (by linarith only [show 0 ≤ (G.edgeSet.ncard : ℝ) by positivity]) hnpos.le)
    have hpow : Real.log n^2 ≤ Real.log n^3000 := pow_le_pow_right₀ hx1 (by decide)
    obtain ⟨m,hm,hmn,H,f,hf,hb,hr,ha,hc⟩ := hExtract G (hpow.trans havg)
    have ha' : Real.log n^3000/(600*Real.log n) ≤ 2*(H.edgeSet.ncard : ℝ)/m :=
      (div_le_div_of_nonneg_right havg (by positivity)).trans ha
    obtain ⟨c,hHost⟩ := host_of_extraction hn hm hmn H hb hr ha' hc
    exact hNo (twins_map f hf (h H c _ hHost))
  have hs : OMA.S_erdos_585.maxEdges n ≤ ⌊(n : ℝ)*Real.log n^3000⌋₊ := by
    apply csSup_le'
    rintro a ⟨G,hG,hNo⟩
    apply Nat.le_floor
    rw [← hG]
    exact hbound G hNo
  have hreal : (OMA.S_erdos_585.maxEdges n : ℝ) ≤ (n : ℝ)*Real.log n^3000 :=
    (show (OMA.S_erdos_585.maxEdges n : ℝ) ≤ (⌊(n : ℝ)*Real.log n^3000⌋₊ : ℝ) by
      exact_mod_cast hs).trans (Nat.floor_le (by positivity))
  simpa only [Real.rpow_ofNat, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (OMA.S_erdos_585.maxEdges n)),
    abs_of_nonneg (show 0 ≤ (n : ℝ)*Real.log n^3000 by positivity), one_mul] using hreal

end Twin

namespace Twin
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 2)) (L : ℕ)

def side {G : SimpleGraph (Fin m)} (c : G.Coloring (Fin 2)) (i : Fin 2) : Finset (Fin m) := univ.filter fun v => c v = i

def vol (A : Finset (Fin m)) : ℝ := ∑ v ∈ A, (G.degree v : ℝ)

def width (m L : ℕ) := m / L^100

def cloud (X : Finset (Fin m)) := X.biUnion (fun v => G.neighborFinset v)

def test (X : Finset (Fin m)) (j : Bool) : Finset (Fin m) :=
  if j then univ.filter fun v => (G.neighborFinset v \ cloud G X).card ≤ L^200
  else cloud G X

def Layer (i : Fin 2) (S : Finset (Fin m)) : Prop :=
  S ⊆ side c i ∧ S.card = width m L ∧
  ∀ (X : Finset (Fin m)) (j : Bool),
    let A := test G L X j ∩ side c i
    let μ := (width m L : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
    |((S ∩ A).card : ℝ) - μ| ≤ μ / (L : ℝ)^5 + (L : ℝ)^50 * (X.card + (1:ℝ))

def Allowed (F : SimpleGraph (Fin m)) : Prop :=
  ∀ v, (F.neighborSet v).ncard ≤ 2

end
end Twin

namespace Twin
open Finset
def RoundOK (m L : ℕ) : Prop :=
  ∀ (A : Finset (Fin m) → Bool → Finset (Fin m)) (p : Fin m → ℝ) (t : ℕ),
    (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) → (∑ x, p x) = t →
    ∃ S : Finset (Fin m), S.card = t ∧ (∀ x ∈ S, 0 < p x) ∧
      ∀ X j, let μ := ∑ x ∈ A X j, p x
             |((S ∩ A X j).card : ℝ) - μ| ≤ μ / (L:ℝ)^12 + (L:ℝ)^18 * (X.card + (1:ℝ))
end Twin

namespace Twin
open Finset SimpleGraph
noncomputable section
variable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (L : ℕ)
def Sparse (r : ℕ) (S : Finset (Fin m)) : Prop :=
  (S.card : ℝ) ≤ m / (L:ℝ)^r ∧
  ∀ (i : Fin 2) (X : Finset (Fin m)) (j : Bool),
    let A := test G L X j ∩ side c i
    ((S ∩ A).card : ℝ) ≤ A.card / (L : ℝ)^r + (L : ℝ)^(120-r) * (X.card + (1:ℝ))

def depth (L : ℕ) := Nat.log 2 (L^80)
def count (L : ℕ) := 2 ^ depth L
def Batch (i : Fin 2) (S : Finset (Fin m)) : Prop :=
  ∃ f : Fin (count L) → Finset (Fin m), (∀ t, Layer G c L i (f t)) ∧
    (∀ t u, t ≠ u → Disjoint (f t) (f u)) ∧ univ.biUnion f = S

def SeedOK : Prop :=
  ∀ (i : Fin 2) (Z : Finset (Fin m)), Sparse G c L 40 Z →
    ∃ S, Disjoint S Z ∧ Layer G c L i S ∧ Sparse G c L 92 S

def FillOK : Prop :=
  ∀ (i : Fin 2) (A B : Finset (Fin m)),
    A ⊆ side c i → B ⊆ side c i → Disjoint A B → A.card = B.card →
    Sparse G c L 40 (A ∪ B) →
    ∃ R, Disjoint R (A ∪ B) ∧ Batch G c L i (R ∪ A) ∧ Batch G c L i (R ∪ B)
end
end Twin

namespace Twin
abbrev Pins (w L : ℕ) := Fin w ⊕ (Fin (w-1) × Fin (2*L))

def flipPins {w L : ℕ} (π : Equiv.Perm (Fin w)) (b : Fin (w-1) → Bool) :
    Pins w L → Pins w L
  | .inl i => .inl (π i)
  | .inr (i,j) => .inr (i, if b i then ⟨(j.val+1) % (2*L), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ else j)

def OneOrbit {α : Type} (f : α → α) : Prop :=
  ∀ U : α → Prop, (∀ x, U x ↔ U (f x)) → ∀ x y, U x → U y
end Twin

namespace Twin
open Finset SimpleGraph Erdos642RandomWalkKernel
variable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]

def pathMid {t : ℕ} (p : Fin (t+1) → Fin m) : Finset (Fin m) :=
  (univ.filter fun i : Fin (t+1) => 0 < i.val ∧ i.val < t).image p

def GoodPath (t : ℕ) (a b : Fin m) (p : Fin (t+1) → Fin m) : Prop :=
  p 0 = a ∧ p (Fin.last t) = b ∧
  (∀ i : Fin t, G.Adj (p i.castSucc) (p i.succ)) ∧
  ∀ i j : Fin (t+1), i.val < j.val → p i = p j → i.val = 0 ∧ j.val = t

noncomputable def charge (L t : ℕ) (a b v : Fin m) : ℝ :=
  (L:ℝ) * ∑ i ∈ range t,
    (walkWeight G (i+1) a v + walkWeight G (i+1) b v)

def BridgeOK (c : G.Coloring (Fin 2)) (L : ℕ) : Prop :=
  ∀ t : ℕ, 4*L ≤ t → t ≤ 5*L → ∀ a b : Fin m,
    ((c a).val + (c b).val + t) ≡ 0 [MOD 2] →
    ∀ z : Fin m → ℝ, (∀ v, 0 ≤ z v) →
      ∃ p : Fin (t+1) → Fin m, GoodPath G t a b p ∧
        ∑ v ∈ pathMid p, z v ≤ ∑ v, charge G L t a b v * z v
end Twin

namespace Twin
open SimpleGraph Finset
variable {m : ℕ} {I : Type} [Fintype I]
structure Light (L r : ℕ) (Z : Finset (Fin m)) (u : I → Fin m → ℝ) : Prop where
  pos : ∀ i v, 0 ≤ u i v
  small : ∀ i v, (L:ℝ)^100 * u i v ≤ 1
  row : ∀ i, ∑ v, u i v ≤ (L:ℝ)^4
  col : ∀ v, (∑ i, u i v) ≤ 1 / (L:ℝ)^(r-6)
  avoid : ∀ i, ∑ v ∈ Z, u i v ≤ 1/8

variable (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) (L : ℕ)
def PackOK : Prop :=
  ∀ {I : Type} [Fintype I] (t r : ℕ), 4*L ≤ t → t ≤ 5*L → 60 ≤ r → r ≤ 90 →
  ∀ (Z : Finset (Fin m)), Sparse G c L r Z →
  ∀ a b : I → Fin m, Function.Injective a → Function.Injective b →
    (∀ i, a i ∈ Z) → (∀ i, b i ∈ Z) →
    (∀ i, ((c (a i)).val + (c (b i)).val + t) ≡ 0 [MOD 2]) →
    ∃ p : I → Fin (t+1) → Fin m, (∀ i, GoodPath G t (a i) (b i) (p i)) ∧
      (∀ i, Disjoint (pathMid (p i)) Z) ∧
      (∀ i j, i ≠ j → Disjoint (pathMid (p i)) (pathMid (p j))) ∧
      Sparse G c L (r-12) (Z ∪ univ.biUnion (fun i => pathMid (p i)))
end Twin

namespace Twin
open Finset SimpleGraph
open scoped Classical
variable {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) (L : ℕ)

def SwitchOK (w L : ℕ) (σ : Equiv.Perm (Pins w L)) : Prop :=
  ∀ π : Equiv.Perm (Fin w), ∃ b : Fin (w-1) → Bool,
    OneOrbit (fun x => flipPins π b (σ x))

structure Frame (D : Finset (Fin m)) where
  left : Pins (width m L) L → Fin m
  right : Pins (width m L) L → Fin m
  σ : Equiv.Perm (Pins (width m L) L)
  sw : SwitchOK (width m L) L σ
  p : Pins (width m L) L → Fin (4*L+1+1) → Fin m
  good : ∀ x, GoodPath G (4*L+1) (right x) (left (σ x)) (p x)
  inj : Function.Injective (Function.uncurry p)
  cover : ∀ v, v ∈ D ↔ ∃ x k, p x k = v
  adj : ∀ (i : Fin (width m L - 1)) (j : Fin (2*L)) (s : Bool),
    G.Adj (left (.inr (i,j))) (right (flipPins (Equiv.refl _) (fun _ => s) (.inr (i,j))))
  leftLayer : Layer G c L 0 (univ.image fun i => left (.inl i))
  rightLayer : Layer G c L 1 (univ.image fun i => right (.inl i))

def FramesOK : Prop :=
  ∃ A B : Finset (Fin m), Disjoint A B ∧ Sparse G c L 40 (A ∪ B) ∧
    (∀ i : Fin 2, (A ∩ side c i).card = (B ∩ side c i).card) ∧
    Nonempty (Frame G c L A) ∧ Nonempty (Frame G c L B)
end Twin

namespace Twin
open SimpleGraph Finset
variable {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} {L : ℕ} {D : Finset (Fin m)}

def AllowFour (F : SimpleGraph (Fin m)) : Prop :=
  ∀ v, (F.neighborSet v).ncard ≤ 4

def MatchOK (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (L : ℕ) : Prop :=
  ∀ {F : SimpleGraph (Fin m)}, AllowFour F →
    ∀ {i j : Fin 2} {S T : Finset (Fin m)}, i ≠ j →
      Layer G c L i S → Layer G c L j T →
      ∃ e : S ≃ T, ∀ v : S, G.Adj v (e v) ∧ ¬F.Adj v (e v)

def Pads (d : Frame G c L D) (F : SimpleGraph (Fin m)) (W : Finset (Fin m)) : Prop :=
  ∃ (π : Equiv.Perm (Fin (width m L))) (p : Fin (width m L) → List (Fin m)),
    (∀ i, (p i).Nodup) ∧
    (∀ i j, i ≠ j → (p i).Disjoint (p j)) ∧
    (∀ v, v ∈ W ↔ ∃ i, v ∈ p i) ∧
    (∀ i, (d.left (.inl i) :: (p i ++ [d.right (.inl (π i))])).IsChain
      (fun x y => G.Adj x y ∧ ¬F.Adj x y))

def Hard (d : Frame G c L D) (H : SimpleGraph (Fin m)) : Prop :=
  AllowFour H ∧ (∀ x y, H.Adj x y → x ∈ D ∧ y ∈ D) ∧
  (∀ x (i : Fin (4*L+1)), H.Adj (d.p x i.castSucc) (d.p x i.succ)) ∧
  (∀ (i : Fin (width m L - 1)) (j : Fin (2*L)) (s : Bool),
    H.Adj (d.left (.inr (i,j))) (d.right (flipPins (Equiv.refl _) (fun _ => s) (.inr (i,j)))))

def TourOK (G : SimpleGraph (Fin m)) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (f : I → I), Function.Injective f → OneOrbit f →
    ∀ (H : SimpleGraph (Fin m)) (U : Finset (Fin m)), 3 ≤ U.card →
    ∀ (a : I → Fin m) (p : I → List (Fin m)), (∀ i, (a i :: p i).Nodup) →
      (∀ i j, i ≠ j → (a i :: p i).Disjoint (a j :: p j)) →
      (∀ v, v ∈ U ↔ ∃ i, v ∈ (a i :: p i)) →
      (∀ i, (a i :: (p i ++ [a (f i)])).IsChain (fun x y => G.Adj x y ∧ H.Adj x y)) →
      ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ q.support.toFinset = U ∧ q.toSubgraph.spanningCoe ≤ H
end Twin

namespace Twin.RoundAux
open Finset
open scoped BigOperators

noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def fractional (q : V → ℝ) : Finset V := univ.filter (fun x => 0 < q x ∧ q x < 1)

def shift (q : V → ℝ) (i j : V) (z : ℝ) (x : V) : ℝ :=
  q x + (if x = i then z else 0) - (if x = j then z else 0)

lemma shift_left (q : V → ℝ) {i j : V} (hij : i ≠ j) (z : ℝ) :
    shift q i j z i = q i + z := by simp [shift, hij]

lemma shift_right (q : V → ℝ) {i j : V} (hij : i ≠ j) (z : ℝ) :
    shift q i j z j = q j - z := by simp [shift, hij.symm]

lemma shift_other (q : V → ℝ) {i j x : V} (hi : x ≠ i) (hj : x ≠ j) (z : ℝ) :
    shift q i j z x = q x := by simp [shift, hi, hj]

lemma shift_sum (q : V → ℝ) (i j : V) (z : ℝ) :
    (∑ x, shift q i j z x) = ∑ x, q x := by
  simp [shift, sum_add_distrib, sum_sub_distrib]

lemma shift_cube (q : V → ℝ) {i j : V} (hij : i ≠ j)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) {z : ℝ}
    (h₁ : -q i ≤ z) (h₂ : z ≤ 1 - q i)
    (h₃ : q j - 1 ≤ z) (h₄ : z ≤ q j) :
    ∀ x, 0 ≤ shift q i j z x ∧ shift q i j z x ≤ 1 := by
  intro x
  by_cases hi : x = i
  · subst x; rw [shift_left q hij]; constructor <;> linarith
  by_cases hj : x = j
  · subst x; rw [shift_right q hij]; constructor <;> linarith
  rw [shift_other q hi hj]; exact hq x

lemma fractional_shift_subset (q : V → ℝ) {i j : V}
    (hi : i ∈ fractional q) (hj : j ∈ fractional q) (z : ℝ) :
    fractional (shift q i j z) ⊆ fractional q := by
  intro x hx
  by_cases hxi : x = i
  · simpa [hxi] using hi
  by_cases hxj : x = j
  · simpa [hxj] using hj
  simpa only [fractional, mem_filter, mem_univ, true_and,
    shift_other q hxi hxj] using hx

lemma fractional_shift_lt (q : V → ℝ) {i j : V}
    (hi : i ∈ fractional q) (hj : j ∈ fractional q) (z : ℝ)
    (hend : shift q i j z i = 0 ∨ shift q i j z i = 1 ∨
      shift q i j z j = 0 ∨ shift q i j z j = 1) :
    (fractional (shift q i j z)).card < (fractional q).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fractional_shift_subset q hi hj z, ?_⟩
  intro heq
  have hi' : i ∈ fractional (shift q i j z) := heq.symm ▸ hi
  have hj' : j ∈ fractional (shift q i j z) := heq.symm ▸ hj
  simp only [fractional, mem_filter, mem_univ, true_and] at hi' hj'
  rcases hend with h | h | h | h <;> simp [h] at hi' hj'

def product (c q : V → ℝ) : ℝ := ∏ x, (1 + c x * q x)
def potential (w : I → ℝ) (c : I → V → ℝ) (q : V → ℝ) : ℝ :=
  ∑ r, w r * product (c r) q

lemma product_pair (f : V → ℝ) {i j : V} (hij : i ≠ j) :
    (∏ x, f x) = f i * f j * ∏ x ∈ (univ.erase i).erase j, f x := by
  rw [← Finset.mul_prod_erase univ f (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) f (a := j) (by simp [hij.symm])]
  ring

lemma product_shift (c q : V → ℝ) {i j : V} (hij : i ≠ j) (z : ℝ) :
    product c (shift q i j z) =
      (1 + c i * (q i + z)) * (1 + c j * (q j - z)) *
        ∏ x ∈ (univ.erase i).erase j, (1 + c x * q x) := by
  rw [product, product_pair _ hij, shift_left q hij z, shift_right q hij z]
  congr 1
  apply prod_congr rfl
  intro x hx
  have hxi : x ≠ i := (mem_erase.mp (mem_erase.mp hx).2).1
  have hxj : x ≠ j := (mem_erase.mp hx).1
  rw [shift_other q hxi hxj]

lemma product_pair_concave (c q : V → ℝ) {i j : V} (hij : i ≠ j)
    (hc : 0 ≤ c i * c j) (hq : ∀ x, 0 ≤ 1 + c x * q x)
    {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    k * product c (shift q i j h) + h * product c (shift q i j (-k)) ≤
      (h + k) * product c q := by
  rw [product_shift c q hij, product_shift c q hij, product,
    product_pair _ hij]
  have hp : 0 ≤ ∏ x ∈ (univ.erase i).erase j, (1 + c x * q x) :=
    prod_nonneg (fun x _ => hq x)
  have hn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh hk)
    (add_nonneg hh hk)) hc) hp
  nlinarith only [hn]

lemma potential_endpoint (w : I → ℝ) (c : I → V → ℝ) (q : V → ℝ)
    {i j : V} (hij : i ≠ j) (hw : ∀ r, 0 ≤ w r)
    (hc : ∀ r, 0 ≤ c r i * c r j) (hq : ∀ r x, 0 ≤ 1 + c r x * q x)
    {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    potential w c (shift q i j h) ≤ potential w c q ∨
    potential w c (shift q i j (-k)) ≤ potential w c q := by
  have hav : k * potential w c (shift q i j h) +
      h * potential w c (shift q i j (-k)) ≤ (h + k) * potential w c q := by
    simp only [potential, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    have hr := mul_le_mul_of_nonneg_left
      (product_pair_concave (c r) q hij (hc r) (hq r) hh.le hk.le) (hw r)
    nlinarith only [hr]
  by_contra hn
  push_neg at hn
  nlinarith [mul_pos hk (sub_pos.mpr hn.1), mul_pos hh (sub_pos.mpr hn.2)]

lemma fractional_has_partner (q : V → ℝ) (t : ℕ)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) (hsum : (∑ x, q x) = t)
    {i : V} (hi : i ∈ fractional q) : ∃ j ∈ fractional q, i ≠ j := by
  classical
  by_contra hn
  have hothers : ∀ x, x ≠ i → q x = 0 ∨ q x = 1 := by
    intro x hxi
    have hx : x ∉ fractional q := by
      intro hx
      exact hn ⟨x, hx, hxi.symm⟩
    simp only [fractional, mem_filter, mem_univ, true_and, not_and, not_lt] at hx
    rcases eq_or_lt_of_le (hq x).1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm (hq x).2 (hx h))
  have hii : 0 < q i ∧ q i < 1 := (mem_filter.mp hi).2
  let B := (univ.erase i).filter (fun x => q x = 1)
  have hrest : (∑ x ∈ univ.erase i, q x) = (B.card : ℝ) := by
    calc
      _ = ∑ x ∈ univ.erase i, (if q x = 1 then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro x hx
        rcases hothers x (mem_erase.mp hx).1 with hx | hx <;> simp [hx]
      _ = _ := by simp [B]
  have ht : (B.card : ℝ) + q i = t := by
    rw [← hrest, sum_erase_add _ _ (mem_univ i), hsum]
  have hlt : B.card < t := by exact_mod_cast (show (B.card : ℝ) < t by linarith)
  have hle : (B.card : ℝ) + 1 ≤ t := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  linarith

/-- 逐次移动两个非整数坐标；只用有限和与代数，不使用概率存在性断言。 -/
theorem integral_potential (w : I → ℝ) (c : I → V → ℝ) (p : V → ℝ) (t : ℕ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hsum : (∑ x, p x) = t)
    (hw : ∀ r, 0 ≤ w r) (hc : ∀ r i j, 0 ≤ c r i * c r j)
    (hfac : ∀ q : V → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      ∀ r x, 0 ≤ 1 + c r x * q x) :
    ∃ q : V → ℝ, (∀ x, q x = 0 ∨ q x = 1) ∧ (∑ x, q x) = t ∧
      (∀ x, p x = 0 → q x = 0) ∧ potential w c q ≤ potential w c p := by
  classical
  let Good := fun q : V → ℝ => (∀ x, 0 ≤ q x ∧ q x ≤ 1) ∧
    (∑ x, q x) = t ∧ (∀ x, p x = 0 → q x = 0) ∧ potential w c q ≤ potential w c p
  have hex : ∃ n : ℕ, ∃ q : V → ℝ, Good q ∧ (fractional q).card = n :=
    ⟨(fractional p).card, p, ⟨hp, hsum, fun _ h => h, le_rfl⟩, rfl⟩
  obtain ⟨q, hq, hqn⟩ := Nat.find_spec hex
  have hminimal : ∀ q', Good q' → (fractional q).card ≤ (fractional q').card := by
    intro q' hq'
    rw [hqn]
    exact Nat.find_min' hex ⟨q', hq', rfl⟩
  refine ⟨q, ?_, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  intro i
  by_contra hi
  have hif : i ∈ fractional q := by
    have h₀ : q i ≠ 0 := fun h => hi (Or.inl h)
    have h₁ : q i ≠ 1 := fun h => hi (Or.inr h)
    exact mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (hq.1 i).1 h₀.symm, lt_of_le_of_ne (hq.1 i).2 h₁⟩
  obtain ⟨j, hjf, hij⟩ := fractional_has_partner q t hq.1 hq.2.1 hif
  have hiq := (mem_filter.mp hif).2
  have hjq := (mem_filter.mp hjf).2
  let h := min (1 - q i) (q j)
  let k := min (q i) (1 - q j)
  have hh : 0 < h := lt_min (by linarith) hjq.1
  have hk : 0 < k := lt_min hiq.1 (by linarith)
  have hhi : h ≤ 1 - q i := min_le_left _ _
  have hhj : h ≤ q j := min_le_right _ _
  have hki : k ≤ q i := min_le_left _ _
  have hkj : k ≤ 1 - q j := min_le_right _ _
  have hplus : ∀ x, 0 ≤ shift q i j h x ∧ shift q i j h x ≤ 1 :=
    shift_cube q hij hq.1 (by linarith) hhi (by linarith) hhj
  have hminus : ∀ x, 0 ≤ shift q i j (-k) x ∧ shift q i j (-k) x ≤ 1 :=
    shift_cube q hij hq.1 (by linarith) (by linarith) (by linarith) (by linarith)
  have hzero : ∀ z x, p x = 0 → shift q i j z x = 0 := by
    intro z x hx
    have hqx := hq.2.2.1 x hx
    have hxi : x ≠ i := by intro he; subst x; linarith
    have hxj : x ≠ j := by intro he; subst x; linarith
    rw [shift_other q hxi hxj, hqx]
  have hdrop_plus : (fractional (shift q i j h)).card < (fractional q).card := by
    apply fractional_shift_lt q hif hjf h
    rw [shift_left q hij, shift_right q hij]
    dsimp [h]
    rcases le_total (1 - q i) (q j) with hle | hle
    · rw [min_eq_left hle]; exact Or.inr (Or.inl (by ring))
    · rw [min_eq_right hle]; exact Or.inr (Or.inr (Or.inl (by ring)))
  have hdrop_minus : (fractional (shift q i j (-k))).card < (fractional q).card := by
    apply fractional_shift_lt q hif hjf (-k)
    rw [shift_left q hij, shift_right q hij]
    dsimp [k]
    rcases le_total (q i) (1 - q j) with hle | hle
    · rw [min_eq_left hle]; exact Or.inl (by ring)
    · rw [min_eq_right hle]; exact Or.inr (Or.inr (Or.inr (by ring)))
  rcases potential_endpoint w c q hij hw (fun r => hc r i j) (hfac q hq.1) hh hk with he | he
  · have hgood : Good (shift q i j h) :=
      ⟨hplus, (shift_sum q i j h).trans hq.2.1, hzero h, he.trans hq.2.2.2⟩
    exact (not_lt_of_ge (hminimal _ hgood)) hdrop_plus
  · have hgood : Good (shift q i j (-k)) :=
      ⟨hminus, (shift_sum q i j (-k)).trans hq.2.1, hzero (-k), he.trans hq.2.2.2⟩
    exact (not_lt_of_ge (hminimal _ hgood)) hdrop_minus

end
end Twin.RoundAux

namespace Twin.RoundAux
open Finset
open scoped BigOperators
noncomputable section

lemma factor_nonneg {s u : ℝ} (hs : -1 ≤ s) (hu : 0 ≤ u ∧ u ≤ 1) :
    0 ≤ 1 + s * u := by
  nlinarith [mul_nonneg (show 0 ≤ s + 1 by linarith) hu.1]

lemma test_product {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (s : ℝ) (q : V → ℝ) :
    product (fun x => if x ∈ F then s else 0) q = ∏ x ∈ F, (1 + s * q x) := by
  classical
  simp only [product]
  calc
    _ = ∏ x, (if x ∈ F then 1 + s * q x else 1) := by
      apply prod_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by simp

lemma test_product_exp {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (s : ℝ) (p : V → ℝ)
    (hs : -1 ≤ s) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    product (fun x => if x ∈ F then s else 0) p ≤ Real.exp (s * ∑ x ∈ F, p x) := by
  rw [test_product, mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro x _; exact factor_nonneg hs (hp x)
  · intro x _; simpa [add_comm] using Real.add_one_le_exp (s * p x)

lemma test_product_integral {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (s : ℝ) (q : V → ℝ) (hq : ∀ x, q x = 0 ∨ q x = 1) :
    product (fun x => if x ∈ F then s else 0) q =
      (1 + s) ^ ((univ.filter (fun x => q x = 1)) ∩ F).card := by
  classical
  rw [test_product]
  calc
    _ = ∏ x ∈ F, (if q x = 1 then 1 + s else 1) := by
      apply prod_congr rfl
      intro x _
      rcases hq x with hx | hx <;> simp [hx]
    _ = (1 + s) ^ (F.filter (fun x => q x = 1)).card := by
      rw [← prod_filter]; simp
    _ = _ := by
      have hset : F.filter (fun x => q x = 1) =
          (univ.filter (fun x => q x = 1)) ∩ F := by
        ext x
        simp only [mem_filter, mem_inter, mem_univ, true_and]
        tauto
      rw [hset]

lemma total_weight {m : ℕ} {l : ℝ} (hl : 2 ≤ l)
    (hm : Real.log m ≤ l) (hpos : 0 < m) :
    4 * (∑ X : Finset (Fin m), Real.exp (-3 * l * (X.card + (1 : ℝ)))) < 1 := by
  classical
  let r := Real.exp (-3 * l)
  have hr : 0 < r := Real.exp_pos _
  have hsum : (∑ X : Finset (Fin m), Real.exp (-3 * l * (X.card + (1 : ℝ)))) =
      r * (1 + r) ^ m := by
    have he : ∀ X : Finset (Fin m), Real.exp (-3 * l * (X.card + (1 : ℝ))) =
        r * r ^ X.card := by
      intro X
      dsimp [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [← mul_sum]
    congr 1
    simpa using (prod_one_add (f := fun _ : Fin m => r) univ).symm
  have hmexp : (m : ℝ) ≤ Real.exp l := by
    rw [← Real.exp_log (show (0 : ℝ) < m by exact_mod_cast hpos)]
    exact Real.exp_le_exp.mpr hm
  have hmr : (m : ℝ) * r ≤ 1 := by
    calc
      _ ≤ Real.exp l * Real.exp (-3 * l) := mul_le_mul_of_nonneg_right hmexp hr.le
      _ = Real.exp (-2 * l) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpow : (1 + r) ^ m ≤ Real.exp ((m : ℝ) * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp r) m
  rw [hsum]
  calc
    4 * (r * (1 + r) ^ m) ≤ 4 * (r * Real.exp 1) := by
      gcongr
      exact hpow.trans (Real.exp_le_exp.mpr hmr)
    _ = 4 * Real.exp (-3 * l + 1) := by dsimp [r]; rw [Real.exp_add]
    _ < 1 := by
      rw [show -3 * l + 1 = -(3 * l - 1) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      have he := Real.add_one_le_exp (3 * l - 1)
      linarith

lemma terminal_linear {s μ B : ℝ} {a : ℕ} (hs : 0 < 1 + s)
    (ht : Real.exp (-s * μ - B) * (1 + s) ^ a < 1) :
    s * ((a : ℝ) - μ) ≤ s ^ 2 * μ + B * (1 + s) := by
  have he : Real.exp ((a : ℝ) * Real.log (1 + s) - s * μ - B) =
      Real.exp (-s * μ - B) * (1 + s) ^ a := by
    rw [show (a : ℝ) * Real.log (1 + s) - s * μ - B =
      (-s * μ - B) + (a : ℝ) * Real.log (1 + s) by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hs]
  rw [← he, Real.exp_lt_one_iff] at ht
  have hlog : s / (1 + s) ≤ Real.log (1 + s) := by
    convert Real.one_sub_inv_le_log_of_pos hs using 1
    field_simp [ne_of_gt hs] <;> ring
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
  have hdiv : (a : ℝ) * s / (1 + s) ≤ s * μ + B := by
    rw [mul_div_assoc] 
    linarith
  have hfin := (div_le_iff₀ hs).mp hdiv
  nlinarith only [hfin]

lemma error_from_term {l μ k : ℝ} {a : ℕ} (hl : 10 ≤ l)
    (hμ : 0 ≤ μ) (hk : 0 ≤ k)
    (ht : ∀ b : Bool, let s := if b then 1 / (4 * l ^ 12) else -(1 / (4 * l ^ 12))
      Real.exp (-s * μ - 3 * l * k) * (1 + s) ^ a < 1) :
    |(a : ℝ) - μ| ≤ μ / l ^ 12 + l ^ 18 * k := by
  let h := 1 / (4 * l ^ 12)
  have hl0 : 0 < l := by linarith
  have hp12 : (1 : ℝ) ≤ l ^ 12 := one_le_pow₀ (by linarith)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhsmall : h ≤ 1 / 4 := by
    dsimp [h]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * l ^ 12) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith only [hp12]
  have hup := terminal_linear (a := a) (μ := μ) (B := 3 * l * k)
    (s := h) (by linarith) (by simpa [h] using ht true)
  have hlo := terminal_linear (a := a) (μ := μ) (B := 3 * l * k)
    (s := -h) (by linarith) (by simpa [h] using ht false)
  have hratio : h ≤ 1 / l ^ 12 := by
    dsimp [h]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * l ^ 12) (by positivity : 0 < l ^ 12)).mpr
    nlinarith only [pow_nonneg hl0.le 12]
  have hmass : h ^ 2 * μ ≤ h * (μ / l ^ 12) := by
    calc
      _ = h * (h * μ) := by ring
      _ ≤ h * ((1 / l ^ 12) * μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hμ) hh.le
      _ = _ := by ring
  have hp5 : (24 : ℝ) ≤ l ^ 5 := by
    have hx := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hl 5
    norm_num at hx
    linarith only [hx]
  have hcost : 6 * l ≤ h * l ^ 18 := by
    dsimp [h]
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * l ^ 12)).mpr
    convert mul_le_mul_of_nonneg_right hp5 (pow_nonneg hl0.le 13) using 1 <;> ring
  have hcostk := mul_le_mul_of_nonneg_right hcost hk
  have hB : 0 ≤ 3 * l * k := by positivity
  have hbudget : h ^ 2 * μ + 3 * l * k * (1 + h) ≤
      h * (μ / l ^ 12 + l ^ 18 * k) := by
    have hsmall := mul_nonneg hB (show 0 ≤ 1 - h by linarith)
    nlinarith only [hmass, hcostk, hsmall]
  apply abs_le.mpr
  constructor
  · have hlow : h * (-((a : ℝ) - μ)) ≤ h * (μ / l ^ 12 + l ^ 18 * k) := by
      have hpos := mul_nonneg hB hh.le
      nlinarith only [hlo, hbudget, hpos]
    have := le_of_mul_le_mul_left hlow hh
    linarith
  · exact le_of_mul_le_mul_left (hup.trans hbudget) hh

end
end Twin.RoundAux

namespace Twin
open Finset RoundAux
open scoped BigOperators

theorem rounding {m L : ℕ} (hl : 10^12 ≤ L) (hm : Real.log m ≤ L)
    (hpos : 0 < m) : RoundOK m L := by
  classical
  intro A p t hp0 hp1 hsum
  let l : ℝ := L
  have hl10 : (10 : ℝ) ≤ l := by
    dsimp [l]
    exact_mod_cast (show 10 ≤ L by omega)
  have hl0 : 0 < l := by linarith
  let h : ℝ := 1 / (4 * l ^ 12)
  let s : Bool → ℝ := fun b => if b then h else -h
  have hh : 0 < h := by dsimp [h]; positivity
  have hp12 : (1 : ℝ) ≤ l ^ 12 := one_le_pow₀ (by linarith)
  have hhsmall : h ≤ 1 / 4 := by
    dsimp [h]
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * l ^ 12) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith only [hp12]
  have hs : ∀ b, -1 ≤ s b := by intro b; cases b <;> dsimp [s] <;> linarith
  let R := (Finset (Fin m) × Bool) × Bool
  let F : R → Finset (Fin m) := fun r => A r.1.1 r.1.2
  let μ : R → ℝ := fun r => ∑ x ∈ F r, p x
  let B : R → ℝ := fun r => 3 * l * (r.1.1.card + (1 : ℝ))
  let w : R → ℝ := fun r => Real.exp (-(s r.2) * μ r - B r)
  let c : R → Fin m → ℝ := fun r x => if x ∈ F r then s r.2 else 0
  have hw : ∀ r, 0 ≤ w r := fun r => (Real.exp_pos _).le
  have hc : ∀ r i j, 0 ≤ c r i * c r j := by
    intro r i j
    by_cases hi : i ∈ F r <;> by_cases hj : j ∈ F r <;>
      simp [c, hi, hj, mul_self_nonneg]
  have hfac : ∀ q : Fin m → ℝ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      ∀ r x, 0 ≤ 1 + c r x * q x := by
    intro q hq r x
    dsimp [c]
    split_ifs
    · exact factor_nonneg (hs r.2) (hq x)
    · norm_num
  have hinit : potential w c p < 1 := by
    have hterm : ∀ r, w r * product (c r) p ≤ Real.exp (-B r) := by
      intro r
      have ht := test_product_exp (F r) (s r.2) p (hs r.2) (fun x => ⟨hp0 x, hp1 x⟩)
      calc
        _ ≤ w r * Real.exp (s r.2 * μ r) := mul_le_mul_of_nonneg_left ht (hw r)
        _ = _ := by dsimp [w]; rw [← Real.exp_add]; congr 1; ring
    have hsumw : (∑ r : R, Real.exp (-B r)) =
        4 * ∑ X : Finset (Fin m), Real.exp (-3 * l * (X.card + (1 : ℝ))) := by
      dsimp [R, B]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, neg_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro X _
      ring
    apply (sum_le_sum (fun r _ => hterm r)).trans_lt
    rw [hsumw]
    exact total_weight (by linarith : 2 ≤ l) hm hpos
  obtain ⟨q, hq, hqt, hqzero, hpot⟩ := integral_potential w c p t
    (fun x => ⟨hp0 x, hp1 x⟩) hsum hw hc hfac
  let S := univ.filter (fun x => q x = 1)
  have hsumq : (∑ x, q x) = (S.card : ℝ) := by
    calc
      _ = ∑ x, (if q x = 1 then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro x _
        rcases hq x with hx | hx <;> simp [hx]
      _ = _ := by simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · exact_mod_cast hsumq.symm.trans hqt
  · intro x hx
    have hqx : q x = 1 := (mem_filter.mp hx).2
    by_contra hn
    have hpx : p x = 0 := le_antisymm (le_of_not_gt hn) (hp0 x)
    have := hqzero x hpx
    linarith
  · intro X j
    dsimp only
    apply error_from_term hl10 (sum_nonneg (fun x _ => hp0 x)) (by positivity)
    intro b
    let r : R := ((X, j), b)
    have hqcube : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := by
      intro x; rcases hq x with hx | hx <;> simp [hx]
    have htermle : w r * product (c r) q ≤ potential w c q := by
      change w r * product (c r) q ≤ ∑ r' : R, w r' * product (c r') q
      refine Finset.single_le_sum (f := fun r' : R => w r' * product (c r') q) ?_ (mem_univ r)
      · intro r' _
        exact mul_nonneg (hw r') (prod_nonneg (fun x _ => hfac q hqcube r' x))
    have ht := htermle.trans_lt (hpot.trans_lt hinit)
    rw [show c r = (fun x => if x ∈ A X j then s b else 0) by rfl,
      test_product_integral _ _ _ hq] at ht
    simpa [w, μ, F, B, r, s, h, S, l] using ht

end Twin

namespace Twin
open SimpleGraph Finset
open scoped BigOperators
noncomputable section

/- 按支持集限制的抽样、二分，以及二分图的体积恒等式。 -/

theorem sample_round_supported {m L : ℕ} (hr : RoundOK m L)
    (T : Finset (Fin m)) (A : Finset (Fin m) → Bool → Finset (Fin m))
    (q : Fin m → ℝ) (t : ℕ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∀ x ∈ T, q x ≤ 1) (hsum : (∑ x ∈ T, q x) = t) :
    ∃ S : Finset (Fin m), S ⊆ T ∧ S.card = t ∧
      ∀ X j, |((S ∩ A X j).card : ℝ) - ∑ x ∈ A X j ∩ T, q x| ≤
        (∑ x ∈ A X j ∩ T, q x) / (L : ℝ)^12 +
          (L : ℝ)^18 * (X.card + (1 : ℝ)) := by
  classical
  let p : Fin m → ℝ := fun x => if x ∈ T then q x else 0
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    dsimp [p]
    split_ifs
    · exact hq x
    · norm_num
  have hp1 : ∀ x, p x ≤ 1 := by
    intro x
    dsimp [p]
    split_ifs with hx
    · exact hq1 x hx
    · norm_num
  have hpsum : (∑ x, p x) = t := by
    simpa [p, ← Finset.sum_filter] using hsum
  obtain ⟨S, hScard, hSpos, hSerr⟩ := hr A p t hp0 hp1 hpsum
  refine ⟨S, ?_, hScard, ?_⟩
  · intro x hx
    by_contra hxt
    have := hSpos x hx
    simp [p, hxt] at this
  · intro X j
    have heq : (∑ x ∈ A X j, p x) = ∑ x ∈ A X j ∩ T, q x := by
      simp only [p, ← Finset.sum_filter]
      congr 1
    simpa only [heq] using hSerr X j

theorem sample_round_degree {m L : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] (hr : RoundOK m L)
    (T : Finset (Fin m)) (A : Finset (Fin m) → Bool → Finset (Fin m))
    (t : ℕ) (hvol : 0 < vol G T)
    (hcap : ∀ v ∈ T, (t : ℝ) * G.degree v ≤ vol G T) :
    ∃ S : Finset (Fin m), S ⊆ T ∧ S.card = t ∧
      ∀ X j, let μ := (t : ℝ) * vol G (A X j ∩ T) / vol G T
        |((S ∩ A X j).card : ℝ) - μ| ≤ μ / (L : ℝ)^12 +
          (L : ℝ)^18 * (X.card + (1 : ℝ)) := by
  classical
  let q : Fin m → ℝ := fun v => (t : ℝ) * G.degree v / vol G T
  have hsum (U : Finset (Fin m)) :
      (∑ v ∈ U, q v) = (t : ℝ) * vol G U / vol G T := by
    simp [q, vol, Finset.sum_div, Finset.mul_sum]
  obtain ⟨S, hST, hcard, herr⟩ := sample_round_supported hr T A q t
    (fun v => by dsimp [q]; positivity)
    (fun v hv => (div_le_one hvol).2 (hcap v hv)) (by
      rw [hsum]
      exact mul_div_cancel_right₀ _ (ne_of_gt hvol))
  exact ⟨S, hST, hcard, fun X j => by simpa only [hsum] using herr X j⟩

theorem sample_round_half {m L t : ℕ} (hr : RoundOK m L)
    (T : Finset (Fin m)) (hcard : T.card = 2 * t)
    (A : Finset (Fin m) → Bool → Finset (Fin m)) :
    ∃ U V : Finset (Fin m), U ∪ V = T ∧ Disjoint U V ∧
      U.card = t ∧ V.card = t ∧
      ∀ X j,
        |((U ∩ A X j).card : ℝ) - (T ∩ A X j).card / 2| ≤
          ((T ∩ A X j).card : ℝ) / 2 / (L : ℝ)^12 +
            (L : ℝ)^18 * (X.card + (1 : ℝ)) ∧
        |((V ∩ A X j).card : ℝ) - (T ∩ A X j).card / 2| ≤
          ((T ∩ A X j).card : ℝ) / 2 / (L : ℝ)^12 +
            (L : ℝ)^18 * (X.card + (1 : ℝ)) := by
  classical
  obtain ⟨U, hUT, hUcard, hUerr⟩ := sample_round_supported hr T A
    (fun _ => (1 : ℝ) / 2) t (by intro; norm_num) (by intro; intro; norm_num)
    (by simp [hcard]; ring)
  refine ⟨U, T \ U, Finset.union_sdiff_of_subset hUT,
    Finset.disjoint_sdiff, hUcard, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hUT, hcard, hUcard]
    omega
  · intro X j
    have hU := hUerr X j
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, Finset.inter_comm] at hU
    have heq : ((U ∩ A X j).card : ℝ) + ((T \ U ∩ A X j).card : ℝ) =
        (T ∩ A X j).card := by
      have hd : Disjoint (U ∩ A X j) ((T \ U) ∩ A X j) :=
        Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
      have hu : (U ∩ A X j) ∪ ((T \ U) ∩ A X j) = T ∩ A X j := by
        rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hUT]
      exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)
    have hneg : ((T \ U ∩ A X j).card : ℝ) - (T ∩ A X j).card / 2 =
        -(((U ∩ A X j).card : ℝ) - (T ∩ A X j).card / 2) := by linarith
    constructor
    · simpa only [Finset.inter_comm] using hU
    · rw [hneg, abs_neg]
      simpa only [Finset.inter_comm] using hU

theorem sample_side_vol {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (i : Fin 2) :
    vol G (side c i) = (G.edgeSet.ncard : ℝ) := by
  classical
  have hb : G.IsBipartiteWith (side c i : Set (Fin m))
      ((univ \ side c i : Finset (Fin m)) : Set (Fin m)) := by
    constructor
    · exact Finset.disjoint_coe.mpr Finset.disjoint_sdiff
    · intro v w hvw
      have hc := c.valid hvw
      by_cases hv : c v = i
      · left
        have hw : c w ≠ i := fun hh => hc (hv.trans hh.symm)
        simpa [side] using And.intro hv hw
      · right
        have hw : c w = i := by
          have hvlt := (c v).isLt
          have hwlt := (c w).isLt
          have hilt := i.isLt
          have hvne : (c v).val ≠ i.val := fun hh => hv (Fin.ext hh)
          have hcne : (c v).val ≠ (c w).val := fun hh => hc (Fin.ext hh)
          apply Fin.ext
          omega
        simpa [side] using And.intro hv hw
  have hh := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hb
  have hnat : (∑ v ∈ side c i, G.degree v) = G.edgeSet.ncard := by
    simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using hh
  unfold vol
  exact_mod_cast hnat

theorem sample_vol_nonneg {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (S : Finset (Fin m)) : 0 ≤ vol G S := by
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem sample_vol_mono {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {S T : Finset (Fin m)} (hst : S ⊆ T) : vol G S ≤ vol G T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => Nat.cast_nonneg _)

theorem sample_vol_sdiff {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (S T : Finset (Fin m)) : vol G (S \ T) = vol G S - vol G (S ∩ T) := by
  classical
  have hh : vol G (S \ T) + vol G (S ∩ T) = vol G S := by
    unfold vol
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  linarith

theorem sample_host_pos {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) :
    0 < L ∧ 0 < m ∧ 0 < (G.edgeSet.ncard : ℝ) := by
  classical
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) h.large
  have hm : 0 < m := lt_of_lt_of_le (pow_pos hl _) h.size
  let v : Fin m := ⟨0, hm⟩
  have hd : 0 < G.degree v := lt_of_lt_of_le (pow_pos hl _) (h.deg v)
  have he := G.degree_le_card_edgeFinset v
  have hcard : 0 < G.edgeSet.ncard := by
    simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using lt_of_lt_of_le hd he
  exact ⟨hl, hm, by exact_mod_cast hcard⟩

theorem sample_degree_bounds {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (v : Fin m) :
    (m : ℝ) * G.degree v ≤ 200 * (G.edgeSet.ncard : ℝ) ∧
    (G.edgeSet.ncard : ℝ) ≤ 50 * (m : ℝ) * G.degree v := by
  classical
  have hsum : (∑ u : Fin m, (G.degree u : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast (show (∑ u, G.degree u) = 2 * G.edgeSet.ncard by
      simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
        G.sum_degrees_eq_twice_card_edges)
  have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin m)))
    (fun u _ => (show (G.degree v : ℝ) ≤ 100 * G.degree u by exact_mod_cast h.reg v u))
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin m)))
    (fun u _ => (show (G.degree u : ℝ) ≤ 100 * G.degree v by exact_mod_cast h.reg u v))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hsum] at h1 h2
  constructor <;> nlinarith

theorem sample_vol_bounds {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (T : Finset (Fin m)) :
    (m : ℝ) * vol G T ≤ 200 * (G.edgeSet.ncard : ℝ) * T.card ∧
    (G.edgeSet.ncard : ℝ) * T.card ≤ 50 * (m : ℝ) * vol G T := by
  have h1 := Finset.sum_le_sum (s := T) (fun v _ => (sample_degree_bounds h v).1)
  have h2 := Finset.sum_le_sum (s := T) (fun v _ => (sample_degree_bounds h v).2)
  simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1 h2
  unfold vol
  constructor <;> nlinarith

/- 一个二分步骤所需的纯实数误差传递；左右两半可使用同一个界。 -/
theorem sample_split_error {n μ e δ a b z : ℝ}
    (hn : 1 ≤ n) (hμ : 0 ≤ μ) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbδ : b * δ ≤ 1)
    (hμδ : μ * δ ≤ e) (hae : a ≤ e)
    (hz : |z - 2 * n * μ| ≤ 2 * n * b * e)
    {y : ℝ} (hy : |y - z / 2| ≤ z / 2 * δ + a) :
    |y - n * μ| ≤ n * (b + 4) * e := by
  have hzup := (abs_le.mp hz).2
  have hzhalf : |z / 2 - n * μ| ≤ n * b * e := by
    rw [show z / 2 - n * μ = (z - 2 * n * μ) / 2 by ring, abs_div]
    norm_num
    linarith
  have hδbound : z / 2 * δ ≤ n * μ * δ + n * b * e * δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hzup) hδ]
  have hμbound : n * μ * δ ≤ n * e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hμδ) (show 0 ≤ n by linarith)]
  have hebound : n * b * e * δ ≤ n * e := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbδ)
      (mul_nonneg (show 0 ≤ n by linarith) he)]
  have habound : a ≤ n * e := by nlinarith
  have htri : |y - n * μ| ≤ |y - z / 2| + |z / 2 - n * μ| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (y - z / 2) (z / 2 - n * μ)
  nlinarith

theorem sample_partition {m L : ℕ} (hr : RoundOK m L)
    (A : Finset (Fin m) → Bool → Finset (Fin m))
    (μ e : Finset (Fin m) → Bool → ℝ)
    (hμ : ∀ X j, 0 ≤ μ X j) (he : ∀ X j, 0 ≤ e X j)
    (hμe : ∀ X j, μ X j / (L : ℝ)^12 ≤ e X j)
    (hae : ∀ X j, (L : ℝ)^18 * (X.card + (1 : ℝ)) ≤ e X j)
    (k w : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hbudget : (b + 4 * k) / (L : ℝ)^12 ≤ 1)
    (T : Finset (Fin m)) (hcard : T.card = 2^k * w)
    (herr : ∀ X j, |((T ∩ A X j).card : ℝ) - (2 : ℝ)^k * μ X j| ≤
      (2 : ℝ)^k * b * e X j) :
    ∃ f : Fin (2^k) → Finset (Fin m),
      (∀ s, f s ⊆ T ∧ (f s).card = w ∧ ∀ X j,
        |((f s ∩ A X j).card : ℝ) - μ X j| ≤ (b + 4 * k) * e X j) ∧
      (∀ s t, s ≠ t → Disjoint (f s) (f t)) ∧ univ.biUnion f = T := by
  classical
  induction k generalizing b T with
  | zero =>
    refine ⟨fun _ => T, ?_, ?_, ?_⟩
    · intro s
      refine ⟨Subset.rfl, by simpa using hcard, ?_⟩
      intro X j
      simpa using herr X j
    · intro s t hst
      apply False.elim
      apply hst
      apply Fin.ext
      have hs := s.isLt
      have ht := t.isLt
      norm_num only [pow_zero] at hs ht
      omega
    · simp
  | succ k ih =>
    have hhalfcard : T.card = 2 * (2^k * w) := by rw [hcard, pow_succ]; ring
    obtain ⟨U, V, hUV, hdUV, hUcard, hVcard, hhalf⟩ :=
      sample_round_half hr T hhalfcard A
    have hδ : 0 ≤ ((L : ℝ)^12)⁻¹ := by positivity
    have hbδ : b * ((L : ℝ)^12)⁻¹ ≤ 1 := by
      have hh : b / (L : ℝ)^12 ≤ (b + 4 * (k + 1 : ℕ)) / (L : ℝ)^12 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast
        linarith
      simpa only [div_eq_mul_inv] using hh.trans hbudget
    have hbnext : (b + 4 + 4 * k) / (L : ℝ)^12 ≤ 1 := by
      convert hbudget using 1 <;> push_cast <;> ring
    have herrnext (W : Finset (Fin m))
        (hW : ∀ X j, |((W ∩ A X j).card : ℝ) - (T ∩ A X j).card / 2| ≤
          ((T ∩ A X j).card : ℝ) / 2 / (L : ℝ)^12 +
            (L : ℝ)^18 * (X.card + (1 : ℝ))) :
        ∀ X j, |((W ∩ A X j).card : ℝ) - (2 : ℝ)^k * μ X j| ≤
          (2 : ℝ)^k * (b + 4) * e X j := by
      intro X j
      apply sample_split_error (μ := μ X j) (δ := ((L : ℝ)^12)⁻¹)
        (a := (L : ℝ)^18 * (X.card + (1 : ℝ)))
        (z := ((T ∩ A X j).card : ℝ))
        (one_le_pow₀ (by norm_num)) (hμ X j) (he X j) hδ (by positivity) hb hbδ
      · simpa only [div_eq_mul_inv] using hμe X j
      · exact hae X j
      · convert herr X j using 2 <;> rw [pow_succ] <;> ring
      · simpa only [div_eq_mul_inv] using hW X j
    obtain ⟨f, hf, hfd, hfU⟩ := ih (b + 4) (by linarith) hbnext U hUcard
      (herrnext U (fun X j => (hhalf X j).1))
    obtain ⟨g, hg, hgd, hgV⟩ := ih (b + 4) (by linarith) hbnext V hVcard
      (herrnext V (fun X j => (hhalf X j).2))
    have hpow : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    let eidx : Fin (2^(k+1)) ≃ Fin (2^k) ⊕ Fin (2^k) :=
      (finCongr hpow).trans finSumFinEquiv.symm
    let F : Fin (2^(k+1)) → Finset (Fin m) := fun s => Sum.elim f g (eidx s)
    have hUT : U ⊆ T := hUV ▸ Finset.subset_union_left
    have hVT : V ⊆ T := hUV ▸ Finset.subset_union_right
    have hbound : b + 4 + 4 * (k : ℝ) = b + 4 * (k + 1 : ℕ) := by push_cast; ring
    refine ⟨F, ?_, ?_, ?_⟩
    · intro s
      rcases hs : eidx s with s' | s'
      · simpa only [F, hs, Sum.elim_inl, hbound] using
          And.intro ((hf s').1.trans hUT) (hf s').2
      · simpa only [F, hs, Sum.elim_inr, hbound] using
          And.intro ((hg s').1.trans hVT) (hg s').2
    · intro s t hst
      rcases hs : eidx s with s' | s' <;> rcases ht : eidx t with t' | t'
      · have hne : s' ≠ t' := by
          intro hh
          apply hst
          apply eidx.injective
          simp [hs, ht, hh]
        simpa only [F, hs, ht, Sum.elim_inl] using hfd s' t' hne
      · simpa only [F, hs, ht, Sum.elim_inl, Sum.elim_inr] using
          hdUV.mono (hf s').1 (hg t').1
      · simpa only [F, hs, ht, Sum.elim_inl, Sum.elim_inr] using
          hdUV.symm.mono (hg s').1 (hf t').1
      · have hne : s' ≠ t' := by
          intro hh
          apply hst
          apply eidx.injective
          simp [hs, ht, hh]
        simpa only [F, hs, ht, Sum.elim_inr] using hgd s' t' hne
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs⟩
        rcases heq : eidx s with s' | s'
        · exact hUT ((hf s').1 (by simpa [F, heq] using hs))
        · exact hVT ((hg s').1 (by simpa [F, heq] using hs))
      · intro hv
        rw [← hUV, Finset.mem_union] at hv
        rcases hv with hv | hv
        · rw [← hfU] at hv
          obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hv
          exact ⟨eidx.symm (.inl s), by simpa [F] using hs⟩
        · rw [← hgV] at hv
          obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hv
          exact ⟨eidx.symm (.inr s), by simpa [F] using hs⟩

theorem sample_coeff_pow_le {L a b n : ℕ} (hL : 10^12 ≤ L)
    (hab : a < b) (hn : n ≤ 10^12) : (n : ℝ) * (L : ℝ)^a ≤ (L : ℝ)^b := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hn.trans hL
  calc
    (n : ℝ) * (L : ℝ)^a ≤ (L : ℝ) * (L : ℝ)^a :=
      mul_le_mul_of_nonneg_right hnL (by positivity)
    _ = (L : ℝ)^(a+1) := by rw [pow_succ, mul_comm]
    _ ≤ (L : ℝ)^b := pow_le_pow_right₀ hL1 hab

theorem sample_count_bounds {L : ℕ} (hL : 10^12 ≤ L) :
    Twin.count L ≤ L^80 ∧ L^80 < 2 * Twin.count L ∧ Twin.depth L ≤ L^2 := by
  have hLpos : 0 < L := by omega
  have h1 := Nat.pow_log_le_self 2 (ne_of_gt (pow_pos hLpos 80))
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L^80)
  have hL2 : L ≤ 2^L := (show L < 2^L from Nat.lt_two_pow_self).le
  have hp : L^80 ≤ 2^(80*L) := by
    calc
      L^80 ≤ (2^L)^80 := Nat.pow_le_pow_left hL2 80
      _ = 2^(80*L) := by rw [← pow_mul]; congr 1; omega
  have hd : Twin.depth L ≤ 80*L := by
    calc
      Nat.log 2 (L^80) ≤ Nat.log 2 (2^(80*L)) := Nat.log_mono_right hp
      _ = 80*L := Nat.log_pow (by decide) _
  refine ⟨h1, ?_, hd.trans ?_⟩
  · simpa [Twin.count, Twin.depth, pow_succ, mul_comm] using h2
  · have hL80 : 80 ≤ L := by omega
    nlinarith

/- 从归一化后的根误差得到所有叶层。根允许 count 倍的 L^30 加性误差。 -/
theorem sample_batch_of_root {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hr : RoundOK m L)
    (i : Fin 2) (T : Finset (Fin m)) (hT : T ⊆ side c i)
    (hcard : T.card = Twin.count L * width m L)
    (herr : ∀ X j,
      let A := test G L X j ∩ side c i
      let μ := (width m L : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
      |((T ∩ A).card : ℝ) - (Twin.count L : ℝ) * μ| ≤
        (Twin.count L : ℝ) * (μ / (L : ℝ)^10 +
          (L : ℝ)^30 * (X.card + (1 : ℝ)))) : Batch G c L i T := by
  classical
  have hlpos : (0 : ℝ) < L := by exact_mod_cast (sample_host_pos h).1
  have hepos := (sample_host_pos h).2.2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := h.large; omega)
  have hd : (Twin.depth L : ℝ) ≤ (L : ℝ)^2 := by exact_mod_cast (sample_count_bounds h.large).2.2
  have hpow1 : (1 : ℝ) ≤ (L : ℝ)^2 := one_le_pow₀ hL1
  have hfac : 1 + 4 * (Twin.depth L : ℝ) ≤ 5 * (L : ℝ)^2 := by linarith
  have hfac12 : 1 + 4 * (Twin.depth L : ℝ) ≤ (L : ℝ)^12 :=
    hfac.trans (sample_coeff_pow_le h.large (by decide : 2 < 12) (by norm_num : 5 ≤ 10^12))
  have hfac5 : (1 + 4 * (Twin.depth L : ℝ)) * (L : ℝ)^5 ≤ (L : ℝ)^10 := by
    calc
      _ ≤ 5 * (L : ℝ)^2 * (L : ℝ)^5 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = 5 * (L : ℝ)^7 := by ring
      _ ≤ _ := sample_coeff_pow_le h.large (by decide) (by norm_num)
  have hfac50 : (1 + 4 * (Twin.depth L : ℝ)) * (L : ℝ)^30 ≤ (L : ℝ)^50 := by
    calc
      _ ≤ 5 * (L : ℝ)^2 * (L : ℝ)^30 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = 5 * (L : ℝ)^32 := by ring
      _ ≤ _ := sample_coeff_pow_le h.large (by decide) (by norm_num)
  let A := fun X j => test G L X j ∩ side c i
  let μ := fun X j => (width m L : ℝ) * vol G (A X j) / (G.edgeSet.ncard : ℝ)
  let e := fun X j => μ X j / (L : ℝ)^10 + (L : ℝ)^30 * (X.card + (1 : ℝ))
  have hμ : ∀ X j, 0 ≤ μ X j := by
    intro X j
    dsimp [μ]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) hepos.le
  have he : ∀ X j, 0 ≤ e X j := by
    intro X j
    have hh := hμ X j
    dsimp [e]
    positivity
  have hμe : ∀ X j, μ X j / (L : ℝ)^12 ≤ e X j := by
    intro X j
    have hp : (L : ℝ)^10 ≤ (L : ℝ)^12 := pow_le_pow_right₀ hL1 (by decide)
    have hh := div_le_div_of_nonneg_left (hμ X j) (by positivity : (0 : ℝ) < (L : ℝ)^10) hp
    dsimp [e]
    linarith [show 0 ≤ (L : ℝ)^30 * (X.card + (1 : ℝ)) by positivity]
  have hae : ∀ X j, (L : ℝ)^18 * (X.card + (1 : ℝ)) ≤ e X j := by
    intro X j
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL1 (by decide : 18 ≤ 30))
      (show 0 ≤ (X.card : ℝ) + 1 by positivity)
    dsimp [e]
    linarith [div_nonneg (hμ X j) (show 0 ≤ (L : ℝ)^10 by positivity)]
  obtain ⟨f, hf, hfd, hfu⟩ := sample_partition hr A μ e hμ he hμe hae
    (Twin.depth L) (width m L) 1 (by norm_num)
    ((div_le_one (pow_pos hlpos 12)).2 hfac12) T hcard (by
      intro X j
      simpa [Twin.count, Nat.cast_pow, Nat.cast_ofNat, μ, e, A] using herr X j)
  refine ⟨f, ?_, hfd, hfu⟩
  intro s
  refine ⟨(hf s).1.trans hT, (hf s).2.1, ?_⟩
  intro X j
  have hs := (hf s).2.2 X j
  have hr1 : (1 + 4 * (Twin.depth L : ℝ)) / (L : ℝ)^10 ≤ 1 / (L : ℝ)^5 := by
    apply (div_le_div_iff₀ (pow_pos hlpos 10) (pow_pos hlpos 5)).2
    simpa only [one_mul] using hfac5
  have hr2 := mul_le_mul_of_nonneg_right hr1 (hμ X j)
  have hr3 := mul_le_mul_of_nonneg_right hfac50
    (show 0 ≤ (X.card : ℝ) + 1 by positivity)
  dsimp [e] at hs
  change |((f s ∩ A X j).card : ℝ) - μ X j| ≤
    μ X j / (L : ℝ)^5 + (L : ℝ)^50 * (X.card + (1 : ℝ))
  simp only [div_eq_mul_inv] at hs hr2 ⊢
  nlinarith only [hs, hr2, hr3]

theorem sample_mass_bounds {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (T : Finset (Fin m)) :
    vol G T / (G.edgeSet.ncard : ℝ) ≤ 200 * (T.card : ℝ) / m ∧
    (T.card : ℝ) / m ≤ 50 * vol G T / (G.edgeSet.ncard : ℝ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (sample_host_pos h).2.1
  have hE := (sample_host_pos h).2.2
  have hh := sample_vol_bounds h T
  constructor
  · apply (div_le_div_iff₀ hE hm).2
    nlinarith [hh.1]
  · apply (div_le_div_iff₀ hm hE).2
    nlinarith [hh.2]

theorem sample_bias {μ ν b d : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hd2 : d ≤ 1/2)
    (hid : ν * (1-d) = μ-b) :
    ν ≤ 2 * μ ∧ |ν-μ| ≤ 2 * (μ*d+b) := by
  have hν2 : ν ≤ 2 * μ := by nlinarith [mul_nonneg hν (sub_nonneg.mpr hd2)]
  refine ⟨hν2, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [mul_nonneg hν hd, mul_nonneg hμ hd]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hν2) hd]

theorem sample_draw {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hr : RoundOK m L)
    (i : Fin 2) (Z : Finset (Fin m)) (hZ : Sparse G c L 40 Z)
    (t : ℕ) (ht : (t : ℝ) ≤ (m : ℝ) / (L : ℝ)^20) :
    ∃ S : Finset (Fin m), S ⊆ side c i \ Z ∧ S.card = t ∧
      ∀ X j,
        let A := test G L X j ∩ side c i
        let μ := (t : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
        |((S ∩ A).card : ℝ) - μ| ≤ 3 * μ / (L : ℝ)^12 +
          (400 * ((t : ℝ) / m) * (L : ℝ)^80 + (L : ℝ)^18) *
            (X.card + (1 : ℝ)) := by
  classical
  have hl : (0 : ℝ) < L := by exact_mod_cast (sample_host_pos h).1
  have hm : (0 : ℝ) < m := by exact_mod_cast (sample_host_pos h).2.1
  have hE := (sample_host_pos h).2.2
  have hp40 : (400 : ℝ) ≤ (L : ℝ)^40 := by
    simpa using sample_coeff_pow_le h.large (by decide : 0 < 40) (by norm_num : 400 ≤ 10^12)
  have hp20 : (400 : ℝ) ≤ (L : ℝ)^20 := by
    simpa using sample_coeff_pow_le h.large (by decide : 0 < 20) (by norm_num : 400 ≤ 10^12)
  let D := side c i ∩ Z
  let T := side c i \ Z
  let d : ℝ := vol G D / (G.edgeSet.ncard : ℝ)
  have hd0 : 0 ≤ d := div_nonneg (sample_vol_nonneg G D) hE.le
  have hd : d ≤ 200 / (L : ℝ)^40 := by
    calc
      d ≤ 200 * (D.card : ℝ) / m := (sample_mass_bounds h D).1
      _ ≤ 200 * (Z.card : ℝ) / m := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (show (D.card : ℝ) ≤ Z.card by
              exact_mod_cast Finset.card_le_card (show D ⊆ Z from Finset.inter_subset_right))
            (by norm_num)) hm.le
      _ ≤ 200 * ((m : ℝ) / (L : ℝ)^40) / m := by gcongr; exact hZ.1
      _ = 200 / (L : ℝ)^40 := by field_simp [ne_of_gt hl, ne_of_gt hm] <;> ring
  have hd2 : d ≤ 1/2 := by
    have hh : (200 : ℝ) / (L : ℝ)^40 ≤ 1/2 := by
      apply (div_le_iff₀ (pow_pos hl 40)).2
      linarith
    exact hd.trans hh
  have hTv : vol G T = (G.edgeSet.ncard : ℝ) - vol G D := by
    dsimp [T, D]
    rw [sample_vol_sdiff, sample_side_vol]
  have hTlow : (G.edgeSet.ncard : ℝ) / 2 ≤ vol G T := by
    have hh := (div_le_iff₀ hE).mp hd2
    rw [hTv]
    linarith
  have hTpos : 0 < vol G T := lt_of_lt_of_le (half_pos hE) hTlow
  have hcap : ∀ v ∈ T, (t : ℝ) * G.degree v ≤ vol G T := by
    intro v hv
    calc
      (t : ℝ) * G.degree v ≤ ((m : ℝ) / (L : ℝ)^20) * G.degree v := by gcongr
      _ = ((m : ℝ) * G.degree v) / (L : ℝ)^20 := by ring
      _ ≤ (200 * (G.edgeSet.ncard : ℝ)) / (L : ℝ)^20 := by
        exact div_le_div_of_nonneg_right (sample_degree_bounds h v).1 (by positivity)
      _ ≤ (G.edgeSet.ncard : ℝ) / 2 := by
        apply (div_le_iff₀ (pow_pos hl 20)).2
        nlinarith [mul_nonneg hE.le (sub_nonneg.mpr hp20)]
      _ ≤ vol G T := hTlow
  obtain ⟨S, hST, hcard, herr⟩ := sample_round_degree hr T
    (fun X j => test G L X j ∩ side c i) t hTpos hcap
  refine ⟨S, hST, hcard, ?_⟩
  intro X j
  let A := test G L X j ∩ side c i
  let μ : ℝ := (t : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
  let ν : ℝ := (t : ℝ) * vol G (A ∩ T) / vol G T
  let b : ℝ := (t : ℝ) * vol G (A ∩ Z) / (G.edgeSet.ncard : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) hE.le
  have hν : 0 ≤ ν := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) hTpos.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) hE.le
  have hAT : A ∩ T = A \ Z := by ext v; simp [A, T]; tauto
  have hid : ν * (1-d) = μ-b := by
    dsimp [ν, μ, b, d]
    rw [hAT, sample_vol_sdiff]
    have hvne : (G.edgeSet.ncard : ℝ) - vol G D ≠ 0 := by rw [← hTv]; exact ne_of_gt hTpos
    rw [hTv]
    field_simp [ne_of_gt hE, hvne]
    <;> ring
  have hbasic := sample_bias hμ hν hb hd0 hd2 hid
  have hcardμ : ((t : ℝ) / m) * A.card ≤ 50 * μ := by
    calc
      ((t : ℝ) / m) * A.card = (t : ℝ) * ((A.card : ℝ) / m) := by ring
      _ ≤ (t : ℝ) * (50 * vol G A / (G.edgeSet.ncard : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sample_mass_bounds h A).2 (Nat.cast_nonneg _)
      _ = 50 * μ := by dsimp [μ]; ring
  have hbup : b ≤ 10000 * μ / (L : ℝ)^40 +
      200 * ((t : ℝ) / m) * (L : ℝ)^80 * (X.card + (1 : ℝ)) := by
    have hztest : ((A ∩ Z).card : ℝ) ≤
        A.card / (L : ℝ)^40 + (L : ℝ)^80 * (X.card + (1 : ℝ)) := by
      simpa only [A, Finset.inter_comm, Nat.reduceSub] using hZ.2 i X j
    calc
      b = (t : ℝ) * (vol G (A ∩ Z) / (G.edgeSet.ncard : ℝ)) := by dsimp [b]; ring
      _ ≤ (t : ℝ) * (200 * ((A ∩ Z).card : ℝ) / m) := by
        exact mul_le_mul_of_nonneg_left (sample_mass_bounds h (A ∩ Z)).1
          (Nat.cast_nonneg _)
      _ = 200 * ((t : ℝ) / m) * (A ∩ Z).card := by ring
      _ ≤ 200 * ((t : ℝ) / m) *
          (A.card / (L : ℝ)^40 + (L : ℝ)^80 * (X.card + (1 : ℝ))) := by gcongr
      _ = 200 * (((t : ℝ) / m) * A.card) / (L : ℝ)^40 +
          200 * ((t : ℝ) / m) * (L : ℝ)^80 * (X.card + (1 : ℝ)) := by ring
      _ ≤ 200 * (50 * μ) / (L : ℝ)^40 +
          200 * ((t : ℝ) / m) * (L : ℝ)^80 * (X.card + (1 : ℝ)) := by gcongr
      _ = _ := by ring
  have hrel : (20400 : ℝ) / (L : ℝ)^40 ≤ 1 / (L : ℝ)^12 := by
    apply (div_le_div_iff₀ (pow_pos hl 40) (pow_pos hl 12)).2
    simpa only [one_mul, Nat.cast_ofNat] using
      sample_coeff_pow_le h.large (by decide : 12 < 40) (by norm_num : 20400 ≤ 10^12)
  have hbias : |ν-μ| ≤ μ / (L : ℝ)^12 +
      400 * ((t : ℝ) / m) * (L : ℝ)^80 * (X.card + (1 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hd hμ
    have hh2 := mul_le_mul_of_nonneg_right hrel hμ
    have hbias0 := hbasic.2
    simp only [div_eq_mul_inv] at hh hh2 hbup ⊢
    nlinarith only [hbias0, hh, hh2, hbup]
  have hs : |((S ∩ A).card : ℝ) - ν| ≤ ν / (L : ℝ)^12 +
      (L : ℝ)^18 * (X.card + (1 : ℝ)) := herr X j
  have hνup := div_le_div_of_nonneg_right hbasic.1 (show 0 ≤ (L : ℝ)^12 by positivity)
  have htri := abs_add_le (((S ∩ A).card : ℝ) - ν) (ν-μ)
  simp only [sub_add_sub_cancel] at htri
  change |((S ∩ A).card : ℝ) - μ| ≤ 3 * μ / (L : ℝ)^12 +
    (400 * ((t : ℝ) / m) * (L : ℝ)^80 + (L : ℝ)^18) * (X.card + (1 : ℝ))
  simp only [div_eq_mul_inv] at hs hνup hbias ⊢
  nlinarith only [hs, hνup, hbias, htri]

theorem sample_width_upper {m L : ℕ} (hL : 0 < L) :
    (width m L : ℝ) ≤ (m : ℝ) / (L : ℝ)^100 := by
  apply (le_div_iff₀ (pow_pos (show (0 : ℝ) < L by exact_mod_cast hL) 100)).2
  exact_mod_cast Nat.div_mul_le_self m (L^100)

theorem sample_seed {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hr : RoundOK m L) : SeedOK G c L := by
  classical
  have hlNat := (sample_host_pos h).1
  have hl : (0 : ℝ) < L := by exact_mod_cast hlNat
  have hm : (0 : ℝ) < m := by exact_mod_cast (sample_host_pos h).2.1
  have he := (sample_host_pos h).2.2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hw := sample_width_upper (m := m) hlNat
  have hwm : (width m L : ℝ) / m ≤ 1 / (L : ℝ)^100 := by
    apply (div_le_div_iff₀ hm (pow_pos hl 100)).2
    simpa using (le_div_iff₀ (pow_pos hl 100)).mp hw
  have hw20 : (width m L : ℝ) ≤ (m : ℝ) / (L : ℝ)^20 := by
    apply hw.trans
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hl 20)
      (pow_le_pow_right₀ hL1 (by decide))
  have hnoise : 400 * ((width m L : ℝ) / m) * (L : ℝ)^80 ≤ (L : ℝ)^18 := by
    calc
      _ ≤ 400 * (1 / (L : ℝ)^100) * (L : ℝ)^80 := by gcongr
      _ = (400 * (L : ℝ)^80) / (L : ℝ)^100 := by ring
      _ ≤ (L : ℝ)^18 := by
        apply (div_le_iff₀ (pow_pos hl 100)).2
        have hh := sample_coeff_pow_le h.large (by decide : 80 < 118)
          (by norm_num : 400 ≤ 10^12)
        norm_num only [Nat.cast_ofNat] at hh
        simpa only [← pow_add] using hh
  have hrel5 : (3 : ℝ) / (L : ℝ)^12 ≤ 1 / (L : ℝ)^5 := by
    apply (div_le_div_iff₀ (pow_pos hl 12) (pow_pos hl 5)).2
    simpa using sample_coeff_pow_le h.large (by decide : 5 < 12) (by norm_num : 3 ≤ 10^12)
  have hrel92 : (800 : ℝ) / (L : ℝ)^100 ≤ 1 / (L : ℝ)^92 := by
    apply (div_le_div_iff₀ (pow_pos hl 100) (pow_pos hl 92)).2
    simpa using sample_coeff_pow_le h.large (by decide : 92 < 100) (by norm_num : 800 ≤ 10^12)
  have hnoise28 : 2 * (L : ℝ)^18 ≤ (L : ℝ)^28 :=
    sample_coeff_pow_le h.large (by decide) (by norm_num)
  have hnoise50 : 2 * (L : ℝ)^18 ≤ (L : ℝ)^50 :=
    sample_coeff_pow_le h.large (by decide) (by norm_num)
  have hδ1 : (1 : ℝ) ≤ (L : ℝ)^12 := one_le_pow₀ hL1
  intro i Z hZ
  obtain ⟨S, hSsub, hScard, hSerr⟩ := sample_draw h hr i Z hZ (width m L) hw20
  have hSside : S ⊆ side c i := hSsub.trans Finset.sdiff_subset
  have hSd : Disjoint S Z := by
    apply Finset.disjoint_left.mpr
    intro v hv hz
    exact (Finset.mem_sdiff.mp (hSsub hv)).2 hz
  have herr : ∀ X j,
      let A := test G L X j ∩ side c i
      let μ := (width m L : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
      |((S ∩ A).card : ℝ) - μ| ≤ 3 * μ / (L : ℝ)^12 +
        2 * (L : ℝ)^18 * (X.card + (1 : ℝ)) := by
    intro X j
    have hh := mul_le_mul_of_nonneg_right hnoise
      (show 0 ≤ (X.card : ℝ) + 1 by positivity)
    have hs := hSerr X j
    dsimp only at hs ⊢
    nlinarith
  refine ⟨S, hSd, ⟨hSside, hScard, ?_⟩, ?_⟩
  · intro X j
    let A := test G L X j ∩ side c i
    let μ := (width m L : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
    have hμ : 0 ≤ μ := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) he.le
    have h1 := mul_le_mul_of_nonneg_right hrel5 hμ
    have h2 := mul_le_mul_of_nonneg_right hnoise50
      (show 0 ≤ (X.card : ℝ) + 1 by positivity)
    have hs := herr X j
    change |((S ∩ A).card : ℝ) - μ| ≤ μ / (L : ℝ)^5 +
      (L : ℝ)^50 * (X.card + (1 : ℝ))
    change |((S ∩ A).card : ℝ) - μ| ≤ 3 * μ / (L : ℝ)^12 +
      2 * (L : ℝ)^18 * (X.card + (1 : ℝ)) at hs
    simp only [div_eq_mul_inv] at hs h1 ⊢
    nlinarith only [hs, h1, h2]
  · constructor
    · rw [hScard]
      apply hw.trans
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hl 92)
        (pow_le_pow_right₀ hL1 (by decide))
    · intro j X b
      by_cases hji : j = i
      · subst j
        let A := test G L X b ∩ side c i
        let μ := (width m L : ℝ) * vol G A / (G.edgeSet.ncard : ℝ)
        have hμ : 0 ≤ μ := div_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (sample_vol_nonneg _ _)) he.le
        have hμup : μ ≤ 200 * (A.card : ℝ) / (L : ℝ)^100 := by
          calc
            μ = (width m L : ℝ) * (vol G A / (G.edgeSet.ncard : ℝ)) := by dsimp [μ]; ring
            _ ≤ (width m L : ℝ) * (200 * (A.card : ℝ) / m) := by
              exact mul_le_mul_of_nonneg_left (sample_mass_bounds h A).1
                (Nat.cast_nonneg _)
            _ = 200 * ((width m L : ℝ) / m) * A.card := by ring
            _ ≤ 200 * (1 / (L : ℝ)^100) * A.card := by gcongr
            _ = _ := by ring
        have hδμ : μ / (L : ℝ)^12 ≤ μ := by
          apply (div_le_iff₀ (pow_pos hl 12)).2
          nlinarith
        have hs := (abs_le.mp (herr X b)).2
        change ((S ∩ A).card : ℝ) - μ ≤ 3 * μ / (L : ℝ)^12 +
          2 * (L : ℝ)^18 * (X.card + (1 : ℝ)) at hs
        have h1 := mul_le_mul_of_nonneg_right hrel92 (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
        have h2 := mul_le_mul_of_nonneg_right hnoise28
          (show 0 ≤ (X.card : ℝ) + 1 by positivity)
        change ((S ∩ A).card : ℝ) ≤ A.card / (L : ℝ)^92 +
          (L : ℝ)^28 * (X.card + (1 : ℝ))
        simp only [div_eq_mul_inv] at hs hδμ hμup h1 ⊢
        nlinarith only [hs, hδμ, hμup, h1, h2]
      · have hdisj : S ∩ (test G L X b ∩ side c j) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v hv
          have hi : c v = i := by simpa [side] using hSside (Finset.mem_inter.mp hv).1
          have hj : c v = j := by
            simpa [side] using (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2
          exact hji (hj.symm.trans hi)
        dsimp only
        rw [hdisj]
        simp only [Finset.card_empty, Nat.cast_zero, Nat.reduceSub]
        positivity

theorem sample_total_bounds {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) :
    ((Twin.count L * width m L : ℕ) : ℝ) ≤ (m : ℝ) / (L : ℝ)^20 ∧
    (m : ℝ) ≤ 4 * ((Twin.count L * width m L : ℕ) : ℝ) * (L : ℝ)^20 := by
  have hlNat := (sample_host_pos h).1
  have hl : (0 : ℝ) < L := by exact_mod_cast hlNat
  have hL1 : 1 ≤ L := by omega
  have hw := sample_width_upper (m := m) hlNat
  have hc : (Twin.count L : ℝ) ≤ (L : ℝ)^80 := by
    exact_mod_cast (sample_count_bounds h.large).1
  have hc2 : (L : ℝ)^80 ≤ 2 * (Twin.count L : ℝ) := by
    exact_mod_cast (sample_count_bounds h.large).2.1.le
  have hLm : L^100 ≤ m := (Nat.pow_le_pow_right hL1 (by decide : 100 ≤ 500)).trans h.size
  have hw1 : 1 ≤ width m L := Nat.div_pos hLm (pow_pos hlNat 100)
  have hfloor : (m : ℝ) < ((width m L : ℝ) + 1) * (L : ℝ)^100 := by
    have hh : m < (width m L + 1) * L^100 := by
      have hh1 := Nat.mod_lt m (pow_pos hlNat 100)
      have hh2 := Nat.mod_add_div m (L^100)
      dsimp [width]
      nlinarith
    exact_mod_cast hh
  have hw1r : (1 : ℝ) ≤ width m L := by exact_mod_cast hw1
  have hwlow : (m : ℝ) ≤ 2 * (width m L : ℝ) * (L : ℝ)^100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1r) (show 0 ≤ (L : ℝ)^100 by positivity)]
  constructor
  · push_cast
    calc
      (Twin.count L : ℝ) * width m L ≤ (L : ℝ)^80 * ((m : ℝ) / (L : ℝ)^100) := by gcongr
      _ = (m : ℝ) / (L : ℝ)^20 := by field_simp [ne_of_gt hl] <;> ring
  · have hh := mul_le_mul_of_nonneg_right hc2
      (show 0 ≤ 2 * (width m L : ℝ) * (L : ℝ)^20 by positivity)
    have heq : (L : ℝ)^100 = (L : ℝ)^80 * (L : ℝ)^20 := by ring
    rw [heq] at hwlow
    push_cast
    nlinarith

theorem sample_fill {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hr : RoundOK m L) : FillOK G c L := by
  classical
  have hl : (0 : ℝ) < L := by exact_mod_cast (sample_host_pos h).1
  have hm : (0 : ℝ) < m := by exact_mod_cast (sample_host_pos h).2.1
  have hE := (sample_host_pos h).2.2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := h.large; omega)
  let N := Twin.count L * width m L
  have hNup : (N : ℝ) ≤ (m : ℝ) / (L : ℝ)^20 := (sample_total_bounds h).1
  have hNlow : (m : ℝ) ≤ 4 * (N : ℝ) * (L : ℝ)^20 := (sample_total_bounds h).2
  have h4 : (4 : ℝ) * (L : ℝ)^20 ≤ (L : ℝ)^40 :=
    sample_coeff_pow_le h.large (by decide) (by norm_num)
  have hmN : (m : ℝ) / (L : ℝ)^40 ≤ (N : ℝ) := by
    apply (div_le_iff₀ (pow_pos hl 40)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hrel : 3 / (L : ℝ)^12 + 204 / (L : ℝ)^20 ≤ 1 / (L : ℝ)^10 := by
    have h1 : (6 : ℝ) / (L : ℝ)^12 ≤ 1 / (L : ℝ)^10 := by
      apply (div_le_div_iff₀ (pow_pos hl 12) (pow_pos hl 10)).2
      simpa using sample_coeff_pow_le h.large (by decide : 10 < 12) (by norm_num : 6 ≤ 10^12)
    have h2 : (408 : ℝ) / (L : ℝ)^20 ≤ 1 / (L : ℝ)^10 := by
      apply (div_le_div_iff₀ (pow_pos hl 20) (pow_pos hl 10)).2
      simpa using sample_coeff_pow_le h.large (by decide : 10 < 20) (by norm_num : 408 ≤ 10^12)
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith only [h1, h2]
  have hadd : 400 * (L : ℝ)^60 + (L : ℝ)^18 + (L : ℝ)^80 ≤
      (Twin.count L : ℝ) * (L : ℝ)^30 := by
    have hh1 : 400 * (L : ℝ)^60 ≤ (L : ℝ)^80 :=
      sample_coeff_pow_le h.large (by decide) (by norm_num)
    have hh2 : (L : ℝ)^18 ≤ (L : ℝ)^80 := pow_le_pow_right₀ hL1 (by decide)
    have hh3 : (L : ℝ)^80 ≤ 2 * (Twin.count L : ℝ) := by
      exact_mod_cast (sample_count_bounds h.large).2.1.le
    have hh4 : (6 : ℝ) ≤ (L : ℝ)^30 := by
      simpa using sample_coeff_pow_le h.large (by decide : 0 < 30) (by norm_num : 6 ≤ 10^12)
    nlinarith [mul_nonneg (Nat.cast_nonneg (Twin.count L) : (0 : ℝ) ≤ Twin.count L)
      (sub_nonneg.mpr hh4)]
  intro i A B hAside hBside hAB hABcard hZ
  let Z := A ∪ B
  have hAcard : (A.card : ℝ) ≤ (m : ℝ) / (L : ℝ)^40 := by
    calc
      (A.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.subset_union_left
      _ ≤ _ := hZ.1
  have hAN : A.card ≤ N := by exact_mod_cast hAcard.trans hmN
  let t := N - A.card
  have htadd : t + A.card = N := Nat.sub_add_cancel hAN
  have htN : (t : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N A.card
  obtain ⟨R, hRsub, hRcard, hRerr⟩ := sample_draw h hr i Z hZ t (htN.trans hNup)
  have hRside : R ⊆ side c i := hRsub.trans Finset.sdiff_subset
  have hRd : Disjoint R Z := by
    apply Finset.disjoint_left.mpr
    intro v hv hz
    exact (Finset.mem_sdiff.mp (hRsub hv)).2 hz
  have htfrac : (t : ℝ) / m ≤ 1 / (L : ℝ)^20 := by
    apply (div_le_div_iff₀ hm (pow_pos hl 20)).2
    simpa using (le_div_iff₀ (pow_pos hl 20)).mp (htN.trans hNup)
  have hnoise : 400 * ((t : ℝ) / m) * (L : ℝ)^80 ≤ 400 * (L : ℝ)^60 := by
    calc
      _ ≤ 400 * (1 / (L : ℝ)^20) * (L : ℝ)^80 := by gcongr
      _ = _ := by field_simp [ne_of_gt hl] <;> ring
  have hroot (C : Finset (Fin m)) (hC : C ⊆ Z) (hCside : C ⊆ side c i)
      (hCc : C.card = A.card) : Batch G c L i (R ∪ C) := by
    have hdRC : Disjoint R C := hRd.mono_right hC
    apply sample_batch_of_root h hr i (R ∪ C)
      (Finset.union_subset hRside hCside)
    · rw [Finset.card_union_of_disjoint hdRC, hRcard, hCc, htadd]
    · intro X j
      let D := test G L X j ∩ side c i
      let M : ℝ := (N : ℝ) * vol G D / (G.edgeSet.ncard : ℝ)
      let μ : ℝ := (t : ℝ) * vol G D / (G.edgeSet.ncard : ℝ)
      let β : ℝ := (A.card : ℝ) * vol G D / (G.edgeSet.ncard : ℝ)
      have hDn : 0 ≤ vol G D := sample_vol_nonneg G D
      have hM : 0 ≤ M := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDn) hE.le
      have hμM : μ ≤ M := by dsimp [μ, M]; gcongr
      have hβ : β ≤ 4 * M / (L : ℝ)^20 := by
        calc
          β ≤ ((m : ℝ) / (L : ℝ)^40) * vol G D / (G.edgeSet.ncard : ℝ) := by
            dsimp [β]
            gcongr
          _ ≤ (4 * (N : ℝ) * (L : ℝ)^20 / (L : ℝ)^40) *
              vol G D / (G.edgeSet.ncard : ℝ) := by gcongr
          _ = 4 * M / (L : ℝ)^20 := by dsimp [M]; field_simp [ne_of_gt hl, ne_of_gt hE] <;> ring
      have hcardD : (D.card : ℝ) / (L : ℝ)^40 ≤ 200 * M / (L : ℝ)^20 := by
        have hd := (sample_mass_bounds h D).2
        have hd' : (D.card : ℝ) ≤ 50 * (m : ℝ) * vol G D / (G.edgeSet.ncard : ℝ) := by
          have hh := (div_le_iff₀ hm).mp hd
          calc
            (D.card : ℝ) ≤ (50 * vol G D / (G.edgeSet.ncard : ℝ)) * (m : ℝ) := hh
            _ = 50 * (m : ℝ) * vol G D / (G.edgeSet.ncard : ℝ) := by ring
        calc
          (D.card : ℝ) / (L : ℝ)^40 ≤
              (50 * (m : ℝ) * vol G D / (G.edgeSet.ncard : ℝ)) / (L : ℝ)^40 := by gcongr
          _ ≤ (50 * (4 * (N : ℝ) * (L : ℝ)^20) * vol G D /
              (G.edgeSet.ncard : ℝ)) / (L : ℝ)^40 := by gcongr
          _ = 200 * M / (L : ℝ)^20 := by dsimp [M]; field_simp [ne_of_gt hl, ne_of_gt hE] <;> ring
      have hCtest : ((C ∩ D).card : ℝ) ≤ 200 * M / (L : ℝ)^20 +
          (L : ℝ)^80 * (X.card + (1 : ℝ)) := by
        have hcsub : C ∩ D ⊆ Z ∩ D := Finset.inter_subset_inter_right hC
        have hc := Finset.card_le_card hcsub
        have hz := hZ.2 i X j
        change ((Z ∩ D).card : ℝ) ≤ D.card / (L : ℝ)^40 +
          (L : ℝ)^80 * (X.card + (1 : ℝ)) at hz
        exact (show ((C ∩ D).card : ℝ) ≤ (Z ∩ D).card by exact_mod_cast hc).trans
          (hz.trans (add_le_add hcardD le_rfl))
      have hcount : (((R ∪ C) ∩ D).card : ℝ) =
          ((R ∩ D).card : ℝ) + ((C ∩ D).card : ℝ) := by
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (hdRC.mono Finset.inter_subset_left Finset.inter_subset_left)]
        push_cast
        rfl
      have hMsum : M = μ + β := by
        have hh : (N : ℝ) = (t : ℝ) + A.card := by exact_mod_cast htadd.symm
        dsimp [M, μ, β]
        rw [hh]
        ring
      have hs := hRerr X j
      change |((R ∩ D).card : ℝ) - μ| ≤ 3 * μ / (L : ℝ)^12 +
        (400 * ((t : ℝ) / m) * (L : ℝ)^80 + (L : ℝ)^18) *
          (X.card + (1 : ℝ)) at hs
      have htri : |(((R ∪ C) ∩ D).card : ℝ) - M| ≤
          |((R ∩ D).card : ℝ) - μ| + ((C ∩ D).card : ℝ) + β := by
        rw [hcount, hMsum]
        have hβn : 0 ≤ β := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hDn) hE.le
        have hh := abs_add_le (((R ∩ D).card : ℝ) - μ) (((C ∩ D).card : ℝ) - β)
        have hh2 : |((C ∩ D).card : ℝ) - β| ≤ ((C ∩ D).card : ℝ) + β := by
          apply abs_le.mpr
          constructor <;> linarith [show (0 : ℝ) ≤ (C ∩ D).card by positivity]
        have heq : ((R ∩ D).card : ℝ) + ((C ∩ D).card : ℝ) - (μ+β) =
            (((R ∩ D).card : ℝ) - μ) + (((C ∩ D).card : ℝ) - β) := by ring
        rw [heq]
        linarith
      have hrelM := mul_le_mul_of_nonneg_right hrel hM
      have haddX := mul_le_mul_of_nonneg_right hadd
        (show 0 ≤ (X.card : ℝ) + 1 by positivity)
      have hnoiseX := mul_le_mul_of_nonneg_right hnoise
        (show 0 ≤ (X.card : ℝ) + 1 by positivity)
      have hμM' := div_le_div_of_nonneg_right hμM (show 0 ≤ (L : ℝ)^12 by positivity)
      have hfinal : |(((R ∪ C) ∩ D).card : ℝ) - M| ≤
          M / (L : ℝ)^10 + (Twin.count L : ℝ) * (L : ℝ)^30 * (X.card + (1 : ℝ)) := by
        simp only [div_eq_mul_inv] at hs hβ hCtest hrelM hμM' hnoiseX ⊢
        nlinarith only [hs, hβ, hCtest, htri, hrelM, haddX, hnoiseX, hμM']
      convert hfinal using 2 <;> dsimp [D, M, N] <;> push_cast <;> ring
  exact ⟨R, hRd, hroot A Finset.subset_union_left hAside rfl,
    hroot B Finset.subset_union_right hBside hABcard.symm⟩

theorem sample {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hr : RoundOK m L) :
    SeedOK G c L ∧ FillOK G c L := by
  exact ⟨sample_seed h hr, sample_fill h hr⟩


end
end Twin

namespace Twin

/- 有向开关：先证明单组的消去规则，再逐个加入端点。 -/
private def swRot {L : ℕ} (j : Fin (2 * L)) : Fin (2 * L) :=
  ⟨(j.val + 1) % (2 * L), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

private abbrev SwPorts (T I : Type) (L : ℕ) := T ⊕ (I × Fin (2 * L))

private def swAct {T I : Type} {L : ℕ} (π : Equiv.Perm T) (b : I → Bool) :
    SwPorts T I L → SwPorts T I L
  | .inl t => .inl (π t)
  | .inr (i, j) => .inr (i, if b i then swRot j else j)

private def SwUniversal (T I : Type) (L : ℕ) : Prop :=
  ∃ s : Equiv.Perm (SwPorts T I L), ∀ π : Equiv.Perm T,
    ∃ b : I → Bool, OneOrbit (fun x => swAct π b (s x))

private theorem swOrbit_transport {A B : Type} (e : A ≃ B) {f : A → A} {g : B → B}
    (he : ∀ x, e (f x) = g (e x)) (hf : OneOrbit f) : OneOrbit g := by
  intro U hU x y hx
  have h := hf (fun a => U (e a)) (fun a => by simpa [he a] using hU (e a))
    (e.symm x) (e.symm y)
  simpa using h (by simpa using hx)

private def swRouteFn {A : Type} [DecidableEq A] {L : ℕ} (hL : 0 < L)
    (a d : A) : A ⊕ Fin (2 * L) → A ⊕ Fin (2 * L)
  | .inl x => if x = a then .inr ⟨2 * L - 2, by omega⟩
      else if x = d then .inr ⟨2 * L - 1, by omega⟩ else .inl x
  | .inr j => if j.val = 0 then .inl a
      else if j.val = 1 then .inl d else .inr ⟨j.val - 2, by omega⟩

private theorem swRoute_injective {A : Type} [DecidableEq A] {L : ℕ}
    (hL : 0 < L) (a d : A) (had : a ≠ d) :
    Function.Injective (swRouteFn hL a d) := by
  intro x y hxy
  cases x <;> cases y
  all_goals simp only [swRouteFn] at hxy
  all_goals split_ifs at hxy <;> simp_all [Fin.ext_iff] <;> omega

private noncomputable def swRoute {A : Type} [Finite A] [DecidableEq A] {L : ℕ}
    (hL : 0 < L) (a d : A) (had : a ≠ d) : Equiv.Perm (A ⊕ Fin (2 * L)) :=
  Equiv.ofBijective (swRouteFn hL a d)
    (swRoute_injective hL a d had).bijective_of_finite

private def swEnd {A : Type} (a d : A) (c : Bool) (j : ℕ) : A :=
  if c then (if j = 0 then a else d) else (if j % 2 = 0 then a else d)

private theorem swInsert {A : Type} [Finite A] [DecidableEq A] {L : ℕ}
    (hL : 0 < L) (a d : A) (had : a ≠ d) (s : Equiv.Perm A)
    (f : A → A) (c : Bool)
    (hf : OneOrbit (fun x => f ((if c then Equiv.swap a d else Equiv.refl A) (s x)))) :
    OneOrbit (fun x => Sum.map f (fun j => if c then swRot j else j)
      (swRoute hL a d had ((Equiv.sumCongr s (Equiv.refl _)) x))) := by
  intro U hU x y hx
  have hz : U (.inr (⟨0, by omega⟩ : Fin (2 * L))) ↔ U (.inl (f a)) := by
    simpa [swRoute, swRouteFn] using hU (.inr ⟨0, by omega⟩)
  have ho : U (.inr (⟨1, by omega⟩ : Fin (2 * L))) ↔ U (.inl (f d)) := by
    simpa [swRoute, swRouteFn] using hU (.inr ⟨1, by omega⟩)
  have hp : ∀ j : Fin (2 * L), U (.inr j) ↔ U (.inl (f (swEnd a d c j.val))) := by
    intro j
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | h n ih =>
      by_cases hn0 : n = 0
      · have ej : j = ⟨0, by omega⟩ := Fin.ext (hj.trans hn0)
        rw [ej, hn0]
        simpa [swEnd] using hz
      by_cases hn1 : n = 1
      · have ej : j = ⟨1, by omega⟩ := Fin.ext (hj.trans hn1)
        rw [ej, hn1]
        cases c <;> simpa [swEnd] using ho
      have hn : 2 ≤ j.val := by omega
      have hs := hU (.inr j)
      have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ 1 := by omega
      cases c with
      | false =>
        have he : swEnd a d false (j.val - 2) = swEnd a d false j.val := by
          have hm : (j.val - 2) % 2 = j.val % 2 := by omega
          simp [swEnd, hm]
        have hi := ih (j.val - 2) (by omega) ⟨j.val - 2, by omega⟩ rfl
        have hs' : U (.inr j) ↔ U (.inr (⟨j.val - 2, by omega⟩ : Fin (2 * L))) := by
          simpa [swRoute, swRouteFn, hj0, hj1] using hs
        rw [← hj]
        simpa [he] using hs'.trans hi
      | true =>
        have er : swRot (⟨j.val - 2, by omega⟩ : Fin (2 * L)) =
            ⟨j.val - 1, by omega⟩ := by
          apply Fin.ext
          simp only [swRot]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hi := ih (j.val - 1) (by omega) ⟨j.val - 1, by omega⟩ rfl
        have he : swEnd a d true (j.val - 1) = swEnd a d true j.val := by
          simp [swEnd, show j.val - 1 ≠ 0 by omega, hj0]
        have hs' : U (.inr j) ↔ U (.inr (⟨j.val - 1, by omega⟩ : Fin (2 * L))) := by
          simpa [swRoute, swRouteFn, hj0, hj1, er] using hs
        rw [← hj]
        simpa [he] using hs'.trans hi
  have heven : (2 * L - 2) % 2 = 0 := by omega
  have hodd : (2 * L - 1) % 2 ≠ 0 := by omega
  have hr0 : swRot (⟨2 * L - 2, by omega⟩ : Fin (2 * L)) =
      ⟨2 * L - 1, by omega⟩ := by
    apply Fin.ext
    simp only [swRot]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hr1 : swRot (⟨2 * L - 1, by omega⟩ : Fin (2 * L)) =
      ⟨0, by omega⟩ := by
    apply Fin.ext
    simp only [swRot]
    have hh : 2 * L - 1 + 1 = 2 * L := by omega
    simp [hh]
  have hv : ∀ z, U (.inl z) ↔
      U (.inl (f ((if c then Equiv.swap a d else Equiv.refl A) (s z)))) := by
    intro z
    have hs := hU (.inl z)
    by_cases ha : s z = a
    · cases c with
      | false =>
        have ht := hp ⟨2 * L - 2, by omega⟩
        simp only [swEnd, Bool.false_eq_true, ↓reduceIte, heven] at ht
        simpa [ha] using
          (show U (.inl z) ↔ U (.inr (⟨2 * L - 2, by omega⟩ : Fin (2 * L))) from
            by simpa [swRoute, swRouteFn, ha] using hs).trans ht
      | true =>
        have ht := hp ⟨2 * L - 1, by omega⟩
        have hn : 2 * L - 1 ≠ 0 := by omega
        simpa [swEnd, hn, ha] using
          (show U (.inl z) ↔ U (.inr (⟨2 * L - 1, by omega⟩ : Fin (2 * L))) from
            by simpa [swRoute, swRouteFn, ha, hr0] using hs).trans ht
    by_cases hd : s z = d
    · cases c with
      | false =>
        have ht := hp ⟨2 * L - 1, by omega⟩
        simpa [swEnd, hodd, hd] using
          (show U (.inl z) ↔ U (.inr (⟨2 * L - 1, by omega⟩ : Fin (2 * L))) from
            by simpa [swRoute, swRouteFn, ha, hd, Ne.symm had] using hs).trans ht
      | true =>
        simpa [hd] using
          (show U (.inl z) ↔ U (.inr (⟨0, by omega⟩ : Fin (2 * L))) from
            by simpa [swRoute, swRouteFn, ha, hd, hr1, Ne.symm had] using hs).trans hz
    · cases c <;> simpa [swRoute, swRouteFn, ha, hd, Equiv.swap_apply_of_ne_of_ne ha hd]
        using hs
  have rep : ∀ z, ∃ t, U z ↔ U (.inl t) := by
    intro z
    cases z with
    | inl z => exact ⟨z, Iff.rfl⟩
    | inr j => exact ⟨f (swEnd a d c j.val), hp j⟩
  obtain ⟨u, hu⟩ := rep x
  obtain ⟨v, hv'⟩ := rep y
  exact hv'.mpr (hf (fun z => U (.inl z)) hv u v (hu.mp hx))

private def swOuter {T I : Type} {L : ℕ} (π : Equiv.Perm (Option T)) (b : I → Bool) :
    Option (SwPorts T I L) → Option (SwPorts T I L)
  | none => (π none).map Sum.inl
  | some (.inl t) => (π (some t)).map Sum.inl
  | some (.inr (i, j)) => some (.inr (i, if b i then swRot j else j))

private theorem swDelete {T I : Type} {L : ℕ} (π : Equiv.Perm (Option T))
    (hn : π none ≠ none) (b : I → Bool) (s : Equiv.Perm (SwPorts T I L))
    (hs : OneOrbit (fun x => swAct (Equiv.removeNone π) b (s x))) :
    OneOrbit (fun x => swOuter π b (s.optionCongr x)) := by
  intro U hU x y hx
  have hnU : U none ↔ U ((π none).map Sum.inl) := by simpa [swOuter] using hU none
  have hv : ∀ z, U (some z) ↔ U (some (swAct (Equiv.removeNone π) b (s z))) := by
    intro z
    have h := hU (some z)
    cases he : s z with
    | inl t =>
      cases ht : π (some t) with
      | none =>
        have hr := Equiv.removeNone_none π ht
        have hh : U (some z) ↔ U none := by simpa [he, swOuter, ht] using h
        simpa [swAct, he, ← hr] using hh.trans hnU
      | some u =>
        have hr : Equiv.removeNone π t = u := by
          have hr := Equiv.removeNone_some π ⟨u, ht⟩
          simpa [ht] using hr
        simpa [he, swOuter, ht, swAct, hr] using h
    | inr p => simpa [he, swOuter, swAct] using h
  obtain ⟨t, ht⟩ : ∃ t, π none = some t := by
    cases h : π none with
    | none => exact (hn h).elim
    | some t => exact ⟨t, rfl⟩
  have hnone : U none ↔ U (some (.inl t)) := by simpa [ht] using hnU
  have rep : ∀ z, ∃ v, U z ↔ U (some v) := by
    intro z
    cases z with
    | none => exact ⟨.inl t, hnone⟩
    | some z => exact ⟨z, Iff.rfl⟩
  obtain ⟨u, hu⟩ := rep x
  obtain ⟨v, hv'⟩ := rep y
  exact hv'.mpr (hs (fun z => U (some z)) hv u v (hu.mp hx))

private def swSplit {T I : Type} {L : ℕ} :
    SwPorts (Option T) (Option I) L ≃ Option (SwPorts T I L) ⊕ Fin (2 * L) where
  toFun
    | .inl none => .inl none
    | .inl (some t) => .inl (some (.inl t))
    | .inr (none, j) => .inr j
    | .inr (some i, j) => .inl (some (.inr (i, j)))
  invFun
    | .inl none => .inl none
    | .inl (some (.inl t)) => .inl (some t)
    | .inl (some (.inr (i, j))) => .inr (some i, j)
    | .inr j => .inr (none, j)
  left_inv := by rintro ((_ | t) | ⟨(_ | i), j⟩) <;> rfl
  right_inv := by rintro ((_ | (t | ⟨i, j⟩)) | j) <;> rfl

private theorem swStep {T I : Type} [Finite T] [Finite I] [Nonempty T] {L : ℕ}
    (hL : 0 < L) (ih : SwUniversal T I L) : SwUniversal (Option T) (Option I) L := by
  classical
  obtain ⟨s, hs⟩ := ih
  let t : T := Classical.choice inferInstance
  let a : Option (SwPorts T I L) := some (.inl t)
  have had : a ≠ none := by simp [a]
  let r := swRoute hL a none had
  let e : SwPorts (Option T) (Option I) L ≃ Option (SwPorts T I L) ⊕ Fin (2 * L) := swSplit
  let s' := (Equiv.sumCongr s.optionCongr (Equiv.refl (Fin (2 * L)))).trans r
  refine ⟨(e.trans s').trans e.symm, ?_⟩
  intro π
  let c : Bool := decide (π none = none)
  let τ : Equiv.Perm (Option T) := π * (if c then Equiv.swap (some t) none else 1)
  have hn : τ none ≠ none := by
    by_cases h : π none = none
    · have ht : π (some t) ≠ none := by
        intro he
        have := π.injective (he.trans h.symm)
        simp at this
      simpa [τ, c, h] using ht
    · simpa [τ, c, h] using h
  obtain ⟨b, hb⟩ := hs (Equiv.removeNone τ)
  let b' : Option I → Bool := fun i => i.elim c b
  refine ⟨b', ?_⟩
  have hswap : ∀ z : Option (SwPorts T I L),
      swOuter π b ((if c then Equiv.swap a none else Equiv.refl _) z) = swOuter τ b z := by
    intro z
    cases hc : c with
    | false => simp [τ, hc]
    | true =>
      simp only [hc, ↓reduceIte]
      cases z with
      | none => simp [a, swOuter, τ, hc]
      | some z =>
        cases z with
        | inl u =>
          by_cases hu : u = t <;> simp [a, swOuter, τ, hc, Equiv.swap_apply_def, hu]
        | inr p => simp [a, swOuter, τ, hc, Equiv.swap_apply_def]
  have hbase : OneOrbit (fun x => swOuter π b
      ((if c then Equiv.swap a none else Equiv.refl _) (s.optionCongr x))) := by
    simpa only [hswap] using swDelete τ hn b s hb
  have hfull := swInsert hL a none had s.optionCongr (swOuter π b) c hbase
  apply swOrbit_transport e.symm (f := fun x =>
    Sum.map (swOuter π b) (fun j => if c then swRot j else j) (s' x))
    (g := fun x => swAct π b' (((e.trans s').trans e.symm) x)) ?_ hfull
  intro x
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  generalize s' x = z
  cases z with
  | inl z =>
    cases z with
    | none =>
      cases hπ : π none <;> simp [e, swSplit, swOuter, swAct, hπ]
    | some z =>
      cases z with
      | inl u => cases hπ : π (some u) <;> simp [e, swSplit, swOuter, swAct, hπ]
      | inr p => rcases p with ⟨i, j⟩; cases hb : b i <;> simp [e, swSplit, swOuter, swAct, b', hb]
  | inr j => cases hc : c <;> simp [e, swSplit, swAct, b', hc]

private theorem swRelabel {T I T' I' : Type} {L : ℕ} (et : T ≃ T') (ei : I ≃ I')
    (h : SwUniversal T I L) : SwUniversal T' I' L := by
  obtain ⟨s, hs⟩ := h
  let e : SwPorts T I L ≃ SwPorts T' I' L :=
    Equiv.sumCongr et (Equiv.prodCongr ei (Equiv.refl _))
  refine ⟨(e.symm.trans s).trans e, ?_⟩
  intro π
  let τ : Equiv.Perm T := (et.trans π).trans et.symm
  obtain ⟨b, hb⟩ := hs τ
  refine ⟨fun i => b (ei.symm i), ?_⟩
  apply swOrbit_transport e (f := fun x => swAct τ b (s x)) ?_ hb
  intro x
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  generalize s x = z
  cases z with
  | inl t => simp [e, swAct, τ]
  | inr p => rcases p with ⟨i, j⟩; simp [e, swAct]

private theorem swFinite (n L : ℕ) (hL : 0 < L) : SwUniversal (Fin (n + 1)) (Fin n) L := by
  induction n with
  | zero =>
    refine ⟨Equiv.refl _, fun π => ⟨fun i => Fin.elim0 i, ?_⟩⟩
    intro U hU x y hx
    have he : x = y := by
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Fin.ext (by omega))
        | inr y => exact Fin.elim0 y.1
      | inr x => exact Fin.elim0 x.1
    simpa [← he] using hx
  | succ n ih =>
    exact swRelabel (finSuccEquiv (n + 1)).symm (finSuccEquiv n).symm (swStep hL ih)

theorem switching {w L : ℕ} (hw : 0 < w) (hL : 0 < L) :
    ∃ σ : Equiv.Perm (Pins w L), ∀ π : Equiv.Perm (Fin w),
      ∃ b : Fin (w-1) → Bool, OneOrbit (fun x => flipPins π b (σ x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  obtain ⟨s,hs⟩ := swFinite n L hL
  refine ⟨s,fun π => ?_⟩
  obtain ⟨b,hb⟩ := hs π
  refine ⟨b,?_⟩
  have he : (fun x => flipPins (w := n+1) (L := L) π b (s x)) =
      (fun x => swAct π b (s x)) := by
    funext x
    cases s x with
    | inl i => rfl
    | inr z =>
      rcases z with ⟨i,j⟩
      simp only [flipPins,swAct,swRot]
  exact (congrArg (@OneOrbit (Pins (n+1) L)) he).mpr hb

end Twin

/-!
单连接随机游走桥。有限轨迹的 cons 求和与正质量邻接证明改编自
lefttosolve2/open-math-agents, Erdos642...R1.H2, §§1816,2582
（Apache-2.0，@sjortiz）；其余指定位置公式及桥估计在此独立给出。
-/
namespace Twin.BridgeProof
open SimpleGraph Finset Erdos642RandomWalkKernel
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem wn (n : ℕ) (a b : V) : 0 ≤ walkWeight G n a b := by
  induction n generalizing a with
  | zero => simp only [walkWeight_zero]; split <;> positivity
  | succ n ih => exact sum_nonneg fun x _ => mul_nonneg (step_nonneg G a x) (ih x)

theorem rows (hp : ∀ a, 0 < G.degree a) (n : ℕ) (a : V) :
    ∑ b, walkWeight G n a b = 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [walkWeight_succ]
    rw [sum_comm]
    simp only [← mul_sum, ih, mul_one, sum_step G hp]

noncomputable def wt : (n : ℕ) → V → (Fin n → V) → ℝ
  | 0, _, _ => 1
  | n+1, a, p => step G a (p 0) * wt n (p 0) (Fin.tail p)

def pos : (n : ℕ) → V → (Fin n → V) → ℕ → V
  | 0, a, _, _ => a
  | _+1, a, _, 0 => a
  | n+1, _, p, k+1 => pos n (p 0) (Fin.tail p) k

@[simp] theorem pos_zero (n : ℕ) (a : V) (p : Fin n → V) : pos n a p 0 = a := by
  cases n <;> rfl

theorem pos_eq (n : ℕ) (a : V) (p : Fin n → V) (i : Fin (n+1)) :
    pos n a p i.val = (Fin.cons a p : Fin (n+1) → V) i := by
  induction n generalizing a with
  | zero => have hi : i = 0 := Fin.eq_zero i; subst i; rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.val_succ, pos, Fin.cons_succ, Fin.cons_self_tail] using
        ih (p 0) (Fin.tail p) j

theorem sum_cons {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n+1) → V) → R) :
    (∑ p, f p) = ∑ a : V, ∑ p : Fin n → V, f (Fin.cons a p) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => V)
  have h := Fintype.sum_equiv e (fun ap : V × (Fin n → V) => f (Fin.cons ap.1 ap.2)) f
    (fun _ => rfl)
  rw [← h, ← univ_product_univ, sum_product]

theorem wt_nonneg (n : ℕ) (a : V) (p : Fin n → V) : 0 ≤ wt G n a p := by
  induction n generalizing a with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (step_nonneg G _ _) (ih _ _)

theorem wt_pos (n : ℕ) (a : V) (p : Fin n → V) (hw : 0 < wt G n a p) :
    ∀ i : Fin n, G.Adj ((Fin.cons a p : Fin (n+1) → V) i.castSucc) ((Fin.cons a p : Fin (n+1) → V) i.succ) := by
  induction n generalizing a with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have hw' : 0 < step G a (p 0) ∧ 0 < wt G n (p 0) (Fin.tail p) := by
      change 0 < step G a (p 0) * wt G n (p 0) (Fin.tail p) at hw
      rcases mul_pos_iff.mp hw with hh | hh
      · exact hh
      · exact (not_lt_of_ge (step_nonneg G a (p 0)) hh.1).elim
    rw [Fin.forall_fin_succ]
    constructor
    · simpa using (step_pos_iff_adj G a (p 0)).mp hw'.1
    · have hi := ih (p 0) (Fin.tail p) hw'.2
      rw [Fin.cons_self_tail] at hi
      simpa only [Fin.castSucc_succ, Fin.cons_succ] using hi

noncomputable def mass (n : ℕ) (a : V) (P : (Fin n → V) → Prop) : ℝ := by
  classical
  exact ∑ p, if P p then wt G n a p else 0

theorem mass_nonneg (n : ℕ) (a : V) (P : (Fin n → V) → Prop) : 0 ≤ mass G n a P := by
  classical
  exact sum_nonneg fun p _ => by split <;> simp_all [wt_nonneg]

theorem mass_congr {n : ℕ} {a : V} {P Q : (Fin n → V) → Prop}
    (h : ∀ p, P p ↔ Q p) : mass G n a P = mass G n a Q := by
  classical
  simp only [mass, h]

theorem mass_mono {n : ℕ} {a : V} {P Q : (Fin n → V) → Prop}
    (h : ∀ p, P p → Q p) : mass G n a P ≤ mass G n a Q := by
  classical
  apply sum_le_sum
  intro p _
  by_cases hp : P p
  · simp [hp, h p hp]
  · simp only [if_neg hp]
    split <;> simp_all [wt_nonneg]

theorem mass_union {I : Type*} [Fintype I] (n : ℕ) (a : V)
    (P : I → (Fin n → V) → Prop) :
    mass G n a (fun p => ∃ i, P i p) ≤ ∑ i, mass G n a (P i) := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  by_cases hp : ∃ i, P i p
  · rw [if_pos hp]
    obtain ⟨i, hi⟩ := hp
    calc
      wt G n a p = (if P i p then wt G n a p else 0) := (if_pos hi).symm
      _ ≤ ∑ i, if P i p then wt G n a p else 0 :=
        single_le_sum (f := fun j => if P j p then wt G n a p else 0)
          (fun j _ => by split <;> simp_all [wt_nonneg]) (mem_univ i)
  · simp only [if_neg hp]
    exact sum_nonneg fun i _ => by split <;> simp_all [wt_nonneg]

theorem mass_sub (n : ℕ) (a : V) (P Q : (Fin n → V) → Prop) :
    mass G n a P - mass G n a (fun p => P p ∧ Q p) =
      mass G n a (fun p => P p ∧ ¬ Q p) := by
  classical
  simp only [mass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : P p <;> by_cases hq : Q p <;> simp [hp, hq]

theorem endpoint (n : ℕ) (a b : V) :
    mass G n a (fun p => pos n a p n = b) = walkWeight G n a b := by
  classical
  induction n generalizing a with
  | zero => by_cases hab : a = b <;> simp [mass, pos, wt, hab]
  | succ n ih =>
    simp only [mass]
    rw [sum_cons, walkWeight_succ]
    apply sum_congr rfl
    intro x _
    simp only [pos, wt, Fin.cons_zero, Fin.tail_cons, ← mul_ite_zero, ← mul_sum]
    congr 1
    calc
      _ = mass G n x (fun p => pos n x p n = b) := by
        unfold mass
        apply sum_congr rfl
        intro p _
        by_cases hp : pos n x p n = b <;> simp [hp]
      _ = _ := ih x

/-- 指定一个中间位置和终点的精确质量。 -/
theorem one_position (n i : ℕ) (hi : i ≤ n) (a v b : V) :
    mass G n a (fun p => pos n a p i = v ∧ pos n a p n = b) =
      walkWeight G i a v * walkWeight G (n-i) v b := by
  classical
  induction i generalizing n a with
  | zero =>
    by_cases hav : a = v
    · subst v
      simpa using endpoint G n a b
    · simp [mass, hav]
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [mass]
    rw [sum_cons]
    simp only [pos, wt, Fin.cons_zero, Fin.tail_cons, ← mul_ite_zero, ← mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, walkWeight_succ, sum_mul, mul_assoc]
    apply sum_congr rfl
    intro x _
    congr 1
    calc
      _ = mass G n x (fun p => pos n x p i = v ∧ pos n x p n = b) := by
        unfold mass
        apply sum_congr rfl
        intro p _
        by_cases hp : pos n x p i = v ∧ pos n x p n = b <;> simp [hp]
      _ = _ := ih n (by omega) x

/-- 两个指定位置（允许位置相等）和终点的精确质量。 -/
theorem two_positions (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) (a x y b : V) :
    mass G n a (fun p => pos n a p i = x ∧ pos n a p j = y ∧ pos n a p n = b) =
      walkWeight G i a x * walkWeight G (j-i) x y * walkWeight G (n-j) y b := by
  classical
  induction i generalizing n j a with
  | zero =>
    by_cases hax : a = x
    · subst x
      simpa using one_position G n j hjn a y b
    · simp [mass, hax]
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [mass]
    rw [sum_cons]
    simp only [pos, wt, Fin.cons_zero, Fin.tail_cons, ← mul_ite_zero, ← mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, walkWeight_succ, sum_mul, mul_assoc]
    apply sum_congr rfl
    intro u _
    congr 1
    calc
      _ = mass G n u (fun p =>
          pos n u p i = x ∧ pos n u p j = y ∧ pos n u p n = b) := by
        unfold mass
        apply sum_congr rfl
        intro p _
        by_cases hp : pos n u p i = x ∧ pos n u p j = y ∧ pos n u p n = b <;>
          simp [hp]
      _ = _ := by simpa only [mul_assoc] using ih n j (by omega) (by omega) u

/-- 将相等位置的公共顶点求和。 -/
theorem collision (n i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) (a b : V) :
    mass G n a (fun p => pos n a p i = pos n a p j ∧ pos n a p n = b) =
      ∑ v, walkWeight G i a v * walkWeight G (j-i) v v * walkWeight G (n-j) v b := by
  classical
  rw [show (∑ v, walkWeight G i a v * walkWeight G (j-i) v v * walkWeight G (n-j) v b) =
    ∑ v, mass G n a (fun p => pos n a p i = v ∧ pos n a p j = v ∧ pos n a p n = b) from
      sum_congr rfl (fun v _ => (two_positions G n i j hij hjn a v v b).symm)]
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (pos n a p i)]
  · by_cases he : pos n a p i = pos n a p j <;>
      by_cases hb : pos n a p n = b <;> simp_all [eq_comm]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- 具有正时长的转移由最大一步转移控制。 -/
theorem small_transition {D : ℝ} (hD : 0 < D)
    (hd : ∀ a, D ≤ (G.degree a : ℝ))
    (n : ℕ) (hn : 0 < n) (a b : V) : walkWeight G n a b ≤ 1 / D := by
  have hp : ∀ a, 0 < G.degree a := fun a => by
    exact_mod_cast (lt_of_lt_of_le hD (hd a))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [walkWeight_succ_right]
  calc
    ∑ x, walkWeight G k a x * step G x b ≤ ∑ x, walkWeight G k a x * (1/D) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (wn G k a x)
      unfold step
      split
      · simpa only [one_div] using inv_anti₀ hD (hd x)
      · positivity
    _ = 1/D := by rw [← sum_mul, rows G hp, one_mul]

variable {m L : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
variable {c : H.Coloring (Fin 2)} (h : Twin.Host H c L)

include h in
theorem Lpos : 0 < L := by have := h.large; omega

include h in
theorem mpos : 0 < m := lt_of_lt_of_le (pow_pos (Lpos h) 500) h.size

include h in
theorem degpos (v : Fin m) : 0 < H.degree v :=
  lt_of_lt_of_le (pow_pos (Lpos h) 500) (h.deg v)

include h in
theorem reverse_le (n : ℕ) (a b : Fin m) :
    walkWeight H n a b ≤ 100 * walkWeight H n b a := by
  have hb := walkWeight_balance H (degpos h) n a b
  have hr : (H.degree b : ℝ) ≤ 100 * (H.degree a : ℝ) := by exact_mod_cast h.reg b a
  have hd : 0 < (H.degree a : ℝ) := by exact_mod_cast degpos h a
  have hw := mul_le_mul_of_nonneg_right hr (wn H n b a)
  apply le_of_mul_le_mul_left (a := (H.degree a : ℝ)) ?_ hd
  calc
    (H.degree a : ℝ) * walkWeight H n a b =
        (H.degree b : ℝ) * walkWeight H n b a := hb
    _ ≤ (100 * (H.degree a : ℝ)) * walkWeight H n b a := hw
    _ = (H.degree a : ℝ) * (100 * walkWeight H n b a) := by ring

include h in
theorem transition_le (n : ℕ) (hn : 0 < n) (a b : Fin m) :
    walkWeight H n a b ≤ 1 / (L:ℝ)^500 := by
  apply small_transition H (pow_pos (by exact_mod_cast Lpos h) 500)
    (fun a => by exact_mod_cast h.deg a) n hn

include h in
/-- 碰撞间隔和删去该间隔后的长度都为正，故其中至少一段已混合。 -/
theorem collision_le {t i j : ℕ} (ht : 4*L ≤ t) (hij : i < j)
    (hjt : j ≤ t) (hne : ¬ (i = 0 ∧ j = t)) (a b : Fin m) :
    mass H t a (fun p => pos t a p i = pos t a p j ∧ pos t a p t = b) ≤
      (400 / (m:ℝ)) / (L:ℝ)^500 := by
  rw [collision H t i j hij.le hjt]
  have hd : 0 < j-i := by omega
  have he : 0 < t-(j-i) := by omega
  have heq : i+(t-j) = t-(j-i) := by omega
  have bound {A : ℝ} (hA : 0 ≤ A) (ha : ∀ v, walkWeight H (j-i) v v ≤ A) :
      (∑ v, walkWeight H i a v * walkWeight H (j-i) v v * walkWeight H (t-j) v b) ≤
        A * walkWeight H (t-(j-i)) a b := by
    rw [← heq, walkWeight_add, mul_sum]
    apply sum_le_sum
    intro v _
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha v) (wn H i a v)) (wn H (t-j) v b)
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hh
  have hm : 0 < (m:ℝ) := by exact_mod_cast mpos h
  have hD : 0 < (L:ℝ)^500 := pow_pos (by exact_mod_cast Lpos h) _
  by_cases hlong : L ≤ j-i
  · calc
      _ ≤ (400/(m:ℝ)) * walkWeight H (t-(j-i)) a b :=
        bound (by positivity) (fun v => (h.mix _ hlong v v).1)
      _ ≤ (400/(m:ℝ)) * (1/(L:ℝ)^500) :=
        mul_le_mul_of_nonneg_left (transition_le h _ he a b) (by positivity)
      _ = _ := by ring
  · have helong : L ≤ t-(j-i) := by omega
    calc
      _ ≤ (1/(L:ℝ)^500) * walkWeight H (t-(j-i)) a b :=
        bound (by positivity) (fun v => transition_le h _ hd v v)
      _ ≤ (1/(L:ℝ)^500) * (400/(m:ℝ)) :=
        mul_le_mul_of_nonneg_left (h.mix _ helong a b).1 (by positivity)
      _ = _ := by ring

include h in
/-- 中间顶点的桥质量：对长的一侧使用混合，对另一侧使用可逆性。 -/
theorem visit_le {t i : ℕ} (ht : 4*L ≤ t) (hi : i ≤ t) (a b v : Fin m) :
    walkWeight H i a v * walkWeight H (t-i) v b ≤
      (40000/(m:ℝ)) * (walkWeight H i a v + walkWeight H (t-i) b v) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast mpos h
  have ha := wn H i a v
  have hb := wn H (t-i) b v
  have hr := reverse_le h (t-i) v b
  by_cases hl : L ≤ i
  · have hmixed := (h.mix i hl a v).1
    have hu := mul_le_mul hmixed hr (wn H (t-i) v b) (by positivity : 0 ≤ 400/(m:ℝ))
    have hc : (400/(m:ℝ)) * (100 * walkWeight H (t-i) b v) =
        (40000/(m:ℝ)) * walkWeight H (t-i) b v := by ring
    rw [hc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hl' : L ≤ t-i := by omega
    have hmixed := (h.mix (t-i) hl' v b).1
    calc
      _ ≤ walkWeight H i a v * (400/(m:ℝ)) := mul_le_mul_of_nonneg_left hmixed ha
      _ ≤ (40000/(m:ℝ)) * (walkWeight H i a v + walkWeight H (t-i) b v) := by
        have hc : 400/(m:ℝ) ≤ 40000/(m:ℝ) := by gcongr <;> norm_num
        calc
          _ ≤ walkWeight H i a v * (40000/(m:ℝ)) := mul_le_mul_of_nonneg_left hc ha
          _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Twin.BridgeProof

namespace Twin.BridgeProof
open SimpleGraph Finset Erdos642RandomWalkKernel
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def cost (n : ℕ) (a : V) (p : Fin n → V) (z : V → ℝ) : ℝ :=
  ∑ i ∈ range n, if 0 < i then z (pos n a p i) else 0

theorem cost_nonneg (n : ℕ) (a : V) (p : Fin n → V) (z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v) : 0 ≤ cost n a p z := by
  exact sum_nonneg fun i _ => by split <;> simp_all

/-- 有限状态按某一位置的值分组求和。 -/
theorem payoff_partition (n : ℕ) (a : V) (P : (Fin n → V) → Prop) [DecidablePred P]
    (f : (Fin n → V) → V) (z : V → ℝ) :
    (∑ p, (if P p then wt G n a p else 0) * z (f p)) =
      ∑ v, mass G n a (fun p => f p = v ∧ P p) * z v := by
  classical
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (f p)]
  · by_cases hp : P p <;> simp [hp]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

theorem cost_formula (n : ℕ) (a b : V) (z : V → ℝ) :
    (∑ p, (if pos n a p n = b then wt G n a p else 0) * cost n a p z) =
      ∑ v, (∑ i ∈ range n, if 0 < i then
        walkWeight G i a v * walkWeight G (n-i) v b else 0) * z v := by
  classical
  simp only [cost, mul_sum, mul_ite, mul_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, sum_comm (f := fun v i =>
    if 0 < i then walkWeight G i a v * walkWeight G (n-i) v b * z v else 0)]
  apply sum_congr rfl
  intro i hi
  by_cases hi0 : 0 < i
  · simp only [if_pos hi0]
    simp only [← ite_zero_mul]
    rw [payoff_partition G n a (fun p => pos n a p n = b) (fun p => pos n a p i) z]
    simp only [one_position G n i (Nat.le_of_lt (mem_range.mp hi))]
  · simp [hi0]

theorem interior_shift (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range n, if 0 < i then f i else 0) ≤ ∑ i ∈ range n, f (i+1) := by
  calc
    _ ≤ ∑ i ∈ range (n+1), if 0 < i then f i else 0 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => by split <;> simp_all)
    _ = _ := by rw [sum_range_succ']; simp

theorem interior_reflect (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ range n, if 0 < i then f (n-i) else 0) ≤ ∑ i ∈ range n, f (i+1) := by
  calc
    _ ≤ ∑ i ∈ range n, f (n-i) := by
      apply sum_le_sum
      intro i _
      split <;> simp_all
    _ = ∑ i ∈ range n, f ((n-1-i)+1) := by
      apply sum_congr rfl
      intro i hi
      congr 1
      have := mem_range.mp hi
      omega
    _ = _ := sum_range_reflect (fun i => f (i+1)) n

theorem sum_mid_indices (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin (n+1), if 0 < i.val ∧ i.val < n then f i.val else 0) =
      ∑ i ∈ range n, if 0 < i then f i else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_filter.mpr ⟨mem_range.mpr hi.2, hi.1⟩
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro j hj
    have hj' := mem_filter.mp hj
    have hjn := mem_range.mp hj'.1
    refine ⟨⟨j, by omega⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hj'.2, hjn⟩
  · intros; rfl

theorem pathMid_cost (n : ℕ) (a : V) (p : Fin n → V) (z : V → ℝ)
    (hz : ∀ v, 0 ≤ z v) :
    (∑ v ∈ ((univ.filter fun i : Fin (n+1) => 0 < i.val ∧ i.val < n).image
      (Fin.cons a p)), z v) ≤ cost n a p z := by
  classical
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i : Fin (n+1) => 0 < i.val ∧ i.val < n),
        z ((Fin.cons a p : Fin (n+1) → V) i) := sum_image_le_of_nonneg
          (s := univ.filter fun i : Fin (n+1) => 0 < i.val ∧ i.val < n)
          (g := Fin.cons a p) (f := z) (fun v _ => hz v)
    _ = ∑ i : Fin (n+1), if 0 < i.val ∧ i.val < n then z (pos n a p i.val) else 0 := by
      rw [sum_filter]
      simp only [pos_eq]
    _ = cost n a p z := sum_mid_indices n (fun i => z (pos n a p i))

/-- 正总质量及加权平均上界给出一条正质量、代价不超过平均界的轨迹。 -/
theorem select_trace (n : ℕ) (a : V) (P : (Fin n → V) → Prop) [DecidablePred P]
    (f : (Fin n → V) → ℝ) (C : ℝ) (hpos : 0 < mass G n a P)
    (hbound : (∑ p, (if P p then wt G n a p else 0) * f p) ≤ mass G n a P * C) :
    ∃ p, P p ∧ 0 < wt G n a p ∧ f p ≤ C := by
  classical
  by_contra hno
  push_neg at hno
  let w : (Fin n → V) → ℝ := fun p => if P p then wt G n a p else 0
  have hw (p) : 0 ≤ w p := by dsimp [w]; split <;> simp_all [wt_nonneg]
  have hsum : (∑ p, w p) = mass G n a P := by
    unfold mass
    apply sum_congr rfl
    intro p _
    by_cases hp : P p <;> simp [w, hp]
  have hpos' : 0 < ∑ p, w p := by rw [hsum]; exact hpos
  obtain ⟨p₀, hp₀, hw₀⟩ := (sum_pos_iff_of_nonneg (fun p _ => hw p)).mp hpos'
  have hcost (p) (hp : 0 < w p) : C < f p := by
    by_cases hP : P p
    · exact hno p hP (by simpa [w, hP] using hp)
    · simp [w, hP] at hp
  have hlt : (∑ p, w p * C) < ∑ p, w p * f p := by
    apply sum_lt_sum
    · intro p _
      by_cases hp : w p = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_left (hcost p (lt_of_le_of_ne (hw p) (Ne.symm hp))).le (hw p)
    · exact ⟨p₀, hp₀, mul_lt_mul_of_pos_left (hcost p₀ hw₀) hw₀⟩
  rw [← sum_mul, hsum] at hlt
  exact (not_lt_of_ge hbound) hlt

variable {m L : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
variable {c : H.Coloring (Fin 2)} (h : Twin.Host H c L)

noncomputable def budget (t : ℕ) (a b : Fin m) (z : Fin m → ℝ) : ℝ :=
  ∑ v, (∑ i ∈ range t,
    (walkWeight H (i+1) a v + walkWeight H (i+1) b v)) * z v

theorem budget_nonneg (t : ℕ) (a b : Fin m) (z : Fin m → ℝ) (hz : ∀ v, 0 ≤ z v) :
    0 ≤ budget (H := H) t a b z := by
  exact sum_nonneg fun v _ => mul_nonneg
    (sum_nonneg fun i _ => add_nonneg (wn H _ _ _) (wn H _ _ _)) (hz v)

include h in
theorem cost_le {t : ℕ} (ht : 4*L ≤ t) (a b : Fin m) (z : Fin m → ℝ)
    (hz : ∀ v, 0 ≤ z v) :
    (∑ p, (if pos t a p t = b then wt H t a p else 0) * cost t a p z) ≤
      (40000/(m:ℝ)) * budget (H := H) t a b z := by
  classical
  rw [cost_formula, budget, mul_sum]
  apply sum_le_sum
  intro v _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hz v)
  calc
    _ ≤ ∑ i ∈ range t, if 0 < i then
        (40000/(m:ℝ)) * (walkWeight H i a v + walkWeight H (t-i) b v) else 0 := by
      apply sum_le_sum
      intro i hi
      split
      · exact visit_le h ht (Nat.le_of_lt (mem_range.mp hi)) a b v
      · rfl
    _ = (40000/(m:ℝ)) * ((∑ i ∈ range t, if 0 < i then walkWeight H i a v else 0) +
        ∑ i ∈ range t, if 0 < i then walkWeight H (t-i) b v else 0) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : 0 < i <;> simp [hi, mul_add]
    _ ≤ (40000/(m:ℝ)) * (∑ i ∈ range t,
        (walkWeight H (i+1) a v + walkWeight H (i+1) b v)) := by
      rw [sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (interior_shift t _ (fun i => wn H i a v))
        (interior_reflect t _ (fun i => wn H i b v))

def bad (t : ℕ) (a : Fin m) (p : Fin t → Fin m) : Prop :=
  ∃ q : Fin (t+1) × Fin (t+1), q.1.val < q.2.val ∧
    ¬ (q.1.val = 0 ∧ q.2.val = t) ∧ pos t a p q.1.val = pos t a p q.2.val

include h in
/-- 大常数只在此处使用；两重位置并集远小于端点质量。 -/
theorem numerical {t : ℕ} (ht : t ≤ 5*L) :
    (((t:ℝ)+1)^2) * ((400/(m:ℝ))/(L:ℝ)^500) ≤ 1/(200*(m:ℝ)) := by
  have hL : (10^12:ℝ) ≤ (L:ℝ) := by exact_mod_cast h.large
  have hL1 : 1 ≤ (L:ℝ) := by linarith
  have ht' : (t:ℝ) ≤ 5*(L:ℝ) := by exact_mod_cast ht
  have ht6 : (t:ℝ)+1 ≤ 6*(L:ℝ) := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)+1) ht6 2
  have hpow : (L:ℝ)^4 ≤ (L:ℝ)^500 := pow_le_pow_right₀ hL1 (by norm_num)
  have hsq' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^12) hL 2
  have hsq : (2880000:ℝ) ≤ (L:ℝ)^2 := by nlinarith only [hsq']
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (L:ℝ))
  have hnum : 80000*((t:ℝ)+1)^2 ≤ (L:ℝ)^500 := by
    nlinarith only [hs, hmul, hpow]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (mpos h).ne'
  have hD : (L:ℝ)^500 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Lpos h).ne')
  calc
    _ = (80000*((t:ℝ)+1)^2)/(200*(m:ℝ)*(L:ℝ)^500) := by field_simp [hm, hD]; ring
    _ ≤ (L:ℝ)^500/(200*(m:ℝ)*(L:ℝ)^500) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp [hm, hD]

include h in
theorem bad_mass {t : ℕ} (ht : 4*L ≤ t) (ht' : t ≤ 5*L) (a b : Fin m) :
    mass H t a (fun p => pos t a p t = b ∧ bad t a p) ≤ 1/(200*(m:ℝ)) := by
  classical
  let Q (q : Fin (t+1) × Fin (t+1)) (p : Fin t → Fin m) : Prop :=
    q.1.val < q.2.val ∧ ¬ (q.1.val = 0 ∧ q.2.val = t) ∧
      pos t a p q.1.val = pos t a p q.2.val ∧ pos t a p t = b
  have heq : mass H t a (fun p => pos t a p t = b ∧ bad t a p) =
      mass H t a (fun p => ∃ q, Q q p) := by
    apply mass_congr
    intro p
    simp only [bad, Q]
    constructor
    · rintro ⟨hb, q, hi, hn, he⟩
      exact ⟨q, hi, hn, he, hb⟩
    · rintro ⟨q, hi, hn, he, hb⟩
      exact ⟨hb, q, hi, hn, he⟩
  rw [heq]
  calc
    _ ≤ ∑ q, mass H t a (Q q) := mass_union H t a Q
    _ ≤ ∑ _q : Fin (t+1) × Fin (t+1), (400/(m:ℝ))/(L:ℝ)^500 := by
      apply sum_le_sum
      intro q _
      by_cases hi : q.1.val < q.2.val
      · by_cases hn : ¬ (q.1.val = 0 ∧ q.2.val = t)
        · have hq : mass H t a (Q q) = mass H t a (fun p =>
              pos t a p q.1.val = pos t a p q.2.val ∧ pos t a p t = b) := by
            apply mass_congr
            intro p
            exact ⟨fun e => e.2.2, fun e => ⟨hi, hn, e⟩⟩
          rw [hq]
          exact collision_le h ht hi (by have := q.2.isLt; omega) hn a b
        · have he : mass H t a (Q q) = 0 := by
            apply sum_eq_zero
            intro p _
            exact if_neg (fun hh => hn hh.2.1)
          rw [he]
          positivity
      · have he : mass H t a (Q q) = 0 := by
          apply sum_eq_zero
          intro p _
          exact if_neg (fun hh => hi hh.1)
        rw [he]
        positivity
    _ = (((t:ℝ)+1)^2) * ((400/(m:ℝ))/(L:ℝ)^500) := by
      simp [pow_two, Nat.cast_add, Nat.cast_mul, mul_assoc]
    _ ≤ _ := numerical h ht'

include h in
theorem good_mass {t : ℕ} (ht : 4*L ≤ t) (ht' : t ≤ 5*L) (a b : Fin m)
    (hpar : ((c a).val + (c b).val + t) ≡ 0 [MOD 2]) :
    1/(200*(m:ℝ)) ≤ mass H t a (fun p => pos t a p t = b ∧ ¬ bad t a p) := by
  have hmix := (h.mix t (by omega) a b).2 hpar
  have hbad := bad_mass h ht ht' a b
  rw [← mass_sub, endpoint]
  have hid : (1:ℝ)/(100*(m:ℝ)) = 2*(1/(200*(m:ℝ))) := by ring
  linarith

end Twin.BridgeProof

namespace Twin
open SimpleGraph Finset Erdos642RandomWalkKernel
open scoped BigOperators

/-- 单连接的无碰撞桥及顶点代价上界。 -/
theorem bridge {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) : BridgeOK G c L := by
  classical
  intro t ht ht' a b hpar z hz
  let P : (Fin t → Fin m) → Prop := fun p =>
    BridgeProof.pos t a p t = b ∧ ¬ BridgeProof.bad t a p
  let M := BridgeProof.mass G t a P
  let B := BridgeProof.budget (H := G) t a b z
  have hm : 0 < (m:ℝ) := by exact_mod_cast BridgeProof.mpos h
  have hM : 1/(200*(m:ℝ)) ≤ M := BridgeProof.good_mass h ht ht' a b hpar
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hB : 0 ≤ B := BridgeProof.budget_nonneg t a b z hz
  have hlarge : (10^12:ℝ) ≤ (L:ℝ) := by exact_mod_cast h.large
  have hcoeff : 40000/(m:ℝ) ≤ M*(L:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ (L:ℝ))
    have hn : (40000:ℝ)/(m:ℝ) ≤ (1/(200*(m:ℝ)))*(L:ℝ) := by
      apply (div_le_iff₀ hm).mpr
      have he : (1/(200*(m:ℝ)))*(L:ℝ)*(m:ℝ) = (L:ℝ)/200 := by field_simp [hm.ne']
      rw [he]
      linarith
    exact hn.trans hh
  have hcost : (∑ p, (if P p then BridgeProof.wt G t a p else 0) *
      BridgeProof.cost t a p z) ≤ M*((L:ℝ)*B) := by
    calc
      _ ≤ ∑ p, (if BridgeProof.pos t a p t = b then BridgeProof.wt G t a p else 0) *
          BridgeProof.cost t a p z := by
        apply sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_right _ (BridgeProof.cost_nonneg t a p z hz)
        by_cases hp : P p
        · simp [hp, hp.1]
        · simp only [if_neg hp]
          split <;> simp_all [BridgeProof.wt_nonneg]
      _ ≤ (40000/(m:ℝ))*B := BridgeProof.cost_le h ht a b z hz
      _ ≤ (M*(L:ℝ))*B := mul_le_mul_of_nonneg_right hcoeff hB
      _ = _ := by ring
  obtain ⟨p, hp, hw, hc⟩ := BridgeProof.select_trace G t a P
    (fun p => BridgeProof.cost t a p z) ((L:ℝ)*B) hMp hcost
  refine ⟨Fin.cons a p, ?_, ?_⟩
  · refine ⟨by simp, ?_, BridgeProof.wt_pos G t a p hw, ?_⟩
    · simpa only [← BridgeProof.pos_eq, Fin.val_last] using hp.1
    · intro i j hij he
      by_contra hn
      apply hp.2
      refine ⟨(i,j), hij, hn, ?_⟩
      simpa only [BridgeProof.pos_eq] using he
  · calc
      _ ≤ BridgeProof.cost t a p z := BridgeProof.pathMid_cost t a p z hz
      _ ≤ (L:ℝ)*B := hc
      _ = ∑ v, charge G L t a b v * z v := by
        dsimp only [B, BridgeProof.budget, charge]
        rw [mul_sum]
        apply sum_congr rfl
        intro v _
        exact (mul_assoc _ _ _).symm
end Twin

namespace Twin
open SimpleGraph Finset Erdos642RandomWalkKernel
open scoped BigOperators

namespace LightAux

lemma weight_nonneg {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (n : ℕ) (u v : Fin m) : 0 ≤ walkWeight G n u v := by
  induction n generalizing u with
  | zero => simp only [walkWeight_zero]; split <;> norm_num
  | succ n ih =>
    rw [walkWeight_succ]
    exact sum_nonneg fun x _ => mul_nonneg (step_nonneg G u x) (ih x)

lemma weight_mass {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hp : ∀ u, 0 < G.degree u) (n : ℕ) (u : Fin m) :
    ∑ v, walkWeight G n u v = 1 := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    simp_rw [walkWeight_succ]
    rw [sum_comm]
    simp_rw [← mul_sum, ih, mul_one]
    exact sum_step G hp u

lemma scale {x k : ℝ} (hx : 2000 ≤ x) (hk : k ≤ 2000)
    {p q : ℕ} (hpq : p + 1 ≤ q) : k * x^p ≤ x^q := by
  have hx0 : 0 ≤ x := by linarith
  calc
    k * x^p ≤ x * x^p := mul_le_mul_of_nonneg_right (hk.trans hx) (pow_nonneg hx0 _)
    _ = x^(p+1) := by rw [pow_succ]; ring
    _ ≤ x^q := pow_le_pow_right₀ (by linarith) hpq

variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
  {c : G.Coloring (Fin 2)} (h : Host G c L)

include h

lemma large_real : (2000 : ℝ) ≤ L := by
  have hn : 2000 ≤ L := by have := h.large; omega
  exact_mod_cast hn

lemma real_pos : 0 < (L : ℝ) := by have := large_real h; linarith

lemma degree_pos (v : Fin m) : 0 < G.degree v := by
  have hl : 0 < L := by have := h.large; omega
  exact lt_of_lt_of_le (pow_pos hl _) (h.deg v)

lemma degree_real_pos (v : Fin m) : 0 < (G.degree v : ℝ) := by
  exact_mod_cast degree_pos h v

lemma degree_lower (v : Fin m) : (L : ℝ)^500 ≤ (G.degree v : ℝ) := by
  exact_mod_cast h.deg v

lemma step_bound (u v : Fin m) : step G u v ≤ 1 / (L : ℝ)^500 := by
  unfold step
  split
  · simpa only [one_div] using
      one_div_le_one_div_of_le (pow_pos (real_pos h) _) (degree_lower h u)
  · positivity

lemma weight_bound (n : ℕ) (u v : Fin m) :
    walkWeight G (n+1) u v ≤ 1 / (L : ℝ)^500 := by
  rw [walkWeight_succ_right]
  calc
    ∑ x, walkWeight G n u x * step G x v ≤
        ∑ x, walkWeight G n u x * (1 / (L : ℝ)^500) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step_bound h x v)
        (weight_nonneg G n u x)
    _ = 1 / (L : ℝ)^500 := by rw [← sum_mul, weight_mass G (degree_pos h), one_mul]

lemma sparse_step {r : ℕ} (hr : r ≤ 90) {Z : Finset (Fin m)}
    (hz : Sparse G c L r Z) (v : Fin m) :
    ∑ z ∈ Z, step G v z ≤ 2 / (L : ℝ)^r := by
  classical
  let opp : Fin 2 := ⟨1 - (c v).val, by have := (c v).isLt; omega⟩
  have hn : G.neighborFinset v ⊆ side c opp := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hne : c v ≠ c w := c.map_adj hadj
    have hv := (c v).isLt
    have hw' := (c w).isLt
    have he : c w = opp := by
      apply Fin.ext
      change (c w).val = 1 - (c v).val
      have hval : (c v).val ≠ (c w).val := fun he => hne (Fin.ext he)
      omega
    simp [side, he]
  have heq : test G L {v} false ∩ side c opp = G.neighborFinset v := by
    change cloud G {v} ∩ side c opp = G.neighborFinset v
    simp only [cloud, singleton_biUnion]
    exact inter_eq_left.mpr hn
  have hs := hz.2 opp {v} false
  dsimp only at hs
  rw [heq, G.card_neighborFinset_eq_degree] at hs
  simp only [card_singleton, Nat.cast_one, one_add_one_eq_two] at hs
  have hl := real_pos h
  have hp : 0 < (L : ℝ)^r := pow_pos hl _
  have hd := degree_real_pos h v
  have herr : 2 * (L : ℝ)^(120-r) ≤ (G.degree v : ℝ) / (L : ℝ)^r := by
    apply (le_div_iff₀ hp).mpr
    calc
      2 * (L : ℝ)^(120-r) * (L : ℝ)^r = 2 * (L : ℝ)^120 := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ 120)]
      _ ≤ (L : ℝ)^500 := scale (large_real h) (by norm_num) (by omega)
      _ ≤ (G.degree v : ℝ) := degree_lower h v
  have hc : ((Z ∩ G.neighborFinset v).card : ℝ) ≤
      2 * ((G.degree v : ℝ) / (L : ℝ)^r) := by linarith
  have hf : Z.filter (G.Adj v) = Z ∩ G.neighborFinset v := by
    ext z
    simp
  calc
    ∑ z ∈ Z, step G v z = ((Z ∩ G.neighborFinset v).card : ℝ) / G.degree v := by
      simp only [step, ← sum_filter, hf, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (2 * ((G.degree v : ℝ) / (L : ℝ)^r)) / G.degree v :=
      div_le_div_of_nonneg_right hc hd.le
    _ = 2 / (L : ℝ)^r := by field_simp [ne_of_gt hd, ne_of_gt hp] <;> ring

lemma sparse_walk {r : ℕ} (hr : r ≤ 90) {Z : Finset (Fin m)}
    (hz : Sparse G c L r Z) (n : ℕ) (u : Fin m) :
    ∑ z ∈ Z, walkWeight G (n+1) u z ≤ 2 / (L : ℝ)^r := by
  simp_rw [walkWeight_succ_right]
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    ∑ x, walkWeight G n u x * (∑ z ∈ Z, step G x z) ≤
        ∑ x, walkWeight G n u x * (2 / (L : ℝ)^r) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sparse_step h hr hz x)
        (weight_nonneg G n u x)
    _ = 2 / (L : ℝ)^r := by rw [← sum_mul, weight_mass G (degree_pos h), one_mul]

lemma reverse_bound (n : ℕ) (u v : Fin m) :
    walkWeight G n u v ≤ 100 * walkWeight G n v u := by
  have hb := walkWeight_balance G (degree_pos h) n u v
  have hd := degree_real_pos h u
  have hr : (G.degree v : ℝ) ≤ 100 * (G.degree u : ℝ) := by
    exact_mod_cast h.reg v u
  have hw := weight_nonneg G n v u
  have hm := mul_le_mul_of_nonneg_right hr hw
  nlinarith

lemma injective_walk {I : Type} [Fintype I] {a : I → Fin m}
    (ha : Function.Injective a) {Z : Finset (Fin m)} (hza : ∀ i, a i ∈ Z)
    {r : ℕ} (hr : r ≤ 90) (hz : Sparse G c L r Z) (n : ℕ) (v : Fin m) :
    ∑ i, walkWeight G (n+1) (a i) v ≤ 200 / (L : ℝ)^r := by
  classical
  have hs : (univ.image a) ⊆ Z := by
    intro z hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz'
    exact hza i
  have hi : ∑ i, walkWeight G (n+1) v (a i) ≤ ∑ z ∈ Z, walkWeight G (n+1) v z := by
    rw [← sum_image ha.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => weight_nonneg G _ _ z)
  calc
    ∑ i, walkWeight G (n+1) (a i) v ≤ ∑ i, 100 * walkWeight G (n+1) v (a i) :=
      sum_le_sum fun i _ => reverse_bound h _ _ _
    _ = 100 * ∑ i, walkWeight G (n+1) v (a i) := by rw [mul_sum]
    _ ≤ 100 * (2 / (L : ℝ)^r) := by
      exact mul_le_mul_of_nonneg_left (hi.trans (sparse_walk h hr hz n v)) (by norm_num)
    _ = 200 / (L : ℝ)^r := by ring

omit h in
lemma charge_nonneg (t : ℕ) (a b v : Fin m) : 0 ≤ charge G L t a b v := by
  unfold charge
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun n _ =>
    add_nonneg (weight_nonneg G _ _ _) (weight_nonneg G _ _ _))

lemma charge_bound {t : ℕ} (ht : t ≤ 5*L) (a b v : Fin m) :
    charge G L t a b v ≤ 10 * (L : ℝ)^2 / (L : ℝ)^500 := by
  have hl := real_pos h
  have ht' : (t : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast ht
  calc
    charge G L t a b v ≤ (L : ℝ) * ∑ _n ∈ range t, (2 / (L : ℝ)^500) := by
      unfold charge
      apply mul_le_mul_of_nonneg_left _ hl.le
      apply sum_le_sum
      intro n _
      have ha := weight_bound h n a v
      have hb := weight_bound h n b v
      exact (add_le_add ha hb).trans_eq (by rw [← add_div]; norm_num)
    _ = (L : ℝ) * t * (2 / (L : ℝ)^500) := by simp [mul_assoc]
    _ ≤ (L : ℝ) * (5 * (L : ℝ)) * (2 / (L : ℝ)^500) := by
      gcongr
    _ = 10 * (L : ℝ)^2 / (L : ℝ)^500 := by ring

lemma charge_row {t : ℕ} (ht : t ≤ 5*L) (a b : Fin m) :
    ∑ v, charge G L t a b v ≤ (L : ℝ)^4 := by
  have ht' : (t : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast ht
  have hl := real_pos h
  calc
    ∑ v, charge G L t a b v = (L : ℝ) * (2 * t) := by
      simp only [charge, ← mul_sum]
      rw [sum_comm]
      simp_rw [sum_add_distrib, weight_mass G (degree_pos h)]
      rw [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ 10 * (L : ℝ)^2 := by nlinarith
    _ ≤ (L : ℝ)^4 := scale (large_real h) (by norm_num) (by omega)

lemma charge_avoid {t r : ℕ} (ht : t ≤ 5*L) (hr : 60 ≤ r) (hr' : r ≤ 90)
    {Z : Finset (Fin m)} (hz : Sparse G c L r Z) (a b : Fin m) :
    ∑ v ∈ Z, charge G L t a b v ≤ 1/8 := by
  have hl := real_pos h
  have hp : 0 < (L : ℝ)^r := pow_pos hl _
  have ht' : (t : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast ht
  have hsum : ∑ v ∈ Z, charge G L t a b v ≤ 20 * (L : ℝ)^2 / (L : ℝ)^r := by
    calc
      ∑ v ∈ Z, charge G L t a b v =
          (L : ℝ) * ∑ n ∈ range t,
            ((∑ v ∈ Z, walkWeight G (n+1) a v) +
             (∑ v ∈ Z, walkWeight G (n+1) b v)) := by
        simp only [charge, ← mul_sum]
        rw [sum_comm]
        simp only [sum_add_distrib]
      _ ≤ (L : ℝ) * ∑ _n ∈ range t, (4 / (L : ℝ)^r) := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        apply sum_le_sum
        intro n _
        have ha := sparse_walk h hr' hz n a
        have hb := sparse_walk h hr' hz n b
        exact (add_le_add ha hb).trans_eq (by rw [← add_div]; norm_num)
      _ = (L : ℝ) * t * (4 / (L : ℝ)^r) := by simp [mul_assoc]
      _ ≤ (L : ℝ) * (5 * (L : ℝ)) * (4 / (L : ℝ)^r) := by gcongr
      _ = 20 * (L : ℝ)^2 / (L : ℝ)^r := by ring
  apply hsum.trans
  apply (div_le_iff₀ hp).mpr
  have hs : 160 * (L : ℝ)^2 ≤ (L : ℝ)^r :=
    scale (large_real h) (by norm_num) (by omega)
  linarith

lemma charge_col {I : Type} [Fintype I] {t r : ℕ}
    (ht : t ≤ 5*L) (hr : 60 ≤ r) (hr' : r ≤ 90)
    {Z : Finset (Fin m)} (hz : Sparse G c L r Z)
    {a b : I → Fin m} (ha : Function.Injective a) (hb : Function.Injective b)
    (hza : ∀ i, a i ∈ Z) (hzb : ∀ i, b i ∈ Z) (v : Fin m) :
    ∑ i, charge G L t (a i) (b i) v ≤ 1 / (L : ℝ)^(r-6) := by
  classical
  have hl := real_pos h
  have hp : 0 < (L : ℝ)^r := pow_pos hl _
  have hq : 0 < (L : ℝ)^(r-6) := pow_pos hl _
  have ht' : (t : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast ht
  have hsum : ∑ i, charge G L t (a i) (b i) v ≤ 2000 * (L : ℝ)^2 / (L : ℝ)^r := by
    calc
      ∑ i, charge G L t (a i) (b i) v =
          (L : ℝ) * ∑ n ∈ range t,
            ((∑ i, walkWeight G (n+1) (a i) v) +
             (∑ i, walkWeight G (n+1) (b i) v)) := by
        simp only [charge, ← mul_sum]
        rw [sum_comm]
        simp only [sum_add_distrib]
      _ ≤ (L : ℝ) * ∑ _n ∈ range t, (400 / (L : ℝ)^r) := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        apply sum_le_sum
        intro n _
        have ha' := injective_walk h ha hza hr' hz n v
        have hb' := injective_walk h hb hzb hr' hz n v
        exact (add_le_add ha' hb').trans_eq (by rw [← add_div]; norm_num)
      _ = (L : ℝ) * t * (400 / (L : ℝ)^r) := by simp [mul_assoc]
      _ ≤ (L : ℝ) * (5 * (L : ℝ)) * (400 / (L : ℝ)^r) := by gcongr
      _ = 2000 * (L : ℝ)^2 / (L : ℝ)^r := by ring
  apply hsum.trans
  apply (div_le_div_iff₀ hp hq).mpr
  have he : 2 + (r-6) + 1 ≤ r := by omega
  calc
    2000 * (L : ℝ)^2 * (L : ℝ)^(r-6) = 2000 * (L : ℝ)^(2+(r-6)) := by
      rw [mul_assoc, ← pow_add]
    _ ≤ (L : ℝ)^r := scale (large_real h) (by norm_num) he
    _ = 1 * (L : ℝ)^r := by ring

end LightAux

theorem light_charge {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) {I : Type} [Fintype I]
    {t r : ℕ} (ht : t ≤ 5*L) (hr : 60 ≤ r) (hr' : r ≤ 90)
    {Z : Finset (Fin m)} (hz : Sparse G c L r Z)
    {a b : I → Fin m} (ha : Function.Injective a) (hb : Function.Injective b)
    (hza : ∀ i, a i ∈ Z) (hzb : ∀ i, b i ∈ Z) :
    Light L r Z (fun i => charge G L t (a i) (b i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i v
    exact LightAux.charge_nonneg t (a i) (b i) v
  · intro i v
    have hl := LightAux.real_pos h
    have hp : 0 < (L : ℝ)^500 := pow_pos hl _
    calc
      (L : ℝ)^100 * charge G L t (a i) (b i) v ≤
          (L : ℝ)^100 * (10 * (L : ℝ)^2 / (L : ℝ)^500) :=
        mul_le_mul_of_nonneg_left (LightAux.charge_bound h ht _ _ _) (by positivity)
      _ = (10 * (L : ℝ)^102) / (L : ℝ)^500 := by ring
      _ ≤ 1 := by
        apply (div_le_iff₀ hp).mpr
        simpa only [one_mul] using
          (LightAux.scale (LightAux.large_real h) (by norm_num : (10 : ℝ) ≤ 2000)
            (by omega : 102 + 1 ≤ 500))
  · intro i
    exact LightAux.charge_row h ht _ _
  · intro v
    exact LightAux.charge_col h ht hr hr' hz ha hb hza hzb v
  · intro i
    exact LightAux.charge_avoid h ht hr hr' hz _ _

end Twin

/-! 连接各对端点时使用指数势，同时控制以后每条路径的禁用质量与各个测试集的占用量。 -/
namespace Twin.Select
open Finset
open scoped Classical
noncomputable section
variable {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]

private lemma avoid_cost (u : V → ℝ) (hu : ∀ v, 0 ≤ u v)
    (P : Finset V → Prop) (hp : ∀ z : V → ℝ, (∀ v, 0 ≤ z v) →
       ∃ R, P R ∧ ∑ v ∈ R, z v ≤ ∑ v, u v * z v)
    (B : Finset V) (hb : ∑ v ∈ B, u v ≤ 1/4)
    (z : V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∃ R, P R ∧ Disjoint R B ∧ ∑ v ∈ R, z v ≤ 2 * ∑ v, u v * z v := by
  let q := ∑ v, u v * z v
  have hq : 0 ≤ q := sum_nonneg (fun v _ => mul_nonneg (hu v) (hz v))
  have aux (M : ℝ) (hM : 2*q < M) :
      ∃ R, P R ∧ Disjoint R B ∧ ∑ v ∈ R, z v < M := by
    have hm : 0 < M := by linarith
    let f (v : V) := z v + if v ∈ B then M else 0
    have hf (v : V) : z v ≤ f v := le_add_of_nonneg_right (by split <;> linarith)
    obtain ⟨R,hr,hc⟩ := hp f (fun v => (hz v).trans (hf v))
    have hlt : ∑ v ∈ R, f v < M := by
      apply lt_of_le_of_lt hc
      simp only [f, mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter,
        filter_mem_eq_inter, univ_inter, ← sum_mul]
      change q + _ < _
      nlinarith
    refine ⟨R,hr,disjoint_left.mpr ?_, lt_of_le_of_lt (sum_le_sum fun v _ => hf v) hlt⟩
    intro v hv hvb
    have hh := single_le_sum (f := f) (fun x _ => (hz x).trans (hf x)) hv
    have : M ≤ f v := by simp [f, hvb, hz]
    exact hlt.not_ge (this.trans hh)
  let U := univ.filter fun R => P R ∧ Disjoint R B
  obtain ⟨T,ht,hb',_⟩ := aux (2*q+1) (by linarith)
  obtain ⟨R,hr,hmin⟩ := exists_min_image U (fun S => ∑ v ∈ S, z v)
    ⟨T, mem_filter.mpr ⟨mem_univ _,ht,hb'⟩⟩
  obtain ⟨_,hp',hd⟩ := mem_filter.mp hr
  refine ⟨R,hp',hd,?_⟩
  by_contra! h
  obtain ⟨S,hs,hd',hlt⟩ := aux _ h
  exact hlt.not_ge (hmin S (mem_filter.mpr ⟨mem_univ _,hs,hd'⟩))

private lemma increment {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : 0 ≤ b) (hb' : 8*b ≤ 1) :
    Real.exp (a - 8*b) ≤ 1 + 2*a - 4*b := by
  have h₁ : Real.exp a ≤ 1 + 2*a := by
    apply le_trans (Real.exp_bound_div_one_sub_of_interval ha (by linarith))
    rw [div_le_iff₀ (by linarith : 0 < 1-a)]
    nlinarith
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8*b))
    (show 0 ≤ 1 + 2*a - 4*b by linarith)
  nlinarith [mul_nonneg ha hb]

private def bill (u : I → V → ℝ) (g : J → V → ℝ) (j : J) (i : I) :=
  ∑ v, u i v * g j v

private def pot (u : I → V → ℝ) (g : J → V → ℝ) (d : ℝ) (k : J → ℝ)
    (A : Finset I) (T : Finset V) (j : J) :=
  Real.exp (((∑ v ∈ T, g j v) - 8 * ∑ i ∈ A, bill u g j i) / d - k j)

private theorem take_step (u : I → V → ℝ) (g : J → V → ℝ) (d : ℝ) (k : J → ℝ)
    (hu : ∀ i v, 0 ≤ u i v) (hg : ∀ j v, 0 ≤ g j v) (hd : 0 < d)
    (A : Finset I) (T B : Finset V) (i : I) (hi : i ∉ A) (ht : T ⊆ B)
    (hc : ∑ v ∈ B, u i v ≤ 1/4) (hs : ∀ j, 8 * bill u g j i ≤ d)
    (P : Finset V → Prop) (hp : ∀ z : V → ℝ, (∀ v, 0 ≤ z v) →
       ∃ R, P R ∧ ∑ v ∈ R, z v ≤ ∑ v, u i v * z v)
    (hr : ∀ R, P R → ∀ j, 2 * ∑ v ∈ R, g j v ≤ d) :
    ∃ R, P R ∧ Disjoint R B ∧
      ∑ j, pot u g d k (insert i A) (R ∪ T) j ≤ ∑ j, pot u g d k A T j := by
  let w := pot u g d k A T
  have hw (j : J) : 0 ≤ w j := (Real.exp_pos _).le
  let z (v : V) := ∑ j, w j * g j v
  obtain ⟨R, hR, hdis, hz⟩ := avoid_cost (u i) (hu i) P hp B hc z
    (fun v => sum_nonneg (fun j _ => mul_nonneg (hw j) (hg j v)))
  refine ⟨R,hR,hdis,?_⟩
  have hrt := Disjoint.mono_right ht hdis
  let a (j : J) := ∑ v ∈ R, g j v
  let b (j : J) := bill u g j i
  have hab : ∑ j, w j * a j ≤ 2 * ∑ j, w j * b j := by
    change (∑ v ∈ R, ∑ j, w j * g j v) ≤ 2 * ∑ v, u i v * ∑ j, w j * g j v at hz
    simp only [mul_sum] at hz
    rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset J))] at hz
    simpa only [a, b, bill, mul_sum, mul_left_comm (u i _) (w _)] using hz
  calc
    _ ≤ ∑ j, (w j + 2 * (w j * a j) / d - 4 * (w j * b j) / d) := by
      apply sum_le_sum
      intro j _
      have ha : 0 ≤ a j := sum_nonneg (fun v _ => hg j v)
      have hb : 0 ≤ b j := sum_nonneg (fun v _ => mul_nonneg (hu i v) (hg j v))
      have hit := increment (div_nonneg ha hd.le)
        ((div_le_iff₀ hd).mpr (by have h : 2 * a j ≤ d := hr R hR j; linarith))
        (div_nonneg hb hd.le) (by rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]; exact hs j)
      have he : pot u g d k (insert i A) (R ∪ T) j =
          w j * Real.exp (a j / d - 8 * (b j / d)) := by
        unfold w pot
        rw [sum_union hrt, sum_insert hi, ← Real.exp_add]
        congr 1
        dsimp only [a,b]
        ring
      rw [he]
      apply (mul_le_mul_of_nonneg_left hit (hw j)).trans_eq
      ring
    _ ≤ ∑ j, w j := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← mul_sum, ← mul_sum]
      have := div_le_div_of_nonneg_right (show 2 * ∑ j, w j * a j ≤
        4 * ∑ j, w j * b j by linarith only [hab]) hd.le
      linarith only [this]


private theorem choose_all (u : I → V → ℝ) (g : J → V → ℝ) (d : ℝ) (k : J → ℝ)
    (hu : ∀ i v, 0 ≤ u i v) (hg : ∀ j v, 0 ≤ g j v) (hd : 0 < d)
    (Z : Finset V) (hz : ∀ i, ∑ v ∈ Z, u i v ≤ 1/8)
    (hs : ∀ i j, 8 * bill u g j i ≤ d)
    (P : I → Finset V → Prop)
    (hp : ∀ i, ∀ z : V → ℝ, (∀ v, 0 ≤ z v) →
       ∃ R, P i R ∧ ∑ v ∈ R, z v ≤ ∑ v, u i v * z v)
    (hr : ∀ i R, P i R → ∀ j, 2 * ∑ v ∈ R, g j v ≤ d)
    (hk : ∑ j, Real.exp (-k j) ≤ 1)
    (hit : ∀ T : Finset V, (∀ j, ∑ v ∈ T, g j v ≤
      d * k j + 8 * ∑ i, bill u g j i) → ∀ i, ∑ v ∈ T, u i v ≤ 1/8) :
    ∃ f : I → Finset V, (∀ i, P i (f i)) ∧ (∀ i, Disjoint (f i) Z) ∧
      (∀ i i', i ≠ i' → Disjoint (f i) (f i')) ∧
      ∀ j, ∑ v ∈ univ.biUnion f, g j v ≤ d * k j + 8 * ∑ i, bill u g j i := by
  have control (A : Finset I) (T : Finset V)
      (hc : ∑ j, pot u g d k A T j ≤ 1) (j : J) :
      ∑ v ∈ T, g j v ≤ d * k j + 8 * ∑ i, bill u g j i := by
    have h₁ := (single_le_sum (f := pot u g d k A T)
      (fun x _ => (Real.exp_pos _).le) (mem_univ j)).trans hc
    unfold pot at h₁
    rw [Real.exp_le_one_iff, sub_nonpos, div_le_iff₀ hd] at h₁
    have h₂ : ∑ i ∈ A, bill u g j i ≤ ∑ i, bill u g j i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sum_nonneg fun v _ => mul_nonneg (hu i v) (hg j v)
    rw [mul_comm d]
    linarith only [h₁,h₂]
  have go (A : Finset I) :
      ∃ f : I → Finset V, (∀ i ∈ A, P i (f i)) ∧ (∀ i ∈ A, Disjoint (f i) Z) ∧
        (∀ i ∈ A, ∀ i' ∈ A, i ≠ i' → Disjoint (f i) (f i')) ∧
        ∑ j, pot u g d k A (A.biUnion f) j ≤ 1 := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅, by simp, by simp, by simp, ?_⟩
      simpa [pot] using hk
    | @insert i A hi ih =>
      obtain ⟨f,hf,hfZ,hff,hc⟩ := ih
      let T := A.biUnion f
      have hcost : ∑ v ∈ T ∪ Z, u i v ≤ 1/4 := by
        have hh : ∑ v ∈ T ∪ Z, u i v + ∑ v ∈ T ∩ Z, u i v = (∑ v ∈ T, u i v) + ∑ v ∈ Z, u i v := sum_union_inter
        have h₁ : 0 ≤ ∑ v ∈ T ∩ Z, u i v := sum_nonneg fun v _ => hu i v
        linarith only [hh,h₁,hz i,hit T (control A T hc) i]
      obtain ⟨R,hR,hdis,hnew⟩ := take_step u g d k hu hg hd A T (T ∪ Z) i hi
        subset_union_left hcost (hs i) (P i) (hp i) (hr i)
      let f' := Function.update f i R
      have hfi : f' i = R := Function.update_self .. 
      have hfa {x} (hx : x ∈ A) : f' x = f x :=
        Function.update_of_ne (show x ≠ i from fun h => hi (h ▸ hx)) _ _
      have hdr {x} (hx : x ∈ A) : Disjoint R (f x) :=
        Disjoint.mono_right (fun v hv => mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hv⟩)) hdis
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|h
        · rwa [hfi]
        · rw [hfa h]; exact hf _ h
      · intro x hx
        rcases mem_insert.mp hx with rfl|h
        · rw [hfi]; exact Disjoint.mono_right subset_union_right hdis
        · rw [hfa h]; exact hfZ _ h
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|h'
        · exact False.elim (hxy rfl)
        · rw [hfi,hfa h']; exact hdr h'
        · rw [hfi,hfa h]; exact (hdr h).symm
        · rw [hfa h,hfa h']; exact hff _ h _ h' hxy
      · have hT : A.biUnion f' = T :=
          Finset.biUnion_congr rfl (fun _ hx => hfa hx)
        rw [biUnion_insert, hfi, hT]
        exact hnew.trans hc
  obtain ⟨f,hf,hfz,hff,hc⟩ := go univ
  exact ⟨f,fun i => hf i (mem_univ _),fun i => hfz i (mem_univ _),
    fun i j => hff i (mem_univ _) j (mem_univ _),control _ _ hc⟩

private abbrev Tag (m : ℕ) (I : Type) :=
  (Fin 2 × Finset (Fin m) × Bool) ⊕ (Option I)

private def budget {m : ℕ} (L : ℕ) : Tag m I → ℝ
  | .inl (_, X, _) => 4 * (L:ℝ) * ((X.card:ℝ) + 1)
  | .inr _ => 4 * (L:ℝ)

private lemma small_sum {m L : ℕ} (hl : 10^12 ≤ L) (hm : Real.log m ≤ L)
    (hi : Fintype.card I ≤ m) :
    ∑ j : Tag m I, Real.exp (-budget L j) ≤ 1 := by
  let x : ℝ := Real.exp (- (4 * (L:ℝ)))
  have hL : (10:ℝ) ≤ L := by exact_mod_cast (show 10 ≤ L by omega)
  have hm₀ : (m:ℝ) ≤ Real.exp L := by
    rcases Nat.eq_zero_or_pos m with h|h
    · simp [h]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mp hm
  have hx : 0 < x := Real.exp_pos _
  have hx' : x ≤ 1/20 := by
    dsimp [x]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (4*L)]
  have hmx : (m:ℝ) * x ≤ 1/20 := by
    apply (mul_le_mul_of_nonneg_right hm₀ hx.le).trans
    dsimp [x]
    rw [← Real.exp_add, show (L:ℝ) + -(4*L) = -(3*L) by ring, Real.exp_neg,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (3*L)]
  have hpow : (1+x)^m ≤ 2 := by
    calc
      _ ≤ Real.exp x ^ m := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp (m*x) := (Real.exp_nat_mul x m).symm
      _ ≤ 1 / (1 - m*x) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
      _ ≤ 2 := (div_le_iff₀ (by linarith : 0 < 1 - (m:ℝ)*x)).mpr (by linarith)
  have hsub : ∑ X : Finset (Fin m), x^X.card = (1+x)^m := by
    simpa using (prod_one_add (f := fun _ : Fin m => x) univ).symm
  have hex (X : Finset (Fin m)) :
      Real.exp (-(4 * (L:ℝ) * ((X.card:ℝ)+1))) = x^X.card*x := by
    dsimp [x]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hi' : (Fintype.card I : ℝ) ≤ m := by exact_mod_cast hi
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, budget, hex, Fintype.card_bool, ← mul_sum,
    ← sum_mul, hsub, sum_const, card_univ, Fintype.card_fin, Fintype.card_option,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  change (2 * (2 * (1+x)^m))*x + ((Fintype.card I:ℝ)+1)*x ≤ 1
  nlinarith [mul_le_mul_of_nonneg_right hpow hx.le, mul_le_mul_of_nonneg_right hi' hx.le]

open SimpleGraph
variable {m L r : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : G.Coloring (Fin 2)}
private def target (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (L : ℕ) (u : I → Fin m → ℝ) :
    Tag m I → Fin m → ℝ
  | .inl (i,X,j),v => if v ∈ test G L X j ∩ side c i then 1 else 0
  | .inr none, _ => 1
  | .inr (some i),v => (L:ℝ)^12 * u i v

private lemma scale {x : ℝ} (hx : 10^12 ≤ x) {a b : ℕ} (hab : a < b)
    {y : ℝ} (hy : y ≤ 1000) : y * x^a ≤ x^b := by
  have h : 1 ≤ x := by linarith
  apply le_trans _ (pow_le_pow_right₀ h (show a+1 ≤ b by omega))
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (show y ≤ x by linarith) (by positivity)

private lemma total_bill (g : Tag m I → Fin m → ℝ) {u : I → Fin m → ℝ}
    {Z : Finset (Fin m)} (hl : Light L r Z u)
    (j : Tag m I) (hg : ∀ v, 0 ≤ g j v) :
    ∑ i, bill u g j i ≤ (∑ v, g j v) / (L:ℝ)^(r-6) := by
  unfold bill
  rw [sum_comm, sum_div]
  apply sum_le_sum
  intro v _
  rw [← sum_mul, div_eq_mul_one_div, mul_comm (g j v)]
  exact mul_le_mul_of_nonneg_right (hl.col v) (hg v)

theorem sparse_choose (h : Host G c L) (hr : 60 ≤ r) (hr' : r ≤ 90)
    (hi : Fintype.card I ≤ m) {Z : Finset (Fin m)} (hz : Sparse G c L r Z)
    {u : I → Fin m → ℝ} (hu : Light L r Z u)
    (P : I → Finset (Fin m) → Prop)
    (hp : ∀ i, ∀ z : Fin m → ℝ, (∀ v, 0 ≤ z v) →
       ∃ R, P i R ∧ ∑ v ∈ R, z v ≤ ∑ v, u i v * z v)
    (hrsize : ∀ i R, P i R → R.card ≤ 5*L) :
    ∃ f : I → Finset (Fin m), (∀ i, P i (f i)) ∧ (∀ i, Disjoint (f i) Z) ∧
      (∀ i i', i ≠ i' → Disjoint (f i) (f i')) ∧
      Sparse G c L (r-12) (Z ∪ univ.biUnion f) := by
  have hx : (10:ℝ)^12 ≤ L := by exact_mod_cast h.large
  have hL : (1:ℝ) ≤ L := by linarith
  have hl : (0:ℝ) < L := by linarith
  let g := target G c L u
  have hg (j : Tag m I) (v : Fin m) : 0 ≤ g j v ∧ g j v ≤ 1 := by
    rcases j with ⟨a,X,b⟩|(_|i)
    · simp only [g,target]; split <;> norm_num
    · simp [g,target]
    · exact ⟨mul_nonneg (by positivity) (hu.pos i v),
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (show 12 ≤ 100 by decide))
          (hu.pos i v)).trans (hu.small i v)⟩
  have hs (i : I) (j : Tag m I) : 8 * bill u g j i ≤ (L:ℝ)^6 := by
    have hb : bill u g j i ≤ (L:ℝ)^4 := by
      refine le_trans (b := ∑ v, u i v) (sum_le_sum (fun v _ => ?_)) (hu.row i)
      exact mul_le_of_le_one_right (hu.pos i v) (hg j v).2
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans
      (scale hx (by decide) (by norm_num))
  have hsize (i : I) R (hR : P i R) (j : Tag m I) :
      2 * ∑ v ∈ R, g j v ≤ (L:ℝ)^6 := by
    have h₀ : ∑ v ∈ R, g j v ≤ (R.card:ℝ) := by
      simpa using (sum_le_sum (s := R) fun v _ => (hg j v).2)
    have h₁ : (R.card:ℝ) ≤ 5*L := by exact_mod_cast hrsize i R hR
    have h₂ := scale hx (show 1 < 6 by decide) (show (10:ℝ) ≤ 1000 by norm_num)
    rw [pow_one] at h₂
    linarith only [h₀,h₁,h₂]
  have hit (T : Finset (Fin m)) (hc : ∀ j, ∑ v ∈ T, g j v ≤
      (L:ℝ)^6 * budget L j + 8 * ∑ i, bill u g j i) (i : I) :
      ∑ v ∈ T, u i v ≤ 1/8 := by
    let j : Tag m I := .inr (some i)
    have h₁ := hc j
    have h₂ := total_bill g hu j (fun v => (hg j v).1)
    simp only [j,g,target,budget,← mul_sum] at h₁ h₂
    have h₃ : (L:ℝ)^12 * (∑ v, u i v) / (L:ℝ)^(r-6) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      apply (mul_le_mul_of_nonneg_left (hu.row i) (by positivity : 0 ≤ (L:ℝ)^12)).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ hL (by omega)
    have h₄ := scale hx (show 7 < 12 by decide) (show (96:ℝ) ≤ 1000 by norm_num)
    apply le_of_mul_le_mul_left _ (pow_pos hl 12)
    linarith only [h₁,h₂,h₃,h₄,one_le_pow₀ (n := 7) hL]
  obtain ⟨f,hf,hz',hpair,hc⟩ := choose_all u g ((L:ℝ)^6) (budget L) hu.pos
    (fun j v => (hg j v).1) (by positivity) Z hu.avoid hs P hp hsize
    (small_sum h.large h.log_le hi) hit
  let T := univ.biUnion f
  have bound (A : Finset (Fin m)) (k : ℝ) (hk : 1 ≤ k)
      (j : Tag m I) (hj : ∀ v, g j v = if v ∈ A then 1 else 0)
      (hj' : budget L j = 4 * L * k) :
      ((T ∩ A).card : ℝ) ≤ 4 * (L:ℝ)^7 * k + 8 * ((A.card:ℝ)/(L:ℝ)^(r-6)) := by
    have h₁ := hc j
    have h₂ := total_bill g hu j (fun v => (hg j v).1)
    change ∑ v ∈ T, g j v ≤ _ at h₁
    simp only [hj, hj', sum_boole, filter_mem_eq_inter, univ_inter] at h₁ h₂
    linarith only [h₁,h₂]
  have divb (a : ℝ) (ha : 0 ≤ a) :
      a / (L:ℝ)^r + 8 * (a / (L:ℝ)^(r-6)) ≤ (a / (L:ℝ)^(r-12))/2 := by
    have h₁ := div_le_div_of_nonneg_left ha (by positivity : 0 < (L:ℝ)^(r-6))
      (pow_le_pow_right₀ hL (show r-6 ≤ r by omega))
    have h₂ := scale hx (show r-12 < r-6 by omega) (show (18:ℝ) ≤ 1000 by norm_num)
    have h₃ : 18*(a / (L:ℝ)^(r-6)) ≤ a / (L:ℝ)^(r-12) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h₂ ha]
    linarith only [h₁,h₃]
  refine ⟨f,hf,hz',hpair,?_,?_⟩
  · have h₁ := bound univ 1 le_rfl (.inr none) (by simp [g,target]) (by simp [budget])
    simp only [inter_univ,card_univ,Fintype.card_fin,mul_one] at h₁
    have hm : (L:ℝ)^500 ≤ m := by exact_mod_cast h.size
    have h₂ : 8*(L:ℝ)^7 ≤ m / (L:ℝ)^(r-12) := by
      rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
      exact (scale hx (by omega) (by norm_num)).trans hm
    have h₃ : ((Z ∪ T).card:ℝ) ≤ Z.card + (T.card:ℝ) := by exact_mod_cast card_union_le Z T
    change ((Z ∪ T).card:ℝ) ≤ _
    linarith only [h₃,hz.1,h₁,h₂,divb m (by positivity)]
  · intro i X j
    let A := test G L X j ∩ side c i
    let k := (X.card:ℝ)+1
    have hk : 1 ≤ k := by unfold k; simp
    have h₁ := bound A k hk (.inl (i,X,j)) (fun _ => rfl) rfl
    have h₂ : (L:ℝ)^(120-r) + 4 * (L:ℝ)^7 ≤ (L:ℝ)^(120-(r-12)) := by
      have := scale hx (show 120-r < 120-(r-12) by omega) (show (5:ℝ) ≤ 1000 by norm_num)
      linarith only [this,pow_le_pow_right₀ hL (show 7 ≤ 120-r by omega)]
    have h₃ : (((Z ∪ T) ∩ A).card:ℝ) ≤ (Z ∩ A).card + ((T ∩ A).card:ℝ) := by
      rw [union_inter_distrib_right]
      exact_mod_cast card_union_le (Z ∩ A) (T ∩ A)
    have hzA : ((Z ∩ A).card:ℝ) ≤ A.card / (L:ℝ)^r + (L:ℝ)^(120-r) * k := hz.2 i X j
    change (((Z ∪ T) ∩ A).card:ℝ) ≤ (A.card:ℝ) / (L:ℝ)^(r-12) + (L:ℝ)^(120-(r-12)) * k
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hk),h₃,hzA,
      divb A.card (by positivity),show 0 ≤ (A.card:ℝ)/(L:ℝ)^(r-12) by positivity]

end
end Twin.Select

namespace Twin
open SimpleGraph Finset
theorem pack {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hb : BridgeOK G c L)
    (hc : ∀ {I : Type} [Fintype I] {t r : ℕ}, t ≤ 5*L → 60 ≤ r → r ≤ 90 →
      ∀ {Z}, Sparse G c L r Z → ∀ {a b : I → Fin m},
      Function.Injective a → Function.Injective b → (∀ i, a i ∈ Z) → (∀ i, b i ∈ Z) →
      Light L r Z (fun i => charge G L t (a i) (b i))) : PackOK G c L := by
  classical
  intro I _ t r ht ht' hr hr' Z hz a b ha ha' hza hzb hcol
  let P (i : I) (R : Finset (Fin m)) := ∃ p, GoodPath G t (a i) (b i) p ∧ pathMid p = R
  have hi : Fintype.card I ≤ m := by simpa using Fintype.card_le_of_injective a ha
  have hs (i : I) (R : Finset (Fin m)) (hR : P i R) : R.card ≤ 5*L := by
    obtain ⟨p,_,rfl⟩ := hR
    unfold pathMid
    apply card_image_le.trans
    have hsub : (univ.filter fun j : Fin (t+1) => 0 < j.val ∧ j.val < t) ⊆ univ.erase 0 := by
      intro j hj
      have hv := (mem_filter.mp hj).2.1
      exact mem_erase.mpr ⟨by intro hh; subst j; simp at hv,mem_univ _⟩
    apply (card_le_card hsub).trans
    simpa using ht'
  have hp (i : I) (z : Fin m → ℝ) (hz' : ∀ v, 0 ≤ z v) :
      ∃ R, P i R ∧ ∑ v ∈ R, z v ≤ ∑ v, charge G L t (a i) (b i) v * z v := by
    obtain ⟨p,hp,hz''⟩ := hb t ht ht' (a i) (b i) (hcol i) z hz'
    exact ⟨_,⟨_,hp,rfl⟩,hz''⟩
  obtain ⟨f,hf,hZ,hdis,hsp⟩ := Select.sparse_choose h hr hr' hi hz
    (hc ht' hr hr' hz ha ha' hza hzb) P hp hs
  unfold P at hf
  choose p hp he using hf
  refine ⟨p,hp,?_,?_,?_⟩
  · simpa only [he] using hZ
  · simpa only [he] using hdis
  · simp only [he]; exact hsp
end Twin

/- 两个交换网络的构造；所有辅助声明隔离在 FrameBuild 中。 -/
namespace Twin
namespace FrameBuild
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
  {c : G.Coloring (Fin 2)}

lemma sparse_mono {r s : ℕ} (hL : 1 ≤ L) (hsr : s ≤ r) (hr : r ≤ 120)
    {Z : Finset (Fin m)} (hz : Sparse G c L r Z) : Sparse G c L s Z := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one h1
  constructor
  · refine hz.1.trans ?_
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp _) (by
      exact_mod_cast pow_le_pow_right₀ h1 hsr)
  · intro i X j
    refine (hz.2 i X j).trans ?_
    apply add_le_add
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hp _)
        (pow_le_pow_right₀ h1 hsr)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ h1 (by omega)

lemma sparse_subset {r : ℕ} {S T : Finset (Fin m)} (hST : S ⊆ T)
    (hT : Sparse G c L r T) : Sparse G c L r S := by
  constructor
  · exact (Nat.cast_le.mpr (card_le_card hST)).trans hT.1
  · intro i X j
    exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hST))).trans
      (hT.2 i X j)

/-- 保留并集的常数系数，避免每加入一个种子层就损失一个指数。 -/
def Small (n : ℕ) (S : Finset (Fin m)) : Prop :=
  (S.card : ℝ) ≤ n * ((m : ℝ) / (L : ℝ)^92) ∧
  ∀ i X j, ((S ∩ (test G L X j ∩ side c i)).card : ℝ) ≤
    n * (((test G L X j ∩ side c i).card : ℝ) / (L : ℝ)^92 +
      (L : ℝ)^28 * (X.card + (1 : ℝ)))

lemma small_zero : Small (G := G) (c := c) (L := L) 0 ∅ := by
  simp [Small]

lemma small_one {S : Finset (Fin m)} (hS : Sparse G c L 92 S) :
    Small (G := G) (c := c) (L := L) 1 S := by
  simpa [Small, Sparse] using hS

lemma small_union {n k : ℕ} {S T : Finset (Fin m)}
    (hS : Small (G := G) (c := c) (L := L) n S)
    (hT : Small (G := G) (c := c) (L := L) k T) :
    Small (G := G) (c := c) (L := L) (n+k) (S ∪ T) := by
  constructor
  · have hc : ((S ∪ T).card : ℝ) ≤ S.card + T.card := by
      exact_mod_cast card_union_le S T
    push_cast
    nlinarith [hS.1, hT.1]
  · intro i X j
    rw [union_inter_distrib_right]
    have hc : (((S ∩ (test G L X j ∩ side c i)) ∪
        (T ∩ (test G L X j ∩ side c i))).card : ℝ) ≤
        (S ∩ (test G L X j ∩ side c i)).card +
        (T ∩ (test G L X j ∩ side c i)).card := by
      exact_mod_cast card_union_le (S ∩ (test G L X j ∩ side c i))
        (T ∩ (test G L X j ∩ side c i))
    push_cast
    nlinarith [hS.2 i X j, hT.2 i X j]

lemma small_sparse {n : ℕ} (hL : 6 ≤ L) (hn : n ≤ 6)
    {S : Finset (Fin m)} (hS : Small (G := G) (c := c) (L := L) n S) :
    Sparse G c L 90 S := by
  have h6 : (6 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have hn2 : (n : ℝ) ≤ (L : ℝ)^2 := by nlinarith
  have hd : (n : ℝ) / (L : ℝ)^92 ≤ 1 / (L : ℝ)^90 := by
    rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
    calc
      (n : ℝ) * (L : ℝ)^90 ≤ (L : ℝ)^2 * (L : ℝ)^90 :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = 1 * (L : ℝ)^92 := by ring
  have he : (n : ℝ) * (L : ℝ)^28 ≤ (L : ℝ)^30 := by
    calc
      (n : ℝ) * (L : ℝ)^28 ≤ (L : ℝ)^2 * (L : ℝ)^28 :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
      _ = (L : ℝ)^30 := by ring
  have hd' (a : ℝ) (ha : 0 ≤ a) :
      (n : ℝ) * (a / (L : ℝ)^92) ≤ a / (L : ℝ)^90 := by
    calc
      _ = a * ((n : ℝ) / (L : ℝ)^92) := by ring
      _ ≤ a * (1 / (L : ℝ)^90) := mul_le_mul_of_nonneg_left hd ha
      _ = _ := by ring
  constructor
  · exact hS.1.trans (hd' _ (Nat.cast_nonneg _))
  · intro i X j
    refine (hS.2 i X j).trans ?_
    dsimp
    norm_num only [Nat.reduceSub]
    rw [mul_add, ← mul_assoc]
    exact add_le_add (hd' _ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right he (by positivity))

/-- 在有限指标集合上逐次抽取种子；全程保留 92 阶稀疏性的系数。 -/
lemma seeds (hL : 6 ≤ L) (hs : SeedOK G c L)
    {J : Type} [Fintype J] [DecidableEq J] (col : J → Fin 2)
    (hc : Fintype.card J ≤ 6) :
    ∃ f : J → Finset (Fin m),
      (∀ q, Layer G c L (col q) (f q)) ∧
      (∀ q q', q ≠ q' → Disjoint (f q) (f q')) ∧
      Sparse G c L 90 (univ.biUnion f) := by
  have aux (s : Finset J) : ∃ f : J → Finset (Fin m),
      (∀ q ∈ s, Layer G c L (col q) (f q)) ∧
      (∀ q ∈ s, ∀ q' ∈ s, q ≠ q' → Disjoint (f q) (f q')) ∧
      Small (G := G) (c := c) (L := L) s.card (s.biUnion f) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, by simpa using (small_zero (G := G) (c := c) (L := L))⟩
    | @insert q s hq ih =>
      obtain ⟨f, hf, hdis, hsmall⟩ := ih
      have hsz : s.card ≤ 6 := (card_le_univ s).trans hc
      have hsp := small_sparse hL hsz hsmall
      obtain ⟨S, hSd, hSl, hSs⟩ := hs (col q) (s.biUnion f)
        (sparse_mono (by omega) (by norm_num) (by norm_num) hsp)
      let f' := Function.update f q S
      have hfu : s.biUnion f' = s.biUnion f := by
        apply biUnion_congr rfl
        intro a ha
        exact Function.update_of_ne (ne_of_mem_of_not_mem ha hq) _ _
      refine ⟨f', ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · simpa [f'] using hSl
        · simpa [f', ne_of_mem_of_not_mem ha hq] using hf a ha
      · intro a ha b hb hab
        by_cases haq : a = q
        · subst a
          have hb' : b ∈ s := (mem_insert.mp hb).resolve_left (Ne.symm hab)
          have hsub : f b ⊆ s.biUnion f := subset_biUnion_of_mem f hb'
          simpa [f', Ne.symm hab] using hSd.mono_right hsub
        · have has : a ∈ s := (mem_insert.mp ha).resolve_left haq
          by_cases hbq : b = q
          · subst b
            have hsub : f a ⊆ s.biUnion f := subset_biUnion_of_mem f has
            simpa [f', hab] using (hSd.mono_right hsub).symm
          · have hbs : b ∈ s := (mem_insert.mp hb).resolve_left hbq
            simpa [f', haq, hbq] using hdis a has b hbs hab
      · rw [card_insert_of_notMem hq, biUnion_insert, hfu]
        simpa [f', Nat.add_comm, union_comm] using small_union hsmall (small_one hSs)
  obtain ⟨f, hf, hd, hz⟩ := aux univ
  exact ⟨f, fun q => hf q (mem_univ _),
    fun q q' h => hd q (mem_univ _) q' (mem_univ _) h,
    small_sparse hL (by simpa using hc) hz⟩

lemma color_step {u v : Fin m} (huv : G.Adj u v) :
    (c u).val + (c v).val = 1 := by
  have hne : c u ≠ c v := c.map_adj huv
  have hval : (c u).val ≠ (c v).val := fun h => hne (Fin.ext h)
  have hu := (c u).isLt
  have hv := (c v).isLt
  omega

lemma path_color {t : ℕ} {a b : Fin m} {p : Fin (t+1) → Fin m}
    (hp : GoodPath G t a b p) (k : Fin (t+1)) :
    (c (p k)).val = ((c a).val + k.val) % 2 := by
  have aux : ∀ n (hn : n < t+1), (c (p ⟨n, hn⟩)).val = ((c a).val + n) % 2 := by
    intro n
    induction n with
    | zero => intro hn; simpa [hp.1] using (Nat.mod_eq_of_lt (c a).isLt).symm
    | succ n ih =>
      intro hn
      have he := color_step (c := c) (hp.2.2.1 ⟨n, by omega⟩)
      have hi := ih (by omega)
      change (c (p ⟨n, _⟩)).val + (c (p ⟨n+1, _⟩)).val = 1 at he
      omega
  exact aux k.val k.isLt

lemma path_mem {t : ℕ} {a b : Fin m} {p : Fin (t+1) → Fin m}
    (hp : GoodPath G t a b p) (k : Fin (t+1)) :
    p k = a ∨ p k = b ∨ p k ∈ pathMid p := by
  by_cases h0 : k.val = 0
  · left; simpa [show k = 0 from Fin.ext h0] using hp.1
  by_cases ht : k.val = t
  · right; left; simpa [show k = Fin.last t from Fin.ext ht] using hp.2.1
  · right; right
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩

lemma path_injective {t : ℕ} {a b : Fin m} {p : Fin (t+1) → Fin m}
    (hp : GoodPath G t a b p) (hab : a ≠ b) : Function.Injective p := by
  intro k l he
  apply Fin.ext
  rcases lt_trichotomy k.val l.val with hlt | heq | hgt
  · obtain ⟨hk, hl⟩ := hp.2.2.2 k l hlt he
    have hk' : k = 0 := Fin.ext hk
    have hl' : l = Fin.last t := Fin.ext hl
    exact False.elim (hab (hp.1.symm.trans ((hk' ▸ hl' ▸ he).trans hp.2.1)))
  · exact heq
  · obtain ⟨hl, hk⟩ := hp.2.2.2 l k hgt he.symm
    have hk' : k = Fin.last t := Fin.ext hk
    have hl' : l = 0 := Fin.ext hl
    exact False.elim (hab (hp.1.symm.trans ((hl' ▸ hk' ▸ he.symm).trans hp.2.1)))

/-- 两端颜色不同，且内点避开全部端点时，PackOK 给出的整族路径为单射。 -/
lemma packed_injective {I : Type} [Fintype I] {t : ℕ}
    {a b : I → Fin m} {Z : Finset (Fin m)} {p : I → Fin (t+1) → Fin m}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (haz : ∀ i, a i ∈ Z) (hbz : ∀ i, b i ∈ Z)
    (hp : ∀ i, GoodPath G t (a i) (b i) (p i))
    (hav : ∀ i, Disjoint (pathMid (p i)) Z)
    (hd : ∀ i j, i ≠ j → Disjoint (pathMid (p i)) (pathMid (p j))) :
    Function.Injective (Function.uncurry p) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  change p i k = p j l at he
  have hij : i = j := by
    by_contra hij
    rcases path_mem (hp i) k with hia | hib | him
    · rcases path_mem (hp j) l with hja | hjb | hjm
      · exact hij (ha (hia.symm.trans (he.trans hja)))
      · exact hab i j (hia.symm.trans (he.trans hjb))
      · exact (disjoint_left.mp (hav j)) hjm (by rw [← he, hia]; exact haz i)
    · rcases path_mem (hp j) l with hja | hjb | hjm
      · exact hab j i (hja.symm.trans (he.symm.trans hib))
      · exact hij (hb (hib.symm.trans (he.trans hjb)))
      · exact (disjoint_left.mp (hav j)) hjm (by rw [← he, hib]; exact hbz i)
    · rcases path_mem (hp j) l with hja | hjb | hjm
      · exact (disjoint_left.mp (hav i)) him (by rw [he, hja]; exact haz j)
      · exact (disjoint_left.mp (hav i)) him (by rw [he, hjb]; exact hbz j)
      · exact (disjoint_left.mp (hd i j hij)) him (he.symm ▸ hjm)
  subst j
  exact Prod.ext rfl (path_injective (hp i) (hab i i) he)

/-- 偶圈删掉末次重复的起点后，整族顶点仍然单射。 -/
lemma circles_injective {I : Type} [Fintype I] {t : ℕ}
    {a : I → Fin m} {Z : Finset (Fin m)} {p : I → Fin (t+1) → Fin m}
    (ha : Function.Injective a) (haz : ∀ i, a i ∈ Z)
    (hp : ∀ i, GoodPath G t (a i) (a i) (p i))
    (hav : ∀ i, Disjoint (pathMid (p i)) Z)
    (hd : ∀ i j, i ≠ j → Disjoint (pathMid (p i)) (pathMid (p j))) :
    Function.Injective (fun q : I × Fin t => p q.1 q.2.castSucc) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  change p i k.castSucc = p j l.castSucc at he
  have hm (u : I) (v : Fin t) :
      p u v.castSucc = a u ∨ p u v.castSucc ∈ pathMid (p u) := by
    rcases path_mem (hp u) v.castSucc with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hij : i = j := by
    by_contra hij
    rcases hm i k with hia | him
    · rcases hm j l with hja | hjm
      · exact hij (ha (hia.symm.trans (he.trans hja)))
      · exact (disjoint_left.mp (hav j)) hjm (by rw [← he, hia]; exact haz i)
    · rcases hm j l with hja | hjm
      · exact (disjoint_left.mp (hav i)) him (by rw [he, hja]; exact haz j)
      · exact (disjoint_left.mp (hd i j hij)) him (by rw [he]; exact hjm)
  subst j
  have hkl : k = l := by
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hlt | heq | hgt
    · have hh := (hp i).2.2.2 k.castSucc l.castSucc hlt he
      have := l.isLt
      simp only [Fin.val_castSucc] at hh
      omega
    · exact heq
    · have hh := (hp i).2.2.2 l.castSucc k.castSucc hgt he.symm
      have := k.isLt
      simp only [Fin.val_castSucc] at hh
      omega
  exact congrArg (fun v => (i, v)) hkl

/-- 两组对应路径从同一颜色出发，因此同一时间处颜色一致。 -/
lemma color_agree {t : ℕ} {a b a' b' : Fin m}
    {p q : Fin (t+1) → Fin m}
    (hp : GoodPath G t a b p) (hq : GoodPath G t a' b' q)
    (hc : c a = c a') (k : Fin (t+1)) : c (p k) = c (q k) := by
  apply Fin.ext
  rw [path_color hp k, path_color hq k, hc]

/-- 使用整族路径的同位置对应，直接比较两个网络的颜色侧基数。 -/
lemma image_side_card {J : Type} [Fintype J] {f g : J → Fin m}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hc : ∀ j, c (f j) = c (g j)) (i : Fin 2) :
    ((univ.image f) ∩ side c i).card = ((univ.image g) ∩ side c i).card := by
  classical
  have him (u : J → Fin m) : (univ.image u) ∩ side c i =
      (univ.filter fun j => c (u j) = i).image u := by
    ext v
    simp only [mem_inter, mem_image, mem_univ, true_and, side, mem_filter]
    constructor
    · rintro ⟨⟨j,rfl⟩, hj⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j,rfl⟩, hj⟩
  rw [him f, him g, card_image_of_injective _ hf, card_image_of_injective _ hg]
  congr 1
  ext j
  simp [hc j]

end
end FrameBuild
end Twin

namespace Twin
namespace FrameBuild
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
  {c : G.Coloring (Fin 2)}

/-- 第二次打包前的端口接口；布尔指标同时覆盖两个网络。 -/
structure Ports (Z : Finset (Fin m)) where
  left : Bool → Pins (width m L) L → Fin m
  right : Bool → Pins (width m L) L → Fin m
  left_inj : Function.Injective (Function.uncurry left)
  right_inj : Function.Injective (Function.uncurry right)
  left_color : ∀ b x, c (left b x) = 0
  right_color : ∀ b x, c (right b x) = 1
  left_mem : ∀ b x, left b x ∈ Z
  right_mem : ∀ b x, right b x ∈ Z
  adj : ∀ b (i : Fin (width m L - 1)) (j : Fin (2*L)) (s : Bool),
    G.Adj (left b (.inr (i,j)))
      (right b (flipPins (Equiv.refl _) (fun _ => s) (.inr (i,j))))
  left_layer : ∀ b, Layer G c L 0 (univ.image fun i => left b (.inl i))
  right_layer : ∀ b, Layer G c L 1 (univ.image fun i => right b (.inl i))

/-- 最后一次同时打包，并从两个切片组装 Frame。 -/
lemma assemble (hL : 1 ≤ L) (hp : PackOK G c L)
    {Z : Finset (Fin m)} (hz : Sparse G c L 78 Z)
    (P : Ports (G := G) (c := c) (L := L) Z)
    (hw : ∃ σ, SwitchOK (width m L) L σ) : FramesOK G c L := by
  obtain ⟨σ, hσ⟩ := hw
  let a : Bool × Pins (width m L) L → Fin m := fun q => P.right q.1 q.2
  let b : Bool × Pins (width m L) L → Fin m := fun q => P.left q.1 (σ q.2)
  have ha : Function.Injective a := P.right_inj
  have hb : Function.Injective b := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh := P.left_inj (show Function.uncurry P.left (i, σ x) =
      Function.uncurry P.left (j, σ y) from he)
    have hfst := congrArg Prod.fst hh
    have hsnd := congrArg Prod.snd hh
    exact Prod.ext hfst (σ.injective hsnd)
  have hab : ∀ i j, a i ≠ b j := by
    intro i j he
    have hcol := congrArg c he
    change c (P.right i.1 i.2) = c (P.left j.1 (σ j.2)) at hcol
    rw [P.right_color, P.left_color] at hcol
    exact Fin.zero_ne_one hcol.symm
  have haz : ∀ i, a i ∈ Z := fun i => P.right_mem i.1 i.2
  have hbz : ∀ i, b i ∈ Z := fun i => P.left_mem i.1 (σ i.2)
  obtain ⟨p, hgood, hav, hdis, hsp⟩ := hp (4*L+1) 78 (by omega) (by omega)
    (by norm_num) (by norm_num) Z hz a b ha hb haz hbz (by
      intro i
      dsimp [a, b]
      rw [P.right_color, P.left_color]
      change (1+0+(4*L+1)) % 2 = 0 % 2
      omega)
  have hinj := packed_injective ha hb hab haz hbz hgood hav hdis
  let f (q : Bool) : Pins (width m L) L × Fin (4*L+1+1) → Fin m :=
    fun x => p (q,x.1) x.2
  let D (q : Bool) := univ.image (f q)
  have hfi (q : Bool) : Function.Injective (f q) := by
    rintro ⟨x,k⟩ ⟨y,l⟩ he
    have hh := @hinj ((q,x),k) ((q,y),l) he
    have hfst := congrArg (fun z => z.1.2) hh
    have hsnd := congrArg Prod.snd hh
    exact Prod.ext hfst hsnd
  have hframe (q : Bool) : Nonempty (Frame G c L (D q)) := by
    refine ⟨{
      left := P.left q
      right := P.right q
      σ := σ
      sw := hσ
      p := fun x => p (q,x)
      good := fun x => hgood (q,x)
      inj := hfi q
      cover := ?_
      adj := P.adj q
      leftLayer := P.left_layer q
      rightLayer := P.right_layer q }⟩
    intro v
    simp only [D, f, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨x,k⟩,he⟩; exact ⟨x,k,he⟩
    · rintro ⟨x,k,he⟩; exact ⟨(x,k),he⟩
  refine ⟨D false, D true, ?_, ?_, ?_, hframe false, hframe true⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,-,hx⟩ := mem_image.mp hv
    obtain ⟨y,-,hy⟩ := mem_image.mp hw
    have he := @hinj ((false,x.1),x.2) ((true,y.1),y.2) (hx.trans hy.symm)
    have hh : false = true := congrArg (fun z => z.1.1) he
    cases hh
  · apply sparse_subset (T := Z ∪ univ.biUnion (fun i => pathMid (p i))) ?_
      (sparse_mono hL (by norm_num) (by norm_num) hsp)
    intro v hv
    have hm (q : Bool) (hv : v ∈ D q) : v ∈ Z ∪ univ.biUnion (fun i => pathMid (p i)) := by
      obtain ⟨⟨x,k⟩,-,hx⟩ := mem_image.mp hv
      change p (q,x) k = v at hx
      rcases path_mem (hgood (q,x)) k with h0 | ht | hi
      · apply mem_union_left; rw [← hx]; exact h0.symm ▸ haz (q,x)
      · apply mem_union_left; rw [← hx]; exact ht.symm ▸ hbz (q,x)
      · apply mem_union_right
        exact mem_biUnion.mpr ⟨(q,x), mem_univ _, hx ▸ hi⟩
    exact (mem_union.mp hv).elim (hm false) (hm true)
  · intro i
    apply image_side_card (hfi false) (hfi true) _ i
    rintro ⟨x,k⟩
    exact color_agree (hgood (false,x)) (hgood (true,x))
      ((P.right_color false x).trans (P.right_color true x).symm) k

/-- 六个层的有限等势编码。 -/
structure SeedData (Z : Finset (Fin m)) where
  e : (Bool × Fin 3) → Fin (width m L) → Fin m
  inj : Function.Injective (Function.uncurry e)
  mem : ∀ q i, e q i ∈ Z
  color : ∀ q i, c (e q i) = if q.2 = 0 then 0 else 1
  left_layer : ∀ b, Layer G c L 0 (univ.image (e (b,0)))
  right_layer : ∀ b, Layer G c L 1 (univ.image (e (b,1)))

lemma encoded_seeds (hL : 6 ≤ L) (hs : SeedOK G c L) :
    ∃ Z, Sparse G c L 90 Z ∧ Nonempty (SeedData (G := G) (c := c) (L := L) Z) := by
  obtain ⟨f, hf, hd, hz⟩ := seeds hL hs
    (fun q : Bool × Fin 3 => if q.2 = 0 then (0 : Fin 2) else 1) (by decide)
  let e (q : Bool × Fin 3) : Fin (width m L) ≃ ↥(f q) :=
    (Finset.equivFinOfCardEq (hf q).2.1).symm
  let E (q : Bool × Fin 3) (i : Fin (width m L)) : Fin m := (e q i).val
  have hE (q : Bool × Fin 3) : univ.image (E q) = f q := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,-,rfl⟩ := mem_image.mp hv
      exact (e q i).property
    · intro hv
      obtain ⟨i,hi⟩ := (e q).surjective ⟨v,hv⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  refine ⟨univ.biUnion f, hz, ⟨{
    e := E
    inj := ?_
    mem := ?_
    color := ?_
    left_layer := ?_
    right_layer := ?_ }⟩⟩
  · rintro ⟨q,i⟩ ⟨q',i'⟩ he
    change (e q i).val = (e q' i').val at he
    have hq : q = q' := by
      by_contra hne
      exact (disjoint_left.mp (hd q q' hne)) (e q i).property
        (he.symm ▸ (e q' i').property)
    subst q'
    exact Prod.ext rfl ((e q).injective (Subtype.ext he))
  · intro q i
    exact mem_biUnion.mpr ⟨q, mem_univ _, (e q i).property⟩
  · intro q i
    exact (mem_filter.mp ((hf q).1 (e q i).property)).2
  · intro b; rw [hE]; simpa using hf (b,0)
  · intro b; rw [hE]; simpa using hf (b,1)

end
end FrameBuild
end Twin

namespace Twin
namespace FrameBuild
open SimpleGraph Finset
open scoped Classical
noncomputable section

private def seedIndex {w : ℕ} (i : Fin (w-1)) : Fin w :=
  ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
private def evenTime {L : ℕ} (j : Fin (2*L)) : Fin (4*L) := ⟨2*j.val, by omega⟩
private def oddTime {L : ℕ} (j : Fin (2*L)) : Fin (4*L) := ⟨2*j.val+1, by omega⟩

private def port {m w L : ℕ} (E : Bool → Fin w → Fin m)
    (C : (Bool × Fin (w-1)) × Fin (4*L) → Fin m)
    (time : Fin (2*L) → Fin (4*L)) (b : Bool) : Pins w L → Fin m
  | .inl i => E b i
  | .inr (i,j) => C ((b,i), time j)

private lemma port_inj {m w L : ℕ} {E : Bool → Fin w → Fin m}
    {C : (Bool × Fin (w-1)) × Fin (4*L) → Fin m}
    {time : Fin (2*L) → Fin (4*L)}
    (hE : Function.Injective (Function.uncurry E)) (hC : Function.Injective C)
    (ht : Function.Injective time)
    (hne : ∀ b i b' k j, E b i ≠ C ((b',k),j)) :
    Function.Injective (Function.uncurry (port E C time)) := by
  rintro ⟨b,x⟩ ⟨b',y⟩ he
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      have hh := @hE (b,i) (b',i') he
      have hfst := congrArg Prod.fst hh
      have hsnd := congrArg Prod.snd hh
      exact Prod.ext hfst (congrArg Sum.inl hsnd)
    | inr ij => exact False.elim (hne b i b' ij.1 (time ij.2) he)
  | inr ij =>
    cases y with
    | inl i' => exact False.elim (hne b' i' b ij.1 (time ij.2) he.symm)
    | inr ij' =>
      have hh := @hC ((b,ij.1),time ij.2) ((b',ij'.1),time ij'.2) he
      have hij : ij = ij' :=
        Prod.ext (congrArg (fun z => z.1.2) hh) (ht (congrArg Prod.snd hh))
      exact Prod.ext (congrArg (fun z => z.1.1) hh) (congrArg Sum.inr hij)

variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
  {c : G.Coloring (Fin 2)}

/-- 首次打包得到偶圈，再按偶、奇时间分别抽取右、左端口。 -/
lemma build_ports (hL : 1 ≤ L) (hp : PackOK G c L)
    {Z : Finset (Fin m)} (hz : Sparse G c L 90 Z)
    (S : SeedData (G := G) (c := c) (L := L) Z) :
    ∃ Z', Sparse G c L 78 Z' ∧ Nonempty (Ports (G := G) (c := c) (L := L) Z') := by
  have hseed : Function.Injective (Function.uncurry S.e) := S.inj
  let a : Bool × Fin (width m L - 1) → Fin m :=
    fun q => S.e (q.1,2) (seedIndex q.2)
  have ha : Function.Injective a := by
    rintro ⟨b,i⟩ ⟨b',i'⟩ he
    have hh := @hseed ((b,2),seedIndex i) ((b',2),seedIndex i') he
    have hii : i = i' := Fin.ext (congrArg (fun z => z.2.val) hh)
    exact Prod.ext (congrArg (fun z => z.1.1) hh) hii
  have haz : ∀ i, a i ∈ Z := fun i => S.mem _ _
  have hac : ∀ i, c (a i) = 1 := by
    intro i
    simpa [a] using S.color (i.1,2) (seedIndex i.2)
  obtain ⟨p, hgood, hav, hd, hsp⟩ := hp (4*L) 90 (by omega) (by omega)
    (by norm_num) (by norm_num) Z hz a a ha ha haz haz (by
      intro i
      rw [hac]
      change (1+1+4*L) % 2 = 0 % 2
      omega)
  let C : (Bool × Fin (width m L - 1)) × Fin (4*L) → Fin m :=
    fun q => p q.1 q.2.castSucc
  have hC : Function.Injective C := circles_injective ha haz hgood hav hd
  let Z' := Z ∪ univ.biUnion (fun i => pathMid (p i))
  have hcm : ∀ q, C q ∈ Z' := by
    intro q
    change p q.1 q.2.castSucc ∈ Z ∪ univ.biUnion (fun i => pathMid (p i))
    rcases path_mem (hgood q.1) q.2.castSucc with hh | hh | hh
    · exact mem_union_left _ (hh.symm ▸ haz q.1)
    · exact mem_union_left _ (hh.symm ▸ haz q.1)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q.1, mem_univ _, hh⟩)
  have hne (d : Fin 3) (hd2 : d ≠ 2) :
      ∀ b i b' k j, S.e (b,d) i ≠ C ((b',k),j) := by
    intro b i b' k j he
    change S.e (b,d) i = p (b',k) j.castSucc at he
    rcases path_mem (hgood (b',k)) j.castSucc with hh | hh | hh
    · have he' := @hseed ((b,d),i) ((b',2),seedIndex k) (he.trans hh)
      exact hd2 (congrArg (fun z => z.1.2) he')
    · have he' := @hseed ((b,d),i) ((b',2),seedIndex k) (he.trans hh)
      exact hd2 (congrArg (fun z => z.1.2) he')
    · exact (disjoint_left.mp (hav (b',k))) hh (he ▸ S.mem (b,d) i)
  have hEinj (d : Fin 3) : Function.Injective
      (Function.uncurry (fun b i => S.e (b,d) i)) := by
    rintro ⟨b,i⟩ ⟨b',i'⟩ he
    have hh := @hseed ((b,d),i) ((b',d),i') he
    have hfst := congrArg (fun z => z.1.1) hh
    have hsnd := congrArg Prod.snd hh
    exact Prod.ext hfst hsnd
  have heven : Function.Injective (@evenTime L) := by
    intro j k hh
    apply Fin.ext
    have := congrArg Fin.val hh
    dsimp [evenTime] at this
    omega
  have hodd : Function.Injective (@oddTime L) := by
    intro j k hh
    apply Fin.ext
    have := congrArg Fin.val hh
    dsimp [oddTime] at this
    omega
  let left := port (fun b i => S.e (b,0) i) C (@oddTime L)
  let right := port (fun b i => S.e (b,1) i) C (@evenTime L)
  have hlc : ∀ b x, c (left b x) = 0 := by
    intro b x
    cases x with
    | inl i => simpa [left, port] using S.color (b,0) i
    | inr ij =>
      apply Fin.ext
      have hh := path_color (c := c) (hgood (b,ij.1)) (oddTime ij.2).castSucc
      rw [hac] at hh
      dsimp [left, port, C, oddTime]
      simp only [Fin.val_castSucc] at hh
      dsimp [oddTime] at hh
      change _ = 0
      omega
  have hrc : ∀ b x, c (right b x) = 1 := by
    intro b x
    cases x with
    | inl i => simpa [right, port] using S.color (b,1) i
    | inr ij =>
      apply Fin.ext
      have hh := path_color (c := c) (hgood (b,ij.1)) (evenTime ij.2).castSucc
      rw [hac] at hh
      dsimp [right, port, C, evenTime]
      simp only [Fin.val_castSucc] at hh
      dsimp [evenTime] at hh
      change _ = 1
      omega
  refine ⟨Z', hsp, ⟨{
    left := left
    right := right
    left_inj := port_inj (hEinj 0) hC hodd (hne 0 (by decide))
    right_inj := port_inj (hEinj 1) hC heven (hne 1 (by decide))
    left_color := hlc
    right_color := hrc
    left_mem := ?_
    right_mem := ?_
    adj := ?_
    left_layer := ?_
    right_layer := ?_ }⟩⟩
  · intro b x
    cases x with
    | inl i => exact mem_union_left _ (S.mem (b,0) i)
    | inr ij => exact hcm ((b,ij.1), oddTime ij.2)
  · intro b x
    cases x with
    | inl i => exact mem_union_left _ (S.mem (b,1) i)
    | inr ij => exact hcm ((b,ij.1), evenTime ij.2)
  · intro b i j s
    cases s with
    | false =>
      simpa [left, right, port, C, flipPins, evenTime, oddTime]
        using ((hgood (b,i)).2.2.1 (evenTime j)).symm
    | true =>
      have hh := (hgood (b,i)).2.2.1 (oddTime j)
      have hnext : p (b,i) (oddTime j).succ =
          C ((b,i), evenTime ⟨(j.val+1) % (2*L), Nat.mod_lt _ (by omega)⟩) := by
        by_cases hj : j.val+1 < 2*L
        · apply congrArg (p (b,i))
          apply Fin.ext
          change 2*j.val+1+1 = 2*((j.val+1) % (2*L))
          rw [Nat.mod_eq_of_lt hj]
          omega
        · have hj' : j.val+1 = 2*L := by omega
          have ht : (oddTime j).succ = Fin.last (4*L) := by
            apply Fin.ext
            dsimp [oddTime]
            omega
          rw [ht, (hgood (b,i)).2.1]
          have hz0 : (evenTime (⟨(j.val+1) % (2*L),
              Nat.mod_lt _ (by omega)⟩ : Fin (2*L))).castSucc =
              (0 : Fin (4*L+1)) := by
            apply Fin.ext
            simp [evenTime, hj']
          change a (b,i) = p (b,i) _
          rw [hz0]
          exact (hgood (b,i)).1.symm
      rw [hnext] at hh
      simpa [left, right, port, C, flipPins, oddTime] using hh
  · intro b; exact S.left_layer b
  · intro b; exact S.right_layer b

end
end FrameBuild

open SimpleGraph Finset
/-- 两次全局打包同时构造两个顶点互不相交的交换网络。 -/
theorem frames {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hs : SeedOK G c L) (hp : PackOK G c L)
    (hw : ∃ σ, SwitchOK (width m L) L σ) : FramesOK G c L := by
  classical
  have h6 : 6 ≤ L := le_trans (by norm_num) h.large
  obtain ⟨Z, hz, ⟨S⟩⟩ := FrameBuild.encoded_seeds h6 hs
  obtain ⟨Z', hz', ⟨P⟩⟩ := FrameBuild.build_ports (by omega) hp hz S
  exact FrameBuild.assemble (by omega) hp hz' P hw
end Twin

namespace Twin
open SimpleGraph Finset
open scoped Classical
open scoped Sym2
noncomputable section

namespace HallAux

variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
  {F : SimpleGraph (Fin m)} {c : G.Coloring (Fin 2)}

/-- 目标层中可用的邻居。 -/
def nbr (G F : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (T A : Finset (Fin m)) : Finset (Fin m) :=
  T.filter fun v => ∃ u ∈ A, G.Adj u v ∧ ¬ F.Adj u v

@[simp] lemma mem_nbr {T A : Finset (Fin m)} {v : Fin m} :
    v ∈ nbr G F T A ↔ v ∈ T ∧ ∃ u ∈ A, G.Adj u v ∧ ¬ F.Adj u v := by
  simp [nbr]

lemma nbr_subset (T A : Finset (Fin m)) : nbr G F T A ⊆ T := by
  intro v hv
  exact (mem_nbr.mp hv).1

lemma nbr_mono {T A A' : Finset (Fin m)} (h : A ⊆ A') :
    nbr G F T A ⊆ nbr G F T A' := by
  intro v hv
  rcases mem_nbr.mp hv with ⟨hv, u, hu, huv⟩
  exact mem_nbr.mpr ⟨hv, u, h hu, huv⟩

/-- 有限 Hall 条件直接给出所需的双射，而不引入图匹配的数据结构。 -/
theorem match_of_hall {S T : Finset (Fin m)} (hst : S.card = T.card)
    (hall : ∀ A ⊆ S, A.card ≤ (nbr G F T A).card) :
    ∃ e : S ≃ T, ∀ v : S, G.Adj v (e v) ∧ ¬ F.Adj v (e v) := by
  classical
  let r : S → T → Prop := fun u v => G.Adj u v ∧ ¬ F.Adj u v
  have hr : ∀ a : Finset S, a.card ≤ (univ.filter fun b : T => ∃ u ∈ a, r u b).card := by
    intro a
    let A : Finset (Fin m) := a.image Subtype.val
    have hA : A ⊆ S := by
      intro v hv
      rcases mem_image.mp hv with ⟨u, hu, rfl⟩
      exact u.property
    have hcA : A.card = a.card := card_image_of_injective _ Subtype.val_injective
    have hcB : (univ.filter fun b : T => ∃ u ∈ a, r u b).card =
        (nbr G F T A).card := by
      apply card_bij (fun (b : T) _ => (b : Fin m))
      · intro b hb
        rcases (mem_filter.mp hb).2 with ⟨u, hu, hub⟩
        exact mem_nbr.mpr ⟨b.property, u, mem_image_of_mem _ hu, hub⟩
      · intro b hb b' hb' he
        exact Subtype.ext he
      · intro b hb
        rcases mem_nbr.mp hb with ⟨hb, u, hu, hub⟩
        rcases mem_image.mp hu with ⟨u', hu', rfl⟩
        exact ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_univ _, u', hu', hub⟩, rfl⟩
    rw [hcB, ← hcA]
    exact hall A hA
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hr
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simpa using hst⟩
  exact ⟨Equiv.ofBijective f hb, hfr⟩

/-- 等大两层只需分别检查不超过半层的小集合。 -/
theorem match_of_small_hall {S T : Finset (Fin m)} (hst : S.card = T.card)
    (hs : ∀ A ⊆ S, 0 < A.card → 2 * A.card ≤ S.card + 1 →
      A.card ≤ (nbr G F T A).card)
    (ht : ∀ A ⊆ T, 0 < A.card → 2 * A.card ≤ T.card + 1 →
      A.card ≤ (nbr G F S A).card) :
    ∃ e : S ≃ T, ∀ v : S, G.Adj v (e v) ∧ ¬ F.Adj v (e v) := by
  classical
  apply match_of_hall hst
  intro A hAS
  by_cases ha : A.card = 0
  · omega
  by_cases hsmall : 2 * A.card ≤ S.card + 1
  · exact hs A hAS (by omega) hsmall
  by_contra hbad
  have hbad' : (nbr G F T A).card < A.card := by omega
  have hAc : A.card ≤ S.card := card_le_card hAS
  have hc : (T \ nbr G F T A).card + (nbr G F T A).card = T.card :=
    card_sdiff_add_card_eq_card (nbr_subset T A)
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq
    (show S.card - A.card + 1 ≤ (T \ nbr G F T A).card by omega)
  have hUT : U ⊆ T := hU.trans sdiff_subset
  have hUn : nbr G F S U ⊆ S \ A := by
    intro v hv
    rcases mem_nbr.mp hv with ⟨hvS, u, hu, hvu⟩
    refine mem_sdiff.mpr ⟨hvS, ?_⟩
    intro hvA
    have hn : u ∈ nbr G F T A :=
      mem_nbr.mpr ⟨hUT hu, v, hvA, hvu.1.symm, fun hf => hvu.2 hf.symm⟩
    exact (mem_sdiff.mp (hU hu)).2 hn
  have hsmallU : 2 * U.card ≤ T.card + 1 := by omega
  have hhallU := ht U hUT (by omega) hsmallU
  have hbound := card_le_card hUn
  have hdiff := card_sdiff_add_card_eq_card hAS
  omega

/-- 按未采样邻域最大化；最大性控制每个顶点在 cloud 外的邻居数。 -/
theorem maximal_cloud (A : Finset (Fin m)) (K : ℕ) :
    ∃ X ⊆ A, K * X.card ≤ (cloud G X).card ∧
      (∀ Y ⊆ A, K * Y.card ≤ (cloud G Y).card → Y.card ≤ X.card) ∧
      ∀ v ∈ A, (G.neighborFinset v \ cloud G X).card ≤ K := by
  classical
  let family := A.powerset.filter fun X => K * X.card ≤ (cloud G X).card
  have hempty : ∅ ∈ family := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp only [card_empty, mul_zero, Nat.zero_le]⟩
  obtain ⟨X, hX, hmax⟩ := family.exists_max_image Finset.card ⟨∅, hempty⟩
  have hxA : X ⊆ A := mem_powerset.mp (mem_filter.mp hX).1
  have hxK : K * X.card ≤ (cloud G X).card := (mem_filter.mp hX).2
  have hmax' : ∀ Y ⊆ A, K * Y.card ≤ (cloud G Y).card → Y.card ≤ X.card := by
    intro Y hYA hYK
    exact hmax Y (mem_filter.mpr ⟨mem_powerset.mpr hYA, hYK⟩)
  refine ⟨X, hxA, hxK, hmax', ?_⟩
  intro v hvA
  by_cases hvX : v ∈ X
  · have hsub : G.neighborFinset v ⊆ cloud G X := by
      intro u hu
      exact mem_biUnion.mpr ⟨v, hvX, hu⟩
    simp [sdiff_eq_empty_iff_subset.mpr hsub]
  · by_contra hlarge
    have hc : (cloud G (insert v X)).card =
        (G.neighborFinset v \ cloud G X).card + (cloud G X).card := by
      rw [cloud, biUnion_insert]
      exact (card_sdiff_add_card _ _).symm
    have hk : K * (insert v X).card ≤ (cloud G (insert v X)).card := by
      rw [card_insert_of_notMem hvX, hc]
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    have hm := hmax' (insert v X) (insert_subset hvA hxA) hk
    rw [card_insert_of_notMem hvX] at hm
    omega

lemma maximal_cloud_nonempty {A X : Finset (Fin m)} {K : ℕ}
    (ha : A.Nonempty) (hdeg : ∀ v ∈ A, K ≤ G.degree v)
    (hmax : ∀ Y ⊆ A, K * Y.card ≤ (cloud G Y).card → Y.card ≤ X.card) :
    X.Nonempty := by
  obtain ⟨v, hv⟩ := ha
  have hm := hmax {v} (singleton_subset_iff.mpr hv)
    (by simpa [cloud] using hdeg v hv)
  apply card_pos.mp
  simpa using hm

lemma cloud_subset_side {i j : Fin 2} {X : Finset (Fin m)}
    (hij : i ≠ j) (hx : X ⊆ side c i) : cloud G X ⊆ side c j := by
  intro v hv
  rcases mem_biUnion.mp hv with ⟨u, hu, huv⟩
  have hui : c u = i := (mem_filter.mp (hx hu)).2
  have hne : i ≠ c v := by simpa [hui] using c.valid ((G.mem_neighborFinset u v).mp huv)
  have hvj : c v = j := by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hv := (c v).isLt
    have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h2 : i.val ≠ (c v).val := fun h => hne (Fin.ext h)
    omega
  exact mem_filter.mpr ⟨mem_univ _, hvj⟩

lemma cloud_sample_card_le (hf : AllowFour F) {A X T : Finset (Fin m)} (hx : X ⊆ A) :
    (T ∩ cloud G X).card ≤ (nbr G F T A).card + 4 * X.card := by
  classical
  let bad : Finset (Fin m) := X.biUnion (fun v => F.neighborFinset v)
  have hsub : T ∩ cloud G X ⊆ nbr G F T A ∪ bad := by
    intro v hv
    rcases mem_inter.mp hv with ⟨hvT, hvC⟩
    rcases mem_biUnion.mp hvC with ⟨u, hu, huv⟩
    by_cases hfuv : F.Adj u v
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, (F.mem_neighborFinset u v).mpr hfuv⟩)
    · exact mem_union_left _ (mem_nbr.mpr ⟨hvT, u, hx hu, (G.mem_neighborFinset u v).mp huv, hfuv⟩)
  have hdegF (v : Fin m) : (F.neighborFinset v).card ≤ 4 := by
    rw [neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    exact hf v
  have hb : bad.card ≤ 4 * X.card := calc
    bad.card ≤ ∑ v ∈ X, (F.neighborFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ X, 4 := sum_le_sum fun v _ => hdegF v
    _ = 4 * X.card := by simp [Nat.mul_comm]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

lemma maximal_cloud_cover {A X : Finset (Fin m)} {i : Fin 2}
    (ha : A ⊆ side c i)
    (hout : ∀ v ∈ A, (G.neighborFinset v \ cloud G X).card ≤ L^200) :
    A ⊆ test G L X true ∩ side c i := by
  intro v hv
  exact mem_inter.mpr ⟨by simpa [test] using hout v hv, ha hv⟩

lemma vol_nonneg (A : Finset (Fin m)) : 0 ≤ vol G A := by
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma vol_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) : vol G A ≤ vol G B := by
  exact sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => Nat.cast_nonneg _

lemma vol_univ : vol G univ = 2 * (G.edgeSet.ncard : ℝ) := by
  have he : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  rw [he, vol]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Layer 的下侧估计用于 cloud。 -/
lemma cloud_layer_lower {i j : Fin 2} {T X : Finset (Fin m)}
    (hij : i ≠ j) (hx : X ⊆ side c i) (ht : Layer G c L j T) :
    (width m L : ℝ) * vol G (cloud G X) / (G.edgeSet.ncard : ℝ) ≤
      ((T ∩ cloud G X).card : ℝ) +
      ((width m L : ℝ) * vol G (cloud G X) / (G.edgeSet.ncard : ℝ)) / (L : ℝ)^5 +
      (L : ℝ)^50 * (X.card + (1 : ℝ)) := by
  have hc : cloud G X ∩ side c j = cloud G X :=
    inter_eq_left.mpr (cloud_subset_side hij hx)
  have hh := ht.2.2 X false
  simp only [test, Bool.false_eq_true, if_false, hc] at hh
  have hh' := (abs_le.mp hh).1
  linarith

/-- Layer 的上侧估计用于几乎全部邻居落在 cloud 中的顶点。 -/
lemma test_layer_upper {i : Fin 2} {S A X : Finset (Fin m)}
    (hs : Layer G c L i S) (hAS : A ⊆ S)
    (hout : ∀ v ∈ A, (G.neighborFinset v \ cloud G X).card ≤ L^200) :
    (A.card : ℝ) ≤
      (width m L : ℝ) * vol G (test G L X true ∩ side c i) / (G.edgeSet.ncard : ℝ) +
      ((width m L : ℝ) * vol G (test G L X true ∩ side c i) /
        (G.edgeSet.ncard : ℝ)) / (L : ℝ)^5 +
      (L : ℝ)^50 * (X.card + (1 : ℝ)) := by
  have hsub : A ⊆ S ∩ (test G L X true ∩ side c i) :=
    subset_inter hAS (maximal_cloud_cover (hAS.trans hs.1) hout)
  have hc : (A.card : ℝ) ≤ ((S ∩ (test G L X true ∩ side c i)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hh := (abs_le.mp (hs.2.2 X true)).2
  linarith

/-- 有向边数，使用实数以直接接入 Layer 的体积估计。 -/
def cross (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (A B : Finset (Fin m)) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0

lemma cross_nonneg (A B : Finset (Fin m)) : 0 ≤ cross G A B := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma cross_symm (A B : Finset (Fin m)) : cross G A B = cross G B A := by
  unfold cross
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro u hu
  by_cases h : G.Adj u v
  · simp [h,h.symm]
  · simp [h,show ¬G.Adj v u from fun hvu => h hvu.symm]

lemma cross_univ (A : Finset (Fin m)) : cross G A univ = vol G A := by
  unfold cross vol
  apply sum_congr rfl
  intro v hv
  exact (G.degree_eq_sum_if_adj (R := ℝ) v).symm

lemma cross_add_compl (A B : Finset (Fin m)) :
    cross G A B + cross G A Bᶜ = vol G A := by
  rw [← cross_univ A]
  unfold cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  exact sum_add_sum_compl B _

lemma cross_union_left {A B : Finset (Fin m)} (hd : Disjoint A B)
    (C : Finset (Fin m)) : cross G (A ∪ B) C = cross G A C + cross G B C := by
  exact sum_union hd

lemma cross_union_right (A : Finset (Fin m)) {B C : Finset (Fin m)}
    (hd : Disjoint B C) : cross G A (B ∪ C) = cross G A B + cross G A C := by
  rw [cross_symm, cross_union_left hd, cross_symm B A, cross_symm C A]

lemma cross_same_side {i : Fin 2} {A B : Finset (Fin m)}
    (ha : A ⊆ side c i) (hb : B ⊆ side c i) : cross G A B = 0 := by
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  have hiu : c u = i := (mem_filter.mp (ha hu)).2
  have hiv : c v = i := (mem_filter.mp (hb hv)).2
  exact if_neg fun huv => (c.valid huv) (hiu.trans hiv.symm)

lemma side_disjoint {i j : Fin 2} (hij : i ≠ j)
    {A B : Finset (Fin m)} (ha : A ⊆ side c i) (hb : B ⊆ side c j) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  exact hij (((mem_filter.mp (ha hvA)).2).symm.trans (mem_filter.mp (hb hvB)).2)

lemma cross_compl_le {D C : Finset (Fin m)} {K : ℕ}
    (hout : ∀ v ∈ D, (G.neighborFinset v \ C).card ≤ K) :
    cross G D Cᶜ ≤ (K : ℝ) * D.card := by
  have hf (v : Fin m) :
      (∑ u ∈ Cᶜ, if G.Adj v u then (1 : ℝ) else 0) =
      ((G.neighborFinset v \ C).card : ℝ) := by
    have he : Cᶜ.filter (G.Adj v) = G.neighborFinset v \ C := by
      ext u
      simp only [mem_filter, mem_compl, Finset.mem_sdiff, mem_neighborFinset]
      tauto
    rw [← he]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  unfold cross
  simp_rw [hf]
  calc
    _ ≤ ∑ _v ∈ D, (K : ℝ) := sum_le_sum fun v hv => by exact_mod_cast hout v hv
    _ = (K : ℝ) * D.card := by simp [mul_comm]

/-- Host.cut 中的无向边集合由相应有向边集合满射覆盖。 -/
lemma boundary_le_cross (U : Finset (Fin m)) :
    ({e ∈ G.edgeSet | ∃ u v : Fin m, u ∈ U ∧ v ∉ U ∧ e = s(u,v)}.ncard : ℝ) ≤
      cross G U Uᶜ := by
  classical
  let P : Finset (Fin m × Fin m) :=
    (U.product Uᶜ).filter fun uv => G.Adj uv.1 uv.2
  have he : {e ∈ G.edgeSet | ∃ u v : Fin m, u ∈ U ∧ v ∉ U ∧ e = s(u,v)} =
      (↑(P.image fun uv => s(uv.1, uv.2)) : Set (Sym2 (Fin m))) := by
    ext e
    constructor
    · rintro ⟨he, u, v, hu, hv, rfl⟩
      exact mem_image.mpr ⟨(u,v), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu, mem_compl.mpr hv⟩, he⟩, rfl⟩
    · intro he
      rcases mem_image.mp he with ⟨⟨u,v⟩, huv, rfl⟩
      rcases mem_filter.mp huv with ⟨huv, hG⟩
      rcases mem_product.mp huv with ⟨hu, hv⟩
      exact ⟨hG, u, v, hu, mem_compl.mp hv, rfl⟩
  have hp : (P.card : ℝ) = cross G U Uᶜ := by
    simp only [P, cross, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_product U Uᶜ (fun x : Fin m × Fin m => if G.Adj x.1 x.2 then (1:ℝ) else 0)
  rw [he, Set.ncard_coe_finset, ← hp]
  exact_mod_cast card_image_le

/-- 两个异色集合合并后的边界公式。 -/
lemma union_boundary_identity {i j : Fin 2} (hij : i ≠ j)
    {D C : Finset (Fin m)} (hd : D ⊆ side c i) (hc : C ⊆ side c j) :
    cross G (D ∪ C) (D ∪ C)ᶜ = vol G C - vol G D + 2 * cross G D Cᶜ := by
  have hdis := side_disjoint hij hd hc
  have hvol : vol G (D ∪ C) = vol G D + vol G C := by
    exact sum_union hdis
  have hii : cross G (D ∪ C) (D ∪ C) = 2 * cross G D C := by
    rw [cross_union_left hdis, cross_union_right D hdis, cross_union_right C hdis,
      cross_same_side hd hd, cross_same_side hc hc, cross_symm C D]
    ring
  have hwhole := cross_add_compl (G := G) (D ∪ C) (D ∪ C)
  have hleft := cross_add_compl (G := G) D C
  rw [hvol, hii] at hwhole
  linarith

lemma host_pos (h : Host G c L) : 0 < L ∧ 0 < m := by
  have hl : 0 < L := by have := h.large; omega
  exact ⟨hl, lt_of_lt_of_le (pow_pos hl 500) h.size⟩

lemma degree_average_bounds (h : Host G c L) (v : Fin m) :
    (2 * (G.edgeSet.ncard : ℝ) / m) / 100 ≤ (G.degree v : ℝ) ∧
    (G.degree v : ℝ) ≤ 100 * (2 * (G.edgeSet.ncard : ℝ) / m) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (host_pos h).2
  have hsum1 : vol G univ ≤ (m : ℝ) * (100 * G.degree v) := by
    calc
      _ ≤ ∑ _u : Fin m, (100 : ℝ) * G.degree v := by
        apply sum_le_sum
        intro u hu
        exact_mod_cast h.reg u v
      _ = _ := by simp
  have hsum2 : (m : ℝ) * G.degree v ≤ 100 * vol G univ := by
    calc
      _ = ∑ _u : Fin m, (G.degree v : ℝ) := by simp
      _ ≤ ∑ u : Fin m, (100 : ℝ) * G.degree u := by
        apply sum_le_sum
        intro u hu
        exact_mod_cast h.reg v u
      _ = _ := by rw [vol, mul_sum]
  rw [vol_univ] at hsum1 hsum2
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    apply (div_le_iff₀ hm).mpr
    nlinarith
  · have hdiv : (G.degree v : ℝ) ≤ (100 * (2 * (G.edgeSet.ncard : ℝ))) / m := by
      apply (le_div_iff₀ hm).mpr
      nlinarith
    convert hdiv using 1 <;> ring

lemma volume_average_bounds (h : Host G c L) (A : Finset (Fin m)) :
    ((2 * (G.edgeSet.ncard : ℝ) / m) / 100) * A.card ≤ vol G A ∧
    vol G A ≤ 100 * (2 * (G.edgeSet.ncard : ℝ) / m) * A.card := by
  constructor
  · calc
      _ = ∑ _v ∈ A, (2 * (G.edgeSet.ncard : ℝ) / m) / 100 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => (degree_average_bounds h v).1
  · calc
      _ ≤ ∑ _v ∈ A, 100 * (2 * (G.edgeSet.ncard : ℝ) / m) :=
        sum_le_sum fun v _ => (degree_average_bounds h v).2
      _ = _ := by simp [mul_comm]

lemma host_cut_volume (h : Host G c L) (U : Finset (Fin m)) (hu : 2 * U.card ≤ m) :
    vol G U ≤ 1000 * (L : ℝ) * cross G U Uᶜ := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (host_pos h).1
  have hcut := (h.cut U hu).trans (boundary_le_cross U)
  have hc : (2 * (G.edgeSet.ncard : ℝ) / m) * U.card ≤
      cross G U Uᶜ * (10 * (L : ℝ)) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * L)).mp
    convert hcut using 1 <;> ring
  have hv := (volume_average_bounds h U).2
  nlinarith only [hc, hv]

/-- 体积较小的异色集合给出有效割；超过半图时自动使用补集。 -/
theorem cut_volume_alternative (h : Host G c L) {i j : Fin 2} (hij : i ≠ j)
    {D C : Finset (Fin m)} (hd : D ⊆ side c i) (hc : C ⊆ side c j) :
    min (vol G D + vol G C) (2 * (G.edgeSet.ncard : ℝ) - vol G D - vol G C) ≤
      1000 * (L : ℝ) * (vol G C - vol G D + 2 * cross G D Cᶜ) := by
  have hvol : vol G (D ∪ C) = vol G D + vol G C :=
    sum_union (side_disjoint hij hd hc)
  have hcomp : vol G (D ∪ C)ᶜ =
      2 * (G.edgeSet.ncard : ℝ) - vol G D - vol G C := by
    have hh : vol G (D ∪ C) + vol G (D ∪ C)ᶜ = vol G univ :=
      sum_add_sum_compl (D ∪ C) _
    rw [vol_univ, hvol] at hh
    linarith
  by_cases hsmall : 2 * (D ∪ C).card ≤ m
  · have hh := host_cut_volume h (D ∪ C) hsmall
    rw [hvol, union_boundary_identity hij hd hc] at hh
    exact (min_le_left _ _).trans hh
  · have hsmall' : 2 * (D ∪ C)ᶜ.card ≤ m := by
      have hh := card_add_card_compl (D ∪ C)
      simp only [Fintype.card_fin] at hh
      omega
    have hh := host_cut_volume h (D ∪ C)ᶜ hsmall'
    rw [compl_compl, cross_symm, hcomp, union_boundary_identity hij hd hc] at hh
    exact (min_le_right _ _).trans hh

lemma host_width_bounds (h : Host G c L) :
    L ≤ width m L ∧ m ≤ 2 * width m L * L^100 := by
  have hl := (host_pos h).1
  have h1 : 1 ≤ L := by omega
  have hp : 0 < L^100 := pow_pos hl _
  have hw : L ≤ width m L := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      L * L^100 = L^101 := by rw [pow_succ]; ring
      _ ≤ L^500 := pow_le_pow_right₀ h1 (by omega)
      _ ≤ m := h.size
  refine ⟨hw, ?_⟩
  have hm := Nat.div_add_mod m (L^100)
  have hr := Nat.mod_lt m hp
  change L ≤ m / L^100 at hw
  change m ≤ 2 * (m / L^100) * L^100
  have hprod := Nat.mul_le_mul_right (L^100) (h1.trans hw)
  nlinarith

lemma host_edges_pos (h : Host G c L) : (0 : ℝ) < G.edgeSet.ncard := by
  have hm := (host_pos h).2
  let v : Fin m := ⟨0, hm⟩
  have hd : 0 < G.degree v := lt_of_lt_of_le (pow_pos (host_pos h).1 _) (h.deg v)
  have hv : (0 : ℝ) < vol G univ := by
    have hsub : ({v} : Finset (Fin m)) ⊆ univ := subset_univ _
    have hh : (G.degree v : ℝ) ≤ vol G univ := by
      simpa only [vol, sum_singleton] using vol_mono (G := G) hsub
    have hvpos : (0 : ℝ) < G.degree v := by exact_mod_cast hd
    linarith
  rw [vol_univ] at hv
  linarith

/-- 后续估计所用的幂次余量集中在此。 -/
lemma power_budget {q : ℝ} (hq : 10^12 ≤ q) :
    100 ≤ q^5 ∧ 20000 * q < q^5 ∧ 400 * q^60 ≤ q^100 ∧
    4 + 2 * q^50 ≤ q^60 ∧ 2 * q^50 * q^5 ≤ q^60 ∧
    4 * q^5 ≤ q^60 ∧ 2 * q^5 ≤ q^300 ∧ 4 ≤ q^300 := by
  have h1 : 1 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hpow (n : ℕ) (hn : 1 ≤ n) : q ≤ q^n := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hn
  have h5 : 100 ≤ q^5 := le_trans (by linarith) (hpow 5 (by omega))
  have h4 := hpow 4 (by omega)
  have h10 := hpow 10 (by omega)
  have h40 := hpow 40 (by omega)
  have hbig50 := hpow 50 (by omega)
  have h50 : 1 ≤ q^50 := one_le_pow₀ h1
  have h295 := hpow 295 (by omega)
  have e5 : q^5 = q^4 * q := by rw [pow_succ]
  have e60 : q^60 = q^50 * q^10 := by rw [← pow_add]
  have e100 : q^100 = q^60 * q^40 := by rw [← pow_add]
  have e10 : q^10 = q^5 * q^5 := by rw [← pow_add]
  have e300 : q^300 = q^5 * q^295 := by rw [← pow_add]
  have h60 : 4 + 2 * q^50 ≤ q^60 := by
    rw [e60]
    nlinarith [mul_nonneg (show 0 ≤ q^10 - 6 by linarith) (show 0 ≤ q^50 by positivity)]
  have h60' : 2 * q^50 * q^5 ≤ q^60 := by
    rw [e60, e10]
    nlinarith [mul_nonneg (show 0 ≤ q^5 - 2 by linarith)
      (show 0 ≤ q^50 * q^5 by positivity)]
  refine ⟨h5, ?_, ?_, h60, h60', ?_, ?_, ?_⟩
  · rw [e5]
    nlinarith [mul_pos hp (show 0 < q^4 - 20000 by linarith)]
  · rw [e100]
    nlinarith [mul_nonneg (show 0 ≤ q^40 - 400 by linarith) (show 0 ≤ q^60 by positivity)]
  · nlinarith [mul_nonneg (show 0 ≤ q^50 - 2 by linarith) (show 0 ≤ q^5 by positivity)]
  · rw [e300]
    nlinarith [mul_nonneg (show 0 ≤ q^295 - 2 by linarith) (show 0 ≤ q^5 by positivity)]
  · exact le_trans (by linarith : 4 ≤ q) (hpow 300 (by omega))

set_option maxHeartbeats 1200000 in
/-- 割边矛盾的纯实数部分。所有参数都是归一化后的体积或基数。 -/
lemma numerical_contradiction {q t w a b d r : ℝ}
    (hq : 0 < q) (ht : 100 ≤ t) (htq : 20000 * q < t)
    (hw : 100 ≤ w) (ha : 0 < a) (has : 2 * a ≤ w + 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hupper : b * (t - 1) ≤ a * (t + 2))
    (hlower : a * (t - 1) ≤ d * (t + 1))
    (hr4 : 4 * r ≤ d) (hrt : 2 * t * r ≤ d) (hdr : d ≤ b + r)
    (hcut : min (d + b) (2 * w - d - b) ≤ 1000 * q * (b - d + 2 * r)) : False := by
  have hb' : 10 * b ≤ 11 * a := by
    have hh : (10 * b - 11 * a) * (t - 1) ≤ 0 := by
      nlinarith only [hupper, mul_nonneg ha.le (show 0 ≤ t - 31 by linarith)]
    exact le_of_sub_nonpos (nonpos_of_mul_nonpos_left hh (by linarith : 0 < t - 1))
  have hd' : d ≤ 2 * a := by linarith
  have hdlo : a ≤ 2 * d := by
    have hh : (a - 2 * d) * (t + 1) ≤ 0 := by
      nlinarith only [hlower, mul_nonneg ha.le (show 0 ≤ t - 3 by linarith)]
    exact le_of_sub_nonpos (nonpos_of_mul_nonpos_left hh (by linarith : 0 < t + 1))
  have hbw : 5 * b ≤ 3 * w := by linarith
  have hmin : a / 2 ≤ min (d + b) (2 * w - d - b) := by
    apply le_min
    · linarith
    · linarith
  have hbd : (b - d + 2 * r) * t ≤ 10 * a := by
    nlinarith only [hupper, hlower, hrt, hb', hd', ha]
  have hc : a / 2 ≤ 1000 * q * (b - d + 2 * r) := hmin.trans hcut
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ t by linarith)
  have hbd' := mul_le_mul_of_nonneg_left hbd (show 0 ≤ 1000 * q by positivity)
  nlinarith only [hc', hbd', mul_pos ha (show 0 < t - 20000 * q by linarith)]

set_option maxHeartbeats 1200000 in
lemma cloud_mass_lower (h : Host G c L) {X : Finset (Fin m)}
    (hx : L^200 * X.card ≤ (cloud G X).card) :
    (L : ℝ)^100 * X.card ≤
      100 * (((width m L : ℝ) / (G.edgeSet.ncard : ℝ)) * vol G (cloud G X)) := by
  let E : ℝ := G.edgeSet.ncard
  let W : ℝ := width m L
  let V : ℝ := vol G (cloud G X)
  let M : ℝ := m
  let Q : ℝ := (L : ℝ)^100
  let mu : ℝ := (W / E) * V
  have he : 0 < E := host_edges_pos h
  have hm : 0 < M := by dsimp [M]; exact_mod_cast (host_pos h).2
  have hq : 0 < Q := by dsimp [Q]; exact pow_pos (by exact_mod_cast (host_pos h).1) _
  have hv : 0 ≤ V := vol_nonneg _
  have hwm : M ≤ 2 * W * Q := by dsimp [M, W, Q]; exact_mod_cast (host_width_bounds h).2
  have hvol := (volume_average_bounds h (cloud G X)).1
  have hv' : (2 * E * (cloud G X).card) / (100 * M) ≤ V := by
    convert hvol using 1 <;> dsimp [E, M, V] <;> ring
  have hv'' := (div_le_iff₀ (show 0 < 100 * M by positivity)).mp hv'
  have hmuv : mu * E = W * V := by
    dsimp [mu]
    field_simp [ne_of_gt he]
  have hprod := mul_le_mul_of_nonneg_right hwm (show 0 ≤ 100 * V by positivity)
  have hmuv' := congrArg (fun z : ℝ => 200 * Q * z) hmuv
  have hcard : ((cloud G X).card : ℝ) ≤ 100 * Q * mu := by
    apply (mul_le_mul_iff_right₀ he).mp
    nlinarith only [hv'', hprod, hmuv']
  have hx' : Q * Q * (X.card : ℝ) ≤ (cloud G X).card := by
    have hxR : (L : ℝ)^200 * X.card ≤ (cloud G X).card := by exact_mod_cast hx
    have hQQ : Q * Q = (L : ℝ)^200 := by dsimp [Q]; rw [← pow_add]
    simpa only [hQQ] using hxR
  change Q * (X.card : ℝ) ≤ 100 * mu
  apply (mul_le_mul_iff_left₀ hq).mp
  nlinarith only [hx', hcard]

set_option maxHeartbeats 1800000 in
theorem small_hall (h : Host G c L) (hf : AllowFour F)
    {i j : Fin 2} {S T A : Finset (Fin m)} (hij : i ≠ j)
    (hs : Layer G c L i S) (ht : Layer G c L j T)
    (hAS : A ⊆ S) (hApos : 0 < A.card) (hAsmall : 2 * A.card ≤ S.card + 1) :
    A.card ≤ (nbr G F T A).card := by
  classical
  by_contra hbad
  have hbad' : (nbr G F T A).card < A.card := by omega
  have hLpos := (host_pos h).1
  have hLone : 1 ≤ L := by omega
  obtain ⟨X, hXA, hXcloud, hXmax, hXout⟩ := maximal_cloud (G := G) A (L^200)
  have hXnon : X.Nonempty := maximal_cloud_nonempty (card_pos.mp hApos)
    (fun v _ => (pow_le_pow_right₀ hLone (by omega : 200 ≤ 500)).trans (h.deg v)) hXmax
  let C := cloud G X
  let D := test G L X true ∩ side c i
  have hCside : C ⊆ side c j := cloud_subset_side hij (hXA.trans (hAS.trans hs.1))
  have hDside : D ⊆ side c i := inter_subset_right
  let q : ℝ := L
  let w : ℝ := width m L
  let E : ℝ := G.edgeSet.ncard
  let k : ℝ := w / E
  let a : ℝ := A.card
  let x : ℝ := X.card
  let b : ℝ := k * vol G C
  let d : ℝ := k * vol G D
  let r : ℝ := k * cross G D Cᶜ
  let t : ℝ := q^5
  let z : ℝ := q^60
  let u : ℝ := q^50
  have hq : 0 < q := by dsimp [q]; exact_mod_cast hLpos
  have hqlarge : 10^12 ≤ q := by dsimp [q]; exact_mod_cast h.large
  obtain ⟨ht100, htq, h100, hz, huzt, hzt, hr300, hr4⟩ := power_budget hqlarge
  have htpos : 0 < t := by dsimp [t]; positivity
  have hw100 : 100 ≤ w := by
    have hh := (host_width_bounds h).1
    have hh' : L ≤ width m L := hh
    have hLn : 100 ≤ L := by have := h.large; omega
    dsimp [w]
    exact_mod_cast hLn.trans hh'
  have he : 0 < E := host_edges_pos h
  have hk : 0 < k := div_pos (by linarith) he
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hApos
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.succ_le_iff.mpr hXnon.card_pos)
  have hb : 0 ≤ b := mul_nonneg hk.le (vol_nonneg C)
  have hd : 0 ≤ d := mul_nonneg hk.le (vol_nonneg D)
  have hr : 0 ≤ r := mul_nonneg hk.le (cross_nonneg D Cᶜ)
  have has : 2 * a ≤ w + 1 := by
    have hh := hAsmall
    rw [hs.2.1] at hh
    dsimp [a, w]
    exact_mod_cast hh
  have hmass (Y : Finset (Fin m)) :
      (width m L : ℝ) * vol G Y / (G.edgeSet.ncard : ℝ) = k * vol G Y := by
    dsimp [k, w, E]
    ring
  have hc_lower : b ≤ a + 4 * x + b / t + u * (x + 1) := by
    have hh := cloud_layer_lower hij (hXA.trans (hAS.trans hs.1)) ht
    rw [hmass] at hh
    have hsample : ((T ∩ C).card : ℝ) ≤ a + 4 * x := by
      have hh' := (cloud_sample_card_le (G := G) hf hXA (T := T)).trans
        (Nat.add_le_add_right hbad'.le (4 * X.card))
      dsimp [C, a, x]
      exact_mod_cast hh'
    change b ≤ ((T ∩ C).card : ℝ) + b / t + u * (x + 1) at hh
    linarith only [hh, hsample]
  have hmass0 : q^100 * x ≤ 100 * b := cloud_mass_lower h hXcloud
  have hmass1 : 4 * z * x ≤ b := by
    have hh := mul_le_mul_of_nonneg_right h100 (show 0 ≤ x by linarith)
    change 400 * z * x ≤ q^100 * x at hh
    linarith only [hh, hmass0]
  have hhalf : b / t ≤ b / 2 := by
    apply div_le_div_of_nonneg_left hb (by norm_num)
    exact le_trans (by norm_num) ht100
  have herror0 : 4 * x + u * (x + 1) ≤ z * x := by
    change 4 + 2 * u ≤ z at hz
    have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ x by linarith)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hux := mul_le_mul_of_nonneg_left hx hu
    nlinarith only [hh, hux]
  have hxsmall : z * x ≤ a := by linarith only [hc_lower, hhalf, herror0, hmass1]
  have herr : (u * (x + 1)) * t ≤ a := by
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hh := mul_le_mul_of_nonneg_right huzt (show 0 ≤ x by linarith)
    change (2 * u * t) * x ≤ z * x at hh
    have hh' := mul_le_mul_of_nonneg_right (show x + 1 ≤ 2 * x by linarith)
      (show 0 ≤ u * t by positivity)
    nlinarith only [hh, hh', hxsmall]
  have hforbid : (4 * x) * t ≤ a := by
    have hh := mul_le_mul_of_nonneg_right hzt (show 0 ≤ x by linarith)
    change (4 * t) * x ≤ z * x at hh
    nlinarith only [hh, hxsmall]
  have hupper : b * (t - 1) ≤ a * (t + 2) := by
    have hh := mul_le_mul_of_nonneg_right hc_lower htpos.le
    have hcancel : b / t * t = b := div_mul_cancel₀ _ (ne_of_gt htpos)
    nlinarith only [hh, hcancel, herr, hforbid]
  have hlower : a * (t - 1) ≤ d * (t + 1) := by
    have hh := test_layer_upper hs hAS hXout
    rw [hmass] at hh
    change a ≤ d + d / t + u * (x + 1) at hh
    have hh' := mul_le_mul_of_nonneg_right hh htpos.le
    have hcancel : d / t * t = d := div_mul_cancel₀ _ (ne_of_gt htpos)
    nlinarith only [hh', hcancel, herr]
  have hescape : q^300 * cross G D Cᶜ ≤ vol G D := by
    have hout : ∀ v ∈ D, (G.neighborFinset v \ C).card ≤ L^200 := by
      intro v hv
      have hh := (mem_inter.mp hv).1
      simpa only [test, if_true, mem_filter, mem_univ, true_and] using hh
    have hh := cross_compl_le hout
    have hdegD : q^500 * (D.card : ℝ) ≤ vol G D := by
      calc
        _ = ∑ _v ∈ D, q^500 := by simp [mul_comm]
        _ ≤ _ := by
          apply sum_le_sum
          intro v hv
          dsimp [q]
          exact_mod_cast h.deg v
    have hh' : cross G D Cᶜ ≤ q^200 * D.card := by dsimp [q]; exact_mod_cast hh
    have hh'' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ q^300 by positivity)
    have heq : q^300 * (q^200 * (D.card : ℝ)) = q^500 * D.card := by
      rw [← mul_assoc, ← pow_add]
    rw [heq] at hh''
    exact hh''.trans hdegD
  have her : q^300 * r ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hescape hk.le
    dsimp only [r, d]
    nlinarith only [hh]
  have hrsmall : 4 * r ≤ d := by
    exact (mul_le_mul_of_nonneg_right hr4 hr).trans her
  have hrtime : 2 * t * r ≤ d := by
    exact (mul_le_mul_of_nonneg_right hr300 hr).trans her
  have hdr : d ≤ b + r := by
    have hDC := cross_add_compl (G := G) D C
    have hCD := cross_add_compl (G := G) C D
    have hnon := cross_nonneg (G := G) C Dᶜ
    rw [cross_symm C D] at hCD
    have hh : vol G D ≤ vol G C + cross G D Cᶜ := by linarith only [hDC, hCD, hnon]
    have hh' := mul_le_mul_of_nonneg_left hh hk.le
    change k * vol G D ≤ k * (vol G C + cross G D Cᶜ) at hh'
    dsimp only [b, d, r]
    linarith only [hh']
  have hcut : min (d + b) (2 * w - d - b) ≤ 1000 * q * (b - d + 2 * r) := by
    have hh := mul_le_mul_of_nonneg_left (cut_volume_alternative h hij hDside hCside) hk.le
    rw [mul_min_of_nonneg _ _ hk.le] at hh
    have hkE : k * E = w := div_mul_cancel₀ _ (ne_of_gt he)
    have hleft : k * (vol G D + vol G C) = d + b := by dsimp [d, b]; ring
    have hright : k * (2 * (G.edgeSet.ncard : ℝ) - vol G D - vol G C) =
        2 * w - d - b := by
      change k * (2 * E - vol G D - vol G C) = 2 * w - d - b
      dsimp only [d, b]
      nlinarith only [hkE]
    rw [hleft, hright] at hh
    have hR : k * (1000 * (L : ℝ) * (vol G C - vol G D + 2 * cross G D Cᶜ)) =
        1000 * q * (b - d + 2 * r) := by
      dsimp only [b, d, r, q]
      ring
    rw [hR] at hh
    exact hh
  exact numerical_contradiction hq ht100 htq hw100 ha has hb hd hr
    hupper hlower hrsmall hrtime hdr hcut

end HallAux

theorem layer_match {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) {F : SimpleGraph (Fin m)} (hf : AllowFour F)
    {i j : Fin 2} {S T : Finset (Fin m)} (hij : i ≠ j)
    (hs : Layer G c L i S) (ht : Layer G c L j T) :
    ∃ e : S ≃ T, ∀ v : S, G.Adj v (e v) ∧ ¬F.Adj v (e v) := by
  apply HallAux.match_of_small_hall (hs.2.1.trans ht.2.1.symm)
  · intro A hA hpos hsmall
    exact HallAux.small_hall h hf hij hs ht hA hpos hsmall
  · intro A hA hpos hsmall
    exact HallAux.small_hall h hf hij.symm ht hs hA hpos hsmall
end
end Twin

namespace Twin
open Finset SimpleGraph

private theorem pad_layers {m L : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {c : G.Coloring (Fin 2)}
    (hm : MatchOK G c L) {F : SimpleGraph (Fin m)} (hf : AllowFour F)
    {I : Type} [Fintype I] [DecidableEq I]
    (X Y : I → Finset (Fin m))
    (hx : ∀ t, Layer G c L 0 (X t)) (hy : ∀ t, Layer G c L 1 (Y t))
    (hxx : ∀ t u, t ≠ u → Disjoint (X t) (X u))
    (hyy : ∀ t u, t ≠ u → Disjoint (Y t) (Y u))
    {R : Finset (Fin m)} (hr : Layer G c L 1 R) (U : Finset I) :
    ∀ {S : Finset (Fin m)}, Layer G c L 0 S →
    ∃ (e : S ≃ R) (p : S → List (Fin m)),
      (∀ i, (p i).Nodup) ∧
      (∀ i j, i ≠ j → (p i).Disjoint (p j)) ∧
      (∀ v, (∃ t ∈ U, v ∈ X t ∨ v ∈ Y t) ↔ ∃ i, v ∈ p i) ∧
      (∀ i : S, ((i : Fin m) :: (p i ++ [(e i : Fin m)])).IsChain
        (fun x y => G.Adj x y ∧ ¬F.Adj x y)) := by
  classical
  have hxy : ∀ t u v, v ∈ X t → v ∈ Y u → False := by
    intro t u v hvx hvy
    have h0 := (hx t).1 hvx
    have h1 := (hy u).1 hvy
    simp only [side, mem_filter, mem_univ, true_and] at h0 h1
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact (by decide : (0 : Fin 2) ≠ 1) this
  induction U using Finset.induction_on with
  | empty =>
      intro S hs
      obtain ⟨e, he⟩ := hm hf (by decide : (0 : Fin 2) ≠ 1) hs hr
      refine ⟨e, fun _ => [], ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · intro i
        simpa using he i
  | @insert a U ha ih =>
      intro S hs
      obtain ⟨e₁, he₁⟩ := hm hf (by decide : (0 : Fin 2) ≠ 1) hs (hy a)
      obtain ⟨e₂, he₂⟩ := hm hf (by decide : (1 : Fin 2) ≠ 0) (hy a) (hx a)
      obtain ⟨e₃, q, hqn, hqd, hqc, hqchain⟩ := ih (hx a)
      let ey : S ≃ Y a := e₁
      let ex : S ≃ X a := e₁.trans e₂
      have yq : ∀ (v : Y a) (z : X a), (v : Fin m) ∉ q z := by
        intro v z hv
        obtain ⟨t, ht, htv⟩ := (hqc v).2 ⟨z, hv⟩
        rcases htv with hvx | hvy
        · exact hxy t a v hvx v.property
        · exact Finset.disjoint_left.mp (hyy a t (by intro h; subst t; exact ha ht))
            v.property hvy
      have xq : ∀ (v z : X a), (v : Fin m) ∉ q z := by
        intro v z hv
        obtain ⟨t, ht, htv⟩ := (hqc v).2 ⟨z, hv⟩
        rcases htv with hvx | hvy
        · exact Finset.disjoint_left.mp (hxx a t (by intro h; subst t; exact ha ht))
            v.property hvx
        · exact hxy a t v v.property hvy
      have yx : ∀ (v : Y a) (z : X a), (v : Fin m) ≠ (z : Fin m) := by
        intro v z heq
        exact hxy a a v (heq.symm ▸ z.property) v.property
      refine ⟨ex.trans e₃, fun i => (ey i : Fin m) :: (ex i : Fin m) :: q (ex i),
        ?_, ?_, ?_, ?_⟩
      · intro i
        simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨yx (ey i) (ex i), yq (ey i) (ex i)⟩, xq (ex i) (ex i), hqn (ex i)⟩
      · intro i j hij
        apply List.disjoint_left.mpr
        intro v hv hw
        simp only [List.mem_cons] at hv hw
        rcases hv with hv | hv | hv <;> rcases hw with hw | hw | hw
        · exact hij (ey.injective (Subtype.ext (hv.symm.trans hw)))
        · exact yx (ey i) (ex j) (hv.symm.trans hw)
        · exact yq (ey i) (ex j) (hv ▸ hw)
        · exact yx (ey j) (ex i) (hw.symm.trans hv)
        · exact hij (ex.injective (Subtype.ext (hv.symm.trans hw)))
        · exact xq (ex i) (ex j) (hv ▸ hw)
        · exact yq (ey j) (ex i) (hw ▸ hv)
        · exact xq (ex j) (ex i) (hw ▸ hv)
        · exact List.disjoint_left.mp (hqd (ex i) (ex j)
            (fun heq => hij (ex.injective heq))) hv hw
      · intro v
        constructor
        · rintro ⟨t, ht, hv⟩
          rcases mem_insert.mp ht with rfl | ht
          · rcases hv with hv | hv
            · obtain ⟨i, hi⟩ := ex.surjective ⟨v, hv⟩
              refine ⟨i, ?_⟩
              simp only [List.mem_cons]
              exact Or.inr (Or.inl (congrArg Subtype.val hi).symm)
            · obtain ⟨i, hi⟩ := ey.surjective ⟨v, hv⟩
              refine ⟨i, ?_⟩
              simp only [List.mem_cons]
              exact Or.inl (congrArg Subtype.val hi).symm
          · obtain ⟨z, hz⟩ := (hqc v).1 ⟨t, ht, hv⟩
            obtain ⟨i, rfl⟩ := ex.surjective z
            exact ⟨i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)⟩
        · rintro ⟨i, hv⟩
          simp only [List.mem_cons] at hv
          rcases hv with rfl | rfl | hv
          · exact ⟨a, mem_insert_self _ _, Or.inr (ey i).property⟩
          · exact ⟨a, mem_insert_self _ _, Or.inl (ex i).property⟩
          · obtain ⟨t, ht, htv⟩ := (hqc v).2 ⟨ex i, hv⟩
            exact ⟨t, mem_insert_of_mem ht, htv⟩
      · intro i
        simp only [List.cons_append, List.isChain_cons_cons]
        exact ⟨he₁ i, he₂ (e₁ i), hqchain (ex i)⟩

private noncomputable def pad_image_equiv {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) : A ≃ (univ.image f : Finset B) :=
  Equiv.ofBijective (fun a => ⟨f a, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩) (by
    constructor
    · intro a b hab
      exact hf (congrArg Subtype.val hab)
    · intro b
      obtain ⟨a, _, ha⟩ := mem_image.mp b.property
      exact ⟨a, Subtype.ext ha⟩)

theorem pad {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} (h : Host G c L) (hm : MatchOK G c L)
    {D X Y : Finset (Fin m)} (d : Frame G c L D)
    (hx : Batch G c L 0 X) (hy : Batch G c L 1 Y)
    (hd : Disjoint D (X ∪ Y)) {F : SimpleGraph (Fin m)} (hf : AllowFour F) :
    Pads d F (X ∪ Y) := by
  classical
  obtain ⟨xs, hxs, hxx, hX⟩ := hx
  obtain ⟨ys, hys, hyy, hY⟩ := hy
  have hri : Function.Injective d.right := by
    intro a b hab
    have he : d.p a 0 = d.p b 0 := by
      simpa only [(d.good a).1, (d.good b).1] using hab
    have hep : (a, (0 : Fin (4*L+1+1))) = (b, 0) := d.inj he
    exact congrArg Prod.fst hep
  have hli : Function.Injective d.left := by
    intro a b hab
    have he : d.p (d.σ.symm a) (Fin.last (4*L+1)) =
        d.p (d.σ.symm b) (Fin.last (4*L+1)) := by
      simpa only [(d.good (d.σ.symm a)).2.1, (d.good (d.σ.symm b)).2.1,
        d.σ.apply_symm_apply] using hab
    have hep : (d.σ.symm a, Fin.last (4*L+1)) =
        (d.σ.symm b, Fin.last (4*L+1)) := d.inj he
    exact d.σ.symm.injective (congrArg Prod.fst hep)
  let el := pad_image_equiv (fun i : Fin (width m L) => d.left (.inl i))
    (fun _ _ he => Sum.inl.inj (hli he))
  let er := pad_image_equiv (fun i : Fin (width m L) => d.right (.inl i))
    (fun _ _ he => Sum.inl.inj (hri he))
  obtain ⟨e, p, hpn, hpd, hpc, hpchain⟩ :=
    pad_layers hm hf xs ys hxs hys hxx hyy d.rightLayer univ d.leftLayer
  refine ⟨(el.trans e).trans er.symm, fun i => p (el i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hpn (el i)
  · intro i j hij
    exact hpd (el i) (el j) (fun heq => hij (el.injective heq))
  · intro v
    have hc : v ∈ X ∪ Y ↔ ∃ t ∈ (univ : Finset (Fin (count L))),
        v ∈ xs t ∨ v ∈ ys t := by
      rw [← hX, ← hY]
      simp only [mem_union, mem_biUnion, mem_univ, true_and, exists_or]
    rw [hc, hpc]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨i, rfl⟩ := el.surjective s
      exact ⟨i, hs⟩
    · rintro ⟨i, hi⟩
      exact ⟨el i, hi⟩
  · intro i
    have hend : d.right (.inl (er.symm (e (el i)))) = (e (el i) : Fin m) :=
      congrArg Subtype.val (er.apply_symm_apply (e (el i)))
    change (d.left (.inl i) :: (p (el i) ++
      [d.right (.inl (er.symm (e (el i))))])).IsChain _
    rw [hend]
    exact hpchain (el i)

end Twin

namespace Twin
open SimpleGraph

-- 沿索引链拼接各段，保留段末与下一段首点的重合。
private theorem tour_splice {I V : Type*} (f : I → I) (a : I → V)
    (p : I → List V) (R : V → V → Prop)
    (hp : ∀ i, (a i :: (p i ++ [a (f i)])).IsChain R)
    (l : List I) (z : I)
    (hl : (l ++ [z]).IsChain (fun i j => f i = j)) :
    (l.flatMap (fun i => a i :: p i) ++ [a z]).IsChain R := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases l with
    | nil =>
      have hi : f i = z := by simpa using hl
      simpa [hi] using hp i
    | cons j l =>
      have hij : f i = j := hl.rel
      have ht := ih hl.of_cons
      have hi : ((a i :: p i) ++ [a j]).IsChain R := by
        simpa [hij] using hp i
      have ht' : ([a j] ++ (p j ++
          (l.flatMap (fun i => a i :: p i) ++ [a z]))).IsChain R := by
        simpa [List.append_assoc] using ht
      simpa [List.append_assoc] using hi.append_overlap ht' (by simp)

-- 单轨道条件给出从任一点出发的完整有限轨道。
private theorem tour_index {I : Type} [Fintype I] [Nonempty I]
    (f : I → I) (hf : Function.Injective f) (ho : OneOrbit f) :
    ∃ (x : I) (l : List I), l.Nodup ∧ (∀ i, i ∈ l) ∧
      (∃ t, l = x :: t) ∧ (l ++ [x]).IsChain (fun i j => f i = j) := by
  classical
  let x : I := Classical.choice inferInstance
  let l := (List.range (Function.minimalPeriod f x)).map (fun n => f^[n] x)
  have hsame : ∀ y, Function.periodicOrbit f y = Function.periodicOrbit f x := by
    intro y
    exact ho (fun y => Function.periodicOrbit f y = Function.periodicOrbit f x)
      (fun y => by rw [Function.periodicOrbit_apply_eq (hf.mem_periodicPts y)]) x y rfl
  refine ⟨x, l, ?_, ?_, ?_, ?_⟩
  · exact Function.nodup_periodicOrbit (f := f) (x := x)
  · intro i
    have hi := Function.self_mem_periodicOrbit (hf.mem_periodicPts i)
    rw [hsame i] at hi
    exact hi
  · have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    refine ⟨(List.range n).map (fun k => f^[k+1] x), ?_⟩
    simp [l, hn, List.range_succ_eq_map, List.map_map, Function.comp_def]
  · have hc : ((List.range (Function.minimalPeriod f x + 1)).map
        (fun n => f^[n] x)).IsChain (fun i j => f i = j) := by
      rw [List.isChain_map, List.isChain_range_succ]
      intro n hn
      exact (Function.iterate_succ_apply' f n x).symm
    simpa [l, List.range_succ, List.map_append, Function.iterate_minimalPeriod] using hc

-- 用明确的支撑列表构造闭合游走，并由无重点与长度下界判定为环。
private theorem tour_cycle {V : Type*} [DecidableEq V] (K : SimpleGraph V)
    (x : V) (t : List V) (hn : (x :: t).Nodup) (hlen : 3 ≤ (x :: t).length)
    (hc : (x :: (t ++ [x])).IsChain K.Adj) :
    ∃ q : K.Walk x x, q.IsCycle ∧ q.support = x :: (t ++ [x]) := by
  let w := SimpleGraph.Walk.ofSupport (x :: (t ++ [x])) (by simp) hc
  have hwhead : (x :: (t ++ [x])).head (by simp) = x := by simp
  have hwlast : (x :: (t ++ [x])).getLast (by simp) = x := by simp
  let q : K.Walk x x := w.copy hwhead hwlast
  have hq : q.support = x :: (t ++ [x]) := by
    exact (Walk.support_copy w hwhead hwlast).trans (Walk.support_ofSupport _ hc)
  have hqlen : 3 ≤ q.length := by
    have hh := q.length_support
    rw [hq] at hh
    simp only [List.length_cons, List.length_append, List.length_singleton] at hh hlen
    omega
  refine ⟨q, ?_, hq⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, hqlen⟩
  have hnot : ¬ q.Nil := by
    rw [SimpleGraph.Walk.nil_iff_length_eq]
    omega
  rw [SimpleGraph.Walk.support_tail_of_not_nil q hnot, hq]
  simp only [List.tail_cons]
  apply List.nodup_append_comm.mpr
  simpa using hn

end Twin

theorem Twin.tour {m : ℕ} (G : SimpleGraph (Fin m)) : Twin.TourOK G := by
  classical
  intro I _ _ f hf ho H U hU a p hn hd hcover hchain
  obtain ⟨x, l, hln, hlcover, ⟨s, hs⟩, hlchain⟩ := Twin.tour_index f hf ho
  let b : I → List (Fin m) := fun i => a i :: p i
  have hbn : (l.flatMap b).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi => hn i, ?_⟩
    exact hln.imp (fun {i j} hij => hd i j hij)
  have hbcover : ∀ v, v ∈ l.flatMap b ↔ v ∈ U := by
    intro v
    rw [hcover v, List.mem_flatMap]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hlcover i, hi⟩⟩
  let t := p x ++ s.flatMap b
  have hbt : l.flatMap b = a x :: t := by simp [hs, b, t]
  have htcard : (a x :: t).toFinset = U := by
    ext v
    simpa only [List.mem_toFinset, ← hbt] using hbcover v
  have htlen : 3 ≤ (a x :: t).length := by
    have hh := List.toFinset_card_le (a x :: t)
    rw [htcard] at hh
    exact hU.trans hh
  have htn : (a x :: t).Nodup := hbt ▸ hbn
  have htc : (a x :: (t ++ [a x])).IsChain (G ⊓ H).Adj := by
    have hh := Twin.tour_splice f a p (G ⊓ H).Adj hchain l x hlchain
    change (l.flatMap b ++ [a x]).IsChain (G ⊓ H).Adj at hh
    simpa only [hbt, List.cons_append] using hh
  obtain ⟨q, hqc, hqs⟩ := Twin.tour_cycle (G ⊓ H) (a x) t htn htlen htc
  refine ⟨a x, q.mapLe inf_le_left, hqc.mapLe inf_le_left, ?_, ?_⟩
  · rw [SimpleGraph.Walk.support_mapLe_eq_support, hqs]
    have hx : a x ∈ U := by rw [← htcard]; simp
    ext v
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
    have hv : v ∈ U ↔ v = a x ∨ v ∈ t := by
      rw [← htcard]
      simp
    rw [hv]
    tauto
  · intro v w hvw
    change (q.mapLe inf_le_left).toSubgraph.Adj v w at hvw
    have hh := (SimpleGraph.Walk.adj_toSubgraph_mapLe inf_le_left).mp hvw
    exact (q.toSubgraph.adj_sub hh).2

namespace Twin
open SimpleGraph Finset
open scoped Classical
namespace Join
variable {m L w : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)} {D W : Finset (Fin m)} {F H : SimpleGraph (Fin m)}

private theorem rot_inj {n : ℕ} (i j : Fin n)
    (h : (i.val + 1) % n = (j.val + 1) % n) : i = j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases hi : i.val + 1 = n
  · rw [hi,Nat.mod_self] at h
    by_cases hj : j.val + 1 = n
    · exact Fin.ext (by omega)
    rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)] at h
    omega
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at h
  by_cases hj : j.val + 1 = n
  · rw [hj,Nat.mod_self] at h
    omega
  rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < n)] at h
  exact Fin.ext (by omega)

private theorem flip_inj (π : Equiv.Perm (Fin w)) (b : Fin (w-1) → Bool) :
    Function.Injective (flipPins (L := L) π b) := by
  rintro (x|⟨i,j⟩) (y|⟨k,l⟩) h
  · exact congrArg Sum.inl (π.injective (Sum.inl.inj h))
  · simp [flipPins] at h
  · simp [flipPins] at h
  · simp only [flipPins,Sum.inr.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    cases hb : b i
    · simp [hb] at h; rw [h]
    · simp only [hb,if_true] at h
      rw [rot_inj j l (congrArg Fin.val h)]

private def step {I : Type} (f : I → I) (n : ℕ) (x : I × Fin (n+1)) : I × Fin (n+1) :=
  if h : x.2.val < n then (x.1, ⟨x.2.val+1,by omega⟩) else (f x.1,0)

private lemma step_inj {I : Type} {f : I → I} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (step f n) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
    simp only [step, hi, hj, ↓reduceDIte, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_zero] at h
  · have hij : i = j := Fin.ext (Nat.succ.inj h.2)
    exact Prod.ext h.1 hij
  · omega
  · omega
  · have hij : i = j := Fin.ext (show i.val = j.val by omega)
    exact Prod.ext (hf h.1) hij

private def edgesOf {I : Type} {V : Type} (p : I → V) (f : I → I) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => ∃ i, p i = x ∧ p (f i) = y)

private lemma degree_edges {I : Type} {p : I → Fin m} {f : I → I}
    (hp : Function.Injective p) (hf : Function.Injective f) (x : Fin m) :
    ((edgesOf p f).neighborSet x).ncard ≤ 2 := by
  let S : Set (Fin m) := {y | ∃ i, p i = x ∧ p (f i) = y}
  let T : Set (Fin m) := {y | ∃ i, p i = y ∧ p (f i) = x}
  have hs : S.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    rw [hp (hi.trans hj.symm)]
  have ht : T.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    rintro _ _ ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    rw [hf (hp (hi.trans hj.symm))]
  have hu : (edgesOf p f).neighborSet x ⊆ S ∪ T := fun _ h => h.2
  exact (Set.ncard_le_ncard hu).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add hs ht))

theorem hard (d : Frame G c L D) : ∃ H, Hard d H := by
  let p := Function.uncurry d.p
  let f (s : Bool) := fun x => flipPins (L := L) (Equiv.refl _) (fun _ => s) (d.σ x)
  let E (s : Bool) := edgesOf p (step (f s) (4*L+1))
  have he (x y : Fin m) (s : Bool) (h : (E s).Adj x y) : x ∈ D ∧ y ∈ D := by
    have mem (z : Pins (width m L) L × Fin (4*L+1+1)) : p z ∈ D :=
      (d.cover _).mpr ⟨_,_,rfl⟩
    rcases h.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
    · exact ⟨mem _,mem _⟩
    · exact ⟨mem _,mem _⟩
  have hd (s : Bool) (v : Fin m) : ((E s).neighborSet v).ncard ≤ 2 :=
    degree_edges d.inj (step_inj ((flip_inj _ _).comp d.σ.injective) _) v
  refine ⟨E false ⊔ E true, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [neighborSet_sup]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hd false v) (hd true v))
  · intro x y h
    exact h.elim (he x y false) (he x y true)
  · intro x i
    refine Or.inl ⟨((d.good x).2.2.1 i).ne,Or.inl ⟨(x,i.castSucc),rfl,?_⟩⟩
    simp only [p,step,Fin.val_castSucc,dif_pos i.isLt,Function.uncurry_apply_pair]
    rfl
  · intro i j s
    let y : Pins (width m L) L := .inr (i,j)
    let x := d.σ.symm y
    have h : (E s).Adj (d.left y) (d.right (flipPins (Equiv.refl _) (fun _ => s) y)) := by
      refine ⟨(d.adj i j s).ne, Or.inl ⟨(x,Fin.last _),?_,?_⟩⟩
      · exact (d.good x).2.1.trans (by simp [x])
      · have hstep : step (f s) (4*L+1) (x, Fin.last _) = (f s x,0) := by simp [step]
        rw [hstep]
        exact (d.good (f s x)).1.trans (by simp [f,x])
    cases s
    · exact Or.inl h
    · exact Or.inr h

private lemma chain_join {V : Type} {r : V → V → Prop} {n : ℕ} (p : Fin (n+1) → V)
    (hp : ∀ i : Fin n, r (p i.castSucc) (p i.succ)) (l : List V)
    (hl : (p (Fin.last n) :: l).IsChain r) : (List.ofFn p ++ l).IsChain r := by
  have h : (List.ofFn p).IsChain r :=
    List.isChain_ofFn.mpr fun i hi => hp ⟨i,by omega⟩
  rw [List.ofFn_succ', List.concat_eq_append] at h ⊢
  rw [List.append_assoc, List.singleton_append, List.isChain_split]
  exact ⟨h,hl⟩

theorem close (ht : TourOK G) (d : Frame G c L D) (hh : Hard d H)
    (hd : Disjoint D W) (hsize : 3 ≤ (D ∪ W).card)
    (hw : 0 < width m L) (hpads : Pads d F W) :
    ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ q.support.toFinset = D ∪ W ∧
      q.toSubgraph.spanningCoe ≤ H ⊔ Fᶜ := by
  obtain ⟨π,p,hn,hpair,hW,hchain⟩ := hpads
  obtain ⟨b,hb⟩ := d.sw π
  let I := Pins (width m L) L
  letI : Nonempty I := ⟨.inl ⟨0,hw⟩⟩
  let ext : I → List (Fin m) := Sum.elim p (fun _ => [])
  let l (x : I) := List.ofFn (d.p x)
  let f (x : I) := flipPins π b (d.σ x)
  let a (x : I) := d.right x
  let q (x : I) := List.ofFn (fun j : Fin (4*L+1) => d.p x j.succ) ++ ext (d.σ x)
  have eq (x : I) : a x :: q x = l x ++ ext (d.σ x) := by
    simp only [a,q,l,List.ofFn_succ,(d.good x).1,List.cons_append]
  have hmem {x : I} {v} (h : v ∈ l x) : v ∈ D := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact (d.cover _).mpr ⟨x,i,hi⟩
  have hmem' {x : I} {v} (h : v ∈ ext x) : v ∈ W := by
    rcases x with i|j
    · exact (hW _).mpr ⟨i,h⟩
    · exact False.elim (List.not_mem_nil h)
  have hdis (x y : I) : (l x).Disjoint (ext y) := by
    intro v hx hy
    exact disjoint_left.mp hd (hmem hx) (hmem' hy)
  refine ht f ((flip_inj π b).comp d.σ.injective) hb (H ⊔ Fᶜ)
    (D ∪ W) hsize a q ?_ ?_ ?_ ?_
  · intro x
    rw [eq]
    refine List.nodup_append'.mpr ⟨List.nodup_ofFn.mpr ?_,?_,hdis _ _⟩
    · intro i j hij
      have h : (x,i) = (x,j) := @d.inj (x,i) (x,j) hij
      exact congrArg Prod.snd h
    · cases d.σ x with
      | inl i => exact hn i
      | inr j => exact List.nodup_nil
  · intro x y hxy
    rw [eq,eq]
    intro v hv hw'
    rcases List.mem_append.mp hv with hv|hv <;> rcases List.mem_append.mp hw' with hv'|hv'
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv'
      have hh : (x,i) = (y,j) := @d.inj (x,i) (y,j) (hi.trans hj.symm)
      exact hxy (congrArg Prod.fst hh)
    · exact hdis _ _ hv hv'
    · exact hdis _ _ hv' hv
    · have hh : d.σ x ≠ d.σ y := d.σ.injective.ne hxy
      generalize d.σ x = i at hh hv
      generalize d.σ y = j at hh hv'
      rcases i with i|i
      · rcases j with j|j
        · exact hpair i j (fun e => hh (congrArg Sum.inl e)) hv hv'
        · exact List.not_mem_nil hv'
      · exact List.not_mem_nil hv
  · intro v
    simp only [eq, List.mem_append]
    constructor
    · intro hv
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨x,i,hi⟩ := (d.cover _).mp hv
        exact ⟨x,Or.inl (List.mem_ofFn.mpr ⟨i,hi⟩)⟩
      · obtain ⟨i,hi⟩ := (hW _).mp hv
        exact ⟨d.σ.symm (.inl i),Or.inr (by rw [Equiv.apply_symm_apply]; exact hi)⟩
    · rintro ⟨x,hx|hx⟩
      · exact mem_union_left _ (hmem hx)
      · exact mem_union_right _ (hmem' hx)
  · intro x
    rw [← List.cons_append, eq, List.append_assoc]
    apply chain_join
    · exact fun i => ⟨(d.good x).2.2.1 i,Or.inl (hh.2.2.1 x i)⟩
    rw [(d.good x).2.1]
    unfold a f
    cases d.σ x with
    | inl i =>
      apply (hchain i).imp
      intro u v e
      exact ⟨e.1,Or.inr ⟨e.1.ne,e.2⟩⟩
    | inr ij =>
      obtain ⟨i,j⟩ := ij
      exact List.isChain_cons_cons.mpr
        ⟨⟨d.adj i j (b i),Or.inl (hh.2.2.2 i j (b i))⟩,List.IsChain.singleton _⟩
end Join
end Twin

namespace Twin
open Finset SimpleGraph
open scoped Classical Sym2
variable {m L : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {c : G.Coloring (Fin 2)}

private lemma large_width (h : Host G c L) : 3 ≤ width m L := by
  have hL : 3 ≤ L := (by norm_num : 3 ≤ 10^12).trans h.large
  have hL' : 0 < L := by omega
  apply (Nat.le_div_iff_mul_le (pow_pos hL' 100)).mpr
  calc
    _ ≤ L * L^100 := Nat.mul_le_mul_right _ hL
    _ = L^101 := by ring
    _ ≤ L^500 := Nat.pow_le_pow_right hL' (by decide)
    _ ≤ m := h.size

private lemma batch_side {i : Fin 2} {S : Finset (Fin m)} (h : Batch G c L i S) :
    S ⊆ side c i := by
  obtain ⟨f,hf,_,rfl⟩ := h
  intro v hv
  obtain ⟨x,_,h⟩ := mem_biUnion.mp hv
  exact (hf x).1 h

private lemma sparse_sub {A B : Finset (Fin m)} {r : ℕ} (h : Sparse G c L r A)
    (hs : B ⊆ A) : Sparse G c L r B := by
  refine ⟨(Nat.cast_le.mpr (card_le_card hs)).trans h.1,?_⟩
  intro i X j
  exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter hs (Subset.refl _)))).trans
    (h.2 i X j)

private lemma fill_side (h : FillOK G c L) {A B : Finset (Fin m)}
    (hd : Disjoint A B) (hs : Sparse G c L 40 (A ∪ B))
    (he : ∀ i, (A ∩ side c i).card = (B ∩ side c i).card) (i : Fin 2) :
    ∃ R, Disjoint R (A ∪ B) ∧ Batch G c L i (R ∪ (A ∩ side c i)) ∧
      Batch G c L i (R ∪ (B ∩ side c i)) := by
  have hu : A ∩ side c i ∪ B ∩ side c i ⊆ A ∪ B :=
    union_subset_union inter_subset_left inter_subset_left
  obtain ⟨R,hR,hA,hB⟩ := h i _ _ inter_subset_right inter_subset_right
    (Disjoint.mono inter_subset_left inter_subset_left hd) (he i) (sparse_sub hs hu)
  have hr : R ⊆ side c i := subset_union_left.trans (batch_side hA)
  refine ⟨R,disjoint_left.mpr ?_,hA,hB⟩
  intro x hx hy
  apply disjoint_left.mp hR hx
  rw [← union_inter_distrib_right]
  exact mem_inter.mpr ⟨hy,hr hx⟩

private lemma merge_side (c : G.Coloring (Fin 2)) (A U V : Finset (Fin m)) :
    (U ∪ (A ∩ side c 0)) ∪ (V ∪ (A ∩ side c 1)) = A ∪ (U ∪ V) := by
  ext x
  have h : c x = 0 ∨ c x = 1 := by
    generalize c x = z
    fin_cases z <;> simp
  simp only [mem_union,mem_inter,side,mem_filter,mem_univ,true_and]
  tauto

private lemma walk_allow {x : Fin m} {p : G.Walk x x} (hp : p.IsCycle) :
    AllowFour p.toSubgraph.spanningCoe := by
  intro v
  change (p.toSubgraph.neighborSet v).ncard ≤ 4
  by_cases hv : v ∈ p.support
  · rw [hp.ncard_neighborSet_toSubgraph_eq_two hv]
    decide
  have hem : p.toSubgraph.neighborSet v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun w hw => hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw))
  simp [hem]

theorem twins (h : Host G c L) (ht : TourOK G) (hm : MatchOK G c L)
    (hf : FillOK G c L) (ha : FramesOK G c L)
    (hp : ∀ {D X Y : Finset (Fin m)} (d : Frame G c L D),
      Batch G c L 0 X → Batch G c L 1 Y → Disjoint D (X ∪ Y) →
      ∀ {F : SimpleGraph (Fin m)}, AllowFour F → Pads d F (X ∪ Y)) :
    OMA.S_erdos_585.HasTwinCycles G := by
  obtain ⟨A,B,hd,hs,he,⟨a⟩,⟨b⟩⟩ := ha
  obtain ⟨U,hU,huA,huB⟩ := fill_side hf hd hs he 0
  obtain ⟨V,hV,hvA,hvB⟩ := fill_side hf hd hs he 1
  have hR := disjoint_union_left.mpr ⟨hU,hV⟩
  have hA : Disjoint A ((U ∪ (B ∩ side c 0)) ∪ (V ∪ (B ∩ side c 1))) := by
    rw [merge_side]
    exact disjoint_union_right.mpr ⟨hd,Disjoint.mono_left subset_union_left hR.symm⟩
  have hB : Disjoint B ((U ∪ (A ∩ side c 0)) ∪ (V ∪ (A ∩ side c 1))) := by
    rw [merge_side]
    exact disjoint_union_right.mpr ⟨hd.symm,Disjoint.mono_left subset_union_right hR.symm⟩
  obtain ⟨H,hH⟩ := Join.hard a
  obtain ⟨K,hK⟩ := Join.hard b
  have hw := large_width h
  have hw' : 0 < width m L := by omega
  have hsize : 3 ≤ (A ∪ (B ∪ (U ∪ V))).card := by
    apply hw.trans
    rw [← a.rightLayer.2.1]
    apply card_le_card
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_union_left _ ((a.cover _).mpr ⟨.inl i,0,(a.good _).1⟩)
  have hpa := hp a huB hvB hA hK.1
  rw [merge_side] at hpa hA
  obtain ⟨x,p,hp',hps,hpe⟩ := Join.close ht a hH hA hsize hw' hpa
  have hpk {v w} (e : p.toSubgraph.Adj v w) (e' : K.Adj v w) : False := by
    rcases hpe e with e|e
    · exact disjoint_left.mp hd (hH.2.1 _ _ e).1 (hK.2.1 _ _ e').1
    · exact e.2 e'
  have hpb := hp b huA hvA hB (walk_allow hp')
  rw [merge_side] at hpb hB
  rw [union_left_comm A B] at hsize
  obtain ⟨y,q,hq,hqs,hqe⟩ := Join.close ht b hK hB hsize hw' hpb
  refine ⟨x,y,p,q,hp',hq,hps.trans ((union_left_comm A B _).trans hqs.symm),?_⟩
  intro e
  induction e using Sym2.ind with
  | _ v w =>
    intro h₁ h₂
    have hv : p.toSubgraph.Adj v w := Walk.adj_toSubgraph_iff_mem_edges.mpr h₁
    have hw : q.toSubgraph.Adj v w := Walk.adj_toSubgraph_iff_mem_edges.mpr h₂
    rcases hqe hw with e|e
    · exact hpk hv e
    · exact e.2 hv

end Twin

namespace Twin

open SimpleGraph

/-- 匹配把两组端子之间的所有分层路径连起来。第一次选圈时避开另一组
交换网络的全部可能用边，第二次直接避开第一条圈。 -/
theorem host_twins {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) (L : ℕ) (h : Host G c L) : OMA.S_erdos_585.HasTwinCycles G := by
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) h.large
  have hm : 0 < m := lt_of_lt_of_le (pow_pos hL _) h.size
  have hw : 0 < width m L := lt_of_lt_of_le (by decide : 0 < 3) (large_width h)
  obtain ⟨hs,hf⟩ := sample h (rounding h.large h.log_le hm)
  have hpack : PackOK G c L := pack h (bridge h) (by
    intro I _ t r ht hr hr' Z hz a b ha hb hza hzb
    exact light_charge h ht hr hr' hz ha hb hza hzb)
  have hfms := frames h hs hpack (switching hw hL)
  have hmatch : MatchOK G c L := by
    intro F hF i j S T hij hS hT
    exact layer_match h hF hij hS hT
  apply twins h (tour G) hmatch hf hfms
  intro D X Y d hx hy hd F hF
  exact pad h hmatch d hx hy hd hF

end Twin

theorem OMA.solution : type_of% @OMA.S_erdos_585.main :=
  ⟨Erd585.lower_bound, Twin.upper_of_host Twin.host_twins⟩
