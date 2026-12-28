import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384108
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384948
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383764
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383470
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384152
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383281
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos151.erdos_151.R3.H1.lean#L3-L1040 (via LTS Wiki)
-- Credit: @ThatServerGuy

/-!
# A cut inequality for the high-degree support of a triangle obstruction

The weighted pivot and incidence counts below come from the credited
Erdős 151 proofs. We charge vertices on the chosen side D by a common
lower bound on their active degree. Summing the resulting inequality
over the positive support of J cancels the degree transfers and retains
the excess number of triangles over edges.
-/

namespace SignedCore151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}


lemma count_six (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
    let N := fun v => univ.filter (J.Adj v)
    6 * (J.cliqueFinset 3).card ≤
      ∑ v, ∑ u ∈ N v, ((N v).filter (J.Adj u)).card := by
  intro N
  let T := J.cliqueFinset 3
  let incid := fun (v u : Fin n) (t : Finset (Fin n)) => v ∈ t ∧ u ∈ t
  have first (t) (ht : t ∈ T) :
      6 ≤ ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
    obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have inside (v) (hv : v ∈ t) : 2 ≤ ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have eq := card_erase_of_mem hv
      have sub : t.erase v ⊆ (N v).filter fun u => incid v u t := by
        intro u hu
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cl hv h ne.symm⟩,hv,h⟩
      have := card_le_card sub
      omega
    have z := sum_le_sum inside
    rw [sum_const, smul_eq_mul, sz] at z
    exact z.trans (sum_le_sum_of_subset (subset_univ _))
  have last (v u : Fin n) (hu : u ∈ N v) :
      (∑ t ∈ T, if incid v u t then (1:ℕ) else 0) ≤ ((N v).filter (J.Adj u)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have vu : J.Adj v u := (mem_filter.mp hu).2
    let B := (N v).filter (J.Adj u)
    have sub : T.filter (incid v u) ⊆ B.image (fun w => ({v,u,w} : Finset (Fin n))) := by
      intro t ht
      obtain ⟨ht,hv,hu⟩ := mem_filter.mp ht
      obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have more : ¬ t ⊆ ({v,u} : Finset (Fin n)) := by
        intro sub
        have := card_le_card sub
        rw [card_pair vu.ne, sz] at this
        omega
      obtain ⟨w,hw,no⟩ := not_subset.mp more
      simp only [mem_insert,mem_singleton,not_or] at no
      have h : w ∈ B := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,cl hv hw (Ne.symm no.1)⟩,cl hu hw (Ne.symm no.2)⟩
      refine mem_image.mpr ⟨w,h,eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩⟩
      rw [card_insert_of_notMem (by simp [vu.ne, Ne.symm no.1]),card_pair (Ne.symm no.2),sz]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑ _t ∈ T, (6:ℕ) := by simp [T,mul_comm]
    _ ≤ ∑ t ∈ T, ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := sum_le_sum first
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      exact sum_le_sum (last v)

end SignedCore151

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Free (S : Finset (Fin n)) : Prop :=
  ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

def Stable (S : Finset (Fin n)) : Prop :=
  (∀ x ∉ S, ¬ Free G (insert x S)) ∧
  (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ Free G (insert x (insert y (S.erase a))))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def weight (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card

end Weighted151

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

lemma triple {T : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ T.card ∧ (T.card ≤ 3 → ∀ d ∈ T, d = a ∨ d = b ∨ d = c) := by
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro small d hd
  rw [← eq_of_subset_of_card_le sub (small.trans size.ge)] at hd
  simpa only [mem_insert, mem_singleton] using hd

/-- A maximal clique cannot consist entirely of neighbours of any vertex. -/
lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

lemma blocked {T : Finset (Fin n)} (free : Free G S)
    (sub : T ⊆ S) (bad : ¬ Free G (insert x T)) :
    ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x T ∧ x ∈ t := by
  unfold Free at bad
  push Not at bad
  obtain ⟨t, ht, hin⟩ := bad
  refine ⟨t, ht, hin, ?_⟩
  by_contra hx
  apply free _ ht
  intro y hy
  exact sub ((mem_insert.mp (hin hy)).resolve_left (fun e => hx (e ▸ hy)))

lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
    (S.filter (G.Adj x)).Nonempty := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (Subset.refl _) bad
  have h := ht.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact ⟨a, mem_filter.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ht.1.1 hx mem ne.symm⟩⟩

/-- When removing a neighbour fails, a blocker contains a different neighbour
missing the removed one. If its spoke is active there is a second such
remaining neighbour, joined to the first. -/
lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
    (bad : ¬ Free G (insert x (S.erase a))) :
    ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ ¬G.Adj a c ∧
      (Active G x c → ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj c b) := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (erase_subset _ _) bad
  have kept {u} (hu : u ∈ t) (ne : x ≠ u) :
      u ∈ S.filter (G.Adj x) ∧ u ≠ a := by
    obtain ⟨h, m⟩ := mem_erase.mp ((mem_insert.mp (sub hu)).resolve_left ne.symm)
    exact ⟨mem_filter.mpr ⟨m, ht.1.1 hx hu ne⟩, h⟩
  obtain ⟨c,hc,miss⟩ := misses ht a
  have xc : x ≠ c := fun e => miss (e ▸ (mem_filter.mp ha).2.symm)
  refine ⟨c,(kept hc xc).1,(kept hc xc).2,miss,?_⟩
  rintro ⟨_,z,xz,cz⟩
  obtain ⟨b,hb,mb⟩ := misses ht z
  have xb : x ≠ b := fun e => mb (e ▸ xz.symm)
  have cb : c ≠ b := fun e => mb (e ▸ cz.symm)
  exact ⟨b,(kept hb xb).1,(kept hb xb).2,ht.1.1 hc hb cb⟩

lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
    (light : weight G S x < 4) :
    ∃ a ∈ S, Free G (insert x (S.erase a)) := by
  by_contra! none
  let N := S.filter (G.Adj x)
  have step (a : Fin n) (ha : a ∈ N) := failed free ha (none a (mem_filter.mp ha).1)
  obtain ⟨a,ha⟩ := neighbor free bad
  obtain ⟨c,hc,ca,miss,extend⟩ := step a ha
  have bound : N.card ≤ 3 := (weight_lower G S x).trans (by omega)
  by_cases big : 3 ≤ N.card
  · have all (u : Fin n) (hu : u ∈ N) : Active G x u := by
      by_contra h
      have : N.card + 1 ≤ weight G S x := lone_lower hu h
      omega
    obtain ⟨b,hb,ba,cb⟩ := extend (all c hc)
    have cover := (triple ha hb hc ba.symm ca.symm cb.ne.symm).2 bound
    obtain ⟨d,hd,db,_,extend'⟩ := step b hb
    obtain ⟨e,he,eb,de⟩ := extend' (all d hd)
    rcases cover d hd with rfl|rfl|rfl <;> rcases cover e he with rfl|rfl|rfl
      <;> first | exact db rfl | exact eb rfl | exact G.irrefl de | exact miss de | exact miss de.symm
  · have only_lone {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (vu : v ≠ u)
        (ext : Active G x v → ∃ b ∈ N, b ≠ u ∧ G.Adj v b) : ¬ Active G x v := by
      intro h
      obtain ⟨b,hb,bu,vb⟩ := ext h
      exact big (triple hu hv hb vu.symm bu.symm vb.ne).1
    have lone := only_lone ha hc ca extend
    obtain ⟨d,hd,dc,_,extend'⟩ := step c hc
    have lone' := only_lone hc hd dc extend'
    have eq : ({c,d} : Finset (Fin n)) = N := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hc (singleton_subset_iff.mpr hd)
      · rw [card_pair dc.symm]; omega
    have empty : S.filter (Active G x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨us,hu⟩ := mem_filter.mp hu
      have h : u ∈ N := mem_filter.mpr ⟨us,hu.1⟩
      rw [← eq, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact lone (h ▸ hu)
      · exact lone' (h ▸ hu)
    change 2 * N.card - (S.filter (Active G x)).card < 4 at light
    rw [← eq, card_pair dc.symm, empty] at light
    simp at light

noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable.1 x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)

/-- A pair at a common pivot forces a clique not using the pivot.
Every common neighbour of the pair misses a remaining vertex of this clique. -/
lemma joined (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z →
      ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ G.Adj y c ∧ ¬G.Adj z c := by
  obtain ⟨xo, fx⟩ := mem_filter.mp hx
  obtain ⟨yo, fy⟩ := mem_filter.mp hy
  have none := stable.2 a ha x (mem_compl.mp xo) y (mem_compl.mp yo) xy
  obtain ⟨t,ht,sub,xt⟩ := blocked fy (Subset.refl _) none
  have yt : y ∈ t := by
    by_contra absent
    apply fx t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ hu)))
  refine ⟨ht.1.1 xt yt xy,?_⟩
  intro z xz yz
  obtain ⟨c,ct,miss⟩ := misses ht z
  have xc : x ≠ c := fun h => miss (h ▸ xz.symm)
  have yc : y ≠ c := fun h => miss (h ▸ yz.symm)
  obtain ⟨ca,cs⟩ := mem_erase.mp
    ((mem_insert.mp ((mem_insert.mp (sub ct)).resolve_left xc.symm)).resolve_left yc.symm)
  exact ⟨c,mem_filter.mpr ⟨cs,ht.1.1 xt ct xc⟩,ca,ht.1.1 yt ct yc,miss⟩

/-- When a second replacement exists, the first has at least three neighbours.
If its weight is below four, no third replacement can occur. -/
lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    3 ≤ weight G S x ∧
       (weight G S x < 4 → Q G S a ⊆ ({x,y} : Finset (Fin n))) := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,yb⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,yc,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, unique⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨lo.trans lower,?_⟩
  intro light z hz
  have cover := unique (by omega)
  by_contra out
  rw [mem_insert, mem_singleton] at out
  push Not at out
  obtain ⟨xz, new'⟩ := joined stable ha hx hz out.1.symm
  have yz := (joined stable ha hy hz out.2.symm).1
  have za := (mem_filter.mp (old_block free stable ha hz).1).2
  obtain ⟨d,md,da,yd,zd⟩ := new z xz yz
  obtain ⟨e,me,ea,ze,ae⟩ := new' a xa za
  have dc : d = c := ((cover d md).resolve_left da).resolve_left (fun h => yb (h ▸ yd))
  have ec : e = c := ((cover e me).resolve_left ea).resolve_left (fun h => ae (h.symm ▸ ab))
  exact zd ((ec.trans dc.symm) ▸ ze)

lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 2 := by
  by_cases light : ∃ x ∈ Q G S a, weight G S x < 4
  · obtain ⟨x,hx,low⟩ := light
    by_cases second : ∃ y ∈ Q G S a, x ≠ y
    · obtain ⟨y,hy,xy⟩ := second
      obtain ⟨high, sub⟩ := shared free stable ha hx hy xy
      have high' := (shared free stable ha hy hx xy.symm).1
      have eq : Q G S a = {x,y} :=
        Subset.antisymm (sub low) (insert_subset hx (singleton_subset_iff.mpr hy))
      rw [eq, sum_pair xy]
      omega
    · push Not at second
      have eq : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun hy => (second y hy).symm, fun h => h.symm ▸ hx⟩
      have lo := two_weight free stable ha hx
      rw [eq, sum_singleton]
      omega
  · push Not at light
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (light x hx))]
    exact Nat.zero_le _

lemma old_block_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block_add free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)


end Weighted151.P65

namespace Weighted151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma internal_active (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : G.Adj x y) : Active G x y := by
  refine ⟨xy,?_⟩
  by_contra none
  apply free {x,y} _ (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨⟨?_,?_⟩,(card_pair xy.ne).ge⟩
  · change G.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => xy
  intro t cl sub z hz
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact none ⟨z,cl (sub (mem_insert_self _ _)) hz (Ne.symm h.1),
    cl (sub (mem_insert_of_mem (mem_singleton_self _))) hz (Ne.symm h.2)⟩

end Weighted151

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (L S : Finset (Fin n)) : Prop :=
  S ⊆ L ∧ ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → 2 ≤ T.card →
    ∃ x ∈ L, ∀ y ∈ T, G.Adj x y

def Small (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : Finset (Fin n), ∃ S, Free G L S ∧ (1 ≤ L.card → 1 ≤ S.card) ∧
    (3 ≤ L.card → 2 ≤ S.card) ∧ (6 ≤ L.card → 3 ≤ S.card) ∧ (9 ≤ L.card → 4 ≤ S.card)

end Block151

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma flip_count (E P : Finset (Fin n)) (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ E, (P.filter fun x => r x y).card = ∑ x ∈ P, (E.filter (r x)).card := by
  simp only [card_filter]
  rw [sum_comm]

end Block151

namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩


variable {L : Finset (Fin n)}

private lemma addOutside (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside v hv hS,by rw [card_insert_of_notMem nv];omega⟩

theorem small (G : SimpleGraph (Fin n)) : Small G := by
  classical
  have a0 : ∀ T : Finset (Fin n), 0 ≤ T.card → ∃ S, Free G T S ∧ 0 ≤ S.card := by
    intro T _
    refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro S sub _ sz
    have := card_le_card sub
    simp at this
    simp [this] at sz
  have a1 : ∀ T : Finset (Fin n), 1 ≤ T.card → ∃ S, Free G T S ∧ 1 ≤ S.card :=
    fun _ h => attain G 0 0 a0 (.inl h)
  have a2 : ∀ T : Finset (Fin n), 3 ≤ T.card → ∃ S, Free G T S ∧ 2 ≤ S.card :=
    fun _ h => attain G 1 1 a1 (.inl h)
  have a3 : ∀ T : Finset (Fin n), 6 ≤ T.card → ∃ S, Free G T S ∧ 3 ≤ S.card :=
    fun _ h => attain G 3 2 a2 (.inl h)
  intro L
  by_cases h : 9 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := attain (L := L) G 6 3 a3 (by
      by_cases e : L.card = 9
      · rw [e]; decide
      exact .inl (by omega))
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases j : 6 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a3 _ j
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases k : 3 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a2 _ k
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases o : 1 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a1 _ o
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  obtain ⟨S,hS,_⟩ := a0 L (by omega)
  exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
end Block151

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
lemma stableCap65 {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

lemma starCap65 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)
end Weighted151.P65

/- Private charges across two incident stars. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
noncomputable def charge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  if ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a then 1 else 0
end Weighted151.P65

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

/-- At equality every pivot carries two units, and every positive contribution
occurs at only one pivot. -/
lemma exact_count (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x)) :
    (∀ a ∈ S, (∑ x ∈ Q G S a, (4 - weight G S x)) = 2) ∧
    (∀ x, weight G S x < 4 → ∀ a ∈ S, x ∈ Q G S a →
      ∀ b ∈ S, x ∈ Q G S b → a = b) := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      4 - weight G S x ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
      simpa [f, rep] using le
    · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Sᶜ, f x a) ≤ 2 := by
    simpa only [Q, sum_filter, f] using pivot_cost free stable ha
  have total : (∑ _a ∈ S, 2) ≤ ∑ x ∈ Sᶜ, (4 - weight G S x) := by
    simpa [mul_comm] using tight
  constructor
  · intro a ha
    have bound := total.trans (sum_le_sum row)
    rw [sum_comm (s := Sᶜ)] at bound
    have eq : (∑ x ∈ Sᶜ, f x a) = 2 := by
      by_contra ne
      exact bound.not_gt (sum_lt_sum col ⟨a, ha, (col a ha).lt_of_ne ne⟩)
    simpa only [Q, sum_filter, f] using eq
  intro x low a ha xa b hb xb
  by_contra ab
  have bound := (sum_le_sum col).trans total
  rw [sum_comm (s := S)] at bound
  apply bound.not_gt
  apply sum_lt_sum row
  refine ⟨x,(mem_filter.mp xa).1,?_⟩
  have sub : ({a,b} : Finset (Fin n)) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset sub (f := f x))
  rw [sum_pair ab]
  simp only [f, if_pos (mem_filter.mp xa).2, if_pos (mem_filter.mp xb).2]
  omega

/-- If a light replacement shares its pivot, it has three active neighbours
and can also replace the other endpoint of its original blocking triangle. -/
lemma exact_shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x < 4)
    (hy : y ∈ Q G S a) (xy : x ≠ y) :
    ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,_⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,_,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- A saturated pivot gets its two units from a single vertex, whose only
neighbour in the free set is the pivot itself, by a lone edge. -/
lemma exact_mate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x))
    (a : Fin n) (ha : a ∈ S) :
    ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a := by
  obtain ⟨cost, unique⟩ := exact_count free stable tight
  have pay := cost a ha
  have light : ∃ x ∈ Q G S a, weight G S x < 4 := by
    by_contra! none
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (none x hx))] at pay
    contradiction
  obtain ⟨x,hx,low⟩ := light
  have singleton : Q G S a = {x} := by
    ext y
    rw [mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ hx⟩
    intro hy
    by_contra yx
    obtain ⟨b,hb,ab,xb⟩ := exact_shared free stable ha hx low hy (Ne.symm yx)
    exact ab (unique x low a ha hx b hb xb)
  rw [singleton, sum_singleton] at pay
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  have lower := weight_lower G S x
  have lone : ¬ Active G x a := by
    rintro ⟨_, z, xz, az⟩
    obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
    apply ba.symm
    apply unique x low a ha hx b (mem_filter.mp mb).1
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
    by_contra bad
    obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
    have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
    have := (triple ma mb mc ba.symm ca.symm cb.symm).1
    omega
  refine ⟨x, mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp ma).2, lone, ?_⟩
  have := lone_lower ma lone
  have small : (S.filter (G.Adj x)).card ≤ 1 := by omega
  exact fun b hb xb => card_le_one.mp small b (mem_filter.mpr ⟨hb, xb⟩) a ma

end Weighted151.P65

/- A pivot lacking a private lone mate saves one unit in the total deficit. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Count the deficit twice. A replacement with two or more possible pivots
charges its deficit once at each of them. A light replacement with only one
pivot charges twice there, and no other replacement can use that pivot. -/
lemma save (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card ≤ 2*S.card + ∑ a ∈ P, charge G S a := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * S.card + 2 * ∑ a ∈ S, charge G S a := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * charge G S a) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card]
  have split : (∑ a ∈ S \ P, charge G S a) + (∑ a ∈ P, charge G S a) =
      ∑ a ∈ S, charge G S a := sum_sdiff sub
  have rest : (∑ a ∈ S \ P, charge G S a) ≤ S.card - P.card := by
    calc
      _ ≤ ∑ _a ∈ S \ P, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        unfold charge
        split <;> omega
      _ = _ := by simp [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

end Weighted151.P65

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

theorem weighted_exact65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  have add (y : Fin n) :
      weight G S y + (S.filter (Active G y)).card = 2 * (S.filter (G.Adj y)).card := by
    have e : S.filter (Active G y) ⊆ S.filter (G.Adj y) := by
      intro z hz
      obtain ⟨h,a⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,a.1⟩
    have := card_le_card e
    unfold weight
    omega
  have mid : (∑ y ∈ S, weight G S y) = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    refine sum_congr rfl ?_
    intro x hx
    have eq : S.filter (Active G x) = S.filter (G.Adj x) := by
      ext z
      simp only [mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b.1⟩,fun ⟨a,b⟩ => ⟨a,internal_active G S free hx a b⟩⟩
    have e := add x
    rw [eq] at e
    omega
  have sy (x y : Fin n) : Active G x y ↔ Active G y x :=
    ⟨fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩,fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩⟩
  have swap (R : Fin n → Fin n → Prop) [DecidableRel R] (sym : ∀ a b, R a b ↔ R b a) :
      (∑ y, (S.filter (R y)).card) = ∑ x ∈ S, (univ.filter (R x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sym]
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => add y)
  rw [sum_add_distrib,← mul_sum,swap (Active G) sy,swap G.Adj G.adj_comm,
      ← sum_add_sum_compl S (weight G S),mid] at tot
  have diff (y : Fin n) : weight G S y + (4 - weight G S y) =
      4 + (weight G S y - 4) := by omega
  have bal := sum_congr (s₁ := Sᶜ) rfl (fun y _ => diff y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bal
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega

end Weighted151

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a c : Fin n}

/-- Adjacent replacements with a common remaining contact missing the pivot. -/
def together (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ c ∈ S.erase a, ¬ G.Adj a c ∧ G.Adj x c ∧ G.Adj y c
  symm := ⟨fun _ _ ⟨h,c,hc,ac,xc,yc⟩ => ⟨h.symm,c,hc,ac,yc,xc⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A contact missing the pivot forces a third neighbour whenever two
replacements meet. It is then the only possible common remaining contact. -/
lemma contact (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : G.Adj x y)
    (low : weight G S x ≤ 3) (hc : c ∈ S.erase a) (ac : ¬ G.Adj a c) (xc : G.Adj x c) :
    3 ≤ weight G S x ∧
      ∀ d ∈ S.erase a, G.Adj x d → (¬ G.Adj a d ∨ G.Adj y d) → d = c := by
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,yb⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  obtain ⟨size,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨size.trans lower, ?_⟩
  intro d hd xd alt
  obtain ⟨da,ds⟩ := mem_erase.mp hd
  have db : d ≠ b := by
    rintro rfl
    exact alt.elim (fun h => h ab) yb
  exact ((cover (lower.trans low) d (mem_filter.mpr ⟨ds,xd⟩)).resolve_left da).resolve_left db

/-- A free choice in the auxiliary graph may be combined with every
lighter replacement. -/
lemma combine (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    {W T R : Finset (Fin n)} (good : Block151.Free (together G S a) W T)
    (useR : ∀ x ∈ R, x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T)) :
    Free G (S.erase a ∪ R) := by
  intro t ht sub
  have out (u : Fin n) (h : u ∈ R) : u ∉ S :=
    mem_compl.mp (mem_filter.mp (useR u h).1).1
  obtain ⟨x,xt,xr⟩ : ∃ x ∈ t, x ∈ R := by
    by_contra! none
    exact free t ht (fun u hu => mem_of_mem_erase ((mem_union.mp (sub hu)).resolve_right (none u hu)))
  obtain ⟨y,yt,yr,xy⟩ : ∃ y ∈ t, y ∈ R ∧ x ≠ y := by
    by_contra! none
    apply (mem_filter.mp (useR x xr).1).2 t ht
    intro y hy
    rcases mem_union.mp (sub hy) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (none y hy h).symm)
  obtain ⟨c,ct,ac⟩ := misses ht a
  have hc : c ∈ S.erase a := by
    apply (mem_union.mp (sub ct)).resolve_right
    intro cr
    exact ac (mem_filter.mp (old_block_add free maxi ha (useR c cr).1).1).2.symm
  let U := t ∩ R
  have xu : x ∈ U := mem_inter.mpr ⟨xt,xr⟩
  have yu : y ∈ U := mem_inter.mpr ⟨yt,yr⟩
  have sz : 1 < U.card := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  have near (u : Fin n) (hu : u ∈ U) : G.Adj u c :=
    ht.1.1 (mem_inter.mp hu).1 ct (fun e => out _ (mem_inter.mp hu).2 (e.symm ▸ mem_of_mem_erase hc))
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) : G.Adj u v :=
    ht.1.1 (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne
  have inside : U ⊆ T := by
    intro u hu
    obtain ⟨v,hv,vu⟩ := exists_mem_ne sz u
    obtain ⟨hq,low,take⟩ := useR u (mem_inter.mp hu).2
    exact take (contact free maxi ha hq (useR v (mem_inter.mp hv).2).1
      (adj u hu v hv vu.symm) low hc ac (near u hu)).1
  have clique : (together G S a).IsClique (U : Set (Fin n)) :=
    fun u hu v hv ne => ⟨adj u hu v hv ne,c,hc,ac,near u hu,near v hv⟩
  obtain ⟨z,_,hits⟩ := good.2 U inside clique sz
  have uniq := (contact free maxi ha (useR x xr).1 (useR y yr).1
    (adj x xu y yu xy) (useR x xr).2.1 hc ac (near x xu)).2
  obtain ⟨_,d,hd,ad,zd,xd⟩ := hits x xu
  have zc : G.Adj z c := (uniq d hd xd (.inl ad)) ▸ zd
  obtain ⟨w,wt,zw⟩ := misses ht z
  apply zw
  rcases mem_union.mp (sub wt) with hw|hw
  · have ne (u : Fin n) (hu : u ∈ R) : u ≠ w :=
      fun e => out u hu (e.symm ▸ mem_of_mem_erase hw)
    rw [uniq w hw (ht.1.1 xt wt (ne x xr)) (.inr (ht.1.1 yt wt (ne y yr)))]
    exact zc
  exact (hits w (mem_inter.mpr ⟨wt,hw⟩)).1

end Weighted151.P65

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a x y : Fin n}

/-- A light replacement incident to an auxiliary edge has weight three
and an alternative pivot. -/
lemma second_pivot (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (ha : a ∈ S) (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (hy : y ∈ Q G S a)
    (adj : (together G S a).Adj x y) :
    weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨xy,c,hc,ac,xc,_⟩ := adj
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,_⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨Nat.le_antisymm low (lo.trans (weight_lower G S x)), b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm


/-- The extra vertices in C are isolated among the selected vertices. -/
lemma add_isolated {H : SimpleGraph (Fin n)} {C W T : Finset (Fin n)}
    (good : Block151.Free H W T)
    (no : ∀ x ∈ C, ∀ y ∈ C ∪ T, ¬ H.Adj x y) :
    Block151.Free H (C ∪ W) (C ∪ T) := by
  refine ⟨union_subset_union (Subset.refl _) good.1, ?_⟩
  intro U sub cl sz
  have inside : U ⊆ T := by
    intro x xu
    apply (mem_union.mp (sub xu)).resolve_left
    intro xc
    obtain ⟨y,yu,yx⟩ := exists_mem_ne sz x
    exact no x xc y (sub yu) (cl xu yu yx.symm)
  obtain ⟨z,zw,hits⟩ := good.2 U inside cl sz
  exact ⟨z,mem_union_right _ zw,hits⟩

end Weighted151.P65

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- Simultaneous replacements for arbitrary slack.
A replacement with two distinct pivots uses an active edge at each. -/
lemma universal_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card +
      ∑ a ∈ S, ((univ.filter (Active G a)).card - 9) := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have bound : W.card ≤ (univ.filter (Active G a)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hq,_,b,_,ab,xb⟩ := mem_filter.mp hx
      have xa := (mem_filter.mp (old_block_add free maxi ha hq).1).2
      exact mem_filter.mpr ⟨mem_univ _, internal_active G _ (mem_filter.mp xb).2
        (mem_insert_of_mem (mem_erase.mpr ⟨ab,ha⟩)) (mem_insert_self _ _) xa.symm⟩
    have enough : C.card * 4 + W.card ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * ((2*(h+1)) * S.card + ∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9)) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]; ring
  omega

end Weighted151.P65

/- Private mates and the bound on the number of centres per mate for an arbitrary free-set cap. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A unique active contact with a neighbourhood implies room for another vertex. -/
lemma private_deficit_general {n b : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v a y : Fin n) (vy : ¬ G.Adj v y)
    (act : Active G v a)
    (one : ∀ b, G.Adj v b → G.Adj y b → b = a) :
    (univ.filter (G.Adj y)).card < b := by
  let N := univ.filter (G.Adj y)
  have nv : v ∉ N := fun h => vy (mem_filter.mp h).2.symm
  have fr : Free G (insert v N) := by
    intro t ht sub
    have vt : v ∈ t := by
      by_contra h
      exact starCap65 G y t ht fun x hx => (mem_insert.mp (sub hx)).resolve_left
        (fun e => h (e ▸ hx))
    have incl : ∀ x ∈ t, x = v ∨ x = a := by
      intro x hx
      rcases mem_insert.mp (sub hx) with e|h
      · exact .inl e
      refine .inr (one x (ht.1.1 vt hx ?_) (mem_filter.mp h).2)
      exact fun e => nv (e.symm ▸ h)
    obtain ⟨_,z,vz,az⟩ := act
    have cl : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      refine ht.1.1.insert fun x hx _ => ?_
      rcases incl x hx with e|e
      · exact e.symm ▸ vz.symm
      · exact e.symm ▸ az.symm
    have zt : z ∈ t := ht.1.2 cl (subset_insert z t) (mem_insert_self z t)
    exact (incl z zt).elim vz.ne.symm az.ne.symm
  have ub := cap _ fr
  rw [card_insert_of_notMem nv] at ub
  exact ub

/-- All centres using the same mate at one anchor can replace that anchor
simultaneously in the neighbourhood of the mate. -/
lemma same_centres_general {n b : ℕ} {G : SimpleGraph (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ b)
    {v y : Fin n} (yv : G.Adj y v) (C : Finset (Fin n))
    (centres : ∀ x ∈ C, Active G x v ∧ ¬ G.Adj x y ∧
      ∀ b, G.Adj x b → G.Adj y b → b = v) :
    C.card ≤ 2 * (b - (univ.filter (G.Adj y)).card) := by
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨act,miss,only⟩ := centres x hx
  have low := private_deficit_general G cap x v y miss act only
  let N := univ.filter (G.Adj y)
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,yv⟩
  have apart (u : Fin n) (hu : u ∈ C) : u ∉ N :=
    fun h => (centres u hu).2.1 (mem_filter.mp h).2.symm
  have sep : Disjoint C (N.erase v) :=
    disjoint_left.mpr (fun u hu h => apart u hu (mem_of_mem_erase h))
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G y t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change N.card < b at low
  change C.card ≤ 2 * (b - N.card)
  omega

/-- Transpose the charge count at an anchor from its centres to its mates. -/
lemma traffic_general {n b : ℕ} (G J : SimpleGraph (Fin n)) (sub : J ≤ G)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (v : Fin n) :
    (∑ x ∈ univ.filter (J.Adj v), charge G (univ.filter (G.Adj x)) v) ≤
      2 * ∑ y ∈ (univ.filter (G.Adj v)) \ (univ.filter (J.Adj v)),
        (b - (univ.filter (G.Adj y)).card) := by
  let P := univ.filter (J.Adj v)
  let E := univ.filter (G.Adj v) \ P
  let R := fun x y => y ∉ univ.filter (G.Adj x) ∧
    ∀ b ∈ univ.filter (G.Adj x), G.Adj y b → b = v
  calc
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v)
        ≤ ∑ x ∈ P, (E.filter (R x)).card := by
      apply sum_le_sum
      intro x _
      unfold charge
      split
      · rename_i has
        obtain ⟨y,out,yv,lone,only⟩ := has
        have no : y ∉ P := by
          intro h
          exact lone ⟨yv,act y v (mem_filter.mp h).2.symm⟩
        have ye : y ∈ E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv.symm⟩,no⟩
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨ye,out,only⟩⟩
      exact Nat.zero_le _
    _ = ∑ y ∈ E, (P.filter fun x => R x y).card := (Block151.flip_count E P R).symm
    _ ≤ 2 * ∑ y ∈ E, (b - (univ.filter (G.Adj y)).card) := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      have yv := (mem_filter.mp (mem_sdiff.mp hy).1).2.symm
      apply same_centres_general cap yv
      intro x hx
      obtain ⟨xp,out,only⟩ := mem_filter.mp hx
      have xv := (mem_filter.mp xp).2.symm
      exact ⟨⟨sub xv,act x v xv⟩,fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun b h => only b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end Weighted151.P65

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The centre is either an exterior surplus row or contributes its full
degree to the internal sum. -/
lemma centre_allowance {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (free : Free G S) (incl : univ.filter (G.Adj v) ⊆ S) :
    let N := univ.filter (G.Adj v)
    let A := univ.filter (Active G v)
    2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, (S.filter (G.Adj x)).card := by
  intro N A
  have aa : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have one : S.filter (G.Adj v) = N := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨incl h,(mem_filter.mp h).2⟩⟩
  by_cases inside : v ∈ S
  · have sub : N ⊆ A := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,internal_active G S free inside (incl hx) (mem_filter.mp hx).2⟩
    have h := card_le_card sub
    have vn : v ∉ N := fun hv => G.irrefl (mem_filter.mp hv).2
    have add := single_le_sum (s := S \ N) (f := fun x => (S.filter (G.Adj x)).card)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨inside,vn⟩)
    rw [one] at add
    omega
  · have two : S.filter (Active G v) = A := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨incl (aa h),(mem_filter.mp h).2⟩⟩
    have cost := single_le_sum (s := Sᶜ) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr inside)
    have wv : weight G S v = 2*N.card - A.card := by unfold weight; rw [one,two]
    omega

end Weighted151.P65


/- A local inequality at any free-set cap. -/
namespace Weighted151.P65.Wide
open Finset SimpleGraph
open scoped Classical

def price (b q d a : ℕ) := 3*q + q * min 9 a + 14*(b-d)

set_option maxHeartbeats 2500000 in
private lemma numericCut {n b k h q d a U L : ℕ}
    (kh : k+h=b) (dk : d ≤ k) (qh : 8 ≤ q)
    (ineq : U + 4*n + 2*q + q*min 9 a + 2*d + 2*b*q + (if k=b then q else 0) ≤
      L + 2*(h+1)*k + 4*k + 2*b*k + 4 + 2*q*d) :
    U + (4*n + price b q d a) ≤ L + (2*b*b + 4*b + 4) := by
  have rhs : 2*(h+1)*k + 4*k + 2*b*k + (2*(h*h) + 6*h) = 2*b*b + 6*b := by
    nlinarith only [congrArg (fun t : ℕ => t*t) kh,kh]
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ b by omega)
  have penalty : 2*b + 2*q*d + 14*δ ≤ 2*d + 2*b*q := by
    nlinarith only [Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd]
  unfold price
  by_cases full : k=b
  · rw [if_pos full] at ineq
    omega
  have extra : 2*b + 2*q*d + 14*δ + q ≤ 2*d + 2*b*q + 8 := by
    have nonnegative : 1 ≤ δ := by omega
    nlinarith only [mul_le_mul_of_nonneg_right nonnegative (Nat.zero_le q), Nat.mul_le_mul_left δ qh,congrArg (fun t : ℕ => t*q) hd,hd, qh, mul_le_mul nonnegative qh (by decide) (Nat.zero_le _), Nat.sub_add_cancel nonnegative, Nat.mul_le_mul_left (δ-1) qh, congrArg (fun t : ℕ => t*q) (Nat.sub_add_cancel nonnegative)]
  rw [if_neg full] at ineq
  have : 1 ≤ h*h := Nat.mul_pos (by omega) (by omega)
  omega

set_option maxHeartbeats 2500000 in
lemma account {n b c : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card) (B : Finset (Fin n))
    (c8 : c ≤ 8) (many : ∀ x ∈ B, c ≤ (univ.filter (Active G x)).card)
 :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r + c * (((univ.filter (G.Adj v)) \ P) ∩ B).card + (4*n + price b q (univ.filter (G.Adj v)).card (univ.filter (Active G v)).card) ≤ L + t + (2*b*b + 4*b + 4) := by
  change ∀ x, (univ.filter (G.Adj x)).card ≤ b at deg
  change ∀ T, Free G T → T.card ≤ b at cap
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  let t := ∑ x ∈ P, charge G N x
  let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  let I := (N \ P) ∩ B
  have Rbound : R + c * I.card ≤ ∑ x ∈ S, g x := by
    have extra : c * I.card ≤ ∑ x ∈ S \ P, g x := by
      have incl : I ⊆ S \ P := inter_subset_left.trans (sdiff_subset_sdiff NS (Subset.refl P))
      apply le_trans _ (sum_le_sum_of_subset incl)
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => le_min (by omega) (many x (mem_inter.mp hx).2)
    have split : (∑ x ∈ S \ P, g x) + R = ∑ x ∈ S, g x := sum_sdiff PS
    omega
  have paid : r ≤ 2 * ∑ y ∈ N \ P, (b - d y) := by
    have bound := traffic_general G J sub cap act v
    rw [← hp] at bound
    exact bound
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + r ≤ 2*D + 2*b*S.card := by
    have paidS : r ≤ 2 * ∑ y ∈ S \ P, (b - d y) :=
      paid.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (sdiff_subset_sdiff NS (Subset.refl P))))
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M + A.card ≤ (∑ x ∈ N, i x) + P.card := by
    have base : M ≤ ∑ x ∈ P, i x := by
      refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
    have extra : (A \ P).card ≤ ∑ x ∈ N \ P, i x := by
      apply le_trans _ (sum_le_sum_of_subset (sdiff_subset_sdiff ofA (Subset.refl P)))
      conv_lhs => rw [← mul_one (A \ P).card, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨_,y,vy,xy⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨NS (mem_filter.mpr ⟨mem_univ _,vy⟩),xy⟩⟩
    have split : (∑ x ∈ N \ P, i x) + (∑ x ∈ P, i x) = ∑ x ∈ N, i x := sum_sdiff PN
    have card := card_sdiff_add_card_eq_card PA
    omega
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost : (∑ x ∈ Sᶜ, (4 - weight G S x)) + (if S.card=b then P.card else 0) ≤
      2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) + t := by
    split
    · rename_i sz
      have paid' : (∑ x ∈ P, charge G S x) ≤ t := by
        refine sum_le_sum fun x _ => ?_
        unfold charge
        split
        · rename_i wit
          obtain ⟨y,yo,xy,lone,only⟩ := wit
          rw [if_pos ⟨y,fun m => yo (NS m),xy,lone,fun z m => only z (NS m)⟩]
        exact Nat.zero_le _
      have saved := save G S P fr (stableCap65 cap sz) PS
      have zero : h=0 := by unfold h; omega
      rw [zero]
      omega
    · have pay := universal_slack G S h fr maximal (fun T f => by
        have := cap T f
        unfold h
        omega)
      change (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) at pay
      omega
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  apply numericCut total (card_le_card NS) hq
  change M + 2*P.card*N.card + R + r + c * I.card + 4*n + 2*P.card + P.card*min 9 A.card + 2*N.card + 2*b*P.card + (if S.card=b then P.card else 0) ≤
      3*P.card + 2*D + P.card*min 9 A.card + t + 2*(h+1)*S.card + 4*S.card + 2*b*S.card + 4 + 2*P.card*N.card
  omega

set_option maxHeartbeats 2500000 in
theorem localWide {n b c : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ b)
    (act : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (pj : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card) (B : Finset (Fin n))
    (c8 : c ≤ 8) (many : ∀ x ∈ B, c ≤ (univ.filter (Active G x)).card)
    (pb : P ⊆ B) :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      U + r + (4*n + c*b + (84 - 8*c)) + 4*(q - 8) + (if 9 ≤ q then 8 else 0) + 6*(b-(univ.filter (G.Adj v)).card)
        ≤ L + t + (2*b*b + 4*b) + c*(Bᶜ.filter (G.Adj v)).card := by
  intro q D M R L U t r
  let S := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let I := (S \ P) ∩ B
  have deg (x) := cap _ (starCap65 G x)
  have incl (x) : univ.filter (J.Adj x) ⊆ univ.filter (Active G x) := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    obtain ⟨z,xz,yz⟩ := act x y xy
    exact mem_filter.mpr ⟨mem_univ _,sub xy,z,sub xz,sub yz⟩
  have pa : P ⊆ A := pj ▸ incl v
  have ast : A ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have split : (S \ P) \ B = Bᶜ.filter (G.Adj v) := by
    ext y
    simp only [S,mem_sdiff,mem_filter,mem_univ,true_and,mem_compl]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,fun a => h.1 (pb a)⟩,h.1⟩⟩
  have card : I.card + (Bᶜ.filter (G.Adj v)).card + q = S.card := by
    rw [← split,add_comm I.card,show I = (S \ P) ∩ B from rfl,card_sdiff_add_card_inter]
    exact card_sdiff_add_card_eq_card (pa.trans ast)
  have base := account G J sub cap deg act v P pj hq B c8 many
  change U + r + c*I.card + (4*n + price b q S.card A.card) ≤ L + t + (2*b*b + 4*b + 4) at base
  have qa : q ≤ A.card := card_le_card pa
  have sd : S.card ≤ b := deg v
  have total := congrArg (fun x => c * x) card
  simp only [mul_add] at total
  have loss : c * b ≤ c * S.card + 8 * (b-S.card) := by
    have e := Nat.mul_le_mul_right (b-S.card) c8
    rw [Nat.mul_sub] at e
    omega
  have charge : (4 + c) * (q - 8) ≤ 12 * (q - 8) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [add_mul,Nat.mul_sub c q] at charge
  have cost : c*8 ≤ c*q := Nat.mul_le_mul_left c hq
  unfold price at base
  change U + r + (4*n + c*b + (84 - 8*c)) + 4*(q - 8) + (if 9 ≤ q then 8 else 0) +
     6*(b-S.card) ≤ L + t + (2*b*b + 4*b) + c*(Bᶜ.filter (G.Adj v)).card
  by_cases nine : 9 ≤ q
  · rw [if_pos nine]
    rw [min_eq_left (nine.trans qa)] at base
    omega
  have e : q = 8 := by change 8 ≤ q at hq; omega
  have g : 8 ≤ min 9 A.card := by omega
  rw [e] at base
  rw [if_neg nine]
  omega

end Weighted151.P65.Wide

namespace Weighted151.P65.Wide
open Finset SimpleGraph
open scoped Classical


set_option maxHeartbeats 2500000 in
theorem across {n b c : ℕ} (G J : SimpleGraph (Fin n)) (cap : ∀ T, Free G T → T.card ≤ b)
    (sub : J ≤ G)
    (hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card)
    (many : ∀ x ∈ univ.filter (fun z => 0 < (univ.filter (J.Adj z)).card),
      8 ≤ (univ.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (D0 : Finset (Fin n)) (c8 : c ≤ 8)
    (active : ∀ x ∈ D0, c ≤ (univ.filter (Active G x)).card)
    (inc : ∀ x y, J.Adj x y → y ∈ D0) :
    let q := fun x => (univ.filter (J.Adj x)).card
    let B := univ.filter fun x => 0 < q x
    (4*n + c*b + (84 - 8*c))*B.card + 4*(∑ x ∈ B, (q x - 8)) +
      8*(B.filter (fun x => 9 ≤ q x)).card +
      6*(∑ x ∈ B, (b - (univ.filter (G.Adj x)).card)) +
      6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
      (2*b*b + 4*b)*B.card + c*(∑ x ∈ B, (D0ᶜ.filter (G.Adj x)).card) := by
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  let excess := 6*((J.cliqueFinset 3).card - J.edgeFinset.card)
  have enough : (∑ v, 3 * q v) + excess ≤ ∑ v, M v := by
    have z := SignedCore151.count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    unfold excess
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let t := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
  let r := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
  have tr : ∑ v, t v = ∑ v, r v := by
    unfold t r N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
  let a := fun v => 3*q v + 2*D v + q v*g v + t v
  let up := fun v => M v + 2*q v*d v + R v + r v
  have all : (∑ v, a v) + excess ≤ ∑ v, up v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a up
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr,tr]
    rw [← mul_sum] at enough
    omega

  let p := fun x => (univ.filter (Weighted151.Active G x)).card
  let B := univ.filter fun x => 0 < q x
  have comp : (∑ v ∈ B, a v) + excess ≤ ∑ v ∈ B, up v := by
    apply le_trans (Nat.add_le_add_right (sum_le_sum_of_subset (subset_univ _)) excess)
    apply all.trans
    apply le_of_eq
    symm
    refine sum_subset (subset_univ _) ?_
    intro v _ vo
    have h : (N v) = ∅ := not_nonempty_iff_eq_empty.mp (fun m => vo (mem_filter.mpr ⟨mem_univ _,card_pos.mpr m⟩))
    simp [up,M,q,R,r,h]
  let z := fun x => (D0ᶜ.filter (G.Adj x)).card
  let a0 := 4*n + c*b + (84 - 8*c)
  let b0 := 2*b*b + 4*b
  have bd : (∑ x ∈ B, (up x + a0 + 4*(q x - 8) + (if 9 ≤ q x then 8 else 0) + 6*(b-d x))) ≤
      ∑ x ∈ B, (a x + b0 + c*z x) := by
    refine sum_le_sum fun x hx => ?_
    exact localWide G J sub cap act x (N x) rfl (many x hx) D0 c8 active
      (fun y hy => inc x y (mem_filter.mp hy).2)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at bd
  rw [mul_comm B.card a0, mul_comm B.card b0, mul_comm _ 8] at bd
  change a0 * B.card + 4*(∑ x ∈ B, (q x - 8)) + 8*(B.filter (fun x => 9 ≤ q x)).card +
    6*(∑ x ∈ B, (b-d x)) + excess ≤ b0*B.card + c*(∑ x ∈ B, z x)
  omega

end Weighted151.P65.Wide

namespace Excess151.SecondProof
open Finset SimpleGraph
open scoped Classical

def H2 : Prop := ∀ (n b : ℕ) (G J : SimpleGraph (Fin n)),
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let p := fun v => (univ.filter (fun x => G.Adj v x ∧ ∃ z, G.Adj v z ∧ G.Adj x z)).card
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  J ≤ G → J.edgeFinset.card ≤ (J.cliqueFinset 3).card →
  (∀ x ∈ B, 8 ≤ q x) →
  (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) →
  ∀ (D : Finset (Fin n)) (c : ℕ), B ⊆ D → c ≤ 8 → (∀ x ∈ D, c ≤ p x) →
  (4*n + c*b + (84 - 8*c))*B.card + 4*(∑ x ∈ B, (q x - 8)) +
    8*(B.filter (fun x => 9 ≤ q x)).card +
    6*(∑ x ∈ B, (b - (univ.filter (G.Adj x)).card)) +
    6*((J.cliqueFinset 3).card - J.edgeFinset.card) ≤
    (2*b*b + 4*b)*B.card + c*(∑ x ∈ B, (Dᶜ.filter (G.Adj x)).card)

theorem second : H2 := by
  intro n b G J q B p cap sub hall many act D c inc c8 active
  have manyActive : ∀ x ∈ D, c ≤ (univ.filter (Weighted151.Active G x)).card := by
    intro x hx
    apply (active x hx).trans_eq
    unfold p
    apply congrArg Finset.card
    ext z
    simp only [mem_filter,Weighted151.Active]
  apply Weighted151.P65.Wide.across G J cap sub hall many act D c8 manyActive
  intro x y xy
  exact inc (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xy.symm⟩⟩⟩)

end Excess151.SecondProof

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact Excess151.SecondProof.second
