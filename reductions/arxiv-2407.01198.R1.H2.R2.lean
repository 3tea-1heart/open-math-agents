import OMAReductions.R_arxiv_2407_01198_R1

/-!
Two bounds on weighted cycles.

* For every odd prime p, the two-terminal path bound (spectrum) forces
  minimum degree exactly p+1 and a highly connected core with prescribed
  cycles through its boundary edges (high_core, pinned).
* For groups of order p^q killed by p^e the degree condition
  delta + 32q ≥ 28(p^e−1)q(q+1)+76 suffices (power_forces). This uses
  independent path choices in a dense minor with costs on ordered turns,
  and nilpotence of the augmentation ideal in characteristic p.
  In particular all elementary groups of rank at least two and order
  greater than 27889 satisfy the proposed bound (elementary_size).

Open cases are stated in H1 through H4.
-/
namespace OMA.R_arxiv_2407_01198_R1_H2_R2
open SimpleGraph Finset OMA.S_arxiv_2407_01198
section Prime
section Growth
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399476
-- Credit: xg12. Walk identities, sink and leaf selection, prime freeness.
variable {V A : Type} [DecidableEq V] [AddCommGroup A] {G : SimpleGraph V}
  (wv : V → A) (we : Sym2 V → A)


omit [DecidableEq V] in
lemma cost_step {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    (((Walk.cons h p).support.tail.map wv).sum + ((Walk.cons h p).edges.map we).sum) = (we s(x,y) + wv y) + ((p.support.tail.map wv).sum + (p.edges.map we).sum) := by
  cases p <;> simp [Walk.support_cons, Walk.edges_cons] <;> abel

omit [DecidableEq V] in
lemma cost_end {x y z : V} (p : G.Walk x y) (h : G.Adj y z) :
    (((p.concat h).support.tail.map wv).sum + ((p.concat h).edges.map we).sum) = ((p.support.tail.map wv).sum + (p.edges.map we).sum) + (we s(y,z) + wv z) := by
  cases p <;> simp [Walk.support_concat, Walk.edges_concat, List.concat_eq_append,
    Walk.support_cons, Walk.edges_cons] <;> abel

/-- Grow a simple path along a relation without immediate reversals. The predicate Q
records just the implication of following the arcs, including on each suffix. -/
lemma circuit [Fintype V] (T : Finset V) (D : V → V → Prop)
    (Q : V → V → A → Prop)
    (sub : ∀ x y, D x y → G.Adj x y)
    (start : ∃ x ∈ T, ∃ y ∈ T, D x y)
    (more : ∀ x ∈ T, ∀ y ∈ T, D x y → ∃ z ∈ T, D y z ∧ z ≠ x)
    (one : ∀ x y, D x y → Q x y ((we s(x,y) + wv y)))
    (step : ∀ x y z a, Q x y a → D y z → Q x z (a + (we s(y,z) + wv z))) :
    ∃ b ∈ T, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ Q b b (cycleWeight G wv we c) := by
  classical
  let good := fun (S : Finset V) => ∃ x ∈ T, ∃ y ∈ T, D x y ∧ y ∈ S ∧
    ∀ z ∈ S, z ≠ y → ∃ p : G.Walk z y, p.IsPath ∧
      (∀ u ∈ p.support, u ∈ S) ∧ Q z y (((p.support.tail.map wv).sum + (p.edges.map we).sum)) ∧ (s(z,y) ∈ p.edges → z = x)
  have init : (univ.filter good).Nonempty := by
    obtain ⟨x,hx,y,hy,d⟩ := start
    exact ⟨{y}, mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,d,by simp,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card init
  obtain ⟨x,hx,y,hy,d,ys,paths⟩ := (mem_filter.mp hS).2
  obtain ⟨z,hz,dz,zx⟩ := more x hx y hy d
  have e := sub y z dz
  by_cases zs : z ∈ S
  · obtain ⟨p,hp,_,hq,he⟩ := paths z zs e.ne.symm
    refine ⟨z, hz, y, .cons e p, (Walk.cons_isCycle_iff p e).mpr ⟨hp,?_⟩,?_⟩
    · rw [Sym2.eq_swap]
      exact fun h => zx (he h)
    · -- Use the cyclic order starting at z for the predicate.
      change Q z z ((((Walk.cons e p).support.tail.map wv).sum + ((Walk.cons e p).edges.map we).sum))
      rw [cost_step]
      rw [add_comm]
      exact step z y z _ hq dz
  · have hg : good (insert z S) := by
      refine ⟨y,hy,z,hz,dz,mem_insert_self _ _,?_⟩
      intro u hus uz
      have us := (mem_insert.mp hus).resolve_left uz
      by_cases uy : u = y
      · subst u
        refine ⟨.cons e .nil, by simp [e.ne], ?_, ?_, fun _ => rfl⟩
        · simp [ys]
        · rw [cost_step]
          simpa using one y z dz
      obtain ⟨p,hp,hsub,hq,_⟩ := paths u us uy
      refine ⟨p.concat e, hp.concat (fun h => zs (hsub z h)) e, ?_, ?_, ?_⟩
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro v (hv|rfl)
        · exact mem_insert_of_mem (hsub v hv)
        · exact mem_insert_self _ _
      · rw [cost_end]
        exact step u y z _ hq dz
      · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (h|h)
        · exact (zs (hsub z (p.snd_mem_support_of_mem_edges h))).elim
        · rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
          · exact h
          · exact (uz h).elim
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem zs] at this
    omega

variable [Fintype V] [DecidableEq A] (C : Finset A)
  (hc : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ∈ C)
  (free : ∀ r g : A, (∀ n : ℕ, r + n • g ∈ C) → g = 0)
  (nz : (0 : A) ∉ C)

omit [DecidableEq A] in
include free in
lemma fixed_set {S : Finset A} {g : A} (ne : S.Nonempty)
    (fit : ∃ a, ∀ r ∈ S, r + a ∈ C)
    (tr : ∀ r ∈ S, r + g ∈ S) : g = 0 := by
  obtain ⟨r,hr⟩ := ne
  obtain ⟨a,ha⟩ := fit
  apply free (r + a)
  intro n
  have hn : r + n • g ∈ S := by
    induction n with
    | zero => simpa using hr
    | succ n ih => simpa [succ_nsmul, add_assoc] using tr _ ih
  rw [add_right_comm]
  exact ha _ hn

variable (D : V → V → Prop) (sub : ∀ x y, D x y → G.Adj x y)
  (anti : ∀ x y, D x y → D y x → (we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0)

include hc free nz sub anti in
lemma sink (U : Finset V) (R : V → Finset A)
    (ne : ∃ x ∈ U, (R x).Nonempty)
    (fit : ∀ x ∈ U, ∃ a, ∀ r ∈ R x, r + a ∈ C) :
    ∃ v ∈ U, ∀ y ∈ U, D y v →
      (R y).card < ((R y) ∪ (R v).image (fun r => r + (we s(v,y) + wv y))).card := by
  classical
  let F := fun x y => D y x ∧ ∀ r ∈ R x, r + (we s(x,y) + wv y) ∈ R y
  obtain ⟨w,hw,pw⟩ := ne
  obtain ⟨m,hm,top⟩ := exists_max_image U (fun x => (R x).card) ⟨w,hw⟩
  let T := U.filter (fun x => (R m).card ≤ (R x).card)
  have mt : m ∈ T := mem_filter.mpr ⟨hm,le_rfl⟩
  have nt : ∀ x ∈ T, (R x).Nonempty := by
    intro x hx
    exact card_pos.mp ((card_pos.mpr pw).trans_le ((top w hw).trans (mem_filter.mp hx).2))
  by_contra! fail
  have out : ∀ x ∈ T, ∃ y ∈ T, F x y := by
    intro x hx
    obtain ⟨y,hy,d,le⟩ := fail x (mem_filter.mp hx).1
    let S := (R x).image (fun r => r + (we s(x,y) + wv y))
    have he : R y = R y ∪ S := eq_of_subset_of_card_le subset_union_left le
    have hs : S ⊆ R y := he.symm ▸ (show S ⊆ R y ∪ S from subset_union_right)
    have le' := card_le_card hs
    dsimp [S] at le'
    rw [card_image_of_injective _ (add_left_injective _)] at le'
    exact ⟨y, mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.trans le'⟩, d, image_subset_iff.mp hs⟩
  have more : ∀ x ∈ T, ∀ y ∈ T, F x y → ∃ z ∈ T, F y z ∧ z ≠ x := by
    intro x hx y hy f
    obtain ⟨z,hz,hf⟩ := out y hy
    refine ⟨z,hz,hf,?_⟩
    rintro rfl
    apply anti _ _ hf.1 f.1
    apply fixed_set C free (nt z hx) (fit z (mem_filter.mp hx).1)
    intro r hr
    rw [← add_assoc]
    exact hf.2 _ (f.2 _ hr)
  let Q := fun x y a => ∀ r ∈ R x, r + a ∈ R y
  obtain ⟨b,hb,u,c,hc',hq⟩ := circuit wv we T F Q
    (fun x y f => (sub y x f.1).symm) ⟨m,mt,out m mt⟩ more
    (fun _ _ f => f.2) (by
      intro x y z a h f r hr
      rw [← add_assoc]
      exact f.2 _ (h _ hr))
  have eq := fixed_set C free (nt b hb) (fit b (mem_filter.mp hb).1) hq
  exact nz (eq ▸ hc u c hc')

include hc in
lemma leaf [DecidableRel G.Adj] (two : ∀ g ∈ C, g + g ≠ 0)
    (T : Finset V) (nt : T.Nonempty) :
    ∃ x ∈ T, (T.filter (fun y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0)).card ≤ 1 := by
  classical
  let F := fun x y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0
  by_contra! fail
  have out : ∀ y ∈ T, ∀ x, ∃ z ∈ T, F y z ∧ z ≠ x := by
    intro y hy x
    by_contra! hn
    have h : T.filter (F y) ⊆ {x} := by
      intro z hz
      obtain ⟨hz',f⟩ := mem_filter.mp hz
      exact mem_singleton.mpr (hn z hz' f)
    exact (not_le.mpr (fail y hy)) ((card_le_card h).trans (by simp))
  obtain ⟨v,hv⟩ := nt
  obtain ⟨w,hw,f,_⟩ := out v hv v
  let Q := fun x y (a : A) => a + a + wv x = wv y
  obtain ⟨b,_,u,c,hc',hq⟩ := circuit wv we T F Q
    (fun _ _ e => e.1) ⟨v,hv,w,hw,f⟩ (fun x _ y hy _ => out y hy x)
    (by
      intro x y d
      have h := d.2
      rw [show s(y,x) = s(x,y) from Sym2.eq_swap] at h
      dsimp [Q]
      calc
        _ = ((we s(x,y) + wv y) + (we s(x,y) + wv x)) + wv y := by abel
        _ = _ := by rw [h,zero_add])
    (by
      intro x y z a q d
      have h := d.2
      rw [show s(z,y) = s(y,z) from Sym2.eq_swap] at h
      dsimp [Q] at q ⊢
      calc
        _ = (a + a + wv x) + ((we s(y,z) + wv z) + (we s(y,z) + wv y)) - wv y + wv z := by abel
        _ = _ := by rw [q,h,add_zero,sub_self,zero_add])
  exact two _ (hc u c hc') (by dsimp [Q] at hq; exact add_right_cancel (hq.trans (zero_add _).symm))
variable [Fintype A]

include nz in
lemma prime_free (pr : (Fintype.card A).Prime) (r g : A)
    (h : ∀ n : ℕ, r + n • g ∈ C) : g = 0 := by
  have lt : C.card < Fintype.card A := (card_lt_iff_ne_univ C).mpr
    (fun he => nz (he.symm ▸ mem_univ _))
  rcases pr.eq_one_or_self_of_dvd _ (addOrderOf_dvd_card (x := g)) with e|e
  · simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf g ∣ 1 by rw [e]))
  have le : (range (addOrderOf g)).card ≤ C.card := by
    apply card_le_card_of_injOn (fun n : ℕ => r + n • g)
    · exact fun n _ => h n
    · intro i hi j hj eq
      exact nsmul_injOn_Iio_addOrderOf (x := g) (mem_range.mp hi) (mem_range.mp hj)
        (add_left_cancel eq)
  rw [card_range,e] at le
  omega

end Growth

variable {V A : Type} [Fintype V] [DecidableEq V] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {G : SimpleGraph V} [DecidableRel G.Adj]
  (wv : V → A) (we : Sym2 V → A)
  (pr : (Fintype.card A).Prime)
  (safe : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ≠ 0)
  (D : V → V → Prop) [DecidableRel D]
  (sub : ∀ x y, D x y → G.Adj x y)
  (anti : ∀ x y, D x y → D y x → (we s(x,y)+wv y)+(we s(y,x)+wv x) ≠ 0)

omit [DecidableRel G.Adj] [DecidableRel D] in
include pr safe sub anti in
lemma select_positive (F : Finset V) (R : V → Finset A) (k : ℕ)
    (kl : k < Fintype.card A) (has : ∃ x ∈ F, (R x).Nonempty) :
    ∃ v ∈ F, (R v).Nonempty ∧ ∀ y ∈ F, D y v →
      k < (R y ∪ (R v).image (fun a => a+(we s(v,y)+wv y))).card ∨
      (R y).card < (R y ∪ (R v).image (fun a => a+(we s(v,y)+wv y))).card := by
  classical
  by_cases big : ∃ v ∈ F, k < (R v).card
  · obtain ⟨v,hv,g⟩ := big
    refine ⟨v,hv,card_pos.mp (by omega),fun y _ _ => Or.inl ?_⟩
    apply lt_of_lt_of_le _ (card_le_card subset_union_right)
    rwa [card_image_of_injective _ (add_left_injective _)]
  push Not at big
  let C := univ.erase (0 : A)
  have nz : (0 : A) ∉ C := notMem_erase _ _
  have hc : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ∈ C :=
    fun x c h => mem_erase.mpr ⟨safe x c h,mem_univ _⟩
  let P := F.filter (fun x => (R x).Nonempty)
  have fit : ∀ x ∈ P, ∃ a, ∀ r ∈ R x, r+a ∈ C := by
    intro x hx
    have lt := (big x (mem_filter.mp hx).1).trans_lt kl
    obtain ⟨a,na⟩ := exists_mem_notMem_of_card_lt_card
      (show (R x).card < univ.card by rwa [card_univ])
    refine ⟨-a,fun r hr => mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    exact fun e => na.2 ((sub_eq_zero.mp (by rwa [sub_eq_add_neg] : r-a=0)) ▸ hr)
  obtain ⟨x,hx,non⟩ := has
  obtain ⟨v,hv,up⟩ := sink wv we C hc (prime_free C nz pr) nz D sub anti P R
    ⟨x,mem_filter.mpr ⟨hx,non⟩,non⟩ fit
  obtain ⟨vf,nv⟩ := mem_filter.mp hv
  refine ⟨v,vf,nv,fun y hy d => Or.inr ?_⟩
  by_cases n : (R y).Nonempty
  · exact up y (mem_filter.mpr ⟨hy,n⟩) d
  rw [not_nonempty_iff_eq_empty.mp n,empty_union,card_empty]
  exact card_pos.mpr (nv.image _)

omit [DecidableRel G.Adj] in
include pr safe sub anti in
set_option maxHeartbeats 800000 in
lemma terminal (K : Finset A) (kl : K.card < Fintype.card A)
    (F : Finset V) (t : V) (tn : t ∉ F) (endlink : ∃ x ∈ F, G.Adj x t)
    (R : V → Finset A)
    (live : ∀ Y ⊆ F, Y.Nonempty → ∀ z ∈ insert t F, ∃ x ∈ Y,
      (R x).Nonempty ∨ ∃ y ∈ insert t F, y ∉ Y ∧ y ≠ z ∧ G.Adj x y)
    (count : ∀ x ∈ F, K.card < (R x).card ∨
      K.card + 2 ≤ (R x).card + ((insert t F).filter (D x)).card)
    (finish : ∀ x ∈ F, ∀ p : G.Walk x t, p.IsPath → (∀ u ∈ p.support, u ∈ insert t F) →
      ∀ r ∈ R x, r+((p.support.tail.map wv).sum+(p.edges.map we).sum) ∈ K) : False := by
  classical
  induction F using Finset.strongInductionOn generalizing t R with
  | _ F ih =>
    obtain ⟨b,hb,bt⟩ := endlink
    have start : ∃ x ∈ F, (R x).Nonempty := by
      obtain ⟨x,hx,h⟩ := live F Subset.rfl ⟨b,hb⟩ t (mem_insert_self _ _)
      refine ⟨x,hx,h.resolve_right ?_⟩
      rintro ⟨y,hy,yn,yt,_⟩
      exact yn ((mem_insert.mp hy).resolve_left yt)
    by_cases unique : ∀ x ∈ F, G.Adj x t → x = b
    · have bs : (R b).card ≤ K.card := by
        let p : G.Walk b t := .cons bt .nil
        let a := (p.support.tail.map wv).sum + (p.edges.map we).sum
        have le := card_le_card (show (R b).image (fun r => r+a) ⊆ K from
          image_subset_iff.mpr (finish b hb p (by simp [p,bt.ne]) (by simp [p,hb])))
        rwa [card_image_of_injective _ (add_left_injective _)] at le
      have nb : ∃ x ∈ F.erase b, G.Adj x b := by
        by_contra! no
        have s : (insert t F).filter (D b) ⊆ {t} := by
          intro x hx
          obtain ⟨xm,d⟩ := mem_filter.mp hx
          have xb := (sub _ _ d).symm
          exact mem_singleton.mpr ((mem_insert.mp xm).resolve_right
            fun h => no x (mem_erase.mpr ⟨xb.ne,h⟩) xb)
        have le := card_le_card s
        rw [card_singleton] at le
        have := count b hb
        omega
      let S := fun x => (R x).image (fun r => r+(we s(b,t)+wv t))
      refine ih _ (erase_ssubset hb) b (notMem_erase _ _) nb S ?_ ?_ ?_
      · rw [insert_erase hb]
        intro Y yf ne z zf
        obtain ⟨x,hx,h⟩ := live Y (yf.trans (erase_subset _ _)) ne z (mem_insert_of_mem zf)
        refine ⟨x,hx,?_⟩
        rcases h with h|⟨y,hy,ny,yz,e⟩
        · exact .inl (h.image _)
        · obtain ⟨xb,xf⟩ := mem_erase.mp (yf hx)
          exact .inr ⟨y,(mem_insert.mp hy).resolve_left (fun a => xb (unique x xf (a ▸ e))),ny,yz,e⟩
      · intro x hx
        obtain ⟨xb,xf⟩ := mem_erase.mp hx
        have d := count x xf
        have nt : ¬D x t := fun e => xb (unique x xf (sub _ _ e))
        rw [filter_insert,if_neg nt] at d
        dsimp [S]
        rwa [insert_erase hb,card_image_of_injective _ (add_left_injective _)]
      · intro x hx p hp sp a ha
        rw [insert_erase hb] at sp
        obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
        have h := finish x (mem_of_mem_erase hx) (p.concat bt)
          (hp.concat (fun m => tn (sp _ m)) bt) (by
            intro u hu
            rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hu
            rcases hu with h|rfl
            · exact mem_insert_of_mem (sp u h)
            · exact mem_insert_self _ _) r hr
        rw [cost_end] at h
        rwa [add_assoc,add_comm (we s(b,t)+wv t)]
    obtain ⟨v,hv,nv,up⟩ := select_positive wv we pr safe D sub anti F R K.card kl start
    have nl : ∃ x ∈ F.erase v, G.Adj x t := by
      by_cases bv : b = v
      · subst b
        push Not at unique
        obtain ⟨x,xf,e,xv⟩ := unique
        exact ⟨x,mem_erase.mpr ⟨xv,xf⟩,e⟩
      exact ⟨b,mem_erase.mpr ⟨bv,hb⟩,bt⟩
    let S := fun x => if G.Adj x v then R x ∪ (R v).image (fun r => r+(we s(v,x)+wv x)) else R x
    have inc : ∀ x, R x ⊆ S x := by
      intro x
      dsimp [S]
      split
      · exact subset_union_left
      · exact Subset.rfl
    have vt : v ≠ t := by rintro rfl; exact tn hv
    refine ih _ (erase_ssubset hv) t (fun h => tn (mem_of_mem_erase h)) nl S ?_ ?_ ?_
    · intro Y yf ne z zm
      obtain ⟨x,hx,h⟩ := live Y (yf.trans (erase_subset _ _)) ne z
        (insert_subset_insert t (erase_subset _ _) zm)
      refine ⟨x,hx,?_⟩
      rcases h with h|⟨y,hy,ny,yz,e⟩
      · exact .inl (h.mono (inc _))
      by_cases yv : y = v
      · subst y
        left
        simp only [S,if_pos e]
        exact (nv.image _).mono subset_union_right
      right
      rw [← erase_insert_of_ne vt.symm]
      exact ⟨y,mem_erase.mpr ⟨yv,hy⟩,ny,yz,e⟩
    · intro x hx
      have xf := mem_of_mem_erase hx
      have le := card_le_card (inc x)
      have d := count x xf
      rw [← erase_insert_of_ne vt.symm,filter_erase]
      by_cases dx : D x v
      · have g := up x xf dx
        have drop := card_erase_add_one (mem_filter.mpr ⟨mem_insert_of_mem hv,dx⟩ :
          v ∈ (insert t F).filter (D x))
        simp only [S,if_pos (sub _ _ dx)] at le ⊢
        omega
      rw [erase_eq_of_notMem (by simp [dx])]
      omega
    · intro x hx p hp sp a ha
      have sx := fun u hu => insert_subset_insert t (erase_subset v F) (sp u hu)
      have h := finish x (mem_of_mem_erase hx) p hp sx
      by_cases e : G.Adj x v
      · simp only [S,if_pos e,mem_union,mem_image] at ha
        rcases ha with m|⟨r,hr,rfl⟩
        · exact h _ m
        have np : v ∉ p.support := fun m =>
          vt ((mem_insert.mp (sp _ m)).resolve_right (notMem_erase _ _))
        have h' := finish v hv (.cons e.symm p) (hp.cons np) (by
          intro y hy
          rw [Walk.support_cons,List.mem_cons] at hy
          rcases hy with rfl|m
          · exact mem_insert_of_mem hv
          · exact sx _ m) _ hr
        rwa [cost_step,← add_assoc] at h'
      exact h a (by simpa [S,e] using ha)

include pr safe in
lemma count_order (odd : 3 ≤ Fintype.card A) (X : Finset V) :
    ∃ f : V → ℕ, (∀ x ∉ X, f x = 0) ∧ (∀ x ∈ X, 0 < f x) ∧
    ∀ x ∈ X, ∀ W : Finset V,
      (W.filter (G.Adj x)).card ≤
        (W.filter (fun y => G.Adj x y ∧
          ((we s(x,y)+wv y)+(we s(y,x)+wv x) ≠ 0 ∨ f y < f x))).card + 1 := by
  classical
  let C := univ.erase (0 : A)
  have hc : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ∈ C :=
    fun x c h => mem_erase.mpr ⟨safe x c h,mem_univ _⟩
  have two : ∀ g ∈ C, g+g ≠ 0 := by
    intro g h e
    have dv : addOrderOf g ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa [two_nsmul])
    rcases pr.eq_one_or_self_of_dvd _ (addOrderOf_dvd_card (x := g)) with he|he
    · apply (mem_erase.mp h).1
      simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf g ∣ 1 by rw [he])
    rw [he] at dv
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  let N := fun x y => G.Adj x y ∧ (we s(x,y)+wv y)+(we s(y,x)+wv x) = 0
  suffices h : ∃ f : V → ℕ, (∀ x ∉ X, f x = 0) ∧ (∀ x ∈ X, 0 < f x) ∧
      ∀ x ∈ X, (univ.filter (fun y => N x y ∧ f x ≤ f y)).card ≤ 1 by
    obtain ⟨f,z,p,b⟩ := h
    refine ⟨f,z,p,?_⟩
    intro x hx W
    let P := fun y => (we s(x,y)+wv y)+(we s(y,x)+wv x) ≠ 0 ∨ f y < f x
    have le := card_le_card (show W.filter (G.Adj x) ⊆
        (W.filter (G.Adj x)).filter P ∪ univ.filter (fun y => N x y ∧ f x ≤ f y) from by
      intro y h
      by_cases g : P y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,g⟩)
      dsimp [P] at g
      push Not at g
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨(mem_filter.mp h).2,g.1⟩,g.2⟩))
    exact le.trans ((card_union_le _ _).trans (Nat.add_le_add
      (by rw [filter_filter]) (b x hx)))
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · obtain ⟨x,hx,low⟩ := leaf wv we C hc two X ne
      obtain ⟨f,z,p,b⟩ := ih _ (erase_ssubset hx)
      let g := fun y => if y ∈ X then f y+1 else 0
      refine ⟨g,fun y hy => by simp [g,hy],fun y hy => by simp [g,hy],?_⟩
      intro y hy
      have gp : 0 < g y := by simp [g,hy]
      by_cases eq : y = x
      · subst y
        apply le_trans _ low
        apply card_le_card
        intro t ht
        obtain ⟨_,nt,lt⟩ := mem_filter.mp ht
        have tx : t ∈ X := by by_contra h; simp [g,h,hx] at lt
        exact mem_filter.mpr ⟨tx,nt⟩
      apply le_trans _ (b y (mem_erase.mpr ⟨eq,hy⟩))
      apply card_le_card
      intro t ht
      obtain ⟨_,nt,lt⟩ := mem_filter.mp ht
      have tx : t ∈ X := by by_contra h; simp [g,h,hy] at lt
      exact mem_filter.mpr ⟨mem_univ _,nt,by simpa [g,hy,tx] using lt⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0,by simp⟩

include pr safe in
lemma spectrum (odd : 3 ≤ Fintype.card A) (X : Finset V) (a b : V) (ab : a ≠ b)
    (an : a ∉ X) (bn : b ∉ X) (ne : X.Nonempty)
    (boundary : ∀ Y ⊆ X, Y.Nonempty → ∀ z ∈ insert a (insert b X),
      ∃ x ∈ Y, ∃ y ∈ insert a (insert b X), y ∉ Y ∧ y ≠ z ∧ G.Adj x y)
    (d : ℕ) (dp : d ≤ Fintype.card A)
    (deg : ∀ x ∈ X, d+2 ≤ ((insert a (insert b X)).filter (G.Adj x)).card)
    (K : Finset A)
    (spec : ∀ p : G.Walk a b, p.IsPath → 1 < p.length →
      (∀ u ∈ p.support.tail, u ∈ insert b X) →
      (p.support.tail.map wv).sum+(p.edges.map we).sum ∈ K) : d ≤ K.card := by
  classical
  by_contra! lt
  obtain ⟨f,z,pos,good⟩ := count_order wv we pr safe odd X
  let E := fun x y => G.Adj x y ∧ ((we s(x,y)+wv y)+(we s(y,x)+wv x) ≠ 0 ∨ f y < f x)
  have sub : ∀ x y, E x y → G.Adj x y := fun _ _ h => h.1
  have anti : ∀ x y, E x y → E y x → (we s(x,y)+wv y)+(we s(y,x)+wv x) ≠ 0 := by
    intro x y e e' h
    exact (e.2.resolve_left (not_not.mpr h)).not_ge
      (e'.2.resolve_left (not_not.mpr (by rwa [add_comm]))).le
  let R := fun x => if G.Adj a x then ({we s(a,x)+wv x} : Finset A) else ∅
  obtain ⟨x,hx,y,my,yn,ya,e⟩ := boundary X Subset.rfl ne a (mem_insert_self _ _)
  have yb := (mem_insert.mp ((mem_insert.mp my).resolve_left ya)).resolve_right yn
  refine terminal wv we pr safe E sub anti K (lt.trans_le dp) X b bn ⟨x,hx,yb ▸ e⟩ R ?_ ?_ ?_
  · intro Y yx ny t tm
    obtain ⟨u,hu,v,hv,nv,vt,uv⟩ := boundary Y yx ny t (mem_insert_of_mem tm)
    refine ⟨u,hu,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · left
      simp [R,uv.symm]
    · exact .inr ⟨v,h,nv,vt,uv⟩
  · intro u hu
    right
    have le : d+2 ≤ ((insert a (insert b X)).filter (E u)).card + 1 :=
      (deg u hu).trans (good u hu _)
    rw [filter_insert] at le
    split at le
    next h =>
      have up := card_insert_le a ((insert b X).filter (E u))
      simp only [R,if_pos (sub _ _ h).symm,card_singleton]
      omega
    next => omega
  · intro u hu p hp sp r hr
    by_cases eu : G.Adj a u
    · simp only [R,if_pos eu,mem_singleton] at hr
      subst r
      have np : a ∉ p.support := fun m =>
        an ((mem_insert.mp (sp _ m)).resolve_left ab)
      have ub : u ≠ b := by rintro rfl; exact bn hu
      have len : 0 < p.length := by
        cases p with
        | nil => contradiction
        | cons => simp
      have h := spec (.cons eu p) (hp.cons np) (by simpa) (by simpa using sp)
      rwa [cost_step] at h
    · simp [R,eu] at hr

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq A] [Fintype A] in
include safe in
lemma avoiding (X Y : Finset V) (dis : Disjoint X Y) (a b : V)
    (p : G.Walk a b) (q : G.Walk b a) (hp : p.IsPath) (hq : q.IsPath) (len : 1 < p.length)
    (px : ∀ z ∈ p.support.tail, z ∈ insert b X)
    (qy : ∀ z ∈ q.support.tail, z ∈ insert a Y) :
    ((p.support.tail.map wv).sum + (p.edges.map we).sum) +
      ((q.support.tail.map wv).sum + (q.edges.map we).sum) ≠ 0 := by
  have da := hp.support_nodup
  have db := hq.support_nodup
  rw [← Walk.cons_tail_support,List.nodup_cons] at da db
  have dj : p.support.tail.Disjoint q.support.tail := by
    apply List.disjoint_left.mpr
    intro z zp zq
    have za : z ≠ a := fun e => da.1 (e ▸ zp)
    have zb : z ≠ b := fun e => db.1 (e ▸ zq)
    exact Finset.disjoint_left.mp dis ((mem_insert.mp (px _ zp)).resolve_left zb)
      ((mem_insert.mp (qy _ zq)).resolve_left za)
  have h := safe a (p.append q) (hp.isCycle_append hq dj (.inl len))
  unfold cycleWeight at h
  rw [Walk.tail_support_append,Walk.edges_append,List.map_append,List.map_append,
    List.sum_append,List.sum_append] at h
  rwa [add_add_add_comm] at h

include pr safe in
lemma separated_bound (odd : 3 ≤ Fintype.card A) (X Y : Finset V)
    (dis : Disjoint X Y) (a b : V) (ab : a ≠ b) (d : ℕ) (dp : d ≤ Fintype.card A)
    (side : ∀ Z ∈ ({X,Y} : Finset (Finset V)), Z.Nonempty ∧ a ∉ Z ∧ b ∉ Z ∧
      (∀ T ⊆ Z, T.Nonempty → ∀ z ∈ insert a (insert b Z),
        ∃ x ∈ T, ∃ y ∈ insert a (insert b Z), y ∉ T ∧ y ≠ z ∧ G.Adj x y) ∧
      ∀ x ∈ Z, d+2 ≤ ((insert a (insert b Z)).filter (G.Adj x)).card) :
    2*d ≤ Fintype.card A := by
  classical
  obtain ⟨nx,ax,bx,bnd,dx⟩ := side X (by simp)
  obtain ⟨ny,ay,by',bny,dy⟩ := side Y (by simp)
  let K : Finset A := univ.filter (fun r => ∃ p : G.Walk a b, p.IsPath ∧ 1 < p.length ∧
    (∀ z ∈ p.support.tail, z ∈ insert b X) ∧
    (p.support.tail.map wv).sum + (p.edges.map we).sum = r)
  have left := spectrum wv we pr safe odd X a b ab ax bx nx bnd d dp dx K
    (fun p h l m => mem_filter.mpr ⟨mem_univ _,p,h,l,m,rfl⟩)
  let B := K.image (fun r => -r)
  have right : d ≤ (univ \ B).card := by
    apply spectrum wv we pr safe odd Y b a ab.symm by' ay ny _ d dp _ (univ \ B)
    · intro q hq _ qy
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h
      obtain ⟨r,rk,eq⟩ := mem_image.mp h
      obtain ⟨_,p,hp,l,px,rfl⟩ := mem_filter.mp rk
      apply avoiding wv we safe X Y dis a b p q hp hq l px qy
      rw [← eq,add_neg_cancel]
    · rw [insert_comm]
      exact bny
    · rw [insert_comm]
      exact dy
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at right
  have cb : B.card = K.card := card_image_of_injective _ neg_injective
  have le : K.card ≤ Fintype.card A := card_le_univ _
  omega

omit [DecidableRel G.Adj] in
lemma core [Nontrivial V] (G : SimpleGraph V) :
    ∃ U : Finset V, U.Nonempty ∧ ∃ c ∉ U,
      (∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U) ∧
      ∀ X ⊂ U, X.Nonempty → ∀ z : V, ∃ x ∈ X, ∃ y ∉ X, y ≠ z ∧ G.Adj x y := by
  classical
  let ok := fun U : Finset V => U.Nonempty ∧ ∃ c ∉ U, ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U
  obtain ⟨v,w,vw⟩ := exists_pair_ne V
  have ex : (univ.filter ok).Nonempty := by
    refine ⟨univ.erase v,mem_filter.mpr ⟨mem_univ _,⟨w,by simp [vw.symm]⟩,v,notMem_erase _ _,?_⟩⟩
    intro x hx y _
    rw [insert_erase (mem_univ _)]
    exact mem_univ _
  obtain ⟨U,hU,small⟩ := exists_min_image _ Finset.card ex
  obtain ⟨ne,c,cn,near⟩ := (mem_filter.mp hU).2
  refine ⟨U,ne,c,cn,near,?_⟩
  intro X xu nx z
  by_contra! fail
  have ok' : ok X := by
    refine ⟨nx,?_⟩
    by_cases zx : z ∈ X
    · refine ⟨c,fun h => cn (xu.1 h),fun x hx y e => mem_insert_of_mem ?_⟩
      by_contra yn
      exact fail x hx y yn (fun h => yn (h.symm ▸ zx)) e
    refine ⟨z,zx,fun x hx y e => ?_⟩
    by_cases yn : y ∈ X
    · exact mem_insert_of_mem yn
    exact mem_insert.mpr (.inl (by by_contra yz; exact fail x hx y yn yz e))
  exact (card_lt_card xu).not_ge (small _ (mem_filter.mpr ⟨mem_univ _,ok'⟩))

omit [Fintype V] [DecidableRel G.Adj] in
lemma smaller_split (U S X Y : Finset V)
    (xu : X ⊆ U) (yu : Y ⊆ U) (ny : Y.Nonempty)
    (dis : Disjoint X Y)
    (small : ∀ D : Finset V, D.card < S.card → ∀ T ⊆ U \ D, T.Nonempty →
      ∀ Z ⊆ U \ D, Z.Nonempty → T ∪ Z = U \ D → Disjoint T Z →
      ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y)
    (T : Finset V) (tx : T ⊆ X) (nt : T.Nonempty)
    (D : Finset V) (dl : D.card < S.card) (dy : Disjoint D Y) :
    ∃ x ∈ T, ∃ y ∈ U, y ∉ T ∧ y ∉ D ∧ G.Adj x y := by
  classical
  let R := D \ T
  have rl := (card_le_card (show R ⊆ D from sdiff_subset)).trans_lt dl
  have ts : T ⊆ U \ R := fun x h => mem_sdiff.mpr ⟨xu (tx h),
    fun m => (mem_sdiff.mp m).2 h⟩
  let Z := (U \ R) \ T
  have nz : Z.Nonempty := by
    obtain ⟨y,hy⟩ := ny
    exact ⟨y,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yu hy,fun h =>
      Finset.disjoint_left.mp dy (mem_sdiff.mp h).1 hy⟩,fun h =>
      Finset.disjoint_left.mp dis (tx h) hy⟩⟩
  have cover : T ∪ Z = U \ R := union_sdiff_of_subset ts
  obtain ⟨x,hx,y,hy,e⟩ := small R rl T ts nt Z sdiff_subset nz cover
    (Finset.disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h))
  obtain ⟨h,yn⟩ := mem_sdiff.mp hy
  exact ⟨x,hx,y,(mem_sdiff.mp h).1,yn,fun m => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨m,yn⟩),e⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma side_boundary (U S X Y : Finset V) (c : V)
    (near : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U)
    (mini : ∀ Z ⊂ U, Z.Nonempty → ∀ z : V, ∃ x ∈ Z, ∃ y ∉ Z, y ≠ z ∧ G.Adj x y)
    (xs : X ⊆ U \ S) (ys : Y ⊆ U \ S) (ny : Y.Nonempty)
    (cover : X ∪ Y = U \ S) (dis : Disjoint X Y)
    (apart : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (small : ∀ D : Finset V, D.card < S.card → ∀ T ⊆ U \ D, T.Nonempty →
      ∀ Z ⊆ U \ D, Z.Nonempty → T ∪ Z = U \ D → Disjoint T Z →
      ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y)
    {a b : V} (ab : a ≠ b) (ax : a ∉ Y) (bx : b ∉ Y)
    (pick : insert c S ⊆ {a,b} ∨ (a ∈ S ∧ b ∈ S))
    (T : Finset V) (tx : T ⊆ X) (nt : T.Nonempty) (z : V) (zm : z ∈ insert a (insert b X)) :
    ∃ x ∈ T, ∃ y ∈ insert a (insert b X), y ∉ T ∧ y ≠ z ∧ G.Adj x y := by
  have xu := xs.trans (show U \ S ⊆ U from sdiff_subset)
  have yu := ys.trans (show U \ S ⊆ U from sdiff_subset)
  have ret : ∀ x ∈ T, ∀ y ∈ U, y ∉ S → G.Adj x y → y ∈ X := by
    intro x hx y hy yn e
    have xy : y ∈ X ∪ Y := cover.symm ▸ (show y ∈ U \ S from mem_sdiff.mpr ⟨hy,yn⟩)
    exact (mem_union.mp xy).resolve_right (fun m => apart x (tx hx) y m e)
  rcases pick with both|⟨sa,sb⟩
  · obtain ⟨w,hw⟩ := ny
    have tu : T ⊂ U := ⟨tx.trans xu,fun h => Finset.disjoint_left.mp dis (tx (h (yu hw))) hw⟩
    obtain ⟨x,hx,y,yn,yz,e⟩ := mini T tu nt z
    refine ⟨x,hx,y,?_,yn,yz,e⟩
    by_cases h : y ∈ insert c S
    · have := both h
      simp only [mem_insert,mem_singleton] at this
      simp only [mem_insert]
      tauto
    obtain ⟨yc,ys'⟩ := not_or.mp (mt mem_insert.mpr h)
    exact mem_insert_of_mem (mem_insert_of_mem (ret x hx y
      ((mem_insert.mp (near x (xu (tx hx)) y e)).resolve_left yc) ys' e))
  let D := insert z ((S.erase a).erase b)
  have dl : D.card < S.card := by
    have := card_erase_add_one sa
    have := card_erase_add_one (mem_erase.mpr ⟨ab.symm,sb⟩)
    have := card_insert_le z ((S.erase a).erase b)
    dsimp [D]
    omega
  have dy : Disjoint D Y := by
    apply Finset.disjoint_left.mpr
    intro u ud uy
    rcases mem_insert.mp ud with rfl|m
    · rcases mem_insert.mp zm with rfl|m
      · exact ax uy
      rcases mem_insert.mp m with rfl|m
      · exact bx uy
      exact Finset.disjoint_left.mp dis m uy
    exact (mem_sdiff.mp (ys uy)).2 (mem_of_mem_erase (mem_of_mem_erase m))
  obtain ⟨x,hx,y,hy,yn,yd,e⟩ := smaller_split U S X Y xu yu ny dis small T tx nt D dl dy
  obtain ⟨yz,notboth⟩ := not_or.mp (mt mem_insert.mpr yd)
  refine ⟨x,hx,y,?_,yn,yz,e⟩
  by_cases ya : y = a
  · simp [ya]
  by_cases yb : y = b
  · simp [yb]
  have ns : y ∉ S := fun h => notboth (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,h⟩⟩)
  exact mem_insert_of_mem (mem_insert_of_mem (ret _ hx y hy ns e))

lemma degree_loss (G : SimpleGraph V) [DecidableRel G.Adj] (T Z : Finset V) (a b : V)
    (ab : a ≠ b) (am : a ∈ T) (bm : b ∈ T) (x : V)
    (near : ∀ y, G.Adj x y → y ∈ T ∨ y ∈ Z) :
    G.degree x + 2 ≤ ((insert a (insert b Z)).filter (G.Adj x)).card + T.card := by
  have le : G.neighborFinset x ⊆ (insert a (insert b Z)).filter (G.Adj x) ∪ (T.erase a).erase b := by
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    by_cases mem : y ∈ insert a (insert b Z)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,e⟩)
    simp only [mem_insert,not_or] at mem
    exact mem_union_right _ (mem_erase.mpr ⟨mem.2.1,mem_erase.mpr
      ⟨mem.1,(near _ e).resolve_right mem.2.2⟩⟩)
  have h := (card_le_card le).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h
  have := card_erase_add_one am
  have := card_erase_add_one (mem_erase.mpr ⟨ab.symm,bm⟩)
  omega

include pr safe in
set_option maxHeartbeats 800000 in
lemma high_core (odd : 3 ≤ Fintype.card A) (deg : Fintype.card A+1 ≤ G.minDegree)
    (U : Finset V) (c : V) (cn : c ∉ U)
    (near : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U)
    (mini : ∀ Z ⊂ U, Z.Nonempty → ∀ z : V, ∃ x ∈ Z, ∃ y ∉ Z, y ≠ z ∧ G.Adj x y)
    (D : Finset V) (dl : 2*D.card < Fintype.card A)
    (T Z : Finset V) (td : T ⊆ U \ D) (nt : T.Nonempty)
    (zd : Z ⊆ U \ D) (nz : Z.Nonempty) (cov : T ∪ Z = U \ D) (dj : Disjoint T Z) :
    ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y := by
  classical
  by_contra! no
  let cut := fun S : Finset V => ∃ X ⊆ U \ S, X.Nonempty ∧
    ∃ Y ⊆ U \ S, Y.Nonempty ∧ X ∪ Y = U \ S ∧ Disjoint X Y ∧
      ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y
  have hD : D ∈ univ.filter cut := mem_filter.mpr ⟨mem_univ _,T,td,nt,Z,zd,nz,cov,dj,no⟩
  obtain ⟨S,hS,ms⟩ := exists_min_image _ Finset.card ⟨D,hD⟩
  obtain ⟨X,xs,nx,Y,ys,ny,cover,dis,apart⟩ := (mem_filter.mp hS).2
  have sd := ms _ hD
  have su : S ⊆ U := by
    have e : U \ (S ∩ U) = U \ S := by ext; simp
    have h : cut (S ∩ U) := by
      dsimp [cut]
      rw [e]
      exact (mem_filter.mp hS).2
    exact (eq_of_subset_of_card_le inter_subset_left (ms _ (mem_filter.mpr ⟨mem_univ _,h⟩))) ▸
      (show S ∩ U ⊆ U from inter_subset_right)
  have small : ∀ D : Finset V, D.card < S.card → ∀ T ⊆ U \ D, T.Nonempty →
      ∀ Z ⊆ U \ D, Z.Nonempty → T ∪ Z = U \ D → Disjoint T Z →
      ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y := by
    intro R r A ar na B br nb un d
    by_contra! n
    exact r.not_ge (ms R (mem_filter.mpr ⟨mem_univ _,A,ar,na,B,br,nb,un,d,n⟩))
  have ne : S.Nonempty := by
    by_contra! emp
    have xu := xs.trans (show U \ S ⊆ U from sdiff_subset)
    obtain ⟨w,hw⟩ := ny
    obtain ⟨x,hx,y,yn,yc,e⟩ := mini X
      ⟨xu,fun l => Finset.disjoint_left.mp dis (l (mem_sdiff.mp (ys hw)).1) hw⟩ nx c
    have yu := (mem_insert.mp (near x (xu hx) y e)).resolve_left yc
    have m : y ∈ X ∪ Y := by rw [cover,emp]; simpa
    exact apart x hx y ((mem_union.mp m).resolve_left yn) e
  have cs : c ∉ S := fun h => cn (su h)
  have pair : ∃ a ∈ insert c S, ∃ b ∈ insert c S, a ≠ b ∧
      (insert c S ⊆ {a,b} ∨ (a ∈ S ∧ b ∈ S)) := by
    obtain ⟨a,ha⟩ := ne
    by_cases ex : ∃ b ∈ S, a ≠ b
    · obtain ⟨b,hb,ab⟩ := ex
      exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ab,.inr ⟨ha,hb⟩⟩
    push Not at ex
    refine ⟨c,mem_insert_self _ _,a,mem_insert_of_mem ha,fun h => cs (h.symm ▸ ha),.inl ?_⟩
    exact insert_subset_insert c (fun x h => mem_singleton.mpr (ex x h).symm)
  obtain ⟨a,am,b,bm,ab,pick⟩ := pair
  have side : ∀ L M : Finset V, L ⊆ U \ S → L.Nonempty → M ⊆ U \ S → M.Nonempty →
      L ∪ M = U \ S → Disjoint L M → (∀ x ∈ L, ∀ y ∈ M, ¬G.Adj x y) →
      L.Nonempty ∧ a ∉ L ∧ b ∉ L ∧
      (∀ P ⊆ L, P.Nonempty → ∀ z ∈ insert a (insert b L),
        ∃ x ∈ P, ∃ y ∈ insert a (insert b L), y ∉ P ∧ y ≠ z ∧ G.Adj x y) ∧
      ∀ x ∈ L, Fintype.card A - S.card + 2 ≤ ((insert a (insert b L)).filter (G.Adj x)).card := by
    intro L M ls nl ms' nm lm dis' anti'
    have out : ∀ x ∈ insert c S, x ∉ U \ S := by
      intro x hx hy
      rcases mem_insert.mp hx with rfl|h
      · exact cn (mem_sdiff.mp hy).1
      exact (mem_sdiff.mp hy).2 h
    refine ⟨nl,fun h => out _ am (ls h),fun h => out _ bm (ls h),
      side_boundary U S L M c near mini ls ms' nm lm dis' anti' small ab
        (fun h => out _ am (ms' h)) (fun h => out _ bm (ms' h)) pick,?_⟩
    intro x hx
    have lose := degree_loss G (insert c S) L a b ab am bm x (by
      intro y e
      by_cases yn : y ∈ insert c S
      · exact .inl yn
      obtain ⟨yc,sn⟩ := not_or.mp (mt mem_insert.mpr yn)
      have yu := (mem_insert.mp (near x (mem_sdiff.mp (ls hx)).1 y e)).resolve_left yc
      have m : y ∈ L ∪ M := by rw [lm]; exact mem_sdiff.mpr ⟨yu,sn⟩
      exact .inr ((mem_union.mp m).resolve_right (fun h => anti' _ hx _ h e)))
    rw [card_insert_of_notMem cs] at lose
    have dx := G.minDegree_le_degree x
    omega
  have bound := separated_bound wv we pr safe odd X Y dis a b ab
    (Fintype.card A - S.card) (Nat.sub_le _ _) (by
      intro L h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact side _ _ xs nx ys ny cover dis apart
      · exact side _ _ ys ny xs nx (by rwa [union_comm]) dis.symm
          (fun _ hy _ hx e => apart _ hx _ hy e.symm))
  omega

include pr safe in
lemma pinned (odd : 3 ≤ Fintype.card A) (deg : Fintype.card A+1 ≤ G.minDegree)
    (U : Finset V) (c : V) (cn : c ∉ U) (big : Fintype.card A+1 ≤ U.card)
    (near : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U)
    (mini : ∀ Z ⊂ U, Z.Nonempty → ∀ z : V, ∃ x ∈ Z, ∃ y ∉ Z, y ≠ z ∧ G.Adj x y)
    (b : V) (bu : b ∈ U) (e : G.Adj b c) :
    G.minDegree = Fintype.card A+1 ∧
      ∀ g : A, g ≠ 0 → ∃ p : G.Walk c b, (p.cons e).IsCycle ∧
        (∀ z ∈ p.support, z ∈ insert c U) ∧ cycleWeight G wv we (p.cons e) = g := by
  classical
  let X := U.erase b
  have un : insert b X = U := insert_erase bu
  have nx : X.Nonempty := card_pos.mp (by
    have := card_erase_add_one bu
    dsimp [X]
    omega)
  let l := we s(b,c)+wv c
  let K : Finset A := univ.filter (fun r => ∃ p : G.Walk c b, (p.cons e).IsCycle ∧
    (∀ z ∈ p.support, z ∈ insert c U) ∧ cycleWeight G wv we (p.cons e) = l+r)
  have lo : min (Fintype.card A) (G.minDegree - 2) ≤ K.card := by
    refine spectrum wv we pr safe odd X c b e.ne.symm (fun h => cn (mem_of_mem_erase h))
      (notMem_erase _ _) nx ?_ _ (min_le_left _ _) ?_ K ?_
    · rw [un]
      intro Y yx ny z _
      obtain ⟨x,hx,y,yn,yz,xy⟩ := mini Y (Finset.ssubset_of_subset_of_ssubset yx (erase_ssubset bu)) ny z
      exact ⟨x,hx,y,near x (mem_of_mem_erase (yx hx)) y xy,yn,yz,xy⟩
    · rw [un]
      intro x hx
      have le : G.neighborFinset x ⊆ (insert c U).filter (G.Adj x) := by
        intro y hy
        have xy := (G.mem_neighborFinset _ _).mp hy
        exact mem_filter.mpr ⟨near _ (mem_of_mem_erase hx) y xy,xy⟩
      have h := card_le_card le
      rw [card_neighborFinset_eq_degree] at h
      have := G.minDegree_le_degree x
      omega
    · intro p hp len ps
      rw [un] at ps
      have dj : (Walk.cons e .nil).support.tail.Disjoint p.support.tail := by
        apply List.disjoint_left.mpr
        intro z h m
        have eq : z = c := by simpa using h
        exact cn (eq ▸ ps z m)
      have hcy := (show (Walk.cons e .nil).IsPath by simp [e.ne]).isCycle_append hp dj (.inr len)
      refine mem_filter.mpr ⟨mem_univ _,p,by simpa using hcy,?_,?_⟩
      · intro z hz
        rw [← p.cons_tail_support,List.mem_cons] at hz
        exact mem_insert.mpr (hz.imp_right (ps z))
      · unfold cycleWeight
        exact cost_step wv we e p
  have sub : K ⊆ univ.erase (-l) := by
    intro r hr
    obtain ⟨_,p,h,_,eq⟩ := mem_filter.mp hr
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact safe _ _ h (by rw [eq,add_neg_cancel])
  have sz := card_erase_add_one (mem_univ (-l))
  rw [card_univ] at sz
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_⟩
  intro g gn
  have h : g-l ∈ K := by
    rw [eq]
    exact mem_erase.mpr ⟨fun m => gn (by rw [← sub_add_cancel g l,m,neg_add_cancel]),mem_univ _⟩
  obtain ⟨_,p,hp,ps,r⟩ := mem_filter.mp h
  exact ⟨p,hp,ps,r.trans (by abel)⟩

end Prime

section Dense
section Count
variable {X : Type} [DecidableEq X] (E : X → X → Prop) [DecidableRel E]
  (sy : ∀ x y, E x y → E y x) (ir : ∀ x, ¬ E x x)

include sy ir in
lemma total_insert (S : Finset X) (a : X) (ha : a ∉ S) :
    (∑ x ∈ insert a S, ((insert a S).filter (E x)).card) =
    (∑ x ∈ S, (S.filter (E x)).card) + 2 * (S.filter (E a)).card := by
  rw [sum_insert ha, filter_insert, if_neg (ir a)]
  have h : (∑ x ∈ S, ((insert a S).filter (E x)).card) =
      ∑ x ∈ S, ((S.filter (E x)).card + if E a x then 1 else 0) := by
    apply sum_congr rfl
    intro x _
    rw [filter_insert]
    by_cases ex : E x a
    · rw [if_pos ex, if_pos (sy _ _ ex), card_insert_of_notMem (by simp [ha])]
    · rw [if_neg ex, if_neg (mt (sy _ _) ex), add_zero]
  rw [h, sum_add_distrib, sum_boole (E a) S, Nat.cast_id]
  rw [two_mul]
  ac_rfl

include sy ir in
lemma dense_part [Fintype X] (good : Finset X → Prop) (d : ℕ) (pos : 0 < d)
    (start : ∃ S, good S ∧ S.Nonempty ∧ S.card * (2*d) ≤ ∑ x ∈ S, (S.filter (E x)).card)
    (sub : ∀ S T, good S → T ⊆ S → good T)
    (merge : ∀ (S : Finset X) a b, a ∉ S → b ∉ S → E a b →
      good (insert b (insert a S)) →
      ∃ c ∉ S, good (insert c S) ∧ S.filter (E c) = S.filter (E a) ∪ S.filter (E b)) :
    ∃ U : Finset X, good U ∧ U.Nonempty ∧ ∃ k : ℕ, d ≤ k ∧ U.card ≤ 2*k ∧
      ∀ x ∈ U, k ≤ (U.filter (E x)).card := by
  classical
  let ok := fun S : Finset X => good S ∧ S.Nonempty ∧
    S.card * (2*d) ≤ ∑ x ∈ S, (S.filter (E x)).card
  obtain ⟨W,hw⟩ := start
  obtain ⟨M,hm,mn⟩ := exists_min_image (univ.filter ok) Finset.card
    ⟨W,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  obtain ⟨gm,nm,dm⟩ := (mem_filter.mp hm).2
  have smaller : ∀ S : Finset X, good S → S.Nonempty → S.card < M.card →
      (∑ x ∈ S, (S.filter (E x)).card) < S.card * (2*d) := by
    intro S gs ns lt
    exact lt_of_not_ge fun le => lt.not_ge (mn S (mem_filter.mpr ⟨mem_univ _,gs,ns,le⟩))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le dm
  obtain ⟨a,ha,low⟩ := exists_min_image M (fun x => (M.filter (E x)).card) nm
  let U := M.filter (E a)
  have ma : M = insert a (M.erase a) := (insert_erase ha).symm
  have deg : 0 < U.card := by
    by_contra! h
    have ht' := total_insert E sy ir (M.erase a) a (notMem_erase _ _)
    rw [← ma] at ht'
    have emp : ((M.erase a).filter (E a)).card ≤ U.card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    by_cases ne : (M.erase a).Nonempty
    · have hsm := smaller _ (sub _ _ gm (erase_subset _ _)) ne
        (card_lt_card (erase_ssubset ha))
      have le := Nat.mul_le_mul_right (2*d) (card_le_card (erase_subset a M))
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty] at ht'
      simp only [filter_empty,card_empty,mul_zero,add_zero] at ht'
      have big := Nat.mul_pos (card_pos.mpr nm) (show 0 < 2*d by omega)
      omega
  have count : 2 ≤ M.card := by
    obtain ⟨b,hb⟩ := card_pos.mp deg
    have e := (mem_filter.mp hb).2
    have nb : b ≠ a := by rintro rfl; exact ir _ e
    have := card_pos.mpr (show (M.erase a).Nonempty from
      ⟨b,mem_erase.mpr ⟨nb,(mem_filter.mp hb).1⟩⟩)
    have := card_erase_add_one ha
    omega
  have bound : U.card ≤ 2*(d+t/2) := by
    have le : M.card * U.card ≤ M.card * (2*d) + t := by
      rw [← ht, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum low
    by_contra! bad
    have h₁ := Nat.mul_le_mul_left M.card (show 2*d+(2*(t/2)+1) ≤ U.card by omega)
    rw [Nat.mul_add] at h₁
    have h₂ := Nat.mul_le_mul_right (2*(t/2)+1) count
    omega
  refine ⟨U,sub _ _ gm (filter_subset _ _),card_pos.mp deg,d+t/2,by omega,bound,?_⟩
  intro b hb
  obtain ⟨bm,e⟩ := mem_filter.mp hb
  have ba : b ≠ a := by rintro rfl; exact ir _ e
  let S := (M.erase b).erase a
  have an : a ∉ S := notMem_erase _ _
  have bn : b ∉ S := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have bn' : b ∉ insert a S := by simp [ba,bn]
  have eq : insert b (insert a S) = M := by
    rw [show insert a S = M.erase b from insert_erase (mem_erase.mpr ⟨ba.symm,ha⟩),insert_erase bm]
  obtain ⟨c,cn,gc,ec⟩ := merge S a b an bn e (by rwa [eq])
  have mc : M.card = S.card + 1 + 1 := by
    rw [← eq,card_insert_of_notMem bn',card_insert_of_notMem an]
  have sm := smaller _ gc (insert_nonempty _ _) (by rw [card_insert_of_notMem cn]; omega)
  rw [total_insert E sy ir S c cn,ec,card_insert_of_notMem cn] at sm
  rw [← eq, total_insert E sy ir _ b bn',total_insert E sy ir S a an,
    filter_insert,if_pos (sy _ _ e),card_insert_of_notMem (by simp [an]),eq,mc,
    Nat.add_mul,one_mul] at ht
  have inter : S.filter (E a) ∩ S.filter (E b) ⊆ U.filter (E b) := by
    intro x hx
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_of_mem_erase
      (mem_of_mem_erase (mem_filter.mp xa).1),(mem_filter.mp xa).2⟩,(mem_filter.mp xb).2⟩
  have := card_le_card inter
  have := card_union_add_card_inter (S.filter (E a)) (S.filter (E b))
  omega
end Count

variable {V A : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
lemma join_path {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v ∈ p.support, v ∈ q.support → v = y) :
    (p.append q).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup,hq.support_nodup.tail,List.disjoint_left.mpr ?_⟩
  intro v hv hv'
  have ne := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at ne
  exact ne.1 (meet v hv (List.mem_of_mem_tail hv') ▸ hv')

lemma cross_path {B C : Finset V} (dis : Disjoint B C)
    (bl : ∀ x ∈ B, ∀ y ∈ B, ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ B)
    (cl : ∀ x ∈ C, ∀ y ∈ C, ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ C)
    {a b : V} (ha : a ∈ B) (hb : b ∈ C) (e : G.Adj a b)
    {x y : V} (hx : x ∈ B) (hy : y ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ B ∪ C := by
  obtain ⟨p,hp,sp⟩ := bl x hx a ha
  obtain ⟨q,hq,sq⟩ := cl b hb y hy
  have bp : b ∉ p.support := fun h => disjoint_left.mp dis (sp b h) hb
  refine ⟨(p.concat e).append q,join_path (hp.concat bp e) hq ?_,?_⟩
  · intro u hu hq'
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hu
    exact hu.resolve_left fun h => disjoint_left.mp dis (sp u h) (sq u hq')
  · intro u hu
    rw [Walk.mem_support_append_iff,Walk.support_concat,List.mem_append,List.mem_singleton] at hu
    rcases hu with (h|rfl)|h
    · exact mem_union_left _ (sp _ h)
    · exact mem_union_right _ hb
    · exact mem_union_right _ (sq _ h)

lemma blocks [Fintype V] [Nonempty V] [DecidableRel G.Adj] {d : ℕ}
    (pos : 0 < d) (deg : 2*d ≤ G.minDegree) :
    ∃ (E : Finset V → Finset V → Prop) (_ : DecidableRel E)
      (U : Finset (Finset V)) (k : ℕ),
      (∀ x y, E x y ↔ Disjoint x y ∧ ∃ a ∈ x, ∃ b ∈ y, G.Adj a b) ∧
      U.Nonempty ∧ d ≤ k ∧ U.card ≤ 2*k ∧
      (∀ x ∈ U, k ≤ (U.filter (E x)).card) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint x y) ∧
      ∀ B ∈ U, ∀ x ∈ B, ∀ y ∈ B, ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ B := by
  classical
  let E := fun x y : Finset V => Disjoint x y ∧ ∃ a ∈ x, ∃ b ∈ y, G.Adj a b
  have sy : ∀ x y, E x y → E y x := by
    rintro x y ⟨d,a,ha,b,hb,e⟩
    exact ⟨d.symm,b,hb,a,ha,e.symm⟩
  have ir : ∀ x, ¬ E x x := by
    rintro x ⟨dis,a,h,_⟩
    exact disjoint_left.mp dis h h
  let linked := fun B : Finset V => ∀ x ∈ B, ∀ y ∈ B,
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ B
  let good := fun S : Finset (Finset V) =>
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint x y) ∧ ∀ x ∈ S, linked x
  have start : ∃ S, good S ∧ S.Nonempty ∧ S.card * (2*d) ≤ ∑ x ∈ S, (S.filter (E x)).card := by
    let f := fun x : V => ({x} : Finset V)
    let S := univ.image f
    refine ⟨S,⟨?_,?_⟩,univ_nonempty.image f,?_⟩
    · simp only [S,mem_image]
      rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
      simp [f]
    · intro B h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp only [linked,f,mem_singleton]
      rintro _ rfl _ rfl
      exact ⟨.nil,by simp,by simp⟩
    · rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro B h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      have inj : Function.Injective f := fun _ _ h => by simpa [f] using h
      apply (deg.trans (G.minDegree_le_degree x)).trans
      rw [← card_neighborFinset_eq_degree,← card_image_of_injective _ inj]
      apply card_le_card
      intro B hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have adj := (G.mem_neighborFinset x y).mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ y),
        by simp [E,f,adj,adj.ne]⟩
  have sub : ∀ S T, good S → T ⊆ S → good T := fun _ _ h l =>
    ⟨fun x hx y hy => h.1 x (l hx) y (l hy),fun x hx => h.2 x (l hx)⟩
  have merge : ∀ S a b, a ∉ S → b ∉ S → E a b →
      good (insert b (insert a S)) →
      ∃ c ∉ S, good (insert c S) ∧ S.filter (E c) = S.filter (E a) ∪ S.filter (E b) := by
    rintro S a b an bn ⟨dis,u,hu,v,hv,e⟩ h
    have am : a ∈ insert b (insert a S) := by simp
    have bm : b ∈ insert b (insert a S) := by simp
    have sm : S ⊆ insert b (insert a S) := by intro x hx; simp [hx]
    have ax := h.2 a am
    have bx := h.2 b bm
    have dj : ∀ x ∈ S, Disjoint a x ∧ Disjoint b x := by
      intro x hx
      exact ⟨h.1 a am x (sm hx) (fun h => an (h.symm ▸ hx)),
        h.1 b bm x (sm hx) (fun h => bn (h.symm ▸ hx))⟩
    refine ⟨a ∪ b,fun hs => disjoint_left.mp (dj _ hs).1 hu (mem_union_left _ hu),⟨?_,?_⟩,?_⟩
    · simp only [mem_insert]
      rintro _ (rfl|hx) _ (rfl|hy) ne
      · exact (ne rfl).elim
      · exact disjoint_union_left.mpr (dj _ hy)
      · exact (disjoint_union_left.mpr (dj _ hx)).symm
      · exact h.1 _ (sm hx) _ (sm hy) ne
    · intro B hB
      rcases mem_insert.mp hB with rfl|hh
      · intro x hx y hy
        rcases mem_union.mp hx with ha|ha <;> rcases mem_union.mp hy with hb|hb
        · obtain ⟨p,hp,sp⟩ := ax x ha y hb
          exact ⟨p,hp,fun z hz => mem_union_left _ (sp z hz)⟩
        · exact cross_path dis ax bx hu hv e ha hb
        · rw [union_comm]
          exact cross_path dis.symm bx ax hv hu e.symm ha hb
        · obtain ⟨p,hp,sp⟩ := bx x ha y hb
          exact ⟨p,hp,fun z hz => mem_union_right _ (sp z hz)⟩
      · exact h.2 B (sm hh)
    · rw [← filter_or]
      apply filter_congr
      intro x hx
      have da := (dj x hx).1
      have db := (dj x hx).2
      simp only [E,disjoint_union_left,da,db,true_and,mem_union]
      constructor
      · rintro ⟨w,hwa|hwb,z,hz,ez⟩
        · exact .inl ⟨w,hwa,z,hz,ez⟩
        · exact .inr ⟨w,hwb,z,hz,ez⟩
      · rintro (⟨w,hw,r⟩|⟨w,hw,r⟩)
        · exact ⟨w,.inl hw,r⟩
        · exact ⟨w,.inr hw,r⟩
  obtain ⟨U,⟨dis,ln⟩,ne,k,dk,uk,ku⟩ := dense_part E sy ir good d pos start sub merge
  exact ⟨E,inferInstance,U,k,fun _ _ => Iff.rfl,ne,dk,uk,ku,dis,ln⟩

section Lift
variable [AddCommGroup A] (wv : V → A) (we : Sym2 V → A)
omit [DecidableEq V] in
lemma append_cost {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    ((p.append q).support.tail.map wv).sum + ((p.append q).edges.map we).sum =
      ((p.support.tail.map wv).sum + (p.edges.map we).sum) +
      ((q.support.tail.map wv).sum + (q.edges.map we).sum) := by
  rw [Walk.tail_support_append, Walk.edges_append, List.map_append,List.map_append,
    List.sum_append, List.sum_append]
  abel

omit [DecidableEq V] in
lemma inside_join {B : Finset V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : p.IsPath) (hq : q.IsPath)
    (hit : ∀ z ∈ p.support, z ∈ B → z = v)
    (ins : ∀ z ∈ q.support, z ∈ B) :
    (p.append q).IsPath := join_path hp hq (fun z hz h => hit z hz (ins z h))

omit [DecidableEq V] in
/-- Stop just before the first crossing. The entering crossing into the starting
block leaves a block different from the one reached on the first crossing. -/
lemma finish {s t y : Finset V} {a b u v w : V}
    (e : G.Adj a b) (e' : G.Adj u v) (p : G.Walk b w) (q : G.Walk w u) (r : G.Walk v a)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (av : ∀ z ∈ p.support, z ∉ s)
    (hit : ∀ z ∈ p.support, z ∈ y → z = w)
    (ins : ∀ z ∈ q.support, z ∈ y) (rs : ∀ z ∈ r.support, z ∈ s)
    (bt : b ∈ t) (dy : Disjoint y s) (dt : Disjoint t s) (ty : Disjoint t y) :
    ∃ c : G.Walk a a, c.IsCycle ∧ cycleWeight G wv we c =
      ((p.support.tail.map wv).sum + (p.edges.map we).sum) +
      (((q.support.tail.map wv).sum + (q.edges.map we).sum) + (we s(u,v) + wv v)) +
      (((r.support.tail.map wv).sum + (r.edges.map we).sum) + (we s(a,b) + wv b)) := by
  have simple := inside_join p q hp hq hit ins
  have vs := rs _ r.start_mem_support
  have as' := rs _ r.end_mem_support
  have avoid : ∀ z ∈ (p.append q).support, z ∉ s := by
    intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with h|h
    · exact av z h
    · exact disjoint_left.mp dy (ins z h)
  let l := (p.append q).concat e'
  have hl : l.IsPath := simple.concat (fun h => avoid v h vs) e'
  have meet : ∀ z ∈ l.support, z ∈ s → z = v := by
    intro z hz h
    dsimp [l] at hz
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
    exact hz.resolve_left (fun m => avoid z m h)
  have all := inside_join l r hl hr meet rs
  refine ⟨.cons e (l.append r), (Walk.cons_isCycle_iff _ _).mpr ⟨all,?_⟩,?_⟩
  · rw [Walk.edges_append,List.mem_append]
    rintro (h|h)
    · dsimp [l] at h
      rw [Walk.edges_concat,List.concat_eq_append,List.mem_append,List.mem_singleton] at h
      rcases h with h|h
      · exact avoid a ((p.append q).fst_mem_support_of_mem_edges h) as'
      rcases Sym2.eq_iff.mp h with ⟨eq,_⟩|⟨_,eq⟩
      · exact disjoint_left.mp dy (ins _ q.end_mem_support) (eq ▸ as')
      · exact disjoint_left.mp ty (eq ▸ bt) (ins _ q.end_mem_support)
    · exact disjoint_left.mp dt bt (rs _ (r.snd_mem_support_of_mem_edges h))
  · unfold cycleWeight
    rw [cost_step,append_cost]
    dsimp [l]
    rw [cost_end,append_cost]
    abel

omit [DecidableEq V] in
lemma lift_turns [Nonempty V]
    (safe : ∀ a (c : G.Walk a a), c.IsCycle → cycleWeight G wv we c ≠ 0)
    (E : Finset V → Finset V → Prop) (U : Finset (Finset V))
    (cross : ∀ x y, E x y ↔ Disjoint x y ∧ ∃ a ∈ x, ∃ b ∈ y, G.Adj a b)
    (dis : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint x y)
    (link : ∀ B ∈ U, ∀ x ∈ B, ∀ y ∈ B, ∃ p : G.Walk x y, p.IsPath ∧ ∀ u ∈ p.support, u ∈ B) :
    ∃ C : Finset V → Finset V → Finset V → A,
      ∀ s ∈ U, ∀ t ∈ U, E s t →
      ∃ R : Finset (Finset V) → Finset V → Finset V → A → Prop,
      (∀ F ⊆ U, s ∉ F → t ∉ F → R F s t 0) ∧
      (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
        ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
        R D y z (a + C x y z)) ∧
      (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
        y ≠ t → E y s → a + C x y s + C y s t ≠ 0) := by
  classical
  have raw : ∀ x y, E x y → ∃ a b, a ∈ x ∧ b ∈ y ∧ G.Adj a b := by
    intro x y h
    obtain ⟨_,a,ha,b,hb,e⟩ := (cross x y).mp h
    exact ⟨a,b,ha,hb,e⟩
  choose! f g fg using raw
  have turn : ∀ x y z, y ∈ U → E x y → E y z →
      ∃ c : A, ∃ q : G.Walk (g x y) (f y z), q.IsPath ∧ (∀ w ∈ q.support, w ∈ y) ∧
        c = ((q.support.tail.map wv).sum + (q.edges.map we).sum) +
          (we s(f y z,g y z) + wv (g y z)) := by
    intro x y z hy xy yz
    obtain ⟨q,hq,sq⟩ := link y hy _ (fg x y xy).2.1 _ (fg y z yz).1
    exact ⟨_,q,hq,sq,rfl⟩
  choose! C turns using turn
  refine ⟨C,?_⟩
  intro s hs t ht st
  obtain ⟨fs,gt,e⟩ := fg _ _ st
  let R := fun (F : Finset (Finset V)) x y a =>
    ∃ p : G.Walk (g s t) (g x y), p.IsPath ∧
      (∀ z ∈ p.support, z ∉ s) ∧
      (∀ z ∈ p.support, z ∈ y → z = g x y) ∧
      (∀ B ∈ F, ∀ z ∈ p.support, z ∉ B) ∧
      a = ((p.support.tail.map wv).sum + (p.edges.map we).sum)
  refine ⟨R,?_,?_,?_⟩
  · intro F sub _ tn
    refine ⟨.nil,by simp,?_,by simp,?_,by simp⟩
    · simpa using disjoint_left.mp ((cross _ _).mp st).1.symm gt
    · intro B hB
      simpa using disjoint_left.mp (dis t ht B (sub hB) (fun h => tn (h.symm ▸ hB))) gt
  · rintro F sub x _ y hy xy a ⟨p,hp,av,hit,fr,rfl⟩ z hz zs _ yz D ds zn yn
    obtain ⟨q,hq,sq,eq⟩ := turns x y z hy xy yz
    obtain ⟨_,gz,edge⟩ := fg _ _ yz
    have avoid : ∀ B ∈ F, y ≠ B → ∀ u ∈ (p.append q).support, u ∉ B := by
      intro B hB ne u hu
      rw [Walk.mem_support_append_iff] at hu
      rcases hu with h|h
      · exact fr B hB u h
      · exact disjoint_left.mp (dis y hy B (sub hB) ne) (sq _ h)
    have yz' : y ≠ z := fun h => disjoint_left.mp ((cross _ _).mp yz).1 (h.symm ▸ gz) gz
    have ys : y ≠ s := fun h => av _ p.end_mem_support (h ▸ (fg _ _ xy).2.1)
    have simple := inside_join p q hp hq hit sq
    refine ⟨(p.append q).concat edge,simple.concat (fun h => avoid z hz yz' _ h gz) edge,?_,?_,?_,?_⟩
    · intro u hu
      rw [Walk.support_concat,List.mem_append,List.mem_singleton,Walk.mem_support_append_iff] at hu
      rcases hu with (h|h)|rfl
      · exact av u h
      · exact disjoint_left.mp (dis y hy s hs ys) (sq _ h)
      · exact disjoint_left.mp (dis z (sub hz) s hs zs) gz
    · intro u hu h
      rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hu
      exact hu.resolve_left (fun m => avoid z hz yz' u m h)
    · intro B hB u hu
      rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hu
      rcases hu with h|rfl
      · exact avoid B (ds hB) (fun e => yn (e.symm ▸ hB)) u h
      · exact disjoint_left.mp (dis z (sub hz) B (sub (ds hB)) (fun e => zn (e.symm ▸ hB))) gz
    · rw [eq,cost_end,append_cost]
      simp only [add_assoc]
  · rintro F x _ y hy xy a ⟨p,hp,av,hit,_,rfl⟩ yt ys
    obtain ⟨q,hq,sq,eq⟩ := turns _ _ _ hy xy ys
    obtain ⟨r,hr,sr,er⟩ := turns _ _ _ hs ys st
    obtain ⟨c,hc,h⟩ := finish wv we e (fg _ _ ys).2.2 p q r hp hq hr av hit sq sr gt
      ((cross _ _).mp ys).1 ((cross _ _).mp st).1.symm (dis t ht y hy yt.symm)
    rw [eq,er,← h]
    exact safe _ c hc
end Lift


section Routing
variable {X : Type} [DecidableEq X] (E : X → X → Prop) [DecidableRel E]
    (sy : ∀ x y, E x y → E y x) (ir : ∀ x, ¬ E x x)

/-- Either large sets see each other, or a large separated side is almost complete. -/
lemma region (U : Finset X) (k L : ℕ) (ne : U.Nonempty) (size : U.card ≤ 2*k)
    (deg : ∀ x ∈ U, k ≤ (U.filter (E x)).card) (enough : 4*L+2 ≤ k) :
    ∃ W ⊆ U, L + 2 ≤ W.card ∧
      ∀ F ⊆ W, W.card ≤ F.card + L → (∀ x ∈ F, ∃ y ∈ F, E x y) ∧
      ∀ x ∈ F, ∀ y ∈ F, E x y ∨ (∃ a ∈ F, E x a ∧ E y a) ∨
        ∃ a ∈ F, ∃ b ∈ F, E x a ∧ E a b ∧ E y b := by
  classical
  have losses : ∀ (W F : Finset X), F ⊆ W → W.card ≤ F.card + L →
      ∀ x, (W.filter (E x)).card ≤ (F.filter (E x)).card + L := by
    intro W F sub h x
    have s : W.filter (E x) ⊆ F.filter (E x) ∪ (W \ F) := by
      intro y hy
      obtain ⟨yw,e⟩ := mem_filter.mp hy
      by_cases yf : y ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨yf,e⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨yw,yf⟩)
    have le := (card_le_card s).trans (card_union_le _ _)
    rw [card_sdiff_of_subset sub] at le
    omega
  by_cases full : ∀ A ⊆ U, ∀ B ⊆ U, k ≤ A.card + L → k ≤ B.card + L →
      (∃ a ∈ A, a ∈ B) ∨ ∃ a ∈ A, ∃ b ∈ B, E a b
  · obtain ⟨z,hz⟩ := ne
    refine ⟨U,Subset.rfl,?_,?_⟩
    · have := (deg z hz).trans (card_filter_le _ _)
      omega
    intro F sub h
    have big : ∀ x ∈ F, k ≤ (F.filter (E x)).card + L := fun x hx =>
      (deg x (sub hx)).trans (losses U F sub h x)
    constructor
    · intro x hx
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.filter (E x)).card by have := big x hx; omega)
      exact ⟨y,mem_filter.mp hy⟩
    intro x hx y hy
    rcases full _ ((filter_subset _ F).trans sub) _ ((filter_subset _ F).trans sub)
      (big x hx) (big y hy) with ⟨a,ha,hb⟩|⟨a,ha,b,hb,e⟩
    · exact .inr (.inl ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    · exact .inr (.inr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,(mem_filter.mp ha).2,
        e,(mem_filter.mp hb).2⟩)
  push Not at full
  obtain ⟨W,wu,B,bu,hw,hb,apart,no⟩ := full
  refine ⟨W,wu,by omega,?_⟩
  intro F sub h
  have many : ∀ x ∈ F, F.card < 2*(F.filter (E x)).card := by
    intro x hx
    have dis : Disjoint (U.filter (E x) \ F) B := by
      apply Finset.disjoint_left.mpr
      intro y hy yb
      exact no x (sub hx) y yb (mem_filter.mp (mem_sdiff.mp hy).1).2
    have df : Disjoint F B := by
      apply Finset.disjoint_left.mpr
      exact fun x hx => apart x (sub hx)
    have s : F ∪ (U.filter (E x) \ F) ∪ B ⊆ U :=
      union_subset (union_subset (sub.trans wu) (sdiff_subset.trans (filter_subset _ _))) bu
    have v := card_le_card s
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨df,dis⟩),
      card_union_of_disjoint (Finset.disjoint_left.mpr (fun _ hz hm => (mem_sdiff.mp hm).2 hz))] at v
    have sd : U.filter (E x) \ F = U.filter (E x) \ F.filter (E x) := by
      ext z
      simp only [mem_sdiff,mem_filter]
      tauto
    rw [sd,card_sdiff_of_subset (filter_subset_filter _ (sub.trans wu))] at v
    have := deg x (wu (sub hx))
    omega
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.filter (E x)).card by have := many x hx; omega)
    exact ⟨y,mem_filter.mp hy⟩
  intro x hx y hy
  have le := card_le_card (union_subset (filter_subset (E x) F) (filter_subset (E y) F))
  have eq := card_union_add_card_inter (F.filter (E x)) (F.filter (E y))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (F.filter (E x) ∩ F.filter (E y)).card by
    have := many x hx
    have := many y hy
    omega)
  obtain ⟨h1,h2⟩ := mem_inter.mp ha
  exact .inr (.inl ⟨a,(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩)
end Routing

section Routes
variable {X A : Type} [DecidableEq X] [AddCommGroup A]
    {E : X → X → Prop} (sy : ∀ x y, E x y → E y x) (ir : ∀ x, ¬ E x x)
    (C : X → X → X → A)
    {F : Finset X} {v u : X}
    (Q : Finset X → X → X → A → Prop)
    (base : Q ∅ u v 0)
    (step : ∀ S x y g, Q S x y g → ∀ z ∈ F, z ∉ S → E y z → Q (insert z S) y z (g+C x y z))

include sy ir base step in
lemma approach {a : X} (av : a ≠ v) (D : Finset X) (df : D ⊆ F)
    (vf : v ∉ F)
    (route : E v a ∨ (∃ i ∈ insert a (insert v D), E v i ∧ E a i) ∨
      ∃ i ∈ insert a (insert v D), ∃ j ∈ insert a (insert v D), E v i ∧ E i j ∧ E a j) :
    ∃ S ⊆ D, S.card ≤ 2 ∧ a ∉ S ∧ ∃ x y g, Q S x y g ∧ E y a := by
  have inn : ∀ i ∈ insert a (insert v D), i ≠ a → i ≠ v → i ∈ D := by
    intro i hi ia iv
    exact (mem_insert.mp ((mem_insert.mp hi).resolve_left ia)).resolve_left iv
  by_cases direct : E v a
  · exact ⟨∅,empty_subset _,by simp,by simp,u,v,0,base,direct⟩
  rcases route.resolve_left direct with ⟨i,hi,vi,ai⟩|⟨i,hi,j,hj,vi,ij,aj⟩
  · have ia : i ≠ a := fun e => direct (e ▸ vi)
    have di := inn i hi ia (by rintro rfl; exact ir _ vi)
    exact ⟨{i},singleton_subset_iff.mpr di,by simp,by simp [ia.symm],v,i,_,
      step _ _ _ _ base i (df di) (by simp) vi,sy _ _ ai⟩
  · have ia : i ≠ a := fun e => direct (e ▸ vi)
    have ja : j ≠ a := by rintro rfl; exact ir _ aj
    have di := inn i hi ia (by rintro rfl; exact ir _ vi)
    have dj := inn j hj ja (fun e => direct (sy _ _ (e ▸ aj)))
    have ji : j ≠ i := by rintro rfl; exact ir _ ij
    have qi := step _ _ _ _ base i (df di) (by simp) vi
    have qj := step _ _ _ _ qi j (df dj) (by simp [ji]) ij
    exact ⟨{j,i},insert_subset dj (singleton_subset_iff.mpr di),by simp [ji],
      by simp [ia.symm,ja.symm],i,j,_,qj,sy _ _ aj⟩

include sy ir base step in
lemma compare_routes (vf : v ∉ F)
    (route : ∀ a ∈ F, ∀ B ⊆ F, B.card ≤ 2 →
      let W := insert a (insert v (F \ B))
      E v a ∨ (∃ i ∈ W, E v i ∧ E a i) ∨
        ∃ i ∈ W, ∃ j ∈ W, E v i ∧ E i j ∧ E a j) :
    ∃ P : X → X → A,
      (∀ a ∈ F, ∀ b ∈ F, E a b →
        ∃ S ⊆ F, S.card ≤ 4 ∧ a ∈ S ∧ b ∈ S ∧ Q S a b (P a b)) ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, E a b → E b c → a ≠ c →
        ∃ S ⊆ F, S.card ≤ 4 ∧ a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ ∃ g, Q S a b g := by
  have reach : ∀ a ∈ F, ∀ b ∈ F, E a b → ∀ B ⊆ F, B.card ≤ 2 → b ∈ B →
      ∃ g S, S ⊆ F ∧ S.card ≤ 4 ∧ a ∈ S ∧ b ∈ S ∧ Q S a b g ∧
      ∀ c ∈ B, a ≠ c → b ≠ c → c ∉ S := by
    intro a af b bf ab B sub small bin
    have av : a ≠ v := by rintro rfl; exact vf af
    obtain ⟨T,td,le,an,x,y,h,q,ya⟩ := approach sy ir C Q base step av (F \ B)
      sdiff_subset vf (route a af B sub small)
    have bn : b ∉ T := fun hm => (mem_sdiff.mp (td hm)).2 bin
    have ba : b ≠ a := by rintro rfl; exact ir _ ab
    have qa := step _ _ _ _ q a af an ya
    have qb := step _ _ _ _ qa b bf (by simp [ba,bn]) ab
    refine ⟨_,insert b (insert a T),insert_subset bf (insert_subset af (td.trans sdiff_subset)),
      ?_,by simp,by simp,qb,?_⟩
    · rw [card_insert_of_notMem (by simp [ba,bn]),card_insert_of_notMem an]
      omega
    intro c cb ac bc h
    exact (mem_sdiff.mp (td ((mem_insert.mp ((mem_insert.mp h).resolve_left bc.symm)).resolve_left
      ac.symm))).2 cb
  have one : ∀ a ∈ F, ∀ b ∈ F, E a b →
      ∃ g, ∃ S ⊆ F, S.card ≤ 4 ∧ a ∈ S ∧ b ∈ S ∧ Q S a b g := by
    intro a af b bf ab
    obtain ⟨g,S,sub,le,ha,hb,q,_⟩ := reach a af b bf ab {b}
      (singleton_subset_iff.mpr bf) (by simp) (by simp)
    exact ⟨g,S,sub,le,ha,hb,q⟩
  choose! P hP using one
  refine ⟨P,hP,?_⟩
  intro a af b bf c cf ab bc ac
  have bn : b ≠ c := by rintro rfl; exact ir _ bc
  obtain ⟨g,S,sub,le,ha,hb,q,ex⟩ := reach a af b bf ab {b,c}
    (insert_subset bf (singleton_subset_iff.mpr cf)) (by simp [bn]) (by simp)
  exact ⟨S,sub,le,ha,hb,ex c (by simp) ac bn,g,q⟩

lemma joint {a b : X} {S T : Finset X} (sa : a ∈ S) (sb : b ∈ S)
    (ta : a ∈ T) (tb : b ∈ T) (ab : a ≠ b) (s : S.card ≤ 5) (t : T.card ≤ 4) :
    (S ∪ T).card ≤ 7 := by
  have h : ({a,b} : Finset X) ⊆ S ∩ T := insert_subset (mem_inter.mpr ⟨sa,ta⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨sb,tb⟩))
  have le := card_le_card h
  simp only [card_insert_of_notMem (show a ∉ ({b} : Finset X) by simp [ab]),card_singleton] at le
  have := card_union_add_card_inter S T
  omega
end Routes
section Game
variable {X A : Type} [DecidableEq X] [AddCommGroup A] [DecidableEq A]
  {E : X → X → Prop} (sy : ∀ x y, E x y → E y x) (ir : ∀ x, ¬ E x x)
  {W : Finset X} {L : ℕ} (size : L + 2 ≤ W.card)
  (rob : ∀ F ⊆ W, W.card ≤ F.card + L → (∀ x ∈ F, ∃ y ∈ F, E x y) ∧
      ∀ x ∈ F, ∀ y ∈ F, E x y ∨ (∃ a ∈ F, E x a ∧ E y a) ∨
        ∃ a ∈ F, ∃ b ∈ F, E x a ∧ E a b ∧ E y b)
  {Safe : Finset X → (X → X → X → A) → Prop}
  (hsafe : ∀ U C, Safe U C ↔ ∀ s ∈ U, ∀ t ∈ U, E s t →
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, s ∉ F → t ∉ F → R F s t 0) ∧
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0))
  {B : AddSubgroup A → Finset A → ℕ → Prop}
  (hb : ∀ H T n, B H T n ↔ ∃ U C, U ⊆ W ∧ Safe U C ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, E x y → E y z → x ≠ z → C x y z ∈ H) ∧
    ∃ s ∈ U, ∃ t ∈ U, E s t ∧
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0) ∧
    ∃ F ⊆ U, W.card + n + 2 ≤ F.card + L ∧ s ∉ F ∧ t ∉ F ∧
    ∃ u ∈ U, ∃ v ∈ U, E u v ∧ u ≠ s ∧ u ∉ F ∧ v ≠ s ∧ v ≠ t ∧ v ∉ F ∧
    ∃ b ∈ H, ∀ D ⊆ F, ∀ r ∈ T, R D u v (b + r))

omit [DecidableEq A] in
include sy ir size rob hsafe hb in
lemma launch (H : AddSubgroup A) (n : ℕ) (U : Finset X) (C : X → X → X → A)
    (sub : U ⊆ W) (bd : W.card + n + 5 ≤ U.card + L)
    (ch : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, E x y → E y z → x ≠ z → C x y z ∈ H) (safe : Safe U C) : B H {0} n := by
  have p : 0 < U.card := by omega
  obtain ⟨t,ht⟩ := card_pos.mp p
  obtain ⟨s,hs,ts⟩ := (rob U sub (by omega)).1 t ht
  have st : s ≠ t := by rintro rfl; exact ir _ ts
  have tp := mem_erase.mpr ⟨st.symm,ht⟩
  have num := card_erase_add_one hs
  obtain ⟨v,hv,tv⟩ := (rob (U.erase s) ((erase_subset _ _).trans sub) (by omega)).1 t tp
  obtain ⟨vs,vu⟩ := mem_erase.mp hv
  have vt : v ≠ t := by rintro rfl; exact ir _ tv
  let F := ((U.erase s).erase t).erase v
  have vu' := mem_erase.mpr ⟨vt,hv⟩
  have ct := card_erase_add_one tp
  have cv := card_erase_add_one vu'
  have fw : F ⊆ U := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have sn : s ∉ F := fun h => notMem_erase _ _ (mem_of_mem_erase (mem_of_mem_erase h))
  have tn : t ∉ F := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have vn : v ∉ F := notMem_erase _ _
  have e := sy _ _ ts
  obtain ⟨R,start,step,close⟩ := (hsafe U C).mp safe s hs t ht e
  refine (hb _ _ _).mpr ⟨U,C,sub,safe,ch,s,hs,t,ht,e,R,step,close,F,fw,?_,sn,tn,
    t,ht,v,vu,tv,st.symm,tn,vs,vt,vn,_,ch s hs t ht v vu e tv vs.symm,?_⟩
  · dsimp [F]
    omega
  intro D df r hr
  rw [mem_singleton.mp hr,add_zero]
  have i : insert v D ⊆ U := insert_subset vu (df.trans fw)
  have h := start _ i (by simp [vs.symm,show s ∉ D from fun h => sn (df h)])
    (by simp [vt.symm,show t ∉ D from fun h => tn (df h)])
  simpa only [zero_add] using step _ i s hs t ht e 0 h v (mem_insert_self _ _) vs vt tv
    D (subset_insert _ _) (fun h => vn (df h)) (fun h => tn (df h))

omit [DecidableEq X] [DecidableEq A] in
include hsafe in
lemma relabel {U F : Finset X} {C : X → X → X → A}
    (safe : Safe U C) (sub : F ⊆ U) (P : X → X → A) :
    Safe F (fun x y z => P x y + C x y z - P y z) := by
  apply (hsafe _ _).mpr
  intro s hs t ht st
  obtain ⟨R,r0,step,close⟩ := (hsafe _ _).mp safe s (sub hs) t (sub ht) st
  refine ⟨fun D x y a => R D x y (a - P s t + P x y),?_,?_,?_⟩
  · intro D df sn tn
    simpa using r0 D (df.trans sub) sn tn
  · intro D df x xf y yf xy a h z zd zs zy yz T td zn yn
    convert step D (df.trans sub) x (sub xf) y (sub yf) xy _ h z zd zs zy yz T td zn yn using 1
    abel
  · intro D x xf y yf xy a h yt ys eq
    apply close D x (sub xf) y (sub yf) xy _ h yt ys
    convert eq using 1
    abel

include sy ir size rob hsafe hb in
set_option maxHeartbeats 1200000 in
lemma progress (H : AddSubgroup A) (T : Finset A) (n : ℕ) (bad : B H T n) :
    (∃ r ∈ H, r ∉ T) ∧ (7 ≤ n →
      (∃ J < H, B J {0} (n-3)) ∨
      ∀ J < H, ∃ g ∈ H, g ∉ J ∧ B H (T ∪ T.image (fun r => r+g)) (n-7)) := by
  classical
  obtain ⟨U,C,uw,safe,ch,s,hs,t,ht,st,R,step,close,F,fu,bd,sn,tn,
    u,hu,v,hv,uv,us,un,vs,vt,vn,b,bh,all⟩ := (hb _ _ _).mp bad
  let Q := fun (S : Finset X) x y g =>
    x ∈ U ∧ y ∈ U ∧ E x y ∧ x ≠ s ∧ y ≠ s ∧ y ≠ t ∧
    (x ∈ F → x ∈ S) ∧ (y ∈ F → y ∈ S) ∧ g ∈ H ∧
    ∀ D ⊆ F, Disjoint D S → ∀ r ∈ T, R D x y (b + r + g)
  have init : Q ∅ u v 0 :=
    ⟨hu,hv,uv,us,vs,vt,fun h => (un h).elim,fun h => (vn h).elim,H.zero_mem,
      fun D df _ r hr => by rw [add_zero]; exact all D df r hr⟩
  have advance : ∀ S x y g, Q S x y g → ∀ z ∈ F, z ∉ S → E y z →
      Q (insert z S) y z (g+C x y z) := by
    rintro S x y g ⟨xu,yu,xy,_,ys,_,xp,yp,gh,re⟩ z zf zn yz
    have xz : x ≠ z := by rintro rfl; exact zn (xp zf)
    have zy : z ≠ y := by rintro rfl; exact zn (yp zf)
    have zs : z ≠ s := by rintro rfl; exact sn zf
    have zt : z ≠ t := by rintro rfl; exact tn zf
    refine ⟨yu,fu zf,yz,ys,zs,zt,fun h => mem_insert_of_mem (yp h),fun _ => mem_insert_self _ _,
      H.add_mem gh (ch x xu y yu z (fu zf) xy yz xz),?_⟩
    intro D df dis r hr
    have old : Disjoint (insert z D) S := by
      apply Finset.disjoint_left.mpr
      intro w hw sw
      rcases mem_insert.mp hw with rfl|wd
      · exact zn sw
      · exact Finset.disjoint_left.mp dis wd (mem_insert_of_mem sw)
    have sub := insert_subset zf df
    have znd : z ∉ D := fun h => Finset.disjoint_left.mp dis h (mem_insert_self _ _)
    have ynd : y ∉ D := fun h => Finset.disjoint_left.mp dis h (mem_insert_of_mem (yp (df h)))
    rw [← add_assoc]
    exact step _ (sub.trans fu) x xu y yu xy _ (re _ sub old r hr) z (mem_insert_self _ _) zs zy
      yz D (subset_insert _ _) znd ynd
  have fw := fu.trans uw
  constructor
  · have sub : insert s (insert v F) ⊆ W := insert_subset (uw hs) (insert_subset (uw hv) fw)
    have le := card_le_card (show F ⊆ insert s (insert v F) by intro x hx; simp [hx])
    have route := (rob _ sub (by omega)).2 v (by simp) s (by simp)
    obtain ⟨S,_,_,_,x,y,g,h,ys⟩ := approach sy ir C Q init advance vs.symm F Subset.rfl vn route
    obtain ⟨xu,yu,xy,xs,_,yt,_,_,gh,re⟩ := h
    let r := -(b+g+C x y s+C y s t)
    have rh := H.neg_mem (H.add_mem (H.add_mem (H.add_mem bh gh)
      (ch x xu y yu s hs xy ys xs)) (ch y yu s hs t ht ys st yt))
    refine ⟨r,rh,?_⟩
    intro rt
    apply close ∅ x xu y yu xy _ (re ∅ (empty_subset _) (by simp) r rt) yt ys
    dsimp [r]
    abel
  intro n7
  have route : ∀ a ∈ F, ∀ Z ⊆ F, Z.card ≤ 2 →
      let D := insert a (insert v (F \ Z))
      E v a ∨ (∃ i ∈ D, E v i ∧ E a i) ∨
        ∃ i ∈ D, ∃ j ∈ D, E v i ∧ E i j ∧ E a j := by
    intro a af Z zf le D
    have sub : D ⊆ W := insert_subset (fw af) (insert_subset (uw hv) (sdiff_subset.trans fw))
    have h := card_le_card (show F \ Z ⊆ D by intro i hi; exact mem_insert_of_mem (mem_insert_of_mem hi))
    rw [card_sdiff_of_subset zf] at h
    exact (rob D sub (by omega)).2 v (by simp [D]) a (by simp [D])
  obtain ⟨P,one,two⟩ := compare_routes sy ir C Q init advance vn route
  by_cases restart : ∃ J < H, B J {0} (n-3)
  · exact .inl restart
  right
  intro J jh
  by_contra! no
  have same : ∀ S ⊆ F, ∀ D ⊆ F, (S ∪ D).card ≤ 7 → ∀ x y g h,
      Q S x y g → Q D x y h → g-h ∈ J := by
    intro S sf D df le x y g h q q'
    obtain ⟨xu,yu,xy,xs,ys,yt,xp,yp,gh,r1⟩ := q
    have hh := q'.2.2.2.2.2.2.2.2.1
    have r2 := q'.2.2.2.2.2.2.2.2.2
    by_contra gn
    apply no (g-h) (H.sub_mem gh hh) gn
    let K := F \ (S ∪ D)
    have kf : K ⊆ F := sdiff_subset
    have kc : K.card = F.card - (S ∪ D).card := card_sdiff_of_subset (union_subset sf df)
    refine (hb _ _ _).mpr ⟨U,C,uw,safe,ch,s,hs,t,ht,st,R,step,close,K,kf.trans fu,by omega,
      fun m => sn (kf m),fun m => tn (kf m),x,xu,y,yu,xy,xs,?_,ys,yt,?_,b+h,H.add_mem bh hh,?_⟩
    · exact fun m => (mem_sdiff.mp m).2 (mem_union_left _ (xp (kf m)))
    · exact fun m => (mem_sdiff.mp m).2 (mem_union_left _ (yp (kf m)))
    intro Z zk r hr
    rcases mem_union.mp hr with rt|ri
    · rw [add_right_comm]
      exact r2 _ (zk.trans kf) (Finset.disjoint_left.mpr
        fun _ m e => (mem_sdiff.mp (zk m)).2 (mem_union_right _ e)) r rt
    obtain ⟨a,haT,rfl⟩ := mem_image.mp ri
    rw [show b+h+(a+(g-h)) = b+a+g by abel]
    exact r1 _ (zk.trans kf) (Finset.disjoint_left.mpr
      fun _ m e => (mem_sdiff.mp (zk m)).2 (mem_union_left _ e)) a haT
  apply restart
  refine ⟨J,jh,launch sy ir size rob hsafe hb J (n-3) F _ fw (by omega) ?_
    (relabel hsafe safe fu P)⟩
  intro a af i inf' c cf ai ic ac
  obtain ⟨S,sf,sl,sa,si,cn,g,q⟩ := two a af i inf' c cf ai ic ac
  obtain ⟨D,df,dl,da,di,qd⟩ := one a af i inf' ai
  obtain ⟨K,kf,kl,ki,kc,qk⟩ := one i inf' c cf ic
  have h₁ := same S sf D df (joint sa si da di (by rintro rfl; exact ir _ ai) (by omega) dl)
    a i g _ q qd
  have h₂ := same (insert c S) (insert_subset cf sf) K kf
    (joint (mem_insert_of_mem si) (mem_insert_self _ _) ki kc
      (by rintro rfl; exact ir _ ic) (by rw [card_insert_of_notMem cn]; omega) kl)
    i c _ _ (advance S a i g q c cf cn ic) qk
  convert J.sub_mem h₂ h₁ using 1
  abel
end Game

section Algebra
open AddMonoidAlgebra
variable {A : Type} [AddCommGroup A] [Fintype A] {p : ℕ} [hp : Fact p.Prime]

lemma lower_rank {J H : AddSubgroup A} {q : ℕ} (jh : J < H) (h : Nat.card H = p^q) :
    ∃ i < q, Nat.card J = p^i := by
  have lt : Nat.card J < Nat.card H := by
    change Nat.card (J : Set A) < Nat.card (H : Set A)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr jh)
  have dv := AddSubgroup.card_dvd_of_le jh.le
  rw [h] at dv
  obtain ⟨i,le,eq⟩ := (Nat.dvd_prime_pow hp.out).mp dv
  exact ⟨i,lt_of_le_of_ne le (fun e => lt.ne (eq.trans (by rw [e,h]))),eq⟩

lemma nil_sum {R : Type} [CommRing R] {I J : Ideal R} {a b : ℕ}
    (hi : I^(a+1) = ⊥) (hj : J^(b+1) = ⊥) : (I ⊔ J)^(a+b+1) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [← Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi'
  by_cases h : a+1 ≤ i
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans
      ((Ideal.pow_le_pow_right h).trans hi.le))
  · exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
      ((Ideal.pow_le_pow_right (show b+1 ≤ a+b+1-i by omega)).trans hj.le))

/-- The differences supported on H generate a nilpotent ideal. Extend a maximal
proper subgroup by one element, using Frobenius for its principal ideal. -/
lemma vanishing (e : ℕ) (exp : ∀ x : A, (p^e) • x = 0)
    (q : ℕ) (H : AddSubgroup A) (h : Nat.card H = p^q) :
    (Ideal.span {r : AddMonoidAlgebra (ZMod p) A | ∃ g ∈ H, r = single g 1 - 1}) ^
      (q*(p^e-1)+1) = ⊥ := by
  classical
  let _ : CharP (AddMonoidAlgebra (ZMod p) A) p :=
    charP_of_injective_ringHom (f := algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) A))
      (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) A)).injective p
  let L := fun J : AddSubgroup A =>
    Ideal.span {r : AddMonoidAlgebra (ZMod p) A | ∃ g ∈ J, r = single g 1 - 1}
  change L H ^ _ = _
  induction q using Nat.strong_induction_on generalizing H with
  | h q ih =>
    by_cases z : H = ⊥
    · have hz : L H ≤ ⊥ := by
        apply Ideal.span_le.mpr
        rintro r ⟨g,hg,rfl⟩
        rw [z,AddSubgroup.mem_bot] at hg
        rw [hg,← AddMonoidAlgebra.one_def,sub_self]
        exact zero_mem _
      rw [le_bot_iff.mp hz,pow_succ]
      simp
    obtain ⟨J,_,cov⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr z)
    obtain ⟨jh,maxi⟩ := covBy_iff_lt_and_eq_or_eq.mp cov
    obtain ⟨i,iq,ji⟩ := lower_rank jh h
    obtain ⟨g,gh,gj⟩ := SetLike.exists_of_lt jh
    let D := fun x : A => (single x 1 - 1 : AddMonoidAlgebra (ZMod p) A)
    let P := Ideal.span ({D g} : Set (AddMonoidAlgebra (ZMod p) A))
    let I := L J ⊔ P
    let K : AddSubgroup A := {
      carrier := {x | x ∈ H ∧ D x ∈ I}
      zero_mem' := ⟨H.zero_mem,by simp [D,← AddMonoidAlgebra.one_def]⟩
      add_mem' := by
        rintro x y ⟨xh,dx⟩ ⟨yh,dy⟩
        refine ⟨H.add_mem xh yh,?_⟩
        have eq : D (x+y) = single x 1 * D y + D x := by
          dsimp [D]
          rw [mul_sub,single_mul_single,one_mul,mul_one]
          abel
        rw [eq]
        exact I.add_mem (I.mul_mem_left _ dy) dx
      neg_mem' := by
        rintro x ⟨xh,dx⟩
        refine ⟨H.neg_mem xh,?_⟩
        have eq : D (-x) = -(single (-x) 1 * D x) := by
          dsimp [D]
          rw [mul_sub,single_mul_single,one_mul,neg_add_cancel,← AddMonoidAlgebra.one_def,mul_one]
          abel
        rw [eq]
        exact I.neg_mem (I.mul_mem_left _ dx) }
    have jk : J ≤ K := by
      intro x hx
      have dx : D x ∈ L J := Ideal.subset_span ⟨x,hx,rfl⟩
      exact ⟨jh.le hx,(show L J ≤ I from le_sup_left) dx⟩
    have gk : g ∈ K :=
      ⟨gh,(show P ≤ I from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))⟩
    have eq := (maxi K jk (fun _ h => h.1)).resolve_left (fun e => gj (e ▸ gk))
    have inc : L H ≤ I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact (show x ∈ K by rw [eq]; exact hx).2
    have pn : P^(p^e-1+1) = ⊥ := by
      have pp : 0 < p^e := pow_pos hp.out.pos _
      rw [Nat.sub_add_cancel pp,show P = Ideal.span {D g} from rfl,Ideal.span_singleton_pow,
        Ideal.span_singleton_eq_bot]
      dsimp [D]
      rw [sub_pow_char_pow,single_pow,one_pow,one_pow,exp,← AddMonoidAlgebra.one_def,sub_self]
    have nil := nil_sum (ih i iq J ji) pn
    have le := Nat.mul_le_mul_right (p^e-1) iq
    change (i+1)*(p^e-1) ≤ _ at le
    rw [Nat.add_mul,one_mul] at le
    exact eq_bot_iff.mpr ((Ideal.pow_right_mono inc _).trans
      ((Ideal.pow_le_pow_right (Nat.add_le_add_right le 1)).trans nil.le))

variable [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
lemma unstable (H : AddSubgroup A) (T : Finset A) (sub : ∀ x ∈ T, x ∈ H)
    (miss : ∃ x ∈ H, x ∉ T) (f : AddMonoidAlgebra (ZMod p) A)
    (nz : f ≠ 0) (supp : ∀ x, f.coeff x ≠ 0 → x ∈ T) :
    ∃ J < H, ∀ g ∈ H, g ∉ J → (single g 1 - 1) * f ≠ 0 := by
  let J : AddSubgroup A := {
    carrier := {g | g ∈ H ∧ ∀ x, f.coeff (g+x) = f.coeff x}
    zero_mem' := ⟨H.zero_mem,by simp⟩
    add_mem' := by
      rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
      exact ⟨H.add_mem ha hb,fun x => by rw [add_assoc,pa,pb]⟩
    neg_mem' := by
      rintro a ⟨ha,pa⟩
      refine ⟨H.neg_mem ha,fun x => ?_⟩
      exact (show f.coeff x = f.coeff (-a+x) by simpa using pa (-a+x)).symm }
  obtain ⟨x,xh,xn⟩ := miss
  refine ⟨J,⟨fun _ h => h.1,?_⟩,?_⟩
  · intro le
    apply nz
    apply AddMonoidAlgebra.ext
    ext a
    rw [coeff_zero,Finsupp.zero_apply]
    by_contra an
    have e := (le (H.sub_mem xh (sub a (supp a an)))).2 a
    rw [sub_add_cancel] at e
    exact xn (supp x (e ▸ an))
  intro g gh gn e
  rw [sub_mul,one_mul,sub_eq_zero] at e
  apply gn
  refine ⟨gh,fun a => ?_⟩
  have h := congrArg (fun r : AddMonoidAlgebra (ZMod p) A => r.coeff (g+a)) e
  simpa using h.symm

omit [Fintype A] in
lemma shift_support (T : Finset A) (g : A) (f : AddMonoidAlgebra (ZMod p) A)
    (supp : ∀ x, f.coeff x ≠ 0 → x ∈ T) :
    ∀ x, ((single g 1 - 1) * f).coeff x ≠ 0 → x ∈ T ∪ T.image (fun r => r+g) := by
  intro x h
  rw [sub_mul,one_mul,coeff_sub,Finsupp.sub_apply,coeff_single_mul_apply,one_mul] at h
  by_cases nz : f.coeff x ≠ 0
  · exact mem_union_left _ (supp x nz)
  rw [not_ne_iff.mp nz,sub_zero] at h
  exact mem_union_right _ (mem_image.mpr ⟨_,supp _ h,by abel⟩)

/-- The directions can be chosen adaptively. At each step retain a nonzero
coefficient vector supported on available offsets, one ideal power deeper. -/
lemma pgame (e : ℕ) (exp : ∀ x : A, (p^e) • x = 0)
    (B : AddSubgroup A → Finset A → ℕ → Prop) (move : ∀ (H : AddSubgroup A) (T : Finset A) (n : ℕ), B H T n →
    (∃ r ∈ H, r ∉ T) ∧ (7 ≤ n →
      (∃ J < H, B J {0} (n-3)) ∨
      ∀ J < H, ∃ g ∈ H, g ∉ J ∧ B H (T ∪ T.image (fun r => r+g)) (n-7)))
    (q n : ℕ) (size : Fintype.card A = p^q)
    (budget : 7*(p^e-1)*q*(q+1)+8 ≤ 2*n+8*q) : ¬ B ⊤ {0} n := by
  classical
  suffices aux : ∀ q, ∀ H : AddSubgroup A, Nat.card H = p^q →
      ∀ n, 7*(p^e-1)*q*(q+1)+8 ≤ 2*n+8*q → ¬ B H {0} n by
    exact aux q ⊤ (by rw [AddSubgroup.card_top,Nat.card_eq_fintype_card,size]) n budget
  intro q
  induction q using Nat.strong_induction_on with
  | h q outer =>
    intro H hh
    let I := Ideal.span {r : AddMonoidAlgebra (ZMod p) A | ∃ g ∈ H, r = single g 1 - 1}
    let d := q*(p^e-1)
    let P := fun i => ∀ T : Finset A, (∀ x ∈ T, x ∈ H) →
      ∀ f : AddMonoidAlgebra (ZMod p) A, f ≠ 0 → f ∈ I^i →
      (∀ x, f.coeff x ≠ 0 → x ∈ T) →
      ∀ n, 7*(p^e-1)*q*(q+1)+8 ≤ 2*n+8*q+14*i → ¬ B H T n
    have deep : P 0 := by
      refine Nat.decreasingInduction' (P := P) ?_ (Nat.zero_le d) ?_
      case refine_2 =>
        intro T sub f nz fi supp n _ bad
        obtain ⟨J,jh,out⟩ := unstable H T sub (move H T n bad).1 f nz supp
        obtain ⟨g,gh,gn⟩ := SetLike.exists_of_lt jh
        apply out g gh gn
        have m : (single g 1 - 1) * f ∈ I^(d+1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨g,gh,rfl⟩) fi
        rw [show I^(d+1) = ⊥ from vanishing e exp q H hh,Ideal.mem_bot] at m
        exact m
      · intro i id' _ next T sub f nz fi supp n bud bad
        have ar : 7*(p^e-1)*q*(q+1) = 7*(p^e-1)*q*(q-1)+14*d := by
          dsimp [d]
          cases q with
          | zero => simp
          | succ q => simp only [Nat.add_sub_cancel]; ring
        have q1 : 1 ≤ q := Nat.pos_of_ne_zero (by intro h; simp [d,h] at id')
        have n7 : 7 ≤ n := by
          by_cases ql : q = 1
          · omega
          have dl : 1 ≤ p^e-1 := by
            by_contra! le
            have ez : p^e-1 = 0 := by omega
            simp [d,ez] at id'
          have bq := Nat.mul_le_mul_right q (show 7 ≤ 7*(p^e-1) by omega)
          have bqq := Nat.mul_le_mul_right (q-1) (show 14 ≤ 7*(p^e-1)*q by omega)
          omega
        obtain ⟨miss,m⟩ := move H T n bad
        rcases m n7 with ⟨J,jh,restart⟩|grow
        · obtain ⟨j,jq,js⟩ := lower_rank jh hh
          apply outer j jq J js (n-3) _ restart
          have mono : 7*(p^e-1)*j*(j+1)+8*q ≤ 7*(p^e-1)*q*(q-1)+8*(j+1) := by
            by_cases j1 : j+1=q
            · rw [← j1,Nat.add_sub_cancel]
              exact le_of_eq (by ring)
            have dl : 1 ≤ p^e-1 := by
              by_contra! le
              have ez : p^e-1 = 0 := by omega
              simp [d,ez] at id'
            have hq : 8 ≤ 7*(p^e-1)*q := by
              have := Nat.mul_le_mul_right q (show 7 ≤ 7*(p^e-1) by omega)
              omega
            have h := Nat.mul_le_mul_left (7*(p^e-1)*q) (show j+(q-1-j) ≤ q-1 by omega)
            rw [Nat.mul_add] at h
            have := Nat.mul_le_mul_right (q-1-j) hq
            have l : 7*(p^e-1)*j*(j+1) ≤ 7*(p^e-1)*q*j := by
              rw [Nat.mul_right_comm]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jq)
            omega
          omega
        obtain ⟨J,jh,out⟩ := unstable H T sub miss f nz supp
        obtain ⟨g,gh,gn,b'⟩ := grow J jh
        refine next _ ?_ _ (out g gh gn) ?_ (shift_support T g f supp) (n-7) (by omega) b'
        · intro x hx
          rcases mem_union.mp hx with h|h
          · exact sub x h
          obtain ⟨r,hr,rfl⟩ := mem_image.mp h
          exact H.add_mem (sub _ hr) gh
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨g,gh,rfl⟩) fi
    intro n bud
    refine deep {0} (by simp) 1 one_ne_zero (by rw [pow_zero,Ideal.one_eq_top]; trivial) ?_ n (by omega)
    intro x h
    by_contra hn
    have ne := show x ≠ 0 by simpa using hn
    simp [AddMonoidAlgebra.one_def,coeff_single,ne] at h
end Algebra

section Assembly
variable {A X : Type} [AddCommGroup A] [DecidableEq A] [DecidableEq X]
  (E : X → X → Prop) [DecidableRel E]

lemma dense_forces (sy : ∀ x y, E x y → E y x) (ir : ∀ x, ¬ E x x)
    (U : Finset X) (k N : ℕ) (ne : U.Nonempty) (card : U.card ≤ 2*k)
    (deg : ∀ x ∈ U, k ≤ (U.filter (E x)).card) (enough : 4*(N+5)+2 ≤ k)
    (game : ∀ B : AddSubgroup A → Finset A → ℕ → Prop, (∀ (H : AddSubgroup A) (T : Finset A) (n : ℕ), B H T n →
    (∃ r ∈ H, r ∉ T) ∧ (7 ≤ n →
      (∃ J < H, B J {0} (n-3)) ∨
      ∀ J < H, ∃ g ∈ H, g ∉ J ∧ B H (T ∪ T.image (fun r => r+g)) (n-7))) → ¬ B ⊤ {0} N)
    (C : X → X → X → A) (safe : ∀ s ∈ U, ∀ t ∈ U, E s t →
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, s ∉ F → t ∉ F → R F s t 0) ∧
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0)) : False := by
  let Safe := fun (U : Finset X) (C : X → X → X → A) => ∀ s ∈ U, ∀ t ∈ U, E s t →
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, s ∉ F → t ∉ F → R F s t 0) ∧
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0)
  let L := N+5
  obtain ⟨W,wu,hw,rob⟩ := region E U k L ne card deg enough
  let B := fun (H : AddSubgroup A) (T : Finset A) (n : ℕ) => ∃ U C, U ⊆ W ∧ Safe U C ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, E x y → E y z → x ≠ z → C x y z ∈ H) ∧
    ∃ s ∈ U, ∃ t ∈ U, E s t ∧
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0) ∧
    ∃ F ⊆ U, W.card + n + 2 ≤ F.card + L ∧ s ∉ F ∧ t ∉ F ∧
    ∃ u ∈ U, ∃ v ∈ U, E u v ∧ u ≠ s ∧ u ∉ F ∧ v ≠ s ∧ v ≠ t ∧ v ∉ F ∧
    ∃ b ∈ H, ∀ D ⊆ F, ∀ r ∈ T, R D u v (b + r)
  have hsafe : ∀ U C, Safe U C ↔ ∀ s ∈ U, ∀ t ∈ U, E s t →
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, s ∉ F → t ∉ F → R F s t 0) ∧
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0) := fun _ _ => Iff.rfl
  have hb : ∀ H T n, B H T n ↔ ∃ U C, U ⊆ W ∧ Safe U C ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, E x y → E y z → x ≠ z → C x y z ∈ H) ∧
    ∃ s ∈ U, ∃ t ∈ U, E s t ∧
    ∃ R : Finset X → X → X → A → Prop,
    (∀ F ⊆ U, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      ∀ z ∈ F, z ≠ s → z ≠ y → E y z → ∀ D ⊆ F, z ∉ D → y ∉ D →
      R D y z (a + C x y z)) ∧
    (∀ F, ∀ x ∈ U, ∀ y ∈ U, E x y → ∀ a, R F x y a →
      y ≠ t → E y s → a + C x y s + C y s t ≠ 0) ∧
    ∃ F ⊆ U, W.card + n + 2 ≤ F.card + L ∧ s ∉ F ∧ t ∉ F ∧
    ∃ u ∈ U, ∃ v ∈ U, E u v ∧ u ≠ s ∧ u ∉ F ∧ v ≠ s ∧ v ≠ t ∧ v ∉ F ∧
    ∃ b ∈ H, ∀ D ⊆ F, ∀ r ∈ T, R D u v (b + r) := fun _ _ _ => Iff.rfl
  have sw : Safe W C := by
    intro s hs t ht st
    obtain ⟨R,r0,step,close⟩ := safe s (wu hs) t (wu ht) st
    exact ⟨R,fun F sub => r0 F (sub.trans wu),
      fun F sub x hx y hy => step F (sub.trans wu) x (wu hx) y (wu hy),
      fun F x hx y hy => close F x (wu hx) y (wu hy)⟩
  apply game B (progress sy ir hw rob hsafe hb)
  exact launch sy ir hw rob hsafe hb ⊤ N W C Subset.rfl (by dsimp [L]; omega)
    (by intros; trivial) sw
end Assembly

lemma graph_forces {A V : Type} [AddCommGroup A] [DecidableEq A] [DecidableEq V] [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (wv : V → A) (we : Sym2 V → A)
    (N : ℕ) (deg : 2*(4*(N+5)+2) ≤ G.minDegree)
    (game : ∀ B : AddSubgroup A → Finset A → ℕ → Prop, (∀ (H : AddSubgroup A) (T : Finset A) (n : ℕ), B H T n →
    (∃ r ∈ H, r ∉ T) ∧ (7 ≤ n →
      (∃ J < H, B J {0} (n-3)) ∨
      ∀ J < H, ∃ g ∈ H, g ∉ J ∧ B H (T ∪ T.image (fun r => r+g)) (n-7))) → ¬ B ⊤ {0} N) :
    ∃ a, ∃ c : G.Walk a a, c.IsCycle ∧ cycleWeight G wv we c = 0 := by
  by_contra! safe
  obtain ⟨E,dec,U,k,cross,ne,dk,uk,ku,dis,link⟩ := blocks (G := G) (by omega) deg
  have sy : ∀ x y, E x y → E y x := by
    intro x y e
    obtain ⟨d,a,ha,b,hb,h⟩ := (cross _ _).mp e
    exact (cross _ _).mpr ⟨d.symm,b,hb,a,ha,h.symm⟩
  have ir : ∀ x, ¬ E x x := by
    intro x e
    obtain ⟨d,a,h,_⟩ := (cross _ _).mp e
    exact Finset.disjoint_left.mp d h h
  obtain ⟨C,s⟩ := lift_turns wv we safe E U cross dis link
  exact dense_forces E sy ir U k N ne uk ku dk game C s


lemma power_forces {A V : Type} [AddCommGroup A] [Fintype A] [DecidableEq V] [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (wv : V → A) (we : Sym2 V → A)
    {p q e : ℕ} (hp : p.Prime) (order : Fintype.card A = p^q)
    (exp : ∀ x : A, (p^e) • x = 0)
    (deg : 28*(p^e-1)*q*(q+1)+76 ≤ G.minDegree + 32*q) :
    ∃ a, ∃ c : G.Walk a a, c.IsCycle ∧ cycleWeight G wv we c = 0 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : p^e = 1
  · have tr : Subsingleton A := ⟨fun x y => by
      have h1 := exp x
      have h2 := exp y
      rw [h,one_smul] at h1 h2
      exact h1.trans h2.symm⟩
    have eq : p^q = 1 := order.symm.trans (Fintype.card_eq_one_iff.mpr
      ⟨0,fun x => tr.elim _ _⟩)
    have q0 : q = 0 := by
      by_contra! ne
      have lt := one_lt_pow₀ hp.one_lt ne
      omega
    rw [q0] at deg
    apply graph_forces G wv we 4 (by omega)
    exact fun B b => pgame e exp B b q _ order (by subst q; simp)
  have l : 1 ≤ p^e-1 := by have := pow_pos hp.pos e; omega
  let N := (7*(p^e-1)*q*(q+1)+9)/2 - 4*q
  have le : 8*q ≤ 7*(p^e-1)*q*(q+1)+8 := by
    rcases q with _|q
    · simp
    have h1 := Nat.mul_le_mul_right (q+1) (show 7 ≤ 7*(p^e-1) by omega)
    have h2 := Nat.mul_le_mul_left (7*(p^e-1)*(q+1)) (show 2 ≤ q+1+1 by omega)
    omega
  have eq : 28*(p^e-1)*q*(q+1) = 4*(7*(p^e-1)*q*(q+1)) := by ring
  apply graph_forces G wv we N
  · dsimp [N]
    have ev : 2 ∣ 7*(p^e-1)*q*(q+1) := by
      rcases Nat.even_or_odd q with ⟨r,hr⟩|⟨r,hr⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
      · exact dvd_mul_of_dvd_right (by omega) _
    omega
  exact fun B b => pgame e exp B b q N order (by dsimp [N]; omega)

/-- A uniform corollary for elementary groups. -/
lemma elementary_size {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (large : 27889 < p^q) :
    28*(p-1)*q*(q+1)+76 ≤ p^q + 1 + 32*q := by
  have ample : 28*q*(q+1) ≤ p^(q-1) := by
    by_cases hi : 14 ≤ q
    · apply le_trans _ (Nat.pow_le_pow_left hp _)
      clear hq large
      induction q, hi using Nat.le_induction with
      | base => decide
      | succ q h ih =>
        rw [Nat.add_sub_cancel,show 2^q = 2^(q-1)*2 by
          rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        have le := Nat.mul_le_mul_left (28*(q+1)) (show q+1+1 ≤ q*2 by omega)
        rw [show 28*(q+1)*(q*2) = 28*q*(q+1)*2 by ring] at le
        omega
    have test : ∀ t : ℕ, (t-1)^q ≤ 27889 → 28*q*(q+1) ≤ t^(q-1) →
        28*q*(q+1) ≤ p^(q-1) := by
      intro t h l
      apply l.trans
      apply Nat.pow_le_pow_left
      by_contra! bad
      exact large.not_ge ((Nat.pow_le_pow_left (show p ≤ t-1 by omega) q).trans h)
    interval_cases q
    · exact test 168 (by decide) (by decide)
    · exact test 19 (by decide) (by decide)
    · exact test 9 (by decide) (by decide)
    · exact test 6 (by decide) (by decide)
    · exact test 5 (by decide) (by decide)
    · exact test 4 (by decide) (by decide)
    all_goals exact test 3 (by decide) (by decide)
  have le := Nat.mul_le_mul_right p ample
  rw [← pow_succ,Nat.sub_add_cancel (by omega)] at le
  have eq : 28*q*(q+1)*p = 28*(p-1)*q*(q+1)+28*q*(q+1) := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
    ring
  have lb := Nat.mul_le_mul_right (q+1) (show 56 ≤ 28*q by omega)
  omega

end Dense

/-- Order three. The core remains connected after deletion of fewer
than half the group order. Every edge to its boundary realizes every
nonzero weight on a cycle inside the core and its boundary. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → Fintype.card A = 3 →
    G.minDegree = Fintype.card A + 1 →
    ∀ (U : Finset (Fin n)) (c : Fin n), c ∉ U → Fintype.card A + 1 ≤ U.card →
    (∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U) →
    (∀ Z ⊂ U, Z.Nonempty → ∀ z : Fin n, ∃ x ∈ Z, ∃ y ∉ Z, y ≠ z ∧ G.Adj x y) →
    (∃ b ∈ U, G.Adj b c) →
    (∀ D : Finset (Fin n), 2*D.card < Fintype.card A →
      ∀ T Z : Finset (Fin n), T ⊆ U \ D → T.Nonempty → Z ⊆ U \ D → Z.Nonempty →
      T ∪ Z = U \ D → Disjoint T Z → ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y) →
    (∀ b ∈ U, ∀ e : G.Adj b c, ∀ g : A, g ≠ 0 → ∃ p : G.Walk c b, (p.cons e).IsCycle ∧
      (∀ z ∈ p.support, z ∈ insert c U) ∧ cycleWeight G wv we (p.cons e) = g) →
    ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ cycleWeight G wv we p = 0

/-- The sharp prime case above order three, with the same core restrictions. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 < Fintype.card A →
    (Fintype.card A).Prime → G.minDegree = Fintype.card A + 1 →
    ∀ (U : Finset (Fin n)) (c : Fin n), c ∉ U → Fintype.card A + 1 ≤ U.card →
    (∀ x ∈ U, ∀ y, G.Adj x y → y ∈ insert c U) →
    (∀ Z ⊂ U, Z.Nonempty → ∀ z : Fin n, ∃ x ∈ Z, ∃ y ∉ Z, y ≠ z ∧ G.Adj x y) →
    (∃ b ∈ U, G.Adj b c) →
    (∀ D : Finset (Fin n), 2*D.card < Fintype.card A →
      ∀ T Z : Finset (Fin n), T ⊆ U \ D → T.Nonempty → Z ⊆ U \ D → Z.Nonempty →
      T ∪ Z = U \ D → Disjoint T Z → ∃ x ∈ T, ∃ y ∈ Z, G.Adj x y) →
    (∀ b ∈ U, ∀ e : G.Adj b c, ∀ g : A, g ≠ 0 → ∃ p : G.Walk c b, (p.cons e).IsCycle ∧
      (∀ z ∈ p.support, z ∈ insert c U) ∧ cycleWeight G wv we (p.cons e) = g) →
    ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ cycleWeight G wv we p = 0

/-- Cyclic composite groups. -/
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [IsAddCyclic A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime →
    Fintype.card A + 1 ≤ G.minDegree → G.minDegree + 2 ≤ 2 * Fintype.card A →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

/-- Noncyclic groups outside the prime-power exponent estimate. -/
def H4 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime → ¬ IsAddCyclic A →
    Fintype.card A + 1 ≤ G.minDegree → G.minDegree + 2 ≤ 2 * Fintype.card A →
    (∀ p q : ℕ, p.Prime → 2 ≤ q → Fintype.card A = p^q → (∀ x : A, p • x = 0) →
      Fintype.card A ≤ 27889) →
    (∀ p q e : ℕ, p.Prime → Fintype.card A = p^q → (∀ x : A, (p^e) • x = 0) →
      G.minDegree + 32*q < 28*(p^e-1)*q*(q+1)+76) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2407_01198_R1.H2 := by
  classical
  intro three sharp cyclic other A _ _ n G _ wv we conn k lo hi
  by_cases pr : (Fintype.card A).Prime
  case neg =>
    by_cases c : IsAddCyclic A
    · exact cyclic A n G wv we conn k pr lo hi
    by_contra no
    have := conn.nonempty
    apply no
    have fail : ∀ p q e : ℕ, p.Prime → Fintype.card A = p^q → (∀ x : A, (p^e) • x = 0) →
        G.minDegree + 32*q < 28*(p^e-1)*q*(q+1)+76 :=
      fun _ _ _ hp order exp => lt_of_not_ge (fun h => no (power_forces G wv we hp order exp h))
    refine other A n G wv we conn k pr c lo hi ?_ fail
    intro p q hp hq order exp
    by_contra! large
    rw [order] at large lo
    have le := elementary_size hp.two_le hq large
    have f := fail p q 1 hp order (by simpa)
    rw [pow_one] at f
    omega
  by_contra no
  have safe : ∀ x (p : G.Walk x x), p.IsCycle → cycleWeight G wv we p ≠ 0 :=
    fun x p h he => no ⟨x,p,h,he⟩
  obtain ⟨x⟩ := conn.nonempty
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by omega : 0 < G.minDegree) (G.minDegree_le_degree x))
  let : Nontrivial (Fin n) := ⟨x,y,((G.mem_neighborFinset _ _).mp hy).ne⟩
  obtain ⟨U,⟨z,hz⟩,c,cn,near,mini⟩ := core G
  have big : Fintype.card A + 1 ≤ U.card := by
    have s : G.neighborFinset z ⊆ (insert c U).erase z := by
      intro w hw
      have e := (G.mem_neighborFinset _ _).mp hw
      exact mem_erase.mpr ⟨e.ne.symm,near z hz w e⟩
    have h := card_le_card s
    rw [card_neighborFinset_eq_degree] at h
    have eq := card_erase_add_one (mem_insert_of_mem hz : z ∈ insert c U)
    rw [card_insert_of_notMem cn] at eq
    have := G.minDegree_le_degree z
    omega
  have ne : (U.erase z).Nonempty := card_pos.mp (by
    have := card_erase_add_one hz
    omega)
  obtain ⟨b,hb,w,wn,wz,e⟩ := mini _ (erase_ssubset hz) ne z
  have bu := mem_of_mem_erase hb
  have wc := (mem_insert.mp (near b bu w e)).resolve_right
    (fun h => wn (mem_erase.mpr ⟨wz,h⟩))
  subst w
  have pin := pinned wv we pr safe k lo U c cn big near mini
  have cut := high_core wv we pr safe k lo U c cn near mini
  rcases k.eq_or_lt with eq | lt
  · exact no (three A n G wv we conn eq.symm (pin b bu e).1 U c cn big near mini ⟨b,bu,e⟩
      cut (fun a h f => (pin a h f).2))
  exact no (sharp A n G wv we conn lt pr (pin b bu e).1 U c cn big near mini ⟨b,bu,e⟩
    cut (fun a h f => (pin a h f).2))

end OMA.R_arxiv_2407_01198_R1_H2_R2
