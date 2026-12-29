import OMAStatements.S_mo_299707
import Mathlib

/-!
# Rewiring distance and straight-line planarization

For fixed source G and target H with the same edge count, the exact
distance is the number of surplus edges plus the Hall deficiency for
matching those edges to missing edges sharing an endpoint.
Give weight two to the surplus edges of a witnessing set, weight zero to
non-neighbouring missing edges, and weight one to the remaining edges.
One rewire decreases total weight by at most one. Conversely, matched
pairs take one move each, and each unmatched pair takes at most two.

For the planar target use a horizontal base and two fans on opposite sides
of a vertical path. The bridge-edge trick and drawing are adapted from
the previous formalization of Gerhard Paseman's answer to O'Rourke's MathOverflow question, due to
@rodolfoquint.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a17f7792f170d5775e6ffc9ea53dc3a0b49373c1/proofs/mo-299707.lean (via LTS Wiki)

namespace Rewiring
open OMA.S_mo_299707 Finset
open scoped Classical
variable {n k : ℕ} {G H : Graph n}

def Share (e f : Edge n) : Prop := ∃ v, v ∈ e.val ∧ v ∈ f.val

def Near (A : Graph n) (f : Edge n) : Prop := ∃ e ∈ A, Share e f

/-- A sequence of at most k legal rewirings. -/
inductive Within {n : ℕ} : Graph n → Graph n → ℕ → Prop
  | stop (G : Graph n) (k : ℕ) : Within G G k
  | step {G J H : Graph n} {k : ℕ} : Rewire G J → Within J H k → Within G H (k+1)

theorem Within.reach (h : Within G H k) : Relation.ReflTransGen Rewire G H := by
  induction h with
  | stop => exact .refl
  | step e _ ih => exact .head e ih

private lemma cost (h : Within G H k) (w : Edge n → ℕ)
    (ok : ∀ e f, Share e f → w e ≤ w f + 1) :
    (∑ e ∈ G, w e) ≤ (∑ e ∈ H, w e) + k := by
  induction h with
  | stop => omega
  | @step G J H k a _ ih =>
    obtain ⟨e,he,f,hf,adj,rfl⟩ := a
    rw [sum_insert (show f ∉ G.erase e from fun h => hf (mem_of_mem_erase h))] at ih
    have := sum_erase_add G w he
    have := ok e f adj
    omega

/-- Hall deficiency lower bound on the budget, for each subset of surplus edges. -/
theorem necessary (h : Within G H k) (A : Graph n) (ha : A ⊆ G \ H) :
    (G \ H).card + A.card ≤ k + ((H \ G).filter (Near A)).card := by
  let w (e : Edge n) := if e ∈ A then 2 else if e ∈ H ∧ ¬ Near A e then 0 else 1
  have hcost := cost h w (by
    intro e f ef
    by_cases he : e ∈ A
    · have near : Near A f := ⟨e,he,ef⟩
      simp [w,he,near];split <;> omega
    simp only [w,he,if_false]
    split_ifs <;> omega)
  have hs : (∑ e ∈ G \ H, w e) = (G \ H).card + A.card := by
    have eq : (G \ H).filter (· ∈ A) = A := by ext e; simp; exact fun h => mem_sdiff.mp (ha h)
    conv_rhs => rhs; rw [← eq,card_filter]
    have one : (G \ H).card = ∑ _e ∈ G \ H, (1 : ℕ) := by simp
    rw [one,← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases a : e ∈ A <;> simp [w,a,(mem_sdiff.mp he).2]
  have ht : (∑ e ∈ H \ G, w e) = ((H \ G).filter (Near A)).card := by
    rw [card_filter]
    refine sum_congr rfl fun e he => ?_
    have hh := (mem_sdiff.mp he).1
    have out : e ∉ A := fun a => (mem_sdiff.mp (ha a)).2 hh
    by_cases m : Near A e <;> simp [w,out,hh,m]
  have p := sum_union (f := w) (disjoint_sdiff_inter G H)
  have q := sum_union (f := w) (disjoint_sdiff_inter H G)
  rw [sdiff_union_inter] at p q
  rw [inter_comm H] at q
  omega

private lemma swap {e f : Edge n} (he : e ∈ G) (hf : f ∉ G)
    (next : Within (insert f (G.erase e)) H k) : Within G H (k+2) := by
  obtain ⟨u,hu⟩ : ∃ u, u ∈ e.val := by
    induction e.val using Sym2.ind with
    | _ u v => exact ⟨u,Sym2.mem_mk_left u v⟩
  obtain ⟨v,hv⟩ : ∃ v, v ∈ f.val := by
    induction f.val using Sym2.ind with
    | _ u v => exact ⟨u,Sym2.mem_mk_left u v⟩
  have weaken {X Y : Graph n} {i} (h : Within X Y i) : Within X Y (i+1) := by
    induction h with
    | stop => exact .stop _ _
    | step e _ ih => exact .step e ih
  by_cases a : Share e f
  · exact .step ⟨e,he,f,hf,a,rfl⟩ (weaken next)
  have ne : u ≠ v := fun h => a ⟨u,hu,h.symm ▸ hv⟩
  let g : Edge n := ⟨s(u,v),by simp [ne]⟩
  have eg : Share e g := ⟨u,hu,Sym2.mem_mk_left u v⟩
  have gf : Share g f := ⟨v,Sym2.mem_mk_right u v,hv⟩
  have es : e ≠ g := fun h => a (h.symm ▸ gf)
  have fs : f ≠ g := fun h => a (h.symm ▸ eg)
  by_cases hg : g ∈ G
  · let J := insert f (G.erase g)
    have r : Rewire G J := ⟨g,hg,f,hf,gf,rfl⟩
    have t : Rewire J (insert f (G.erase e)) := by
      refine ⟨e,by simp [J,es,he],g,by simp [J,fs.symm],eg,?_⟩
      ext i
      simp only [J,mem_insert,mem_erase]
      grind
    exact .step r (.step t next)
  · let J := insert g (G.erase e)
    have r : Rewire G J := ⟨e,he,g,by exact hg,eg,rfl⟩
    have t : Rewire J (insert f (G.erase e)) := by
      refine ⟨g,mem_insert_self _ _,f,by simp [J,fs,hf],gf,?_⟩
      ext i
      simp only [J,mem_insert,mem_erase]
      grind
    exact .step r (.step t next)

private lemma realize (M : Graph n) (f : Edge n → Edge n)
    (eq : G.card = H.card) (sub : M ⊆ G \ H) (inj : Set.InjOn f M)
    (fit : ∀ e ∈ M, f e ∈ H \ G ∧ Share e (f e))
    (budget : 2 * (G \ H).card ≤ k + M.card) : Within G H k := by
  generalize hd : (G \ H).card = d at *
  induction d generalizing k M G with
  | zero =>
    have incl := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)
    exact (eq_of_subset_of_card_le incl eq.ge).symm ▸ Within.stop G k
  | succ d ih =>
    have poss : ∃ e ∈ G \ H, ∃ b ∈ H \ G, (M = ∅ ∨ (e ∈ M ∧ b = f e)) := by
      rcases M.eq_empty_or_nonempty with emp|⟨e,he⟩
      · have cc := card_sdiff_add_card_inter H G
        rw [inter_comm H] at cc
        have := card_sdiff_add_card_inter G H
        obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G \ H).card by omega)
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (H \ G).card by omega)
        exact ⟨e,he,b,hb,Or.inl emp⟩
      · exact ⟨e,sub he,f e,(fit e he).1,Or.inr ⟨he,rfl⟩⟩
    obtain ⟨e,he,b,hb,alt⟩ := poss
    let J := insert b (G.erase e)
    obtain ⟨eg,eh⟩ := mem_sdiff.mp he
    obtain ⟨bh,bg⟩ := mem_sdiff.mp hb
    have ec : J.card = H.card := by
      unfold J
      rw [card_insert_of_notMem (show b ∉ G.erase e from fun h => bg (mem_of_mem_erase h)),
        card_erase_add_one eg,eq]
    have diff : J \ H = (G \ H).erase e := by
      ext i
      simp only [J,mem_sdiff,mem_insert,mem_erase]
      grind
    have cd : (J \ H).card = d := by
      rw [diff]
      have := card_erase_add_one he
      omega
    rcases alt with emp|⟨m,rfl⟩
    · subst M
      simp only [card_empty] at budget
      have next := ih ∅ ec (empty_subset _) (by simp) (by simp) (k := k-2) cd (by simp;omega)
      have := swap eg bg next
      rwa [show k - 2 + 2 = k by omega] at this
    · have sub' : M.erase e ⊆ J \ H := by rw [diff]; exact erase_subset_erase _ sub
      have fit' (a) (ha : a ∈ M.erase e) : f a ∈ H \ J ∧ Share a (f a) := by
        obtain ⟨ne,am⟩ := mem_erase.mp ha
        obtain ⟨h,s⟩ := fit a am
        have ne' : f a ≠ f e := fun eq => ne (inj am m eq)
        exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, by simp [J,ne',(mem_sdiff.mp h).2]⟩,s⟩
      have mc := card_erase_add_one m
      have ml := card_le_card sub
      have next := ih (M.erase e) ec sub' (inj.mono (coe_subset.mpr (erase_subset e M)))
        fit' (k := k-1) cd (by omega)
      have r : Rewire G J := ⟨e,eg,f e,bg,(fit e m).2,rfl⟩
      have := Within.step r next
      rwa [show k - 1 + 1 = k by omega] at this

/-- Exact budget criterion. The number of moves beyond one per replacement
is the maximum deficiency in the incidence matching problem. -/
theorem distance (eq : G.card = H.card) :
    Within G H k ↔ ∀ A : Graph n, A ⊆ G \ H →
      (G \ H).card + A.card ≤ k + ((H \ G).filter (Near A)).card := by
  refine ⟨necessary,fun cap => ?_⟩
  let D := G \ H
  let Y := H \ G
  let r := k - D.card
  have enough : D.card ≤ k := by
    have nil : (H \ G).filter (Near ∅) = ∅ := by ext; simp [Near]
    simpa [D,nil] using cap ∅ (empty_subset _)
  let t (e : D) := (Y.filter (Share e.val)).disjSum (univ : Finset (Fin r))
  have hall (S : Finset D) : S.card ≤ (S.biUnion t).card := by
    rcases S.eq_empty_or_nonempty with emp|⟨a,ha⟩
    · simp [emp]
    let A : Graph n := S.image Subtype.val
    have hA : A ⊆ D := by
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact x.property
    have count := cap A hA
    have size : A.card = S.card := card_image_of_injective _ Subtype.val_injective
    let T := (Y.filter (Near A)).disjSum (univ : Finset (Fin r))
    have sub : T ⊆ S.biUnion t := by
      intro b hb
      cases b with
      | inl b =>
        obtain ⟨by',e,he,adj⟩ := mem_filter.mp (inl_mem_disjSum.mp hb)
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr (mem_filter.mpr ⟨by',adj⟩)⟩
      | inr b => exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card sub)
    rw [show T = _ from rfl,card_disjSum,card_univ,Fintype.card_fin]
    change D.card + A.card ≤ k + (Y.filter (Near A)).card at count
    unfold r
    omega
  obtain ⟨g,inj,member⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let p (e : Edge n) : Edge n ⊕ Fin r := if h : e ∈ D then g ⟨e,h⟩ else .inl e
  have pinj : Set.InjOn p D := by
    intro e he f hf h
    simp only [p,dif_pos (show e ∈ D from he),dif_pos (show f ∈ D from hf)] at h
    exact congrArg Subtype.val (inj h)
  let M := D.filter fun e => ∃ b, p e = .inl b
  let f (e : Edge n) := (p e).elim id (fun _ => e)
  have fp (e) (he : e ∈ M) : p e = .inl (f e) := by
    obtain ⟨b,hb⟩ := (mem_filter.mp he).2
    simp [f,hb]
  have sub : M ⊆ D := filter_subset _ _
  have few : (D \ M).card ≤ r := by
    let R := (univ : Finset (Fin r)).image (@Sum.inr (Edge n) _)
    have sub' : (D \ M).image p ⊆ R := by
      intro z hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      obtain ⟨hd,hm⟩ := mem_sdiff.mp he
      cases h : p e with
      | inl b => exact (hm (mem_filter.mpr ⟨hd,b,h⟩)).elim
      | inr i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have le := (card_le_card sub').trans (card_image_le (s := (univ : Finset (Fin r))))
    rw [card_image_of_injOn (pinj.mono (coe_subset.mpr sdiff_subset)),card_univ,Fintype.card_fin] at le
    exact le
  refine realize M f eq sub ?_ ?_ ?_
  · intro a ha b hb h
    exact pinj (sub ha) (sub hb) (by rw [fp a ha,fp b hb,h])
  · intro e he
    have h := member ⟨e,sub he⟩
    have hm : p e ∈ t ⟨e,sub he⟩ := by simpa only [p,dif_pos (sub he)] using h
    rw [fp e he] at hm
    exact mem_filter.mp (inl_mem_disjSum.mp hm)
  · have sum := card_sdiff_add_card_eq_card sub
    change 2 * D.card ≤ k + M.card
    unfold r at few
    omega

theorem simple_bound (eq : G.card = H.card) : Within G H (2 * (G \ H).card) :=
  (distance eq).mpr fun A hA => by have := card_le_card hA; omega

/- Two base vertices on a horizontal line and all others on the vertical spine. -/
private def point (i : ℕ) : ℝ × ℝ :=
  if i = 0 then (0,0) else if i = 1 then (2,0) else (1,(i:ℝ))

private lemma point_injective : Function.Injective point := by
  intro i j h
  unfold point at h
  split_ifs at h <;> simp_all

private def Good (i j : ℕ) : Prop := i < j ∧ (i < 2 ∨ j = i+1)

/-- Interior points identify their edge. Heights at fixed distance from a fan
vertex scale linearly with the index of the spine vertex. -/
private def Interior (i j : ℕ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ z.1 < 2 ∧
    ((z.2 = 0 ∧ i = 0 ∧ j = 1) ∨ (0 < z.2 ∧
      ((z.1 < 1 ∧ i = 0 ∧ z.2 = z.1 * j) ∨
       (1 < z.1 ∧ i = 1 ∧ z.2 = (2-z.1) * j) ∨
       (z.1 = 1 ∧ (i : ℝ) < z.2 ∧ z.2 < (i : ℝ)+1 ∧ j = i+1))))

private lemma unique {i j k l : ℕ} {z : ℝ × ℝ}
    (a : Interior i j z) (other : Interior k l z) : i = k ∧ j = l := by
  rcases a with ⟨p,q,⟨e,rfl,rfl⟩|⟨r,a⟩⟩
  · rcases other.2.2 with ⟨_,rfl,rfl⟩|⟨r,_⟩
    · exact ⟨rfl,rfl⟩
    · linarith
  rcases other.2.2 with ⟨e,_,_⟩|⟨_,b⟩
  · linarith
  rcases a with ⟨u,rfl,a⟩|⟨u,rfl,a⟩|⟨u,a,h,rfl⟩ <;>
    rcases b with ⟨v,rfl,b⟩|⟨v,rfl,b⟩|⟨v,b,t,rfl⟩ <;> try linarith
  · exact ⟨rfl,Nat.cast_injective (R := ℝ) (mul_left_cancel₀ p.ne' (a.symm.trans b))⟩
  · exact ⟨rfl,Nat.cast_injective (R := ℝ)
      (mul_left_cancel₀ (by linarith : 2-z.1 ≠ 0) (a.symm.trans b))⟩
  · have h₁ : i < k+1 := by exact_mod_cast a.trans t
    have h₂ : k < i+1 := by exact_mod_cast b.trans h
    omega

private lemma away {i j v : ℕ} (a : Interior i j (point v)) : False := by
  by_cases hv : v = 0
  · simpa [hv,point] using a.1
  by_cases hv' : v = 1
  · simpa [hv',point] using a.2.1
  have hp : point v = (1,(v:ℝ)) := by simp [point,hv,hv']
  rw [hp] at a
  rcases a.2.2 with ⟨e,_,_⟩|⟨_,⟨e,_,_⟩|⟨e,_,_⟩|⟨_,p,q,_⟩⟩
  · exact hv (by change (v:ℝ) = 0 at e; exact_mod_cast e)
  · exact lt_irrefl _ e
  · exact lt_irrefl _ e
  · have h₁ : i < v := by change (i:ℝ) < v at p; exact_mod_cast p
    have h₂ : v < i+1 := by change (v:ℝ) < (i:ℝ) + 1 at q; exact_mod_cast q
    omega

private lemma classify {i j : ℕ} (good : Good i j) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (point i) (point j)) :
    z = point i ∨ z = point j ∨ Interior i j z := by
  rw [segment_eq_image] at hz
  obtain ⟨t,⟨ht,hu⟩,rfl⟩ := hz
  rcases ht.eq_or_lt with h|hp
  · subst t; simp
  rcases hu.eq_or_lt with h|hq
  · subst t; simp
  right; right
  rcases good with ⟨h,g⟩
  by_cases hl : j = 1
  · have hi : i = 0 := by omega
    subst i j
    rw [show point 1 = (2,0) by simp [point],show point 0 = (0,0) by simp [point]]
    unfold Interior
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,zero_add]
    exact ⟨by linarith,by linarith,Or.inl ⟨by trivial,by trivial,by trivial⟩⟩
  have hj : point j = (1,(j:ℝ)) := by simp [point,hl,show j ≠ 0 by omega]
  have hjp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  by_cases i0 : i = 0
  · subst i
    rw [hj,show point 0 = (0,0) by simp [point]]
    unfold Interior
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_zero,zero_add,mul_one]
    exact ⟨hp,by linarith,Or.inr ⟨mul_pos hp hjp,Or.inl ⟨hq,by trivial,by trivial⟩⟩⟩
  by_cases i1 : i = 1
  · subst i
    rw [hj,show point 1 = (2,0) by simp [point]]
    unfold Interior
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_zero,zero_add,mul_one]
    refine ⟨by linarith,by linarith,Or.inr ⟨mul_pos hp hjp,Or.inr (Or.inl ⟨by linarith,by trivial,?_⟩)⟩⟩
    ring
  have hi : point i = (1,(i:ℝ)) := by simp [point,i0,i1]
  have eq : j = i+1 := by omega
  rw [hi,hj,eq]
  unfold Interior
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  have : (0 : ℝ) ≤ i := by positivity
  exact ⟨by linarith,by linarith,Or.inr ⟨by linarith,Or.inr (Or.inr
    ⟨by linarith,by linarith,by linarith,by trivial⟩)⟩⟩

private abbrev Slot (n : ℕ) := Fin (n-2) × Fin 3

private def left (a : Slot n) : Fin n :=
  ⟨if a.2.val < 2 then a.2.val else if a.1.val = 0 then 0 else a.1.val + 1,by
    have := a.1.isLt
    split_ifs <;> omega⟩

private def right (a : Slot n) : Fin n :=
  ⟨if a.2.val = 2 ∧ a.1.val = 0 then 1 else a.1.val + 2,by
    have := a.1.isLt
    split_ifs <;> omega⟩

private lemma good (a : Slot n) : Good (left a).val (right a).val := by
  have := a.2.isLt
  simp only [Good,left,right]
  split_ifs <;> omega

private def edge (a : Slot n) : Edge n :=
  ⟨s(left a,right a),by
    have ne : left a ≠ right a := fun h => (good a).1.ne (congrArg Fin.val h)
    simp [ne]⟩

private lemma injective : Function.Injective (edge (n := n)) := by
  intro a b h
  have he : s(left a,right a) = s(left b,right b) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨x,y⟩|⟨x,y⟩
  · have ha := a.2.isLt
    have hb := b.2.isLt
    replace x := congrArg Fin.val x
    replace y := congrArg Fin.val y
    simp only [left,right] at x y
    apply Prod.ext <;> apply Fin.ext <;> split_ifs at x y <;> omega
  · have p := (good a).1
    rw [x,y] at p
    exact (not_lt_of_ge (good b).1.le p).elim

private def pos (i : Fin n) : ℝ × ℝ := point i.val

private lemma drawing (sub : H ⊆ univ.image edge) : ProperDrawing H pos := by
  have law {a b : Fin n} (hab : Adjacent H a b) {z} (hz : z ∈ segment ℝ (pos a) (pos b)) :
      z = pos a ∨ z = pos b ∨
        ∃ i j : Fin n, s(a,b) = s(i,j) ∧ Interior i.val j.val z := by
    obtain ⟨e,he,eq⟩ := hab
    obtain ⟨u,_,rfl⟩ := mem_image.mp (sub he)
    change s(left u,right u) = s(a,b) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases classify (good u) hz with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨_,_,eq.symm,h⟩)
    · rw [segment_symm] at hz
      rcases classify (good u) hz with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_,_,eq.symm,h⟩)
  have inj : Function.Injective (pos (n := n)) := fun _ _ h => Fin.ext (point_injective h)
  have onEdge (a b : Fin n) (hab : Adjacent H a b) (v)
      (h : pos v ∈ segment ℝ (pos a) (pos b)) : v = a ∨ v = b := by
    rcases law hab h with e|e|⟨_,_,_,e⟩
    · exact Or.inl (inj e)
    · exact Or.inr (inj e)
    · exact (away e).elim
  refine ⟨inj,onEdge,?_⟩
  intro a b c d hab hcd ne z p q
  rcases law hab p with rfl|rfl|⟨i,j,l,e⟩
  · exact ⟨a,Or.inl rfl,onEdge c d hcd _ q,rfl⟩
  · exact ⟨b,Or.inr rfl,onEdge c d hcd _ q,rfl⟩
  rcases law hcd q with rfl|rfl|⟨s,t,r,f⟩
  · exact (away e).elim
  · exact (away e).elim
  obtain ⟨h₁,h₂⟩ := unique e f
  exact (ne (l.trans (by rw [Fin.ext h₁,Fin.ext h₂,r]))).elim

/-- Exact shortest planarization with a lower-bound witness for every
straight-line planar target. The witness is a set of surplus edges. -/
theorem optimal (G : Graph n) (bound : G.card + 6 ≤ 3 * n) :
    ∃ (k : ℕ) (H : Graph n), H.card = G.card ∧ Within G H k ∧
      (∃ p, ProperDrawing H p) ∧ k ≤ 2 * G.card ∧
      ∀ J : Graph n, J.card = G.card → (∃ p, ProperDrawing J p) →
      ∃ A : Graph n, A ⊆ G \ J ∧
        k + ((J \ G).filter (Near A)).card ≤ (G \ J).card + A.card := by
  have enough : G.card ≤ (univ.image (edge (n := n))).card := by
    rw [card_image_of_injective _ injective,card_univ]
    simp only [Slot,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨H,sub,eq⟩ := exists_subset_card_eq enough
  let success (i : ℕ) := ∃ J : Graph n, J.card = G.card ∧ Within G J i ∧ ∃ p, ProperDrawing J p
  have yes : success (2 * (G \ H).card) :=
    ⟨H,eq,simple_bound eq.symm,pos,drawing sub⟩
  have ex : ∃ i, success i := ⟨_,yes⟩
  let d := Nat.find ex
  obtain ⟨J,hj,path,planar⟩ := Nat.find_spec ex
  refine ⟨d,J,hj,path,planar,(Nat.find_min' ex yes).trans
    (Nat.mul_le_mul_left _ (card_le_card sdiff_subset)),?_⟩
  intro F hf draw
  by_cases hd : d = 0
  · refine ⟨∅,empty_subset _,?_⟩
    have nil : (F \ G).filter (Near ∅) = ∅ := by ext; simp [Near]
    simp [nil,hd]
  have no : ¬ Within G F (d-1) := fun h =>
    Nat.find_min ex (show d-1 < d by omega) ⟨F,hf,h,draw⟩
  rw [distance hf.symm] at no
  push Not at no
  obtain ⟨A,ha,h⟩ := no
  exact ⟨A,ha,by omega⟩

end Rewiring

theorem OMA.solution : type_of% @OMA.S_mo_299707.main := by
  intro n G bound
  obtain ⟨_,H,eq,path,planar,_⟩ := Rewiring.optimal G bound
  exact ⟨H,eq,path.reach,planar⟩
