import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Two anchors turn the eleven factorizations into a permutation array.
The 45 edges outside the anchors index permutations. The first factorization
colors the edges. A moving entry x ↦ y records a row omitting x and pairing
the second anchor with y. Every two differently colored edges agree exactly
once, including an agreement at a common endpoint. -/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R2 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2
-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H2.R2.H1.R1.H2.R1.lean
-- Credit: @AlAntonov for the indexed factorization model.
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R2
open Finset
private abbrev X := Fin 10
private abbrev V := Fin 12
private abbrev C := Fin 9
private abbrev Family := Fin 11 → C → Finset (Finset V)
private abbrev E := ↥((univ : Finset X).powersetCard 2)

private def label (x : X) : V := x.succ.succ
private def emb : X ↪ V := ⟨label,fun _ _ h => Fin.succ_inj.mp (Fin.succ_inj.mp h)⟩
private def edge (e : E) := e.val.map emb
private def spoke (x : X) : Finset V := {1,label x}

private lemma admissible (x : X) : label x ≠ 0 ∧ label x ≠ 1 := by
  fin_cases x <;> decide

private lemma mem (x : X) (e : E) : label x ∈ edge e ↔ x ∈ e.val :=
  mem_map' emb

private lemma ends (e : E) : (edge e).card = 2 ∧ 0 ∉ edge e ∧ 1 ∉ edge e := by
  refine ⟨by rw [edge,card_map]; exact (mem_powersetCard.mp e.property).2, ?_, ?_⟩
  · intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    exact (admissible a).1 ha
  · intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    exact (admissible a).2 ha

private lemma edgeInj : Function.Injective edge :=
  fun _ _ h => Subtype.ext (map_injective emb h)

private structure Good (B : Family) : Prop where
  shape : ∀ j r e, e ∈ B j r → e.card = 2 ∧ 0 ∉ e ∧ j.succ ∉ e
  hit : ∀ j r i, i ≠ 0 → i ≠ j.succ → ∃! e, e ∈ B j r ∧ i ∈ e
  row : ∀ j (e : Finset V), e.card = 2 → 0 ∉ e → j.succ ∉ e → ∃! r, e ∈ B j r
  bound : ∀ j k, j ≠ k → ∀ r s, (B j r ∩ B k s).card ≤ 1

variable {B : Family}

private lemma apart (h : Good B) {j r e f} (he : e ∈ B j r) (hf : f ∈ B j r)
    (ne : e ≠ f) : Disjoint e f := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,a,b⟩ := h.shape j r e he
  exact ne ((h.hit j r i (fun z => a (z ▸ hi)) (fun z => b (z ▸ hi))).unique
    ⟨he,hi⟩ ⟨hf,hj⟩)

private lemma rigid (h : Good B) {j k r s e f} (ne : e ≠ f)
    (u : e ∈ B j r) (v : f ∈ B j r) (w : e ∈ B k s) (t : f ∈ B k s) : j = k :=
  by_contra fun jk => ne (card_le_one.mp (h.bound j k jk r s) e (mem_inter.mpr ⟨u,w⟩)
    f (mem_inter.mpr ⟨v,t⟩))

private lemma locate (h : Good B) (e : E) (x : X) (hx : x ∉ e.val) :
    ∃ y : X, y ∉ e.val ∧ y ≠ x ∧ ∃ r, edge e ∈ B x.succ r ∧ spoke y ∈ B x.succ r := by
  obtain ⟨sz,n0,n1⟩ := ends e
  obtain ⟨r,hr,_⟩ := h.row x.succ (edge e) sz n0 (mt (mem x e).mp hx)
  obtain ⟨f,⟨hf,one⟩,_⟩ := h.hit x.succ r 1 (by decide) (admissible x).2.symm
  obtain ⟨fc,f0,fx⟩ := h.shape _ _ _ hf
  obtain ⟨b,hb,b1⟩ := exists_mem_ne (show 1 < f.card by omega) 1
  have bn : b ≠ 0 := fun z => f0 (z ▸ hb)
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero bn
  obtain ⟨y,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show a ≠ 0 by intro z; subst a; exact b1 rfl)
  have eq : spoke y = f := eq_of_subset_of_card_le
    (by simp [spoke,insert_subset_iff,one,show label y ∈ f from hb])
    (by simp [spoke,(admissible y).2.symm,fc])
  have dj := apart h hr hf (fun z => n1 (z.symm ▸ one))
  exact ⟨y,fun hy => disjoint_left.mp dj ((mem y e).mpr hy) hb,
    fun z => fx (by subst y; exact hb),r,hr,eq.symm ▸ hf⟩

private lemma construct (h : Good B) :
    ∃ (P : E → Equiv.Perm X) (c : E → C),
      (∀ e x, P e x = x ↔ x ∈ e.val) ∧
      (∀ e f, e ≠ f → (univ.filter fun x => P e x = P f x).card +
        (if c e = c f then 1 else 0) ≤ 1) := by
  classical
  choose! g spec using locate h
  let p (e : E) (x : X) := if x ∈ e.val then x else g e x
  have fix (e : E) (x : X) : p e x = x ↔ x ∈ e.val := by
    unfold p
    split
    · next hx => exact iff_of_true rfl hx
    · next hx => simp [hx,(spec e x hx).2.1]
  have move (e : E) (x : X) (hx : x ∉ e.val) :
      p e x ∉ e.val ∧ ∃ r, edge e ∈ B x.succ r ∧ spoke (p e x) ∈ B x.succ r := by
    simp only [p,if_neg hx]
    exact ⟨(spec e x hx).1,(spec e x hx).2.2⟩
  have inj (e : E) : Function.Injective (p e) := by
    intro x y eq
    by_cases hx : x ∈ e.val
    · rw [(fix e x).mpr hx] at eq
      by_cases hy : y ∈ e.val
      · exact eq.trans ((fix e y).mpr hy)
      · exact ((move e y hy).1 (eq ▸ hx)).elim
    by_cases hy : y ∈ e.val
    · rw [(fix e y).mpr hy] at eq
      exact ((move e x hx).1 (eq.symm ▸ hy)).elim
    obtain ⟨r,u,v⟩ := (move e x hx).2
    obtain ⟨s,w,t⟩ := (move e y hy).2
    rw [← eq] at t
    exact Fin.succ_inj.mp (rigid h (fun z => (ends e).2.2 (by rw [z]; simp [spoke])) u v w t)
  have zero (e : E) : ∃ r, edge e ∈ B 0 r :=
    (h.row 0 _ (ends e).1 (ends e).2.1 (ends e).2.2).exists
  choose c hc using zero
  refine ⟨fun e => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj e)),c,fix,?_⟩
  intro e f ne
  change (univ.filter fun x => p e x = p f x).card + _ ≤ 1
  have diff : edge e ≠ edge f := fun eq => ne (edgeInj eq)
  have joint (x : X) (eq : p e x = p f x) :
      (x ∈ e.val ∧ x ∈ f.val) ∨
      (x ∉ e.val ∧ x ∉ f.val ∧ ∃ r, edge e ∈ B x.succ r ∧ edge f ∈ B x.succ r) := by
    have iff : x ∈ e.val ↔ x ∈ f.val := by rw [← fix,← fix,eq]
    by_cases hx : x ∈ e.val
    · exact Or.inl ⟨hx,iff.mp hx⟩
    have hy := mt iff.mpr hx
    obtain ⟨r,u,v⟩ := (move e x hx).2
    obtain ⟨s,w,t⟩ := (move f x hy).2
    rw [← eq] at t
    obtain ⟨a,b,d⟩ := h.shape _ _ _ v
    have rs := (h.row _ _ a b d).unique v t
    exact Or.inr ⟨hx,hy,r,u,rs.symm ▸ w⟩
  split
  · next same =>
      have u := hc e
      rw [same] at u
      have emp : (univ.filter fun x => p e x = p f x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        rcases joint x (mem_filter.mp hx).2 with ⟨a,b⟩|⟨_,_,r,w,t⟩
        · exact disjoint_left.mp (apart h u (hc f) diff) ((mem x e).mpr a) ((mem x f).mpr b)
        · exact Fin.succ_ne_zero x (rigid h diff w t u (hc f))
      rw [emp]; decide
  · rw [Nat.add_zero]
    apply card_le_one.mpr
    intro x hx y hy
    rcases joint x (mem_filter.mp hx).2 with ⟨a,b⟩|⟨_,_,r,u,v⟩ <;>
      rcases joint y (mem_filter.mp hy).2 with ⟨d,k⟩|⟨_,_,s,w,t⟩
    · by_contra xy
      have pair (l : E) (ax : x ∈ l.val) (ay : y ∈ l.val) : l.val = {x,y} :=
        (eq_of_subset_of_card_le (by simp [insert_subset_iff,ax,ay])
          (by rw [(mem_powersetCard.mp l.property).2]; simp [xy])).symm
      exact ne (Subtype.ext ((pair e a d).trans (pair f b k).symm))
    · exact (disjoint_left.mp (apart h w t diff) ((mem x e).mpr a) ((mem x f).mpr b)).elim
    · exact (disjoint_left.mp (apart h u v diff) ((mem y e).mpr d) ((mem y f).mpr k)).elim
    · exact Fin.succ_inj.mp (rigid h diff u v w t)

-- A weighted collision bound. The cost is the square of each fiber size.
private lemma collisions {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]
    (g : I → Y) (w : Y → ℕ) :
    2 * (∑ i, w (g i)) ≤ (∑ i, ∑ j, if g i = g j then 1 else 0) + ∑ y, w y ^ 2 := by
  let n (y : Y) := (univ.filter fun i => g i = y).card
  have fibers (f : Y → ℕ) : ∑ i, f (g i) = ∑ y, n y * f y := by
    rw [← sum_fiberwise univ g (fun i => f (g i))]
    refine sum_congr rfl fun y _ => ?_
    calc
      _ = ∑ _i ∈ univ.filter (fun i => g i = y), f y :=
        sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
      _ = _ := by simp [n]
  have cnt (i : I) : (∑ j, if g i = g j then 1 else 0) = n (g i) := by
    simp only [n,card_filter,eq_comm]
  simp_rw [cnt]
  rw [fibers w,fibers n,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  nlinarith [sq_nonneg ((n y : ℤ) - w y)]

private def agree (P : E → Equiv.Perm X) (c : E → C) (e f : E) : ℕ :=
  (univ.filter fun x => P e x = P f x).card + if c e = c f then 1 else 0

private lemma fortyfive : Fintype.card E = 45 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  rfl

set_option maxHeartbeats 650000 in
private lemma tight (P : E → Equiv.Perm X) (c : E → C)
    (fix : ∀ e x, P e x = x ↔ x ∈ e.val)
    (le : ∀ e f, e ≠ f → agree P c e f ≤ 1) :
    ∀ e f, e ≠ f → agree P c e f = 1 := by
  let w (x y : X) : ℕ := if y = x then 9 else 4
  have cost (x : X) : ∑ y, w x y ^ 2 = 225 := by fin_cases x <;> decide
  have weight (e : E) : ∑ x, w x (P e x) = 50 := by
    have eq (x : X) : w x (P e x) = 4 + (if x ∈ e.val then 1 else 0) * 5 := by
      unfold w
      simp only [fix]
      split <;> rfl
    simp_rw [eq]
    rw [sum_add_distrib,← sum_mul,← card_filter]
    have fil : (univ.filter fun x => x ∈ e.val) = e.val := by ext; simp
    rw [fil,(mem_powersetCard.mp e.property).2]
    simp [X]
  have color := collisions c (fun _ => 5)
  simp only [sum_const,card_univ,fortyfive,smul_eq_mul,C,Fintype.card_fin] at color
  have letters := sum_le_sum (s := univ) (fun x _ => collisions (fun e => P e x) (w x))
  simp only [cost,sum_add_distrib,← mul_sum] at letters
  rw [sum_comm (s := univ) (t := univ) (f := fun x e => w x (P e x))] at letters
  simp only [weight,sum_const,card_univ,fortyfive,smul_eq_mul,X,Fintype.card_fin] at letters
  have mass : 2475 ≤ ∑ e, ∑ f, agree P c e f := by
    simp only [agree,card_filter,sum_add_distrib]
    rw [show (∑ e, ∑ f, ∑ x, if P e x = P f x then 1 else 0) =
        ∑ x, ∑ e, ∑ f, if P e x = P f x then 1 else 0 by
          rw [sum_comm (f := fun x e => ∑ f, if P e x = P f x then 1 else 0)]
          exact sum_congr rfl fun _ _ => sum_comm]
    have aa := Nat.sub_le_iff_le_add.mpr letters
    have bb := Nat.sub_le_iff_le_add.mpr color
    exact Nat.add_le_add aa bb
  let cap (e f : E) : ℕ := 1 + if e = f then 10 else 0
  have bound (e f : E) : agree P c e f ≤ cap e f := by
    by_cases h : e = f
    · subst f; simp [agree,cap,X]
    · simpa [cap,h] using le e f h
  have row (e : E) : ∑ f, cap e f = 55 := by
    simp [cap,sum_add_distrib]; decide
  have hi : ∑ e, ∑ f, cap e f = 2475 := by simp_rw [row]; rw [sum_const,card_univ,fortyfive]; decide
  have major (e : E) (_ : e ∈ univ) : (∑ f, agree P c e f) ≤ ∑ f, cap e f :=
    sum_le_sum fun f _ => bound e f
  have exactSum := le_antisymm (sum_le_sum major) ((le_of_eq hi).trans mass)
  intro e f ne
  have eq := (sum_eq_sum_iff_of_le major).mp exactSum e (mem_univ _)
  have val := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => bound e j)).mp eq f (mem_univ _)
  simpa [cap,ne] using val

-- Representatives in increasing lexicographic order of cycle partitions.
private def standard (i : Fin 7) : Equiv.Perm X :=
  (![([2,3] : List X).formPerm * ([4,5] : List X).formPerm * ([6,7] : List X).formPerm * ([8,9] : List X).formPerm,
     ([2,3] : List X).formPerm * ([4,5] : List X).formPerm * ([6,7,8,9] : List X).formPerm,
     ([2,3] : List X).formPerm * ([4,5,6] : List X).formPerm * ([7,8,9] : List X).formPerm,
     ([2,3] : List X).formPerm * ([4,5,6,7,8,9] : List X).formPerm,
     ([2,3,4] : List X).formPerm * ([5,6,7,8,9] : List X).formPerm,
     ([2,3,4,5] : List X).formPerm * ([6,7,8,9] : List X).formPerm,
     ([2,3,4,5,6,7,8,9] : List X).formPerm] : Fin 7 → Equiv.Perm X) i

private lemma eight (σ : Equiv.Perm X) (size : σ.support.card = 8) :
    ∃ i : Fin 7, σ.cycleType = (standard i).cycleType := by
  let t := σ.cycleType.sort (· ≤ ·)
  have eq : (↑t : Multiset ℕ) = σ.cycleType := Multiset.sort_eq _ _
  have ord : t.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have sum : t.sum = 8 := by
    have h := σ.sum_cycleType.trans size
    rw [← eq] at h
    simpa using h
  have lo (x : ℕ) (hx : x ∈ t) : 2 ≤ x :=
    Equiv.Perm.two_le_of_mem_cycleType (σ := σ) (by rw [← eq]; exact hx)
  have len : t.length ≤ 4 := by
    have h := Multiset.card_nsmul_le_sum (s := (↑t : Multiset ℕ)) (a := 2) (by simpa using lo)
    change t.length * 2 ≤ t.sum at h
    omega
  rw [← eq]
  clear eq
  have forms : t = [2, 2, 2, 2] ∨ t = [2, 2, 4] ∨ t = [2, 3, 3] ∨ t = [2, 6] ∨ t = [3, 5] ∨ t = [4, 4] ∨ t = [8] := by
    generalize t = l at *
    rcases l with _ | ⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩ <;>
      simp [List.pairwise_cons] at ord sum lo len ⊢ <;> omega
  rcases forms with h|h|h|h|h|h|h
  · rw [h]; exact ⟨0,by decide +kernel⟩
  · rw [h]; exact ⟨1,by decide +kernel⟩
  · rw [h]; exact ⟨2,by decide +kernel⟩
  · rw [h]; exact ⟨3,by decide +kernel⟩
  · rw [h]; exact ⟨4,by decide +kernel⟩
  · rw [h]; exact ⟨5,by decide +kernel⟩
  · rw [h]; exact ⟨6,by decide +kernel⟩

private def origin : E := ⟨{0,1}, by decide⟩

private def previous (τ : Equiv.Perm X) (e : E) : E :=
  ⟨e.val.map τ.symm.toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp e.property).2⟩⟩

private def StandardArray (i : Fin 7) (Q : E → Equiv.Perm X) (d : E → C) : Prop :=
  Q origin = standard i ∧ d origin = 0 ∧
  (∀ e x, Q e x = x ↔ x ∈ e.val) ∧
  (∀ e f, e ≠ f → agree Q d e f = 1) ∧
  (∀ e, ∃ j : Fin 7, i ≤ j ∧ (Q e).cycleType = (standard j).cycleType)

private lemma normal (P : E → Equiv.Perm X) (c : E → C)
    (fix : ∀ e x, P e x = x ↔ x ∈ e.val)
    (eq : ∀ e f, e ≠ f → agree P c e f = 1) :
    ∃ i Q d, StandardArray i Q d := by
  have size (e : E) : (P e).support.card = 8 := by
    have setEq : (P e).support = univ \ e.val := by
      ext x
      simp [Equiv.Perm.mem_support,ne_eq,fix]
    rw [setEq,card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp e.property).2]
    decide
  choose rank shape using (fun e => eight (P e) (size e))
  obtain ⟨a,_,best⟩ := exists_min_image univ rank (show (univ : Finset E).Nonempty from ⟨origin,mem_univ _⟩)
  obtain ⟨τ,ht⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr (shape a))
  let Q := fun e => τ * P (previous τ e) * τ⁻¹
  let u := Equiv.swap (c (previous τ origin)) 0
  have q (e : E) (x : X) : Q e x = τ (P (previous τ e) (τ.symm x)) := rfl
  have memPrev (e : E) (x : X) : x ∈ (previous τ e).val ↔ τ x ∈ e.val := by
    rw [previous,mem_map_equiv]; rfl
  have prev : previous τ origin = a := by
    apply Subtype.ext
    ext x
    rw [memPrev,← fix a x]
    have known : ∀ i : Fin 7, ∀ y : X, standard i y = y ↔ y ∈ origin.val := by decide +kernel
    rw [← known (rank a),← ht]
    simp [Equiv.Perm.mul_apply]
  refine ⟨rank a,Q,fun e => u (c (previous τ e)),?_,?_,?_,?_,?_⟩
  · unfold Q; rw [prev]; exact ht
  · exact Equiv.swap_apply_left _ _
  · intro e x
    rw [q,← Equiv.eq_symm_apply,fix,memPrev,Equiv.apply_symm_apply]
  · intro e f ne
    have sep : previous τ e ≠ previous τ f := by
      intro h
      apply ne
      apply Subtype.ext
      ext x
      obtain ⟨y,rfl⟩ := τ.surjective x
      rw [← memPrev,← memPrev,h]
    have same : (univ.filter fun x => Q e x = Q f x) =
        (univ.filter fun x => P (previous τ e) x = P (previous τ f) x).map τ.toEmbedding := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_map_equiv,q,τ.injective.eq_iff]
    unfold agree
    rw [same,card_map]
    simp only [u.injective.eq_iff]
    exact eq _ _ sep
  · intro e
    exact ⟨rank (previous τ e),best _ (mem_univ _),
      Equiv.Perm.cycleType_conj.trans (shape _)⟩

-- The nine edges through zero already display every color exactly once.
-- Thus the colors need not be searched for separately.
private def star (i : C) : E :=
  ⟨{0,i.succ},mem_powersetCard.mpr ⟨subset_univ _,by simp [(Fin.succ_ne_zero i).symm]⟩⟩

private def linked (Q : E → Equiv.Perm X) (e : E) (j : C) : Prop :=
  e = star j ∨ ∀ x, Q e x ≠ Q (star j) x

private def ArrayCase (i : Fin 7) : Prop :=
  ∃ Q : E → Equiv.Perm X,
    Q origin = standard i ∧
    (∀ e x, Q e x = x ↔ x ∈ e.val) ∧
    (∀ e, ∃ j : Fin 7, i ≤ j ∧ (Q e).cycleType = (standard j).cycleType) ∧
    (∀ e, ∃! j, linked Q e j) ∧
    (∀ e f, e ≠ f → ∀ j k, linked Q e j → linked Q f k →
      (univ.filter fun x => Q e x = Q f x).card = if j = k then 0 else 1)

private lemma eraseColors {i : Fin 7} {Q d} (h : StandardArray i Q d) : ArrayCase i := by
  obtain ⟨base,_,fix,score,cycle⟩ := h
  have char (e f : E) : d e = d f ↔ e = f ∨ ∀ x, Q e x ≠ Q f x := by
    by_cases eq : e = f
    · simp [eq]
    have val := score e f eq
    unfold agree at val
    rw [or_iff_right eq]
    constructor
    · intro same x he
      rw [if_pos same] at val
      have pos := card_pos.mpr (show (univ.filter fun y => Q e y = Q f y).Nonempty from
        ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      omega
    · intro apart
      by_contra ne
      have emp : (univ.filter fun x => Q e x = Q f x) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => apart x (mem_filter.mp hx).2
      rw [emp,card_empty,if_neg ne] at val
      omega
  have inj : Function.Injective (fun j => d (star j)) := by
    intro j k eq
    rcases (char _ _).mp eq with same|off
    · have memj : j.succ ∈ (star k).val := same ▸ (show j.succ ∈ (star j).val by simp [star])
      exact Fin.succ_inj.mp ((mem_insert.mp memj).resolve_left (Fin.succ_ne_zero j) |> mem_singleton.mp)
    · exact (off 0 (((fix _ _).mpr (by simp [star])).trans ((fix _ _).mpr (by simp [star])).symm)).elim
  have sur := (Finite.injective_iff_bijective.mp inj).2
  refine ⟨Q,base,fix,cycle,?_,?_⟩
  · intro e
    obtain ⟨j,hj⟩ := sur (d e)
    exact ⟨j,(char _ _).mp hj.symm,fun k hk => inj (((char _ _).mpr hk).symm.trans hj.symm)⟩
  · intro e f ne j k hj hk
    have test : d e = d f ↔ j = k := by
      rw [(char _ _).mpr hj,(char _ _).mpr hk]
      exact inj.eq_iff
    have val := score e f ne
    unfold agree at val
    by_cases eq : j = k
    · rw [if_pos (test.mpr eq)] at val
      rw [if_pos eq]; omega
    · rw [if_neg (mt test.mp eq)] at val
      rw [if_neg eq]; omega

-- The minimum partition decides the shortest moving cycle available
-- anywhere in the array. The four cases correspond to lengths 2, 3, 4, 8.
def H1 : Prop := ∀ i : Fin 7, i.val < 4 → ¬ ArrayCase i

def H2 : Prop := ¬ ArrayCase 4

def H3 : Prop := ¬ ArrayCase 5

def H4 : Prop := ¬ ArrayCase 6

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro a b c d
  rintro ⟨B,h1,h2,h3,h4⟩
  obtain ⟨P,col,fix,le⟩ := construct (B := B) ⟨h1,h2,h3,h4⟩
  obtain ⟨i,Q,g,h⟩ := normal P col fix (tight P col fix le)
  have witness := eraseColors h
  by_cases small : i.val < 4
  · exact a i small witness
  have last : i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases last with rfl|rfl|rfl
  · exact b witness
  · exact c witness
  · exact d witness

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R2
