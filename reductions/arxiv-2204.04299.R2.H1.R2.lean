import OMAReductions.R_arxiv_2204_04299_R2
import Mathlib

-- Reduction arxiv-2204.04299.R2.H1.R2 of step arxiv-2204.04299.R2.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_arxiv_2204_04299_R2_H1_R2
open OMA.S_arxiv_2204_04299 Finset

/-!
# Every odd cut of an ordered regular graph has size at least its degree

Credit: @PythonProgrammer77, with Codex. The ordered condition is that of the R2
reduction of @Cameron-Lyons for the Brualdi and Busch et al. conjecture.
See James M. Shook, arXiv:2204.04299, Conjecture 1.

In either shore of a cut of size less than k, every vertex has a neighbor
on that shore meeting no cut edge. A shortest internal edge with two such
ends forces the opposite shore to be bipartite. An odd bipartite shore
of a k-regular graph must have at least k edges leaving it.
-/

namespace OrderedCuts
open Finset

variable {n k : ℕ} {G : SimpleGraph (Fin n)}
variable {e : Equiv.Perm (Fin n)}

lemma nested (hp : ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
    G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x)
    {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (Cx : ∀ z ∈ Sᶜ, ¬G.Adj x z) (Cy : ∀ z ∈ Sᶜ, ¬G.Adj y z)
    (hxy : G.Adj x y) {u v : Fin n} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (huv : G.Adj u v) (h : e x < e u) : e v < e y := by
  have hne : v ≠ y := by rintro rfl; exact mem_compl.mp hv hy
  by_contra! h'
  have hy' := lt_of_le_of_ne h' (fun eq => hne (e.injective eq.symm))
  have nxv : x ≠ v := by rintro rfl; exact mem_compl.mp hv hx
  have nuy : u ≠ y := by rintro rfl; exact mem_compl.mp hu hy
  rcases hp x u y v h hy' nxv nuy hxy huv with t|t
  · exact Cx v hv t
  · exact Cy u hu t.symm

variable [DecidableRel G.Adj]

lemma clean_neighbor (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    {S : Finset (Fin n)}
    (hs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) < k)
    {x : Fin n} (hx : x ∈ S) :
    ∃ y ∈ S, G.Adj x y ∧ ∀ z ∈ Sᶜ, ¬ G.Adj y z := by
  by_contra! h
  let f := fun a b => (if G.Adj a b then 1 else 0 : ℕ)
  have hle : ∑ y ∈ S.erase x, f x y ≤ ∑ y ∈ S.erase x, ∑ z ∈ Sᶜ, f y z := by
    refine sum_le_sum fun y hy => ?_
    by_cases hxy : G.Adj x y
    · obtain ⟨z,hz,hz'⟩ := h y (mem_of_mem_erase hy) hxy
      have h1 := single_le_sum (f := f y) (fun _ _ => Nat.zero_le _) hz
      simpa [f, hxy, hz'] using h1
    simp [f, hxy]
  have hx0 : f x x = 0 := if_neg (by simp)
  have hsum := sum_erase_add S (f x) hx
  have hsum' := sum_erase_add S (fun v => ∑ z ∈ Sᶜ, f v z) hx
  have hr := sum_add_sum_compl S (f x)
  change (∑ y ∈ S, ∑ z ∈ Sᶜ, f y z) < k at hs
  have hdeg : (∑ y, f x y) = k := hd x
  omega

lemma independence_bound (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    {S : Finset (Fin n)}
    (hs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) < k)
    (P : Fin n → Prop) [DecidablePred P]
    (hi : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x → ¬ P y) :
    #(S.filter P) ≤ #(S.filter fun x => ¬ P x) := by
  let f := fun a b => (if G.Adj a b then 1 else 0 : ℕ)
  let A := S.filter P
  let B := S.filter fun x => ¬ P x
  have h1 : (∑ x ∈ A, ∑ y ∈ S, f x y) ≤ #B * k := by
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, f x y := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hxS,hxp⟩ := mem_filter.mp hx
        symm
        apply sum_filter_of_ne
        intro y hy hy'
        exact hi x hxS y hy (by simpa [f] using hy') hxp
      _ = ∑ y ∈ B, ∑ x ∈ A, f x y := sum_comm
      _ ≤ ∑ _y ∈ B, k := by
        refine sum_le_sum fun y _ => ?_
        rw [← hd y]
        refine (sum_le_univ_sum_of_nonneg fun x => Nat.zero_le (f x y)).trans ?_
        exact sum_le_sum fun x _ => by simp only [f, show G.Adj x y ↔ G.Adj y x from ⟨fun h => h.symm, fun h => h.symm⟩, le_refl]
      _ = _ := by simp
  have h2 : (∑ x ∈ A, ∑ y ∈ Sᶜ, f x y) < k :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) hs
  have h3 : (∑ x ∈ A, ∑ y ∈ S, f x y) + (∑ x ∈ A, ∑ y ∈ Sᶜ, f x y) =
      #A * k := by
    rw [← sum_add_distrib]
    simp_rw [sum_add_sum_compl]
    simp [f, hd]
  change #A ≤ #B
  by_contra! ha
  have h4 := Nat.mul_le_mul_right k ha
  rw [Nat.succ_mul] at h4
  omega

lemma same_side_edge (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    {S : Finset (Fin n)}
    (hs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) < k)
    (ho : Odd #S) (P : Fin n → Prop) [DecidablePred P] :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ (P x ↔ P y) := by
  by_contra h
  have h1 := independence_bound hd hs P fun x hx y hy hxy px py =>
    h ⟨x,hx,y,hy,hxy,iff_of_true px py⟩
  have h2 := independence_bound hd hs (fun x => ¬ P x) fun x hx y hy hxy px py =>
    h ⟨x,hx,y,hy,hxy,iff_of_false px py⟩
  have h3 : #(S.filter fun x => ¬ P x) ≤ #(S.filter P) := by
    refine h2.trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, not_not.mp (mem_filter.mp hx).2⟩
  have hc := card_filter_add_card_filter_not (s := S) P
  rw [Nat.odd_iff] at ho
  omega

theorem odd_cut (hn : Even n)
    (hd : ∀ x, (G.neighborSet x).ncard = k)
    (hp : ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
      G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x)
    (T : Finset (Fin n)) (ht : Odd #T) :
    k ≤ ∑ x ∈ T, ∑ y ∈ Tᶜ, (if G.Adj x y then 1 else 0 : ℕ) := by
  classical
  have hreg : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k := by
    intro x
    rw [sum_boole, ← hd x]
    have he : (↑(univ.filter (G.Adj x)) : Set (Fin n)) = G.neighborSet x := by
      ext y
      simp
    rw [← he, Set.ncard_coe_finset]
    simp
  let short := fun d : ℕ => ∃ S : Finset (Fin n), Odd #S ∧
    (∑ a ∈ S, ∑ b ∈ Sᶜ, (if G.Adj a b then 1 else 0 : ℕ)) < k ∧
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ (∀ z ∈ Sᶜ, ¬ G.Adj x z) ∧
      (∀ z ∈ Sᶜ, ¬ G.Adj y z) ∧ e x < e y ∧ (e y).val - (e x).val = d
  by_contra! hc
  have start : ∃ d, short d := by
    have ht' : 0 < #T := by rw [Nat.odd_iff] at ht; omega
    obtain ⟨a, ha⟩ := card_pos.mp ht'
    obtain ⟨x, hx, _, cx⟩ := clean_neighbor hreg hc ha
    obtain ⟨y, hy, hxy, cy⟩ := clean_neighbor hreg hc hx
    rcases lt_or_gt_of_ne (e.injective.ne hxy.ne) with h|h
    · exact ⟨_,T,ht,hc,x,hx,y,hy,hxy,cx,cy,h,rfl⟩
    · exact ⟨_,T,ht,hc,y,hy,x,hx,hxy.symm,cy,cx,h,rfl⟩
  obtain ⟨S,ho,hs,x,hx,y,hy,hxy,cx,cy,ltxy,wd⟩ := Nat.find_spec start
  have hc' : (∑ a ∈ Sᶜ, ∑ b ∈ (Sᶜ)ᶜ, (if G.Adj a b then 1 else 0 : ℕ)) < k := by
    rw [compl_compl, sum_comm]
    apply lt_of_le_of_lt _ hs
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => by
      simp only [show G.Adj a b ↔ G.Adj b a from ⟨fun h => h.symm, fun h => h.symm⟩, le_refl]
  have ho' : Odd #(Sᶜ) := by
    have he := card_add_card_compl S
    rw [Fintype.card_fin] at he
    rw [Nat.even_iff] at hn
    rw [Nat.odd_iff] at ho ⊢
    omega
  have nxy : ∀ z ∈ Sᶜ, e z ≠ e x ∧ e z ≠ e y := by
    intro z hz
    constructor
    · intro h
      exact mem_compl.mp hz ((e.injective h).symm ▸ hx)
    · intro h
      exact mem_compl.mp hz ((e.injective h).symm ▸ hy)
  have down : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, G.Adj a b →
      e a < e y → e x < e b := by
    intro a ha b hb hab hay
    by_contra! h
    have h' := lt_of_le_of_ne h (nxy b hb).1
    have nay : a ≠ x := by rintro rfl; exact mem_compl.mp ha hx
    have nyb : y ≠ b := by rintro rfl; exact mem_compl.mp hb hy
    rcases hp a y b x hay h' nay nyb hab hxy.symm with t|t
    · exact cx a ha t.symm
    · exact cy b hb t
  have between : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, G.Adj a b →
      e x < e a ∧ e a < e y → e x < e b ∧ e b < e y := by
    intro a ha b hb hab h
    exact ⟨down a ha b hb hab h.2, nested hp hx hy cx cy hxy ha hb hab h.1⟩
  obtain ⟨u,hu,v,hv,huv,hside⟩ := same_side_edge hreg hc' ho' (fun z => e z < e x)
  have hxu : e x < e u := by
    by_contra! h
    have hu' := lt_of_le_of_ne h (nxy u hu).1
    exact (down u hu v hv huv (hu'.trans ltxy)).not_gt (hside.mp hu')
  have hxv : e x < e v :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hxu.not_gt (hside.mpr h))) (nxy v hv).1.symm
  have huy := nested hp hx hy cx cy hxy hv hu huv.symm hxv
  obtain ⟨a,ha,hua,ca⟩ := clean_neighbor hreg hc' hu
  obtain ⟨b,hb,hab,cb⟩ := clean_neighbor hreg hc' ha
  obtain ⟨hxa,hay⟩ := between u hu a ha hua ⟨hxu,huy⟩
  obtain ⟨hxb,hby⟩ := between a ha b hb hab ⟨hxa,hay⟩
  rcases lt_or_gt_of_ne (e.injective.ne hab.ne) with h|h
  · have hmin := Nat.find_min' start (m := (e b).val - (e a).val)
      ⟨Sᶜ,ho',hc',a,ha,b,hb,hab,ca,cb,h,rfl⟩
    omega
  · have hmin := Nat.find_min' start (m := (e a).val - (e b).val)
      ⟨Sᶜ,ho',hc',b,hb,a,ha,hab.symm,cb,ca,h,rfl⟩
    omega


lemma median (e : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (h : Odd #S) :
    ∃ d : ℕ, #S < 2 * #(S.filter fun x => (e x).val ≤ d) ∧
      #S < 2 * #(S.filter fun x => d ≤ (e x).val) := by
  rw [Nat.odd_iff] at h
  have h0 : ∃ d : ℕ, #S < 2 * #(S.filter fun x => (e x).val ≤ d) := by
    refine ⟨n, ?_⟩
    have : (S.filter fun x => (e x).val ≤ n) = S := by
      ext x
      simp
    rw [this]
    omega
  let d := Nat.find h0
  refine ⟨d, Nat.find_spec h0, ?_⟩
  have hprev : 2 * #(S.filter fun x => (e x).val < d) ≤ #S := by
    by_cases hz : d = 0
    · simp [hz]
    by_contra! h'
    have he : (S.filter fun x => (e x).val < d) =
        (S.filter fun x => (e x).val ≤ d - 1) := by
      ext x
      simp only [mem_filter]
      refine and_congr_right fun _ => ?_
      omega
    rw [he] at h'
    have hle : d ≤ d - 1 := Nat.find_min' h0 h'
    omega
  have he := card_filter_add_card_filter_not (s := S) (fun x => (e x).val < d)
  have eq : (S.filter fun x => ¬ (e x).val < d) =
      (S.filter fun x => d ≤ (e x).val) := by ext; simp
  rw [eq] at he
  omega

lemma inexpensive {S A : Finset (Fin n)}
    (ha : A ⊆ S) (hs : k < 2 * #A)
    (hc : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k) :
    ∃ x ∈ A, (∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ 1 := by
  by_contra! h
  have hmin : (∑ _x ∈ A, 2 : ℕ) ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ) :=
    (sum_le_sum fun x hx => h x hx).trans
      (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _))
  have hl := hmin.trans hc
  simp only [sum_const, smul_eq_mul, Nat.mul_comm _ 2] at hl
  omega

lemma exclusive {S T A : Finset (Fin n)}
    (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    (ha : A ⊆ S) (hsub : A ⊆ Tᶜ) (hsize : #S + 5 ≤ 2 * k) (hb : #S < 2 * #A)
    {x y : Fin n} (hx : (∑ z ∈ Sᶜ, (if G.Adj x z then 1 else 0 : ℕ)) ≤ 1)
    (hy : (∑ z ∈ Tᶜ, (if G.Adj y z then 1 else 0 : ℕ)) ≤ 1) :
    ∃ z ∈ A, G.Adj x z ∧ ¬G.Adj y z := by
  by_contra! h
  let f := fun a b => (if G.Adj a b then 1 else 0 : ℕ)
  have hA : ∑ z ∈ A, f x z ≤ 1 := by
    calc
      _ ≤ ∑ z ∈ A, f y z := by
        refine sum_le_sum fun z hz => ?_
        by_cases hxz : G.Adj x z
        · simp [f,hxz,h z hz hxz]
        · simp [f,hxz]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans hy
  have hB : ∑ z ∈ S \ A, f x z ≤ #(S \ A) := by
    rw [show (∑ z ∈ S \ A, f x z) = #((S \ A).filter (G.Adj x)) from
      by simp [f, sum_boole]]
    exact card_filter_le _ _
  rw [card_sdiff_of_subset ha] at hB
  have eq := sum_sdiff (f := f x) ha
  have et := sum_add_sum_compl S (f x)
  have ex : (∑ z, f x z) = k := hd x
  change (∑ z ∈ Sᶜ, f x z) ≤ 1 at hx
  omega

lemma separated
    (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    (hp : ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
      G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x)
    {S T A B : Finset (Fin n)} (hdj : Disjoint S T)
    (hs : k ≤ #S) (ht : k ≤ #T) (es : #S + 5 ≤ 2 * k) (et : #T + 5 ≤ 2 * k)
    (cs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k)
    (ct : (∑ x ∈ T, ∑ y ∈ Tᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k)
    (ha : A ⊆ S) (hb : B ⊆ T) (as' : #S < 2 * #A) (bt : #T < 2 * #B)
    (ord : ∀ x ∈ A, ∀ y ∈ B, (e x).val ≤ (e y).val) : False := by
  have hac : A ⊆ Tᶜ := fun x h => mem_compl.mpr (disjoint_left.mp hdj (ha h))
  have hbc : B ⊆ Sᶜ := fun x h => mem_compl.mpr (disjoint_left.mp hdj.symm (hb h))
  obtain ⟨x,hx,dx⟩ := inexpensive ha (hs.trans_lt as') cs
  obtain ⟨y,hy,dy⟩ := inexpensive hb (ht.trans_lt bt) ct
  obtain ⟨z,hz,hxz,hyz⟩ := exclusive hd ha hac es as' dx dy
  obtain ⟨t,hz',hyt,hxt⟩ := exclusive hd hb hbc et bt dy dx
  have ne : ∀ i ∈ A, ∀ j ∈ B, i ≠ j := by
    intro i hi j hj eq
    subst j
    exact mem_compl.mp (hac hi) (hb hj)
  have lt : ∀ i ∈ A, ∀ j ∈ B, e i < e j := fun i hi j hj =>
    lt_of_le_of_ne (Fin.le_def.mpr (ord i hi j hj)) (e.injective.ne (ne i hi j hj))
  exact (hp x y z t (lt x hx y hy) (lt z hz t hz') (ne x hx t hz') (ne z hz y hy).symm
    hxz hyt).elim hxt hyz

lemma size_lower (hd : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k)
    {S : Finset (Fin n)} (hs : 1 < #S)
    (cs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k) :
    k ≤ #S := by
  let f := fun a b => (if G.Adj a b then 1 else 0 : ℕ)
  have hmin : #S * k ≤ #S * (#S - 1) + k := by
    calc
      _ = ∑ x ∈ S, (∑ y ∈ S, f x y) + ∑ x ∈ S, ∑ y ∈ Sᶜ, f x y := by
        rw [← sum_add_distrib]
        simp_rw [sum_add_sum_compl]
        simp [f,hd]
      _ ≤ _ := by
        refine Nat.add_le_add ?_ cs
        rw [show #S * (#S - 1) = #S • (#S - 1) by simp]
        refine sum_le_card_nsmul S _ _ fun x hx => ?_
        rw [show (∑ y ∈ S, f x y) = #(S.filter (G.Adj x)) by simp [f, sum_boole]]
        rw [← card_erase_of_mem hx]
        exact card_le_card fun y hy => mem_erase.mpr
          ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  have he : #S - 1 + 1 = #S := by omega
  nlinarith

theorem no_disjoint_short_tight
    (hd : ∀ x, (G.neighborSet x).ncard = k)
    (hp : ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
      G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x)
    (S T : Finset (Fin n)) (hs : Odd #S) (ht : Odd #T) (ls : 1 < #S) (lt : 1 < #T)
    (es : #S + 5 ≤ 2 * k) (et : #T + 5 ≤ 2 * k)
    (cs : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k)
    (ct : (∑ x ∈ T, ∑ y ∈ Tᶜ, (if G.Adj x y then 1 else 0 : ℕ)) ≤ k) :
    ¬ Disjoint S T := by
  have hr : ∀ x, ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = k := by
    intro x
    rw [sum_boole, ← hd x]
    have he : (↑(univ.filter (G.Adj x)) : Set (Fin n)) = G.neighborSet x := by
      ext y
      simp
    rw [← he, Set.ncard_coe_finset]
    simp
  intro hdj
  obtain ⟨a,pa,sa⟩ := median e hs
  obtain ⟨b,pb,sb⟩ := median e ht
  have ns := size_lower hr ls cs
  have nt := size_lower hr lt ct
  rcases le_total a b with h|h
  · exact separated hr hp hdj ns nt es et cs ct (filter_subset _ _) (filter_subset _ _)
      pa sb fun i hi j hj => (mem_filter.mp hi).2.trans (h.trans (mem_filter.mp hj).2)
  · exact separated hr hp hdj.symm nt ns et es ct cs (filter_subset _ _) (filter_subset _ _)
      pb sa fun i hi j hj => (mem_filter.mp hi).2.trans (h.trans (mem_filter.mp hj).2)

end OrderedCuts

/-- The regular case of the Overfull Conjecture, restricted to the range
of interest. The order condition on the edges is no longer needed. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 2 * k < n → n < 3 * k →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj],
      IsRealization W (fun _ => k) →
      (∀ S : Finset (Fin n), Odd #S →
        k ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (if W.Adj x y then 1 else 0 : ℕ)) →
      HasDisjointOneFactors W k

/-- An obstruction statement for the intermediate range, motivated by
Chen, Folz and Shan, arXiv:2611.32763, Theorem 6.1. The order condition is
retained here since this is a finite statement with no lower size threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 3 * k ≤ n → 2 * n ≤ 11 * k →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj] (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      (∀ S : Finset (Fin n), Odd #S →
        k ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (if W.Adj x y then 1 else 0 : ℕ)) →
      ¬ HasDisjointOneFactors W k →
      ∃ S T : Finset (Fin n), Odd #S ∧ Odd #T ∧ 1 < #S ∧ 1 < #T ∧
        #S + 5 ≤ 2 * k ∧ #T + 5 ≤ 2 * k ∧
        (∑ x ∈ S, ∑ y ∈ Sᶜ, (if W.Adj x y then 1 else 0 : ℕ)) ≤ k ∧
        (∑ x ∈ T, ∑ y ∈ Tᶜ, (if W.Adj x y then 1 else 0 : ℕ)) ≤ k ∧ Disjoint S T

/-- The large-order residual case with both cut properties available. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 11 * k < 2 * n →
    ∀ (W : SimpleGraph (Fin n)) [DecidableRel W.Adj] (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      (∀ S : Finset (Fin n), Odd #S →
        k ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (if W.Adj x y then 1 else 0 : ℕ)) →
      (∀ S T : Finset (Fin n), Odd #S → Odd #T → 1 < #S → 1 < #T →
        #S + 5 ≤ 2 * k → #T + 5 ≤ 2 * k →
        (∑ x ∈ S, ∑ y ∈ Sᶜ, (if W.Adj x y then 1 else 0 : ℕ)) ≤ k →
        (∑ x ∈ T, ∑ y ∈ Tᶜ, (if W.Adj x y then 1 else 0 : ℕ)) ≤ k →
        ¬ Disjoint S T) →
      HasDisjointOneFactors W k

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2204_04299_R2.H1 := by
  classical
  intro h₁ h₂ h₃ n hn k hk hnk W e hd hnb hp
  have ho := OrderedCuts.odd_cut (G := W) (k := k) hn hd hp
  by_cases h : n < 3 * k
  · exact h₁ n hn k hk hnk h W hd ho
  have ht := OrderedCuts.no_disjoint_short_tight (G := W) (k := k) hd hp
  by_cases h' : 2 * n ≤ 11 * k
  · by_contra hf
    obtain ⟨S, T, hs, ht', ls, lt, es, et, cs, ct, hdj⟩ :=
      h₂ n hn k hk (by omega) h' W e hd hnb hp ho hf
    exact ht S T hs ht' ls lt es et cs ct hdj
  exact h₃ n hn k hk (by omega) W e hd hnb hp ho ht

end OMA.R_arxiv_2204_04299_R2_H1_R2
