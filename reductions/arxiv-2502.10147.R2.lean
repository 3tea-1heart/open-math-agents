import OMAStatements.S_arxiv_2502_10147
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A movable vertex and a maximal colour class

Credit: @MattGaiser. The minimum-class argument combines the swap clique
from u2 (desk note 3195369) with the minimum attainable class idea of v2.
The incidence charge below works for unequal colour classes. See De Meyer,
Legrand-Duchesne, León, Planken and Tamitegama, arXiv:2502.10147, §4 for
the frozen case. The coarse/refinement strategy is inspired by @erubboli
(R1.H3.R1). The two-colour lifting principle also occurs there.

Under the general bound even an orbit with *no available singleton move*
forces connectivity. The remaining tasks concern the extra triangle-free
range, moving between maximal independent sets, and recolouring off one
such set. No hypothesis asks for connectivity of all k-colourings.
-/

namespace OMA.R_arxiv_2502_10147_R2
open OMA.S_arxiv_2502_10147 Relation Finset
open scoped Classical

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

/-- Two proper colourings differing only by interchanging a fixed pair
on some vertices are connected. Follow the target on one component. -/
lemma pair_path (a b : Fin k) (c d : G.Coloring (Fin k))
    (h : ∀ v, c v = d v ∨ (c v = a ∧ d v = b) ∨ (c v = b ∧ d v = a)) :
    ReflTransGen (IsKempeChange G) c d := by
  let size (p : G.Coloring (Fin k)) := (univ.filter fun v => p v ≠ d v).card
  suffices ∀ m, ∀ p : G.Coloring (Fin k), size p ≤ m →
      (∀ v, p v = d v ∨ (p v = a ∧ d v = b) ∨ (p v = b ∧ d v = a)) →
      ReflTransGen (IsKempeChange G) p d from this _ c le_rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hm hp
    by_cases e : ∀ v, p v = d v
    · have : p = d := by ext v : 1; exact e v
      rw [this]
    push Not at e
    obtain ⟨x,hx⟩ := e
    have ab : a ≠ b := by have := hp x; grind
    let U := {v | p v = a ∨ p v = b}
    have ux : x ∈ U := by change p x = a ∨ p x = b; have := hp x; grind
    let S (v : Fin n) := ∃ hv : v ∈ U, (G.induce U).Reachable ⟨x,ux⟩ ⟨v,hv⟩
    have sx : S x := ⟨ux,.refl _⟩
    have bad (v) (sv : S v) : p v ≠ d v := by
      obtain ⟨hv,⟨w⟩⟩ := sv
      suffices ∀ i j : U, (G.induce U).Walk i j → p i ≠ d i → p j ≠ d j from
        this _ _ w hx
      intro i j t
      induction t with
      | nil => exact id
      | @cons i z j edge _ next =>
        intro hi
        apply next
        have hz : p z = a ∨ p z = b := z.property
        have ep := p.valid (show G.Adj i z from edge)
        have ed := d.valid (show G.Adj i z from edge)
        have := hp i
        grind
    have cross (u v) (e : G.Adj u v) (su : S u) (sv : ¬ S v) : d u ≠ p v := by
      intro eq
      have hv : v ∈ U := by
        change p v = a ∨ p v = b
        have := (hp u).resolve_left (bad u su)
        grind
      obtain ⟨hu,r⟩ := su
      exact sv ⟨hv,r.trans (SimpleGraph.Adj.reachable (show (G.induce U).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e))⟩
    let f v := if S v then d v else p v
    have valid : ∀ {u v}, G.Adj u v → f u ≠ f v := by
      intro u v e
      unfold f
      split <;> split
      · exact d.valid e
      · exact cross u v e ‹_› ‹_›
      · exact (cross v u e.symm ‹_› ‹_›).symm
      · exact p.valid e
    let q := SimpleGraph.Coloring.mk (G := G) f valid
    have step : IsKempeChange G p q := by
      refine ⟨a,b,ab,⟨x,ux⟩,fun v => ?_⟩
      change (S v → f v = _) ∧ (¬S v → f v = _)
      refine ⟨fun sv => ?_, fun sv => if_neg sv⟩
      rw [show f v = d v from if_pos sv]
      rcases (hp v).resolve_left (bad v sv) with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [e₁,e₂,Equiv.swap_apply_left]
      · rw [e₁,e₂,Equiv.swap_apply_right]
    have less : size q < size p := by
      apply card_lt_card
      refine ⟨fun v hv => ?_,fun rev => ?_⟩
      · have neq : f v ≠ d v := (mem_filter.mp hv).2
        exact mem_filter.mpr ⟨mem_univ _, by unfold f at neq; split at neq <;> grind⟩
      · have neq : f x ≠ d x := (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,hx⟩))).2
        exact neq (if_pos sx)
    apply ReflTransGen.head step (ih _ (less.trans_le hm) q le_rfl ?_)
    intro v
    change f v = d v ∨ _
    by_cases sv : S v
    · exact Or.inl (if_pos sv)
    have qv : q v = p v := if_neg sv
    rw [show f v = p v from if_neg sv,qv]
    exact hp v

lemma back {c d : G.Coloring (Fin k)} (h : ReflTransGen (IsKempeChange G) c d) :
    ReflTransGen (IsKempeChange G) d c := by
  induction h with
  | refl => exact .refl
  | @tail p q _ st ih =>
    obtain ⟨a,b,_,r,t⟩ := st
    refine (pair_path a b q p ?_).trans ih
    intro v
    by_cases hv : q v = p v
    · exact Or.inl hv
    have eq := (t v).1 (of_not_not (mt (t v).2 hv))
    rw [eq]
    by_cases ha : p v = a
    · simp [ha]
    by_cases hb : p v = b
    · simp [hb]
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Exchange two sets of vertices with no further edges of this colour pair. -/
lemma exchange (c : G.Coloring (Fin k)) (a b : Fin k) (ab : a ≠ b)
    (P Y : Finset (Fin n)) (pa : ∀ x ∈ P, c x = a) (yb : ∀ y ∈ Y, c y = b)
    (cl : ∀ x y, G.Adj x y → c x = a → c y = b → (x ∈ P ↔ y ∈ Y)) :
    ∃ d : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c d ∧
      (∀ v, d v = a ↔ (c v = a ∧ v ∉ P) ∨ v ∈ Y) ∧
      (∀ v ∈ P, d v = b) ∧ (∀ v, v ∉ P → v ∉ Y → d v = c v) := by
  let f v := if v ∈ P then b else if v ∈ Y then a else c v
  have valid : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v e
    have e' := e.symm
    have := c.valid e
    have h₁ := cl u v e
    have h₂ := cl v u e'
    have pu := pa u
    have pv := pa v
    have yu := yb u
    have yv := yb v
    unfold f
    split_ifs <;> grind
  let d := SimpleGraph.Coloring.mk (G := G) f valid
  refine ⟨d,pair_path a b c d ?_,?_,fun v hv => if_pos hv,fun v hp hy => ?_⟩
  · intro v
    have := pa v
    have := yb v
    change c v = f v ∨ (c v = a ∧ f v = b) ∨ (c v = b ∧ f v = a)
    unfold f
    split_ifs <;> grind
  · intro v
    have := pa v
    have := yb v
    change f v = a ↔ _
    unfold f
    split_ifs <;> grind
  · change f v = c v
    simp [f,hp,hy]

lemma swap_edge (c : G.Coloring (Fin k)) {x y : Fin n} (e : G.Adj x y)
    (h : ∀ z, G.Adj x z → c z = c y → z = y)
    (g : ∀ z, G.Adj y z → c z = c x → z = x) :
    ∃ d : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c d ∧
      d x = c y ∧ d y = c x ∧ ∀ z, z ≠ x → z ≠ y → d z = c z := by
  obtain ⟨d,r,da,db,fix⟩ := exchange c (c x) (c y) (c.valid e) {x} {y}
    (by simp) (by simp) (by
      intro u v uv hu hv
      simp only [mem_singleton]
      constructor
      · rintro rfl; exact h v uv hv
      · rintro rfl; exact g u uv.symm hu)
  exact ⟨d,r,db _ (mem_singleton_self _),(da y).mpr (.inr (mem_singleton_self _)),
    fun z hx hy => fix z (by simpa) (by simpa)⟩

/-- Every private neighbour sees all the other swap neighbours. -/
lemma sees_swap (c : G.Coloring (Fin k))
    (rigid : ∀ d, ReflTransGen (IsKempeChange G) c d →
      ∀ v b, d v ≠ b → ∃ w, G.Adj v w ∧ d w = b)
    {x y z : Fin n} (e : G.Adj x y)
    (h : ∀ t, G.Adj x t → c t = c y → t = y)
    (g : ∀ t, G.Adj y t → c t = c x → t = x)
    (ez : G.Adj x z) (p : ∀ t, G.Adj z t → c t = c x → t = x)
    (ne : y ≠ z) : G.Adj y z := by
  obtain ⟨d,r,dx,_,fix⟩ := swap_edge c e h g
  obtain ⟨w,ew,hw⟩ := rigid d r z (c x) (by rw [fix z ez.ne.symm ne.symm]; exact c.valid ez.symm)
  by_cases wy : w = y
  · exact wy ▸ ew.symm
  have wx : w ≠ x := fun f => c.valid e (hw.symm.trans (f ▸ dx : d w = c y))
  rw [fix w wx wy] at hw
  exact (wx (p w ew hw)).elim

/-- At the degree boundary rigidity suffices by itself. -/
lemma boundary [DecidableRel G.Adj] (low : G.maxDegree < k)
    (c : G.Coloring (Fin k))
    (rigid : ∀ d, ReflTransGen (IsKempeChange G) c d →
      ∀ v b, d v ≠ b → ∃ w, G.Adj v w ∧ d w = b)
    (t : G.Coloring (Fin k)) : ReflTransGen (IsKempeChange G) c t := by
  let m (p : G.Coloring (Fin k)) := (univ.filter fun v => p v ≠ t v).card
  obtain ⟨l,hl⟩ : ∃ l, ∃ p, ReflTransGen (IsKempeChange G) c p ∧ m p = l :=
    ⟨_,c,.refl,rfl⟩
  have ex : ∃ l, ∃ p, ReflTransGen (IsKempeChange G) c p ∧ m p = l := ⟨l,hl⟩
  obtain ⟨p,r,mp⟩ := Nat.find_spec ex
  by_cases eq : ∀ v, p v = t v
  · have : p = t := by ext v : 1; exact eq v
    exact this ▸ r
  push Not at eq
  obtain ⟨x,hx⟩ := eq
  obtain ⟨y,e,ey⟩ := rigid p r x (t x) hx
  have unique (v u : Fin n) (vu : G.Adj v u) (z : Fin n) (vz : G.Adj v z)
      (hz : p z = p u) : z = u := by
    have sub : univ.erase (p v) ⊆ (G.neighborFinset v).image p := by
      intro b hb
      obtain ⟨w,vw,hw⟩ := rigid p r v b (mem_erase.mp hb).1.symm
      exact mem_image.mpr ⟨w,(G.mem_neighborFinset _ _).mpr vw,hw⟩
    have lb := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at lb
    have ub := (G.degree_le_maxDegree v).trans_lt low
    rw [← G.card_neighborFinset_eq_degree] at ub
    have inj := card_image_iff.mp (le_antisymm (card_image_le) (by omega) :
        ((G.neighborFinset v).image p).card = (G.neighborFinset v).card)
    exact inj ((G.mem_neighborFinset _ _).mpr vz) ((G.mem_neighborFinset _ _).mpr vu) hz
  obtain ⟨d,s,dx,_,fix⟩ := swap_edge p e (unique x y e) (unique y x e.symm)
  have lt : m d < m p := by
    apply card_lt_card
    refine ⟨fun v hv => ?_,fun rev => ?_⟩
    · have dv := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases vy : v = y
      · subst v; rw [ey]; exact t.valid e
      by_cases vx : v = x
      · subst v; exact hx
      rwa [fix v vx vy] at dv
    · exact (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,hx⟩))).2 (dx.trans ey)
  exact False.elim ((Nat.find_min ex (lt.trans_eq mp)) ⟨d,r.trans s,rfl⟩)

/-- Double counting for the part incident with shared neighbours. -/
lemma charge (P Y : Finset (Fin n)) (D : Fin n → Finset (Fin n))
    (shared : Fin n → Prop) [DecidablePred shared] (size : P.card ≤ Y.card)
    (cover : ∀ x ∈ P, D x ⊆ Y)
    (deg : ∀ y ∈ Y, (if shared y then 2 else 1) ≤ (P.filter fun x => y ∈ D x).card) :
    ∑ x ∈ P, ((D x).filter shared).card + 2 * P.card ≤
      2 * ∑ x ∈ P, (D x).card := by
  let r y := (P.filter fun x => y ∈ D x).card
  have double (T : Finset (Fin n)) :
      ∑ y ∈ T, r y = ∑ x ∈ P, (T.filter fun y => y ∈ D x).card := by
    simp only [r,card_filter]
    rw [sum_comm]
  have all : ∑ y ∈ Y, r y = ∑ x ∈ P, (D x).card := by
    rw [double]
    refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun hy => cover x hx hy))
  have part : ∑ y ∈ Y with shared y, r y = ∑ x ∈ P, ((D x).filter shared).card := by
    rw [double]
    refine sum_congr rfl fun x hx => congrArg Finset.card ?_
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨cover x hx h.1,h.2⟩,h.1⟩⟩
  rw [← part,← all]
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 size) _)
  rw [sum_filter,Nat.mul_comm 2 Y.card,← smul_eq_mul,← sum_const,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y hy
  have h : (if shared y then 2 else 1) ≤ r y := deg y hy
  split_ifs at * <;> omega

/-- A minimum attainable class need not stay balanced with other classes.
We only exchange the part containing a shared neighbour. -/
lemma column (c : G.Coloring (Fin k)) (a b : Fin k) (ab : a ≠ b)
    (A : Finset (Fin n)) (hA : ∀ x, x ∈ A ↔ c x = a)
    (minimal : ∀ d, ReflTransGen (IsKempeChange G) c d →
      A.card ≤ (univ.filter fun x => d x = a).card)
    (D : Fin n → Fin k → Finset (Fin n))
    (mem : ∀ x i y, y ∈ D x i ↔ G.Adj x y ∧ c y = i) :
    let Q := fun x => (D x b).filter fun y => 1 < (D y a).card
    ∑ x ∈ A, (if (Q x).card = 0 then 2 * (D x b).card else (Q x).card + 2)
      ≤ 2 * ∑ x ∈ A, (D x b).card := by
  intro Q
  let P := A.filter fun x => (Q x).card ≠ 0
  let Y := univ.filter fun y => ∃ x ∈ P, y ∈ D x b
  have pa (x) (hx : x ∈ P) : c x = a := (hA x).mp (mem_filter.mp hx).1
  have yb (y) (hy : y ∈ Y) : c y = b := by
    obtain ⟨x,_,h⟩ := (mem_filter.mp hy).2
    exact ((mem x b y).mp h).2
  have cover (x) (hx : x ∈ P) : D x b ⊆ Y :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,x,hx,hy⟩
  have closed (y) (hy : y ∈ Y) (x) (hx : x ∈ D y a) : x ∈ P := by
    obtain ⟨z,hz,zy⟩ := (mem_filter.mp hy).2
    by_cases eq : x = z
    · exact eq.symm ▸ hz
    obtain ⟨yx,xa⟩ := (mem y a x).mp hx
    obtain ⟨e,hb⟩ := (mem z b y).mp zy
    have big := one_lt_card.mpr ⟨x,hx,z,(mem y a z).mpr ⟨e.symm,pa z hz⟩,eq⟩
    exact mem_filter.mpr ⟨(hA x).mpr xa, Nat.ne_of_gt (card_pos.mpr
      ⟨y,mem_filter.mpr ⟨(mem x b y).mpr ⟨yx.symm,hb⟩,big⟩⟩)⟩
  obtain ⟨d,reach,da,_⟩ := exchange c a b ab P Y pa yb (fun x y e xa yb' =>
    ⟨fun hx => cover x hx ((mem x b y).mpr ⟨e,yb'⟩),
     fun hy => closed y hy x ((mem y a x).mpr ⟨e.symm,xa⟩)⟩)
  have size : P.card ≤ Y.card := by
    have sub : P ⊆ A := filter_subset _ _
    have eq : (univ.filter fun x => d x = a) = (A \ P) ∪ Y := by
      ext x
      simp [da,hA]
    have bound := minimal d reach
    rw [eq] at bound
    have h := bound.trans (card_union_le _ _)
    rw [card_sdiff_of_subset sub] at h
    have := card_le_card sub
    omega
  have deg (y) (hy : y ∈ Y) :
      (if 1 < (D y a).card then 2 else 1) ≤ (P.filter fun x => y ∈ D x b).card := by
    have sub : D y a ⊆ P.filter fun x => y ∈ D x b := by
      intro x hx
      exact mem_filter.mpr ⟨closed y hy x hx,(mem x b y).mpr
        ⟨((mem y a x).mp hx).1.symm,yb y hy⟩⟩
    have pos : 0 < (D y a).card := by
      obtain ⟨x,hx,xy⟩ := (mem_filter.mp hy).2
      exact card_pos.mpr ⟨x,(mem y a x).mpr ⟨((mem x b y).mp xy).1.symm,pa x hx⟩⟩
    exact le_trans (by split <;> omega) (card_le_card sub)
  have h := charge P Y (fun x => D x b) (fun y => 1 < (D y a).card) size cover deg
  rw [← sum_filter_add_sum_filter_not A (fun x => (Q x).card ≠ 0),
      ← sum_filter_add_sum_filter_not A (fun x => (Q x).card ≠ 0) (fun x => (D x b).card),
      Nat.mul_add]
  apply Nat.add_le_add
  · calc
      _ = ∑ x ∈ P, ((Q x).card + 2) :=
        sum_congr rfl fun x hx => if_neg (mem_filter.mp hx).2
      _ ≤ _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm P.card]; exact h
  · rw [mul_sum]
    exact sum_le_sum fun x hx => le_of_eq (if_pos (of_not_not (mem_filter.mp hx).2))

/-- Charge at a vertex. Each swap saves one unit, but the swaps form a
clique, and any further private neighbour enlarges that clique. -/
lemma row [DecidableRel G.Adj] (c : G.Coloring (Fin k))
    (rigid : ∀ d, ReflTransGen (IsKempeChange G) c d →
      ∀ v b, d v ≠ b → ∃ w, G.Adj v w ∧ d w = b)
    (bound : G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k)
    (high : k ≤ G.maxDegree) (x : Fin n) (a : Fin k) (xa : c x = a)
    (D : Fin n → Fin k → Finset (Fin n))
    (mem : ∀ u i y, y ∈ D u i ↔ G.Adj u y ∧ c y = i)
    (total : ∑ b ∈ univ.erase a, (D x b).card = G.degree x) :
    let Q := fun b => (D x b).filter fun y => 1 < (D y a).card
    2 * G.degree x < ∑ b ∈ univ.erase a,
      (if (Q b).card = 0 then 2 * (D x b).card else (Q b).card + 2) := by
  intro Q
  let B := univ.erase a
  let W := (G.neighborFinset x).filter fun y => (D x (c y)).card ≤ 1 ∧ (D y a).card ≤ 1
  have char (y) : y ∈ W ↔ G.Adj x y ∧ (D x (c y)).card ≤ 1 ∧ (D y a).card ≤ 1 := by
    simp [W]
  have see (y) (hy : y ∈ W) (z) (ez : G.Adj x z) (priv : (D z a).card ≤ 1)
      (ne : y ≠ z) : G.Adj y z := by
    obtain ⟨e,s,t⟩ := (char y).mp hy
    apply sees_swap c rigid e _ _ ez _ ne
    · intro u eu cu
      exact card_le_one.mp s u ((mem _ _ _).mpr ⟨eu,cu⟩) y ((mem _ _ _).mpr ⟨e,rfl⟩)
    · intro u eu cu
      exact card_le_one.mp t u ((mem _ _ _).mpr ⟨eu,cu.trans xa⟩) x ((mem _ _ _).mpr ⟨e.symm,xa⟩)
    · intro u eu cu
      exact card_le_one.mp priv u ((mem _ _ _).mpr ⟨eu,cu.trans xa⟩) x ((mem _ _ _).mpr ⟨ez.symm,xa⟩)
  have clique : G.IsClique (↑(insert x W : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert,SimpleGraph.isClique_insert]
    exact ⟨fun y hy z hz ne => see y hy z ((char z).mp hz).1 ((char z).mp hz).2.2 ne,
      fun y hy _ => ((char y).mp hy).1⟩
  have nx : x ∉ W := fun h => ((char x).mp h).1.ne rfl
  have cap := clique.card_le_cliqueNum
  rw [card_insert_of_notMem nx] at cap
  let S := W.image c
  let w (b) := if (Q b).card = 0 then 2 * (D x b).card else (Q b).card + 2
  let f (b) := w b + if b ∈ S then 1 else 0
  have pos (b) (hb : b ∈ B) : 0 < (D x b).card := by
    obtain ⟨z,e,hz⟩ := rigid c .refl x b (by rw [xa]; exact (mem_erase.mp hb).1.symm)
    exact card_pos.mpr ⟨z,(mem _ _ _).mpr ⟨e,hz⟩⟩
  have floor (b) (hb : b ∈ B) : 3 ≤ f b := by
    have pp := pos b hb
    by_cases q : (Q b).card = 0
    · by_cases d : (D x b).card = 1
      · obtain ⟨y,hy⟩ := card_pos.mp pp
        obtain ⟨e,cy⟩ := (mem _ _ _).mp hy
        have priv : (D y a).card ≤ 1 := by
          by_contra! lt
          exact (Nat.ne_of_gt (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,lt⟩⟩ : 0 < (Q b).card)) q
        have ys : b ∈ S := mem_image.mpr
          ⟨y,(char y).mpr ⟨e,by rw [cy,d],priv⟩,cy⟩
        simp [f,w,q,d,ys]
      · unfold f w
        rw [if_pos q]
        omega
    · unfold f w
      rw [if_neg q]
      omega
  by_contra! no
  change ∑ b ∈ B, w b ≤ 2 * G.degree x at no
  have su : ∑ b ∈ B, f b = (∑ b ∈ B, w b) + (B.filter fun b => b ∈ S).card := by
    simp only [f,sum_add_distrib,card_filter]
  have few : (B.filter fun b => b ∈ S).card ≤ W.card :=
    (card_le_card (show (B.filter fun b => b ∈ S) ⊆ S from
      fun _ h => (mem_filter.mp h).2)).trans card_image_le
  have lo := sum_le_sum floor
  have count : B.card = k - 1 := by simp [B]
  have kp : 0 < k := a.pos
  have e : (∑ _b ∈ B, (3 : ℕ)) = (k - 1) * 3 := by simp [count]
  have dx := G.degree_le_maxDegree x
  have tight : W.card + 1 = G.cliqueNum := by omega
  have exactf := (sum_eq_sum_iff_of_le floor).mp (by omega)
  have private_mem (z) (ez : G.Adj x z) (priv : (D z a).card ≤ 1) : z ∈ W := by
    by_contra hz
    have cl : G.IsClique (↑(insert z (insert x W) : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert]
      apply clique.insert
      intro y hy ne
      rcases mem_insert.mp hy with rfl | hy
      · exact ez.symm
      · exact (see y hy z ez priv ne.symm).symm
    have lt := cl.card_le_cliqueNum
    rw [card_insert_of_notMem (by simp [ez.ne.symm,hz] : z ∉ insert x W),
        card_insert_of_notMem nx] at lt
    omega
  have one (b) (hb : b ∈ B) : (D x b).card = 1 := by
    have pp := pos b hb
    by_contra neq
    have all : Q b = D x b := by
      apply filter_eq_self.mpr
      intro y hy
      obtain ⟨ez,cy⟩ := (mem _ _ _).mp hy
      by_contra! small
      have ub := ((char y).mp (private_mem y ez small)).2.1
      rw [cy] at ub
      omega
    have ef := exactf b hb
    unfold f w at ef
    rw [all,if_neg (Nat.ne_of_gt pp)] at ef
    omega
  have sum := sum_eq_card_nsmul one
  change ∑ b ∈ B, (D x b).card = G.degree x at total
  rw [count,smul_eq_mul,Nat.mul_one] at sum
  omega

/-- In the general range a Kempe orbit with no available singleton move
already contains every proper colouring. The high-degree case is impossible. -/
theorem rigid_orbit [DecidableRel G.Adj]
    (bound : G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k)
    (c : G.Coloring (Fin k))
    (rigid : ∀ d, ReflTransGen (IsKempeChange G) c d →
      ∀ v b, d v ≠ b → ∃ w, G.Adj v w ∧ d w = b)
    (t : G.Coloring (Fin k)) : ReflTransGen (IsKempeChange G) c t := by
  rcases lt_or_ge G.maxDegree k with low | high
  · exact boundary low c rigid t
  by_cases hne : Nonempty (Fin n)
  swap
  · have eq : c = t := by ext x : 1; exact (hne ⟨x⟩).elim
    rw [eq]
  obtain ⟨v⟩ := hne
  let a := c v
  let size (p : G.Coloring (Fin k)) := (univ.filter fun x => p x = a).card
  have ex : ∃ l, ∃ p, ReflTransGen (IsKempeChange G) c p ∧ size p = l := ⟨_,c,.refl,rfl⟩
  obtain ⟨p,r,ep⟩ := Nat.find_spec ex
  let A := univ.filter fun x => p x = a
  have ha (x) : x ∈ A ↔ p x = a := by simp [A]
  have ne : A.Nonempty := by
    by_cases h : p v = a
    · exact ⟨v,(ha v).mpr h⟩
    obtain ⟨w,_,hw⟩ := rigid p r v a h
    exact ⟨w,(ha w).mpr hw⟩
  have minimal (d) (s : ReflTransGen (IsKempeChange G) p d) : A.card ≤ size d := by
    change size p ≤ _
    rw [ep]
    exact Nat.find_min' ex ⟨d,r.trans s,rfl⟩
  let D (x : Fin n) (i : Fin k) := (G.neighborFinset x).filter fun y => p y = i
  have mem (x i y) : y ∈ D x i ↔ G.Adj x y ∧ p y = i := by simp [D]
  let B := univ.erase a
  have total (x) (hx : x ∈ A) : ∑ b ∈ B, (D x b).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    symm
    apply card_eq_sum_card_fiberwise (f := p)
    intro y hy
    exact mem_erase.mpr ⟨by rw [← (ha x).mp hx]; exact (p.valid
      ((G.mem_neighborFinset x y).mp hy)).symm,mem_univ _⟩
  let Q x b := (D x b).filter fun y => 1 < (D y a).card
  let w x b := if (Q x b).card = 0 then 2 * (D x b).card else (Q x b).card + 2
  have lt : ∑ x ∈ A, 2 * (∑ b ∈ B, (D x b).card) < ∑ x ∈ A, ∑ b ∈ B, w x b := by
    apply sum_lt_sum_of_nonempty ne
    intro x hx
    rw [total x hx]
    exact row p (fun d s => rigid d (r.trans s)) bound high x a ((ha x).mp hx) D mem (total x hx)
  have le : ∑ b ∈ B, ∑ x ∈ A, w x b ≤ ∑ b ∈ B, 2 * ∑ x ∈ A, (D x b).card := by
    apply sum_le_sum
    exact fun b hb => column p a b (mem_erase.mp hb).1.symm A ha minimal D mem
  rw [← mul_sum, sum_comm (s := A) (t := B) (f := fun x b => (D x b).card),
    sum_comm (s := A) (t := B) (f := w)] at lt
  rw [← mul_sum] at le
  exact (not_lt_of_ge le lt).elim

/-- Grow the current colour of a movable vertex. Its spare colour
remains available as the class grows to a maximal independent set. -/
lemma grow (c : G.Coloring (Fin k)) (v : Fin n) (b : Fin k) (neq : c v ≠ b)
    (free : ∀ u, G.Adj v u → c u ≠ b) :
    ∃ d : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c d ∧
      (∀ x, d x ≠ c v → ∃ y, G.Adj x y ∧ d y = c v) ∧
      d v = c v ∧ (∀ u, G.Adj v u → d u ≠ b) := by
  let a := c v
  let out (d : G.Coloring (Fin k)) := univ.filter fun x => d x ≠ a
  let ok (d : G.Coloring (Fin k)) := ReflTransGen (IsKempeChange G) c d ∧
    d v = a ∧ (∀ u, G.Adj v u → d u ≠ b)
  have ex : ∃ l, ∃ d, ok d ∧ (out d).card = l := ⟨_,c,⟨.refl,rfl,free⟩,rfl⟩
  obtain ⟨d,⟨r,dv,fr⟩,m⟩ := Nat.find_spec ex
  refine ⟨d,r,?_,dv,fr⟩
  intro x hx
  by_contra! no
  obtain ⟨p,s,_,px,fix⟩ := exchange d (d x) a hx {x} ∅ (by simp) (by simp) (by
    intro u w e _ hw
    simp only [mem_singleton,notMem_empty,iff_false]
    rintro rfl
    exact no w e hw)
  have other (u) (h : u ≠ x) : p u = d u := fix u (by simpa) (notMem_empty _)
  have op : ok p := by
    refine ⟨r.trans s,(other v (by grind)).trans dv,fun u hu => ?_⟩
    by_cases h : u = x
    · subst u; rw [px _ (mem_singleton_self _)]; exact neq
    rw [other u h]
    exact fr u hu
  have lt : (out p).card < (out d).card := by
    apply card_lt_card
    refine ⟨fun u hu => ?_,fun rev => ?_⟩
    · have ne := (mem_filter.mp hu).2
      have ux : u ≠ x := by rintro rfl; exact ne (px _ (mem_singleton_self _))
      rw [other u ux] at ne
      exact mem_filter.mpr ⟨mem_univ _,ne⟩
    exact (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,hx⟩))).2 (px _ (mem_singleton_self _))
  exact Nat.find_min ex (lt.trans_eq m) ⟨p,op,rfl⟩

/-- On a bipartite palette one may orient any two labels by the sides. -/
lemma orient (c : G.Coloring (Fin k)) (i j : Fin k) (ij : i ≠ j)
    (side : Fin n → Bool)
    (ok : ∀ x y, G.Adj x y → (c x = i ∨ c x = j) → (c y = i ∨ c y = j) →
      side x ≠ side y) :
    ∃ d : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c d ∧
      ∀ x, d x = if c x = i ∨ c x = j then (if side x then i else j) else c x := by
  let f (x : Fin n) := if c x = i ∨ c x = j then (if side x then i else j) else c x
  have good : ∀ {x y}, G.Adj x y → f x ≠ f y := by
    intro x y e
    have := c.valid e
    have := ok x y e
    unfold f
    split_ifs <;> grind
  let d := SimpleGraph.Coloring.mk (G := G) f good
  refine ⟨d,pair_path i j c d ?_,fun _ => rfl⟩
  intro v
  change c v = f v ∨ (c v = i ∧ f v = j) ∨ (c v = j ∧ f v = i)
  unfold f
  split_ifs <;> grind

lemma orient_three (c : G.Coloring (Fin k)) (i j l : Fin k)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (side : Fin n → Bool)
    (ok : ∀ x y, G.Adj x y → (c x = i ∨ c x = j ∨ c x = l) →
      (c y = i ∨ c y = j ∨ c y = l) → side x ≠ side y) :
    ∃ d : G.Coloring (Fin k), ReflTransGen (IsKempeChange G) c d ∧
      ∀ x, ((c x = i ∨ c x = j ∨ c x = l) →
        (if side x then d x = i else d x = j ∨ d x = l)) ∧
        (¬ (c x = i ∨ c x = j ∨ c x = l) → d x = c x) := by
  obtain ⟨p,r,hp⟩ := orient c i j ij side (fun x y e hx hy => ok x y e (by grind) (by grind))
  have sub (x) (hx : p x = i ∨ p x = l) : c x = i ∨ c x = j ∨ c x = l := by
    rw [hp] at hx
    split at hx <;> grind
  obtain ⟨d,s,hd⟩ := orient p i l il side (fun x y e hx hy => ok x y e (sub x hx) (sub y hy))
  refine ⟨d,r.trans s,?_⟩
  intro x
  rw [hd,hp]
  cases h : side x <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> grind

/-- Two orientations suffice on each side of a three-label move.
After these, all remaining differences are on the other two labels. -/
lemma bipartite_three (c d : G.Coloring (Fin k)) (i j l : Fin k)
    (changeThree : ∀ x, c x = d x ∨
      ((c x = i ∨ c x = j ∨ c x = l) ∧ (d x = i ∨ d x = j ∨ d x = l)))
    (side : Fin n → Bool)
    (ok : ∀ x y, G.Adj x y → (c x = i ∨ c x = j ∨ c x = l) →
      (c y = i ∨ c y = j ∨ c y = l) → side x ≠ side y) :
    ReflTransGen (IsKempeChange G) c d := by
  by_cases ij : i = j
  · exact pair_path i l c d (fun x => by have := changeThree x; grind)
  by_cases il : i = l
  · exact pair_path i j c d (fun x => by have := changeThree x; grind)
  by_cases jl : j = l
  · exact pair_path i j c d (fun x => by have := changeThree x; grind)
  have inC (x) : (d x = i ∨ d x = j ∨ d x = l) ↔ (c x = i ∨ c x = j ∨ c x = l) := by
    have := changeThree x
    grind
  obtain ⟨p,r,hp⟩ := orient_three c i j l ij il jl side ok
  obtain ⟨q,s,hq⟩ := orient_three d i j l ij il jl side
    (fun x y e hx hy => ok x y e ((inC x).mp hx) ((inC y).mp hy))
  refine r.trans ((pair_path j l p q ?_).trans (back s))
  intro x
  by_cases hx : c x = i ∨ c x = j ∨ c x = l
  · have u := (hp x).1 hx
    have v := (hq x).1 ((inC x).mpr hx)
    split_ifs at u v <;> grind
  · exact Or.inl (((hp x).2 hx).trans (((changeThree x).resolve_right
      (fun h => hx h.1)).trans ((hq x).2 (mt (inC x).mp hx)).symm))

/-- Beyond the general range, find just one available singleton move
somewhere in each orbit. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 8 + 5 * (G.maxDegree + 1) ≤ 9 * k →
    3 * k < G.cliqueNum + 2 * (G.maxDegree + 1) →
    ∀ c : G.Coloring (Fin k), ∃ d, ReflTransGen (IsKempeChange G) c d ∧
      ∃ v b, d v ≠ b ∧ ∀ u, G.Adj v u → d u ≠ b

/-- A graph of labelled maximal independent sets. A realization has a
movable vertex in the given set. Each edge can use fresh witnesses at
both ends. In particular the interior witnesses need not agree. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    (G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k ∨
      G.CliqueFree 3 ∧ 8 + 5 * (G.maxDegree + 1) ≤ 9 * k) →
    let realizes := fun (L : Fin k × Set (Fin n)) (c : G.Coloring (Fin k)) =>
      (∀ v, c v = L.1 ↔ v ∈ L.2) ∧
      (∀ v, v ∉ L.2 → ∃ u ∈ L.2, G.Adj v u) ∧
      (∃ v ∈ L.2, ∃ b, L.1 ≠ b ∧ ∀ u, G.Adj v u → c u ≠ b)
    let edge := fun L M => ∃ c d, realizes L c ∧ realizes M d ∧
      ∃ a b, ∀ v, c v = d v ∨ (c v = a ∧ d v = b) ∨ (c v = b ∧ d v = a)
    ∀ L M, (∃ c, realizes L c) → (∃ d, realizes M d) → ReflTransGen edge L M

/-- Coarse moves on the remaining k-1 colours, keeping the maximal class
fixed. Only the two endpoints need to have a movable member in it. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    (G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k ∨
      G.CliqueFree 3 ∧ 8 + 5 * (G.maxDegree + 1) ≤ 9 * k) →
    ∀ (a : Fin k) (S : Set (Fin n)), (∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u) →
    let fixed := fun c : G.Coloring (Fin k) => ∀ v, c v = a ↔ v ∈ S
    let free := fun c : G.Coloring (Fin k) => ∃ v ∈ S, ∃ b, a ≠ b ∧ ∀ u, G.Adj v u → c u ≠ b
    let three := fun c d => fixed c ∧ fixed d ∧
      ∃ i j l : Fin k, ∀ v, c v = d v ∨
        ((c v = i ∨ c v = j ∨ c v = l) ∧ (d v = i ∨ d v = j ∨ d v = l))
    ∀ c d, fixed c → fixed d → free c → free d → ReflTransGen three c d

/-- Refine a nonbipartite three-colour change off a supported maximal class.
Here the refining path is allowed to borrow the reserved colour. -/
def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    (G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k ∨
      G.CliqueFree 3 ∧ 8 + 5 * (G.maxDegree + 1) ≤ 9 * k) →
    ∀ (a : Fin k) (S : Set (Fin n)), (∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u) →
    let fixed := fun c : G.Coloring (Fin k) => ∀ v, c v = a ↔ v ∈ S
    (∃ p, fixed p ∧ ∃ v ∈ S, ∃ b, a ≠ b ∧ ∀ u, G.Adj v u → p u ≠ b) →
    ∀ c d, fixed c → fixed d →
      ∀ i j l : Fin k, (∀ v, c v = d v ∨
        ((c v = i ∨ c v = j ∨ c v = l) ∧ (d v = i ∨ d v = j ∨ d v = l))) →
      (¬ ∃ side : Fin n → Bool, ∀ x y, G.Adj x y → (c x = i ∨ c x = j ∨ c x = l) →
        (c y = i ∨ c y = j ∨ c y = l) → side x ≠ side y) →
      (¬ ∃ i j, ∀ v, c v = d v ∨ (c v = i ∧ d v = j) ∨ (c v = j ∧ d v = i)) →
      ReflTransGen (IsKempeChange G) c d

/-- Paths in the graph of sets lift if each fibre and each bridge lift.
This formulation does not require a coherent choice of representatives. -/
lemma glue {X Y : Type} (R : X → X → Prop) (P : Y → X → Prop)
    (E : Y → Y → Prop)
    (same : ∀ y c d, P y c → P y d → ReflTransGen R c d)
    (bridge : ∀ y z, E y z → ∃ c d, P y c ∧ P z d ∧ ReflTransGen R c d)
    {y z : Y} (path : ReflTransGen E y z) {c d : X} (cy : P y c) (dz : P z d) :
    ReflTransGen R c d := by
  induction path generalizing d with
  | refl => exact same _ _ _ cy dz
  | @tail u v _ e ih =>
    obtain ⟨p,q,hp,hq,r⟩ := bridge u v e
    exact (ih hp).trans (r.trans (same _ _ _ hq dz))

lemma assemble (one : H1) (sets : H2) (coarse : H3) (refineStep : H4)
    (G : SimpleGraph (Fin n)) (k : ℕ)
    (bound : letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
             G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k ∨
               G.CliqueFree 3 ∧ 8 + 5 * (G.maxDegree + 1) ≤ 9 * k) :
    IsRecolorable G k := by
  let dec : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  let realizes := fun (L : Fin k × Set (Fin n)) (c : G.Coloring (Fin k)) =>
    (∀ v, c v = L.1 ↔ v ∈ L.2) ∧
    (∀ v, v ∉ L.2 → ∃ u ∈ L.2, G.Adj v u) ∧
    (∃ v ∈ L.2, ∃ b, L.1 ≠ b ∧ ∀ u, G.Adj v u → c u ≠ b)
  have same : ∀ L c d, realizes L c → realizes L d →
      ReflTransGen (IsKempeChange G) c d := by
    rintro ⟨a,S⟩ c d ⟨fc,dom,mc⟩ ⟨fd,_,md⟩
    have h := coarse n G k bound a S dom c d fc fd mc md
    apply ReflTransGen.lift' (p := IsKempeChange G) id _ _ _ h
    rintro p q ⟨fp,fq,three⟩
    by_cases htwo : ∃ i j, ∀ v, p v = q v ∨ (p v = i ∧ q v = j) ∨ (p v = j ∧ q v = i)
    · obtain ⟨i,j,hij⟩ := htwo
      exact pair_path i j p q hij
    obtain ⟨i,j,l,h⟩ := three
    by_cases bip : ∃ side : Fin n → Bool, ∀ x y, G.Adj x y → (p x = i ∨ p x = j ∨ p x = l) →
        (p y = i ∨ p y = j ∨ p y = l) → side x ≠ side y
    · obtain ⟨side,ok⟩ := bip
      exact bipartite_three p q i j l h side ok
    exact refineStep n G k bound a S dom ⟨c,fc,mc⟩ p q fp fq i j l h bip htwo
  intro c d
  by_contra no
  have access (p : G.Coloring (Fin k))
      (bad : ¬ ∀ t, ReflTransGen (IsKempeChange G) p t) :
      ∃ L q, ReflTransGen (IsKempeChange G) p q ∧ realizes L q := by
    have available : ∃ t, ReflTransGen (IsKempeChange G) p t ∧
        ∃ v b, t v ≠ b ∧ ∀ u, G.Adj v u → t u ≠ b := by
      rcases le_or_gt (G.cliqueNum + 2 * (G.maxDegree + 1)) (3 * k) with gen | extra
      · by_contra! rigid
        exact bad (rigid_orbit gen p rigid)
      have tf := bound.resolve_left (not_le.mpr extra)
      exact one n G k tf.1 tf.2 extra p
    obtain ⟨t,r,v,b,hb,hv⟩ := available
    obtain ⟨q,s,dom,qv,spare⟩ := grow t v b hb hv
    refine ⟨(t v,{u | q u = t v}),q,r.trans s,fun _ => Iff.rfl,?_,v,qv,b,hb,spare⟩
    intro x hx
    obtain ⟨y,e,hy⟩ := dom x hx
    exact ⟨y,hy,e⟩
  obtain ⟨L,p,r,hp⟩ := access c (fun h => no (h d))
  obtain ⟨M,q,s,hq⟩ := access d (fun h => no (back (h c)))
  have path := sets n G k bound L M ⟨p,hp⟩ ⟨q,hq⟩
  apply no
  refine r.trans ((glue (IsKempeChange G) realizes _ same ?_ path hp hq).trans (back s))
  rintro _ _ ⟨u,v,hu,hv,i,j,h⟩
  exact ⟨u,v,hu,hv,pair_path i j u v h⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2502_10147.main := by
  intro one sets coarse refineStep n G k
  exact ⟨fun h => assemble one sets coarse refineStep G k (.inl h),
    fun tf h => assemble one sets coarse refineStep G k (.inr ⟨tf,h⟩)⟩

end OMA.R_arxiv_2502_10147_R2
