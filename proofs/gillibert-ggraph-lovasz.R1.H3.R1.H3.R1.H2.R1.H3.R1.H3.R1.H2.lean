import OMAReductions.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
/-!
Run around a doubled cyclic coset in either direction. Starting at
L z, one exits at R z or R (x⁻¹ z). These are the two incident edges
one may omit from the cycle.
-/

open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G]

def fiber (x z : G) : Cycles x := Quotient.mk _ z

theorem fiber_eq (x z t : G) :
    fiber x z = fiber x t ↔ t*z⁻¹ ∈ Subgroup.zpowers x := by
  rw [fiber,fiber,Quotient.eq,QuotientGroup.rightRel_apply]

theorem fiber_move {x g h : G} (t : G) (eq : fiber x g = fiber x h) :
    fiber x (g*t) = fiber x (h*t) := by
  rw [fiber_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (fiber_eq _ _ _).mp eq

theorem fiber_cancel {x g h t : G} (eq : fiber x (g*t) = fiber x (h*t)) :
    fiber x g = fiber x h := by
  simpa only [mul_inv_cancel_right] using fiber_move t⁻¹ eq

theorem fiber_step (x z : G) : fiber x (x*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem fiber_power (x z : G) (i : ℕ) : fiber x (x^i*z) = fiber x z := by
  symm
  rw [fiber_eq,mul_inv_cancel_right]
  exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) i

def Segment (Γ : SimpleGraph V) (x y : V) (P : V → Prop) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.head? = some x ∧ l.getLast? = some y ∧
    ∀ v, v ∈ l ↔ P v

private theorem indices_segment (a b : ℕ → V) (n : ℕ) (pos : 0 < n)
    (pairs : ∀ i, i < n → Γ.Adj (a i) (b i))
    (steps : ∀ i, i+1 < n → Γ.Adj (b i) (a (i+1)))
    (ha : Function.Injective (fun i : Fin n => a i))
    (hb : Function.Injective (fun i : Fin n => b i))
    (disj : ∀ i j, a i ≠ b j) :
    Segment Γ (a 0) (b (n-1)) (fun v => ∃ i : Fin n, v = a i ∨ v = b i) := by
  let f := fun i : ℕ => [a i, b i]
  let l := (List.range n).flatMap f
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [f, disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ha' : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (ha (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have hb' : b i ≠ b j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (hb (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    apply List.disjoint_left.mpr
    intro x hx
    change x ∈ [a i,b i] at hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      simp [f, ha', disj]
    · have he := List.mem_singleton.mp hx
      subst x
      simp [f, hb', (disj j i).symm]
  · have aux (w : List ℕ) (inside : ∀ i ∈ w, i < n)
        (ch : w.IsChain (fun i j => Γ.Adj (b i) (a j))) :
        (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.flatMap_cons]
        change (a i :: b i :: w.flatMap f).IsChain Γ.Adj
        refine List.isChain_cons_cons.mpr ⟨pairs i (inside i (by simp)),?_⟩
        cases w with
        | nil => simp
        | cons j w =>
          exact List.isChain_cons_cons.mpr ⟨ch.rel,
            ih (fun t ht => inside _ (List.mem_cons_of_mem _ ht)) ch.of_cons⟩
    exact aux _ (fun _ => List.mem_range.mp)
      ((List.isChain_range _ n).mpr fun i hi => steps i (by omega))
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ_eq_map]
    rfl
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold l
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    rfl
  · intro v
    constructor
    · intro h
      obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp h
      exact ⟨⟨i,List.mem_range.mp hi⟩,by simpa [f] using t⟩
    · rintro ⟨i,h⟩
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [f] using h⟩

def FiberPair (L R : G → V) (x z : G) (v : V) : Prop :=
  ∃ t, fiber x t = fiber x z ∧ (v = L t ∨ v = R t)

variable [Finite G] {K : Subgroup G} {x z : G}

theorem fiber_surj (x z t : G) (e : fiber x t = fiber x z) :
    ∃ i : Fin (orderOf x), x^i.val*z = t := by
  have m := (fiber_eq _ _ _).mp e.symm
  obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr m)
  exact ⟨⟨j % orderOf x,Nat.mod_lt _ (orderOf_pos _)⟩,by
    simp only [pow_mod_orderOf x j,hj,inv_mul_cancel_right]⟩

omit [Finite G] in
theorem fiber_inside (hx : x ∈ K) (hz : z ∈ K) {t : G} (e : fiber x t = fiber x z) :
    t ∈ K := by
  have m : t*z⁻¹ ∈ K := Subgroup.zpowers_le.mpr hx ((fiber_eq _ _ _).mp e.symm)
  simpa only [inv_mul_cancel_right] using K.mul_mem m hz

theorem fiber_segment {L R : G → V} (left : Set.InjOn L K) (right : Set.InjOn R K)
    (disj : ∀ u v, L u ≠ R v) (hx : x ∈ K) (hz : z ∈ K)
    (d : G) (hd : d ∈ Subgroup.zpowers x)
    (pairs : ∀ u ∈ K, Γ.Adj (L u) (R (d*u)))
    (steps : ∀ u ∈ K, Γ.Adj (R (d*u)) (L (x*u))) :
    Segment Γ (L z) (R (d*(x⁻¹*z))) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem hx _) hz
  have din : d ∈ K := Subgroup.zpowers_le.mpr hx hd
  have inj : Function.Injective (fun i : Fin (orderOf x) => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have ln : Function.Injective (fun i : Fin (orderOf x) => L (a i)) :=
    fun i j e => inj (left (inside _) (inside _) e)
  have rn : Function.Injective (fun i : Fin (orderOf x) => R (d*a i)) :=
    fun i j e => inj (mul_left_cancel (right (K.mul_mem din (inside _)) (K.mul_mem din (inside _)) e))
  have st (i : ℕ) (_ : i+1 < orderOf x) : Γ.Adj (R (d*a i)) (L (a (i+1))) := by
    simpa only [a,pow_succ',mul_assoc] using steps _ (inside i)
  have eq : x^(orderOf x-1) = x⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]
  have sg := indices_segment (fun i => L (a i)) (fun i => R (d*a i)) _ (orderOf_pos x)
    (fun i _ => pairs _ (inside i)) st ln rn (fun _ _ => disj _ _)
  have az : a 0 = z := by simp [a]
  have ae : a (orderOf x - 1) = x⁻¹*z := by unfold a; rw [eq]
  rw [az,ae] at sg
  obtain ⟨l,nd,ch,h,t,m⟩ := sg
  refine ⟨l,nd,ch,h,t,fun v => (m v).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,e|e⟩
    · exact ⟨a i,fiber_power _ _ _,.inl e⟩
    · have e' : fiber x (a i) = fiber x (d*a i) := by
        rw [fiber_eq,mul_inv_cancel_right];exact hd
      exact ⟨d*a i,e'.symm.trans (fiber_power _ _ _),.inr e⟩
  · rintro ⟨u,eu,e|e⟩
    · obtain ⟨i,hi⟩ := fiber_surj _ _ _ eu
      exact ⟨i,.inl (e.trans (congrArg L hi.symm))⟩
    · have e' : fiber x (d⁻¹*u) = fiber x u := by
        symm; rw [fiber_eq,mul_inv_cancel_right];exact (Subgroup.zpowers x).inv_mem hd
      obtain ⟨i,hi⟩ := fiber_surj _ _ _ (e'.trans eu)
      exact ⟨i,.inr (e.trans (congrArg R (show d*a i = u by unfold a; rw [hi,mul_inv_cancel_left]).symm))⟩

end Gillibert.Two
end

section
open scoped Classical
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {G : Type} [Group G] {K : Subgroup G}
    {L R : G → V} {x y z : G}

def Switch (x y z w : G) : Prop := w = y*z ∨ w = y*(x⁻¹*z)

structure DoubleCycle (Γ : SimpleGraph V) (K : Subgroup G) (L R : G → V) (x y : G) : Prop where
  left : Set.InjOn L K
  right : Set.InjOn R K
  disj : ∀ u v, L u ≠ R v
  base : ∀ u ∈ K, Γ.Adj (L u) (R u)
  step : ∀ u ∈ K, Γ.Adj (R u) (L (x*u))
  link : ∀ u ∈ K, Γ.Adj (R u) (L (y*u))
  gen : x ∈ K

theorem DoubleCycle.disjoint (d : DoubleCycle Γ K L R x y) (hz : z ∈ K)
    {w : G} (hw : w ∈ K) {v : V} (a : FiberPair L R x z v) (b : FiberPair L R x w v) :
    fiber x z = fiber x w := by
  obtain ⟨i,hi,e⟩ := a
  obtain ⟨j,hj,f⟩ := b
  have ik := fiber_inside d.gen hz hi
  have jk := fiber_inside d.gen hw hj
  have eq : i = j := by
    rcases e with e|e <;> rcases f with f|f
    · exact d.left ik jk (e.symm.trans f)
    · exact (d.disj _ _ (e.symm.trans f)).elim
    · exact (d.disj _ _ (f.symm.trans e)).elim
    · exact d.right ik jk (e.symm.trans f)
  exact (hi.symm.trans (congrArg (fiber x) eq)).trans hj

variable [Finite G]

theorem DoubleCycle.forward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R (x⁻¹*z)) (FiberPair L R x z) := by
  simpa only [one_mul] using fiber_segment d.left d.right d.disj d.gen hz 1
    ((Subgroup.zpowers x).one_mem) (by simpa using d.base) (by simpa using d.step)

theorem DoubleCycle.backward (d : DoubleCycle Γ K L R x y) (hz : z ∈ K) :
    Segment Γ (L z) (R z) (FiberPair L R x z) := by
  have a : ∀ u ∈ K, Γ.Adj (L u) (R (x⁻¹*u)) := by
    intro u hu
    simpa using (d.step _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have b : ∀ u ∈ K, Γ.Adj (R (x⁻¹*u)) (L (x⁻¹*u)) :=
    fun u hu => (d.base _ (K.mul_mem (K.inv_mem d.gen) hu)).symm
  have h := fiber_segment d.left d.right d.disj (K.inv_mem d.gen) hz x⁻¹
    (Subgroup.mem_zpowers _) a b
  have eq : FiberPair L R x⁻¹ z = FiberPair L R x z := by
    ext v
    simp only [FiberPair,fiber_eq,Subgroup.zpowers_inv]
  simpa only [inv_inv,inv_mul_cancel_left,eq] using h

theorem DoubleCycle.expand (d : DoubleCycle Γ K L R x y) (z : G) (w : List G)
    (inside : ∀ u ∈ z :: w, u ∈ K)
    (nd : ((z :: w).map (fiber x)).Nodup)
    (ch : (z :: w).IsChain (Switch x y)) :
    ∃ a : V, Segment Γ (L z) a (fun v => ∃ u ∈ z :: w, FiberPair L R x u v) := by
  induction w generalizing z with
  | nil =>
    have hz := inside z (by simp)
    exact ⟨_,by simpa using d.forward hz⟩
  | cons u w ih =>
    have hz := inside z (by simp)
    have hw : ∀ t ∈ u :: w, t ∈ K := fun t h => inside t (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,r,rn,rc,rh,rt,rm⟩ := ih _ hw nd.2 ch.of_cons
    have link : ∃ b, Γ.Adj b (L u) ∧ Segment Γ (L z) b (FiberPair L R x z) := by
      rcases (show Switch x y z u from ch.rel) with e|e
      · exact ⟨_,e.symm ▸ d.link _ hz,d.backward hz⟩
      · exact ⟨_,e.symm ▸ d.link _ (K.mul_mem (K.inv_mem d.gen) hz),d.forward hz⟩
    obtain ⟨b,e,l,ln,lc,lh,lt,lm⟩ := link
    refine ⟨a,l ++ r,?_,?_,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨ln,rn,?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨t,ht,tf⟩ := (rm i).mp hj
      exact nd.1 (List.mem_map.mpr ⟨t,ht,(d.disjoint hz (hw t ht) ((lm i).mp hi) tf).symm⟩)
    · refine List.isChain_append.mpr ⟨lc,rc,?_⟩
      simpa [lt,rh] using e
    · rw [List.head?_append,lh];rfl
    · rw [List.getLast?_append,rt];rfl
    · intro v
      simp only [List.mem_append,lm,rm,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem DoubleCycle.path [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ v, ∃ t ∈ K, v = L t ∨ v = R t) (w : List G)
    (inside : ∀ u ∈ w, u ∈ K) (nd : (w.map (fiber x)).Nodup)
    (ch : w.IsChain (Switch x y))
    (span : ∀ t ∈ K, fiber x t ∈ w.map (fiber x)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  cases w with
  | nil => exact (List.not_mem_nil (span 1 K.one_mem)).elim
  | cons z w =>
    obtain ⟨a,l,ld,lc,_,_,lm⟩ := d.expand _ _ inside nd ch
    have all (v : V) : v ∈ l := by
      obtain ⟨t,tk,e⟩ := cover v
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (span t tk)
      exact (lm v).mpr ⟨u,hu,t,eq.symm,e⟩
    exact path_of_order _ (List.ne_nil_of_mem (all a)) lc ld all


end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Two

variable {V G I : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V}
    {L R : G → V} {x y : G} {z r : I → G}

def Edge (x y : G) (z r : I → G) (u v : G) : Prop :=
  ((u = v ∨ u = x*v) ∧ ¬∃ i, z i = u ∧ r i = v) ∨
    (u = y*v ∧ u ∈ Set.range z ∧ v ∈ Set.range r)

theorem left_bound (u : G) (cut : ∀ i, z i = r i ∨ z i = x*r i) :
    ∃ a b, ∀ v, Edge x y z r u v → v = a ∨ v = b := by
  by_cases h : u ∈ Set.range z
  · obtain ⟨i,rfl⟩ := h
    rcases cut i with e|e
    · refine ⟨x⁻¹*z i, y⁻¹*z i,fun v q => ?_⟩
      rcases q with ⟨e'|e',q⟩|⟨e',_⟩
      · exact (q ⟨i,rfl,e.symm.trans e'⟩).elim
      · exact .inl (by rw [e',inv_mul_cancel_left])
      · exact .inr (by rw [e',inv_mul_cancel_left])
    · refine ⟨z i, y⁻¹*z i,fun v q => ?_⟩
      rcases q with ⟨e'|e',q⟩|⟨e',_⟩
      · exact .inl e'.symm
      · exact (q ⟨i,rfl,mul_left_cancel (e.symm.trans e')⟩).elim
      · exact .inr (by rw [e',inv_mul_cancel_left])
  · refine ⟨u,x⁻¹*u,fun v q => ?_⟩
    rcases q with ⟨e|e,_⟩|⟨_,m,_⟩
    · exact .inl e.symm
    · exact .inr (by rw [e,inv_mul_cancel_left])
    · exact (h m).elim

theorem right_bound (v : G) (cut : ∀ i, z i = r i ∨ z i = x*r i) :
    ∃ a b, ∀ u, Edge x y z r u v → u = a ∨ u = b := by
  by_cases h : v ∈ Set.range r
  · obtain ⟨i,rfl⟩ := h
    rcases cut i with e|e
    · refine ⟨x*r i, y*r i,fun u q => ?_⟩
      rcases q with ⟨e'|e',q⟩|⟨e',_⟩
      · exact (q ⟨i,e.trans e'.symm,rfl⟩).elim
      · exact .inl e'
      · exact .inr e'
    · refine ⟨r i, y*r i,fun u q => ?_⟩
      rcases q with ⟨e'|e',q⟩|⟨e',_⟩
      · exact .inl e'
      · exact (q ⟨i,e.trans e'.symm,rfl⟩).elim
      · exact .inr e'
  · refine ⟨v,x*v,fun u q => ?_⟩
    rcases q with ⟨e,_⟩|⟨_,_,m⟩
    · exact e
    · exact (h m).elim

def Small (K : Subgroup G) (L R : G → V) (x y : G) (z r : I → G) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ u ∈ K, ∃ v ∈ K,
    a = L u ∧ b = R v ∧ Edge x y z r u v)

theorem bound [Finite V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ a, ∃ u ∈ K, a = L u ∨ a = R u)
    (cut : ∀ i, z i = r i ∨ z i = x*r i) (a : V) :
    ((Small K L R x y z r).neighborSet a).ncard ≤ 2 := by
  have pair (a b : V) : ({a,b} : Set V).ncard ≤ 2 := by
    by_cases h : a = b
    · simp [h]
    · rw [Set.ncard_pair h]
  obtain ⟨u,hu,rfl|rfl⟩ := cover a
  · obtain ⟨l,m,h⟩ := left_bound (y:=y) u cut
    refine le_trans (Set.ncard_mono (b := {R l,R m}) ?_) (pair _ _)
    intro b hb
    rcases hb with ⟨_,⟨v,hv,w,_,ev,rfl,e⟩|⟨_,_,w,_,_,e,_⟩⟩
    · obtain rfl := d.left hu hv ev
      rcases h w e with rfl|rfl <;> simp
    · exact (d.disj _ _ e).elim
  · obtain ⟨l,m,h⟩ := right_bound (y:=y) u cut
    refine le_trans (Set.ncard_mono (b := {L l,L m}) ?_) (pair _ _)
    intro b hb
    rcases hb with ⟨_,⟨w,_,_,_,e,_,_⟩|⟨w,_,v,hv,rfl,ev,e⟩⟩
    · exact (d.disj _ _ e.symm).elim
    · obtain rfl := d.right hu hv ev
      rcases h w e with rfl|rfl <;> simp

theorem small_le (d : DoubleCycle Γ K L R x y) :
    Small K L R x y z r ≤ Γ := by
  have adj (a b) (e : ∃ u ∈ K, ∃ v ∈ K, a = L u ∧ b = R v ∧ Edge x y z r u v) : Γ.Adj a b := by
    obtain ⟨u,hu,v,hv,rfl,rfl,⟨rfl|rfl,_⟩|⟨rfl,_⟩⟩ := e
    · exact d.base _ hu
    · exact (d.step _ hv).symm
    · exact (d.link _ hv).symm
  rintro a b ⟨_,h|h⟩
  · exact adj a b h
  · exact (adj b a h).symm

def Coherent (K : Subgroup G) (L R : G → V) (x y : G) (z r : I → G)
    (P : V → Prop) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, Edge x y z r u v → (P (L u) ↔ P (R v))

theorem path [Finite V] [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ a, ∃ u ∈ K, a = L u ∨ a = R u)
    (cut : ∀ i, z i = r i ∨ z i = x*r i)
    (coh : ∀ P : V → Prop, Coherent K L R x y z r P → ∀ a b, P a ↔ P b) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  let Ω := Small K L R x y z r
  have hc : Ω.Connected := by
    let : Nonempty V := ⟨L 1⟩
    refine ⟨fun a b => ?_⟩
    apply (coh (Ω.Reachable a) ?_ a b).mp .rfl
    intro u hu v hv e
    have link : Ω.Adj (L u) (R v) := ⟨d.disj u v,.inl ⟨u,hu,v,hv,rfl,rfl,e⟩⟩
    exact ⟨fun h => h.trans link.reachable,fun h => h.trans link.symm.reachable⟩
  obtain ⟨w,ne,nd,ch,mx⟩ := longest hc
  apply path_of_order w ne (ch.imp (small_le d)) nd
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
  intro v
  have h := hc.preconnected u v
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hu
  | @tail a b _ hab ih =>
    by_contra hb
    have lo := interior nd ch mx ih hb hab
    exact (not_lt.mpr (bound d cover cut a)) lo

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Two

variable {V G I : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V}
    {L R : G → V} {x y : G} {z r : I → G} {o : I → Bool}

def tick (x : G) (a : G × Bool) : G × Bool :=
  if a.2 then (x*a.1,false) else (a.1,true)

def mark (r : I → G) (o : I → Bool) (i : I) := (r i,o i)

def look (L R : G → V) (a : G × Bool) := if a.2 then R a.1 else L a.1

def side (L R : G → V) (z r : I → G) (i : I) (b : Bool) :=
  if b then R (r i) else L (z i)

def Cut (x : G) (z r : I → G) (o : I → Bool) :=
  ∀ i, z i = if o i then x*r i else r i

theorem Cut.pos (c : Cut x z r o) (i : I) : z i = r i ∨ z i = x*r i := by
  by_cases h : o i = true
  · exact .inr (by simpa [h] using c i)
  · exact .inl (by simpa [h] using c i)

theorem Cut.fib (c : Cut x z r o) (i : I) :
    fiber x (z i) = fiber x (r i) := by
  rcases c.pos i with e|e
  · rw [e]
  · rw [e,fiber_step]

theorem Cut.tail (c : Cut x z r o) (i : I) :
    look L R (mark r o i) = side L R z r i (o i) := by
  cases h : o i <;> simp [look,mark,side,h,c i]

theorem Cut.head (c : Cut x z r o) (i : I) :
    look L R (tick x (mark r o i)) = side L R z r i (!o i) := by
  cases h : o i <;> simp [look,mark,side,tick,h,c i]

theorem orbit (x : G) (a : G × Bool) (n : ℕ) :
    fiber x ((tick x)^[n] a).1 = fiber x a.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Eq.trans (by unfold tick; split <;> simp [fiber_step]) ih

theorem turn (x : G) (a : G × Bool) (n : ℕ) :
    (tick x)^[2*n] a = (x^n*a.1,a.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm,Function.iterate_add_apply,ih,pow_succ',mul_assoc]
    cases a.2 <;> simp [tick]

theorem loop [Finite G] (x : G) (a b : G × Bool)
    (e : fiber x b.1 = fiber x a.1) : ∃ n : ℕ, (tick x)^[n] a = b := by
  obtain ⟨i,hi⟩ := fiber_surj _ _ _ e
  rcases b with ⟨v,t⟩
  have move : (tick x)^[2*i.val] a = (v,a.2) := (turn _ _ _).trans (by rw [hi])
  cases eq : a.2 <;> cases t
  · exact ⟨_,move.trans (by rw [eq])⟩
  · exact ⟨2*i.val+1,by rw [Function.iterate_succ_apply',move,eq];rfl⟩
  · obtain ⟨j,hj⟩ := fiber_surj x a.1 (x⁻¹*v)
      ((show fiber x (x⁻¹*v) = fiber x v by simpa using (fiber_step x (x⁻¹*v)).symm).trans e)
    exact ⟨2*j.val+1,by rw [Function.iterate_succ_apply',turn,hj,eq];simp [tick]⟩
  · exact ⟨_,move.trans (by rw [eq])⟩

theorem keep {P : V → Prop} (d : DoubleCycle Γ K L R x y)
    (c : Cut x z r o) (nx : x ≠ 1) (p : Coherent K L R x y z r P)
    (a : G × Bool) (ha : a.1 ∈ K) (hn : a ∉ Set.range (mark r o)) :
    P (look L R a) ↔ P (look L R (tick x a)) := by
  rcases a with ⟨u,_|_⟩
  · apply p u ha u ha
    refine .inl ⟨.inl rfl,?_⟩
    rintro ⟨i,hi,rfl⟩
    apply hn
    refine ⟨i,Prod.ext rfl ?_⟩
    cases t : o i
    · exact t
    · have h : x*r i = 1*r i := by simpa [t,hi] using ((c i).symm.trans hi)
      exact (nx (mul_right_cancel h)).elim
  · symm
    apply p (x*u) (K.mul_mem d.gen ha) u ha
    refine .inl ⟨.inr rfl,?_⟩
    rintro ⟨i,hi,rfl⟩
    apply hn
    refine ⟨i,Prod.ext rfl ?_⟩
    cases t : o i
    · have h : x*r i = 1*r i := by simpa [t] using hi.symm.trans (c i)
      exact (nx (mul_right_cancel h)).elim
    · exact t

def Arc (x : G) (r : I → G) (o : I → Bool) (i j : I) : Prop :=
  ∃ n, (tick x)^[n] (tick x (mark r o i)) = mark r o j ∧
    ∀ m < n, ∀ k, (tick x)^[m] (tick x (mark r o i)) = mark r o k → k = i ∨ k = j

theorem pair [Finite G] (i j : I) (e : fiber x (r j) = fiber x (r i))
    (two : ∀ k, fiber x (r k) = fiber x (r i) → k = i ∨ k = j) :
    Arc x r o i j := by
  have b : fiber x (tick x (mark r o i)).1 = fiber x (r i) :=
    orbit x (mark r o i) 1
  obtain ⟨n,h⟩ := loop x (tick x (mark r o i)) (mark r o j) (e.trans b.symm)
  refine ⟨n,h,fun m _ k hk => two k ?_⟩
  have z := (orbit x (tick x (mark r o i)) m).trans b
  rw [hk] at z
  exact z

theorem arc_rule {P : V → Prop} (d : DoubleCycle Γ K L R x y)
    (c : Cut x z r o) (nx : x ≠ 1) (p : Coherent K L R x y z r P)
    (i j : I) (hi : r i ∈ K) (a : Arc x r o i j) :
    P (side L R z r i (!o i)) ↔ P (side L R z r j (o j)) := by
  rw [← c.head,← c.tail]
  obtain ⟨n,hn,rest⟩ := a
  let w := tick x (mark r o i)
  let T := fun u => P (look L R u)
  have aux (m : ℕ) (hm : m ≤ n) :
      (T w ↔ T (mark r o j)) ∨ (T w ↔ T ((tick x)^[m] w)) := by
    induction m with
    | zero => exact .inr .rfl
    | succ m ih =>
      rcases ih (by omega) with done|eq
      · exact .inl done
      rw [Function.iterate_succ_apply']
      by_cases h : (tick x)^[m] w ∈ Set.range (mark r o)
      · obtain ⟨k,hk⟩ := h
        rw [← hk] at eq ⊢
        rcases rest m hm k hk.symm with rfl|rfl
        · exact .inr .rfl
        · exact .inl eq
      · refine .inr (eq.trans (keep d c nx p _ ?_ h))
        exact fiber_inside d.gen hi ((orbit _ w m).trans (orbit _ (mark r o i) 1))
  rcases aux n le_rfl with h|h
  · exact h
  · rw [← hn]
    exact h

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Two

variable {V G I : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V}
    {L R : G → V} {x y : G} {z r : I → G} {o : I → Bool}

def Wired (o : I → Bool) (τ : I → I) (J : I → I → Prop) : Prop :=
  ∀ P : I → Bool → Prop,
    (∀ i, P i (!o i) ↔ P (τ i) (o (τ i))) →
    (∀ i j, J i j → (P i true ↔ P j false)) →
    ∀ i j b t, P i b ↔ P j t

theorem travel [Finite G] {P : V → Prop} (d : DoubleCycle Γ K L R x y)
    (base : ∀ a ∈ K, P (L a) ↔ P (R a))
    (step : ∀ a ∈ K, P (R a) ↔ P (L (x*a)))
    {u v : G} (hu : u ∈ K) (e : fiber x v = fiber x u) :
    P (L u) ↔ P (L v) := by
  obtain ⟨i,h⟩ := fiber_surj x u v e
  have aux (n : ℕ) : P (L u) ↔ P (L (x^n*u)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have m := K.mul_mem (K.pow_mem d.gen n) hu
      rw [pow_succ',mul_assoc]
      exact ih.trans ((base _ m).trans (step _ m))
  exact h ▸ aux i.val

theorem assemble [Finite G] [Finite V] [DecidableEq V] (d : DoubleCycle Γ K L R x y)
    (cover : ∀ a, ∃ u ∈ K, a = L u ∨ a = R u) (nx : x ≠ 1)
    (cut : Cut x z r o) (inside : ∀ i, r i ∈ K)
    (span : ∀ u ∈ K, ∃ i, fiber x u = fiber x (r i))
    {τ : I → I} {J : I → I → Prop}
    (arcs : ∀ i, Arc x r o i (τ i))
    (chords : ∀ i j, J i j → z j = y*r i)
    (wire : Wired o τ J) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  refine path d cover cut.pos ?_
  intro P p
  have ports : ∀ i j b t, P (side L R z r i b) ↔ P (side L R z r j t) := by
    refine wire (fun i b => P (side L R z r i b))
      (fun i => arc_rule d cut nx p i _ (inside _) (arcs i)) ?_
    intro i j h
    have zj := fiber_inside d.gen (inside j) (cut.fib j)
    exact (p _ zj _ (inside i)
      (.inr ⟨chords _ _ h,Set.mem_range_self _,Set.mem_range_self _⟩)).symm
  have old (u : G) (hu : u ∈ K) (v : G) (hv : v ∈ K) (e : u = v ∨ u = x*v) :
      P (L u) ↔ P (R v) := by
    by_cases h : ∃ i, z i = u ∧ r i = v
    · obtain ⟨i,rfl,rfl⟩ := h
      exact ports i i false true
    · exact p _ hu _ hv (.inl ⟨e,h⟩)
  have base (u : G) (hu : u ∈ K) := old u hu u hu (.inl rfl)
  have step (u : G) (hu : u ∈ K) :=
    (old _ (K.mul_mem d.gen hu) _ hu (.inr rfl)).symm
  have hits (a : V) : ∃ i, P a ↔ P (R (r i)) := by
    obtain ⟨u,hu,e⟩ := cover a
    obtain ⟨i,hi⟩ := span _ hu
    have r := (travel d base step hu hi.symm).trans (base _ (inside i))
    refine ⟨i,?_⟩
    rcases e with rfl|rfl
    · exact r
    · exact (base _ hu).symm.trans r
  intro a b
  obtain ⟨i,hi⟩ := hits a
  obtain ⟨j,hj⟩ := hits b
  exact hi.trans ((ports i j true true).trans hj.symm)

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt

variable {n h : ℕ} {o : Fin n → Bool} {τ : Fin n → Fin n}

def Succ (i j : Fin n) : Prop := i.val+1 = j.val

def Chain (a b : Fin h × Fin n) : Prop :=
  (a.1 = b.1 ∧ Succ a.2 b.2) ∨ (a.1.val + 1 = b.1.val ∧ a.2.val+1 = n ∧ b.2.val = 0)

theorem repeat_wire (nn : 0 < n) (wire : Wired o τ Succ) :
    Wired (I := Fin h × Fin n) (fun a => o a.2) (fun a => (a.1,τ a.2)) Chain := by
  cases h
  · intro P old new a; exact Fin.elim0 a.1
  rename_i h
  intro P old new
  have within (k : Fin (h+1)) := wire (fun i => P (k,i)) (fun i => old (k,i))
    (fun i j e => new (k,i) (k,j) (.inl ⟨rfl,e⟩))
  let t : Fin n := ⟨n-1,by omega⟩
  let f : Fin n := ⟨0,nn⟩
  rintro ⟨k,i⟩ ⟨l,j⟩ a b
  let z : Fin (h+1) := ⟨0,by omega⟩
  have from0 (p : Fin (h+1)) : P (z,f) false ↔ P (p,f) false := by
    induction p using Fin.induction with
    | zero => rfl
    | succ p ih =>
      have step := new (p.castSucc,t) (p.succ,f) (.inr ⟨rfl,by simp [t];omega,rfl⟩)
      exact ih.trans ((within _ f t _ _).trans step)
  exact (within k i f a false).trans
    ((from0 k).symm.trans ((from0 l).trans (within l f j false b)))

abbrev Port (n : ℕ) := Fin n × Bool

def Near (o : Fin n → Bool) (τ : Fin n → Fin n) (v w : Port n) : Prop :=
  (v.2 = true ∧ w.2 = false ∧ v.1.val+1 = w.1.val) ∨
  (v.2 = false ∧ w.2 = true ∧ w.1.val+1 = v.1.val) ∨
  (v.2 = !o v.1 ∧ τ v.1 = w.1 ∧ w.2 = o w.1) ∨
  (w.2 = !o w.1 ∧ τ w.1 = v.1 ∧ v.2 = o v.1)

instance (o : Fin n → Bool) (τ : Fin n → Fin n) (v w : Port n) :
    Decidable (Near o τ v w) := by unfold Near; infer_instance

theorem certificate (root : Port n) (rank : Port n → ℕ) (prev : Port n → Port n)
    (cert : ∀ v, v = root ∨ (Near o τ v (prev v) ∧ rank (prev v) < rank v)) :
    Wired o τ Succ := by
  intro P old new
  let T := fun a : Port n => P a.1 a.2
  have keep (v w : Port n) (e : Near o τ v w) : T v ↔ T w := by
    rcases v with ⟨i,b⟩
    rcases w with ⟨j,t⟩
    change P i b ↔ P j t
    simp only [Near] at e
    rcases e with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact new i j h
    · exact (new j i h).symm
    · exact old i
    · exact (old j).symm
  have all (v : Port n) : T v ↔ T root := by
    induction v using WellFounded.induction (measure rank).wf with
    | h v ih =>
      rcases cert v with rfl|⟨near,lt⟩
      · rfl
      · exact (keep _ _ near).trans (ih _ lt)
  exact fun i j b t => (all (i,b)).trans (all (j,t)).symm

end Gillibert.Belt
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section

abbrev Color := Fin 3
variable {A : Type} [AddCommGroup A] (d : Color → A)

def total := d 0 + d 1 + d 2
def cost (l : List Color) : A := (l.map d).sum

structure Good (l : List Color) : Prop where
  start : l.head? = some 2
  stop : l.getLast? = some 2
  next : l.IsChain (· ≠ ·)

def Spell (m : ℕ) (u : A) :=
  ∃ l : List Color, Good l ∧ l.length + 1 = m ∧ cost d l = u

theorem extend {m : ℕ} {u : A} (h : Spell d m u) :
    Spell d (m+3) (u + total d) := by
  obtain ⟨l,g,e,rfl⟩ := h
  refine ⟨l ++ [0,1,2], ⟨?_,?_,?_⟩, ?_, ?_⟩
  · rw [List.head?_append,g.start]; rfl
  · rw [List.getLast?_append]; rfl
  · apply g.next.append (by decide)
    simp [g.stop]
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp [cost,total,add_assoc]

theorem two (k : ℕ) : Spell d (3*k+2) (k • total d + d 2) := by
  induction k with
  | zero =>
    exact ⟨[2],⟨rfl,rfl,by decide⟩,rfl,by simp [cost]⟩
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [succ_nsmul]; abel

theorem one (k : ℕ) : Spell d (3*(k+2)+1) ((k+2) • total d) := by
  induction k with
  | zero =>
    refine ⟨[2,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
    simp [cost,two_nsmul,total]
    abel
  | succ k h =>
    convert extend d h using 1
    · omega
    · rw [show k.succ+2=k+2+1 by omega,succ_nsmul]

def rules (m : ℕ) := m % 3 = 2 ∨ (m % 3 = 1 ∧ 7 ≤ m)

theorem spelling {m : ℕ} (possible : rules m) (zero : m • total d = 0) :
    ∃ (l : List Color), Good l ∧ l.length+1 = m ∧
      (3 • (cost d l + d 0) = d 2 + d 0 - 2 • d 1 ∨
       3 • (cost d l + d 0) = 2 • d 0 - d 1 - d 2) := by
  rcases possible with h | h
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*k+2 := ⟨m/3,by omega⟩
    obtain ⟨l,g,e,r⟩ := two d k
    refine ⟨l,g,e,.inl ?_⟩
    rw [add_smul,mul_smul] at zero
    rw [r,smul_add,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel
  · obtain ⟨k,rfl⟩ : ∃ k, m = 3*(k+2)+1 := ⟨m/3-2,by omega⟩
    obtain ⟨l,g,e,r⟩ := one d k
    refine ⟨l,g,e,.inr ?_⟩
    rw [add_smul,mul_smul,one_smul] at zero
    rw [r,smul_add,eq_neg_of_add_eq_zero_left zero,total]
    abel

end
end Gillibert.Third
end

section
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

structure Rotates : Prop where
  spans : ∀ H : AddSubgroup A, (∀ i, d i ∈ H) → H = ⊤
  turn : ∃ f : A →+ A, f (d 0) = d 1 ∧ f (d 1) = d 2 ∧ f (d 2) = d 0

def base : AddSubgroup A := AddSubgroup.closure {d 0 - d 1, d 1 - d 2}
def layer := QuotientAddGroup.mk' (base d)
def width := addOrderOf (layer d (d 0))

theorem kill (x : A) : layer d x = 0 ↔ x ∈ base d :=
  QuotientAddGroup.eq_zero_iff _

theorem equal (i : Color) : layer d (d i) = layer d (d 0) := by
  have f : layer d (d 0) = layer d (d 1) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  have g : layer d (d 1) = layer d (d 2) := by
    rw [← sub_eq_zero,← map_sub,kill]
    exact AddSubgroup.subset_closure (by simp)
  fin_cases i
  · rfl
  · exact f.symm
  · exact (f.trans g).symm

theorem period_sum (h : Rotates d) : width d • total d = 0 := by
  obtain ⟨f,r,s,t⟩ := h.turn
  let g : A →+ A := AddMonoidHom.id A + f + f.comp f
  have g0 : g (d 0) = total d := by simp [g,r,s,total]
  have sub : base d ≤ g.ker := by
    rw [base,AddSubgroup.closure_le]
    intro x hx
    change x ∈ g.ker
    rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl <;>
      rw [AddMonoidHom.mem_ker,map_sub] <;> simp [g,r,s,t] <;> abel
  have mem : width d • d 0 ∈ base d := by
    rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero]
  rw [← g0,← map_nsmul]
  exact sub mem

theorem residue_cost (l : List Color) :
    layer d (cost d l) = l.length • layer d (d 0) := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    rw [show cost d (i::l) = d i + cost d l by simp [cost],
      map_add,equal d i,ih,List.length_cons,succ_nsmul,add_comm]

def Moves (u v x y : A) : Prop := y = x + u ∨ y = x + v

theorem march [Finite A] (N : AddSubgroup A) (u v : A) (hu : u ∈ N) (hv : v ∈ N)
    (gen : ∀ H : AddSubgroup A, u ∈ H → v ∈ H → N ≤ H) :
    ∃ r : List A, r.Nodup ∧ r.IsChain (Moves u v) ∧ ∀ x, x ∈ r ↔ x ∈ N := by
  let K := AddSubgroup.toSubgroup N
  let C := ({Multiplicative.ofAdd u, Multiplicative.ofAdd v} : Set (Multiplicative A))
  have sub : C ⊆ K := by
    rintro x (rfl|rfl)
    · exact hu
    · exact hv
  obtain ⟨l,nd,ch,h⟩ := Core.lists_of_chain K C sub (by
    intro L lt
    have le : ∃ c ∈ C, c ∉ L := by
      by_contra! e
      exact lt.not_ge (show N ≤ AddSubgroup.toSubgroup.symm L from
        gen _ (e (Multiplicative.ofAdd u) (by simp [C])) (e (Multiplicative.ofAdd v) (by simp [C])))
    obtain ⟨c,hc,cn⟩ := le
    exact ⟨c,hc,cn,Subgroup.mem_normalizer_iff.mpr (fun z => by
      rw [mul_comm c z,mul_inv_cancel_right])⟩)
  refine ⟨l.map Multiplicative.toAdd,nd.map Multiplicative.toAdd.injective,?_,?_⟩
  · rw [List.isChain_map]
    apply ch.imp
    rintro x y ⟨c,hc,rfl⟩
    rcases (show c = Multiplicative.ofAdd u ∨ c = Multiplicative.ofAdd v by simpa [C] using hc)
      with rfl | rfl
    · exact .inl (add_comm _ _)
    · exact .inr (add_comm _ _)
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (h z).mp hz
    · intro hx
      exact ⟨Multiplicative.ofAdd x,(h _).mpr hx,rfl⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def offsets : List Color → List A
  | [] => [0]
  | i::l => 0 :: (offsets l).map (d i + ·)

theorem progression (l : List Color) :
    (offsets d l).map (layer d) =
      (List.range (l.length+1)).map fun i : ℕ => i • layer d (d 0) := by
  induction l with
  | nil => simp [offsets]
  | cons i l ih =>
    rw [offsets,List.map_cons,List.map_map,map_zero,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map,zero_smul]
    have e : layer d ∘ (d i + ·) = (layer d (d 0) + ·) ∘ layer d := by
      ext x
      simp only [Function.comp_apply,map_add,equal d i]
    rw [e,← List.map_map,ih,List.map_map]
    congr 2
    ext x
    simp [succ_nsmul,add_comm]

theorem fresh (l : List Color) (len : l.length+1 = width d) :
    ((offsets d l).map (layer d)).Nodup := by
  rw [progression,len]
  apply List.nodup_range.map_on
  intro i hi j hj eq
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  unfold width at a b
  simpa only [nsmul_inj_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using eq

theorem reach [Finite A] (h : Rotates d) (x : A) :
    ∃ k : ℕ, k < width d ∧ k • layer d (d 0) = layer d x := by
  let L := (AddSubgroup.zmultiples (layer d (d 0))).comap (layer d)
  have gen : L = ⊤ := by
    apply h.spans
    intro i
    change layer d (d i) ∈ AddSubgroup.zmultiples (layer d (d 0))
    rw [equal d i]
    exact AddSubgroup.mem_zmultiples _
  have hx : x ∈ L := by rw [gen]; trivial
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (show layer d x ∈ AddSubgroup.zmultiples (layer d (d 0)) from hx)
  have pos : 0 < (width d : ℤ) := by exact_mod_cast addOrderOf_pos (layer d (d 0))
  have low := Int.emod_nonneg i (ne_of_gt pos)
  have high := Int.emod_lt_of_pos i pos
  refine ⟨(i % width d).toNat,by omega,?_⟩
  rw [← hi,← natCast_zsmul,Int.toNat_of_nonneg low]
  have e : (width d : ℤ) • layer d (d 0) = 0 := by
    rw [natCast_zsmul,width,addOrderOf_nsmul_eq_zero]
  symm
  calc
    i • layer d (d 0) =
      (i % width d + (width d : ℤ) * (i / width d)) • layer d (d 0) := by
        rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]

theorem cover [Finite A] (h : Rotates d) (l : List Color) (len : l.length+1 = width d)
    (x : A) : ∃ t ∈ offsets d l, x - t ∈ base d := by
  obtain ⟨k,hk,e⟩ := reach d h x
  have hx : layer d x ∈ (offsets d l).map (layer d) := by
    rw [progression,len]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,e⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
  exact ⟨t,ht,by rw [← kill,map_sub,et,sub_self]⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem gains {z : A} (triple :
    3 • (z + d 0) = d 2 + d 0 - 2 • d 1 ∨
    3 • (z + d 0) = 2 • d 0 - d 1 - d 2)
    (H : AddSubgroup A) (a : z + d 0 ∈ H) (b : z + d 1 ∈ H) :
    base d ≤ H := by
  have diff : d 0 - d 1 ∈ H := by simpa using H.sub_mem a b
  have m := H.nsmul_mem a 3
  have e : d 1 - d 2 ∈ H := by
    rcases triple with t | t
    · convert H.sub_mem diff m using 1
      rw [t]; abel
    · convert H.sub_mem m (H.nsmul_mem diff 2) using 1
      rw [t]; abel
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact diff
  · exact e

def Guide (l : List Color) (r : List A) : Prop :=
  r.Nodup ∧ r.IsChain (Moves (cost d l + d 0) (cost d l + d 1)) ∧ ∀ x, x ∈ r ↔ x ∈ base d

theorem guides [Finite A] (h : Rotates d) (possible : rules (width d)) :
    ∃ (l : List Color) (r : List A), Good l ∧ l.length+1 = width d ∧ Guide d l r := by
  obtain ⟨l,g,e,t⟩ := spelling d possible (period_sum d h)
  have inBase (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,nd,ch,span⟩ := march (base d) _ _ (inBase 0) (inBase 1) (gains d t)
  exact ⟨l,r,g,e,nd,ch,span⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

def Link (a b : Color × A) : Prop := a.1 ≠ b.1 ∧ b.2 = a.2 + d b.1

def part : List Color → Color → A → List (Color × A)
  | [], i, x => [(i,x)]
  | j::l, i, x => (i,x) :: part l j (x+d j)

theorem part_first (l : List Color) (i : Color) (x : A) :
    (part d l i x).head? = some (i,x) := by cases l <;> rfl

theorem part_last (l : List Color) (i : Color) (x : A) :
    (part d l i x).getLast? = some ((i::l).getLast (by simp), x + cost d l) := by
  induction l generalizing i x with
  | nil => simp [part,cost]
  | cons j l ih =>
    rw [part,List.getLast?_cons,ih]
    simp [cost,add_assoc]

theorem part_values (l : List Color) (i : Color) (x : A) :
    (part d l i x).map Prod.snd = (offsets d l).map (x + ·) := by
  induction l generalizing i x with
  | nil => simp [part,offsets]
  | cons j l ih =>
    simp [part,offsets,ih,Function.comp_def,add_assoc]

theorem part_chain (l : List Color) (i : Color) (x : A)
    (ch : (i::l).IsChain (· ≠ ·)) : (part d l i x).IsChain (Link d) := by
  induction l generalizing i x with
  | nil => simp [part]
  | cons j l ih =>
    rw [part]
    apply List.isChain_cons.mpr
    refine ⟨?_,ih _ _ ch.of_cons⟩
    intro w hw
    rw [part_first,Option.mem_def,Option.some.injEq] at hw
    subst w
    exact ⟨ch.rel,rfl⟩

theorem Good.prepend {l : List Color} (g : Good l) {i : Color} (n : i ≠ 2) :
    (i::l).IsChain (· ≠ ·) := by
  apply List.isChain_cons.mpr
  simpa [g.start] using And.intro n g.next

theorem stop {l : List Color} (g : Good l) (i : Color) (x : A) :
    (part d l i x).getLast? = some (2, x + cost d l) := by
  rw [part_last]
  suffices (i::l).getLast (by simp) = 2 by simp [this]
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast]
  simp [List.getLast?_cons,g.stop]

def values (l : List Color) (r : List A) : List A :=
  r.flatMap fun x => (offsets d l).map (x+·)

theorem visit {l : List Color} (g : Good l)
    (x : A) (r : List A) (ch : (x::r).IsChain (Moves (cost d l + d 0) (cost d l + d 1)))
    (i : Color) (start : i ≠ 2) :
    ∃ w : List (Color × A), w.head? = some (i,x) ∧
      w.IsChain (Link d) ∧ w.map Prod.snd = values d l (x::r) := by
  induction r generalizing i x with
  | nil =>
    exact ⟨part d l i x,part_first _ _ _ _,part_chain _ _ _ _ (g.prepend start),
      by simp [values,part_values]⟩
  | cons y r ih =>
    obtain ⟨j,n,e⟩ : ∃ j : Color, j ≠ 2 ∧ y = x + (cost d l + d j) := by
      rcases (show Moves _ _ _ _ from ch.rel) with h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
    obtain ⟨z,head,tail,eq⟩ := ih _ ch.of_cons j n
    refine ⟨part d l i x ++ z,?_,?_,?_⟩
    · rw [List.head?_append,part_first]; rfl
    · apply (part_chain d _ _ _ (g.prepend start)).append tail
      intro a ha b hb
      rw [stop _ g,Option.mem_def,Option.some.injEq] at ha
      rw [head,Option.mem_def,Option.some.injEq] at hb
      subst a b
      exact ⟨Ne.symm n,e.trans (add_assoc _ _ _).symm⟩
    · rw [List.map_append,part_values,eq]
      rfl

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem no_repeat {l : List Color} {r : List A} (len : l.length+1 = width d)
    (m : Guide d l r) : (values d l r).Nodup := by
  obtain ⟨nd,_,mem⟩ := m
  have n := fresh d l len
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.Nodup.of_map _ n).map (fun _ _ h => add_left_cancel h),?_⟩
  apply nd.imp_of_mem
  intro x y hx hy ne
  apply List.disjoint_left.mpr
  intro z a b
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp b
  have t := congrArg (layer d) eq
  have kx := (kill d x).mpr ((mem x).mp hx)
  have ky := (kill d y).mpr ((mem y).mp hy)
  simp only [map_add,kx,ky,zero_add] at t
  have e := List.inj_on_of_nodup_map n hv hu t
  subst v
  exact ne (add_right_cancel eq.symm)

def Trace : Prop :=
  ∃ w : List (Color × A), w.IsChain (Link d) ∧ (w.map Prod.snd).Nodup ∧
    ∀ x : A, x ∈ w.map Prod.snd

theorem following [Finite A] (h : Rotates d) {l : List Color} {r : List A} (g : Good l)
    (len : l.length+1 = width d) (m : Guide d l r) : Trace d := by
  have n := no_repeat d len m
  obtain ⟨_,ch,mem⟩ := m
  cases r with
  | nil => exact (List.not_mem_nil ((mem 0).mpr (base d).zero_mem)).elim
  | cons u r =>
    obtain ⟨w,_,step,eq⟩ := visit d g u r ch 0 (by decide)
    refine ⟨w,step,eq.symm ▸ n,?_⟩
    intro x
    obtain ⟨t,ht,inside⟩ := cover d h l len x
    rw [eq,values,List.mem_flatMap]
    exact ⟨x-t,(mem _).mpr inside,List.mem_map.mpr ⟨t,ht,sub_add_cancel _ _⟩⟩

theorem order [Finite A] (h : Rotates d) (possible : rules (width d)) : Trace d := by
  obtain ⟨_,_,g,len,m⟩ := guides d h possible
  exact following d h g len m


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

def raw (x y : G) (i : Color) : G := (x^i.val)⁻¹ * (y*x) * x^i.val
def domain (x y : G) : Subgroup G :=
  Subgroup.closure (insert (x^3) (Set.range (raw x y)))
def inner (x y : G) : Subgroup G :=
  Subgroup.closure {x^3, raw x y 0 * (raw x y 1)⁻¹, raw x y 1 * (raw x y 2)⁻¹}

variable (x y : G)

theorem raw_zero : raw x y 0 = y*x := by simp [raw]
theorem cube : x^3 ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem inside (i : Color) : raw x y i ∈ domain x y :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self _))
theorem start : y*x ∈ domain x y := raw_zero x y ▸ inside x y 0

def pivot (i : Color) : domain x y := ⟨_,inside x y i⟩
def root : domain x y := ⟨_,cube x y⟩

theorem domain_sub {H : Subgroup G} (hx : x ∈ H) (hy : y ∈ H) : domain x y ≤ H := by
  rw [domain,Subgroup.closure_le]
  rintro a (rfl|⟨i,rfl⟩)
  · exact H.pow_mem hx 3
  · exact H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hx _)) (H.mul_mem hy hx)) (H.pow_mem hx _)

theorem norm : x⁻¹ ∈ Subgroup.normalizer (domain x y : Set G) := by
  have inv : ∀ a ∈ domain x y, x⁻¹ * a * x ∈ domain x y := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      rcases h with rfl|⟨i,rfl⟩
      · convert cube x y using 1; group
      · fin_cases i
        · convert inside x y 1 using 1; simp [raw,mul_assoc]
        · convert inside x y 2 using 1; simp [raw,pow_two,mul_assoc]
        · have e := (domain x y).mul_mem
            ((domain x y).mul_mem ((domain x y).inv_mem (cube x y)) (start x y)) (cube x y)
          convert e using 1
          simp [raw,pow_succ,mul_assoc]
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using (domain x y).mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using (domain x y).inv_mem ha
  rw [Subgroup.mem_normalizer_iff,inv_inv]
  intro a
  refine ⟨inv a,fun h => ?_⟩
  have r := inv _ (inv _ h)
  have e := (domain x y).mul_mem ((domain x y).mul_mem (cube x y) r)
    ((domain x y).inv_mem (cube x y))
  convert e using 1
  group

theorem x_norm : x ∈ Subgroup.normalizer (domain x y : Set G) := by
  simpa using (Subgroup.normalizer (domain x y : Set G)).inv_mem (norm x y)

abbrev kernel := (Subgroup.zpowers x).subgroupOf (domain x y)
variable [IsMulCommutative (domain x y)]
abbrev Coord := Additive ((domain x y) ⧸ kernel x y)

def val (z : domain x y) : Coord x y :=
  Additive.ofMul (QuotientGroup.mk' (kernel x y) z)

theorem val_onto : Function.Surjective (val x y) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

theorem val_zero (z : domain x y) : val x y z = 0 ↔ (z:G) ∈ Subgroup.zpowers x :=
  QuotientGroup.eq_one_iff _

theorem val_mul (z t : domain x y) :
    val x y (z*t) = val x y z + val x y t :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' (kernel x y)) z t)

theorem val_inv (z : domain x y) : val x y z⁻¹ = -val x y z :=
  congrArg Additive.ofMul (map_inv (QuotientGroup.mk' (kernel x y)) z)

theorem val_fiber (u v : domain x y) :
    fiber x u.val = fiber x v.val ↔ val x y u = val x y v := by
  rw [fiber_eq]
  change ((v*u⁻¹ : domain x y) : G) ∈ Subgroup.zpowers x ↔ _
  rw [← val_zero x y (v*u⁻¹),val_mul,val_inv,← sub_eq_add_neg,sub_eq_zero,eq_comm]

def dir (i : Color) : Coord x y := val x y (pivot x y i)
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_cube : val x y (root x y) = 0 :=
  (val_zero x y _).mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers _) 3)

theorem spans (H : AddSubgroup (Coord x y)) (sub : ∀ i, dir x y i ∈ H) : H = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨⟨z,hz⟩,rfl⟩ := val_onto x y t
  have aux (a : G) (ha : a ∈ domain x y) : ∀ k : a ∈ domain x y, val x y ⟨a,k⟩ ∈ H := by
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro k
      rcases h with rfl|⟨i,rfl⟩
      · change val x y (root x y) ∈ H
        rw [val_cube]; exact H.zero_mem
      · exact sub i
    | one =>
      intro k
      exact (val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _) |>.symm ▸ H.zero_mem
    | mul a b ha hb ia ib =>
      intro k
      change val x y (⟨a,ha⟩ * ⟨b,hb⟩) ∈ H
      rw [val_mul]; exact H.add_mem (ia ha) (ib hb)
    | inv a ha ia =>
      intro k
      change val x y (⟨a,ha⟩⁻¹) ∈ H
      rw [val_inv]; exact H.neg_mem (ia ha)
  exact aux z hz hz

def rotation : domain x y →* domain x y :=
  ((domain x y).normalizerMonoidHom ⟨x⁻¹,norm x y⟩).toMonoidHom

omit [IsMulCommutative (domain x y)] in
theorem rotated (v : domain x y) :
    (rotation x y v : G) = x⁻¹ * v * x := by
  change x⁻¹ * v.val * (x⁻¹)⁻¹ = _
  rw [inv_inv]

theorem rotation_ok : kernel x y ≤ (kernel x y).comap (rotation x y) := by
  intro v hv
  change (rotation x y v : G) ∈ Subgroup.zpowers x
  rw [rotated]
  exact (Subgroup.zpowers x).mul_mem
    ((Subgroup.zpowers x).mul_mem ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers _)) hv)
    (Subgroup.mem_zpowers _)

def turn : Coord x y →+ Coord x y :=
  MonoidHom.toAdditive (QuotientGroup.map _ _ _ (rotation_ok x y))

theorem turn_val (u : domain x y) :
    turn x y (val x y u) = val x y (rotation x y u) := rfl

theorem turns : turn x y (dir x y 0) = dir x y 1 ∧ turn x y (dir x y 1) = dir x y 2 ∧
    turn x y (dir x y 2) = dir x y 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,mul_assoc]
  · rw [dir,dir,turn_val]
    apply congrArg (val x y)
    apply Subtype.ext
    rw [rotated]
    simp [pivot,raw,pow_two,mul_assoc]
  · have eq : rotation x y (pivot x y 2) = (root x y)⁻¹ * (pivot x y 0) * root x y := by
      apply Subtype.ext
      rw [rotated]
      simp [pivot,root,raw,pow_succ,mul_assoc]
    rw [dir,turn_val,eq,mul_comm _ (pivot _ _ _),mul_assoc,inv_mul_cancel, mul_one]
    rfl

theorem rotates : Rotates (dir x y) :=
  ⟨spans x y,turn x y,turns x y⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem choices (i j : Color) (ne : i ≠ j) :
    ∃ h : domain x y, (h = 1 ∨ h = (root x y)⁻¹) ∧
      (x^i.val = x * x^j.val * (h : G) ∨ x⁻¹ * x^i.val = x * x^j.val * (h : G)) := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inr rfl,.inl (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp)⟩
  · exact (ne rfl).elim
  · exact ⟨_,.inr rfl,.inr (by simp [root]; group)⟩
  · exact ⟨_,.inl rfl,.inr (by simp; group)⟩
  · exact ⟨_,.inl rfl,.inl (by simp [pow_two])⟩
  · exact (ne rfl).elim

variable [IsMulCommutative (domain x y)]

def Place (a : Color × Coord x y) (z : G) : Prop :=
  ∃ u : domain x y, val x y u = a.2 ∧ z = x^a.1.val * (u:G)

theorem occurs (a : Color × Coord x y) : ∃ z, Place x y a z := by
  obtain ⟨w,h⟩ := val_onto x y a.2
  exact ⟨_,w,h,rfl⟩

theorem jump {a b : Color × Coord x y} (step : Link (dir x y) a b)
    {z : G} (p : Place x y a z) : ∃ w, Switch x y z w ∧ Place x y b w := by
  obtain ⟨u,vu,rfl⟩ := p
  obtain ⟨h,kh,e⟩ := choices x y _ _ step.1
  have zero : val x y h = 0 := by
    rcases kh with rfl|rfl
    · exact (val_zero _ _ _).mpr (Subgroup.one_mem _)
    · rw [val_inv,val_cube,neg_zero]
  let v := pivot x y b.1 * h * u
  have hv : val x y v = b.2 := by
    rw [step.2,dir]
    simp only [v,val_mul,zero,add_zero,vu]
    rw [add_comm]
  refine ⟨x^b.1.val * (v:G),?_,v,hv,rfl⟩
  have eq : x^b.1.val * (v:G) = y * ((x * x^b.1.val * (h:G)) * (u:G)) := by
    simp [v,pivot,raw,mul_assoc]
  rw [eq]
  rcases e with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [← mul_assoc x⁻¹,e])

theorem same {a b : Color × Coord x y} {z w : G}
    (az : Place x y a z) (bw : Place x y b w) :
    fiber x z = fiber x w ↔ a.2 = b.2 := by
  obtain ⟨u,vu,rfl⟩ := az
  obtain ⟨v,vv,rfl⟩ := bw
  rw [fiber_power,fiber_power,val_fiber,vu,vv]

end
end Gillibert.Third
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open scoped Classical IsMulCommutative Pointwise
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem factors {z : G} (hz : z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) :
    ∃ u : domain x y, fiber x u.val = fiber x z := by
  let X := Subgroup.zpowers x
  let D := domain x y
  have xn : X ≤ Subgroup.normalizer (D : Set G) := Subgroup.zpowers_le.mpr (x_norm _ _)
  let H : Subgroup G := {
    carrier := (X : Set G) * (D : Set G)
    one_mem' := ⟨1,X.one_mem,1,D.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn (X.inv_mem hc)) b).mp hb
      rw [inv_inv] at m
      exact ⟨a*c,X.mul_mem ha hc,_,D.mul_mem m hd,by group⟩
    inv_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      have m := (Subgroup.mem_normalizer_iff.mp (xn ha) _).mp (D.inv_mem hb)
      exact ⟨_,X.inv_mem ha,_,m,by group⟩ }
  have top : X ⊔ Subgroup.zpowers y ≤ H := by
    refine sup_le (fun z hz => ⟨z,hz,1,D.one_mem,mul_one _⟩) (Subgroup.zpowers_le.mpr ?_)
    have m := (Subgroup.mem_normalizer_iff.mp (xn (Subgroup.mem_zpowers x)) _).mp
      (start x y)
    exact ⟨_,X.inv_mem (Subgroup.mem_zpowers x),_,m,by group⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := top hz
  exact ⟨⟨b,hb⟩,(fiber_eq _ _ _).mpr (by simpa using ha)⟩

variable [IsMulCommutative (domain x y)]
abbrev Site := Color × Coord x y

theorem lift_chain (w : List (Site x y)) {a : Site x y} {z : G} (az : Place x y a z)
    (ch : (a::w).IsChain (Link (dir x y))) (nd : ((a::w).map Prod.snd).Nodup) :
    ∃ r : List G, (z::r).IsChain (Switch x y) ∧ ((z::r).map (fiber x)).Nodup ∧
      (∀ u ∈ z::r, ∃ b ∈ a::w, Place x y b u) ∧
      (∀ b ∈ a::w, ∃ u ∈ z::r, Place x y b u) := by
  induction w generalizing a z with
  | nil => exact ⟨[],by simp,by simp,by simpa using az,by simpa using az⟩
  | cons b w ih =>
    obtain ⟨v,e,q⟩ := jump x y ch.rel az
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨r,st,n,belongs,covered⟩ := ih q ch.of_cons nd.2
    refine ⟨v::r,List.isChain_cons_cons.mpr ⟨e,st⟩,?_,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,n⟩
      intro m
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp m
      obtain ⟨c,hc,cq⟩ := belongs _ hu
      exact nd.1 (List.mem_map.mpr ⟨c,hc,(same x y cq az).mp eq⟩)
    · intro u h
      rcases List.mem_cons.mp h with rfl|hu
      · exact ⟨a,List.mem_cons_self,az⟩
      obtain ⟨c,hc,t⟩ := belongs _ hu
      exact ⟨c,List.mem_cons_of_mem _ hc,t⟩
    · intro c h
      rcases List.mem_cons.mp h with rfl|hc
      · exact ⟨z,List.mem_cons_self,az⟩
      obtain ⟨u,hu,t⟩ := covered _ hc
      exact ⟨u,List.mem_cons_of_mem _ hu,t⟩

theorem route_of_trace (t : Trace (dir x y)) :
    ∃ w : List G, (∀ a ∈ w, a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y) ∧
      (w.map (fiber x)).Nodup ∧ w.IsChain (Switch x y) ∧
      ∀ a ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, fiber x a ∈ w.map (fiber x) := by
  obtain ⟨w,step,n,span⟩ := t
  cases w with
  | nil => exact (List.not_mem_nil (span 0)).elim
  | cons a w =>
    obtain ⟨z,az⟩ := occurs x y a
    obtain ⟨r,ch,nd,bel,all⟩ := lift_chain x y w az step n
    refine ⟨z::r,?_,nd,ch,?_⟩
    · intro u hu
      obtain ⟨b,_,v,_,rfl⟩ := bel _ hu
      let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
      have h : x ∈ K := (Subgroup.zpowers_le.mp le_sup_left)
      exact K.mul_mem (K.pow_mem h _) (domain_sub x y h (Subgroup.zpowers_le.mp le_sup_right) v.2)
    · intro u hu
      obtain ⟨v,hv⟩ := factors x y hu
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (span (val x y v))
      obtain ⟨r,hr,l,le,rfl⟩ := all _ hb
      exact List.mem_map.mpr ⟨_,hr,by
        rw [fiber_power,← hv,val_fiber,le,eq]⟩

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Third Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

def pitch (i j : Color) : Bool := decide (j = i+1)

def back (x u : G) (b : Bool) : G := if b then x⁻¹*u else u

variable [IsMulCommutative (domain x y)]

theorem choice (i j : Color) (ne : i ≠ j) :
    ∃ h : domain x y, val x y h = 0 ∧
      back x (x^i.val) (pitch i j) = x * x^j.val * (h : G) := by
  have inv : val x y (root x y)⁻¹ = 0 := by rw [val_inv,val_cube,neg_zero]
  have keep : val x y 1 = 0 := (val_zero x y _).mpr (Subgroup.one_mem _)
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact ⟨_,inv,by simp +decide [back,root]; group⟩
  · exact ⟨_,inv,by simp +decide [back,root]; group⟩
  · exact ⟨_,keep,by simp +decide [back]⟩
  · exact (ne rfl).elim
  · exact ⟨_,inv,by simp +decide [back,root]; group⟩
  · exact ⟨_,keep,by simp +decide [back]; group⟩
  · exact ⟨_,keep,by norm_num [back,pitch,Fin.reduceAdd,pow_two]⟩
  · exact (ne rfl).elim

theorem jump_to {i j : Color} {w : Coord x y} {z : G} (ne : i ≠ j)
    (p : Place x y (i,w) z) :
    Place x y (j,w+dir x y j) (y * back x z (pitch i j)) := by
  obtain ⟨u,vu,rfl⟩ := p
  obtain ⟨h,kh,e⟩ := choice x y i j ne
  let v := pivot x y j * h * u
  refine ⟨v,?_,?_⟩
  · simp only [v,val_mul,kh,add_zero,vu,dir]
    rw [add_comm]
  · have eq : back x (x^i.val * (u:G)) (pitch i j) =
        back x (x^i.val) (pitch i j) * (u:G) := by unfold back;split <;> simp [mul_assoc]
    dsimp only
    rw [eq,e]
    simp [v,pivot,raw,mul_assoc]

def slope (c : ℕ → Color) (i : ℕ) := pitch (c i) (c (i+1))

def run (c : ℕ → Color) (z : G) : ℕ → G
  | 0 => z
  | i+1 => y * back x (run c z i) (slope c i)

def shift (c : ℕ → Color) (n : ℕ) (z : G) := run x y c z n

def entry (c : ℕ → Color) (n : ℕ) (z : G) (k i : ℕ) :=
  run x y c ((shift x y c n)^[k] z) i

variable {n : ℕ} {c : ℕ → Color} {a : ℕ → Coord x y} {g : Coord x y}

theorem places (z : G) (start : Place x y (c 0,0) z) (close : c n = c 0)
    (steps : ∀ i < n, c i ≠ c (i+1) ∧ a (i+1) = a i + dir x y (c (i+1)))
    (zero : a 0 = 0) (endp : a n = g)
    (k i : ℕ) (hi : i ≤ n) :
    Place x y (c i,k • g + a i) (entry x y c n z k i) := by
  have aux (w : G) (b : Coord x y) (p : Place x y (c 0,b) w)
      (j : ℕ) (hj : j ≤ n) :
      Place x y (c j,b + a j) (run x y c w j) := by
    induction j with
    | zero => simpa [run,zero] using p
    | succ j ih =>
      rw [run,(steps j hj).2,← add_assoc]
      exact jump_to x y (steps j hj).1 (ih (by omega))
  apply aux _ _ _ i hi
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [Function.iterate_succ_apply',succ_nsmul]
    simpa only [shift,close,endp] using aux _ _ ih n le_rfl

end
end Gillibert.Belt
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Two Gillibert.Third
noncomputable section

variable {A : Type} [AddCommGroup A] {g : A} {n : ℕ} {a : ℕ → A}
    {τ : Fin n → Fin n} {c : ℕ → Color}

abbrev Blocks (g : A) (n : ℕ) := Fin (addOrderOf g) × Fin n
def placeAt (g : A) (a : ℕ → A) (i : Blocks g n) := i.1.val • g + a i.2.val

structure Tile (d : Color → A) (c : ℕ → Color) (a : ℕ → A) (g : A) (τ : Fin n → Fin n) : Prop where
  pos : 0 < n
  close : c n = c 0
  steps : ∀ i < n, c i ≠ c (i+1) ∧ a (i+1) = a i + d (c (i+1))
  zero : a 0 = 0
  finish : a n = g
  cover : ∀ v, ∃ i : Fin n, v - a i.val ∈ AddSubgroup.zmultiples g
  wire : Wired (fun i => slope c i.val) τ Succ

structure Twice (a : ℕ → A) (g : A) (τ : Fin n → Fin n) : Prop where
  hit : ∀ i : Fin n, a (τ i).val = a i.val
  only : ∀ i j : Fin n, a j.val - a i.val ∈ AddSubgroup.zmultiples g → j = i ∨ j = τ i

theorem reach_row [Finite A] {d : Color → A} (t : Tile d c a g τ) (v : A) :
    ∃ i : Blocks g n, placeAt g a i = v := by
  obtain ⟨i,hi⟩ := t.cover v
  rw [← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff] at hi
  obtain ⟨k,hk⟩ := hi
  exact ⟨(⟨k % addOrderOf g,Nat.mod_lt _ (addOrderOf_pos _)⟩,i),by simp [placeAt,hk]⟩

theorem two_only (b : Twice a g τ) (i j : Blocks g n) (eq : placeAt g a j = placeAt g a i) :
    j = i ∨ j = (i.1,τ i.2) := by
  have m : a j.2.val - a i.2.val ∈ AddSubgroup.zmultiples g := by
    have e : a j.2.val - a i.2.val = i.1.val • g - j.1.val • g := by
      unfold placeAt at eq
      rw [sub_eq_sub_iff_add_eq_add,add_comm,eq,add_comm]
    rw [e]
    exact (AddSubgroup.zmultiples g).sub_mem
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
  have f := b.only _ _ m
  have v : a j.2.val = a i.2.val := f.elim (fun h => by rw [h]) (fun h => by rw [h,b.hit])
  unfold placeAt at eq
  rw [v,add_left_inj,nsmul_inj_mod,Nat.mod_eq_of_lt j.1.isLt,Nat.mod_eq_of_lt i.1.isLt] at eq
  exact f.imp (Prod.ext (Fin.ext eq)) (Prod.ext (Fin.ext eq))

variable {G V : Type} [Group G] {Γ : SimpleGraph V} {x y : G} {L R : G → V}
  [IsMulCommutative (domain x y)]

def reachZ (g : Coord x y) (c : ℕ → Color) (z : G) (i : Blocks g n) :=
  entry x y c n z i.1.val i.2.val

def reachR (g : Coord x y) (c : ℕ → Color) (z : G) (i : Blocks g n) :=
  back x (reachZ g c z i) (slope c i.2.val)

variable {v : ℕ → Coord x y} {h : Coord x y}

theorem fits (z : G) :
    Cut x (reachZ h c z (n:=n)) (reachR h c z) (fun i => slope c i.2.val) := by
  intro i
  cases e : slope c i.2.val <;> simp [reachR,back,e]

theorem links (z : G) (i j : Blocks h n) (s : Chain i j) :
    reachZ h c z j = y * reachR h c z i := by
  unfold reachR reachZ entry
  rcases s with ⟨e,g⟩|⟨e,g,f⟩
  · rw [← e,← (show i.2.val+1 = j.2.val from g),run]
  · rw [← e,f,run,Function.iterate_succ_apply',shift]
    exact congrArg (run x y c ((shift x y c n)^[i.1.val] z)) g.symm

theorem placed (z : G) (start : Place x y (c 0,0) z) (t : Tile (dir x y) c v h τ)
    (i : Blocks h n) :
    Place x y (c i.2.val,placeAt h v i) (reachZ h c z i) :=
  places x y z start t.close t.steps t.zero t.finish _ _ i.2.isLt.le

theorem tiled [Finite G] [Finite V] [DecidableEq V]
    (d : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (cover : ∀ a, ∃ u ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L u ∨ a = R u)
    (nx : x ≠ 1) (t : Tile (dir x y) c v h τ)
    (z : G) (start : Place x y (c 0,0) z)
    (arcs : ∀ i : Blocks h n,
      Arc x (reachR h c z) (fun a => slope c a.2.val) i (i.1,τ i.2)) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have inside (i : Blocks h n) : reachZ h c z i ∈ K := by
    obtain ⟨u,_,e⟩ := placed z start t i
    rw [e]
    exact K.mul_mem (K.pow_mem d.gen _) (domain_sub x y d.gen (Subgroup.zpowers_le.mp le_sup_right) u.2)
  refine assemble d cover nx (fits z) (fun i => ?_) ?_ arcs (links z) (repeat_wire t.pos t.wire)
  · exact fiber_inside d.gen (inside i) ((fits (h:=h) (c:=c) z).fib i).symm
  · intro u hu
    obtain ⟨a,ha⟩ := factors x y hu
    obtain ⟨i,hi⟩ := reach_row t (val x y a)
    obtain ⟨b,hb,eq⟩ := placed z start t i
    refine ⟨i,?_⟩
    rw [← (fits (h:=h) (c:=c) z).fib i,eq,← ha,fiber_power,val_fiber,hb,hi]

theorem twice_path [Finite G] [Finite V] [DecidableEq V]
    (d : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (cover : ∀ a, ∃ u ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L u ∨ a = R u)
    (nx : x ≠ 1) (t : Tile (dir x y) c v h τ) (b : Twice v h τ) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  obtain ⟨z,start⟩ := occurs x y (c 0,0)
  have eq (i j : Blocks h n) :
      fiber x (reachR h c z j) = fiber x (reachR h c z i) ↔ placeAt h v j = placeAt h v i := by
    rw [← (fits (h:=h) (c:=c) z).fib i,← (fits (h:=h) (c:=c) z).fib j]
    exact same x y (placed z start t j) (placed z start t i)
  apply tiled d cover nx t z start
  intro i
  exact pair _ _ ((eq _ _).mpr (by simp [placeAt,b.hit]))
    (fun j e => two_only b i j ((eq _ _).mp e))

end
end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third
noncomputable section

abbrev Cell := ℤ × ℤ × ℤ
variable {A : Type} [AddCommGroup A] (d : Color → A)

def value : Cell →+ A where
  toFun t := t.1 • d 0 - t.2.1 • d 2 + t.2.2 • total d
  map_zero' := by simp
  map_add' a b := by simp [add_smul]; abel

theorem onto (h : Rotates d) : Function.Surjective (value d) := by
  apply AddMonoidHom.range_eq_top.mp
  apply h.spans
  intro i
  fin_cases i
  · exact ⟨(1,0,0),by simp [value]⟩
  · exact ⟨(-1,1,1),by simp [value,total]⟩
  · exact ⟨(0,-1,0),by simp [value]⟩

def advance (w : ℕ) (u : Cell) (i : Color) : Cell :=
  if i = 0 then (u.1+1,u.2.1,u.2.2)
  else if i = 1 then (u.1-1,u.2.1+1,(u.2.2+1)%w)
  else (u.1,u.2.1-1,u.2.2)

theorem advance_value {w : ℕ} (period : w • total d = 0) (u : Cell) (i : Color) :
    value d (advance w u i) = value d u + d i := by
  have red (k : ℤ) : (k % w : ℤ) • total d = k • total d := by
    conv => rhs; arg 1; rw [← Int.emod_add_mul_ediv k w]
    rw [add_smul,Int.mul_comm,mul_smul,natCast_zsmul,period,smul_zero,add_zero]
  fin_cases i <;> simp [advance,value,red,add_smul,sub_smul] <;> unfold total <;> abel

def Index (g : A) (key : Cell → ℕ) : Prop :=
  ∀ a b, value d a - value d b ∈ AddSubgroup.zmultiples g ↔ key a = key b

variable {n m : ℕ} {a : ℕ → Cell} {c : ℕ → Color} {g : A}
  {τ : Fin n → Fin n} {key : Cell → ℕ}

theorem chart {w : ℕ} (period : w • total d = 0) (h : Rotates d)
    (q : Index d g key) (bound : ∀ t, key t < m) (decode : Fin m → Fin n)
    (full : ∀ r : Fin m, key (a (decode r).val) = r.val)
    (pos : 0 < n) (close : c n = c 0)
    (steps : ∀ i : Fin n, c i.val ≠ c (i.val+1) ∧ a (i.val+1) = advance w (a i.val) (c (i.val+1)))
    (zero : a 0 = 0) (finish : value d (a n) = g)
    (wire : Wired (fun i => slope c i.val) τ Succ) :
    Tile d c (value d ∘ a) g τ := by
  refine ⟨pos,close,?_,by simp [zero],finish,?_,wire⟩
  · intro j hj
    obtain ⟨v,e⟩ := steps ⟨j,hj⟩
    exact ⟨v,(congrArg (value d) e).trans (advance_value d period _ _)⟩
  · intro v
    obtain ⟨t,rfl⟩ := onto d h v
    exact ⟨decode ⟨_,bound t⟩,(q _ _).mpr (full ⟨_,bound t⟩).symm⟩

theorem duplicate (q : Index d g key) (decode : ℕ → Fin n)
    (facts : ∀ i : Fin n, a (τ i).val = a i.val ∧ τ (τ i) = i ∧
      (decode (key (a i.val)) = i ∨ decode (key (a i.val)) = τ i)) :
    Twice (value d ∘ a) g τ := by
  refine ⟨fun i => congrArg (value d) (facts i).1,?_⟩
  intro i j m
  have e := (q _ _).mp m
  have f := (facts j).2.2
  rw [e] at f
  rcases (facts i).2.2 with r|r <;> rw [r] at f
  · rcases f with rfl|v
    · exact .inl rfl
    · exact .inr (by rw [v,(facts j).2.1])
  · rcases f with v|v
    · exact .inr v.symm
    · exact .inl (by rw [← (facts j).2.1,← v,(facts i).2.1])

end
def key27 (t : Cell) : ℕ := (t.1%3 + t.2.1%3*3 + t.2.2%3*9).toNat
theorem key27_bound (t : Cell) : key27 t < 27 := by unfold key27; omega

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt.Cube
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 1, 1), (1, 0, 1), (2, 0, 1), (1, 1, 2), (1, 0, 2), (2, 0, 2), (2, -1, 2), (1, 0, 0), (2, 0, 0), (1, 1, 1), (2, 1, 1), (2, 0, 1), (3, 0, 1), (2, 1, 2), (3, 1, 2), (2, 2, 0), (2, 1, 0), (3, 1, 0), (2, 2, 1), (2, 1, 1), (1, 2, 2), (1, 1, 2), (0, 2, 0), (1, 2, 0), (1, 1, 0), (0, 2, 1), (1, 2, 1), (0, 3, 2), (0, 2, 2), (1, 2, 2), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 2, 1, 0, 2, 1, 0, 1, 2, 0, 1].getD (i) 1

def mate (i : Fin 33) : Fin 33 :=
  [0, 10, 2, 12, 4, 14, 24, 7, 8, 9, 1, 11, 3, 22, 5, 15, 16, 17, 18, 19, 20, 21, 13, 32, 6, 25, 26, 27, 28, 29, 30, 31, 23].getD (i.val) 0

def decode (i : ℕ) : Fin 33 :=
  [0, 10, 11, 20, 27, 19, 25, 26, 18, 15, 4, 14, 2, 12, 22, 28, 29, 21, 30, 7, 8, 17, 24, 16, 31, 32, 9].getD (i) 0

def rank (i : Port 33) : ℕ :=
  [0, 1, 2, 57, 58, 59, 60, 52, 51, 50, 49, 30, 29, 10, 9, 8, 7, 6, 5, 4, 3, 56, 55, 54, 53, 61, 62, 32, 31, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 63, 64, 27, 28, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 65].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 33) : Port 33 :=
  [(32, true), (0, false), (0, true), (10, true), (1, true), (2, false), (2, true), (4, false), (4, true), (5, false), (14, true), (6, false), (24, false), (7, false), (7, true), (8, false), (8, true), (9, false), (9, true), (10, false), (1, false), (11, false), (11, true), (12, false), (3, true), (3, false), (12, true), (14, false), (5, true), (15, false), (15, true), (16, false), (16, true), (17, false), (17, true), (18, false), (18, true), (19, false), (19, true), (20, false), (20, true), (21, false), (21, true), (22, false), (13, true), (13, false), (22, true), (32, false), (23, true), (6, true), (24, true), (25, false), (25, true), (26, false), (26, true), (27, false), (27, true), (28, false), (28, true), (29, false), (29, true), (30, false), (30, true), (31, false), (31, true), (23, false)].getD (2*i.1.val + i.2.toNat) (32, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide

theorem steps : ∀ i : Fin 33,
    ink i.val ≠ ink (i.val+1) ∧ cells (i.val+1) = advance 3 (cells i.val) (ink (i.val+1)) := by
  decide

theorem full : ∀ r : Fin 27, key27 (cells (decode r.val).val) = r.val := by
  decide

theorem dup : ∀ i : Fin 33, cells (mate i).val = cells i.val ∧ mate (mate i) = i ∧
    (decode (key27 (cells i.val)) = i ∨ decode (key27 (cells i.val)) = mate i) := by
  decide

variable {A : Type} [AddCommGroup A] (d : Color → A) {g : A}

theorem tile (period : 3 • total d = 0) (h : Rotates d)
    (q : Index d g key27) (finish : value d (0, 3, 0) = g) :
    Tile d ink (value d ∘ cells) g mate := by
  refine chart d period h q key27_bound (fun i : Fin 27 => decode i.val)
    full (by decide) (by decide) steps (by decide) ?_ wire
  exact finish

theorem twice (q : Index d g key27) :
    Twice (value d ∘ cells) g mate := by
  apply duplicate d q decode
  exact dup

end Gillibert.Belt.Cube
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third
noncomputable section

variable {A : Type} [AddCommGroup A]

def stride (d : Color → A) := -((3:ℤ) • d 2)
def project (d : Color → A) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (stride d))

variable (d : Color → A)

theorem vanish (v : A) : project d v = 0 ↔ v ∈ AddSubgroup.zmultiples (stride d) :=
  QuotientAddGroup.eq_zero_iff _

theorem vanish2 : (3:ℤ) • project d (d 2) = 0 := by
  rw [← map_zsmul,vanish]
  simpa only [stride,neg_neg] using (AddSubgroup.zmultiples (stride d)).neg_mem
    (AddSubgroup.mem_zmultiples (stride d))

theorem move {f : A →+ A} (e : f (d 2) = d 0)
    (first : (3:ℤ) • project d (d 0) = 0)
    {v : A} (hv : project d v = 0) : project d (f v) = 0 := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ((vanish d _).mp hv)
  rw [map_zsmul,map_zsmul]
  have F : f (stride d) = -((3:ℤ) • d 0) := by rw [stride,map_neg,map_zsmul,e]
  rw [F,map_neg,map_zsmul,first,neg_zero,smul_zero]

theorem mod3 {u : A} (zero : (3:ℤ) • u = 0) (k : ℤ) :
    k • u = (k%3) • u := by
  conv => lhs; arg 1; rw [← Int.emod_add_mul_ediv k 3]
  rw [add_smul,Int.mul_comm,mul_smul,zero,smul_zero,add_zero]

theorem test {u : A} (zero : (3:ℤ) • u = 0) (ne : u ≠ 0) (k : ℤ) :
    k • u = 0 ↔ k%3 = 0 := by
  rw [mod3 zero k]
  have lt := Int.emod_lt_of_pos k (by decide : (0:ℤ)<3)
  have nn := Int.emod_nonneg k (by decide : (3:ℤ)≠0)
  interval_cases t : k%3
  · simp
  · simp [ne]
  · have e : (2:ℤ) • u = -u := by
      rw [eq_neg_iff_add_eq_zero,← add_one_zsmul]
      exact zero
    simp [e,ne]

theorem independent (h : Rotates d) (period : 3 • total d = 0)
    (first : (3:ℤ) • project d (d 0) = 0)
    (nz : project d (total d) ≠ 0)
    (i j k : ℤ) (rel : project d (i • d 0 - j • d 2 + k • total d) = 0) :
    i % 3 = 0 ∧ j % 3 = 0 ∧ k % 3 = 0 := by
  have zero : (3:ℤ) • project d (total d) = 0 := by
    rw [← map_zsmul, show (3:ℤ) = ((3:ℕ):ℤ) from rfl,natCast_zsmul,period,map_zero]
  obtain ⟨f,e0,e1,e2⟩ := h.turn
  have es : f (total d) = total d := by simp [total,e0,e1,e2];abel
  have r1 := move d e2 first rel
  simp only [map_add,map_sub,map_zsmul,e0,e2,es] at r1
  have r2 : i • project d (d 2) - j • project d (d 1) + k • project d (total d) = 0 := by
    have z := move d e2 first (v:=i • d 1 - j • d 0 + k • total d)
      (by simp only [map_add,map_sub,map_zsmul]; exact r1)
    simpa only [map_add,map_sub,map_zsmul,e0,e1,es] using z
  simp only [map_add,map_sub,map_zsmul] at rel
  have ij : (i-j)%3 = 0 := by
    apply (test zero nz _).mp
    have z := congrArg (k • ·) zero
    rw [smul_zero,smul_comm] at z
    calc
      _ = (i • project d (d 0) - j • project d (d 2) + k • project d (total d)) +
          (i • project d (d 1) - j • project d (d 0) + k • project d (total d)) +
          (i • project d (d 2) - j • project d (d 1) + k • project d (total d)) -
          (3:ℤ) • k • project d (total d) := by
            simp only [total,map_add,sub_smul,smul_add]; abel
      _ = 0 := by rw [rel,r1,r2,z];simp
  have swap {u : A ⧸ AddSubgroup.zmultiples (stride d)} (e : (3:ℤ) • u = 0) : j • u = i • u := by
    rw [mod3 e j,mod3 e i,show j%3=i%3 by omega]
  rw [swap (vanish2 d)] at rel
  rw [swap first] at r1
  have ii : i%3=0 := by
    apply (test zero nz _).mp
    have z := congrArg (i • ·) first
    rw [smul_zero,smul_comm] at z
    calc
      _ = (i • project d (d 1) - i • project d (d 0) + k • project d (total d)) -
          (i • project d (d 0) - i • project d (d 2) + k • project d (total d)) +
          (3:ℤ) • i • project d (d 0) := by simp only [total,map_add,smul_add];abel
      _ = 0 := by rw [r1,rel,z];simp
  refine ⟨ii,by omega,(test zero nz _).mp ?_⟩
  simpa only [mod3 first i,mod3 (vanish2 d) i,ii,zero_smul,sub_zero,zero_add] using rel

theorem cube_index (h : Rotates d) (period : 3 • total d = 0)
    (first : (3:ℤ) • project d (d 0) = 0)
    (nz : project d (total d) ≠ 0) :
    Index d (stride d) key27 := by
  intro u v
  rw [← map_sub,← vanish]
  change project d ((u.1-v.1) • d 0 - (u.2.1-v.2.1) • d 2 + (u.2.2-v.2.2) • total d) = 0 ↔ _
  have aux : key27 u = key27 v ↔ (u.1-v.1)%3 = 0 ∧ (u.2.1-v.2.1)%3 = 0 ∧
      (u.2.2-v.2.2)%3 = 0 := by unfold key27; omega
  rw [aux]
  refine ⟨independent d h period first nz _ _ _,?_⟩
  rintro ⟨a,b,c⟩
  have zero : (3:ℤ) • project d (total d) = 0 := by
    rw [← map_zsmul, show (3:ℤ) = ((3:ℕ):ℤ) from rfl,natCast_zsmul,period,map_zero]
  rw [map_add,map_sub,map_zsmul,map_zsmul,map_zsmul,mod3 first,mod3 (vanish2 d),
    mod3 zero,a,b,c];simp

end
end Gillibert.Belt
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem signs (k : ℕ) :
    Spell d (3*(k+3)) ((k+3) • total d + (d 0 - d 2) - d 0) ∧
    Spell d (3*(k+3)) ((k+3) • total d - (d 0 - d 2) - d 0) := by
  induction k with
  | zero =>
    constructor
    · refine ⟨[2,0,1,0,1,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
    · refine ⟨[2,1,2,1,2,0,1,2],⟨rfl,rfl,by decide⟩,rfl,?_⟩
      simp [cost,total]
      abel
  | succ k h =>
    constructor
    · convert extend d h.1 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel
    · convert extend d h.2 using 1
      · omega
      · rw [show k.succ+3=k+3+1 by omega,succ_nsmul]; abel

theorem basis (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : d 0 - d 2 ∈ H) :
    base d ≤ H := by
  rw [base,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=d 1-d 2 by simpa using hx) with rfl|rfl
  · exact f
  · exact (show d 1 - d 2 ∈ H by
      convert H.sub_mem g f using 1; abel)

def small : AddSubgroup A := AddSubgroup.closure {d 0 - d 1,3 • (d 0 - d 2)}

theorem small_le (H : AddSubgroup A) (f : d 0 - d 1 ∈ H) (g : 3 • (d 0 - d 2) ∈ H) :
    small d ≤ H := by
  rw [small,AddSubgroup.closure_le]
  intro x hx
  rcases (show x=d 0-d 1 ∨ x=3 • (d 0 - d 2) by simpa using hx) with rfl|rfl
  · exact f
  · exact g

theorem residues {t : A} (h : t ∈ base d) :
    t ∈ small d ∨ t - (d 0 - d 2) ∈ small d ∨ t + (d 0 - d 2) ∈ small d := by
  let e := d 0 - d 2
  let M := small d
  have g : 3 • e ∈ M := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let H : AddSubgroup A := {
    carrier := {x | x ∈ M ∨ x-e ∈ M ∨ x+e ∈ M}
    zero_mem' := .inl M.zero_mem
    neg_mem' := by
      rintro x (a|a|a)
      · exact .inl (M.neg_mem a)
      · right; right
        convert M.neg_mem a using 1; abel
      · right; left
        convert M.neg_mem a using 1; abel
    add_mem' := by
      rintro x y (a|a|a) (b|b|b)
      · exact .inl (M.add_mem a b)
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem (M.add_mem a b) g using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; right
        convert M.add_mem a b using 1; abel
      · left
        convert M.add_mem a b using 1; abel
      · right; left
        convert M.sub_mem (M.add_mem a b) g using 1; abel }
  have le : base d ≤ H :=
    basis d H (.inl (AddSubgroup.subset_closure (Set.mem_insert _ _)))
      (.inr (.inl (show e - e ∈ M by rw [sub_self]; exact M.zero_mem)))
  exact le h

def Able (u : A) := ∀ H : AddSubgroup A, u ∈ H → d 0 - d 1 ∈ H → base d ≤ H

theorem viable {t : A} (h : t ∈ base d) (low : 3 • t = 0) :
    Able d (t + (d 0 - d 2)) ∨ Able d (t - (d 0 - d 2)) := by
  let e := d 0 - d 2
  rcases residues d h with z|z|z
  · left
    intro H a f
    have le : small d ≤ H := small_le d H f (by simpa [smul_add,low] using H.nsmul_mem a 3)
    refine basis d H f ?_
    convert H.sub_mem a (le z) using 1; abel
  · left
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_add,low,e] using H.nsmul_mem a 3
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem a (le z)) using 1
    unfold e; abel
  · right
    intro H a f
    have g : 3 • e ∈ H := by simpa [smul_sub,low,e] using H.neg_mem (H.nsmul_mem a 3)
    have le := small_le d H f g
    refine basis d H f ?_
    convert H.sub_mem g (H.sub_mem (le z) a) using 1
    unfold e; abel

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem at_base (k : ℕ) (e : width d = 3*k) : k • total d ∈ base d := by
  rw [← kill,map_nsmul,total,map_add,map_add,equal d 1,equal d 2]
  have z : (3*k) • layer d (d 0) = 0 := by
    rw [← e,width,addOrderOf_nsmul_eq_zero]
  rw [Nat.mul_comm,mul_smul] at z
  convert z using 1
  abel

theorem from_able [Finite A] (h : Rotates d) {u : A}
    (p : Spell d (width d) (u-d 0)) (gen : Able d u) : Trace d := by
  obtain ⟨l,g,e,price⟩ := p
  have inside (i : Color) : cost d l + d i ∈ base d := by
    rw [← kill,map_add,residue_cost,equal d i,← succ_nsmul,e,width,addOrderOf_nsmul_eq_zero]
  obtain ⟨r,n,c,m⟩ := march (base d) _ _ (inside 0) (inside 1) (by
    intro H a b
    apply gen
    · simpa only [price,sub_add_cancel] using a
    · simpa using H.sub_mem a b)
  exact following d h g e (r := r) ⟨n,c,m⟩

theorem long_threes [Finite A] (h : Rotates d) (k : ℕ) (e : width d = 3*(k+3)) :
    Trace d := by
  have t := period_sum d h
  rw [e,mul_smul] at t
  obtain ⟨p,q⟩ := signs d k
  rw [← e] at p q
  exact (viable d (at_base d _ e) t).elim (from_able d h p) (from_able d h q)

theorem trace [Finite A] (h : Rotates d) (ok : width d = 2 ∨ width d = 5 ∨ 7 ≤ width d) :
    Trace d := by
  by_cases r : rules (width d)
  · exact order d h r
  unfold rules at r
  exact long_threes d h (width d / 3 - 3) (by omega)


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G)

theorem core (out : x ∉ domain x y) (u : domain x y)
    (h : (u:G) ∈ Subgroup.zpowers x) : (u:G) ∈ inner x y := by
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = (u:G) := by
    rw [← e,← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ domain x y := (domain x y).zpow_mem (cube x y) _
  have j : x ^ (k % 3) ∈ domain x y :=
    ((domain x y).mul_mem_cancel_right i).mp (E.symm ▸ u.2)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := (domain x y).mul_mem (cube x y) ((domain x y).inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  rw [← E]
  exact (inner x y).zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _

variable [IsMulCommutative (domain x y)]

theorem in_base (a : domain x y) (h : (a:G) ∈ inner x y) :
    val x y a ∈ base (dir x y) := by
  have aux (b : G) (hb : b ∈ inner x y) :
      ∀ k : b ∈ domain x y, val x y ⟨b,k⟩ ∈ base (dir x y) := by
    induction hb using Subgroup.closure_induction with
    | mem b m =>
      intro k
      rcases (show b = x^3 ∨ b = raw x y 0 * (raw x y 1)⁻¹ ∨
          b = raw x y 1 * (raw x y 2)⁻¹ from m) with rfl|rfl|rfl
      · change val x y (root x y) ∈ _
        rw [val_cube]; exact AddSubgroup.zero_mem _
      · change val x y (pivot x y 0 * (pivot x y 1)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert _ _)
      · change val x y (pivot x y 1 * (pivot x y 2)⁻¹) ∈ _
        rw [val_mul,val_inv,← sub_eq_add_neg]
        exact AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    | one =>
      intro k
      rw [(val_zero x y ⟨1,k⟩).mpr (Subgroup.one_mem _)]
      exact AddSubgroup.zero_mem _
    | mul a b ha hb ia ib =>
      intro k
      have sub : inner x y ≤ domain x y := by
        rw [inner,Subgroup.closure_le]
        rintro t (rfl|rfl|rfl)
        · exact cube x y
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
        · exact (domain x y).mul_mem (inside _ _ _) ((domain x y).inv_mem (inside _ _ _))
      change val x y (⟨a,sub ha⟩ * ⟨b,sub hb⟩) ∈ _
      rw [val_mul]
      exact AddSubgroup.add_mem _ (ia _) (ib _)
    | inv a _ ia =>
      intro k
      have ka := (domain x y).inv_mem_iff.mp k
      change val x y (⟨a,ka⟩⁻¹) ∈ _
      rw [val_inv]
      exact AddSubgroup.neg_mem _ (ia _)
  exact aux a h a.2

theorem from_base (out : x ∉ domain x y) (a : domain x y)
    (m : val x y a ∈ base (dir x y)) : (a:G) ∈ inner x y := by
  let L : AddSubgroup (Coord x y) := {
    carrier := {t | ∃ b : domain x y, (b:G) ∈ inner x y ∧ val x y b = t}
    zero_mem' := ⟨1,(inner x y).one_mem,(val_zero x y _).mpr (Subgroup.one_mem _)⟩
    add_mem' := by
      rintro _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
      exact ⟨b*c,(inner x y).mul_mem hb hc,val_mul _ _ _ _⟩
    neg_mem' := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨b⁻¹,(inner x y).inv_mem hb,val_inv _ _ _⟩ }
  have le : base (dir x y) ≤ L := by
    rw [base,AddSubgroup.closure_le]
    intro t h
    rcases (show t = dir x y 0 - dir x y 1 ∨ t = dir x y 1 - dir x y 2 from h) with rfl|rfl
    · exact ⟨pivot x y 0 * (pivot x y 1)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
    · exact ⟨pivot x y 1 * (pivot x y 2)⁻¹,Subgroup.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),by rw [val_mul,val_inv,sub_eq_add_neg];rfl⟩
  obtain ⟨b,hb,e⟩ := le m
  have inside := core x y out (a*b⁻¹) ((val_zero x y _).mp (by rw [val_mul,val_inv,e,add_neg_cancel]))
  simpa using (inner x y).mul_mem inside hb

theorem measure (out : x ∉ domain x y) (k : ℕ) :
    width (dir x y) ∣ k ↔ (y*x)^k ∈ inner x y := by
  have e : val x y (pivot x y 0 ^ k) = k • dir x y 0 := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]; rfl
  rw [width,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,kill,← e]
  have eq : ((pivot x y 0 ^ k : domain x y) : G) = (y*x)^k := by
    rw [Subgroup.coe_pow]; simp [pivot,raw_zero]
  rw [← eq]
  exact ⟨from_base x y out _,in_base x y _⟩

end
end Gillibert.Third
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G]

def Wide (x y : G) : Prop :=
  y*x ∉ inner x y ∧
  ((y*x)^2 ∈ inner x y ∨ ((y*x)^4 ∉ inner x y ∧ (y*x)^6 ∉ inner x y))

theorem enough (x y : G) [IsMulCommutative (domain x y)] (out : x ∉ domain x y)
    (wide : Wide x y) : Trace (dir x y) := by
  apply trace _ (rotates x y)
  have f := measure x y out
  have pos : 0 < width (dir x y) := addOrderOf_pos _
  have bad : ¬ width (dir x y) ∣ 1 := fun h =>
    wide.1 (by simpa only [pow_one] using (f 1).mp h)
  rcases wide.2 with m|⟨m,n⟩
  · have le := Nat.le_of_dvd (by decide : 0 < 2) ((f 2).mpr m)
    have ne : width (dir x y) ≠ 1 := fun e => bad (e.symm ▸ dvd_refl _)
    omega
  · have a : width (dir x y) ≠ 1 := fun e => bad (by rw [e])
    have b : width (dir x y) ≠ 3 := fun e => n ((f 6).mp (by rw [e];decide))
    have c : width (dir x y) ≠ 4 := fun e => m ((f 4).mp (by rw [e]))
    have d : width (dir x y) ≠ 6 := fun e => n ((f 6).mp (by rw [e]))
    omega

variable {S : Set G} {s t : S} {a b : G}

omit [Finite G] in
theorem present (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b) :
    DoubleCycle (gGraph G S) (kernelPair a b) (point s) (point t) (a*b⁻¹) (a⁻¹*b) ∧
    ∀ v, ∃ z ∈ kernelPair a b, v = point s z ∨ v = point t z := by
  let K := kernelPair a b
  have tr := p.transversal hc out
  have d : DoubleCycle (gGraph G S) K (point s) (point t) (a*b⁻¹) (a⁻¹*b) := by
    refine ⟨fun _ hi _ hj => tr.unique s hi hj,fun _ hi _ hj => tr.unique t hi hj,
      fun _ _ e => p.ne (congrArg Sigma.fst e),fun z _ => adj_pt _ _ _ p.ne,
      ?_,?_,left_step⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    · intro z _
      rw [Core.adj_product,p.left,p.right,mul_inv_cancel_right]
      exact ⟨p.ne.symm,a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
  refine ⟨d,?_⟩
  intro v
  obtain ⟨z,hz⟩ := pt_covers v
  obtain ⟨k,hk,e⟩ := tr.cover v.1 z
  have ev := hz.symm.trans e.symm
  refine ⟨k,hk,?_⟩
  rcases p.all v.1 with h|h
  · exact .inl (h ▸ ev)
  · exact .inr (h ▸ ev)

/-- A Hamilton path from a large cyclic quotient of the abelian part of the transversal. -/
theorem path (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (ab : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)))
    (proper : a*b⁻¹ ∉ domain (a*b⁻¹) (a⁻¹*b))
    (wide : Wide (a*b⁻¹) (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ (enough _ _ proper wide)
  exact d.path all w inside nd ch span


end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] {K : Subgroup G} {Γ : SimpleGraph V} {x y : G}
    {L R : G → V}

structure Row (Γ : SimpleGraph V) (l r : List V) (s t u v : V) (P : V → Prop) : Prop where
  left : l.IsChain Γ.Adj
  right : r.IsChain Γ.Adj
  both : (l ++ r).Nodup
  start : l.head? = some s
  last : l.getLast? = some t
  start' : r.head? = some u
  last' : r.getLast? = some v
  span : ∀ a, a ∈ l ++ r ↔ P a

variable [Finite G] (D : DoubleCycle Γ K L R x y)
include D

theorem single_row {u z : G} (hz : z ∈ K) (same : fiber x u = fiber x z) :
    ∃ l r, Row Γ l r (L z) (L u) (R (x⁻¹*z)) (R u) (FiberPair L R x z) := by
  let a := fun i : ℕ => x^i*z
  let n := orderOf x
  have pos := orderOf_pos x
  let p := fun i : ℕ => [L (a i),R (a i)]
  let w := List.range n
  have inside (i : ℕ) : a i ∈ K := K.mul_mem (K.pow_mem D.gen _) hz
  have inj : Function.Injective (fun i : Fin n => a i) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := x) (show i.val < _ from i.isLt)
      (show j.val < _ from j.isLt) (mul_right_cancel e))
  have nd : (w.flatMap p).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [p,D.disj], List.pairwise_lt_range.imp_of_mem ?_⟩
    intro i j hi hj hij
    have ne : a i ≠ a j := fun e => (ne_of_lt hij)
      (congrArg Fin.val (inj (a₁ := ⟨i,List.mem_range.mp hi⟩) (a₂ := ⟨j,List.mem_range.mp hj⟩) e))
    have l : L (a i) ≠ L (a j) := fun h => ne (D.left (inside _) (inside _) h)
    have r : R (a i) ≠ R (a j) := fun h => ne (D.right (inside _) (inside _) h)
    apply List.disjoint_left.mpr
    intro b hb he
    rcases (show b = L (a i) ∨ b = R (a i) by simpa [p] using hb) with rfl|rfl
    · simp [p,l,D.disj] at he
    · simp [p,r,Ne.symm (D.disj _ _)] at he
  have aux (q : List ℕ) (ch : q.IsChain (fun i j => Γ.Adj (R (a i)) (L (a j)))) :
      (q.flatMap p).IsChain Γ.Adj := by
    induction q with
    | nil => simp
    | cons i q ih =>
      rw [List.flatMap_cons]
      change (L (a i) :: R (a i) :: q.flatMap p).IsChain Γ.Adj
      refine List.isChain_cons_cons.mpr ⟨D.base _ (inside _),?_⟩
      cases q with
      | nil => simp
      | cons j q => exact List.isChain_cons_cons.mpr ⟨ch.rel,ih ch.of_cons⟩
  have ch : (w.flatMap p).IsChain Γ.Adj := by
    apply aux
    apply (List.isChain_range _ n).mpr
    intro i _
    simpa only [a,pow_succ',mul_assoc] using D.step _ (inside i)
  have span (b : V) : b ∈ w.flatMap p ↔ FiberPair L R x z b := by
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp h
      exact ⟨a i,fiber_power _ _ _,by simpa [p] using e⟩
    · rintro ⟨v,hv,e⟩
      obtain ⟨i,rfl⟩ := fiber_surj _ _ _ hv
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,by simpa [p,a] using e⟩
  have start : (w.flatMap p).head? = some (L z) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold w n
    rw [hm,List.range_succ_eq_map]
    simp [p,a]
  have stop : (w.flatMap p).getLast? = some (R (x⁻¹*z)) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have em : x^m = x⁻¹ := by
      apply (inv_eq_of_mul_eq_one_right ?_).symm
      rw [← pow_succ',← Nat.succ_eq_add_one,← hm,pow_orderOf_eq_one]
    unfold w n
    rw [hm,List.range_succ,List.flatMap_append,List.getLast?_append]
    simp [p,a,em]
  obtain ⟨i,hi⟩ := fiber_surj _ _ _ same
  obtain ⟨l,r,hr⟩ := List.append_of_mem (show i.val ∈ w from List.mem_range.mpr i.isLt)
  let A := l.flatMap p ++ [L u]
  let B := R u :: r.flatMap p
  have eq : w.flatMap p = A ++ B := by
    have e : p i.val = [L u,R u] := by simp [p,a,hi]
    rw [hr,List.flatMap_append,List.flatMap_cons,e]
    simp [A,B]
  rw [eq] at nd ch start stop
  have nh : A.head? ≠ none := by simp [A]
  have nt : B.getLast? ≠ none := by simp [B]
  have hh : ∀ a b : Option V, a ≠ none → a.or b = a := by
    rintro (_|a) b h
    · exact (h rfl).elim
    · rfl
  rw [List.head?_append,hh _ _ nh] at start
  rw [List.getLast?_append,hh _ _ nt] at stop
  have link := List.isChain_append.mp ch
  refine ⟨A,B.reverse,link.1,?_,?_,start,?_,?_,?_,?_⟩
  · rw [List.isChain_reverse]
    exact link.2.1.imp (fun _ _ h => h.symm)
  · simpa only [List.nodup_append,List.nodup_reverse,List.mem_reverse] using nd
  · simp [A,List.getLast?_append]
  · simpa using stop
  · simp [B]
  · intro b
    simpa [eq] using span b

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] {g : A}

def Fills (g : A) := ∀ w : A, ∃ i : ℕ, i • g = w

namespace Fills
variable (h : Fills g)
include h

theorem bounded (w : A) : ∃ i : ℕ, i < addOrderOf g ∧ i • g = w := by
  obtain ⟨i,rfl⟩ := h w
  exact ⟨i % addOrderOf g,Nat.mod_lt _ (addOrderOf_pos _),by simp⟩

def index (w : A) : ℕ := (h.bounded w).choose

theorem pos (w : A) : h.index w < addOrderOf g := (h.bounded w).choose_spec.1
theorem hit (w : A) : h.index w • g = w := (h.bounded w).choose_spec.2

theorem step (w : A) (nz : w+g ≠ 0) : h.index (w+g) = h.index w + 1 := by
  have eq : h.index (w+g) • g = (h.index w + 1) • g := by rw [succ_nsmul,h.hit,h.hit]
  have lt : h.index w + 1 < addOrderOf g := by
    have le := h.pos w
    have e : h.index w + 1 ≠ addOrderOf g := fun e => nz (by
      rw [← h.hit (w+g),eq,e,addOrderOf_nsmul_eq_zero])
    omega
  rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (h.pos _),Nat.mod_eq_of_lt lt] at eq

theorem tour : ∃ r : List A, r.Nodup ∧ (∀ w, w ∈ r) ∧
    r.IsChain (fun w z => z = w + g ∧ z ≠ 0) := by
  refine ⟨(List.range (addOrderOf g)).map (fun i => i • g),?_,?_,?_⟩
  · apply List.nodup_range.map_on
    intro i hi j hj eq
    rwa [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)] at eq
  · exact fun w => List.mem_map.mpr ⟨h.index w,List.mem_range.mpr (h.pos w),h.hit w⟩
  · rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i hi
    refine ⟨succ_nsmul _ _,?_⟩
    intro n
    have := Nat.le_of_dvd (Nat.succ_pos _) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr n)
    omega

end Fills

variable {V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
include rows sep
omit [AddCommGroup A] [Finite A] in
theorem different {a b : A} {z : V} (ha : z ∈ l a) (hb : z ∈ r b) : False := by
  have e := sep a b z ((rows a).span z |>.mp (List.mem_append_left _ ha))
    ((rows b).span z |>.mp (List.mem_append_right _ hb))
  subst b
  exact (List.nodup_append.mp (rows a).both).2.2 z ha z hb rfl

omit [AddCommGroup A] [Finite A] in
theorem pieces_unique (p : A → A) (inj : Function.Injective p)
    (w : List A) (nd : w.Nodup) :
    (w.flatMap (fun a => l a ++ r (p a))).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp (rows a).both).1,
      (List.nodup_append.mp (rows (p a)).both).2.1,fun z hz c hc e =>
        different rows sep hz (e.symm ▸ hc)⟩
  · apply nd.imp_of_mem
    intro a b _ _ ne
    apply List.disjoint_left.mpr
    intro z h k
    rcases List.mem_append.mp h with ha|ha <;> rcases List.mem_append.mp k with hb|hb
    · exact ne (sep a b z (((rows a).span z).mp (List.mem_append_left _ ha))
        (((rows b).span z).mp (List.mem_append_left _ hb)))
    · exact different rows sep ha hb
    · exact different rows sep hb ha
    · exact ne (inj (sep _ _ z (((rows (p a)).span z).mp (List.mem_append_right _ ha))
        (((rows (p b)).span z).mp (List.mem_append_right _ hb))))

end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
variable {A V : Type} {Γ : SimpleGraph V} {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem order_parts {w : List A} {rel : A → A → Prop} (order : w.IsChain rel)
    (lists : A → List V) (chains : ∀ a, (lists a).IsChain Γ.Adj)
    (start stop : A → V) (first : ∀ a, (lists a).head? = some (start a))
    (last : ∀ a, (lists a).getLast? = some (stop a))
    (connect : ∀ a b, rel a b → Γ.Adj (stop a) (start b)) :
    (w.flatMap lists).IsChain Γ.Adj := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons]
    apply (chains a).append (ih order.of_cons)
    intro x hx y hy
    rw [last,Option.mem_def,Option.some.injEq] at hx
    subst x
    cases w with
    | nil => simp at hy
    | cons b w =>
      rw [List.flatMap_cons,List.head?_append,first] at hy
      have e : start b = y := Option.some.inj hy
      exact e ▸ connect a b order.rel

variable [AddCommGroup A] [Finite A] [DecidableEq V]
theorem connect {g : A} (gen : Fills g)
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b) (cover : ∀ z, ∃ a, P a z)
    (p : A ≃ A) (first : ∀ a, Γ.Adj (t a) (u (p a)))
    (second : ∀ a, a+g ≠ 0 → Γ.Adj (v (p a)) (s (a+g))) :
    ∃ (x y : V) (q : Γ.Walk x y), q.IsHamiltonian := by
  obtain ⟨w,nd,all,ch⟩ := gen.tour
  let lists := fun a => l a ++ r (p a)
  have chains (a) : (lists a).IsChain Γ.Adj := by
    apply (rows a).left.append (rows (p a)).right
    simpa [(rows a).last,(rows (p a)).start'] using first a
  have line : (w.flatMap lists).IsChain Γ.Adj := by
    apply order_parts ch lists chains s (fun a => v (p a))
    · intro a
      rw [show lists a = _ from rfl, List.head?_append,(rows a).start]
      rfl
    · intro a
      dsimp only [lists]
      rw [List.getLast?_append,(rows (p a)).last']
      rfl
    · rintro a b ⟨rfl,z⟩
      exact second _ z
  have span (z : V) : z ∈ w.flatMap lists := by
    obtain ⟨a,ha⟩ := cover z
    rcases List.mem_append.mp (((rows a).span z).mpr ha) with z|z
    · exact List.mem_flatMap.mpr ⟨a,all _,List.mem_append_left _ z⟩
    · exact List.mem_flatMap.mpr ⟨p.symm a,all _,List.mem_append_right _ (by simpa using z)⟩
  exact path_of_order _ (List.ne_nil_of_mem (span (s 0))) line
    (pieces_unique rows sep p p.injective w nd) span

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
namespace Cuts
variable {G : Type} [Group G] (x y : G)

def delta : domain x y := pivot x y 2 * (root x y)⁻¹ * pivot x y 0

theorem delta_mul : x^2 * (delta x y : G) = y * (y*x) := by
  simp [delta,root,pivot,raw]
  group

variable [IsMulCommutative (domain x y)]

theorem delta_value : val x y (delta x y) = dir x y 2 + dir x y 0 := by
  rw [delta,val_mul,val_mul,val_inv,val_cube,neg_zero,add_zero]; rfl

variable [Finite G] (h : Fills (dir x y 2 + dir x y 0))

def v (w : Coord x y) : domain x y := (delta x y) ^ (h.index w)
def u (w : Coord x y) : domain x y := pivot x y 0 * v x y h (w - dir x y 0)
def z (w : Coord x y) : G := x^2 * (v x y h w : G)

theorem v_val (w : Coord x y) : val x y (v x y h w) = w := by
  have n (k : ℕ) : val x y (delta x y ^ k) = k • (dir x y 2 + dir x y 0) := by
    induction k with
    | zero =>
      rw [pow_zero,zero_smul]
      exact (val_zero x y _).mpr (Subgroup.one_mem _)
    | succ k ih => rw [pow_succ,val_mul,ih,delta_value,succ_nsmul]
  exact (n _).trans (h.hit w)

theorem u_val (w : Coord x y) : val x y (u x y h w) = w := by
  rw [u,val_mul,v_val]
  change dir x y 0 + (w - dir x y 0) = w
  abel

theorem together (w : Coord x y) : fiber x (u x y h w) = fiber x (z x y h w) := by
  rw [z,fiber_power,val_fiber,u_val,v_val]

theorem initial (w : Coord x y) :
    (u x y h w : G) = y * (x⁻¹ * z x y h (w - dir x y 0)) := by
  simp [u,pivot,raw_zero,z]
  group

theorem final (w : Coord x y) (nz : w + dir x y 2 ≠ 0) :
    z x y h (w + dir x y 2) = y * (u x y h w : G) := by
  have e : w + dir x y 2 = (w - dir x y 0) + (dir x y 2 + dir x y 0) := by abel
  have f : v x y h (w + dir x y 2) = delta x y * v x y h (w - dir x y 0) := by
    unfold v
    rw [e,h.step _ (e ▸ nz),pow_succ']
  rw [z,f,Subgroup.coe_mul,← mul_assoc,delta_mul]
  simp [u,pivot,raw_zero,mul_assoc]

end Cuts
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third.Cuts
open Gillibert.Two
noncomputable section
variable {G V : Type} [Group G] [Finite G] {Γ : SimpleGraph V} [DecidableEq V]
    {x y : G} [IsMulCommutative (domain x y)] {L R : G → V}

theorem path
    (D : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (h : Fills (dir x y 2 + dir x y 0)) (gen : Fills (dir x y 2 - dir x y 0)) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have sub : domain x y ≤ K :=
    domain_sub _ _ D.gen (Subgroup.zpowers_le.mp le_sup_right)
  have inz (w) : z x y h w ∈ K := K.mul_mem (K.pow_mem D.gen 2) (sub (v x y h w).2)
  choose l r rows using fun w => single_row D (inz w) (together x y h w)
  let p : Coord x y ≃ Coord x y := Equiv.subRight (dir x y 0)
  apply connect gen rows _ _ p
  · intro w
    change Γ.Adj (L (u x y h w)) (R (x⁻¹ * z x y h (w - dir x y 0)))
    rw [initial]
    exact (D.link _ (K.mul_mem (K.inv_mem D.gen) (inz _))).symm
  · intro w nz
    change Γ.Adj (R (u x y h (w - dir x y 0))) (L (z x y h (w + (dir x y 2 - dir x y 0))))
    have e : w + (dir x y 2 - dir x y 0) = w - dir x y 0 + dir x y 2 := by abel
    rw [e,final x y h _ (e ▸ nz)]
    exact D.link _ (sub (u x y h _).2)
  · intro a b q qa qb
    have e := D.disjoint (inz a) (inz b) qa qb
    rw [z,z,fiber_power,fiber_power,val_fiber,v_val,v_val] at e
    exact e
  · intro a
    obtain ⟨t,kt,pair⟩ := all a
    obtain ⟨b,hb⟩ := factors x y kt
    refine ⟨val x y b,t,?_,pair⟩
    rw [z,fiber_power,← hb,val_fiber,v_val]


end
end Gillibert.Third.Cuts
end

section
namespace Gillibert.Third
open scoped Classical IsMulCommutative
noncomputable section
variable {A : Type} [AddCommGroup A] [Finite A] (d : Color → A)

omit [Finite A] in
theorem carries (cy : IsAddCyclic A) (f : A →+ A) (H : AddSubgroup A) {x : A}
    (m : x ∈ H) : f x ∈ H := by
  obtain ⟨z,hz⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cy
  have step (x : A) : ∃ k : ℤ, k • z = x :=
    AddSubgroup.mem_zmultiples_iff.mp (by rw [hz];trivial)
  obtain ⟨k,rfl⟩ := step x
  obtain ⟨i,e⟩ := step (f z)
  rw [map_zsmul,← e,smul_comm]
  exact H.zsmul_mem m _

theorem sufficient (g : A) (top : ∀ H : AddSubgroup A, g ∈ H → H = ⊤) : Fills g := by
  intro w
  rw [← AddSubmonoid.mem_multiples_iff,mem_multiples_iff_mem_zmultiples,
    top (AddSubgroup.zmultiples g) (AddSubgroup.mem_zmultiples _)]
  trivial

omit [Finite A] in
theorem base_full (h : Rotates d) (thin : width d = 1) : base d = ⊤ := by
  apply h.spans
  intro i
  rw [← kill,equal d i]
  have e : width d • layer d (d 0) = 0 := addOrderOf_nsmul_eq_zero _
  rwa [thin,one_smul] at e

theorem first_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 + d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  have e := period_sum d h
  rw [thin,one_smul,total] at e
  apply sufficient
  intro H m
  have y : d 1 ∈ H := by
    have e' : d 1 + (d 2 + d 0) = 0 := by
      convert e using 1; abel
    rw [eq_neg_of_add_eq_zero_left e']; exact H.neg_mem m
  have z : d 2 ∈ H := t ▸ carries cy f H y
  have x : d 0 ∈ H := u ▸ carries cy f H z
  apply h.spans
  intro i
  fin_cases i
  · exact x
  · exact y
  · exact z

theorem second_fill (h : Rotates d) (thin : width d = 1) (cy : IsAddCyclic A) :
    Fills (d 2 - d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  apply sufficient
  intro H m
  have r := carries cy f H m
  rw [map_sub,u,s] at r
  have le := basis d H r (by simpa using H.neg_mem m)
  exact top_unique ((base_full d h thin) ▸ le)

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}
variable (p : Pair s t a b)

theorem ab_eq (z : G) : z ∈ commutator G ↔ Abelianization.of z = 1 := by
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]

include p in
theorem derived_below (hc : (gGraph G S).Connected) : commutator G ≤ kernelPair a b := by
  let K := kernelPair a b
  have n : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ab : q a = q b := by
    have e : q (a*b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr left_step
    rwa [map_mul,map_inv,mul_inv_eq_one] at e
  have all := p.ambient hc ((Subgroup.zpowers (q a)).comap q)
    (Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _))
    (Subgroup.mem_comap.mpr (by rw [ab]; exact Subgroup.mem_zpowers _))
  have cy : IsCyclic (G ⧸ K) := by
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨q a,top_unique ?_⟩
    intro w _
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective K w
    exact (show u ∈ (Subgroup.zpowers (q a)).comap q by rw [all]; trivial)
  let _ := IsCyclic.commGroup (α := G ⧸ K)
  exact (Abelianization.commutator_subset_ker q).trans (QuotientGroup.ker_mk' K).le

theorem raw_derived (a b : G) (i : Color) : raw (a*b⁻¹) (a⁻¹*b) i ∈ commutator G := by
  have e : Abelianization.of (a⁻¹*b) = (Abelianization.of (a*b⁻¹))⁻¹ := by simp [mul_comm]
  rw [ab_eq,raw,map_mul,map_mul,map_inv,map_mul (Abelianization.of) (a⁻¹*b),e,inv_mul_cancel,
    mul_one,inv_mul_cancel]

include p in
theorem cube_derived : (a*b⁻¹)^3 ∈ commutator G := by
  rw [ab_eq,map_pow,map_mul,map_inv,mul_pow,inv_pow,← map_pow,← map_pow,p.acube,p.bcube]
  simp

include p in
theorem domain_le : domain (a*b⁻¹) (a⁻¹*b) ≤ commutator G := by
  rw [domain,Subgroup.closure_le]
  rintro _ (rfl|⟨i,rfl⟩)
  · exact cube_derived p
  · exact raw_derived _ _ _

theorem cubes_only {D : Subgroup G} {x z : G} (cube : x^3 ∈ D)
    (out : x ∉ D) (hz : z ∈ D) (h : z ∈ Subgroup.zpowers x) :
    z ∈ Subgroup.zpowers (x^3) := by
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have E : x ^ (k % 3) * (x^3) ^ (k/3) = x ^ k := by
    rw [← zpow_ofNat (n := 3),← zpow_mul,← zpow_add]
    norm_num
    rw [Int.emod_add_mul_ediv]
  have i : (x^3) ^ (k/3) ∈ D := D.zpow_mem cube _
  have j : x ^ (k % 3) ∈ D := (D.mul_mem_cancel_right i).mp (E.symm ▸ hz)
  have zero : k%3 = 0 := by
    by_contra n
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with a|a
    · rw [a,zpow_one] at j
      exact out j
    · rw [a,zpow_ofNat] at j
      have m := D.mul_mem cube (D.inv_mem j)
      apply out
      convert m using 1
      group
  rw [zero,zpow_zero,one_mul] at E
  exact Subgroup.mem_zpowers_iff.mpr ⟨_,E⟩

include p in
theorem domain_exact (hc : (gGraph G S).Connected) (out : a*b⁻¹ ∉ commutator G) :
    domain (a*b⁻¹) (a⁻¹*b) = commutator G := by
  apply le_antisymm (domain_le p)
  intro z hz
  obtain ⟨u,hu⟩ := factors (a*b⁻¹) (a⁻¹*b) (derived_below p hc hz)
  have m := cubes_only (cube_derived p) out
    ((commutator G).mul_mem hz ((commutator G).inv_mem (domain_le p u.2))) ((fiber_eq _ _ _).mp hu)
  exact ((domain _ _).mul_mem_cancel_right ((domain _ _).inv_mem u.2)).mp
    (Subgroup.zpowers_le.mpr (cube _ _) m)

include p in
theorem ab_orbit (hz : a ∈ kernelPair a b) :
    a ∈ commutator G ∨ b ∈ commutator G ∨ a*b ∈ commutator G := by
  let q := Abelianization.of (G := G)
  have m : kernelPair a b ≤ (Subgroup.zpowers (q (a*b⁻¹))).comap q := by
    refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _))
      (Subgroup.zpowers_le.mpr ?_)
    change q (a⁻¹*b) ∈ Subgroup.zpowers (q (a*b⁻¹))
    have inv : q (a⁻¹*b) = (q (a*b⁻¹))⁻¹ := by simp [mul_comm]
    rw [inv]
    exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  have c : q (a*b⁻¹)^3 = 1 := (ab_eq _).mp (cube_derived p)
  rcases mem_three c (show q a ∈ Subgroup.zpowers _ from m hz) with h|h|h
  · exact .inl ((ab_eq _).mpr h)
  · right; left
    rw [ab_eq]
    rw [map_mul,map_inv] at h
    exact inv_eq_one.mp ((mul_left_cancel (a := q a) (by rwa [mul_one]) : 1 = (q b)⁻¹).symm)
  · right; right
    rw [map_mul,map_inv,mul_inv_rev,inv_inv] at h
    have r : q b = q a * q a := (mul_inv_eq_iff_eq_mul.mp h.symm)
    rw [ab_eq,map_mul]
    change q a * q b = 1
    rw [r,← mul_assoc,← pow_two,← pow_succ,← map_pow,p.acube,map_one]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

def act (g : G) : commutator G →* commutator G :=
  (MulAut.conjNormal (H := commutator G) g⁻¹).toMonoidHom

omit [IsMulCommutative (commutator G)] in
theorem act_coe (g : G) (z : commutator G) :
    (act g z : G) = g⁻¹ * (z:G) * g := by
  change g⁻¹ * z.val * (g⁻¹)⁻¹ = _
  rw [inv_inv]

omit [IsMulCommutative (commutator G)] in
theorem act_mul (g h : G) (z : commutator G) :
    act (g*h) z = act h (act g z) := by
  apply Subtype.ext
  rw [act_coe,act_coe,act_coe]
  group

theorem act_eq {g h : G} (e : Abelianization.of g = Abelianization.of h) (z : commutator G) :
    act g z = act h z := by
  have m : g*h⁻¹ ∈ commutator G := by rw [ab_eq,map_mul,map_inv,e,mul_inv_cancel]
  have c := setLike_mul_comm m z.2
  apply Subtype.ext
  rw [act_coe,act_coe]
  calc
    _ = g⁻¹ * ((z:G) * (g*h⁻¹)) * h := by group
    _ = _ := by rw [← c]; group

theorem act_comm (g h : G) (z : commutator G) :
    act h (act g z) = act g (act h z) := by
  rw [← act_mul,← act_mul]
  apply act_eq
  simp [mul_comm]

def elem (a b : G) : commutator G :=
  ⟨a⁻¹ * b⁻¹ * (a*b),by
    simp only [ab_eq,map_mul,map_inv]
    rw [mul_comm _ ((Abelianization.of b)⁻¹),← mul_inv_rev,inv_mul_cancel]⟩

omit [IsMulCommutative (commutator G)] in
theorem normA {a : G} (b : G) (ha : a^3 = 1) :
    act (a*a) (elem a b) * act a (elem a b) * elem a b = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = (a^3)⁻¹ * b⁻¹ * a^3 * b := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [ha]

omit [IsMulCommutative (commutator G)] in
theorem normB {b : G} (a : G) (hb : b^3 = 1) :
    elem a b * act b (elem a b) * act (b*b) (elem a b) = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,Subgroup.coe_one,act_coe,elem]
  calc
    _ = a⁻¹ * (b^3)⁻¹ * a * b^3 := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by simp [hb]

theorem fixed {a b : G} (ha : a^3 = 1) (hb : b^3 = 1) :
    act (a*b⁻¹) (elem a b * (act (a*b) (elem a b))⁻¹) =
      elem a b * (act (a*b) (elem a b))⁻¹ := by
  let d := elem a b
  let x := a*b⁻¹
  let z := a*b
  have xz : act x (act z d) = act (a*a) d := by
    rw [← act_mul]
    apply act_eq
    simp [x,z,mul_comm,mul_left_comm,mul_assoc]
  have l : d * act (a*a) d * act a d = 1 := by
    rw [mul_comm d,mul_right_comm]
    exact normA b ha
  have r : act z d * act x d * act a d = 1 := by
    have e := congrArg (act a) (normB a hb)
    rw [map_mul,map_mul,map_one,cube_mul hb,act_comm b a,act_comm b⁻¹ a] at e
    rw [mul_comm _ (act a d),← mul_assoc,show z = a*b from rfl,show x = a*b⁻¹ from rfl,act_mul,act_mul a b⁻¹]
    exact e
  change act x (d * (act z d)⁻¹) = d * (act z d)⁻¹
  rw [map_mul,map_inv,xz,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff_mul_eq_mul]
  rw [mul_comm (act x d)]
  exact mul_right_cancel (r.trans l.symm)

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G]

theorem fixed_raw [IsMulCommutative (commutator G)] {a b : G}
    (ha : a^3 = 1) (hb : b^3 = 1) :
    let x := a*b⁻¹
    let d := raw (a*b) (a⁻¹*b⁻¹)
    x⁻¹ * (d 0 * (d 1)⁻¹) * x = d 0 * (d 1)⁻¹ ∧
    x⁻¹ * (d 1 * (d 2)⁻¹) * x = d 1 * (d 2)⁻¹ := by
  let z := a*b
  let x := a*b⁻¹
  let d := raw z (a⁻¹*b⁻¹)
  have f := fixed ha hb
  let m := elem a b * (act z (elem a b))⁻¹
  have g : act x (act z m) = act z m := by rw [act_comm z x]; exact congrArg (act z) f
  have p : (m:G) = d 0 * (d 1)⁻¹ := by
    rw [show m = _ from rfl,Subgroup.coe_mul,Subgroup.coe_inv,act_coe]
    simp [elem,d,z,raw]
  have q : (act z m : G) = d 1 * (d 2)⁻¹ := by
    rw [act_coe,p]
    simp [d,raw,pow_two,mul_assoc]
  constructor
  · have e := congrArg Subtype.val (show act x m = m from f)
    rw [act_coe,p] at e
    exact e
  · have e := congrArg Subtype.val g
    rw [act_coe,q] at e
    exact e

variable (x y : G) [IsMulCommutative (domain x y)]

theorem full_range (thin : width (dir x y) = 1) :
    Function.Surjective (AddMonoidHom.id (Coord x y) - turn x y) := by
  let d := dir x y
  let g := AddMonoidHom.id (Coord x y) - turn x y
  apply AddMonoidHom.range_eq_top.mp
  apply top_unique
  rw [← base_full _ (rotates x y) thin,base,AddSubgroup.closure_le]
  intro z hz
  obtain ⟨f,s,_⟩ := turns x y
  rcases (show z = d 0 - d 1 ∨ z = d 1 - d 2 by simpa [d] using hz) with rfl|rfl
  · exact ⟨d 0,show d 0 - turn x y (d 0) = d 0 - d 1 from congrArg (d 0 - ·) f⟩
  · exact ⟨d 1,show d 1 - turn x y (d 1) = d 1 - d 2 from congrArg (d 1 - ·) s⟩

theorem fixed_zero [Finite G] (thin : width (dir x y) = 1)
    (u : domain x y) (f : x⁻¹ * (u:G) * x = (u:G)) :
    val x y u = 0 := by
  have j := Finite.injective_iff_surjective.mpr (full_range x y thin)
  apply j
  rw [map_zero,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,turn_val]
  have r : rotation x y u = u := Subtype.ext ((rotated x y u).trans f)
  rw [r,sub_self]

theorem full_inner (out : x ∉ domain x y) (thin : width (dir x y) = 1) :
    domain x y ≤ inner x y := by
  intro u hu
  exact from_base x y out ⟨u,hu⟩ (by rw [base_full _ (rotates x y) thin]; trivial)

theorem image_of_fixed (f : Coord x y →+ Coord x y)
    (kills : ∀ u : domain x y, x⁻¹ * (u:G) * x = (u:G) → f (val x y u) = 0)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    ∃ t, ∀ u, f u ∈ AddSubgroup.zmultiples (f t) := by
  let c : domain x y := ⟨z^3,eq ▸ cube z w⟩
  let T := AddSubgroup.zmultiples (f (val x y c))
  let H : Subgroup G := {
    carrier := {t | ∃ u : domain x y, (u:G) = t ∧ f (val x y u) ∈ T}
    one_mem' := ⟨1,rfl,by rw [(val_zero x y _).mpr (Subgroup.one_mem _),map_zero]; exact T.zero_mem⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u*v,rfl,by rw [val_mul,map_add]; exact T.add_mem hu hv⟩
    inv_mem' := by
      rintro _ ⟨u,rfl,hu⟩
      exact ⟨u⁻¹,rfl,by rw [val_inv,map_neg]; exact T.neg_mem hu⟩ }
  have m (i j : Color) (e : x⁻¹ * (raw z w i * (raw z w j)⁻¹) * x =
      raw z w i * (raw z w j)⁻¹) : raw z w i * (raw z w j)⁻¹ ∈ H := by
    have mem : raw z w i * (raw z w j)⁻¹ ∈ domain x y :=
      eq ▸ (domain z w).mul_mem (inside z w i) ((domain z w).inv_mem (inside z w j))
    exact ⟨⟨_,mem⟩,rfl,by rw [kills _ e]; exact T.zero_mem⟩
  have le : inner z w ≤ H := by
    rw [inner,Subgroup.closure_le]
    rintro _ (rfl|rfl|rfl)
    · exact ⟨c,rfl,AddSubgroup.mem_zmultiples _⟩
    · exact m _ _ fix.1
    · exact m _ _ fix.2
  refine ⟨val x y c,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := val_onto x y u
  obtain ⟨s,e,h⟩ := le (span (show (v:G) ∈ domain z w by rw [eq]; exact v.2))
  rwa [← show s = v from Subtype.ext e]

theorem cyclic_of_fixed [Finite G] (thin : width (dir x y) = 1)
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹) :
    IsAddCyclic (Coord x y) := by
  obtain ⟨t,h⟩ := image_of_fixed x y (AddMonoidHom.id _) (fixed_zero x y thin) z w eq span fix
  exact isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨t,top_unique (fun z _ => h z)⟩

theorem able_of_fixed
    (z w : G) (eq : domain z w = domain x y) (span : domain z w ≤ inner z w)
    (fix : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
    x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹)
    (u : Coord x y) : Able (dir x y) u := by
  let d := dir x y
  let f := turn x y
  let g := AddMonoidHom.id (Coord x y) - f
  have kills (t : domain x y) (h : x⁻¹ * (t:G) * x = (t:G)) : g (val x y t) = 0 := by
    have e : rotation x y t = t := Subtype.ext ((rotated x y t).trans h)
    change val x y t - turn x y (val x y t) = 0
    rw [turn_val,e,sub_self]
  obtain ⟨t,h⟩ := image_of_fixed x y g kills z w eq span fix
  obtain ⟨i,p⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (d 0))
  obtain ⟨j,q⟩ := AddSubgroup.mem_zmultiples_iff.mp (h (f t))
  have ft : f (g t) = g (f t) := map_sub f _ _
  have s : j • g (d 0) = g (d 1) := by
    calc
      _ = i • (j • g t) := by rw [← p,smul_comm]
      _ = f (g (d 0)) := by rw [q,← ft,← map_zsmul,p]
      _ = g (d 1) := by
        have h : f (g (d 0)) = g (f (d 0)) := map_sub f _ _
        rw [h,show f (d 0) = d 1 from (turns x y).1]
  obtain ⟨a,b,_⟩ := turns x y
  change j • (d 0 - turn x y (d 0)) = d 1 - turn x y (d 1) at s
  rw [show turn x y (d 0) = d 1 from a,show turn x y (d 1) = d 2 from b] at s
  intro H _ m
  rw [base,AddSubgroup.closure_le]
  rintro v (rfl|rfl)
  · exact m
  · exact s ▸ H.zsmul_mem m j

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem val_pow (u : domain x y) (k : ℕ) :
    val x y (u^k) = k • val x y u := by
  induction k with
  | zero =>
    rw [pow_zero,zero_smul]
    exact (val_zero x y _).mpr (Subgroup.one_mem _)
  | succ k ih => rw [pow_succ,val_mul,ih,succ_nsmul]

theorem layer_turn (w : Coord x y) :
    layer (dir x y) (turn x y w) = layer (dir x y) w := by
  let d := dir x y
  let f := (layer d).comp (turn x y) - layer d
  have t : f.ker = ⊤ := by
    apply spans x y
    intro i
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,sub_eq_zero]
    obtain ⟨a,b,c⟩ := turns x y
    fin_cases i
    · exact (congrArg (layer d) a).trans (equal d 1)
    · exact (congrArg (layer d) b).trans ((equal d 2).trans (equal d 1).symm)
    · exact (congrArg (layer d) c).trans (equal d 2).symm
  exact sub_eq_zero.mp (show f w = 0 by rw [← AddMonoidHom.mem_ker,t];trivial)

abbrev Zone := Coord x y ⧸ base (dir x y)

variable (e : domain x y = commutator G)
def scale (u : commutator G) : Zone x y :=
  layer (dir x y) (val x y ⟨u,e.symm ▸ u.2⟩)

theorem scale_mul (u v : commutator G) :
    scale x y e (u*v) = scale x y e u + scale x y e v := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  let q : domain x y := ⟨v,e.symm ▸ v.2⟩
  change layer (dir x y) (val x y (p*q)) = _
  rw [val_mul,map_add]
  rfl

theorem scale_inv (u : commutator G) :
    scale x y e (u⁻¹) = -scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  change layer (dir x y) (val x y p⁻¹) = _
  rw [val_inv,map_neg]
  rfl

theorem scale_one : scale x y e 1 = 0 := by
  have v := scale_mul x y e 1 1
  simpa using v

theorem scale_act (u : commutator G) :
    scale x y e (act x u) = scale x y e u := by
  let p : domain x y := ⟨u,e.symm ▸ u.2⟩
  have s : (⟨act x u,e.symm ▸ (act x u).2⟩ : domain x y) = rotation x y p :=
    Subtype.ext ((act_coe _ _).trans (rotated x y p).symm)
  unfold scale
  rw [s,← turn_val,layer_turn]

theorem scale_pow (u : commutator G) (k : ℕ) :
    scale x y e (u^k) = k • scale x y e u := by
  induction k with
  | zero => rw [pow_zero,scale_one,zero_smul]
  | succ k ih => rw [pow_succ,scale_mul,ih,succ_nsmul]

theorem scale_order (u : commutator G) (h : (u:G) = y*x) :
    addOrderOf (scale x y e u) = width (dir x y) := by
  have eq : (⟨u,e.symm ▸ u.2⟩ : domain x y) = pivot x y 0 :=
    Subtype.ext (h.trans (raw_zero _ _).symm)
  unfold scale
  rw [eq]
  rfl

theorem fixed_raw_power (u : commutator G) (h : (u:G) = y*x)
    (k : ℕ) (n : k • (dir x y 0 - dir x y 1) = 0) :
    act x ((u * (act x u)⁻¹)^k) = (u * (act x u)⁻¹)^k := by
  have m : (pivot x y 0 : G) = (u:G) := (raw_zero _ _).trans h.symm
  have l : (pivot x y 1 : G) = (act x u : G) := by
    rw [act_coe,h]
    simp [pivot,raw]
  have z : (((u * (act x u)⁻¹)^k : commutator G) : G) ∈ Subgroup.zpowers x := by
    have r := (val_zero x y ((pivot x y 0 * (pivot x y 1)⁻¹)^k)).mp (by
      rw [val_pow,val_mul,val_inv,← sub_eq_add_neg]
      exact n)
    rw [Subgroup.coe_pow,Subgroup.coe_mul,Subgroup.coe_inv,m,l] at r
    exact r
  apply Subtype.ext
  rw [act_coe]
  have c := setLike_mul_comm z (Subgroup.mem_zpowers x)
  rw [mul_assoc,c,inv_mul_cancel_left]

end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section
variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

theorem act_x {a b : G} (hb : b^3=1) (u : commutator G) :
    act (a*b⁻¹) u = act (a*b) (act b u) := by
  rw [← cube_mul hb,← mul_assoc,act_mul (a*b) b,act_comm]

theorem scale_x {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1) (u : commutator G) :
    scale _ _ e (act (a*b⁻¹) u) = scale _ _ e (act b u) := by
  rw [act_x hb,scale_act]

theorem turn_elt {a b w : G} [IsMulCommutative (domain (a*b) w)]
    (e : domain (a*b) w = commutator G) (hb : b^3=1)
    (u : commutator G) (hu : act b u = (elem a b)⁻¹) :
    let f := scale _ _ e
    let x := a*b⁻¹
    f u + f (act x u) + f (act x (act x u)) = 0 := by
  let f := scale _ _ e
  have n := congrArg f (normB a hb)
  dsimp only [f] at n
  rw [scale_one,scale_mul,scale_mul] at n
  have q : u = (act (b*b) (elem a b))⁻¹ := by
    have r := congrArg (act (b*b)) hu
    rw [← act_mul,← mul_assoc,← pow_two,← pow_succ,hb,map_inv] at r
    have k : act (1:G) u = u := by apply Subtype.ext; simp [act_coe]
    rw [pow_two] at r
    exact k.symm.trans r
  dsimp only
  rw [scale_x e hb,scale_x e hb,act_comm (a*b⁻¹) b,scale_x e hb,hu,map_inv,scale_inv,scale_inv,q,scale_inv]
  convert congrArg Neg.neg n using 1 <;> abel

theorem locked {a b : G} (hb : b^3 = 1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*b) (a⁻¹*b⁻¹))]
    (e : domain (a*b) (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir (a*b) (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let u := elem a b⁻¹
  have co : (u:G) = y*x := by simp [u,elem,y,x]
  have hu : act b u = (elem a b)⁻¹ := by
    apply Subtype.ext
    rw [act_coe,co,Subgroup.coe_inv]
    simp [elem,x,y,mul_assoc]
  let k := addOrderOf (dir x y 0 - dir x y 1)
  have r := congrArg (scale _ _ e) (fixed_raw_power x y u co k (addOrderOf_nsmul_eq_zero _))
  rw [map_pow,map_mul,map_inv,scale_pow,scale_mul,scale_inv,scale_pow,scale_mul,scale_inv] at r
  have s := turn_elt e hb u hu
  dsimp only at s
  change _ + scale _ _ e (act x u) + scale _ _ e (act x (act x u)) = 0 at s
  have w : (3*k) • scale _ _ e (act x u) = 0 := by
    rw [mul_smul]
    have t := congrArg (k • ·) s
    simp only [smul_add,smul_neg,smul_zero] at t r
    calc
      _ = k • scale _ _ e u + k • scale _ _ e (act x u) + k • scale _ _ e (act x (act x u)) +
          (k • scale _ _ e (act x u) + -(k • scale _ _ e (act x (act x u))) -
          (k • scale _ _ e u + -(k • scale _ _ e (act x u)))) := by abel
      _ = _ := by rw [t,r];abel
  rw [show x = _ from rfl,scale_x e hb,hu,scale_inv,smul_neg,neg_eq_zero] at w
  have m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr w
  rw [scale_order _ _ e _ rfl,n] at m
  change 4 ∣ k
  omega

end
end Gillibert.Third
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] (d : Color → A)

def teeth (i j : Color) (g x : A) (k : ℕ) : List (Color × A) :=
  [(if k=0 then 2 else j, x+k • g),(i,x+k • g + d i)]

def band (i j : Color) (g x : A) : List (Color × A) :=
  (List.range (addOrderOf g)).flatMap (teeth d i j g x)

theorem teeth_links {i j : Color} (p : i ≠ 2) (q : i ≠ j) {g : A} (e : g=d i+d j)
    (x : A) (w : List ℕ) (ch : w.IsChain (fun k l => l=k+1)) :
    (w.flatMap (teeth d i j g x)).IsChain (Link d) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · apply List.isChain_cons_cons.mpr
      refine ⟨⟨?_,rfl⟩,by simp⟩
      change (if k=0 then 2 else j) ≠ i
      split
      · exact p.symm
      · exact q.symm
    intro a ha b hb
    cases w with
    | nil => simp at hb
    | cons l w =>
      have t : l=k+1 := ch.rel
      subst l
      simp [teeth] at ha hb
      subst a b
      exact ⟨q,by simp [succ_nsmul,e,add_assoc]; abel⟩

theorem band_values [Finite A] (i j : Color) (g x : A) (y : A) :
    y ∈ (band d i j g x).map Prod.snd ↔
      y-x ∈ AddSubgroup.zmultiples g ∨ y-(x+d i) ∈ AddSubgroup.zmultiples g := by
  have move (t : A) : t ∈ AddSubgroup.zmultiples g ↔
      ∃ k ∈ List.range (addOrderOf g), t=k • g := by
    rw [← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
    refine ⟨?_,?_⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k % addOrderOf g,List.mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _)),by simp⟩
    · rintro ⟨k,_,rfl⟩
      exact ⟨k,rfl⟩
  rw [move,move]
  simp only [band,List.map_flatMap,teeth,List.map_cons,List.map_nil,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨k,h,rfl|rfl⟩
    · exact .inl ⟨k,h,by abel⟩
    · exact .inr ⟨k,h,by abel⟩
  · rintro (⟨k,h,e⟩|⟨k,h,e⟩)
    · exact ⟨k,h,.inl (by rw [← e];abel)⟩
    · exact ⟨k,h,.inr (by rw [← e];abel)⟩

theorem band_unique (i j : Color) (g x : A) (n : d i ∉ AddSubgroup.zmultiples g) :
    ((band d i j g x).map Prod.snd).Nodup := by
  have diff (k l : ℕ) : x+k • g ≠ x+l • g+d i := by
    intro e
    have r : d i = k • g-l • g := by
      calc
        _ = (x+k • g)-(x+l • g) := by rw [e]; abel
        _ = _ := by abel
    exact n (r ▸ (AddSubgroup.zmultiples g).sub_mem
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _)
      ((AddSubgroup.zmultiples g).nsmul_mem (AddSubgroup.mem_zmultiples _) _))
  rw [band,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun k _ => ?_,List.nodup_range.imp_of_mem ?_⟩
  · simp only [teeth,List.map_cons,List.map_nil,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_false_eq_true,and_true]
    exact diff _ _
  · intro k l hk hl ne
    have notEq : x+k • g ≠ x+l • g := by
      intro e
      have t := add_left_cancel e
      rw [nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hk),
        Nat.mod_eq_of_lt (List.mem_range.mp hl)] at t
      exact ne t
    apply List.disjoint_left.mpr
    intro t ht hm
    simp only [teeth,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at ht hm
    rcases ht with rfl|rfl
    · exact hm.elim notEq (diff _ _)
    · exact hm.elim (diff _ _).symm (fun s => notEq (add_right_cancel s))

theorem band_ends [Finite A] (i j : Color) (g x : A) :
    (band d i j g x).head? = some (2,x) ∧
    ∃ k : ℕ, (band d i j g x).getLast? = some (i,x+k • g + d i) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos g).ne'
  constructor
  · simp [band,e,List.range_succ_eq_map,teeth]
  · exact ⟨k,by simp [band,e,List.range_succ,teeth]⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q]

def pair (e : Color → Q) (t : Color × Q) : List Q := [t.2,t.2+e t.1]
def Join (e : Color → Q) (t s : Color × Q) : Prop := s.2 = t.2 + e t.1 + e 2
def Plan (e : Color → Q) :=
  ∃ w : List (Color × Q), (∀ t ∈ w, t.1 ≠ 2) ∧ w.IsChain (Join e) ∧
    (w.flatMap (pair e)).Nodup ∧ ∀ z, z ∈ w.flatMap (pair e)

variable [Finite A] (d : Color → A) (f : A →+ Q)
    (ker : ∀ u, f u = 0 ↔ u ∈ AddSubgroup.zmultiples (d 0 + d 1))
include ker

theorem single (x : A) (i : Color) (ne : i ≠ 2) (p : f x ≠ f x + f (d i)) :
    ∃ (l : List (Color × A)) (z : A),
      l.IsChain (Link d) ∧ (l.map Prod.snd).Nodup ∧
      l.head? = some (2,x) ∧ l.getLast? = some (i,z) ∧ f z = f x + f (d i) ∧
      ∀ y, y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) (i,f x) := by
  let g := d 0 + d 1
  obtain ⟨j,q,e⟩ : ∃ j, i ≠ j ∧ g = d i + d j := by
    fin_cases i
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨0,by decide,add_comm _ _⟩
    · exact (ne rfl).elim
  have n : d i ∉ AddSubgroup.zmultiples g := fun m => p (by rw [(ker _).mpr m,add_zero])
  obtain ⟨h,k,last⟩ := band_ends d i j g x
  refine ⟨band d i j g x,_,teeth_links d ne q e x _ ((List.isChain_range _ _).mpr
    (fun _ _ => rfl)),band_unique d _ _ _ _ n,h,last,?_,?_⟩
  · have z : f g = 0 := (ker _).mpr (AddSubgroup.mem_zmultiples _)
    rw [map_add,map_add,map_nsmul,z,smul_zero,add_zero]
  · intro y
    rw [band_values,show g = _ from rfl,← ker,← ker,map_sub,map_sub,map_add,
      sub_eq_zero,sub_eq_zero]
    simp [pair]

theorem inflate (t : Color × Q) (w : List (Color × Q)) (x : A) (e : f x = t.2)
    (ok : ∀ r ∈ t::w, r.1 ≠ 2)
    (ch : (t::w).IsChain (Join (f ∘ d))) (nd : ((t::w).flatMap (pair (f ∘ d))).Nodup) :
    ∃ l : List (Color × A), l.head? = some (2,x) ∧ l.IsChain (Link d) ∧
      (l.map Prod.snd).Nodup ∧ ∀ z, z ∈ l.map Prod.snd ↔ f z ∈ (t::w).flatMap (pair (f ∘ d)) := by
  induction w generalizing t x
  all_goals
    rw [List.flatMap_cons] at nd
    obtain ⟨n,m,dis⟩ := List.nodup_append.mp nd
    have p : f x ≠ f x + f (d t.1) := by simpa [pair,e] using n
    obtain ⟨l,z,c,a,h,g,b,span⟩ := single d f ker x t.1 (ok _ List.mem_cons_self) p
    have lmem (y) : y ∈ l.map Prod.snd ↔ f y ∈ pair (f ∘ d) t := by
      rw [span,e]
  case nil => exact ⟨l,h,c,a,by simpa using lmem⟩
  case cons u w ih =>
      have eq : f (z + d 2) = u.2 := by rw [map_add,b,e]; exact Eq.symm ch.rel
      obtain ⟨r,rh,rc,rn,rs⟩ := ih u _ eq (fun v hv => ok _ (List.mem_cons_of_mem _ hv)) ch.of_cons m
      refine ⟨l ++ r,by rw [List.head?_append,h];rfl,c.append rc ?_,?_,?_⟩
      · simpa [g,rh] using (show Link d (t.1,z) (2,z + d 2) from ⟨ok _ List.mem_cons_self,rfl⟩)
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨a,rn,?_⟩
        exact fun y hy y' hy' n => dis _ ((lmem _).mp hy) _ ((rs _).mp hy') (congrArg f n)
      · intro y
        simp only [List.map_append,List.mem_append,lmem,rs,List.flatMap_cons]

theorem lift (onto : Function.Surjective f) (p : Plan (f ∘ d)) : Trace d := by
  obtain ⟨w,ok,ch,nd,cover⟩ := p
  cases w with
  | nil => exact (List.not_mem_nil (cover 0)).elim
  | cons t w =>
    obtain ⟨x,e⟩ := onto t.2
    obtain ⟨l,_,s,n,m⟩ := inflate d f ker t w x e ok ch nd
    exact ⟨l,s,n,fun z => (m z).mpr (cover _)⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A : Type} [AddCommGroup A]

def form (r s k : ℤ) := r*r + s*s + k*k - r*s - s*k - k*r

theorem parity {r s k : ℤ} (e : 2 ∣ r+s+k) (f : 2 ∣ form r s k) :
    2 ∣ r ∧ 2 ∣ s ∧ 2 ∣ k := by
  have t : ∀ a b c : ZMod 2, a+b+c = 0 →
      a*a+b*b+c*c-a*b-b*c-c*a = 0 → a=0 ∧ b=0 ∧ c=0 := by decide
  have u := t (r:ZMod 2) s k
  have p (x : ℤ) : (x : ZMod 2) = 0 ↔ 2 ∣ x := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  rw [← p] at e f
  simp only [form,Int.cast_add,Int.cast_sub,Int.cast_mul] at e f
  rw [← p,← p,← p]
  exact u e f

theorem eliminate {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0) : form r s k • (a-b) = 0 := by
  calc
    _ = (r - s) • (r • a + s • b + k • c) + (k-r) • (r • b + s • c + k • a) +
        (s-k) • (r • c + s • a + k • b) := by unfold form; module
    _ = 0 := by simp [e,f,g]

theorem force {a b c : A} {r s k : ℤ}
    (e : r • a + s • b + k • c = 0) (f : r • b + s • c + k • a = 0)
    (g : r • c + s • a + k • b = 0)
    (sum : 4 ∣ r+s+k) (order : 4 ∣ addOrderOf (a-b)) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have d : ∀ n : ℤ, n • (a-b) = 0 → 4 ∣ n := fun n h =>
    dvd_trans (show (4:ℤ) ∣ (addOrderOf (a-b) : ℤ) by exact_mod_cast order)
      (addOrderOf_dvd_iff_zsmul_eq_zero.mpr h)
  have w := d _ (eliminate e f g)
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,⟨k,rfl⟩⟩ := parity (show 2 ∣ r+s+k by omega)
    (show 2 ∣ form r s k by omega)
  have v := eliminate (a := (2:ℤ) • a) (b := (2:ℤ) • b) (c := (2:ℤ) • c)
    (r := r) (s := s) (k := k) (by convert e using 1;module)
    (by convert f using 1;module) (by convert g using 1;module)
  rw [← smul_sub,← mul_smul] at v
  have low := d _ v
  obtain ⟨o,p,q⟩ := parity (show 2 ∣ r+s+k by omega) (show 2 ∣ form r s k by omega)
  omega

variable (d : Color → A)

theorem independent (h : Rotates d) (m : width d = 4) (order : 4 ∣ addOrderOf (d 0 - d 1))
    (r s k : ℤ) (e : r • d 0 + s • d 1 + k • d 2 = 0) : 4 ∣ r ∧ 4 ∣ s ∧ 4 ∣ k := by
  have sum : 4 ∣ r+s+k := by
    have z := congrArg (layer d) e
    simp only [map_zero,map_add,map_zsmul,equal d 1,equal d 2,← add_smul] at z
    have t := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z
    change (↑(width d) : ℤ) ∣ _ at t
    rw [m] at t
    exact t
  obtain ⟨f,x,y,z⟩ := h.turn
  have u := congrArg f e
  simp only [map_zero,map_add,map_zsmul,x,y,z] at u
  have v := congrArg f u
  simp only [map_zero,map_add,map_zsmul,x,y,z] at v
  exact force e u v sum order

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

def coords : List (ℤ × ℤ) := [(0,0),(1,0),(0,1),(1,1),(0,2),(1,2),(0,3),(1,3)]
def vec (u v : P) (i : ℤ × ℤ) : P := i.1 • u + i.2 • v

structure Grid (u v : P) : Prop where
  two : (2:ℤ) • u = 0
  four : (4:ℤ) • v = 0
  uniq : ∀ i j : ℤ, i • u + j • v = 0 → 2 ∣ i ∧ 4 ∣ j
  full : ∀ t : P, ∃ i j : ℤ, i • u + j • v = t

theorem Grid.distinct {u v : P} (g : Grid u v) : (coords.map (vec u v)).Nodup := by
  apply (show coords.Nodup by decide).map_on
  have sm : ∀ q ∈ coords, 0 ≤ q.1 ∧ q.1 < 2 ∧ 0 ≤ q.2 ∧ q.2 < 4 := by decide
  rintro ⟨i,j⟩ h ⟨k,l⟩ m eq
  have x := sm _ h
  have y := sm _ m
  have z := g.uniq (i-k) (j-l) (by
    change i • u + j • v = k • u + l • v at eq
    convert sub_eq_zero.mpr eq using 1
    rw [sub_smul,sub_smul];abel)
  exact Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)

theorem Grid.cover {u v : P} (g : Grid u v) (t : P) : t ∈ coords.map (vec u v) := by
  obtain ⟨i,j,rfl⟩ := g.full t
  have mod (x m : ℤ) (w : P) (e : m • w = 0) : (x%m) • w = x • w := by
    conv => rhs; rw [← Int.emod_add_mul_ediv x m]
    rw [add_smul,Int.mul_comm,mul_smul,e,smul_zero,add_zero]
  refine List.mem_map.mpr ⟨(i%2,j%4),?_,?_⟩
  · have a : i%2 = 0 ∨ i%2 = 1 := by omega
    have b : j%4 = 0 ∨ j%4 = 1 ∨ j%4 = 2 ∨ j%4 = 3 := by omega
    rcases a with h|h <;> rcases b with k|k|k|k <;> rw [h,k] <;> decide
  · exact congrArg₂ (· + ·) (mod i 2 u g.two) (mod j 4 v g.four)

def block (e : Color → Q) (x : Q) : List (Color × Q) :=
  let t := e 0 + e 2
  [(0,x),(0,x+t),(0,x+2 • t),(1,x+3 • t)]

theorem locations (e : Color → Q) (p : Q →+ P) (n : e 1 = -e 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) :
    (((block e 0).flatMap (pair e)).map p) = coords.map (vec (p (e 0)) (p (e 0 + e 2))) := by
  have h : -(p (e 0)) = p (e 0) := (neg_eq_iff_add_eq_zero.mpr (by
    simpa [two_smul] using g.two))
  simp [block,pair,n,coords,vec,h,add_comm]
  abel_nf
  simp

theorem position (e : Color → Q) (x : Q) :
    (block e x).flatMap (pair e) = ((block e 0).flatMap (pair e)).map (x+·) := by
  simp [block,pair,add_assoc]

theorem chain (e : Color → Q) (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (r : List Q) (ch : r.IsChain (fun x y => y = x + 2 • e 0)) :
    (r.flatMap (block e)).IsChain (Join e) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ch.of_cons) ?_
    · simp [block,List.isChain_cons_cons,Join]
      constructor <;> abel_nf
      simp
    intro a ha b hb
    cases r with
    | nil => simp at hb
    | cons y r =>
      have k : y=x + 2 • e 0 := ch.rel
      simp [block] at ha hb
      subst a b y
      simp only [Join,n]
      calc
        _ = x + 2 • e 0 + 4 • e 2 := by rw [t,add_zero]
        _ = _ := by abel

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem plan [Finite Q] (e : Color → Q) (p : Q →+ P)
    (ker : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • e 0))
    (n : e 1 = -e 0) (t : 4 • e 2 = 0)
    (g : Grid (p (e 0)) (p (e 0 + e 2))) : Plan e := by
  let H := AddSubgroup.zmultiples (2 • e 0)
  have m : 2 • e 0 ∈ H := AddSubgroup.mem_zmultiples _
  obtain ⟨r,nd,ch,span⟩ := march H _ _ m m (fun L l _ => AddSubgroup.zmultiples_le.mpr l)
  have line := chain e n t r (ch.imp (fun {_ _} h => h.elim id id))
  let v := (block e 0).flatMap (pair e)
  have loc : v.map p = _ := locations e p n g
  have vn : (v.map p).Nodup := loc.symm ▸ g.distinct
  have order : ((r.flatMap (block e)).flatMap (pair e)) =
      r.flatMap (fun x => v.map (x+·)) := by
    rw [List.flatMap_assoc]
    exact congrArg (fun f => r.flatMap f) (funext (position e))
  refine ⟨r.flatMap (block e),?_,line,?_,?_⟩
  · intro s hs
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hs
    simp [block] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> dsimp <;> decide
  · rw [order]
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (List.Nodup.of_map _ vn).map (fun _ _ h => add_left_cancel h),?_⟩
    apply nd.imp_of_mem
    intro x y hx hy ne
    apply List.disjoint_left.mpr
    intro z a b
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
    obtain ⟨v',hv,eq⟩ := List.mem_map.mp b
    have q := congrArg p eq
    rw [map_add,map_add,(ker x).mpr ((span _).mp hx),(ker y).mpr ((span _).mp hy),
      zero_add,zero_add] at q
    have em := List.inj_on_of_nodup_map vn hv hu q
    subst v'
    exact ne (add_right_cancel eq.symm)
  · intro z
    have w : p z ∈ v.map p := by rw [loc]; exact g.cover _
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp w
    rw [order,List.mem_flatMap]
    exact ⟨z-y,(span _).mpr ((ker _).mp (by rw [map_sub,eq,sub_self])),
      List.mem_map.mpr ⟨y,hy,sub_add_cancel _ _⟩⟩

end
end Gillibert.Third.Domino
end

section
namespace Gillibert.Third.Domino
open scoped Classical
noncomputable section
variable {A P Q : Type} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]

theorem spanning (d : Color → A) (h : Rotates d) (q : A →+ P) (sur : Function.Surjective q)
    (n : q (d 1) = -q (d 0)) (t : P) :
    ∃ i j : ℤ, i • q (d 0) + j • (q (d 0) + q (d 2)) = t := by
  let u := q (d 0)
  let v := q (d 0) + q (d 2)
  let H : AddSubgroup P := {
    carrier := {t | ∃ i j : ℤ, i • u + j • v = t}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by rw [add_smul,add_smul];abel⟩
    neg_mem' := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨-i,-j,by simp [add_comm]⟩ }
  have le : H.comap q = ⊤ := by
    apply h.spans
    intro i
    fin_cases i
    · exact ⟨1,0,by simp [u]⟩
    · exact ⟨-1,0,by simp [u,n]⟩
    · exact ⟨-1,1,by simp [u,v]⟩
  obtain ⟨z,rfl⟩ := sur t
  exact (show z ∈ H.comap q by rw [le];trivial)

theorem grid_of_order (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1))
    (f : A →+ Q) (p : Q →+ P)
    (k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1))
    (l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)))
    (sur : Function.Surjective (p.comp f)) (n : f (d 1) = -f (d 0))
    (z : 4 • f (d 2) = 0) :
    Grid (p (f (d 0))) (p (f (d 0) + f (d 2))) := by
  have two : (2:ℤ) • p (f (d 0)) = 0 := by
    simpa [two_smul] using (l _).mpr (AddSubgroup.mem_zmultiples (2 • f (d 0)))
  refine ⟨two,?_,?_,?_⟩
  · have a : (4:ℤ) • p (f (d 0)) = 0 := by
      rw [show (4:ℤ) = 2*2 by decide,mul_smul,two,smul_zero]
    have b : (4:ℤ) • p (f (d 2)) = 0 := by
      rw [show (4:ℤ) = ↑(4:ℕ) from rfl,natCast_zsmul]; simpa using congrArg p z
    rw [map_add,smul_add,a,b,add_zero]
  · intro i j rel
    rw [← map_zsmul p,← map_zsmul p,← map_add p,l] at rel
    obtain ⟨r,e⟩ := AddSubgroup.mem_zmultiples_iff.mp rel
    have mem : i • d 0 + j • (d 0 + d 2) - r • (2 • d 0) ∈ AddSubgroup.zmultiples (d 0+d 1) := by
      rw [← k,map_sub,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_nsmul,e,sub_self]
    obtain ⟨s,w⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
    have u := independent d h m ord (i+j-2*r-s) (-s) j (by
      convert sub_eq_zero.mpr w.symm using 1
      module)
    omega
  · intro t
    rw [map_add]
    exact spanning d h _ sur (by simp [n]) t

theorem four [Finite A] (d : Color → A) (h : Rotates d) (m : width d = 4)
    (ord : 4 ∣ addOrderOf (d 0 - d 1)) : Trace d := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (d 0+d 1))
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 • f (d 0)))
  have k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have n : f (d 1) = -f (d 0) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← map_add]
    exact (k _).mpr (AddSubgroup.mem_zmultiples _)
  have z : 4 • f (d 2) = 0 := by
    have s := period_sum d h
    rw [m,total] at s
    have v := congrArg f s
    rwa [map_nsmul,map_add,map_add,n,add_neg_cancel,zero_add,map_zero] at v
  have sur : Function.Surjective (p.comp f) :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  apply lift d f k (QuotientAddGroup.mk'_surjective _)
  exact plan _ p l n z (grid_of_order d h m ord f p k l sur n z)


end
end Gillibert.Third.Domino
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem path_of_trace (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (q : Trace (dir (a*b⁻¹) (a⁻¹*b))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  obtain ⟨d,all⟩ := present p hc out
  obtain ⟨w,inside,nd,ch,span⟩ := route_of_trace _ _ q
  exact d.path all w inside nd ch span

theorem thin_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have t : ¬2 ∣ width d := fun v => two (dvd_trans v divides)
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  exact .inr (trace d (rotates x y) (by omega))

variable [IsMulCommutative (commutator G)]

theorem path_small (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (m : a*b⁻¹ ∈ commutator G) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have n : a⁻¹*b ∈ commutator G := by
    rw [ab_eq,map_mul,map_inv,mul_inv_eq_one] at m
    rw [ab_eq,map_mul,map_inv,m,inv_mul_cancel]
  exact p.trace_short hc vt (.inl (setLike_mul_comm n m))

theorem both_thin (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 1)
    (n : width (dir (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  have cy := cyclic_of_fixed _ _ m _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube)
  have r := rotates (a*b⁻¹) (a⁻¹*b)
  obtain ⟨u,v⟩ := present p hc out
  exact Cuts.path u v (first_fill _ r m cy) (second_fill _ r m cy)

/-- Two cyclic subgroups of order three with abelian derived group of order prime to six. -/
theorem prime_six (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (two : ¬2 ∣ Nat.card (commutator G)) (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases thin_or_trace p xx two three with h|h
  · rcases thin_or_trace p.right_inv z two three with k|k
    · exact both_thin p hc out xx zz h k
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}

theorem narrow_or_trace (p : Pair s t a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (out : a*b⁻¹ ∉ commutator G) (three : ¬3 ∣ Nat.card (commutator G)) :
    width (dir (a*b⁻¹) (a⁻¹*b)) = 1 ∨ width (dir (a*b⁻¹) (a⁻¹*b)) = 4 ∨
    Trace (dir (a*b⁻¹) (a⁻¹*b)) := by
  let x := a*b⁻¹
  let y := a⁻¹*b
  let d := dir x y
  have pos : 0 < width d := addOrderOf_pos _
  have divides : width d ∣ Nat.card (commutator G) := by
    refine dvd_trans ((measure x y (fun h => out (domain_le p h)) (orderOf (y*x))).mpr ?_)
      ((commutator G).orderOf_dvd_natCard (domain_le p (start x y)))
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _
  have f : ¬3 ∣ width d := fun v => three (dvd_trans v divides)
  by_cases e : width d = 1
  · exact .inl e
  by_cases q : width d = 4
  · exact .inr (.inl q)
  exact .inr (.inr (trace d (rotates x y) (by omega)))

variable [IsMulCommutative (commutator G)]

theorem help_thin {c : G} (p : Pair s t a b) (hc' : c = b⁻¹) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*c⁻¹) (a⁻¹*c))]
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 4)
    (n : width (dir (a*c⁻¹) (a⁻¹*c)) = 1) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  subst c
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have q := domain_exact p.right_inv hc z
  have e := q.trans (domain_exact p hc xx).symm
  have k := full_inner _ _ (fun h => z (domain_le p.right_inv h)) n
  let d := dir (a*b⁻¹) (a⁻¹*b)
  let u := cost d [2,0,2] + d 0
  have ok := able_of_fixed _ _ _ _ e k (by rw [inv_inv]; exact fixed_raw p.acube p.bcube) u
  have l : Spell d (width d) (u-d 0) := by
    refine ⟨[2,0,2],⟨rfl,rfl,by decide⟩,m.symm,?_⟩
    rw [show u = _ from rfl,add_sub_cancel_right]
  exact path_of_trace p hc out (from_able _ (rotates _ _) l ok)

omit [Finite G] in
theorem pin {v : G} (hv : v = a*b) (hb : b^3=1)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain v (a⁻¹*b⁻¹))]
    (e : domain v (a⁻¹*b⁻¹) = commutator G)
    (n : width (dir v (a⁻¹*b⁻¹)) = 4) :
    4 ∣ addOrderOf (dir (a*b⁻¹) (a⁻¹*b) 0 - dir (a*b⁻¹) (a⁻¹*b) 1) := by
  subst v
  exact locked hb e n

/-- Two cyclic subgroups of order three with abelian derived group of order prime to three. -/
theorem metabelian (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ha : orderOf a = 3) (hb : orderOf b = 3)
    (three : ¬3 ∣ Nat.card (commutator G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have oa : a ∉ commutator G := fun h =>
    three (ha ▸ (commutator G).orderOf_dvd_natCard h)
  have ob : b ∉ commutator G := fun h =>
    three (hb ▸ (commutator G).orderOf_dvd_natCard h)
  by_cases xx : a*b⁻¹ ∈ commutator G
  · exact path_small p hc vt xx
  by_cases z : a*(b⁻¹)⁻¹ ∈ commutator G
  · exact path_small p.right_inv hc vt z
  have zz : a*b ∉ commutator G := by simpa using z
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  rcases narrow_or_trace p xx three with h|h|h
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact both_thin p hc out xx zz h k
    · exact help_thin p.right_inv (inv_inv b).symm hc other z xx k h
    · exact path_of_trace p.right_inv hc other k
  · rcases narrow_or_trace p.right_inv z three with k|k|k
    · exact help_thin p rfl hc out xx zz h k
    · have r := pin (show a*(b⁻¹)⁻¹ = a*b by rw [inv_inv]) p.bcube
        (domain_exact p.right_inv hc z) k
      exact path_of_trace p hc out (Domino.four _ (rotates _ _) h r)
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Six
open Gillibert.Third Gillibert.Two
noncomputable section

variable {G : Type} [Group G] [IsMulCommutative (commutator G)]
  {a b : G}

def diff (x : G) : commutator G →* commutator G where
  toFun u := u * (act x u)⁻¹
  map_one' := by simp
  map_mul' u v := by rw [map_mul,mul_inv_rev]; ac_rfl

theorem diff_act (x b : G) (u : commutator G) :
    diff x (act b u) = act b (diff x u) := by
  simp only [diff,MonoidHom.coe_mk,OneHom.coe_mk,map_mul,map_inv,act_comm b x]

omit [IsMulCommutative (commutator G)] in
theorem other (a b : G) : elem a b = (act b (elem a b⁻¹))⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv,act_coe]
  simp [elem,mul_assoc]

theorem relation (ha : a^3 = 1) (hb : b^3 = 1) :
    (diff (a*b⁻¹) (elem a b) : G) = (a*b)^3 := by
  have E : act (a*b⁻¹) (elem a b) = (act a (elem a b⁻¹))⁻¹ := by
    rw [other a b,map_inv,act_comm b (a*b⁻¹),← act_mul,inv_mul_cancel_right]
  change ((elem a b * (act (a*b⁻¹) (elem a b))⁻¹ : commutator G) : G) = _
  rw [E,inv_inv,mul_comm,Subgroup.coe_mul,act_coe]
  have aa : a⁻¹ * a⁻¹ = a := by
    rw [← mul_inv_rev,cube_mul ha,inv_inv]
  simp only [elem,inv_inv]
  calc
    _ = (a⁻¹ * a⁻¹) * b * a * b⁻¹ * b⁻¹ * a * b := by group
    _ = _ := by rw [aa,mul_assoc _ b⁻¹ b⁻¹,← mul_inv_rev,cube_mul hb,inv_inv]; simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem reverse {x z w : G} (t : commutator G)
    (ht : (t:G) = w*z)
    (hc : (diff x t : G) = z^3)
    (fixed : x⁻¹ * (raw z w 0 * (raw z w 1)⁻¹) * x = raw z w 0 * (raw z w 1)⁻¹ ∧
      x⁻¹ * (raw z w 1 * (raw z w 2)⁻¹) * x = raw z w 1 * (raw z w 2)⁻¹)
    (u : (w*z)^3 ∈ inner z w) :
    ∃ k : ℤ, (diff x t)^3 = diff x (diff x t)^k := by
  let U := (Subgroup.zpowers (diff x (diff x t))).comap (diff x)
  let H := U.map (commutator G).subtype
  have fixed_mem {v : G} (m : v ∈ commutator G) (e : x⁻¹*v*x=v) : v ∈ H := by
    let r : commutator G := ⟨_,m⟩
    have q : act x r = r := Subtype.ext ((act_coe _ _).trans e)
    have one : diff x r = 1 := by change r * (act x r)⁻¹ = _;rw [q,mul_inv_cancel]
    exact ⟨r,Subgroup.mem_comap.mpr (by rw [one];exact Subgroup.one_mem _),rfl⟩
  have member (i : Color) : raw z w i ∈ commutator G := by
    rw [raw,← ht]
    rw [← act_coe];exact (act (z^i.val) t).2
  have sub : inner z w ≤ H := by
    rw [Third.inner,Subgroup.closure_le]
    rintro g (rfl|rfl|rfl)
    · exact ⟨diff x t,Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _),hc⟩
    · exact fixed_mem ((commutator G).mul_mem (member _) ((commutator G).inv_mem (member _))) fixed.1
    · exact fixed_mem ((commutator G).mul_mem (member _) ((commutator G).inv_mem (member _))) fixed.2
  obtain ⟨r,hr,er⟩ := sub u
  have e : r = t^3 := Subtype.ext (by rw [Subgroup.coe_pow,ht];exact er)
  have f : diff x r ∈ Subgroup.zpowers (diff x (diff x t)) := hr
  rw [e,map_pow] at f
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp f
  exact ⟨k,hk.symm⟩

theorem forward (ha : a^3 = 1) (hb : b^3 = 1)
    (u : ((a⁻¹*b⁻¹)*(a*b))^3 ∈ inner (a*b) (a⁻¹*b⁻¹)) :
    let x := a*b⁻¹
    let t := elem a b⁻¹
    ∃ k : ℤ, (diff x t)^3 = diff x (diff x t)^k := by
  obtain ⟨k,hk⟩ := reverse (elem a b) rfl (relation ha hb) (fixed_raw ha hb) u
  rw [other a b,map_inv,diff_act,map_inv,diff_act,inv_pow,inv_zpow,
    ← map_pow,← map_zpow,inv_inj] at hk
  refine ⟨k,?_⟩
  have h := congrArg (act b⁻¹) hk
  rw [← act_mul,← act_mul,mul_inv_cancel] at h
  have r (q : commutator G) : act (1:G) q = q := by apply Subtype.ext; simp [act_coe]
  rwa [r,r] at h

end
end Gillibert.Six
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Six
open Gillibert.Third Gillibert.Two
noncomputable section

variable {A : Type} [AddCommGroup A]

def Linked (d : Color → A) : Prop :=
  ∃ k : ℤ, (3:ℤ) • (d 0 - d 1) = k • ((d 0-d 1) - (d 1-d 2)) ∧
    (3:ℤ) • (d 1 - d 2) = k • ((d 1-d 2) - (d 2-d 0))

variable {G : Type} [Group G] {a b x y : G}

theorem zval [IsMulCommutative (domain x y)] (v : domain x y) (k : ℤ) :
    val x y (v^k) = k • val x y v := by
  cases k with
  | ofNat n => exact (by rw [Int.ofNat_eq_natCast,zpow_natCast,natCast_zsmul,val_pow])
  | negSucc n =>
    rw [zpow_negSucc,val_inv,val_pow,Int.negSucc_eq,neg_smul,← Nat.cast_succ,natCast_zsmul]

variable [IsMulCommutative (commutator G)]

theorem project [IsMulCommutative (domain x y)] (t : commutator G) (ht : (t:G) = y*x)
    (link : ∃ k : ℤ, (diff x t)^3 = diff x (diff x t)^k) :
    Linked (dir x y) := by
  let v := pivot x y 0 * (pivot x y 1)⁻¹
  have r : (v:G) = (diff x t : G) := by
    change (v:G) = ((t * (act x t)⁻¹ : commutator G) : G)
    simp only [v,pivot,Subgroup.coe_mul,Subgroup.coe_inv,act_coe,ht]
    simp [raw]
  have s : ((v * (rotation x y v)⁻¹ : domain x y) : G) = (diff x (diff x t) : G) := by
    change _ = ((diff x t * (act x (diff x t))⁻¹ : commutator G) : G)
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,rotated,r,act_coe]
  obtain ⟨k,hk⟩ := link
  have eq : v ^ 3 = (v * (rotation x y v)⁻¹)^k := by
    apply Subtype.ext
    rw [Subgroup.coe_pow,r,Subgroup.coe_zpow,s,← Subgroup.coe_pow,← Subgroup.coe_zpow,hk]
  have e := congrArg (val x y) eq
  have m : val x y v = dir x y 0 - dir x y 1 := by rw [show v = _ from rfl,val_mul,val_inv,sub_eq_add_neg];rfl
  obtain ⟨a,b,c⟩ := turns x y
  rw [val_pow,zval,val_mul _ _ v ((rotation x y v)⁻¹),val_inv _ _ (rotation x y v),← sub_eq_add_neg,← turn_val,m,map_sub,a,b] at e
  have w : (3:ℕ) • (dir x y 0 - dir x y 1) = (3:ℤ) • (dir x y 0 - dir x y 1) :=
    (natCast_zsmul _ _).symm
  rw [w] at e
  exact ⟨k,e,by simpa only [map_zsmul,map_sub,a,b,c] using congrArg (turn x y) e⟩

theorem linked {S : Set G} {s t : S} {c : G} (p : Pair s t a b) (e : c = b⁻¹)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*c⁻¹) (a⁻¹*c))]
    (zz : a*b ∉ commutator G)
    (m : width (dir (a*c⁻¹) (a⁻¹*c)) = 3) : Linked (dir (a*b⁻¹) (a⁻¹*b)) := by
  subst c
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have e := (measure _ _ (fun h => z (domain_le p.right_inv h)) 3).mp (by rw [m])
  rw [inv_inv] at e
  exact project (elem a b⁻¹) (by simp [elem]) (forward p.acube p.bcube e)

end
end Gillibert.Six
end

section
open scoped Classical
namespace Gillibert.Third
noncomputable section
namespace Weave
variable {A V : Type} [AddCommGroup A] [Finite A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

structure Arc (Γ : SimpleGraph V) (w : List V) (x y : V) (J : V → Prop) : Prop where
  start : w.head? = some x
  stop : w.getLast? = some y
  line : w.IsChain Γ.Adj
  nd : w.Nodup
  span : ∀ a, a ∈ w ↔ J a

abbrev q (e : A) := QuotientAddGroup.mk' (AddSubgroup.zmultiples e)

def line (e x : A) := (List.range (addOrderOf e)).map (fun i => x + i • e)

theorem line_data (e x : A) :
    (line e x).head? = some x ∧ (line e x).getLast? = some (x-e) ∧
    (line e x).Nodup ∧ (line e x).IsChain (fun a b => b = a+e ∧ b ≠ x) ∧
    ∀ z, z ∈ line e x ↔ q e z = q e x := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos e).ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [line,h,List.range_succ_eq_map]
  · have last : k • e = -e := eq_neg_of_add_eq_zero_left
      (by rw [← succ_nsmul,← Nat.succ_eq_add_one,← h,addOrderOf_nsmul_eq_zero])
    simp [line,h,List.range_succ,last,sub_eq_add_neg]
  · apply List.nodup_range.map_on
    intro i hi j hj eq
    simpa only [add_right_inj,nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)] using eq
  · rw [line,List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i hi
    refine ⟨by rw [succ_nsmul,add_assoc],?_⟩
    intro z
    have d := Nat.le_of_dvd (Nat.succ_pos i) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (i+1) • e = 0 by simpa using z))
    omega
  · intro z
    have ker (w : A) : q e w = 0 ↔ w ∈ AddSubgroup.zmultiples e := QuotientAddGroup.eq_zero_iff _
    rw [line,List.mem_map,← sub_eq_zero,← map_sub,ker,
      ← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,by abel⟩
    · rintro ⟨i,h⟩
      exact ⟨i % addOrderOf e,List.mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _)),
        by simp [h]⟩

theorem stripe (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
    (e b x : A)
    (first : ∀ a, q e a = q e x → Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, q e a = q e x → a+e ≠ x → Γ.Adj (v (a-b)) (s (a+e))) :
    ∃ w, Arc Γ w (s x) (v (x-e-b))
      (fun z => ∃ a, q e a = q e x ∧ (z ∈ l a ∨ z ∈ r (a-b))) := by
  let p := Equiv.subRight b
  let f := fun a => l a ++ r (a-b)
  obtain ⟨head,last,nd,ch,span⟩ := line_data e x
  refine ⟨(line e x).flatMap f,⟨?_,?_,?_,pieces_unique rows sep p p.injective _ nd,?_⟩⟩
  · cases h : line e x with
    | nil => simp [h] at head
    | cons a xs =>
      simp [h] at head
      subst a
      rw [List.flatMap_cons,List.head?_append]
      simp [f,(rows _).start]
  · obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp last
    rw [hy,List.flatMap_append,List.getLast?_append]
    simp [f,(rows _).last']
  · have step (a) (ha : a ∈ line e x) : (f a).IsChain Γ.Adj := by
      apply (rows a).left.append (rows (a-b)).right
      simpa [(rows a).last,(rows (a-b)).start'] using first a ((span _).mp ha)
    have aux (w : List A) (inside : ∀ z ∈ w, z ∈ line e x)
        (hs : w.IsChain (fun a b => b=a+e ∧ b ≠ x)) : (w.flatMap f).IsChain Γ.Adj := by
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [List.flatMap_cons]
        apply (step a (inside _ List.mem_cons_self)).append
          (ih (fun z h => inside _ (List.mem_cons_of_mem _ h)) hs.of_cons)
        intro c hc d hd
        simp [f,(rows _).last'] at hc
        subst c
        cases w with
        | nil => simp at hd
        | cons z w =>
          simp [f,(rows _).start] at hd
          subst d
          obtain ⟨rfl,n⟩ := hs.rel
          exact second a ((span _).mp (inside _ List.mem_cons_self)) n
    exact aux _ (fun z h => h) ch
  · intro z
    simp only [List.mem_flatMap,span,f,List.mem_append]

end Weave
end
end Gillibert.Third
end

section
open scoped Classical
namespace Gillibert.Third.Weave
noncomputable section
variable {A V : Type} [AddCommGroup A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem negative (e a b : A) : q (-e) a = q (-e) b ↔ q e a = q e b := by
  have eq (c) : q c a = q c b ↔ a-b ∈ AddSubgroup.zmultiples c := by
    rw [← sub_eq_zero,← map_sub]; exact QuotientAddGroup.eq_zero_iff _
  rw [eq,eq,AddSubgroup.zmultiples_neg]

theorem same (b c : A) : q (c-b) c = q (c-b) b := by
  rw [← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)

abbrev Grouping (l r : A → List V) (b c : A) (i : A ⧸ AddSubgroup.zmultiples (c-b))
    (z : V) := ∃ a, q (c-b) a = i ∧ (z ∈ l a ∨ z ∈ r (a-b))

def Initial (s t : A → V) (rev : Bool) (x : A) := if rev then t x else s x

variable (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b)
    (b c : A)

include rows sep in
theorem disjoint {i j} {z : V} (hi : Grouping l r b c i z) (hj : Grouping l r b c j z) : i=j := by
  obtain ⟨x,rfl,hx⟩ := hi
  obtain ⟨y,rfl,hy⟩ := hj
  rcases hx with a|a <;> rcases hy with d|d
  · exact congrArg (q _) (sep x y z ((rows x).span z |>.mp (List.mem_append_left _ a))
      ((rows y).span z |>.mp (List.mem_append_left _ d)))
  · exact (different rows sep a d).elim
  · exact (different rows sep d a).elim
  · exact congrArg (q _) (sub_left_inj.mp (sep _ _ z
      ((rows _).span z |>.mp (List.mem_append_right _ a))
      ((rows _).span z |>.mp (List.mem_append_right _ d))))

variable [Finite A] (first : ∀ a, Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, a+c ≠ 0 → Γ.Adj (v a) (s (a+c)))
    (restoreL : ∀ a, Γ.Adj (u a) (s a)) (restoreR : ∀ a, Γ.Adj (v a) (t a))

include rows sep first second restoreL restoreR in
theorem strip_path (rev : Bool) (x : A)
    (start : q (c-b) x = 0 → x=0 ∧ rev=false) :
    ∃ (y : A) (w : List V) (j : V), q (c-b) y = q (c-b) x - q (c-b) b ∧
      Arc Γ w (Initial s t rev x) j (Grouping l r b c (q (c-b) x)) ∧
      Γ.Adj j (Initial s t (!rev) y) := by
  let e := c-b
  cases rev with
  | false =>
    have step (a) (h : q e a = q e x) (m : a+e ≠ x) :
        Γ.Adj (v (a-b)) (s (a+e)) := by
      have n : a+e ≠ 0 := by
        intro z
        have h' : q e x = 0 := by rw [← h,← show q e (a+e) = q e a by rw [map_add,
          show q e e = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples e),
          add_zero],z,map_zero]
        exact m (z.trans (start h').1.symm)
      rw [show a+e=a-b+c by unfold e;abel] at n ⊢
      exact second _ n
    obtain ⟨w,hn⟩ := stripe rows sep e b x (fun a _ => first a) step
    refine ⟨x-e-b,w,_,?_,hn,restoreR _⟩
    rw [map_sub,map_sub,show q (c-b) e = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _),sub_zero]
  | true =>
    have flip (a) : Row Γ (l a).reverse (r a).reverse (t a) (s a) (v a) (u a) (P a) := by
      have h := rows a
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [List.isChain_reverse]; exact h.left.imp (fun {_ _} x => x.symm)
      · rw [List.isChain_reverse]; exact h.right.imp (fun {_ _} x => x.symm)
      · simpa only [List.nodup_append,List.nodup_reverse,List.mem_reverse] using h.both
      · simpa using h.last
      · simpa using h.start
      · simpa using h.last'
      · simpa using h.start'
      · intro z; simpa using h.span z
    have front (a) (h : q (-e) a = q (-e) x) : Γ.Adj (s a) (v (a-c)) := by
      have n : a ≠ 0 := by
        intro z
        rw [z] at h
        have k : q e x = 0 := by rw [(negative _ _ _).mp h.symm,map_zero]
        cases (start k).2
      simpa using (second (a-c) (by simpa using n)).symm
    have back (a) (_ : q (-e) a = q (-e) x) (_ : a + -e ≠ x) :
        Γ.Adj (u (a-c)) (t (a + -e)) := by
      have h := (first (a + -e)).symm
      rwa [show a + -e - b = a-c by unfold e;abel] at h
    obtain ⟨w,hn⟩ := stripe flip sep (-e) c x front back
    refine ⟨x- -e-c,w,_,?_,⟨hn.start,hn.stop,hn.line,hn.nd,?_⟩,restoreL _⟩
    · rw [show x- -e-c = x-b by unfold e;abel,map_sub]
    intro z
    rw [hn.span]
    simp only [negative,List.mem_reverse]
    constructor
    · rintro ⟨a,h,m|m⟩
      · exact ⟨a,h,.inl m⟩
      · refine ⟨a-c+b,?_,.inr (by simpa using m)⟩
        rw [map_add,map_sub,same,sub_add_cancel]; exact h
    · rintro ⟨a,h,m|m⟩
      · exact ⟨a,h,.inl m⟩
      · refine ⟨a-b+c,?_,.inr (by simpa using m)⟩
        rw [map_add,map_sub,show q e c = q e b from same _ _,sub_add_cancel]; exact h

end
end Gillibert.Third.Weave
end

section
open scoped Classical
namespace Gillibert.Third.Weave
noncomputable section
variable {A V : Type} [AddCommGroup A] [Finite A] {Γ : SimpleGraph V}
    {l r : A → List V} {s t u v : A → V} {P : A → V → Prop}

theorem generator {b c : A} (h : Fills (c+b)) : Fills (-q (c-b) b) := by
  apply sufficient
  intro H m
  apply top_unique
  intro i _
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (c-b)) i
  obtain ⟨k,rfl⟩ := h z
  change q (c-b) (k • (c+b)) ∈ H
  rw [map_nsmul,map_add,same]
  exact H.nsmul_mem (H.add_mem (H.neg_mem_iff.mp m) (H.neg_mem_iff.mp m)) _

theorem weave [DecidableEq V]
    (rows : ∀ a, Row Γ (l a) (r a) (s a) (t a) (u a) (v a) (P a))
    (sep : ∀ a b z, P a z → P b z → a = b) (cover : ∀ z, ∃ a, P a z)
    (b c : A) (gen : Fills (c+b))
    (first : ∀ a, Γ.Adj (t a) (u (a-b)))
    (second : ∀ a, a+c ≠ 0 → Γ.Adj (v a) (s (a+c)))
    (restoreL : ∀ a, Γ.Adj (u a) (s a)) (restoreR : ∀ a, Γ.Adj (v a) (t a)) :
    ∃ (x y : V) (w : Γ.Walk x y), w.IsHamiltonian := by
  let Q := A ⧸ AddSubgroup.zmultiples (c-b)
  let f := q (c-b)
  let G := Grouping l r b c
  have aux (w : List Q) (rev : Bool) (x : A) (start : f x = 0 → x=0 ∧ rev=false)
      (ch : (f x :: w).IsChain (fun i j => j=i+ -f b ∧ j ≠ 0)) (nd : (f x :: w).Nodup) :
      ∃ (z : List V) (j : V), Arc Γ z (Initial s t rev x) j (fun a => ∃ i ∈ f x :: w, G i a) := by
    induction w generalizing rev x with
    | nil =>
      obtain ⟨y,z,j,_,arc,_⟩ := strip_path rows sep b c first second restoreL restoreR rev x start
      exact ⟨z,j,by simpa [f,G] using arc⟩
    | cons i w ih =>
      obtain ⟨y,z,j,ey,arc,adj⟩ := strip_path rows sep b c first second restoreL restoreR rev x start
      obtain ⟨e,n⟩ := ch.rel
      have eq : i = f y := e.trans ((sub_eq_add_neg (f x) (f b)).symm.trans ey.symm)
      clear e
      subst i
      obtain ⟨a,d,rest⟩ := ih (!rev) y (fun h => (n h).elim) ch.of_cons (List.nodup_cons.mp nd).2
      refine ⟨z ++ a,d,⟨by rw [List.head?_append,arc.start]; rfl,
        by rw [List.getLast?_append,rest.stop];rfl,
        arc.line.append rest.line ?_,List.nodup_append.mpr ⟨arc.nd,rest.nd,?_⟩,?_⟩⟩
      · simpa [arc.stop,rest.start] using adj
      · rintro p hp q' hq rfl
        obtain ⟨u,hu,h⟩ := (rest.span _).mp hq
        have k : f x = u := disjoint rows sep b c ((arc.span _).mp hp) h
        exact (List.nodup_cons.mp nd).1 (k.symm ▸ hu)
      · intro w'
        rw [List.mem_append,arc.span,rest.span]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,G,f]
  have h := generator gen
  obtain ⟨w,nd,all,ch⟩ := h.tour
  have k : w.head? = some (f 0) := by
    rw [map_zero]
    cases w with
    | nil => exact (List.not_mem_nil (all 0)).elim
    | cons i w =>
      suffices i = 0 by simp [this]
      have m (i : Q) (v : List Q) (r : (i::v).IsChain (fun i j => j=i+ -f b ∧ j ≠ 0)) : 0 ∉ v := by
        induction v generalizing i with
        | nil => simp
        | cons j v ih =>
          exact fun t => (List.mem_cons.mp t).elim (fun e => r.rel.2 e.symm)
            (ih j r.of_cons)
      exact ((List.mem_cons.mp (all 0)).resolve_right (m i w ch)).symm
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp k
  obtain ⟨z,j,arc⟩ := aux tail false 0 (fun _ => ⟨rfl,rfl⟩) ch nd
  have span (v' : V) : v' ∈ z := by
    obtain ⟨a,hs⟩ := cover v'
    rcases List.mem_append.mp ((rows _).span _ |>.mpr hs) with k|k
    · exact (arc.span _).mpr ⟨_,all _,a,rfl,.inl k⟩
    · exact (arc.span _).mpr ⟨_,all _,a+b,rfl,.inr (by simpa using k)⟩
  exact path_of_order _ (List.ne_nil_of_mem (span j)) arc.line arc.nd span

end
end Gillibert.Third.Weave
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two
noncomputable section

theorem single_fill {A : Type} [AddCommGroup A] [Finite A]
    (d : Color → A) (h : Rotates d) (odd : ¬2 ∣ width d) (cy : IsAddCyclic A) :
    Fills (d 2 + d 0) := by
  obtain ⟨f,s,t,u⟩ := h.turn
  apply sufficient
  intro H m
  have v := carries cy f H m
  rw [map_add,u,s] at v
  have w := carries cy f H v
  rw [map_add,s,t] at w
  have le : base d ≤ H := basis d H (by convert H.sub_mem m w using 1;abel)
    (by convert H.sub_mem v w using 1;abel)
  have p := le (show width d • d 0 ∈ base d by rw [← kill,map_nsmul,width,addOrderOf_nsmul_eq_zero])
  have two : 2 • d 0 ∈ H := by convert H.sub_mem (H.add_mem v m) w using 1; abel
  have e : width d = width d / 2 * 2 + 1 := by omega
  have z : d 0 ∈ H := by
    rw [e] at p
    rw [add_smul,mul_smul,one_smul] at p
    exact (H.add_mem_cancel_left (H.nsmul_mem two _)).mp p
  have y : d 1 ∈ H := s ▸ carries cy f H z
  have x : d 2 ∈ H := t ▸ carries cy f H y
  apply h.spans
  intro i
  fin_cases i
  · exact z
  · exact y
  · exact x

namespace Cuts
variable {G V : Type} [Group G] [Finite G] {Γ : SimpleGraph V} [DecidableEq V]
    {x y : G} [IsMulCommutative (domain x y)] {L R : G → V}

theorem extended
    (D : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (all : ∀ a, ∃ t ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L t ∨ a = R t)
    (h : Fills (dir x y 2 + dir x y 0)) :
    ∃ (s t : V) (q : Γ.Walk s t), q.IsHamiltonian := by
  let K := Subgroup.zpowers x ⊔ Subgroup.zpowers y
  have sub : domain x y ≤ K :=
    domain_sub _ _ D.gen (Subgroup.zpowers_le.mp le_sup_right)
  have inz (w) : z x y h w ∈ K := K.mul_mem (K.pow_mem D.gen 2) (sub (v x y h w).2)
  choose l r rows using fun w => single_row D (inz w) (together x y h w)
  refine Weave.weave rows ?_ ?_ (dir x y 0) (dir x y 2) h ?_ ?_ ?_ ?_
  · intro a b q qa qb
    have e := D.disjoint (inz a) (inz b) qa qb
    rw [z,z,fiber_power,fiber_power,val_fiber,v_val,v_val] at e
    exact e
  · intro a
    obtain ⟨t,kt,pair⟩ := all a
    obtain ⟨b,hb⟩ := factors x y kt
    refine ⟨val x y b,t,?_,pair⟩
    rw [z,fiber_power,← hb,val_fiber,v_val]
  · intro w
    rw [initial]
    exact (D.link _ (K.mul_mem (K.inv_mem D.gen) (inz _))).symm
  · intro w nz
    rw [final x y h _ nz]
    exact D.link _ (sub (u x y h _).2)
  · intro w
    simpa using D.step _ (K.mul_mem (K.inv_mem D.gen) (inz w))
  · intro w
    exact (D.base _ (sub (u x y h _).2)).symm


end Cuts
end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Third
open Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section
variable {A : Type} [AddCommGroup A]

theorem cyclic_able (d : Color → A) (h : Rotates d) (cy : IsAddCyclic A) (u : A) :
    Able d u := by
  obtain ⟨f,s,t,_⟩ := h.turn
  intro H _ v
  have w := carries cy f H v
  rw [map_sub,s,t] at w
  rw [base,AddSubgroup.closure_le]
  rintro z (rfl|rfl)
  · exact v
  · exact w

theorem six_or_four [Finite A] (d : Color → A) (h : Rotates d)
    (tiny : width d = 4 ∨ width d = 6) (ok : ∀ u, Able d u) : Trace d := by
  obtain ⟨l,g,e⟩ : ∃ l, Good l ∧ l.length+1 = width d := by
    rcases tiny with v|v
    · exact ⟨[2,0,2],⟨rfl,rfl,by decide⟩,v.symm⟩
    · exact ⟨[2,0,2,0,2],⟨rfl,rfl,by decide⟩,v.symm⟩
  apply from_able d h _ (ok (cost d l + d 0))
  exact ⟨l,g,e,(add_sub_cancel_right _ _).symm⟩

theorem cyclic_case [Finite A] (d : Color → A) (h : Rotates d)
    (cy : IsAddCyclic A) : Fills (d 2 + d 0) ∨ Trace d := by
  by_cases odd : 2 ∣ width d
  · right
    have pos : 0 < width d := addOrderOf_pos _
    by_cases v : width d = 4 ∨ width d = 6
    · exact six_or_four d h v (cyclic_able d h cy)
    exact trace d h (by omega)
  · exact .inl (single_fill d h odd cy)

variable {G : Type} [Group G] {S : Set G} {s t : S} {a b : G}
variable (x y : G) [IsMulCommutative (domain x y)]

theorem of_generator (c : G) (mc : c ∈ domain x y)
    (span : domain x y ≤ Subgroup.zpowers (x^3) ⊔ Subgroup.zpowers c) :
    IsAddCyclic (Coord x y) := by
  let t : domain x y := ⟨c,mc⟩
  let Q := AddSubgroup.zmultiples (val x y t)
  let H : Subgroup G := {
    carrier := {z | ∃ u : domain x y, (u:G) = z ∧ val x y u ∈ Q}
    one_mem' := ⟨1,rfl,by rw [(val_zero x y _).mpr (Subgroup.one_mem _)]; exact Q.zero_mem⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
      exact ⟨u*v,rfl,by rw [val_mul]; exact Q.add_mem hu hv⟩
    inv_mem' := by
      rintro _ ⟨u,rfl,hu⟩
      exact ⟨u⁻¹,rfl,by rw [val_inv]; exact Q.neg_mem hu⟩ }
  have le : domain x y ≤ H := span.trans (sup_le
    (Subgroup.zpowers_le.mpr ⟨root x y,rfl,by rw [val_cube]; exact Q.zero_mem⟩)
    (Subgroup.zpowers_le.mpr ⟨t,rfl,AddSubgroup.mem_zmultiples _⟩))
  apply isAddCyclic_iff_exists_zmultiples_eq_top.mpr
  refine ⟨val x y t,top_unique ?_⟩
  intro w _
  obtain ⟨v,rfl⟩ := val_onto x y w
  obtain ⟨s,e,h⟩ := le v.2
  rwa [← show s = v from Subtype.ext e]

theorem cyclic_path [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (cy : IsAddCyclic (Coord (a*b⁻¹) (a⁻¹*b))) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  rcases cyclic_case _ (rotates _ _) cy with h|h
  · obtain ⟨d,k⟩ := present p hc out
    exact Cuts.extended d k h
  · exact path_of_trace p hc out h

theorem generated_by_two [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (out : a ∉ kernelPair a b)
    [IsMulCommutative (commutator G)]
    (proper : a*b⁻¹ ∉ commutator G)
    (c : G) (mc : c ∈ commutator G)
    (span : commutator G ≤ Subgroup.zpowers ((a*b⁻¹)^3) ⊔ Subgroup.zpowers c) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have e := domain_exact p hc proper
  have co : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [e]; infer_instance
  exact cyclic_path p hc out (of_generator _ _ c (e.symm ▸ mc) (e.le.trans span))


end
end Gillibert.Third
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Six
open Gillibert.Third Gillibert.Two
noncomputable section

variable {A : Type} [AddCommGroup A] (d : Color → A)

theorem triple (e : Linked d) :
    (3:ℤ) • (d 1 - d 2) ∈ AddSubgroup.zmultiples (d 0 - d 1) := by
  obtain ⟨k,h,r⟩ := e
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨3*k-6,?_⟩
  rw [r,← sub_eq_zero]
  convert congrArg ((-2:ℤ) • ·) (sub_eq_zero.mpr h) using 1 <;> module

theorem triple_base (e : Linked d) (v : A) (hv : v ∈ base d) :
    (3:ℤ) • v ∈ AddSubgroup.zmultiples (d 0 - d 1) := by
  let L := AddSubgroup.zmultiples (d 0 - d 1)
  let m := (3:ℤ) • AddMonoidHom.id A
  have inc : base d ≤ L.comap m := by
    rw [base,AddSubgroup.closure_le]
    rintro u (rfl|rfl)
    · exact L.zsmul_mem (AddSubgroup.mem_zmultiples _) _
    · exact triple d e
  exact inc hv

theorem four [Finite A] (h : Rotates d) (m : width d = 4) (e : Linked d) : Trace d := by
  let u := cost d [2,0,2] + d 0
  have l : Spell d (width d) (u-d 0) := by
    refine ⟨[2,0,2],⟨rfl,rfl,by decide⟩,m.symm,?_⟩
    rw [show u = _ from rfl,add_sub_cancel_right]
  apply from_able d h l
  intro H mov edge
  rw [base,AddSubgroup.closure_le]
  rintro v (rfl|rfl)
  · exact edge
  · have a := (AddSubgroup.zmultiples_le.mpr edge) (triple d e)
    have z := period_sum d h
    rw [m,total] at z
    have mem : (4:ℤ) • (d 1-d 2) ∈ H := by
      have j : (4:ℤ) • (d 1-d 2) = (-6:ℤ) • u - (-4:ℤ) • (d 0-d 1) -
          (-2:ℤ) • (4 • (d 0 + d 1 + d 2)) := by
        simp only [u,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];module
      rw [j,z,smul_zero,sub_zero]
      exact H.sub_mem (H.zsmul_mem mov _) (H.zsmul_mem edge _)
    have f := H.sub_mem mem a
    rw [← sub_smul,show (4:ℤ)-3=1 by decide,one_smul] at f
    exact f

variable {G : Type} [Group G] (x y : G) [IsMulCommutative (domain x y)]

theorem cyclic (m : width (dir x y) = 1) (e : Linked (dir x y)) :
    IsAddCyclic (Coord x y) := by
  let c := dir x y
  let T := turn x y
  let f := AddMonoidHom.id (Coord x y) - T
  have all : ∀ a, T (T (T a)) = a := by
    let j := T.comp (T.comp T) - AddMonoidHom.id _
    have ht : j.ker = ⊤ := by
      apply spans
      intro i
      change T (T (T (dir x y i))) - dir x y i = 0
      obtain ⟨a,b,c⟩ := turns x y
      unfold T
      fin_cases i <;> simp [a,b,c]
    intro a
    exact sub_eq_zero.mp (show j a = 0 by rw [← AddMonoidHom.mem_ker,ht];trivial)
  apply isAddCyclic_iff_exists_zmultiples_eq_top.mpr
  refine ⟨c 0-c 1,top_unique ?_⟩
  intro z _
  have onto : Function.Surjective f := full_range _ _ m
  obtain ⟨v,rfl⟩ := onto z
  obtain ⟨u,rfl⟩ := onto v
  obtain ⟨a,rfl⟩ := onto u
  have eq : f (f (f a)) = (3:ℤ) • (T (T a)-T a) := by
    simp only [f,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub,all]
    module
  rw [eq]
  exact triple_base _ e _ (by rw [base_full _ (rotates _ _) m]; trivial)

end
end Gillibert.Six
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third
noncomputable section

variable {A : Type} [AddCommGroup A]

theorem square_free {u : A} (k : ℤ) (z : (3:ℤ) • u = 0)
    (e : k • k • u = 0) : k • u = 0 := by
  rw [mod3 z k]
  have t := congrArg (k • ·) z
  rw [smul_zero,smul_comm] at t
  rw [mod3 t k,mod3 z k] at e
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with v|v|v
  · rw [v,zero_smul]
  · simpa only [v,one_smul] using e
  · rw [v] at e ⊢
    have r : u = 0 := by
      convert sub_eq_zero.mpr (e.trans z.symm) using 1
      module
    rw [r,smul_zero]

theorem lock {a b c s : A} (k : ℤ)
    (z : (3:ℤ) • s = 0) (c0 : (3:ℤ) • c = 0) (defn : s = a+b+c)
    (e : (3:ℤ) • (a-b) = k • ((a-b)-(b-c)))
    (f : (3:ℤ) • (b-c) = k • ((b-c)-(c-a))) :
    (3:ℤ) • a = 0 := by
  have sa : (3:ℤ) • a = -(3:ℤ) • b := by
    rw [defn,smul_add,smul_add,c0,add_zero] at z
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left z
  have sb : (3:ℤ) • b = k • s := by
    rw [smul_sub,c0,sub_zero] at f
    rw [f,defn]
    congr 1
    rw [← sub_eq_zero]
    convert congrArg Neg.neg c0 using 1 <;> module
  have u : k • k • s = 0 := by
    have r : a-b-(b-c) = s - (3:ℤ) • b := by rw [defn];module
    rw [smul_sub,sa,r,neg_smul,sb,smul_sub] at e
    have t := congrArg (k • ·) z
    rw [smul_zero,smul_comm] at t
    calc
      _ = (3:ℤ) • k • s + (- (k • s) - k • s - (k • s - k • k • s)) := by module
      _ = _ := by rw [t,e];simp
  rw [sa,neg_smul,sb,square_free k z u,neg_zero]

variable (d : Color → A)

theorem locked (period : 3 • total d = 0) (link : Six.Linked d) :
    (3:ℤ) • project d (d 0) = 0 := by
  obtain ⟨k,e,f⟩ := link
  have z : (3:ℤ) • project d (total d) = 0 := by
    rw [← map_zsmul, show (3:ℤ) = ((3:ℕ):ℤ) from rfl,natCast_zsmul,period,map_zero]
  apply lock (b := project d (d 1)) k z (vanish2 d) (by simp [total])
  · simpa only [map_zsmul,map_sub] using congrArg (project d) e
  · simpa only [map_zsmul,map_sub] using congrArg (project d) f

theorem plane (h : Rotates d) (first : (3:ℤ) • project d (d 0) = 0)
    (flat : project d (total d) = 0) (nc : ¬ IsAddCyclic A) (i j k : ℤ) :
    project d (i • d 0 - j • d 2 + k • total d) = 0 ↔
      i%3=0 ∧ j%3=0 := by
  let L := AddSubgroup.zmultiples (d 2)
  have non : d 0 ∉ L := by
    intro m
    apply nc
    have s : total d ∈ L := (AddSubgroup.zmultiples_le.mpr (show stride d ∈ L from
      L.neg_mem (L.zsmul_mem (AddSubgroup.mem_zmultiples _) _))) ((vanish d _).mp flat)
    have g : d 1 ∈ L := by
      have q := L.sub_mem (L.sub_mem s m) (AddSubgroup.mem_zmultiples (d 2))
      simpa [total,add_assoc,add_comm,add_left_comm] using q
    apply isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    refine ⟨d 2,h.spans _ ?_⟩
    intro r
    fin_cases r
    · exact m
    · exact g
    · exact AddSubgroup.mem_zmultiples _
  have small : AddSubgroup.zmultiples (stride d) ≤ L :=
    AddSubgroup.zmultiples_le.mpr (L.neg_mem (L.zsmul_mem (AddSubgroup.mem_zmultiples _) _))
  have distinct : project d (d 2) ≠ 0 := by
    intro a
    obtain ⟨T,_,_,e⟩ := h.turn
    exact non (small ((vanish d _).mp (e ▸ move d e first a)))
  rw [map_add,map_sub,map_zsmul,map_zsmul,map_zsmul,flat,smul_zero,add_zero,
    sub_eq_zero,mod3 first,mod3 (vanish2 d)]
  constructor
  · intro r
    have rm : (i%3) • d 0 - (j%3) • d 2 ∈ L := by
      apply small
      rw [← vanish,map_sub,map_zsmul,map_zsmul,r,sub_self]
    have im : (i%3) • d 0 ∈ L := by
      simpa only [sub_add_cancel] using L.add_mem rm (L.zsmul_mem (AddSubgroup.mem_zmultiples _) (j%3))
    have zero : i%3=0 := by
      rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with v|v|v
      · exact v
      · rw [v,one_smul] at im
        exact (non im).elim
      · have z := small ((vanish d ((3:ℤ) • d 0)).mp (by rw [map_zsmul,first]))
        rw [v] at im
        apply False.elim
        apply non
        convert L.sub_mem z im using 1
        module
    rw [zero,zero_smul] at r
    exact ⟨zero,(test (vanish2 d) distinct j).mp (by rw [mod3 (vanish2 d),r])⟩
  · rintro ⟨a,b⟩
    rw [a,b,zero_smul,zero_smul]

end
end Gillibert.Belt
end

section
namespace Gillibert.Belt

def key (t : ℤ) (u : Cell) :=
  (u.1%3 + 3*((u.2.1-u.1 + (3*t)*u.2.2)%9)).toNat

def rise := key 1
def fall := key (-1)

theorem rise_bound (u : Cell) : rise u < 27 := by unfold rise key;omega
theorem fall_bound (u : Cell) : fall u < 27 := by unfold fall key;omega

def key9 (u : Cell) := (u.1%3+3*(u.2.1%3)).toNat
theorem key9_bound (u : Cell) : key9 u < 9 := by unfold key9;omega

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third
noncomputable section

variable {A : Type} [AddCommGroup A]

def canal (d : Color → A) := QuotientAddGroup.mk' (AddSubgroup.zmultiples ((3:ℤ) • stride d))
def slopeNet (d : Color → A) (t : ℤ) := total d - t • stride d

structure Twist (d : Color → A) (t : ℤ) : Prop where
  sign : t = 1 ∨ t = -1
  nonzero : canal d (total d) ≠ 0
  matchSum : canal d (total d) = t • canal d (stride d)
  matchSide : (3:ℤ) • canal d (d 0) = -canal d (stride d)
  subgroup : AddSubgroup.zmultiples (slopeNet d t) = AddSubgroup.zmultiples ((3:ℤ) • stride d)

variable (d : Color → A)

theorem canal_zero (a : A) : canal d a = 0 ↔
    a ∈ AddSubgroup.zmultiples ((3:ℤ) • stride d) := QuotientAddGroup.eq_zero_iff _

theorem canal_period : (3:ℤ) • canal d (stride d) = 0 := by
  rw [← map_zsmul,canal_zero]
  exact AddSubgroup.mem_zmultiples _

theorem canal_gap {t : ℤ} (sign : t = 1 ∨ t = -1)
    (matchSum : canal d (total d) = t • canal d (stride d))
    (p : (3:ℤ) • total d = 0) :
    AddSubgroup.zmultiples (slopeNet d t) = AddSubgroup.zmultiples ((3:ℤ) • stride d) := by
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le,← canal_zero,slopeNet,map_sub,map_zsmul,matchSum,sub_self]
  · rw [AddSubgroup.zmultiples_le,AddSubgroup.mem_zmultiples_iff]
    refine ⟨-3*t,?_⟩
    rcases sign with rfl|rfl <;> unfold slopeNet
    · rw [← sub_eq_zero]
      convert congrArg Neg.neg p using 1 <;> module
    · rw [← sub_eq_zero]
      convert p using 1
      module

theorem dial (h : Rotates d) (first : (3:ℤ) • project d (d 0) = 0)
    (period : 3 • total d = 0) (flat : project d (total d) = 0) (nz : total d ≠ 0) :
    ∃ t, Twist d t := by
  have p : (3:ℤ) • total d = 0 := by rw [show (3:ℤ) = ↑(3:ℕ) from rfl,natCast_zsmul,period]
  obtain ⟨T,a,b,c⟩ := h.turn
  have ts : T (total d) = total d := by simp [total,a,b,c];abel
  have m : T (stride d) ∈ AddSubgroup.zmultiples (stride d) := by
    rw [← vanish]
    exact move d c first ((vanish d _).mpr (AddSubgroup.mem_zmultiples _))
  obtain ⟨r,er⟩ := AddSubgroup.mem_zmultiples_iff.mp m
  have rot : r • total d = total d := by
    have z := ts
    obtain ⟨n,en⟩ := AddSubgroup.mem_zmultiples_iff.mp ((vanish d _).mp flat)
    rw [← en] at z ⊢
    rw [map_zsmul,← er] at z
    rwa [smul_comm]
  have div : (r-1)%3 = 0 := (test p nz _).mp (by rw [sub_smul,one_smul,rot,sub_self])
  obtain ⟨k,hk⟩ : ∃ k : ℤ, r = 1 + 3*k := ⟨(r-1)/3,by omega⟩
  have norm : stride d + T (stride d) + T (T (stride d)) = 0 := by
    unfold stride
    rw [map_neg,map_zsmul,c,map_neg,map_zsmul,a]
    unfold total at p
    convert congrArg Neg.neg p using 1 <;> module
  rw [← er,map_zsmul,← er,hk] at norm
  have outside : canal d (total d) ≠ 0 := by
    intro bad
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp ((canal_zero d _).mp bad)
    have z : (1+3*(k+k^2)) • total d = 0 := by
      rw [← hj,smul_comm]
      rw [show (1+3*(k+k^2)) • (3:ℤ) • stride d =
        stride d + (1+3*k) • stride d + (1+3*k) • (1+3*k) • stride d by module,norm,smul_zero]
    rw [add_smul,one_smul,mul_comm (3:ℤ),mul_smul,p,smul_zero,add_zero] at z
    exact nz z
  have side : (3:ℤ) • canal d (d 0) = -canal d (stride d) := by
    have e : T (stride d) = -((3:ℤ) • d 0) := by rw [stride,map_neg,map_zsmul,c]
    rw [← map_zsmul,← neg_neg ((3:ℤ) • d 0),← e,map_neg,← er,map_zsmul,hk,
      add_smul,one_smul,mul_comm (3:ℤ),mul_smul,canal_period,smul_zero,add_zero]
  obtain ⟨n,en⟩ := AddSubgroup.mem_zmultiples_iff.mp ((vanish d _).mp flat)
  have f : canal d (total d) = (n%3) • canal d (stride d) := by
    rw [← en,map_zsmul,← mod3 (canal_period d)]
  obtain ⟨t,sg,eq⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ canal d (total d) = t • canal d (stride d) := by
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with e|e|e
    · rw [e,zero_smul] at f
      exact (outside f).elim
    · exact ⟨1,.inl rfl,by rw [f,e]⟩
    · exact ⟨-1,.inr rfl,by rw [f,e,mod3 (canal_period d) (-1)];rfl⟩
  exact ⟨t,sg,outside,eq,side,canal_gap d sg eq p⟩

end
end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt.Rise
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (1, -1, 0), (2, -1, 0), (1, 0, 1), (2, 0, 1), (1, 1, 2), (2, 1, 2), (2, 0, 2), (3, 0, 2), (3, -1, 2), (4, -1, 2), (3, 0, 0), (3, -1, 0), (2, 0, 1), (2, -1, 1), (1, 0, 2), (2, 0, 2), (1, 1, 0), (1, 0, 0), (2, 0, 0), (2, -1, 0), (3, -1, 0), (3, -2, 0), (2, -1, 1), (2, -2, 1), (1, -1, 2), (1, -2, 2), (0, -1, 0), (0, -2, 0), (-1, -1, 1), (-1, -2, 1), (0, -2, 1), (0, -3, 1)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 2, 1, 2, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 2].getD (i) 2

def mate (i : Fin 33) : Fin 33 :=
  [0, 19, 2, 21, 4, 14, 6, 7, 17, 9, 10, 11, 12, 22, 5, 24, 16, 8, 18, 1, 20, 3, 13, 23, 15, 25, 26, 27, 28, 29, 30, 31, 32].getD (i.val) 0

def decode (i : ℕ) : Fin 33 :=
  [0, 18, 24, 32, 11, 14, 10, 4, 31, 9, 27, 30, 23, 26, 17, 22, 16, 7, 12, 6, 21, 29, 2, 20, 28, 19, 25].getD (i) 0

def rank (i : Port 33) : ℕ :=
  [0, 1, 2, 20, 19, 18, 17, 25, 26, 27, 28, 12, 11, 10, 9, 8, 7, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 14, 13, 29, 30, 48, 47, 46, 45, 6, 5, 4, 3, 21, 22, 23, 24, 16, 15, 34, 33, 32, 31, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 33) : Port 33 :=
  [(32, true), (0, false), (0, true), (2, false), (2, true), (3, false), (21, true), (21, false), (3, true), (4, false), (4, true), (6, false), (6, true), (7, false), (7, true), (8, false), (17, true), (9, false), (9, true), (10, false), (10, true), (11, false), (11, true), (12, false), (12, true), (13, false), (22, true), (14, false), (5, true), (5, false), (14, true), (16, false), (16, true), (17, false), (8, true), (18, false), (18, true), (19, false), (1, false), (1, true), (19, true), (20, false), (20, true), (22, false), (13, true), (23, false), (23, true), (24, false), (15, false), (15, true), (24, true), (25, false), (25, true), (26, false), (26, true), (27, false), (27, true), (28, false), (28, true), (29, false), (29, true), (30, false), (30, true), (31, false), (31, true), (32, false)].getD (2*i.1.val + i.2.toNat) (32, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide

theorem steps : ∀ i : Fin 33,
    ink i.val ≠ ink (i.val+1) ∧ cells (i.val+1) = advance 3 (cells i.val) (ink (i.val+1)) := by
  decide

theorem full : ∀ r : Fin 27, rise (cells (decode r.val).val) = r.val := by
  decide

theorem dup : ∀ i : Fin 33, cells (mate i).val = cells i.val ∧ mate (mate i) = i ∧
    (decode (rise (cells i.val)) = i ∨ decode (rise (cells i.val)) = mate i) := by
  decide

variable {A : Type} [AddCommGroup A] (d : Color → A) {g : A}

theorem tile (period : 3 • total d = 0) (h : Rotates d)
    (q : Index d g rise) (finish : value d (0, -3, 1) = g) :
    Tile d ink (value d ∘ cells) g mate := by
  refine chart d period h q rise_bound (fun i : Fin 27 => decode i.val)
    full (by decide) (by decide) steps (by decide) ?_ wire
  exact finish

theorem twice (q : Index d g rise) :
    Twice (value d ∘ cells) g mate := by
  apply duplicate d q decode
  exact dup

end Gillibert.Belt.Rise
end

section
open scoped Classical
namespace Gillibert.Belt.Fall
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 1), (1, 1, 1), (0, 2, 2), (1, 2, 2), (0, 3, 0), (0, 2, 0), (1, 2, 0), (1, 1, 0), (0, 2, 1), (1, 2, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1), (1, 1, 2), (2, 1, 2), (2, 0, 2), (1, 1, 0), (2, 1, 0), (2, 0, 0), (3, 0, 0), (2, 1, 1), (3, 1, 1), (2, 2, 2), (2, 1, 2), (3, 1, 2), (2, 2, 0), (2, 1, 0), (1, 2, 1), (2, 2, 1), (1, 3, 2), (1, 2, 2), (2, 2, 2), (1, 3, 0), (1, 2, 0), (0, 3, 1)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 2, 1].getD (i) 1

def mate (i : Fin 36) : Fin 36 :=
  [0, 1, 2, 12, 4, 32, 6, 7, 35, 18, 10, 29, 3, 22, 14, 15, 25, 17, 9, 28, 20, 21, 13, 23, 33, 16, 26, 27, 19, 11, 30, 31, 5, 24, 34, 8].getD (i.val) 0

def decode (i : ℕ) : Fin 36 :=
  [0, 18, 27, 26, 35, 17, 7, 34, 25, 6, 15, 33, 23, 32, 14, 4, 31, 22, 21, 12, 30, 2, 29, 20, 10, 1, 28].getD (i) 0

def rank (i : Port 36) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 25, 26, 27, 28, 65, 66, 67, 68, 69, 70, 17, 18, 55, 56, 57, 58, 23, 24, 7, 8, 38, 37, 36, 35, 34, 33, 51, 52, 53, 54, 19, 20, 44, 43, 42, 41, 40, 39, 9, 10, 11, 12, 31, 32, 50, 49, 48, 47, 46, 45, 21, 22, 59, 60, 61, 62, 63, 64, 29, 30, 13, 14, 15, 16, 71].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 36) : Port 36 :=
  [(35, true), (0, false), (0, true), (1, false), (1, true), (2, false), (2, true), (12, false), (3, true), (4, false), (4, true), (32, false), (5, true), (6, false), (6, true), (7, false), (7, true), (35, false), (8, true), (18, false), (9, true), (10, false), (10, true), (29, false), (11, true), (3, false), (12, true), (14, false), (14, true), (15, false), (15, true), (16, false), (25, false), (25, true), (16, true), (17, false), (17, true), (9, false), (18, true), (20, false), (20, true), (21, false), (21, true), (22, false), (13, true), (13, false), (22, true), (23, false), (23, true), (33, false), (24, true), (26, false), (26, true), (27, false), (27, true), (28, false), (19, true), (19, false), (28, true), (11, false), (29, true), (30, false), (30, true), (31, false), (31, true), (5, false), (32, true), (24, false), (33, true), (34, false), (34, true), (8, false)].getD (2*i.1.val + i.2.toNat) (35, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide

theorem steps : ∀ i : Fin 36,
    ink i.val ≠ ink (i.val+1) ∧ cells (i.val+1) = advance 3 (cells i.val) (ink (i.val+1)) := by
  decide

theorem full : ∀ r : Fin 27, fall (cells (decode r.val).val) = r.val := by
  decide

theorem dup : ∀ i : Fin 36, cells (mate i).val = cells i.val ∧ mate (mate i) = i ∧
    (decode (fall (cells i.val)) = i ∨ decode (fall (cells i.val)) = mate i) := by
  decide

variable {A : Type} [AddCommGroup A] (d : Color → A) {g : A}

theorem tile (period : 3 • total d = 0) (h : Rotates d)
    (q : Index d g fall) (finish : value d (0, 3, 1) = g) :
    Tile d ink (value d ∘ cells) g mate := by
  refine chart d period h q fall_bound (fun i : Fin 27 => decode i.val)
    full (by decide) (by decide) steps (by decide) ?_ wire
  exact finish

theorem twice (q : Index d g fall) :
    Twice (value d ∘ cells) g mate := by
  apply duplicate d q decode
  exact dup

end Gillibert.Belt.Fall
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third
noncomputable section

variable {A : Type} [AddCommGroup A] (d : Color → A) {t : ℤ}

theorem tilted (r : Twist d t) (i j k : ℤ) :
    canal d ((3*i) • d 0 - (3*j) • d 2 + k • total d) = 0 ↔
      (j-i+t*k)%3 = 0 := by
  have neg2 : (3:ℤ) • canal d (d 2) = -canal d (stride d) := by
    have f : canal d (stride d) = -((3:ℤ) • canal d (d 2)) := by
      exact (map_neg (canal d) ((3:ℤ) • d 2)).trans (congrArg Neg.neg (map_zsmul _ _ _))
    rw [f,neg_neg]
  have nz : canal d (stride d) ≠ 0 := fun h =>
    r.nonzero (by rw [r.matchSum,h,smul_zero])
  rw [map_add,map_sub,map_zsmul,map_zsmul,map_zsmul,mul_comm (3:ℤ),mul_comm (3:ℤ),
    mul_smul,mul_smul j,r.matchSide,neg2,r.matchSum,← test (canal_period d) nz]
  rw [show i • -(canal d) (stride d) - j • -(canal d) (stride d) +
    k • t • (canal d) (stride d) = (j-i+t*k) • (canal d) (stride d) by module]

theorem tilt_index (h : Rotates d) (first : (3:ℤ) • project d (d 0) = 0)
    (flat : project d (total d) = 0) (nc : ¬ IsAddCyclic A) (r : Twist d t) :
    Index d (slopeNet d t) (key t) := by
  intro u v
  let i := u.1 - v.1
  let j := u.2.1 - v.2.1
  let k := u.2.2 - v.2.2
  have aux : key t u = key t v ↔ i%3=0 ∧ j%3=0 ∧ (j/3-i/3+t*k)%3=0 := by
    have eq : key t u = key t v ↔ i%3=0 ∧ (j-i+3*t*k)%9=0 := by
      have diff (a b : ℤ) (n : ℤ) : a%n=b%n ↔ (a-b)%n = 0 := by
        rw [← Int.dvd_iff_emod_eq_zero,← Int.modEq_iff_dvd]
        exact eq_comm
      have form (a b x y : ℤ) :
          (a%3+3*(x%9)).toNat = (b%3+3*(y%9)).toNat ↔ a%3=b%3 ∧ x%9=y%9 := by
        constructor
        · intro e
          have eq : a%3+3*(x%9) = b%3+3*(y%9) := by omega
          have s : 3*(x%9-y%9) = b%3-a%3 := by omega
          have m : x%9 = y%9 := by omega
          exact ⟨by omega,m⟩
        · rintro ⟨a,b⟩; rw [a,b]
      unfold key
      rw [form,diff,diff]
      have e : u.2.1-u.1 + (3*t)*u.2.2 - (v.2.1-v.1 + (3*t)*v.2.2) = j-i+3*t*k := by
        unfold i j k; ring
      rw [e]
    rw [eq]
    constructor
    · rintro ⟨a,b⟩
      have c : j%3=0 := by rcases r.sign with rfl|rfl <;> omega
      refine ⟨a,c,?_⟩
      have u : i=3*(i/3) := by omega
      have v : j=3*(j/3) := by omega
      rw [u,v] at b
      rcases r.sign with rfl|rfl <;> omega
    · rintro ⟨a,c,b⟩
      refine ⟨a,?_⟩
      have u : i=3*(i/3) := by omega
      have v : j=3*(j/3) := by omega
      rw [u,v]
      rcases r.sign with rfl|rfl <;> omega
  rw [aux,r.subgroup,← map_sub,← canal_zero]
  change canal d (i • d 0-j • d 2 + k • total d) = 0 ↔ _
  have both (a : i%3=0) (b : j%3=0) :
      canal d (i • d 0-j • d 2+k • total d) = 0 ↔ (j/3-i/3+t*k)%3=0 := by
    simpa only [show 3*(i/3)=i by omega,show 3*(j/3)=j by omega] using tilted d r (i/3) (j/3) k
  constructor
  · intro e
    have mem : (3:ℤ) • stride d ∈ AddSubgroup.zmultiples (stride d) :=
      AddSubgroup.mem_zmultiples_iff.mpr ⟨3,rfl⟩
    obtain ⟨a,b⟩ := (plane d h first flat nc i j k).mp ((vanish d _).mpr
      ((AddSubgroup.zmultiples_le.mpr mem) ((canal_zero d _).mp e)))
    exact ⟨a,b,(both a b).mp e⟩
  · exact fun ⟨a,b,e⟩ => (both a b).mpr e

theorem nine_index (h : Rotates d) (first : (3:ℤ) • project d (d 0) = 0)
    (flat : project d (total d) = 0) (nc : ¬ IsAddCyclic A) :
    Index d (stride d) key9 := by
  intro u v
  rw [← map_sub,← vanish]
  change project d ((u.1-v.1) • d 0 - (u.2.1-v.2.1) • d 2 + (u.2.2-v.2.2) • total d) = 0 ↔ _
  rw [plane d h first flat nc]
  unfold key9
  omega

end
end Gillibert.Belt
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Third Gillibert.Two
noncomputable section

variable {G V : Type} [Group G] [Finite G] [Finite V] [DecidableEq V]
  {Γ : SimpleGraph V} {x y : G} {L R : G → V}
  [IsMulCommutative (domain x y)]

theorem move_path
    (d : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (cover : ∀ a, ∃ u ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L u ∨ a = R u)
    (nx : x ≠ 1) (m : width (dir x y) = 3)
    (link : Six.Linked (dir x y))
    (endgame : total (dir x y) = 0 → Index (dir x y) (stride (dir x y)) key9 →
      ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  let e := dir x y
  have h : Rotates e := rotates x y
  by_cases cy : IsAddCyclic (Coord x y)
  · exact Cuts.extended d cover (single_fill e h (by rw [show width e = 3 from m];decide) cy)
  have period : 3 • total e = 0 := by rw [← m]; exact period_sum e h
  have first := locked e period link
  by_cases flat : project e (total e) = 0
  · by_cases z : total e = 0
    · exact endgame z (nine_index e h first flat cy)
    obtain ⟨t,r⟩ := dial e h first period flat z
    have q := tilt_index e h first flat cy r
    rcases r.sign with rfl|rfl
    · exact twice_path d cover nx (Rise.tile e period h q (by simp [value,slopeNet,stride];abel))
        (Rise.twice e q)
    · exact twice_path d cover nx (Fall.tile e period h q (by simp [value,slopeNet,stride];abel))
        (Fall.twice e q)
  · have q := cube_index e h period first flat
    exact twice_path d cover nx (Cube.tile e period h q (by simp [value,stride])) (Cube.twice e q)


end
end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Two

variable {G I : Type} [Group G] {x : G} {r : I → G} {o : I → Bool}

def station (x b : G) (s : ℤ) := (x^(s/2) * b,decide (s%2=1))

theorem even (x b : G) (i : ℤ) : station x b (2*i) = (x^i*b,false) := by
  simp [station]

theorem odd (x b : G) (i : ℤ) : station x b (2*i+1) = (x^i*b,true) := by
  simp [station,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]

theorem travel_tick (x b : G) (s : ℤ) :
    tick x (station x b s) = station x b (s+1) := by
  obtain ⟨i,rfl|rfl⟩ : ∃ i : ℤ, s=2*i ∨ s=2*i+1 := ⟨s/2,by omega⟩
  · rw [even,odd];rfl
  · rw [odd,show 2*i+1+1=2*(i+1) by omega,even]
    simp [tick];group

theorem travel_n (x b : G) (s : ℤ) (n : ℕ) :
    (tick x)^[n] (station x b s) = station x b (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,travel_tick,Nat.cast_succ,add_assoc]

theorem same_station (x b : G) (s t : ℤ) :
    station x b s = station x b t ↔ (2*(orderOf x : ℤ)) ∣ s-t := by
  have eq (i j : ℤ) : x^i=x^j ↔ (orderOf x : ℤ) ∣ i-j := by
    rw [orderOf_dvd_iff_zpow_eq_one,zpow_sub,mul_inv_eq_one]
  have even_iff (i j : ℤ) : 2*(orderOf x : ℤ) ∣ 2*i-2*j ↔ x^i=x^j := by
    rw [← mul_sub,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0),eq]
  have neq (i : ℤ) (h : 2*(orderOf x : ℤ) ∣ i) : 2 ∣ i := dvd_trans (dvd_mul_right _ _) h
  obtain ⟨i,rfl|rfl⟩ : ∃ i : ℤ, s=2*i ∨ s=2*i+1 := ⟨s/2,by omega⟩ <;>
    obtain ⟨j,rfl|rfl⟩ : ∃ j : ℤ, t=2*j ∨ t=2*j+1 := ⟨t/2,by omega⟩
  · simp [even,even_iff]
  · have ne : ¬2*(orderOf x : ℤ) ∣ 2*i-(2*j+1) := fun h => by have := neq _ h;omega
    simp [even,odd,ne]
  · have ne : ¬2*(orderOf x : ℤ) ∣ 2*i+1-2*j := fun h => by have := neq _ h;omega
    simp [even,odd,ne]
  · rw [show 2*i+1-(2*j+1)=2*i-2*j by omega,even_iff]
    simp [odd]

def Between (N p q t : ℤ) : Prop :=
  ∃ a b : ℤ, 0 < q-p+N*a ∧ q-p+N*a ≤ t-p+N*b ∧ t-p+N*b ≤ N

theorem clear (x b : G) (p q t : ℤ) (m : ℕ)
    (room : Between (2*(orderOf x:ℤ)) p q t)
    (e : (tick x)^[m] (tick x (station x b p)) = station x b t) :
    ∃ k ≤ m, (tick x)^[k] (tick x (station x b p)) = station x b q := by
  let N := 2*(orderOf x:ℤ)
  obtain ⟨i,j,hi,lt,le⟩ := room
  have pos : 0 < N := by unfold N;omega
  rw [travel_tick,travel_n,same_station] at e
  have mi : t-p+N*j ≤ m+1 := by
    obtain ⟨u,hu⟩ := e
    have ne : 0 ≤ u-j := by
      by_contra! h
      have z := mul_le_mul_of_nonneg_left (show u-j ≤ -1 by omega) pos.le
      rw [mul_sub,mul_neg,mul_one] at z
      unfold N at *
      omega
    have z := mul_nonneg pos.le ne
    rw [mul_sub] at z
    unfold N at *
    omega
  refine ⟨(q-p+N*i-1).toNat,by unfold N at *;omega,?_⟩
  rw [travel_tick,travel_n,same_station]
  refine ⟨i,?_⟩
  unfold N at *
  omega

theorem consecutive [Finite G] (i j : I)
    (e : fiber x (r j) = fiber x (r i))
    (ok : ∀ k, fiber x (r k) = fiber x (r i) → k ≠ i → k ≠ j →
      ∃ (b : G) (p q t : ℤ), mark r o i = station x b p ∧ mark r o j = station x b q ∧
        mark r o k = station x b t ∧ Between (2*(orderOf x:ℤ)) p q t) :
    Arc x r o i j := by
  have a : fiber x (tick x (mark r o i)).1 = fiber x (r i) := orbit x (mark r o i) 1
  have reached := loop x (tick x (mark r o i)) (mark r o j) (e.trans a.symm)
  refine ⟨Nat.find reached,Nat.find_spec reached,?_⟩
  intro m hm k hk
  by_contra! bad
  have z := (orbit x (tick x (mark r o i)) m).trans a
  rw [hk] at z
  obtain ⟨b,p,q,t,pi,qj,tk,room⟩ := ok k z bad.1 bad.2
  rw [pi,tk] at hk
  obtain ⟨l,le,eq⟩ := clear x b p q t m room hk
  exact Nat.find_min reached (lt_of_le_of_lt le hm) (by rwa [pi,qj])

end Gillibert.Belt
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Two Gillibert.Third
noncomputable section

abbrev Wind := ℤ × ℤ
def roll (a : Wind) (i j : Color) : Wind :=
  if j = 2 then (a.1+1,a.2)
  else if i = 0 ∧ j = 1 then (a.1,a.2-1)
  else a

def lap (a : Wind) (t : ℤ) := a.1*t + a.2
def clock (a : Wind) (i j : Color) : Wind :=
  (6*a.1, 6*a.2+2*(i.val:ℤ) - (pitch i j).toNat)

variable {G : Type} [Group G] (x y : G)

def carry (i j : Color) : domain x y :=
  if j = 2 ∨ (i = 0 ∧ j = 1) then (root x y)⁻¹ else 1

theorem jump_exact (i j : Color) (ne : i ≠ j) (u : G) :
    y * back x (x^i.val * u) (pitch i j) =
      x^j.val * (((pivot x y j * carry x y i j : domain x y) : G) * u) := by
  have e : back x (x^i.val) (pitch i j) = x * x^j.val * (carry x y i j : G) := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | simp +decide [back,carry,root,pow_two] <;> group
  have q : back x (x^i.val * u) (pitch i j) = back x (x^i.val) (pitch i j) * u := by
    unfold back;split <;> simp [mul_assoc]
  rw [q,e]
  simp [pivot,raw,mul_assoc]

def footing (u : Cell) : domain x y :=
  pivot x y 0 ^ u.1 * (pivot x y 0 * pivot x y 1) ^ u.2.1

def level (u : Cell) (v : Wind) (t : ℤ) : domain x y :=
  root x y ^ lap v t * footing x y u

def Exact (t : ℤ) := pivot x y 0 * pivot x y 1 * pivot x y 2 = root x y ^ (t+1)

variable [IsMulCommutative (domain x y)]

theorem incline (u : Cell) (v : Wind) (t : ℤ) (ex : Exact x y t)
    (i j : Color) :
    level x y (advance 1 u j) (roll v i j) t =
      pivot x y j * carry x y i j * level x y u v t := by
  have needed : pivot x y 2 * (root x y)⁻¹ =
      (root x y)^t * (pivot x y 0 * pivot x y 1)⁻¹ := by
    have e : pivot x y 2 = (pivot x y 0 * pivot x y 1)⁻¹ * (root x y)^(t+1) :=
      by rw [← (show _ = _ from ex),inv_mul_cancel_left]
    rw [e,zpow_add,zpow_one,mul_assoc,mul_inv_cancel_right,mul_comm]
  fin_cases j
  · simp [level,advance,roll,carry,footing,zpow_add]
    simp only [mul_assoc,mul_comm]
  · change level x y (advance 1 u 1) (roll v i 1) t =
        pivot x y 1 * carry x y i 1 * level x y u v t
    have f : footing x y (advance 1 u 1) = pivot x y 1 * footing x y u := by
      simp only [advance,show (1:Color) ≠ 0 by decide,if_false,if_true,footing,zpow_add,zpow_sub,zpow_one]
      rw [mul_assoc,mul_comm ((pivot x y 0 * pivot x y 1) ^ _),
        ← mul_assoc (pivot x y 0)⁻¹,inv_mul_cancel_left]
      simp only [mul_left_comm]
    by_cases q : i = 0
    · simp [level,roll,carry,q,f,lap,← add_sub_assoc,zpow_sub]
      simp only [mul_assoc,mul_left_comm,mul_comm]
    · simp [level,roll,carry,q,f,lap,mul_left_comm]
  · change level x y (advance 1 u 2) (roll v i 2) t =
        pivot x y 2 * carry x y i 2 * level x y u v t
    simp only [carry,true_or,if_true,needed]
    simp [level,advance,roll,footing,lap,add_mul,zpow_sub,zpow_add]
    simp only [mul_assoc,mul_left_comm,mul_comm]

variable (c : ℕ → Color) (a : ℕ → Cell) (w : ℕ → Wind) {n : ℕ}

theorem exact_run (t : ℤ) (ex : Exact x y t)
    (az : a 0 = 0) (wz : w 0 = 0)
    (next : ∀ i < n, c i ≠ c (i+1) ∧ a (i+1) = advance 1 (a i) (c (i+1)) ∧
        w (i+1) = roll (w i) (c i) (c (i+1)))
    (b : G) (i : ℕ) (hi : i ≤ n) :
    run x y c (x^(c 0).val*b) i =
      x^(c i).val * ((level x y (a i) (w i) t : G) * b) := by
  induction i with
  | zero => simp [run,az,wz,level,lap,footing]
  | succ i ih =>
    obtain ⟨ne,e,f⟩ := next i hi
    rw [run,ih (by omega),slope,jump_exact _ _ _ _ ne,e,f,incline _ _ _ _ _ ex]
    simp [mul_assoc]

omit [IsMulCommutative (domain x y)] in
theorem rotated_start (i j : Color) (u : Cell) (v : Wind) (b : G) (t : ℤ) :
    (back x (x^i.val * ((level x y u v t : G)*b)) (pitch i j),pitch i j) =
      station x ((footing x y u : G)*b) (lap (clock v i j) t) := by
  have e : lap (clock v i j) t = 2*((i.val:ℤ)+3*lap v t) - (pitch i j).toNat := by
    simp only [lap,clock];ring
  have z : x^i.val * ((level x y u v t : G)*b) =
      x^((i.val:ℤ)+3*lap v t) * ((footing x y u : G)*b) := by
    simp only [level,Subgroup.coe_mul,Subgroup.coe_zpow,root,zpow_add,zpow_natCast,
      zpow_mul,mul_assoc]
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,zpow_natCast]
  rw [z,e]
  cases p : pitch i j
  · rw [Bool.toNat_false,Nat.cast_zero,sub_zero,even];rfl
  · let m := (i.val:ℤ)+3*lap v t
    rw [Bool.toNat_true,Nat.cast_one,show 2*m-1=2*(m-1)+1 by omega,odd]
    change (x⁻¹ * (x^m * _), true) = _
    congr 1
    group

end
end Gillibert.Belt
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Two Gillibert.Third
noncomputable section

variable {n : ℕ} {a : ℕ → Cell} {c : ℕ → Color} {w : ℕ → Wind} {τ : Fin n → Fin n}

def dialAt (c : ℕ → Color) (w : ℕ → Wind) (i : ℕ) := clock (w i) (c i) (c (i+1))

structure Pattern (c : ℕ → Color) (a : ℕ → Cell) (w : ℕ → Wind) (τ : Fin n → Fin n) : Prop where
  pos : 0 < n
  close : c n = c 0
  zero : a 0 = 0
  start : w 0 = 0
  finish : a n = (0,3,0)
  next : ∀ i : Fin n, c i.val ≠ c (i.val+1) ∧
    a (i.val+1) = advance 1 (a i.val) (c (i.val+1)) ∧ w (i.val+1) = roll (w i.val) (c i.val) (c (i.val+1))
  wire : Wired (fun i => slope c i.val) τ Succ
  hit : ∀ i, a (τ i).val = a i.val
  same : ∀ i j : Fin n, key9 (a i.val) = key9 (a j.val) → a i.val = a j.val
  full : ∃ dec : Fin 9 → Fin n, ∀ r : Fin 9, key9 (a (dec r).val) = r.val

def OrderingOK (c : ℕ → Color) (a : ℕ → Cell) (w : ℕ → Wind) (τ : Fin n → Fin n)
    (H t : ℤ) := ∀ i j : Fin n, a j.val = a i.val → j ≠ i → j ≠ τ i →
      Between (6*H) (lap (dialAt c w i.val) t)
        (lap (dialAt c w (τ i).val) t) (lap (dialAt c w j.val) t)

def Works (H t : ℤ) := ∃ (n : ℕ) (c : ℕ → Color) (a : ℕ → Cell) (w : ℕ → Wind)
    (τ : Fin n → Fin n), Pattern c a w τ ∧ OrderingOK c a w τ H t

variable {G V : Type} [Group G] {Γ : SimpleGraph V} {x y : G} {L R : G → V}
  [IsMulCommutative (domain x y)]

theorem tablet (p : Pattern c a w τ) (zero : total (dir x y) = 0)
    (idx : Index (dir x y) (stride (dir x y)) key9) :
    Tile (dir x y) c (value (dir x y) ∘ a) (stride (dir x y)) τ := by
  obtain ⟨dec,full⟩ := p.full
  refine chart _ (w:=1) (by rw [one_smul,zero]) (rotates x y) idx key9_bound dec
    full p.pos p.close ?_ p.zero ?_ p.wire
  · intro i
    exact ⟨(p.next i).1,(p.next i).2.1⟩
  · rw [p.finish]
    simp [value,stride]

theorem match_cell {g : Coord x y} {z : G} (p : Pattern c a w τ) (t : ℤ)
    (ex : Exact x y t) (k : Fin (addOrderOf g)) (b : G)
    (hb : (shift x y c n)^[k.val] z = x^(c 0).val*b) (i : Fin n) :
    mark (reachR g c z) (fun u => slope c u.2.val) (k,i) =
      station x ((footing x y (a i.val) : G)*b) (lap (dialAt c w i.val) t) := by
  unfold mark reachR reachZ entry
  dsimp only
  rw [hb,exact_run x y c a w t ex p.zero p.start (fun j hj => p.next ⟨j,hj⟩) b _ i.isLt.le]
  exact rotated_start x y _ _ _ _ _ _

theorem winding [Finite G] [Finite V] [DecidableEq V]
    (d : DoubleCycle Γ (Subgroup.zpowers x ⊔ Subgroup.zpowers y) L R x y)
    (cover : ∀ a, ∃ u ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, a = L u ∨ a = R u)
    (nx : x ≠ 1) (zero : total (dir x y) = 0)
    (idx : Index (dir x y) (stride (dir x y)) key9)
    {t H : ℤ} (ex : Exact x y t) (ord : (orderOf x : ℤ) = 3*H)
    (works : Works H t) :
    ∃ (a b : V) (p : Γ.Walk a b), p.IsHamiltonian := by
  obtain ⟨n,c,a,w,τ,p,ok⟩ := works
  let g := stride (dir x y)
  let v := value (dir x y) ∘ a
  obtain ⟨z,start⟩ := occurs x y (c 0,0)
  have tile := tablet p zero idx
  have eq (i j : Blocks g n) :
      fiber x (reachR g c z j) = fiber x (reachR g c z i) ↔ placeAt g v j = placeAt g v i := by
    rw [← (fits (h:=g) (c:=c) z).fib i,← (fits (h:=g) (c:=c) z).fib j]
    exact same x y (placed z start tile j) (placed z start tile i)
  apply tiled d cover nx tile z start
  rintro ⟨k,i⟩
  refine consecutive _ _ ((eq _ _).mpr (by simp [placeAt,v,p.hit])) ?_
  rintro ⟨l,j⟩ e ji jm
  have loc := (eq _ _).mp e
  change l.val • g + v j.val = k.val • g + v i.val at loc
  have mem : v j.val - v i.val ∈ AddSubgroup.zmultiples g := by
    have d : v j.val - v i.val = k.val • g - l.val • g := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm,loc,add_comm]
    rw [d]
    exact AddSubgroup.sub_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
  have same := p.same j i ((idx _ _).mp mem)
  have e' : v j.val = v i.val := congrArg (value _) same
  rw [e',add_left_inj,nsmul_inj_mod,Nat.mod_eq_of_lt l.isLt,Nat.mod_eq_of_lt k.isLt] at loc
  obtain rfl := Fin.ext loc
  let b := (x^(c 0).val)⁻¹ * (shift x y c n)^[l.val] z
  have hb : (shift x y c n)^[l.val] z = x^(c 0).val*b := by simp [b]
  refine ⟨_,_,lap (dialAt c w (τ i).val) t,lap (dialAt c w j.val) t,match_cell (g:=g) p t ex l b hb i,?_,?_,?_⟩
  · simpa only [p.hit] using match_cell (g:=g) p t ex l b hb (τ i)
  · simpa only [same] using match_cell (g:=g) p t ex l b hb j
  · rw [ord,show 2*(3*H)=6*H by ring]
    exact ok i j same (fun r => ji (Prod.ext rfl r)) (fun r => jm (Prod.ext rfl r))

end
end Gillibert.Belt
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def HasPath (S : Set G) : Prop :=
  ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian

private theorem rotate_eq {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

theorem Pair.hex_normal (p : Pair s t a b)
    (h : a*b*a*b*a*b=1) :
    (a⁻¹*b)*(a*b⁻¹) = (a*b⁻¹)*(a⁻¹*b) := by
  have ba : (b*a) ^ 3 = 1 := by
    calc
      _ = b * (a*b*a*b*a*b) * b⁻¹ := by rw [pow_succ,pow_two];group
      _ = 1 := by rw [h]; simp
  have inv : ((b*a)⁻¹)^3 = 1 := by rw [inv_pow,ba,inv_one]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := b)
  calc
    _ = b*a := by group
    _ = ((b*a)⁻¹)*((b*a)⁻¹) := by rw [cube_mul inv,inv_inv]
    _ = _ := by
      rw [mul_inv_rev]
      conv_lhs =>
        lhs
        lhs
        rw [← cube_mul p.acube]
      conv_lhs =>
        rhs
        rhs
        rw [← cube_mul p.bcube]
      group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_hex (p : Pair s t a b) (h : a*b*a*b*a*b = 1) : HasPath S :=
  p.trace_short hc vt (Or.inl (p.hex_normal h))

theorem Pair.trace_4 (p : Pair s t a b) (h : a*b*a*b=1) : HasPath S := by
  have hx : b*a*b = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  apply p.right_inv.trace_hex hc vt
  calc
    _ = a*b*(b*a*b)*(b*a*b)*b := by
      rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = a*b*a*b := by rw [hx,mul_assoc (a*b),cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]
    _ = 1 := h

theorem Pair.trace_4a (p : Pair s t a b) (h : a*b*a*b⁻¹=1) : HasPath S := by
  have e : b*a*b⁻¹ = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  have e' : b*a⁻¹*b⁻¹ = a := by
    calc
      _ = (b*a*b⁻¹)⁻¹ := by group
      _ = a := by rw [e,inv_inv]
  have e'' : a = a⁻¹ := by
    calc
      _ = b^3*a*(b^3)⁻¹ := by rw [p.bcube];simp
      _ = b*(b*(b*a*b⁻¹)*b⁻¹)*b⁻¹ := by rw [pow_succ,pow_two];group
      _ = a⁻¹ := by rw [e,e',e]
  apply p.trace_comm hc vt
  calc
    _ = (b*a*b⁻¹)*b := by rw [e,← e'']
    _ = _ := by group

theorem Pair.trace_4b (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.trace_comm hc vt
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev, ← mul_assoc, h]

theorem Pair.trace_mixed (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c : Commute (a*b) b := by
    have d := (Commute.refl (a*b)).pow_right 3
    rw [rel] at d
    simpa only [inv_inv] using d.inv_right
  apply p.trace_comm hc vt
  exact mul_right_cancel (b := b) (by rw [c.eq, ← mul_assoc])

theorem Pair.trace_conj (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b⁻¹ = 1) : HasPath S := by
  have rel : (a*b)^2 = b*a := by
    apply mul_inv_eq_one.mp
    rw [mul_inv_rev]; simpa only [pow_two,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv, show a⁻¹*b⁻¹=(b*a)⁻¹ by group, ← rel]
  exact ((Commute.refl (a*b)).pow_left 2).inv_left

theorem Pair.trace_braid (p : Pair s t a b) (h : a*b*a = b*a*b) : HasPath S := by
  apply p.trace_short hc vt
  right
  calc
    _ = a⁻¹*(b*a*b)*b := by rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = b*a*b := by rw [← h];group;exact h.symm
    _ = _ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc (b*a⁻¹),mul_assoc b a⁻¹,
        cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]

theorem Pair.trace_opposite (p : Pair s t a b) (h : a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_braid hc vt
  apply mul_inv_eq_one.mp
  calc
    _ = (a*b⁻¹) * (a*b*a⁻¹*b*a*b⁻¹) * (a*b⁻¹)⁻¹ := by group
    _ = _ := by rw [h];simp

end
section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

theorem Pair.trace_word4 (p : Pair s t a b) (c d : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (rel : a*b*c*d = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rw [hc,hd] at rel
  · apply p.trace_4 conn vt
    exact rel
  · apply p.trace_4a conn vt
    exact rel
  · apply p.flip.trace_4a conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_4b conn vt
    exact rel

theorem Pair.trace_word6 (p : Pair s t a b) (c d e f : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (rel : a*b*c*d*e*f = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rw [hc,hd,he,hf] at rel
  · apply p.trace_hex conn vt
    exact rel
  · apply p.trace_mixed conn vt
    exact rel
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    exact rel
  · apply p.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_opposite conn vt
    exact rel
  · apply p.flip.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.left_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)



end
end Gillibert.Two
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Two Gillibert.Third OMA.S_gillibert_ggraph_lovasz
noncomputable section

variable {G : Type} [Group G] [Finite G] {x y : G}

theorem places3 (out : x ∉ domain x y) (long : x^3 ≠ 1) :
    ∃ H : ℕ, 2 ≤ H ∧ orderOf x = 3*H := by
  have b : x^(orderOf x % 3) ∈ domain x y := by
    have e : x^(orderOf x % 3) * (x^3)^(orderOf x / 3) = 1 := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div,pow_orderOf_eq_one]
    exact ((domain x y).mul_mem_cancel_right ((domain x y).pow_mem (cube _ _) _)).mp
      (by rw [e];exact Subgroup.one_mem _)
  have rem : orderOf x % 3 = 0 := by
    by_contra f
    rcases (show orderOf x % 3=1 ∨ orderOf x % 3=2 by omega) with g|g
    · exact out (by simpa only [g,pow_one] using b)
    · rw [g] at b
      apply out
      convert (domain x y).mul_mem (cube _ _) ((domain x y).inv_mem b) using 1
      group
  have h : orderOf x ≠ 3 := fun e => long (by rw [← e,pow_orderOf_eq_one])
  have t := orderOf_pos x
  exact ⟨orderOf x / 3,by omega,by omega⟩

omit [Finite G] in
theorem phase [IsMulCommutative (domain x y)] (out : x ∉ domain x y)
    (zero : total (dir x y) = 0) (H : ℕ) (h : 2 ≤ H) (ord : orderOf x = 3*H) :
    ∃ t : ℤ, 0 ≤ t ∧ t < H ∧ Exact x y t := by
  let v := pivot x y 0 * pivot x y 1 * pivot x y 2
  have m : (v:G) ∈ Subgroup.zpowers x := by
    apply (val_zero x y v).mp
    unfold v
    rw [val_mul,val_mul]
    exact zero
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (cubes_only (cube _ _) out v.2 m)
  have lift : root x y ^ k = v := by
    apply Subtype.ext
    rw [Subgroup.coe_zpow];exact hk
  have e : (root x y) ^ (H:ℤ) = 1 := by
    apply Subtype.ext
    rw [zpow_natCast,Subgroup.coe_pow,Subgroup.coe_one]
    change (x^3)^H = 1
    rw [← pow_mul,← ord,pow_orderOf_eq_one]
  refine ⟨(k-1)%H,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),?_⟩
  change v = _
  rw [← lift,Int.emod_def,sub_add_eq_add_sub,sub_add_cancel,zpow_sub,zpow_mul,e,one_zpow,inv_one,mul_one]

variable {S : Set G} {s t : S} {a b : G}

theorem width_three (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (out : a ∉ kernelPair a b)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    (nx : a*b⁻¹ ∉ commutator G)
    (m : width (dir (a*b⁻¹) (a⁻¹*b)) = 3)
    (link : Six.Linked (dir (a*b⁻¹) (a⁻¹*b)))
    (sw : ∀ {H t : ℤ}, 2 ≤ H → 0 ≤ t → t < H → Works H t) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  by_cases short : (a*b⁻¹)^3 = 1
  · apply p.right_inv.trace_hex hc vt
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using short
  obtain ⟨d,k⟩ := present p hc out
  have away : a*b⁻¹ ∉ domain (a*b⁻¹) (a⁻¹*b) := fun h => nx (domain_le p h)
  have ne : a*b⁻¹ ≠ 1 := fun e => nx (by rw [e];exact (commutator G).one_mem)
  refine move_path d k ne m link ?_
  intro zero idx
  obtain ⟨H,h,ord⟩ := places3 away short
  obtain ⟨t,lo,hi,r⟩ := phase away zero H h ord
  exact winding d k ne zero idx r (by exact_mod_cast ord) (sw (by omega) lo hi)


end
end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt
open Gillibert.Third

abbrev Bound := ℤ × ℤ × ℤ

def deltaBound (p q : Wind) (k : ℤ) : Bound :=
  (q.1-p.1,q.2-p.2,k)

def positive (H t : ℤ) (u : Bound) := 0 < u.1*t + u.2.1 + (6*H)*u.2.2

def Valid (L : List Bound) (H t : ℤ) := ∀ u ∈ L, positive H t u

theorem between_of_bounds {L : List Bound} {H t : ℤ} (v : Valid L H t)
    {p q r : Wind} {i j k : ℤ} (sum : i+j+k = 1)
    (a : deltaBound p q i ∈ L) (b : deltaBound q r j ∈ L) (c : deltaBound r p k ∈ L) :
    Between (6*H) (lap p t) (lap q t) (lap r t) := by
  have inc (u w : Wind) (z : ℤ) (m : deltaBound u w z ∈ L) :
      0 < lap w t - lap u t + 6*H*z := by
    have d := v _ m
    simp only [positive,deltaBound,sub_mul] at d
    unfold lap
    omega
  have f := inc p q i a
  have g := inc q r j b
  have e := inc r p k c
  have h := congrArg (6*H*·) sum
  simp only [mul_add,mul_one] at h
  exact ⟨i,i+j,f,by rw [mul_add]; omega,by rw [mul_add]; omega⟩

variable {n : ℕ} {a : ℕ → Cell} {c : ℕ → Color} {w : ℕ → Wind} {τ : Fin n → Fin n}

def gap (r : Fin n → ℤ × ℕ) (i j : Fin n) : ℤ :=
  (r j).1 - (r i).1 + (if (r j).2 < (r i).2 then 1 else 0)

def gapBound (c : ℕ → Color) (w : ℕ → Wind) (r : Fin n → ℤ × ℕ) (i j : Fin n) :=
  deltaBound (dialAt c w i.val) (dialAt c w j.val) (gap r i j)

theorem certify (p : Pattern c a w τ) (r : Fin n → ℤ × ℕ) (L : List Bound)
    (verify : ∀ i j : Fin n, a j.val = a i.val → j ≠ i → j ≠ τ i →
      gap r i (τ i) + gap r (τ i) j + gap r j i = 1 ∧
      gapBound c w r i (τ i) ∈ L ∧ gapBound c w r (τ i) j ∈ L ∧ gapBound c w r j i ∈ L)
    {H t : ℤ} (valid : Valid L H t) : Works H t := by
  refine ⟨n,c,a,w,τ,p,?_⟩
  intro i j e f g
  obtain ⟨s,u,v,z⟩ := verify i j e f g
  exact between_of_bounds valid s u v z

end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep0
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [0, 10, 5, 9, 7, 8, 6, 16, 2, 12, 1, 11, 15, 13, 17, 3, 4, 14].getD (i.val) 0

def decode (i : ℕ) : Fin 18 :=
  [0, 10, 11, 8, 15, 13, 16, 17, 6].getD (i) 0

def rank (i : Port 18) : ℕ :=
  [0, 1, 2, 9, 10, 24, 23, 15, 16, 26, 25, 20, 19, 18, 17, 12, 11, 21, 22, 7, 8, 3, 4, 5, 6, 31, 32, 33, 34, 29, 30, 14, 13, 27, 28, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (0, false), (0, true), (10, false), (1, true), (3, false), (9, false), (15, true), (3, true), (5, false), (2, true), (6, false), (6, true), (7, false), (4, false), (8, false), (2, false), (5, true), (8, true), (12, false), (9, true), (1, false), (10, true), (11, false), (11, true), (15, false), (12, true), (13, false), (13, true), (17, false), (14, true), (16, false), (7, true), (4, true), (16, true), (14, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (0, -1), (0, -2), (1, -2), (1, -2), (1, -2), (2, -2), (2, -2), (3, -2), (3, -2), (3, -3), (3, -3), (3, -4), (4, -4), (4, -4), (4, -4), (4, -5)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (0, 0), (1, 14), (1, 11), (1, 7), (1, 16), (0, 0), (1, 12), (0, 3), (0, 0), (0, 0), (0, 0), (0, 2), (0, 0), (0, 0), (0, 4), (0, 2), (0, 0)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 11, 1), (-24, 13, 1), (-18, 9, 1), (-18, 10, 1), (-12, 5, 1), (-12, 8, 1), (-6, 1, 1), (-6, 4, 1), (6, -4, 0), (6, -1, 0), (12, -8, 0), (12, -5, 0), (18, -10, 0), (18, -9, 0), (24, -13, 0), (24, -11, 0)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-24:ℤ)*t + (11) + (6*H)*(1) ∧ 0 < (6:ℤ)*t + (-4) + (6*H)*(0)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep0
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep1
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (1, 2, 0), (2, 2, 0), (2, 1, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 1, 2, 1, 0, 2, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [0, 4, 2, 15, 1, 5, 12, 10, 14, 9, 7, 17, 3, 16, 11, 6, 13, 8].getD (i.val) 0

def decode (i : ℕ) : Fin 18 :=
  [0, 4, 5, 2, 15, 10, 16, 17, 9].getD (i) 0

def rank (i : Port 18) : ℕ :=
  [0, 1, 2, 23, 24, 25, 26, 21, 22, 3, 4, 5, 6, 16, 15, 32, 31, 11, 12, 13, 14, 33, 34, 18, 17, 27, 28, 9, 10, 19, 20, 7, 8, 29, 30, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (0, false), (0, true), (4, false), (1, true), (2, false), (2, true), (15, false), (3, true), (1, false), (4, true), (5, false), (5, true), (7, false), (10, false), (8, false), (17, false), (14, false), (8, true), (9, false), (9, true), (7, true), (10, true), (12, false), (6, true), (3, false), (12, true), (16, false), (13, true), (11, true), (14, true), (6, false), (15, true), (13, false), (16, true), (11, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (0, -1), (1, -1), (1, -1), (1, -2), (1, -2), (1, -3), (1, -3), (2, -3), (2, -3), (3, -3), (3, -3), (3, -3), (4, -3), (4, -3), (4, -3), (4, -4)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (0, 0), (0, 0), (1, 90), (0, 0), (0, 0), (0, 44), (0, 0), (0, 38), (0, 0), (0, 0), (0, 91), (-1, 52), (0, 0), (-1, 48), (-2, 10), (0, 0), (-2, 5)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 8, 3), (-18, 3, 2), (-18, 4, 2), (-18, 8, 2), (-12, 2, 2), (-12, 4, 2), (-6, 0, 1), (-6, 1, 1), (-6, 4, 1), (6, -4, 0), (6, -1, 0), (6, 0, 0), (12, -4, -1), (12, -2, -1), (18, -8, -1), (18, -4, -1), (18, -3, -1), (24, -8, -2)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-18:ℤ)*t + (3) + (6*H)*(2) ∧ 0 < (12:ℤ)*t + (-4) + (6*H)*(-1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep1
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep2
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (1, 2, 0), (2, 2, 0), (2, 1, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 2, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [0, 4, 2, 6, 1, 8, 15, 10, 5, 3, 13, 14, 12, 7, 17, 9, 16, 11].getD (i.val) 0

def decode (i : ℕ) : Fin 18 :=
  [0, 4, 8, 2, 15, 13, 16, 17, 12].getD (i) 0

def rank (i : Port 18) : ℕ :=
  [0, 1, 2, 19, 20, 21, 22, 17, 18, 3, 4, 15, 16, 31, 32, 6, 5, 14, 13, 23, 24, 7, 8, 28, 27, 26, 25, 33, 34, 29, 30, 12, 11, 10, 9, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (0, false), (0, true), (4, false), (1, true), (2, false), (2, true), (6, false), (3, true), (1, false), (4, true), (8, true), (5, true), (15, false), (6, true), (8, false), (5, false), (9, false), (15, true), (3, false), (9, true), (7, true), (10, true), (12, false), (12, true), (13, false), (10, false), (7, false), (13, true), (11, true), (14, true), (16, false), (16, true), (17, false), (11, false), (14, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (0, -1), (1, -1), (1, -1), (1, -2), (1, -2), (2, -2), (2, -2), (2, -2), (2, -3), (2, -3), (3, -3), (3, -3), (4, -3), (4, -3), (4, -3), (4, -4)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (0, 0), (0, 0), (1, 6), (0, 0), (0, 0), (1, 8), (1, 6), (0, 0), (0, 2), (1, 11), (1, 8), (0, 0), (0, 4), (0, 1), (0, 10), (0, 0), (0, 5)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 8, 2), (-18, 4, 2), (-12, 2, 1), (-12, 3, 1), (-12, 4, 1), (-6, 0, 1), (-6, 1, 1), (-6, 2, 1), (-6, 4, 1), (6, -4, 0), (6, -2, 0), (6, -1, 0), (6, 0, 0), (12, -4, 0), (12, -3, 0), (12, -2, 0), (18, -4, -1), (24, -8, -1)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-24:ℤ)*t + (8) + (6*H)*(2) ∧ 0 < (18:ℤ)*t + (-4) + (6*H)*(-1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep2
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep3
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 2, 0, 1, 2, 1, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [9, 7, 14, 15, 1, 5, 3, 4, 2, 0, 10, 8, 12, 16, 11, 6, 13, 17].getD (i.val) 9

def decode (i : ℕ) : Fin 18 :=
  [9, 7, 5, 14, 15, 10, 16, 17, 12].getD (i) 9

def rank (i : Port 18) : ℕ :=
  [0, 7, 8, 22, 21, 13, 14, 24, 23, 18, 17, 16, 15, 10, 9, 19, 20, 5, 6, 1, 2, 3, 4, 29, 30, 31, 32, 27, 28, 12, 11, 25, 26, 33, 34, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (9, false), (0, true), (2, false), (8, false), (14, true), (2, true), (4, false), (1, true), (5, false), (5, true), (6, false), (3, false), (7, false), (1, false), (4, true), (7, true), (11, false), (8, true), (0, false), (9, true), (10, false), (10, true), (14, false), (11, true), (12, false), (12, true), (16, false), (13, true), (15, false), (6, true), (3, true), (15, true), (13, false), (16, true), (17, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (0, -1), (1, -1), (1, -1), (1, -2), (2, -2), (2, -2), (3, -2), (3, -2), (3, -2), (3, -3), (3, -3), (4, -3), (4, -3), (4, -4), (4, -4), (4, -5)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (1, 71), (1, 68), (1, 66), (1, 69), (0, 0), (1, 61), (1, 64), (1, 61), (0, 0), (0, 0), (1, 59), (0, 0), (0, 0), (1, 57), (1, 53), (0, 0), (0, 0)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 11, 0), (-24, 13, 0), (-18, 8, 0), (-18, 9, 0), (-12, 4, 0), (-12, 7, 0), (-6, 2, 0), (-6, 5, 0), (6, -5, 1), (6, -2, 1), (12, -7, 1), (12, -4, 1), (18, -9, 1), (18, -8, 1), (24, -13, 1), (24, -11, 1)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-24:ℤ)*t + (11) + (6*H)*(0) ∧ 0 < (24:ℤ)*t + (-13) + (6*H)*(1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep3
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep4
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 0), (2, 0, 0), (2, -1, 0), (1, 0, 0), (2, 0, 0), (1, 1, 0), (2, 1, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 0, 2, 0, 2, 1, 0, 1, 0, 1, 2, 1, 0, 2, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [0, 4, 2, 15, 7, 8, 6, 1, 5, 12, 10, 14, 3, 16, 17, 9, 13, 11].getD (i.val) 0

def decode (i : ℕ) : Fin 18 :=
  [0, 7, 8, 2, 15, 10, 16, 17, 6].getD (i) 0

def rank (i : Port 18) : ℕ :=
  [0, 1, 2, 7, 8, 9, 10, 32, 31, 3, 4, 27, 28, 29, 30, 6, 5, 26, 25, 17, 18, 19, 20, 15, 16, 11, 12, 22, 21, 34, 33, 24, 23, 13, 14, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (0, false), (0, true), (7, true), (1, true), (2, false), (2, true), (4, false), (7, false), (1, false), (4, true), (8, true), (5, true), (6, false), (6, true), (8, false), (5, false), (9, false), (15, true), (12, false), (9, true), (10, false), (10, true), (17, false), (11, true), (3, false), (12, true), (14, false), (11, false), (15, false), (3, true), (16, false), (13, true), (13, false), (16, true), (14, true)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (0, -1), (1, -1), (1, -1), (2, -1), (2, -1), (2, -1), (2, -2), (2, -2), (2, -3), (3, -3), (3, -3), (3, -3), (4, -3), (4, -3), (4, -3), (4, -4)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (1, 11), (0, 0), (1, 6), (0, 3), (0, 0), (0, 0), (0, 8), (0, 0), (0, 2), (0, 0), (1, 7), (0, 4), (0, 0), (0, 0), (0, 10), (0, 0), (0, 5)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 8, 2), (-18, 8, 1), (-12, 2, 1), (-12, 3, 1), (-12, 4, 1), (-6, 0, 1), (-6, 1, 1), (-6, 2, 1), (-6, 4, 1), (6, -4, 0), (6, -2, 0), (6, -1, 0), (6, 0, 0), (12, -4, 0), (12, -3, 0), (12, -2, 0), (18, -8, 0), (24, -8, -1)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-18:ℤ)*t + (8) + (6*H)*(1) ∧ 0 < (24:ℤ)*t + (-8) + (6*H)*(-1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep4
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep5
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (-1, 3, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [6, 4, 8, 0, 1, 14, 3, 7, 5, 12, 16, 11, 9, 10, 2, 15, 13, 17].getD (i.val) 6

def decode (i : ℕ) : Fin 18 :=
  [6, 4, 11, 14, 15, 7, 16, 17, 12].getD (i) 6

def rank (i : Port 18) : ℕ :=
  [0, 21, 22, 12, 11, 2, 1, 14, 13, 23, 24, 19, 20, 15, 16, 17, 18, 10, 9, 30, 29, 5, 6, 7, 8, 31, 32, 4, 3, 25, 26, 27, 28, 33, 34, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (6, false), (0, true), (2, false), (8, true), (3, false), (0, false), (4, false), (1, true), (1, false), (4, true), (8, false), (5, true), (3, true), (6, true), (7, false), (7, true), (9, false), (12, false), (10, false), (16, false), (13, true), (10, true), (11, false), (11, true), (9, true), (12, true), (14, false), (2, true), (5, false), (14, true), (15, false), (15, true), (13, false), (16, true), (17, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (1, -1), (1, -1), (1, -2), (2, -2), (2, -2), (2, -2), (2, -3), (2, -3), (2, -4), (3, -4), (3, -4), (4, -4), (4, -4), (4, -5), (4, -5), (4, -6)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 2), (0, 0), (1, 7), (1, 9), (0, 0), (1, 1), (1, 4), (0, 0), (2, 11), (0, 0), (2, 5), (0, 0), (0, 0), (2, 0), (2, 3), (0, 0), (3, 8), (0, 0)].getD (i.val) (0, 2)

def tests : List Bound :=
  [(-24, 16, -1), (-18, 10, 0), (-12, 8, 0), (-12, 9, 0), (-12, 10, 0), (-6, 2, 0), (-6, 4, 0), (-6, 5, 0), (-6, 6, 0), (6, -6, 1), (6, -5, 1), (6, -4, 1), (6, -2, 1), (12, -10, 1), (12, -9, 1), (12, -8, 1), (18, -10, 1), (24, -16, 2)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-24:ℤ)*t + (16) + (6*H)*(-1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep5
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep6
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (-1, 3, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [6, 4, 8, 0, 1, 14, 3, 7, 5, 12, 16, 11, 9, 10, 2, 15, 13, 17].getD (i.val) 6

def decode (i : ℕ) : Fin 18 :=
  [6, 4, 11, 14, 15, 7, 16, 17, 12].getD (i) 6

def rank (i : Port 18) : ℕ :=
  [0, 21, 22, 12, 11, 2, 1, 14, 13, 23, 24, 19, 20, 15, 16, 17, 18, 10, 9, 30, 29, 5, 6, 7, 8, 31, 32, 4, 3, 25, 26, 27, 28, 33, 34, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (6, false), (0, true), (2, false), (8, true), (3, false), (0, false), (4, false), (1, true), (1, false), (4, true), (8, false), (5, true), (3, true), (6, true), (7, false), (7, true), (9, false), (12, false), (10, false), (16, false), (13, true), (10, true), (11, false), (11, true), (9, true), (12, true), (14, false), (2, true), (5, false), (14, true), (15, false), (15, true), (13, false), (16, true), (17, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (1, -1), (1, -1), (1, -2), (2, -2), (2, -2), (2, -2), (2, -3), (2, -3), (2, -4), (3, -4), (3, -4), (4, -4), (4, -4), (4, -5), (4, -5), (4, -6)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 2), (0, 0), (1, 43), (0, 33), (0, 0), (0, 25), (-1, 16), (0, 0), (-1, 11), (0, 0), (-1, 5), (0, 0), (0, 0), (-1, 36), (-2, 27), (0, 0), (-2, 20), (0, 0)].getD (i.val) (0, 2)

def tests : List Bound :=
  [(-24, 16, 3), (-18, 10, 3), (-12, 8, 2), (-12, 9, 2), (-12, 10, 2), (-6, 2, 1), (-6, 4, 1), (-6, 5, 1), (-6, 6, 1), (6, -6, 0), (6, -5, 0), (6, -4, 0), (6, -2, 0), (12, -10, -1), (12, -9, -1), (12, -8, -1), (18, -10, -2), (24, -16, -2)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-24:ℤ)*t + (16) + (6*H)*(3) ∧ 0 < (18:ℤ)*t + (-10) + (6*H)*(-2)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep6
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep7
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (-1, 3, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [3, 1, 14, 0, 4, 2, 12, 16, 8, 6, 7, 5, 9, 10, 11, 15, 13, 17].getD (i.val) 3

def decode (i : ℕ) : Fin 18 :=
  [3, 1, 8, 14, 15, 4, 16, 17, 12].getD (i) 3

def rank (i : Port 18) : ℕ :=
  [0, 7, 8, 9, 10, 5, 6, 1, 2, 3, 4, 19, 20, 16, 15, 24, 23, 22, 21, 30, 29, 25, 26, 18, 17, 31, 32, 28, 27, 11, 12, 13, 14, 33, 34, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (3, false), (0, true), (1, false), (1, true), (5, false), (2, true), (0, false), (3, true), (4, false), (4, true), (11, true), (5, true), (7, false), (16, false), (8, false), (8, true), (9, false), (6, false), (10, false), (13, true), (7, true), (10, true), (12, false), (6, true), (9, true), (12, true), (14, false), (11, false), (2, false), (14, true), (15, false), (15, true), (13, false), (16, true), (17, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (1, -1), (1, -1), (1, -1), (1, -2), (1, -2), (1, -3), (2, -3), (2, -3), (3, -3), (3, -3), (3, -3), (4, -3), (4, -3), (4, -4), (4, -4), (4, -5)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (0, 0), (1, 91), (0, 0), (0, 0), (0, 71), (0, 68), (0, 65), (0, 0), (-1, 45), (-1, 42), (-2, 28), (-2, 26), (-2, 24), (-3, 9), (0, 0), (-3, 2), (0, 0)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 10, 4), (-18, 8, 3), (-18, 9, 3), (-12, 4, 2), (-12, 5, 2), (-12, 6, 2), (-12, 7, 2), (-6, 0, 1), (-6, 1, 1), (-6, 2, 1), (-6, 4, 1), (-6, 5, 1), (6, -5, 0), (6, -4, 0), (6, -2, 0), (6, -1, 0), (6, 0, 0), (12, -7, -1), (12, -6, -1), (12, -5, -1), (12, -4, -1), (18, -9, -2), (18, -8, -2), (24, -10, -3)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (24:ℤ)*t + (-10) + (6*H)*(-3)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep7
end

section
open scoped Classical
namespace Gillibert.Belt.Sweep8
open Gillibert.Third

def cells (i : ℕ) : Cell :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 2, 0), (-1, 3, 0), (-1, 2, 0), (0, 2, 0), (0, 1, 0), (1, 1, 0), (0, 2, 0), (1, 2, 0), (0, 3, 0)].getD (i) (0, 0, 0)

def ink (i : ℕ) : Color :=
  [1, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1].getD (i) 1

def mate (i : Fin 18) : Fin 18 :=
  [3, 1, 8, 0, 7, 2, 12, 4, 14, 6, 16, 11, 9, 10, 5, 15, 13, 17].getD (i.val) 3

def decode (i : ℕ) : Fin 18 :=
  [3, 1, 11, 14, 15, 7, 16, 17, 12].getD (i) 3

def rank (i : Port 18) : ℕ :=
  [0, 17, 18, 19, 20, 15, 16, 1, 2, 13, 14, 29, 30, 4, 3, 12, 11, 21, 22, 5, 6, 26, 25, 24, 23, 31, 32, 27, 28, 10, 9, 8, 7, 33, 34, 35].getD (2*i.1.val + i.2.toNat) 0

def prev (i : Port 18) : Port 18 :=
  [(17, true), (3, false), (0, true), (1, false), (1, true), (5, false), (2, true), (0, false), (3, true), (7, true), (4, true), (14, false), (5, true), (7, false), (4, false), (8, false), (14, true), (2, false), (8, true), (6, true), (9, true), (11, false), (11, true), (12, false), (9, false), (6, false), (12, true), (10, true), (13, true), (15, false), (15, true), (16, false), (10, false), (13, false), (16, true), (17, false)].getD (2*i.1.val + i.2.toNat) (17, true)

theorem wire : Wired (fun i => slope ink i.val) mate Succ := by
  apply certificate (0,false) rank prev
  decide


def winds (i : ℕ) : Wind :=
  [(0, 0), (0, 0), (0, -1), (1, -1), (1, -1), (1, -1), (1, -2), (2, -2), (2, -2), (2, -3), (2, -3), (2, -4), (3, -4), (3, -4), (4, -4), (4, -4), (4, -5), (4, -5), (4, -6)].getD (i) (0, 0)

def turns (i : Fin 18) : ℤ × ℕ :=
  [(0, 0), (0, 0), (1, 91), (0, 0), (0, 0), (0, 47), (0, 43), (0, 0), (0, 95), (0, 92), (0, 89), (0, 0), (-1, 45), (-1, 42), (-2, 3), (0, 0), (-1, 92), (0, 0)].getD (i.val) (0, 0)

def tests : List Bound :=
  [(-24, 16, 3), (-18, 14, 2), (-12, 8, 2), (-12, 9, 2), (-12, 10, 2), (-6, 2, 1), (-6, 4, 1), (-6, 5, 1), (-6, 6, 1), (6, -6, 0), (6, -5, 0), (6, -4, 0), (6, -2, 0), (12, -10, -1), (12, -9, -1), (12, -8, -1), (18, -14, -1), (24, -16, -2)]

theorem pattern : Pattern ink cells winds mate := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,wire,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · exact ⟨fun i : Fin 9 => decode i.val,by decide⟩

theorem done {H t : ℤ} (_h : 2 ≤ H) (_lo : 0 ≤ t) (_hi : t < H)
    (ok : 0 < (-18:ℤ)*t + (14) + (6*H)*(2) ∧ 0 < (12:ℤ)*t + (-10) + (6*H)*(-1)) : Works H t := by
  refine certify pattern turns tests ?_ ?_
  · decide
  · intro u hu
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold positive <;> dsimp only <;> omega

end Gillibert.Belt.Sweep8
end

section
namespace Gillibert.Belt

theorem sweeps {H t : ℤ} (h : 2 ≤ H) (lo : 0 ≤ t) (hi : t < H) : Works H t := by
  by_cases a0 : 0 < (-24:ℤ)*t + (11) + (6*H)*(1) ∧ 0 < (6:ℤ)*t + (-4) + (6*H)*(0)
  · exact Sweep0.done h lo hi a0
  by_cases a1 : 0 < (-18:ℤ)*t + (3) + (6*H)*(2) ∧ 0 < (12:ℤ)*t + (-4) + (6*H)*(-1)
  · exact Sweep1.done h lo hi a1
  by_cases a2 : 0 < (-24:ℤ)*t + (8) + (6*H)*(2) ∧ 0 < (18:ℤ)*t + (-4) + (6*H)*(-1)
  · exact Sweep2.done h lo hi a2
  by_cases a3 : 0 < (-24:ℤ)*t + (11) + (6*H)*(0) ∧ 0 < (24:ℤ)*t + (-13) + (6*H)*(1)
  · exact Sweep3.done h lo hi a3
  by_cases a4 : 0 < (-18:ℤ)*t + (8) + (6*H)*(1) ∧ 0 < (24:ℤ)*t + (-8) + (6*H)*(-1)
  · exact Sweep4.done h lo hi a4
  by_cases a5 : 0 < (-24:ℤ)*t + (16) + (6*H)*(-1)
  · exact Sweep5.done h lo hi a5
  by_cases a6 : 0 < (-24:ℤ)*t + (16) + (6*H)*(3) ∧ 0 < (18:ℤ)*t + (-10) + (6*H)*(-2)
  · exact Sweep6.done h lo hi a6
  by_cases a7 : 0 < (24:ℤ)*t + (-10) + (6*H)*(-3)
  · exact Sweep7.done h lo hi a7
  by_cases a8 : 0 < (-18:ℤ)*t + (14) + (6*H)*(2) ∧ 0 < (12:ℤ)*t + (-10) + (6*H)*(-1)
  · exact Sweep8.done h lo hi a8
  omega


end Gillibert.Belt
end

section
open scoped Classical
namespace Gillibert.Six
open Gillibert.Third Gillibert.Third.Domino
noncomputable section

variable {Q P : Type} [AddCommGroup Q] [AddCommGroup P] (e : Color → Q)

def strip (x : Q) : List Color → List (Color × Q)
  | [] => []
  | i::l => (i,x) :: strip (x + e i + e 2) l

def net : List Color → Q
  | [] => 0
  | i::l => (e i + e 2) + net l

theorem strip_labels (l : List Color) (ok : ∀ i ∈ l, i ≠ 2) (x : Q) :
    ∀ a ∈ strip e x l, a.1 ≠ 2 := by
  induction l generalizing x with
  | nil => simp [strip]
  | cons i l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact ok i List.mem_cons_self
    · exact ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) _ a h

theorem strip_append (x : Q) (w : List (Color × Q)) (ch : w.IsChain (Join e))
    (l : List Color) (hd : ∀ a ∈ w.head?, a.2 = x + net e l) :
    (strip e x l ++ w).IsChain (Join e) := by
  induction l generalizing x with
  | nil => exact ch
  | cons i l ih =>
    rw [strip,List.cons_append]
    have h : ∀ a ∈ w.head?, a.2 = x + e i + e 2 + net e l := by
      intro a ha
      rw [hd _ ha,net,add_assoc,add_assoc,add_assoc]
    have r := ih _ h
    cases l with
    | nil =>
      simp only [strip,List.nil_append]
      cases w with
      | nil => simp
      | cons a w =>
        apply List.isChain_cons_cons.mpr
        exact ⟨by simpa [Join,net] using h a (by simp),ch⟩
    | cons j l =>
      exact List.isChain_cons_cons.mpr ⟨rfl,r⟩

theorem strip_chain (l : List Color) (ne : l ≠ []) (r : List Q)
    (ch : r.IsChain (fun x y => y = x + net e l)) :
    (r.flatMap (fun x => strip e x l)).IsChain (Join e) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.flatMap_cons]
    apply strip_append e x _ (ih ch.of_cons)
    cases r with
    | nil => simp
    | cons y r =>
      have m : y = x + net e l := ch.rel
      cases l with
      | nil => contradiction
      | cons i l => simp [strip,m]

theorem slide (a b : Q) (l : List Color) :
    (strip e (a+b) l).flatMap (pair e) = ((strip e b l).flatMap (pair e)).map (a+·) := by
  induction l generalizing b with
  | nil => simp [strip]
  | cons i l ih =>
    rw [strip,strip,List.flatMap_cons,List.flatMap_cons,List.map_append]
    rw [add_assoc a,add_assoc a,ih]
    simp [pair,add_assoc]

def layout (u v : P) (n : ℕ) :=
  (List.range n).flatMap fun i => [i • v,i • v + u]

theorem positions (q : Q →+ P) (u v : P) (l : List Color)
    (sat : ∀ i ∈ l, q (e i) = u ∧ q (e i + e 2) = v)
    (x : Q) : ((strip e x l).flatMap (pair e)).map q = (layout u v l.length).map (q x+·) := by
  induction l generalizing x with
  | nil => simp [strip,layout]
  | cons i l ih =>
    obtain ⟨a,b⟩ := sat i List.mem_cons_self
    rw [strip,List.flatMap_cons,List.map_append,
      ih (fun j h => sat j (List.mem_cons_of_mem _ h)),List.length_cons]
    simp only [layout,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      zero_smul,zero_add,List.map_append,List.map_flatMap,pair,
      List.map_cons,List.map_nil,map_add,a,succ_nsmul]
    rw [map_add,a] at b
    simp [← b,add_comm,add_left_comm,add_assoc]

end
end Gillibert.Six
end

section
open scoped Classical
namespace Gillibert.Six
open Gillibert.Third Gillibert.Third.Domino
noncomputable section

variable {Q P : Type} [AddCommGroup Q] [AddCommGroup P] {u v : P}

theorem unique (ne : u ∉ AddSubgroup.zmultiples v) : (layout u v (addOrderOf v)).Nodup := by
  have neq (i j : ℕ) : i • v ≠ j • v + u := by
    intro e
    have hu : u = i • v - j • v := by rw [e];abel
    exact ne (hu ▸ (AddSubgroup.zmultiples v).sub_mem
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _))
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => by simp [neq],List.nodup_range.imp_of_mem ?_⟩
  intro i j hi hj p
  have n : i • v ≠ j • v := by
    rwa [Ne,nsmul_inj_mod,Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  apply List.disjoint_left.mpr
  intro z a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl|rfl
  · exact b.elim n (neq _ _)
  · exact b.elim (neq _ _).symm (fun e => n (add_right_cancel e))

theorem fill [Finite P] (two : (2:ℤ) • u = 0)
    (span : ∀ t, ∃ i j : ℤ, i • u + j • v = t) (t : P) :
    t ∈ layout u v (addOrderOf v) := by
  obtain ⟨i,j,rfl⟩ := span t
  have mem : j • v ∈ AddSubgroup.zmultiples v := AddSubgroup.mem_zmultiples_iff.mpr ⟨j,rfl⟩
  rw [← mem_multiples_iff_mem_zmultiples,AddSubmonoid.mem_multiples_iff] at mem
  obtain ⟨l,hl⟩ := mem
  have red : i • u = (i%2) • u := by
    conv => lhs; arg 1; rw [← Int.emod_add_mul_ediv i 2]
    rw [add_smul,Int.mul_comm,mul_smul,two,smul_zero,add_zero]
  refine List.mem_flatMap.mpr ⟨l % addOrderOf v,List.mem_range.mpr
    (Nat.mod_lt _ (addOrderOf_pos _)),?_⟩
  rcases (show i%2=0 ∨ i%2=1 by omega) with s|s <;> simp [red,s,hl,add_comm]

theorem plan [Finite Q] [Finite P] (e : Color → Q) (p : Q →+ P)
    (ker : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • e 0))
    (n : e 1 = -e 0)
    (ne : p (e 0) ∉ AddSubgroup.zmultiples (p (e 0 + e 2)))
    (span : ∀ t, ∃ i j : ℤ, i • p (e 0) + j • p (e 0 + e 2) = t)
    (l : List Color) (ok : ∀ i ∈ l, i ≠ 2) (len : l.length = addOrderOf (p (e 0+e 2)))
    (net0 : p (net e l) = 0) (gen : 2 • e 0 ∈ AddSubgroup.zmultiples (net e l)) :
    Plan e := by
  let H := AddSubgroup.zmultiples (2 • e 0)
  have m : net e l ∈ H := (ker _).mp net0
  obtain ⟨r,nd,ch,all⟩ := march H _ _ m m (fun L h _ =>
    AddSubgroup.zmultiples_le.mpr ((AddSubgroup.zmultiples_le.mpr h) gen))
  have ln : l ≠ [] := by
    intro h
    rw [h,List.length_nil] at len
    exact (addOrderOf_pos _).ne len
  have step := strip_chain e l ln r (ch.imp (fun {_ _} g => g.elim id id))
  let a := fun x => strip e x l
  let z := (a 0).flatMap (pair e)
  have two : (2:ℤ) • p (e 0) = 0 := by
    simpa [two_smul] using (ker _).mpr (AddSubgroup.mem_zmultiples (2 • e 0))
  have same (i) (hi : i ∈ l) : p (e i) = p (e 0) ∧ p (e i + e 2) = p (e 0 + e 2) := by
    have f : p (e i) = p (e 0) := by
      fin_cases i
      · rfl
      · change p (e 1) = p (e 0)
        rw [n,map_neg]
        exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_smul] using two)
      · exact (ok _ hi rfl).elim
    exact ⟨f,by rw [map_add,f,map_add]⟩
  have loc : z.map p = layout (p (e 0)) (p (e 0+e 2)) (addOrderOf (p (e 0+e 2))) := by
    simpa [z,a,len] using positions e p _ _ l same 0
  have zn : (z.map p).Nodup := loc.symm ▸ unique ne
  have order : ((r.flatMap a).flatMap (pair e)) =
      r.flatMap (fun x => z.map (x+·)) := by
    rw [List.flatMap_assoc]
    exact congrArg (fun f => r.flatMap f) (funext fun x => by
      simpa only [a,z,add_zero] using slide e x 0 l)
  refine ⟨r.flatMap a,?_,step,?_,?_⟩
  · intro t ht
    obtain ⟨x,_,e'⟩ := List.mem_flatMap.mp ht
    exact strip_labels e l ok x t e'
  · rw [order]
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (List.Nodup.of_map _ zn).map (fun _ _ h => add_left_cancel h),?_⟩
    apply nd.imp_of_mem
    intro x y hx hy diff
    apply List.disjoint_left.mpr
    intro t ht hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hs
    have q := congrArg p eq
    rw [map_add,map_add,(ker x).mpr ((all _).mp hx),(ker y).mpr ((all _).mp hy),
      zero_add,zero_add] at q
    obtain rfl := List.inj_on_of_nodup_map zn hj hi q
    exact diff (add_right_cancel eq.symm)
  · intro t
    have w : p t ∈ z.map p := by rw [loc]; exact fill two span _
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp w
    rw [order,List.mem_flatMap]
    exact ⟨t-y,(all _).mpr ((ker _).mp (by rw [map_sub,eq,sub_self])),
      List.mem_map.mpr ⟨y,hy,sub_add_cancel _ _⟩⟩

end
end Gillibert.Six
end

section
open scoped Classical
namespace Gillibert.Six
open Gillibert.Third
noncomputable section

variable {Q : Type} [AddCommGroup Q]

theorem miss {g v : Q} (m : v ∈ AddSubgroup.zmultiples g)
    (triple : (3:ℤ) • g ∈ AddSubgroup.zmultiples v)
    (bad : g ∉ AddSubgroup.zmultiples v) : v ∈ AddSubgroup.zmultiples ((3:ℤ) • g) := by
  obtain ⟨k,e⟩ := AddSubgroup.mem_zmultiples_iff.mp m
  have kv : k • g ∈ AddSubgroup.zmultiples v := e.symm ▸ AddSubgroup.mem_zmultiples v
  have red : (k%3) • g ∈ AddSubgroup.zmultiples v := by
    have d := (AddSubgroup.zmultiples v).zsmul_mem triple (k/3)
    rw [← mul_smul,mul_comm] at d
    rw [Int.emod_def,sub_smul]
    exact (AddSubgroup.zmultiples v).sub_mem kv d
  have h : k%3 = 0 := by
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with f|f|f
    · exact f
    · rw [f,one_smul] at red
      exact (bad red).elim
    · rw [f] at red
      have u := (AddSubgroup.zmultiples v).sub_mem triple red
      rw [← sub_smul,show (3:ℤ)-2=1 by decide,one_smul] at u
      exact (bad u).elim
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k/3,by
    rw [← mul_smul,Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h),e]⟩

theorem choice {g v w : Q} (mv : v ∈ AddSubgroup.zmultiples g)
    (mw : w ∈ AddSubgroup.zmultiples g)
    (tv : (3:ℤ) • g ∈ AddSubgroup.zmultiples v)
    (tw : (3:ℤ) • g ∈ AddSubgroup.zmultiples w)
    (diff : v-w=g ∨ v-w=2 • g) :
    g ∈ AddSubgroup.zmultiples v ∨ g ∈ AddSubgroup.zmultiples w := by
  by_contra! h
  let T := AddSubgroup.zmultiples ((3:ℤ) • g)
  have m : v-w ∈ T := T.sub_mem (miss mv tv h.1) (miss mw tw h.2)
  have mem : g ∈ T := by
    rcases diff with d|d
    · rwa [d] at m
    · rw [d] at m
      have p := T.sub_mem (AddSubgroup.mem_zmultiples ((3:ℤ) • g)) m
      convert p using 1
      module
  exact h.1 ((AddSubgroup.zmultiples_le.mpr tv) mem)

variable (e : Color → Q)

def Selected (v : Q) (t : ℕ) :=
  ∃ l : List Color, (∀ i ∈ l, i ≠ 2) ∧ l.length = t ∧ net e l = v

theorem words (n : e 1 = -e 0) (z : (6:ℤ) • e 2 = 0)
    (t : ℕ) (pos : 0 < t) (dv : t ∣ 6) :
    ∃ (v w : Q), Selected e v t ∧ Selected e w t ∧
      (v-w=2 • e 0 ∨ v-w=2 • (2 • e 0)) ∧
      (3:ℤ) • (2 • e 0) ∈ AddSubgroup.zmultiples v ∧
      (3:ℤ) • (2 • e 0) ∈ AddSubgroup.zmultiples w := by
  have cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 := by
    have le := Nat.le_of_dvd (by decide : 0 < 6) dv
    interval_cases t <;> first | decide | contradiction
  rcases cases with rfl|rfl|rfl|rfl
  · refine ⟨_,_,⟨[0],by decide,rfl,rfl⟩,⟨[1],by decide,rfl,rfl⟩,
      .inl ?_,AddSubgroup.mem_zmultiples_iff.mpr ⟨6,?_⟩,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨-6,?_⟩⟩
    · simp only [net,n];module
    · simp only [net]
      rw [← sub_eq_zero]
      convert congrArg ((1:ℤ) • ·) z using 1 <;> module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((-1:ℤ) • ·) z using 1 <;> module
  · refine ⟨_,_,⟨[0,0],by decide,rfl,rfl⟩,⟨[1,1],by decide,rfl,rfl⟩,
      .inr ?_,AddSubgroup.mem_zmultiples_iff.mpr ⟨3,?_⟩,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨-3,?_⟩⟩
    · simp only [net,n];module
    · simp only [net]
      rw [← sub_eq_zero]
      convert congrArg ((1:ℤ) • ·) z using 1 <;> module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((-1:ℤ) • ·) z using 1 <;> module
  · refine ⟨_,_,⟨[0,0,1],by decide,rfl,rfl⟩,⟨[1,1,0],by decide,rfl,rfl⟩,
      .inl ?_,AddSubgroup.mem_zmultiples_iff.mpr ⟨6,?_⟩,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨-6,?_⟩⟩
    · simp only [net,n];module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((3:ℤ) • ·) z using 1 <;> module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((-3:ℤ) • ·) z using 1 <;> module
  · refine ⟨_,_,⟨[0,0,0,0,1,1],by decide,rfl,rfl⟩,⟨[1,1,1,1,0,0],by decide,rfl,rfl⟩,
      .inr ?_,AddSubgroup.mem_zmultiples_iff.mpr ⟨3,?_⟩,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨-3,?_⟩⟩
    · simp only [net,n];module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((3:ℤ) • ·) z using 1 <;> module
    · simp only [net,n]
      rw [← sub_eq_zero]
      convert congrArg ((-3:ℤ) • ·) z using 1 <;> module

end
end Gillibert.Six
end

section
open scoped Classical
namespace Gillibert.Six
open Gillibert.Third Gillibert.Third.Domino
noncomputable section

variable {A Q P : Type} [AddCommGroup A] [AddCommGroup Q] [AddCommGroup P]

theorem parity (d : Color → A) (m : width d = 6)
    (f : A →+ Q) (p : Q →+ P)
    (k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1))
    (l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0))) :
    p (f (d 0)) ∉ AddSubgroup.zmultiples (p (f (d 0) + f (d 2))) := by
  intro mem
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  rw [← map_zsmul,← sub_eq_zero,← map_sub,l] at hi
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
  have v : j • (2 • d 0) - (i • (d 0+d 2) - d 0) ∈ AddSubgroup.zmultiples (d 0+d 1) := by
    rw [← k,map_sub,map_zsmul,map_nsmul,map_sub,map_zsmul,map_add,hj,sub_self]
  obtain ⟨r,e⟩ := AddSubgroup.mem_zmultiples_iff.mp v
  have z : (2*r-2*j+2*i-1) • layer d (d 0) = 0 := by
    have eq := congrArg (layer d) e
    simp only [map_zsmul,map_nsmul,map_add,map_sub,equal d 1,equal d 2] at eq
    convert sub_eq_zero.mpr eq using 1
    module
  have a := addOrderOf_dvd_iff_zsmul_eq_zero.mpr z
  change (↑(width d) : ℤ) ∣ _ at a
  rw [m] at a
  omega

theorem order [Finite Q] [Finite P] (e : Color → Q) (n : e 1 = -e 0)
    (z : 6 • e 2 = 0) (p : Q →+ P)
    (ker : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • e 0))
    (ne : p (e 0) ∉ AddSubgroup.zmultiples (p (e 0 + e 2)))
    (span : ∀ t, ∃ i j : ℤ, i • p (e 0) + j • p (e 0 + e 2) = t) :
    Plan e := by
  let v := p (e 0 + e 2)
  let t := addOrderOf v
  have two : 2 • p (e 0) = 0 := by
    simpa only [map_nsmul] using (ker _).mpr (AddSubgroup.mem_zmultiples (2 • e 0))
  have dv : t ∣ 6 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    unfold v
    rw [map_add,smul_add,← map_nsmul,← map_nsmul,z,map_zero,add_zero,map_nsmul]
    rw [show 6=3*2 by decide,mul_smul,two,smul_zero]
  have proj (l : List Color) (ok : ∀ i ∈ l, i ≠ 2) : p (net e l) = l.length • v := by
    induction l with
    | nil => simp [net]
    | cons i l ih =>
      have x : p (e i) = p (e 0) := by
        fin_cases i
        · rfl
        · change p (e 1) = p (e 0)
          rw [n,map_neg]
          exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_smul] using two)
        · exact (ok _ List.mem_cons_self rfl).elim
      rw [net,map_add,ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)),map_add,x,← map_add,
        List.length_cons,succ_nsmul,add_comm]
  have zero {w} (k : Selected e w t) : p w = 0 := by
    obtain ⟨l,ok,len,rfl⟩ := k
    rw [proj l ok,len]
    exact addOrderOf_nsmul_eq_zero _
  have ok {w} (k : Selected e w t) (gen : 2 • e 0 ∈ AddSubgroup.zmultiples w) : Plan e := by
    have q := zero k
    obtain ⟨l,h,len,rfl⟩ := k
    exact Six.plan e p ker n ne span l h len q gen
  obtain ⟨a,b,ha,hb,diff,ta,tb⟩ := words e n
    (by rw [show (6:ℤ)=↑(6:ℕ) from rfl,natCast_zsmul,z]) t (addOrderOf_pos _) dv
  exact (choice ((ker _).mp (zero ha)) ((ker _).mp (zero hb)) ta tb diff).elim (ok ha) (ok hb)

theorem trace [Finite A] (d : Color → A) (h : Rotates d) (m : width d = 6) : Trace d := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (d 0+d 1))
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 • f (d 0)))
  have k : ∀ t, f t = 0 ↔ t ∈ AddSubgroup.zmultiples (d 0+d 1) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have l : ∀ t, p t = 0 ↔ t ∈ AddSubgroup.zmultiples (2 • f (d 0)) :=
    fun t => QuotientAddGroup.eq_zero_iff _
  have n : f (d 1) = -f (d 0) := by
    apply eq_neg_of_add_eq_zero_right
    rw [← map_add]
    exact (k _).mpr (AddSubgroup.mem_zmultiples _)
  have z : 6 • f (d 2) = 0 := by
    have s := period_sum d h
    rw [m,total] at s
    have v := congrArg f s
    rwa [map_nsmul,map_add,map_add,n,add_neg_cancel,zero_add,map_zero] at v
  have sur : Function.Surjective (p.comp f) :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  apply lift d f k (QuotientAddGroup.mk'_surjective _)
  apply Six.order (f ∘ d) n z p l (parity d m f p k l)
  have ns : (p.comp f) (d 1) = -(p.comp f) (d 0) := by simp [n]
  rw [map_add p]
  exact spanning d h (p.comp f) sur ns


end
end Gillibert.Six
end

section
open scoped Classical IsMulCommutative
namespace Gillibert.Belt
open Gillibert.Third Gillibert.Two OMA.S_gillibert_ggraph_lovasz
noncomputable section

theorem narrow {A : Type} [AddCommGroup A] [Finite A] (d : Color → A) (h : Rotates d) :
    width d = 1 ∨ width d = 3 ∨ width d = 4 ∨ Trace d := by
  have pos : 0 < width d := addOrderOf_pos _
  by_cases a : width d = 1
  · exact .inl a
  by_cases b : width d = 3
  · exact .inr (.inl b)
  by_cases c : width d = 4
  · exact .inr (.inr (.inl c))
  by_cases v : width d = 6
  · exact .inr (.inr (.inr (Six.trace d h v)))
  exact .inr (.inr (.inr (Third.trace d h (by omega))))

variable {G : Type} [Group G] [Finite G] {S : Set G} {s t : S} {a b : G}
    [IsMulCommutative (commutator G)]

theorem hard {c : G} (p : Pair s t a b) (e : c = b⁻¹) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (out : a ∉ kernelPair a b)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G)
    [IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b))]
    [IsMulCommutative (domain (a*c⁻¹) (a⁻¹*c))]
    (m : width (dir (a*c⁻¹) (a⁻¹*c)) = 3) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have l := Six.linked p e zz m
  rcases narrow _ (rotates (a*b⁻¹) (a⁻¹*b)) with h|h|h|h
  · exact cyclic_path p hc out (Six.cyclic _ _ h l)
  · exact width_three p hc vt out xx h l sweeps
  · exact path_of_trace p hc out (Six.four _ (rotates _ _) h l)
  · exact path_of_trace p hc out h

theorem theorem_of_derived (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (oa : a ∉ commutator G) (ob : b ∉ commutator G)
    (xx : a*b⁻¹ ∉ commutator G) (zz : a*b ∉ commutator G) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  have z : a*(b⁻¹)⁻¹ ∉ commutator G := by simpa
  have out : a ∉ kernelPair a b := fun u => (ab_orbit p u).elim oa (fun h => h.elim ob zz)
  have other : a ∉ kernelPair a b⁻¹ := fun u => (ab_orbit p.right_inv u).elim oa
    (fun h => h.elim (fun v => ob ((commutator G).inv_mem_iff.mp v)) xx)
  have i : IsMulCommutative (domain (a*b⁻¹) (a⁻¹*b)) := by rw [domain_exact p hc xx]; infer_instance
  have j : IsMulCommutative (domain (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹)) := by
    rw [domain_exact p.right_inv hc z]; infer_instance
  have hard1 := hard p rfl hc vt out xx zz
  have hard2 := hard p.right_inv (inv_inv b).symm hc vt other z xx
  have second := narrow _ (rotates (a*(b⁻¹)⁻¹) (a⁻¹*b⁻¹))
  rcases narrow _ (rotates (a*b⁻¹) (a⁻¹*b)) with h|h|h|h
  · rcases second with k|k|k|k
    · exact both_thin p hc out xx zz h k
    · exact hard1 k
    · exact help_thin p.right_inv (inv_inv b).symm hc other z xx k h
    · exact path_of_trace p.right_inv hc other k
  · exact hard2 h
  · rcases second with k|k|k|k
    · exact help_thin p rfl hc out xx zz h k
    · exact hard1 k
    · have r := pin (show a*(b⁻¹)⁻¹ = a*b by rw [inv_inv]) p.bcube
        (domain_exact p.right_inv hc z) k
      exact path_of_trace p hc out (Domino.four _ (rotates _ _) h r)
    · exact path_of_trace p.right_inv hc other k
  · exact path_of_trace p hc out h


end
end Gillibert.Belt
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert Third
open scoped Classical IsMulCommutative

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro G grp fin S hc vt s t ne all _ hs ht old ab
  have P : Two.Pair s t (s:G) (t:G) :=
    ⟨ne,all,rfl,rfl,by rw [← hs,pow_orderOf_eq_one],by rw [← ht,pow_orderOf_eq_one]⟩
  have no := fun y => old ⟨ab,.inr y⟩
  have oa : (s:G) ∉ commutator G := fun h => no (.inl h)
  have ob : (t:G) ∉ commutator G := fun h => no (.inr (.inl h))
  have ox : (s:G)*(t:G)⁻¹ ∉ commutator G := fun h => no (.inr (.inr (.inl h)))
  have oz : (s:G)*(t:G) ∉ commutator G := fun h => no (.inr (.inr (.inr h)))
  exact Belt.theorem_of_derived P hc vt oa ob ox oz
end
