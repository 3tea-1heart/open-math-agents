import OMAReductions.R_arxiv_2509_13432_R1

-- Reduction arxiv-2509.13432.R1.H2.R2 of step arxiv-2509.13432.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_arxiv_2509_13432_R1_H2_R2

/- Vance Faber, Spanning Factorizations in Vertex-Transitive Digraphs
of Degree 2, Problem 6.6, https://arxiv.org/pdf/2509.13432v2#page=13.
Credit: @Air-crypto for the parent case split and @MattGaiser for the
observation in the root notes that two arc orbits give equivariant
factors. See also the regular-action route in the root R3 reduction.

Use any vertex-transitive subgroup without a local swap. Transport
the two labels from one vertex. Since the resulting factors commute
with this subgroup, equality of word endpoints at one vertex implies
equality at every vertex. Choose the shortest word to each destination
from one base, breaking ties lexicographically. These words are
simultaneously shortest from every start, and every contiguous part
of a chosen word is itself chosen.

This works in particular for every odd prime-power order and every
odd order with a transitive solvable subgroup. We give an independent
proof of the needed odd Hall subgroup statement, using Schur-Zassenhaus.
Theorems done136 and reverse136 leave exactly the oriented residual H2.
-/
open OMA.S_arxiv_2509_13432
open Finset

-- In the last nontrivial derived subgroup, the Sylow 2-subgroup is
-- characteristic because the derived subgroup is abelian.
private theorem normal136 (G : Type) [Group G] [Finite G] [hG : Group.IsSolvable G]
    [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ 1 < Nat.card N ∧
      (Odd (Nat.card N) ∨ ∃ e : ℕ, Nat.card N = 2^e) := by
  obtain ⟨m,hm⟩ := hG.solvable
  obtain ⟨k,hk,hk'⟩ : ∃ k, derivedSeries G k ≠ ⊥ ∧ derivedSeries G (k+1) = ⊥ := by
    induction m with
    | zero => exact (top_ne_bot (α := Subgroup G) hm).elim
    | succ m ih =>
      by_cases h : derivedSeries G m = ⊥
      · exact ih h
      · exact ⟨m,h,hm⟩
  let H := derivedSeries G k
  have hn : H.Normal := derivedSeries_normal _ _
  have hc : IsMulCommutative H := Subgroup.commutator_self_eq_bot_iff.mp hk'
  rcases Nat.even_or_odd (Nat.card H) with he | ho
  · let P : Sylow 2 H := default
    have cp : (P : Subgroup H).Characteristic := P.characteristic_of_normal (by infer_instance)
    refine ⟨(P : Subgroup H).map H.subtype, inferInstance, ?_, Or.inr ?_⟩
    · rw [Subgroup.card_subtype]
      exact (Subgroup.one_lt_card_iff_ne_bot _).mpr (P.ne_bot_of_dvd_card he.two_dvd)
    · rw [Subgroup.card_subtype]
      exact ⟨_,P.card_eq_multiplicity⟩
  · exact ⟨H,hn,(Subgroup.one_lt_card_iff_ne_bot H).mpr hk,Or.inl ho⟩

private theorem hallAux136 (m : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (eq : Nat.card G = m) : ∃ H : Subgroup G, Odd (Nat.card H) ∧ ∃ k : ℕ, H.index = 2^k := by
  revert G
  induction m using Nat.strongRecOn with | ind m ih => ?_
  rintro G _ _ _ rfl
  rcases subsingleton_or_nontrivial G with hs | hn
  · refine ⟨⊥, ?_, 0, ?_⟩
    · rw [Subgroup.card_bot]
      exact odd_one
    · rw [pow_zero, Subgroup.index_eq_one]
      exact Subsingleton.elim _ _
  obtain ⟨N,hN,big,kind⟩ := normal136 G
  have smaller : Nat.card (G ⧸ N) < Nat.card G := by
    have ip : 0 < N.index := Nat.card_pos (α := G ⧸ N)
    exact (lt_mul_of_one_lt_right ip big).trans_eq N.index_mul_card
  obtain ⟨K,oddK,k,hk⟩ := ih _ smaller (G ⧸ N) rfl
  by_cases top : K = ⊤
  · -- The whole quotient has odd order.
    rw [top,Subgroup.card_top] at oddK
    have oddI : Odd N.index := oddK
    rcases kind with oddN | ⟨e,he⟩
    · refine ⟨⊤, ?_, 0, by simp⟩
      rw [Subgroup.card_top, ← N.card_mul_index]
      exact oddN.mul oddI
    · have cop : Nat.Coprime (Nat.card N) N.index := by
        rw [he]
        exact oddI.coprime_two_left.pow_left e
      obtain ⟨H,h⟩ := Subgroup.exists_right_complement'_of_coprime cop
      exact ⟨H, h.symm.index_eq_card ▸ oddI, e, h.index_eq_card.trans he⟩
  · -- Otherwise lift to a proper subgroup and apply induction once more.
    let M := K.comap (QuotientGroup.mk' N)
    have ind : M.index = K.index :=
      K.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
    have lt : Nat.card M < Nat.card G := by
      by_contra! h
      exact top (Subgroup.index_eq_one.mp
        (ind.symm.trans (Subgroup.index_eq_one.mpr (M.eq_top_of_le_card h))))
    obtain ⟨H,oddH,j,hj⟩ := ih _ lt M rfl
    refine ⟨H.map M.subtype, ?_, j+k, ?_⟩
    · rwa [Subgroup.card_subtype]
    · rw [Subgroup.index_map_subtype, ind, hk, hj, pow_add]

theorem oddHall136 (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, Odd (Nat.card H) ∧ ∃ k : ℕ, H.index = 2^k :=
  hallAux136 _ G rfl

open MulAction in
theorem orbit136 {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (trans : ∀ x y, ∃ g : G, g.val x = y) (H : Subgroup G) (co : Nat.Coprime n H.index) :
    ∃ K : Subgroup (Equiv.Perm (Fin n)), K ≤ G ∧ Nat.card K = Nat.card H ∧
      ∀ x y, ∃ g : K, g.val x = y := by
  refine ⟨H.map G.subtype,Subgroup.map_subtype_le H,G.card_subtype H,?_⟩
  intro x y
  have full : orbit G x = Set.univ :=
    Set.eq_univ_of_forall fun z => mem_orbit_iff.mpr (trans x z)
  have dvd := Subgroup.index_dvd_of_le
    (show stabilizer G x ⊓ H ≤ stabilizer G x from inf_le_left)
  rw [index_stabilizer,full,Set.ncard_univ,Nat.card_fin,
    ← Subgroup.relIndex_mul_index (show stabilizer G x ⊓ H ≤ H from inf_le_right),
    Subgroup.inf_relIndex_right] at dvd
  change n ∣ (stabilizer H x).index * H.index at dvd
  rw [index_stabilizer] at dvd
  have pos : 0 < (orbit H x).ncard :=
    (Set.ncard_pos (Set.toFinite (orbit H x))).mpr ⟨x,mem_orbit_self x⟩
  have allH : orbit H x = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ,Nat.card_fin]
    exact Nat.le_of_dvd pos (co.dvd_of_dvd_mul_right dvd)
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp (show y ∈ orbit H x by rw [allH]; trivial)
  exact ⟨⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,hg⟩

open scoped Classical in
theorem label136 {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (out : ∀ v, {u | E v u}.ncard = 2) (G : Subgroup (Equiv.Perm (Fin n)))
    (aut : ∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (tr : ∀ x y, ∃ g : G, g.val x=y) (base : Fin n)
    (fix : ∀ g : G, g.val base = base → ∀ v, E base v → g.val v = v) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n), (∀ x i, E x (F i x)) ∧
      (∀ x y, E x y → ∃! i, F i x = y) ∧
      (∀ i, ∀ g : G, ∀ x, F i (g.val x) = g.val (F i x)) := by
  let S : Set (Fin n) := {u | E base u}
  have card : Fintype.card S = 2 := (Set.fintypeCard_eq_ncard S).trans (out base)
  let e : Fin 2 ≃ S := (Fintype.equivFinOfCardEq card).symm
  choose a ha using tr base
  let f := fun (i : Fin 2) (x : Fin n) => (a x).val (e i).val
  -- Two choices of automorphism taking base to the same vertex agree on both neighbors.
  have agree (b c : G) (eq : b.val base = c.val base) (v : Fin n) (hv : E base v) :
      b.val v = c.val v := by
    have stay : (b⁻¹*c).val base = base := by
      change b.val.symm (c.val base) = base
      rw [← eq,Equiv.symm_apply_apply]
    have h := fix (b⁻¹*c) stay v hv
    change b.val.symm (c.val v) = v at h
    exact (b.val.symm_apply_eq.mp h).symm
  have commute (i : Fin 2) (g : G) (x : Fin n) : f i (g.val x) = g.val (f i x) := by
    refine agree (a (g.val x)) (g*a x) ?_ _ (e i).property
    change (a (g.val x)).val base = g.val ((a x).val base)
    rw [ha,ha]
  -- Every nonempty invariant image is all vertices by transitivity.
  have bij (i : Fin 2) : Function.Bijective (f i) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
    intro y
    let x : Fin n := ⟨0,hn⟩
    obtain ⟨g,hg⟩ := tr (f i x) y
    exact ⟨g.val x,(commute i g x).trans hg⟩
  refine ⟨fun i => Equiv.ofBijective (f i) (bij i), ?_, ?_, commute⟩
  · intro x i
    have he := (aut (a x) base (e i).val).mp (e i).property
    rw [ha] at he
    exact he
  · intro x y he
    have back : E base ((a x).val.symm y) := by
      apply (aut (a x) _ _).mpr
      rw [ha,Equiv.apply_symm_apply]
      exact he
    obtain ⟨i,hi⟩ := e.surjective ⟨_,back⟩
    refine ⟨i,?_,?_⟩
    · change (a x).val (e i).val = y
      rw [hi]
      exact (a x).val.apply_symm_apply y
    · intro j hj
      apply e.injective
      rw [hi]
      exact Subtype.ext ((a x).val.eq_symm_apply.mpr hj)

theorem oddFix136 {n : ℕ} (E : Fin n → Fin n → Prop)
    (out : ∀ v, {u | E v u}.ncard = 2) (G : Subgroup (Equiv.Perm (Fin n)))
    (aut : ∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) (odd : Odd (Nat.card G))
    (x : Fin n) (g : G) (gx : g.val x = x) (y : Fin n) (hy : E x y) : g.val y = y := by
  by_contra ne
  have move (z : Fin n) (hz : E x z) : E x (g.val z) := by
    simpa only [gx] using (aut g x z).mp hz
  have pair : ({y,g.val y} : Set (Fin n)) = {u | E x u} := by
    refine Set.eq_of_subset_of_ncard_le (Set.pair_subset hy (move y hy)) ?_
    rw [out x,Set.ncard_pair (Ne.symm ne)]
  have swap : (g^2) • y = y := by
    have mem : g.val (g.val y) ∈ ({y,g.val y} : Set (Fin n)) := by
      rw [pair]
      exact move _ (move _ hy)
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rw [pow_two,mul_smul]
    exact mem.resolve_right (fun eq => ne (g.val.injective eq))
  have even (r : ℕ) : ((g^2)^r) • y = y := by
    induction r with
    | zero => rw [pow_zero,one_smul]
    | succ r ih => rw [pow_succ,mul_smul,swap,ih]
  obtain ⟨r,hr⟩ := odd
  have fix : g^Nat.card G • y = y := by rw [pow_card_eq_one',one_smul]
  rw [hr,pow_succ',pow_mul,mul_smul,even] at fix
  exact ne fix

theorem arc136 {n : ℕ} (E : Fin n → Fin n → Prop)
    (out : ∀ v, {u | E v u}.ncard = 2) (G : Subgroup (Equiv.Perm (Fin n)))
    (aut : ∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (tr : ∀ x y, ∃ g : G, g.val x=y)
    (move : ∀ x, ∃ g : G, g.val x = x ∧ ∃ y, E x y ∧ g.val y ≠ y) :
    ∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v := by
  intro x y u v xy uv
  obtain ⟨a,ax⟩ := tr x u
  have ay := (aut a x y).mp xy
  rw [ax] at ay
  obtain ⟨b,bu,w,uw,ne⟩ := move u
  have bw := (aut b u w).mp uw
  rw [bu] at bw
  -- The moved neighbor and its image exhaust the two outgoing choices.
  have sub : ({w,b.val w} : Set (Fin n)) ⊆ {z | E u z} := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact uw
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ bw
  have pair := Set.eq_of_subset_of_ncard_le sub (by rw [out, Set.ncard_pair ne.symm])
  have cases_of (z : Fin n) (hz : E u z) : z = w ∨ z = b.val w := by
    have mem : z ∈ {t | E u t} := hz
    rwa [← pair,Set.mem_insert_iff,Set.mem_singleton_iff] at mem
  by_cases hit : a.val y = v
  · exact ⟨a,ax,hit⟩
  rcases cases_of _ ay with h|h <;> rcases cases_of v uv with e|e
  · exact (hit (h.trans e.symm)).elim
  · exact ⟨b*a,(congrArg b.val ax).trans bu,(congrArg b.val h).trans e.symm⟩
  · refine ⟨b⁻¹*a,?_,?_⟩
    · change b.val.symm (a.val x) = u
      rw [ax,b.val.symm_apply_eq,bu]
    · change b.val.symm (a.val y) = v
      rw [h,e,Equiv.symm_apply_apply]
  · exact (hit (h.trans e.symm)).elim

theorem right136 {a b : List (Fin 2)} (h : List.Shortlex (· < ·) a b)
    (w : List (Fin 2)) : List.Shortlex (· < ·) (a++w) (b++w) := by
  rcases List.shortlex_def.mp h with l | ⟨len,lex⟩
  · exact List.Shortlex.of_length_lt (by simp [l])
  apply List.Shortlex.of_lex (by simp [len])
  clear h
  induction lex with
  | nil => simp at len
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (by simpa using len))

theorem append136 {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (a b : List (Fin 2)) (v : Fin n) :
    endpoint F (a++b) v = endpoint F a (endpoint F b v) := by
  simp [endpoint]

theorem path136 {n : ℕ} (F : Fin 2 → Equiv.Perm (Fin n))
    (E : Fin n → Fin n → Prop)
    (lab : ∀ x y, E x y → ∃! i, F i x = y)
    (x y : Fin n) (h : Relation.ReflTransGen E x y) :
    ∃ w, endpoint F w x = y := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | @tail a b _ step ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,hi,_⟩ := lab a b step
    exact ⟨i::w,show F i (endpoint F w x) = b by rw [hw,hi]⟩

/-- Uniform shortest routes with shortlex tie breaking. Every contiguous
part of a selected word belongs to the same set. -/
theorem tree136 {n : ℕ} (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (loops : ∀ x, ¬ E x x) (conn : ∀ x y, Relation.ReflTransGen E x y)
    (F : Fin 2 → Equiv.Perm (Fin n)) (good : ∀ x i, E x (F i x))
    (lab : ∀ x y, E x y → ∃! i, F i x = y)
    (G : Subgroup (Equiv.Perm (Fin n))) (tr : ∀ x y, ∃ g : G, g.val x=y)
    (com : ∀ i, ∀ g : G, ∀ x, F i (g.val x) = g.val (F i x)) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      (∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u) ∧
      (∀ w ∈ W, ∀ v z, endpoint F z v = endpoint F w v → w.length ≤ z.length) ∧
      ∀ a b c, a ++ b ++ c ∈ W → b ∈ W := by
  let o : Fin n := ⟨0,hn⟩
  have act (g : G) (w : List (Fin 2)) (v : Fin n) :
      endpoint F w (g.val v) = g.val (endpoint F w v) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change F i (endpoint F w (g.val v)) = g.val (F i (endpoint F w v))
      rw [ih,com]
  have same (a b : List (Fin 2)) (v u : Fin n) (e : endpoint F a v = endpoint F b v) :
      endpoint F a u = endpoint F b u := by
    obtain ⟨g,rfl⟩ := tr v u
    rw [act,act,e]
  let R := List.Shortlex (α := Fin 2) (· < ·)
  have wf : WellFounded R := List.Shortlex.wf wellFounded_lt
  have sel (v : Fin n) : ∃ w, endpoint F w o = v ∧
      ∀ z, endpoint F z o = v → ¬ R z w := by
    exact wf.has_min {z | endpoint F z o = v} (path136 F E lab o v (conn o v))
  choose r dest best using sel
  let W := univ.image r
  have minimal {w : List (Fin 2)} (h : w ∈ W) (v : Fin n) (z : List (Fin 2))
      (e : endpoint F z v = endpoint F w v) : ¬ R z w := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact best u z ((same _ _ v o e).trans (dest u))
  have mem (w : List (Fin 2)) (b : ∀ z, endpoint F z o = endpoint F w o → ¬ R z w) :
      w ∈ W := by
    let u := endpoint F w o
    have e : r u = w := Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·))
      _ _ (b _ (dest u)) (best u _ rfl)
    exact mem_image.mpr ⟨u,mem_univ _,e⟩
  refine ⟨W,mem [] (fun _ _ => List.not_shortlex_nil_right),?_,?_,?_,?_⟩
  · intro i
    apply mem
    intro z e lt
    have len : z.length ≤ 1 := by
      rcases List.shortlex_def.mp lt with l|⟨l,_⟩ <;> exact l.le
    match z with
    | [] =>
      change o = F i o at e
      exact loops o (by have g := good o i; rwa [← e] at g)
    | [j] =>
      have ji : j = i := (lab o (F i o) (good o i)).unique e rfl
      subst j
      exact lt_irrefl i ((List.shortlex_singleton_iff i i).mp lt)
    | _::_::_ => simp at len
  · intro v u
    obtain ⟨g,hg⟩ := tr o v
    let y := g.val.symm u
    have hit : r y ∈ W := mem_image.mpr ⟨y,mem_univ _,rfl⟩
    have fin : endpoint F (r y) v = u := by rw [← hg,act,dest];exact g.val.apply_symm_apply _
    refine ⟨r y,⟨hit,fin⟩,?_⟩
    rintro w ⟨hw,ew⟩
    exact Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·)) _ _
      (minimal hit v _ (ew.trans fin.symm)) (minimal hw v _ (fin.trans ew.symm))
  · intro w hw v z e
    exact le_of_not_gt fun h => minimal hw v z e (List.Shortlex.of_length_lt h)
  · intro a b c h
    apply mem
    intro z e less
    apply minimal h o (a++z++c)
    · rw [append136,append136,append136,append136,same z b o (endpoint F c o) e]
    · exact right136 (List.Shortlex.append_left less a) c

theorem oddSub136 {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (odd : Odd n) (kind : Group.IsSolvable G ∨ (∃ p k : ℕ, p.Prime ∧ n = p^k)) :
    ∃ H : Subgroup G, Odd (Nat.card H) ∧ Nat.Coprime n H.index := by
  rcases kind with solv | ⟨p,k,pr,e⟩
  · let _ := solv
    obtain ⟨H,oh,j,eq⟩ := oddHall136 G
    exact ⟨H,oh,eq.symm ▸ odd.coprime_two_right.pow_right j⟩
  by_cases z : k = 0
  · have one : n = 1 := by rw [e,z,pow_zero]
    exact ⟨⊥,by simp,by simp [one]⟩
  have po : Odd p := by
    refine pr.odd_of_ne_two fun f => ?_
    have dv : 2 ∣ n := by rw [e,← f];exact dvd_pow_self p z
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
  let _ : Fact p.Prime := ⟨pr⟩
  let H : Sylow p G := Classical.arbitrary _
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp H.isPGroup'
  refine ⟨H,?_,?_⟩
  · rw [ha]
    exact po.pow
  · conv_lhs => rw [e]
    exact (pr.coprime_iff_not_dvd.mpr H.not_dvd_index).pow_left _

theorem full136 {n : ℕ} (E : Fin n → Fin n → Prop) (h : vertexTransitive E) :
    ∃ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) ∧ ∀ x y, ∃ g : G, g.val x=y := by
  let G : Subgroup (Equiv.Perm (Fin n)) := {
    carrier := {g | ∀ x y, E x y ↔ E (g x) (g y)}
    one_mem' := fun _ _ => Iff.rfl
    mul_mem' := fun ha hb x y => (hb x y).trans (ha _ _)
    inv_mem' := by
      intro g hg x y
      simpa using
        (hg (g⁻¹ x) (g⁻¹ y)).symm }
  refine ⟨G,fun g => g.property,?_⟩
  intro x y
  obtain ⟨g,e,a⟩ := h x y
  exact ⟨⟨g,fun u v => (a u v).symm⟩,e⟩

/-- Uniform geodesic routes in the cases admitting a transitive
subgroup without a local swap, and two odd-order consequences.
The last clause closes the routes under all contiguous subwords. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) →
    (∀ v, {u | E v u}.ncard = 2) →
    ∀ G : Subgroup (Equiv.Perm (Fin n)),
    (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
    (∀ x y, ∃ g : G, g.val x=y) →
    ((∃ x, ∀ g : G, g.val x = x → ∀ y, E x y → g.val y = y) ∨
      (Odd n ∧ (Group.IsSolvable G ∨ ∃ p k : ℕ, p.Prime ∧ n = p^k)) ∨
      (∃ H : Subgroup G, Odd (Nat.card H) ∧ Nat.Coprime n H.index)) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i, E x (F i x)) ∧ (∀ x y, E x y → ∃! i, F i x = y) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        (∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u) ∧
        (∀ w ∈ W, ∀ v z, endpoint F z v = endpoint F w v → w.length ≤ z.length) ∧
        ∀ a b c, a ++ b ++ c ∈ W → b ∈ W

/-- Only orientations for which every transitive subgroup is
arc-transitive. At odd orders no such subgroup can be solvable.
Even in this residual case we ask only for sharp evaluation. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, E v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∀ x y, E x y → ¬ E y x) →
    (Odd n → ∀ p k : ℕ, p.Prime → n ≠ p^k) →
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
      (∀ x y, ∃ g : G, g.val x=y) →
      (∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v) ∧
      (Odd n → ¬ Group.IsSolvable G) ∧
      (∀ H : Subgroup G, Odd (Nat.card H) → ¬ Nat.Coprime n H.index)) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem done136 : H1 := by
  intro n hn E loops conn out G aut tr cases
  have act : ∃ K : Subgroup (Equiv.Perm (Fin n)), K ≤ G ∧
      (∀ x y, ∃ g : K, g.val x=y) ∧
      ∃ x, ∀ g : K, g.val x = x → ∀ y, E x y → g.val y = y := by
    rcases cases with fix | rest
    · exact ⟨G,le_rfl,tr,fix⟩
    obtain ⟨H,h,co⟩ := rest.elim (fun a => oddSub136 G a.1 a.2) id
    obtain ⟨K,sub,card,kt⟩ := orbit136 G tr H co
    have ka (g : K) := aut ⟨g.val,sub g.property⟩
    exact ⟨K,sub,kt,⟨0,hn⟩,oddFix136 E out K ka (card.symm ▸ h) _⟩
  obtain ⟨K,sub,kt,x,fix⟩ := act
  have ka (g : K) := aut ⟨g.val,sub g.property⟩
  obtain ⟨F,good,lab,com⟩ := label136 hn E out K ka kt x fix
  exact ⟨F,good,lab,tree136 hn E loops conn F good lab K kt com⟩

theorem final136 (easy : H1) (rest : H2) : OMA.R_arxiv_2509_13432_R1.H2 := by
  intro n hn E loops conn vt out exc asymm
  by_contra fail
  have no (G : Subgroup (Equiv.Perm (Fin n)))
      (aut : ∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y))
      (tr : ∀ x y, ∃ g : G, g.val x=y) :
      ¬ ((∃ x, ∀ g : G, g.val x = x → ∀ y, E x y → g.val y = y) ∨
        (Odd n ∧ (Group.IsSolvable G ∨ ∃ p k : ℕ, p.Prime ∧ n = p^k)) ∨
        (∃ H : Subgroup G, Odd (Nat.card H) ∧ Nat.Coprime n H.index)) := by
    intro case
    obtain ⟨F,good,lab,W,nil,one,sharp,_,_⟩ := easy n hn E loops conn out G aut tr case
    exact fail ⟨F,good,lab,W,nil,one,sharp⟩
  have arc (G : Subgroup (Equiv.Perm (Fin n)))
      (aut : ∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y))
      (tr : ∀ x y, ∃ g : G, g.val x=y) :
      ∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v := by
    apply arc136 E out G aut tr
    have f := (not_or.mp (no G aut tr)).1
    push Not at f
    exact f
  obtain ⟨G,aut,tr⟩ := full136 E vt
  apply fail
  apply rest n hn E loops conn vt out exc
  · obtain ⟨u,v,uv,vu⟩ := asymm
    intro x y xy yx
    obtain ⟨g,rfl,rfl⟩ := arc G aut tr x y u v xy uv
    exact vu ((aut g y x).mp yx)
  · intro odd p k hp e
    exact no G aut tr (.inr (.inl ⟨odd,.inr ⟨p,k,hp,e⟩⟩))
  · intro K ka kt
    exact ⟨arc K ka kt, fun odd solv => no K ka kt (.inr (.inl ⟨odd,.inl solv⟩)),
      fun H h co => no K ka kt (.inr (.inr ⟨H,h,co⟩))⟩

theorem reverse136 (h : OMA.R_arxiv_2509_13432_R1.H2) : H2 := by
  intro n hn E loops conn vt out exc oriented _ _
  apply h n hn E loops conn vt out exc
  by_contra! no
  have size := out ⟨0,hn⟩
  have emp : {u | E ⟨0,hn⟩ u} = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun u e => oriented _ _ e (no _ _ e)
  rw [emp,Set.ncard_empty] at size
  contradiction

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1.H2 := by
  exact final136

end OMA.R_arxiv_2509_13432_R1_H2_R2
