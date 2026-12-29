import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
This proof reuses the incidence lemmas from my PR #401210.
Here the odd transitive action gives at most nine points by orbit-stabilizer.
That leaves only six points off a line, so *any* two of the four-point
branches already have two meetings. No three-set count is needed.
-/

open SimpleGraph Finset

namespace ShortCycles

variable {V : Type} {S : V → Finset V}

private def incidence (S : V → Finset V) : SimpleGraph (Bool × V) :=
  fromRel fun u v => u.1 = false ∧ v.1 = true ∧ v.2 ∈ S u.2

private lemma inc {a i : V} (h : a ∈ S i) :
    (incidence S).Adj (false,i) (true,a) := by
  simp [incidence, fromRel_adj, h]

private lemma ringCopy {n : ℕ} {W : Type} (G : SimpleGraph W)
    (f : Fin (n+2) → W) (hf : Function.Injective f)
    (edges : ∀ i, G.Adj (f i) (f (i+1))) : cycleGraph (n+2) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro a b h
  rcases cycleGraph_adj.mp h with h | h
  · rw [sub_eq_iff_eq_add'.mp h]
    exact (edges b).symm
  · rw [sub_eq_iff_eq_add'.mp h]
    exact edges a

private structure Sparse (S : V → Finset V) : Prop where
  sq : ∀ {i j a b}, i ≠ j → a ∈ S i → a ∈ S j → b ∈ S i → b ∈ S j → a = b
  oct : ∀ {i j m n a b c d}, i ≠ j → i ≠ m → i ≠ n → j ≠ m → j ≠ n → m ≠ n →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    a ∈ S i → a ∈ S j → b ∈ S j → b ∈ S m →
    c ∈ S m → c ∈ S n → d ∈ S n → d ∈ S i → False

set_option maxHeartbeats 1500000 in
private lemma sparse_of_no_cycle
    (h : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ incidence S) : Sparse S := by
  constructor
  · intro i j a b ij ai aj bi bj
    by_contra ab
    apply h
    refine ⟨2, le_rfl, ringCopy (n := 2) _
      ![(false,i), (true,a), (false,j), (true,b)] ?_ ?_⟩
    · intro x y e
      fin_cases x <;> fin_cases y <;> simp at e ⊢ <;> grind
    · intro x
      fin_cases x
      · exact inc ai
      · exact (inc aj).symm
      · exact inc bj
      · exact (inc bi).symm
  · intro i j m n a b c d ij im ino jm jn mn ab ac ad bc bd cd ai aj bj bm cm cn dn di
    apply h
    refine ⟨3, by decide, ringCopy (n := 6) _
      ![(false,i), (true,a), (false,j), (true,b), (false,m), (true,c), (false,n), (true,d)] ?_ ?_⟩
    · intro x y e
      fin_cases x <;> fin_cases y <;> simp at e ⊢ <;> grind
    · intro x
      fin_cases x
      · exact inc ai
      · exact (inc aj).symm
      · exact inc bj
      · exact (inc bm).symm
      · exact inc cm
      · exact (inc cn).symm
      · exact inc dn
      · exact (inc di).symm

private structure Leg (S : V → Finset V) (r a i x : V) : Prop where
  base : a ∈ S r
  diff : i ≠ r
  start : a ∈ S i
  stop : x ∈ S i
  out : x ∉ S r

variable {r a b c i j m n x y : V}

private lemma Leg.separate (l : Leg S r a i x) (k : Leg S r b j y)
    (hs : Sparse S) (ab : a ≠ b) : i ≠ j := by
  rintro rfl
  exact ab (hs.sq l.diff l.start l.base k.start k.base)

private lemma Leg.away (l : Leg S r a i x) (hb : b ∈ S r) : x ≠ b :=
  fun e => l.out (e.symm ▸ hb)

-- Two distinct meetings between the same pair of branches must
-- share a line on at least one side.
private lemma repeated (hs : Sparse S) (ab : a ≠ b) (xy : x ≠ y)
    (p : Leg S r a i x) (q : Leg S r b j x)
    (u : Leg S r a m y) (v : Leg S r b n y) : i = m ∨ j = n := by
  by_contra! h
  exact hs.oct (p.separate q hs ab) (p.separate v hs ab) h.1 h.2
    (q.separate u hs ab.symm) (v.separate u hs ab.symm)
    (p.away q.base) xy (p.away p.base) (u.away q.base).symm ab.symm (u.away p.base)
    p.stop q.stop q.start v.start v.stop u.stop u.start p.start

-- A line meeting two different branches cannot do so at distinct points.
private lemma fork (hs : Sparse S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : Leg S r a i x) (q : Leg S r b j x)
    (u : Leg S r a i y) (v : Leg S r c m y) : x = y := by
  by_contra xy
  exact hs.oct (p.separate q hs ab) p.diff (p.separate v hs ac) q.diff
    (q.separate v hs bc) v.diff.symm
    (p.away q.base) (p.away v.base) xy bc (u.away q.base).symm (u.away v.base).symm
    p.stop q.stop q.start q.base v.base v.start v.stop u.stop

variable [Fintype V] [DecidableEq V]

private def star (S : V → Finset V) (a : V) := univ.filter fun i => a ∈ S i

private def branch (S : V → Finset V) (r a : V) :=
  ((star S a).erase r).biUnion fun i => (S i).erase a

private lemma leg_of_mem (hs : Sparse S) (ha : a ∈ S r) (hx : x ∈ branch S r a) :
    ∃ i, Leg S r a i x := by
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  obtain ⟨ir, hi⟩ := mem_erase.mp hi
  obtain ⟨xa, xi⟩ := mem_erase.mp hxi
  have ai := (mem_filter.mp hi).2
  exact ⟨i, ha, ir, ai, xi, fun xr => xa (hs.sq ir xi xr ai ha)⟩

private lemma size (hs : Sparse S) (row : ∀ i, (S i).card = 3)
    (col : ∀ a, (star S a).card = 3) (ha : a ∈ S r) :
    (branch S r a).card = 4 ∧ branch S r a ⊆ univ \ S r := by
  have rmem : r ∈ star S a := mem_filter.mpr ⟨mem_univ _, ha⟩
  constructor
  · unfold branch
    rw [card_biUnion]
    · calc
        _ = ∑ _i ∈ (star S a).erase r, 2 := by
          refine sum_congr rfl fun i hi => ?_
          rw [card_erase_of_mem (mem_filter.mp (mem_erase.mp hi).2).2, row]
        _ = 4 := by simp [card_erase_of_mem rmem, col]
    · intro i hi j hj ij
      have ai := (mem_filter.mp (mem_erase.mp hi).2).2
      have aj := (mem_filter.mp (mem_erase.mp hj).2).2
      apply Finset.disjoint_left.mpr
      intro y yi yj
      exact (mem_erase.mp yi).1 (hs.sq ij (mem_erase.mp yi).2 (mem_erase.mp yj).2 ai aj)
  · intro x hx
    obtain ⟨i, p⟩ := leg_of_mem hs ha hx
    exact mem_sdiff.mpr ⟨mem_univ _, p.out⟩

-- If the repeated meetings use the same line on the a side,
-- both lines on the b side are occupied. There is no way for
-- the b and c branches to meet.
private lemma blocked (hs : Sparse S) (col : ∀ a, (star S a).card = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (xy : x ≠ y)
    (p : Leg S r a i x) (q : Leg S r b j x)
    (u : Leg S r a i y) (v : Leg S r b n y)
    (hc : c ∈ S r) (meet : (branch S r b ∩ branch S r c).Nonempty) : False := by
  obtain ⟨z, hz⟩ := meet
  obtain ⟨m, d⟩ := leg_of_mem hs q.base (mem_inter.mp hz).1
  obtain ⟨o, e⟩ := leg_of_mem hs hc (mem_inter.mp hz).2
  have jn : j ≠ n := by
    rintro rfl
    exact xy (hs.sq (p.separate q hs ab) p.stop q.stop u.stop v.stop)
  have eq : (star S b).erase r = {j,n} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_erase.mpr ⟨q.diff, mem_filter.mpr ⟨mem_univ _,q.start⟩⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨v.diff, mem_filter.mpr ⟨mem_univ _,v.start⟩⟩))
    · have rb : r ∈ star S b := mem_filter.mpr ⟨mem_univ _, q.base⟩
      rw [card_erase_of_mem rb, col, card_pair jn]
  have hm : m ∈ (star S b).erase r :=
    mem_erase.mpr ⟨d.diff, mem_filter.mpr ⟨mem_univ _,d.start⟩⟩
  rw [eq, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl
  · have ex := fork hs ab.symm bc ac q p d e
    subst z
    exact xy (fork hs ab ac bc u v p e).symm
  · have ey := fork hs ab.symm bc ac v u d e
    subst z
    exact xy (fork hs ab ac bc p q u e)

omit [Fintype V] in
private lemma meet {T A B : Finset V} (hT : T.card ≤ 6)
    (sA : A.card = 4 ∧ A ⊆ T) (sB : B.card = 4 ∧ B ⊆ T) :
    (A ∩ B).Nonempty := by
  have h := card_le_card (union_subset sA.2 sB.2)
  have := card_union_add_card_inter A B
  exact card_pos.mp (by omega)

private lemma few (hs : Sparse S) (col : ∀ a, (star S a).card = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ∈ S r) (hb : b ∈ S r) (hc : c ∈ S r)
    (mac : (branch S r a ∩ branch S r c).Nonempty)
    (mbc : (branch S r b ∩ branch S r c).Nonempty) :
    (branch S r a ∩ branch S r b).card ≤ 1 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp h
  obtain ⟨i, p⟩ := leg_of_mem hs ha (mem_inter.mp hx).1
  obtain ⟨j, q⟩ := leg_of_mem hs hb (mem_inter.mp hx).2
  obtain ⟨m, u⟩ := leg_of_mem hs ha (mem_inter.mp hy).1
  obtain ⟨n, v⟩ := leg_of_mem hs hb (mem_inter.mp hy).2
  rcases repeated hs ab xy p q u v with rfl | rfl
  · exact blocked hs col ab ac bc xy p q u v hc mbc
  · exact blocked hs col ab.symm bc ac xy q p v u hc mac

private lemma too_small [Nonempty V] (hs : Sparse S)
    (row : ∀ i, (S i).card = 3) (col : ∀ a, (star S a).card = 3)
    (small : Fintype.card V ≤ 9) : False := by
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (row r)
  have ha : a ∈ S r := by simp [e]
  have hb : b ∈ S r := by simp [e]
  have hc : c ∈ S r := by simp [e]
  have room : (univ \ S r).card ≤ 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, row]
    omega
  have sa := size hs row col ha
  have sb := size hs row col hb
  have sc := size hs row col hc
  have iab := few hs col ab ac bc ha hb hc (meet room sa sc) (meet room sb sc)
  have upper := card_le_card (union_subset sa.2 sb.2)
  have := card_union_add_card_inter (branch S r a) (branch S r b)
  omega

private lemma short [Nonempty V] (p q : Equiv.Perm V) (small : Fintype.card V ≤ 9)
    (distinct : ∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × V =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
  let S : V → Finset V := fun i => {i, p i, q i}
  have row (i) : (S i).card = 3 :=
    card_eq_three.mpr ⟨i, p i, q i, (distinct i).1.symm, (distinct i).2.1.symm,
      (distinct i).2.2, rfl⟩
  have col (a) : (star S a).card = 3 := by
    refine card_eq_three.mpr ⟨a, p.symm a, q.symm a, ?_, ?_, ?_, ?_⟩
    · exact fun e => (distinct a).1 (p.eq_symm_apply.mp e)
    · exact fun e => (distinct a).2.1 (q.eq_symm_apply.mp e)
    · intro e
      exact (distinct (p.symm a)).2.2 ((p.apply_symm_apply a).trans (q.eq_symm_apply.mp e).symm)
    · ext i
      simp [star, S, Equiv.eq_symm_apply, eq_comm]
  have graph : incidence S = SimpleGraph.fromRel (fun u v : Bool × V =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
    ext u v
    simp [incidence, fromRel_adj, S]
  rw [← graph]
  by_contra h
  exact too_small (sparse_of_no_cycle h) row col small

end ShortCycles

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro O _ _ p q small _ distinct _ trans odd _ _ _
  let Γ := Subgroup.closure ({p, q} : Set (Equiv.Perm O))
  letI : MulAction.IsPretransitive Γ O := trans
  let x := Classical.choice (inferInstance : Nonempty O)
  have dv : Nat.card (MulAction.orbit Γ x) ∣ Nat.card Γ := by
    letI := Fintype.ofFinite Γ
    letI := Fintype.ofFinite (MulAction.orbit Γ x)
    letI := Fintype.ofFinite (MulAction.stabilizer Γ x)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨_, (MulAction.card_orbit_mul_card_stabilizer_eq_card_group Γ x).symm⟩
  rw [MulAction.orbit_eq_univ, Nat.card_congr (Equiv.Set.univ O),
    Nat.card_eq_fintype_card (α := O)] at dv
  obtain ⟨m, hm⟩ := Odd.of_dvd_nat odd dv
  exact ShortCycles.short p q (by omega) distinct
