import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Three families and the exceptional fourth exterior seven

Any five seven-node lines must include at least two carriers. In each
of the three missed sets, k lines outside the family contribute at least
6k - 20 ordered pairs. Four exterior lines among the five would give
24 ordered pairs across disjoint sets, exceeding the available twenty.
Hence four exterior sevens force all fifteen carriers to have six nodes.

The local pairs estimate is adapted from the four-family reduction
g-gasca-maeztu-7.R1.H3.R1.H3.R1.H3.R1.H4.R1 (Apache-2.0).
The original degree-seven statement is by @thatoneguy006.
-/

open Finset
open scoped Classical
namespace ThreePairBudget
variable {α : Type} [DecidableEq α]



theorem occ (R : Finset (Finset α)) (M : Finset α) :
    ∑ x ∈ M, (R.filter fun l => x ∈ l).card = ∑ a ∈ R, (a ∩ M).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter]
  simp [filter_mem_eq_inter,inter_comm]



theorem counts {R : Finset (Finset α)} {M : Finset α} {x : α} (hx : x ∈ M)
    (meet : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (k : ℕ) (hits : ∀ a ∈ R, (a ∩ M).card = k+1) :
    ((R.filter fun a => x ∈ a).biUnion fun a => (a ∩ M).erase x).card = (R.filter fun l => x ∈ l).card * k := by
  rw [card_biUnion]
  · rw [sum_congr rfl (g := fun _ => k) ?_,sum_const,smul_eq_mul]
    intro a ha
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    rw [card_erase_of_mem (mem_inter.mpr ⟨xa,hx⟩),hits a ha]
    omega
  · intro a ha b hb ne
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (mem_erase.mp hy).1 (card_le_one.mp (meet a ha b hb ne)
      y (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy).2).1,
        (mem_inter.mp (mem_erase.mp hz).2).1⟩) x (mem_inter.mpr ⟨xa,xb⟩))

theorem pencil {R T : Finset (Finset α)} {M : Finset α} {x : α}
    (six : M.card = 6) (hx : x ∈ M)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, (a ∩ M).card = 2)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3) :
    (R.filter fun l => x ∈ l).card + 2 * (T.filter fun l => x ∈ l).card ≤ 5 := by
  let Y (S : Finset (Finset α)) :=
    (S.filter fun a => x ∈ a).biUnion fun a => (a ∩ M).erase x
  have sub (S) : Y S ⊆ M.erase x := by
    intro y hy
    obtain ⟨a,_,hy⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,(mem_inter.mp (mem_erase.mp hy).2).2⟩
  have dj : Disjoint (Y R) (Y T) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    exact (mem_erase.mp hy).1 (card_le_one.mp (both a ha b hb)
      y (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy).2).1,
        (mem_inter.mp (mem_erase.mp hz).2).1⟩) x (mem_inter.mpr ⟨xa,xb⟩))
  have sz := card_le_card (union_subset (sub R) (sub T))
  rw [card_union_of_disjoint dj,card_erase_of_mem hx,six] at sz
  have h1 : (Y R).card = (R.filter fun l => x ∈ l).card * 1 := counts hx mr 1 hr
  have h2 : (Y T).card = (T.filter fun l => x ∈ l).card * 2 := counts hx mt 2 ht
  omega

theorem local_bound {R T : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (many : 4 ≤ R.card)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, (a ∩ M).card = 2 → ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, 2 ≤ (a ∩ M).card)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3)
    (sides : 3 ≤ T.card) :
    6 * R.card ≤ (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1)) + 20 := by
  have lower : 2 * R.card ≤ ∑ x ∈ M, (R.filter fun l => x ∈ l).card := by
    rw [occ,mul_comm]
    simpa using (sum_le_sum hr : (∑ _a ∈ R, 2) ≤ _)
  by_cases four : R.card = 4
  · have pw : ∀ x ∈ M, 2 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 2 := by
      intro x _
      by_cases l : (R.filter fun l => x ∈ l).card ≤ 2
      · generalize (R.filter fun l => x ∈ l).card = n at *
        interval_cases n <;> omega
      have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 2 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
      omega
    have s := sum_le_sum pw
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    omega
  by_cases all : ∀ a ∈ R, (a ∩ M).card = 2
  · have st : (∑ x ∈ M, (T.filter fun l => x ∈ l).card) = T.card * 3 := by
      rw [occ,sum_congr rfl ht,sum_const,smul_eq_mul]
    have pw : ∀ x ∈ M, 4 * (R.filter fun l => x ∈ l).card + 2 * (T.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 8 := by
      intro x hx
      have e := pencil six hx mr mt (fun a ha => both a ha (all a ha)) all ht
      generalize (R.filter fun l => x ∈ l).card = n at *
      have lim : n ≤ 5 := by omega
      interval_cases n <;> omega
    have s := sum_le_sum pw
    rw [sum_add_distrib,← mul_sum,← mul_sum,st,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    omega
  · push Not at all
    obtain ⟨a,ha,ne⟩ := all
    have more : 2 * R.card < ∑ x ∈ M, (R.filter fun l => x ∈ l).card := by
      rw [occ,mul_comm]
      have h := hr a ha
      have step : (∑ _l ∈ R, 2) < (∑ l ∈ R, (l ∩ M).card) :=
        sum_lt_sum hr ⟨a,ha,by omega⟩
      simpa using step
    have pw : ∀ x ∈ M, 2 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 2 := by
      intro x _
      by_cases l : (R.filter fun l => x ∈ l).card ≤ 2
      · generalize (R.filter fun l => x ∈ l).card = n at *
        interval_cases n <;> omega
      have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 2 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
      omega
    have s := sum_le_sum pw
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    by_cases wide : 6 ≤ R.card
    · have second : ∀ x ∈ M, 4 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 6 := by
        intro x _
        by_cases l : (R.filter fun l => x ∈ l).card ≤ 4
        · generalize (R.filter fun l => x ∈ l).card = n at *
          interval_cases n <;> omega
        have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 4 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
        omega
      have h := sum_le_sum second
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at h
      omega
    · omega

theorem ordered {L : Finset (Finset α)} {X : Finset α}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (∑ x ∈ X, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card)
      ≤ L.card * (L.card - 1) := by
  let W (a : Finset α) := ∑ b ∈ L.erase a, (b ∩ a).card
  have count (a) (ha : a ∈ L) :
      (∑ x ∈ a, ((L.filter fun l => x ∈ l).card - 1)) = W a := by
    unfold W
    rw [← occ]
    apply sum_congr rfl
    intro x hx
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ha,hx⟩)]
  have eq : (∑ x ∈ X, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) = ∑ a ∈ L, W a := by
    conv_lhs =>
      arg 2
      ext x
      lhs
      rw [card_filter]
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha),count a ha]
  have bound (a) (ha : a ∈ L) :
      W a + ((L.erase a).filter (Disjoint a)).card ≤ L.card - 1 := by
    unfold W
    rw [card_filter,← sum_add_distrib]
    have p (b) (hb : b ∈ L.erase a) :
        (b ∩ a).card + (if Disjoint a b then 1 else 0) ≤ 1 := by
      have q := mr b (mem_erase.mp hb).2 a ha (mem_erase.mp hb).1
      split_ifs with d
      · rw [disjoint_iff_inter_eq_empty.mp d.symm]
        simp
      · omega
    have add := sum_le_sum p
    simpa [card_erase_of_mem ha] using add
  rw [eq,← sum_add_distrib]
  have p := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at p
  exact p

theorem five_bound {X : Finset α} {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (g : G.card = 3) (M : Finset (Finset α) → Finset α)
    (ms : ∀ R ∈ G, M R ⊆ X)
    (dis : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (M R) (M Q))
    (five : L.card = 5)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (pay : ∀ R ∈ G, 4 ≤ (L \ R).card →
      6 * (L \ R).card ≤ (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20) :
    2 ≤ (L ∩ G.biUnion id).card := by
  have dj : (G : Set (Finset (Finset α))).PairwiseDisjoint (fun R => L ∩ R) := by
    intro R hR Q hQ ne
    exact (sep R hR Q hQ ne).mono inter_subset_right inter_subset_right
  have cover : G.biUnion (fun R => L ∩ R) = L ∩ G.biUnion id := by
    ext a
    simp only [mem_biUnion,mem_inter,id_eq]
    exact ⟨fun ⟨R,hr,al,ar⟩ => ⟨al,R,hr,ar⟩,fun ⟨al,R,hr,ar⟩ => ⟨R,hr,al,ar⟩⟩
  have num : (L ∩ G.biUnion id).card = ∑ R ∈ G, (L ∩ R).card := by
    simpa only [cover] using (card_biUnion dj)
  have pw (R) (hr : R ∈ G) : 6 * L.card ≤
      (∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + 20 + 6 * (L ∩ R).card := by
    have k := card_sdiff_add_card_inter L R
    have costle : (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) ≤ ∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1) := by
      refine sum_le_sum fun x _ => ?_
      have less : ((L \ R).filter fun l => x ∈ l).card ≤ (L.filter fun l => x ∈ l).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      exact Nat.mul_le_mul less (Nat.sub_le_sub_right less _)
    by_cases many : 4 ≤ (L \ R).card
    · have p := pay R hr many
      omega
    · omega
  have t := sum_le_sum pw
  rw [sum_const,smul_eq_mul,g,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← mul_sum,← num] at t
  have msub : G.biUnion M ⊆ X := biUnion_subset.mpr ms
  have low := sum_le_sum_of_subset (f := fun x => (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) msub
  rw [sum_biUnion (show (G : Set _).PairwiseDisjoint M from dis)] at low
  have upper := ordered sub mr
  rw [five] at t upper
  omega

end ThreePairBudget
namespace ThreePairBudget
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem pay {X : Finset (ℝ × ℝ)} {R L : Finset (Finset (ℝ × ℝ))}
    (meet : ∀ Y l t, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) Y l →
      (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) Y t → l ≠ t → (l ∩ t).card ≤ 1)
    (n : X.card = 36)
    (lines : ∀ a ∈ L, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X a ∧ a.card = 7)
    (rl : ∀ l ∈ R, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X l)
    (width : R.card = 5) (full : (R.biUnion id).card = 30)
    (sides : 3 ≤ (((X \ R.biUnion id).powerset).filter fun l =>
      (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) (X \ R.biUnion id) l ∧ l.card = 3).card)
    (many : 4 ≤ (L \ R).card) :
    6 * (L \ R).card ≤ (∑ x ∈ X \ R.biUnion id, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20 := by
  let line := (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
  have subset (Y a) (ha : line Y a) : a ⊆ Y := by
    obtain ⟨_,_,rfl⟩ := ha
    exact filter_subset _ _
  let M := X \ R.biUnion id
  let T := M.powerset.filter fun l => (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M l ∧ l.card = 3
  have sub : R.biUnion id ⊆ X := biUnion_subset.mpr fun l hl => subset _ _ (rl l hl)
  have size : M.card = 6 := by
    unfold M
    rw [card_sdiff_of_subset sub,n,full]
  have ts (b) (hb : b ∈ T) : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M b ∧ b.card = 3 := (mem_filter.mp hb).2
  have small (a) (ha : a ∈ L \ R) : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X a ∧ a.card = 7 :=
    lines a (mem_sdiff.mp ha).1
  have hit (a) (ha : a ∈ L \ R) : 2 ≤ (a ∩ M).card := by
    have eq : a ∩ M = a \ R.biUnion id := by
      ext p
      simp only [M,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,subset _ _ (small a ha).1 h.1,h.2⟩⟩
    have count : (a ∩ R.biUnion id).card ≤ 5 := by
      have cover : a ∩ R.biUnion id ⊆ R.biUnion (fun l => a ∩ l) := by
        intro p hp
        obtain ⟨pa,pu⟩ := mem_inter.mp hp
        obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pu
        exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pa,pl⟩⟩
      calc
        _ ≤ (R.biUnion (fun l => a ∩ l)).card := card_le_card cover
        _ ≤ ∑ l ∈ R, (a ∩ l).card := card_biUnion_le
        _ ≤ ∑ _l ∈ R, 1 := sum_le_sum fun l hl =>
          meet X a _ (small a ha).1 (rl l hl) (fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hl))
        _ = 5 := by simp [width]
    have e := card_sdiff_add_card_inter a (R.biUnion id)
    rw [(small a ha).2] at e
    rw [eq]
    omega
  refine local_bound size many (fun a ha b hb ne =>
    meet X a _ (small a ha).1 (small b hb).1 ne)
    (fun a ha b hb ne => meet M a b (ts a ha).1 (ts b hb).1 ne) ?_ hit ?_ sides
  · intro a ha two b hb
    have am : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M (a ∩ M) := by
      obtain ⟨u,hu,rfl⟩ := (small a ha).1
      refine ⟨u,hu,?_⟩
      ext x
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sdiff_subset h.1,h.2⟩,h.1⟩⟩
    have neq : a ∩ M ≠ b := by
      intro eq
      rw [eq,(ts b hb).2] at two
      contradiction
    have m := meet M _ _ am (ts b hb).1 neq
    rwa [inter_assoc,inter_eq_right.mpr (subset _ _ (ts b hb).1)] at m
  · intro a ha
    rw [inter_eq_left.mpr (subset _ _ (ts a ha).1),(ts a ha).2]

end ThreePairBudget
open Finset
open scoped Classical
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
open OMA.S_g_gasca_maeztu_7

def H1 : Prop :=
  ∀ X:Finset (ℝ×ℝ), IsGC 7 X→
  let ln := fun l:Finset (ℝ×ℝ)=>∃ u:ℝ×ℝ×ℝ,
  (u.1≠0 ∨ u.2.1≠0)∧l=X.filter fun p=>u.1*p.1 + u.2.1*p.2 + u.2.2=0
  (∀ l, ln l→ l.card≤7)→
  (∀ a b c, ln a→ ln b→ ln c→ a.card=7→ b.card=7→ c.card=7→
  Disjoint a b→ Disjoint a c→ ¬ Disjoint b c)→
  (∀ D:Finset (Finset (ℝ×ℝ)), (∀ l∈D, ln l)→ D.card≤4→ (D.biUnion id).card≤25)→
  let M := fun R:Finset (Finset (ℝ×ℝ))=>X \ R.biUnion id
  ∀ G:Finset (Finset (Finset (ℝ×ℝ))), G.card=3→
  (∀ R, R∈G ↔ (∀ l∈R, ln l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R∈G, ∀ Q∈G, R≠Q→ Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R∈G, IsGC 2 (M R)∧∀ l, ln l→ (l∩M R).card≤3)→
  let Z := X \ G.biUnion M
  Z.card=18→
  (∀ l, ln l→ (l∩Z).card + (G.filter fun R=>l ∉ R).card * (l.card - 5)≤l.card)→
  (∀ R∈G, ∀ Q∈G, R≠Q→
  (∑ x∈Q.biUnion id, ((R.filter fun l=>x∈l).card - 1)) +
  (∑ x∈R.biUnion id, ((Q.filter fun l=>x∈l).card - 1)) +
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑ R∈G, ∑ l∈R, l.card)≤93→
  (∀ R∈G, (∑ l∈R, l.card)≤32)→
  let cover := fun x (S:Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l∈S, ln l)∧S.biUnion id=X.erase x
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, ∀ l∈S∩R,
  6≤l.card∧(l∩Z).card + l.card=10∧∀ Q∈G, Q≠R→ (l∩Q.biUnion id).card=5)→
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, (S∩R).card≤1)→
  let T := X.powerset.filter ln
  let n := fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623 ∧
  (∀ B, G.biUnion id ⊆ B→ B ⊆ T.filter (fun l=>5≤l.card)→
  let v := fun x=>(B.filter fun l=>x∈l).card
  (∑ x∈X, (3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀ i r:ℕ, i≤1→ r≤1→ 126+126*i≤18*r+∑ l∈T, if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
  ((T.filter fun l=>l.card=7) \ G.biUnion id).card≤3→ False

def H2 : Prop :=
  ∀ X:Finset (ℝ×ℝ), IsGC 7 X→
  let ln := fun l:Finset (ℝ×ℝ)=>∃ u:ℝ×ℝ×ℝ,
  (u.1≠0 ∨ u.2.1≠0)∧l=X.filter fun p=>u.1*p.1 + u.2.1*p.2 + u.2.2=0
  (∀ l, ln l→ l.card≤7)→
  (∀ a b c, ln a→ ln b→ ln c→ a.card=7→ b.card=7→ c.card=7→
  Disjoint a b→ Disjoint a c→ ¬ Disjoint b c)→
  (∀ D:Finset (Finset (ℝ×ℝ)), (∀ l∈D, ln l)→ D.card≤4→ (D.biUnion id).card≤25)→
  let M := fun R:Finset (Finset (ℝ×ℝ))=>X \ R.biUnion id
  ∀ G:Finset (Finset (Finset (ℝ×ℝ))), G.card=3→
  (∀ R, R∈G ↔ (∀ l∈R, ln l)∧R.card=5∧(R.biUnion id).card=30)→
  (∀ R∈G, ∀ Q∈G, R≠Q→ Disjoint R Q∧Disjoint (M R) (M Q))→
  (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card)→
  (∀ R∈G, IsGC 2 (M R)∧∀ l, ln l→ (l∩M R).card≤3)→
  let Z := X \ G.biUnion M
  Z.card=18→
  (∀ l, ln l→ (l∩Z).card + (G.filter fun R=>l ∉ R).card * (l.card - 5)≤l.card)→
  (∀ R∈G, ∀ Q∈G, R≠Q→
  (∑ x∈Q.biUnion id, ((R.filter fun l=>x∈l).card - 1)) +
  (∑ x∈R.biUnion id, ((Q.filter fun l=>x∈l).card - 1)) +
  ((R ×ˢ Q).filter fun p=>Disjoint p.1 p.2).card=1)→
  (∑ R∈G, ∑ l∈R, l.card)≤93→
  (∀ R∈G, (∑ l∈R, l.card)≤32)→
  let cover := fun x (S:Finset (Finset (ℝ×ℝ))) =>
  S.card=7∧(∀ l∈S, ln l)∧S.biUnion id=X.erase x
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, ∀ l∈S∩R,
  6≤l.card∧(l∩Z).card + l.card=10∧∀ Q∈G, Q≠R→ (l∩Q.biUnion id).card=5)→
  (∀ x∈Z, ∀ S, cover x S→ ∀ R∈G, (S∩R).card≤1)→
  let T := X.powerset.filter ln
  let n := fun k:ℕ=>(T.filter fun l=>l.card=k).card
  2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623 ∧
  (∀ B, G.biUnion id ⊆ B→ B ⊆ T.filter (fun l=>5≤l.card)→
  let v := fun x=>(B.filter fun l=>x∈l).card
  (∑ x∈X, (3*(v x*v x)+11*v x-50))+50+3*B.card≤3*(B.card*B.card))→
  (∀ i r:ℕ, i≤1→ r≤1→ 126+126*i≤18*r+∑ l∈T, if l∈G.biUnion id then
  (if l.card=6 then 1 else if l.card=7 then 5 else 0)*(l.card+i-4-r)
  else (if l.card=4 then 3 else if l.card=5 then 4 else if l.card=6 then 7 else if l.card=7 then 11 else 0)*(l.card+i-4))→
  n 7=4→ (∀ l∈G.biUnion id, l.card=6)→ False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 X gc ln cap flat low M G g fam sep priv small Z nz core cross total per cover elig single T n inc supply
  let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
  have meet : ∀ Y l t, line Y l → line Y t → l ≠ t → (l ∩ t).card ≤ 1 := by
    rintro Y l t ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
        hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
       OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
        hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  have subset (a) (ha : line X a) : a ⊆ X := by
    obtain ⟨_,_,rfl⟩ := ha
    exact filter_subset _ _
  let L := T.filter fun l => l.card = 7
  let C := G.biUnion id
  by_cases few : (L \ C).card ≤ 3
  · exact h1 X gc cap flat low G g fam sep priv small nz core cross total per elig single inc supply few
  obtain ⟨D,dd,four⟩ := exists_subset_card_eq (by omega : 4 ≤ (L \ C).card)
  have dl : D ⊆ L := dd.trans sdiff_subset
  have eq : L = D := by
    refine Subset.antisymm ?_ dl
    intro m hm
    by_contra out
    let B := insert m D
    have b : B ⊆ L := insert_subset hm dl
    have five : B.card = 5 := by rw [show B = insert m D from rfl,card_insert_of_notMem out,four]
    have lines (a) (ha : a ∈ B) : line X a ∧ a.card = 7 :=
      ⟨(mem_filter.mp (mem_filter.mp (b ha)).1).2,(mem_filter.mp (b ha)).2⟩
    have two : 2 ≤ (B ∩ G.biUnion id).card := by
      refine ThreePairBudget.five_bound (X := X) (fun a ha => subset _ (lines a ha).1)
        (fun a ha b hb ne => meet X a b (lines a ha).1 (lines b hb).1 ne)
        g M (fun _ _ => sdiff_subset) (fun R hr Q hq ne => (sep R hr Q hq ne).2)
        five (fun R hr Q hq ne => (sep R hr Q hq ne).1) ?_
      intro R hr many
      obtain ⟨rl,w,rc⟩ := (fam R).mp hr
      have non (l) (hl : l ∈ R) : l.Nonempty :=
        card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5)
          ((priv R hr l hl).trans (card_le_card sdiff_subset)))
      have res := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.residual gc R w rc rl non
      exact ThreePairBudget.pay meet gc.1 lines rl w rc res.2.2.1.1 many
    have one : B ∩ G.biUnion id ⊆ {m} := by
      intro a ha
      obtain ⟨ab,ac⟩ := mem_inter.mp ha
      rcases mem_insert.mp ab with am | ad
      · exact mem_singleton.mpr am
      · exact False.elim ((mem_sdiff.mp (dd ad)).2 ac)
    have le := card_le_card one
    rw [card_singleton] at le
    omega
  refine h2 X gc cap flat low G g fam sep priv small nz core cross total per elig single inc supply
    (show L.card = 4 by rw [eq,four]) ?_
  have bound (a) (ha : a ∈ C) : a.card ≤ 6 := by
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp ha
    have al := ((fam R).mp hr).1 a ar
    have high := cap a al
    by_contra! big
    have mem : a ∈ L := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset a al),al⟩,by omega⟩
    rw [eq] at mem
    exact (mem_sdiff.mp (dd mem)).2 ha
  intro l hl
  have top := bound l hl
  obtain ⟨R,hr,lr⟩ := mem_biUnion.mp hl
  change l ∈ R at lr
  obtain ⟨_,w,rc⟩ := (fam R).mp hr
  have u : (R.biUnion id).card ≤ ∑ a ∈ R, a.card := card_biUnion_le
  rw [← sum_erase_add _ _ lr] at u
  have v := sum_le_sum (s := R.erase l) (fun a ha =>
    bound a (mem_biUnion.mpr ⟨R,hr,mem_of_mem_erase ha⟩))
  rw [sum_const,smul_eq_mul,card_erase_of_mem lr,w] at v
  omega

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1


