import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387420

/-!
# Reconstructing two adjacent strips from their exterior neighbours

In the band V of depths 1 and 2, the coordinate a = x-4s ranges
from 1 to s. Put R = a-depth-1 modulo 4. H1 and H2 inspect only
cells outside V. For each site in V they give a lower bound B on
the first exterior contact and a count test at B. Residue 2 needs
no count test as its lower bound is the terminal time.

Inside V, a knight edge preserves depth and changes a by one.
Each residue 1 site sees a residue 0 site on its left, and at depth
2 each residue 3 site sees one on its right. Those internal contacts
arrive just as the exterior first touches the site. The exceptional
residue 3 at depth 1 gets two exterior contacts directly.

It follows that all the internal birth times up to 3s are determined:
the only births are on residue 0, exactly one step after contact.
This recovers the requested implication for the terminal board.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs')
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1 (birth_iff)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1 (persists)

/-- No exterior neighbour has appeared by the preceding step. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℤ := 2^m
    let D := fun p : ℤ × ℤ => 2*(p.1-4*s) - |p.2-2*s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4*s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1-4*s-D p-1)%4
    let B := fun p : ℤ × ℤ => if R p = 2 then 3*s else
      2*s+(p.1-4*s)+1-D p+(if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p-1).toNat → V q

/-- At the contact time, one exterior neighbour on residue 0,
at least two on residue 3 of depth 1, and at least one elsewhere.
No condition on residue 2. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s : ℤ := 2^m
    let D := fun p : ℤ × ℤ => 2*(p.1-4*s) - |p.2-2*s|
    let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4*s ∧ 1 ≤ D p ∧ D p ≤ 2
    let R := fun p : ℤ × ℤ => (p.1-4*s-D p-1)%4
    let B := fun p : ℤ × ℤ => if R p = 2 then 3*s else
      2*s+(p.1-4*s)+1-D p+(if R p = 3 ∧ D p = 2 then 2 else 0)
    ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q)

/-- Reconstruction from first contacts for any set of sites with
the same internal adjacency and timing conditions. -/
lemma reconstruct (V : ℤ × ℤ → Prop) (D R B : ℤ × ℤ → ℤ) (T : ℤ)
    (init : ¬ V (0,0))
    (endtime : ∀ p, V p → R p = 2 → B p = T)
    (inside : ∀ p, V p → ∀ q ∈ nbrs p, V q → R q = 0 →
      R p ≠ 0 ∧ B p ≤ B q + 1)
    (pair : ∀ p, V p → R p ≠ 0 → R p ≠ 2 →
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p)
    (early : ∀ p, V p → ∀ q ∈ nbrs p, q ∈ gen (B p-1).toNat → V q)
    (contact : ∀ p, V p → R p ≠ 2 →
      let ext := fun q => q ∈ nbrs p ∧ q ∈ gen (B p).toNat ∧ ¬ V q
      ∃ q, ext q ∧ (R p = 0 → ∀ z, ext z → z = q) ∧
        (R p = 3 ∧ D p = 1 → ∃ z, ext z ∧ z ≠ q))
    (pos : ∀ p, V p → 0 ≤ B p)
    (t : ℕ) (ht : (t:ℤ) ≤ T) :
    ∀ p, V p → (p ∈ gen t ↔ R p = 0 ∧ B p < t) := by
  induction t with
  | zero =>
    intro p vp
    have ne : p ≠ (0,0) := fun e => init (e ▸ vp)
    have := pos p vp
    simp [gen,ne,not_lt.mpr this]
  | succ t ih =>
    have prev := ih (by omega)
    intro p vp
    rw [birth_iff,prev p vp]
    have pb := pos p vp
    have active (card : ((nbrs p).filter fun q => q ∈ gen t).card = 1) :
        B p ≤ t := by
      obtain ⟨q,eq⟩ := card_eq_one.mp card
      obtain ⟨adj,live⟩ := mem_filter.mp (eq.symm ▸ mem_singleton_self q :
        q ∈ (nbrs p).filter fun z => z ∈ gen t)
      by_contra! lt
      have v := early p vp q adj (persists (by omega : t ≤ (B p-1).toNat) live)
      have both := (prev q v).mp live
      have := (inside p vp q adj v both.1).2
      omega
    constructor
    · rintro (⟨a,b⟩|card)
      · exact ⟨a,by omega⟩
      have le := active card
      refine ⟨?_,by omega⟩
      by_contra ne
      have ne' : R p ≠ 2 := by
        intro h
        have := endtime p vp h
        omega
      obtain ⟨q,⟨adj,live,out⟩,_,twice⟩ := contact p vp ne'
      have past : (B p).toNat ≤ t := by omega
      have only (z : ℤ × ℤ) (edge : z ∈ nbrs p) (on' : z ∈ gen t) : z = q := by
        obtain ⟨u,eq⟩ := card_eq_one.mp card
        have a := mem_filter.mpr (And.intro edge on')
        have b := mem_filter.mpr (And.intro adj (persists past live))
        rw [eq,mem_singleton] at a b
        exact a.trans b.symm
      rcases pair p vp ne ne' with double|⟨z,edge,vz,r,lt⟩
      · obtain ⟨z,⟨edge,on',_⟩,diff⟩ := twice double
        exact diff (only z edge (persists past on'))
      · exact out ((only z edge ((prev z vz).mpr ⟨r,by omega⟩)) ▸ vz)
    · rintro ⟨hit,lt⟩
      by_cases earlier : B p < t
      · exact Or.inl ⟨hit,earlier⟩
      have at' : (B p).toNat = t := by omega
      obtain ⟨q,⟨adj,live,_⟩,uniq,_⟩ := contact p vp (by omega)
      rw [at'] at live
      refine Or.inr (card_eq_one.mpr ⟨q,?_⟩)
      ext z
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨edge,lit⟩
        apply uniq hit
        refine ⟨edge,by rwa [at'],?_⟩
        intro vz
        exact (inside p vp z edge vz ((prev z vz).mp lit).1).1 hit
      · rintro rfl
        exact ⟨adj,live⟩

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro early contact m hm
  let s : ℤ := 2^m
  let D := fun p : ℤ × ℤ => 2*(p.1-4*s) - |p.2-2*s|
  let V := fun p : ℤ × ℤ => 0 < p.2 ∧ p.2 < 4*s ∧ 1 ≤ D p ∧ D p ≤ 2
  let R := fun p : ℤ × ℤ => (p.1-4*s-D p-1)%4
  let B := fun p : ℤ × ℤ => if R p = 2 then 3*s else
    2*s+(p.1-4*s)+1-D p+(if R p = 3 ∧ D p = 2 then 2 else 0)
  have hs : 16 ≤ s := by
    change (2:ℤ)^4 ≤ 2^m
    exact pow_le_pow_right₀ (by norm_num) hm
  have div : s % 4 = 0 := by
    have d : (2:ℤ)^2 ∣ 2^m := pow_dvd_pow _ (by omega)
    exact Int.emod_eq_zero_of_dvd d
  have init : ¬ V (0,0) := by simp [V]
  have endtime (p) (_ : V p) (e : R p = 2) : B p = 3*s := by simp only [B,if_pos e]
  have pos (p) (vp : V p) : 0 ≤ B p := by
    have v := vp.2.2
    have a : 1 ≤ p.1-4*s := by
      have : 1 ≤ 2*(p.1-4*s) - |p.2-2*s| := v.1
      have := abs_nonneg (p.2-2*s)
      omega
    unfold B
    split_ifs <;> omega
  have inside (p) (vp : V p) (q) (adj : q ∈ nbrs p) (vq : V q) (zero : R q = 0) :
      R p ≠ 0 ∧ B p ≤ B q + 1 := by
    have geom : D q = D p ∧ (q.1 = p.1+1 ∨ q.1 = p.1-1) := by
      rw [mem_nbrs'] at adj
      simp only [V,D,abs_eq_max_neg] at vp vq ⊢
      rcases adj with h|h|h|h|h|h|h|h <;> omega
    have rp : R p = 1 ∨ R p = 3 := by
      unfold R at zero ⊢
      omega
    have bq : B q = 2*s+(q.1-4*s)+1-D q := by simp [B,zero]
    have step : R p = 3 → p.1+1 = q.1 := by unfold R at zero ⊢; omega
    rw [bq]
    unfold B
    split_ifs <;> omega
  have pair (p) (vp : V p) (ne : R p ≠ 0) (ne' : R p ≠ 2) :
      (R p = 3 ∧ D p = 1) ∨ ∃ z ∈ nbrs p, V z ∧ R z = 0 ∧ B z < B p := by
    have vp' := vp
    unfold V at vp'
    have r : R p = 1 ∨ R p = 3 := by unfold R at ne ne' ⊢; omega
    have a : 1 ≤ p.1-4*s ∧ p.1-4*s ≤ s := by
      have d : D p = 2*(p.1-4*s)-|p.2-2*s| := rfl
      rw [abs_eq_max_neg] at d
      omega
    rcases r with one|three
    · right
      let z := (p.1-1,if p.2 ≤ 2*s then p.2+2 else p.2-2)
      have step : z ∈ nbrs p := by
        rw [mem_nbrs']
        simp only [z]
        split <;> omega
      have away : 3 ≤ p.1-4*s := by unfold R at one; omega
      have geom : 0 < z.2 ∧ z.2 < 4*s ∧ D z = D p := by
        simp only [V,D,z,abs_eq_max_neg] at vp ⊢
        split <;> omega
      have zero : R z = 0 := by
        have zx : z.1 = p.1-1 := rfl
        unfold R at one ⊢
        omega
      have live : V z := ⟨geom.1,geom.2.1,by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z,step,live,zero,?_⟩
      simp [B,one,zero,geom.2.2]
      change p.1-1 < p.1
      omega
    · rcases eq_or_ne (D p) 1 with d|d
      · exact Or.inl ⟨three,d⟩
      right
      have depth : D p = 2 := by omega
      have bound : p.1-4*s ≤ s-2 := by unfold R at three; omega
      let z := (p.1+1,if p.2 ≤ 2*s then p.2-2 else p.2+2)
      have step : z ∈ nbrs p := by
        rw [mem_nbrs']
        simp only [z]
        split <;> omega
      have geom : 0 < z.2 ∧ z.2 < 4*s ∧ D z = D p := by
        simp only [V,D,z,abs_eq_max_neg] at vp depth ⊢
        split <;> omega
      have zero : R z = 0 := by
        have zx : z.1 = p.1+1 := rfl
        unfold R at three ⊢
        omega
      have live : V z := ⟨geom.1,geom.2.1,by rw [geom.2.2]; exact vp'.2.2⟩
      refine ⟨z,step,live,zero,?_⟩
      have zx : z.1 = p.1+1 := rfl
      simp [B,three,zero,geom.2.2,depth,zx]
      omega
  intro scale x y hy hy' hit a d lo hi
  have count : ((3*(2:ℕ)^m:ℕ):ℤ) = 3*s := by simp [s]
  have v : V (x,y) := ⟨hy,by simpa [s,scale] using hy',by simpa [d,a,s,D,scale] using lo,
     by simpa [d,a,s,D,scale] using hi⟩
  have e := reconstruct V D R B (3*s) init endtime inside pair (early m hm)
    (contact m hm) pos _ count.le (x,y) v
  have r := (e.mp hit).1
  have rd : R (x,y) = (a-d-1)%4 := by simp [R,D,d,a,s,scale]
  omega

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
