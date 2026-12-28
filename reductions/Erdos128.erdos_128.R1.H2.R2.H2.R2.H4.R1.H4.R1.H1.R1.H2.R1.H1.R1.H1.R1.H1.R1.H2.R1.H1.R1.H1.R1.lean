import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Pass to the ordered edge counts of the two root neighborhoods and the seven
cycle classes. Retain the exact integer-half cut test for all weights on
these nine classes. Split at the larger root degree equal to 7n/25.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

private lemma sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (g : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (g · = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (i : K) :
    (∑ j : K, ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (g · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hpart := (sum_fibers_gen g (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
  simp only [Finset.card_filter]

private lemma part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (g : V → K) (w : K → ℚ) :
    ∑ x : V, w (g x) = ∑ i : K, (#(univ.filter (g · = i)) : ℚ) * w i := by
  rw [sum_fibers_gen g (fun x => w (g x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcon : ∑ x ∈ univ.filter (g · = i), w (g x) =
      ∑ _x ∈ univ.filter (g · = i), w i :=
    Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2
  rw [hcon, Finset.sum_const, nsmul_eq_mul]

private lemma part_weight_quad {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ i : K, ∑ j : K,
        (((∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) : ℕ) : ℚ) *
          w i * w j := by
  rw [sum_fibers_gen g (fun x => ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx1 : (∑ x ∈ univ.filter (g · = i), ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ x ∈ univ.filter (g · = i), ∑ j : K,
        ∑ y ∈ univ.filter (g · = j), if G.Adj x y then w i * w j else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sum_fibers_gen g (fun y => if G.Adj x y then w (g x) * w (g y) else 0)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  rw [hx1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

def H1 : Prop :=
  ∀ (n e : ℕ) (a : Bool ⊕ Fin 7 → ℕ) (b : (Bool ⊕ Fin 7) → (Bool ⊕ Fin 7) → ℕ),
  let l := Sum.inl false
  let r := Sum.inl true
  let p : Fin 7 → Bool ⊕ Fin 7 := Sum.inr
  let s i := a (p i)
  let d i := ∑ j,b i j
  let E := ∑ i,s i*s (i+1)
  12 ≤ n → (∑ i,a i)=n → (∀ i,0 < s i) →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ i,d i)=2*e →
  93*n < 500*a l → a l ≤ a r → 200*a r < 69*n →
  n < 2*(a l+a r) → 8*(a l+a r) < 5*n →
  3*n^2 < 500*E → 250*E < 11*n^2 →
  (∀ i j,b i j=b j i∧b i j ≤ a i*a j) → b l l=0 → b r r=0 →
  (∀ i j,b (p i) (p j)=if i+1=j∨j+1=i then s i*s j else 0) →
  (∀ i,200*d i ≤ 69*n*a i) →
  (∀ i,2*(b l (p i)+a (p i)*(a r+s (i+1)+s (i-1))) < n*a (p i)) →
  (∀ i,2*(b r (p i)+a (p i)*(a l+s (i+1)+s (i-1))) < n*a (p i)) →
  (∀ i j,j=i+1 → ∀ q : Bool,
    s j*b (p i) (Sum.inl q)+s i*b (p j) (Sum.inl q) ≤ s i*s j*a (Sum.inl q)) →
  25*a r ≤ 7*n →
  ∀ i, let k := s i+s (i+2)+s (i+4)
  (∀ j,s j+s (j+2)+s (j+4) ≤ k) → n/2 ≤ a l+k → k ≤ a l →
  ∃ w : Bool ⊕ Fin 7 → ℚ,(∀ i,0 ≤ w i∧w i ≤ 1) ∧
    (↑(n/2) : ℚ)≤∑ i,(a i : ℚ)*w i ∧
    25*(∑ i,∑ j,(b i j : ℚ)*w i*w j) ≤ (n : ℚ)^2

def H2 : Prop :=
  ∀ (n e : ℕ) (a : Bool ⊕ Fin 7 → ℕ) (b : (Bool ⊕ Fin 7) → (Bool ⊕ Fin 7) → ℕ),
  let l := Sum.inl false
  let r := Sum.inl true
  let p : Fin 7 → Bool ⊕ Fin 7 := Sum.inr
  let s i := a (p i)
  let d i := ∑ j,b i j
  let E := ∑ i,s i*s (i+1)
  12 ≤ n → (∑ i,a i)=n → (∀ i,0 < s i) →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ i,d i)=2*e →
  93*n < 500*a l → a l ≤ a r → 200*a r < 69*n →
  n < 2*(a l+a r) → 8*(a l+a r) < 5*n →
  3*n^2 < 500*E → 250*E < 11*n^2 →
  (∀ i j,b i j=b j i∧b i j ≤ a i*a j) → b l l=0 → b r r=0 →
  (∀ i j,b (p i) (p j)=if i+1=j∨j+1=i then s i*s j else 0) →
  (∀ i,200*d i ≤ 69*n*a i) →
  (∀ i,2*(b l (p i)+a (p i)*(a r+s (i+1)+s (i-1))) < n*a (p i)) →
  (∀ i,2*(b r (p i)+a (p i)*(a l+s (i+1)+s (i-1))) < n*a (p i)) →
  (∀ i j,j=i+1 → ∀ q : Bool,
    s j*b (p i) (Sum.inl q)+s i*b (p j) (Sum.inl q) ≤ s i*s j*a (Sum.inl q)) →
  7*n < 25*a r →
  ∀ i, let k := s i+s (i+2)+s (i+4)
  (∀ j,s j+s (j+2)+s (j+4) ≤ k) → n/2 ≤ a l+k → k ≤ a l →
  ∃ w : Bool ⊕ Fin 7 → ℚ,(∀ i,0 ≤ w i∧w i ≤ 1) ∧
    (↑(n/2) : ℚ)≤∑ i,(a i : ℚ)*w i ∧
    25*(∑ i,∑ j,(b i j : ℚ)*w i*w j) ≤ (n : ℚ)^2

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro cert1 cert2 V _ G _ u v n e N d t E R htri hn hel heu _h4 _ht _hind _hc5 _hu
    _hm1 _hm2 _hcomp hdeg _hmin huv hdu hsum hlo hmax hhi hERlo hERhi _hsmall _h3 _hcycle
    c s hsurj hc _hnb hER _hrdeg _hRsz _hpal _hpair hroot hcut i T k hkm hfill hkle _hcuta _hcutb
  classical
  exfalso
  let g : V → Bool ⊕ Fin 7 := fun x =>
    if hu : x ∈ N u then Sum.inl false
    else if hv : x ∈ N v then Sum.inl true
    else Sum.inr (c ⟨x, by
      simpa only [R, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and, not_or] using
        And.intro hu hv⟩)
  let C : Bool ⊕ Fin 7 → Finset V := fun j => univ.filter (g · = j)
  let a (j : Bool ⊕ Fin 7) := #(C j)
  let b (j q : Bool ⊕ Fin 7) := ∑ x ∈ C j, #((C q).filter (G.Adj x))
  have hdj : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact not_adj_of_cliqueFree_three htri huv hy hx
  have hgl (x : V) : g x = Sum.inl false ↔ x ∈ N u := by
    by_cases hx : x ∈ N u
    · simp [g, hx]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy]
  have hgr (x : V) : g x = Sum.inl true ↔ x ∈ N v := by
    by_cases hx : x ∈ N u
    · have hy : x ∉ N v := fun h => Set.disjoint_left.mp hdj hx h
      simp [g, hx, hy]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy]
  have hgp (x : V) (j : Fin 7) :
      g x = Sum.inr j ↔ ∃ hx : x ∈ R, c ⟨x,hx⟩ = j := by
    by_cases hx : x ∈ N u
    · simp [g, hx, R]
    · by_cases hy : x ∈ N v <;> simp [g, hx, hy, R]
  have hCl : (C (Sum.inl false) : Set V) = N u := by
    ext x
    simpa [C] using hgl x
  have hCr : (C (Sum.inl true) : Set V) = N v := by
    ext x
    simpa [C] using hgr x
  have hal : a (Sum.inl false) = d u := by
    change a (Sum.inl false) = (N u).ncard
    rw [← hCl, Set.ncard_coe_finset]
  have har : a (Sum.inl true) = d v := by
    change a (Sum.inl true) = (N v).ncard
    rw [← hCr, Set.ncard_coe_finset]
  have hap (j : Fin 7) : a (Sum.inr j) = s j := by
    let equiv : (C (Sum.inr j) : Set V) ≃ {x : R // c x = j} :=
      { toFun := fun x =>
          let h := (hgp x.1 j).mp (mem_filter.mp x.2).2
          ⟨⟨x.1, h.choose⟩, h.choose_spec⟩
        invFun := fun y => ⟨y.1.1, mem_filter.mpr ⟨mem_univ _, (hgp y.1.1 j).mpr ⟨y.1.2,y.2⟩⟩⟩
        left_inv := fun x => by apply Subtype.ext; rfl
        right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl }
    change #(C (Sum.inr j)) = Nat.card {x : R // c x = j}
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr equiv
  have hasum : ∑ j,a j = n := by
    simpa [a, C, n] using (sum_fibers_gen g (fun _ => (1 : ℕ))).symm
  have hbrow (j : Bool ⊕ Fin 7) : ∑ q,b j q = ∑ x ∈ C j,d x :=
    part_row_eq G g j
  have hbsum : (∑ j,∑ q,b j q) = 2*e := by
    simp_rw [hbrow]
    rw [← sum_fibers_gen g d]
    exact (two_mul_edgeSet_ncard G).symm
  have hb_formula (j q : Bool ⊕ Fin 7) :
      b j q = ∑ x ∈ C j,∑ y ∈ C q,if G.Adj x y then 1 else 0 := by
    simp only [b, card_filter]
  have hsym (j q : Bool ⊕ Fin 7) : b j q = b q j := by
    rw [hb_formula, hb_formula, sum_comm]
    simp only [G.adj_comm]
  have hcap (j q : Bool ⊕ Fin 7) : b j q ≤ a j*a q := by
    calc
      b j q ≤ ∑ _x ∈ C j, #(C q) := sum_le_sum fun _ _ => card_filter_le _ _
      _ = a j*a q := by simp [a]
  have hins (z : V) (j : Bool ⊕ Fin 7) (hz : (C j : Set V) = N z) : b j j = 0 := by
    rw [hb_formula]
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have hx' : x ∈ N z := hz ▸ hx
    have hy' : y ∈ N z := hz ▸ hy
    have hxy : ¬ G.Adj x y := fun h => not_adj_of_cliqueFree_three htri hx' h hy'
    simp [hxy]
  have hres (j q : Fin 7) :
      b (Sum.inr j) (Sum.inr q) = if j+1=q∨q+1=j then s j*s q else 0 := by
    rw [hb_formula]
    have hterm : ∀ x ∈ C (Sum.inr j), ∀ y ∈ C (Sum.inr q),
        G.Adj x y ↔ j+1=q∨q+1=j := by
      intro x hx y hy
      obtain ⟨hx, hcx⟩ := (hgp x j).mp (mem_filter.mp hx).2
      obtain ⟨hy, hcy⟩ := (hgp y q).mp (mem_filter.mp hy).2
      simpa only [hcx, hcy] using hc ⟨x,hx⟩ ⟨y,hy⟩
    split_ifs with hh
    · trans ∑ _x ∈ C (Sum.inr j), #(C (Sum.inr q))
      · apply sum_congr rfl
        intro x hx
        trans ∑ _y ∈ C (Sum.inr q), (1 : ℕ)
        · exact sum_congr rfl fun y hy => if_pos ((hterm x hx y hy).2 hh)
        · simp
      · simp [← hap, a]
    · exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hh ∘ (hterm x hx y hy).1)
  have hrow (j : Bool ⊕ Fin 7) : 200*(∑ q,b j q) ≤ 69*n*a j := by
    rw [hbrow, mul_sum]
    calc
      _ ≤ ∑ _x ∈ C j,69*n := sum_le_sum fun x _ => (hdeg x).le
      _ = _ := by simp [a, Nat.mul_comm]
  have hpos (j : Fin 7) : 0 < a (Sum.inr j) := by
    obtain ⟨x,hx⟩ := hsurj j
    exact card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, (hgp x.1 j).mpr ⟨x.2,hx⟩⟩⟩
  have hT : T = ↑((C (Sum.inr i) ∪ C (Sum.inr (i+2))) ∪ C (Sum.inr (i+4))) := by
    ext x
    simp only [coe_union, Set.mem_union, C, mem_coe, mem_filter, mem_univ, true_and, hgp, T]
    constructor
    · rintro ⟨hx,h₁|h₂|h₃⟩
      · exact Or.inl (Or.inl ⟨hx,h₁⟩)
      · exact Or.inl (Or.inr ⟨hx,h₂⟩)
      · exact Or.inr ⟨hx,h₃⟩
    · rintro ((⟨hx,h₁⟩ | ⟨hx,h₂⟩) | ⟨hx,h₃⟩)
      · exact ⟨hx,Or.inl h₁⟩
      · exact ⟨hx,Or.inr (Or.inl h₂)⟩
      · exact ⟨hx,Or.inr (Or.inr h₃)⟩
  have hdC (j q : Fin 7) (hjq : j ≠ q) : Disjoint (C (Sum.inr j)) (C (Sum.inr q)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hjq (Sum.inr.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  have hk : k = a (Sum.inr i)+a (Sum.inr (i+2))+a (Sum.inr (i+4)) := by
    change T.ncard = _
    have h02 := hdC i (i+2) ((show ∀ j : Fin 7, j ≠ j+2 by decide) i)
    have h04 := hdC i (i+4) ((show ∀ j : Fin 7, j ≠ j+4 by decide) i)
    have h24 := hdC (i+2) (i+4) ((show ∀ j : Fin 7, j+2 ≠ j+4 by decide) i)
    rw [hT, Set.ncard_coe_finset,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h04,h24⟩),
      card_union_of_disjoint h02]
  have hkm' (j : Fin 7) :
      a (Sum.inr j)+a (Sum.inr (j+2))+a (Sum.inr (j+4)) ≤
        a (Sum.inr i)+a (Sum.inr (i+2))+a (Sum.inr (i+4)) := by
    rw [← hk, hap, hap, hap]
    exact hkm j
  have hrootcell (j : Fin 7) (q : Bool) :
      2*(b (Sum.inl (!q)) (Sum.inr j)+a (Sum.inr j)*
        (a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1)))) < n*a (Sum.inr j) := by
    let z := if q then v else u
    have hz : z=u ∨ z=v := by cases q <;> simp [z]
    have hzC : (C (Sum.inl q) : Set V) = N z := by
      cases q
      · exact hCl
      · exact hCr
    have hout : (C (Sum.inl (!q)) : Set V) = (Set.univ \ R) \ N z := by
      cases q
      · change (C (Sum.inl true) : Set V) = (Set.univ \ R) \ N u
        rw [hCr]
        ext x
        simp only [R, Set.mem_sdiff, Set.mem_univ,
          Set.mem_union, true_and, not_not]
        exact ⟨fun hx => ⟨Or.inr hx, fun hu' => Set.disjoint_left.mp hdj hu' hx⟩,
          fun h => h.1.resolve_left h.2⟩
      · change (C (Sum.inl false) : Set V) = (Set.univ \ R) \ N v
        rw [hCl]
        ext x
        simp only [R, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and, not_not]
        exact ⟨fun hx => ⟨Or.inl hx, Set.disjoint_left.mp hdj hx⟩,
          fun h => h.1.resolve_right h.2⟩
    have hcardz : a (Sum.inl q) = d z := by
      change a (Sum.inl q) = (N z).ncard
      rw [← hzC, Set.ncard_coe_finset]
    have hpt (x : V) (hx : x ∈ C (Sum.inr j)) :
        2*(#((C (Sum.inl (!q))).filter (G.Adj x))+
          (a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1)))) < n := by
      obtain ⟨hxR,hcx⟩ := (hgp x j).mp (mem_filter.mp hx).2
      have heq : (((C (Sum.inl (!q))).filter (G.Adj x)) : Set V) = (N x \ R) \ N z := by
        ext y
        rw [Finset.mem_coe, Finset.mem_filter]
        change (y ∈ (C (Sum.inl (!q)) : Set V) ∧ G.Adj x y) ↔ _
        rw [hout]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, N, SimpleGraph.mem_neighborSet]
        exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩, fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
      have hh := hroot ⟨x,hxR⟩ z hz
      rw [hcx] at hh
      rw [← heq, Set.ncard_coe_finset] at hh
      simpa only [hcardz, hap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    let f (x : V) := #((C (Sum.inl (!q))).filter (G.Adj x))
    let B := a (Sum.inl q)+a (Sum.inr (j+1))+a (Sum.inr (j-1))
    have hh : (∑ x ∈ C (Sum.inr j), 2*(f x+B)) < ∑ _x ∈ C (Sum.inr j), n :=
      sum_lt_sum_of_nonempty (card_pos.mp (hpos j)) hpt
    rw [← mul_sum, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
    rw [hsym, Nat.mul_comm n]
    exact hh
  have hpaircell (j q : Fin 7) (hjq : q = j+1) (z : Bool) :
      a (Sum.inr q)*b (Sum.inr j) (Sum.inl z)+
        a (Sum.inr j)*b (Sum.inr q) (Sum.inl z) ≤ a (Sum.inr j)*a (Sum.inr q)*a (Sum.inl z) := by
    let A := C (Sum.inr j)
    let B := C (Sum.inr q)
    let D := C (Sum.inl z)
    have hij : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
      intro x hx y hy
      obtain ⟨hxR,hcx⟩ := (hgp x j).mp (mem_filter.mp hx).2
      obtain ⟨hyR,hcy⟩ := (hgp y q).mp (mem_filter.mp hy).2
      apply (hc ⟨x,hxR⟩ ⟨y,hyR⟩).mpr
      exact Or.inl (by rw [hcx,hcy,hjq])
    have hpt (x y : V) (hx : x ∈ A) (hy : y ∈ B) :
        #(D.filter (G.Adj x)) + #(D.filter (G.Adj y)) ≤ #D := by
      have hdis : Disjoint (D.filter (G.Adj x)) (D.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]
        intro w hwx hwy
        exact not_adj_of_cliqueFree_three htri (hij x hx y hy)
          (mem_filter.mp hwy).2 (mem_filter.mp hwx).2
      rw [← card_union_of_disjoint hdis]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hle : (∑ x ∈ A,∑ y ∈ B,(#(D.filter (G.Adj x))+#(D.filter (G.Adj y)))) ≤
        ∑ _x ∈ A,∑ _y ∈ B,#D :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hpt x y hx hy
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hle
    simp only [← mul_sum] at hle
    change #B*(∑ x ∈ A,#(D.filter (G.Adj x))) + #A*(∑ y ∈ B,#(D.filter (G.Adj y))) ≤
      #A* #B* #D
    simpa only [Nat.cast_id, Nat.mul_assoc] using hle
  have hcert :
      ∃ w : Bool ⊕ Fin 7 → ℚ, (∀ j,0 ≤ w j∧w j ≤ 1) ∧
        (↑(n/2) : ℚ)≤∑ j,(a j : ℚ)*w j ∧
        25*(∑ j,∑ q,(b j q : ℚ)*w j*w q) ≤ (n : ℚ)^2 := by
    by_cases hbound : 25*a (Sum.inl true) ≤ 7*n
    · exact cert1 n e a b hn hasum hpos hel heu hbsum
        (by simpa only [hal] using hlo) (by simpa only [hal, har] using hdu)
        (by simpa only [har] using hdeg v) (by simpa only [hal, har] using hsum)
        (by simpa only [hal, har] using hhi)
        (by simpa only [hap, ← hER] using hERlo)
        (by simpa only [hap, ← hER] using hERhi)
        (fun j q => ⟨hsym j q, hcap j q⟩) (hins u _ hCl) (hins v _ hCr)
        (by simpa only [hap] using hres) hrow
        (fun j => hrootcell j true) (fun j => hrootcell j false)
        (fun j q hjq => hpaircell j q hjq) hbound i
        hkm'
        (by simpa only [hal, ← hk] using hfill) (by simpa only [hal, ← hk] using hkle)
    · have hbound := Nat.lt_of_not_ge hbound
      exact cert2 n e a b hn hasum hpos hel heu hbsum
        (by simpa only [hal] using hlo) (by simpa only [hal, har] using hdu)
        (by simpa only [har] using hdeg v) (by simpa only [hal, har] using hsum)
        (by simpa only [hal, har] using hhi)
        (by simpa only [hap, ← hER] using hERlo)
        (by simpa only [hap, ← hER] using hERhi)
        (fun j q => ⟨hsym j q, hcap j q⟩) (hins u _ hCl) (hins v _ hCr)
        (by simpa only [hap] using hres) hrow
        (fun j => hrootcell j true) (fun j => hrootcell j false)
        (fun j q hjq => hpaircell j q hjq) hbound i
        hkm'
        (by simpa only [hal, ← hk] using hfill) (by simpa only [hal, ← hk] using hkle)
  obtain ⟨w, hw, hwMass, hwEdge⟩ := hcert
  have hmass : (↑(n/2) : ℚ) ≤ ∑ x : V,w (g x) := by
    rw [part_weight_mass]
    exact hwMass
  have hq := hcut (w ∘ g) (fun x => hw (g x)) hmass
  change (n : ℚ)^2 < 25*∑ x,∑ y, if G.Adj x y then w (g x)*w (g y) else 0 at hq
  rw [part_weight_quad] at hq
  exact (not_lt_of_ge hwEdge) hq

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
