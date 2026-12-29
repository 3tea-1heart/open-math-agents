import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Choose a cross edge of minimum degree sum. Its lower-degree end has
degree below one quarter of the order. The two cut bounds use uniform weights:
one restricts to the complement of the two neighborhoods, and the other
extends their union to a half-set. Split by which cycle contains the
lower-degree end, with ties assigned to the first cycle.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

private lemma light_edge_cuts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (hlt : 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) < Fintype.card V)
    (floor : ∀ (w : V → ℚ), (∀ z, 0 ≤ w z ∧ w z ≤ 1) →
      (↑(Fintype.card V / 2) : ℚ) ≤ ∑ z, w z →
      (Fintype.card V : ℚ)^2 < 25 * ∑ z, ∑ k,
        if G.Adj z k then w z * w k else 0) :
    let n := Fintype.card V
    let B z := ¬ (G.Adj x z ∨ G.Adj y z)
    let m := ∑ z, if B z then (1 : ℚ) else 0
    let h := (↑(n/2) : ℚ)
    let W (r s : ℚ) z := if B z then r else s
    ∀ r s, (r = h ∧ s = 0) ∨ (r = h + m - n ∧ s = m) →
      (n : ℚ)^2 * m^2 < 25 * ∑ z, ∑ k, if G.Adj z k then W r s z * W r s k else 0 := by
  classical
  intro n B m h W r s hrs
  let C := G.neighborSet x ∪ G.neighborSet y
  have hcard : 2 * C.ncard < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Set.ncard_union_le _ _)) hlt
  have htotal : Cᶜ.ncard + C.ncard = n := by
    simpa [n, Nat.card_eq_fintype_card] using Set.ncard_compl_add_ncard C
  have hB (z : V) : B z ↔ z ∈ Cᶜ := by
    simp [B, C, SimpleGraph.mem_neighborSet]
  have hm : m = (Cᶜ.ncard : ℚ) := by
    have hfilter : (Cᶜ).toFinset = univ.filter B := by
      ext z
      simp [hB]
    calc
      m = ∑ z ∈ (Cᶜ).toFinset, (1 : ℚ) := by
        rw [hfilter, Finset.sum_filter]
      _ = (Cᶜ.ncard : ℚ) := by
        rw [Set.ncard_eq_toFinset_card' (Cᶜ)]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmn : m ≤ (n : ℚ) := by rw [hm]; exact_mod_cast (show Cᶜ.ncard ≤ n by omega)
  have hhm : h ≤ m := by
    rw [hm]
    dsimp only [h]
    exact_mod_cast (show n / 2 ≤ Cᶜ.ncard by omega)
  have hnm : (n : ℚ) ≤ h + m := by
    have hh : n ≤ n / 2 + Cᶜ.ncard := by omega
    rw [hm]
    dsimp only [h]
    exact_mod_cast hh
  have hpos : 0 < m := by rw [hm]; exact_mod_cast (show 0 < Cᶜ.ncard by omega)
  have hh0 : 0 ≤ h := by positivity
  have hr : 0 ≤ r ∧ r ≤ m := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have hs : 0 ≤ s ∧ s ≤ m := by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have hweight (z : V) : W r s z = (if B z then (1 : ℚ) else 0) * (r - s) + s := by
    by_cases hz : B z <;> simp [W, hz]
  have hsum : ∑ z, W r s z = h * m := by
    simp only [hweight, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change m * (r - s) + (n : ℚ) * s = h * m
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  let w z := W r s z / m
  have hw (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
    have hb : 0 ≤ W r s z ∧ W r s z ≤ m := by
      by_cases hz : B z <;> simp [W, hz, hr, hs]
    exact ⟨div_nonneg hb.1 hpos.le, (div_le_one hpos).mpr hb.2⟩
  have hmass : h ≤ ∑ z, w z := by
    simp [w, ← Finset.sum_div, hsum, hpos.ne']
  have hfloor := mul_lt_mul_of_pos_right (floor w hw hmass) (pow_pos hpos 2)
  have hscale :
      (∑ z, ∑ k, if G.Adj z k then w z * w k else 0) * m^2 =
        ∑ z, ∑ k, if G.Adj z k then W r s z * W r s k else 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : G.Adj z k
    · simp only [hk, if_true, w]
      field_simp
    · simp [hk]
  rwa [mul_assoc, hscale] at hfloor

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  ∀ i j,let x := a i
  let y := b j
  A x y→2*(d x+d y)<n→d x≤d y→4*d x<n→
  (∀ k l,A (a k) (b l)→d x+d y≤d (a k)+d (b l))→
  let B z := ¬ (A x z∨A y z)
  let m := ∑ z,if B z then (1:ℚ) else 0
  let h := (↑(n/2):ℚ)
  let W (r s : ℚ) z := if B z then r else s
  (∀ r s,(r=h∧s=0)∨(r=h+m-n∧s=m)→
    (n:ℚ)^2*m^2<25*∑ z,∑ k,if A z k then W r s z*W r s k else 0)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  (∀ (w : V→ℚ),(∀ z,0≤w z∧w z≤1)→
    h≤∑ z,w z→(n:ℚ)^2<25*∑ z,∑ k,if A z k then w z*w k else 0)→False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  ∀ i j,let x := a i
  let y := b j
  A x y→2*(d x+d y)<n→d y<d x→4*d y<n→
  (∀ k l,A (a k) (b l)→d x+d y≤d (a k)+d (b l))→
  let B z := ¬ (A x z∨A y z)
  let m := ∑ z,if B z then (1:ℚ) else 0
  let h := (↑(n/2):ℚ)
  let W (r s : ℚ) z := if B z then r else s
  (∀ r s,(r=h∧s=0)∨(r=h+m-n∧s=m)→
    (n:ℚ)^2*m^2<25*∑ z,∑ k,if A z k then W r s z*W r s k else 0)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  (∀ (w : V→ℚ),(∀ z,0≤w z∧w z≤1)→
    h≤∑ z,w z→(n:ℚ)^2<25*∑ z,∑ k,if A z k then w z*w k else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    _hlight htriple hC4 hq f g a b hf ha hsingle hatt hsum hcycle hcap hdiag hgap
    hg hb hdis i₀ j₀ hij₀ hijlt₀ hInt _s _p _hcut
  classical
  have floor (w : V → ℚ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
      (hm : (↑(n/2) : ℚ) ≤ ∑ z, w z) :
      (n : ℚ)^2 < 25 * ∑ z, ∑ k, if A z k then w z * w k else 0 := by
    by_contra! hle
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G w hw hm hle
    have hs := hInt S hS
    change 50 * E S ≤ n^2 at hE
    omega
  have hex : ∃ k : ℕ, ∃ i j, A (a i) (b j) ∧ d (a i) + d (b j) = k :=
    ⟨_, i₀, j₀, hij₀, rfl⟩
  obtain ⟨i, j, hij, hdeg⟩ := Nat.find_spec hex
  have hmin (p q : Fin 5) (hadj : A (a p) (b q)) : d (a i) + d (b j) ≤ d (a p) + d (b q) := by
    rw [hdeg]
    exact Nat.find_min' hex ⟨p, q, hadj, rfl⟩
  have hijlt : 2 * (d (a i) + d (b j)) < n := by
    have hle := hmin i₀ j₀ hij₀
    omega
  have hc := light_edge_cuts G (a i) (b j) hijlt floor
  by_cases horder : d (a i) ≤ d (b j)
  · have hlower : 4 * d (a i) < n := by omega
    exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi htriple hC4 hq
      f g hf ha hsingle hatt hsum hcycle hcap hdiag hgap hg hb hdis i j hij hijlt
      horder hlower hmin hc hInt floor
  · have horder' := lt_of_not_ge horder
    have hlower : 4 * d (b j) < n := by omega
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi htriple hC4 hq
      f g hf ha hsingle hatt hsum hcycle hcap hdiag hgap hg hb hdis i j hij hijlt
      horder' hlower hmin hc hInt floor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
