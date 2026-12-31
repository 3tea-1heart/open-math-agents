import OMAReductions.R_mo_510858_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_510858_R1_H2_R1_H1_R1_H1

open Filter SimpleGraph
open OMA.S_mo_510858 (walkLaw expectedIntersections)

noncomputable def ballFinset {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 =>
    letI := Classical.decEq V
    ballFinset G v r ∪ (ballFinset G v r).biUnion (fun x => G.neighborFinset x)

def stabOrbit {V : Type} (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | ∃ e : G ≃g G, e x = x ∧ e y = z}

section BallsAndIso

variable {V : Type} {G : SimpleGraph V}

private theorem iso_dist (hc : G.Connected) (e : G ≃g G) (x y : V) :
    G.dist (e x) (e y) = G.dist x y := by
  have hle : ∀ (f : G →g G) (a b : V), G.dist (f a) (f b) ≤ G.dist a b := by
    intro f a b
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
    simpa only [Walk.length_map, hp] using G.dist_le (p.map f)
  apply le_antisymm (hle e.toHom x y)
  simpa using hle e.symm.toHom (e x) (e y)

variable [G.LocallyFinite]

private theorem mem_ballFinset_iff_dist_le (hc : G.Connected) (v x : V) (r : ℕ) :
    x ∈ ballFinset G v r ↔ G.dist v x ≤ r := by
  induction r generalizing x with
  | zero =>
    simp only [ballFinset, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; simp
    · intro h
      have h' := (G.dist_eq_zero_iff_eq_or_not_reachable).mp h
      rcases h' with rfl | hnr
      · rfl
      · exact False.elim (hnr (hc v x))
  | succ r ih =>
    classical
    simp only [ballFinset, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset, ih]
    constructor
    · rintro (h | ⟨y, hy, hadj⟩)
      · omega
      · calc
          G.dist v x ≤ G.dist v y + G.dist y x := hc.dist_triangle
          _ ≤ r + 1 := Nat.add_le_add hy (dist_eq_one_iff_adj.mpr hadj).le
    · intro h
      rcases Nat.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl (Nat.lt_succ_iff.mp hlt)
      · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
        rw [heq] at hp
        have hlen : p.length = r + 1 := hp
        cases hrev : p.reverse with
        | nil =>
          have : p.reverse.length = 0 := by rw [hrev]; rfl
          rw [Walk.length_reverse] at this
          omega
        | @cons _ y _ hadj q =>
          right
          refine ⟨y, ?_, hadj.symm⟩
          have hq : q.length = r := by
            have := congrArg Walk.length hrev
            simp only [Walk.length_reverse, Walk.length_cons] at this
            omega
          rw [← hq]
          simpa only [SimpleGraph.dist_comm] using G.dist_le q

private theorem self_mem_ballFinset (v : V) (r : ℕ) : v ∈ ballFinset G v r := by
  induction r with
  | zero => simp [ballFinset]
  | succ r ih =>
    classical
    simp only [ballFinset, Finset.mem_union]
    exact Or.inl ih

private theorem ballFinset_mono {v : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ballFinset G v r₁ ⊆ ballFinset G v r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    classical
    intro x hx
    simp only [ballFinset, Finset.mem_union]
    exact Or.inl (ih hx)

private theorem mem_ballFinset_of_adj {v x y : V} {r : ℕ} (hx : x ∈ ballFinset G v r)
    (hxy : G.Adj x y) : y ∈ ballFinset G v (r + 1) := by
  classical
  simp only [ballFinset, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset]
  exact Or.inr ⟨x, hx, hxy⟩

private theorem ballFinset_image_iso (hc : G.Connected) (e : G ≃g G) (x : V) (r : ℕ) :
    letI := Classical.decEq V
    (ballFinset G x r).image (fun z => e z) = ballFinset G (e x) r := by
  classical
  ext y
  simp only [Finset.mem_image, mem_ballFinset_iff_dist_le hc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [iso_dist hc e x z]
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    have h1 := iso_dist hc e x (e.symm y)
    rw [e.apply_symm_apply] at h1
    exact h1.symm.trans_le hy

private theorem ballFinset_card_eq_of_iso (hc : G.Connected) (e : G ≃g G) (x : V) (r : ℕ) :
    (ballFinset G (e x) r).card = (ballFinset G x r).card := by
  classical
  rw [← ballFinset_image_iso hc e x r, Finset.card_image_of_injective _ e.injective]

end BallsAndIso

section LowDegree

variable {V : Type} [Infinite V] {G : SimpleGraph V} [G.LocallyFinite]

private theorem degree_ne_one (hc : G.Connected) (hreg : G.IsRegularOfDegree 1) : False := by
  classical
  obtain ⟨v⟩ := ‹Infinite V›.nonempty
  have hcard : (G.neighborFinset v).card = 1 := by
    rw [card_neighborFinset_eq_degree, hreg v]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (by rw [hw]; simp)
  have hcardw : (G.neighborFinset w).card = 1 := by
    rw [card_neighborFinset_eq_degree, hreg w]
  have hvw' : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
  have hw_eq : G.neighborFinset w = {v} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcardw
    have : v = u := by simpa [hu] using hvw'
    rw [hu, this]
  have hwalk : ∀ {x : V}, G.Walk v x → x = v ∨ x = w := by
    intro x p
    suffices ∀ {a b : V}, G.Walk a b → (a = v ∨ a = w) → (b = v ∨ b = w) from
      this p (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hadj q ih =>
      intro ha
      apply ih
      rcases ha with hav | haw
      · have hvc : G.Adj v c := hav ▸ hadj
        have hmem : c ∈ G.neighborFinset v := (G.mem_neighborFinset v c).mpr hvc
        rw [hw, Finset.mem_singleton] at hmem
        exact Or.inr hmem
      · have hwc : G.Adj w c := haw ▸ hadj
        have hmem : c ∈ G.neighborFinset w := (G.mem_neighborFinset w c).mpr hwc
        rw [hw_eq, Finset.mem_singleton] at hmem
        exact Or.inl hmem
  have hsub : (Set.univ : Set V) ⊆ ({v, w} : Set V) := by
    intro x _
    obtain ⟨p⟩ := hc v x
    simpa using hwalk p
  exact Set.infinite_univ (Set.Finite.subset (Set.toFinite ({v, w} : Set V)) hsub)

private theorem degree_ne_two (hc : G.Connected) (hreg : G.IsRegularOfDegree 2)
    (hno : ¬ ∃ (m : ℕ) (e : V ≃ ℤ), 0 < m ∧
      ∀ x y : V, G.Adj x y ↔ 0 < (e x - e y).natAbs ∧ (e x - e y).natAbs ≤ m) : False := by
  classical
  obtain ⟨v₀⟩ := ‹Infinite V›.nonempty
  have hdeg : ∀ x : V, (G.neighborFinset x).card = 2 := fun x => by
    rw [card_neighborFinset_eq_degree, hreg x]
  have hstep_ex : ∀ x y : V, G.Adj x y → ∃ z : V, G.Adj y z ∧ z ≠ x := by
    intro x y hxy
    have hmem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
    have hcard : ((G.neighborFinset y).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hdeg y]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hz' : z ∈ (G.neighborFinset y).erase x := by rw [hz]; simp
    exact ⟨z, (G.mem_neighborFinset y z).mp (Finset.mem_of_mem_erase hz'),
      Finset.ne_of_mem_erase hz'⟩
  have huniq : ∀ x y z₁ z₂ : V, G.Adj x y → G.Adj x z₁ → G.Adj x z₂ →
      z₁ ≠ y → z₂ ≠ y → z₁ = z₂ := by
    intro x y z₁ z₂ hxy hz₁ hz₂ h1 h2
    have hmem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hcard : ((G.neighborFinset x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hdeg x]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hm1 : z₁ ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨h1, (G.mem_neighborFinset x z₁).mpr hz₁⟩
    have hm2 : z₂ ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨h2, (G.mem_neighborFinset x z₂).mpr hz₂⟩
    rw [hu, Finset.mem_singleton] at hm1 hm2
    exact hm1.trans hm2.symm
  let step : V → V → V := fun prev curr =>
    if h : G.Adj prev curr then Classical.choose (hstep_ex prev curr h) else curr
  have hstep_spec : ∀ prev curr, G.Adj prev curr →
      G.Adj curr (step prev curr) ∧ step prev curr ≠ prev := by
    intro prev curr h
    simp only [step, dif_pos h]
    exact Classical.choose_spec (hstep_ex prev curr h)
  obtain ⟨v₁, v₂, hne12, hv0_eq⟩ := Finset.card_eq_two.mp (hdeg v₀)
  have hv01 : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp (by rw [hv0_eq]; simp)
  have hv02 : G.Adj v₀ v₂ := (G.mem_neighborFinset v₀ v₂).mp (by rw [hv0_eq]; simp)
  let pos : ℕ → V := fun n =>
    (Nat.rec (motive := fun _ => V × V) (v₀, v₁) (fun _ p => (p.2, step p.1 p.2)) n).1
  let neg : ℕ → V := fun n =>
    (Nat.rec (motive := fun _ => V × V) (v₀, v₂) (fun _ p => (p.2, step p.1 p.2)) n).1
  have hpos_adj : ∀ n, G.Adj (pos n) (pos (n + 1)) := by
    intro n
    induction n with
    | zero => exact hv01
    | succ n ih => exact (hstep_spec (pos n) (pos (n + 1)) ih).1
  have hpos_ne : ∀ n, pos (n + 2) ≠ pos n := by
    intro n
    exact (hstep_spec (pos n) (pos (n + 1)) (hpos_adj n)).2
  have hneg_adj : ∀ n, G.Adj (neg n) (neg (n + 1)) := by
    intro n
    induction n with
    | zero => exact hv02
    | succ n ih => exact (hstep_spec (neg n) (neg (n + 1)) ih).1
  have hneg_ne : ∀ n, neg (n + 2) ≠ neg n := by
    intro n
    exact (hstep_spec (neg n) (neg (n + 1)) (hneg_adj n)).2
  let φ : ℤ → V := fun k =>
    match k with
    | Int.ofNat n => pos n
    | Int.negSucc n => neg (n + 1)
  have hφ_adj : ∀ k : ℤ, G.Adj (φ k) (φ (k + 1)) := by
    intro k
    cases k with
    | ofNat n => exact hpos_adj n
    | negSucc n =>
      cases n with
      | zero =>
        change G.Adj (neg 1) (pos 0)
        exact hv02.symm
      | succ n =>
        change G.Adj (neg (n + 2)) (neg (n + 1))
        exact (hneg_adj (n + 1)).symm
  have hφ_ne : ∀ k : ℤ, φ (k + 1) ≠ φ (k - 1) := by
    intro k
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact hne12
      | succ n =>
        have h1 : Int.ofNat (n + 1) + 1 = Int.ofNat (n + 2) := by
          change ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ); omega
        have h2 : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
          change ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ); omega
        rw [h1, h2]
        exact hpos_ne n
    | negSucc n =>
      cases n with
      | zero =>
        have h1 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
        have h2 : Int.negSucc 0 - 1 = Int.negSucc 1 := rfl
        rw [h1, h2]
        exact (hneg_ne 0).symm
      | succ n =>
        rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega,
            show Int.negSucc (n + 1) - 1 = Int.negSucc (n + 2) by omega]
        exact (hneg_ne (n + 1)).symm
  have hφ_nbr : ∀ k : ℤ, ∀ y : V, G.Adj (φ k) y ↔ y = φ (k - 1) ∨ y = φ (k + 1) := by
    intro k y
    constructor
    · intro hy
      by_cases h1 : y = φ (k - 1)
      · exact Or.inl h1
      · right
        have hprev : G.Adj (φ k) (φ (k - 1)) := by
          have := hφ_adj (k - 1)
          rw [sub_add_cancel] at this
          exact this.symm
        exact huniq (φ k) (φ (k - 1)) y (φ (k + 1)) hprev hy (hφ_adj k) h1 (hφ_ne k)
    · rintro (rfl | rfl)
      · have := hφ_adj (k - 1)
        rw [sub_add_cancel] at this
        exact this.symm
      · exact hφ_adj k
  have hφ_surj : Function.Surjective φ := by
    intro x
    obtain ⟨p⟩ := hc (φ 0) x
    suffices ∀ {a b : V}, G.Walk a b → a ∈ Set.range φ → b ∈ Set.range φ from
      this p ⟨0, rfl⟩
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hadj q ih =>
      rintro ⟨k, rfl⟩
      apply ih
      rcases (hφ_nbr k c).mp hadj with rfl | rfl
      · exact ⟨k - 1, rfl⟩
      · exact ⟨k + 1, rfl⟩
  have hφ_no_lt : ∀ a b : ℤ, φ a = φ b → a < b → False := by
    intro a b hab hlt
    have hnb : G.Adj (φ b) (φ (a + 1)) := by rw [← hab]; exact hφ_adj a
    rcases (hφ_nbr b (φ (a + 1))).mp hnb with hrev | hfwd
    · have hrefl : ∀ j : ℕ, φ (a + j) = φ (b - j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          match j with
          | 0 => simpa using hab
          | 1 => simpa using hrev
          | j + 2 =>
            have h1 : φ (a + (j + 1)) = φ (b - (j + 1)) := ih (j + 1) (by omega)
            have h0 : φ (a + j) = φ (b - j) := ih j (by omega)
            have hadj1 : G.Adj (φ (b - (j + 1))) (φ (a + (j + 2))) := by
              rw [← h1]
              have := hφ_adj (a + (j + 1))
              rwa [show a + (j + 1) + 1 = a + (j + 2) by omega] at this
            have hprev_eq : (b - (j + 1)) + 1 = b - j := by omega
            have hnext_eq : (b - (j + 1)) - 1 = b - (j + 2) := by omega
            rcases (hφ_nbr (b - (j + 1)) (φ (a + (j + 2)))).mp hadj1 with h | h
            · rwa [hnext_eq] at h
            · exfalso
              rw [hprev_eq, ← h0] at h
              have := hφ_ne (a + (j + 1))
              rw [show a + (j + 1) + 1 = a + (j + 2) by omega,
                  show a + (j + 1) - 1 = a + j by omega] at this
              exact this h
      let L : ℕ := (b - a).toNat
      have hL : (L : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
      have hLpos : 0 < L := by omega
      rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2 := hrefl (k + 1)
        have hkpos : 1 ≤ k := by omega
        have heq1 : (a + ((k - 1 : ℕ) : ℤ)) = (b - ((k + 1 : ℕ) : ℤ)) := by omega
        have := hφ_ne (a + k)
        rw [show a + k + 1 = a + ((k + 1 : ℕ) : ℤ) by omega,
            show a + k - 1 = a + ((k - 1 : ℕ) : ℤ) by omega] at this
        exact this (by rw [h2, ← heq1])
      · have h1 := hrefl k
        have heq : b - (k : ℤ) = a + (k : ℤ) + 1 := by omega
        rw [heq] at h1
        exact (hφ_adj (a + k)).ne h1
    · let L : ℤ := b - a
      have hLpos : 0 < L := by omega
      have hper_fwd : ∀ j : ℕ, φ (a + j) = φ (b + j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          match j with
          | 0 => simpa using hab
          | 1 => simpa using hfwd
          | j + 2 =>
            have h1 : φ (a + (j + 1)) = φ (b + (j + 1)) := ih (j + 1) (by omega)
            have h0 : φ (a + j) = φ (b + j) := ih j (by omega)
            have hadj1 : G.Adj (φ (b + (j + 1))) (φ (a + (j + 2))) := by
              rw [← h1]
              have := hφ_adj (a + (j + 1))
              rwa [show a + (j + 1) + 1 = a + (j + 2) by omega] at this
            rcases (hφ_nbr (b + (j + 1)) (φ (a + (j + 2)))).mp hadj1 with h | h
            · exfalso
              rw [show b + (j + 1) - 1 = b + j by omega, ← h0] at h
              have := hφ_ne (a + (j + 1))
              rw [show a + (j + 1) + 1 = a + (j + 2) by omega,
                  show a + (j + 1) - 1 = a + j by omega] at this
              exact this h
            · rwa [show b + (j + 1) + 1 = b + (j + 2) by omega] at h
      have hper_bwd : ∀ j : ℕ, φ (a - j) = φ (b - j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          match j with
          | 0 => simpa using hab
          | 1 =>
            have hadj0 : G.Adj (φ b) (φ (a - 1)) := by
              rw [← hab]
              exact (hφ_nbr a (φ (a - 1))).mpr (Or.inl rfl)
            rcases (hφ_nbr b (φ (a - 1))).mp hadj0 with h | h
            · simpa using h
            · exfalso
              rw [← hfwd] at h
              exact (hφ_ne a) h.symm
          | j + 2 =>
            have h1 : φ (a - (j + 1)) = φ (b - (j + 1)) := ih (j + 1) (by omega)
            have h0 : φ (a - j) = φ (b - j) := ih j (by omega)
            have hadj1 : G.Adj (φ (b - (j + 1))) (φ (a - (j + 2))) := by
              rw [← h1]
              exact (hφ_nbr (a - (j + 1)) (φ (a - (j + 2)))).mpr
                (Or.inl (by congr 1; omega))
            rcases (hφ_nbr (b - (j + 1)) (φ (a - (j + 2)))).mp hadj1 with h | h
            · rwa [show b - (j + 1) - 1 = b - (j + 2) by omega] at h
            · exfalso
              rw [show b - (j + 1) + 1 = b - j by omega, ← h0] at h
              have := hφ_ne (a - (j + 1))
              rw [show a - (j + 1) + 1 = a - j by omega,
                  show a - (j + 1) - 1 = a - (j + 2) by omega] at this
              exact this h.symm
      have hper : ∀ k : ℤ, φ (k + L) = φ k := by
        intro k
        rcases le_total a k with h | h
        · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
          have hk : k = a + j := by omega
          have hkL : k + L = b + j := by omega
          rw [hkL, hk, hper_fwd j]
        · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
          have hk : k = a - j := by omega
          have hkL : k + L = b - j := by omega
          rw [hkL, hk, hper_bwd j]
      have hper_mul : ∀ (k : ℤ) (q : ℤ), φ (k + q * L) = φ k := by
        intro k q
        induction q using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [show k + ((n : ℤ) + 1) * L = (k + (n : ℤ) * L) + L by ring, hper, ih]
        | pred n ih =>
          have h1 := hper (k + (-(n : ℤ) - 1) * L)
          rw [show k + (-(n : ℤ) - 1) * L + L = k + -(n : ℤ) * L by ring] at h1
          exact h1.symm.trans ih
      let S : Finset V := (Finset.Ico a b).image φ
      have hsub : (Set.univ : Set V) ⊆ (S : Set V) := by
        intro x _
        obtain ⟨k, rfl⟩ := hφ_surj x
        let r := a + (k - a) % L
        have hr_mem : r ∈ Finset.Ico a b := by
          rw [Finset.mem_Ico]
          have hmod0 : 0 ≤ (k - a) % L := Int.emod_nonneg _ (ne_of_gt hLpos)
          have hmod1 : (k - a) % L < L := Int.emod_lt_of_pos _ hLpos
          omega
        have hk_eq : k = r + ((k - a) / L) * L := by
          have := Int.emod_add_mul_ediv (k - a) L
          dsimp only [r]
          linarith
        rw [hk_eq, hper_mul]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hr_mem)
      exact Set.infinite_univ (S.finite_toSet.subset hsub)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hφ_no_lt a b hab hlt
    · exact hφ_no_lt b a hab.symm hgt
  let e : V ≃ ℤ := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  apply hno
  refine ⟨1, e, by decide, fun x y => ?_⟩
  have hx : φ (e x) = x := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).apply_symm_apply x
  have hy : φ (e y) = y := (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).apply_symm_apply y
  conv_lhs => rw [← hx, ← hy]
  rw [hφ_nbr (e x) (φ (e y))]
  constructor
  · rintro (h | h)
    · have := hφ_inj h; omega
    · have := hφ_inj h; omega
  · intro h
    have habs : (e x - e y).natAbs = 1 := by omega
    rcases Int.natAbs_eq (e x - e y) with heq | heq
    · left; congr 1; omega
    · right; congr 1; omega

end LowDegree

section WalkBasics

variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite]

noncomputable def p (G : SimpleGraph V) [G.LocallyFinite]
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (x y : V) : ℝ :=
  (walkLaw G neighbors x k y).toReal

private theorem walkLaw_eq_zero_of_not_mem_ballFinset
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (x : V) (k : ℕ) :
    ∀ y, y ∉ ballFinset G x k → walkLaw G neighbors x k y = 0 := by
  induction k with
  | zero =>
    intro y hy
    simp only [ballFinset, Finset.mem_singleton] at hy
    simp [walkLaw, PMF.pure_apply, hy]
  | succ k ih =>
    intro y hy
    simp only [walkLaw, PMF.bind_apply]
    rw [ENNReal.tsum_eq_zero]
    intro z
    by_cases hz : z ∈ ballFinset G x k
    · have hna : ¬ G.Adj z y := fun hadj => hy (mem_ballFinset_of_adj hz hadj)
      have hnm : y ∉ G.neighborFinset z := by rwa [mem_neighborFinset]
      simp [PMF.uniformOfFinset_apply, hnm]
    · simp [ih z hz]

private theorem walkLaw_ne_top
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (x : V) (k : ℕ) (y : V) :
    walkLaw G neighbors x k y ≠ ⊤ :=
  PMF.apply_ne_top _ _

private theorem p_nonneg (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (x y : V) :
    0 ≤ p G neighbors k x y :=
  ENNReal.toReal_nonneg

private theorem p_eq_zero_of_not_mem_ballFinset
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (x y : V)
    (hy : y ∉ ballFinset G x k) : p G neighbors k x y = 0 := by
  simp [p, walkLaw_eq_zero_of_not_mem_ballFinset neighbors x k y hy]

private theorem p_zero_self (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (x : V) :
    p G neighbors 0 x x = 1 := by
  simp [p, walkLaw, PMF.pure_apply]

private theorem p_zero_ne (neighbors : ∀ x, (G.neighborFinset x).Nonempty) {x y : V} (h : y ≠ x) :
    p G neighbors 0 x y = 0 := by
  simp [p, walkLaw, PMF.pure_apply, h]

private theorem p_sum_ballFinset (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (x : V) :
    ∑ y ∈ ballFinset G x k, p G neighbors k x y = 1 := by
  have htsum : ∑' y : V, walkLaw G neighbors x k y = 1 := PMF.tsum_coe _
  have hfin : ∑' y : V, walkLaw G neighbors x k y = ∑ y ∈ ballFinset G x k, walkLaw G neighbors x k y :=
    tsum_eq_sum fun y hy => walkLaw_eq_zero_of_not_mem_ballFinset neighbors x k y hy
  rw [hfin] at htsum
  have hto := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun y _ => walkLaw_ne_top neighbors x k y), ENNReal.toReal_one] at hto
  exact hto

private theorem p_sum_superset (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    {k : ℕ} {x : V} {S : Finset V} (hS : ballFinset G x k ⊆ S) :
    ∑ y ∈ S, p G neighbors k x y = 1 := by
  rw [← p_sum_ballFinset neighbors k x]
  symm
  exact Finset.sum_subset hS fun y _ hy => p_eq_zero_of_not_mem_ballFinset neighbors k x y hy

private theorem p_succ {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (x y : V) :
    p G neighbors (k + 1) x y =
      (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset y, p G neighbors k x z := by
  classical
  have hterm : ∀ z : V,
      walkLaw G neighbors x k z *
        PMF.uniformOfFinset (G.neighborFinset z) (neighbors z) y =
      if z ∈ G.neighborFinset y then
        walkLaw G neighbors x k z * ((d : ENNReal)⁻¹)
      else 0 := by
    intro z
    simp only [PMF.uniformOfFinset_apply, mem_neighborFinset, card_neighborFinset_eq_degree,
      hreg z]
    by_cases h : G.Adj y z
    · simp [h, h.symm]
    · have h' : ¬ G.Adj z y := fun hzy => h hzy.symm
      simp [h, h']
  have htsum : walkLaw G neighbors x (k + 1) y =
      ∑ z ∈ G.neighborFinset y, walkLaw G neighbors x k z * ((d : ENNReal)⁻¹) := by
    simp only [walkLaw, PMF.bind_apply, hterm]
    rw [tsum_eq_sum (s := G.neighborFinset y)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp [hz]
    · intro z hz; simp [hz]
  unfold p
  rw [htsum, ENNReal.toReal_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
  · intro z _
    apply ENNReal.mul_ne_top (walkLaw_ne_top neighbors x k z)
    have hd : d ≠ 0 := by
      have := (neighbors y).card_pos
      rw [card_neighborFinset_eq_degree, hreg y] at this
      omega
    exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd)

private theorem p_succ_left {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) :
    ∀ x y : V, p G neighbors (k + 1) x y =
      (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, p G neighbors k z y := by
  induction k with
  | zero =>
    intro x y
    rw [p_succ hreg neighbors 0 x y]
    congr 1
    classical
    by_cases h : G.Adj x y
    · have hx : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr h.symm
      have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr h
      rw [Finset.sum_eq_single x (fun z _ hzx => p_zero_ne neighbors hzx) (fun hx' => False.elim (hx' hx)),
          Finset.sum_eq_single y (fun z _ hzy => p_zero_ne neighbors (Ne.symm hzy)) (fun hy' => False.elim (hy' hy)),
          p_zero_self, p_zero_self]
    · have hx : x ∉ G.neighborFinset y := fun hm => h ((G.mem_neighborFinset y x).mp hm).symm
      have hy : y ∉ G.neighborFinset x := fun hm => h ((G.mem_neighborFinset x y).mp hm)
      rw [Finset.sum_eq_zero (fun z hz => p_zero_ne neighbors (fun hzx => hx (by rw [← hzx]; exact hz))),
          Finset.sum_eq_zero (fun z hz => p_zero_ne neighbors (fun hyz => hy (by rw [hyz]; exact hz)))]
  | succ k ih =>
    intro x y
    calc
      p G neighbors (k + 1 + 1) x y
          = (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, p G neighbors (k + 1) x w :=
            p_succ hreg neighbors (k + 1) x y
      _ = (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y,
            (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, p G neighbors k z w := by
            congr 1; exact Finset.sum_congr rfl fun w _ => ih x w
      _ = (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x,
            (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, p G neighbors k z w := by
            congr 1
            rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      _ = (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, p G neighbors (k + 1) z y := by
            congr 1; exact Finset.sum_congr rfl fun z _ => (p_succ hreg neighbors k z y).symm

private theorem p_symm {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) :
    ∀ x y : V, p G neighbors k x y = p G neighbors k y x := by
  induction k with
  | zero =>
    intro x y
    by_cases h : y = x
    · subst h; rfl
    · rw [p_zero_ne neighbors h, p_zero_ne neighbors (Ne.symm h)]
  | succ k ih =>
    intro x y
    rw [p_succ hreg neighbors k x y, p_succ_left hreg neighbors k y x]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ih x z

private theorem p_chapman {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (i j : ℕ) :
    ∀ x y : V, ∑ z ∈ ballFinset G x i, p G neighbors i x z * p G neighbors j z y =
      p G neighbors (i + j) x y := by
  induction j with
  | zero =>
    intro x y
    rw [Nat.add_zero]
    classical
    by_cases hy : y ∈ ballFinset G x i
    · rw [Finset.sum_eq_single y]
      · rw [p_zero_self, mul_one]
      · intro z _ hzy; rw [p_zero_ne neighbors (Ne.symm hzy), mul_zero]
      · intro h; exact False.elim (h hy)
    · rw [p_eq_zero_of_not_mem_ballFinset neighbors i x y hy]
      apply Finset.sum_eq_zero
      intro z hz
      have hne : y ≠ z := fun h => hy (h ▸ hz)
      rw [p_zero_ne neighbors hne, mul_zero]
  | succ j ih =>
    intro x y
    rw [show i + (j + 1) = (i + j) + 1 by omega, p_succ hreg neighbors (i + j) x y]
    simp_rw [p_succ hreg neighbors j _ y, ← mul_assoc, mul_comm _ ((d : ℝ)⁻¹), mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ih x w

private theorem p_chapman_superset {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) {i j : ℕ} {x y : V} {S : Finset V}
    (hS : ballFinset G x i ⊆ S) :
    ∑ z ∈ S, p G neighbors i x z * p G neighbors j z y = p G neighbors (i + j) x y := by
  rw [← p_chapman hreg neighbors i j x y]
  symm
  exact Finset.sum_subset hS fun z _ hz => by
    rw [p_eq_zero_of_not_mem_ballFinset neighbors i x z hz, zero_mul]

private theorem p_even_eq_sum_sq {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (i : ℕ) (v : V) :
    ∑ x ∈ ballFinset G v i, p G neighbors i v x ^ 2 = p G neighbors (2 * i) v v := by
  rw [two_mul, ← p_chapman hreg neighbors i i v v]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq, p_symm hreg neighbors i x v]

private theorem p_even_pos {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (i : ℕ) (v : V) :
    0 < p G neighbors (2 * i) v v := by
  rw [← p_even_eq_sum_sq hreg neighbors i v]
  by_contra h
  have hle : ∑ x ∈ ballFinset G v i, p G neighbors i v x ^ 2 ≤ 0 := not_lt.mp h
  have hzero : ∀ x ∈ ballFinset G v i, p G neighbors i v x ^ 2 = 0 := by
    intro x hx
    have hnn : ∀ y ∈ ballFinset G v i, 0 ≤ p G neighbors i v y ^ 2 := fun y _ => sq_nonneg _
    exact le_antisymm
      ((Finset.single_le_sum hnn hx).trans hle) (sq_nonneg _)
  have hsum := p_sum_ballFinset neighbors i v
  have hsum0 : ∑ x ∈ ballFinset G v i, p G neighbors i v x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact sq_eq_zero_iff.mp (hzero x hx)
  linarith

private theorem p_even_antitone_step {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (k : ℕ) (v : V) :
    p G neighbors (2 * (k + 1)) v v ≤ p G neighbors (2 * k) v v := by
  classical
  rw [← p_even_eq_sum_sq hreg neighbors (k + 1) v, ← p_even_eq_sum_sq hreg neighbors k v]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstep : ∀ z ∈ ballFinset G v (k + 1),
      p G neighbors (k + 1) v z ^ 2 ≤
        (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset z, p G neighbors k v w ^ 2 := by
    intro z _
    rw [p_succ hreg neighbors k v z, mul_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset z)
      (fun _ => (1 : ℝ)) (fun w => p G neighbors k v w)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_neighborFinset_eq_degree, hreg z] at hcs
    calc
      (d : ℝ)⁻¹ ^ 2 * (∑ w ∈ G.neighborFinset z, p G neighbors k v w) ^ 2
          ≤ (d : ℝ)⁻¹ ^ 2 * ((d : ℝ) * ∑ w ∈ G.neighborFinset z, p G neighbors k v w ^ 2) := by
            exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset z, p G neighbors k v w ^ 2 := by
            field_simp [ne_of_gt hdpos]
  calc
    ∑ z ∈ ballFinset G v (k + 1), p G neighbors (k + 1) v z ^ 2
        ≤ ∑ z ∈ ballFinset G v (k + 1),
            (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset z, p G neighbors k v w ^ 2 :=
          Finset.sum_le_sum hstep
    _ = (d : ℝ)⁻¹ * ∑ z ∈ ballFinset G v (k + 1),
            ∑ w ∈ G.neighborFinset z, p G neighbors k v w ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (d : ℝ)⁻¹ * ∑ z ∈ ballFinset G v (k + 1),
            ∑ w ∈ ballFinset G v k, (if G.Adj z w then p G neighbors k v w ^ 2 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter]
          have hsub : (ballFinset G v k).filter (fun w => G.Adj z w) ⊆ G.neighborFinset z := by
            intro w hw
            exact (G.mem_neighborFinset z w).mpr (Finset.mem_filter.mp hw).2
          symm
          exact Finset.sum_subset hsub fun w hw hnot => by
            have hnotb : w ∉ ballFinset G v k := fun hbk =>
              hnot (Finset.mem_filter.mpr ⟨hbk, (G.mem_neighborFinset z w).mp hw⟩)
            rw [p_eq_zero_of_not_mem_ballFinset neighbors k v w hnotb, zero_pow two_ne_zero]
    _ = (d : ℝ)⁻¹ * ∑ w ∈ ballFinset G v k,
            ∑ z ∈ ballFinset G v (k + 1), (if G.Adj z w then p G neighbors k v w ^ 2 else 0) := by
          rw [Finset.sum_comm]
    _ = (d : ℝ)⁻¹ * ∑ w ∈ ballFinset G v k, (d : ℝ) * p G neighbors k v w ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.sum_filter]
          have hfilt : (ballFinset G v (k + 1)).filter (fun z => G.Adj z w) = G.neighborFinset w := by
            ext z
            simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨fun h => h.2.symm, fun h => ⟨mem_ballFinset_of_adj hw h, h.symm⟩⟩
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hreg w]
    _ = ∑ w ∈ ballFinset G v k, p G neighbors k v w ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdpos), one_mul]

private theorem p_even_antitone {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (v : V) {i j : ℕ} (h : i ≤ j) :
    p G neighbors (2 * j) v v ≤ p G neighbors (2 * i) v v := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact (p_even_antitone_step hd hreg neighbors m v).trans ih

private theorem expectedIntersections_le_sq_sum_sqrt {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty) (v : V) (n : ℕ) :
    expectedIntersections G neighbors v n ≤
      (∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v)) ^ 2 := by
  classical
  unfold expectedIntersections
  have hterm : ∀ i j : ℕ,
      (∑' x : V, walkLaw G neighbors v i x * walkLaw G neighbors v j x).toReal ≤
        Real.sqrt (p G neighbors (2 * i) v v) * Real.sqrt (p G neighbors (2 * j) v v) := by
    intro i j
    let S := ballFinset G v i ∪ ballFinset G v j
    have hfin : ∑' x : V, walkLaw G neighbors v i x * walkLaw G neighbors v j x =
        ∑ x ∈ S, walkLaw G neighbors v i x * walkLaw G neighbors v j x := by
      apply tsum_eq_sum
      intro x hx
      have hni : x ∉ ballFinset G v i := fun hi => hx (Finset.mem_union_left _ hi)
      simp [walkLaw_eq_zero_of_not_mem_ballFinset neighbors v i x hni]
    rw [hfin, ENNReal.toReal_sum]
    · have hprod : ∑ x ∈ S, (walkLaw G neighbors v i x * walkLaw G neighbors v j x).toReal =
          ∑ x ∈ S, p G neighbors i v x * p G neighbors j v x := by
        refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
      rw [hprod]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun x => p G neighbors i v x) (fun x => p G neighbors j v x)
      have hsi : ∑ x ∈ S, p G neighbors i v x ^ 2 = p G neighbors (2 * i) v v := by
        rw [← p_even_eq_sum_sq hreg neighbors i v]
        symm
        exact Finset.sum_subset Finset.subset_union_left fun x _ hx => by
          rw [p_eq_zero_of_not_mem_ballFinset neighbors i v x hx, zero_pow two_ne_zero]
      have hsj : ∑ x ∈ S, p G neighbors j v x ^ 2 = p G neighbors (2 * j) v v := by
        rw [← p_even_eq_sum_sq hreg neighbors j v]
        symm
        exact Finset.sum_subset Finset.subset_union_right fun x _ hx => by
          rw [p_eq_zero_of_not_mem_ballFinset neighbors j v x hx, zero_pow two_ne_zero]
      rw [hsi, hsj] at hcs
      have hnn : 0 ≤ ∑ x ∈ S, p G neighbors i v x * p G neighbors j v x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (p_nonneg _ _ _ _) (p_nonneg _ _ _ _)
      rw [← Real.sqrt_mul (p_nonneg _ _ _ _)]
      exact (Real.le_sqrt hnn (mul_nonneg (p_nonneg _ _ _ _) (p_nonneg _ _ _ _))).mpr hcs
    · intro x _
      exact ENNReal.mul_ne_top (walkLaw_ne_top neighbors v i x) (walkLaw_ne_top neighbors v j x)
  calc
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (∑' x : V, walkLaw G neighbors v i x * walkLaw G neighbors v j x).toReal
        ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            Real.sqrt (p G neighbors (2 * i) v v) * Real.sqrt (p G neighbors (2 * j) v v) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]

end WalkBasics

section ModularAndMassTransport

variable {V : Type} {G : SimpleGraph V}

private theorem stabOrbit_nonempty (x y : V) : (stabOrbit G x y).Nonempty :=
  ⟨y, Iso.refl, rfl, rfl⟩

private theorem stabOrbit_map (e : G ≃g G) (x y : V) :
    (fun z => e z) '' stabOrbit G x y = stabOrbit G (e x) (e y) := by
  ext z
  constructor
  · rintro ⟨w, ⟨g, hgx, rfl⟩, rfl⟩
    refine ⟨(e.symm.trans g).trans e, ?_, ?_⟩ <;> simp [hgx]
  · rintro ⟨h, hhx, rfl⟩
    refine ⟨e.symm (h (e y)), ⟨(e.trans h).trans e.symm, ?_, ?_⟩, ?_⟩ <;> simp [hhx]

private theorem stabOrbit_ncard_iso (e : G ≃g G) (x y : V) :
    (stabOrbit G (e x) (e y)).ncard = (stabOrbit G x y).ncard := by
  rw [← stabOrbit_map e x y, Set.ncard_image_of_injective _ e.injective]

noncomputable def delta (G : SimpleGraph V) (x y : V) : ℝ :=
  ((stabOrbit G x y).ncard : ℝ) / ((stabOrbit G y x).ncard : ℝ)

private theorem delta_iso (e : G ≃g G) (x y : V) :
    delta G (e x) (e y) = delta G x y := by
  simp only [delta, stabOrbit_ncard_iso]

private def stabOrbit2 (G : SimpleGraph V) (x y z : V) : Set V :=
  {w : V | ∃ e : G ≃g G, e x = x ∧ e y = y ∧ e z = w}

private theorem stabOrbit2_swap (x y z : V) :
    stabOrbit2 G x y z = stabOrbit2 G y x z := by
  ext w; simp only [stabOrbit2, Set.mem_ofPred_eq, and_left_comm]

variable [G.LocallyFinite]

private theorem stabOrbit_finite (hc : G.Connected) (x y : V) :
    (stabOrbit G x y).Finite := by
  apply (ballFinset G x (G.dist x y)).finite_toSet.subset
  rintro z ⟨e, hex, rfl⟩
  rw [Finset.mem_coe, mem_ballFinset_iff_dist_le hc]
  have := iso_dist hc e x y
  rw [hex] at this
  exact this.le

private theorem stabOrbit_ncard_pos (hc : G.Connected) (x y : V) :
    0 < (stabOrbit G x y).ncard :=
  Set.ncard_pos (stabOrbit_finite hc x y) |>.mpr (stabOrbit_nonempty x y)

private theorem delta_pos (hc : G.Connected) (x y : V) : 0 < delta G x y :=
  div_pos (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc x y))
    (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc y x))

private theorem delta_self (hc : G.Connected) (x : V) : delta G x x = 1 := by
  unfold delta
  exact div_self (ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc x x)))

private theorem stabOrbit2_finite (hc : G.Connected) (x y z : V) :
    (stabOrbit2 G x y z).Finite := by
  apply (stabOrbit_finite hc x z).subset
  rintro w ⟨e, hx, _, hz⟩
  exact ⟨e, hx, hz⟩

private theorem stabOrbit2_ncard_pos (hc : G.Connected) (x y z : V) :
    0 < (stabOrbit2 G x y z).ncard :=
  (Set.ncard_pos (stabOrbit2_finite hc x y z)).mpr ⟨z, Iso.refl, rfl, rfl, rfl⟩

private theorem pair_orbit_card (hc : G.Connected) (x y z : V) :
    ({p : V × V | ∃ e : G ≃g G, e x = x ∧ e y = p.1 ∧ e z = p.2} : Set (V × V)).ncard =
      (stabOrbit G x y).ncard * (stabOrbit2 G x y z).ncard := by
  classical
  let P : Set (V × V) := {p | ∃ e : G ≃g G, e x = x ∧ e y = p.1 ∧ e z = p.2}
  have hPfin : P.Finite := by
    apply ((stabOrbit_finite hc x y).prod (stabOrbit_finite hc x z)).subset
    rintro ⟨a, b⟩ ⟨e, hx, rfl, rfl⟩
    exact ⟨⟨e, hx, rfl⟩, ⟨e, hx, rfl⟩⟩
  let fP : Finset (V × V) := hPfin.toFinset
  let fO : Finset V := (stabOrbit_finite hc x y).toFinset
  rw [Set.ncard_eq_toFinset_card P hPfin, Set.ncard_eq_toFinset_card _ (stabOrbit_finite hc x y)]
  have hfiber : ∀ a ∈ fO,
      (fP.filter (fun p => p.1 = a)).card = (stabOrbit2 G x y z).ncard := by
    intro a ha
    have ha' : a ∈ stabOrbit G x y := (Set.Finite.mem_toFinset _).mp ha
    obtain ⟨g, hgx, hgy⟩ := ha'
    have hset : ((fP.filter (fun p => p.1 = a)).image Prod.snd : Set V) =
        (fun w => g w) '' stabOrbit2 G x y z := by
      ext b
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a', b'⟩, ⟨hp, rfl⟩, rfl⟩
        obtain ⟨e, hex, hey, hez⟩ := (Set.Finite.mem_toFinset hPfin).mp hp
        refine ⟨g.symm b', ⟨e.trans g.symm, ?_, ?_, ?_⟩, by simp⟩
        · change g.symm (e x) = x; rw [hex]; conv_lhs => rw [← hgx]; exact g.symm_apply_apply x
        · change g.symm (e y) = y; rw [hey, ← hgy]; exact g.symm_apply_apply y
        · change g.symm (e z) = g.symm b'; rw [hez]
      · rintro ⟨w, ⟨h, hhx, hhy, hhz⟩, rfl⟩
        refine ⟨(a, g w), ⟨(Set.Finite.mem_toFinset hPfin).mpr ⟨h.trans g, ?_, ?_, ?_⟩, rfl⟩, rfl⟩
        · simp [hhx, hgx]
        · simp [hhy, hgy]
        · simp [hhz]
    have hinj : Set.InjOn Prod.snd (fP.filter (fun p => p.1 = a) : Set (V × V)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = a := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = a := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    have hc1 : (fP.filter (fun p => p.1 = a)).card =
        ((fP.filter (fun p => p.1 = a)).image Prod.snd).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hc1, ← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ g.injective]
  have hmaps : ∀ p ∈ fP, p.1 ∈ fO := by
    intro p hp
    rcases (Set.Finite.mem_toFinset _).mp hp with ⟨e, hx, hy, _⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨e, hx, hy⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private theorem delta_cocycle (hc : G.Connected) (x y z : V) :
    delta G x y * delta G y z = delta G x z := by
  have hswap : ∀ a b c : V,
      (stabOrbit G a b).ncard * (stabOrbit2 G a b c).ncard =
        (stabOrbit G a c).ncard * (stabOrbit2 G a c b).ncard := by
    intro a b c
    rw [← pair_orbit_card hc a b c, ← pair_orbit_card hc a c b]
    have hbij : (Prod.swap '' ({p : V × V | ∃ e : G ≃g G, e a = a ∧ e b = p.1 ∧ e c = p.2})) =
        {p : V × V | ∃ e : G ≃g G, e a = a ∧ e c = p.1 ∧ e b = p.2} := by
      ext ⟨u, w⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨w', u', ⟨e, ha, hb, hc'⟩, rfl, rfl⟩
        exact ⟨e, ha, hc', hb⟩
      · rintro ⟨e, ha, hc', hb⟩
        exact ⟨w, u, ⟨e, ha, hb, hc'⟩, rfl, rfl⟩
    rw [← hbij, Set.ncard_image_of_injective _ Prod.swap_injective]
  have h1 := hswap x y z
  have h2 := hswap y z x
  have h3 := hswap z x y
  have hprod :
      ((stabOrbit G x y).ncard * (stabOrbit G y z).ncard * (stabOrbit G z x).ncard) *
        ((stabOrbit2 G x y z).ncard * (stabOrbit2 G y z x).ncard * (stabOrbit2 G z x y).ncard) =
      ((stabOrbit G x z).ncard * (stabOrbit G y x).ncard * (stabOrbit G z y).ncard) *
        ((stabOrbit2 G x y z).ncard * (stabOrbit2 G y z x).ncard * (stabOrbit2 G z x y).ncard) := by
    have hs1 : (stabOrbit2 G y x z).ncard = (stabOrbit2 G x y z).ncard := by rw [stabOrbit2_swap]
    have hs2 : (stabOrbit2 G z y x).ncard = (stabOrbit2 G y z x).ncard := by rw [stabOrbit2_swap]
    have hs3 : (stabOrbit2 G x z y).ncard = (stabOrbit2 G z x y).ncard := by rw [stabOrbit2_swap]
    rw [hs3] at h1
    rw [hs1] at h2
    rw [hs2] at h3
    calc
      ((stabOrbit G x y).ncard * (stabOrbit G y z).ncard * (stabOrbit G z x).ncard) *
          ((stabOrbit2 G x y z).ncard * (stabOrbit2 G y z x).ncard * (stabOrbit2 G z x y).ncard)
          = ((stabOrbit G x y).ncard * (stabOrbit2 G x y z).ncard) *
            ((stabOrbit G y z).ncard * (stabOrbit2 G y z x).ncard) *
            ((stabOrbit G z x).ncard * (stabOrbit2 G z x y).ncard) := by ring
      _ = ((stabOrbit G x z).ncard * (stabOrbit2 G z x y).ncard) *
            ((stabOrbit G y x).ncard * (stabOrbit2 G x y z).ncard) *
            ((stabOrbit G z y).ncard * (stabOrbit2 G y z x).ncard) := by rw [h1, h2, h3]
      _ = ((stabOrbit G x z).ncard * (stabOrbit G y x).ncard * (stabOrbit G z y).ncard) *
            ((stabOrbit2 G x y z).ncard * (stabOrbit2 G y z x).ncard * (stabOrbit2 G z x y).ncard) := by ring
  have hpos : 0 < (stabOrbit2 G x y z).ncard * (stabOrbit2 G y z x).ncard * (stabOrbit2 G z x y).ncard :=
    Nat.mul_pos (Nat.mul_pos (stabOrbit2_ncard_pos hc x y z) (stabOrbit2_ncard_pos hc y z x))
      (stabOrbit2_ncard_pos hc z x y)
  have hnat := Nat.eq_of_mul_eq_mul_right hpos hprod
  have hreal : ((stabOrbit G x y).ncard : ℝ) * (stabOrbit G y z).ncard * (stabOrbit G z x).ncard =
      ((stabOrbit G x z).ncard : ℝ) * (stabOrbit G y x).ncard * (stabOrbit G z y).ncard := by
    exact_mod_cast hnat
  have hp1 : ((stabOrbit G y x).ncard : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc y x))
  have hp2 : ((stabOrbit G z y).ncard : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc z y))
  have hp3 : ((stabOrbit G z x).ncard : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc z x))
  unfold delta
  field_simp [hp1, hp2, hp3]
  linarith

private theorem weighted_mass_transport (hc : G.Connected)
    (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (R : ℕ) (f : V → V → ℝ) (hf : ∀ (e : G ≃g G) (x y : V), f (e x) (e y) = f x y)
    (x : V) :
    ∑ y ∈ ballFinset G x R, f x y = ∑ z ∈ ballFinset G x R, f z x * delta G z x := by
  classical
  let B := ballFinset G x R
  let rel : V → V → Prop := fun y z => ∃ e : G ≃g G, e x = z ∧ e y = x
  have hcard_row : ∀ y ∈ B,
      (B.filter (fun z => rel y z)).card = (stabOrbit G y x).ncard := by
    intro y hy
    obtain ⟨g, hgy⟩ := ht y x
    have hset : ((B.filter (fun z => rel y z)) : Set V) = (fun w => g w) '' stabOrbit G y x := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_image, stabOrbit, Set.mem_ofPred_eq, rel]
      constructor
      · rintro ⟨_, ⟨e, rfl, hey⟩⟩
        refine ⟨g.symm (e x), ⟨e.trans g.symm, ?_, rfl⟩, by simp⟩
        change g.symm (e y) = y
        rw [hey, ← hgy]
        exact g.symm_apply_apply y
      · rintro ⟨w, ⟨k, hky, rfl⟩, rfl⟩
        refine ⟨?_, ⟨k.trans g, rfl, by change g (k y) = x; rw [hky, hgy]⟩⟩
        have hdist : G.dist x (g (k x)) = G.dist y x := by
          have := iso_dist hc (k.trans g) y x
          change G.dist (g (k y)) (g (k x)) = G.dist y x at this
          rwa [hky, hgy] at this
        rw [mem_ballFinset_iff_dist_le hc, hdist, SimpleGraph.dist_comm]
        exact (mem_ballFinset_iff_dist_le hc x y R).mp hy
    rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ g.injective]
  have hcard_col : ∀ z ∈ B,
      (B.filter (fun y => rel y z)).card = (stabOrbit G z x).ncard := by
    intro z hz
    have heq : B.filter (fun y => rel y z) = B.filter (fun y => rel z y) := by
      ext y
      simp only [Finset.mem_filter, rel]
      constructor
      · rintro ⟨hy, ⟨e, hex, hey⟩⟩
        refine ⟨hy, ⟨e.symm, ?_, ?_⟩⟩
        · rw [← hey]; exact e.symm_apply_apply y
        · rw [← hex]; exact e.symm_apply_apply x
      · rintro ⟨hy, ⟨e, hex, hez⟩⟩
        refine ⟨hy, ⟨e.symm, ?_, ?_⟩⟩
        · rw [← hez]; exact e.symm_apply_apply z
        · rw [← hex]; exact e.symm_apply_apply x
    rw [heq]
    exact hcard_row z hz
  let w : V → V → ℝ := fun y z =>
    if rel y z then f x y / ((stabOrbit G y x).ncard : ℝ) else 0
  have hlhs : ∑ y ∈ B, ∑ z ∈ B, w y z = ∑ y ∈ B, f x y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [w, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_row y hy]
    have hpos : ((stabOrbit G y x).ncard : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc y x))
    exact mul_div_cancel₀ _ hpos
  have hrhs : ∑ z ∈ B, ∑ y ∈ B, w y z = ∑ z ∈ B, f z x * delta G z x := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hterm : ∀ y ∈ B, w y z =
        if rel y z then f z x / ((stabOrbit G x z).ncard : ℝ) else 0 := by
      intro y _
      simp only [w]
      split_ifs with h
      · obtain ⟨e, hex, hey⟩ := h
        have hf1 : f x y = f z x := by
          rw [← hf e x y, hex, hey]
        have ho1 : (stabOrbit G y x).ncard = (stabOrbit G x z).ncard := by
          rw [← stabOrbit_ncard_iso e y x, hex, hey]
        rw [hf1, ho1]
      · rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcard_col z hz]
    unfold delta
    ring
  rw [← hlhs, Finset.sum_comm, hrhs]

private theorem must_be_unimodular {d : ℕ} (hc : G.Connected) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (v : V) (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    (hint : ∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) :
    ∀ x y : V, (stabOrbit G x y).ncard = (stabOrbit G y x).ncard := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, y₀, hne0⟩ := hnot
  have hd_ne : delta G x₀ y₀ ≠ 1 := by
    unfold delta
    intro h
    have hpos : ((stabOrbit G y₀ x₀).ncard : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc y₀ x₀))
    have heq : ((stabOrbit G x₀ y₀).ncard : ℝ) = ((stabOrbit G y₀ x₀).ncard : ℝ) :=
      (div_eq_one_iff_eq hpos).mp h
    exact hne0 (Nat.cast_injective heq)
  have hedge : ∃ u w : V, G.Adj u w ∧ delta G w u ≠ 1 := by
    obtain ⟨q⟩ := hc x₀ y₀
    suffices ∀ {a b : V}, G.Walk a b → delta G a b ≠ 1 → ∃ u w : V, G.Adj u w ∧ delta G w u ≠ 1 from
      this q hd_ne
    intro a b q
    induction q with
    | nil => intro h; exact False.elim (h (delta_self hc _))
    | @cons a c b hadj q ih =>
      intro hab
      by_cases hac : delta G c a = 1
      · apply ih
        intro hcb
        have hac' : delta G a c = 1 := by
          have := delta_cocycle hc a c a
          rw [delta_self hc a, hac, mul_one] at this
          exact this
        have := delta_cocycle hc a c b
        rw [hac', hcb, mul_one] at this
        exact hab this.symm
      · exact ⟨a, c, hadj, hac⟩
  obtain ⟨u₀, w₀, hadj0, hdwu0⟩ := hedge
  have hsum_delta : ∀ x : V, ∑ y ∈ G.neighborFinset x, delta G y x = (d : ℝ) := by
    intro x
    have hmt := weighted_mass_transport hc ht 1 (fun a b => if G.Adj a b then (1 : ℝ) else 0)
      (fun e a b => by simp [e.map_rel_iff]) x
    have hsub : G.neighborFinset x ⊆ ballFinset G x 1 := by
      intro y hy
      exact mem_ballFinset_of_adj (self_mem_ballFinset x 0) ((G.mem_neighborFinset x y).mp hy)
    have hl : ∑ y ∈ ballFinset G x 1, (if G.Adj x y then (1 : ℝ) else 0) = (d : ℝ) := by
      rw [← Finset.sum_filter]
      have hf : (ballFinset G x 1).filter (fun y => G.Adj x y) = G.neighborFinset x := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hsub ((G.mem_neighborFinset x y).mpr h), h⟩⟩
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree, hreg x]
    have hr : ∑ z ∈ ballFinset G x 1, (if G.Adj z x then (1 : ℝ) else 0) * delta G z x =
        ∑ z ∈ G.neighborFinset x, delta G z x := by
      trans ∑ z ∈ ballFinset G x 1, if G.Adj x z then delta G z x else 0
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : G.Adj x z
        · simp [h, h.symm]
        · have h' : ¬ G.Adj z x := fun hzx => h hzx.symm
          simp [h, h']
      · rw [← Finset.sum_filter]
        have hf : (ballFinset G x 1).filter (fun z => G.Adj x z) = G.neighborFinset x := by
          ext y
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨hsub ((G.mem_neighborFinset x y).mpr h), h⟩⟩
        rw [hf]
    linarith [hmt]
  let ρ : ℝ := (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, Real.sqrt (delta G y v)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hρ_inv : ∀ x : V, (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, Real.sqrt (delta G y x) = ρ := by
    intro x
    obtain ⟨e, hex⟩ := ht v x
    dsimp only [ρ]
    congr 1
    have himg : (G.neighborFinset v).image (fun z => e z) = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨z, hz, rfl⟩; rw [← hex]; exact e.map_rel_iff.mpr hz
      · intro hy; refine ⟨e.symm y, ?_, by simp⟩
        rw [← hex] at hy
        exact e.map_rel_iff.mp (by simpa using hy)
    rw [← himg, Finset.sum_image (fun a _ b _ h => e.injective h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hex, delta_iso e y v]
  have hρ_pos : 0 < ρ := by
    apply mul_pos (inv_pos.mpr hdpos)
    apply Finset.sum_pos
    · intro y _; exact Real.sqrt_pos.mpr (delta_pos hc y v)
    · exact neighbors v
  have hρ_lt_one : ρ < 1 := by
    obtain ⟨e, heu⟩ := ht u₀ v
    let w₁ := e w₀
    have hw₁_mem : w₁ ∈ G.neighborFinset v := by
      rw [mem_neighborFinset, ← heu]; exact e.map_rel_iff.mpr hadj0
    have hw₁_ne : delta G w₁ v ≠ 1 := by
      rw [show w₁ = e w₀ from rfl, ← heu, delta_iso e w₀ u₀]; exact hdwu0
    have hle : ∀ y ∈ G.neighborFinset v, Real.sqrt (delta G y v) ≤ (1 + delta G y v) / 2 := by
      intro y _
      have hsq : 0 ≤ (Real.sqrt (delta G y v) - 1) ^ 2 := sq_nonneg _
      have hpos := (delta_pos hc y v).le
      nlinarith [Real.sq_sqrt hpos]
    have hlt : Real.sqrt (delta G w₁ v) < (1 + delta G w₁ v) / 2 := by
      have hne : Real.sqrt (delta G w₁ v) ≠ 1 := by
        intro h
        have hpos := (delta_pos hc w₁ v).le
        have := congrArg (· ^ 2) h
        rw [Real.sq_sqrt hpos, one_pow] at this
        exact hw₁_ne this
      have hsq : 0 < (Real.sqrt (delta G w₁ v) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hpos := (delta_pos hc w₁ v).le
      nlinarith [Real.sq_sqrt hpos]
    have hsum_lt : ∑ y ∈ G.neighborFinset v, Real.sqrt (delta G y v) <
        ∑ y ∈ G.neighborFinset v, (1 + delta G y v) / 2 :=
      Finset.sum_lt_sum hle ⟨w₁, hw₁_mem, hlt⟩
    have hrhs : ∑ y ∈ G.neighborFinset v, (1 + delta G y v) / 2 = (d : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_neighborFinset_eq_degree, hreg v, hsum_delta v]
      ring
    rw [hrhs] at hsum_lt
    dsimp only [ρ]
    calc
      (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, Real.sqrt (delta G y v)
          < (d : ℝ)⁻¹ * (d : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hdpos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hdpos)
  let h : V → ℝ := fun x => Real.sqrt (delta G x v)
  have hh_pos : ∀ x : V, 0 < h x := fun x => Real.sqrt_pos.mpr (delta_pos hc x v)
  have hh_eig : ∀ x : V, (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, h y = ρ * h x := by
    intro x
    have hmul : ∀ y : V, h y = Real.sqrt (delta G y x) * h x := by
      intro y
      dsimp only [h]
      rw [← Real.sqrt_mul (delta_pos hc y x).le, delta_cocycle hc y x v]
    calc
      (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, h y
          = (d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, Real.sqrt (delta G y x) * h x := by
            congr 1; exact Finset.sum_congr rfl fun y _ => hmul y
      _ = ((d : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, Real.sqrt (delta G y x)) * h x := by
            rw [← Finset.sum_mul, mul_assoc]
      _ = ρ * h x := by rw [hρ_inv x]
  have hwalk_eig : ∀ k : ℕ, ∀ x : V,
      ∑ y ∈ ballFinset G x k, p G neighbors k x y * h y = ρ ^ k * h x := by
    intro k
    induction k with
    | zero =>
      intro x
      change ∑ y ∈ ({x} : Finset V), p G neighbors 0 x y * h y = ρ ^ 0 * h x
      rw [Finset.sum_singleton, p_zero_self, pow_zero, one_mul]
    | succ k ih =>
      intro x
      have hsub : ∀ y ∈ ballFinset G x (k + 1),
          p G neighbors (k + 1) x y * h y =
            (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, p G neighbors k z y * h y := by
        intro y _
        rw [p_succ_left hreg neighbors k x y, mul_assoc, Finset.sum_mul]
      rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ z ∈ G.neighborFinset x,
          ∑ y ∈ ballFinset G x (k + 1), p G neighbors k z y * h y = ρ ^ k * h z := by
        intro z hz
        rw [← ih z]
        symm
        apply Finset.sum_subset
        · intro y hy
          rw [mem_ballFinset_iff_dist_le hc] at hy ⊢
          calc
            G.dist x y ≤ G.dist x z + G.dist z y := hc.dist_triangle
            _ ≤ 1 + k := Nat.add_le_add (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hz)).le hy
            _ = k + 1 := by omega
        · intro y _ hy
          rw [p_eq_zero_of_not_mem_ballFinset neighbors k z y hy, zero_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, mul_comm ((d : ℝ)⁻¹) (ρ ^ k),
        mul_assoc, hh_eig x]
      ring
  have hp_le : ∀ k : ℕ, p G neighbors k v v ≤ ρ ^ k := by
    intro k
    have h1 := hwalk_eig k v
    have hle : p G neighbors k v v * h v ≤ ∑ y ∈ ballFinset G v k, p G neighbors k v y * h y :=
      Finset.single_le_sum (f := fun y => p G neighbors k v y * h y)
        (fun y _ => mul_nonneg (p_nonneg _ _ _ _) (hh_pos y).le) (self_mem_ballFinset v k)
    rw [h1] at hle
    exact le_of_mul_le_mul_right hle (hh_pos v)
  have hE_bdd : ∀ n : ℕ, expectedIntersections G neighbors v n ≤ (1 / (1 - ρ)) ^ 2 := by
    intro n
    calc
      expectedIntersections G neighbors v n
          ≤ (∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v)) ^ 2 :=
            expectedIntersections_le_sq_sum_sqrt hreg neighbors v n
      _ ≤ (∑ i ∈ Finset.Icc 1 n, ρ ^ i) ^ 2 := by
            apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := hp_le (2 * i)
            rw [pow_mul'] at h1
            calc
              Real.sqrt (p G neighbors (2 * i) v v) ≤ Real.sqrt ((ρ ^ i) ^ 2) := Real.sqrt_le_sqrt h1
              _ = ρ ^ i := Real.sqrt_sq (pow_nonneg hρ_pos.le i)
      _ ≤ (1 / (1 - ρ)) ^ 2 := by
            apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg hρ_pos.le i)
            have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
              intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
            calc
              ∑ i ∈ Finset.Icc 1 n, ρ ^ i ≤ ∑ i ∈ Finset.range (n + 1), ρ ^ i :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg hρ_pos.le i
              _ = (1 - ρ ^ (n + 1)) / (1 - ρ) := by
                rw [geom_sum_eq (ne_of_lt hρ_lt_one)]
                have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hρ_lt_one)
                have hne2 : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hρ_lt_one)
                rw [div_eq_div_iff hne1 hne2]
                ring
              _ ≤ 1 / (1 - ρ) := by
                apply div_le_div_of_nonneg_right _ (sub_pos.mpr hρ_lt_one).le
                linarith [pow_nonneg hρ_pos.le (n + 1)]
  obtain ⟨c, α, hc_pos, hα_pos, hev⟩ := hint
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let B : ℝ := (1 / (1 - ρ)) ^ 2
  let n₀ : ℕ := max N (max 1 (Nat.ceil (((B / c) + 1) ^ (1 / α))))
  have hn_ge_N : N ≤ n₀ := le_max_left _ _
  have hn_ge_1 : 1 ≤ n₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : c * (n₀ : ℝ) ^ α ≤ B := (hN n₀ hn_ge_N).trans (hE_bdd n₀)
  have hbase_pos : 0 < B / c + 1 := by positivity
  have hn_ge_ceil : ((B / c + 1) ^ (1 / α)) ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have hpow : B / c + 1 ≤ (n₀ : ℝ) ^ α := by
    calc
      B / c + 1 = ((B / c + 1) ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one]
      _ ≤ (n₀ : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hn_ge_ceil hα_pos.le
  have h2 : B + c ≤ c * (n₀ : ℝ) ^ α := by
    have := mul_le_mul_of_nonneg_left hpow hc_pos.le
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos), mul_one] at this
    exact this
  linarith

end ModularAndMassTransport

section IsoperimetryAndNash

variable {V : Type} {G : SimpleGraph V} [G.LocallyFinite]

open Classical in
private noncomputable def geodesics (G : SimpleGraph V) [G.LocallyFinite] (x y : V) :
    Finset (Fin (G.dist x y + 1) → ballFinset G x (G.dist x y)) :=
  Finset.univ.filter (fun γ =>
    (γ 0 : V) = x ∧ (γ (Fin.last (G.dist x y)) : V) = y ∧
      ∀ i : Fin (G.dist x y), G.Adj (γ i.castSucc : V) (γ i.succ : V))

private theorem walk_to_geodesic (hc : G.Connected) (x y : V) :
    (geodesics G x y).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  let k := G.dist x y
  have hget_mem : ∀ i : Fin (k + 1), p.getVert i.val ∈ ballFinset G x k := by
    intro i
    rw [mem_ballFinset_iff_dist_le hc]
    have htake := G.dist_le (p.takeUntil (p.getVert i.val) (p.getVert_mem_support i.val))
    have hlen := Walk.length_takeUntil_le_length p (p.getVert_mem_support i.val)
    omega
  let γ : Fin (k + 1) → ballFinset G x k := fun i => ⟨p.getVert i.val, hget_mem i⟩
  refine ⟨γ, ?_⟩
  unfold geodesics
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · exact Walk.getVert_zero p
  · change p.getVert (G.dist x y) = y
    rw [← hp]
    exact Walk.getVert_length p
  · intro i
    change G.Adj (p.getVert i.val) (p.getVert (i.val + 1))
    exact Walk.adj_getVert_succ p (by omega)

open Classical in
private noncomputable def hitProb (G : SimpleGraph V) [G.LocallyFinite] (x y u : V) : ℝ :=
  (((geodesics G x y).filter (fun γ => ∃ i, (γ i : V) = u)).card : ℝ) /
    ((geodesics G x y).card : ℝ)

private theorem hitProb_nonneg (x y u : V) : 0 ≤ hitProb G x y u := by
  unfold hitProb; positivity

private theorem hitProb_eq_zero_of_not_mem_ballFinset (x y u : V)
    (hu : u ∉ ballFinset G x (G.dist x y)) : hitProb G x y u = 0 := by
  classical
  unfold hitProb
  have hemp : (geodesics G x y).filter (fun γ => ∃ i, (γ i : V) = u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro γ _ ⟨i, hi⟩
    exact hu (hi ▸ (γ i).property)
  simp [hemp]

private theorem hitProb_iso (hc : G.Connected) (e : G ≃g G) (x y u : V) :
    hitProb G (e x) (e y) (e u) = hitProb G x y u := by
  classical
  have hd : G.dist (e x) (e y) = G.dist x y := iso_dist hc e x y
  let mapB : ballFinset G x (G.dist x y) → ballFinset G (e x) (G.dist (e x) (e y)) :=
    fun z => ⟨e z.1, by
      rw [mem_ballFinset_iff_dist_le hc, hd, iso_dist hc e x z.1]
      exact (mem_ballFinset_iff_dist_le hc x z.1 (G.dist x y)).mp z.2⟩
  let mapG : (Fin (G.dist x y + 1) → ballFinset G x (G.dist x y)) →
      (Fin (G.dist (e x) (e y) + 1) → ballFinset G (e x) (G.dist (e x) (e y))) :=
    fun γ i => mapB (γ (i.cast (by rw [hd])))
  have hmapG_inj : Function.Injective mapG := by
    intro γ₁ γ₂ h
    funext i
    have hi := congrFun h (i.cast (by rw [hd]))
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hi)
  have himg : (geodesics G x y).image mapG = geodesics G (e x) (e y) := by
    ext η
    simp only [Finset.mem_image, geodesics, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, ⟨h0, hlast, hadj⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · change e (γ (Fin.cast _ 0)).1 = e x
        simpa [Fin.cast_zero] using congrArg e h0
      · change e (γ (Fin.cast _ (Fin.last _))).1 = e y
        simpa [Fin.cast_last] using congrArg e hlast
      · intro i
        change G.Adj (e (γ _).1) (e (γ _).1)
        exact e.map_rel_iff.mpr (hadj (i.cast (by rw [hd])))
    · rintro ⟨h0, hlast, hadj⟩
      let γ : Fin (G.dist x y + 1) → ballFinset G x (G.dist x y) :=
        fun i => ⟨e.symm (η (i.cast (by rw [hd]))).1, by
          rw [mem_ballFinset_iff_dist_le hc]
          have h1 := (mem_ballFinset_iff_dist_le hc (e x) (η (i.cast (by rw [hd]))).1 (G.dist (e x) (e y))).mp
            (η (i.cast (by rw [hd]))).2
          have h2 := iso_dist hc e x (e.symm (η (i.cast (by rw [hd]))).1)
          rw [e.apply_symm_apply] at h2
          omega⟩
      refine ⟨γ, ⟨?_, ?_, ?_⟩, ?_⟩
      · change e.symm (η (Fin.cast _ 0)).1 = x
        rw [Fin.cast_zero, h0]; exact e.symm_apply_apply x
      · change e.symm (η (Fin.cast _ (Fin.last _))).1 = y
        rw [Fin.cast_last, hlast]; exact e.symm_apply_apply y
      · intro i
        change G.Adj (e.symm (η _).1) (e.symm (η _).1)
        exact e.symm.map_rel_iff.mpr (hadj (i.cast (by rw [hd])))
      · funext i
        apply Subtype.ext
        change e (e.symm (η _).1) = (η i).1
        simp
  have himg_hit :
      ((geodesics G x y).filter (fun γ => ∃ i, (γ i : V) = u)).image mapG =
        (geodesics G (e x) (e y)).filter (fun η => ∃ i, (η i : V) = e u) := by
    ext η
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨γ, ⟨hγ, ⟨i, hi⟩⟩, rfl⟩
      refine ⟨himg ▸ Finset.mem_image_of_mem mapG hγ, ⟨i.cast (by rw [hd]), ?_⟩⟩
      change e (γ _).1 = e u
      simp [hi]
    · rintro ⟨hη, ⟨i, hi⟩⟩
      rw [← himg, Finset.mem_image] at hη
      obtain ⟨γ, hγ, rfl⟩ := hη
      refine ⟨γ, ⟨hγ, ⟨i.cast (by rw [hd]), ?_⟩⟩, rfl⟩
      exact e.injective hi
  unfold hitProb
  rw [← himg_hit, ← himg, Finset.card_image_of_injective _ hmapG_inj,
    Finset.card_image_of_injective _ hmapG_inj]

private theorem hitProb_sum_le (hc : G.Connected) (x y : V) :
    ∑ u ∈ ballFinset G x (G.dist x y), hitProb G x y u ≤ (G.dist x y : ℝ) + 1 := by
  classical
  unfold hitProb
  rw [← Finset.sum_div]
  have hne : (geodesics G x y).Nonempty := walk_to_geodesic hc x y
  have hpos : (0 : ℝ) < ((geodesics G x y).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [div_le_iff₀ hpos]
  have hsum_nat :
      ∑ u ∈ ballFinset G x (G.dist x y), ((geodesics G x y).filter (fun γ => ∃ i, (γ i : V) = u)).card
        ≤ (G.dist x y + 1) * (geodesics G x y).card := by
    simp_rw [Finset.card_filter]
    calc
      ∑ u ∈ ballFinset G x (G.dist x y),
          ∑ γ ∈ geodesics G x y, (if ∃ i, (γ i : V) = u then 1 else 0)
          = ∑ γ ∈ geodesics G x y,
              ∑ u ∈ ballFinset G x (G.dist x y), (if ∃ i, (γ i : V) = u then 1 else 0) :=
            Finset.sum_comm
      _ ≤ ∑ _γ ∈ geodesics G x y, (G.dist x y + 1) := by
            refine Finset.sum_le_sum fun γ _ => ?_
            rw [← Finset.card_filter]
            have hsub : (ballFinset G x (G.dist x y)).filter (fun u => ∃ i, (γ i : V) = u) ⊆
                Finset.univ.image (fun i : Fin (G.dist x y + 1) => (γ i : V)) := by
              intro u hu
              obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hu).2
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
            calc
              ((ballFinset G x (G.dist x y)).filter (fun u => ∃ i, (γ i : V) = u)).card
                  ≤ (Finset.univ.image (fun i : Fin (G.dist x y + 1) => (γ i : V))).card :=
                    Finset.card_le_card hsub
              _ ≤ (Finset.univ : Finset (Fin (G.dist x y + 1))).card := Finset.card_image_le
              _ = G.dist x y + 1 := by simp
      _ = (geodesics G x y).card * (G.dist x y + 1) := by simp
      _ = (G.dist x y + 1) * (geodesics G x y).card := Nat.mul_comm _ _
  exact_mod_cast hsum_nat

open Classical in
private noncomputable def innerBoundary (G : SimpleGraph V) [G.LocallyFinite] (A : Finset V) :
    Finset V :=
  A.filter (fun u => ∃ w : V, G.Adj u w ∧ w ∉ A)

private theorem one_le_sum_hitProb_innerBoundary (hc : G.Connected) (A : Finset V)
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    1 ≤ ∑ u ∈ innerBoundary G A, hitProb G x y u := by
  classical
  unfold hitProb
  rw [← Finset.sum_div]
  have hne : (geodesics G x y).Nonempty := walk_to_geodesic hc x y
  have hpos : (0 : ℝ) < ((geodesics G x y).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [le_div_iff₀ hpos, one_mul]
  have hhit : ∀ γ ∈ geodesics G x y, ∃ u ∈ innerBoundary G A, ∃ i, (γ i : V) = u := by
    intro γ hγ
    unfold geodesics at hγ
    rw [Finset.mem_filter] at hγ
    obtain ⟨_, h0, hlast, hadj⟩ := hγ
    let k := G.dist x y
    have hex_out : ∃ n : ℕ, ∃ hn : n < k + 1, (γ ⟨n, hn⟩ : V) ∉ A :=
      ⟨k, Nat.lt_succ_self k, by simpa [Fin.last] using hlast.symm ▸ hy⟩
    let n₀ := Nat.find hex_out
    have hn₀_spec := Nat.find_spec hex_out
    obtain ⟨hn₀_lt, hn₀_out⟩ := hn₀_spec
    have hn₀_pos : 0 < n₀ := by
      by_contra h0'
      have h0eq : n₀ = 0 := by omega
      have hfin : (⟨n₀, hn₀_lt⟩ : Fin (k + 1)) = 0 := Fin.ext h0eq
      have : (γ 0 : V) ∉ A := by rwa [← hfin]
      exact this (h0.symm ▸ hx)
    let m := n₀ - 1
    have hm_lt : m < k := by omega
    have hm_in : (γ ⟨m, by omega⟩ : V) ∈ A := by
      by_contra hnot
      have := Nat.find_min hex_out (show m < n₀ by omega)
      exact this ⟨by omega, hnot⟩
    have hm_adj : G.Adj (γ ⟨m, by omega⟩ : V) (γ ⟨n₀, hn₀_lt⟩ : V) := by
      have hcast1 : (⟨m, by omega⟩ : Fin (k + 1)) = (⟨m, hm_lt⟩ : Fin k).castSucc := rfl
      have hcast2 : (⟨n₀, hn₀_lt⟩ : Fin (k + 1)) = (⟨m, hm_lt⟩ : Fin k).succ :=
        Fin.ext (by dsimp [m]; omega)
      rw [hcast1, hcast2]
      exact hadj ⟨m, hm_lt⟩
    refine ⟨(γ ⟨m, by omega⟩ : V), ?_, ⟨⟨m, by omega⟩, rfl⟩⟩
    unfold innerBoundary
    exact Finset.mem_filter.mpr ⟨hm_in, ⟨(γ ⟨n₀, hn₀_lt⟩ : V), hm_adj, hn₀_out⟩⟩
  have hnat : (geodesics G x y).card ≤
      ∑ u ∈ innerBoundary G A, ((geodesics G x y).filter (fun γ => ∃ i, (γ i : V) = u)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      (geodesics G x y).card = ∑ _γ ∈ geodesics G x y, 1 := by simp
      _ ≤ ∑ γ ∈ geodesics G x y,
            ∑ u ∈ innerBoundary G A, (if ∃ i, (γ i : V) = u then 1 else 0) := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          obtain ⟨u, hu, hi⟩ := hhit γ hγ
          calc
            (1 : ℕ) = (if ∃ i, (γ i : V) = u then 1 else 0) := (if_pos hi).symm
            _ ≤ ∑ u' ∈ innerBoundary G A, (if ∃ i, (γ i : V) = u' then 1 else 0) :=
              Finset.single_le_sum (f := fun u' => if ∃ i, (γ i : V) = u' then 1 else 0)
                (fun _ _ => Nat.zero_le _) hu
  exact_mod_cast hnat

private theorem unimodular_isoperimetry (hc : G.Connected)
    (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (hunim : ∀ x y : V, (stabOrbit G x y).ncard = (stabOrbit G y x).ncard)
    (v : V) (A : Finset V) (r : ℕ) (hvol : 2 * A.card ≤ (ballFinset G v r).card) :
    (A.card : ℝ) / (2 * ((r : ℝ) + 1)) ≤ ((innerBoundary G A).card : ℝ) := by
  classical
  let m : V → V → ℝ := fun x u => ∑ y ∈ ballFinset G x r, hitProb G x y u
  have hm_iso : ∀ (e : G ≃g G) (x u : V), m (e x) (e u) = m x u := by
    intro e x u
    dsimp only [m]
    rw [← ballFinset_image_iso hc e x r, Finset.sum_image (fun a _ b _ h => e.injective h)]
    exact Finset.sum_congr rfl fun y _ => hitProb_iso hc e x y u
  have hball_eq : ∀ x : V, (ballFinset G x r).card = (ballFinset G v r).card := by
    intro x
    obtain ⟨e, rfl⟩ := ht v x
    exact ballFinset_card_eq_of_iso hc e v r
  have hm_out : ∀ x : V, ∑ u ∈ ballFinset G x r, m x u ≤ ((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ) := by
    intro x
    dsimp only [m]
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ ballFinset G x r, ∑ u ∈ ballFinset G x r, hitProb G x y u
          ≤ ∑ y ∈ ballFinset G x r, ((r : ℝ) + 1) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hdy : G.dist x y ≤ r := (mem_ballFinset_iff_dist_le hc x y r).mp hy
            have hsub : ballFinset G x (G.dist x y) ⊆ ballFinset G x r := ballFinset_mono hdy
            have heq : ∑ u ∈ ballFinset G x r, hitProb G x y u =
                ∑ u ∈ ballFinset G x (G.dist x y), hitProb G x y u := by
              symm
              exact Finset.sum_subset hsub fun u _ hu => hitProb_eq_zero_of_not_mem_ballFinset x y u hu
            rw [heq]
            have h1 := hitProb_sum_le hc x y
            have h2 : (G.dist x y : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hdy
            linarith
      _ = ((ballFinset G x r).card : ℝ) * ((r : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ) := by rw [hball_eq x]; ring
  have hm_in : ∀ u : V, ∑ x ∈ ballFinset G u r, m x u ≤ ((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ) := by
    intro u
    have hmt := weighted_mass_transport hc ht r m hm_iso u
    have hdelta1 : ∀ x : V, delta G x u = 1 := fun x => by
      unfold delta
      rw [hunim x u]
      exact div_self (ne_of_gt (Nat.cast_pos.mpr (stabOrbit_ncard_pos hc u x)))
    simp_rw [hdelta1, mul_one] at hmt
    rw [← hmt]
    exact hm_out u
  have hball_pos : (0 : ℝ) < ((ballFinset G v r).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, self_mem_ballFinset v r⟩)
  have hlower : (A.card : ℝ) * ((ballFinset G v r).card : ℝ) / 2 ≤
      ∑ x ∈ A, ∑ y ∈ (ballFinset G x r) \ A, ∑ u ∈ innerBoundary G A, hitProb G x y u := by
    calc
      (A.card : ℝ) * ((ballFinset G v r).card : ℝ) / 2
          = ∑ _x ∈ A, ((ballFinset G v r).card : ℝ) / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ A, (((ballFinset G x r) \ A).card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hcard : (ballFinset G x r).card ≤ ((ballFinset G x r) \ A).card + A.card := by
              have := Finset.card_sdiff_add_card_inter (ballFinset G x r) A
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := ballFinset G x r) (s₂ := A))
              omega
            rw [hball_eq x] at hcard
            have h1 : ((ballFinset G v r).card : ℝ) ≤ (((ballFinset G x r) \ A).card : ℝ) + (A.card : ℝ) := by
              exact_mod_cast hcard
            have h2 : 2 * (A.card : ℝ) ≤ ((ballFinset G v r).card : ℝ) := by exact_mod_cast hvol
            linarith
      _ = ∑ x ∈ A, ∑ _y ∈ (ballFinset G x r) \ A, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ A, ∑ y ∈ (ballFinset G x r) \ A, ∑ u ∈ innerBoundary G A, hitProb G x y u := by
            refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
            exact one_le_sum_hitProb_innerBoundary hc A hx (Finset.mem_sdiff.mp hy).2
  have hupper : ∑ x ∈ A, ∑ y ∈ (ballFinset G x r) \ A, ∑ u ∈ innerBoundary G A, hitProb G x y u ≤
      ((innerBoundary G A).card : ℝ) * (((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ)) := by
    calc
      ∑ x ∈ A, ∑ y ∈ (ballFinset G x r) \ A, ∑ u ∈ innerBoundary G A, hitProb G x y u
          ≤ ∑ x ∈ A, ∑ y ∈ ballFinset G x r, ∑ u ∈ innerBoundary G A, hitProb G x y u := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun y _ _ => Finset.sum_nonneg fun u _ => hitProb_nonneg x y u)
      _ = ∑ x ∈ A, ∑ u ∈ innerBoundary G A, m x u := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ u ∈ innerBoundary G A, ∑ x ∈ A, m x u := Finset.sum_comm
      _ ≤ ∑ u ∈ innerBoundary G A, ∑ x ∈ ballFinset G u r, m x u := by
            refine Finset.sum_le_sum fun u _ => ?_
            let I := A ∩ ballFinset G u r
            have hA : ∑ x ∈ A, m x u = ∑ x ∈ I, m x u := by
              symm
              apply Finset.sum_subset Finset.inter_subset_left
              intro x hx hnotI
              have hnotb : x ∉ ballFinset G u r := fun hb => hnotI (Finset.mem_inter.mpr ⟨hx, hb⟩)
              dsimp only [m]
              apply Finset.sum_eq_zero
              intro y hy
              apply hitProb_eq_zero_of_not_mem_ballFinset
              intro hub
              apply hnotb
              rw [mem_ballFinset_iff_dist_le hc, SimpleGraph.dist_comm]
              have h1 := (mem_ballFinset_iff_dist_le hc x u (G.dist x y)).mp hub
              have h2 := (mem_ballFinset_iff_dist_le hc x y r).mp hy
              omega
            rw [hA]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun x _ _ => Finset.sum_nonneg fun y _ => hitProb_nonneg x y u)
      _ ≤ ∑ _u ∈ innerBoundary G A, ((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ) :=
            Finset.sum_le_sum fun u _ => hm_in u
      _ = ((innerBoundary G A).card : ℝ) * (((r : ℝ) + 1) * ((ballFinset G v r).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb := hlower.trans hupper
  have hrpos : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hrpos]
  nlinarith

open Classical in
private theorem two_step_boundary_ge {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    (F U' : Finset V) (hU' : F.biUnion (fun x => ballFinset G x 2) ⊆ U') :
    let S := (F.biUnion (fun x => G.neighborFinset x) \ F).filter (fun w => G.neighborFinset w ⊆ F)
    ((innerBoundary G (F ∪ S)).card : ℝ) / ((d : ℝ) ^ 2) ≤
      ∑ x ∈ F, ∑ z ∈ U' \ F, p G neighbors 2 x z := by
  intro S
  set A := F ∪ S
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsub : innerBoundary G A ⊆ F := by
    intro u hu
    unfold innerBoundary at hu
    obtain ⟨huA, w, huw, hwA⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp huA with huF | huS
    · exact huF
    · exfalso
      have hsubF : G.neighborFinset u ⊆ F := (Finset.mem_filter.mp huS).2
      have hwF : w ∈ F := hsubF ((G.mem_neighborFinset u w).mpr huw)
      exact hwA (Finset.mem_union_left S hwF)
  have hpt : ∀ u ∈ innerBoundary G A,
      (1 : ℝ) / ((d : ℝ) ^ 2) ≤ ∑ z ∈ U' \ F, p G neighbors 2 u z := by
    intro u hu
    have huF : u ∈ F := hsub hu
    unfold innerBoundary at hu
    obtain ⟨_, y, huy, hyA⟩ := Finset.mem_filter.mp hu
    have hyF : y ∉ F := fun h => hyA (Finset.mem_union_left S h)
    have hyS : y ∉ S := fun h => hyA (Finset.mem_union_right F h)
    have hy_nbr : y ∈ F.biUnion (fun x => G.neighborFinset x) \ F :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huF, (G.mem_neighborFinset u y).mpr huy⟩, hyF⟩
    have hnot_sub : ¬ (G.neighborFinset y ⊆ F) := fun h =>
      hyS (Finset.mem_filter.mpr ⟨hy_nbr, h⟩)
    obtain ⟨z, hz_nbr, hzF⟩ := Finset.not_subset.mp hnot_sub
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz_nbr
    have hz_ball : z ∈ ballFinset G u 2 :=
      mem_ballFinset_of_adj (mem_ballFinset_of_adj (self_mem_ballFinset u 0) huy) hyz
    have hz_mem : z ∈ U' \ F :=
      Finset.mem_sdiff.mpr ⟨hU' (Finset.mem_biUnion.mpr ⟨u, huF, hz_ball⟩), hzF⟩
    have hp2 : (1 : ℝ) / ((d : ℝ) ^ 2) ≤ p G neighbors 2 u z := by
      rw [p_succ hreg neighbors 1 u z]
      have hy_in_z : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hyz.symm
      have hp1 : (d : ℝ)⁻¹ ≤ p G neighbors 1 u y := by
        rw [p_succ hreg neighbors 0 u y]
        have hu_in_y : u ∈ G.neighborFinset y := (G.mem_neighborFinset y u).mpr huy.symm
        have h1 : p G neighbors 0 u u ≤ ∑ w ∈ G.neighborFinset y, p G neighbors 0 u w :=
          Finset.single_le_sum (f := fun w => p G neighbors 0 u w)
            (fun w _ => p_nonneg _ _ _ _) hu_in_y
        rw [p_zero_self] at h1
        calc
          (d : ℝ)⁻¹ = (d : ℝ)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, p G neighbors 0 u w :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdpos.le)
      have hsum1 : p G neighbors 1 u y ≤ ∑ w ∈ G.neighborFinset z, p G neighbors 1 u w :=
        Finset.single_le_sum (f := fun w => p G neighbors 1 u w)
          (fun w _ => p_nonneg _ _ _ _) hy_in_z
      calc
        (1 : ℝ) / ((d : ℝ) ^ 2) = (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by field_simp [ne_of_gt hdpos]
        _ ≤ (d : ℝ)⁻¹ * p G neighbors 1 u y := mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr hdpos.le)
        _ ≤ (d : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset z, p G neighbors 1 u w :=
          mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hdpos.le)
    exact hp2.trans (Finset.single_le_sum (f := fun w => p G neighbors 2 u w)
      (fun w _ => p_nonneg _ _ _ _) hz_mem)
  calc
    ((innerBoundary G A).card : ℝ) / ((d : ℝ) ^ 2)
        = ∑ _u ∈ innerBoundary G A, (1 : ℝ) / ((d : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ innerBoundary G A, ∑ z ∈ U' \ F, p G neighbors 2 u z :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ x ∈ F, ∑ z ∈ U' \ F, p G neighbors 2 x z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => Finset.sum_nonneg fun z _ => p_nonneg _ _ _ _)

open Classical in
private theorem coarea_exists (U' : Finset V) (g : V → ℝ) (w : V → V → ℝ)
    (hw_symm : ∀ x y, w x y = w y x)
    (hg_nonneg : ∀ x, 0 ≤ g x) :
    ∃ (M : ℕ) (a : ℕ → ℝ) (F : ℕ → Finset V),
      (∀ j ∈ Finset.Icc 1 M, 0 ≤ a j) ∧
      (∀ j ∈ Finset.Icc 1 M, F j ⊆ U') ∧
      (∀ j ∈ Finset.Icc 1 M, ∀ x ∈ F j, 0 < g x) ∧
      (1 / 2 : ℝ) * ∑ x ∈ U', ∑ y ∈ U', w x y * |g x - g y| =
        ∑ j ∈ Finset.Icc 1 M, a j * ∑ x ∈ F j, ∑ y ∈ U' \ F j, w x y ∧
      ∑ x ∈ U', g x = ∑ j ∈ Finset.Icc 1 M, a j * ((F j).card : ℝ) := by
  let vals : List ℝ := ((U'.image g).filter (fun t => 0 < t)).sort
  let ts : ℕ → ℝ := fun j => if j = 0 then 0 else vals.getD (j - 1) 0
  have hsorted : vals.SortedLT :=
    Finset.sortedLT_sort ((U'.image g).filter (fun t => 0 < t))
  have hmem_vals : ∀ t : ℝ, t ∈ vals ↔ ∃ x ∈ U', g x = t ∧ 0 < t := by
    intro t
    simp only [vals, Finset.mem_sort, Finset.mem_filter, Finset.mem_image]
    tauto
  have hts_pos : ∀ j, 1 ≤ j → j ≤ vals.length → 0 < ts j := by
    intro j hj1 hj2
    have hne : j ≠ 0 := by omega
    simp only [ts, if_neg hne]
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hm : vals[j - 1] ∈ vals := List.getElem_mem (by omega)
    obtain ⟨_, _, _, hpos⟩ := (hmem_vals _).mp hm
    exact hpos
  have hts_mono : ∀ j₁ j₂, j₁ ≤ vals.length → j₂ ≤ vals.length → j₁ < j₂ → ts j₁ < ts j₂ := by
    intro j₁ j₂ h1 h2 hlt
    by_cases hz : j₁ = 0
    · subst hz
      simp only [ts, if_pos rfl]
      exact hts_pos j₂ (by omega) h2
    · simp only [ts, if_neg hz, if_neg (show j₂ ≠ 0 by omega)]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact hsorted.strictMono_get (show (⟨j₁ - 1, by omega⟩ : Fin vals.length) < ⟨j₂ - 1, by omega⟩ by
        simp [Fin.lt_def]; omega)
  have hg_rep : ∀ x ∈ U',
      g x = ∑ j ∈ Finset.Icc 1 vals.length,
        (ts j - ts (j - 1)) * (if ts j ≤ g x then (1 : ℝ) else 0) := by
    intro x hx
    rcases eq_or_lt_of_le (hg_nonneg x) with h0 | hpos
    · symm
      rw [← h0]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hlt : 0 < ts j := hts_pos j hj.1 hj.2
      simp [not_le.mpr hlt]
    · have hmem : g x ∈ vals := (hmem_vals (g x)).mpr ⟨x, hx, rfl, hpos⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      let k := idx + 1
      have hk_le : k ≤ vals.length := by omega
      have htk : ts k = g x := by
        simp only [ts, if_neg (show k ≠ 0 by omega), show k - 1 = idx by omega]
        rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
      have hterm : ∀ j ∈ Finset.Icc 1 vals.length,
          (ts j - ts (j - 1)) * (if ts j ≤ g x then (1 : ℝ) else 0) =
            if j ≤ k then ts j - ts (j - 1) else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        by_cases hjk : j ≤ k
        · have hle : ts j ≤ g x := by
            rw [← htk]
            rcases eq_or_lt_of_le hjk with rfl | hlt
            · exact le_rfl
            · exact (hts_mono j k hj.2 hk_le hlt).le
          simp [hjk, hle]
        · have hgt : g x < ts j := by
            rw [← htk]
            exact hts_mono k j hk_le hj.2 (by omega)
          simp [hjk, not_le.mpr hgt]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 vals.length).filter (· ≤ k) = Finset.Icc 1 k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      have htele : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (ts j - ts (j - 1)) = ts m - ts 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
          rw [Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [htele k, htk]
      simp [ts]
  have habs_rep : ∀ x ∈ U', ∀ y ∈ U',
      |g x - g y| = ∑ j ∈ Finset.Icc 1 vals.length,
        (ts j - ts (j - 1)) *
          ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
           (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0)) := by
    intro x hx y hy
    rcases le_total (g y) (g x) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      conv_lhs => rw [hg_rep x hx, hg_rep y hy]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : ts j ≤ g x <;> by_cases h2 : ts j ≤ g y
      · simp [h1, h2]
      · simp [h1, h2]
      · exact False.elim (h1 (h2.trans hle))
      · simp [h1, h2]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      conv_lhs => rw [hg_rep y hy, hg_rep x hx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : ts j ≤ g x <;> by_cases h2 : ts j ≤ g y
      · simp [h1, h2]
      · exact False.elim (h2 (h1.trans hle))
      · simp [h1, h2]
      · simp [h1, h2]
  refine ⟨vals.length, fun j => ts j - ts (j - 1), fun j => U'.filter (fun x => ts j ≤ g x),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hlt := hts_mono (j - 1) j (by omega) hj.2 (by omega)
    linarith
  · intro j _
    exact Finset.filter_subset _ _
  · intro j hj x hx
    rw [Finset.mem_Icc] at hj
    exact lt_of_lt_of_le (hts_pos j hj.1 hj.2) (Finset.mem_filter.mp hx).2
  · have h1 : ∑ x ∈ U', ∑ y ∈ U', w x y * |g x - g y| =
        ∑ j ∈ Finset.Icc 1 vals.length, (ts j - ts (j - 1)) *
          (∑ x ∈ U', ∑ y ∈ U', w x y *
            ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
             (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0))) := by
      calc
        ∑ x ∈ U', ∑ y ∈ U', w x y * |g x - g y|
            = ∑ x ∈ U', ∑ y ∈ U', ∑ j ∈ Finset.Icc 1 vals.length,
                (ts j - ts (j - 1)) * (w x y *
                  ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
                   (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0))) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
              rw [habs_rep x hx y hy, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ x ∈ U', ∑ j ∈ Finset.Icc 1 vals.length, ∑ y ∈ U',
              (ts j - ts (j - 1)) * (w x y *
                ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
                 (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0))) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ j ∈ Finset.Icc 1 vals.length, ∑ x ∈ U', ∑ y ∈ U',
              (ts j - ts (j - 1)) * (w x y *
                ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
                 (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0))) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [← Finset.mul_sum]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    set Fj := U'.filter (fun x => ts j ≤ g x)
    have hsplit : ∑ x ∈ U', ∑ y ∈ U', w x y *
          ((if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) +
           (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0)) =
        2 * ∑ x ∈ Fj, ∑ y ∈ U' \ Fj, w x y := by
      have ha : ∑ x ∈ U', ∑ y ∈ U',
            w x y * (if ts j ≤ g x ∧ ¬ ts j ≤ g y then (1 : ℝ) else 0) =
          ∑ x ∈ Fj, ∑ y ∈ U' \ Fj, w x y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hxj : ts j ≤ g x
        · simp only [if_pos hxj]
          have hsdiff : U' \ Fj = U'.filter (fun y => ¬ ts j ≤ g y) := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_filter, Fj]; tauto
          rw [hsdiff, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by by_cases hyj : ts j ≤ g y <;> simp [hxj, hyj]
        · simp only [if_neg hxj]
          apply Finset.sum_eq_zero
          intro y _; simp [hxj]
      have hb : ∑ x ∈ U', ∑ y ∈ U',
            w x y * (if ts j ≤ g y ∧ ¬ ts j ≤ g x then (1 : ℝ) else 0) =
          ∑ x ∈ Fj, ∑ y ∈ U' \ Fj, w x y := by
        rw [Finset.sum_comm, ← ha]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [hw_symm x y]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha, hb]; ring
    rw [hsplit]; ring
  · calc
      ∑ x ∈ U', g x = ∑ x ∈ U', ∑ j ∈ Finset.Icc 1 vals.length,
            (ts j - ts (j - 1)) * (if ts j ≤ g x then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hg_rep
      _ = ∑ j ∈ Finset.Icc 1 vals.length, ∑ x ∈ U',
            (ts j - ts (j - 1)) * (if ts j ≤ g x then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 vals.length, (ts j - ts (j - 1)) *
            ((U'.filter (fun x => ts j ≤ g x)).card : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, Finset.card_filter]
          push_cast
          refine congrArg ((ts j - ts (j - 1)) * ·) ?_
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

private theorem abs_max_sub_le (a b T : ℝ) :
    |max (a - T) 0 - max (b - T) 0| ≤ |a - b| := by
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : -(a - b) ≤ |a - b| := neg_le_abs _
  rw [abs_le]
  rcases le_total (a - T) 0 with ha | ha <;> rcases le_total (b - T) 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; constructor <;> linarith [abs_nonneg (a - b)]
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith [abs_nonneg (a - b)]
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith [abs_nonneg (a - b)]
  · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith

private theorem dirichlet_and_tv_upper {d : ℕ} (hc : G.Connected) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    (v : V) (m : ℕ) :
    let W := ballFinset G v (2 * m + 4)
    let f : V → ℝ := fun x => p G neighbors (2 * m) v x
    let s : ℝ := p G neighbors (4 * m) v v
    let g : V → ℝ := fun x => max (f x ^ 2 - (s / 2) ^ 2) 0
    let dirK : ℝ := (1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x - f y) ^ 2
    0 ≤ dirK ∧
    dirK ≤ s - p G neighbors (4 * (m + 1)) v v ∧
    (1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y| ≤
      Real.sqrt dirK * Real.sqrt (2 * s) := by
  classical
  intro W f s g dirK
  let U := ballFinset G v (2 * m)
  have hU_W : U ⊆ W := ballFinset_mono (by omega)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => p_nonneg _ _ _ _
  have hf_zero : ∀ x, x ∉ U → f x = 0 := fun x hx => p_eq_zero_of_not_mem_ballFinset neighbors (2 * m) v x hx
  have hxy_sub : ∀ x ∈ U, ballFinset G x 2 ⊆ W := by
    intro x hx z hz
    have h1 := (mem_ballFinset_iff_dist_le hc v x (2 * m)).mp hx
    have h2 := (mem_ballFinset_iff_dist_le hc x z 2).mp hz
    have htri := hc.dist_triangle (u := v) (v := x) (w := z)
    rw [mem_ballFinset_iff_dist_le hc]
    omega
  have hf_sq : ∑ x ∈ W, f x ^ 2 = s := by
    have h1 := p_even_eq_sum_sq hreg neighbors (2 * m) v
    rw [show 2 * (2 * m) = 4 * m by omega] at h1
    dsimp only [s, f]
    rw [← h1]
    symm
    exact Finset.sum_subset hU_W fun x _ hx => by
      rw [p_eq_zero_of_not_mem_ballFinset neighbors (2 * m) v x hx, zero_pow two_ne_zero]
  have hsum_x : ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f x ^ 2 = s := by
    rw [← hf_sq]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U
    · rw [← Finset.sum_mul, p_sum_superset neighbors (hxy_sub x hx), one_mul]
    · simp [hf_zero x hx]
  have hsum_y : ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f y ^ 2 = s := by
    rw [Finset.sum_comm, ← hsum_x]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [p_symm hreg neighbors 2 x y]
  have hcross : ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x * f y) =
      p G neighbors (4 * m + 2) v v := by
    calc
      ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x * f y)
          = ∑ x ∈ W, f x * ∑ y ∈ W, p G neighbors 2 x y * p G neighbors (2 * m) y v := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [f]; rw [p_symm hreg neighbors (2 * m) v y]; ring
      _ = ∑ x ∈ U, p G neighbors (2 * m) v x * p G neighbors (2 + 2 * m) x v := by
            rw [← Finset.sum_subset hU_W]
            · refine Finset.sum_congr rfl fun x hx => ?_
              rw [p_chapman_superset hreg neighbors (hxy_sub x hx)]
            · intro x _ hx; dsimp only [f]; rw [p_eq_zero_of_not_mem_ballFinset neighbors (2 * m) v x hx, zero_mul]
      _ = p G neighbors (2 * m + (2 + 2 * m)) v v := p_chapman hreg neighbors (2 * m) (2 + 2 * m) v v
      _ = p G neighbors (4 * m + 2) v v := by congr 1; omega
  have hdirK_eq : dirK = s - p G neighbors (4 * m + 2) v v := by
    dsimp only [dirK]
    have hexp : ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x - f y) ^ 2 =
        (∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f x ^ 2) +
        (∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f y ^ 2) -
        2 * (∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x * f y)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hexp, hsum_x, hsum_y, hcross]
    ring
  have hdirK_nn : 0 ≤ dirK := by
    dsimp only [dirK]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _))
  have hdirK_le : dirK ≤ s - p G neighbors (4 * (m + 1)) v v := by
    rw [hdirK_eq]
    have hmono := p_even_antitone_step hd hreg neighbors (2 * m + 1) v
    rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega,
        show 2 * (2 * m + 1 + 1) = 4 * (m + 1) by omega] at hmono
    linarith
  have hs_pos : 0 < s := by
    have := p_even_pos hreg neighbors (2 * m) v
    rwa [show 2 * (2 * m) = 4 * m by omega] at this
  refine ⟨hdirK_nn, hdirK_le, ?_⟩
  have hlip : ∀ x y : V, |g x - g y| ≤ |f x - f y| * (f x + f y) := by
    intro x y
    have h1 : |g x - g y| ≤ |f x ^ 2 - f y ^ 2| := abs_max_sub_le (f x ^ 2) (f y ^ 2) ((s / 2) ^ 2)
    have h2 : |f x ^ 2 - f y ^ 2| = |f x - f y| * (f x + f y) := by
      rw [show f x ^ 2 - f y ^ 2 = (f x - f y) * (f x + f y) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (hf_nn x) (hf_nn y))]
    exact h1.trans_eq h2
  have hsum_le : ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y| ≤
      ∑ p' ∈ W ×ˢ W,
        (Real.sqrt (p G neighbors 2 p'.1 p'.2) * |f p'.1 - f p'.2|) *
        (Real.sqrt (p G neighbors 2 p'.1 p'.2) * (f p'.1 + f p'.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hsq : Real.sqrt (p G neighbors 2 x y) * Real.sqrt (p G neighbors 2 x y) =
        p G neighbors 2 x y := Real.mul_self_sqrt (p_nonneg _ _ _ _)
    calc
      p G neighbors 2 x y * |g x - g y|
          ≤ p G neighbors 2 x y * (|f x - f y| * (f x + f y)) :=
            mul_le_mul_of_nonneg_left (hlip x y) (p_nonneg _ _ _ _)
      _ = (Real.sqrt (p G neighbors 2 x y) * |f x - f y|) *
          (Real.sqrt (p G neighbors 2 x y) * (f x + f y)) := by
            calc
              p G neighbors 2 x y * (|f x - f y| * (f x + f y))
                  = (Real.sqrt (p G neighbors 2 x y) * Real.sqrt (p G neighbors 2 x y)) *
                    (|f x - f y| * (f x + f y)) := by rw [hsq]
              _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (W ×ˢ W)
    (fun p' => Real.sqrt (p G neighbors 2 p'.1 p'.2) * |f p'.1 - f p'.2|)
    (fun p' => Real.sqrt (p G neighbors 2 p'.1 p'.2) * (f p'.1 + f p'.2))
  have hleft_sq : ∑ p' ∈ W ×ˢ W,
      (Real.sqrt (p G neighbors 2 p'.1 p'.2) * |f p'.1 - f p'.2|) ^ 2 = 2 * dirK := by
    rw [Finset.sum_product]
    dsimp only [dirK]
    rw [show 2 * ((1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x - f y) ^ 2) =
      ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x - f y) ^ 2 by ring]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (p_nonneg _ _ _ _), sq_abs]
  have hright_sq : ∑ p' ∈ W ×ˢ W,
      (Real.sqrt (p G neighbors 2 p'.1 p'.2) * (f p'.1 + f p'.2)) ^ 2 ≤ 4 * s := by
    rw [Finset.sum_product]
    calc
      ∑ x ∈ W, ∑ y ∈ W, (Real.sqrt (p G neighbors 2 x y) * (f x + f y)) ^ 2
          = ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x + f y) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [mul_pow, Real.sq_sqrt (p_nonneg _ _ _ _)]
      _ ≤ ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (2 * (f x ^ 2 + f y ^ 2)) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            apply mul_le_mul_of_nonneg_left _ (p_nonneg _ _ _ _)
            nlinarith [sq_nonneg (f x - f y)]
      _ = 2 * ((∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f x ^ 2) +
               (∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * f y ^ 2)) := by
            symm
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = 4 * s := by rw [hsum_x, hsum_y]; ring
  rw [hleft_sq] at hcs
  have hcs' : (∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y|) ^ 2 ≤
      (2 * dirK) * (4 * s) := by
    have hnn : 0 ≤ ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y| :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (p_nonneg _ _ _ _) (abs_nonneg _)
    exact (pow_le_pow_left₀ hnn hsum_le 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hright_sq (by linarith)))
  have hTV_sq : ((1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y|) ^ 2 ≤
      dirK * (2 * s) := by nlinarith
  have hTV_nn : 0 ≤ (1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (p_nonneg _ _ _ _) (abs_nonneg _))
  rw [← Real.sqrt_mul hdirK_nn]
  exact (Real.le_sqrt hTV_nn (mul_nonneg hdirK_nn (by linarith))).mpr hTV_sq

private theorem nash_step {d : ℕ} (hc : G.Connected) (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (hunim : ∀ x y : V, (stabOrbit G x y).ncard = (stabOrbit G y x).ncard)
    (v : V) (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    {D c₀ : ℝ} (hD : 2 < D) (hc₀ : 0 < c₀)
    (hvol : ∀ r : ℕ, 1 ≤ r → c₀ * (r : ℝ) ^ D ≤ ((ballFinset G v r).card : ℝ)) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ m : ℕ,
      c₃ * (p G neighbors (4 * m) v v) ^ (1 + 2 / D) ≤
        p G neighbors (4 * m) v v - p G neighbors (4 * (m + 1)) v v := by
  classical
  have hDpos : 0 < D := by linarith
  let Ciso : ℝ := (2 / c₀) ^ (1 / D) + 2
  have hCiso_pos : 0 < Ciso := by positivity
  let c₁ : ℝ := 1 / (2 * Ciso)
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := c₁ / ((d : ℝ) ^ 2)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc₂_pos : 0 < c₂ := by positivity
  have hiso : ∀ A : Finset V, A.Nonempty →
      c₁ * (A.card : ℝ) ^ (1 - 1 / D) ≤ ((innerBoundary G A).card : ℝ) := by
    intro A hAne
    have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
    have hAge1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hAne.card_pos
    let x_r : ℝ := (2 * (A.card : ℝ) / c₀) ^ (1 / D)
    have hxr_pos : 0 < x_r := Real.rpow_pos_of_pos (by positivity) _
    let r : ℕ := Nat.ceil x_r
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxr_pos).ne'
    have hxr_le_r : x_r ≤ (r : ℝ) := Nat.le_ceil x_r
    have hr_vol : 2 * A.card ≤ (ballFinset G v r).card := by
      have h1 : 2 * (A.card : ℝ) ≤ c₀ * (r : ℝ) ^ D := by
        have hpow : 2 * (A.card : ℝ) / c₀ ≤ (r : ℝ) ^ D := by
          calc
            2 * (A.card : ℝ) / c₀ = x_r ^ D := by
              dsimp only [x_r]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hDpos), Real.rpow_one]
            _ ≤ (r : ℝ) ^ D := Real.rpow_le_rpow hxr_pos.le hxr_le_r hDpos.le
        have := mul_le_mul_of_nonneg_left hpow hc₀.le
        rwa [mul_div_cancel₀ _ (ne_of_gt hc₀)] at this
      have h2 := h1.trans (hvol r hr1)
      exact_mod_cast h2
    have hr_upper : (r : ℝ) + 1 ≤ Ciso * (A.card : ℝ) ^ (1 / D) := by
      have hceil : (r : ℝ) < x_r + 1 := Nat.ceil_lt_add_one hxr_pos.le
      have hx_eq : x_r = (2 / c₀) ^ (1 / D) * (A.card : ℝ) ^ (1 / D) := by
        dsimp only [x_r]
        rw [show 2 * (A.card : ℝ) / c₀ = (2 / c₀) * (A.card : ℝ) by ring]
        exact Real.mul_rpow (by positivity) hApos.le
      have h1_le : (1 : ℝ) ≤ (A.card : ℝ) ^ (1 / D) :=
        Real.one_le_rpow hAge1 (by positivity)
      dsimp only [Ciso]
      nlinarith
    have hbound := unimodular_isoperimetry hc ht hunim v A r hr_vol
    have hpow_split : (A.card : ℝ) ^ (1 - 1 / D) = (A.card : ℝ) / (A.card : ℝ) ^ (1 / D) := by
      rw [Real.rpow_sub hApos, Real.rpow_one]
    calc
      c₁ * (A.card : ℝ) ^ (1 - 1 / D)
          = (A.card : ℝ) / (2 * (Ciso * (A.card : ℝ) ^ (1 / D))) := by
            dsimp only [c₁]; rw [hpow_split]; ring
      _ ≤ (A.card : ℝ) / (2 * ((r : ℝ) + 1)) := by
            apply div_le_div_of_nonneg_left hApos.le (by positivity)
            linarith
      _ ≤ ((innerBoundary G A).card : ℝ) := hbound
  let c₃ : ℝ := c₂ ^ 2 / (8 * (2 : ℝ) ^ (2 / D))
  have hc₃_pos : 0 < c₃ := by positivity
  refine ⟨c₃, hc₃_pos, fun m => ?_⟩
  let f : V → ℝ := fun x => p G neighbors (2 * m) v x
  let U : Finset V := ballFinset G v (2 * m)
  let W : Finset V := ballFinset G v (2 * m + 4)
  have hU_W : U ⊆ W := ballFinset_mono (by omega)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => p_nonneg _ _ _ _
  have hf_zero : ∀ x, x ∉ U → f x = 0 := fun x hx => p_eq_zero_of_not_mem_ballFinset neighbors (2 * m) v x hx
  have hf_sum1 : ∑ x ∈ W, f x = 1 := p_sum_superset neighbors hU_W
  set s : ℝ := p G neighbors (4 * m) v v
  have hs_pos : 0 < s := by
    have := p_even_pos hreg neighbors (2 * m) v
    rwa [show 2 * (2 * m) = 4 * m by omega] at this
  have hf_sq : ∑ x ∈ W, f x ^ 2 = s := by
    have h1 := p_even_eq_sum_sq hreg neighbors (2 * m) v
    rw [show 2 * (2 * m) = 4 * m by omega] at h1
    dsimp only [s, f]
    rw [← h1]
    symm
    exact Finset.sum_subset hU_W fun x _ hx => by
      rw [p_eq_zero_of_not_mem_ballFinset neighbors (2 * m) v x hx, zero_pow two_ne_zero]
  let T : ℝ := (s / 2) ^ 2
  let g : V → ℝ := fun x => max (f x ^ 2 - T) 0
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have hg_sum : s / 2 ≤ ∑ x ∈ W, g x := by
    have hpt : ∀ x ∈ W, f x ^ 2 - (s / 2) * f x ≤ g x := by
      intro x _
      dsimp only [g, T]
      by_cases hfx : f x ≤ s / 2
      · calc
          f x ^ 2 - s / 2 * f x ≤ 0 := by nlinarith [hf_nn x]
          _ ≤ max (f x ^ 2 - (s / 2) ^ 2) 0 := le_max_right _ _
      · calc
          f x ^ 2 - s / 2 * f x ≤ f x ^ 2 - (s / 2) ^ 2 := by nlinarith [hf_nn x]
          _ ≤ max (f x ^ 2 - (s / 2) ^ 2) 0 := le_max_left _ _
    calc
      s / 2 = s - (s / 2) * 1 := by ring
      _ = ∑ x ∈ W, f x ^ 2 - (s / 2) * ∑ x ∈ W, f x := by rw [hf_sq, hf_sum1]
      _ = ∑ x ∈ W, (f x ^ 2 - (s / 2) * f x) := by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ x ∈ W, g x := Finset.sum_le_sum hpt
  obtain ⟨hdirK_nn, hdirK_le, hTV_upper⟩ := dirichlet_and_tv_upper hc hd hreg neighbors v m
  set dirK : ℝ := (1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * (f x - f y) ^ 2
  set TV : ℝ := (1 / 2 : ℝ) * ∑ x ∈ W, ∑ y ∈ W, p G neighbors 2 x y * |g x - g y|
  obtain ⟨M, a, F, ha_nn, hF_sub, hF_pos, hco1, hco2⟩ :=
    coarea_exists W g (p G neighbors 2) (p_symm hreg neighbors 2) hg_nn
  have hTV_lower : c₂ * (s / 2) ^ (1 / D) * (s / 2) ≤ TV := by
    dsimp only [TV]
    rw [hco1]
    calc
      c₂ * (s / 2) ^ (1 / D) * (s / 2)
          ≤ c₂ * (s / 2) ^ (1 / D) * ∑ x ∈ W, g x :=
            mul_le_mul_of_nonneg_left hg_sum (by positivity)
      _ = ∑ j ∈ Finset.Icc 1 M, a j *
            (c₂ * (s / 2) ^ (1 / D) * ((F j).card : ℝ)) := by
            rw [hco2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 M, a j *
            ∑ x ∈ F j, ∑ y ∈ W \ F j, p G neighbors 2 x y := by
            refine Finset.sum_le_sum fun j hj => ?_
            apply mul_le_mul_of_nonneg_left _ (ha_nn j hj)
            set Fj := F j
            by_cases hFne : Fj.Nonempty
            · have hFj_U : Fj ⊆ U := by
                intro x hx
                by_contra hxU
                have hgx0 : g x = 0 := by
                  dsimp only [g, T]
                  rw [hf_zero x hxU, zero_pow two_ne_zero]
                  exact max_eq_right (by nlinarith)
                have hpos := hF_pos j hj x hx
                linarith
              have hFj_ball : Fj.biUnion (fun x => ballFinset G x 2) ⊆ W := by
                intro z hz
                obtain ⟨x, hxF, hzx⟩ := Finset.mem_biUnion.mp hz
                have hx := (mem_ballFinset_iff_dist_le hc v x (2 * m)).mp (hFj_U hxF)
                have hz2 := (mem_ballFinset_iff_dist_le hc x z 2).mp hzx
                have htri := hc.dist_triangle (u := v) (v := x) (w := z)
                rw [mem_ballFinset_iff_dist_le hc]
                omega
              have hMarkov : (Fj.card : ℝ) ≤ 2 / s := by
                have hgt : ∀ x ∈ Fj, s / 2 ≤ f x := by
                  intro x hx
                  have hgx : 0 < g x := hF_pos j hj x hx
                  have hfx2 : T < f x ^ 2 := by
                    by_contra hle
                    have : g x = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hle))
                    linarith
                  dsimp only [T] at hfx2
                  nlinarith [hf_nn x]
                have hsum_F : (Fj.card : ℝ) * (s / 2) ≤ 1 := by
                  calc
                    (Fj.card : ℝ) * (s / 2) = ∑ _x ∈ Fj, (s / 2) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ ∑ x ∈ Fj, f x := Finset.sum_le_sum hgt
                    _ ≤ ∑ x ∈ W, f x := Finset.sum_le_sum_of_subset_of_nonneg
                        (hF_sub j hj) (fun x _ _ => hf_nn x)
                    _ = 1 := hf_sum1
                rw [le_div_iff₀ hs_pos]
                linarith
              have hFpos : (0 : ℝ) < Fj.card := Nat.cast_pos.mpr hFne.card_pos
              have h2step := two_step_boundary_ge hd hreg neighbors Fj W hFj_ball
              set Sj := (Fj.biUnion (fun x => G.neighborFinset x) \ Fj).filter (fun w => G.neighborFinset w ⊆ Fj)
              have hAne : (Fj ∪ Sj).Nonempty := hFne.mono Finset.subset_union_left
              have hAcard : (Fj.card : ℝ) ≤ ((Fj ∪ Sj).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)
              have hisoA := hiso (Fj ∪ Sj) hAne
              have hpow_le : (Fj.card : ℝ) ^ (1 - 1 / D) ≤ ((Fj ∪ Sj).card : ℝ) ^ (1 - 1 / D) :=
                Real.rpow_le_rpow hFpos.le hAcard (by
                  have : 1 / D < 1 := (div_lt_one hDpos).mpr (by linarith)
                  linarith)
              have hpow_markov : (s / 2) ^ (1 / D) * (Fj.card : ℝ) ≤ (Fj.card : ℝ) ^ (1 - 1 / D) := by
                have h1 : (s / 2) ^ (1 / D) ≤ (Fj.card : ℝ) ^ (-(1 / D)) := by
                  rw [Real.rpow_neg hFpos.le, ← Real.inv_rpow hFpos.le]
                  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
                  rw [le_inv_comm₀ (by positivity) hFpos]
                  simpa [one_div] using hMarkov
                calc
                  (s / 2) ^ (1 / D) * (Fj.card : ℝ)
                      ≤ (Fj.card : ℝ) ^ (-(1 / D)) * (Fj.card : ℝ) :=
                        mul_le_mul_of_nonneg_right h1 hFpos.le
                  _ = (Fj.card : ℝ) ^ (1 - 1 / D) := by
                        conv_lhs => rhs; rw [← Real.rpow_one (Fj.card : ℝ)]
                        rw [← Real.rpow_add hFpos, show -(1 / D) + 1 = 1 - 1 / D by ring]
              calc
                c₂ * (s / 2) ^ (1 / D) * (Fj.card : ℝ)
                    = c₂ * ((s / 2) ^ (1 / D) * (Fj.card : ℝ)) := by ring
                _ ≤ c₂ * (Fj.card : ℝ) ^ (1 - 1 / D) :=
                      mul_le_mul_of_nonneg_left hpow_markov hc₂_pos.le
                _ ≤ c₂ * ((Fj ∪ Sj).card : ℝ) ^ (1 - 1 / D) :=
                      mul_le_mul_of_nonneg_left hpow_le hc₂_pos.le
                _ = (c₁ * ((Fj ∪ Sj).card : ℝ) ^ (1 - 1 / D)) / ((d : ℝ) ^ 2) := by
                      dsimp only [c₂]; ring
                _ ≤ ((innerBoundary G (Fj ∪ Sj)).card : ℝ) / ((d : ℝ) ^ 2) :=
                      div_le_div_of_nonneg_right hisoA (sq_nonneg _)
                _ ≤ ∑ x ∈ Fj, ∑ y ∈ W \ Fj, p G neighbors 2 x y := h2step
            · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
              simp
  have hcomb : c₂ * (s / 2) ^ (1 / D) * (s / 2) ≤ Real.sqrt dirK * Real.sqrt (2 * s) :=
    hTV_lower.trans hTV_upper
  have hsq : (c₂ * (s / 2) ^ (1 / D) * (s / 2)) ^ 2 ≤ dirK * (2 * s) := by
    have h1 := pow_le_pow_left₀ (by positivity) hcomb 2
    rw [mul_pow (Real.sqrt dirK), Real.sq_sqrt hdirK_nn, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hpow_alg : ((s / 2) ^ (1 / D)) ^ 2 * (s / 2) ^ 2 = s ^ (2 + 2 / D) / (4 * (2 : ℝ) ^ (2 / D)) := by
    rw [← Real.rpow_natCast ((s / 2) ^ (1 / D)) 2, ← Real.rpow_mul (by positivity)]
    rw [show (1 / D) * (2 : ℕ) = 2 / D by push_cast; ring]
    rw [Real.div_rpow hs_pos.le (by positivity), div_pow]
    rw [show s ^ (2 + 2 / D) = s ^ (2 / D) * s ^ (2 : ℕ) by
      rw [Real.rpow_add hs_pos, Real.rpow_two, mul_comm]]
    ring
  have hfinal : c₃ * s ^ (1 + 2 / D) ≤ dirK := by
    have hdiv : c₂ ^ 2 * (s ^ (2 + 2 / D) / (4 * (2 : ℝ) ^ (2 / D))) ≤ dirK * (2 * s) := by
      calc
        c₂ ^ 2 * (s ^ (2 + 2 / D) / (4 * (2 : ℝ) ^ (2 / D)))
            = (c₂ * (s / 2) ^ (1 / D) * (s / 2)) ^ 2 := by
              rw [← hpow_alg]; ring
        _ ≤ dirK * (2 * s) := hsq
    have hs_split : s ^ (2 + 2 / D) = s ^ (1 + 2 / D) * s := by
      rw [show (2 : ℝ) + 2 / D = (1 + 2 / D) + 1 by ring, Real.rpow_add hs_pos, Real.rpow_one]
    rw [hs_split] at hdiv
    have hdiv2 : c₃ * s ^ (1 + 2 / D) * (2 * s) ≤ dirK * (2 * s) := by
      have heq2 : c₃ * s ^ (1 + 2 / D) * (2 * s) =
          c₂ ^ 2 * (s ^ (1 + 2 / D) * s / (4 * (2 : ℝ) ^ (2 / D))) := by
        dsimp only [c₃]; ring
      rw [heq2]; exact hdiv
    exact le_of_mul_le_mul_right hdiv2 (by positivity)
  exact hfinal.trans hdirK_le

private theorem recurrence_decay {a : ℕ → ℝ} {q c₃ : ℝ}
    (hq : 0 < q) (hc₃ : 0 < c₃)
    (ha_pos : ∀ m, 0 < a m) (ha_le : ∀ m, a (m + 1) ≤ a m)
    (hstep : ∀ m, c₃ * (a m) ^ (1 + q) ≤ a m - a (m + 1)) :
    ∀ m : ℕ, 1 ≤ m → a m ≤ (q * c₃ * (m : ℝ)) ^ (-(1 / q)) := by
  have hb_step : ∀ m, (a m) ^ (-q) + q * c₃ ≤ (a (m + 1)) ^ (-q) := by
    intro m
    rcases eq_or_lt_of_le (ha_le m) with heq | hlt
    · exfalso
      have h1 := hstep m
      rw [heq, sub_self] at h1
      have hpos : 0 < c₃ * (a m) ^ (1 + q) := mul_pos hc₃ (Real.rpow_pos_of_pos (ha_pos m) _)
      linarith
    · have hcont : ContinuousOn (fun t : ℝ => t ^ (-q)) (Set.Icc (a (m + 1)) (a m)) := by
        intro t ht
        exact (Real.continuousAt_rpow_const t (-q) (Or.inl (ne_of_gt (lt_of_lt_of_le (ha_pos (m + 1)) ht.1)))).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (a (m + 1)) (a m),
          HasDerivAt (fun x : ℝ => x ^ (-q)) ((-q) * t ^ (-q - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans (ha_pos (m + 1)) ht.1)))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-q))
        (fun t => (-q) * t ^ (-q - 1)) hlt hcont hderiv
      have hξ_pos : 0 < ξ := lt_trans (ha_pos (m + 1)) hξ.1
      have hpow_le : (a m) ^ (-q - 1) ≤ ξ ^ (-q - 1) := by
        have hneg : -q - 1 = -(q + 1) := by ring
        rw [hneg, Real.rpow_neg (ha_pos m).le, Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
          (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
      have hdiff : (a (m + 1)) ^ (-q) - (a m) ^ (-q) =
          q * ξ ^ (-q - 1) * (a m - a (m + 1)) := by
        have hne : a m - a (m + 1) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        have := (eq_div_iff hne).mp hslope
        linarith
      have hlower : q * (a m) ^ (-q - 1) * (a m - a (m + 1)) ≤ (a (m + 1)) ^ (-q) - (a m) ^ (-q) := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hq.le) (sub_nonneg.mpr (ha_le m))
      have hcancel : (a m) ^ (-q - 1) * (a m) ^ (1 + q) = 1 := by
        rw [← Real.rpow_add (ha_pos m), show -q - 1 + (1 + q) = 0 by ring, Real.rpow_zero]
      have hprod : q * c₃ ≤ q * (a m) ^ (-q - 1) * (a m - a (m + 1)) := by
        have heq1 : q * c₃ = q * ((a m) ^ (-q - 1) * (c₃ * (a m) ^ (1 + q))) := by
          calc
            q * c₃ = q * c₃ * 1 := (mul_one _).symm
            _ = q * c₃ * ((a m) ^ (-q - 1) * (a m) ^ (1 + q)) := by rw [hcancel]
            _ = q * ((a m) ^ (-q - 1) * (c₃ * (a m) ^ (1 + q))) := by ring
        calc
          q * c₃ = q * ((a m) ^ (-q - 1) * (c₃ * (a m) ^ (1 + q))) := heq1
          _ ≤ q * ((a m) ^ (-q - 1) * (a m - a (m + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstep m) (Real.rpow_nonneg (ha_pos m).le _)) hq.le
          _ = q * (a m) ^ (-q - 1) * (a m - a (m + 1)) := by ring
      linarith
  have hb_ind : ∀ m : ℕ, (a 0) ^ (-q) + q * c₃ * (m : ℝ) ≤ (a m) ^ (-q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      linarith [hb_step m]
  intro m hm
  have hbm : q * c₃ * (m : ℝ) ≤ (a m) ^ (-q) := by
    have h0 : 0 < (a 0) ^ (-q) := Real.rpow_pos_of_pos (ha_pos 0) _
    linarith [hb_ind m]
  have hmpos : 0 < q * c₃ * (m : ℝ) := mul_pos (mul_pos hq hc₃) (Nat.cast_pos.mpr (by omega))
  have hpow := Real.rpow_le_rpow hmpos.le hbm (show 0 ≤ 1 / q by positivity)
  rw [← Real.rpow_mul (ha_pos m).le, show (-q) * (1 / q) = -1 by field_simp [ne_of_gt hq],
    Real.rpow_neg_one] at hpow
  rw [Real.rpow_neg hmpos.le]
  exact (le_inv_comm₀ (ha_pos m) (Real.rpow_pos_of_pos hmpos (1 / q))).mpr hpow

private theorem sum_rpow_le_telescope {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (β - 1) ≤ (1 / β) * (n : ℝ) ^ β := by
  have hpt : ∀ i : ℕ, 1 ≤ i →
      (i : ℝ) ^ (β - 1) ≤ (1 / β) * ((i : ℝ) ^ β - ((i - 1 : ℕ) : ℝ) ^ β) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow (ne_of_gt hβ0), sub_zero, mul_one]
      exact (le_div_iff₀ hβ0).mpr (by linarith)
    · have ha_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : ((i - 1 : ℕ) : ℝ) < (i : ℝ) := Nat.cast_lt.mpr (by omega)
      have hcont : ContinuousOn (fun t : ℝ => t ^ β) (Set.Icc ((i - 1 : ℕ) : ℝ) (i : ℝ)) := by
        intro t ht
        exact (Real.continuousAt_rpow_const t β (Or.inl (ne_of_gt (lt_of_lt_of_le ha_pos ht.1)))).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((i - 1 : ℕ) : ℝ) (i : ℝ),
          HasDerivAt (fun x : ℝ => x ^ β) (β * t ^ (β - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ha_pos ht.1)))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ β)
        (fun t => β * t ^ (β - 1)) hlt hcont hderiv
      have hξ_pos : 0 < ξ := lt_trans ha_pos hξ.1
      have hdiff1 : (i : ℝ) - ((i - 1 : ℕ) : ℝ) = 1 := by
        have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi
        linarith
      rw [hdiff1, div_one] at hslope
      have hpow_ge : (i : ℝ) ^ (β - 1) ≤ ξ ^ (β - 1) := by
        have hneg : β - 1 = -(1 - β) := by ring
        rw [hneg, Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
          (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
      rw [← hslope]
      calc
        (i : ℝ) ^ (β - 1) ≤ ξ ^ (β - 1) := hpow_ge
        _ = (1 / β) * (β * ξ ^ (β - 1)) := by field_simp [ne_of_gt hβ0]
  have htele : ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) ^ β - ((i - 1 : ℕ) : ℝ) ^ β) = (m : ℝ) ^ β := by
    intro m
    induction m with
    | zero => simp [Real.zero_rpow (ne_of_gt hβ0)]
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  calc
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (β - 1)
        ≤ ∑ i ∈ Finset.Icc 1 n, (1 / β) * ((i : ℝ) ^ β - ((i - 1 : ℕ) : ℝ) ^ β) :=
          Finset.sum_le_sum fun i hi => hpt i (Finset.mem_Icc.mp hi).1
    _ = (1 / β) * ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ β - ((i - 1 : ℕ) : ℝ) ^ β) := by
          rw [← Finset.mul_sum]
    _ = (1 / β) * (n : ℝ) ^ β := by rw [htele n]

private theorem subquartic_growth {d : ℕ} (hc : G.Connected) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (ht : ∀ x y : V, ∃ e : G ≃g G, e x = y)
    (hunim : ∀ x y : V, (stabOrbit G x y).ncard = (stabOrbit G y x).ncard)
    (v : V) (neighbors : ∀ x, (G.neighborFinset x).Nonempty)
    (hint : ∃ (c α : ℝ), 0 < c ∧ 0 < α ∧
      ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ expectedIntersections G neighbors v n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ r : ℕ, 1 ≤ r ∧
        ((ballFinset G v r).card : ℝ) < c₀ * (r : ℝ) ^ ((4 : ℝ) - δ) := by
  obtain ⟨c, α, hc_pos, hα_pos, hev⟩ := hint
  let δ : ℝ := min (1 / 2) α
  have hδ_pos : 0 < δ := lt_min (by positivity) hα_pos
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_α : δ ≤ α := min_le_right _ _
  refine ⟨δ, hδ_pos, ?_⟩
  intro c₀ hc₀
  by_contra hnot
  push Not at hnot
  let D : ℝ := 4 - δ
  have hD_gt2 : 2 < D := by dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  obtain ⟨c₃, hc₃_pos, hstep⟩ := nash_step hc hd hreg ht hunim v neighbors hD_gt2 hc₀ hnot
  let q : ℝ := 2 / D
  have hq_pos : 0 < q := by positivity
  have hdecay := recurrence_decay hq_pos hc₃_pos
    (fun m => by
      have := p_even_pos hreg neighbors (2 * m) v
      rwa [show 2 * (2 * m) = 4 * m by omega] at this)
    (fun m => by
      have := p_even_antitone hd hreg neighbors v (show 2 * m ≤ 2 * (m + 1) by omega)
      rwa [show 2 * (2 * m) = 4 * m by omega, show 2 * (2 * (m + 1)) = 4 * (m + 1) by omega] at this)
    hstep
  let K : ℝ := (q * c₃ / 3) ^ (-(D / 4))
  let C : ℝ := max 1 K
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsqrt_le : ∀ i : ℕ, 1 ≤ i →
      Real.sqrt (p G neighbors (2 * i) v v) ≤ C * (i : ℝ) ^ (-(D / 4)) := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have hp1 : p G neighbors 2 v v ≤ 1 := by
        have hsum := p_sum_ballFinset neighbors 2 v
        exact (Finset.single_le_sum (f := fun y => p G neighbors 2 v y)
          (fun y _ => p_nonneg _ _ _ _) (self_mem_ballFinset v 2)).trans_eq hsum
      calc
        Real.sqrt (p G neighbors 2 v v) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp1
        _ = 1 := Real.sqrt_one
        _ ≤ C := le_max_left _ _
    · let m : ℕ := i / 2
      have hm1 : 1 ≤ m := by omega
      have h2m_le : 2 * m ≤ i := by omega
      have hi_le_3m : (i : ℝ) ≤ 3 * (m : ℝ) := by
        have : i ≤ 3 * m := by omega
        exact_mod_cast this
      have h1 : p G neighbors (2 * i) v v ≤ p G neighbors (4 * m) v v := by
        have := p_even_antitone hd hreg neighbors v h2m_le
        rwa [show 2 * (2 * m) = 4 * m by omega] at this
      have h2 : p G neighbors (4 * m) v v ≤ (q * c₃ * (m : ℝ)) ^ (-(1 / q)) := hdecay m hm1
      have h3 : (q * c₃ * (m : ℝ)) ^ (-(1 / q)) ≤ ((q * c₃ / 3) * (i : ℝ)) ^ (-(D / 2)) := by
        have hq_inv : 1 / q = D / 2 := by dsimp only [q]; field_simp [ne_of_gt hD_pos]
        rw [hq_inv, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have : (q * c₃ / 3) * (i : ℝ) ≤ (q * c₃ / 3) * (3 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hi_le_3m (by positivity)
        linarith
      have h4 : Real.sqrt (((q * c₃ / 3) * (i : ℝ)) ^ (-(D / 2))) = K * (i : ℝ) ^ (-(D / 4)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        rw [show -(D / 2) * (1 / 2 : ℝ) = -(D / 4) by ring]
        rw [Real.mul_rpow (by positivity) (by positivity)]
      calc
        Real.sqrt (p G neighbors (2 * i) v v)
            ≤ Real.sqrt (((q * c₃ / 3) * (i : ℝ)) ^ (-(D / 2))) :=
              Real.sqrt_le_sqrt (h1.trans (h2.trans h3))
        _ = K * (i : ℝ) ^ (-(D / 4)) := h4
        _ ≤ C * (i : ℝ) ^ (-(D / 4)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  let β : ℝ := δ / 4
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by dsimp only [β]; linarith
  have hexp_eq : -(D / 4) = β - 1 := by dsimp only [D, β]; ring
  let B : ℝ := (C / β) ^ 2
  have hE_upper : ∀ n : ℕ, expectedIntersections G neighbors v n ≤ B * (n : ℝ) ^ (δ / 2) := by
    intro n
    have hsum : ∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v) ≤
        (C / β) * (n : ℝ) ^ β := by
      calc
        ∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v)
            ≤ ∑ i ∈ Finset.Icc 1 n, C * (i : ℝ) ^ (β - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [← hexp_eq]
              exact hsqrt_le i (Finset.mem_Icc.mp hi).1
        _ = C * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (β - 1) := by rw [← Finset.mul_sum]
        _ ≤ C * ((1 / β) * (n : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left (sum_rpow_le_telescope hβ0 hβ1 n) hC_pos.le
        _ = (C / β) * (n : ℝ) ^ β := by ring
    calc
      expectedIntersections G neighbors v n
          ≤ (∑ i ∈ Finset.Icc 1 n, Real.sqrt (p G neighbors (2 * i) v v)) ^ 2 :=
            expectedIntersections_le_sq_sum_sqrt hreg neighbors v n
      _ ≤ ((C / β) * (n : ℝ) ^ β) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) hsum 2
      _ = B * (n : ℝ) ^ (δ / 2) := by
            dsimp only [B, β]
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 4)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg n)]
            congr 2; push_cast; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let γ : ℝ := α - δ / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hB_nn : 0 ≤ B := sq_nonneg _
  let n₀ : ℕ := max N (max 1 (Nat.ceil ((B / c + 1) ^ (1 / γ))))
  have hn_ge_N : N ≤ n₀ := le_max_left _ _
  have hn_ge_1 : 1 ≤ n₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr (by omega)
  have h1 : c * (n₀ : ℝ) ^ α ≤ B * (n₀ : ℝ) ^ (δ / 2) := (hN n₀ hn_ge_N).trans (hE_upper n₀)
  have hbase_pos : 0 < B / c + 1 := by positivity
  have hn_ge_ceil : (B / c + 1) ^ (1 / γ) ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have hpow : B / c + 1 ≤ (n₀ : ℝ) ^ γ := by
    calc
      B / c + 1 = ((B / c + 1) ^ (1 / γ)) ^ γ := by
        rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (ne_of_gt hγ_pos), Real.rpow_one]
      _ ≤ (n₀ : ℝ) ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hn_ge_ceil hγ_pos.le
  have hmul : (B + c) * (n₀ : ℝ) ^ (δ / 2) ≤ c * (n₀ : ℝ) ^ α := by
    have h2 : B + c ≤ c * (n₀ : ℝ) ^ γ := by
      have := mul_le_mul_of_nonneg_left hpow hc_pos.le
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos), mul_one] at this
      exact this
    calc
      (B + c) * (n₀ : ℝ) ^ (δ / 2) ≤ (c * (n₀ : ℝ) ^ γ) * (n₀ : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le _)
      _ = c * (n₀ : ℝ) ^ α := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]
        congr 2; dsimp only [γ]; ring
  have hc_term : 0 < c * (n₀ : ℝ) ^ (δ / 2) := mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
  linarith

end IsoperimetryAndNash

end OMA.P_mo_510858_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_510858_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ d v neighbors hc hd h4 hreg ht hno hint
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl
    · exact OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.degree_ne_one hc hreg
    · exact OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.degree_ne_two hc hreg hno
  have hunim := OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.must_be_unimodular hc hd hreg ht v neighbors hint
  have hvol := OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.subquartic_growth hc hd hreg ht hunim v neighbors hint
  refine ⟨hd3, hunim, ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := hvol
  refine ⟨δ, hδ, fun c₀ hc₀ => ?_⟩
  obtain ⟨r, hr1, hlt⟩ := hsub c₀ hc₀
  refine ⟨r, hr1, ?_⟩
  have hset : ({x : V | G.dist v x ≤ r} : Set V) = (OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.ballFinset G v r : Set V) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      OMA.P_mo_510858_R1_H2_R1_H1_R1_H1.mem_ballFinset_iff_dist_le hc]
  rw [hset, Set.ncard_coe_finset]
  exact hlt
