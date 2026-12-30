import OMAReductions.R_extremal_square_free_four_letters_R3

-- Reduction extremal-square-free-four-letters.R3.H1.R1 of step extremal-square-free-four-letters.R3.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372816
-- The witness calculation and suffix recursion adapt neighbors and fill by @djinyus.

namespace OMA.R_extremal_square_free_four_letters_R3_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R3
  (common_block adjacent_diff no_equal_shift capacity final_slot neighbors)
open Classical

-- C g counts distinct blocked letters. A double is a gap with C g = 2.
-- In both remaining cases the interval starts with a double, and j is
-- the next double. Neither hypothesis asks about a preceding gap.
def H1 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ l b : ℕ, 2 ≤ l → l < b → b+2 ≤ w.length →
    let C : ℕ → ℕ := fun g =>
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
          (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    ∀ j, l < j → j < b → C l = 2 → C j = 2 → (∀ i, l < i → i < j → C i ≤ 1) →
      w[l]? = w[j]? → (∑ i ∈ Finset.Ico l b, C i) + l ≠ b

def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ l b : ℕ, 2 ≤ l → l < b → b+2 ≤ w.length →
    let C : ℕ → ℕ := fun g =>
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
          (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    ∀ j, l < j → j < b → C l = 2 → C j = 2 → (∀ i, l < i → i < j → C i ≤ 1) →
      w[l]? ≠ w[j]? → (∑ i ∈ Finset.Ico l b, C i) + l ≠ b

-- The two copies of B begin at the gap and just after the marked letter.
lemma mark {w : List (Fin 4)} {g b : ℕ} (c : Fin 4)
    (h : ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t) :
    ∃ p, g < p ∧ p ≤ b ∧ w[p]? = some c ∧ w[g]? = w[p+1]? := by
  obtain ⟨s,A,B,t,hb,eg,le,e⟩ := h
  let p := (s ++ A ++ B ++ A).length
  have hp : w[p]? = some c := by
    rw [e,List.append_assoc _ (c::B) t,List.getElem?_append_right (le_refl p)]
    change ((c :: B) ++ t)[p-p]? = some c
    simp
  have hB := List.length_pos_iff.mpr hb
  have hd : p = g+B.length+A.length := by simp only [p,List.length_append,eg]
  refine ⟨p, by omega, le, hp, ?_⟩
  apply common_block (s:=s++A) (u:=s++A++B++A++[c]) (X:=B)
    (t:=A ++ c::B ++ t) (v:=t)
  all_goals first | (simp [e,List.append_assoc]; done) | (simp [p,eg] <;> omega)

lemma cover : ∀ u v x y : Fin 4, u ≠ v → u ≠ x → v ≠ x → u ≠ y → v ≠ y →
    x ≠ y → ∀ z : Fin 4, z = u ∨ z = v ∨ z = x ∨ z = y := by decide

lemma missing : ∀ d e : Fin 4, ∃ x y : Fin 4,
    x ≠ y ∧ x ≠ d ∧ x ≠ e ∧ y ≠ d ∧ y ≠ e := by decide

-- The last occurrence of each letter absent from the final two positions
-- is a gap with no blocked letter.
lemma last_zeros (w : List (Fin 4)) (a b : ℕ) (hb : b+2 ≤ w.length) (C : ℕ → ℕ)
    (later : ∀ g, 0 < C g → ∃ p, g < p ∧ p ≤ b ∧ w[g]? = w[p+1]?)
    (all : ∀ z : Fin 4, ∃ i, a+1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z) :
    ∃ i j, a+1 ≤ i ∧ i < b ∧ a+1 ≤ j ∧ j < b ∧ i ≠ j ∧ C i = 0 ∧ C j = 0 := by
  let d := w[b]'(by omega)
  let e := w[b+1]'(by omega)
  have hd : w[b]? = some d := List.getElem?_eq_getElem (by omega)
  have he : w[b+1]? = some e := List.getElem?_eq_getElem (by omega)
  have last (z : Fin 4) (h : z ≠ d) (h' : z ≠ e) :
      ∃ i, a+1 ≤ i ∧ i < b ∧ w[i]? = some z ∧ C i = 0 := by
    let F := (Finset.Icc (a+1) (b+1)).filter fun i => w[i]? = some z
    obtain ⟨k,hk,hk',ez⟩ := all z
    have ne : F.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hk'⟩,ez⟩⟩
    let i := F.max' ne
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp (show i ∈ F from F.max'_mem ne)
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hm
    have nd : i ≠ b := fun eq => h (Option.some.inj (hi.symm.trans (by rw [eq,hd])))
    have ne' : i ≠ b+1 := fun eq => h' (Option.some.inj (hi.symm.trans (by rw [eq,he])))
    refine ⟨i,lo,by omega,hi,?_⟩
    by_contra hn
    obtain ⟨p,lt,le,ep⟩ := later i (by omega)
    have mem : p+1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,ep.symm.trans hi⟩
    have : p+1 ≤ i := Finset.le_max' F _ mem
    omega
  obtain ⟨x,y,xy,xd,xe,yd,ye⟩ := missing d e
  obtain ⟨i,lo,up,hi,zi⟩ := last x xd xe
  obtain ⟨j,lo',up',hj,zj⟩ := last y yd ye
  refine ⟨i,j,lo,up,lo',up',?_,zi,zj⟩
  rintro rfl
  exact xy (Option.some.inj (hi.symm.trans hj))

-- With two zeros, a single double could never bring the sum up to the length.
lemma next_double (C : ℕ → ℕ) (l b : ℕ) (lt : l < b)
    (cap : ∀ k, l < k → k < b → C k ≤ 2)
    (sum : (∑ i ∈ Finset.Ico l b, C i) + l = b) (first : C l = 2)
    (zeros : ∃ i j, l ≤ i ∧ i < b ∧ l ≤ j ∧ j < b ∧ i ≠ j ∧ C i = 0 ∧ C j = 0) :
    ∃ j, l < j ∧ j < b ∧ C j = 2 ∧ ∀ i, l < i → i < j → C i ≤ 1 := by
  let I := Finset.Ico (l+1) b
  let D := I.filter fun i => C i = 2
  have ne : D.Nonempty := by
    by_contra empty
    obtain ⟨i,j,li,ib,lj,jb,ij,zi,zj⟩ := zeros
    have ni : i ≠ l := by
      intro eq
      rw [eq,first] at zi
      contradiction
    have nj : j ≠ l := by
      intro eq
      rw [eq,first] at zj
      contradiction
    have hi : i ∈ I := Finset.mem_Ico.mpr ⟨by omega,ib⟩
    have hj : j ∈ I.erase i := Finset.mem_erase.mpr
      ⟨ij.symm, Finset.mem_Ico.mpr ⟨by omega,jb⟩⟩
    have bd : ∑ k ∈ (I.erase i).erase j, C k ≤ ((I.erase i).erase j).card := by
      calc
        _ ≤ ∑ _k ∈ (I.erase i).erase j, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro k hk
          have mem : k ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
          obtain ⟨lo,up⟩ := Finset.mem_Ico.mp mem
          have hc := cap k lo up
          have hne : C k ≠ 2 := fun h => empty ⟨k,Finset.mem_filter.mpr ⟨mem,h⟩⟩
          omega
        _ = _ := by simp
    have size : I.card = b-(l+1) := by simp [I, Nat.card_Ico]
    have pos := Finset.card_pos.mpr (show (I.erase i).Nonempty from ⟨j,hj⟩)
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi] at bd
    rw [Finset.card_erase_of_mem hi] at pos
    rw [Finset.sum_eq_sum_Ico_succ_bot lt] at sum
    change C l + (∑ i ∈ I, C i) + l = b at sum
    have e₁ := Finset.add_sum_erase I C hi
    have e₂ := Finset.add_sum_erase (I.erase i) C hj
    omega
  let j := D.min' ne
  obtain ⟨mem,e⟩ := Finset.mem_filter.mp (show j ∈ D from D.min'_mem ne)
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp mem
  refine ⟨j,lo,hi,e,?_⟩
  intro i li ij
  have hc := cap i li (by omega)
  by_contra h
  have mi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨li,by omega⟩,by omega⟩
  have : j ≤ i := Finset.min'_le D _ mi
  omega

-- Simultaneously bound each suffix sum and prove the preceding gap empty
-- when that sum attains the bound. The step only needs to test doubles.
lemma descend (b : ℕ) (C : ℕ → ℕ) (cap : ∀ a, 1 ≤ a → a < b → C a ≤ 2)
    (base : ∀ a, b = a+1 → C a ≤ 1)
    (short : ∀ a, 1 ≤ a → b = a+2 → C (a+1) = 1 → C a = 0)
    (step : ∀ a, 1 ≤ a → a+1 < b → (∑ i ∈ Finset.Ico (a+1) b, C i) + (a+1) = b →
      C (a+1) = 2 → C a = 0)
    (a : ℕ) (ha : 1 ≤ a) (lt : a < b) :
    (∑ i ∈ Finset.Ico a b, C i) + a ≤ b ∧
    (a+1 < b → (∑ i ∈ Finset.Ico (a+1) b, C i) + (a+1) = b → C a = 0) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot lt]
  by_cases h : a+1 < b
  · obtain ⟨ub,prev⟩ := descend b C cap base short step (a+1) (by omega) h
    have barrier (sum : (∑ i ∈ Finset.Ico (a+1) b, C i) + (a+1) = b) : C a = 0 := by
      have split := sum
      rw [Finset.sum_eq_sum_Ico_succ_bot h] at split
      by_cases long : a+2 < b
      · have ub' := (descend b C cap base short step (a+1+1) (by omega) long).1
        have hc := cap (a+1) (by omega) h
        apply step a ha h sum
        by_contra hn
        have zero := prev long (by omega)
        omega
      · have eq : b = a+2 := by omega
        rw [show a+1+1 = b by omega,Finset.Ico_self,Finset.sum_empty] at split
        exact short a ha eq (by omega)
    have ca := cap a ha lt
    refine ⟨?_,fun _ => barrier⟩
    by_cases eq : (∑ i ∈ Finset.Ico (a+1) b, C i) + (a+1) = b
    · have := barrier eq
      omega
    · omega
  · have eq : b = a+1 := by omega
    have bd := base a eq
    rw [eq,Finset.Ico_self,Finset.sum_empty]
    exact ⟨by omega,by omega⟩
termination_by b-a

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R3.H1 := by
  intro h₁ h₂ w hw a₀ b ha₀ lt₀ hb _ _
  let S := fun g : ℕ => (Finset.univ : Finset (Fin 4)).filter (fun c =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ g = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)
  let C : ℕ → ℕ := fun g => (S g).card
  have cap (g : ℕ) (hg : 1 ≤ g) (ht : g < b) : C g ≤ 2 := capacity hw g b hg ht hb
  have later (g : ℕ) (hg : 0 < C g) : ∃ p, g < p ∧ p ≤ b ∧ w[g]? = w[p+1]? := by
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (S g).card from hg)
    obtain ⟨p,lt,le,_,e⟩ := mark c (Finset.mem_filter.mp hc).2
    exact ⟨p,lt,le,e⟩
  have short (a : ℕ) (_ : 1 ≤ a) (eq : b = a+2) (one : C (a+1) = 1) : C a = 0 := by
    have e : w[a+1]? = w[a+3]? := (final_slot w (a+1) b eq).2 one
    by_contra hn
    obtain ⟨p,lt,le,ep⟩ := later a (by omega)
    rcases show p = a+1 ∨ p = a+2 by omega with rfl | rfl
    · apply no_equal_shift hw a 2 (by decide) (by omega)
      intro t ht
      rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · exact ep
      · exact e
    · exact adjacent_diff hw a (by omega) (ep.trans e.symm)
  have step (a : ℕ) (ha : 1 ≤ a) (lt : a+1 < b)
      (sum : (∑ i ∈ Finset.Ico (a+1) b, C i) + (a+1) = b)
      (two : C (a+1) = 2) : C a = 0 := by
    by_contra hn
    -- A positive preceding gap repeats u. The first double supplies the
    -- two letters other than u and v, so all four occur in [a+1,b+1].
    let u := w[a]'(by omega)
    let v := w[a+1]'(by omega)
    have hu : w[a]? = some u := List.getElem?_eq_getElem (by omega)
    have hv : w[a+1]? = some v := List.getElem?_eq_getElem (by omega)
    have uv : u ≠ v := by
      intro he
      apply adjacent_diff hw a (by omega)
      rw [hu,hv,he]
    obtain ⟨p,lp,up,ep⟩ := later a (by omega)
    obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp (show (S (a+1)).card = 2 from two)
    have other (z : Fin 4) (hz : z ∈ S (a+1)) :
        u ≠ z ∧ v ≠ z ∧ ∃ i, a+1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z := by
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨hu',hv'⟩ := neighbors hw (a+1) b (by omega) z h
      obtain ⟨i,li,ui,ei,_⟩ := mark z h
      refine ⟨?_,?_,i,by omega,by omega,ei⟩
      · intro eq
        apply hu'
        rw [Nat.add_sub_cancel,hu,eq]
      · intro eq
        apply hv'
        rw [hv,eq]
    obtain ⟨ux,vx,hx⟩ := other x (by rw [pair]; simp)
    obtain ⟨uy,vy,hy⟩ := other y (by rw [pair]; simp)
    have all (z : Fin 4) : ∃ i, a+1 ≤ i ∧ i ≤ b+1 ∧ w[i]? = some z := by
      rcases cover u v x y uv ux vx uy vy xy z with rfl | rfl | rfl | rfl
      · exact ⟨p+1,by omega,by omega,ep.symm.trans hu⟩
      · exact ⟨a+1,le_rfl,by omega,hv⟩
      · exact hx
      · exact hy
    obtain ⟨j,lj,jb,dj,thin⟩ := next_double C (a+1) b lt
      (fun k lk kb => cap k (by omega) kb) sum two (last_zeros w a b hb C later all)
    by_cases same : w[a+1]? = w[j]?
    · exact h₁ w hw (a+1) b (by omega) lt hb j lj jb two dj thin same sum
    · exact h₂ w hw (a+1) b (by omega) lt hb j lj jb two dj thin same sum
  change (∑ i ∈ Finset.Ico (a₀+1) b, C i) + a₀ + 1 = b → C a₀ = 0
  rw [Nat.add_assoc]
  exact (descend b C cap (fun g eq => (final_slot w g b eq).1) short step a₀ ha₀
    (by omega)).2 lt₀

end OMA.R_extremal_square_free_four_letters_R3_H1_R1
