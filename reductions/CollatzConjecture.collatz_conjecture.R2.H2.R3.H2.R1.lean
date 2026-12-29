import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3

/- Transfer an escaping orbit to its least positive common-tail seed.
The minimum is eligible under the original stopping/coalescence sieve and
cannot have actual descent (including near-gap cases) or a smaller merger. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1
open CollatzConjecture
open CollatzRatioWindow
open OMA.R_CollatzConjecture_collatz_conjecture_R2

private theorem advance {x y i j : ℕ}
    (h : collatzStep^[i] x=collatzStep^[j] y) (d : ℕ) :
    collatzStep^[i+d] x=collatzStep^[j+d] y := by
  calc
    collatzStep^[i+d] x = collatzStep^[d] (collatzStep^[i] x) := by
      rw [Nat.add_comm i d,Function.iterate_add_apply]
    _ = collatzStep^[d] (collatzStep^[j] y) := congrArg (collatzStep^[d]) h
    _ = collatzStep^[j+d] y := by rw [Nat.add_comm j d,Function.iterate_add_apply]

private theorem sharesTrans {x y z : ℕ} (hxy : (∃ i j : ℕ, collatzStep^[i] x=collatzStep^[j] y)) (hyz : (∃ i j : ℕ, collatzStep^[i] y=collatzStep^[j] z)) :
    (∃ i j : ℕ, collatzStep^[i] x=collatzStep^[j] z) := by
  obtain ⟨i,j,h⟩ := hxy
  obtain ⟨k,l,g⟩ := hyz
  have hh := advance h k
  have gg := advance g j
  rw [Nat.add_comm k j] at gg
  exact ⟨i+k,l+j,hh.trans gg⟩

private theorem sharesInjective {x y : ℕ} (h : (∃ i j : ℕ, collatzStep^[i] x=collatzStep^[j] y))
    (hinj : Function.Injective (fun i : ℕ => collatzStep^[i] y)) :
    Function.Injective (fun i : ℕ => collatzStep^[i] x) := by
  obtain ⟨a,b,hab⟩ := h
  intro i j he
  have left := advance hab i
  have right := advance hab j
  have mid := advance he a
  rw [Nat.add_comm i a,Nat.add_comm j a] at mid
  have hin := hinj (left.symm.trans (mid.trans right))
  exact Nat.add_left_cancel hin

/-- The least member of an escaping common-tail class inherits injectivity
and the exact residue conditions of the original reduction. -/
private theorem minimalEligible (m : ℕ) (hmpos : 0 < m)
    (hinj : Function.Injective (fun i : ℕ => collatzStep^[i] m))
    (hmin : ∀ u : ℕ, 0 < u → (∃ i j : ℕ, collatzStep^[i] u=collatzStep^[j] m) → m ≤ u) :
    1000 ≤ m ∧
      (m%32=7 ∨ m%32=15 ∨ m%32=27 ∨ m%32=31) ∧ m%3≠2 ∧
      (∀ i : ℕ, 1000 ≤ collatzStep^[i] m) := by
  have hhigh : 1000 ≤ m := by
    by_contra! hsmall
    obtain ⟨t,ht⟩ := small_reaches_one hmpos hsmall
    have hcycle : collatzStep^[t+3] m=collatzStep^[t] m := by
      rw [Nat.add_comm t 3,Function.iterate_add_apply,ht]
      decide
    have hbad := hinj hcycle
    omega
  have hf (t : ℕ) : m ≤ collatzStep^[t] m := by
    apply hmin _ (iterate_pos hmpos t)
    exact ⟨0,t,by simp⟩
  have htwo : m%2≠0 := fun h => (not_lt_of_ge (hf 1)) (descent_even (by omega) h)
  have hfour : m%4≠1 := fun h => (not_lt_of_ge (hf 3)) (descent_mod4_1 (by omega) h)
  have hsixteen : m%16≠3 := fun h => (not_lt_of_ge (hf 6)) (descent_mod16_3 h)
  have h32a : m%32≠11 := fun h => (not_lt_of_ge (hf 8)) (descent_mod32_11 h)
  have h32b : m%32≠23 := fun h => (not_lt_of_ge (hf 8)) (descent_mod32_23 h)
  have hthree : m%3≠2 := by
    intro h
    have hsix : m%6=5 := by omega
    obtain ⟨u,hup,hlt,heq,_,_⟩ := coalesce_mod6_5 hsix
    exact (not_lt_of_ge (hmin u hup ⟨2,0,by simpa using heq⟩)) hlt
  exact ⟨hhigh,by omega,hthree,fun i => hhigh.trans (hf i)⟩

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=1 →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3.H2 := by
  intro h1 h2 n hn _h32 _h3 _hh hinj _he
  classical
  let hex : ∃ u : ℕ, 0 < u ∧ (∃ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n) := ⟨n,by omega,0,0,rfl⟩
  let m := Nat.find hex
  have hm : 0 < m ∧ (∃ i j : ℕ, collatzStep^[i] m=collatzStep^[j] n) := Nat.find_spec hex
  have hmin (u : ℕ) (hu : 0 < u) (hs : (∃ i j : ℕ, collatzStep^[i] u=collatzStep^[j] m)) : m ≤ u :=
    Nat.find_min' hex ⟨hu,sharesTrans hs hm.2⟩
  have hinjm := sharesInjective hm.2 hinj
  obtain ⟨h1000,h32,h3,hhigh⟩ := minimalEligible m hm.1 hinjm hmin
  have he := injective_orbit_escapes hinjm
  have hguard (u : ℕ) (hu : 0 < u) (i j : ℕ)
      (h : collatzStep^[i] u=collatzStep^[j] m) : m ≤ u :=
    hmin u hu ⟨i,j,h⟩
  have hratio : ∃ k : ℕ,
      3001^((Finset.range k).filter (fun i => collatzStep^[i] m%2=1)).card <
        2^((Finset.range k).filter (fun i => collatzStep^[i] m%2=0)).card *
          1000^((Finset.range k).filter (fun i => collatzStep^[i] m%2=1)).card := by
    by_cases hzero : m%3=0
    · exact h1 m h1000 h32 hzero hhigh hinjm he hguard
    · exact h2 m h1000 h32 (by omega) hhigh hinjm he hguard
  obtain ⟨k,hk⟩ := hratio
  obtain ⟨t,ht⟩ := descent_of_ratio h1000 hk
  have hle := hmin (collatzStep^[t] m) (iterate_pos hm.1 t) ⟨0,t,by simp⟩
  exact False.elim ((not_lt_of_ge hle) ht)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1
