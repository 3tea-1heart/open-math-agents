import OMAReductions.R_oeis_a329452_R1
import Mathlib

-- Reduction oeis-a329452.R1.H1.R2 of step oeis-a329452.R1.H1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A329452 (M. F. Hasler)
-- Credit: @Zihanbubu for the one-prime and zero-prime constructions,
-- the history invariant and the final index argument, adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a329452.R1.H1.R1.lean
-- Uses: #3102348. The empty old window obstruction is noted in #3094689.

/-!
A qualitative approach to extending a window with no old prime sums.
Two different parities or three different residues mod 3 leave a choice
of two entries that automatically excludes the third. If just two
residues mod 3 occur, prescribe the start of the pair modulo 3.

Only a window in one residue class mod 6 remains. In an arithmetic
progression, advance along a prime pair to the first composite. Otherwise
the span is at least 18 and a gap among primes in ONE class mod 6 suffices.
The three recurrence assertions below are assumptions.
-/

namespace OMA.R_oeis_a329452_R1_H1_R2

open OMA.S_oeis_a329452 Finset

/-- Unbounded prime pairs at even distances not divisible by three. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d % 2 = 0 → d % 3 ≠ 0 →
    ∀ B : ℕ, ∃ p ≥ B, p.Prime ∧ (p+d).Prime

/-- At multiples of six, ask for pairs in each possible class mod 3. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d % 6 = 0 → ∀ r : ℕ, 0 < r → r < 3 →
    ∀ B : ℕ, ∃ p ≥ B, p.Prime ∧ (p+d).Prime ∧ p % 3 = r

/-- A gap within a progression. Primes in the other class are allowed. -/
def H3 : Prop :=
  ∀ d : ℕ, 18 ≤ d → d % 6 = 0 → ∀ B : ℕ, ∃ p ≥ B,
    p.Prime ∧ (p+d).Prime ∧ ∀ i : ℕ, 0 < i → i < d → i % 6 = 0 → ¬ (p+i).Prime

lemma oddp {p : ℕ} (he : 2 < p) (hp : p.Prime) : p%2 = 1 := by
  exact hp.eq_two_or_odd.resolve_left (by omega)

lemma single (x y z B : ℕ) (e : x%2 ≠ y%2) (f : x%2 ≠ z%2) :
    ∃ k ≥ B, (k+x).Prime ∧ ¬ (k+y).Prime ∧ ¬ (k+z).Prime := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (B+x+3)
  have := oddp (by omega : 2 < p) hp
  refine ⟨p-x,by omega,by rwa [Nat.sub_add_cancel (by omega : x ≤ p)],?_,?_⟩
  · intro h
    have := oddp (by omega : 2 < p-x+y) h
    omega
  · intro h
    have := oddp (by omega : 2 < p-x+z) h
    omega

lemma none_new (x y z B : ℕ) :
    ∃ k ≥ B, ¬ (k+x).Prime ∧ ¬ (k+y).Prime ∧ ¬ (k+z).Prime := by
  let L := B+x+y+z+2
  let F := Nat.factorial L
  have fl : L ≤ F := Nat.self_le_factorial L
  have comp (d : ℕ) (hd : d+2 ≤ L) : ¬ (F+2+d).Prime := by
    apply Nat.not_prime_of_dvd_of_lt (m := d+2) _ (by omega) (by omega)
    rw [show F+2+d = F+(d+2) by omega]
    exact dvd_add (Nat.dvd_factorial (by omega) hd) (dvd_refl _)
  exact ⟨F+2,by unfold L at fl; omega,comp x (by unfold L;omega),
    comp y (by unfold L;omega),comp z (by unfold L;omega)⟩

/-- A prime pair can always be moved to the end of its run. -/
lemma end_pair (d p : ℕ) (hd : 0 < d) (hp : p.Prime) (hq : (p+d).Prime) :
    ∃ q ≥ p, q.Prime ∧ (q+d).Prime ∧ ¬ (q+d+d).Prime := by
  by_contra! h
  have go (i : ℕ) : (p+i*d).Prime ∧ (p+i*d+d).Prime := by
    induction i with
    | zero => simpa using And.intro hp hq
    | succ i ih =>
      rw [Nat.succ_mul, ← add_assoc]
      exact ⟨ih.2, h _ (Nat.le_add_right _ _) ih.1 ih.2⟩
  have hc := (go p).1
  exact Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_refl p) (dvd_mul_right p d))
    hp.one_lt (Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos hd)) hc

lemma mod_three (p : ℕ) (h : 3 < p) (hp : p.Prime) : p%3 ≠ 0 := by
  intro hz
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hz) (by decide) h hp

lemma even_pair (h₁ : H1) (h₂ : H2) (d B : ℕ) (hd : 0 < d) (he : d%2 = 0) :
    ∃ p ≥ B, p.Prime ∧ (p+d).Prime := by
  by_cases h : d%3 = 0
  · obtain ⟨p,hp,hq,hr,_⟩ := h₂ d hd (by omega) 1 (by decide) (by decide) B
    exact ⟨p,hp,hq,hr⟩
  exact h₁ d hd he h B

/-- Separate the third entry by parity or by residue modulo three. -/
lemma separate (h₁ : H1) (h₂ : H2) (x y z B : ℕ) (hxy : x < y)
    (par : x%2 = y%2) (away : x%2 ≠ z%2 ∨ (x%3 ≠ z%3 ∧ y%3 ≠ z%3)) :
    ∃ k ≥ B, (k+x).Prime ∧ (k+y).Prime ∧ ¬ (k+z).Prime := by
  by_cases h : x%2 = z%2 ∧ x%3 = y%3
  · have hn : x%3 ≠ z%3 := (away.resolve_left (not_not.mpr h.1)).1
    let r := (x+3-z%3)%3
    have hr : 0 < r := by unfold r; omega
    obtain ⟨p,hl,hp,hq,he⟩ := h₂ (y-x) (by omega) (by omega)
      r hr (by unfold r; omega) (B+x+4)
    refine ⟨p-x,by omega,by rwa [Nat.sub_add_cancel (by omega : x ≤ p)],
      by rwa [show p-x+y = p+(y-x) by omega],fun hh => ?_⟩
    have := mod_three _ (by omega : 3 < p-x+z) hh
    unfold r at he
    omega
  obtain ⟨p,hl,hp,hq⟩ := even_pair h₁ h₂ (y-x) (B+x+4) (by omega) (by omega)
  refine ⟨p-x,by omega,by rwa [Nat.sub_add_cancel (by omega : x ≤ p)],
    by rwa [show p-x+y = p+(y-x) by omega],fun hh => ?_⟩
  have hp2 := oddp (by omega : 2 < p) hp
  have hz2 := oddp (by omega : 2 < p-x+z) hh
  have hp3 := mod_three _ (by omega : 3 < p) hp
  have hq3 := mod_three _ (by omega : 3 < p+(y-x)) hq
  have hz3 := mod_three _ (by omega : 3 < p-x+z) hh
  have hxz : x%2 = z%2 := by omega
  have diff := away.resolve_left (not_not.mpr hxz)
  have hxy3 : x%3 ≠ y%3 := fun he => h ⟨hxz,he⟩
  have eq : p%3 = (p+(y-x))%3 ∨ p%3 = (p-x+z)%3 ∨
      (p+(y-x))%3 = (p-x+z)%3 := by omega
  rcases eq with e|e|e <;> omega

lemma two_sorted (h₁ : H1) (h₂ : H2) (h₃ : H3) (x y z B : ℕ)
    (l : x < y) (u : y < z) :
    ∃ k ≥ B, (if (k+x).Prime then 1 else 0) +
      (if (k+y).Prime then 1 else 0) + (if (k+z).Prime then 1 else 0) = 2 := by
  by_cases a : x%2 = y%2 ∧ (x%2 ≠ z%2 ∨ (x%3 ≠ z%3 ∧ y%3 ≠ z%3))
  · obtain ⟨k,h,p,q,r⟩ := separate h₁ h₂ x y z B l a.1 a.2
    exact ⟨k,h,by simp [p,q,r]⟩
  by_cases b : x%2 = z%2 ∧ (x%2 ≠ y%2 ∨ (x%3 ≠ y%3 ∧ z%3 ≠ y%3))
  · obtain ⟨k,h,p,q,r⟩ := separate h₁ h₂ x z y B (lt_trans l u) b.1 b.2
    exact ⟨k,h,by simp [p,q,r]⟩
  by_cases c : y%2 = z%2 ∧ (y%2 ≠ x%2 ∨ (y%3 ≠ x%3 ∧ z%3 ≠ x%3))
  · obtain ⟨k,h,p,q,r⟩ := separate h₁ h₂ y z x B u c.1 c.2
    exact ⟨k,h,by simp [p,q,r]⟩
  have par : x%2 = y%2 ∧ y%2 = z%2 := by omega
  have res : x%3 = y%3 ∧ y%3 = z%3 := by omega
  clear a b c
  have d₁ : (y-x)%6 = 0 := by omega
  have d₂ : (z-y)%6 = 0 := by omega
  by_cases e : y-x = z-y
  · obtain ⟨p,hp,p₁,p₂⟩ := even_pair h₁ h₂ (y-x) (B+x) (by omega) (by omega)
    obtain ⟨q,hq,q₁,q₂,q₃⟩ := end_pair (y-x) p (by omega) p₁ p₂
    refine ⟨q-x,by omega,?_⟩
    rw [show q-x+x = q by omega, show q-x+y = q+(y-x) by omega,
      show q-x+z = q+(y-x)+(y-x) by omega]
    simp [q₁,q₂,q₃]
  have span : 18 ≤ z-x := by omega
  obtain ⟨p,hp,p₁,p₂,gap⟩ := h₃ (z-x) span (by omega) (B+x)
  have miss := gap (y-x) (by omega) (by omega) d₁
  refine ⟨p-x,by omega,?_⟩
  rw [show p-x+x = p by omega, show p-x+y = p+(y-x) by omega,
    show p-x+z = p+(z-x) by omega]
  simp [p₁,p₂,miss]

lemma two_any (h₁ : H1) (h₂ : H2) (h₃ : H3) (x y z B : ℕ)
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ∃ k ≥ B, (if (k+x).Prime then 1 else 0) +
      (if (k+y).Prime then 1 else 0) + (if (k+z).Prime then 1 else 0) = 2 := by
  have orders : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases orders with h|h|h|h|h|h <;>
    simpa only [add_comm,add_assoc,add_left_comm] using two_sorted h₁ h₂ h₃ _ _ _ B h.1 h.2

lemma extendable (h₁ : H1) (h₂ : H2) (h₃ : H3) (x y z B : ℕ) (a : x ≠ y) (b : x ≠ z)
    (c : y ≠ z) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z ∨ x%2 ≠ y%2)
    (d : ℕ) (hd : d ≤ 2)
    (he : d = (if (x+y).Prime then 1 else 0) +
      (if (x+z).Prime then 1 else 0) + (if (y+z).Prime then 1 else 0)) :
    ∃ k ≥ B, d + (if (k+x).Prime then 1 else 0) +
      (if (k+y).Prime then 1 else 0) + (if (k+z).Prime then 1 else 0) = 2 := by
  interval_cases d
  · obtain ⟨k,hl,hk⟩ := two_any h₁ h₂ h₃ x y z B a b c
    exact ⟨k,hl,by omega⟩
  · by_cases e : x%2 = y%2
    · have f : x%2 ≠ z%2 := by
        intro f
        have n₁ : ¬ (x+y).Prime := fun h => by
          have := oddp (by omega : 2 < x+y) h
          omega
        have n₂ : ¬ (x+z).Prime := fun h => by
          have := oddp (by omega : 2 < x+z) h
          omega
        have n₃ : ¬ (y+z).Prime := fun h => by
          have := oddp (by omega : 2 < y+z) h
          omega
        simp [n₁,n₂,n₃] at he
      obtain ⟨k,h,p,q,r⟩ := single z x y B f.symm (by omega)
      exact ⟨k,h,by simp [p,q,r]⟩
    by_cases f : x%2 = z%2
    · obtain ⟨k,h,p,q,r⟩ := single y x z B (Ne.symm e) (by omega)
      exact ⟨k,h,by simp [p,q,r]⟩
    obtain ⟨k,h,p,q,r⟩ := single x y z B e f
    exact ⟨k,h,by simp [p,q,r]⟩
  · obtain ⟨k,h,p,q,r⟩ := none_new x y z B
    exact ⟨k,h,by simp [p,q,r]⟩

lemma score (l : List ℕ) (x : ℕ) :
    ((x::l).filter (fun t => decide t.Prime)).length =
    (if x.Prime then 1 else 0) + (l.filter (fun t => decide t.Prime)).length := by
  by_cases h : x.Prime <;> simp [h,add_comm]

lemma valid (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) :
    (terms n).Nodup ∧ 0 ∈ terms n ∧
      ∃ x y z l, terms n = x::y::z::l ∧ 0 < x ∧ 0 < y ∧ (0 < z ∨ x%2 ≠ y%2) ∧
        (if (x+y).Prime then 1 else 0) + (if (x+z).Prime then 1 else 0) +
          (if (y+z).Prime then 1 else 0) ≤ 2 := by
  induction n with
  | zero => exact ⟨by decide,by decide,2,1,0,[],rfl,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨nd,zero,x,y,z,l,el,hx,hy,hz,hd⟩ := ih
    rw [terms,el]
    rw [el] at nd zero
    let v := x::y::z::l
    let P := fun k : ℕ =>
      ([x+y,x+z,y+z,k+x,k+y,k+z].filter (fun s => decide s.Prime)).length = 2
    have s : {k : ℕ | k ∉ v ∧ P k}.Nonempty := by
      have dd := nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at dd
      obtain ⟨k,hl,hk⟩ := extendable h₁ h₂ h₃ x y z (v.toFinset.sup id + 1)
        dd.1.1 dd.1.2.1 dd.2.1.1 hx hy hz _ hd rfl
      refine ⟨k,?_,?_⟩
      · intro hm
        have : k ≤ v.toFinset.sup id := le_sup (f := id) (List.mem_toFinset.mpr hm)
        omega
      · unfold P
        simp only [score,List.filter_nil,List.length_nil]
        omega
    let w := OMA.S_oeis_a329452.next v
    have hw : w ∉ v ∧ P w := Nat.sInf_mem s
    have pos : 0 < w := by
      by_contra! hh
      exact hw.1 (show w ∈ v from (show w = 0 by omega).symm ▸ zero)
    refine ⟨List.nodup_cons.mpr ⟨hw.1,nd⟩, List.mem_cons.mpr (.inr zero),
       w,x,y,z::l,rfl,pos,hx,Or.inl hy,?_⟩
    have e := hw.2
    unfold P at e
    simp only [score,List.filter_nil,List.length_nil] at e
    omega

lemma len (n : ℕ) : (terms n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms,List.length_cons,ih]

lemma stable {i n : ℕ} (hi : i ≤ n) : a i = (terms n).reverse.getD i 0 := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [List.length_reverse,len];omega)]
    exact ih

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329452_R1.H1 := by
  intro h₁ h₂ h₃ i j e
  let n := i+j
  have hi : i ≤ n := by unfold n;omega
  have hj : j ≤ n := by unfold n;omega
  rw [stable hi,stable hj] at e
  have nd : (terms n).reverse.Nodup := List.nodup_reverse.mpr (valid h₁ h₂ h₃ n).1
  have u : i < (terms n).reverse.length := by rw [List.length_reverse,len];omega
  have v : j < (terms n).reverse.length := by rw [List.length_reverse,len];omega
  simp only [List.getD_eq_getElem _ _ u,List.getD_eq_getElem _ _ v] at e
  have eq : (⟨i,u⟩ : Fin (terms n).reverse.length) = ⟨j,v⟩ :=
    List.nodup_iff_injective_getElem.mp nd e
  exact congrArg Fin.val eq

end OMA.R_oeis_a329452_R1_H1_R2
