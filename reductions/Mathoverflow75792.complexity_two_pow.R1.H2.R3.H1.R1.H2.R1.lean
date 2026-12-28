import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1

-- Reduction Mathoverflow75792.complexity_two_pow.R1.H2.R3.H1.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R1.H2.R3.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1

/-!
Two small offsets in an expression for a Mersenne number.

Descend through multiplication nodes on both sides of the product. Since
1 and 3 form a subgroup modulo 8, on one side we can force the first
addition reached to give 5 or 7 modulo 8. Combine the remaining factors
into z, allowing cost zero only for an empty product.

Write the exposed sums as a+x and d+y with a<x and d<y. If the starting
expression is too cheap, the costs i and k of the two smaller summands
satisfy 8*(i+k+2) < n. Indeed, 2^n is at most 5*x*y*z and the cubic
bound of the ancestor reduction controls (x*y*z)^3. The numerical gap
used below holds for all n at least 300.

When the second sum is 3 we can charge exactly three ones and restrict
to even n. Otherwise both exposed sums are at least 5. The two tests
only concern expressions within the indicated offset budgets.

The bound cube_bound comes from the imported reduction
Mathoverflow75792.complexity_two_pow.R1.H2.R3.
-/

open Mathoverflow75792

private lemma expose {P : ℕ → Prop} (unit : ¬ P 1)
    (splitP : ∀ u v, P (u*v) → P u ∨ P v)
    {m k : ℕ} (h : Reachable m k) (hp : P m) :
    ∃ a x z i j e : ℕ, 1 ≤ a ∧ a ≤ x ∧ P (a+x) ∧ m = (a+x)*z ∧
      i+j+e ≤ k ∧ Reachable a i ∧ Reachable x j ∧
      (Reachable z e ∨ (z = 1 ∧ e = 0)) := by
  induction h with
  | one => exact (unit hp).elim
  | @add u v b c hu hv =>
    obtain ⟨u',_,he,_⟩ := hu.dec
    obtain ⟨v',_,hf,_⟩ := hv.dec
    rcases le_total u v with hle | hle
    · exact ⟨u,v,1,b,c,0,by omega,hle,hp,by simp,by omega,hu,hv,.inr ⟨rfl,rfl⟩⟩
    · rw [add_comm] at hp
      exact ⟨v,u,1,c,b,0,by omega,hle,hp,by simp [add_comm],by omega,hv,hu,.inr ⟨rfl,rfl⟩⟩
  | @mul u v b c hu hv iu iv =>
    rcases splitP u v hp with hx | hx
    · obtain ⟨a,x,z,i,j,e,ha,hl,hp',eq,cost,ra,rx,rz⟩ := iu hx
      refine ⟨a,x,z*v,i,j,e+c,ha,hl,hp',by rw [eq,mul_assoc],by omega,ra,rx,.inl ?_⟩
      rcases rz with h | ⟨rfl,rfl⟩
      · exact h.mul hv
      · simpa using hv
    · obtain ⟨a,x,z,i,j,e,ha,hl,hp',eq,cost,ra,rx,rz⟩ := iv hx
      refine ⟨a,x,z*u,i,j,e+b,ha,hl,hp',by rw [mul_comm u,eq,mul_assoc],by omega,ra,rx,.inl ?_⟩
      rcases rz with h | ⟨rfl,rfl⟩
      · exact h.mul hu
      · simpa using hu

private lemma gap {n : ℕ} (hn : 300 ≤ n) :
    125^8 * (9^8)^n < (3*8^8)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ (9^8), pow_succ (3*8^8), ← mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by decide)

private lemma avoid {u v : ℕ} (h : (u*v)%8 ≠ 1 ∧ (u*v)%8 ≠ 3) :
    (u%8 ≠ 1 ∧ u%8 ≠ 3) ∨ (v%8 ≠ 1 ∧ v%8 ≠ 3) := by
  rw [Nat.mul_mod] at h
  by_contra! bad
  have hu : u%8 = 1 ∨ u%8 = 3 := by omega
  have hv : v%8 = 1 ∨ v%8 = 3 := by omega
  rcases hu with h₁|h₁ <;> rcases hv with h₂|h₂ <;> simp [h₁,h₂] at h

private lemma pow_mod_three (n : ℕ) : 2^n % 3 = if n%2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma pack {z w e f : ℕ}
    (h : Reachable z e ∨ (z=1 ∧ e=0)) (g : Reachable w f ∨ (w=1 ∧ f=0)) :
    Reachable (z*w) (e+f) ∨ (z*w=1 ∧ e+f=0) := by
  rcases h with h|⟨rfl,rfl⟩
  · rcases g with g|⟨rfl,rfl⟩
    · exact .inl (h.mul g)
    · exact .inl (by simpa using h)
  · simpa using g

private lemma small {n a x d y z s j l e : ℕ} (hn : 300 < n)
    (ax : a ≤ x) (dy : d ≤ y) (eq : 1+(a+x)*(d+y)*z = 2^n)
    (rx : Reachable x j) (ry : Reachable y l) (rz : Reachable z e ∨ (z=1 ∧ e=0))
    (cost : s+j+l+e ≤ 2*n) : 8*s < n := by
  have hz : 0 < z ∧ z^3 ≤ 3^e := by
    rcases rz with h|⟨rfl,rfl⟩
    · obtain ⟨t,_,ht,_⟩ := h.dec
      exact ⟨by omega, OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3.cube_bound h⟩
    · decide
  have hx := OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3.cube_bound rx
  have hy := OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3.cube_bound ry
  have pos : 1 ≤ x*y*z := by
    obtain ⟨t,_,ht,_⟩ := rx.dec
    obtain ⟨w,_,hw,_⟩ := ry.dec
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hz.1)
  have le : 2^n ≤ 5*(x*y*z) := by
    have h := Nat.mul_le_mul_right z (Nat.mul_le_mul (show a+x ≤ 2*x by omega)
      (show d+y ≤ 2*y by omega))
    rw [show 2*x*(2*y)*z = 4*(x*y*z) by ring] at h
    omega
  have bound : (x*y*z)^3 ≤ 3^(j+l+e) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz.2
  have low : 8^n ≤ 125*3^(j+l+e) := by
    calc
      _ = (2^n)^3 := by rw [← pow_mul, mul_comm n, pow_mul]; rfl
      _ ≤ (5*(x*y*z))^3 := Nat.pow_le_pow_left le 3
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ bound
  have step : 3^s * 8^n ≤ 125*9^n := by
    calc
      _ ≤ 3^s * (125*3^(j+l+e)) := Nat.mul_le_mul_left _ low
      _ = 125*3^(s+(j+l+e)) := by rw [pow_add]; ring
      _ ≤ 125*3^(2*n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega))
      _ = _ := by rw [pow_mul]; rfl
  by_contra! h
  apply (gap (Nat.le_of_lt hn)).not_ge
  calc
    _ = 3^n * (8^n)^8 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 8]
    _ ≤ (3^s)^8 * (8^n)^8 := by
      rw [← pow_mul 3 s 8]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega))
    _ = (3^s * 8^n)^8 := (mul_pow _ _ _).symm
    _ ≤ (125*9^n)^8 := Nat.pow_le_pow_left step 8
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n]

def H1 : Prop :=
  ∀ n a x z i j e : ℕ, 300 < n → n%2 = 0 → 1 ≤ a → a < x →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 1+(a+x)*3*z = 2^n →
    8*(i+3) < n → Reachable a i → Reachable x j →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 4+i+j+e

def H2 : Prop :=
  ∀ n a x d y z i j k l e : ℕ, 300 < n → 1 ≤ a → a < x → 1 ≤ d → d < y →
    ((a+x)%8 = 5 ∨ (a+x)%8 = 7) → 5 ≤ d+y → 1+(a+x)*(d+y)*z = 2^n →
    8*(i+k+2) < n → Reachable a i → Reachable x j → Reachable d k → Reachable y l →
    (Reachable z e ∨ (z=1 ∧ e=0)) → 2*n ≤ 1+i+j+k+l+e

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1.H2 := by
  intro h₁ h₂ n u v b c hn h₃ hu huv heq ru rv
  have pow8 : 2^n % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 2^3 ∣ 2^n from pow_dvd_pow 2 h₃)
  have aux : ∀ U V B C : ℕ, 2 ≤ V → 1+U*V = 2^n → Reachable U B → Reachable V C →
      (U%8 ≠ 1 ∧ U%8 ≠ 3) → 2*n ≤ 1+B+C := by
    intro U V B C hv eq rU rV good
    by_contra! cost
    obtain ⟨a,x,t,i,j,f,ha,hax,hs,eqU,cU,ra,rx,rt⟩ :=
      expose (P := fun m => m%8 ≠ 1 ∧ m%8 ≠ 3) (by decide) (fun _ _ => avoid) rU good
    obtain ⟨d,y,w,k,l,g,hd,hdy,_,eqV,cV,rd,ry,rw'⟩ :=
      expose (P := fun m => m ≠ 1) (by decide) (by
        intro m r h
        by_contra! he
        exact h (by simp [he.1,he.2])) rV (by omega)
    have rz := pack rt rw'
    have eq' : 1+(a+x)*(d+y)*(t*w) = 2^n := by rw [← eq, eqU, eqV]; ring
    have odd : (a+x)%2 = 1 ∧ (d+y)%2 = 1 := by
      have hh : ((a+x)*(d+y)*(t*w))%2 = 1 := by omega
      rw [Nat.mul_mod, Nat.mul_mod (a+x)] at hh
      rcases Nat.mod_two_eq_zero_or_one (a+x) with h|h
      · simp [h] at hh
      rcases Nat.mod_two_eq_zero_or_one (d+y) with h'|h'
      · simp [h'] at hh
      exact ⟨h,h'⟩
    have res : (a+x)%8 = 5 ∨ (a+x)%8 = 7 := by omega
    have cheap := small (s := i+k+2) hn hax hdy eq' rx ry rz (by omega)
    by_cases hr : d+y = 3
    · rw [hr] at eq'
      have even : n%2 = 0 := by
        have m := pow_mod_three n
        rw [← eq', mul_right_comm (a+x) 3, Nat.add_mul_mod_self_right] at m
        split at m <;> omega
      have kl : 3 ≤ k+l := by
        have h := OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3.cube_bound (rd.add ry)
        rw [hr] at h
        by_contra! hlt
        have := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show k+l ≤ 2 by omega)
        omega
      obtain ⟨_,k',_,hk⟩ := rd.dec
      have := h₁ n a x (t*w) i j (f+g) hn even ha (by omega) res eq' (by omega) ra rx rz
      omega
    · have := h₂ n a x d y (t*w) i j k l (f+g) hn ha (by omega) hd (by omega) res
        (by omega) eq' cheap ra rx rd ry rz
      omega
  rcases avoid (u := u) (v := v) (by omega) with h|h
  · exact aux u v b c (by omega) heq ru rv h
  · rw [mul_comm] at heq
    have := aux v u c b hu heq rv ru h
    omega

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R3_H1_R1_H2_R1
