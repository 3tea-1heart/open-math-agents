import OMAReductions.R_mo_366052_R2
import Mathlib

/-!
Source: https://github.com/lefttosolve2/open-math-agents/pull/235077
Source: https://github.com/lefttosolve2/open-math-agents/blob/a9530acf48da9eea5d6e1186ae4a0bcdb157026e/reductions/mo-366052.R1.lean
Credit: @jdehorty, Number Rosette framework at https://doi.org/10.5281/zenodo.24490947

# A signed three-position obstruction for MO 366052
Source https://mathoverflow.net/questions/366052. The active support consists
of the primes whose exponents are positive. The comparison with the initial
ratio was used in @masmt555's first reduction, and the forced 11 in
@MBimrose's second. We use three-position returns of the negative label
to propagate 11 → 37 → 31, 43 and bound the remaining exponent at 3.
-/

namespace OMA.R_mo_366052_R2_H2_R2
open Finset

lemma times (p a : ℕ) : (p+1)*((p^(2*a+1)+1)/(p+1)) = p^(2*a+1)+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using (show Odd (2*a+1) from ⟨a,rfl⟩).nat_add_dvd_pow_add_pow p 1

lemma turns {p a : ℕ} (h : 3 ∣ 2*a+1) : ((p^(2*1+1)+1)/(p+1)) ∣ ((p^(2*a+1)+1)/(p+1)) := by
  obtain ⟨t,ht⟩ := h
  have odd : Odd t := (Nat.odd_mul.mp (show Odd (3*t) from ht ▸
      (show Odd (2*a+1) from ⟨a,rfl⟩))).2
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < p+1 by omega)
  rw [times,times,ht,pow_mul]
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (p^3) 1

lemma shrink {p a b : ℕ} (hp : 0 < p) (h : b ≤ a) :
    ((p^(2*a+1)+1)/(p+1)) * (p^(2*b)) ≤ ((p^(2*b+1)+1)/(p+1)) * (p^(2*a)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  rw [← mul_assoc,times,← mul_assoc,times]
  rw [pow_succ' p (2*a),pow_succ' p (2*b),add_mul,add_mul,one_mul,one_mul]
  rw [show p*p^(2*a)*p^(2*b) = p*p^(2*b)*p^(2*a) by ring]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right hp (by omega)) _

variable {S : Finset ℕ} {e : ℕ → ℕ}

theorem required (pr : ∀ p ∈ S, Nat.Prime p)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ p ∈ S, (p^(2*(e p)))) : q ∈ S := by
  obtain ⟨p,hp,h⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq (pr p hp)).mp (hq.dvd_of_dvd_pow h)
  exact he.symm ▸ hp

lemma attached (pr : ∀ p ∈ S, Nat.Prime p) (eq : 11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) = 7 * (∏ p ∈ S, (p^(2*(e p)))))
    {p q : ℕ} (hp : p ∈ S) (hq : q.Prime) (hn : ¬ q ∣ 7) (h : q ∣ ((p^(2*(e p)+1)+1)/(p+1))) :
    q ∈ S := by
  have hd : q ∣ 11 * ∏ u ∈ S, ((u^(2*(e u)+1)+1)/(u+1)) :=
    dvd_mul_of_dvd_right (h.trans (dvd_prod_of_mem (fun u => ((u^(2*(e u)+1)+1)/(u+1))) hp)) _
  rw [show 11 * (∏ u ∈ S, ((u^(2*(e u)+1)+1)/(u+1))) = _ from eq] at hd
  exact required pr (e:=e) hq ((hq.dvd_mul.mp hd).resolve_left hn)

lemma capacity (pr : ∀ p ∈ S, Nat.Prime p) (eq : 11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) = 7 * (∏ p ∈ S, (p^(2*(e p)))))
    {T : Finset ℕ} (sub : T ⊆ S) (b : ℕ → ℕ) (low : ∀ p ∈ T, b p ≤ e p) :
    7 * (∏ p ∈ T, (p^(2*(b p)))) ≤ 11 * (∏ p ∈ T, ((p^(2*(b p)+1)+1)/(p+1))) := by
  let c := fun p => if p ∈ T then b p else 0
  have bound : (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) * (∏ p ∈ S, (p^(2*(c p)))) ≤
      (∏ p ∈ S, ((p^(2*(c p)+1)+1)/(p+1))) * (∏ p ∈ S, (p^(2*(e p)))) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    apply shrink (pr p hp).pos
    simp only [c]
    split
    · exact low p (by assumption)
    · omega
  have rest : 0 < ∏ p ∈ S, (p^(2*(e p))) :=
    prod_pos fun p h => pow_pos (pr p h).pos _
  have m : (∏ p ∈ T, (p^(2*(b p)))) = ∏ p ∈ S, (p^(2*(c p))) := by
    refine (prod_congr rfl (fun p hp => show (p^(2*(b p))) = (p^(2*(c p))) by simp [c,hp])).trans ?_
    exact prod_subset sub (by intro p _ hn; simp [c,hn])
  have f : (∏ p ∈ T, ((p^(2*(b p)+1)+1)/(p+1))) = ∏ p ∈ S, ((p^(2*(c p)+1)+1)/(p+1)) := by
    refine (prod_congr rfl (fun p hp => show ((p^(2*(b p)+1)+1)/(p+1)) = ((p^(2*(c p)+1)+1)/(p+1)) by simp [c,hp])).trans ?_
    apply prod_subset sub
    intro p _ hn
    simp [c,hn,Nat.div_self]
  rw [m,f]
  apply Nat.le_of_mul_le_mul_right _ rest
  calc
    _ = (7 * (∏ p ∈ S, (p^(2*(e p))))) * (∏ p ∈ S, (p^(2*(c p)))) := by ac_rfl
    _ = (11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1)))) * (∏ p ∈ S, (p^(2*(c p)))) := by rw [eq]
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact Nat.mul_le_mul_left 11 bound

theorem consequence (pr : ∀ p ∈ S, Nat.Prime p) (pos : ∀ p ∈ S, 0 < e p)
    (eq : 11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) = 7 * (∏ p ∈ S, (p^(2*(e p))))) (l11 : 3 ∣ 2*e 11+1) (l37 : 3 ∣ 2*e 37+1) :
    3 ∈ S ∧ 37 ∈ S ∧ 31 ∈ S ∧ 43 ∈ S ∧ e 3 = 1 ∧
    ¬ 3 ∣ 2*e 31+1 ∧ ¬ 3 ∣ 2*e 43+1 := by
  have h11 : 11 ∈ S := by
    have d : 11 ∣ 7 * ∏ p ∈ S, (p^(2*(e p))) := by
      rw [← eq]; exact dvd_mul_right _ _
    exact required pr (e:=e) (by decide)
      (((by decide : Nat.Prime 11).dvd_mul.mp d).resolve_left (by decide))
  have force {p q : ℕ} (hp : p ∈ S) (ht : 3 ∣ 2*e p+1) (hq : q.Prime)
      (hn : ¬ q ∣ 7) (h : q ∣ ((p^(2*1+1)+1)/(p+1))) : q ∈ S :=
    attached pr eq hp hq hn (h.trans (turns ht))
  have h3 : 3 ∈ S := force h11 l11 (by decide) (by decide) (by decide)
  have h37 : 37 ∈ S := force h11 l11 (by decide) (by decide) (by decide)
  have h31 : 31 ∈ S := force h37 l37 (by decide) (by decide) (by decide)
  have h43 : 43 ∈ S := force h37 l37 (by decide) (by decide) (by decide)
  have h31n : ¬ 3 ∣ 2*e 31+1 := by
    intro h
    have d : 7^2 ∣ ((31^(2*(e 31)+1)+1)/(31+1)) := (by decide : 7^2 ∣ ((31^(2*1+1)+1)/(31+1))).trans (turns h)
    have dd : 7*7 ∣ 7 * ∏ p ∈ S, (p^(2*(e p))) := by
      rw [← eq]
      exact dvd_mul_of_dvd_right (d.trans (dvd_prod_of_mem (fun u => ((u^(2*(e u)+1)+1)/(u+1))) h31)) _
    have h7 : 7 ∈ S := required pr (e:=e) (by decide) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) dd)
    have sub : ({3,7,11} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,h3,h7,h11]
    have b := capacity pr eq sub (fun _ => 1) (fun p hp => pos p (sub hp))
    exact (by decide : ¬ 7 * (∏ p ∈ ({3,7,11} : Finset ℕ), (p^(2*1))) ≤
      11 * (∏ p ∈ ({3,7,11} : Finset ℕ), ((p^(2*1+1)+1)/(p+1)))) b
  have h43n : ¬ 3 ∣ 2*e 43+1 := by
    intro h
    have h13 : 13 ∈ S := force h43 h (by decide) (by decide) (by decide)
    let T : Finset ℕ := {3,11,13,31,37,43}
    have sub : T ⊆ S := by simp [T,Finset.insert_subset_iff,Finset.singleton_subset_iff,h3,h11,h13,h31,h37,h43]
    have b := capacity pr eq sub (fun _ => 1) (fun p hp => pos p (sub hp))
    exact (by decide : ¬ 7 * (∏ p ∈ ({3,11,13,31,37,43} : Finset ℕ), (p^(2*1))) ≤
      11 * (∏ p ∈ ({3,11,13,31,37,43} : Finset ℕ), ((p^(2*1+1)+1)/(p+1)))) b
  refine ⟨h3,h37,h31,h43,?_,h31n,h43n⟩
  have ep := pos 3 h3
  by_contra wrong
  by_cases two : e 3=2
  · have h61 : 61 ∈ S := attached pr eq h3 (by decide) (by decide) (by rw [two]; decide)
    let T : Finset ℕ := {3,11,31,37,43,61}
    have sub : T ⊆ S := by simp [T,Finset.insert_subset_iff,Finset.singleton_subset_iff,h3,h11,h31,h37,h43,h61]
    have b := capacity pr eq sub (fun p => if p=3 then 2 else 1) (by
      intro p hp
      split
      · subst p; omega
      · exact pos p (sub hp))
    exact (by decide : ¬ 7 * (∏ p ∈ ({3,11,31,37,43,61} : Finset ℕ), (p^(2*(if p=3 then 2 else 1)))) ≤
      11 * (∏ p ∈ ({3,11,31,37,43,61} : Finset ℕ), ((p^(2*(if p=3 then 2 else 1)+1)+1)/(p+1)))) b
  · let T : Finset ℕ := {3,11,31,37,43}
    have sub : T ⊆ S := by simp [T,Finset.insert_subset_iff,Finset.singleton_subset_iff,h3,h11,h31,h37,h43]
    have b := capacity pr eq sub (fun p => if p=3 then 3 else 1) (by
      intro p hp
      split
      · subst p; omega
      · exact pos p (sub hp))
    exact (by decide : ¬ 7 * (∏ p ∈ ({3,11,31,37,43} : Finset ℕ), (p^(2*(if p=3 then 3 else 1)))) ≤
      11 * (∏ p ∈ ({3,11,31,37,43} : Finset ℕ), ((p^(2*(if p=3 then 3 else 1)+1)+1)/(p+1)))) b


/-- At 11 the three-position block is absent. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ 0 < e p) → 11 ∈ S →
    ¬ 3 ∣ 2*e 11+1 →
      11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) ≠ 7 * (∏ p ∈ S, (p^(2*(e p))))

/-- At 11 the block occurs. Its forced successor 37 avoids this block. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ 0 < e p) → 11 ∈ S → 3 ∈ S → 37 ∈ S →
    3 ∣ 2*e 11+1 → ¬ 3 ∣ 2*e 37+1 →
      11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) ≠ 7 * (∏ p ∈ S, (p^(2*(e p))))

/-- The block occurs at both 11 and 37. The factor at 3 is then exactly 7.
Cancel it and work with the remaining primes and the ratio 9/11. -/
def H3 : Prop :=
  ∀ (T : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ T, Nat.Prime p ∧ Odd p ∧ 0 < e p) → 3 ∉ T →
    11 ∈ T → 37 ∈ T → 31 ∈ T → 43 ∈ T →
    3 ∣ 2*e 11+1 → 3 ∣ 2*e 37+1 →
    ¬ 3 ∣ 2*e 31+1 → ¬ 3 ∣ 2*e 43+1 →
    11 * (∏ p ∈ T, ((p^(2*(e p)+1)+1)/(p+1))) ≠ 9 * (∏ p ∈ T, (p^(2*(e p))))

theorem support (one : H1) (two : H2) (three : H3)
    (active : (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ 0 < e p)) (eq : 11 * (∏ p ∈ S, ((p^(2*(e p)+1)+1)/(p+1))) = 7 * (∏ p ∈ S, (p^(2*(e p))))) : False := by
  have pr : ∀ p ∈ S, Nat.Prime p := fun p h => (active p h).1
  have pos : ∀ p ∈ S, 0 < e p := fun p h => (active p h).2.2
  have h11 : 11 ∈ S := by
    have d : 11 ∣ 7 * ∏ p ∈ S, (p^(2*(e p))) := by
      rw [← eq]; exact dvd_mul_right _ _
    exact required pr (e:=e) (by decide)
      (((by decide : Nat.Prime 11).dvd_mul.mp d).resolve_left (by decide))
  by_cases l11 : 3 ∣ 2*e 11+1
  · have h3 : 3 ∈ S := attached pr eq h11 (by decide) (by decide)
      ((by decide : 3 ∣ ((11^(2*1+1)+1)/(11+1))).trans (turns l11))
    have h37 : 37 ∈ S := attached pr eq h11 (by decide) (by decide)
      ((by decide : 37 ∣ ((11^(2*1+1)+1)/(11+1))).trans (turns l11))
    by_cases l37 : 3 ∣ 2*e 37+1
    · obtain ⟨_,_,h31,h43,exp,h31n,h43n⟩ := consequence pr pos eq l11 l37
      have rem : (∀ p ∈ (S.erase 3), Nat.Prime p ∧ Odd p ∧ 0 < e p) := fun p h => active p (mem_of_mem_erase h)
      apply three (S.erase 3) e rem (notMem_erase _ _)
        (mem_erase.mpr ⟨by decide,h11⟩) (mem_erase.mpr ⟨by decide,h37⟩)
        (mem_erase.mpr ⟨by decide,h31⟩) (mem_erase.mpr ⟨by decide,h43⟩) l11 l37 h31n h43n
      rw [← mul_prod_erase _ _ h3, ← mul_prod_erase _ (fun p => (p^(2*(e p)))) h3,
        exp, show ((3^(2*1+1)+1)/(3+1)) = 7 by decide,show (3^(2*1)) = 9 by decide] at eq
      omega
    · exact two S e active h11 h3 h37 l11 l37 eq
  · exact one S e active h11 l11 eq

theorem main : H1 → H2 → H3 → OMA.R_mo_366052_R2.H2 := by
  intro one two three k p a inj primes _ eq
  let I := univ.filter (fun i => 0 < a i)
  let F := I.image p
  let E := fun q => ∑ i : Fin k, if p i=q then a i else 0
  have val (i : Fin k) : E (p i) = a i := by
    simp [E, inj.eq_iff]
  have act : (∀ p ∈ F, Nat.Prime p ∧ Odd p ∧ 0 < E p) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [val]
    exact ⟨(primes i).1,(primes i).2,(mem_filter.mp hi).2⟩
  have shiftProd (f : ℕ → ℕ → ℕ) (base : ∀ q, f q 0 = 1) :
      (∏ q ∈ F, f q (E q)) = ∏ i, f (p i) (a i) := by
    unfold F
    rw [prod_image inj.injOn]
    simp only [val]
    apply prod_subset (subset_univ _)
    intro i _ hi
    have az : a i = 0 := by simpa [I] using hi
    rw [az,base]
  apply support one two three act
  rw [shiftProd (fun p a => (p^(2*a+1)+1)/(p+1)) (by intro q; simp [Nat.div_self]),
      shiftProd (fun p a => p^(2*a)) (by simp)]
  exact eq

end OMA.R_mo_366052_R2_H2_R2
