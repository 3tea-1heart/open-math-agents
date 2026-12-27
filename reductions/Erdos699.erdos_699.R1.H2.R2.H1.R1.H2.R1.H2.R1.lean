import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @sezryo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos699.erdos_699.R1.H2.R2.H1.R1.H1.lean

namespace Fin699_60

private def cut (x : Nat) : Bool :=
  Nat.beq (Nat.mod x 3) 0 && !(Nat.beq (Nat.mod x 9) 0)

private def newton (x r : Nat) : Nat := Nat.div (Nat.add (Nat.mul 2 r) (Nat.div x (Nat.mul r r))) 3

private def upper (x y : Nat) : Nat :=
  let a := cond (Nat.ble x (Nat.pow y 3)) y (Nat.mul y 256)
  let a := cond (Nat.ble x (Nat.pow (Nat.div a 16) 3)) (Nat.div a 16) a
  let a := cond (Nat.ble x (Nat.pow (Nat.div a 4) 3)) (Nat.div a 4) a
  cond (Nat.ble x (Nat.pow (Nat.div a 2) 3)) (Nat.div a 2) a

private def guess (x : Nat) : Nat :=
  let b := cond (Nat.ble x (Nat.pow 2 96)) (cond (Nat.ble x (Nat.pow 2 48)) 256 16777216)
    (cond (Nat.ble x (Nat.pow 2 144)) 1099511627776 72057594037927936)
  let a := upper x b
  let b := newton x (newton x (newton x (newton x (newton x (newton x (newton x a))))))
  let y := cond (Nat.ble (Nat.pow b 3) x) b (Nat.sub b 1)
  Nat.sub (Nat.mul 2 (Nat.div (Nat.add y 1) 2)) 1

private def slot (H V k s : Nat) : Bool :=
  let w := Nat.mul s (Nat.mul H H)
  let a := guess (Nat.div w k)
  let b := Nat.add a 2
  let gap := Nat.mul 8 (Nat.mul b b)
  let t := Nat.mul V V
  let v := Nat.mul w t
  let p := Nat.mul k t
  Nat.beq (Nat.mod a 2) 1 && Nat.blt (Nat.add (Nat.mul p (Nat.pow a 3)) gap) v &&
    Nat.blt (Nat.add v gap) (Nat.mul p (Nat.pow b 3))


private def scale (t : ℕ) : ℕ := cond (cut t) 3 1
private def core (t : ℕ) : ℕ := cond (cut t) (t/3) t

theorem cut_iff {t : ℕ} : cut t = true ↔ 3 ∣ t ∧ ¬ 9 ∣ t := by
  simp only [cut,Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ => Bool.eq_false_iff.trans (not_congr Nat.beq_eq.to_iff)

theorem scale_core (t : ℕ) : scale t * core t = t := by
  unfold scale core
  cases e : cut t with
  | true => exact Nat.mul_div_cancel' (cut_iff.mp e).1
  | false => exact one_mul _

theorem scale_cases (t : ℕ) : scale t = 1 ∨ scale t = 3 := by
  unfold scale
  cases cut t <;> decide

theorem core_dvd (t : ℕ) : core t ∣ t := ⟨scale t, by rw [mul_comm,scale_core]⟩

theorem core_filter {t x y : ℕ} (h3 : t ∣ 3*x) (hy : t ∣ x*y)
    (hcop : 3 ∣ t → 3 ∣ x → ¬3 ∣ y) : core t ∣ x := by
  unfold core
  cases e : cut t with
  | true =>
    change t/3 ∣ x
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    rwa [Nat.mul_div_cancel' (cut_iff.mp e).1]
  | false =>
    change t ∣ x
    by_cases hd : 3 ∣ t
    · have h9 : 9 ∣ t := by
        by_contra h
        exact Bool.false_ne_true (e.symm.trans (cut_iff.mpr ⟨hd,h⟩))
      have hx := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
        (show 3*3 ∣ 3*x from dvd_trans h9 h3)
      have hxy := Nat.dvd_gcd (show t ∣ x*3 by rwa [mul_comm]) hy
      rw [Nat.gcd_mul_left,show Nat.gcd 3 y = 1 from
        Nat.prime_three.coprime_iff_not_dvd.mpr (hcop hd hx),mul_one] at hxy
      exact hxy
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h3

theorem finite_odd_filter {n u j c : ℕ} (hu : Odd u) (hun : u ∣ n) (hj : 3 < j)
    (hs : j+c=n) (h2 : u ∣ 3*j*c) (h3 : u ∣ j*(j-1)*(j-2)) : u ∣ 3*j := by
  have hsq : u ∣ 3*j*j := by
    apply (Nat.dvd_add_iff_left h2).mpr
    rw [← mul_add,hs]
    exact dvd_mul_of_dvd_right hun _
  apply hu.coprime_two_right.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hsq j)).mpr
  have he : 2*(3*j) + 3*j*j*j = 3*(j*(j-1)*(j-2)) + 3*(3*j*j) := by
    obtain ⟨a,rfl⟩ : ∃ a, j=a+2 := ⟨j-2,by omega⟩
    rw [show a+2-1=a+1 by omega, Nat.add_sub_cancel]
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right hsq _)

theorem other_cubic {n j c : ℕ} (hj : 3 < j) (hc : 3 < c) (hs : j+c=n)
    (h : n-2 ∣ j*(j-1)*(j-2)) : n-2 ∣ c*(c-1)*(c-2) := by
  apply (Nat.dvd_add_iff_right h).mpr
  have he : j*(j-1)*(j-2) + c*(c-1)*(c-2) =
      (n-2)*(n*(n-1)-3*j*c) := by
    rw [Nat.mul_sub (n-2)]
    apply Nat.eq_sub_of_add_eq
    obtain ⟨a,rfl⟩ : ∃ a, j=a+2 := ⟨j-2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, c=b+2 := ⟨c-2,by omega⟩
    rw [show n-2=a+b+2 by omega,show n-1=a+b+3 by omega,
        show a+2-1=a+1 by omega,show b+2-1=b+1 by omega, Nat.add_sub_cancel,Nat.add_sub_cancel,← hs]
    ring
  rw [he]
  exact dvd_mul_right _ _

theorem prod_rel {n j c : ℕ} (hs : j+c=n) (i : ℕ) (hi : i ≤ j) :
    j*c + j*(j-i) = j*(n-i) := by rw [← mul_add, show c+(j-i)=n-i by omega]

theorem prod_filter {n j c : ℕ} (hs : j+c=n) (hj : 3 < j) (a : n-1 ∣ 3*j*c)
    (b : n-1 ∣ j*(j-1)*(j-2)) : core (n-1) ∣ j*c := by
  have hr : n-1 ∣ j*c*(j-2) := by
    apply (Nat.dvd_add_iff_left b).mpr
    rw [← add_mul,prod_rel hs 1 (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply core_filter (by rwa [← mul_assoc]) hr
  intro hn hd hb
  rcases Nat.prime_three.dvd_mul.mp hd with hl|hl
  · omega
  · omega


private structure Pair (n u j c : ℕ) : Prop where
  sum : j+c=n
  hj : 3 < j
  hc : 3 < c
  dj : core u ∣ j
  dc : core u ∣ c
  prod : core (n-1) ∣ j*c
  bj : n-2 ∣ j*(j-1)*(j-2)
  bc : n-2 ∣ c*(c-1)*(c-2)

theorem mk_pair {n u j c : ℕ} (hu : Odd u) (hun : u ∣ n) (hj : 3 < j)
    (hc : 3 < c) (hs : j+c=n) (h2 : u*(n-1) ∣ 3*j*c)
    (h3 : u*(n-1)*(n-2) ∣ j*(j-1)*(j-2)) : Pair n u j c := by
  have h := dvd_trans (dvd_mul_right _ _) h3
  have a := dvd_trans (dvd_mul_right _ _) h2
  have b := dvd_trans (dvd_mul_right _ _) h
  have k := finite_odd_filter hu hun hj hs a b
  have v : core u ∣ j := by
    rw [mul_assoc] at b
    apply core_filter k b
    intro _ hd hdiv
    rcases Nat.prime_three.dvd_mul.mp hdiv with hv|hv <;> omega
  have hc' := dvd_trans (dvd_mul_left _ _) h3
  have hv : core u ∣ c := by
    apply (Nat.dvd_add_iff_right v).mpr
    rw [hs]
    exact dvd_trans (core_dvd _) hun
  exact ⟨hs,hj,hc,v,hv,prod_filter hs hj (dvd_trans (dvd_mul_left _ _) h2)
    (dvd_trans (dvd_mul_left _ _) h),hc',other_cubic hj hc hs hc'⟩


theorem adjacent {m n : ℕ} (h : m+1=n) : Nat.Coprime m n := by
  rw [← h,Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

theorem common_factor {m z x : ℕ} (hm : 0 < m) (hd : m ∣ x*z) :
    m / m.gcd z ∣ x := by
  have hg := Nat.gcd_pos_of_pos_left z hm
  have hl := Nat.gcd_dvd_left m z
  have hr := Nat.gcd_dvd_right m z
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' hl,mul_left_comm,Nat.mul_div_cancel' hr]
  exact hd

theorem double_factor {n j c : ℕ} (hj : 3 < j) (hc : 3 < c) (hs : j+c=n) :
    j*c=(j-1)*(c-1)+(n-1) := by
  obtain ⟨a,rfl⟩ : ∃ a, j=a+1 := ⟨j-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, c=b+1 := ⟨c-1,by omega⟩
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show n-1=a+b+1 by omega]
  ring

private structure Split (n j c v H l A B k s : ℕ) : Prop where
  hv : 0 < v
  hH : 0 < H
  hl : l=1 ∨ l=3
  hA : 0 < A
  hB : 0 < B
  hk : 0 < k
  hs : 0 < s
  hsides : 3 < j ∧ 3 < c ∧ j+c=n
  row : 2*(H*v)=n
  fact : A*B+1 = H*v
  first : k*v^2*A*(n-1) = l*(j*c)
  second : s*B^2*(n-1) = l*((j-1)*(c-1))
  rel : k*v^2*A = s*B^2+l

theorem make_split {n u j c H : ℕ} (pair : Pair n u j c)
    (row : 2*(H*core u)=n) :
    ∃ A B k s, Split n j c (core u) H (scale (n-1)) A B k s := by
  let v := core u
  let l := scale (n-1)
  let M := H*v-1
  let B := M.gcd (j-1)
  let A := M/B
  have hj := pair.hj
  have hc := pair.hc
  have hsum := pair.sum
  change 2*(H*v)=n at row
  have hM : M+1=H*v := by unfold M; omega
  have hM2 : M*2=n-2 := by omega
  have hM0 : 0 < M := by omega
  have hn1 : 0 < n-1 := by omega
  have hv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < H*v by omega)
  have hH : 0 < H := Nat.pos_of_mul_pos_right (show 0 < H*v by omega)
  have hl : l=1 ∨ l=3 := scale_cases _
  have hl0 : 0 < l := by omega
  have hB : 0 < B := Nat.gcd_pos_of_pos_left _ hM0
  have hBM : B ∣ M := Nat.gcd_dvd_left _ _
  have ab : A*B=M := Nat.div_mul_cancel hBM
  have hAM : A ∣ M := ⟨B,ab.symm⟩
  have hA : 0 < A := Nat.pos_of_mul_pos_right (ab.symm ▸ hM0)
  have hvm : v.Coprime M := ((adjacent hM).of_dvd_right (dvd_mul_left v H)).symm
  have hvn : v.Coprime (n-1) := by
    have h := adjacent (show (n-1)+1=n by omega)
    exact (h.of_dvd_right (show v ∣ n by rw [← row];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).symm
  have hdm : M ∣ n-2 := ⟨2,hM2.symm⟩
  have hmn := Nat.Coprime.of_dvd_left hdm (adjacent (show n-2+1=n-1 by omega))
  have a : A ∣ j*c := by
    apply common_factor hM0
    apply (Nat.dvd_add_iff_left (dvd_trans hdm (show n-2 ∣ j*(j-2)*(j-1) by
      rw [mul_right_comm];exact pair.bj))).mpr
    rw [← add_mul,prod_rel hsum 2 (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdm _) _
  have b : B^2 ∣ (j-1)*(c-1) := by
    have hbj : B ∣ j-1 := Nat.gcd_dvd_right _ _
    have hbc : B ∣ c-1 := by
      apply (Nat.dvd_add_iff_right hbj).mpr
      rw [show j-1+(c-1)=n-2 by omega]
      exact dvd_trans hBM hdm
    rw [sq]
    exact Nat.mul_dvd_mul hbj hbc
  have d : n-1 ∣ l*(j*c) := by
    have eq : l * core (n-1) = n-1 := scale_core _
    exact dvd_trans (dvd_of_eq eq.symm) (Nat.mul_dvd_mul (dvd_refl l) pair.prod)
  have hc2 : v^2 ∣ j*c := by rw [sq];exact Nat.mul_dvd_mul pair.dj pair.dc
  have f : v^2*A*(n-1) ∣ l*(j*c) := by
    have co := ((hvm.of_dvd_right hAM).pow_left 2)
    have cn := (hvn.pow_left 2).mul_left (hmn.of_dvd_left hAM)
    exact cn.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right
      (co.mul_dvd_of_dvd_of_dvd hc2 a) _) d
  have g : B^2*(n-1) ∣ l*((j-1)*(c-1)) := by
    apply ((hmn.of_dvd_left hBM).pow_left 2).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right b _)
    rw [double_factor hj hc hsum, mul_add] at d
    exact (Nat.dvd_add_iff_left (dvd_mul_left (n-1) l)).mpr d
  obtain ⟨k,hk⟩ := f
  obtain ⟨s,hs⟩ := g
  have ek : k*v^2*A*(n-1) = l*(j*c) := by rw [hk];ring
  have es : s*B^2*(n-1) = l*((j-1)*(c-1)) := by rw [hs];ring
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < v^2*A*(n-1)*k by rw [←hk]; positivity)
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (show 0 < B^2*(n-1)*s by
      rw [←hs]; have hj1 : 0 < j-1 := by omega
      have hc1 : 0 < c-1 := by omega
      positivity)
  refine ⟨A,B,k,s,hv,hH,hl,hA,hB,hk0,hs0,⟨hj,hc,hsum⟩,row,by rwa [ab],ek,es,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hn1
  rw [ek, add_mul, es, double_factor hj hc hsum, mul_add]


theorem am (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  rcases le_total x y with h|h
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    ring_nf
    omega
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    ring_nf
    omega

theorem early {n : ℕ} (hn : 64 ≤ n) :
    3*n^2 ≤ 4*((n-2)*(n-1)) ∧ 7*n^3 ≤ 8*(n-1)^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 64+t-2=62+t by omega,show 64+t-1=63+t by omega]
  constructor <;> ring_nf <;> omega

variable {n j c v H l A B k s : ℕ}

theorem Split.m2 (p : Split n j c v H l A B k s) : 2*(A*B)=n-2 := by
  have hf := p.fact
  have hr := p.row
  omega

theorem Split.kv (p : Split n j c v H l A B k s) (hn : 64 ≤ n) :
    k*v^2 ≤ 2*B := by
  obtain ⟨_,_,hsum⟩ := p.hsides
  have hl := p.hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  apply Nat.le_of_mul_le_mul_right _ p.hA
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n-1 by omega)
  calc
    4*(k*v^2)*A*(n-1) = l*(4*(j*c)) := by
      rw [show 4*(k*v^2)*A*(n-1)=4*(k*v^2*A*(n-1)) by ring,p.first];ring
    _ ≤ 3*(j+c)^2 := Nat.mul_le_mul (by omega) (am j c)
    _ ≤ 4*((n-2)*(n-1)) := by rw [hsum]; exact (early hn).1
    _ = 4*(2*B)*A*(n-1) := by rw [← p.m2];ring

theorem Split.size (p : Split n j c v H l A B k s) (hn : 64 ≤ n) :
    7*(k^2*s)*v^3 ≤ l^3*H := by
  obtain ⟨hj,hc,hsum⟩ := p.hsides
  have hab := p.hA
  have hbo := p.hB
  have hvo := p.hv
  have hn1 : 0 < n-1 := by omega
  have first : 4*(k*v^2*A*(n-1)) ≤ l*n^2 := by
    rw [p.first,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by rw [← hsum];exact am _ _)
  have last : 4*(s*B^2*(n-1)) ≤ l*(2*(A*B))^2 := by
    rw [p.second,mul_left_comm,p.m2]
    apply Nat.mul_le_mul_left
    rw [show n-2=(j-1)+(c-1) by omega]
    exact am _ _
  have x : 16*(k^2*s)*v^4*(n-1)^3 ≤ l^3*n^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*(A*B))^2 by positivity)
    calc
      _ = (4*(k*v^2*A*(n-1)))^2 * (4*(s*B^2*(n-1))) := by ring
      _ ≤ (l*n^2)^2 * (l*(2*(A*B))^2) := Nat.mul_le_mul (Nat.pow_le_pow_left first 2) last
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*v*(n-1)^3 by positivity)
  calc
    _ = 7*(16*(k^2*s)*v^4*(n-1)^3) := by ring
    _ ≤ 7*(l^3*n^4) := Nat.mul_le_mul_left _ x
    _ = l^3*n*(7*n^3) := by ring
    _ ≤ l^3*n*(8*(n-1)^3) := Nat.mul_le_mul_left _ (early hn).2
    _ = _ := by
      rw [show l^3*H*(16*v*(n-1)^3) = l^3*(2*(H*v))*(8*(n-1)^3) by ring,p.row]

private def parity (k s : ℕ) : Prop := (k%2=1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s%2=1)

theorem Split.even_data (p : Split n j c v H l A B k s) (hv : Odd v) (hn : 4 ∣ n) :
    A%2=1 ∧ parity k s := by
  obtain ⟨hj,hc,hsum⟩ := p.hsides
  have hl := p.hl
  have hl2 : ¬2 ∣ l := by omega
  have hodd : ¬2 ∣ A*B := by have := p.m2;omega
  have hoA : Odd A := Nat.odd_iff.mpr (by
    have h : ¬2 ∣ A := fun e => hodd (dvd_mul_of_dvd_left e _)
    omega)
  have hoB : Odd B := Nat.odd_iff.mpr (by
    have h : ¬2 ∣ B := fun e => hodd (dvd_mul_of_dvd_right e _)
    omega)
  have hodd1 : Odd (n-1) := Nat.odd_iff.mpr (by omega)
  have co1 : Nat.Coprime 2 (v^2*A*(n-1)) :=
    (((hv.coprime_two_left.pow_right 2).mul_right hoA.coprime_two_left).mul_right
      hodd1.coprime_two_left)
  have co2 : Nat.Coprime 2 (B^2*(n-1)) :=
    (hoB.coprime_two_left.pow_right 2).mul_right hodd1.coprime_two_left
  refine ⟨Nat.odd_iff.mp hoA,?_⟩
  have eq1 : k*(v^2*A*(n-1))=l*(j*c) := by rw [← p.first]; ring
  have eq2 : s*(B^2*(n-1))=l*((j-1)*(c-1)) := by rw [← p.second]; ring
  by_cases he : 2 ∣ j
  · have hec : 2 ∣ c := by omega
    have he4 : 4 ∣ k := (co1.pow_left 2).dvd_of_dvd_mul_right (by
      rw [eq1]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul he hec) _)
    have hno : ¬2 ∣ s := by
      intro es
      have e : 2 ∣ l*((j-1)*(c-1)) := eq2 ▸ dvd_mul_of_dvd_left es _
      rcases Nat.prime_two.dvd_mul.mp e with el|el
      · exact hl2 el
      rcases Nat.prime_two.dvd_mul.mp el with ej|ec <;> omega
    exact Or.inr ⟨he4,by omega⟩
  · have hec : ¬2 ∣ c := by omega
    have h8 : 8 ∣ (j-1)*(c-1) := by
      rcases (show 4 ∣ j-1 ∨ 4 ∣ c-1 by omega) with a|a
      · exact Nat.mul_dvd_mul a (by omega : 2 ∣ c-1)
      · exact Nat.mul_dvd_mul (by omega : 2 ∣ j-1) a
    have hs8 : 8 ∣ s := (co2.pow_left 3).dvd_of_dvd_mul_right (by
      rw [eq2]
      exact dvd_mul_of_dvd_right h8 _)
    have hno : ¬2 ∣ k := by
      intro ek
      have e : 2 ∣ l*(j*c) := eq1 ▸ dvd_mul_of_dvd_left ek _
      rcases Nat.prime_two.dvd_mul.mp e with el|el
      · exact hl2 el
      rcases Nat.prime_two.dvd_mul.mp el with ej|ec <;> contradiction
    exact Or.inl ⟨by omega,hs8⟩

theorem cubic_gap (hf : A*B+1=H*v) (he : k*v^2*A=s*B^2+l) :
    (k*A^3)*v^2 + 2*s*H*v = s*H^2*v^2+s+l*A^2 := by
  calc
    _ = (k*v^2*A)*A^2 + 2*s*(H*v) := by ring
    _ = ((s*B^2+l)*A^2 + 2*s*(A*B+1)) := by rw [hf,he]
    _ = s*(A*B+1)^2+s+l*A^2 := by ring
    _ = _ := by rw [hf];ring

private def close (H v k s A : ℕ) : Prop :=
  s*H^2*v^2 ≤ k*A^3*v^2 + 8*A^2 ∧ k*A^3*v^2 ≤ s*H^2*v^2 + 8*A^2

theorem Split.gap (p : Split n j c v H l A B k s) (hn : 64 ≤ n) : close H v k s A := by
  have hab := p.hA
  have hbo := p.hB
  have hl := p.hl
  have hk := p.kv hn
  have hf := p.fact
  have he := p.rel
  have hg := cubic_gap hf he
  have hb : s*B ≤ 2*A := by
    apply Nat.le_of_mul_le_mul_right _ hbo
    calc
      _ = s*B^2 := by ring
      _ ≤ k*v^2*A := by omega
      _ ≤ 2*B*A := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have ht : 2*s*H*v ≤ 8*A^2 := by
    calc
      _ = 2*s*(H*v) := by ring
      _ ≤ 2*s*(2*(A*B)) := Nat.mul_le_mul_left _ (by
        have h : 0 < A*B := by positivity
        omega)
      _ = 4*A*(s*B) := by ring
      _ ≤ 4*A*(2*A) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have hw : s ≤ 2*s*H*v := by
    rw [show 2*s*H*v=s*(2*(H*v)) by ring]
    simpa using Nat.mul_le_mul_left s (show 1 ≤ 2*(H*v) by omega)
  have hz : l*A^2 ≤ 8*A^2 := Nat.mul_le_mul_right _ (by omega)
  unfold close
  constructor <;> omega


theorem lower_slot {w k a b V v A : ℕ} (hv : 0 < v) (hV : V ≤ v)
    (ha : A ≤ a) (hb : a ≤ b) (hc : w*v^2 ≤ k*A^3*v^2 + 8*A^2)
    (h : k*V^2*a^3 + 8*(b*b) < w*V^2) : False := by
  have hw : w*V^2 ≤ k*V^2*a^3 + 8*(b*b) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v^2 by positivity)
    calc
      _ = w*v^2*V^2 := by ring
      _ ≤ (k*A^3*v^2 + 8*A^2)*V^2 := Nat.mul_le_mul_right _ hc
      _ = k*V^2*A^3*v^2 + 8*A^2*V^2 := by ring
      _ ≤ k*V^2*a^3*v^2 + 8*b^2*v^2 := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha.trans hb) _))
            (Nat.pow_le_pow_left hV _)
      _ = _ := by ring
  exact (not_lt.mpr hw) h

theorem upper_slot {w k b V v A : ℕ} (hv : 0 < v) (hV : V ≤ v) (hA : 0 < A)
    (hb : b ≤ A) (hc : k*A^3*v^2 ≤ w*v^2 + 8*A^2)
    (h : w*V^2+8*(b*b) < k*V^2*b^3) : False := by
  have hw : k*V^2*b^3 ≤ w*V^2+8*(b*b) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < A^2*v^2 by positivity)
    calc
      _ = (k*V^2*b^2*A^2*v^2)*b := by ring
      _ ≤ (k*V^2*b^2*A^2*v^2)*A := Nat.mul_le_mul_left _ hb
      _ = (k*A^3*v^2)*(b^2*V^2) := by ring
      _ ≤ (w*v^2+8*A^2)*(b^2*V^2) := Nat.mul_le_mul_right _ hc
      _ = w*V^2*b^2*v^2 + 8*b^2*A^2*V^2 := by ring
      _ ≤ w*V^2*A^2*v^2 + 8*b^2*A^2*v^2 := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV 2))
      _ = _ := by ring
  exact (not_lt.mpr hw) h

theorem slot_ok {H V k s v A : ℕ} (h : slot H V k s = true)
    (hv : 0 < v) (hV : V ≤ v) (hA : 0 < A) (ho : A%2=1) (hc : close H v k s A) : False := by
  let w := s*(H*H)
  let a := guess (w/k)
  let b := a+2
  change (Nat.beq (a%2) 1 && Nat.blt (k*(V*V)*a^3+8*(b*b)) (w*(V*V))
    && Nat.blt (w*(V*V)+8*(b*b)) (k*(V*V)*b^3)) = true at h
  rw [← sq V] at h
  unfold close at hc
  rw [sq H] at hc
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨ha,h₁⟩,h₂⟩ := h
  rcases (show A ≤ a ∨ b ≤ A by unfold b;omega) with t|t
  · exact lower_slot hv hV t (Nat.le_add_right _ _) hc.1 h₁
  exact upper_slot hv hV hA t hc.2 h₂



private def sweep_bin (H V k step : Nat) : Nat → Nat → Nat → Bool
  | 0, 0, _ => true
  | 0, _, s => slot H V k s
  | _ + 1, 0, _ => true
  | _ + 1, 1, s => slot H V k s
  | d + 1, len, s =>
    let half := Nat.div len 2
    sweep_bin H V k step d half s &&
      sweep_bin H V k step d (Nat.sub len half) (Nat.add s (Nat.mul step half))

theorem sweep_bin_ok {H V k step : ℕ} :
    ∀ d len start, len ≤ 2 ^ d → sweep_bin H V k step d len start = true →
      ∀ i, i < len → slot H V k (start + step * i) = true := by
  intro d
  induction d with
  | zero =>
    intro len start hlen h i hi
    have h1 : len = 1 := by simp at hlen; omega
    have hi0 : i = 0 := by omega
    subst h1 hi0
    simpa [sweep_bin] using h
  | succ d ih =>
    intro len start hlen h i hi
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [sweep_bin] using h
    | len' + 2 =>
      change (sweep_bin H V k step d ((len' + 2) / 2) start &&
        sweep_bin H V k step d ((len' + 2) - (len' + 2) / 2) (start + step * ((len' + 2) / 2))) = true at h
      obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hil : i < (len' + 2) / 2
      · exact ih ((len' + 2) / 2) start (by omega) hL i hil
      · have z := ih ((len' + 2) - (len' + 2) / 2) (start + step * ((len' + 2) / 2))
          (by omega) hR (i - (len' + 2) / 2) (by omega)
        have hidx : start + step * ((len' + 2) / 2) + step * (i - (len' + 2) / 2) = start + step * i := by
          have hle : (len' + 2) / 2 ≤ i := by omega
          calc
            start + step * ((len' + 2) / 2) + step * (i - (len' + 2) / 2)
                = start + step * ((len' + 2) / 2 + (i - (len' + 2) / 2)) := by ring
            _ = start + step * i := by rw [Nat.add_sub_of_le hle]
        rwa [hidx] at z

private def band (H V R k : ℕ) : Bool :=
  let d := R / (k ^ 2)
  if k % 2 = 1 then sweep_bin H V k 8 20 (d / 8) 8
  else if k % 4 = 0 then sweep_bin H V k 2 20 ((d + 1) / 2) 1
  else true

private def bands_bin (H V R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, 0, _ => true
  | 0, _, k => band H V R k
  | _ + 1, 0, _ => true
  | _ + 1, 1, k => band H V R k
  | d + 1, len, k =>
    let half := Nat.div len 2
    bands_bin H V R d half k &&
      bands_bin H V R d (Nat.sub len half) (Nat.add k half)

theorem band_ok {H V R k s : ℕ} (hR : R < 2 ^ 20) (h : band H V R k = true) (hk : 0 < k)
    (hs : 0 < s) (hp : parity k s) (hr : k ^ 2 * s ≤ R) : slot H V k s = true := by
  have hsd : s ≤ R / k ^ 2 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have hd_le : R / k ^ 2 ≤ R := Nat.div_le_self R (k ^ 2)
  unfold band at h
  rcases hp with ⟨hk₂, hs₈⟩ | ⟨hk₄, hs₂⟩
  · simp only [hk₂, if_true] at h
    have z := sweep_bin_ok 20 ((R / k ^ 2) / 8) 8 (by omega) h (s / 8 - 1) (by omega)
    rwa [show 8 + 8 * (s / 8 - 1) = s by omega] at z
  · simp only [if_neg (show ¬k % 2 = 1 by omega), Nat.mod_eq_zero_of_dvd hk₄, if_true] at h
    have z := sweep_bin_ok 20 ((R / k ^ 2 + 1) / 2) 1 (by omega) h (s / 2) (by omega)
    rwa [show 1 + 2 * (s / 2) = s by omega] at z

theorem bands_bin_ok {H V R : ℕ} :
    ∀ d len start, len ≤ 2 ^ d → bands_bin H V R d len start = true →
      ∀ i, i < len → band H V R (start + i) = true := by
  intro d
  induction d with
  | zero =>
    intro len start hlen h i hi
    have h1 : len = 1 := by simp at hlen; omega
    have hi0 : i = 0 := by omega
    subst h1 hi0
    simpa [bands_bin] using h
  | succ d ih =>
    intro len start hlen h i hi
    match len with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [bands_bin] using h
    | len' + 2 =>
      change (bands_bin H V R d ((len' + 2) / 2) start &&
        bands_bin H V R d ((len' + 2) - (len' + 2) / 2) (start + (len' + 2) / 2)) = true at h
      obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hil : i < (len' + 2) / 2
      · exact ih ((len' + 2) / 2) start (by omega) hL i hil
      · have z := ih ((len' + 2) - (len' + 2) / 2) (start + (len' + 2) / 2)
          (by omega) hR (i - (len' + 2) / 2) (by omega)
        rwa [show start + (len' + 2) / 2 + (i - (len' + 2) / 2) = start + i by omega] at z

private def empty_window (H V R : ℕ) : Prop :=
  ∀ k s, 0 < k → 0 < s → parity k s → k ^ 2 * s ≤ R → slot H V k s = true

theorem window_ok {H V R : ℕ} (K : ℕ) (hR : R < 2 ^ 20) (hK : R < (K + 1) ^ 2)
    (hKL : K ≤ 2 ^ 12) (h : bands_bin H V R 12 K 1 = true) :
    empty_window H V R := by
  intro k s hk hs hp hr
  have z : k ≤ K := by
    by_contra bad
    have h1 := Nat.pow_le_pow_left (by omega : K + 1 ≤ k) 2
    have h2 : k ^ 2 ≤ k ^ 2 * s := by simpa using Nat.mul_le_mul_left (k ^ 2) hs
    omega
  have hb := bands_bin_ok 12 K 1 hKL h (k - 1) (by omega)
  rw [show 1 + (k - 1) = k by omega] at hb
  exact band_ok hR hb hk hs hp hr

theorem window_bound {k s v l H t : ℕ} (hl : 0 < l) (ht : 0 < t) (hv : l*t ≤ v)
    (hs : 7*(k^2*s)*v^3 ≤ l^3*H) : k^2*s ≤ H/(7*t^3) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l^3 by positivity)
  calc
    _ = 7*(k^2*s)*(l*t)^3 := by ring
    _ ≤ 7*(k^2*s)*v^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 3)
    _ ≤ _ := hs

theorem big_case {n u j c H V t : ℕ} (pair : Pair n u j c)
    (row : 2*(H*core u)=n) (hu : Odd u) (hn : 64 ≤ n) (h4 : 4 ∣ n)
    (ht : 0 < t) (hv : scale (n-1)*t ≤ core u) (hV : V ≤ core u)
    (done : empty_window H V (H/(7*t^3))) : False := by
  obtain ⟨A,B,k,s,p⟩ := make_split pair row
  have hl := p.hl
  have ho : Odd (core u) := by
    apply Nat.odd_iff.mpr
    have hn2 : ¬2 ∣ core u := fun a =>
      (by have h := Nat.odd_iff.mp hu; omega : ¬2 ∣ u) (dvd_trans a (core_dvd u))
    omega
  obtain ⟨ha,hp⟩ := p.even_data ho h4
  have hr := window_bound (by omega) ht hv (p.size hn)
  exact slot_ok (done k s p.hk p.hs hp hr) p.hv hV p.hA ha (p.gap hn)



private theorem win_one :
    empty_window 576460752303423488 86737 (576460752303423488 / (7 * 28912 ^ 3)) :=
  window_ok 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem win_three :
    empty_window 1729382256910270464 28912 (1729382256910270464 / (7 * 28912 ^ 3)) :=
  window_ok 101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem no_60 {u j : ℕ} (hu : Odd u) (hbig : 10 ^ 23 < 2 ^ 60 * u)
    (hj : 3 < j) (hjn : 2 * j ≤ 2 ^ 60 * u)
    (hd1 : u * (2 ^ 60 * u - 1) ∣ 3 * j * (2 ^ 60 * u - j))
    (hd2 : u * (2 ^ 60 * u - 1) * (2 ^ 60 * u - 2) ∣ j * (j - 1) * (j - 2)) : False := by
  let n := 2 ^ 60 * u
  have hu_ge : 86737 ≤ u := by omega
  have hpair : Pair n u j (n - j) :=
    mk_pair hu (dvd_mul_left _ _) hj (by omega) (by omega) hd1 hd2
  have hn64 : 64 ≤ n := by dsimp [n]; omega
  have h4 : 4 ∣ n := dvd_mul_of_dvd_left (by decide : 4 ∣ 2 ^ 60) u
  cases hc : cut u with
  | false =>
    have hcore : core u = u := by simp [core, hc]
    have hrow : 2 * (576460752303423488 * core u) = n := by
      rw [hcore]; dsimp [n]; ring
    have hv : scale (n - 1) * 28912 ≤ core u := by
      rw [hcore]
      rcases scale_cases (n - 1) with hs | hs <;> rw [hs] <;> omega
    exact big_case hpair hrow hu hn64 h4 (by omega) hv (by rw [hcore]; exact hu_ge) win_one
  | true =>
    have h3u : 3 ∣ u := (cut_iff.mp hc).1
    have hcore : core u = u / 3 := by simp [core, hc]
    have h3core : 3 * core u = u := by rw [hcore]; exact Nat.mul_div_cancel' h3u
    have hrow : 2 * (1729382256910270464 * core u) = n := by
      dsimp [n]
      calc 2 * (1729382256910270464 * core u)
          = 2 ^ 60 * (3 * core u) := by ring
        _ = 2 ^ 60 * u := by rw [h3core]
    have hn3 : 3 ∣ n := dvd_mul_of_dvd_right h3u _
    have hsc1 : scale (n - 1) = 1 := by
      have hcutn : cut (n - 1) = false := by
        cases e : cut (n - 1) with
        | false => rfl
        | true =>
          have h3n1 := (cut_iff.mp e).1
          omega
      simp [scale, hcutn]
    have hcore_ge : 28912 ≤ core u := by omega
    have hv : scale (n - 1) * 28912 ≤ core u := by rw [hsc1]; omega
    exact big_case hpair hrow hu hn64 h4 (by omega) hv hcore_ge win_three

end Fin699_60

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1

private def Tall61 (h u j : ℕ) : Prop :=
  58 < h ∧ Odd u ∧ 3 * u ^ 3 < 2 ^ h ∧
  10 ^ 23 < 2 ^ h * u ∧ 3 < j ∧ 2 * j ≤ 2 ^ h * u ∧
  u * (2 ^ h * u - 1) ∣ 3 * j * (2 ^ h * u - j) ∧
  u * (2 ^ h * u - 1) * (2 ^ h * u - 2) ∣ j * (j - 1) * (j - 2)

private def Concl61 (h u j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd ((2 ^ h * u).choose 3) ((2 ^ h * u).choose j)

def H1 : Prop := ∀ h u j : ℕ, Tall61 h u j → h = 61 → Concl61 h u j
def H2 : Prop := ∀ h u j : ℕ, Tall61 h u j → 62 ≤ h → Concl61 h u j

theorem main : H1 → H2 →
    OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h u j hTall h60
  rcases hTall with ⟨hgt, hu, hcube, hbig, hj, hjn, hd1, hd2⟩
  by_cases hh60 : h = 60
  · subst hh60
    exact False.elim (Fin699_60.no_60 hu hbig hj hjn hd1 hd2)
  · have hbase : Tall61 h u j := ⟨hgt, hu, hcube, hbig, hj, hjn, hd1, hd2⟩
    by_cases hh61 : h = 61
    · exact h1 h u j hbase hh61
    · exact h2 h u j hbase (by omega)

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1
