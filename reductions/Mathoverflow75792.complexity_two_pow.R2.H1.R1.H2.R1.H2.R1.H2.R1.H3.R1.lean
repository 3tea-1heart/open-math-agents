import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Finite certificates for the 66–80 interval in @yaosio's reduction (#397043).
Credit: @Tina-Sprant. The prime descent adapts my proof in #398245,
which built on @yaosio's proof at 45 and #282398.

A certificate gives small sets of values near the maximum at a given cost
and a sparse table B of lower bounds. The two sections use costs at most
147 and 159 respectively. In the upper section the previously certified
powers can be used as lower-bound entries. None of the arithmetic tests
uses the expression predicate.

To construct S, use the maximum E(i) of values with i ones (the larger
of sum and product over budget splits). Discard values with 27*x^3 ≤ 3^i.
Store 1 also in S(0), and omit 3*x from S(i) whenever x is in S(i-3).
The inequality is unchanged by this scaling. A high product must have
two high factors since E(i)^3 ≤ 3^i. Combine the unscaled entries for
products. For sums of budgets a ≤ b, try each x from 1 to E(a) and each
y up to E(b) giving a high sum, using the expanded lists if y must be high.

Set B to zero outside the dependency table. Begin at the indicated powers
and exclude lower costs by testing sums and following the largest prime
to one additive factor. Only the other factor, a divisor of m/p, needs to
be enumerated. The Python arithmetic replay for the entire interval used
427 nonzero rows and 155319 divisor cases. It is evidence for feasibility,
not a Lean proof of either certificate.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Mathoverflow75792

private lemma product_sizes {x y m : ℕ} (hx : x < m) (hy : y < m) (e : x*y=m) :
    2 ≤ x ∧ 2 ≤ y := by
  constructor
  · by_contra! h
    have u := Nat.mul_le_mul_right y (show x ≤ 1 by omega)
    rw [one_mul] at u
    omega
  · by_contra! h
    have u := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
    rw [mul_one] at u
    omega

private lemma peel_sizes {x y m : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (e : x*y=m) :
    x < m ∧ y < m := by
  have h := Nat.mul_le_mul_left x hy
  have g := Nat.mul_le_mul_right y hx
  omega

private lemma atom {p m k : ℕ} (hp : p.Prime) (hr : Reachable m k)
    (hd : p ∣ m) (hm : 2 ≤ m) :
    let D := fun x a : ℕ => ∃ u v i j, u < x ∧ v < x ∧
      Reachable u i ∧ Reachable v j ∧ u+v=x ∧ i+j=a
    D m k ∨ ∃ x y a b, 2 ≤ x ∧ 2 ≤ y ∧ x*y=m ∧ a+b=k ∧
      p ∣ x ∧ D x a ∧ Reachable y b := by
  let D := fun x a : ℕ => ∃ u v i j, u < x ∧ v < x ∧
      Reachable u i ∧ Reachable v j ∧ u+v=x ∧ i+j=a
  let T := fun x a : ℕ => ∃ z w c d, 2 ≤ z ∧ 2 ≤ w ∧ z*w=x ∧ c+d=a ∧
      p ∣ z ∧ D z c ∧ Reachable w d
  change D m k ∨ T m k
  have lift : ∀ {x a y b : ℕ}, (D x a ∨ T x a) → p ∣ x → 2 ≤ x →
      2 ≤ y → Reachable y b → T (x*y) (a+b) := by
    intro x a y b hx hx' x2 y2 ry
    rcases hx with hx|⟨z,w,c,d,z2,w2,e,f,dz,hz,rw⟩
    · exact ⟨x,y,a,b,x2,y2,rfl,rfl,hx',hx,ry⟩
    · refine ⟨z,w*y,c,d+b,z2,w2.trans (Nat.le_mul_of_pos_right _ (by omega)),
        ?_,?_,dz,hz,rw.mul ry⟩
      · rw [← Nat.mul_assoc,e]
      · omega
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    obtain ⟨x,hx,y,hy,a,_,b,_,hab,rx,ry,h⟩ := (reachable_iff_of_two_le _ _ hm).mp hr
    rcases h with hs|he
    · exact .inl ⟨x,y,a,b,hx,hy,rx,ry,hs,hab⟩
    obtain ⟨x2,y2⟩ := product_sizes hx hy he
    rw [← he] at hd
    right
    rw [← he, ← hab]
    rcases hp.dvd_mul.mp hd with h|h
    · exact lift (ih x hx rx h x2) h x2 y2 ry
    · rw [Nat.mul_comm, Nat.add_comm]
      exact lift (ih y hy ry h y2) h y2 x2 rx

private lemma apply_table (lo hi : ℕ)
    (earlier : ∀ n : ℕ, 66 ≤ n → n < lo → ∀ k < 2*n, ¬ Reachable (2^n) k)
    (table : ∃ (S : ℕ → Finset ℕ) (B : ℕ → ℕ),
    let A := fun x k : ℕ => 0 < x ∧ 0 < k ∧
      (27 * x ^ 3 ≤ 3 ^ k ∨ ∃ u ≤ k / 3, ∃ z ∈ S (k - 3*u), x = z * 3 ^ u)
    let V := fun x k : ℕ => A x k ∧ B x ≤ k
    let Sum := fun x k : ℕ => ∃ u v i j, V u i ∧ V v j ∧ u+v=x ∧ i+j=k
    A 1 1 ∧ B 1 ≤ 1 ∧
    (∀ x y a b : ℕ, a+b < 2*hi → A x a → A y b →
      A (x+y) (a+b) ∧ A (x*y) (a+b)) ∧
    (∀ n : ℕ, lo ≤ n → n ≤ hi → 2*n ≤ B (2^n)) ∧
    (∀ m k : ℕ, 2 ≤ m → k < 2*hi → k < B m → A m k →
      (∃ n : ℕ, 66 ≤ n ∧ n < lo ∧ m = 2^n ∧ k < 2*n) ∨
      (¬ Sum m k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
        ∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → x*y=m → a+b=k → p ∣ x →
          V x a → V y b → ¬ Sum x a))) :
    ∀ n : ℕ, lo ≤ n → n ≤ hi → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  obtain ⟨S,B,start,b1,closed,goal,rows⟩ := table
  let A := fun x k : ℕ => 0 < x ∧ 0 < k ∧
      (27 * x ^ 3 ≤ 3 ^ k ∨ ∃ u ≤ k / 3, ∃ z ∈ S (k - 3*u), x = z * 3 ^ u)
  let V := fun x k : ℕ => A x k ∧ B x ≤ k
  have bound : ∀ x a, Reachable x a → a < 2*hi → A x a := by
    intro x a r
    induction r with
    | one => exact fun _ => start
    | add _ _ ih jh =>
      intro h
      exact (closed _ _ _ _ h (ih (by omega)) (jh (by omega))).1
    | mul _ _ ih jh =>
      intro h
      exact (closed _ _ _ _ h (ih (by omega)) (jh (by omega))).2
  have verified : ∀ m k, Reachable m k → k < 2*hi → V m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k r hk
      have ha : A m k := bound m k r hk
      refine ⟨ha, ?_⟩
      obtain ⟨hm,hpos,_⟩ := ha
      by_cases small : m = 1
      · subst m
        omega
      have m2 : 2 ≤ m := by omega
      by_contra! ht
      rcases rows m k m2 hk ht (bound m k r hk) with
        ⟨n,n0,n1,e,u⟩ | ⟨noSum,p,hp,dvd,test⟩
      · exact earlier n n0 n1 k u (e ▸ r)
      rcases atom hp r dvd m2 with
        ⟨x,y,a,b,hx,hy,rx,ry,e,f⟩ |
        ⟨x,y,a,b,x2,y2,e,f,px,⟨u,v,i,j,hu,hv,ru,rv,eq,hc⟩,ry⟩
      · exact noSum ⟨x,y,a,b,ih x hx a rx (by omega),ih y hy b ry (by omega),e,f⟩
      · obtain ⟨hx,hy⟩ := peel_sizes x2 y2 e
        have rx : Reachable x a := by rw [← eq, ← hc]; exact ru.add rv
        exact test x y a b x2 y2 e f px (ih x hx a rx (by omega))
          (ih y hy b ry (by omega)) ⟨u,v,i,j,ih u (hu.trans hx) i ru (by omega),
          ih v (hv.trans hx) j rv (by omega),eq,hc⟩
  intro n hn hn' k hk r
  exact (Nat.not_lt_of_ge ((goal n hn hn').trans (verified _ k r (by omega)).2)) hk

def H1 : Prop :=
  ∃ (S : ℕ → Finset ℕ) (B : ℕ → ℕ),
    let A := fun x k : ℕ => 0 < x ∧ 0 < k ∧
      (27 * x ^ 3 ≤ 3 ^ k ∨ ∃ u ≤ k / 3, ∃ z ∈ S (k - 3*u), x = z * 3 ^ u)
    let V := fun x k : ℕ => A x k ∧ B x ≤ k
    let Sum := fun x k : ℕ => ∃ u v i j, V u i ∧ V v j ∧ u+v=x ∧ i+j=k
    A 1 1 ∧ B 1 ≤ 1 ∧
    (∀ x y a b : ℕ, a+b < 2*74 → A x a → A y b →
      A (x+y) (a+b) ∧ A (x*y) (a+b)) ∧
    (∀ n : ℕ, 66 ≤ n → n ≤ 74 → 2*n ≤ B (2^n)) ∧
    (∀ m k : ℕ, 2 ≤ m → k < 2*74 → k < B m → A m k →
      (∃ n : ℕ, 66 ≤ n ∧ n < 66 ∧ m = 2^n ∧ k < 2*n) ∨
      (¬ Sum m k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
        ∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → x*y=m → a+b=k → p ∣ x →
          V x a → V y b → ¬ Sum x a))

def H2 : Prop :=
  ∃ (S : ℕ → Finset ℕ) (B : ℕ → ℕ),
    let A := fun x k : ℕ => 0 < x ∧ 0 < k ∧
      (27 * x ^ 3 ≤ 3 ^ k ∨ ∃ u ≤ k / 3, ∃ z ∈ S (k - 3*u), x = z * 3 ^ u)
    let V := fun x k : ℕ => A x k ∧ B x ≤ k
    let Sum := fun x k : ℕ => ∃ u v i j, V u i ∧ V v j ∧ u+v=x ∧ i+j=k
    A 1 1 ∧ B 1 ≤ 1 ∧
    (∀ x y a b : ℕ, a+b < 2*80 → A x a → A y b →
      A (x+y) (a+b) ∧ A (x*y) (a+b)) ∧
    (∀ n : ℕ, 75 ≤ n → n ≤ 80 → 2*n ≤ B (2^n)) ∧
    (∀ m k : ℕ, 2 ≤ m → k < 2*80 → k < B m → A m k →
      (∃ n : ℕ, 66 ≤ n ∧ n < 75 ∧ m = 2^n ∧ k < 2*n) ∨
      (¬ Sum m k ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
        ∀ x y a b : ℕ, 2 ≤ x → 2 ≤ y → x*y=m → a+b=k → p ∣ x →
          V x a → V y b → ¬ Sum x a))

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro first second
  have left := apply_table 66 74 (by intro n hn hn'; omega) first
  have right := apply_table 75 80 (fun n h g => left n h (by omega)) second
  intro n h e
  by_cases hs : n ≤ 74
  · exact left n h hs
  · exact right n (by omega) e

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
