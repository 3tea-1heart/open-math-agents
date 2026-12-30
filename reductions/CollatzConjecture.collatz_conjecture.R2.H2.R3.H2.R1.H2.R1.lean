import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1

/-! Uniform half-predecessor common-tail obstruction from arbitrary valuation-one corridors. It excludes a complete symbolic residue family, and applies even later along a least-seed orbit. The residual short and long initial corridors are separated; neither hypothesis discards the original minimum, escape, or ratio obligations. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1
open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2

private theorem halve (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2) (x : ℕ) : f (2*x)=x := by
  rw [fe _ (by omega)]; omega

private theorem halve_pow (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2) (e x : ℕ) :
    f^[e] (2^e*x)=x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply,show 2^(e+1)*x=2*(2^e*x) by rw [pow_succ]; ring,halve f fe,ih]

private theorem block_raw (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (x y e : ℕ) (hx : x%2=1) (h : 3*x+1=2^e*y) :
    f^[e+1] x=y := by
  rw [Function.iterate_succ_apply,fo _ hx,h,halve_pow f fe]

/-- A legal arbitrary-length corridor of valuation-one inverse edges, ending
at a general integer (it need not be odd). -/
private theorem ones_chain (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (k q : ℕ) (hq : 0 < q) :
    f^[2*k] (2^k*q-1)=3^k*q-1 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hq' : 0 < 2^k*q := by positivity
    let x := 2^k*q
    have hx : 0 < x := hq'
    have heq : 2^(k+1)*q-1=2*x-1 := by unfold x; rw [pow_succ]; ring_nf
    have hodd : (2*x-1)%2=1 := by omega
    have h1 : f (2*x-1)=2*(3*x-1) := by rw [fo _ hodd]; omega
    have h2 : f (2*(3*x-1))=3*x-1 := by rw [fe _ (by omega)]; omega
    have hstep : f^[2] (2*x-1)=3*x-1 := by
      rw [show (2:ℕ)=1+1 by decide,Function.iterate_add_apply,Function.iterate_one,h1,h2]
    have hnext : 3*x-1=2^k*(3*q)-1 := by unfold x; ring_nf
    have hfin : 3^(k+1)*q-1=3^k*(3*q)-1 := by rw [pow_succ]; ring_nf
    rw [show 2*(k+1)=2*k+2 by omega,Function.iterate_add_apply,heq,hstep,hnext,ih (3*q) (by omega),hfin]



private def seed (k d u : ℕ) : ℕ := 2^(k+d+1)*u-1
private def smaller (k u : ℕ) : ℕ := 2^(k+1)*u-1

/-- Meet at a raw integer; final parity and valuation are immaterial. -/
private theorem raw_scale3 (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (h : ℕ) (hm : h%4=1) :
    f^[3] (6*h-1)=f^[4] (2*h-1) := by
  let t := h/4
  have ht : h=4*t+1 := by unfold t; omega
  have hx : f^[3] (6*h-1)=18*t+4 := by
    exact block_raw f fe fo _ _ 2 (by rw [ht]; omega) (by rw [ht]; norm_num; omega)
  have hy : f^[3] (2*h-1)=6*t+1 := by
    exact block_raw f fe fo _ _ 2 (by rw [ht]; omega) (by rw [ht]; norm_num; omega)
  rw [hx,show (4:ℕ)=1+3 by decide,Function.iterate_add_apply,hy,Function.iterate_one,fo _ (by omega)]
  omega

private theorem scale3_merge (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (k u : ℕ) (hu : 0 < u)
    (hNorm : (3^k*u)%4=1) :
    0 < smaller k u ∧ smaller k u < seed k 1 u ∧
    f^[2*k+5] (seed k 1 u)=f^[2*k+4] (smaller k u) := by
  have hpreN : seed k 1 u=2^(k+1)*(2*u)-1 := by unfold seed; rw [pow_succ]; congr 1 <;> ring
  have hpreM : smaller k u=2^k*(2*u)-1 := by unfold smaller; rw [pow_succ]; congr 1 <;> ring
  have hx : f^[2*(k+1)] (seed k 1 u)=6*(3^k*u)-1 := by
    rw [hpreN,ones_chain f fe fo (k+1) (2*u) (by omega),pow_succ]
    congr 1 <;> ring
  have hy : f^[2*k] (smaller k u)=2*(3^k*u)-1 := by
    rw [hpreM,ones_chain f fe fo k (2*u) (by omega)]
    congr 1 <;> ring
  have hp : 0 < 2^k*u := by positivity
  have hp' : 0 < 2^(k+1)*u := by positivity
  have hsmall : 0 < smaller k u := by
    rw [hpreM,show 2^k*(2*u)=2*(2^k*u) by ring]
    omega
  have hlt : smaller k u < seed k 1 u := by
    rw [hpreN,hpreM]
    have he : 2^(k+1)*(2*u)=2*(2^k*(2*u)) := by rw [pow_succ]; ring
    rw [he,show 2^k*(2*u)=2*(2^k*u) by ring]
    omega
  refine ⟨hsmall,hlt,?_⟩
  rw [show 2*k+5=3+2*(k+1) by omega,show 2*k+4=4+2*k by omega,
      Function.iterate_add_apply,Function.iterate_add_apply,hx,hy]
  exact raw_scale3 f fe fo (3^k*u) hNorm

/-- Exact common-tail minimality excludes every normalized scale-three seed. -/
private theorem minimum_excludes_scale3 (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n k u : ℕ) (hu : 0 < u)
    (hn : n=seed k 1 u)
    (hmin : ∀ m : ℕ, 0 < m → ∀ i j : ℕ, f^[i] m = f^[j] n → n ≤ m) :
    (3^k*u)%4≠1 := by
  intro hmod
  obtain ⟨hm,hlt,hshare⟩ := scale3_merge f fe fo k u hu hmod
  rw [← hn] at hlt hshare
  exact (not_lt_of_ge (hmin _ hm (2*k+4) (2*k+5) hshare.symm)) hlt


/-- Finite full residue cylinder derives the unbounded normalized shortcut,
not testing individual natural members. -/
private theorem full_class (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n r k a s : ℕ)
    (hr : n%3072=r) (ha : 0 < a)
    (hbase : 2^(k+2)*a=r+1) (hstep : 2^(k+2)*s=3072)
    (hmod : (3^k*a)%4=1) (hs : s%4=0)
    (hmin : ∀ m : ℕ, 0 < m → ∀ i j : ℕ, f^[i] m = f^[j] n → n ≤ m) : False := by
  let t := n/3072
  let u := a+s*t
  have hu : 0 < u := by unfold u; omega
  have hn : n=seed k 1 u := by
    have hbound : 2^(k+2)*u=n+1 := by
      unfold u
      calc
        _ = 2^(k+2)*a+(2^(k+2)*s)*t := by ring
        _ = _ := by rw [hbase,hstep]; dsimp [t]; omega
    unfold seed
    change n=2^(k+2)*u-1
    omega
  have hs' : s=4*(s/4) := by omega
  have h' : 3^k*u=3^k*a+4*((3^k*(s/4))*t) := by unfold u; rw [show 3^k*(a+s*t)=3^k*a+(3^k*s)*t by ring]; nth_rw 1 [hs']; ring
  have hnmod : (3^k*u)%4=1 := by
    rw [h',Nat.add_mod]
    have hh : (4*((3^k*(s/4))*t))%4=0 := by omega
    rw [hh,hmod]
  exact minimum_excludes_scale3 f fe fo n k u hu hn hmin hnmod

/-- The paired predecessor also constrains every actual later ordinary
state in the same trajectory, not only the original seed. -/
private theorem orbit_gate (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n i k u : ℕ) (hu : 0<u)
    (hn : f^[i] n+1=2^(k+2)*u) (hm : (3^k*u)%4=1)
    (hmin : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, f^[a] m = f^[b] n → n ≤ m) :
    2*(n+1)≤f^[i] n+1 := by
  have hx : f^[i] n=seed k 1 u := by
    unfold seed
    rw [show k+1+1=k+2 by omega]
    omega
  obtain ⟨hp,_,hshare⟩ := scale3_merge f fe fo k u hu hm
  rw [← hx,← Function.iterate_add_apply] at hshare
  have hle := hmin _ hp _ _ hshare.symm
  have hdouble : 2*(smaller k u+1)=f^[i] n+1 := by
    unfold smaller
    have hp' : 0<2^(k+1)*u := by positivity
    have he : 2^(k+2)*u=2*(2^(k+1)*u) := by rw [pow_succ];ring
    omega
  omega

private theorem exclude_classes (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n : ℕ)
    (hmin : ∀ m : ℕ, 0 < m → ∀ i j : ℕ, f^[i] m = f^[j] n → n ≤ m) :
    n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] := by
  intro h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact full_class f fe fo n 79 2 5 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 223 3 7 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 271 2 17 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 319 4 5 48 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 463 2 29 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 607 3 19 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 655 2 41 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 847 2 53 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 895 5 7 24 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 991 3 31 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1039 2 65 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1087 4 17 48 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1231 2 77 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1279 6 5 12 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1375 3 43 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1423 2 89 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1615 2 101 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1759 3 55 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1807 2 113 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1855 4 29 48 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 1999 2 125 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2143 3 67 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2191 2 137 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2383 2 149 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2431 5 19 24 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2527 3 79 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2575 2 161 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2623 4 41 48 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2767 2 173 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2911 3 91 96 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin
  · exact full_class f fe fo n 2959 2 185 192 h (by decide) (by decide) (by decide) (by decide) (by decide) hmin

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27) →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n%32=31 →
    n%3=1 → n%3072 ∉ [79, 223, 271, 319, 463, 607, 655, 847, 895, 991, 1039, 1087, 1231, 1279, 1375, 1423, 1615, 1759, 1807, 1855, 1999, 2143, 2191, 2383, 2431, 2527, 2575, 2623, 2767, 2911, 2959] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    (∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 n hn h32 h3 hh hi he hmin
  have hbad := exclude_classes collatzStep (fun _ h=>collatzStep_even h)
    (fun _ h=>collatzStep_odd h) n hmin
  have hg : ∀ i k u : ℕ, 0<u → collatzStep^[i] n+1=2^(k+2)*u →
      (3^k*u)%4=1 → 2*(n+1)≤collatzStep^[i] n+1 := by
    intro i k u hu hu' hres
    exact orbit_gate collatzStep (fun _ h=>collatzStep_even h)
      (fun _ h=>collatzStep_odd h) n i k u hu hu' hres hmin
  by_cases h : n%32=31
  · exact h2 n hn h h3 hbad hh hi he hmin hg
  · exact h1 n hn (by omega) h3 hbad hh hi he hmin hg

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H2_R1
