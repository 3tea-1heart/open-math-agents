import OMAReductions.R_oeis_a095223_R1_H2_R1

-- Step oeis-a095223.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a095223.R1.H2.R1
-- Credit: @ErwinTxp
-- OEIS A095223, https://oeis.org/A095223
-- Credit: @jdehorty for this shorter proof, prepared with OpenAI Codex.
-- Source: https://oeis.org/A095223
/-!
The first proof by @ErwinTxp (#387964) uses an invariant on the greedy
path. Credit to @perturbedmuffin and @walterreade for the reductions,
and @chrisneeley (#368139) for the complementary case and the positions.

The Number Rosette approach (https://doi.org/10.5281/zenodo.24490947)
tests first returns among powers modulo a proposed prime gap. Here we
share a single table of orders across all jumps, prove it sound by
strong induction, and exclude intervening gaps by a pool of explicit
proper divisors. The radix-16 walk comes from my proof in #384582.
The bounds only cover the indicated indices through 307.
-/
namespace RosettePath
open Nat (fib)

private def walk (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, t => ((walk n b h (t/16))^16 * b^(t%16)) % n

private lemma unfold_walk (n b h t : ℕ) (ht : t < 16^h) :
    (walk n b h t : ZMod n) = (b : ZMod n)^t := by
  induction h generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this,walk]
  | succ h ih =>
    rw [pow_succ] at ht
    rw [walk, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ (by omega),
        ← pow_mul, ← pow_add, show t/16*16+t%16=t by omega]

-- A row records the witness and a complete factorization of the return time.
private def table : List (ℕ × List ℕ) := [
  (2,[2,5,13]),
  (13,[2,5,5,47]),
  (11,[2,2,3,7,19]),
  (13,[2,3,79,89]),
  (3,[2,3,3,11]),
  (5,[2,2,2,2,3,3,199]),
  (2,[2,3,3,5,11,11]),
  (5,[2,11,31,10891]),
  (5,[2,7427663]),
  (11,[2,2,2,2,2,2,2,2,3]),
  (6,[2,3,3,5,19,41]),
  (7,[2,2,2,2,3,3,769,70111]),
  (5,[2,2,2,2,2,2,3]),
  (2,[2,2,5,5]),
  (2,[2,2,3,3,3,7]),
  (3,[2,2,2,2,757]),
  (3,[2,3,13,17]),
  (5,[2,3,1327]),
  (7,[2,7963,12113]),
  (19,[2,2,2,2,2,3,7,192911639]),
  (2,[2,3,37,43]),
  (5,[2,2,2,2,2,2,2,3,17,17]),
  (3,[2,3,3,5,110977]),
  (10,[2,2,2,2,3,7]),
  (3,[2,3,3,7,337]),
  (10,[2,2,2,3,7,9547,42463,9987931,129636621409]),
  (17,[2,5,13,83,101,193,88184065169146226689917197593]),
  (3,[2,2,2,29]),
  (2,[2,5,7,7]),
  (7,[2,5,5,491]),
  (5,[2,24551]),
  (13,[2,2,2,3,5,11]),
  (3,[2,3,1321]),
  (3,[2,2,2,2,2,2,7927]),
  (5,[2,3,7,17,29]),
  (2,[2,7,20707,507329]),
  (11,[2,2,2,2,3,3,7]),
  (2,[2,2,3,59]),
  (2,[2,13,17]),
  (5,[2,443]),
  (3,[2,3,19,887]),
  (5,[2,17,101119]),
  (3,[2,2,2,2,23,3438047]),
  (13,[2,2,2,2,3,37,709,1265201297]),
  (2,[2,7,1009,147073662443,1593121229961649]),
  (2,[2,2,11,23,31,47,233,49103,3309809014010967324463646809883]),
  (2,[2,2,3,3,71]),
  (2,[2,3,3,2557]),
  (13,[2,2,2,3,3,3,59,61,46027]),
  (2,[2,2,73]),
  (2,[2,293]),
  (5,[2,587,35780653369]),
  (6,[2,2,3,47,42006487055207]),
  (2,[2,3,23]),
  (7,[2,3,3,3,3,5,59]),
  (3,[2,2,2,7,23,139,47791]),
  (2,[2,5,5,8556118313]),
  (5,[2,2,2,2,2,3,7]),
  (2,[2,2,673]),
  (6,[2,3,3,3,5]),
  (2,[2,2,31,53,271,2693]),
  (5,[2,3,4796265317]),
  (3,[2,2,2,2,28777591903]),
  (11,[2,2,2,2,3,5,5,5,31,1321,427805915651,460441470449]),
  (5,[2,3,17]),
  (3,[2,3,19,103]),
  (13,[2,5,11743]),
  (2,[2,3,3,3,7]),
  (2,[2,3,7,379,117431,23691658699136749,48399065879853793134824948094001])]

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,73,79,83,89]
private def book := small ++ table.map (fun r => r.2.prod + 1)

set_option maxRecDepth 4096 in
private lemma checks : ∀ r ∈ table,
    let k := r.2.prod
    0 < k ∧ k < 16^48 ∧ walk (k+1) r.1 48 k = 1 ∧
    ∀ q ∈ r.2, q ∈ book ∧ walk (k+1) r.1 48 (k/q) ≠ 1 := by decide +kernel

private lemma prime (p : ℕ) (h : p ∈ book) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases List.mem_append.mp h with hm|hm
    · exact (by decide +kernel : ∀ n ∈ small, Nat.Prime n) _ hm
    obtain ⟨⟨a,L⟩,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp,hs,he,hq⟩ := checks (a,L) hr
    change 0 < L.prod at hp
    apply lucas_primality (L.prod+1) (a : ZMod (L.prod+1))
    · rw [Nat.add_sub_cancel, ← unfold_walk _ _ 48 _ hs,he,Nat.cast_one]
    intro q primeq dvd
    rw [Nat.add_sub_cancel] at dvd ⊢
    obtain ⟨r,hr',hqr⟩ := (Prime.dvd_prod_iff primeq.prime).mp dvd
    have rp := ih r (Nat.lt_succ_of_le (Nat.le_of_dvd hp (List.dvd_prod hr'))) (hq r hr').1
    have hmem : q ∈ L := ((Nat.prime_dvd_prime_iff_eq primeq rp).mp hqr).symm ▸ hr'
    intro eq
    rw [← unfold_walk _ _ 48 _ ((Nat.div_le_self _ _).trans_lt hs),
      ← Nat.cast_one (R := ZMod (L.prod+1)),ZMod.natCast_eq_natCast_iff'] at eq
    apply (hq q hmem).2
    simpa only [walk,Nat.mod_mod,Nat.mod_eq_of_lt (Nat.succ_lt_succ hp)] using eq

private def gaps : List (ℕ × ℕ) := [(2,4),(4,5),(5,6),(6,7),(7,12),(12,13),(13,18),(18,19),(19,24),(24,25),(25,36),(36,49),(49,180),(180,211),(211,276),(276,308)]
private def factors : List ℕ := [2,3,5,7,11,13,29,37,43,53,59,73,89,101,103,149,179,181,199,227,233,277,331,359,521,607,787,1361,1597,1907,6257,6709,8689,10369,21481,99251,239441,36823771,429718981,4405291409,1030142028151,184236592132584877,505471005740691524853293621]

-- Endpoint 308 is a sentinel. Its gap need not be prime.
set_option maxRecDepth 4096 in
private theorem path : ∀ e ∈ gaps,
    2 ≤ e.1 ∧
    (∀ k ∈ List.range' (e.1+1) (e.2-e.1-1),
      let n := fib k - fib e.1
      n < 2 ∨ ∃ d ∈ factors, 2 ≤ d ∧ d < n ∧ d ∣ n) ∧
    (e.2 ≤ 307 → (fib e.2 - fib e.1) ∈ book ∧ ∃ s ∈ gaps, s.1 = e.2) ∧
    (7 ≤ e.1 → ¬3 ∣ e.1 → e.2 ≤ 307 ∧ e.1+3 ≤ e.2 ∧ ¬2 ∣ e.2-e.1 ∧
       3 ∣ e.2 ∧ Nat.gcd e.1 e.2 ≤ 2) := by decide +kernel

private def Step (x y : ℕ) := IsLeast {z : ℕ | (∃ k, fib k = z) ∧ (z-x).Prime} y

private theorem reach {x : ℕ} (r : Relation.ReflTransGen Step 1 x) :
    fib 307 < x ∨ ∃ e ∈ gaps, x = fib e.1 := by
  induction r with
  | refl => exact .inr ⟨(2,4),by decide,rfl⟩
  | @tail x y _ h ih =>
    have lt := Nat.lt_of_sub_pos h.1.2.pos
    rcases ih with high|⟨e,he,rfl⟩
    · exact .inl (high.trans lt)
    by_cases high : fib 307 < y
    · exact .inl high
    obtain ⟨k,rfl⟩ := h.1.1
    obtain ⟨lo,skip,jump,_⟩ := path e he
    have hk := (Nat.fib_lt_fib lo).mp lt
    have hj : e.2 ≤ k := by
      by_contra! hlt
      have mem : k ∈ List.range' (e.1+1) (e.2-e.1-1) := by
        rw [List.mem_range']
        exact ⟨k-(e.1+1),by omega,by rw [one_mul];omega⟩
      rcases skip k mem with bad|⟨d,_,hd,hs,dv⟩
      · exact bad.not_ge h.1.2.two_le
      · exact Nat.not_prime_of_dvd_of_lt dv hd hs h.1.2
    obtain ⟨hp,s,hs,eq⟩ := jump (hj.trans (not_lt.mp fun l =>
      high ((Nat.fib_lt_fib (by decide : 2 ≤ 307)).mpr l)))
    refine .inr ⟨s,hs,?_⟩
    rw [eq]
    exact le_antisymm (h.2 ⟨⟨_,rfl⟩,prime _ hp⟩) (Nat.fib_mono hj)

end RosettePath

open RosettePath in
theorem OMA.solution : OMA.R_oeis_a095223_R1_H2_R1.H1 := by
  intro i lo hi h3 r _
  rcases reach r with h|⟨e,he,eq⟩
  · exact (h.not_ge (Nat.fib_mono hi)).elim
  obtain ⟨a,_,b,c⟩ := path e he
  have : i = e.1 := Nat.fib_strictMonoOn.injOn (show 2 ≤ i by omega) a eq
  subst i
  obtain ⟨u,v,w,s,t⟩ := c lo h3
  exact ⟨e.2,v,w,s,t,prime _ (b u).1⟩
