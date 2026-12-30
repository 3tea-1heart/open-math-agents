import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3_H1_R1
import Mathlib

/-!
Finite helpful-pair covers for all primes n from 7 through 300.
Credit: @mjkang-estrella.

Original question: https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Moser_equation
P. Moree, Moser's mathemagical work on the equation, section 5 on helpful pairs:
https://pure.mpg.de/pubman/item/item_3121142_3/component/file_3121143/Moree_Moser_oa_2013.pdf#page=11
This formalizes the finite part of @William7743's covering proposal
https://lefttosolve.com/r/80454#reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.lean
(with earlier work of @rickmanelius cited there), split at n = 300 by @walterreade:
https://lefttosolve.com/r/141527#reductions/ErdosMoser.erdos_moser_conjecture.R1.H2.R3.H1.R1.lean

Use L = lcm(120, 1, ..., n-1) and M = L n. Every relevant residue
has form L t for 1 ≤ t < n. A short Python search (math.lcm,
sympy.isprime, modular powering) tried p = k n + 1 with k even, k ∣ L,
in increasing order. Each byte here is a successful k, least-significant
byte first. Only the k values are supplied. Lean checks the primality,
congruences and nonvanishing tests for every residue.

To save a factor of two, check from j = (p-1)/2 down to 1. Set S(j) =
sum of r-th powers strictly below j, and s = sum already visited.
We verify that the full half-sum is zero, so S(j) = -s - j^r.
Reflection then gives S(p-j) = s. It suffices to exclude s = j^r
and s + 2 j^r = 0 modulo p. Track the sum for r-1 at the same time.
The cases on positive running sums keep evaluated numerals in the loop.
-/
namespace Help300
open Nat
private def pm (p r i : ℕ) :=
  let x := Nat.mod (Nat.pow i (Nat.div (Nat.div r 64) 64)) p
  let y := Nat.mod (Nat.mul (Nat.pow x 64) (Nat.pow i (Nat.mod (Nat.div r 64) 64))) p
  Nat.mod (Nat.mul (Nat.pow y 64) (Nat.pow i (Nat.mod r 64))) p
private def check (p r : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun s h => !(Nat.beq (Nat.mod s p) 0) || Nat.beq (Nat.mod h p) 0) (fun i f s h =>
    let j := Nat.succ i
    let a := pm p r j
    let z := Nat.mul a j
    let v := Nat.add s z
    Nat.beq (Nat.mod s p) (Nat.mod z p) ||
    Nat.beq (Nat.mod (Nat.add v z) p) 0 ||
    Nat.casesOn (motive:= fun _ => Bool) v true (fun s' =>
      Nat.casesOn (motive:= fun _ => Bool) (Nat.add h a) true (fun h' =>
        f (Nat.succ s') (Nat.succ h'))))
private def test (p r : ℕ) := !(check p (r-1) (p/2) 0 0)

open Finset
private lemma pm_eq (p k i : ℕ) : pm p k i = i^k % p := by
  have step : ∀ t z : ℕ, z ≡ i^(t/64) [MOD p] →
      (z^64 * i^(t%64)) % p ≡ i^t [MOD p] := by
    intro t z h
    refine (Nat.mod_modEq _ _).trans (((h.pow 64).mul_right (i^(t%64))).trans ?_)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod' t 64]
  have h := step (k/64) _ (Nat.mod_modEq _ p)
  exact (Nat.mod_mod _ p).symm.trans (step k _ h)

private lemma check_step {p k i s h : ℕ} (e : check p k (i+1) s h = false) :
    let a := pm p k (i+1)
    let z := a * (i+1)
    s % p ≠ z % p ∧ (s+z+z)%p ≠ 0 ∧ check p k i (s+z) (h+a) = false := by
  let a := pm p k (i+1)
  let z := a * (i+1)
  change (Nat.beq (s % p) (z % p) || Nat.beq ((s+z+z)%p) 0 ||
    Nat.casesOn (motive:= fun _ => Bool) (s+z) true (fun x =>
      Nat.casesOn (motive:= fun _ => Bool) (h+a) true (fun y =>
        check p k i (x+1) (y+1)))) = false at e
  simp only [Bool.or_eq_false_iff] at e
  refine ⟨?_,?_,?_⟩
  · intro E
    exact Bool.noConfusion ((Nat.beq_eq.mpr E).symm.trans e.1.1)
  · intro E
    exact Bool.noConfusion ((Nat.beq_eq.mpr E).symm.trans e.1.2)
  · change check p k i (s+z) (h+a) = false
    have E := e.2
    generalize s+z = u, h+a = w at E ⊢
    cases u <;> cases w <;> first | exact E | exact Bool.noConfusion E

private def S (p r t : ℕ) : ZMod p := ∑ i ∈ range t, (i : ZMod p)^r

private lemma S_succ (p r t : ℕ) : S p r (t+1) = S p r t + (t : ZMod p)^r :=
  sum_range_succ _ _

private lemma sound {p r t s h : ℕ} (hr : 2 ≤ r)
    (e : check p (r-1) t s h = false) :
    S p r (t+1) + (s : ZMod p) = 0 ∧
    (h + ∑ i ∈ range t, (i+1)^(r-1)) % p ≠ 0 ∧
    (∀ b : ℕ, 1 ≤ b → b ≤ t → S p r b ≠ (b:ZMod p)^r) ∧
    (∀ b : ℕ, 1 ≤ b → b ≤ t → S p r (b+1) + (b:ZMod p)^r ≠ 0) := by
  induction t generalizing s h with
  | zero =>
    change (!(Nat.beq (s%p) 0) || Nat.beq (h%p) 0) = false at e
    simp only [Bool.or_eq_false_iff,Bool.not_eq_false',Nat.beq_eq] at e
    refine ⟨?_,?_,fun b hb he => by omega,fun b hb he => by omega⟩
    · have z := (ZMod.natCast_eq_zero_iff s p).mpr (Nat.dvd_of_mod_eq_zero e.1)
      simp [S,z,zero_pow (by omega : r ≠ 0)]
    · simpa using show h % p ≠ 0 from fun E =>
        Bool.noConfusion ((Nat.beq_eq.mpr E).symm.trans e.2)
  | succ t ih =>
    let a := pm p (r-1) (t+1)
    let z := a * (t+1)
    obtain ⟨e₁,e₂,e₃⟩ := check_step e
    obtain ⟨hx,hy,hu,hv⟩ := ih e₃
    have wa : (a : ZMod p) = ((↑(t+1:ℕ)) : ZMod p)^(r-1) := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, show a = _ from pm_eq p (r-1) (t+1)]
      exact Nat.mod_modEq _ _
    have wz : (z : ZMod p) = ((↑(t+1:ℕ)) : ZMod p)^r := by
      rw [show z = a * (t+1) from rfl,Nat.cast_mul,wa,← pow_succ,Nat.sub_add_cancel (by omega)]
    change S p r (t+1) + ((↑(s+z:ℕ)) : ZMod p) = 0 at hx
    rw [Nat.cast_add,wz] at hx
    refine ⟨?_,?_,?_,?_⟩
    · rw [S_succ p r (t+1)]
      exact (by linear_combination hx)
    · rw [sum_range_succ,← add_assoc,add_right_comm]
      intro hh
      apply hy
      have eq : h + a + (∑ i ∈ range t, (i+1)^(r-1)) ≡
          h + (t+1)^(r-1) + (∑ i ∈ range t, (i+1)^(r-1)) [MOD p] :=
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using wa)).add_left h |>.add_right _
      exact Eq.trans eq hh
    · intro b hb hbt
      rcases hbt.eq_or_lt with rfl|hlt
      · intro hh
        apply e₂
        apply Nat.mod_eq_zero_of_dvd
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        change ((↑(s+z+z:ℕ)):ZMod p) = 0
        rw [Nat.cast_add,Nat.cast_add,wz]
        linear_combination hx - hh
      · exact hu b hb (by omega)
    · intro b hb hbt
      rcases hbt.eq_or_lt with rfl|hlt
      · intro hh
        apply e₁
        apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
        change (s:ZMod p) = (z:ZMod p)
        rw [wz]
        rw [S_succ p r (t+1)] at hh
        linear_combination hx - hh
      · exact hv b hb (by omega)

private lemma check_ok {p r : ℕ} (hp : p.Prime) (hp' : 3 ≤ p)
    (hr : 2 ≤ r) (he : Even r) (e : test p r = true) :
    (∀ b : Fin p, b.val ≠ 0 →
      (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
    (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0 := by
  obtain ⟨hx,hy,hu,hv⟩ := sound hr (show check p (r-1) (p/2) 0 0 = false by
    simpa [test] using e)
  simp only [Nat.cast_zero,add_zero] at hx
  refine ⟨?_,by simpa only [zero_add] using hy⟩
  have odd : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  have neg (i : ℕ) (hi : i ≤ p) : ((↑(p-i:ℕ)):ZMod p)^r = (i : ZMod p)^r := by
    rw [Nat.cast_sub hi,ZMod.natCast_self, zero_sub,he.neg_pow]
  have refl (j : ℕ) (hj : j ≤ p/2) : S p r (p-j) + S p r (j+1) = 0 := by
    induction hj using Nat.decreasingInduction with
    | self => rw [show p-p/2 = p/2+1 by omega, hx, add_zero]
    | of_succ j hj ih =>
      rw [show p-j=p-(j+1)+1 by omega,S_succ]
      rw [S_succ p r (j+1)] at ih
      rw [neg (j+1) (by omega)]
      linear_combination ih
  intro b hb hh
  have E : S p r b.val = (b.val : ZMod p)^r := by
    simpa only [S,Nat.cast_sum,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hh
  rcases le_or_gt b.val (p/2) with h|h
  · exact hu _ (by omega) h E
  · have hr' := refl (p-b.val) (by omega)
    rw [Nat.sub_sub_self b.isLt.le,E] at hr'
    apply hv (p-b.val) (by omega) (by omega)
    rw [neg _ b.isLt.le,add_comm]
    exact hr'

private def base : ℕ → ℕ
  | 0 => 120
  | n+1 => (base n).lcm (n+1)

private lemma base_ok (n : ℕ) :
    0 < base n ∧ ∀ t, base n ∣ t ↔ 120 ∣ t ∧ ∀ d : ℕ, 0 < d → d ≤ n → d ∣ t := by
  induction n with
  | zero => simp [base]; intros; omega
  | succ n ih =>
    refine ⟨Nat.lcm_pos ih.1 (Nat.succ_pos _),?_⟩
    intro t
    rw [base,Nat.lcm_dvd_iff,ih.2]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,fun d hd h =>
      h.eq_or_lt.elim (fun e => e.symm ▸ c) (fun e => b d hd (by omega))⟩,
      fun ⟨a,b⟩ => ⟨⟨a,fun d hd h => b d hd (by omega)⟩,b _ (by omega) le_rfl⟩⟩

private def helpful (n t p : ℕ) : Bool :=
  let L := base (n-1)
  let r := L*t % (p-1)
  decide (p < 65536 ∧ Nat.gcd p (Nat.factorial (min (p-1) 256)) = 1 ∧ 3 ≤ p ∧ p-1 ∣ L*n ∧ 2 ≤ r ∧ r%2 = 0) && test p r

private def block (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | q+1, i, v => helpful n i (v%256*n+1) && block n q (i+1) (v/256)

private def Covers (n i j : ℕ) : Prop :=
  ∀ t, i ≤ t → t < j → ∃ p, helpful n t p = true

private lemma merge {n i j k : ℕ} (a : Covers n i j) (b : Covers n j k) : Covers n i k :=
  fun t h u => (lt_or_ge t j).elim (a t h) (fun v => b t v u)

private lemma chunk {n i j : ℕ} (v : ℕ) (e : block n (j-i) i v = true) : Covers n i j := by
  intro t h u
  generalize he : j-i=q at e
  induction q generalizing i v with
  | zero => omega
  | succ q ih =>
    rw [block,Bool.and_eq_true] at e
    rcases h.eq_or_lt with rfl|hl
    · exact ⟨_,e.1⟩
    · exact ih (v/256) (i:=i+1) (by omega) (by omega) e.2

private lemma prime {p : ℕ} (h : p < 65536)
    (e : Nat.gcd p (Nat.factorial (min (p-1) 256)) = 1) (hp : 3 ≤ p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro m hm he hd
  have h' := Nat.le_sqrt.mp he
  have hm' : m ≤ min (p-1) 256 := by
    apply le_min
    · have : m < p := by nlinarith
      omega
    · nlinarith
  have E := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hm')
  rw [e,Nat.dvd_one] at E
  omega

private def Span (i j : ℕ) := ∀ n : ℕ, i ≤ n → n < j → n.Prime → Covers n 1 n

private lemma single {n : ℕ} (h : Covers n 1 n) : Span n (n+1) := by
  intro k h₁ h₂ _
  rwa [show k=n by omega]

private lemma absent (i j : ℕ) (h : ∀ k ∈ Ico i j, ¬ k.Prime) : Span i j :=
  fun k hk hk' hp => False.elim (h k (mem_Ico.mpr ⟨hk,hk'⟩) hp)

private lemma join {i j k : ℕ} (a : Span i j) (b : Span j k) : Span i k :=
  fun n h u => (lt_or_ge n j).elim (a n h) (fun v => b n v u)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr7 : Covers 7 1 7 :=
  (chunk (n:=7) (i:=1) (j:=7) 66099647743016 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr11 : Covers 11 1 11 :=
  (chunk (n:=11) (i:=1) (j:=11) 29367362375989235680774 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr13 : Covers 13 1 13 :=
  (chunk (n:=13) (i:=1) (j:=13) 7432494903109471848815264774 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr17 : Covers 17 1 17 :=
  (chunk (n:=17) (i:=1) (j:=17) 8017190780545486573915243184017376776 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr19 : Covers 19 1 19 :=
  (chunk (n:=19) (i:=1) (j:=19) 2969333291445556223940750467691580945336854 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr23 : Covers 23 1 23 :=
  (chunk (n:=23) (i:=1) (j:=23) 751326066528361308755764383708208500247164556018196 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr29 : Covers 29 1 29 :=
  (chunk (n:=29) (i:=1) (j:=29) 843333953882998669378008376024481198997076458477553387552307806722 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr31 : Covers 31 1 31 :=
  (chunk (n:=31) (i:=1) (j:=31) 249434484640203679182461800288984600009200284647167573985111672875518474 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr37 : Covers 37 1 37 :=
  (chunk (n:=37) (i:=1) (j:=37) 11686490759394779265693795342401217206474495580456186511639731919990450059817401975842 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr41 : Covers 41 1 41 :=
  (chunk (n:=41) (i:=1) (j:=41) 16754876564477942610945806262105664936523251199650094179895532340603990932203704028761979486738 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr43 : Covers 43 1 43 :=
  (chunk (n:=43) (i:=1) (j:=43) 5489871278533494503819343270564845834517080235236585461865593560202091476537076427995051721879849482 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr47 : Covers 47 1 47 :=
  (chunk (n:=47) (i:=1) (j:=47) 14146516452945810686851671731478521370339688311062931579827070634566634689471732869406536967946128951574664206 (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr53 : Covers 53 1 53 := (merge
  (chunk (n:=53) (i:=1) (j:=37) 38869503746699606296406764821211183246298330543574823830828238591097097109155968717880 (by decide +kernel))
  (chunk (n:=53) (i:=37) (j:=53) 26970006986883836184397954529718572034 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr59 : Covers 59 1 59 := (merge
  (chunk (n:=59) (i:=1) (j:=47) 126932754494139009116854428523011239532785852030382482161195065055395166268842239375709602609644309084411661324 (by decide +kernel))
  (chunk (n:=59) (i:=47) (j:=59) 3730802634040339888715205644 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr61 : Covers 61 1 61 := (merge
  (chunk (n:=61) (i:=1) (j:=33) 7247649635584931221770879212983948011122355774959664805641075859991526392332 (by decide +kernel))
  (chunk (n:=61) (i:=33) (j:=61) 1268693693133226086797135903841717588269476209193501078355179210246 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr67 : Covers 67 1 67 := (merge
  (chunk (n:=67) (i:=1) (j:=33) 1851849085721409913719187397091360174873661578309888081854058840498640531484 (by decide +kernel)) (merge
  (chunk (n:=67) (i:=33) (j:=66) 2789915330074487881167219202664620684955310520588487987207002428590103660594180 (by decide +kernel))
  (chunk (n:=67) (i:=66) (j:=67) 30 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr71 : Covers 71 1 71 := (merge
  (chunk (n:=71) (i:=1) (j:=42) 68418598804116930795433613399353254819559986749011687944127047781838221619934514486446482850455052 (by decide +kernel))
  (chunk (n:=71) (i:=42) (j:=71) 216525375723682561315809489615495584379219754999694289908012231170568 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr73 : Covers 73 1 73 := (merge
  (chunk (n:=73) (i:=1) (j:=55) 1043815317761248938596675100050933279790895310460034975063656988450652997951861339314075870547381649427439786611323585970301043716 (by decide +kernel))
  (chunk (n:=73) (i:=55) (j:=73) 366853665792068818745351212718574266485764 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr79 : Covers 79 1 79 := (merge
  (chunk (n:=79) (i:=1) (j:=30) 1568733548841001894608249858604012102307329630300321680959604929594426 (by decide +kernel)) (merge
  (chunk (n:=79) (i:=30) (j:=54) 836366217120510010806758443196003541592728202996113761314 (by decide +kernel))
  (chunk (n:=79) (i:=54) (j:=79) 25550150318723963519685386556238697231171226160484969618962 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr83 : Covers 83 1 83 := (merge
  (chunk (n:=83) (i:=1) (j:=48) 39695085298728680218414697414176883064834334914473141180834411091477357453225112996709347700993460174247393244704 (by decide +kernel))
  (chunk (n:=83) (i:=48) (j:=83) 15237081930912496299677671532067074058334569679486383824153353766971326359335470598 (by decide +kernel)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr89 : Covers 89 1 89 := (merge
  (chunk (n:=89) (i:=1) (j:=36) 182481154436650859303574703528232022719352975039824531389792617120578910655968051714 (by decide +kernel)) (merge
  (chunk (n:=89) (i:=36) (j:=64) 2532434740446082345495062637332208973601373184688620411576995679274 (by decide +kernel))
  (chunk (n:=89) (i:=64) (j:=89) 76357361064241185499730311028321275755385728349289344401968 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr97 : Covers 97 1 97 := (merge (merge
  (chunk (n:=97) (i:=1) (j:=32) 32079753435680852871680717259432519710381664728329297082106432749113181200 (by decide +kernel))
  (chunk (n:=97) (i:=32) (j:=61) 3181711439961440990432601484959345124766048084436360533345781872202280 (by decide +kernel))) (merge
  (chunk (n:=97) (i:=61) (j:=84) 1725641808563302046397944686901979976565918309504648196 (by decide +kernel))
  (chunk (n:=97) (i:=84) (j:=97) 806539716034381274128585329162 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr101 : Covers 101 1 101 := (merge (merge
  (chunk (n:=101) (i:=1) (j:=28) 14822446933811643720817215983079625221848471891085818033544497160 (by decide +kernel))
  (chunk (n:=101) (i:=28) (j:=65) 2999526479452816925791407669531426119514417975980633506593928578340489298423892073122828 (by decide +kernel))) (merge
  (chunk (n:=101) (i:=65) (j:=95) 1090638539800107462493174291131831338340420497939975184536152887416718860 (by decide +kernel))
  (chunk (n:=101) (i:=95) (j:=101) 6631631226886 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr103 : Covers 103 1 103 := (merge (merge
  (chunk (n:=103) (i:=1) (j:=32) 38912316139498266123950795147863353292719064962022006347880033925571413540 (by decide +kernel))
  (chunk (n:=103) (i:=32) (j:=71) 1371948722766158523227387785732783180143861077619887668587634909381709379894975254399082169862 (by decide +kernel))) (merge
  (chunk (n:=103) (i:=71) (j:=100) 162401494309910166145946004436032573078813256655039023680841883321862 (by decide +kernel))
  (chunk (n:=103) (i:=100) (j:=103) 1443334 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr107 : Covers 107 1 107 := (merge (merge
  (chunk (n:=107) (i:=1) (j:=27) 57900183143578395253323588978001833786182058714159776946849798 (by decide +kernel))
  (chunk (n:=107) (i:=27) (j:=54) 2477936274557279903238287615379496899505021821055502675349869574 (by decide +kernel))) (merge
  (chunk (n:=107) (i:=54) (j:=79) 50413551020583475954147255577567140686443995125148430108180 (by decide +kernel))
  (chunk (n:=107) (i:=79) (j:=107) 1477685639971578284506705101915747051204740954481535582283850716168 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr109 : Covers 109 1 109 := (merge (merge
  (chunk (n:=109) (i:=1) (j:=16) 156257441524366807698905990532044312 (by decide +kernel)) (merge
  (chunk (n:=109) (i:=16) (j:=34) 16733130337780883063142578349296851561875978 (by decide +kernel))
  (chunk (n:=109) (i:=34) (j:=51) 3432181406548342475968190394431170289174 (by decide +kernel)))) (merge
  (chunk (n:=109) (i:=51) (j:=67) 77147759002457423275021775203076540958 (by decide +kernel)) (merge
  (chunk (n:=109) (i:=67) (j:=89) 18043757376750718239142248687968263693735186345363978 (by decide +kernel))
  (chunk (n:=109) (i:=89) (j:=109) 57581398660439962485916471274711516386457687562 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr113 : Covers 113 1 113 := (merge (merge
  (chunk (n:=113) (i:=1) (j:=30) 647259266106682123118217260389263387863509412806539853641593242386958 (by decide +kernel))
  (chunk (n:=113) (i:=30) (j:=54) 345583017574897710865949103032055893624566139447997366808 (by decide +kernel))) (merge
  (chunk (n:=113) (i:=54) (j:=89) 243248855554440604987065219774555653273517304327549327397885774211907646457181504002 (by decide +kernel))
  (chunk (n:=113) (i:=89) (j:=113) 590973834039758404257944446020780443911286786172063848450 (by decide +kernel))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr127 : Covers 127 1 127 := (merge (merge (merge
  (chunk (n:=127) (i:=1) (j:=14) 3176575989240940479155652143108 (by decide +kernel))
  (chunk (n:=127) (i:=14) (j:=29) 93827867225424000302122724126102034 (by decide +kernel))) (merge
  (chunk (n:=127) (i:=29) (j:=45) 31995300228407347147254084448298741252 (by decide +kernel))
  (chunk (n:=127) (i:=45) (j:=63) 349815797883365025822150516457993349371932 (by decide +kernel)))) (merge (merge
  (chunk (n:=127) (i:=63) (j:=79) 24165761201605309923479018518069144092 (by decide +kernel))
  (chunk (n:=127) (i:=79) (j:=94) 488447967629523497967267847635997202 (by decide +kernel))) (merge
  (chunk (n:=127) (i:=94) (j:=111) 6149029561050766713709216895939287192092 (by decide +kernel))
  (chunk (n:=127) (i:=111) (j:=127) 5441608555567373314591913421222970372 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr131 : Covers 131 1 131 := (merge (merge
  (chunk (n:=131) (i:=1) (j:=34) 3011502494176978331935263508106493625010344233936647380009577055230013405803014 (by decide +kernel))
  (chunk (n:=131) (i:=34) (j:=71) 14935253798621267155697669036697304517071969829231233690292277949314096738706811143194138 (by decide +kernel))) (merge
  (chunk (n:=131) (i:=71) (j:=98) 17287565170066230634392700033316149789976253312224012407327033364 (by decide +kernel)) (merge
  (chunk (n:=131) (i:=98) (j:=123) 163401386756011380609303418007801503426560050889927344390662 (by decide +kernel))
  (chunk (n:=131) (i:=123) (j:=131) 145806262831155206 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr137 : Covers 137 1 137 := (merge (merge
  (chunk (n:=137) (i:=1) (j:=25) 736375358060988849074373192827400964305939621240633692678 (by decide +kernel)) (merge
  (chunk (n:=137) (i:=25) (j:=49) 1079453817805389843517328847109616414790890593748302038536 (by decide +kernel))
  (chunk (n:=137) (i:=49) (j:=72) 2876431109293048869910991967624138147505722857255339576 (by decide +kernel)))) (merge
  (chunk (n:=137) (i:=72) (j:=89) 6813726674503009995055383509242693289490 (by decide +kernel)) (merge
  (chunk (n:=137) (i:=89) (j:=110) 70186468085306868710105672178367366285775996198406 (by decide +kernel))
  (chunk (n:=137) (i:=110) (j:=137) 12351152228071474679740088616391801768250277883137247424991987244 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr139 : Covers 139 1 139 := (merge (merge (merge
  (chunk (n:=139) (i:=1) (j:=20) 1070788318074890236846635274261986499088352328 (by decide +kernel))
  (chunk (n:=139) (i:=20) (j:=36) 109090403715557829419979528568725328914 (by decide +kernel))) (merge
  (chunk (n:=139) (i:=36) (j:=43) 38900798770008594 (by decide +kernel))
  (chunk (n:=139) (i:=43) (j:=65) 19516915791144678534214711558012444244360946868562436 (by decide +kernel)))) (merge (merge
  (chunk (n:=139) (i:=65) (j:=92) 29625534992170960857789608878185075852947926792294578997510800388 (by decide +kernel))
  (chunk (n:=139) (i:=92) (j:=113) 157865281463407894222103106914958385896030911204364 (by decide +kernel))) (merge
  (chunk (n:=139) (i:=113) (j:=138) 264668494571617340916097045901973247762976629525502063019012 (by decide +kernel))
  (chunk (n:=139) (i:=138) (j:=139) 4 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr149 : Covers 149 1 149 := (merge (merge (merge
  (chunk (n:=149) (i:=1) (j:=18) 20440940974232050781844937502990963052040 (by decide +kernel))
  (chunk (n:=149) (i:=18) (j:=31) 4914636502401833842281116601416 (by decide +kernel))) (merge
  (chunk (n:=149) (i:=31) (j:=47) 79795381335774075454687034983131383882 (by decide +kernel)) (merge
  (chunk (n:=149) (i:=47) (j:=62) 322089422543093446812425565543860238 (by decide +kernel))
  (chunk (n:=149) (i:=62) (j:=76) 1015234021821297315948075859183678 (by decide +kernel))))) (merge (merge
  (chunk (n:=149) (i:=76) (j:=89) 636361712630842612035209006088 (by decide +kernel))
  (chunk (n:=149) (i:=89) (j:=115) 12905918096636967224981206920284734566407540587486980765911058 (by decide +kernel))) (merge
  (chunk (n:=149) (i:=115) (j:=127) 22292650113862329473388645900 (by decide +kernel)) (merge
  (chunk (n:=149) (i:=127) (j:=142) 93746253513722216877930311518522888 (by decide +kernel))
  (chunk (n:=149) (i:=142) (j:=149) 5075380235416114 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr151 : Covers 151 1 151 := (merge (merge
  (chunk (n:=151) (i:=1) (j:=27) 16207624777614359092985140004956001139828474987121764320282118 (by decide +kernel)) (merge
  (chunk (n:=151) (i:=27) (j:=56) 163452116830556362927793761352120765059916124275511625144334975895046 (by decide +kernel))
  (chunk (n:=151) (i:=56) (j:=82) 35390545360350883040641545459885180000377838894408131177481734 (by decide +kernel)))) (merge (merge
  (chunk (n:=151) (i:=82) (j:=106) 147696511512296135518252358116007184249117179112803666442 (by decide +kernel))
  (chunk (n:=151) (i:=106) (j:=130) 392907028137987594235669476956836784595449915386555140626 (by decide +kernel))) (merge
  (chunk (n:=151) (i:=130) (j:=150) 91481673510776522196625130386938771318809956368 (by decide +kernel))
  (chunk (n:=151) (i:=150) (j:=151) 6 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr157 : Covers 157 1 157 := (merge (merge (merge
  (chunk (n:=157) (i:=1) (j:=11) 133112442731234162648074 (by decide +kernel)) (merge
  (chunk (n:=157) (i:=11) (j:=22) 58161109053348674992478218 (by decide +kernel))
  (chunk (n:=157) (i:=22) (j:=36) 732079396989967468033306973050890 (by decide +kernel)))) (merge (merge
  (chunk (n:=157) (i:=36) (j:=48) 29739623052864412072909874200 (by decide +kernel))
  (chunk (n:=157) (i:=48) (j:=64) 48101641716973118611457657468348008984 (by decide +kernel))) (merge
  (chunk (n:=157) (i:=64) (j:=81) 3434777632779687238937418062033809181220 (by decide +kernel))
  (chunk (n:=157) (i:=81) (j:=89) 12829106191365573148 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=157) (i:=89) (j:=98) 888051365796252233776 (by decide +kernel))
  (chunk (n:=157) (i:=98) (j:=106) 4340410232242702858 (by decide +kernel))) (merge
  (chunk (n:=157) (i:=106) (j:=115) 3949335468518364813322 (by decide +kernel))
  (chunk (n:=157) (i:=115) (j:=130) 312026815170904599967611272030723082 (by decide +kernel)))) (merge (merge
  (chunk (n:=157) (i:=130) (j:=138) 2604309882576973834 (by decide +kernel))
  (chunk (n:=157) (i:=138) (j:=146) 723421522408639024 (by decide +kernel))) (merge
  (chunk (n:=157) (i:=146) (j:=154) 9370313228318939146 (by decide +kernel))
  (chunk (n:=157) (i:=154) (j:=157) 661598 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr163 : Covers 163 1 163 := (merge (merge (merge
  (chunk (n:=163) (i:=1) (j:=15) 934259749670611306231574426822660 (by decide +kernel)) (merge
  (chunk (n:=163) (i:=15) (j:=30) 436234395095766576025520128894698536 (by decide +kernel))
  (chunk (n:=163) (i:=30) (j:=51) 67252271240525802601528483591215820923246922957828 (by decide +kernel)))) (merge
  (chunk (n:=163) (i:=51) (j:=62) 157349327607172366763175428 (by decide +kernel)) (merge
  (chunk (n:=163) (i:=62) (j:=78) 47935366996525394876882239555436292100 (by decide +kernel))
  (chunk (n:=163) (i:=78) (j:=89) 116132510623133410428987408 (by decide +kernel))))) (merge (merge
  (chunk (n:=163) (i:=89) (j:=113) 396726285588266715603035541784032663547171248798201545732 (by decide +kernel)) (merge
  (chunk (n:=163) (i:=113) (j:=125) 16731788646702815808939894788 (by decide +kernel))
  (chunk (n:=163) (i:=125) (j:=136) 48546777151592184775970862 (by decide +kernel)))) (merge
  (chunk (n:=163) (i:=136) (j:=146) 75856907262432862283840 (by decide +kernel)) (merge
  (chunk (n:=163) (i:=146) (j:=157) 19560708941684083479807022 (by decide +kernel))
  (chunk (n:=163) (i:=157) (j:=163) 4415293755396 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr167 : Covers 167 1 167 := (merge (merge (merge (merge
  (chunk (n:=167) (i:=1) (j:=8) 12505905621642288 (by decide +kernel))
  (chunk (n:=167) (i:=8) (j:=16) 3471255172308536846 (by decide +kernel))) (merge
  (chunk (n:=167) (i:=16) (j:=25) 554419588230916501022 (by decide +kernel)) (merge
  (chunk (n:=167) (i:=25) (j:=33) 3201511838903577614 (by decide +kernel))
  (chunk (n:=167) (i:=33) (j:=42) 812679089404349779540 (by decide +kernel))))) (merge (merge
  (chunk (n:=167) (i:=42) (j:=51) 887630791629851201054 (by decide +kernel))
  (chunk (n:=167) (i:=51) (j:=59) 3174490241375296048 (by decide +kernel))) (merge
  (chunk (n:=167) (i:=59) (j:=70) 16991333877048447090953742 (by decide +kernel)) (merge
  (chunk (n:=167) (i:=70) (j:=77) 12418014583328340 (by decide +kernel))
  (chunk (n:=167) (i:=77) (j:=82) 61743049812 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=167) (i:=82) (j:=88) 33193454345772 (by decide +kernel))
  (chunk (n:=167) (i:=88) (j:=97) 2031327235281029835790 (by decide +kernel))) (merge
  (chunk (n:=167) (i:=97) (j:=105) 2170205116423736922 (by decide +kernel)) (merge
  (chunk (n:=167) (i:=105) (j:=113) 3174523372753924110 (by decide +kernel))
  (chunk (n:=167) (i:=113) (j:=120) 12418013917220382 (by decide +kernel))))) (merge (merge
  (chunk (n:=167) (i:=120) (j:=131) 58170664759550224399994398 (by decide +kernel)) (merge
  (chunk (n:=167) (i:=131) (j:=136) 131467193388 (by decide +kernel))
  (chunk (n:=167) (i:=136) (j:=143) 44488500116859988 (by decide +kernel)))) (merge
  (chunk (n:=167) (i:=143) (j:=154) 16991333872544564265102380 (by decide +kernel)) (merge
  (chunk (n:=167) (i:=154) (j:=163) 813822423313595371038 (by decide +kernel))
  (chunk (n:=167) (i:=163) (j:=167) 506490452 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr173 : Covers 173 1 173 := (merge (merge (merge
  (chunk (n:=173) (i:=1) (j:=21) 11551960950001952980403170393772165299427227142 (by decide +kernel))
  (chunk (n:=173) (i:=21) (j:=49) 1484267695766729495904451718522398919839980942552263641068491637254 (by decide +kernel))) (merge
  (chunk (n:=173) (i:=49) (j:=79) 138413000563309694815923375021456609398047200881794677661100323469921806 (by decide +kernel))
  (chunk (n:=173) (i:=79) (j:=107) 5898320740490152055333565140835995051990636671922432300324103523842 (by decide +kernel)))) (merge (merge
  (chunk (n:=173) (i:=107) (j:=127) 308334983463272781921786662711677918222981792258 (by decide +kernel))
  (chunk (n:=173) (i:=127) (j:=144) 6824329264196048726331527204243837814274 (by decide +kernel))) (merge
  (chunk (n:=173) (i:=144) (j:=166) 56142158195500138139783834054339017058414907725055494 (by decide +kernel))
  (chunk (n:=173) (i:=166) (j:=173) 6762005504331278 (by decide +kernel)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr179 : Covers 179 1 179 := (merge (merge (merge
  (chunk (n:=179) (i:=1) (j:=23) 26967639814690091703685398345824351914509901591216664 (by decide +kernel))
  (chunk (n:=179) (i:=23) (j:=40) 2733266645912445459117477866117666441218 (by decide +kernel))) (merge
  (chunk (n:=179) (i:=40) (j:=60) 114226159859783726301699153593414782027003603976 (by decide +kernel)) (merge
  (chunk (n:=179) (i:=60) (j:=71) 87137143385145813775550484 (by decide +kernel))
  (chunk (n:=179) (i:=71) (j:=85) 1582188883745937064556378934355476 (by decide +kernel))))) (merge (merge
  (chunk (n:=179) (i:=85) (j:=97) 22312048635276820125095315458 (by decide +kernel)) (merge
  (chunk (n:=179) (i:=97) (j:=107) 340158570983505162015746 (by decide +kernel))
  (chunk (n:=179) (i:=107) (j:=137) 138089692621714520229288809948358693487425668261430878744306800092643842 (by decide +kernel)))) (merge
  (chunk (n:=179) (i:=137) (j:=163) 70718416821475973042908242888805947686488489041275932744619010 (by decide +kernel)) (merge
  (chunk (n:=179) (i:=163) (j:=178) 41701270572110797986954032436217858 (by decide +kernel))
  (chunk (n:=179) (i:=178) (j:=179) 8 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr181 : Covers 181 1 181 := (merge (merge (merge
  (chunk (n:=181) (i:=1) (j:=19) 1399929726951328545141641501406110852976650 (by decide +kernel))
  (chunk (n:=181) (i:=19) (j:=34) 31276272864005470401926315167584774 (by decide +kernel))) (merge
  (chunk (n:=181) (i:=34) (j:=48) 609749293425290631599703546535434 (by decide +kernel)) (merge
  (chunk (n:=181) (i:=48) (j:=63) 301478547206705051090884371997001264 (by decide +kernel))
  (chunk (n:=181) (i:=63) (j:=82) 360995362602263531675634395304615955382928902 (by decide +kernel))))) (merge (merge
  (chunk (n:=181) (i:=82) (j:=103) 87724709525214416451516697966919383259965049931294 (by decide +kernel)) (merge
  (chunk (n:=181) (i:=103) (j:=129) 9754764176432053994144498584331549480870093247155179306225670 (by decide +kernel))
  (chunk (n:=181) (i:=129) (j:=148) 357338007722638015761470207550104635116753418 (by decide +kernel)))) (merge
  (chunk (n:=181) (i:=148) (j:=168) 297091052258241600330297085869007969058606682630 (by decide +kernel)) (merge
  (chunk (n:=181) (i:=168) (j:=179) 22006525989006898412522032 (by decide +kernel))
  (chunk (n:=181) (i:=179) (j:=181) 2636 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr191 : Covers 191 1 191 := (merge (merge (merge
  (chunk (n:=191) (i:=1) (j:=6) 215286568534 (by decide +kernel)) (merge
  (chunk (n:=191) (i:=6) (j:=22) 114375956716012799457367799597426147866 (by decide +kernel))
  (chunk (n:=191) (i:=22) (j:=39) 707160087961550178469913318262825552908 (by decide +kernel)))) (merge (merge
  (chunk (n:=191) (i:=39) (j:=51) 31582214599016277862655331340 (by decide +kernel))
  (chunk (n:=191) (i:=51) (j:=65) 528297125653568725327862015069186 (by decide +kernel))) (merge
  (chunk (n:=191) (i:=65) (j:=78) 956942215806186637031673957378 (by decide +kernel))
  (chunk (n:=191) (i:=78) (j:=93) 104091389734413194757813582555272724 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=191) (i:=93) (j:=100) 7347075581876738 (by decide +kernel))
  (chunk (n:=191) (i:=100) (j:=113) 7134262963435979969383113690138 (by decide +kernel))) (merge
  (chunk (n:=191) (i:=113) (j:=125) 8078100655417228101944087564 (by decide +kernel))
  (chunk (n:=191) (i:=125) (j:=137) 26639984179169395751340089356 (by decide +kernel)))) (merge (merge
  (chunk (n:=191) (i:=137) (j:=154) 8850103884026239283386735523040671699988 (by decide +kernel))
  (chunk (n:=191) (i:=154) (j:=173) 1115222376203017456842854960069005541443243034 (by decide +kernel))) (merge
  (chunk (n:=191) (i:=173) (j:=184) 104024511695769148170851852 (by decide +kernel))
  (chunk (n:=191) (i:=184) (j:=191) 9020444973339674 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr193 : Covers 193 1 193 := (merge (merge (merge
  (chunk (n:=193) (i:=1) (j:=17) 13344527766857487094023208999250568222 (by decide +kernel)) (merge
  (chunk (n:=193) (i:=17) (j:=30) 2386134743181306556713706456074 (by decide +kernel))
  (chunk (n:=193) (i:=30) (j:=39) 1845399520042910221328 (by decide +kernel)))) (merge (merge
  (chunk (n:=193) (i:=39) (j:=50) 43540293055713465666379280 (by decide +kernel))
  (chunk (n:=193) (i:=50) (j:=58) 3773458219868098576 (by decide +kernel))) (merge
  (chunk (n:=193) (i:=58) (j:=75) 5489732716625763825020708088289807696900 (by decide +kernel))
  (chunk (n:=193) (i:=75) (j:=94) 223361351119790098511282059241273569651459088 (by decide +kernel))))) (merge (merge
  (chunk (n:=193) (i:=94) (j:=110) 39929371634471974941879136092281904650 (by decide +kernel)) (merge
  (chunk (n:=193) (i:=110) (j:=129) 670417601441346682023104586048619186240489994 (by decide +kernel))
  (chunk (n:=193) (i:=129) (j:=145) 39929088162288973401613158540948800546 (by decide +kernel)))) (merge (merge
  (chunk (n:=193) (i:=145) (j:=152) 9607550892924420 (by decide +kernel))
  (chunk (n:=193) (i:=152) (j:=175) 3454107181108378130028757707075764493963526006310047748 (by decide +kernel))) (merge
  (chunk (n:=193) (i:=175) (j:=190) 529696204590353601752140368566690308 (by decide +kernel))
  (chunk (n:=193) (i:=190) (j:=193) 656394 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr197 : Covers 197 1 197 := (merge (merge (merge (merge
  (chunk (n:=197) (i:=1) (j:=13) 11789529929254417393303820312 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=13) (j:=22) 333345240497859858994 (by decide +kernel))
  (chunk (n:=197) (i:=22) (j:=29) 12426783901492786 (by decide +kernel)))) (merge
  (chunk (n:=197) (i:=29) (j:=37) 3177309543706276370 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=37) (j:=46) 333350863400659458072 (by decide +kernel))
  (chunk (n:=197) (i:=46) (j:=54) 3177331396167471666 (by decide +kernel))))) (merge (merge
  (chunk (n:=197) (i:=54) (j:=61) 30425849275748882 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=61) (j:=70) 444466466140573936664 (by decide +kernel))
  (chunk (n:=197) (i:=70) (j:=78) 1302151810058950694 (by decide +kernel)))) (merge
  (chunk (n:=197) (i:=78) (j:=84) 118824969050208 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=84) (j:=93) 1587723824376200046104 (by decide +kernel))
  (chunk (n:=197) (i:=93) (j:=100) 22538073453110802 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=197) (i:=100) (j:=107) 5139306966815256 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=107) (j:=118) 29099555612648041859918872 (by decide +kernel))
  (chunk (n:=197) (i:=118) (j:=128) 179893950336678321328658 (by decide +kernel)))) (merge
  (chunk (n:=197) (i:=128) (j:=136) 3177344590742163986 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=136) (j:=145) 812960557912906142262 (by decide +kernel))
  (chunk (n:=197) (i:=145) (j:=152) 12433535590863378 (by decide +kernel))))) (merge (merge
  (chunk (n:=197) (i:=152) (j:=159) 10751102845855276 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=159) (j:=166) 10737908504995414 (by decide +kernel))
  (chunk (n:=197) (i:=166) (j:=175) 335222643382981629970 (by decide +kernel)))) (merge
  (chunk (n:=197) (i:=175) (j:=184) 333781513577752303634 (by decide +kernel)) (merge
  (chunk (n:=197) (i:=184) (j:=191) 24279493378845740 (by decide +kernel))
  (chunk (n:=197) (i:=191) (j:=197) 26551893365272 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr199 : Covers 199 1 199 := (merge (merge (merge (merge
  (chunk (n:=199) (i:=1) (j:=13) 18583626663234809131412110340 (by decide +kernel))
  (chunk (n:=199) (i:=13) (j:=18) 19260510810 (by decide +kernel))) (merge
  (chunk (n:=199) (i:=18) (j:=25) 19861595426128908 (by decide +kernel))
  (chunk (n:=199) (i:=25) (j:=37) 21697819573989573576666909778 (by decide +kernel)))) (merge (merge
  (chunk (n:=199) (i:=37) (j:=47) 387312883742334055613510 (by decide +kernel))
  (chunk (n:=199) (i:=47) (j:=57) 56890624544824043409426 (by decide +kernel))) (merge
  (chunk (n:=199) (i:=57) (j:=72) 312755074243819634235451458597948434 (by decide +kernel))
  (chunk (n:=199) (i:=72) (j:=87) 561012876986792312945775001220154372 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=199) (i:=87) (j:=98) 21779628297598984336328196 (by decide +kernel))
  (chunk (n:=199) (i:=98) (j:=113) 311781526010484848021774386432052228 (by decide +kernel))) (merge
  (chunk (n:=199) (i:=113) (j:=124) 14526331650638635917777932 (by decide +kernel))
  (chunk (n:=199) (i:=124) (j:=137) 1427349786077748533323583196164 (by decide +kernel)))) (merge (merge
  (chunk (n:=199) (i:=137) (j:=157) 103029792643498082576025008581989877325944194060 (by decide +kernel))
  (chunk (n:=199) (i:=157) (j:=173) 37280935155683579021793789207204614660 (by decide +kernel))) (merge
  (chunk (n:=199) (i:=173) (j:=180) 3398109707899410 (by decide +kernel)) (merge
  (chunk (n:=199) (i:=180) (j:=193) 6500437672361485928365686537228 (by decide +kernel))
  (chunk (n:=199) (i:=193) (j:=199) 4415293754372 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr211 : Covers 211 1 211 := (merge (merge (merge (merge
  (chunk (n:=211) (i:=1) (j:=8) 29915607228356118 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=8) (j:=13) 180557068906 (by decide +kernel))
  (chunk (n:=211) (i:=13) (j:=21) 726779480177796618 (by decide +kernel)))) (merge
  (chunk (n:=211) (i:=21) (j:=29) 1604994549578077768 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=29) (j:=34) 310211390010 (by decide +kernel))
  (chunk (n:=211) (i:=34) (j:=47) 795427448649863764038600231466 (by decide +kernel))))) (merge (merge
  (chunk (n:=211) (i:=47) (j:=54) 11899010198153738 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=54) (j:=63) 408866656794371820054 (by decide +kernel))
  (chunk (n:=211) (i:=63) (j:=71) 1599967582617217546 (by decide +kernel)))) (merge (merge
  (chunk (n:=211) (i:=71) (j:=75) 976882278 (by decide +kernel))
  (chunk (n:=211) (i:=75) (j:=86) 84729475786991127061989898 (by decide +kernel))) (merge
  (chunk (n:=211) (i:=86) (j:=98) 6835370662222693959325059594 (by decide +kernel))
  (chunk (n:=211) (i:=98) (j:=109) 26643777751884132767894026 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=211) (i:=109) (j:=116) 2839163334956602 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=116) (j:=124) 3753244737573361174 (by decide +kernel))
  (chunk (n:=211) (i:=124) (j:=135) 135504359346114424147809802 (by decide +kernel)))) (merge
  (chunk (n:=211) (i:=135) (j:=143) 7222095990678501910 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=143) (j:=150) 11879166946708068 (by decide +kernel))
  (chunk (n:=211) (i:=150) (j:=157) 19782594300876310 (by decide +kernel))))) (merge (merge
  (chunk (n:=211) (i:=157) (j:=170) 795388612129269586335942445578 (by decide +kernel)) (merge
  (chunk (n:=211) (i:=170) (j:=177) 6203754715417130 (by decide +kernel))
  (chunk (n:=211) (i:=177) (j:=186) 959957471313074467862 (by decide +kernel)))) (merge (merge
  (chunk (n:=211) (i:=186) (j:=195) 962983903404730485290 (by decide +kernel))
  (chunk (n:=211) (i:=195) (j:=202) 2871967693941290 (by decide +kernel))) (merge
  (chunk (n:=211) (i:=202) (j:=210) 4182201427280136756 (by decide +kernel))
  (chunk (n:=211) (i:=210) (j:=211) 10 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr223 : Covers 223 1 223 := (merge (merge (merge (merge
  (chunk (n:=223) (i:=1) (j:=9) 2165143136954490380 (by decide +kernel)) (merge
  (chunk (n:=223) (i:=9) (j:=19) 256117912759654761111052 (by decide +kernel))
  (chunk (n:=223) (i:=19) (j:=27) 2176940793641312780 (by decide +kernel)))) (merge (merge
  (chunk (n:=223) (i:=27) (j:=34) 8495024609037358 (by decide +kernel))
  (chunk (n:=223) (i:=34) (j:=44) 160784274695595344661550 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=44) (j:=50) 50801377288756 (by decide +kernel))
  (chunk (n:=223) (i:=50) (j:=59) 1107682320835093996066 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=223) (i:=59) (j:=68) 1107672750780678282764 (by decide +kernel))
  (chunk (n:=223) (i:=68) (j:=77) 996992262055043804702 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=77) (j:=84) 9603186298729562 (by decide +kernel))
  (chunk (n:=223) (i:=84) (j:=89) 129353129584 (by decide +kernel)))) (merge (merge
  (chunk (n:=223) (i:=89) (j:=95) 99007790451764 (by decide +kernel))
  (chunk (n:=223) (i:=95) (j:=100) 198077975612 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=100) (j:=106) 37435708683822 (by decide +kernel))
  (chunk (n:=223) (i:=106) (j:=116) 161189814834918111059468 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=223) (i:=116) (j:=124) 3750405626784783906 (by decide +kernel)) (merge
  (chunk (n:=223) (i:=124) (j:=129) 198341037188 (by decide +kernel))
  (chunk (n:=223) (i:=129) (j:=137) 2453349142892776538 (by decide +kernel)))) (merge (merge
  (chunk (n:=223) (i:=137) (j:=145) 2165118861534039070 (by decide +kernel))
  (chunk (n:=223) (i:=145) (j:=154) 225255429908467682350 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=154) (j:=161) 14674228416482350 (by decide +kernel))
  (chunk (n:=223) (i:=161) (j:=168) 16921613673704990 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=223) (i:=168) (j:=175) 8510271743336972 (by decide +kernel))
  (chunk (n:=223) (i:=175) (j:=185) 141894813874646808273420 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=185) (j:=190) 51743171196 (by decide +kernel))
  (chunk (n:=223) (i:=190) (j:=199) 223526085111960439838 (by decide +kernel)))) (merge (merge
  (chunk (n:=223) (i:=199) (j:=205) 50707292889646 (by decide +kernel))
  (chunk (n:=223) (i:=205) (j:=215) 161114730821947770014766 (by decide +kernel))) (merge
  (chunk (n:=223) (i:=215) (j:=222) 16902045433596962 (by decide +kernel))
  (chunk (n:=223) (i:=222) (j:=223) 12 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr227 : Covers 227 1 227 := (merge (merge (merge (merge (merge
  (chunk (n:=227) (i:=1) (j:=6) 103521859610 (by decide +kernel))
  (chunk (n:=227) (i:=6) (j:=11) 113080939032 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=11) (j:=17) 41885463097880 (by decide +kernel))
  (chunk (n:=227) (i:=17) (j:=24) 18606039283145240 (by decide +kernel)))) (merge (merge
  (chunk (n:=227) (i:=24) (j:=28) 844382746 (by decide +kernel))
  (chunk (n:=227) (i:=28) (j:=35) 6784150390839858 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=35) (j:=41) 85925519955992 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=41) (j:=48) 7344901722740762 (by decide +kernel))
  (chunk (n:=227) (i:=48) (j:=52) 642669080 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=227) (i:=52) (j:=57) 335647486490 (by decide +kernel))
  (chunk (n:=227) (i:=57) (j:=64) 6781891204493848 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=64) (j:=71) 7344841190687258 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=71) (j:=78) 15804483621100070 (by decide +kernel))
  (chunk (n:=227) (i:=78) (j:=84) 92471486323238 (by decide +kernel))))) (merge (merge
  (chunk (n:=227) (i:=84) (j:=92) 1740120190950578200 (by decide +kernel))
  (chunk (n:=227) (i:=92) (j:=97) 112780777522 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=97) (j:=104) 29299889778334232 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=104) (j:=110) 28700080353816 (by decide +kernel))
  (chunk (n:=227) (i:=110) (j:=115) 447315720248 (by decide +kernel))))))) (merge (merge (merge (merge
  (chunk (n:=227) (i:=115) (j:=121) 72671485761602 (by decide +kernel))
  (chunk (n:=227) (i:=121) (j:=129) 1880281544037898778 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=129) (j:=134) 361417287258 (by decide +kernel))
  (chunk (n:=227) (i:=134) (j:=140) 99068824656408 (by decide +kernel)))) (merge (merge
  (chunk (n:=227) (i:=140) (j:=145) 103483447416 (by decide +kernel))
  (chunk (n:=227) (i:=145) (j:=152) 6782003308927512 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=152) (j:=156) 840443500 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=156) (j:=163) 7344849746929208 (by decide +kernel))
  (chunk (n:=227) (i:=163) (j:=170) 18619233623221784 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=227) (i:=170) (j:=177) 10724739934329394 (by decide +kernel))
  (chunk (n:=227) (i:=177) (j:=182) 112509589588 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=182) (j:=187) 112611960358 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=187) (j:=192) 103520548890 (by decide +kernel))
  (chunk (n:=227) (i:=192) (j:=198) 28750918064166 (by decide +kernel))))) (merge (merge
  (chunk (n:=227) (i:=198) (j:=206) 1880279336223257114 (by decide +kernel))
  (chunk (n:=227) (i:=206) (j:=212) 28691893065754 (by decide +kernel))) (merge
  (chunk (n:=227) (i:=212) (j:=218) 28699411362330 (by decide +kernel)) (merge
  (chunk (n:=227) (i:=218) (j:=225) 6797344496032294 (by decide +kernel))
  (chunk (n:=227) (i:=225) (j:=227) 21560 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr229 : Covers 229 1 229 := (merge (merge (merge (merge
  (chunk (n:=229) (i:=1) (j:=9) 876537541813996556 (by decide +kernel)) (merge
  (chunk (n:=229) (i:=9) (j:=16) 11303031746996748 (by decide +kernel))
  (chunk (n:=229) (i:=16) (j:=23) 11292037368780300 (by decide +kernel)))) (merge (merge
  (chunk (n:=229) (i:=23) (j:=31) 1591503679881874444 (by decide +kernel))
  (chunk (n:=229) (i:=31) (j:=39) 3467222009005481494 (by decide +kernel))) (merge
  (chunk (n:=229) (i:=39) (j:=47) 4615107793608772620 (by decide +kernel))
  (chunk (n:=229) (i:=47) (j:=56) 776351909153656804886 (by decide +kernel))))) (merge (merge
  (chunk (n:=229) (i:=56) (j:=61) 96168457228 (by decide +kernel)) (merge
  (chunk (n:=229) (i:=61) (j:=71) 104300058926270781986326 (by decide +kernel))
  (chunk (n:=229) (i:=71) (j:=79) 2173582850501907990 (by decide +kernel)))) (merge (merge
  (chunk (n:=229) (i:=79) (j:=88) 961395830468156197930 (by decide +kernel))
  (chunk (n:=229) (i:=88) (j:=93) 430202824744 (by decide +kernel))) (merge
  (chunk (n:=229) (i:=93) (j:=103) 57075097060924731037196 (by decide +kernel))
  (chunk (n:=229) (i:=103) (j:=111) 1593735714054741526 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=229) (i:=111) (j:=123) 12406100875900349414697077782 (by decide +kernel)) (merge
  (chunk (n:=229) (i:=123) (j:=130) 11272246157653014 (by decide +kernel))
  (chunk (n:=229) (i:=130) (j:=138) 2893595874987478038 (by decide +kernel)))) (merge (merge
  (chunk (n:=229) (i:=138) (j:=144) 85856599025728 (by decide +kernel))
  (chunk (n:=229) (i:=144) (j:=151) 11846319371724812 (by decide +kernel))) (merge
  (chunk (n:=229) (i:=151) (j:=161) 104300056111520714198046 (by decide +kernel))
  (chunk (n:=229) (i:=161) (j:=167) 92453837741608 (by decide +kernel))))) (merge (merge
  (chunk (n:=229) (i:=167) (j:=175) 3755463509121968140 (by decide +kernel)) (merge
  (chunk (n:=229) (i:=175) (j:=186) 14611408594450455267644968 (by decide +kernel))
  (chunk (n:=229) (i:=186) (j:=197) 50879552841161494846245900 (by decide +kernel)))) (merge (merge
  (chunk (n:=229) (i:=197) (j:=205) 2890781219707693078 (by decide +kernel))
  (chunk (n:=229) (i:=205) (j:=219) 447959759286993271295053201673228 (by decide +kernel))) (merge
  (chunk (n:=229) (i:=219) (j:=228) 555567452102159895574 (by decide +kernel))
  (chunk (n:=229) (i:=228) (j:=229) 40 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr233 : Covers 233 1 233 := (merge (merge (merge
  (chunk (n:=233) (i:=1) (j:=25) 151334726828915686600691598580813988535180621802715087362 (by decide +kernel)) (merge
  (chunk (n:=233) (i:=25) (j:=45) 182735104641666288890955942863065327987422134790 (by decide +kernel))
  (chunk (n:=233) (i:=45) (j:=75) 13858046932173962190218409470802385422142694234566797076724377490424322 (by decide +kernel)))) (merge
  (chunk (n:=233) (i:=75) (j:=92) 10211191814124323723695879522040744247810 (by decide +kernel)) (merge
  (chunk (n:=233) (i:=92) (j:=103) 36277440828177351430250526 (by decide +kernel))
  (chunk (n:=233) (i:=103) (j:=128) 226024894644394128872141747717314622323686339591753672163852 (by decide +kernel))))) (merge (merge
  (chunk (n:=233) (i:=128) (j:=144) 40105422790147067891870027927077520902 (by decide +kernel)) (merge
  (chunk (n:=233) (i:=144) (j:=165) 52853882203821512456928065449131851914627283812866 (by decide +kernel))
  (chunk (n:=233) (i:=165) (j:=179) 244353272981162741461714034885122 (by decide +kernel)))) (merge (merge
  (chunk (n:=233) (i:=179) (j:=197) 2788276404809464873031491914014641176841218 (by decide +kernel))
  (chunk (n:=233) (i:=197) (j:=211) 649205474444639224993936001998850 (by decide +kernel))) (merge
  (chunk (n:=233) (i:=211) (j:=228) 14980565909861623413076537081991847215628 (by decide +kernel))
  (chunk (n:=233) (i:=228) (j:=233) 25805324812 (by decide +kernel))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr239 : Covers 239 1 239 := (merge (merge (merge (merge
  (chunk (n:=239) (i:=1) (j:=10) 2583129647127252314632 (by decide +kernel))
  (chunk (n:=239) (i:=10) (j:=30) 45985358912251742191138560861719280319047011872 (by decide +kernel))) (merge
  (chunk (n:=239) (i:=30) (j:=37) 9053414009346080 (by decide +kernel))
  (chunk (n:=239) (i:=37) (j:=52) 218118149509266499033787836779202568 (by decide +kernel)))) (merge (merge
  (chunk (n:=239) (i:=52) (j:=71) 937851553574945966472818028366488064011800096 (by decide +kernel))
  (chunk (n:=239) (i:=71) (j:=83) 4335463033966303674638271030 (by decide +kernel))) (merge
  (chunk (n:=239) (i:=83) (j:=100) 10899711145012308504818765610845823183392 (by decide +kernel))
  (chunk (n:=239) (i:=100) (j:=116) 32026127747339746497717262040076255776 (by decide +kernel))))) (merge (merge (merge
  (chunk (n:=239) (i:=116) (j:=129) 4282670604649342144995594866190 (by decide +kernel))
  (chunk (n:=239) (i:=129) (j:=153) 589819990177814569792776303376680882526835617760477839880 (by decide +kernel))) (merge
  (chunk (n:=239) (i:=153) (j:=168) 10428493556566312399633067525931528 (by decide +kernel))
  (chunk (n:=239) (i:=168) (j:=181) 1902104579586102429641452167170 (by decide +kernel)))) (merge (merge
  (chunk (n:=239) (i:=181) (j:=193) 4335217581604359365804818968 (by decide +kernel))
  (chunk (n:=239) (i:=193) (j:=209) 10644371455584228825228313851504756738 (by decide +kernel))) (merge
  (chunk (n:=239) (i:=209) (j:=220) 9926672747850883966042638 (by decide +kernel)) (merge
  (chunk (n:=239) (i:=220) (j:=230) 151161848254870343647746 (by decide +kernel))
  (chunk (n:=239) (i:=230) (j:=239) 37041546219088910338 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr241 : Covers 241 1 241 := (merge (merge (merge (merge
  (chunk (n:=241) (i:=1) (j:=12) 26767480466972706507983366 (by decide +kernel))
  (chunk (n:=241) (i:=12) (j:=19) 23146961839457814 (by decide +kernel))) (merge
  (chunk (n:=241) (i:=19) (j:=29) 47632088967245152912906 (by decide +kernel)) (merge
  (chunk (n:=241) (i:=29) (j:=46) 7494219325612466524990706776837787617798 (by decide +kernel))
  (chunk (n:=241) (i:=46) (j:=59) 1744898293594504910293757724182 (by decide +kernel))))) (merge (merge
  (chunk (n:=241) (i:=59) (j:=77) 528806825689384248791967147838570972448266 (by decide +kernel))
  (chunk (n:=241) (i:=77) (j:=92) 311659983202897605841109463582770698 (by decide +kernel))) (merge
  (chunk (n:=241) (i:=92) (j:=103) 26681481760746585075353098 (by decide +kernel)) (merge
  (chunk (n:=241) (i:=103) (j:=111) 435167108738188846 (by decide +kernel))
  (chunk (n:=241) (i:=111) (j:=127) 109048740794639238910029949144526359046 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=241) (i:=127) (j:=137) 170116307954774458108482 (by decide +kernel))
  (chunk (n:=241) (i:=137) (j:=145) 8649732889388651018 (by decide +kernel))) (merge
  (chunk (n:=241) (i:=145) (j:=156) 26681777178867742842423814 (by decide +kernel)) (merge
  (chunk (n:=241) (i:=156) (j:=169) 2854083134021618118675732497930 (by decide +kernel))
  (chunk (n:=241) (i:=169) (j:=184) 94678768976833260428543415670671890 (by decide +kernel))))) (merge (merge
  (chunk (n:=241) (i:=184) (j:=189) 258707034660 (by decide +kernel))
  (chunk (n:=241) (i:=189) (j:=203) 731604001540815478835307142841866 (by decide +kernel))) (merge
  (chunk (n:=241) (i:=203) (j:=218) 311903372132629864585656033367164434 (by decide +kernel)) (merge
  (chunk (n:=241) (i:=218) (j:=233) 52045457225055162988224650097858054 (by decide +kernel))
  (chunk (n:=241) (i:=233) (j:=241) 434054232445031942 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr251 : Covers 251 1 251 := (merge (merge (merge (merge
  (chunk (n:=251) (i:=1) (j:=15) 365247424108934701409054768628226 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=15) (j:=27) 6192127826138091618214875668 (by decide +kernel))
  (chunk (n:=251) (i:=27) (j:=37) 10332919958468249780738 (by decide +kernel)))) (merge
  (chunk (n:=251) (i:=37) (j:=43) 112227831134228 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=43) (j:=55) 29756783504174544682901181460 (by decide +kernel))
  (chunk (n:=251) (i:=55) (j:=63) 1307754741261669378 (by decide +kernel))))) (merge (merge
  (chunk (n:=251) (i:=63) (j:=71) 2738753980756005908 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=71) (j:=87) 74447519026251709125018679729914511874 (by decide +kernel))
  (chunk (n:=251) (i:=87) (j:=96) 369079601471612260882 (by decide +kernel)))) (merge
  (chunk (n:=251) (i:=96) (j:=106) 179489558591002591367718 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=106) (j:=116) 94484372347078121492994 (by decide +kernel))
  (chunk (n:=251) (i:=116) (j:=126) 94485664932947694851110 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=251) (i:=126) (j:=132) 65979590775382 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=132) (j:=139) 18599424935989762 (by decide +kernel))
  (chunk (n:=251) (i:=139) (j:=148) 1035756439605581321236 (by decide +kernel)))) (merge
  (chunk (n:=251) (i:=148) (j:=158) 179486969060876546609684 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=158) (j:=172) 1217109244014471705250536880481794 (by decide +kernel))
  (chunk (n:=251) (i:=172) (j:=183) 24263851175075501742108738 (by decide +kernel))))) (merge (merge
  (chunk (n:=251) (i:=183) (j:=195) 17333663737574761206997189122 (by decide +kernel)) (merge
  (chunk (n:=251) (i:=195) (j:=205) 94487682475443673640962 (by decide +kernel))
  (chunk (n:=251) (i:=205) (j:=220) 197350856735103943475337367985979924 (by decide +kernel)))) (merge (merge
  (chunk (n:=251) (i:=220) (j:=230) 510052622861665544831508 (by decide +kernel))
  (chunk (n:=251) (i:=230) (j:=240) 9778076464876749980198 (by decide +kernel))) (merge
  (chunk (n:=251) (i:=240) (j:=247) 5086581948940818 (by decide +kernel))
  (chunk (n:=251) (i:=247) (j:=251) 34734610 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr257 : Covers 257 1 257 := (merge (merge (merge (merge (merge
  (chunk (n:=257) (i:=1) (j:=8) 10737856427734582 (by decide +kernel))
  (chunk (n:=257) (i:=8) (j:=13) 335647475268 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=13) (j:=17) 910427714 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=17) (j:=21) 1111623258 (by decide +kernel))
  (chunk (n:=257) (i:=21) (j:=33) 16719472530583790154041132582 (by decide +kernel))))) (merge (merge
  (chunk (n:=257) (i:=33) (j:=37) 2620794434 (by decide +kernel))
  (chunk (n:=257) (i:=37) (j:=42) 26411811846 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=42) (j:=48) 59536937727542 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=48) (j:=52) 1109796406 (by decide +kernel))
  (chunk (n:=257) (i:=52) (j:=59) 18636885404681734 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=257) (i:=59) (j:=71) 27860932884152146657441089030 (by decide +kernel))
  (chunk (n:=257) (i:=71) (j:=78) 21997061658641926 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=78) (j:=82) 914761222 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=82) (j:=89) 18583971405641284 (by decide +kernel))
  (chunk (n:=257) (i:=89) (j:=95) 59400541046310 (by decide +kernel))))) (merge (merge
  (chunk (n:=257) (i:=95) (j:=102) 21961808565118470 (by decide +kernel))
  (chunk (n:=257) (i:=102) (j:=107) 284376318982 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=107) (j:=113) 42116553516550 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=113) (j:=120) 15206409124062758 (by decide +kernel))
  (chunk (n:=257) (i:=120) (j:=128) 4757549662020699686 (by decide +kernel))))))) (merge (merge (merge (merge
  (chunk (n:=257) (i:=128) (j:=132) 637941352 (by decide +kernel))
  (chunk (n:=257) (i:=132) (j:=147) 467428888959150214926705318483592710 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=147) (j:=151) 644359686 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=151) (j:=159) 2739884252404647430 (by decide +kernel))
  (chunk (n:=257) (i:=159) (j:=169) 29035609248240771671558 (by decide +kernel))))) (merge (merge
  (chunk (n:=257) (i:=169) (j:=176) 22014447684290054 (by decide +kernel))
  (chunk (n:=257) (i:=176) (j:=182) 59400807396870 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=182) (j:=188) 98982454240836 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=188) (j:=193) 361884959238 (by decide +kernel))
  (chunk (n:=257) (i:=193) (j:=200) 15259048241149446 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=257) (i:=200) (j:=205) 164117234694 (by decide +kernel))
  (chunk (n:=257) (i:=205) (j:=209) 644351542 (by decide +kernel))) (merge
  (chunk (n:=257) (i:=209) (j:=214) 164353160710 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=214) (j:=217) 4473412 (by decide +kernel))
  (chunk (n:=257) (i:=217) (j:=221) 911095334 (by decide +kernel))))) (merge (merge
  (chunk (n:=257) (i:=221) (j:=227) 42014008033798 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=227) (j:=230) 5121604 (by decide +kernel))
  (chunk (n:=257) (i:=230) (j:=240) 311787302427652428025350 (by decide +kernel)))) (merge
  (chunk (n:=257) (i:=240) (j:=246) 59657196811782 (by decide +kernel)) (merge
  (chunk (n:=257) (i:=246) (j:=251) 232034416166 (by decide +kernel))
  (chunk (n:=257) (i:=251) (j:=257) 6623477499398 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr263 : Covers 263 1 263 := (merge (merge (merge (merge (merge
  (chunk (n:=263) (i:=1) (j:=6) 181800670214 (by decide +kernel))
  (chunk (n:=263) (i:=6) (j:=10) 104999490 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=10) (j:=18) 3038287164339389972 (by decide +kernel))
  (chunk (n:=263) (i:=18) (j:=26) 3604590567860087346 (by decide +kernel)))) (merge (merge
  (chunk (n:=263) (i:=26) (j:=33) 25902381164802566 (by decide +kernel))
  (chunk (n:=263) (i:=33) (j:=39) 180406144599572 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=39) (j:=45) 94644604381738 (by decide +kernel)) (merge
  (chunk (n:=263) (i:=45) (j:=51) 46266495412756 (by decide +kernel))
  (chunk (n:=263) (i:=51) (j:=65) 123280885064255481203594124199444 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=263) (i:=65) (j:=71) 55062185772610 (by decide +kernel))
  (chunk (n:=263) (i:=71) (j:=75) 1245852166 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=75) (j:=86) 60541513511621634143169030 (by decide +kernel))
  (chunk (n:=263) (i:=86) (j:=91) 318532635142 (by decide +kernel)))) (merge (merge
  (chunk (n:=263) (i:=91) (j:=102) 89555069105778590409435654 (by decide +kernel))
  (chunk (n:=263) (i:=102) (j:=106) 1412049450 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=106) (j:=110) 1111623242 (by decide +kernel)) (merge
  (chunk (n:=263) (i:=110) (j:=121) 7452008018562557962097670 (by decide +kernel))
  (chunk (n:=263) (i:=121) (j:=128) 5636380408677938 (by decide +kernel))))))) (merge (merge (merge (merge
  (chunk (n:=263) (i:=128) (j:=135) 5636122480095750 (by decide +kernel))
  (chunk (n:=263) (i:=135) (j:=140) 283803789908 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=140) (j:=147) 14168332706386986 (by decide +kernel))
  (chunk (n:=263) (i:=147) (j:=155) 5333957432348120070 (by decide +kernel)))) (merge (merge
  (chunk (n:=263) (i:=155) (j:=162) 11868154985055786 (by decide +kernel))
  (chunk (n:=263) (i:=162) (j:=169) 5684501221348418 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=169) (j:=176) 18584160384452102 (by decide +kernel)) (merge
  (chunk (n:=263) (i:=176) (j:=183) 25339371582785098 (by decide +kernel))
  (chunk (n:=263) (i:=183) (j:=191) 3608581795069831686 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=263) (i:=191) (j:=198) 20921533126546438 (by decide +kernel))
  (chunk (n:=263) (i:=198) (j:=205) 5651576002971210 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=205) (j:=215) 350378899798846076093958 (by decide +kernel)) (merge
  (chunk (n:=263) (i:=215) (j:=224) 928968197869897385492 (by decide +kernel))
  (chunk (n:=263) (i:=224) (j:=232) 6054581750501344774 (by decide +kernel))))) (merge (merge
  (chunk (n:=263) (i:=232) (j:=240) 5333972885506233350 (by decide +kernel))
  (chunk (n:=263) (i:=240) (j:=245) 87009929734 (by decide +kernel))) (merge
  (chunk (n:=263) (i:=245) (j:=254) 111114545216326075924 (by decide +kernel)) (merge
  (chunk (n:=263) (i:=254) (j:=258) 840184406 (by decide +kernel))
  (chunk (n:=263) (i:=258) (j:=263) 180725486634 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr269 : Covers 269 1 269 := (merge (merge (merge (merge
  (chunk (n:=269) (i:=1) (j:=10) 148162248623285602316 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=10) (j:=19) 1109121198908659730440 (by decide +kernel))
  (chunk (n:=269) (i:=19) (j:=31) 9918065426720452427706272780 (by decide +kernel)))) (merge
  (chunk (n:=269) (i:=31) (j:=43) 4347363619304873721366580232 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=43) (j:=55) 2490481857963687356582857740 (by decide +kernel))
  (chunk (n:=269) (i:=55) (j:=69) 162899301567265535698876228175910 (by decide +kernel))))) (merge (merge
  (chunk (n:=269) (i:=69) (j:=84) 104010734234334524070950515292506120 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=84) (j:=94) 37927087941035125245990 (by decide +kernel))
  (chunk (n:=269) (i:=94) (j:=105) 50831776490641402456711176 (by decide +kernel)))) (merge
  (chunk (n:=269) (i:=105) (j:=116) 16991225209686106290261000 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=116) (j:=127) 38742516855065099554262024 (by decide +kernel))
  (chunk (n:=269) (i:=127) (j:=139) 13008079821654309825147311118 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=269) (i:=139) (j:=154) 72855051607347997485350192199503374 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=154) (j:=167) 1113565788890513457884971928584 (by decide +kernel))
  (chunk (n:=269) (i:=167) (j:=179) 15483959936255556243669388814 (by decide +kernel)))) (merge
  (chunk (n:=269) (i:=179) (j:=188) 591308040614776938510 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=188) (j:=197) 148159508553939814412 (by decide +kernel))
  (chunk (n:=269) (i:=197) (j:=207) 151338531793327803336724 (by decide +kernel))))) (merge (merge
  (chunk (n:=269) (i:=207) (j:=218) 14564037357920900167509512 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=218) (j:=230) 3728393488981705939332371464 (by decide +kernel))
  (chunk (n:=269) (i:=230) (j:=242) 3728384154922449242456066098 (by decide +kernel)))) (merge
  (chunk (n:=269) (i:=242) (j:=253) 9728225270276546162593292 (by decide +kernel)) (merge
  (chunk (n:=269) (i:=253) (j:=263) 57037912529790017481236 (by decide +kernel))
  (chunk (n:=269) (i:=263) (j:=269) 8882329225236 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr271 : Covers 271 1 271 := (merge (merge (merge (merge
  (chunk (n:=271) (i:=1) (j:=22) 14672329813192669320319395812180935357959154304518 (by decide +kernel))
  (chunk (n:=271) (i:=22) (j:=30) 5623876674801774604 (by decide +kernel))) (merge
  (chunk (n:=271) (i:=30) (j:=44) 568385944864097767275015187336202 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=44) (j:=58) 852815050708859211187642077415942 (by decide +kernel))
  (chunk (n:=271) (i:=58) (j:=69) 152353762958682150679613450 (by decide +kernel))))) (merge (merge
  (chunk (n:=271) (i:=69) (j:=78) 2324725489771463051782 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=78) (j:=85) 1702097653990918 (by decide +kernel))
  (chunk (n:=271) (i:=85) (j:=98) 480332852947822402301017720348 (by decide +kernel)))) (merge
  (chunk (n:=271) (i:=98) (j:=103) 51640961034 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=103) (j:=116) 952602170567124193648753378828 (by decide +kernel))
  (chunk (n:=271) (i:=116) (j:=129) 1269519627991389364853032748556 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=271) (i:=129) (j:=138) 1771321472113147774474 (by decide +kernel))
  (chunk (n:=271) (i:=138) (j:=156) 1048763578852774197468527306320169081899532 (by decide +kernel))) (merge
  (chunk (n:=271) (i:=156) (j:=173) 4099391305835419165870747902992729114124 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=173) (j:=187) 203618246887836549758715156892170 (by decide +kernel))
  (chunk (n:=271) (i:=187) (j:=206) 359253116883424711595726853722728347688371718 (by decide +kernel))))) (merge (merge
  (chunk (n:=271) (i:=206) (j:=218) 27860932886746226639870757424 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=218) (j:=228) 57185340748701643835910 (by decide +kernel))
  (chunk (n:=271) (i:=228) (j:=240) 3733191376573301230592984604 (by decide +kernel)))) (merge
  (chunk (n:=271) (i:=240) (j:=251) 7301556375575237669946896 (by decide +kernel)) (merge
  (chunk (n:=271) (i:=251) (j:=266) 31275952842101912890897068219959818 (by decide +kernel))
  (chunk (n:=271) (i:=266) (j:=271) 43152050694 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr277 : Covers 277 1 277 := (merge (merge (merge (merge
  (chunk (n:=277) (i:=1) (j:=14) 2699350148663904156263168214020 (by decide +kernel))
  (chunk (n:=277) (i:=14) (j:=29) 145749713584210628304562909146776594 (by decide +kernel))) (merge
  (chunk (n:=277) (i:=29) (j:=42) 2223981069650943343651019686930 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=42) (j:=55) 3645738336475548956171801338372 (by decide +kernel))
  (chunk (n:=277) (i:=55) (j:=68) 2378123937945522102863906341892 (by decide +kernel))))) (merge (merge
  (chunk (n:=277) (i:=68) (j:=78) 161079132112096050676742 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=78) (j:=86) 437416633088214050 (by decide +kernel))
  (chunk (n:=277) (i:=86) (j:=103) 60578258422963006617185091654587083264516 (by decide +kernel)))) (merge
  (chunk (n:=277) (i:=103) (j:=113) 161078267434033354248732 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=113) (j:=122) 110976580593619311620 (by decide +kernel))
  (chunk (n:=277) (i:=122) (j:=134) 5575594327541208809591938052 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=277) (i:=134) (j:=156) 10484835717548842294193207977987929587337597903177220 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=156) (j:=165) 848983703279362120734 (by decide +kernel))
  (chunk (n:=277) (i:=165) (j:=176) 7338669496951537503703580 (by decide +kernel)))) (merge
  (chunk (n:=277) (i:=176) (j:=193) 9535902532961033687642218452328001971204 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=193) (j:=203) 330898135988490923542020 (by decide +kernel))
  (chunk (n:=277) (i:=203) (j:=214) 36494781519755356112552966 (by decide +kernel))))) (merge (merge
  (chunk (n:=277) (i:=214) (j:=220) 30907157327890 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=220) (j:=234) 365401528310972990576234002649604 (by decide +kernel))
  (chunk (n:=277) (i:=234) (j:=246) 17955098833670474692500391428 (by decide +kernel)))) (merge
  (chunk (n:=277) (i:=246) (j:=254) 289950141691730962 (by decide +kernel)) (merge
  (chunk (n:=277) (i:=254) (j:=268) 122012613132787325596453451340804 (by decide +kernel))
  (chunk (n:=277) (i:=268) (j:=277) 554704458464971851282 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr281 : Covers 281 1 281 := (merge (merge (merge (merge
  (chunk (n:=281) (i:=1) (j:=9) 2175803821375228940 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=9) (j:=18) 1329037596090780353036 (by decide +kernel))
  (chunk (n:=281) (i:=18) (j:=28) 236156518079085043388940 (by decide +kernel)))) (merge
  (chunk (n:=281) (i:=28) (j:=48) 68775676534882138298028722347138700583241911298 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=48) (j:=59) 87099659596121408769505282 (by decide +kernel))
  (chunk (n:=281) (i:=59) (j:=75) 23989021390399096147365819839892554242 (by decide +kernel))))) (merge (merge
  (chunk (n:=281) (i:=75) (j:=94) 1249016652340088653040985617527010917132009986 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=94) (j:=100) 2207647561758 (by decide +kernel))
  (chunk (n:=281) (i:=100) (j:=109) 222248140261871979532 (by decide +kernel)))) (merge
  (chunk (n:=281) (i:=109) (j:=111) 30818 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=111) (j:=120) 479773554653360437250 (by decide +kernel))
  (chunk (n:=281) (i:=120) (j:=127) 7331595112418334 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=281) (i:=127) (j:=144) 8881912097244168612165147644405285132802 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=144) (j:=157) 5705049173937951912022824333842 (by decide +kernel))
  (chunk (n:=281) (i:=157) (j:=169) 30332034739209639339051063810 (by decide +kernel)))) (merge
  (chunk (n:=281) (i:=169) (j:=179) 236340985515355272256018 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=179) (j:=191) 3728383933127505795158377016 (by decide +kernel))
  (chunk (n:=281) (i:=191) (j:=205) 243551087816597008599535201419778 (by decide +kernel))))) (merge (merge
  (chunk (n:=281) (i:=205) (j:=215) 462828961371086662668802 (by decide +kernel)) (merge
  (chunk (n:=281) (i:=215) (j:=227) 9316105481394343063666691084 (by decide +kernel))
  (chunk (n:=281) (i:=227) (j:=242) 62348286233197723881604083817263618 (by decide +kernel)))) (merge (merge
  (chunk (n:=281) (i:=242) (j:=251) 480912947887897444882 (by decide +kernel))
  (chunk (n:=281) (i:=251) (j:=261) 265375730015266409284098 (by decide +kernel))) (merge
  (chunk (n:=281) (i:=261) (j:=278) 747036559745982194655291080376961862658 (by decide +kernel))
  (chunk (n:=281) (i:=278) (j:=281) 3277324 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr283 : Covers 283 1 283 := (merge (merge (merge (merge (merge
  (chunk (n:=283) (i:=1) (j:=7) 65996872884770 (by decide +kernel))
  (chunk (n:=283) (i:=7) (j:=13) 26534713373702 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=13) (j:=20) 1695628023702050 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=20) (j:=27) 14643399040178228 (by decide +kernel))
  (chunk (n:=283) (i:=27) (j:=34) 11859436167895046 (by decide +kernel))))) (merge (merge
  (chunk (n:=283) (i:=34) (j:=42) 4757516548393272838 (by decide +kernel))
  (chunk (n:=283) (i:=42) (j:=49) 9596641273710104 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=49) (j:=57) 1731077730182767138 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=57) (j:=67) 28445313442357188237318 (by decide +kernel))
  (chunk (n:=283) (i:=67) (j:=74) 16895121545112116 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=283) (i:=74) (j:=75) 186 (by decide +kernel))
  (chunk (n:=283) (i:=75) (j:=81) 37564489017350 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=81) (j:=89) 2884049889164658182 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=89) (j:=96) 11303151903049240 (by decide +kernel))
  (chunk (n:=283) (i:=96) (j:=105) 738308890472229511686 (by decide +kernel))))) (merge (merge
  (chunk (n:=283) (i:=105) (j:=115) 113779959388845409444358 (by decide +kernel))
  (chunk (n:=283) (i:=115) (j:=123) 2459534969740339240 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=123) (j:=132) 445173542225446438434 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=132) (j:=139) 9596563829694982 (by decide +kernel))
  (chunk (n:=283) (i:=139) (j:=150) 72564326531673774715181080 (by decide +kernel))))))) (merge (merge (merge (merge
  (chunk (n:=283) (i:=150) (j:=157) 33783740407357958 (by decide +kernel))
  (chunk (n:=283) (i:=157) (j:=169) 7456682900696435446746980870 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=169) (j:=175) 26414151778856 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=175) (j:=183) 1741230740342310424 (by decide +kernel))
  (chunk (n:=283) (i:=183) (j:=189) 26415156568618 (by decide +kernel))))) (merge (merge
  (chunk (n:=283) (i:=189) (j:=196) 16925908338616838 (by decide +kernel))
  (chunk (n:=283) (i:=196) (j:=205) 1661938044364174788130 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=205) (j:=209) 1411917866 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=209) (j:=214) 224445995032 (by decide +kernel))
  (chunk (n:=283) (i:=214) (j:=218) 710161432 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=283) (i:=218) (j:=223) 387119056486 (by decide +kernel))
  (chunk (n:=283) (i:=223) (j:=229) 46359978059816 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=229) (j:=234) 146434178072 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=234) (j:=240) 46283274454552 (by decide +kernel))
  (chunk (n:=283) (i:=240) (j:=245) 146701559868 (by decide +kernel))))) (merge (merge
  (chunk (n:=283) (i:=245) (j:=254) 1663240147683143718918 (by decide +kernel))
  (chunk (n:=283) (i:=254) (j:=267) 3329480999807472069780928071174 (by decide +kernel))) (merge
  (chunk (n:=283) (i:=267) (j:=277) 113779956554227895371298 (by decide +kernel)) (merge
  (chunk (n:=283) (i:=277) (j:=280) 2644522 (by decide +kernel))
  (chunk (n:=283) (i:=280) (j:=283) 3933736 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pr293 : Covers 293 1 293 := (merge (merge (merge (merge
  (chunk (n:=293) (i:=1) (j:=25) 294814595512396088459667219228904977326173374920410926082 (by decide +kernel))
  (chunk (n:=293) (i:=25) (j:=38) 4754347500986819035501334364684 (by decide +kernel))) (merge
  (chunk (n:=293) (i:=38) (j:=53) 280506202051698080617913475675193858 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=53) (j:=64) 38780110603949307260046342 (by decide +kernel))
  (chunk (n:=293) (i:=64) (j:=77) 952597373341591036717934840838 (by decide +kernel))))) (merge (merge
  (chunk (n:=293) (i:=77) (j:=95) 178315966829373995954006925528311363928582 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=95) (j:=102) 5642703505599494 (by decide +kernel))
  (chunk (n:=293) (i:=102) (j:=113) 147517321519426717939139092 (by decide +kernel)))) (merge
  (chunk (n:=293) (i:=113) (j:=121) 3173914045044098562 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=121) (j:=131) 28374264614976665821186 (by decide +kernel))
  (chunk (n:=293) (i:=131) (j:=146) 31196883130954191987308981807481346 (by decide +kernel)))))) (merge (merge (merge
  (chunk (n:=293) (i:=146) (j:=162) 42545722611933224299067477108979805186 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=162) (j:=177) 166559632940195438156063595448107526 (by decide +kernel))
  (chunk (n:=293) (i:=177) (j:=191) 243549235760834969959731932955138 (by decide +kernel)))) (merge
  (chunk (n:=293) (i:=191) (j:=195) 1913404422 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=195) (j:=201) 99008593134082 (by decide +kernel))
  (chunk (n:=293) (i:=201) (j:=227) 70717877384533420778978090855086464333408093481300413061005826 (by decide +kernel))))) (merge (merge
  (chunk (n:=293) (i:=227) (j:=234) 32090355495863810 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=234) (j:=247) 952597334860974123089890640390 (by decide +kernel))
  (chunk (n:=293) (i:=247) (j:=258) 108812990012335844674109954 (by decide +kernel)))) (merge
  (chunk (n:=293) (i:=258) (j:=279) 46802441886619296766058213583129635721343798740486 (by decide +kernel)) (merge
  (chunk (n:=293) (i:=279) (j:=292) 1594474080863671585355113562630 (by decide +kernel))
  (chunk (n:=293) (i:=292) (j:=293) 12 (by decide +kernel)))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem all : Span 7 301 := (join (join (join (join (join (join (single pr7) (join (absent 8 11 (by decide +kernel)) (single pr11))) (join (join (absent 12 13 (by decide +kernel)) (single pr13)) (join (absent 14 17 (by decide +kernel)) (single pr17)))) (join (join (absent 18 19 (by decide +kernel)) (join (single pr19) (absent 20 23 (by decide +kernel)))) (join (join (single pr23) (absent 24 29 (by decide +kernel))) (join (single pr29) (absent 30 31 (by decide +kernel)))))) (join (join (join (single pr31) (join (absent 32 37 (by decide +kernel)) (single pr37))) (join (join (absent 38 41 (by decide +kernel)) (single pr41)) (join (absent 42 43 (by decide +kernel)) (single pr43)))) (join (join (join (absent 44 47 (by decide +kernel)) (single pr47)) (join (absent 48 53 (by decide +kernel)) (single pr53))) (join (join (absent 54 59 (by decide +kernel)) (single pr59)) (join (absent 60 61 (by decide +kernel)) (single pr61)))))) (join (join (join (join (absent 62 67 (by decide +kernel)) (join (single pr67) (absent 68 71 (by decide +kernel)))) (join (join (single pr71) (absent 72 73 (by decide +kernel))) (join (single pr73) (absent 74 79 (by decide +kernel))))) (join (join (join (single pr79) (absent 80 83 (by decide +kernel))) (join (single pr83) (absent 84 89 (by decide +kernel)))) (join (join (single pr89) (absent 90 97 (by decide +kernel))) (join (single pr97) (absent 98 101 (by decide +kernel)))))) (join (join (join (single pr101) (join (absent 102 103 (by decide +kernel)) (single pr103))) (join (join (absent 104 107 (by decide +kernel)) (single pr107)) (join (absent 108 109 (by decide +kernel)) (single pr109)))) (join (join (join (absent 110 113 (by decide +kernel)) (single pr113)) (join (absent 114 127 (by decide +kernel)) (single pr127))) (join (join (absent 128 131 (by decide +kernel)) (single pr131)) (join (absent 132 137 (by decide +kernel)) (single pr137))))))) (join (join (join (join (join (absent 138 139 (by decide +kernel)) (join (single pr139) (absent 140 149 (by decide +kernel)))) (join (join (single pr149) (absent 150 151 (by decide +kernel))) (join (single pr151) (absent 152 157 (by decide +kernel))))) (join (join (single pr157) (join (absent 158 163 (by decide +kernel)) (single pr163))) (join (join (absent 164 167 (by decide +kernel)) (single pr167)) (join (absent 168 173 (by decide +kernel)) (single pr173))))) (join (join (join (absent 174 179 (by decide +kernel)) (join (single pr179) (absent 180 181 (by decide +kernel)))) (join (join (single pr181) (absent 182 191 (by decide +kernel))) (join (single pr191) (absent 192 193 (by decide +kernel))))) (join (join (join (single pr193) (absent 194 197 (by decide +kernel))) (join (single pr197) (absent 198 199 (by decide +kernel)))) (join (join (single pr199) (absent 200 211 (by decide +kernel))) (join (single pr211) (absent 212 223 (by decide +kernel))))))) (join (join (join (join (single pr223) (join (absent 224 227 (by decide +kernel)) (single pr227))) (join (join (absent 228 229 (by decide +kernel)) (single pr229)) (join (absent 230 233 (by decide +kernel)) (single pr233)))) (join (join (join (absent 234 239 (by decide +kernel)) (single pr239)) (join (absent 240 241 (by decide +kernel)) (single pr241))) (join (join (absent 242 251 (by decide +kernel)) (single pr251)) (join (absent 252 257 (by decide +kernel)) (single pr257))))) (join (join (join (absent 258 263 (by decide +kernel)) (join (single pr263) (absent 264 269 (by decide +kernel)))) (join (join (single pr269) (absent 270 271 (by decide +kernel))) (join (single pr271) (absent 272 277 (by decide +kernel))))) (join (join (join (single pr277) (absent 278 281 (by decide +kernel))) (join (single pr281) (absent 282 283 (by decide +kernel)))) (join (join (single pr283) (absent 284 293 (by decide +kernel))) (join (single pr293) (absent 294 301 (by decide +kernel)))))))))
-- 16738073

end Help300

open Help300 in
theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro n hn hp hn'
  let L := base (n-1)
  have ⟨hpos,he⟩ := base_ok (n-1)
  have ⟨h120,hall⟩ := (he L).mp (dvd_refl L)
  refine ⟨L*n,Nat.mul_pos hpos hp.pos,dvd_mul_of_dvd_left h120 _,?_,?_⟩
  · intro d hd h
    rcases h.eq_or_lt with rfl|hlt
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (hall d hd (by omega)) _
  intro t h120' ht hnot
  obtain ⟨i,hi⟩ : L ∣ t.val := (he _).mpr ⟨h120',fun d hd h => ht d hd (by omega)⟩
  have i1 : 1 ≤ i := by
    by_contra! h
    exact hnot (by rw [hi, show i = 0 by omega, mul_zero]; exact dvd_zero _)
  have i2 : i < n := (Nat.mul_lt_mul_left hpos).mp (hi ▸ t.isLt)
  obtain ⟨p,hp'⟩ := Help300.all n hn' (by omega) hp i i1 i2
  let r := L*i % (p-1)
  simp only [helpful,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨hp₁,hp₂,p2,p3,r1,r2⟩,e⟩ := hp'
  have p1 := Help300.prime hp₁ hp₂ p2
  exact ⟨p,r,p1,p2,p3,r1,by rw [hi],check_ok p1 p2 r1 (Nat.even_iff.mpr r2) e⟩
