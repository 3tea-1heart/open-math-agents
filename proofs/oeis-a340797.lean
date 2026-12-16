import OMAStatements.S_oeis_a340797
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Log

-- Problem: A340797: Integers whose number of divisors that are Brazilian sets a new record.
-- Upstream: formal-conjectures statements/oeis-a340797.lean:0

open OMA.S_oeis_a340797
namespace A340797Proof

def cap : ℕ := 2095133040
def ps : List ℕ := [2,3,5,7,11,13,17,19,23]
def bad : List ℕ := [1,2,3,4,5,6,9,11,17,19,23,25,49,169,289,361,529]
def loss (n : ℕ) := (bad.filter fun d => n % d == 0).length

def hc : List ℕ := [1,2,4,6,12,24,36,48,60,120,180,240,360,720,840,1260,1680,2520,5040,7560,10080,15120,20160,25200,27720,45360,50400,55440,83160,110880,166320,221760,277200,332640,498960,554400,665280,720720,1081080,1441440,2162160,2882880,3603600,4324320,6486480,7207200,8648640,10810800,14414400,17297280,21621600,32432400,36756720,43243200,61261200,73513440,110270160,122522400,147026880,183783600,245044800,294053760,367567200,551350800,698377680,735134400,1102701600,1396755360,2095133040]

def t (n : ℕ) := (ps.map fun p => n.primeFactorsList.count p + 1).prod

-- The logarithmic bound treats every remaining prime factor as a separate binary choice.
def scan (lim bd : ℕ) (br : Bool) (pp : List ℕ) (a w : ℕ) : Bool :=
  let l := if br then loss a else 0
  match pp with
  | [] => w * 2 ^ Nat.log 29 (lim/a) - l ≤ bd
  | p::rest =>
    let e := Nat.log p (lim/a)
    if w*2^e - l ≤ bd then true
    else (List.range (e+1)).all fun i => scan lim bd br rest (a*p^i) (w*(i+1))

def checkStep (a b : ℕ) : Bool :=
  (a < b) && (t a < t b) && scan (b-1) (t a) false ps 1 1 &&
  (if 240 ≤ b then (0 < t b - loss b) &&
    ((t a < t b - loss b + 1) || scan (b-1) (t b - loss b - 1) true ps 1 1) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma certificate : (hc.zip hc.tail).all (fun p => checkStep p.1 p.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma smooth_check : hc.all (fun n => (0<n) && (n.primeFactorsList.all fun p => ps.contains p)) = true := by
  decide +kernel

lemma smooth {n : ℕ} (hn : n ∈ hc) : 0 < n ∧ ∀ q ∈ n.primeFactorsList, q ∈ ps := by
  have h := List.all_eq_true.mp smooth_check n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun p hb => by simpa using List.all_eq_true.mp h.2 p hb⟩

lemma t_sound {n : ℕ} (hn : n ∈ hc) : tau n = t n := by
  unfold tau t
  rw [Nat.card_divisors (Nat.ne_of_gt (smooth hn).1)]
  simp_rw [Nat.primeFactorsList_count_eq]
  rw [← List.prod_toFinset _ (show ps.Nodup by decide)]
  apply Finset.prod_subset
  · intro q hq
    exact List.mem_toFinset.mpr ((smooth hn).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq))
  · intro q _ hq
    have : n.factorization q = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
    simp [this]

lemma loss_eq (n : ℕ) : loss n = (bad.toFinset.filter fun d => d ∣ n).card := by
  unfold loss
  rw [← List.toFinset_card_of_nodup ((show bad.Nodup by decide).filter _), List.toFinset_filter]
  congr 1
  ext d
  simp [Nat.dvd_iff_mod_eq_zero]

lemma loss_mono {a b : ℕ} (h : a ∣ b) : loss a ≤ loss b := by
  rw [loss_eq, loss_eq]
  apply Finset.card_le_card
  intro d hd
  rcases Finset.mem_filter.mp hd with ⟨hm, hda⟩
  exact Finset.mem_filter.mpr ⟨hm, hda.trans h⟩

lemma loss_pos (n : ℕ) : 0 < loss n := by
  rw [loss_eq]
  apply Finset.card_pos.mpr
  exact ⟨1, Finset.mem_filter.mpr ⟨by decide, one_dvd _⟩⟩

instance bdec (n : ℕ) : Decidable (Brazilian n) := by
  unfold Brazilian
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma bad_check : bad.all (fun d => !decide (Brazilian d)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma small_check : ps.all (fun p => (bad.contains p || decide (Brazilian p)) &&
    (bad.contains (p^2) || decide (Brazilian (p^2)))) = true := by
  decide +kernel

lemma small_sound {p : ℕ} (hp : p ∈ ps) :
    (p ∈ bad ∨ Brazilian p) ∧ (p^2 ∈ bad ∨ Brazilian (p^2)) := by
  simpa using List.all_eq_true.mp small_check p hp

lemma bpair {a q : ℕ} (ha : 2 ≤ a) (hq : a + 2 ≤ q) : Brazilian (a*q) := by
  unfold Brazilian
  have hh : q-1+1 = q := by omega
  have hqa : a < q-1 := by omega
  have hh' : q < a*q := by nlinarith
  refine ⟨⟨q-1, by omega⟩, ?_, ?_, ?_⟩
  · change 2 ≤ q-1
    omega
  · change q-1+1 < a*q
    omega
  change List.Pairwise (fun x y => x = y) ((q-1).digits (a*q))
  have hv : Nat.ofDigits (q-1) [a,a] = a*q := by
    simp [Nat.ofDigits_cons]
    nlinarith
  rw [← hv, Nat.digits_ofDigits _ (by omega)]
  · simp
  · simpa
  · simp; omega

lemma exception {d : ℕ} (hd : 0 < d) (hb : ¬ Brazilian d) : d = 1 ∨ d = 6 ∨ d.Prime ∨ d = d.minFac ^ 2 := by
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases hp : d.Prime
  · exact Or.inr (Or.inr (Or.inl hp))
  let p := d.minFac
  have pp : p.Prime := Nat.minFac_prime h1
  have hp2 := pp.two_le
  obtain ⟨q, hq⟩ := Nat.minFac_dvd d
  change d = p*q at hq
  have hq2 : q ≥ 2 := by
    by_contra! hh
    interval_cases q <;> simp_all
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq2 (hq ▸ dvd_mul_left q p)
  by_cases he : q = p
  · refine Or.inr (Or.inr (Or.inr ?_))
    change d = p^2
    exact hq.trans (by rw [he, pow_two])
  by_cases hn : q = p+1
  · by_cases ht : p = 2
    · exact Or.inr (Or.inl (by rw [hq, hn, ht]))
    obtain ⟨r, hr⟩ := pp.odd_of_ne_two ht
    have hdiv : 2 ∣ d := by
      have hqev : 2 ∣ q := ⟨r+1, by omega⟩
      exact dvd_trans hqev (hq ▸ dvd_mul_left q p)
    have hle : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) hdiv
    omega
  · exfalso
    apply hb
    rw [hq]
    apply bpair hp2 (by omega)

lemma bad_subset {n : ℕ} (hn : n ≠ 0) :
    (bad.toFinset.filter fun d => d ∣ n) ⊆ n.divisors.filter (fun d => ¬ Brazilian d) := by
  intro d hd
  simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset] at hd ⊢
  have h := List.all_eq_true.mp bad_check d hd.1
  exact ⟨⟨hd.2, hn⟩, by simpa using h⟩

lemma counts (n : ℕ) : brazilCount n + (n.divisors.filter fun d => ¬ Brazilian d).card = tau n := by
  have hf : (n.divisors.filter Brazilian).card = brazilCount n := by
    unfold brazilCount
    congr 1
    ext d
    simp
  rw [← hf]
  exact Finset.card_filter_add_card_filter_not (s := n.divisors) (p := Brazilian)

lemma loss_upper {n : ℕ} (hn : n ≠ 0) : brazilCount n ≤ tau n - loss n := by
  have hle := Finset.card_le_card (bad_subset hn)
  rw [← loss_eq] at hle
  have he := counts n
  omega

lemma loss_exact {n : ℕ} (hn : n ∈ hc) : brazilCount n = t n - loss n := by
  have hn0 := Nat.ne_of_gt (smooth hn).1
  have getp (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ ps :=
    (smooth hn).2 _ ((Nat.mem_primeFactorsList hn0).mpr ⟨hp,hd⟩)
  have he : (bad.toFinset.filter fun d => d ∣ n) = n.divisors.filter (fun d => ¬ Brazilian d) := by
    apply Finset.Subset.antisymm (bad_subset hn0)
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    simp only [Finset.mem_filter, Nat.mem_divisors, List.mem_toFinset] at hd ⊢
    refine ⟨?_, hd.1.1⟩
    rcases exception hd0 hd.2 with rfl | rfl | hp | hh
    · decide
    · decide
    · exact (small_sound (getp d hp hd.1.1)).1.resolve_right hd.2
    · by_cases h1 : d = 1
      · rw [h1]; decide
      have hp := Nat.minFac_prime h1
      have hp' := getp _ hp ((Nat.minFac_dvd d).trans hd.1.1)
      have hq : ¬ Brazilian (d.minFac ^ 2) := by rw [← hh]; exact hd.2
      have hmem := (small_sound hp').2.resolve_right hq
      rw [hh]
      exact hmem
  have hs := counts n
  rw [← he, ← loss_eq, t_sound hn] at hs
  omega

lemma tau_split {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    tau r = (r.factorization p + 1) * tau (r / p ^ r.factorization p) := by
  have he := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
  have hcop := (Nat.coprime_ordCompl hp hr).pow_left (r.factorization p)
  have hh := hcop.card_divisors_mul
  unfold tau
  rw [he, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hh
  exact hh

lemma small_factor {p r lim a : ℕ} (hp : 1 < p) (ha : a > 0) (hr : r ≠ 0) (hb : a*r ≤ lim)
    (hq : ∀ q, q.Prime → q ∣ r → p ≤ q) : tau r ≤ 2 ^ Nat.log p (lim/a) := by
  let s := ∑ q ∈ r.primeFactors, r.factorization q
  have hh : p ^ s ≤ r := by
    have hf := Nat.prod_factorization_pow_eq_self hr
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hf
    rw [← hf]
    change p ^ (∑ q ∈ r.primeFactors, r.factorization q) ≤ _
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro q hq'
    obtain ⟨hp', hd', _⟩ := Nat.mem_primeFactors.mp hq'
    exact Nat.pow_le_pow_left (hq q hp' hd') _
  have hexp : s ≤ Nat.log p (lim/a) := Nat.le_log_of_pow_le hp (hh.trans ((Nat.le_div_iff_mul_le ha).2 (by simpa [Nat.mul_comm] using hb)))
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hexp)
  change r.divisors.card ≤ 2 ^ s
  rw [Nat.card_divisors hr]
  change (∏ x ∈ r.primeFactors, (r.factorization x + 1)) ≤ 2 ^ (∑ q ∈ r.primeFactors, r.factorization q)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro q _
  have hak (k : ℕ) : k+1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  exact hak _

lemma prune_sound {lim bd a w r : ℕ} {br : Bool}
    (ha : 0 < a) (hr : r ≠ 0) (hb : a*r ≤ lim)
    (p : ℕ) (hp1 : 1 < p) (hq1 : ∀ q, q.Prime → q ∣ r → p ≤ q)
    (ht : w * 2^Nat.log p (lim/a) - (if br then loss a else 0) ≤ bd) :
    w*tau r - (if br then loss (a*r) else 0) ≤ bd := by
  have hlo : (if br then loss a else 0) ≤ (if br then loss (a*r) else 0) := by
    split <;> simp_all only [dvd_mul_right, loss_mono, le_rfl]
  have hh := Nat.mul_le_mul_left w (small_factor hp1 ha hr hb hq1)
  omega

lemma scan_sound (lim bd : ℕ) (br : Bool) (pp : List ℕ) (a w r : ℕ)
    (ha : 0 < a) (hr : r ≠ 0) (hb : a*r ≤ lim)
    (hs : pp.Pairwise (· < ·)) (hp : ∀ p ∈ pp, p.Prime ∧ p < 29)
    (hq : ∀ q, q.Prime → q ∣ r → 29 ≤ q ∨ q ∈ pp)
    (hc : scan lim bd br pp a w = true) :
    w*tau r - (if br then loss (a*r) else 0) ≤ bd := by
  induction pp generalizing a w r with
  | nil =>
    apply prune_sound ha hr hb 29 (by decide) (fun q hq' hd => (hq q hq' hd).resolve_right (by simp))
    simpa [scan] using hc
  | cons p pp ih =>
    have hp' := hp p (by simp)
    by_cases ht : w*2^Nat.log p (lim/a) - (if br then loss a else 0) ≤ bd
    · apply prune_sound ha hr hb p hp'.1.one_lt _ ht
      intro q hq' hd
      rcases hq q hq' hd with hh | hh
      · omega
      rcases List.mem_cons.mp hh with rfl | hh
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hs).1 _ hh)
    · have hscan : (List.range (Nat.log p (lim/a) + 1)).all
          (fun i => scan lim bd br pp (a*p^i) (w*(i+1))) = true := by
        simpa only [scan, if_neg ht] using hc
      let i := r.factorization p
      let b := r / p^i
      have hd : p^i ∣ r := Nat.ordProj_dvd r p
      have hmul : p^i * b = r := Nat.mul_div_cancel' hd
      have hpos : 0 < p^i := pow_pos hp'.1.pos _
      have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hr hmul.symm
      have hi : i ∈ List.range (Nat.log p (lim/a) + 1) := by
        apply List.mem_range.mpr
        apply Nat.lt_succ_of_le
        apply Nat.le_log_of_pow_le hp'.1.one_lt
        apply (Nat.le_div_iff_mul_le ha).2
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_left a (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd)).trans hb
      have hh := ih (a*p^i) (w*(i+1)) b (Nat.mul_pos ha hpos) hb0
        (by simpa only [Nat.mul_assoc, hmul] using hb) (List.pairwise_cons.mp hs).2
        (fun q hq' => hp q (List.mem_cons_of_mem _ hq'))
        (by
          intro q hqp hqd
          rcases hq q hqp (hqd.trans (Nat.div_dvd_of_dvd hd)) with hh | hh
          · exact Or.inl hh
          · rcases List.mem_cons.mp hh with rfl | hh
            · exact False.elim (Nat.not_dvd_ordCompl hp'.1 hr hqd)
            · exact Or.inr hh)
        (List.all_eq_true.mp hscan i hi)
      have hts : (i+1)*tau b = tau r := (tau_split hp'.1 hr).symm
      simpa only [Nat.mul_assoc, hmul, hts] using hh

lemma scan_full {lim bd m : ℕ} {br : Bool} (hm : 0 < m) (hl : m ≤ lim)
    (hc : scan lim bd br ps 1 1 = true) : tau m - (if br then loss m else 0) ≤ bd := by
  have hp : ∀ p ∈ ps, Nat.Prime p ∧ p < 29 := by
    intro p hp
    have hh : ps.all (fun q => decide (Nat.Prime q ∧ q < 29)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hh p hp)
  have hh : ∀ q : Fin 29, Nat.Prime (q : ℕ) → (q : ℕ) ∈ ps := by decide
  have hq (p : ℕ) (hp' : p.Prime) : 29 ≤ p ∨ p ∈ ps := by
    by_cases h : p < 29
    · exact Or.inr (hh ⟨p,h⟩ hp')
    · exact Or.inl (Nat.le_of_not_gt h)
  have hs := scan_sound lim bd br ps 1 1 m (by decide) (Nat.ne_of_gt hm) (by simpa) (by decide) hp (fun p hp' _ => hq p hp') hc
  simpa using hs

def Step (a b : ℕ) : Prop := a < b ∧ Record tau b ∧
    (∀ m, 0 < m → m < b → tau m ≤ tau a) ∧ (240 ≤ b → Record brazilCount b)

lemma step_sound {a b : ℕ} (ha : a ∈ hc) (hb : b ∈ hc) (hh : checkStep a b = true) : Step a b := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨hab, ht⟩, htst⟩, hbst⟩
  have hbound (m : ℕ) (hm : 0 < m) (hmb : m < b) : tau m ≤ tau a := by
    have hs := scan_full hm (show m ≤ b-1 by omega) htst
    simpa [t_sound ha] using hs
  refine ⟨hab, ⟨(smooth hb).1, ?_⟩, hbound, ?_⟩
  · intro m hm hmb
    rw [← t_sound ha, ← t_sound hb] at ht
    exact (hbound m hm hmb).trans_lt ht
  · intro h240
    refine ⟨(smooth hb).1, ?_⟩
    intro m hm hmb
    simp only [if_pos h240, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbst
    rcases hbst with ⟨hp, ho⟩
    have hbu := loss_upper (Nat.ne_of_gt hm)
    rw [loss_exact hb]
    rcases ho with h | h
    · have ht' := hbound m hm hmb
      rw [t_sound ha] at ht'
      have hpos := loss_pos m
      omega
    · have ht' := scan_full hm (show m ≤ b-1 by omega) h
      change tau m - loss m ≤ t b - loss b - 1 at ht'
      omega

lemma chain_of_check (l : List ℕ) (hsub : ∀ a ∈ l, a ∈ hc)
    (h : (l.zip l.tail).all (fun p => checkStep p.1 p.2) = true) : l.IsChain Step := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      change (checkStep a b && (((b::l).zip l).all fun p => checkStep p.1 p.2)) = true at h
      simp only [Bool.and_eq_true] at h
      exact List.isChain_cons_cons.mpr ⟨step_sound (hsub a (by simp)) (hsub b (by simp)) h.1,
        ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h.2⟩

lemma chain_hc : hc.IsChain Step := chain_of_check hc (fun _ h => h) certificate

lemma chain_records (a : ℕ) (l : List ℕ) (h : (a::l).IsChain Step) (ha : Record tau a) :
    (∀ n ∈ a::l, Record tau n) ∧
    (∀ n, a ≤ n → n ≤ (a::l).getLast (by simp) → Record tau n →
      n ∈ a::l ∧ (a < n → 240 ≤ n → Record brazilCount n)) := by
  induction l generalizing a with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro n hn
      simpa using (show n = a from by simpa using hn) ▸ ha
    · intro n h1 h2 _
      simp at h2
      have e : n = a := by omega
      subst n
      simp
  | cons b l ih =>
    obtain ⟨⟨hab, hbr, hdom, hbra⟩, hc'⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hmem, hin⟩ := ih b hc' hbr
    refine ⟨?_, ?_⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ha
      · exact hmem n hn
    · intro n h1 h2 hr
      by_cases hn : n = a
      · subst n; simp
      have han : a < n := by omega
      have hbn : b ≤ n := by
        by_contra! hnb
        exact (not_lt_of_ge (hdom n hr.1 hnb)) (hr.2 a ha.1 han)
      have h2' : n ≤ (b::l).getLast (by simp) := by simpa using h2
      obtain ⟨hm, hrec⟩ := hin n hbn h2' hr
      refine ⟨List.mem_cons_of_mem _ hm, fun _ h240 => ?_⟩
      by_cases hbn' : b < n
      · exact hrec hbn' h240
      · have hv : n = b := by omega
        subst n
        exact hbra h240

lemma hc_data : (∀ n ∈ hc, Record tau n) ∧
    (∀ n, 1 ≤ n → n ≤ cap → Record tau n →
      n ∈ hc ∧ (1 < n → 240 ≤ n → Record brazilCount n)) := by
  have hh : Record tau 1 := by
    refine ⟨by decide, ?_⟩
    intro m hm hn
    omega
  exact chain_records 1 hc.tail chain_hc hh

lemma rank_eq {n : ℕ} (hn : n ≤ cap) : rank tau n = (hc.toFinset.filter fun m => m ≤ n).card := by
  classical
  unfold rank
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1,h2⟩,hr⟩
    exact ⟨(hc_data.2 m h1 (h2.trans hn) hr).1,h2⟩
  · rintro ⟨h1,h2⟩
    have hh := hc_data.1 m h1
    exact ⟨⟨hh.1,h2⟩,hh⟩

end A340797Proof

open A340797Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340797.main := by
  refine ⟨hc_data.1 240 (by decide), ?_, hc_data.1 2095133040 (by decide), ?_, ?_⟩
  · rw [rank_eq (by decide)]
    decide
  · rw [rank_eq (by decide)]
    decide
  · intro n h1 h2 hr
    exact (hc_data.2 n (by omega) h2 hr).2 (by omega) h1
