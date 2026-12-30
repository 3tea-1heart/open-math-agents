import OMAReductions.R_oeis_a002620_R1_H1_R1_H3_R1

-- Step oeis-a002620.R1.H1.R1.H3.R1.H1
-- Credit: @PythonProgrammer77
-- Source: OEIS A002620, the quarter-square form of Oppermann's conjecture.

namespace OMA.P_oeis_a002620_R1_H1_R1_H3_R1_H1

/-!
In every assigned interval we require two primes separated by two
with a prime parameter t in the formula for the first one. We prove
the best possible common bound t ≤ 11443. The last table is a lower
bound certificate at m = 1000082. Its twenty-bit entries are proper
divisors of one of the three numbers for each smaller t.
-/

/- The mask, modular powering and factor stripping lemmas are adapted from
@mushfique-dgist, reductions/oeis-a002620.R1.H1.R1.lean, commit
4f5c101046a06827723df75e0d1c77857d04c799. The recursive tree permits
large prime factors, with no smoothness hypothesis on the witnesses. -/
private def smallPrimeMask : ℕ := 0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private lemma smallPrimeMask_ok :
    (List.range 1024).all (fun q => !smallPrimeMask.testBit q || decide q.Prime) = true := by
  decide +kernel

private lemma prime_of_smallMask {q : ℕ} (hq : q < 1024)
    (hb : smallPrimeMask.testBit q = true) : q.Prime := by
  have h := List.all_eq_true.mp smallPrimeMask_ok q (List.mem_range.mpr hq)
  rcases Bool.or_eq_true_iff.mp h with hnot | hdec
  · simp [hb] at hnot
  · exact of_decide_eq_true hdec

private def modPowFuel (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := modPowFuel a m fuel (e / 2)
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 * a) % m

private lemma modPowFuel_eq (a m fuel : ℕ) :
    ∀ e : ℕ, e < 2 ^ fuel → modPowFuel a m fuel e = a ^ e % m := by
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowFuel]
  | succ fuel ih =>
    intro e he
    unfold modPowFuel
    split_ifs with he0 hpar
    · subst he0; simp
    · have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      dsimp only
      rw [ih (e / 2) hdiv, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      dsimp only
      rw [ih (e / 2) hdiv, ← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m,
        Nat.mul_mod ((a ^ (e / 2) * a ^ (e / 2)) % m) a m, Nat.mod_mod, ← Nat.mul_mod,
        ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def stripFactor (n q : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if q ∣ n then stripFactor (n / q) q fuel else n

private lemma prime_dvd_stripFactor {r n q fuel : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hdvd : r ∣ n) : r = q ∨ r ∣ stripFactor n q fuel := by
  induction fuel generalizing n with
  | zero => exact Or.inr hdvd
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with hqn
    · by_cases hrq : r = q
      · exact Or.inl hrq
      · obtain ⟨c, hc⟩ := hqn
        have hrc : r ∣ c := by
          rw [hc] at hdvd
          rcases hr.dvd_mul.mp hdvd with hrq' | hrc
          · exact False.elim (hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq'))
          · exact hrc
        have hdiv : n / q = c := by rw [hc, Nat.mul_div_cancel_left _ hq.pos]
        rw [hdiv]
        exact ih hrc
    · exact Or.inr hdvd

private def stripList (n : ℕ) : List ℕ → ℕ
  | [] => n
  | q :: qs => stripList (stripFactor n q 40) qs


private lemma zmod_pow_eq_one_iff (a e p : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hp]


private lemma covers {r n : ℕ} (qs : List ℕ)
    (hqs : ∀ q ∈ qs, Nat.Prime q)
    (hdone : stripList n qs = 1) (hr : r.Prime) (hdvd : r ∣ n) : r ∈ qs := by
  induction qs generalizing n with
  | nil =>
    simp [stripList] at hdone
    subst hdone
    exact absurd hdvd hr.not_dvd_one
  | cons q qs ih =>
    have hq := hqs q (by simp)
    rcases prime_dvd_stripFactor hr hq hdvd with rfl | hdvd'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hqs s (by simp [hs])) hdone hdvd')

private inductive Cert where
  | small (p : ℕ)
  | step (p a : ℕ) (children : List Cert)

private def value : Cert → ℕ
  | .small p => p
  | .step p _ _ => p

private def valid : ℕ → Cert → Bool
  | 0, _ => false
  | _+1, .small p => decide (p < 1024) && smallPrimeMask.testBit p
  | k+1, .step p a cs =>
      decide (1 < p) && decide (p-1 < 2^40) &&
      decide (modPowFuel a p 40 (p-1) = 1) &&
      decide (stripList (p-1) (cs.map value) = 1) &&
      cs.all (fun c => valid k c && decide (modPowFuel a p 40 ((p-1)/value c) ≠ 1))

private theorem prime_of_valid (k : ℕ) (c : Cert) (h : valid k c = true) :
    (value c).Prime := by
  induction k generalizing c with
  | zero => simp [valid] at h
  | succ k ih =>
    cases c with
    | small p =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      exact prime_of_smallMask h.1 h.2
    | step p a cs =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hp,hs⟩,ha⟩,hd⟩,hc⟩ := h
      have hf : ∀ q ∈ cs.map value, Nat.Prime q := by
        intro q hq
        obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hq
        exact ih c (hc c hm).1
      rw [modPowFuel_eq _ _ _ _ hs] at ha
      change p.Prime
      apply lucas_primality p (a : ZMod p) ((zmod_pow_eq_one_iff a _ p hp).mpr ha)
      intro q hq hqp hbad
      obtain ⟨c,hm,rfl⟩ := List.mem_map.mp (covers _ hf hd hq hqp)
      have e := (zmod_pow_eq_one_iff a _ p hp).mp hbad
      apply (hc c hm).2
      rwa [modPowFuel_eq _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hs)]

def win (m t : ℕ) := m*m+t

def Hit (m t : ℕ) : Prop := t.Prime ∧ (win m t).Prime ∧ (win m t + 2).Prime


/-- Prime offsets bounded in advance can fail throughout arbitrarily
long blocks. The same arithmetic progression supplies infinitely many
blocks of the specified length. -/
theorem empty_blocks (B L : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k → ∀ i ≤ L, ∀ t ≤ B,
      ¬ Hit (2+k*D+i) t := by
  let R := (2+L)*(2+L)+2*B
  let D := R.factorial
  have hp : 0 < D := Nat.factorial_pos _
  refine ⟨D,hp,?_⟩
  intro k hk i hi t ht h
  let n := (2+i)*(2+i)+t
  have hn : 1 < n := by
    have h4 := Nat.mul_le_mul (by omega : 2 ≤ 2+i) (by omega : 2 ≤ 2+i)
    unfold n
    omega
  have hb : n ≤ R :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hd : n ∣ D := Nat.dvd_factorial (by omega) hb
  have eq : win (2+k*D+i) t = n + D*(k*(2*(2+i)+k*D)) := by
    unfold win n
    ring
  have hl : n < win (2+k*D+i) t := by
    rw [eq]
    have := Nat.mul_pos hp (Nat.mul_pos hk (by omega : 0 < 2*(2+i)+k*D))
    omega
  have dv : n ∣ win (2+k*D+i) t := by
    rw [eq]
    exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hd _)
  rcases (Nat.dvd_prime h.2.1).mp dv with h1|h1 <;> omega


private def ticket (m : ℕ) (c : Cert × Cert × Cert) : Bool :=
  let t := value c.1
  valid 10 c.1 && valid 10 c.2.1 && valid 10 c.2.2 &&
    decide (t ≤ 11443) && decide (value c.2.1 = win m t) &&
    decide (value c.2.2 = win m t + 2)

private theorem ticket_ok {m : ℕ} {c : Cert × Cert × Cert} (h : ticket m c = true) :
    ∃ t ≤ 11443, Hit m t := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ht,ha⟩,hb⟩,hle⟩,h1⟩,h2⟩ := h
  refine ⟨value c.1,hle,prime_of_valid _ _ ht,?_,?_⟩
  · rw [← h1]; exact prime_of_valid _ _ ha
  · rw [← h2]; exact prime_of_valid _ _ hb

private def rows (m : ℕ) : List (Cert × Cert × Cert) → Bool
  | [] => true
  | c::l => ticket m c && rows (m+2) l

private theorem rows_ok {m : ℕ} {l : List (Cert × Cert × Cert)}
    (h : rows m l = true) {i : ℕ} (hi : i < l.length) : ∃ t ≤ 11443, Hit (m+2*i) t := by
  induction l generalizing m i with
  | nil => simp at hi
  | cons c l ih =>
    rw [rows,Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    cases i with
    | zero => exact ticket_ok h.1
    | succ i =>
      rw [show m+2*(i+1) = m+2+2*i by omega]
      exact ih h.2 (by omega)

private def upper (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ t ≤ 11443, Hit (1000002 + 2*i) t

private theorem joined {a b c : ℕ} (h : upper a b) (g : upper b c) : upper a c := by
  intro i ha hc
  rcases lt_or_ge i b with e|e
  · exact h i ha e
  · exact g i e hc

private theorem use_rows (a b : ℕ) (cs : List (Cert × Cert × Cert))
    (hl : cs.length = b-a) (hc : rows (1000002+2*a) cs = true) : upper a b := by
  intro i ha hb
  rw [show 1000002+2*i = 1000002+2*a+2*(i-a) by omega]
  exact rows_ok hc (by omega)

/-- One proper divisor of any of the three candidates refutes a smaller offset. -/
private def fails (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n%d = 0)

private theorem not_prime {n d : ℕ} (h : fails n d = true) : ¬n.Prime := by
  rw [fails, decide_eq_true_eq] at h
  intro hp
  have e := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h.2.2)
  omega

private def rejected (t d : ℕ) :=
  fails t d || fails (win 1000082 t) d || fails (win 1000082 t+2) d

private def rejectBlock : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, t, w => rejected t (w%1048576) && rejectBlock k (t+1) (w/1048576)

private def lower (a b : ℕ) : Prop := ∀ t, a ≤ t → t < b → ¬Hit 1000082 t

private theorem blocked (a b w : ℕ) (h : rejectBlock (b-a) a w = true) : lower a b := by
  intro t ha hb ht
  generalize hd : b-a = k at h
  have e : t < a+k := by omega
  clear hd hb
  induction k generalizing a w with
  | zero => omega
  | succ k ih =>
    rw [rejectBlock,Bool.and_eq_true] at h
    by_cases eq : t = a
    · subst a
      have hr := h.1
      simp only [rejected,Bool.or_eq_true] at hr
      rcases hr with (h|h)|h
      · exact not_prime h ht.1
      · exact not_prime h ht.2.1
      · exact not_prime h ht.2.2
    · exact ih (a+1) (w/1048576) (by omega) h.2 (by omega)

private theorem paired {a b c : ℕ} (h : lower a b) (g : lower b c) : lower a c := by
  intro i ha hc
  rcases lt_or_ge i b with e|e
  · exact h i ha e
  · exact g i e hc

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section0 : upper 0 10 :=
  use_rows 0 10
  [(.small 107, .step 1000004000111 14 [.small 2,.small 5,.small 157,.step 636945223 3 [.small 2,.small 3,.small 17,.small 47,.step 132863 5 [.small 2,.step 66431 7 [.small 2,.small 5,.small 7,.small 13,.small 73]]]], .step 1000004000113 10 [.small 2,.small 3,.small 13,.small 31,.step 17231941 2 [.small 2,.small 3,.small 5,.small 11,.small 967]]),
   (.step 1153 5 [.small 2,.small 3], .step 1000008001169 3 [.small 2,.small 11,.small 353,.step 16095931 2 [.small 2,.small 3,.small 5,.step 536531 2 [.small 2,.small 5,.step 53653 2 [.small 2,.small 3,.small 17,.small 263]]]], .step 1000008001171 3 [.small 2,.small 3,.small 5,.step 11111200013 2 [.small 2,.small 11,.small 29,.step 8707837 2 [.small 2,.small 3,.step 725653 2 [.small 2,.small 3,.step 6719 11 [.small 2,.step 3359 11 [.small 2,.small 23,.small 73]]]]]]),
   (.step 8431 3 [.small 2,.small 3,.small 5,.small 281], .step 1000012008467 2 [.small 2,.small 31,.small 79,.step 204167417 3 [.small 2,.small 17,.small 251,.step 5981 3 [.small 2,.small 5,.small 13,.small 23]]], .step 1000012008469 2 [.small 2,.small 3,.small 11,.small 19,.small 47,.step 8483593 7 [.small 2,.small 3,.small 13,.step 27191 26 [.small 2,.small 5,.step 2719 3 [.small 2,.small 3,.small 151]]]]),
   (.step 1553 3 [.small 2,.small 97], .step 1000016001617 3 [.small 2,.small 23,.small 131,.step 1871 14 [.small 2,.small 5,.small 11,.small 17],.step 11087 5 [.small 2,.small 23,.small 241]], .step 1000016001619 10 [.small 2,.small 3,.small 397,.step 419821999 3 [.small 2,.small 3,.step 1423 3 [.small 2,.small 3,.small 79],.step 49171 2 [.small 2,.small 3,.small 5,.small 11,.small 149]]]),
   (.small 151, .step 1000020000251 2 [.small 2,.small 5,.small 631,.step 1499 2 [.small 2,.small 7,.small 107],.step 4229 2 [.small 2,.small 7,.small 151]], .step 1000020000253 2 [.small 2,.small 3,.small 7,.small 13,.step 3371 2 [.small 2,.small 5,.small 337],.step 20897 3 [.small 2,.small 653]]),
   (.step 4027 3 [.small 2,.small 3,.small 11,.small 61], .step 1000024004171 2 [.small 2,.small 5,.small 41,.small 43,.small 163,.step 347993 3 [.small 2,.step 43499 2 [.small 2,.small 7,.small 13,.small 239]]], .step 1000024004173 2 [.small 2,.small 3,.small 659,.step 126457259 2 [.small 2,.small 53,.small 449,.step 2657 3 [.small 2,.small 83]]]),
   (.step 2693 2 [.small 2,.small 673], .step 1000028002889 3 [.small 2,.small 211,.step 592433651 2 [.small 2,.small 5,.step 11848673 5 [.small 2,.small 11,.small 41,.small 821]]], .step 1000028002891 2 [.small 2,.small 3,.small 5,.small 7,.step 4762038109 7 [.small 2,.small 3,.step 396836509 2 [.small 2,.small 3,.small 17,.small 19,.small 43,.step 2381 3 [.small 2,.small 5,.small 7,.small 17]]]]),
   (.step 5581 6 [.small 2,.small 3,.small 5,.small 31], .step 1000032005837 2 [.small 2,.small 17,.small 53,.small 541,.step 512899 7 [.small 2,.small 3,.small 73,.step 1171 2 [.small 2,.small 3,.small 5,.small 13]]], .step 1000032005839 11 [.small 2,.small 3,.step 307627 2 [.small 2,.small 3,.small 11,.small 59,.small 79],.step 541799 11 [.small 2,.step 270899 2 [.small 2,.step 135449 3 [.small 2,.step 16931 2 [.small 2,.small 5,.step 1693 2 [.small 2,.small 3,.small 47]]]]]]),
   (.small 163, .step 1000036000487 5 [.small 2,.step 500018000243 2 [.small 2,.small 23,.small 89,.step 2129 3 [.small 2,.small 7,.small 19],.step 57367 3 [.small 2,.small 3,.step 3187 2 [.small 2,.small 3,.small 59]]]], .step 1000036000489 19 [.small 2,.small 3,.small 7,.step 1523 2 [.small 2,.small 761],.step 3908467 5 [.small 2,.small 3,.step 72379 2 [.small 2,.small 3,.step 4021 2 [.small 2,.small 3,.small 5,.small 67]]]]),
   (.small 881, .step 1000040001281 3 [.small 2,.small 5,.small 31,.small 181,.step 139241 3 [.small 2,.small 5,.small 59]], .step 1000040001283 2 [.small 2,.small 3,.small 7,.small 19,.step 2003 5 [.small 2,.small 7,.small 11,.small 13],.step 9931 10 [.small 2,.small 3,.small 5,.small 331]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section1 : upper 10 20 :=
  use_rows 10 20
  [(.step 4423 3 [.small 2,.small 3,.small 11,.small 67], .step 1000044004907 2 [.small 2,.step 500022002453 2 [.small 2,.small 7,.step 4691 2 [.small 2,.small 5,.small 7,.small 67],.step 3806849 3 [.small 2,.step 29741 2 [.small 2,.small 5,.step 1487 5 [.small 2,.small 743]]]]], .step 1000044004909 2 [.small 2,.small 3,.small 13,.small 67,.step 2819 2 [.small 2,.step 1409 3 [.small 2,.small 11]],.step 33941 2 [.small 2,.small 5,.step 1697 3 [.small 2,.small 53]]]),
   (.small 421, .step 1000048000997 2 [.small 2,.small 11,.step 22728363659 2 [.small 2,.small 7,.small 11,.small 13,.small 71,.step 159899 2 [.small 2,.small 31,.step 2579 2 [.small 2,.step 1289 6 [.small 2,.small 7,.small 23]]]]], .step 1000048000999 3 [.small 2,.small 3,.small 659,.step 252920587 2 [.small 2,.small 3,.step 42153431 11 [.small 2,.small 5,.small 11,.small 163,.step 2351 13 [.small 2,.small 5,.small 47]]]]),
   (.step 4091 2 [.small 2,.small 5,.small 409], .step 1000052004767 5 [.small 2,.small 499,.step 1002056117 2 [.small 2,.small 281,.step 891509 2 [.small 2,.step 222877 2 [.small 2,.small 3,.small 41,.small 151]]]], .step 1000052004769 7 [.small 2,.small 3,.step 67043 2 [.small 2,.step 33521 6 [.small 2,.small 5,.small 419]],.step 155381 2 [.small 2,.small 5,.small 17,.small 457]]),
   (.small 997, .step 1000056001781 2 [.small 2,.small 5,.small 11,.step 4545709099 19 [.small 2,.small 3,.small 7,.small 23,.step 2063 5 [.small 2,.step 1031 14 [.small 2,.small 5,.small 103]],.step 2281 7 [.small 2,.small 3,.small 5,.small 19]]], .step 1000056001783 5 [.small 2,.small 3,.step 166676000297 3 [.small 2,.small 13,.small 269,.step 5957821 2 [.small 2,.small 3,.small 5,.small 11,.small 17,.small 59]]]),
   (.small 127, .step 1000060001027 2 [.small 2,.step 135859 2 [.small 2,.small 3,.step 22643 2 [.small 2,.step 11321 3 [.small 2,.small 5,.small 283]]],.step 3680507 2 [.small 2,.small 23,.small 29,.small 31,.small 89]], .step 1000060001029 2 [.small 2,.small 3,.small 11,.small 17,.small 281,.step 528659 2 [.small 2,.small 13,.step 20333 3 [.small 2,.small 13,.small 17,.small 23]]]),
   (.small 137, .step 1000064001161 6 [.small 2,.small 5,.small 7,.step 3571657147 2 [.small 2,.small 3,.step 2381 3 [.small 2,.small 5,.small 7,.small 17],.step 27779 2 [.small 2,.small 17,.small 19,.small 43]]], .step 1000064001163 2 [.small 2,.small 3,.small 17,.step 9804549031 3 [.small 2,.small 3,.small 5,.step 7853 2 [.small 2,.small 13,.small 151],.step 41617 5 [.small 2,.small 3,.small 17]]]),
   (.small 43, .step 1000068001199 7 [.small 2,.small 7,.step 3529 17 [.small 2,.small 3,.small 7],.step 20241833 3 [.small 2,.small 13,.small 17,.small 107]], .step 1000068001201 14 [.small 2,.small 3,.small 5,.step 92598889 7 [.small 2,.small 3,.step 3858287 5 [.small 2,.small 17,.small 37,.step 3067 2 [.small 2,.small 3,.small 7,.small 73]]]]),
   (.small 313, .step 1000072001609 3 [.small 2,.small 313,.step 2659 2 [.small 2,.small 3,.small 443],.step 150203 2 [.small 2,.small 13,.small 53,.small 109]], .step 1000072001611 2 [.small 2,.small 3,.small 5,.small 11,.small 367,.step 2752517 2 [.small 2,.small 13,.small 43,.step 1231 3 [.small 2,.small 3,.small 5,.small 41]]]),
   (.small 233, .step 1000076001677 2 [.small 2,.small 353,.small 499,.step 1419377 3 [.small 2,.small 7,.small 19,.small 23,.small 29]], .step 1000076001679 3 [.small 2,.small 3,.small 13,.small 733,.step 1943533 5 [.small 2,.small 3,.step 53987 2 [.small 2,.step 26993 3 [.small 2,.small 7,.small 241]]]]),
   (.step 4231 3 [.small 2,.small 3,.small 5,.small 47], .step 1000080005831 7 [.small 2,.small 5,.step 100008000583 6 [.small 2,.small 3,.small 7,.small 19,.small 79,.step 1586371 2 [.small 2,.small 3,.small 5,.step 52879 3 [.small 2,.small 3,.small 7,.step 1259 2 [.small 2,.small 17,.small 37]]]]], .step 1000080005833 5 [.small 2,.small 3,.small 23,.small 601,.step 14563 3 [.small 2,.small 3,.small 809]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section2 : upper 20 30 :=
  use_rows 20 30
  [(.step 1657 11 [.small 2,.small 3,.small 23], .step 1000084003421 7 [.small 2,.small 5,.small 19,.small 251,.step 10485259 3 [.small 2,.small 3,.small 7,.small 41,.step 6089 3 [.small 2,.small 761]]], .step 1000084003423 6 [.small 2,.small 3,.small 7,.step 85243 3 [.small 2,.small 3,.step 14207 5 [.small 2,.step 7103 5 [.small 2,.small 53,.small 67]]],.step 279337 5 [.small 2,.small 3,.small 103,.small 113]]),
   (.step 4481 3 [.small 2,.small 5,.small 7], .step 1000088006417 3 [.small 2,.small 19,.small 139,.step 23667361 17 [.small 2,.small 3,.small 5,.step 49307 2 [.small 2,.small 89,.small 277]]], .step 1000088006419 2 [.small 2,.small 3,.small 641,.step 28892587 2 [.small 2,.small 3,.small 389,.step 12379 2 [.small 2,.small 3,.step 2063 5 [.small 2,.step 1031 14 [.small 2,.small 5,.small 103]]]]]),
   (.small 193, .step 1000092002309 2 [.small 2,.small 7,.small 313,.step 114113647 3 [.small 2,.small 3,.step 6339647 5 [.small 2,.small 613,.step 5171 2 [.small 2,.small 5,.small 11,.small 47]]]], .step 1000092002311 6 [.small 2,.small 3,.small 5,.small 23,.small 89,.small 571,.step 3169 7 [.small 2,.small 3,.small 11]]),
   (.step 6037 5 [.small 2,.small 3,.small 503], .step 1000096008341 10 [.small 2,.small 5,.small 11,.small 13,.step 26898763 2 [.small 2,.small 3,.small 11,.small 31,.step 13147 2 [.small 2,.small 3,.small 7,.small 313]]], .step 1000096008343 3 [.small 2,.small 3,.small 19,.step 9127 3 [.small 2,.small 3,.small 13],.step 961189 2 [.small 2,.small 3,.small 173,.small 463]]),
   (.small 11, .step 1000100002511 7 [.small 2,.small 5,.small 7,.small 173,.step 4001 3 [.small 2,.small 5],.step 20641 7 [.small 2,.small 3,.small 5,.small 43]], .step 1000100002513 7 [.small 2,.small 3,.small 13,.step 1602724363 5 [.small 2,.small 3,.step 267120727 3 [.small 2,.small 3,.small 83,.small 251,.step 2137 10 [.small 2,.small 3,.small 89]]]]),
   (.small 433, .step 1000104003137 5 [.small 2,.small 7,.small 31,.step 72012097 5 [.small 2,.small 3,.small 13,.small 59,.small 163]], .step 1000104003139 3 [.small 2,.small 3,.step 166684000523 2 [.small 2,.small 13,.step 5407 3 [.small 2,.small 3,.small 17,.small 53],.step 1185671 7 [.small 2,.small 5,.small 139,.small 853]]]),
   (.step 1723 3 [.small 2,.small 3,.small 7,.small 41], .step 1000108004639 7 [.small 2,.small 19,.step 26318631701 3 [.small 2,.small 5,.small 97,.small 379,.step 7159 3 [.small 2,.small 3,.step 1193 3 [.small 2,.small 149]]]], .step 1000108004641 13 [.small 2,.small 3,.small 5,.step 2083558343 5 [.small 2,.step 1041779171 2 [.small 2,.small 5,.step 8629 6 [.small 2,.small 3,.small 719],.step 12073 7 [.small 2,.small 3,.small 503]]]]),
   (.small 191, .step 1000112003327 5 [.small 2,.small 43,.small 113,.step 102913357 2 [.small 2,.small 3,.small 7,.small 13,.small 73,.step 1291 2 [.small 2,.small 3,.small 5,.small 43]]], .step 1000112003329 7 [.small 2,.small 3,.small 37,.small 97,.small 127,.step 2857 11 [.small 2,.small 3,.small 7,.small 17]]),
   (.small 223, .step 1000116003587 2 [.small 2,.small 7,.step 71436857399 13 [.small 2,.step 4861 11 [.small 2,.small 3,.small 5],.step 7347959 11 [.small 2,.step 3673979 2 [.small 2,.small 7,.small 11,.step 23857 5 [.small 2,.small 3,.small 7,.small 71]]]]], .step 1000116003589 2 [.small 2,.small 3,.small 13,.step 6411000023 5 [.small 2,.small 7,.step 457928573 2 [.small 2,.step 5953 7 [.small 2,.small 3,.small 31],.step 19231 6 [.small 2,.small 3,.small 5,.small 641]]]]),
   (.step 1129 11 [.small 2,.small 3,.small 47], .step 1000120004729 3 [.small 2,.small 13,.small 181,.step 4201 11 [.small 2,.small 3,.small 5,.small 7],.step 12647 5 [.small 2,.step 6323 2 [.small 2,.small 29,.small 109]]], .step 1000120004731 3 [.small 2,.small 3,.small 5,.small 7,.small 11,.small 769,.step 187669 2 [.small 2,.small 3,.small 13,.small 401]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section3 : upper 30 40 :=
  use_rows 30 40
  [(.step 2957 2 [.small 2,.small 739], .step 1000124006801 7 [.small 2,.small 5,.step 2500310017 11 [.small 2,.small 3,.small 19,.small 109,.small 131]], .step 1000124006803 2 [.small 2,.small 3,.step 81353 3 [.small 2,.step 10169 3 [.small 2,.small 31,.small 41]],.step 2048939 2 [.small 2,.small 83,.step 12343 7 [.small 2,.small 3,.small 11,.small 17]]]),
   (.step 4261 2 [.small 2,.small 3,.small 5,.small 71], .step 1000128008357 2 [.small 2,.small 43,.step 5814697723 2 [.small 2,.small 3,.small 29,.step 1031 14 [.small 2,.small 5,.small 103],.step 32413 5 [.small 2,.small 3,.small 37,.small 73]]], .step 1000128008359 3 [.small 2,.small 3,.small 29,.small 31,.small 193,.small 431,.small 743]),
   (.step 1201 11 [.small 2,.small 3,.small 5], .step 1000132005557 2 [.small 2,.step 54979 3 [.small 2,.small 3,.small 7,.small 11,.small 17],.step 4547791 3 [.small 2,.small 3,.small 5,.small 13,.small 23]], .step 1000132005559 3 [.small 2,.small 3,.small 7,.small 673,.step 35382863 5 [.small 2,.step 17691431 7 [.small 2,.small 5,.step 1129 11 [.small 2,.small 3,.small 47],.step 1567 3 [.small 2,.small 3,.small 29]]]]),
   (.small 953, .step 1000136005577 3 [.small 2,.small 887,.step 140943631 11 [.small 2,.small 3,.small 5,.step 4698121 19 [.small 2,.small 3,.small 5,.small 7,.small 17,.small 47]]], .step 1000136005579 2 [.small 2,.small 3,.step 1741 2 [.small 2,.small 3,.small 5,.small 29],.step 31914481 17 [.small 2,.small 3,.small 5,.small 13,.small 53,.small 193]]),
   (.step 1129 11 [.small 2,.small 3,.small 47], .step 1000140006029 2 [.small 2,.small 421,.step 593907367 3 [.small 2,.small 3,.small 13,.step 7614197 2 [.small 2,.small 23,.step 82763 2 [.small 2,.step 41381 3 [.small 2,.small 5,.step 2069 2 [.small 2,.small 11,.small 47]]]]]], .step 1000140006031 11 [.small 2,.small 3,.small 5,.small 11,.step 32971 11 [.small 2,.small 3,.small 5,.small 7,.small 157],.step 91921 13 [.small 2,.small 3,.small 5,.small 383]]),
   (.small 967, .step 1000144006151 11 [.small 2,.small 5,.small 29,.small 97,.step 7110871 15 [.small 2,.small 3,.small 5,.small 13,.step 18233 3 [.small 2,.small 43,.small 53]]], .step 1000144006153 5 [.small 2,.small 3,.small 73,.step 570858451 2 [.small 2,.small 3,.small 5,.small 137,.step 27779 2 [.small 2,.small 17,.small 19,.small 43]]]),
   (.small 23, .step 1000148005499 2 [.small 2,.step 528247 3 [.small 2,.small 3,.step 29347 3 [.small 2,.small 3,.small 67,.small 73]],.step 946667 2 [.small 2,.small 7,.step 67619 2 [.small 2,.step 33809 3 [.small 2,.step 2113 5 [.small 2,.small 3,.small 11]]]]], .step 1000148005501 2 [.small 2,.small 3,.small 5,.small 7,.small 101,.step 943091 2 [.small 2,.small 5,.step 94309 6 [.small 2,.small 3,.small 29,.small 271]]]),
   (.small 241, .step 1000152006017 3 [.small 2,.small 19,.small 31,.step 13266023 5 [.small 2,.small 7,.small 11,.step 86143 3 [.small 2,.small 3,.small 7,.small 293]]], .step 1000152006019 10 [.small 2,.small 3,.small 11,.step 1377619843 22 [.small 2,.small 3,.small 131,.small 347,.step 5051 2 [.small 2,.small 5,.small 101]]]),
   (.step 1423 3 [.small 2,.small 3,.small 79], .step 1000156007507 2 [.small 2,.small 307,.step 8269 2 [.small 2,.small 3,.small 13,.small 53],.step 196991 7 [.small 2,.small 5,.step 19699 7 [.small 2,.small 3,.small 7,.small 67]]], .step 1000156007509 2 [.small 2,.small 3,.small 7,.small 17,.step 100055623 3 [.small 2,.small 3,.small 37,.small 59,.step 7639 7 [.small 2,.small 3,.small 19,.small 67]]]),
   (.small 359, .step 1000160006759 7 [.small 2,.small 11,.small 17,.small 37,.step 2819 2 [.small 2,.step 1409 3 [.small 2,.small 11]],.step 25639 3 [.small 2,.small 3,.step 4273 5 [.small 2,.small 3,.small 89]]], .step 1000160006761 7 [.small 2,.small 3,.small 5,.small 373,.step 7448317 2 [.small 2,.small 3,.step 620693 2 [.small 2,.small 19,.step 8167 3 [.small 2,.small 3,.step 1361 3 [.small 2,.small 5,.small 17]]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section4 : upper 40 50 :=
  use_rows 40 50
  [(.step 11443 2 [.small 2,.small 3,.step 1907 2 [.small 2,.small 953]], .step 1000164018167 5 [.small 2,.step 2371 2 [.small 2,.small 3,.small 5,.small 79],.step 210916073 3 [.small 2,.small 23,.small 29,.small 47]], .step 1000164018169 11 [.small 2,.small 3,.small 7,.step 1249 7 [.small 2,.small 3,.small 13],.step 176537 3 [.small 2,.step 22067 2 [.small 2,.small 11,.small 17,.small 59]]]),
   (.small 31, .step 1000168007087 5 [.small 2,.small 151,.step 8783 5 [.small 2,.step 4391 14 [.small 2,.small 5,.small 439]],.step 377071 3 [.small 2,.small 3,.small 5,.step 12569 3 [.small 2,.step 1571 2 [.small 2,.small 5,.small 157]]]], .step 1000168007089 7 [.small 2,.small 3,.step 37907 2 [.small 2,.small 11,.step 1723 3 [.small 2,.small 3,.small 7,.small 41]],.step 549683 2 [.small 2,.small 7,.small 71,.small 79]]),
   (.small 293, .step 1000172007689 3 [.small 2,.small 7,.step 10973 2 [.small 2,.small 13,.small 211],.step 1627651 2 [.small 2,.small 3,.small 5,.step 3617 3 [.small 2,.small 113]]], .step 1000172007691 2 [.small 2,.small 3,.small 5,.small 149,.step 223752127 3 [.small 2,.small 3,.small 13,.step 2868617 5 [.small 2,.small 31,.small 43,.small 269]]]),
   (.step 2707 2 [.small 2,.small 3,.small 11,.small 41], .step 1000176010451 2 [.small 2,.small 5,.small 107,.step 186948787 5 [.small 2,.small 3,.small 31,.step 1005101 3 [.small 2,.small 5,.small 19,.small 23]]], .step 1000176010453 2 [.small 2,.small 3,.small 67,.step 1481 3 [.small 2,.small 5,.small 37],.step 279991 15 [.small 2,.small 3,.small 5,.small 17,.small 61]]),
   (.small 337, .step 1000180008437 2 [.small 2,.small 7,.small 173,.step 206478119 7 [.small 2,.small 7,.small 11,.step 1340767 3 [.small 2,.small 3,.small 7,.step 3547 2 [.small 2,.small 3,.small 197]]]], .step 1000180008439 6 [.small 2,.small 3,.small 13,.small 73,.step 13511929 11 [.small 2,.small 3,.step 562997 2 [.small 2,.small 7,.step 20107 2 [.small 2,.small 3,.step 1117 2 [.small 2,.small 3,.small 31]]]]]),
   (.small 977, .step 1000184009441 6 [.small 2,.small 5,.small 7,.small 11,.small 23,.step 504247 3 [.small 2,.small 3,.small 31,.step 2711 7 [.small 2,.small 5,.small 271]]], .step 1000184009443 5 [.small 2,.small 3,.small 89,.small 271,.small 751,.step 9203 2 [.small 2,.small 43,.small 107]]),
   (.step 2011 3 [.small 2,.small 3,.small 5,.small 67], .step 1000188010847 5 [.small 2,.small 83,.step 8923 2 [.small 2,.small 3,.step 1487 5 [.small 2,.small 743]],.step 675247 3 [.small 2,.small 3,.small 11,.small 13,.small 787]], .step 1000188010849 14 [.small 2,.small 3,.small 13,.small 61,.step 215381 3 [.small 2,.small 5,.small 11,.small 89]]),
   (.step 2593 7 [.small 2,.small 3], .step 1000192011809 3 [.small 2,.small 11,.small 17,.small 19,.step 1889 3 [.small 2,.small 59],.step 4657 15 [.small 2,.small 3,.small 97]], .step 1000192011811 2 [.small 2,.small 3,.small 5,.small 349,.step 95529323 2 [.small 2,.small 7,.small 281,.step 3469 2 [.small 2,.small 3,.small 17]]]),
   (.small 257, .step 1000196009861 2 [.small 2,.small 5,.small 953,.step 52476181 2 [.small 2,.small 3,.small 5,.small 31,.small 89,.small 317]], .step 1000196009863 5 [.small 2,.small 3,.small 7,.step 1451 2 [.small 2,.small 5,.small 29],.step 11311 3 [.small 2,.small 3,.small 5,.small 13,.small 29]]),
   (.small 1009, .step 1000200011009 3 [.small 2,.small 11,.small 29,.step 12247747 3 [.small 2,.small 3,.small 7,.step 41659 3 [.small 2,.small 3,.small 53,.small 131]]], .step 1000200011011 2 [.small 2,.small 3,.small 5,.small 37,.small 109,.small 373,.small 599])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section5 : upper 50 60 :=
  use_rows 50 60
  [(.step 1867 2 [.small 2,.small 3,.small 311], .step 1000204012271 7 [.small 2,.small 5,.step 20249 3 [.small 2,.step 2531 2 [.small 2,.small 5,.small 11,.small 23]],.step 4939523 2 [.small 2,.small 7,.small 389,.small 907]], .step 1000204012273 5 [.small 2,.small 3,.step 20837583589 10 [.small 2,.small 3,.small 911,.step 1906109 2 [.small 2,.small 17,.step 28031 19 [.small 2,.small 5,.step 2803 2 [.small 2,.small 3,.small 467]]]]]),
   (.small 461, .step 1000208011277 2 [.small 2,.small 991,.step 3557 2 [.small 2,.small 7,.small 127],.step 70937 3 [.small 2,.step 8867 2 [.small 2,.small 11,.small 13,.small 31]]], .step 1000208011279 7 [.small 2,.small 3,.small 7,.step 23814476459 2 [.small 2,.small 31,.step 2309 2 [.small 2,.small 577],.step 166351 6 [.small 2,.small 3,.small 5,.step 1109 2 [.small 2,.small 277]]]]),
   (.small 163, .step 1000212011399 19 [.small 2,.small 19,.step 26321368721 3 [.small 2,.small 5,.small 173,.step 1901833 5 [.small 2,.small 3,.small 109,.small 727]]], .step 1000212011401 26 [.small 2,.small 3,.small 5,.small 7,.small 179,.step 1330423 3 [.small 2,.small 3,.step 221737 5 [.small 2,.small 3,.step 9239 19 [.small 2,.small 31,.small 149]]]]),
   (.small 907, .step 1000216012571 2 [.small 2,.small 5,.small 19,.small 29,.small 881,.step 206047 7 [.small 2,.small 3,.step 11447 5 [.small 2,.small 59,.small 97]]], .step 1000216012573 2 [.small 2,.small 3,.small 7,.small 419,.step 2411 6 [.small 2,.small 5,.small 241],.step 3929 3 [.small 2,.small 491]]),
   (.small 149, .step 1000220012249 3 [.small 2,.small 37,.step 3379121663 5 [.small 2,.small 7,.step 12739 2 [.small 2,.small 3,.small 11,.small 193],.step 18947 2 [.small 2,.step 9473 3 [.small 2,.small 37]]]], .step 1000220012251 2 [.small 2,.small 3,.small 5,.small 29,.step 1585763 2 [.small 2,.step 792881 6 [.small 2,.small 5,.small 11,.small 17,.small 53]]]),
   (.step 2683 2 [.small 2,.small 3,.small 149], .step 1000224015227 2 [.small 2,.small 17,.small 23,.small 571,.step 3923 2 [.small 2,.small 37,.small 53]], .step 1000224015229 2 [.small 2,.small 3,.step 59407 3 [.small 2,.small 3,.step 9901 2 [.small 2,.small 3,.small 5,.small 11]],.step 467689 7 [.small 2,.small 3,.small 13,.step 1499 2 [.small 2,.small 7,.small 107]]]),
   (.step 4993 5 [.small 2,.small 3,.small 13], .step 1000228017989 2 [.small 2,.step 3433 5 [.small 2,.small 3,.small 11,.small 13],.step 72839209 34 [.small 2,.small 3,.small 13,.small 157,.step 1487 5 [.small 2,.small 743]]], .step 1000228017991 3 [.small 2,.small 3,.small 5,.small 29,.step 1149687377 3 [.small 2,.small 787,.step 91303 3 [.small 2,.small 3,.step 15217 10 [.small 2,.small 3,.small 317]]]]),
   (.step 6761 3 [.small 2,.small 5,.small 13], .step 1000232020217 3 [.small 2,.small 11,.small 13,.small 367,.step 183259 2 [.small 2,.small 3,.step 10181 2 [.small 2,.small 5,.small 509]]], .step 1000232020219 2 [.small 2,.small 3,.step 2309 2 [.small 2,.small 577],.step 72198067 13 [.small 2,.small 3,.step 2621 2 [.small 2,.small 5,.small 131],.step 4591 11 [.small 2,.small 3,.small 5,.small 17]]]),
   (.small 277, .step 1000236014201 3 [.small 2,.small 5,.small 17,.step 294187063 7 [.small 2,.small 3,.small 13,.step 1607 5 [.small 2,.small 11,.small 73],.step 2347 3 [.small 2,.small 3,.small 17,.small 23]]], .step 1000236014203 3 [.small 2,.small 3,.step 166706002367 5 [.small 2,.step 83353001183 7 [.small 2,.small 11,.small 73,.step 51900997 2 [.small 2,.small 3,.small 7,.small 61,.step 1447 3 [.small 2,.small 3,.small 241]]]]]),
   (.small 877, .step 1000240015277 2 [.small 2,.step 224221 11 [.small 2,.small 3,.small 5,.small 37,.small 101],.step 1115239 6 [.small 2,.small 3,.step 185873 3 [.small 2,.step 11617 10 [.small 2,.small 3,.small 11]]]], .step 1000240015279 3 [.small 2,.small 3,.small 7,.small 653,.step 1471 6 [.small 2,.small 3,.small 5,.small 7],.step 24793 5 [.small 2,.small 3,.step 1033 5 [.small 2,.small 3,.small 43]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section6 : upper 60 70 :=
  use_rows 60 70
  [(.small 827, .step 1000244015711 13 [.small 2,.small 5,.step 2393 3 [.small 2,.small 13,.small 23],.step 41798747 2 [.small 2,.small 11,.small 19,.small 277]], .step 1000244015713 5 [.small 2,.small 3,.step 3637 2 [.small 2,.small 3,.small 101],.step 106103 5 [.small 2,.step 53051 6 [.small 2,.small 5,.step 1061 2 [.small 2,.small 5,.small 53]]]]),
   (.small 421, .step 1000248015797 2 [.small 2,.step 138191 7 [.small 2,.small 5,.small 13,.step 1063 3 [.small 2,.small 3,.small 59]],.step 1809539 2 [.small 2,.step 904769 3 [.small 2,.small 67,.small 211]]], .step 1000248015799 3 [.small 2,.small 3,.step 3797 2 [.small 2,.small 13,.small 73],.step 14635063 6 [.small 2,.small 3,.small 13,.small 17,.small 283]]),
   (.small 463, .step 1000252016339 2 [.small 2,.step 500126008169 3 [.small 2,.step 62515751021 3 [.small 2,.small 5,.small 239,.step 13078609 7 [.small 2,.small 3,.small 79,.step 3449 3 [.small 2,.small 431]]]]], .step 1000252016341 11 [.small 2,.small 3,.small 5,.small 937,.step 17791747 2 [.small 2,.small 3,.small 7,.small 37,.small 107]]),
   (.small 587, .step 1000256016971 6 [.small 2,.small 5,.small 7,.small 137,.step 104301983 5 [.small 2,.small 19,.small 67,.small 71,.small 577]], .step 1000256016973 5 [.small 2,.small 3,.step 14851 2 [.small 2,.small 3,.small 5,.small 11],.step 5612731 10 [.small 2,.small 3,.small 5,.step 187091 2 [.small 2,.small 5,.small 53,.small 353]]]),
   (.small 541, .step 1000260017441 3 [.small 2,.small 5,.step 1699 3 [.small 2,.small 3,.small 283],.step 3679591 6 [.small 2,.small 3,.small 5,.step 122653 5 [.small 2,.small 3,.step 3407 5 [.small 2,.small 13,.small 131]]]], .step 1000260017443 5 [.small 2,.small 3,.small 7,.step 7938571567 3 [.small 2,.small 3,.small 17,.small 47,.step 1655939 2 [.small 2,.step 827969 3 [.small 2,.small 17,.small 761]]]]),
   (.step 3637 2 [.small 2,.small 3,.small 101], .step 1000264021061 2 [.small 2,.small 5,.step 50013201053 2 [.small 2,.small 41,.small 151,.step 1103 5 [.small 2,.small 19,.small 29],.step 1831 3 [.small 2,.small 3,.small 5,.small 61]]], .step 1000264021063 3 [.small 2,.small 3,.step 10433 3 [.small 2,.small 163],.step 15979169 3 [.small 2,.step 499349 2 [.small 2,.small 31,.step 4027 3 [.small 2,.small 3,.small 11,.small 61]]]]),
   (.step 4793 3 [.small 2,.small 599], .step 1000268022749 2 [.small 2,.small 563,.step 8501 7 [.small 2,.small 5,.small 17],.step 52249 13 [.small 2,.small 3,.small 7,.small 311]], .step 1000268022751 3 [.small 2,.small 3,.small 5,.step 1333690697 3 [.small 2,.small 13,.small 23,.small 71,.step 7853 2 [.small 2,.small 13,.small 151]]]),
   (.step 4591 11 [.small 2,.small 3,.small 5,.small 17], .step 1000272023087 5 [.small 2,.small 7,.step 71448001649 3 [.small 2,.small 277,.step 16120939 2 [.small 2,.small 3,.small 389,.step 6907 2 [.small 2,.small 3,.step 1151 17 [.small 2,.small 5,.small 23]]]]], .step 1000272023089 7 [.small 2,.small 3,.small 13,.small 19,.small 821,.step 102763 2 [.small 2,.small 3,.small 11,.small 173]]),
   (.small 163, .step 1000276019207 5 [.small 2,.small 19,.small 59,.small 73,.small 139,.step 43969 11 [.small 2,.small 3,.small 229]], .step 1000276019209 7 [.small 2,.small 3,.small 61,.small 67,.step 1811 6 [.small 2,.small 5,.small 181],.step 1877 2 [.small 2,.small 7,.small 67]]),
   (.small 941, .step 1000280020541 11 [.small 2,.small 5,.small 113,.step 442601779 3 [.small 2,.small 3,.step 73766963 2 [.small 2,.small 503,.step 73327 3 [.small 2,.small 3,.small 11,.small 101]]]], .step 1000280020543 3 [.small 2,.small 3,.small 11,.step 15155757887 5 [.small 2,.small 37,.step 204807539 2 [.small 2,.small 13,.small 43,.step 183191 7 [.small 2,.small 5,.small 7,.step 2617 5 [.small 2,.small 3,.small 109]]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section7 : upper 70 80 :=
  use_rows 70 80
  [(.small 7, .step 1000284020171 2 [.small 2,.small 5,.step 4201 11 [.small 2,.small 3,.small 5,.small 7],.step 23810617 7 [.small 2,.small 3,.step 330703 5 [.small 2,.small 3,.step 55117 5 [.small 2,.small 3,.step 1531 2 [.small 2,.small 3,.small 5,.small 17]]]]], .step 1000284020173 2 [.small 2,.small 3,.step 27785667227 2 [.small 2,.small 31,.step 1307 2 [.small 2,.small 653],.step 342889 19 [.small 2,.small 3,.small 7,.small 13,.small 157]]]),
   (.step 1423 3 [.small 2,.small 3,.small 79], .step 1000288022159 17 [.small 2,.small 73,.small 443,.step 15465661 6 [.small 2,.small 3,.small 5,.small 7,.small 23,.step 1601 3 [.small 2,.small 5]]], .step 1000288022161 11 [.small 2,.small 3,.small 5,.small 7,.step 595409537 3 [.small 2,.small 19,.small 47,.step 5209 17 [.small 2,.small 3,.small 7,.small 31]]]),
   (.small 503, .step 1000292021819 2 [.small 2,.small 113,.step 4426070893 5 [.small 2,.small 3,.small 293,.step 1258837 2 [.small 2,.small 3,.small 23,.step 4561 11 [.small 2,.small 3,.small 5,.small 19]]]], .step 1000292021821 6 [.small 2,.small 3,.small 5,.small 7,.small 13,.small 401,.step 16921 17 [.small 2,.small 3,.small 5,.small 47]]),
   (.step 2917 5 [.small 2,.small 3], .step 1000296024821 3 [.small 2,.small 5,.small 41,.small 157,.step 7769893 2 [.small 2,.small 3,.small 13,.step 49807 3 [.small 2,.small 3,.step 2767 3 [.small 2,.small 3,.small 461]]]], .step 1000296024823 6 [.small 2,.small 3,.small 23,.small 733,.step 3296281 11 [.small 2,.small 3,.small 5,.small 13,.step 2113 5 [.small 2,.small 3,.small 11]]]),
   (.small 37, .step 1000300022537 3 [.small 2,.small 353,.step 354213889 22 [.small 2,.small 3,.small 7,.small 29,.small 71]], .step 1000300022539 2 [.small 2,.small 3,.step 40039 6 [.small 2,.small 3,.step 6673 5 [.small 2,.small 3,.small 139]],.step 4163857 7 [.small 2,.small 3,.small 223,.small 389]]),
   (.step 7577 3 [.small 2,.small 947], .step 1000304030681 3 [.small 2,.small 5,.step 25007600767 5 [.small 2,.small 3,.small 19,.step 219364919 7 [.small 2,.small 19,.small 97,.step 59513 3 [.small 2,.small 43,.small 173]]]], .step 1000304030683 2 [.small 2,.small 3,.small 11,.step 5052040559 11 [.small 2,.small 467,.small 719,.step 7523 2 [.small 2,.step 3761 3 [.small 2,.small 5,.small 47]]]]),
   (.step 1093 5 [.small 2,.small 3,.small 7,.small 13], .step 1000308024809 3 [.small 2,.small 47,.small 97,.step 2381 3 [.small 2,.small 5,.small 7,.small 17],.step 11519 7 [.small 2,.small 13,.small 443]], .step 1000308024811 3 [.small 2,.small 3,.small 5,.small 61,.small 761,.step 239429 2 [.small 2,.small 7,.small 17,.small 503]]),
   (.small 433, .step 1000312024769 3 [.small 2,.small 7,.step 5419 3 [.small 2,.small 3,.small 7,.small 43],.step 412039 15 [.small 2,.small 3,.small 11,.step 2081 3 [.small 2,.small 5,.small 13]]], .step 1000312024771 2 [.small 2,.small 3,.small 5,.small 17,.step 2393 3 [.small 2,.small 13,.small 23],.step 3373 5 [.small 2,.small 3,.small 281]]),
   (.step 1607 5 [.small 2,.small 11,.small 73], .step 1000316026571 2 [.small 2,.small 5,.small 7,.small 17,.small 547,.step 90397 2 [.small 2,.small 3,.small 31]], .step 1000316026573 2 [.small 2,.small 3,.small 173,.step 481847797 2 [.small 2,.small 3,.small 17,.step 787333 2 [.small 2,.small 3,.small 7,.small 13,.small 103]]]),
   (.step 2467 2 [.small 2,.small 3,.small 137], .step 1000320028067 2 [.small 2,.small 853,.step 3221 10 [.small 2,.small 5,.small 7,.small 23],.step 182041 13 [.small 2,.small 3,.small 5,.small 37,.small 41]], .step 1000320028069 2 [.small 2,.small 3,.step 83360002339 10 [.small 2,.small 3,.step 16249 17 [.small 2,.small 3,.small 677],.step 95003 2 [.small 2,.step 47501 3 [.small 2,.small 5,.small 19]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section8 : upper 80 90 :=
  use_rows 80 90
  [(.step 8647 3 [.small 2,.small 3,.small 11,.small 131], .step 1000324034891 2 [.small 2,.small 5,.step 100032403489 11 [.small 2,.small 3,.step 1663 3 [.small 2,.small 3,.small 277],.step 626581 2 [.small 2,.small 3,.small 5,.small 59]]], .step 1000324034893 2 [.small 2,.small 3,.small 7,.small 13,.small 67,.small 107,.small 191,.small 223]),
   (.small 461, .step 1000328027357 2 [.small 2,.small 7,.step 35726000977 10 [.small 2,.small 3,.small 43,.step 5769703 3 [.small 2,.small 3,.step 320539 2 [.small 2,.small 3,.small 41,.step 1303 6 [.small 2,.small 3,.small 7,.small 31]]]]], .step 1000328027359 3 [.small 2,.small 3,.small 11,.step 53813 2 [.small 2,.small 11,.step 1223 5 [.small 2,.small 13,.small 47]],.step 281651 6 [.small 2,.small 5,.small 43,.small 131]]),
   (.small 331, .step 1000332027887 5 [.small 2,.small 109,.small 113,.small 193,.step 210403 2 [.small 2,.small 3,.step 11689 7 [.small 2,.small 3,.small 487]]], .step 1000332027889 7 [.small 2,.small 3,.small 17,.small 673,.step 1821541 10 [.small 2,.small 3,.small 5,.small 7,.step 4337 3 [.small 2,.small 271]]]),
   (.small 607, .step 1000336028831 17 [.small 2,.small 5,.small 67,.step 1493038849 34 [.small 2,.small 3,.small 7,.small 19,.small 47,.small 311]], .step 1000336028833 5 [.small 2,.small 3,.small 7,.small 173,.small 919,.step 3121 7 [.small 2,.small 3,.small 5,.small 13]]),
   (.step 1877 2 [.small 2,.small 7,.small 67], .step 1000340030777 6 [.small 2,.small 19,.small 37,.small 41,.step 228331 2 [.small 2,.small 3,.small 5,.small 43,.small 59]], .step 1000340030779 14 [.small 2,.small 3,.small 11,.small 43,.small 61,.step 5778371 2 [.small 2,.small 5,.small 13,.step 44449 13 [.small 2,.small 3,.small 463]]]),
   (.step 1213 2 [.small 2,.small 3,.small 101], .step 1000344030797 2 [.small 2,.small 11,.step 2879 7 [.small 2,.step 1439 7 [.small 2,.small 719]],.step 7896871 3 [.small 2,.small 3,.small 5,.step 87743 5 [.small 2,.small 19,.step 2309 2 [.small 2,.small 577]]]], .step 1000344030799 6 [.small 2,.small 3,.small 7,.step 10259 2 [.small 2,.small 23,.small 223],.step 331663 5 [.small 2,.small 3,.small 167,.small 331]]),
   (.small 73, .step 1000348030349 2 [.small 2,.small 73,.step 3425849419 2 [.small 2,.small 3,.small 17,.step 4391 14 [.small 2,.small 5,.small 439],.step 7649 3 [.small 2,.small 239]]], .step 1000348030351 6 [.small 2,.small 3,.small 5,.small 853,.step 868697 3 [.small 2,.step 108587 2 [.small 2,.step 54293 2 [.small 2,.small 7,.small 277]]]]),
   (.step 1931 2 [.small 2,.small 5,.small 193], .step 1000352032907 2 [.small 2,.step 21563 2 [.small 2,.step 10781 10 [.small 2,.small 5,.small 7,.small 11]],.step 23196031 3 [.small 2,.small 3,.small 5,.small 11,.small 13,.step 5407 3 [.small 2,.small 3,.small 17,.small 53]]], .step 1000352032909 6 [.small 2,.small 3,.step 83362669409 3 [.small 2,.small 31,.step 84034949 2 [.small 2,.small 19,.small 647,.step 1709 3 [.small 2,.small 7,.small 61]]]]),
   (.small 853, .step 1000356032537 3 [.small 2,.small 7,.small 37,.small 823,.step 586631 11 [.small 2,.small 5,.small 11,.step 5333 2 [.small 2,.small 31,.small 43]]], .step 1000356032539 2 [.small 2,.small 3,.small 19,.step 2925017639 11 [.small 2,.small 43,.step 34011833 3 [.small 2,.small 17,.small 47,.small 313]]]),
   (.small 331, .step 1000360032731 2 [.small 2,.small 5,.step 100036003273 11 [.small 2,.small 3,.small 547,.step 7620049 11 [.small 2,.small 3,.small 31,.small 569]]], .step 1000360032733 2 [.small 2,.small 3,.step 27787778687 5 [.small 2,.small 79,.step 175872017 3 [.small 2,.step 1621 2 [.small 2,.small 3,.small 5],.step 6781 2 [.small 2,.small 3,.small 5,.small 113]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section9 : upper 90 100 :=
  use_rows 90 100
  [(.small 227, .step 1000364033351 7 [.small 2,.small 5,.small 11,.step 165349427 2 [.small 2,.small 11,.step 7515883 2 [.small 2,.small 3,.small 11,.step 12653 2 [.small 2,.step 3163 3 [.small 2,.small 3,.small 17,.small 31]]]]], .step 1000364033353 5 [.small 2,.small 3,.small 947,.step 44014609 17 [.small 2,.small 3,.small 11,.small 37,.small 751]]),
   (.small 853, .step 1000368034709 2 [.small 2,.small 7,.small 839,.step 42583349 2 [.small 2,.step 10645837 2 [.small 2,.small 3,.step 887153 3 [.small 2,.small 7,.small 89]]]], .step 1000368034711 13 [.small 2,.small 3,.small 5,.small 11,.step 3031418287 3 [.small 2,.small 3,.small 13,.step 12954779 2 [.small 2,.step 1669 2 [.small 2,.small 3,.small 139],.step 3881 13 [.small 2,.small 5,.small 97]]]]),
   (.small 811, .step 1000372035407 5 [.small 2,.small 23,.small 37,.step 587762653 2 [.small 2,.small 3,.step 48980221 6 [.small 2,.small 3,.small 5,.small 751,.step 1087 3 [.small 2,.small 3,.small 181]]]], .step 1000372035409 11 [.small 2,.small 3,.step 20841084071 13 [.small 2,.small 5,.small 23,.step 1787 2 [.small 2,.small 19,.small 47],.step 50707 3 [.small 2,.small 3,.small 313]]]),
   (.small 233, .step 1000376035577 3 [.small 2,.small 31,.small 227,.step 17769931 2 [.small 2,.small 3,.small 5,.small 17,.step 34843 2 [.small 2,.small 3,.step 5807 5 [.small 2,.step 2903 5 [.small 2,.step 1451 2 [.small 2,.small 5,.small 29]]]]]], .step 1000376035579 10 [.small 2,.small 3,.small 71,.small 821,.step 953431 3 [.small 2,.small 3,.small 5,.small 61,.small 521]]),
   (.small 709, .step 1000380036809 3 [.small 2,.small 31,.step 4033790471 7 [.small 2,.small 5,.small 59,.small 383,.step 17851 2 [.small 2,.small 3,.small 5,.small 7,.small 17]]], .step 1000380036811 2 [.small 2,.small 3,.small 5,.small 7,.small 11,.step 6197 2 [.small 2,.step 1549 2 [.small 2,.small 3,.small 43]],.step 6353 3 [.small 2,.small 397]]),
   (.step 7603 2 [.small 2,.small 3,.small 7,.small 181], .step 1000384044467 2 [.small 2,.small 19,.step 26325895907 2 [.small 2,.small 29,.step 453894757 5 [.small 2,.small 3,.small 7,.small 43,.small 53,.step 2371 2 [.small 2,.small 3,.small 5,.small 79]]]], .step 1000384044469 2 [.small 2,.small 3,.step 83365337039 19 [.small 2,.step 1459 3 [.small 2,.small 3],.step 28569341 2 [.small 2,.small 5,.small 433,.step 3299 2 [.small 2,.small 17,.small 97]]]]),
   (.step 1613 3 [.small 2,.small 13,.small 31], .step 1000388039249 3 [.small 2,.small 13,.small 257,.step 18714233 3 [.small 2,.small 661,.step 3539 2 [.small 2,.small 29,.small 61]]], .step 1000388039251 2 [.small 2,.small 3,.small 5,.small 17,.step 78461807 5 [.small 2,.small 31,.step 40823 5 [.small 2,.step 20411 6 [.small 2,.small 5,.small 13,.small 157]]]]),
   (.small 313, .step 1000392038729 3 [.small 2,.small 199,.small 269,.step 2336011 3 [.small 2,.small 3,.small 5,.step 77867 2 [.small 2,.step 38933 2 [.small 2,.step 9733 2 [.small 2,.small 3,.small 811]]]]], .step 1000392038731 2 [.small 2,.small 3,.small 5,.small 7,.step 529307957 2 [.small 2,.step 1109 2 [.small 2,.small 277],.step 119321 3 [.small 2,.small 5,.small 19,.small 157]]]),
   (.step 1747 2 [.small 2,.small 3,.small 97], .step 1000396040951 13 [.small 2,.small 5,.small 181,.small 419,.step 263821 11 [.small 2,.small 3,.small 5,.step 4397 2 [.small 2,.small 7,.small 157]]], .step 1000396040953 15 [.small 2,.small 3,.small 7,.small 11,.small 19,.step 28491571 2 [.small 2,.small 3,.small 5,.small 89,.step 3557 2 [.small 2,.small 7,.small 127]]]),
   (.small 881, .step 1000400040881 3 [.small 2,.small 5,.small 839,.step 3307 2 [.small 2,.small 3,.small 19,.small 29],.step 4507 2 [.small 2,.small 3,.small 751]], .step 1000400040883 2 [.small 2,.small 3,.small 11,.step 5867 5 [.small 2,.small 7,.small 419],.step 287059 2 [.small 2,.small 3,.step 47843 2 [.small 2,.small 19,.step 1259 2 [.small 2,.small 17,.small 37]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section10 : upper 100 110 :=
  use_rows 100 110
  [(.small 97, .step 1000404040901 2 [.small 2,.small 5,.small 11,.step 909458219 2 [.small 2,.small 19,.step 23933111 11 [.small 2,.small 5,.small 17,.small 23,.step 6121 7 [.small 2,.small 3,.small 5,.small 17]]]], .step 1000404040903 3 [.small 2,.small 3,.small 7,.small 19,.small 691,.step 259177 5 [.small 2,.small 3,.step 10799 19 [.small 2,.step 5399 7 [.small 2,.step 2699 2 [.small 2,.small 19,.small 71]]]]]),
   (.small 811, .step 1000408042427 2 [.small 2,.small 13,.small 53,.step 16333 2 [.small 2,.small 3,.step 1361 3 [.small 2,.small 5,.small 17]],.step 44449 13 [.small 2,.small 3,.small 463]], .step 1000408042429 2 [.small 2,.small 3,.step 1051 7 [.small 2,.small 3,.small 5,.small 7],.step 79321919 19 [.small 2,.small 13,.small 191,.step 15973 7 [.small 2,.small 3,.small 11]]]),
   (.step 3863 5 [.small 2,.step 1931 2 [.small 2,.small 5,.small 193]], .step 1000412046299 6 [.small 2,.small 7,.small 23,.step 1373 2 [.small 2,.small 7],.step 2262833 3 [.small 2,.small 11,.small 13,.small 23,.small 43]], .step 1000412046301 6 [.small 2,.small 3,.small 5,.step 3334706821 10 [.small 2,.small 3,.small 5,.step 1213 2 [.small 2,.small 3,.small 101],.step 1697 3 [.small 2,.small 53]]]),
   (.small 523, .step 1000416043787 2 [.small 2,.step 500208021893 2 [.small 2,.small 157,.step 3079 6 [.small 2,.small 3,.small 19],.step 258691 3 [.small 2,.small 3,.small 5,.step 8623 3 [.small 2,.small 3,.small 479]]]], .step 1000416043789 2 [.small 2,.small 3,.small 7,.small 59,.step 201859573 22 [.small 2,.small 3,.small 19,.small 593,.step 1493 2 [.small 2,.small 373]]]),
   (.step 2437 2 [.small 2,.small 3,.small 7,.small 29], .step 1000420046537 3 [.small 2,.small 29,.step 2129 3 [.small 2,.small 7,.small 19],.step 2025437 2 [.small 2,.small 7,.step 72337 7 [.small 2,.small 3,.small 11,.small 137]]], .step 1000420046539 3 [.small 2,.small 3,.small 11,.step 15157879493 2 [.small 2,.small 7,.small 599,.step 903761 3 [.small 2,.small 5,.small 11,.small 13,.small 79]]]),
   (.step 3527 5 [.small 2,.small 41,.small 43], .step 1000424048471 7 [.small 2,.small 5,.small 7,.small 11,.step 1299252011 2 [.small 2,.small 5,.small 7,.step 1663 3 [.small 2,.small 3,.small 277],.step 11161 7 [.small 2,.small 3,.small 5,.small 31]]], .step 1000424048473 7 [.small 2,.small 3,.small 19,.small 67,.step 191491 2 [.small 2,.small 3,.small 5,.small 13,.small 491]]),
   (.step 1621 2 [.small 2,.small 3,.small 5], .step 1000428047417 3 [.small 2,.small 7,.step 8389 6 [.small 2,.small 3,.small 233],.step 2129549 2 [.small 2,.small 157,.step 3391 3 [.small 2,.small 3,.small 5,.small 113]]], .step 1000428047419 3 [.small 2,.small 3,.step 204641 3 [.small 2,.small 5,.step 1279 3 [.small 2,.small 3,.small 71]],.step 814783 3 [.small 2,.small 3,.small 229,.small 593]]),
   (.small 163, .step 1000432046819 2 [.small 2,.step 86561 3 [.small 2,.small 5,.small 541],.step 5778769 7 [.small 2,.small 3,.step 120391 21 [.small 2,.small 3,.small 5,.step 4013 2 [.small 2,.small 17,.small 59]]]], .step 1000432046821 10 [.small 2,.small 3,.small 5,.step 2039 7 [.small 2,.small 1019],.step 8177473 5 [.small 2,.small 3,.step 14197 11 [.small 2,.small 3,.small 7,.small 13]]]),
   (.step 5303 5 [.small 2,.small 11,.small 241], .step 1000436052827 2 [.small 2,.small 7,.small 17,.small 823,.step 5107549 2 [.small 2,.small 3,.small 17,.step 25037 2 [.small 2,.small 11,.small 569]]], .step 1000436052829 2 [.small 2,.small 3,.step 1097 3 [.small 2,.small 137],.step 1399 13 [.small 2,.small 3,.small 233],.step 54323 2 [.small 2,.small 157,.small 173]]),
   (.small 727, .step 1000440049127 5 [.small 2,.small 7,.small 53,.small 443,.step 1163 5 [.small 2,.small 7,.small 83],.step 2617 5 [.small 2,.small 3,.small 109]], .step 1000440049129 17 [.small 2,.small 3,.small 13,.small 41,.step 78208259 2 [.small 2,.small 73,.step 535673 3 [.small 2,.step 66959 7 [.small 2,.step 33479 17 [.small 2,.small 19,.small 881]]]]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section11 : upper 110 120 :=
  use_rows 110 120
  [(.step 2473 5 [.small 2,.small 3,.small 103], .step 1000444051757 2 [.small 2,.small 199,.step 1256839261 2 [.small 2,.small 3,.small 5,.small 43,.step 11329 7 [.small 2,.small 3,.small 59]]], .step 1000444051759 3 [.small 2,.small 3,.step 49199 13 [.small 2,.small 17,.step 1447 3 [.small 2,.small 3,.small 241]],.step 3389107 2 [.small 2,.small 3,.small 7,.small 19,.small 31,.small 137]]),
   (.small 191, .step 1000448050367 5 [.small 2,.small 397,.step 16381 2 [.small 2,.small 3,.small 5,.small 7,.small 13],.step 76919 13 [.small 2,.step 38459 2 [.small 2,.small 7,.small 41,.small 67]]], .step 1000448050369 7 [.small 2,.small 3,.small 13,.small 457,.small 907,.small 967]),
   (.small 181, .step 1000452051257 3 [.small 2,.small 7,.small 23,.small 67,.step 11593261 6 [.small 2,.small 3,.small 5,.small 7,.step 3067 2 [.small 2,.small 3,.small 7,.small 73]]], .step 1000452051259 3 [.small 2,.small 3,.small 11,.step 15158364413 2 [.small 2,.step 1069 6 [.small 2,.small 3,.small 89],.step 3544987 3 [.small 2,.small 3,.small 199,.step 2969 3 [.small 2,.small 7,.small 53]]]]),
   (.step 3163 3 [.small 2,.small 3,.small 17,.small 31], .step 1000456055147 2 [.small 2,.step 500228027573 2 [.small 2,.small 7,.small 13,.step 1061 2 [.small 2,.small 5,.small 53],.step 1295243 2 [.small 2,.small 13,.small 31,.step 1607 5 [.small 2,.small 11,.small 73]]]], .step 1000456055149 7 [.small 2,.small 3,.small 11,.step 7579212539 2 [.small 2,.small 409,.step 9265541 2 [.small 2,.small 5,.small 19,.small 37,.small 659]]]),
   (.small 179, .step 1000460053079 7 [.small 2,.small 31,.small 37,.small 107,.step 4075891 2 [.small 2,.small 3,.small 5,.small 7,.small 13,.step 1493 2 [.small 2,.small 373]]], .step 1000460053081 14 [.small 2,.small 3,.small 5,.small 29,.small 101,.step 35141 2 [.small 2,.small 5,.small 7,.small 251]]),
   (.step 1087 3 [.small 2,.small 3,.small 181], .step 1000464054911 19 [.small 2,.small 5,.small 19,.small 23,.step 4567 3 [.small 2,.small 3,.small 761],.step 50129 3 [.small 2,.small 13,.small 241]], .step 1000464054913 5 [.small 2,.small 3,.small 7,.step 41355161 3 [.small 2,.small 5,.small 7,.small 11,.small 29,.small 463]]),
   (.step 3541 7 [.small 2,.small 3,.small 5,.small 59], .step 1000468058297 6 [.small 2,.small 7,.step 106853 2 [.small 2,.step 26713 10 [.small 2,.small 3,.small 7,.small 53]],.step 167197 2 [.small 2,.small 3,.step 13933 2 [.small 2,.small 3,.small 43]]], .step 1000468058299 2 [.small 2,.small 3,.small 29,.step 5749816427 2 [.small 2,.small 97,.step 29638229 2 [.small 2,.step 1499 2 [.small 2,.small 7,.small 107],.step 4943 7 [.small 2,.small 7,.small 353]]]]),
   (.step 2801 3 [.small 2,.small 5,.small 7], .step 1000472058497 3 [.small 2,.small 23,.small 197,.small 751,.step 2297 5 [.small 2,.small 7,.small 41]], .step 1000472058499 7 [.small 2,.small 3,.small 11,.small 353,.step 42942401 3 [.small 2,.small 5,.step 26839 3 [.small 2,.small 3,.small 7,.small 71]]]),
   (.small 757, .step 1000476057401 3 [.small 2,.small 5,.small 19,.step 263283173 2 [.small 2,.step 65820793 5 [.small 2,.small 3,.step 2742533 2 [.small 2,.small 13,.step 4057 5 [.small 2,.small 3,.small 13]]]]], .step 1000476057403 3 [.small 2,.small 3,.step 55582003189 2 [.small 2,.small 3,.step 29741 2 [.small 2,.small 5,.step 1487 5 [.small 2,.small 743]],.step 51913 10 [.small 2,.small 3,.small 7,.small 103]]]),
   (.step 2797 2 [.small 2,.small 3,.small 233], .step 1000480060397 2 [.small 2,.small 19,.step 13164211321 19 [.small 2,.small 3,.small 5,.small 13,.small 179,.step 47143 6 [.small 2,.small 3,.small 97]]], .step 1000480060399 3 [.small 2,.small 3,.small 7,.small 13,.small 79,.small 677,.step 34261 2 [.small 2,.small 3,.small 5,.small 571]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section12 : upper 120 130 :=
  use_rows 120 130
  [(.small 557, .step 1000484059121 6 [.small 2,.small 5,.small 7,.small 13,.step 137429129 3 [.small 2,.small 19,.small 47,.step 19237 2 [.small 2,.small 3,.small 7,.small 229]]], .step 1000484059123 3 [.small 2,.small 3,.small 37,.step 10427 2 [.small 2,.small 13,.small 401],.step 144071 7 [.small 2,.small 5,.step 14407 19 [.small 2,.small 3,.small 7]]]),
   (.step 4111 12 [.small 2,.small 3,.small 5,.small 137], .step 1000488063647 5 [.small 2,.small 17,.step 1730948207 5 [.small 2,.small 13,.small 211,.step 315521 3 [.small 2,.small 5,.small 17,.small 29]]], .step 1000488063649 11 [.small 2,.small 3,.small 83,.small 257,.step 488573 2 [.small 2,.small 7,.step 17449 14 [.small 2,.small 3,.small 727]]]),
   (.step 1453 2 [.small 2,.small 3,.small 11], .step 1000492061969 3 [.small 2,.small 7,.step 3301 6 [.small 2,.small 3,.small 5,.small 11],.step 2706139 3 [.small 2,.small 3,.small 149,.small 1009]], .step 1000492061971 3 [.small 2,.small 3,.small 5,.small 941,.step 35440739 2 [.small 2,.small 19,.step 932651 6 [.small 2,.small 5,.small 23,.small 811]]]),
   (.step 1187 2 [.small 2,.small 593], .step 1000496062691 6 [.small 2,.small 5,.small 17,.small 19,.small 47,.small 83,.small 271,.small 293], .step 1000496062693 2 [.small 2,.small 3,.small 7,.step 3581 2 [.small 2,.small 5,.small 179],.step 1108691 2 [.small 2,.small 5,.small 11,.step 10079 11 [.small 2,.step 5039 11 [.small 2,.small 11,.small 229]]]]),
   (.step 2731 3 [.small 2,.small 3,.small 5,.small 7,.small 13], .step 1000500065231 7 [.small 2,.small 5,.small 19,.small 163,.step 198193 10 [.small 2,.small 3,.step 4129 13 [.small 2,.small 3,.small 43]]], .step 1000500065233 5 [.small 2,.small 3,.step 15773 2 [.small 2,.step 3943 3 [.small 2,.small 3,.small 73]],.step 1321483 2 [.small 2,.small 3,.small 59,.step 3733 2 [.small 2,.small 3,.small 311]]]),
   (.small 373, .step 1000504063877 2 [.small 2,.small 17,.small 47,.small 563,.step 556037 3 [.small 2,.small 13,.small 17,.small 37]], .step 1000504063879 11 [.small 2,.small 3,.small 11,.small 349,.step 2207 5 [.small 2,.step 1103 5 [.small 2,.small 19,.small 29]],.step 19681 11 [.small 2,.small 3,.small 5,.small 41]]),
   (.step 5081 3 [.small 2,.small 5,.small 127], .step 1000508069597 2 [.small 2,.small 7,.small 23,.step 2161 23 [.small 2,.small 3,.small 5],.step 718919 11 [.small 2,.small 101,.step 3559 3 [.small 2,.small 3,.small 593]]], .step 1000508069599 6 [.small 2,.small 3,.small 29,.small 31,.step 185485367 5 [.small 2,.small 11,.small 37,.step 227869 2 [.small 2,.small 3,.small 17,.step 1117 2 [.small 2,.small 3,.small 31]]]]),
   (.step 2221 2 [.small 2,.small 3,.small 5,.small 37], .step 1000512067757 2 [.small 2,.step 250128016939 2 [.small 2,.small 3,.small 37,.small 53,.small 977,.step 7253 2 [.small 2,.small 7,.small 37]]], .step 1000512067759 7 [.small 2,.small 3,.small 7,.small 19,.small 43,.step 29157547 3 [.small 2,.small 3,.small 11,.small 31,.step 14251 3 [.small 2,.small 3,.small 5,.small 19]]]),
   (.small 157, .step 1000516066721 3 [.small 2,.small 5,.small 197,.small 277,.step 114593 3 [.small 2,.step 3581 2 [.small 2,.small 5,.small 179]]], .step 1000516066723 3 [.small 2,.small 3,.small 97,.small 107,.step 5355451 3 [.small 2,.small 3,.small 5,.step 3967 6 [.small 2,.small 3,.small 661]]]),
   (.small 149, .step 1000520067749 2 [.small 2,.step 10433 3 [.small 2,.small 163],.step 23974889 3 [.small 2,.small 7,.small 47,.step 9109 10 [.small 2,.small 3,.small 11,.small 23]]], .step 1000520067751 15 [.small 2,.small 3,.small 5,.small 7,.small 59,.small 631,.step 5119 3 [.small 2,.small 3,.small 853]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section13 : upper 130 140 :=
  use_rows 130 140
  [(.small 193, .step 1000524068837 2 [.small 2,.step 3457 7 [.small 2,.small 3],.step 3631 15 [.small 2,.small 3,.small 5,.small 11],.step 19927 6 [.small 2,.small 3,.small 41]], .step 1000524068839 6 [.small 2,.small 3,.small 7,.small 263,.step 3354739 3 [.small 2,.small 3,.step 559123 3 [.small 2,.small 3,.step 93187 3 [.small 2,.small 3,.small 31,.small 167]]]]),
   (.step 3733 2 [.small 2,.small 3,.small 311], .step 1000528073429 2 [.small 2,.small 13,.step 19240924489 11 [.small 2,.small 3,.step 801705187 5 [.small 2,.small 3,.step 44539177 17 [.small 2,.small 3,.small 11,.small 113,.step 1493 2 [.small 2,.small 373]]]]], .step 1000528073431 15 [.small 2,.small 3,.small 5,.small 641,.step 52029541 2 [.small 2,.small 3,.small 5,.step 32117 2 [.small 2,.small 7,.small 31,.small 37]]]),
   (.small 821, .step 1000532071577 3 [.small 2,.small 83,.small 127,.step 142949 2 [.small 2,.small 13,.step 2749 6 [.small 2,.small 3,.small 229]]], .step 1000532071579 2 [.small 2,.small 3,.small 13,.small 41,.step 312861811 2 [.small 2,.small 3,.small 5,.small 683,.step 15269 2 [.small 2,.small 11,.small 347]]]),
   (.step 1663 3 [.small 2,.small 3,.small 277], .step 1000536073487 5 [.small 2,.step 500268036743 5 [.small 2,.step 5101 6 [.small 2,.small 3,.small 5,.small 17],.step 49036271 7 [.small 2,.small 5,.small 241,.step 20347 3 [.small 2,.small 3,.step 3391 3 [.small 2,.small 3,.small 5,.small 113]]]]], .step 1000536073489 11 [.small 2,.small 3,.small 7,.small 109,.small 883,.step 10313 3 [.small 2,.step 1289 6 [.small 2,.small 7,.small 23]]]),
   (.step 2221 2 [.small 2,.small 3,.small 5,.small 37], .step 1000540075121 6 [.small 2,.small 5,.small 43,.step 11273 3 [.small 2,.step 1409 3 [.small 2,.small 11]],.step 25801 7 [.small 2,.small 3,.small 5,.small 43]], .step 1000540075123 2 [.small 2,.small 3,.small 7,.small 59,.step 134589733 2 [.small 2,.small 3,.step 11215811 2 [.small 2,.small 5,.small 37,.step 30313 5 [.small 2,.small 3,.small 421]]]]),
   (.small 113, .step 1000544074097 3 [.small 2,.small 7,.small 151,.step 59161783 3 [.small 2,.small 3,.small 19,.small 349,.step 1487 5 [.small 2,.small 743]]], .step 1000544074099 2 [.small 2,.small 3,.small 79,.small 311,.step 1361 3 [.small 2,.small 5,.small 17],.step 4987 2 [.small 2,.small 3,.small 277]]),
   (.small 181, .step 1000548075257 3 [.small 2,.small 347,.step 6907 2 [.small 2,.small 3,.step 1151 17 [.small 2,.small 5,.small 23]],.step 52183 3 [.small 2,.small 3,.small 13,.small 223]], .step 1000548075259 3 [.small 2,.small 3,.step 55586004181 2 [.small 2,.small 3,.small 5,.small 7,.small 47,.small 659,.step 4273 5 [.small 2,.small 3,.small 89]]]),
   (.step 2113 5 [.small 2,.small 3,.small 11], .step 1000552078289 3 [.small 2,.small 7,.step 8933500699 10 [.small 2,.small 3,.small 109,.step 1523 2 [.small 2,.small 761],.step 8969 3 [.small 2,.small 19,.small 59]]], .step 1000552078291 2 [.small 2,.small 3,.small 5,.step 33351735943 5 [.small 2,.small 3,.small 7,.small 223,.small 251,.step 4729 17 [.small 2,.small 3,.small 197]]]),
   (.small 197, .step 1000556077481 3 [.small 2,.small 5,.step 25013901937 5 [.small 2,.small 3,.small 317,.small 353,.step 4657 15 [.small 2,.small 3,.small 97]]], .step 1000556077483 5 [.small 2,.small 3,.small 13,.step 4275880673 3 [.small 2,.small 7,.small 229,.step 83357 2 [.small 2,.small 7,.small 13,.small 229]]]),
   (.small 37, .step 1000560078437 2 [.small 2,.step 250140019609 19 [.small 2,.small 3,.small 41,.small 83,.step 1020913 5 [.small 2,.small 3,.step 21269 2 [.small 2,.small 13,.small 409]]]], .step 1000560078439 3 [.small 2,.small 3,.small 23,.small 53,.small 67,.step 1303 6 [.small 2,.small 3,.small 7,.small 31],.step 1567 3 [.small 2,.small 3,.small 29]])] (by rfl) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem section14 : upper 140 150 :=
  use_rows 140 150
  [(.step 1297 10 [.small 2,.small 3], .step 1000564080821 2 [.small 2,.small 5,.small 109,.step 458974349 2 [.small 2,.small 7,.step 16391941 6 [.small 2,.small 3,.small 5,.small 359,.small 761]]], .step 1000564080823 3 [.small 2,.small 3,.small 983,.step 56548213 2 [.small 2,.small 3,.small 7,.step 673193 3 [.small 2,.small 13,.step 6473 3 [.small 2,.small 809]]]]),
   (.small 401, .step 1000568081057 3 [.small 2,.step 31267752533 2 [.small 2,.small 197,.step 2417 3 [.small 2,.small 151],.step 16417 10 [.small 2,.small 3,.small 19]]], .step 1000568081059 12 [.small 2,.small 3,.small 7,.small 13,.small 23,.small 41,.step 1943311 3 [.small 2,.small 3,.small 5,.small 211,.small 307]]),
   (.step 2011 3 [.small 2,.small 3,.small 5,.small 67], .step 1000572083807 5 [.small 2,.small 41,.small 61,.step 200034403 3 [.small 2,.small 3,.small 29,.small 53,.small 109,.small 199]], .step 1000572083809 19 [.small 2,.small 3,.small 11,.small 463,.small 647,.step 3163 3 [.small 2,.small 3,.small 17,.small 31]]),
   (.small 523, .step 1000576083467 2 [.small 2,.step 336613 2 [.small 2,.small 3,.step 28051 2 [.small 2,.small 3,.small 5,.small 11,.small 17]],.step 1486241 3 [.small 2,.small 5,.small 7,.step 1327 3 [.small 2,.small 3,.small 13,.small 17]]], .step 1000576083469 10 [.small 2,.small 3,.small 13,.small 997,.step 6433249 23 [.small 2,.small 3,.small 19,.step 3527 5 [.small 2,.small 41,.small 43]]]),
   (.small 191, .step 1000580084291 2 [.small 2,.small 5,.small 661,.step 151373689 7 [.small 2,.small 3,.step 6307237 2 [.small 2,.small 3,.small 13,.step 13477 2 [.small 2,.small 3,.step 1123 2 [.small 2,.small 3,.small 11,.small 17]]]]], .step 1000580084293 5 [.small 2,.small 3,.small 157,.step 531093463 3 [.small 2,.small 3,.step 88515577 5 [.small 2,.small 3,.small 59,.small 67,.small 311]]]),
   (.small 463, .step 1000584085727 5 [.small 2,.small 101,.small 859,.step 5766457 5 [.small 2,.small 3,.small 97,.step 2477 2 [.small 2,.small 619]]], .step 1000584085729 11 [.small 2,.small 3,.step 2027 2 [.small 2,.small 1013],.step 5141959 3 [.small 2,.small 3,.step 856993 5 [.small 2,.small 3,.small 79,.small 113]]]),
   (.step 3691 2 [.small 2,.small 3,.small 5,.small 41], .step 1000588090127 5 [.small 2,.step 500294045063 5 [.small 2,.small 7,.small 41,.small 43,.step 20269591 3 [.small 2,.small 3,.small 5,.small 11,.small 239,.small 257]]], .step 1000588090129 7 [.small 2,.small 3,.small 11,.small 719,.small 797,.step 3307 2 [.small 2,.small 3,.small 19,.small 29]]),
   (.small 281, .step 1000592087897 3 [.small 2,.step 7229 2 [.small 2,.small 13,.small 139],.step 17301703 3 [.small 2,.small 3,.small 11,.step 262147 2 [.small 2,.small 3,.step 43691 6 [.small 2,.small 5,.small 17,.small 257]]]], .step 1000592087899 2 [.small 2,.small 3,.small 13,.step 75905939 2 [.small 2,.small 641,.step 59209 11 [.small 2,.small 3,.step 2467 2 [.small 2,.small 3,.small 137]]]]),
   (.small 397, .step 1000596089201 3 [.small 2,.small 5,.small 31,.small 97,.step 831889 17 [.small 2,.small 3,.small 53,.small 109]], .step 1000596089203 2 [.small 2,.small 3,.small 37,.step 1553 3 [.small 2,.small 97],.step 1667 2 [.small 2,.small 7,.small 17],.step 1741 2 [.small 2,.small 3,.small 5,.small 29]]),
   (.step 1327 3 [.small 2,.small 3,.small 13,.small 17], .step 1000600091327 10 [.small 2,.small 11,.step 45481822333 2 [.small 2,.small 3,.step 3790151861 2 [.small 2,.small 5,.small 11,.small 107,.step 161009 3 [.small 2,.small 29,.small 347]]]], .step 1000600091329 7 [.small 2,.small 3,.small 547,.step 9527347 2 [.small 2,.small 3,.small 61,.step 8677 2 [.small 2,.small 3,.small 241]]])] (by rfl) (by decide +kernel)

private theorem all_upper : upper 0 150 :=
  (joined (joined (joined section0 (joined section1 section2)) (joined (joined section3 section4) (joined section5 section6))) (joined (joined (joined section7 section8) (joined section9 section10)) (joined (joined section11 section12) (joined section13 section14))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad0 : lower 2 258 :=
  blocked 2 258 0x30000200003000020000b00002000030000200003000020000d00002000050000200003000020000500002000030000200003000020000500002000030000200003000020001f000020000300002000030000200007000020000d00002000030000200007000020000500002000030000200005000020000b00002000030000200005000020000700002000030000291b2b00002000030000200003000020025700002000030000200003000020000b00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000d00002000030000200003000020114700002000070000200003000020000d000020000500002000030000200005000020000300002000030000200005000020000b00002000030000200007000020000300002000030000200007000020000300002000030000224ec500002000050000200003000020000b00002000070000200003000020000500002000030000200003000020000500002000030000200003000020000d00002000030000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020000d00002000070000200003000020002f00002000030000200003000020002500002000050000200003000020000500002000030000200003000020000500002000030000200003000020000700002000030000200003000020001f000020000300002000030000216d3300002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b0000200003000020000300002000070000200003000020000300002000170000200003000020085f00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad1 : lower 258 514 :=
  blocked 258 514 0x3000020000700002000030000200003000020000500002000030000200003000020000500002000070000200003000020001100002000030000200003000020000700002000050000200003000020000d000020000300002000030000200005000020000b0000200003000020000700002000030000200003000020092b00002000030000200003000020001100002000050000200003000020000b000020000300002000030000200005000020000300002000030000200053000020001300002000030000200007000020000300002000030000200007000020000500002000030000200005000020000300002000030000200005000020000700002000030000200005000020000b0000200003000020000d00002000030000200003000020023b0000200005000020000300002000110000200003000020000300002000050000200003000020000300002023ef000020000d000020000300002000170000200007000020000300002001df000020000500002000030000200013000020000300002000030000200005000020000300002000030000200007000020000300002000030000200007000020000b00002000030000243bb300002000050000200003000020000500002000070000200003000020000500002000110000200003000020000b00002000030000200003000020000d000020000300002000030000200007000020000500002000030000200007000020000d0000200003000020000500002000030000200003000020001100002000070000200003000020000b0000200003000020000300002000b300002000050000200003000020000500002000030000200003000020000500002000030000200003000020000700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad2 : lower 514 770 :=
  blocked 514 770 0x7000020000d0000200003000020000700002000030000200003000020038f000020000500002000030000200005000020000700002000030000200005000020000300002000030000204273000020000b00002000030000200025000020001100002000030000200007000020000500002000030000200007000020000300002000030000200005000020001700002000030000200095000020000700002000030000200013000020000300002000030000200011000020000500002000030000200005000020000d0000200003000020000500002000030000200003000020000700002000030000200003000020002b000020000b0000200003000020001700002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000030000200003000020000700002000030000200003000020000700002000050000200003000020000500002000110000200003000020000500002000070000200003000020000500002000030000200003000020000b000020000d000020000300002003cb00002000050000200003000020000500002000030000200003000020000500002000030000200003000020001300002000030000200003000020000b00002000070000200003000026665900002000050000200003000020000500002000030000200003000020000500002000030000200003000020000d00002000030000200003000020000700002000130000200003000020000b000020000500002000030000200005000020000700002000030000200005000020000d0000200003000020001700002000110000200003000020001d00002000030000200003000020000b000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad3 : lower 770 1026 :=
  blocked 770 1026 0x50000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000130000200003000020001100002000070000200003000020e44900002000050000200003000020000500002000170000200003000020000500002000030000200003000020000b00002000030000200003000020000700002000030000200003000020001100002000050000200003000020001f00002000070000200003000020000500002000030000200003000020000d000020000300002000030000200017000020000300002000030000200007000020000500002000030000200007000020000300002000030000200005000020000d0000200003000020002f00002000070000200003000020000b000020000300002000030000278a6f000020000500002000030000200011000020001d0000200003000020000500002000130000200003000020000700002000030000200003000020000d00002000030000200003000020000b00002000050000200003000020000d000020000b0000200003000020000500002000030000200003000020000d00002000030000200003000020000700002000170000200003000020000700002000050000200003000020001d0000200003000020000300002000050000200007000020000300002008e100002000030000200003000020004f000020000300002000030000200013000020000500002000030000200005000020000300002000030000200005000020000b0000200003000020001100002000030000200003000020000d00002000070000200003000020001f00002000050000200003000020000b0000200013000020000300002000050000200003000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad4 : lower 1026 1282 :=
  blocked 1026 1282 0x30000200005000020000300002000030000200013000020001f0000200003000020000700002000050000200003000020000d00002000030000200003000020000500002000070000200003000020000d000020001d0000200003000020000b0000200011000020000300002031c700002000050000200003000020000500002000030000200003000020000500002000030000200003000020001700002000030000200003000020006b000020000700002000030000200011000020000500002000030000200005000020000b0000200003000020000500002000030000200003000020001d00002000030000200003000020000700002000030000200003000020000b000020000500002000030000200005000020000700002000030000200005000020000300002000030000200013000020000d0000200003000020001300002000030000200003000020001f000020000500002000030000200007000020001100002000030000200005000020000b0000200003000020064d00002000070000200003000020007100002000130000200003000020001300002000050000200003000020000b00002000030000200003000020000500002000030000200003000020000700002000030000200003000020000d0000200003000020000300002001f3000020000500002000030000200017000020000d00002000030000200005000020001d00002000030000200011000020000b0000200003000020000700002000030000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020632f00002000110000200003000020d5c100002000030000200003000020000d00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad5 : lower 1282 1538 :=
  blocked 1282 1538 0x1d000020000500002000030000200005000020000b0000200003000020000500002000030000200003000020000700002000250000200003000020001100002000030000200003000020000b0000200005000020000300002000130000200003000020000300002000050000200003000020000300002000d3000020000300002000030000200007000020000300002000030000200007000020000500002000030000200005000020000d00002000030000200005000020000700002000030000200013000020001f0000200003000020007f00002000030000200003000020002b00002000050000200003000020000b00002000030000200003000020000500002000030000200003000020006b0000200003000020000300002009ef00002000070000200003000020000d000020000500002000030000200011000020000300002000030000200005000020001700002000030000200007000020000b00002000030000200007000020000d0000200003000020001300002000050000200003000020000500002000070000200003000020000500002000030000200003000020002500002000030000200003000020001d00002000030000200003000020001700002000050000200003000020000700002000130000200003000020000500002000110000200003000020000d00002000070000200003000020001f000020000b0000200003000020000d000020000500002000030000200005000020000300002000030000200005000020000d0000200003000020000700002000030000200003000020005900002000030000200003000020004f000020000500002000030000200005000020000300002000030000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad6 : lower 1538 1794 :=
  blocked 1538 1794 0xb000020000300002000a7000020000300002000030000200011000020000d00002000030000200007000020000500002000030000200007000020001d0000200003000020000500002000290000200003000020000500002000070000200003000020001700002000110000200003000021228f000020000500002000030000200005000020002500002000030000200005000020000300002000030000200007000020000b000020000300002016d300002000030000200003000020001100002000050000200003000020001d000020000300002000030000200005000020000d0000200003000020006100002000030000200003000020000700002000130000200003000020000700002000050000200003000020002900002000170000200003000020000500002000070000200003000020000b000020000300002000030000200017000020000b0000200003000020eb9d00002000050000200003000020000d000020001100002000030000200005000020001f0000200003000020000b0000200003000020000300002000170000200007000020000300002079f3000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020000300002000030000200007000020000300002000030000208d0b00002000050000200003000020002500002000070000200003000020000500002000030000200003000020001100002000130000200003000020000b0000200003000020000300002000070000200005000020000300002000070000200003000020000300002000050000200003000020000300002000430000200007000020000300002000110000200017000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad7 : lower 1794 2050 :=
  blocked 1794 2050 0x3000020001700002000050000200003000020000d000020000300002000030000200005000020001300002000030000200007000020000300002000030000200007000020002b0000200003000020044500002000050000200003000020000500002000070000200003000020000500002000030000200003000020000b000020000300002000030000254e7b000020000b0000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020000b00002000070000200003000020000d000020002500002000030000200013000020000500002000030000200005000020000300002000030000200005000020001d00002000030000200007000020000d0000200003000020000b00002000030000200003000020002900002000050000200003000020001100002000130000200003000020000500002000030000200003000020001700002000030000200003000020000b00002000030000200003000020000700002000050000200003000020001f00002000030000200003000020000500002000070000200003000020000500002000030000200003000020000d00002000030000200003000020000b000020000500002000030000200005000020000b0000200003000020000500002000110000200003000020002b00002000030000200003000020001300002000070000200003000020000b000020000500002000030000200005000020001f0000200003000020000500002000030000200003000020001100002000170000200003000020000700002000030000200003000020000d00002000050000200003000020000500002000070000200003000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad8 : lower 2050 2306 :=
  blocked 2050 2306 0x500002000070000200003000020000b000020000300002000030000200011000020001d00002000030000200025000020000500002000030000200005000020002b0000200003000020000500002000030000200003000020000500002000030000200003000020001f000020000700002000030000200025000020000500002000030000200005000020000d0000200003000020000500002000030000200003000020000700002000030000200003000020000700002000170000200003000020001100002000050000200003000020000500002000070000200003000020000500002000030000200003000020002f0000200003000020000300002007c9000020001f0000200003000020000d000020000500002000030000200007000020000b000020000300002000050000200025000020000300002006fb000020000700002000030000200029000020000d0000200003000020000b000020000500002000030000200005000020001100002000030000200005000020000300002000030000200007000020001300002000030000200013000020000300002000030000200115000020000500002000030000200005000020000300002000030000200005000020000b0000200003000020000d000020001d0000200003000020000700002000030000200003000020000700002000050000200003000020000b0000200003000020000300002000050000200007000020000300002000110000200003000020000300002000c700002000030000200003000020001f00002000050000200003000020001300002000030000200003000020000500002000030000200003000020001d000020000b0000200003000020000d000020000700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad9 : lower 2306 2562 :=
  blocked 2306 2562 0xd000020000300002001c1000020000500002000030000200005000020000300002000030000200005000020000300002000030000208f2d000020002b00002000030000200011000020000300002000030000200007000020000500002000030000200005000020000b0000200003000020000500002000070000200003000020000d0000200017000020000300002000c100002000290000200003000020000b00002000050000200003000020002f000020001300002000030000200005000020000d000020000300002000250000200003000020000300002000610000200007000020000300002008e9000020000500002000030000200017000020000300002000030000200005000020000b0000200003000020001f00002000030000200003000020000700002000030000200003000020001d00002000050000200003000020000b00002000070000200003000020000500002000030000200003000020002900002000030000200003000020001300002000030000200003000020001d000020000500002000030000200007000020000300002000030000200005000020000300002000030000203f6500002000070000200003000020030500002000030000200003000020004900002000050000200003000020000500002000170000200003000020000500002000110000200003000020000700002000030000200003000020000d00002000030000200003000020006d000020000500002000030000200005000020000300002000030000200005000020000300002000030000200011000020000d00002000030000200017000020000b000020000300002000070000200005000020000300002000050000200003000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad10 : lower 2562 2818 :=
  blocked 2562 2818 0x30000200005000020001d00002000030000200035000020000700002000030000200011000020000300002000030000200101000020000500002000030000200005000020000300002000030000200005000020000b0000200003000020000700002000030000200003000020002f00002000110000200003000020001700002000050000200003000020000b000020001f0000200003000020000500002000030000200003000020000500002000290000200003000020000d00002000030000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020004f000020000b0000200003000020001300002000030000200003000020001f0000200005000020000300002000250000200003000020000300002000050000200003000020000300002000050000200003000020000300002001d300002000070000200003000020000d000020000500002000030000200005000020001100002000030000200005000020000300002000030000200007000020000300002000030000200007000020000b0000200003000020001f00002000050000200003000020001300002000070000200003000020000500002000030000200003000020000b00002000250000200003000020002b00002000030000200003000020000700002000050000200003000020000700002000030000200003000020000500002000130000200003000020001700002000070000200003000020000b00002000030000200003000020000d00002000050000200003000020001d000020000300002000030000200005000020001f0000200003000020000700002000110000200003000020000b00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad11 : lower 2818 3074 :=
  blocked 2818 3074 0x700002000250000200003000020000d000020000500002000030000200005000020000700002000030000200005000020002b000020000300002037ab000020000b00002000030000200011000020000300002000030000200007000020000500002000030000200007000020000d0000200003000020000500002000030000200003000020001f00002000070000200003000020001700002000030000200003000020001f000020000500002000030000200005000020000300002000030000200005000020002900002000030000200007000020001d00002000030000200013000020000b0000200003000020000d00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b000020000300002000030000200007000020000d0000200003000020000700002000050000200003000020001100002000030000200003000020000500002000070000200003000020001d000020000300002000030000200025000020001700002000030000204d0500002000050000200003000020002900002000030000200003000020000500002000030000200003000020000d00002000030000200003000020000b00002000070000200003000020000d00002000050000200003000020002b000020000300002000030000200005000020000d00002000030000200013000020002f0000200003000020000700002000030000200003000020000b00002000050000200003000020000500002000070000200003000020000500002000030000200003000020001100002000030000200003000020001f00002000130000200003000020000b000020000500002000030000200007000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad12 : lower 3074 3330 :=
  blocked 3074 3330 0x30000200003000020000500002000030000200003000020000b000020001f0000200003000020001100002000070000200003000020001d00002000050000200003000020000500002000030000200003000020000500002000250000200003000020000b00002000130000200003000020000700002000110000200003000020001d000020000500002000030000200005000020000700002000030000200005000020000d00002000030000200c9100002000030000200003000020000b0000200003000020000300002000110000200005000020000300002000070000200029000020000300002000050000200035000020000300002001b700002000070000200003000020000b00002000030000200003000020000700002000050000200003000020000d00002000030000200003000020000500002000030000200003000020000700002000170000200003000020001f00002000030000200003000020000b000020000500002000030000200005000020000b00002000030000200005000020001300002000030000200013000020000300002000030000200007000020001d00002000030000200007000020000500002000030000200017000020002f0000200003000020000500002000070000200003000020002b00002000030000200003000020000d000020001f00002000030000200035000020000500002000030000200005000020000300002000030000200005000020000b00002000030000200011000020000d0000200003000020001d00002000070000200003000020001300002000050000200003000020000b0000200003000020000300002000050000200003000020000300002000070000200011000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad13 : lower 3330 3586 :=
  blocked 3330 3586 0x30000200007000020000300002000030000200007000020000500002000030000200005000020002b0000200003000020000500002000070000200003000020004300002000030000200003000020000b00002000350000200003000020009d00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000500002000030000200003000020000d00002000070000200003000020000b000020000500002000030000200005000020000b00002000030000200005000020001f00002000030000200007000020000d0000200003000020000700002000030000200003000020000b00002000050000200003000020003b0000200007000020000300002000050000200017000020000300002000050000200003000020000300002000c5000020000300002000030000200007000020000500002000030000200007000020000300002000030000200005000020000b0000200003000020001300002000070000200003000020000d000020002f0000200003000020001700002000050000200003000020000b000020000d0000200003000020000500002000030000200003000020000700002000030000200003000020002900002000130000200003000020002b00002000050000200003000020000500002000030000200003000020000500002000110000200003000020001f000020000b000020000300002000070000200003000020000300002000070000200005000020000300002000050000200003000020000300002000050000200007000020000300002000110000200003000020000300002000ef000020000d0000200003000020002f00002000050000200003000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad14 : lower 3586 3842 :=
  blocked 3586 3842 0x17000020000b00002000030000200005000020000300002000030000200007000020002b0000200003000020000d00002000030000200003000020000b000020000500002000030000200025000020000d0000200003000020000500002000030000200003000020001d00002000030000200003000020000700002000110000200003000020000700002000050000200003000020001300002000030000200003000020000500002000070000200003000020002b00002000030000200003000020003500002000030000200003000020000d00002000050000200003000020000b00002000170000200003000020000500002000130000200003000020001300002000250000200003000020001700002000070000200003000020015b00002000050000200003000020003d000020000300002000030000200005000020002f00002000030000200007000020000b00002000030000200007000020000300002000030000200833000020000500002000030000200005000020000700002000030000200005000020001d0000200003000020000d0000200003000020000300002000c7000020000300002000030000200013000020000500002000030000200007000020000300002000030000200005000020000d000020000300002000290000200007000020000300002001b1000020000b0000200003000020003b00002000050000200003000020000500002000130000200003000020000500002000030000200003000020000700002000030000200003000020003d0000200017000020000300002bd28f00002000050000200003000020000d000020003b00002000030000200005000020000300002000030000200025000020001100002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad15 : lower 3842 4098 :=
  blocked 3842 4098 0x110000200003000020006d00002000030000200003000020003d00002000050000200003000020000700002000030000200003000020000500002000030000200003000020000d000020000700002000030000200011000020001f0000200003000020000d000020000500002000030000200005000020000300002000030000200005000020000d00002000030000200007000020000b00002000030000200025000020001d0000200003000020001100002000050000200003000020000500002000030000200003000020000500002000030000200003000020001300002000030000200003000020000700002000030000200003000020000700002000050000200003000020000d00002000030000200003000020000500002000070000200003000020001700002000290000200003000020001d000020000b00002000030000200013000020000500002000030000200011000020002500002000030000200005000020003b0000200003000020000b00002000030000200003000020006500002000070000200003000020001f00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000700002000030000200003000020000700002000030000200003000020046300002000050000200003000020002f000020000700002000030000200005000020001100002000030000200ffd000020000d0000200003000020000b00002000030000200003000020000700002000050000200003000020000700002000350000200003000020000500002000030000200003000020001100002000070000200003000020001300002000030000200003000020000b0000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad16 : lower 4098 4354 :=
  blocked 4098 4354 0x30000200013000020000300002000030000200005000020002b00002000030000200007000020000300002000030000200007000020003d0000200003000020118300002000050000200003000020001d00002000070000200003000020000500002000130000200003000020001f000020003b0000200003000020000d000020000b0000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020000b00002000070000200003000020010f000020000300002000030000200011000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020001f0000200003000020000b0000200003000020000300002000130000200005000020000300002000050000200003000020000300002000050000200029000020000300002241a900002000030000200003000020000b000020000300002000030000200007000020000500002000030000200005000020000d0000200003000020000500002000070000200003000020003b00002000350000200003000020002f00002000250000200003000020000b00002000050000200003000020002b000020000b0000200003000020000500002000170000200003000020034700002000030000200003000020000b00002000070000200003000020000b000020000500002000030000200029000020000300002000030000200005000020000300002000030000200007000020000300002000030000200007000020000d00002000030000200017000020000500002000030000200005000020000700002000030000200005000020000b00002000030000201dd700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad17 : lower 4354 4610 :=
  blocked 4354 4610 0xb00002000110000200003000020000d000020002b00002000030000200067000020000500002000030000200005000020000d00002000030000200005000020000300002000030000200013000020001700002000030000200011000020000700002000030000200049000020000500002000030000200005000020002f00002000030000200005000020001d0000200003000020000700002000030000200003000020000700002000130000200003000020000d000020000500002000030000200017000020000700002000030000200005000020000300002000030000203cbf000020000300002000030000200071000020000d00002000030000200007000020000500002000030000200007000020000b000020000300002000050000200003000020000300002000430000200007000020000300002000df00002000030000200003000020000b00002000050000200003000020001100002000290000200003000020000500002000030000200003000020000700002000030000200003000020003d00002000030000200003000020000d000020000500002000030000200005000020001700002000030000200005000020000b0000200003000020002b00002000130000200003000020000700002000030000200003000020000700002000050000200003000020000b00002000030000200003000020000500002000070000200003000020003500002000030000200003000020001700002000030000200003000020002900002000050000200003000020000d000020001d00002000030000200005000020000300002000030000200011000020000b00002000030000200043000020000700002000030000200035000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad18 : lower 4610 4866 :=
  blocked 4610 4866 0x500002000030000200005000020002b0000200003000020000500002000170000200003000020000d00002000250000200003000020001d000020002f00002000030000200007000020000500002000030000200005000020000b0000200003000020000500002000070000200003000020003d000020000300002000030000200fb300002000110000200003000020000b00002000050000200003000020000500002000030000200003000020000500002000030000200003000021199900002000030000200003000020033500002000070000200003000020001100002000050000200003000020000d000020001300002000030000200005000020000b0000200003000020000700002000430000200003000020000700002000030000200003000020002f00002000050000200003000020000b000020000700002000030000200005000020000300002000030000200025000020001d000020000300002000e300002000030000200003000020003500002000050000200003000020000700002000110000200003000020000500002000030000200003000020002500002000070000200003000020000d00002000030000200003000020002b00002000050000200003000020001f000020000300002000030000200005000020000300002000030000200007000020000d00002000030000201bd1000020003b0000200003000020142f00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b000020000300002000030000200029000020000b00002000030000200007000020000500002000030000200005000020001f000020000300002000050000200007000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad19 : lower 4866 5122 :=
  blocked 4866 5122 0x30000200005000020000700002000030000200017000020001300002000030000200013000020000500002000030000200005000020000300002000030000200005000020000b0000200003000020000700002000030000200003000020000d00002000030000200003000020003d00002000050000200003000020000b000020002500002000030000200005000020003d0000200003000020002b000020000d0000200003000020001f00002000030000200003000020000700002000050000200003000020004700002000030000200003000020000500002000070000200003000020002f000020000b0000200003000020000700002000030000200003000020001d00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000500002000130000200003000020000d000020000700002000030000200281000020000500002000030000200011000020000d00002000030000200005000020000300002000030000200007000020000300002000030000200007000020000b00002000030000200cf100002000050000200003000020000500002000070000200003000020000500002000030000200003000020000b00002000030000200003000020003b00002000030000200003000020000d00002000050000200003000020000700002000030000200003000020000500002000110000200003000020011b00002000070000200003000020000b000020000d0000200003000020003b00002000050000200003000020004300002000030000200003000020000500002000130000200003000020000700002000030000200003000020000b00002000030000200003000020001f00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad20 : lower 5122 5378 :=
  blocked 5122 5378 0x13000020000500002000030000200029000020000700002000030000200005000020001f00002000030000200017000020000b000020000300002000350000200003000020000300002000070000200005000020000300002000070000200013000020000300002000050000200003000020000300002000490000200007000020000300002006a300002000110000200003000020000d00002000050000200003000020002f000020000300002000030000200005000020000300002000030000200007000020000300002000030000200043000020000b0000200003000020001100002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000170000200003000020001300002000030000200003000020000700002000050000200003000020003b000020001d0000200003000020000500002000070000200003000020000d00002000030000200003000020000b00002000030000200003000020000d000020000500002000030000200017000020001100002000030000200005000020000d0000200003000020000500002000290000200003000020000b00002000070000200003000020017f00002000050000200003000020001d000020000300002000030000200005000020004700002000030000200007000020001f0000200003000020000700002000030000200003000020000b00002000050000200003000020000d00002000070000200003000020000500002000030000200003000020001300002000030000200003000020002500002000350000200003000020000b000020000500002000030000200007000020001700002000030000200005000020002f00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad21 : lower 5378 5634 :=
  blocked 5378 5634 0x2b0000200003000020000d00002000110000200003000020001f00002000070000200003000020002900002000050000200003000020001f000020004700002000030000200005000020000d0000200003000020000b000020001d0000200003000020000700002000030000200003000020002500002000050000200003000020000500002000070000200003000020000500002000030000200003000020001d00002000130000200003000020000b000020004300002000030000200007000020000500002000030000200007000020001f0000200003000020000500002000170000200003000020001d00002000070000200003000020000b0000200003000020000300002000170000200005000020000300002000050000200003000020000300002000050000200025000020000300002000070000200003000020000300002000bf000020000300002000030000200017000020000500002000030000200011000020000b000020000300002000050000200003000020000300002710ff00002000030000200003000020000d00002000030000200003000020000700002000050000200003000020002b000020003500002000030000200005000020000700002000030000200013000020000d0000200003000020003d00002000030000200003000020001f000020000500002000030000200005000020003d00002000030000200005000020000b0000200003000020005300002000030000200003000021708700002000070000200003000020003b00002000050000200003000020000b0000200003000020000300002000050000200003000020000300002000110000200003000020000300002000070000200003000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad22 : lower 5634 5890 :=
  blocked 5634 5890 0x3000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020007100002000030000200003000020000b00002000030000200003000020058f000020000500002000030000200005000020000300002000030000200005000020000300002000030000200025000020000d0000200003000020001300002000070000200003000020000b000020000500002000030000200005000020000b0000200003000020000500002000030000200003000020002500002000030000200003000020000700002000030000200003000020000b000020000500002000030000200005000020000700002000030000200005000020000300002000030000200005000020003500002000030000200017000020001d00002000030000200049000020000500002000030000200007000020000d00002000030000200005000020000b0000200003000020000500002000070000200003000020001d00002000030000200003000020000700002000050000200003000020000b000020001100002000030000200005000020003b0000200003000020000700002000030000200003000020001d00002000030000200003000020000d000020000500002000030000200005000020002900002000030000200005000020000300002000030000200005000020000b00002000030000200007000020000d000020000300002000070000200005000020000300002000350000200003000020000300002000050000200007000020000300002000110000200003000020000300002008210000200003000020000300002000b300002000050000200003000020000500002000030000200003000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad23 : lower 5890 6146 :=
  blocked 5890 6146 0x500002000030000200003000020000700002000110000200003000020001300002000030000200003000020000b000020000500002000030000200005000020001d00002000030000200005000020000300002000030000200029000020001f00002000030000200011000020000300002000030000200007000020000500002000030000200005000020000300002000030000200005000020000700002000030000200017000020003b00002000030000200095000020000d0000200003000020001100002000050000200003000020000b00002000490000200003000020000500002000030000200003000020001700002000030000200003000020445300002000070000200003000020004f00002000050000200003000020002500002000030000200003000020000500002000130000200003000020000d000020000b0000200003000020000700002000030000200003000020000d000020000500002000030000200011000020000700002000030000200005000020000d0000200003000020003500002000030000200003000020001f00002000030000200003000020002b000020000500002000030000200007000020002f0000200003000020000500002000430000200003000020003b00002000070000200003000020000d000020000b0000200003000020001300002000050000200003000020000d00002000030000200003000020000500002000110000200003000020000700002000030000200003000020006b000020001f0000200003000020003d000020000500002000030000200017000020001300002000030000200005000020000300002000030000200011000020000300002000030000200047000020002b00002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad24 : lower 6146 6402 :=
  blocked 6146 6402 0x2500002000030000200007000020000500002000030000200007000020000300002000030000200005000020000d000020000300002002a500002000070000200003000020001100002000170000200003000020001f000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020000b000020000300002002d700002000110000200003000020002900002000050000200003000020000d00002000030000200003000020000500002000030000200003000020004700002000030000200003000020003b00002000030000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020001300002000030000200003000020003d000020000b0000200003000020002f00002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000030000200003000020000d00002000070000200003000020001300002000050000200003000020004f000020001100002000030000200005000020001700002000030000200007000020000d0000200003000020000700002000030000200003000020001700002000050000200003000020000500002000070000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000290000200003000020001700002000050000200003000020000700002000250000200003000020000500002000030000200003000020001f00002000070000200003000020000d000020003d0000200003000020002f000020000500002000030000200005000020000b000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad25 : lower 6402 6658 :=
  blocked 6402 6658 0x3000020000500002000030000200003000020003d000020001100002000030000200007000020001d0000200003000020682d00002000050000200003000020001300002000070000200003000020000500002000250000200003000020000b000020000d00002000030000200011000020000b0000200003000020000700002000050000200003000020000700002000030000200003000020000500002000130000200003000020000b00002000070000200003000020001d000020000300002000030000200011000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020004f0000200003000020000b00002000030000200003000020007100002000050000200003000020001f000020000d00002000030000200005000020002f000020000300002007ed000020003d0000200003000020000b00002000030000200003000020000700002000050000200003000020001100002000170000200003000020000500002000070000200003000020004300002000490000200003000020002b00002000030000200003000020000d000020000500002000030000200005000020000b0000200003000020000500002000030000200003000020003b000020001d0000200003000020001700002000070000200003000020000b00002000050000200003000020000500002000030000200003000020000500002000110000200003000020002f000020002900002000030000200007000020003b000020000300002001e7000020000500002000030000200005000020000700002000030000200005000020000b0000200003000020000d000020002b0000200003000020001300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad26 : lower 6658 6914 :=
  blocked 6658 6914 0x1f000020000300002000030000200017000020000500002000030000200043000020000300002000030000200005000020003d0000200003000020005300002000470000200003000020000b00002000070000200003000020000d000020000500002000030000200005000020000300002000030000200005000020000300002000030000200013000020000300002000030000200007000020000d0000200003000020002900002000050000200003000020000500002000070000200003000020000500002000030000200003000020002900002000030000200003000020003b000020001300002000030000200011000020000500002000030000200007000020000b0000200003000020000500002000030000200003000020000d00002000070000200003000020023900002000030000200003000020000b000020000500002000030000200005000020000300002000030000200005000020000d0000200003000020000700002000430000200003000020055100002000030000200003000020001d00002000050000200003000020002b000020001100002000030000200005000020000b0000200003000020001700002000030000200003000020000700002000350000200003000020000700002000050000200003000020000b00002000030000200003000020000500002000070000200003000020000d000020001300002000030000200013000020000300002000030000200025000020000500002000030000200005000020000300002000030000200005000020002900002000030000200011000020000b0000200003000020019100002000070000200003000020003b000020000500002000030000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad27 : lower 6914 7170 :=
  blocked 6914 7170 0x4300002000030000200005000020000d00002000030000200013000020001100002000030000200017000020000300002000030000200007000020000500002000030000200025000020000b0000200003000020000500002000070000200003000020000500002000030000200003000020001100002000030000200003000020000b00002000050000200003000020000d00002000030000200003000020000500002000030000200003000020001f000020002f00002000030000200029000020000700002000030000200013000020000500002000030000200049000020000300002000030000200005000020000b0000200003000020000700002000250000200003000020000700002000170000200003000020000b00002000050000200003000020000b000020000700002000030000200005000020000300002000030000200005000020001f0000200003000020000d000020004f0000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020002b00002000070000200003000020002f0000200003000020000300002000ad000020000500002000030000200005000020001d0000200003000020000500002000030000200003000020000700002000030000200003000020001300002000030000200003000020009500002000050000200003000020000500002000030000200003000020000500002000110000200003000020000b000020000300002000030000200035000020000b0000200003000020000700002000050000200003000020001d000020000d0000200003000020000500002000070000200003000020000b0000200003000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad28 : lower 7170 7426 :=
  blocked 7170 7426 0x3000020000d000020002900002000030000200007000020000500002000030000200005000020001f00002000030000200005000020000b00002000030000200007000020000d0000200003000020001100002000130000200003000020005300002000050000200003000020000b000020002f00002000030000200005000020004900002000030000200005000020003500002000030000200025000020001100002000030000200007000020000500002000030000200005000020000300002000030000200005000020000700002000030000200029000020000b0000200003000020000d000020000300002000030000200011000020000500002000030000200005000020000d0000200003000020000500002000470000200003000020001d00002000030000200003000020004300002000070000200003000020001f00002000050000200003000020001700002000250000200003000020000500002000030000200003000020001d000020001300002000030000200007000020000b0000200003000020000d00002000050000200003000020003500002000070000200003000020000500002000030000200003000020000b000020000300002000030000200025000020000d00002000030000200007000020000500002000030000200007000020000300002000030000200005000020001f0000200003000020003500002000070000200003000020000b00002000030000200003000020006b00002000050000200003000020001300002000170000200003000020000500002000030000200003000020000700002000030000200003000020000b000020002b0000200003000020000d00002000050000200003000020004700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad29 : lower 7426 7682 :=
  blocked 7426 7682 0x500002000070000200003000020000500002000030000200003000020001f000020000b0000200003000020004f000020002f0000200003000020000d00002000050000200003000020000700002000030000200003000020000500002000030000200003000020002b000020000700002000030000200011000020000d0000200003000020001d0000200005000020000300002000050000200013000020000300002000050000200017000020000300002000070000200003000020000300002000df000020000b0000200003000020004700002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000030000200003000020000700002000430000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020007f00002000030000200003000020001300002000030000200003000020003500002000050000200003000020001100002000030000200003000020000500002000030000200003000020004900002000030000200003000020000b00002000070000200003000029142d00002000050000200003000020000d000020000300002000030000200005000020003b0000200003000020000700002000030000200003000020000700002000030000200003000020000b00002000050000200003000020001f00002000070000200003000020000500002000110000200003000020001700002000030000200003000020001d00002000030000200003000020000b000020000500002000030000200007000020002b00002000030000200005000020000300002000030000200011000020000700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad30 : lower 7682 7938 :=
  blocked 7682 7938 0x30000200003000020004f00002000070000200003000020029300002000050000200003000020005900002000030000200003000020000500002000290000200003000020000b00002000030000200003000020000700002000030000200003000020003500002000050000200003000020000d00002000070000200003000020000500002000030000200003000020000d00002000030000200003000020000b000020001100002000030000200007000020000500002000030000200007000020001d0000200003000020000500002000030000200003000020002f00002000070000200003000020000b00002000030000200003000020001100002000050000200003000020002900002000030000200003000020000500002000030000200003000020000700002000030000200003000020000d00002000490000200003000020002500002000050000200003000020001d000020000b00002000030000200005000020000300002000030000200005000020000d0000200003000020002b000020001f00002000030000200007000020000500002000030000200013000020001100002000030000200005000020000700002000030000200089000020000300002000030000203ec500002000170000200003000020003d000020000500002000030000200005000020004700002000030000200005000020000b0000200003000020003b00002000030000200003000020000d00002000070000200003000020025f00002000050000200003000020000b000020000d00002000030000200005000020000300002000030000200007000020002b0000200003000020000700002000030000200003000020002f0000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad31 : lower 7938 8194 :=
  blocked 7938 8194 0x3000020000500002000130000200003000020000500002000070000200003000020001d000020000d0000200003000020000b00002000030000200003000020e537000020000500002000030000200005000020002900002000030000200005000020001f0000200003000020001d00002000030000200003000020001100002000070000200003000020004f00002000050000200003000020002f000020000b0000200003000020000500002000030000200003000020001700002000030000200003000020000700002000030000200003000020000b00002000050000200003000020000500002000070000200003000020000500002000030000200003000020008b00002000030000200003000020003b000020000300002000030000200029000020000500002000030000200007000020000300002000030000200005000020000b000020000300002000250000200007000020000300002000c700002000530000200003000020000d00002000050000200003000020000b000020000300002000030000200005000020001d00002000030000200007000020001700002000030000200047000020000d0000200003000020006d000020000500002000030000200005000020000300002000030000200005000020003500002000030000200013000020000b00002000030000200007000020003d00002000030000200007000020000500002000030000200017000020004f0000200003000020000500002000070000200003000020000d000020001f000020000300002377e3000020001300002000030000200049000020000500002000030000200005000020000300002000030000200005000020000d0000200003000020001100002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad32 : lower 8194 8450 :=
  blocked 8194 8450 0x700002000030000200003000020000b00002000170000200003000020000b00002000050000200003000020000500002000030000200003000020000500002000030000200003000020153700002000130000200003000020002f000020000d0000200003000020000700002000050000200003000020001f0000200025000020000300002000050000200007000020000300002000050000200003000020000300002000530000200011000020000300002003cb00002000050000200003000020000b00002000030000200003000020000500002000030000200003000020000d000020003d0000200003000020001d000020000700002000030000200011000020000500002000030000200013000020001f00002000030000200005000020000d00002000030000200007000020000b00002000030000200007000020003500002000030000243bad00002000050000200003000020000500002000070000200003000020000500002000130000200003000020002b0000200003000020000300002000c100002000030000200003000020000700002000050000200003000020000700002000110000200003000020000500002000030000200003000020000b000020000700002000030000200133000020000b0000200003000020001700002000050000200003000020002500002000490000200003000020000500002000030000200003000020000700002000030000200003000020a3c7000020000300002000030000200013000020000500002000030000200005000020000300002000030000200005000020002b00002000030000200011000020001d0000200003000020000d000020003b00002000030000200007000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad33 : lower 8450 8706 :=
  blocked 8450 8706 0x50000200003000020000700002000030000200003000020000500002000030000200003000020000500002000070000200003000020001300002000030000200003000020009700002000050000200003000020000d000020000300002000030000200005000020000300002000030000200007000020000b0000200003000020001100002000290000200003000029abc100002000050000200003000020000500002000350000200003000020000500002000590000200003000020000500002000030000200003000020000700002000250000200003000020000700002000050000200003000020004f00002000030000200003000020000500002000070000200003000020000b00002000030000200003000020000d000020000b0000200003000020001f00002000050000200003000020000500002000170000200003000020000500002000030000200003000020000b000020000d0000200003000020001700002000070000200003000020002b000020000500002000030000200011000020005300002000030000200005000020000300002000030000200007000020000300002000030000200007000020001300002000030000200013000020000500002000030000200005000020000700002000030000200005000020000300002000030000200043000020002f0000200003000020000b00002000030000200003000020001d000020000500002000030000200007000020000d0000200003000020000500002000110000200003000020003d000020000700002000030000200025000020002b0000200003000020000b000020000500002000030000200005000020000b00002000030000200005000020004f000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad34 : lower 8706 8962 :=
  blocked 8706 8962 0x30000200011000020000d0000200003000020000700002000030000200003000020001700002000050000200003000020000500002000070000200003000020000500002000030000200003000020000b000020004f00002000030000200011000020000b00002000030000200025000020000500002000030000200007000020003b00002000030000200005000020001d0000200003000020000b00002000070000200003000020000d000020001100002000030000200251000020000500002000030000200053000020000d0000200003000020000500002000130000200003000020000700002000030000200003000020000b00002000030000200003000020001100002000050000200003000020003500002000030000200003000020000500002000250000200003000020001700002000030000200003000020000b0000200003000020000300002000070000200005000020000300002000050000200003000020000300002000050000200007000020000300002000170000200003000020000300002000a7000020000d0000200003000020001300002000050000200003000020003b000020000b0000200003000020000500002000030000200003000020005900002000430000200003000020001f00002000070000200003000020000b00002000050000200003000020000500002000130000200003000020000500002000030000200003000020000d00002000030000200003000020000700002000030000200003000020000d000020000500002000030000200005000020000700002000030000200005000020000b00002000030000200011000020001700002000030000200029000020001f0000200003000020000700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad35 : lower 8962 9218 :=
  blocked 8962 9218 0xd00002000050000200003000020003d00002000030000200003000020000500002000030000200003000020009d00002000110000200003000020001d00002000070000200003000020002b00002000050000200003000020000500002000430000200003000020000500002000030000200003000020003500002000590000200003000020000700002000030000200003000020001f00002000050000200003000020000500002000070000200003000020000500002000290000200003000020000d00002000030000200003000020006b000020001700002000030000200007000020000500002000030000200007000020000b00002000030000200005000020000d000020000300002002b300002000070000200003000020003d00002000130000200003000020000b000020000500002000030000200005000020003d00002000030000200005000020001f00002000030000200007000020001d0000200003000020002b000020002f000020000300002000a300002000050000200003000020000d000020000300002000030000200005000020000b0000200003000020000d00002000530000200003000020000700002000030000200003000020000700002000050000200003000020000b00002000030000200003000020000500002000070000200003000020001d0000200047000020000300002000e50000200003000020000300002086cf000020000500002000030000200005000020000300002000030000200005000020001100002000030000200059000020000b0000200003000020000d00002000070000200003000020002f000020000500002000030000200005000020000300002000030000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad36 : lower 9218 9474 :=
  blocked 9218 9474 0x30000200003000020001100002000030000200003000020000700002000030000200003000020000700002000050000200003000020000d000020000b0000200003000020000500002000070000200003000020000d00002000030000200003000020001100002000030000200003000020000b00002000050000200003000020000500002000030000200003000020000500002000030000200003000020006100002000170000200003000020005300002000070000200003000020001d000020000500002000030000200005000020002900002000030000200005000020000b0000200003000020005300002000030000200003000020000700002000030000200003000020001100002000050000200003000020000b000020000700002000030000200005000020002f000020000300002001e7000020000d0000200003000020001f00002000030000200003000020000700002000050000200003000020000700002000130000200003000020000500002000030000200003000020014b00002000070000200003000020004300002000030000200003000020002900002000050000200003000020004700002000110000200003000020000500002000030000200003000020000700002000250000200003000020000d0000200003000020000300002012b5000020000500002000030000200049000020000d00002000030000200005000020003b0000200003000020002f000020000300002000030000200013000020000b0000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020000b0000200003000020000300002000170000200003000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad37 : lower 9474 9730 :=
  blocked 9474 9730 0x30000200047000020000500002000030000200005000020000300002000030000200005000020000b0000200003000020000700002000110000200003000020001f0000200059000020000300002119ad00002000050000200003000020000b000020000300002000030000200005000020001700002000030000201051000020000300002000030000200011000020001300002000030000200007000020000500002000030000200005000020000d00002000030000200005000020000700002000030000200095000020000b000020000300002002e7000020001f000020000300002000170000200005000020000300002000050000200003000020000300002000050000200003000020000300002b15c5000020003b0000200003000020002500002000070000200003000020000d000020000500002000030000200005000020001d0000200003000020000500002000350000200003000020002b000020000300002000030000200007000020000b0000200003000020003d00002000050000200003000020001100002000070000200003000020000500002000490000200003000020000b00002000130000200003000020002900002000030000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020000d00002000070000200003000020005900002000030000200003000020001f000020000500002000030000200005000020002500002000030000200005000020000d0000200003000020000700002000030000200003000020000b00002000030000200003000020003500002000050000200003000020001300002000030000200003000020000500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad38 : lower 9730 9986 :=
  blocked 9730 9986 0x5000020004300002000030000200011000020000b0000200003000020015b000020000d000020000300002000070000200005000020000300002000070000200017000020000300002000050000200025000020000300002001df00002000070000200003000020003d000020000300002000030000200013000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020002f00002000030000200017000020000b0000200003000020000d000020000500002000030000200005000020001300002000030000200005000020000d0000200003000020000b00002000030000200003000020000700002000290000200003000020000700002000050000200003000020000500002000470000200003000020000500002000070000200003000020bc1d00002000030000200003000020003b00002000030000200003000020002b00002000050000200003000020000d00002000030000200003000020000500002000030000200003000020000d000020001f0000200003000020000b00002000070000200003000021268b00002000050000200003000020000500002000110000200003000020000500002000030000200003000020002900002000610000200003000020000700002000030000200003000020000b000020000500002000030000200005000020000700002000030000200005000020001d0000200003000020000500002000030000200003000020000d000020002b0000200003000020000b00002000050000200003000020000700002000030000200003000020000500002000030000200003000020001100002000070000200003000020346d000020002500002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad39 : lower 9986 10242 :=
  blocked 9986 10242 0x70000200003000020001d00002000050000200003000020000d00002000350000200003000020000500002000030000200003000020000b00002000110000200003000020000700002000030000200003000020003b000020000500002000030000200065000020000700002000030000200005000020000300002000030000200017000020003d0000200003000020001100002000030000200003000020000700002000050000200003000020000700002000030000200003000020000500002000030000200003000020006700002000070000200003000020000b000020000300002000030000200049000020000500002000030000200005000020000300002000030000200005000020000300002000030000200007000020000d00002000030000200035000020001d00002000030000200043000020000500002000030000200005000020000b000020000300002000050000200003000020000300002000050000200017000020000300002000070000200003000020000300002000070000200005000020000300002000110000200003000020000300002000050000200007000020000300002001f300002000030000200003000020001d000020000300002000030000200059000020000500002000030000200013000020000d00002000030000200005000020000b000020000300002005ab00002000030000200003000020004f00002000070000200003000020002500002000050000200003000020000b000020002b0000200003000020000500002000110000200003000020000700002000030000200003000020000700002000490000200003000020000d0000200005000020000300002000610000200007000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad40 : lower 10242 10498 :=
  blocked 10242 10498 0x3000020000500002000070000200003000020001100002000030000200003000020000b000020002f0000200003000020002b00002000050000200003000020002500002000130000200003000020000500002000030000200003000020001f00002000030000200003000020000d00002000070000200003000020001f000020000500002000030000200035000020000b0000200003000020000500002000030000200003000020000700002000030000200003000020000700002000110000200003000020000b00002000050000200003000020001d00002000070000200003000020000500002000650000200003000020003500002000250000200003000020001300002000030000200003000020000d000020000500002000030000200007000020006100002000030000200005000020000b0000200003000020000500002000070000200003000020002b000020000d0000200003000020001700002000050000200003000020000b000020004f0000200003000020000500002000030000200003000020000700002000030000200003000020001f00002000030000200003000020001700002000050000200003000020000500002000110000200003000020000500002000030000200003000020000d000020000b00002000030000200007000020000300002000030000200007000020000500002000030000200029000020000300002000030000200005000020000700002000030000200013000020002b0000200003000020001f00002000030000200003000020001d00002000050000200003000020001f000020000300002000030000200005000020000300002000030000200025000020000300002000030000200b1100002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad41 : lower 10498 10754 :=
  blocked 10498 10754 0xb000020000d0000200003000020000b000020000500002000030000200017000020000300002000030000200005000020000300002000030000200be100002000110000200003000020000700002000470000200003000020000700002000050000200003000020000500002000030000200003000020000500002000070000200003000020000d00002000130000200003000020001100002000030000200003000020000d00002000050000200003000020000b000020003b00002000030000200005000020000d0000200003000020002f00002000030000200003000020279b000020000700002000030000200011000020000500002000030000200005000020001700002000030000200005000020001d00002000030000200007000020000b0000200003000020000700002000030000200003000020035900002000050000200003000020000d000020000700002000030000200005000020000300002000030000200067000020000300002000030000200017000020000300002000030000200007000020000500002000030000200007000020000300002000030000200005000020001300002000030000200047000020000700002000030000200061000020000b0000200003000020003d00002000050000200003000020003b000020000300002000030000200005000020003d0000200003000020000700002000350000200003000020000d000020005300002000030000200029000020000500002000030000200005000020000300002000030000200005000020001100002000030000200043000020000d00002000030000200007000020001700002000030000200007000020000500002000030000200005000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad42 : lower 10754 11010 :=
  blocked 10754 11010 0x650000200003000020000500002000030000200003000020001100002000070000200003000020002b000020001d0000200003000020000700002000050000200003000020004f000020000300002000030000200005000020000300002000030000200007000020000b0000200003000020001300002000610000200003000020052f00002000050000200003000020002f000020000300002000030000200005000020001f0000200003000020000500002000030000200003000020000d000020001100002000030000200007000020000500002000030000200043000020003d0000200003000020000500002000070000200003000020000b000020000d00002000030000200bf5000020000b0000200003000020001100002000050000200003000020000500002000030000200003000020000500002000030000200003000020000b00002000490000200003000020005300002000070000200003000020349d0000200005000020000300002000050000200003000020000300002000050000200003000020000300002000130000200003000020000300002000070000200025000020000300002000c7000020000500002000030000200005000020000700002000030000200005000020004f0000200003000020001f000020001d0000200003000020000b000020001300002000030000200065000020000500002000030000200007000020000300002000030000200005000020002b0000200003000020001d00002000070000200003000020002900002000030000200003000020000d000020000500002000030000200005000020000b00002000030000200005000020002f00002000030000200007000020001f000020000300002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad43 : lower 11010 11266 :=
  blocked 11010 11266 0x3000020000700002000030000200003000020002900002000050000200003000020000500002000070000200003000020000500002000030000200003000020000b00002000110000200003000020002f000020000b00002000030000200067000020000500002000030000200007000020000d0000200003000020000500002000030000200003000020000b00002000070000200003000020001100002000170000200003000020004300002000050000200003000020001300002000430000200003000020000500002000350000200003000020000700002000030000200003000020000b00002000030000200003000020000d00002000050000200003000020000500002000030000200003000020000500002000130000200003000020001300002000470000200003000020000b000020000d00002000030000200007000020000500002000030000200005000020001f0000200003000020000500002000070000200003000020438d00002000030000200003000020285b00002000290000200003000020001d000020000500002000030000200011000020000b0000200003000020000500002000030000200003000020000d00002000030000200003000020009d00002000070000200003000020000b000020000500002000030000200005000020000300002000030000200005000020000d00002000030000200007000020000300002000030000200007000020002b0000200003000020001700002000050000200003000020003d000020000700002000030000200005000020000b0000200003000020002900002000030000200003000020004900002000670000200003000020001700002000050000200003000020000700002 (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem bad44 : lower 11266 11443 :=
  blocked 11266 11443 0x20001100002000030000200007000020000500002000030000200007000020000b0000200003000020000500002000030000200003000020001300002000070000200003000020006500002000030000200003000020000b00002000050000200003000020000d000020000300002000030000200005000020000300002000030000200007000020003b00002000030000202fab00002000130000200003000020001f000020000500002000030000200053000020000300002000030000200005000020000b0000200003000020002500002000290000200003000020000700002000030000200003000020000700002000050000200003000020000b000020001100002000030000200005000020000700002000030000200c0b000020002f0000200003000020000d0000200003000020000300002001bb000020000500002000030000200005000020002b0000200003000020000500002000590000200003000020003d000020000b0000200003000020001700002000070000200003000020006d00002000050000200003000020001d00002000030000200003000020000500002000030000200003000020003b000020001300002 (by decide +kernel)

private theorem all_lower : lower 2 11443 :=
  (paired (paired (paired (paired (paired bad0 bad1) (paired bad2 (paired bad3 bad4))) (paired (paired bad5 (paired bad6 bad7)) (paired bad8 (paired bad9 bad10)))) (paired (paired (paired bad11 bad12) (paired bad13 (paired bad14 bad15))) (paired (paired bad16 (paired bad17 bad18)) (paired bad19 (paired bad20 bad21))))) (paired (paired (paired (paired bad22 bad23) (paired bad24 (paired bad25 bad26))) (paired (paired bad27 (paired bad28 bad29)) (paired bad30 (paired bad31 bad32)))) (paired (paired (paired bad33 (paired bad34 bad35)) (paired bad36 (paired bad37 bad38))) (paired (paired bad39 (paired bad40 bad41)) (paired bad42 (paired bad43 bad44))))))


theorem optimal (t : ℕ) (h : Hit 1000082 t) : 11443 ≤ t := by
  by_contra! ht
  exact all_lower t h.1.two_le ht h

theorem uniform {m : ℕ} (lo : 1000000 < m) (hi : m ≤ 1000300)
    (par : Even m) :
    ∃ t ≤ 11443, Hit m t ∧ m*m < win m t ∧ win m t + 2 < m*m+m := by
  rw [even_iff_two_dvd] at par
  let i := (m-1000002)/2
  have e : 1000002+2*i = m := by unfold i; omega
  obtain ⟨t,ht,h⟩ := all_upper i (by omega) (by unfold i; omega)
  rw [e] at h
  have hp := h.1.two_le
  refine ⟨t,ht,h,?_⟩
  unfold win
  
  omega

end OMA.P_oeis_a002620_R1_H1_R1_H3_R1_H1

open OMA.P_oeis_a002620_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a002620_R1_H1_R1_H3_R1.H1 := by
  intro m lo hi par
  obtain ⟨t,_,h,hl,hu⟩ := uniform lo hi par
  exact ⟨win m t,h.2.1,hl,by omega⟩
