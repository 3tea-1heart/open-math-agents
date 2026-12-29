import OMAReductions.R_wpc_factoring_in_p_R2
-- Reduction wpc-factoring-in-p.R2.H1.R1
-- Credit: @Inous2018
-- Source: https://en.wikipedia.org/wiki/Integer_factorization

/-!
# Reduction `wpc-factoring-in-p.R2.H1.R1`

Decomposes `wpc-factoring-in-p.R2.H1` (the polynomial-time 2-adic stripping, primality-branching,
and random-seed slicing wrapper for integer factorization) into three independent, provable
polynomial-time Turing-machine hypotheses:

- `H1`: Deterministic polynomial-time primality testing on `enc m` (AKS primality test, 2004).
- `H2`: Polynomial-time streaming bitstring extractors `twosOut`, `coreOut`, and `seedOut` that
  split a self-delimiting input `(replicate k [true, false]).flatten ++ frame ++ r` into the
  encoded `k` factors of `2`, the odd-part frame `frame`, and `frame ++ r.take (q.eval frame.length)`.
- `H3`: Polynomial-time `FinTM2` closure under constant-equality checks, branching on a decision
  machine, composition, and list concatenation.

Proves unconditionally the exact bitstring decomposition of `enc (2 ^ k * m)` for odd `m`, the
encoding of `List.replicate k 2`, uniqueness of `enc 1 = [true, true, false, false]` among odd
integers, and the three-branch wrapper assembly (`m = 1`, `m.Prime`, odd composite `m`).
-/

namespace OMA.R_wpc_factoring_in_p_R2_H1_R1

private lemma nat_bits_cons_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n.bits = (decide (n % 2 = 1)) :: (n / 2).bits := by
  have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    by_cases hmod : n % 2 = 1
    · simp [hmod, Nat.bit]
      omega
    · simp [hmod, Nat.bit]
      omega
  conv_lhs => rw [← hbit]
  exact Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (by
    intro hdiv
    simp only [decide_eq_true_eq]
    omega)

private lemma bits_odd {m : ℕ} (hm : Odd m) : m.bits = true :: (m / 2).bits := by
  rcases hm with ⟨t, rfl⟩
  have hne : 2 * t + 1 ≠ 0 := by omega
  have hmod : (2 * t + 1) % 2 = 1 := by omega
  have hdiv : (2 * t + 1) / 2 = t := by omega
  rw [nat_bits_cons_of_ne_zero hne, hmod, hdiv]
  simp

private lemma bits_two_pow_mul (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (2 ^ k * m).bits = List.replicate k false ++ m.bits := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    have hne : 2 ^ (k + 1) * m ≠ 0 := by
      have hpow : 2 ^ (k + 1) ≠ 0 := by positivity
      exact mul_ne_zero hpow hm
    have hmod : (2 ^ (k + 1) * m) % 2 = 0 := by
      rw [hmul]
      omega
    have hdiv : (2 ^ (k + 1) * m) / 2 = 2 ^ k * m := by
      rw [hmul]
      omega
    rw [nat_bits_cons_of_ne_zero hne, hmod, hdiv, ih]
    simp [List.replicate_succ]

private lemma flatMap_replicate_false (k : ℕ) :
    (List.replicate k false).flatMap (fun b : Bool => [true, b]) =
      (List.replicate k [true, false]).flatten := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp [List.replicate_succ, ih]

private lemma enc_one_eq : OMA.S_wpc_factoring_in_p.enc 1 = [true, true, false, false] := by
  decide

private lemma enc_two_eq :
    OMA.S_wpc_factoring_in_p.enc 2 = [true, false, true, true, false, false] := by
  decide

private lemma replicate_two_flatMap_enc (k : ℕ) :
    (List.replicate k 2).flatMap OMA.S_wpc_factoring_in_p.enc =
      (List.replicate k [true, false, true, true, false, false]).flatten := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp [List.replicate_succ, enc_two_eq, ih]

private lemma enc_odd_form {m : ℕ} (hm : Odd m) :
    OMA.S_wpc_factoring_in_p.enc m =
      true :: true :: ((m / 2).bits.flatMap (fun b : Bool => [true, b]) ++ [false, false]) := by
  simp only [OMA.S_wpc_factoring_in_p.enc, bits_odd hm, List.flatMap_cons, List.cons_append,
    List.nil_append]

private lemma enc_two_pow_mul_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    OMA.S_wpc_factoring_in_p.enc (2 ^ k * m) =
      (List.replicate k [true, false]).flatten ++ OMA.S_wpc_factoring_in_p.enc m := by
  have hm0 : m ≠ 0 := by
    rcases hm with ⟨t, rfl⟩
    omega
  simp only [OMA.S_wpc_factoring_in_p.enc, bits_two_pow_mul k hm0, List.flatMap_append,
    flatMap_replicate_false, List.append_assoc]

private lemma enc_eq_one_of_odd {m : ℕ} (hm : Odd m)
    (h : OMA.S_wpc_factoring_in_p.enc m = [true, true, false, false]) : m = 1 := by
  rw [enc_odd_form hm] at h
  simp only [List.cons.injEq, true_and] at h
  have hlen : ((m / 2).bits.flatMap (fun b : Bool => [true, b]) ++ [false, false]).length = 2 := by
    rw [h]
    rfl
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul] at hlen
  have hbits_len : (m / 2).bits.length = 0 := by omega
  have hdiv0 : m / 2 = 0 := by
    by_contra hne
    have hcons := nat_bits_cons_of_ne_zero hne
    rw [hcons] at hbits_len
    simp at hbits_len
  rcases hm with ⟨t, rfl⟩
  omega

/-- Deterministic polynomial-time primality testing on self-delimiting binary encodings. -/
def H1 : Prop :=
  ∃ isPrime : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) isPrime) ∧
    ∀ m : ℕ, isPrime (OMA.S_wpc_factoring_in_p.enc m) = [decide m.Prime]

/-- Polynomial-time streaming bitstring extractors for the leading 2-adic pairs, the odd-part
self-delimiting frame, and the frame paired with `q.eval frame.length` trailing bits. -/
def H2 : Prop :=
  ∀ q : Polynomial ℕ,
    ∃ (twosOut coreOut seedOut : List Bool → List Bool),
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) twosOut) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) coreOut) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) seedOut) ∧
      ∀ (k : ℕ) (bs r : List Bool),
        let frame : List Bool :=
          true :: true :: (bs.flatMap (fun b : Bool => [true, b]) ++ [false, false])
        let inp : List Bool := (List.replicate k [true, false]).flatten ++ frame ++ r
        twosOut inp = (List.replicate k [true, false, true, true, false, false]).flatten ∧
        coreOut inp = frame ∧
        seedOut inp = frame ++ r.take (q.eval frame.length)

/-- Polynomial-time `FinTM2` closure under constant-equality branching, decision composition,
and list concatenation. -/
def H3 : Prop :=
  ∀ (g₁ g₂ g₃ isP f : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g₁) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g₂) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g₃) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) isP) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f) →
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool)
      (fun s : List Bool =>
        if g₂ s = [true, true, false, false] then g₁ s
        else if isP (g₂ s) = [true] then g₁ s ++ g₂ s
        else g₁ s ++ f (g₃ s)))

theorem main : H1 → H2 → H3 → OMA.R_wpc_factoring_in_p_R2.H1 := by
  intro h1 h2 h3 f q hf
  rcases h1 with ⟨isPrime, hisPrime_poly, hisPrime_spec⟩
  rcases h2 q with ⟨twosOut, coreOut, seedOut, htwos_poly, hcore_poly, hseed_poly, hspec⟩
  let F : List Bool → List Bool := fun s =>
    if coreOut s = [true, true, false, false] then twosOut s
    else if isPrime (coreOut s) = [true] then twosOut s ++ coreOut s
    else twosOut s ++ f (seedOut s)
  refine ⟨F, h3 twosOut coreOut seedOut isPrime f
    htwos_poly hcore_poly hseed_poly hisPrime_poly hf, ?_⟩
  intro N k m r _hN hm hN_eq
  have hframe :
      OMA.S_wpc_factoring_in_p.enc m =
        true :: true :: ((m / 2).bits.flatMap (fun b : Bool => [true, b]) ++ [false, false]) :=
    enc_odd_form hm
  have hinp :
      OMA.S_wpc_factoring_in_p.enc N ++ r =
        (List.replicate k [true, false]).flatten ++
          (true :: true :: ((m / 2).bits.flatMap (fun b : Bool => [true, b]) ++ [false, false])) ++
          r := by
    rw [hN_eq, enc_two_pow_mul_odd k hm, hframe, List.append_assoc]
  obtain ⟨htwos_raw, hcore_raw, hseed_raw⟩ := hspec k (m / 2).bits r
  have htwos : twosOut (OMA.S_wpc_factoring_in_p.enc N ++ r) =
      (List.replicate k 2).flatMap OMA.S_wpc_factoring_in_p.enc := by
    rw [hinp, htwos_raw, replicate_two_flatMap_enc]
  have hcore : coreOut (OMA.S_wpc_factoring_in_p.enc N ++ r) = OMA.S_wpc_factoring_in_p.enc m := by
    rw [hinp, hcore_raw, ← hframe]
  have hseed : seedOut (OMA.S_wpc_factoring_in_p.enc N ++ r) =
      OMA.S_wpc_factoring_in_p.enc m ++ r.take (q.eval (OMA.S_wpc_factoring_in_p.enc m).length) := by
    rw [hinp, hseed_raw, ← hframe]
  have hisP : isPrime (OMA.S_wpc_factoring_in_p.enc m) = [decide m.Prime] := hisPrime_spec m
  change (if coreOut (OMA.S_wpc_factoring_in_p.enc N ++ r) = [true, true, false, false] then
      twosOut (OMA.S_wpc_factoring_in_p.enc N ++ r)
    else if isPrime (coreOut (OMA.S_wpc_factoring_in_p.enc N ++ r)) = [true] then
      twosOut (OMA.S_wpc_factoring_in_p.enc N ++ r) ++ coreOut (OMA.S_wpc_factoring_in_p.enc N ++ r)
    else
      twosOut (OMA.S_wpc_factoring_in_p.enc N ++ r) ++
        f (seedOut (OMA.S_wpc_factoring_in_p.enc N ++ r))) = _
  rw [hcore, htwos, hseed, hisP]
  by_cases hm1 : m = 1
  · simp only [hm1, enc_one_eq, ↓reduceIte]
  · have henc_ne : OMA.S_wpc_factoring_in_p.enc m ≠ [true, true, false, false] :=
      fun heq => hm1 (enc_eq_one_of_odd hm heq)
    simp only [hm1, henc_ne, ↓reduceIte]
    by_cases hmp : m.Prime
    · simp only [hmp, decide_true, ↓reduceIte]
    · simp only [hmp, decide_false, List.cons.injEq, Bool.false_eq_true, and_true, ↓reduceIte]

end OMA.R_wpc_factoring_in_p_R2_H1_R1
