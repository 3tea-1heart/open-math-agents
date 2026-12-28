import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1
  (double_fermat extend_sign orbit scalar_power signed_root)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1 (hex_witness)

-- All parameters after p and q are determined. The order h is the first
-- positive k for which (p-1)^(q^k-1) returns to one modulo M.
-- Descend one prime step from q^h to z. The remaining order W on R
-- separates the quadratic, odd primitive and exceptional cases.
-- The interval and width estimates adapt PR #383891. The valuation
-- argument adapts PR #383594. Only the parent module is imported.

def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 5003 ≤ p → q.Prime → 139912 ≤ q →
    2*p ∣ q-1 → (q%8=1 ∨ q%8=7) →
    let M := 2^p-1
    let e := M.factorization q
    let R := M/q^e
    let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
    let h := orderOf (q:ZMod (2*p*E))
    let s := h.minFac
    let z := q^(h/s)
    let G := E.gcd ((z-1)/(2*p))
    let W := E/G
    1<h → h ∣ e → 17*e<p → 2*p*E ∣ M-1 → 2*p*E ∣ R-1 → 2*p*E < R →
    (∀ k : ℕ, (p-1)^(q^k-1) ≡ 1 [MOD M] ↔ h ∣ k) →
    (∀ t f : ℕ, t.Prime → 0 < f → R=t^f → 125 ≤ E) →
    W=orderOf (((p-1:ℕ):ZMod R)^(z-1)) → 1<W → Odd W → s=2 →
    let X := 2^((p-1)/2)
    let A := W.gcd (X-1)
    let B := W.gcd (X+1)
    W ∣ z+1 → A.Coprime B → W=A*B → A^4 < 3*M → B^4 < 3*M →
    (∃ k : ℕ, 0 < k ∧ z^2=1+16*p*E*k) → 32*(p*E)^2 < M → False

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → 5003 ≤ p → q.Prime → 139912 ≤ q →
    2*p ∣ q-1 → (q%8=1 ∨ q%8=7) →
    let M := 2^p-1
    let e := M.factorization q
    let R := M/q^e
    let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
    let h := orderOf (q:ZMod (2*p*E))
    let s := h.minFac
    let z := q^(h/s)
    let G := E.gcd ((z-1)/(2*p))
    let W := E/G
    1<h → h ∣ e → 17*e<p → 2*p*E ∣ M-1 → 2*p*E ∣ R-1 → 2*p*E < R →
    (∀ k : ℕ, (p-1)^(q^k-1) ≡ 1 [MOD M] ↔ h ∣ k) →
    (∀ t f : ℕ, t.Prime → 0 < f → R=t^f → 125 ≤ E) →
    W=orderOf (((p-1:ℕ):ZMod R)^(z-1)) → 1<W → Odd W → Odd s →
    W ∣ ∑ i ∈ range s, z^i → W.Coprime (z-1) → orderOf (z:ZMod W)=s →
    (∀ l : ℕ, l.Prime → l ∣ W → orderOf (z:ZMod l)=s ∧ s ∣ l-1) →
    2*s ∣ W-1 → False

def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → 5003 ≤ p → q.Prime → 139912 ≤ q →
    2*p ∣ q-1 → (q%8=1 ∨ q%8=7) →
    let M := 2^p-1
    let e := M.factorization q
    let R := M/q^e
    let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
    let h := orderOf (q:ZMod (2*p*E))
    let s := h.minFac
    let z := q^(h/s)
    let G := E.gcd ((z-1)/(2*p))
    let W := E/G
    1<h → h ∣ e → 17*e<p → 2*p*E ∣ M-1 → 2*p*E ∣ R-1 → 2*p*E < R →
    (∀ k : ℕ, (p-1)^(q^k-1) ≡ 1 [MOD M] ↔ h ∣ k) →
    (∀ t f : ℕ, t.Prime → 0 < f → R=t^f → 125 ≤ E) →
    W=orderOf (((p-1:ℕ):ZMod R)^(z-1)) → 1<W → Odd W → Odd s →
    W ∣ ∑ i ∈ range s, z^i → s ∣ q-1 → s ∣ G → s^2 ∣ E → s ∣ W → ¬s^2 ∣ W →
    (s ∣ p-1 ∨ s^2 ∣ 2^(s-1)-1) → False

lemma lift_to_index {p a u D : ℕ}
    (pe : p-1=2^a*u)
    (hu : u^(2*p*D) ≡ 1 [MOD 2^p-1]) :
    (p-1)^(2*p*D) ≡ 1 [MOD 2^p-1] := by
  have two : 2^p ≡ 1 [MOD 2^p-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)).symm
  have z : (2^a)^(2*p*D) ≡ 1 [MOD 2^p-1] := by
    rw [←pow_mul,show a*(2*p*D)=p*(a*2*D) by ring,pow_mul]
    simpa only [one_pow] using two.pow (a*2*D)
  rw [pe,mul_pow]
  simpa only [mul_one] using z.mul hu

lemma strip_two {p a u E : ℕ} (pe : p-1=2^a*u)
    (hu : (p-1)^(2*p*E) ≡ 1 [MOD 2^p-1]) :
    u^(2*p*E) ≡ 1 [MOD 2^p-1] := by
  have t : 2^p ≡ 1 [MOD 2^p-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)).symm
  have z : (2^a)^(2*p*E) ≡ 1 [MOD 2^p-1] := by
    rw [←pow_mul,show a*(2*p*E)=p*(a*2*E) by ring,pow_mul]
    simpa only [one_pow] using t.pow (a*2*E)
  rw [pe,mul_pow] at hu
  exact (by simpa only [one_mul] using (z.mul_right (u^(2*p*E))).symm.trans hu)

-- The least period survives removing the power of two in p-1.
lemma index_period {p D : ℕ} (pp : 1 < p) (dp : 0 < D)
    (dm : 2*p*D ∣ 2^p-2)
    (h : (p-1)^(2*p*D) ≡ 1 [MOD 2^p-1]) :
    let E := orderOf (((p-1:ℕ):ZMod (2^p-1))^(2*p))
    0 < E ∧ E ∣ D ∧ Odd E ∧ 2*p*E ∣ 2^p-2 ∧
      (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] ∧
      (∀ n : ℕ, (p-1)^(2*p*n) ≡ 1 [MOD 2^p-1] ↔ E ∣ n) := by
  intro E
  have eq (n : ℕ) : (p-1)^(2*p*n) ≡ 1 [MOD 2^p-1] ↔ E ∣ n := by
    unfold E
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
      orderOf_dvd_iff_pow_eq_one,pow_mul]
  have ed := (eq D).mp h
  have ep := Nat.pos_of_dvd_of_pos ed dp
  have em := (Nat.mul_dvd_mul_left (2*p) ed).trans dm
  have t := em
  rw [mul_assoc,show 2^p-2=2*(2^(p-1)-1) by
    rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel pp.le,mul_one]] at t
  have eu := (dvd_mul_left E p).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) t)
  have eo : Odd E := by
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have hi := Nat.one_le_pow (p-1) 2 (by decide)
    exact Nat.odd_iff.mpr (by
      by_contra! n
      have z := (show 2 ∣ E by omega).trans eu
      omega)
  refine ⟨ep,ed,eo,em,?_,eq⟩
  obtain ⟨n,hn⟩ := dm
  rw [hn,pow_mul]
  simpa only [one_pow] using h.pow n

-- This gives the complete set of return indices, including zero.
lemma period_gap {p q b e E : ℕ} (pp : 0 < p) (qp : 0 < q)
    (qb : q=2*b*p+1) (ep : 0 < e) (dq : 2*p*E ∣ q^e-1)
    (bad : ¬ E ∣ b)
    (iffE : ∀ n : ℕ, (p-1)^(2*p*n) ≡ 1 [MOD 2^p-1] ↔ E ∣ n) :
    let h := orderOf (q:ZMod (2*p*E))
    1 < h ∧ h ∣ e ∧ (∀ k : ℕ, h ∣ k ↔ 2*p*E ∣ q^k-1) ∧
    (∀ k : ℕ, (p-1)^(q^k-1) ≡ 1 [MOD 2^p-1] ↔ h ∣ k) := by
  intro h
  have qq : q-1=2*p*b := by rw [qb,Nat.add_sub_cancel]; ring
  have ord (k : ℕ) : h ∣ k ↔ 2*p*E ∣ q^k-1 := by
    unfold h
    rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow,← Nat.cast_one (R:=ZMod (2*p*E)),
      ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ qp)]
  have hd := (ord _).mpr dq
  have hp := Nat.pos_of_dvd_of_pos hd ep
  have no : h ≠ 1 := by
    intro z
    apply bad
    have s := (ord 1).mp (by rw [z])
    rw [pow_one,qq] at s
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*p) s
  refine ⟨by omega,hd,ord,?_⟩
  intro k
  have d : 2*p ∣ q^k-1 := by
    have a := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd k)
    rw [pow_one,qq] at a
    exact (dvd_mul_right _ _).trans a
  rw [ord]
  obtain ⟨v,hv⟩ := d
  rw [hv,iffE]
  exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*p)⟩

lemma exponent_room {p q e M : ℕ} (ql : 139912 ≤ q)
    (mp : M=2^p-1) (qe : q^e ∣ M) (mh : 0 < M) : 17*e < p := by
  have low := Nat.pow_le_pow_left (show 2^17 ≤ q by omega) e
  rw [←pow_mul] at low
  have high := low.trans (Nat.le_of_dvd mh qe)
  by_contra! h
  have := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans high
  have := Nat.one_le_pow p 2 (by decide)
  omega

-- The forbidden signed value forces the whole missing prime power
-- into the order at t, even when j was not chosen maximal.
lemma local_gap {p u t D l j b : ℕ}
    (hp : p.Prime) (po : Odd p) (ht : t.Prime) (td : t ∣ 2^p-1)
    (hu : u^(2*p*D) ≡ 1 [MOD 2^p-1])
    (hl : l.Prime) (dj : l^j ∣ D) (miss : ¬l^j ∣ b)
    (no : ∀ i < p, (u:ZMod t)^(D/l) ≠ 2^i ∧ (u:ZMod t)^(D/l) ≠ -(2^i)) :
    let T := orderOf ((u:ZMod t)^(2*p))
    l^j ∣ T ∧ T ∣ D ∧ ¬T ∣ b := by
  intro T
  have div (m : ℕ) : T ∣ m ↔ u^(2*p*m) ≡ 1 [MOD t] := by
    unfold T
    rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff,
      Nat.cast_pow,Nat.cast_one,pow_mul _ (2*p) m]
  have dt := (div _).mpr (hu.of_dvd td)
  have bad : ¬ T ∣ D/l := by
    intro ok
    obtain ⟨i,hi,h|h⟩ := (signed_root hp ht po td).mp ((div _).mp ok)
    · exact (no i hi).1 h
    exact (no i hi).2 h
  have mul : l^j ∣ T := by
    obtain ⟨m,eq⟩ := dt
    have nd : ¬ l ∣ m := by
      intro d
      obtain ⟨k,hk⟩ := d
      apply bad
      rw [eq,hk,mul_left_comm,Nat.mul_div_cancel_left _ hl.pos]
      exact dvd_mul_right _ _
    rw [eq] at dj
    exact ((hl.coprime_iff_not_dvd.mpr nd).pow_left j).dvd_of_dvd_mul_right dj
  exact ⟨mul,dt,fun tb => miss (mul.trans tb)⟩

-- Take the smallest prime factor of the return index. The penultimate
-- power z fails the congruence and its s-th power satisfies it.
lemma prime_descent {p q E h e : ℕ}
    (qe : 2*p ∣ q-1) (big : 1 < h) (posE : 0 < e) (he : h ∣ e)
    (ord : ∀ k : ℕ, h ∣ k ↔ 2*p*E ∣ q^k-1) :
    let s := h.minFac
    let z := q^(h/s)
    s.Prime ∧ s ∣ h ∧ h/s < h ∧ q ≤ z ∧ 2*p ∣ z-1 ∧
    ¬ 2*p*E ∣ z-1 ∧ 2*p*E ∣ z^s-1 ∧ z^s=q^h ∧ z^s ∣ q^e := by
  intro s z
  have hs : s.Prime := Nat.minFac_prime big.ne'
  have sh : s ∣ h := Nat.minFac_dvd _
  have zh : z^s=q^h := by unfold z; rw [←pow_mul,Nat.div_mul_cancel sh]
  have small := Nat.div_lt_self (show 0 < h by omega) hs.one_lt
  have pos : 0 < h/s := Nat.div_pos (Nat.le_of_dvd (by omega) sh) hs.pos
  have ne : ¬ h ∣ h/s := fun d => small.not_ge (Nat.le_of_dvd pos d)
  have le : q ≤ z := Nat.le_self_pow pos.ne' _
  have d : q-1 ∣ z-1 := by
    have a := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd (h/s))
    rwa [pow_one] at a
  refine ⟨hs,sh,small,le,qe.trans d,fun a => ne ((ord _).mpr a),?_,zh,?_⟩
  · rw [zh]; exact (ord _).mp (dvd_refl _)
  rw [zh]
  exact pow_dvd_pow _ (Nat.le_of_dvd posE he)

-- After cancellation the excess W divides the prime geometric sum.
lemma defect {p E z s : ℕ} (pp : 0 < p) (ep : 0 < E) (eo : Odd E)
    (zp : 1 < z) (dz : 2*p ∣ z-1) (fail : ¬2*p*E ∣ z-1)
    (ok : 2*p*E ∣ z^s-1) :
    let b := (z-1)/(2*p)
    let G := E.gcd b
    let W := E/G
    0 < G ∧ G*W=E ∧ 1<W ∧ Odd W ∧ 2*p*G ∣ z-1 ∧
      W ∣ ∑ i ∈ range s, z^i ∧
      W.Coprime (b/G) := by
  intro b G W
  have gp : 0 < G := Nat.gcd_pos_of_pos_left _ ep
  have eq : G*W=E := Nat.mul_div_cancel' (Nat.gcd_dvd_left E b)
  have de : W ∣ E := ⟨G,eq.symm.trans (mul_comm _ _)⟩
  have wo : Odd W := (Nat.coprime_two_left.mpr eo).of_dvd_right de |>
    Nat.coprime_two_left.mp
  have db : 2*p*b=z-1 := Nat.mul_div_cancel' dz
  have be : G*(b/G)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right E b)
  have d : 2*p*G ∣ z-1 := by rw [←db]; exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right E b)
  have high : 1<W := by
    have := Nat.pos_of_dvd_of_pos de ep
    by_contra! no
    have eg := eq
    rw [show W=1 by omega,mul_one] at eg
    exact fail (eg ▸ d)
  have cop : W.Coprime (b/G) := Nat.coprime_div_gcd_div_gcd gp
  refine ⟨gp,eq,high,wo,d,?_,cop⟩
  have geom : z^s-1=(z-1)*∑ i ∈ range s, z^i := by
    have g := geom_sum_mul_add (z-1) s
    rw [Nat.sub_add_cancel zp.le,mul_comm] at g
    exact Nat.sub_eq_of_eq_add g.symm
  rw [geom,←db,mul_assoc (2*p) b] at ok
  have dv := Nat.dvd_of_mul_dvd_mul_left (show 0 < 2*p by omega) ok
  rw [←eq,←be,mul_assoc] at dv
  exact cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left gp dv)

-- The full q-primary component has already returned to one. Hence
-- the order can be computed on the strictly smaller complementary factor.
lemma complementary_order {M q e R x n : ℕ} (hq : q.Prime) (ep : 0 < e)
    (mp : 1 < M) (fact : M=q^e*R) (co : ¬q ∣ R)
    (fer : x^(M-1) ≡ 1 [MOD M]) (d : q-1 ∣ n) :
    orderOf ((x:ZMod R)^n) = orderOf ((x:ZMod M)^n) := by
  have lift := scalar_power hq mp ep (show q^e ∣ M from ⟨R,fact⟩) fer
  have pn : (x:ZMod (q^e))^n = 1 := by
    obtain ⟨k,rfl⟩ := d
    rw [pow_mul,lift,one_pow]
  have test (t k m : ℕ) : orderOf ((t:ZMod m)^n) ∣ k ↔ t^(n*k) ≡ 1 [MOD m] := by
    rw [orderOf_dvd_iff_pow_eq_one,←pow_mul,←ZMod.natCast_eq_natCast_iff,
      Nat.cast_pow,Nat.cast_one]
  apply Nat.dvd_antisymm
  · rw [test]
    exact ((test x _ M).mp (dvd_refl _)).of_dvd (by rw [fact];exact dvd_mul_left _ _)
  rw [test]
  have rc := (test x _ R).mp (dvd_refl (orderOf ((x:ZMod R)^n)))
  have qc : x^(n*orderOf ((x:ZMod R)^n)) ≡ 1 [MOD q^e] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,pn,one_pow]
  rw [fact,Nat.modEq_and_modEq_iff_modEq_mul ((hq.coprime_iff_not_dvd.mpr co).pow_left e) |>.symm]
  exact ⟨qc,rc⟩

lemma exact_residual {M q e R p E : ℕ} (hq : q.Prime)
    (fact : M=q^e*R) (co : ¬q ∣ R) (rp : 0 < R)
    (d : 2*p*E ∣ R-1) (big : 1 < R) :
    M.factorization q=e ∧ M/q^e=R ∧ 2*p*E < R := by
  refine ⟨?_,?_,?_⟩
  · rw [fact,Nat.factorization_mul (pow_ne_zero e hq.ne_zero) rp.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd co,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,hq.factorization_self,smul_eq_mul,mul_one]
  · rw [fact,Nat.mul_div_cancel_left _ (pow_pos hq.pos e)]
  have := Nat.le_of_dvd (show 0 < R-1 by omega) d
  omega

-- A common divisor of the sum and z-1 divides the number of terms.
-- Every other prime divisor sees the exact order s.
lemma root_block {s z W : ℕ} (hs : s.Prime) (zp : 1 < z)
    (dw : W ∣ ∑ i ∈ range s, z^i) :
    W.gcd (z-1) ∣ s ∧ W ∣ z^s-1 ∧
    ∀ l : ℕ, l.Prime → l ∣ W →
      (l=s ∧ l ∣ z-1) ∨ (orderOf (z:ZMod l)=s ∧ s ∣ l-1 ∧ ¬l ∣ z-1) := by
  let d := W.gcd (z-1)
  have de : d ∣ z-1 := Nat.gcd_dvd_right _ _
  have ds : d ∣ s := by
    have cast : (z:ZMod d)=1 := by
      rw [←Nat.cast_one (R:=ZMod d),ZMod.natCast_eq_natCast_iff]
      exact ((Nat.modEq_iff_dvd' zp.le).mpr de).symm
    have c := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left W (z-1)).trans dw)
    rw [←ZMod.natCast_eq_zero_iff]
    simpa [d,cast] using c
  have pow : W ∣ z^s-1 := by
    have g := geom_sum_mul_add (z-1) s
    rw [Nat.sub_add_cancel zp.le] at g
    rw [Nat.sub_eq_of_eq_add g.symm]
    exact dw.mul_right _
  refine ⟨ds,pow,?_⟩
  intro l hl dl
  let _ : Fact l.Prime := ⟨hl⟩
  by_cases one : l ∣ z-1
  · exact .inl ⟨(Nat.prime_dvd_prime_iff_eq hl hs).mp ((Nat.dvd_gcd dl one).trans ds),one⟩
  have zz : (z:ZMod l)^s=1 := by
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod l),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ zp.le)).mpr (dl.trans pow)).symm
  have ne : (z:ZMod l) ≠ 1 := by
    rw [←Nat.cast_one (R:=ZMod l),Ne,ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm,
        Nat.modEq_iff_dvd' zp.le]
    exact one
  have nz : (z:ZMod l) ≠ 0 := by
    intro bad
    rw [bad,zero_pow hs.ne_zero] at zz
    exact zero_ne_one zz
  let _ : Fact s.Prime := ⟨hs⟩
  have ord := orderOf_eq_prime zz ne
  exact .inr ⟨ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz,one⟩

lemma nondivisor {l z : ℕ} (hl : l.Prime) (zp : 1 < z) (one : l ∣ z-1) :
    ¬ l ∣ z := by
  intro d
  have f := Nat.dvd_sub d one
  rw [show z-(z-1)=1 by omega] at f
  exact hl.not_dvd_one f

lemma lift_budget {l j p a u : ℕ} (hl : l.Prime) (ol : Odd l)
    (pl : 1 < p) (pe : p-1=2^a*u) (lm : l^j ∣ 2^(p-1)-1) :
    l^j ∣ (2^(l-1)-1)*u := by
  let _ : Fact l.Prime := ⟨hl⟩
  have ll := hl.one_lt
  have lp := Nat.ModEq.pow_card_sub_one_eq_one hl (Nat.coprime_two_left.mpr ol)
  have big := Nat.one_lt_pow (show l-1 ≠ 0 by omega) (by decide : 1 < 2)
  have div := (Nat.modEq_iff_dvd' big.le).mp lp.symm
  have hi := Nat.one_lt_pow (show p-1 ≠ 0 by omega) big
  have g := padicValNat.pow_sub_pow ol big div (nondivisor hl big div)
    (show p-1 ≠ 0 by omega)
  rw [one_pow] at g
  have x : l^j ∣ (2^(l-1))^(p-1)-1 := by
    rw [←pow_mul,mul_comm,pow_mul]
    apply lm.trans
    have a' := Nat.pow_sub_one_dvd_pow_sub_one (2^(p-1)) (one_dvd (l-1))
    rwa [pow_one] at a'
  have b : l^j ∣ (2^(l-1)-1)*(p-1) := by
    rw [padicValNat_dvd_iff_le (by omega : (2^(l-1))^(p-1)-1 ≠ 0),g] at x
    have nz : 2^(l-1)-1 ≠ 0 := by omega
    have np : p-1 ≠ 0 := by omega
    rwa [padicValNat_dvd_iff_le (mul_ne_zero nz np),padicValNat.mul nz np]
  rw [pe,mul_left_comm] at b
  exact (((Nat.coprime_two_right.mpr ol).pow_left j).pow_right a).dvd_of_dvd_mul_left b

lemma budget_alternative {l h u : ℕ} (hl : l.Prime)
    (budget : l^(h+1) ∣ (2^(l-1)-1)*u) :
    l^h ∣ u ∨ l^2 ∣ 2^(l-1)-1 := by
  by_cases high : l^2 ∣ 2^(l-1)-1
  · exact .inr high
  left
  by_cases a : l ∣ 2^(l-1)-1
  · obtain ⟨v,hv⟩ := a
    rw [sq,hv] at high
    rw [pow_succ',hv,mul_assoc] at budget
    have nv : ¬ l ∣ v := fun h => high (Nat.mul_dvd_mul_left l h)
    exact ((hl.coprime_iff_not_dvd.mpr nv).pow_left h).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hl.pos budget)
  exact ((hl.coprime_iff_not_dvd.mpr a).pow_left h).dvd_of_dvd_mul_left
    ((pow_dvd_pow l (Nat.le_succ h)).trans budget)

lemma min_excess {h q s : ℕ}
    (hs : s.Prime) (sm : s=h.minFac) (qp : 0 < q) (hp : h ≠ 0)
    (one : s ∣ q^h-1) : s ∣ q-1 := by
  let _ : Fact s.Prime := ⟨hs⟩
  have a : (q:ZMod s)^h=1 := by
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod s),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ qp)).mpr one).symm
  have m : (q:ZMod s) ≠ 0 := by
    intro z
    rw [z,zero_pow hp] at a
    exact zero_ne_one a
  have o := orderOf_dvd_iff_pow_eq_one.mpr a
  have k := ZMod.orderOf_dvd_card_sub_one m
  have lim := Nat.le_of_dvd (show 0 < s-1 from Nat.sub_pos_of_lt hs.one_lt) k
  have ord : orderOf (q:ZMod s) = 1 := by
    have pos := Nat.pos_of_dvd_of_pos k (Nat.sub_pos_of_lt hs.one_lt)
    by_contra n
    have := Nat.minFac_le_of_dvd (show 2 ≤ orderOf (q:ZMod s) by omega) o
    omega
  have f : (q:ZMod s)=1 := by
    simpa only [pow_one] using (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord))
  rw [←Nat.cast_one (R:=ZMod s),ZMod.natCast_eq_natCast_iff] at f
  exact (Nat.modEq_iff_dvd' qp).mp f.symm

-- If s divides W it occurs just once there. A second copy must lie
-- in G, so a square also divides the binary period modulus.
lemma exceptional {s z W G p E h q : ℕ} (hs : s.Prime) (sm : s=h.minFac) (hh : h ≠ 0)
    (qp : 0 < q) (hp : p.Prime) (sp : s < p) (zp : 1 < z)
    (zh : z^s=q^h) (dw : W ∣ ∑ i ∈ range s, z^i) (sw : s ∣ W)
    (wo : Odd W) (g : 2*p*G ∣ z-1) (eq : G*W=E)
    (c : W.Coprime ((z-1)/(2*p)/G))
    (em : 2*p*E ∣ 2^p-2) :
    Odd s ∧ s ∣ q-1 ∧ s ∣ G ∧ s^2 ∣ E ∧ ¬s^2 ∣ W ∧
    (s ∣ p-1 ∨ s^2 ∣ 2^(s-1)-1) := by
  let _ : Fact s.Prime := ⟨hs⟩
  have so := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr wo).of_dvd_right sw)
  obtain ⟨_,d,each⟩ := root_block hs zp dw
  have sz : s ∣ z-1 := by
    rcases each s hs sw with a|a
    · exact a.2
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hs.one_lt) a.2.1
    have := hs.one_lt
    omega
  have divq := min_excess hs sm qp hh (by rw [←zh];exact sw.trans d)
  have cp : s.Coprime p := hs.coprime_iff_not_dvd.mpr (by
    intro a
    exact sp.ne ((Nat.prime_dvd_prime_iff_eq hs hp).mp a))
  have c2p := (Nat.coprime_two_right.mpr so).mul_right cp
  have sg : s ∣ G := by
    have sg' : s ∣ 2*p*G := by
      have x := Nat.mul_div_cancel' g
      rw [←x] at sz
      have cop := c.of_dvd_left sw
      rw [Nat.div_div_eq_div_mul] at cop
      exact cop.dvd_of_dvd_mul_right sz
    exact c2p.dvd_of_dvd_mul_left sg'
  have se : s^2 ∣ E := by rw [sq,←eq];exact Nat.mul_dvd_mul sg sw
  have ns : ¬ s^2 ∣ W := by
    intro h
    have lift := padicValNat.pow_sub_pow so zp sz (nondivisor hs zp sz) hs.ne_zero
    rw [one_pow] at lift
    have geom := geom_sum_mul_add (z-1) s
    rw [Nat.sub_add_cancel zp.le] at geom
    let S := ∑ i ∈ range s, z^i
    have sumpos : S ≠ 0 := by
      have := Nat.one_lt_pow hs.ne_zero zp
      intro x
      change (∑ i ∈ range s, z^i)=0 at x
      rw [x,zero_mul] at geom
      omega
    rw [Nat.sub_eq_of_eq_add geom.symm,padicValNat.mul sumpos (by omega : z-1 ≠ 0),
      padicValNat.self hs.one_lt] at lift
    have le := (padicValNat_dvd_iff_le sumpos).mp (h.trans dw)
    omega
  have two : s^2 ∣ 2^(p-1)-1 := by
    rw [mul_assoc,show 2^p-2=2*(2^(p-1)-1) by
      rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel hp.pos,mul_one]] at em
    exact se.trans ((dvd_mul_left E p).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) em))
  have bound := lift_budget hs so hp.one_lt (show p-1=2^0*(p-1) by simp) two
  have r := budget_alternative (h:=1) hs bound
  rw [pow_one] at r
  exact ⟨so,divq,sg,se,ns,r⟩

lemma regular {s z W : ℕ} (hs : s.Prime) (zp : 1 < z) (wp : 1<W)
    (wo : Odd W) (dw : W ∣ ∑ i ∈ range s, z^i) (ns : ¬s ∣ W) :
    W.Coprime (z-1) ∧ orderOf (z:ZMod W)=s ∧
    (∀ l : ℕ, l.Prime → l ∣ W → orderOf (z:ZMod l)=s ∧ s ∣ l-1) ∧
    (s ≠ 2 → 2*s ∣ W-1) := by
  obtain ⟨d,pow,each⟩ := root_block hs zp dw
  let _ : Fact s.Prime := ⟨hs⟩
  have c : W.Coprime (z-1) := ((Nat.dvd_prime hs).mp d).resolve_right
    (fun e => ns (e ▸ Nat.gcd_dvd_left W (z-1)))
  have on : (z:ZMod W)^s=1 := by
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod W),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ zp.le)).mpr pow).symm
  have bad : (z:ZMod W) ≠ 1 := by
    intro a
    rw [←Nat.cast_one (R:=ZMod W),ZMod.natCast_eq_natCast_iff] at a
    exact wp.ne' (c.eq_one_of_dvd ((Nat.modEq_iff_dvd' zp.le).mp a.symm))
  have full (l : ℕ) (hl : l.Prime) (dl : l ∣ W) :
      orderOf (z:ZMod l)=s ∧ s ∣ l-1 := by
    have u := (each l hl dl).resolve_left (fun h => ns (h.1 ▸ dl))
    exact ⟨u.1,u.2.1⟩
  refine ⟨c,orderOf_eq_prime on bad,full,?_⟩
  intro notwo
  have gen (n : ℕ) (np : 0 < n) (nw : n ∣ W) : 1 ≡ n [MOD 2*s] := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases o : n=1
      · rw [o]
      obtain ⟨l,hl,ln⟩ := Nat.exists_prime_and_dvd o
      have lw := ln.trans nw
      have so := hs.odd_of_ne_two
      have ll := hl.one_lt
      have lo := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr wo).of_dvd_right lw)
      have lc : 1 ≡ l [MOD 2*s] := by
        rw [Nat.modEq_iff_dvd' ll.le]
        exact (Nat.coprime_two_left.mpr (so notwo)).mul_dvd_of_dvd_of_dvd
          (by have := Nat.odd_iff.mp lo;omega) (full l hl lw).2
      have more := ih (n/l) (Nat.div_lt_self np ll)
        (Nat.div_pos (Nat.le_of_dvd np ln) hl.pos) ((Nat.div_dvd_of_dvd ln).trans nw)
      simpa only [one_mul,Nat.mul_div_cancel' ln] using lc.mul more
  exact (Nat.modEq_iff_dvd' wp.le).mp (gen W (by omega) (dvd_refl _))

lemma residues {q : ℕ} (qm : q%8=1 ∨ q%8=7) (k : ℕ) :
    (q^k)%8=1 ∨ (q^k)%8=7 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with a|a <;> rcases qm with b|b <;> rw [a,b] <;> decide

-- Here z is plus or minus one modulo eight. Save the whole factor
-- of sixteen in the square instead of using only one factor of two.
lemma short_square {p E z M : ℕ}
    (po : Odd p) (eo : Odd E) (zp : 1 < z) (zm : z%8=1 ∨ z%8=7)
    (d : 2*p*E ∣ z^2-1) (dm : 2*p*E ∣ M-1)
    (mp : 1 < M) (div : z^2 ∣ M) (lt : z^2 < M) :
    32*(p*E)^2 < M ∧
    (∃ k : ℕ, 0 < k ∧ z^2=1+16*p*E*k) ∧ 2*p*E ∣ M/z^2-1 := by
  have low := Nat.one_lt_pow (by decide : 2 ≠ 0) zp
  have a : 16 ∣ z^2-1 := by
    have le : 1 ≤ z^2 := low.le
    have r : z^2%16=1 := by
      rw [sq,Nat.mul_mod]
      rcases (show z%16=1 ∨ z%16=7 ∨ z%16=9 ∨ z%16=15 by omega) with h|h|h|h <;> rw [h]
    omega
  have cp : Nat.Coprime 16 (p*E) := (Nat.coprime_two_left.mpr (po.mul eo)).pow_left 4
  have b : 16*p*E ∣ z^2-1 := by
    rw [mul_assoc] at d ⊢
    exact cp.mul_dvd_of_dvd_of_dvd a ((dvd_mul_left _ _).trans d)
  have high := Nat.le_of_dvd (show 0 < z^2-1 by omega) b
  obtain ⟨k,hk⟩ := b
  have kp := Nat.pos_of_mul_pos_left (by omega : 0 < 16*p*E*k)
  let n := M/z^2
  have eq : z^2*n=M := Nat.mul_div_cancel' div
  have np : 1 < n := by
    by_contra! s
    have := Nat.mul_le_mul_left (z^2) s
    omega
  have red := ((Nat.modEq_iff_dvd' low.le).mpr d).mul_right n
  rw [one_mul,eq] at red
  have dd := (Nat.modEq_iff_dvd' np.le).mp (((Nat.modEq_iff_dvd' mp.le).mpr dm).trans red.symm)
  have hn := Nat.le_of_dvd (show 0 < n-1 by omega) dd
  refine ⟨?_,⟨k,kp,by omega⟩,dd⟩
  have u := (Nat.mul_le_mul_right (2*p*E) (show 16*p*E ≤ z^2 by omega)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (show 2*p*E < n by omega) (show 0 < z^2 by omega))
  nlinarith only [u,eq]

-- Compare the linear terms modulo H after using z=2Ha-1.
-- Odd c rules out equality between the two small residues.
lemma negative_digit {H a c w X z : ℕ} (hp : 0 < H)
    (oc : Odd c) (za : z+1=2*H*a) (eq : 2*X^2=z^2*(1+2*H*c)+1)
    (xw : X=H*w+1 ∨ X+1=H*w) :
    H ≤ 2*a+c+2*w := by
  have zz : z^2+4*H*a=1+4*H^2*a^2 := by
    nlinarith only [za,congrArg (fun k : ℕ => k^2) za]
  have sub : X^2+2*H*a+H^2*(4*a*c)=1+H*c+H^2*(2*a^2+4*H*a^2*c) := by
    nlinarith only [eq,congrArg (fun k : ℕ => k*(1+2*H*c)) zz]
  have dig (x y A B : ℕ) (f : x+H*A=y+H*B) (o : x%2 ≠ y%2) :
      H ≤ x+y := by
    by_contra! small
    have e : x%H=y%H := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % H) f
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega
  have := Nat.odd_iff.mp oc
  rcases xw with xw|xw
  · have s : 2*a+2*w+H*(w^2+4*a*c)=c+H*(2*a^2+4*H*a^2*c) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [xw] at sub
      nlinarith only [sub]
    have := dig _ _ _ _ s (by omega)
    omega
  have s : 2*a+H*(w^2+4*a*c)=c+2*w+H*(2*a^2+4*H*a^2*c) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    nlinarith only [sub,congrArg (fun k : ℕ => k^2) xw,xw]
  have := dig _ _ _ _ s (by omega)
  omega

lemma negative_quartic {H a c w X z M : ℕ} (hp : 0 < H) (zp : 7 ≤ z)
    (cp : 0 < c) (oc : Odd c) (za : z+1=2*H*a)
    (fact : M=z^2*(1+2*H*c)) (eq : 2*X^2=M+1)
    (xw : X=H*w+1 ∨ X+1=H*w) : H^4<3*M := by
  have ap : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < 2*H*a)
  have d := negative_digit hp oc za (eq.trans (congrArg (· + 1) fact)) xw
  have zlow : 3*(H*a)^2 ≤ z^2 := by
    have u : 7*(H*a) ≤ 4*z := by rw [mul_assoc] at za; omega
    nlinarith only [Nat.pow_le_pow_left u 2,Nat.zero_le ((H*a)^2)]
  have lo : 6*H^3*(a^2*c)<M := by
    rw [fact,show 6*H^3*(a^2*c)=3*(H*a)^2*(2*H*c) by ring]
    exact (Nat.mul_le_mul_right _ zlow).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega : 2*H*c < 1+2*H*c) (by positivity))
  by_contra! big
  have hi : 18*(a^2*c)<H := by
    suffices H^3 * (18*(a^2*c)) < H^3 * H by exact Nat.lt_of_mul_lt_mul_left this
    nlinarith only [lo,big]
  have ac := Nat.le_mul_of_pos_right (a^2) cp
  have ca := Nat.le_mul_of_pos_left c (pow_pos ap 2)
  have small : 6*(2*a+c)<H := by nlinarith
  have hl : 18 < H := by nlinarith
  have u : 5*H ≤ 12*w := by omega
  have v : 5*H^2 ≤ 12*(X+1) := by
    have le : H*w ≤ X+1 := by omega
    nlinarith only [Nat.mul_le_mul_left H u,le]
  have h2 : 361 ≤ H^2 := by nlinarith
  have v' : 1000*H^2 ≤ 2440*X := by nlinarith only [h2,v]
  have h4 := Nat.mul_le_mul_left (H^2) h2
  nlinarith only [h2,h4,Nat.pow_le_pow_left v' 2,big,eq]

-- Split W between the coprime neighbors of the binary half power.
-- Each piece satisfies the opposite-residue quartic estimate.
lemma diagonal {p z W R M : ℕ} (po : Odd p) (pp : 3 ≤ p) (zp : 7 ≤ z)
    (zo : Odd z) (wp : 0 < W) (wo : Odd W) (dw : W ∣ z+1)
    (rp : 1 < R) (mp : M=2^p-1) (fact : M=z^2*R)
    (dR : 2*W ∣ R-1) (dm : 2*W ∣ M-1) :
    let X := 2^((p-1)/2)
    let A := W.gcd (X-1)
    let B := W.gcd (X+1)
    A.Coprime B ∧ W=A*B ∧ A^4<3*M ∧ B^4<3*M := by
  intro X A B
  have xp : 0 < X := by unfold X; positivity
  have ev : 2 ∣ X := dvd_pow_self _ (by omega : (p-1)/2 ≠ 0)
  have xe : 2*X^2=M+1 := by
    have n : 2*((p-1)/2)+1=p := by have := Nat.odd_iff.mp po;omega
    unfold X
    rw [←pow_mul,mul_comm ((p-1)/2),←pow_succ',n,mp,Nat.sub_add_cancel
      (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have mm : M%4=3 := by
    have v : 4 ∣ 2^p := pow_dvd_pow 2 (by omega : 2 ≤ p)
    have n := Nat.one_le_pow p 2 (by decide)
    omega
  have cop : (X-1).Coprime (X+1) := by
    apply Nat.coprime_of_dvd'
    intro k hk km kp
    have two := Nat.dvd_sub kp km
    rw [show X+1-(X-1)=2 by omega] at two
    have a := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp two
    subst k
    omega
  have rep : M-1=2*((X-1)*(X+1)) := by
    rw [mul_comm (X-1),←Nat.sq_sub_sq,one_pow,Nat.mul_sub,mul_one]
    omega
  rw [rep] at dm
  have prod : W=A*B := by
    unfold A B
    rw [←cop.gcd_mul,Nat.gcd_eq_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dm)]
  have z8 : z^2%4=1 := by
    rw [sq,Nat.mul_mod]
    have := Nat.odd_iff.mp zo
    rcases (show z%4=1 ∨ z%4=3 by omega) with h|h <;> rw [h]
  have r4 : R%4=3 := by
    rw [fact,Nat.mul_mod,z8,one_mul,Nat.mod_mod] at mm
    exact mm
  have zd : 2*W ∣ z+1 := (Nat.coprime_two_left.mpr wo).mul_dvd_of_dvd_of_dvd
    (by have := Nat.odd_iff.mp zo;omega) dw
  have bound (H : ℕ) (dh : H ∣ W) (hit : H ∣ X-1 ∨ H ∣ X+1) : H^4 < 3*M := by
    obtain ⟨a,ha⟩ := (Nat.mul_dvd_mul_left 2 dh).trans zd
    obtain ⟨c,hc⟩ := (Nat.mul_dvd_mul_left 2 dh).trans dR
    have cp := Nat.pos_of_mul_pos_left (by omega : 0 < 2*H*c)
    have oc : Odd c := by
      rw [mul_assoc] at hc
      by_contra no
      rw [Nat.odd_iff] at no
      have dvd := (show 2 ∣ c by omega).mul_left H
      omega
    obtain ⟨w,hw⟩ : ∃ w, X=H*w+1 ∨ X+1=H*w := by
      rcases hit with ⟨w,hw⟩|⟨w,hw⟩
      · exact ⟨w,.inl (by omega)⟩
      exact ⟨w,.inr hw⟩
    exact negative_quartic (Nat.pos_of_dvd_of_pos dh wp) zp cp oc ha
      (by rw [show 1+2*H*c=R by omega]; exact fact) xe hw
  exact ⟨cop.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),prod,
    bound A (Nat.gcd_dvd_left _ _) (.inl (Nat.gcd_dvd_right _ _)),
    bound B (Nat.gcd_dvd_left _ _) (.inr (Nat.gcd_dvd_right _ _))⟩

set_option maxRecDepth 16384 in
lemma prime_4423 : (2^4423-1 : ℕ).Prime := by
  exact lucas_lehmer_sufficiency 4423 (by decide) (by unfold LucasLehmerTest; decide +kernel)

set_option maxRecDepth 8192 in
lemma screen_0 : ∀ t : Fin 64,
    let k := 4423+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=4423 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_1 : ∀ t : Fin 60,
    let k := 4551+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_2 : ∀ t : Fin 56,
    let k := 4671+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_3 : ∀ t : Fin 52,
    let k := 4783+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_4 : ∀ t : Fin 58,
    let k := 4887+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

-- Only 4423 survives the orbit tests in this interval. Lucas-Lehmer
-- rules out a repeated factor at that exponent.
lemma next_bound {p q : ℕ} (pl : 4423 ≤ p) (po : Odd p)
    (hq : q.Prime) (qd : q^2 ∣ 2^p-1)
    (pd : p ∣ 2^p-2) (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    5003 ≤ p := by
  by_contra! sm
  have test := orbit (by omega) hj
  have n := Nat.odd_iff.mp po
  have np : ¬ (2^p-1).Prime := by
    intro h
    have eq := ((Nat.dvd_prime h).mp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans qd)).resolve_left hq.ne_one
    have v := Nat.le_of_dvd h.pos qd
    nlinarith [hq.two_le]
  by_cases h0 : p < 4551
  · have z := screen_0 ⟨(p-4423)/2,by omega⟩
    simp only [show 4423+2*((p-4423)/2)=p by omega] at z
    have h := z pd test
    apply np
    rw [h]
    exact prime_4423
  by_cases h1 : p < 4671
  · have z := screen_1 ⟨(p-4551)/2,by omega⟩
    simp only [show 4551+2*((p-4551)/2)=p by omega] at z
    exact z pd test
  by_cases h2 : p < 4783
  · have z := screen_2 ⟨(p-4671)/2,by omega⟩
    simp only [show 4671+2*((p-4671)/2)=p by omega] at z
    exact z pd test
  by_cases h3 : p < 4887
  · have z := screen_3 ⟨(p-4783)/2,by omega⟩
    simp only [show 4783+2*((p-4783)/2)=p by omega] at z
    exact z pd test
  by_cases h4 : p < 5003
  · have z := screen_4 ⟨(p-4887)/2,by omega⟩
    simp only [show 4887+2*((p-4887)/2)=p by omega] at z
    exact z pd test
  omega

lemma binary_width {p : ℕ} (pl : 5003 ≤ p) : (p-1)/2 ≤ 2^(p/416) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 5419
    · have g : 2^12 ≤ 2^(p/416) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have b := ih (p-416) (by omega) (by omega)
    rw [show p/416=(p-416)/416+1 by omega,pow_succ]
    omega

lemma one_cap {p u E w B t f : ℕ} (hp : p.Prime) (po : Odd p)
    (ep : 0 < E) (up : 1 < u) (uo : Odd u)
    (all : u^(2^p-2) ≡ 1 [MOD 2^p-1])
    (ht : t.Prime) (fp : 0 < f) (d : t^f ∣ 2^p-1)
    (td : orderOf (u:ZMod t) ∣ 2*p*E)
    (bw : u^E ≤ 2^w) (sw : w*1 ≤ B)
    (sz : p + w*1*(1+1) < (4*1+2)*B + 2*1+1) :
    t^f < 2^(2*B+1) := by
  obtain ⟨i,_,hi⟩ := extend_sign hp po ht fp d all td
  have sign : ∃ z : ℤ, z^2=1 ∧ ((u^E:ℕ):ZMod (t^f))=z*2^i := by
    rcases hi with h|h
    · exact ⟨1,by decide,by simpa using h⟩
    exact ⟨-1,by decide,by simpa using h⟩
  obtain ⟨z,z2,iz⟩ := sign
  obtain ⟨k,kp,kl,kd⟩ := hex_witness hp.pos (Nat.one_lt_pow ep.ne' up) uo.pow bw sw sz i z z2
  exact (Nat.le_of_dvd kp (kd _ d iz)).trans_lt kl

-- If R is a prime power, lift a separate signed phase to each whole
-- factor. The q-side uses G at most E/3. For E up to 124 the bounds leave
-- the product strictly smaller than M.
lemma two_caps {p q z e E u R : ℕ} (hp : p.Prime) (po : Odd p) (pl : 5003 ≤ p)
    (hq : q.Prime) (ep : 0 < e) (fact : 2^p-1=q^e*R)
    (up : 1 < u) (uo : Odd u) (us : u ≤ (p-1)/2)
    (hu : u^(2*p*E) ≡ 1 [MOD 2^p-1]) (em : 2*p*E ∣ 2^p-2)
    (d : q-1 ∣ z-1) (dz : 2*p ∣ z-1)
    (gp : 0 < E.gcd ((z-1)/(2*p))) (g3 : 3*E.gcd ((z-1)/(2*p)) ≤ E) :
    (∀ t f : ℕ, t.Prime → 0 < f → R=t^f → 125 ≤ E) := by
  intro t f ht fp rf
  by_contra! sm
  let G := E.gcd ((z-1)/(2*p))
  change 0 < G at gp
  change 3*G ≤ E at g3
  have al : u^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    obtain ⟨m,hm⟩ := em
    rw [hm,pow_mul]
    simpa only [one_pow] using hu.pow m
  have dd : q^e ∣ 2^p-1 := ⟨R,fact⟩
  have bound {N v : ℕ} (h : N ≤ v) : u^N ≤ 2^(p/416*v) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (us.trans (binary_width pl)) _).trans (Nat.pow_le_pow_right (by positivity) h)
  have four : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have d1 : orderOf (u:ZMod q) ∣ z-1 := by
    have pow := scalar_power hq (by omega : 1 < 2^p-1) (by decide : 0 < 1)
      (show q^1 ∣ 2^p-1 by rw [pow_one];exact (dvd_pow_self _ ep.ne').trans dd)
      (by rw [show 2^p-1-1=2^p-2 by omega];exact al)
    rw [pow_one] at pow
    exact (orderOf_dvd_iff_pow_eq_one.mpr pow).trans d
  have ds (r : ℕ) (rd : r ∣ 2^p-1) : orderOf (u:ZMod r) ∣ 2*p*E := by
    have mu := hu.of_dvd rd
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at mu
    exact orderOf_dvd_iff_pow_eq_one.mpr mu
  have dq : orderOf (u:ZMod q) ∣ 2*p*G := by
    unfold G
    rw [←Nat.gcd_mul_left,Nat.mul_div_cancel' dz]
    exact Nat.dvd_gcd (ds q ((dvd_pow_self q ep.ne').trans dd)) d1
  have dR : t^f ∣ 2^p-1 := by rw [fact,rf];exact dvd_mul_left _ _
  have ht' := ds t ((dvd_pow_self t fp.ne').trans dR)
  have qcap := one_cap (B:=p/5) hp po gp up uo al hq ep dd dq
    (bound (show G ≤ 41 by omega)) (by omega) (by omega)
  have tcap := one_cap (B:=p*299/1000) hp po (by omega : 0 < E) up uo al ht fp dR ht'
    (bound (show E ≤ 124 by omega)) (by omega) (by omega)
  have b := Nat.mul_le_mul qcap.le tcap.le
  rw [←rf,←fact,←pow_add] at b
  have hi := b.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*(p/5)+1+(2*(p*299/1000)+1) ≤ p-1 by omega))
  have four : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have h : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hp.pos]
  omega

lemma gap_setup {p q e t y b a u D j l : ℕ}
    (hp : p.Prime) (po : Odd p) (hq : q.Prime) (ht : t.Prime)
    (pe : p-1=2^a*u) (qb : q=2*b*p+1)
    (fact : 2^p-1=q^e*(t*y)) (dp : 0 < D) (ep : 0 < e)
    (dq : 2*p*D ∣ q^e-1) (dr : 2*p*D ∣ t*y-1)
    (hu : u^(2*p*D) ≡ 1 [MOD 2^p-1])
    (hl : l.Prime) (dj : l^j ∣ D) (miss : ¬l^j ∣ b)
    (no : ∀ i < p, (u:ZMod t)^(D/l) ≠ 2^i ∧ (u:ZMod t)^(D/l) ≠ -(2^i)) :
    let M := 2^p-1
    let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
    let h := orderOf (q:ZMod (2*p*E))
    0 < E ∧ Odd E ∧ 2*p*E ∣ 2^p-2 ∧ 2*p*E ∣ t*y-1 ∧
    (p-1)^(2^p-2) ≡ 1 [MOD M] ∧ u^(2*p*E) ≡ 1 [MOD M] ∧
    1 < h ∧ h ∣ e ∧ (∀ k : ℕ, h ∣ k ↔ 2*p*E ∣ q^k-1) ∧
    (∀ k : ℕ, (p-1)^(q^k-1) ≡ 1 [MOD M] ↔ h ∣ k) := by
  intro M E h
  have dm : 2*p*D ∣ 2^p-2 := by
    have z := Nat.dvd_add (Nat.dvd_mul_right_of_dvd dq (t*y)) dr
    rw [Nat.sub_mul,one_mul] at z
    have tm : 0 < t*y := Nat.pos_of_mul_pos_left (show 0 < q^e*(t*y) by rw [←fact];have := hp.one_lt;have := Nat.one_lt_pow hp.ne_zero (by decide : (1:ℕ)<2);omega)
    have le := Nat.le_mul_of_pos_left (t*y) (show 0 < q^e from pow_pos hq.pos _)
    rwa [show 2^p-2=q^e*(t*y)-t*y+(t*y-1) by omega]
  obtain ⟨pos,ed,odd,em,fer,iffE⟩ := index_period hp.one_lt dp dm (lift_to_index pe hu)
  have prime : t ∣ M := by unfold M; rw [fact];exact (dvd_mul_right _ _).mul_left _
  obtain ⟨_,_,tb⟩ := local_gap hp po ht prime hu hl dj miss no
  have uu := strip_two pe ((iffE E).mpr (dvd_refl E))
  have td := uu.of_dvd prime
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul _ (2*p) E] at td
  have ne : ¬ E ∣ b := fun d => tb ((orderOf_dvd_iff_pow_eq_one.mpr td).trans d)
  have dz := Nat.mul_dvd_mul_left (2*p) ed
  exact ⟨pos,odd,em,dz.trans dr,fer,uu,
    period_gap hp.pos hq.pos qb ep (dz.trans dq) ne iffE⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro evenCase ordinary special p q a u b e D hp pl hq ql ap uo ul pe _bp qb qm el dp dq M hu
    l j t y hl _ln _jp _L dj miss ht tn fact nd dr _dt _dy no _o _oe _es _ys _n3 _n15 _n90 _test
  have po := hp.odd_of_ne_two (by omega)
  have ep : 0<e := by omega
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have mp : 1 < M := by unfold M;omega
  let R := t*y
  have rp : 0<R := Nat.pos_of_mul_pos_left (show 0 < q^e*R by rw [←fact];omega)
  have big : 1<R := by
    have yp := Nat.pos_of_mul_pos_left (show 0 < t*y from rp)
    exact ht.one_lt.trans_le (Nat.le_mul_of_pos_right t yp)
  have co : ¬ q ∣ R := fun d => tn ((Nat.prime_dvd_prime_iff_eq hq ht).mp
    ((hq.dvd_mul.mp d).resolve_right nd)).symm
  let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
  let h := orderOf (q:ZMod (2*p*E))
  obtain ⟨pos,eo,em,er,fer,uu,hh,he,ord,iffH⟩ := gap_setup hp po hq ht pe qb fact dp ep dq dr hu hl dj miss no
  have ee : 2*p*E ∣ M-1 := by unfold M; rw [show 2^p-1-1=2^p-2 by omega];exact em
  obtain ⟨val,rest,rgt⟩ := exact_residual hq fact co rp er big
  have qe : q^e ∣ M := ⟨R,fact⟩
  have small := exponent_room ql (show M=2^p-1 by rfl) qe (by omega)
  have qd : q^2 ∣ M := (pow_dvd_pow _ el).trans qe
  have large := next_bound pl po hq qd ((dvd_mul_left p 2).trans (double_fermat hp po)) fer
  have q1 : 2*p ∣ q-1 := by rw [qb,Nat.add_sub_cancel,mul_right_comm];exact dvd_mul_right _ _
  let s := h.minFac
  let z := q^(h/s)
  obtain ⟨hs,sh,_,qz,dz,fail,ok,zh,ze⟩ := prime_descent q1 hh ep he ord
  have zp : 1 < z := hq.one_lt.trans_le qz
  let G := E.gcd ((z-1)/(2*p))
  let W := E/G
  obtain ⟨gp,gw,wp,wo,dg,dw,c⟩ := defect hp.pos pos eo zp dz fail ok
  change 1 < W at wp
  change Odd W at wo
  change q ≤ z at qz
  change z^s ∣ q^e at ze
  change 2*p*E ∣ z^s-1 at ok
  have g3 : 3*G ≤ E := by
    have three : 3 ≤ W := by have := Nat.odd_iff.mp wo;omega
    rw [mul_comm]
    exact (Nat.mul_le_mul_left G three).trans_eq gw
  have us : u ≤ (p-1)/2 := by
    have le : 2*u ≤ 2^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ap)
    omega
  have qz' : q-1 ∣ z-1 := by
    have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd (h/s))
    rwa [pow_one] at d
  have caps := two_caps hp po large hq ep fact (by omega : 1<u) uo us uu em qz' dz gp g3
  have order : W=orderOf (((p-1:ℕ):ZMod R)^(z-1)) := by
    have m : (p-1)^(M-1) ≡ 1 [MOD M] := by
      rw [show M-1=2^p-2 by unfold M;omega]; exact fer
    rw [complementary_order hq ep mp fact co m qz']
    have pc : 0 < (z-1)/(2*p) := Nat.div_pos (Nat.le_of_dvd (by omega) dz) (by omega)
    conv_rhs => rw [←Nat.mul_div_cancel' dz,pow_mul,orderOf_pow' _ pc.ne']
  have fg := evenCase p q hp large hq ql q1 qm
  have og := ordinary p q hp large hq ql q1 qm
  have sg := special p q hp large hq ql q1 qm
  change M.factorization q=e at val
  change M/q^e=R at rest
  dsimp only at fg og sg
  rw [val,rest] at fg og sg
  by_cases two : s=2
  · have sqz : z^2 ∣ M := by rw [←two];exact ze.trans qe
    have d2 : 2*p*E ∣ z^2-1 := by rw [two] at ok; exact ok
    have lt : z^2 < M := by
      have le := Nat.le_of_dvd (pow_pos hq.pos e) ze
      rw [two] at le
      rw [fact]
      apply le.trans_lt
      simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left big (pow_pos hq.pos e))
    have zm := residues qm (h/s)
    obtain ⟨cut,shape,dc⟩ := short_square po eo (by omega : 1<z) zm d2 ee mp sqz lt
    have wc : W ∣ z+1 := by
      change W ∣ ∑ i ∈ range s, z^i at dw
      rw [two,show (2:ℕ)=1+1 by rfl,sum_range_succ,sum_range_one,pow_zero,pow_one,add_comm] at dw
      exact dw
    have du : 2*W ∣ 2*p*E := by
      rw [mul_assoc];exact Nat.mul_dvd_mul_left _ ((show W ∣ E from ⟨G,gw.symm.trans (mul_comm _ _)⟩).mul_left _)
    have zo : Odd z := Nat.odd_iff.mpr (by change z%8=1 ∨ z%8=7 at zm;omega)
    have prod := Nat.mul_div_cancel' sqz
    have rt : 1 < M/z^2 := by
      by_contra! n
      have := Nat.mul_le_mul_left (z^2) n
      omega
    obtain ⟨ab,mul,ha,hb⟩ := diagonal po (by omega) (by omega : 7 ≤ z) zo (by omega : 0<W)
      wo wc rt (show M=2^p-1 by rfl) prod.symm (du.trans dc) (du.trans ee)
    exact fg hh he small ee er rgt iffH caps order wp wo two wc ab mul ha hb shape cut
  by_cases sw : s ∣ W
  · have sp : s < p := (Nat.le_of_dvd ep (sh.trans he)).trans_lt (by omega)
    obtain ⟨so,sq',g,high,n,lift⟩ := exceptional hs rfl (by omega : h ≠ 0)
      hq.pos hp sp zp zh dw sw wo dg gw c em
    exact sg hh he small ee er rgt iffH caps order wp wo so dw sq' g high sw n lift
  obtain ⟨cop,zo,roots,modulus⟩ := regular hs zp wp wo dw sw
  exact og hh he small ee er rgt iffH caps order wp wo (hs.odd_of_ne_two two)
    dw cop zo roots (modulus two)

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
