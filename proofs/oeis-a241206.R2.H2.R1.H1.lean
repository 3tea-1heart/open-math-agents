import OMAReductions.R_oeis_a241206_R2_H2_R1

-- Credit: @billylubanski (OpenAI Codex, gpt-6.3-astra).
-- OEIS A241206, conjecture by Chai Wah Wu. Statement by @mradon1337,
-- reduction by @ijohanne and bounded split by @walterreade.
-- The finite branch of the leading-nine comparison is considered here.

namespace BLA241206

def source (k d : ℕ) : ℕ := 9 * 10^k + d * ((10^k - 1) / 9)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/oeis-a241206.R1.H1.R1.lean#L17-L46 (via LTS Wiki)
-- The next two lemmas are by @ordinarybob.
namespace A24Decimal
open OMA.S_oeis_a241206

lemma rep_nines (k : ℕ) : Nat.ofDigits 10 (List.replicate k 9) + 1 = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ]
    omega

lemma digits_value (j s d : ℕ) (hd : d ≤ 8) :
    Nat.digits 10 ((10^(j+1+s)-(1+d*10^j))) =
      List.replicate j 9 ++ (9-d) :: List.replicate s 9 := by
  let ds := List.replicate j 9 ++ (9-d) :: List.replicate s 9
  have digits : Nat.digits 10 (Nat.ofDigits 10 ds) = ds := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro x hx
      simp [ds,List.mem_replicate] at hx
      rcases hx with h | h | h <;> omega
    · have nz : ∀ x ∈ ds, x ≠ 0 := by
        intro x hx
        simp [ds,List.mem_replicate] at hx
        rcases hx with h | h | h <;> omega
      intro h
      exact nz _ (List.getLast_mem h)
  have total : Nat.ofDigits 10 ds + (1+d*10^j) = 10^(j+1+s) := by
    simp only [ds,Nat.ofDigits_append,Nat.ofDigits_cons,List.length_replicate,pow_add,pow_one]
    have H := rep_nines j
    have S := congrArg (fun v : ℕ => 10^j*10*v) (rep_nines s)
    have D := congrArg (fun v : ℕ => 10^j*v) (show 9-d+d=9 by omega)
    nlinarith only [H,S,D]
  rw [show 10^(j+1+s)-(1+d*10^j) = Nat.ofDigits 10 ds by omega]
  exact digits

lemma repeated (k d : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * Nat.ofDigits 10 (List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,List.replicate_succ,Nat.ofDigits_cons,ih]
    ring

lemma source_eq {k d p : ℕ} (digits : Nat.digits 10 p = List.replicate k d ++ [9]) :
    p = source k d := by
  have h := rep_nines k
  rw [repeated] at h
  have eq : 10^k - 1 = 9 * Nat.ofDigits 10 (List.replicate k 1) := by omega
  have he := Nat.ofDigits_digits 10 p
  rw [digits,Nat.ofDigits_append,List.length_replicate,Nat.ofDigits_singleton,repeated] at he
  rw [← he,source,eq,Nat.mul_div_cancel_left _ (by decide)]
  ring

def near (k i b : ℕ) : ℕ := 10^(k+1) - 1 - b*10^i

lemma candidate {k i b q : ℕ} (hi : i ≤ k) (hb : b ≤ 8)
    (heq : q = near k i b) (hp : q.Prime) : IsCandidate (k+1) q := by
  have e : k + 1 = i + 1 + (k-i) := by omega
  have dig := digits_value i (k-i) b hb
  rw [← e,← Nat.sub_sub,← show q = 10^(k+1) - 1 - b*10^i from heq] at dig
  refine ⟨hp,?_,9,?_⟩
  · simp [dig]; omega
  · simp only [dig,List.count_append,List.count_cons,List.count_replicate_self]
    split <;> omega

def Wins (k d : ℕ) : Prop :=
  (source k d).Prime → ∃ q, source k d < q ∧ IsCandidate (k+1) q

theorem beat {k d : ℕ} (i b q : ℕ) (hi : i ≤ k) (hb : b ≤ 8)
    (heq : q = near k i b) (hp : q.Prime) (gt : source k d < q) : Wins k d :=
  fun _ => ⟨q,gt,candidate hi hb heq hp⟩

end A24Decimal

namespace A24F

private def expo (d : ℕ) : ℕ → ℕ
  | 0 => 8
  | k + 1 => expo d k * 10 + (9+d)

private def residue (n d : ℕ) : ℕ → ℕ
  | 0 => 2^8 % n
  | k + 1 => ((residue n d k)^10 * 2^(9+d)) % n

private theorem correct (n d k : ℕ) : residue n d k = 2 ^ expo d k % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [residue, expo, ih, pow_add (2:ℕ) (expo d k * 10) (9+d), pow_mul, Nat.mul_mod, Nat.mul_mod ((2^expo d k)^10),
        ← Nat.pow_mod]

private theorem reject {k d p : ℕ} (he : expo d k = p-1)
    (hc : Nat.Coprime 2 p) (hx : residue p d k ≠ 1) : ¬ Nat.Prime p := by
  intro hp
  have hm : 2 ^ (p-1) % p = 1 % p := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact hx (by rw [correct, he, hm, Nat.mod_eq_of_lt hp.one_lt])

private def factors1 : List ℕ :=
  [0, 0, 0, 0, 179, 0, 0, 7, 31, 0, 23, 1229, 0, 7, 19, 0, 0, 0, 0, 7, 0, 0, 0, 31, 0, 7, 113, 0, 293, 17, 0, 7, 19, 0, 1627, 97, 0, 7, 31, 0, 659, 0, 0, 7, 2273, 0, 4349, 0, 0, 7, 19, 0, 29, 31, 0, 7, 0, 0, 33053, 257, 0, 7, 4241, 0, 0, 463, 0, 7, 19, 0, 0, 139, 0, 7, 3947, 0, 23, 17, 0, 7, 29, 0, 0, 31, 0, 7, 19, 0, 0, 59, 0, 7, 0, 0, 0, 1931, 0, 7, 23, 0, 2833, 0, 0, 7, 19, 0, 0, 1013, 0, 7, 2851, 0, 0, 31, 0, 7, 5021, 0, 149, 131, 0, 7, 19, 0, 0, 17, 0, 7, 31, 0, 25343, 97, 0, 7, 0, 0, 29, 0, 0, 7, 19, 0, 23, 31, 0, 7, 29167, 0, 337, 43789, 0, 7, 62011, 0, 607, 0, 0, 7, 19, 0, 0, 0, 0, 7, 23, 0, 3637, 0, 0, 7, 397, 0, 0, 17, 0, 7, 19, 0, 431, 401, 0, 7, 179, 0, 4057, 773, 0, 7, 31, 0, 3677, 167, 0, 7, 19, 0, 6529, 0, 0, 7, 0, 0, 1783, 31, 0, 7, 0, 0, 23, 139, 0, 7, 19, 0, 2521, 227, 0, 7, 31, 0, 29, 17, 0, 7, 1759, 0, 1163, 97, 0, 7, 19, 0, 359, 31, 0, 7, 0, 0, 0, 0, 0, 7, 26953, 0, 2243, 389, 0, 7, 19, 0, 113, 7793, 0, 7, 24499, 0, 653, 0, 0, 7, 487, 0, 30557, 31, 0, 7, 19, 0, 0, 17, 0, 7, 0, 0, 23, 0, 0, 7, 31, 0, 1303, 0, 0, 7, 19, 0, 367, 18713, 0, 7, 10529, 0, 2633, 31, 0, 7, 23, 0, 0, 1483, 0]

private def factors7 : List ℕ :=
  [0, 0, 0, 0, 0, 43, 0, 107, 12497, 0, 181, 0, 0, 47, 17, 0, 23, 61, 0, 0, 29, 0, 229, 103, 0, 1117, 43, 0, 0, 0, 0, 0, 35851, 0, 16427, 401, 0, 0, 23, 0, 59, 39317, 0, 0, 157, 0, 17, 43, 0, 0, 0, 0, 0, 0, 0, 0, 9613, 0, 797, 47, 0, 587, 17, 0, 503, 2657, 0, 0, 43, 0, 7561, 223, 0, 0, 0, 0, 29, 61, 0, 0, 0, 0, 23, 71, 0, 0, 67957, 0, 0, 43, 0, 103, 0, 0, 17, 941, 0, 97, 59, 0, 823, 233, 0, 0, 23, 0, 149, 2053, 0, 5087, 17, 0, 439, 107, 0, 0, 0, 0, 71, 0, 0, 193, 157, 0, 8951, 103, 0, 347, 4159, 0, 2267, 43, 0, 179, 109, 0, 2393, 61, 0, 0, 2851, 0, 17, 115571, 0, 197, 21611, 0, 23, 0, 0, 47, 43, 0, 739, 0, 0, 389, 17, 0, 29, 0, 0, 461, 26713, 0, 107, 547, 0, 379, 23, 0, 142369, 43, 0, 433, 409, 0, 0, 263, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 17, 1319, 0, 97, 43, 0, 0, 47, 0, 4519, 157, 0, 0, 0, 0, 0, 17, 0, 4523, 9587, 0, 131, 4421, 0, 23, 43, 0, 0, 1409, 0, 0, 499, 0, 71, 4357, 0, 167, 103, 0, 0, 113, 0, 37357, 1193, 0, 401, 23, 0, 17, 0, 0, 3251, 109, 0, 29, 367, 0, 577, 659, 0, 229, 0, 0, 827, 17, 0, 9859, 43, 0, 0, 0, 0, 829, 0, 0, 0, 4517, 0, 0, 1621, 0, 0, 29, 0, 0, 2153, 0, 32573, 43, 0, 23, 0, 0, 0, 2837, 0, 17, 991, 0, 47, 6421, 0, 0, 71, 0, 103, 0, 0, 769, 43, 0]

def survivors : List (ℕ × ℕ) :=
  [(2, 1), (2, 7), (4, 7), (5, 1), (19, 7), (20, 1), (28, 7), (41, 1), (47, 1), (73, 7), (92, 1), (161, 1), (203, 7), (220, 7), (274, 7), (292, 7)]


private def factor (k d : ℕ) := (if d = 1 then factors1 else factors7).getD k 0

private def check (k d : ℕ) : Bool :=
  if k < 2 ∨ 3 ∣ k then true
  else if (k,d) ∈ survivors then true
  else
    let p := source k d
    let a := factor k d
    if a = 0 then decide (expo d k = p-1 ∧ Nat.Coprime 2 p ∧ residue p d k ≠ 1)
    else decide (1 < a ∧ a < p ∧ p % a = 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 301).all (fun k => check k 1 && check k 7) = true := by
  decide +kernel

theorem classify {k d : ℕ} (hu : k ≤ 300) (hl : 2 ≤ k) (h3 : ¬ 3 ∣ k)
    (hd : d = 1 ∨ d = 7) (hp : Nat.Prime (source k d)) : (k,d) ∈ survivors := by
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr (by omega))
  have good : check k d = true := by
    rcases hd with rfl|rfl
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2
  by_contra miss
  unfold check at good
  rw [if_neg (show ¬ (k < 2 ∨ 3 ∣ k) by omega), if_neg miss] at good
  dsimp only at good
  split at good
  · obtain ⟨he,hc,hx⟩ := of_decide_eq_true good
    exact reject he hc hx hp
  · obtain ⟨ha,hb,hm⟩ := of_decide_eq_true good
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hm) with he|he
    · exact (ne_of_gt ha) he
    · exact (ne_of_lt hb) he

end A24F

-- The Q arithmetic, reduction map, binary powering and gcd guard are from
-- @survexman's A050412 proofs, as reused by @billylubanski.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f2a3ee5a6f158b909345204cf745afe7fd28660/proofs/oeis-a050412.R1.H2.R2.H1.R1.H1.lean
-- The norm-one order bound and decimal certificate below use only a
-- large power of ten, with no condition on the remaining cofactor.
namespace A241206Ten
structure Q (n D : ℕ) where
  x : ZMod n
  y : ZMod n

theorem Q.ext {n D : ℕ} {a b : Q n D} (h1 : a.x = b.x) (h2 : a.y = b.y) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  rw [h1, h2]

instance (n D : ℕ) : DecidableEq (Q n D) := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.y = b.y) ⟨fun h => Q.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance (n D : ℕ) : Mul (Q n D) := ⟨fun u v => ⟨u.x * v.x + (D : ZMod n) * (u.y * v.y), u.x * v.y + u.y * v.x⟩⟩
instance (n D : ℕ) : One (Q n D) := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_x {n D : ℕ} (u v : Q n D) : (u * v).x = u.x * v.x + (D : ZMod n) * (u.y * v.y) := rfl
@[simp] theorem mul_y {n D : ℕ} (u v : Q n D) : (u * v).y = u.x * v.y + u.y * v.x := rfl
@[simp] theorem one_x {n D : ℕ} : (1 : Q n D).x = 1 := rfl
@[simp] theorem one_y {n D : ℕ} : (1 : Q n D).y = 0 := rfl

instance (n D : ℕ) : Monoid (Q n D) where
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp

def Q.map {n r : ℕ} (D : ℕ) (h : r ∣ n) : Q n D →* Q r D where
  toFun q := ⟨ZMod.castHom h (ZMod r) q.x, ZMod.castHom h (ZMod r) q.y⟩
  map_one' := by
    apply Q.ext
    · exact map_one (ZMod.castHom h (ZMod r))
    · exact map_zero (ZMod.castHom h (ZMod r))
  map_mul' u v := by
    apply Q.ext
    · simp only [mul_x, map_add, map_mul, map_natCast]
    · simp only [mul_y, map_add, map_mul]

@[simp] theorem map_x {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).x = ZMod.castHom h (ZMod r) q.x := rfl
@[simp] theorem map_y {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).y = ZMod.castHom h (ZMod r) q.y := rfl

/-! Nat-level arithmetic. -/

def pmul (N D : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + D * (u.2 * v.2)) % N, (u.1 * v.2 + u.2 * v.1) % N)

def ppow (N D : ℕ) (u : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % N, 0)
  | f + 1, e => if e = 0 then (1 % N, 0) else
      if e % 2 = 0 then pmul N D (ppow N D u f (e / 2)) (ppow N D u f (e / 2))
      else pmul N D (pmul N D (ppow N D u f (e / 2)) (ppow N D u f (e / 2))) u

def toQ (N D : ℕ) (u : ℕ × ℕ) : Q N D := ⟨u.1, u.2⟩

theorem toQ_pmul (N D : ℕ) (u v : ℕ × ℕ) : toQ N D (pmul N D u v) = toQ N D u * toQ N D v := by
  apply Q.ext <;> simp [toQ, pmul, ZMod.natCast_mod]

theorem toQ_one (N D : ℕ) : toQ N D (1 % N, 0) = 1 := by
  apply Q.ext <;> simp [toQ, ZMod.natCast_mod]

theorem toQ_ppow (N D : ℕ) (u : ℕ × ℕ) : ∀ f e, e < 2 ^ f → toQ N D (ppow N D u f e) = toQ N D u ^ e := by
  intro f
  induction f with
  | zero => intro e he; rw [show e = 0 by simpa using he]; simp [ppow, toQ_one]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [ppow, toQ_one]
    have hs : toQ N D u ^ e = toQ N D u ^ (e / 2) * toQ N D u ^ (e / 2) * toQ N D u ^ (e % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have ih' := ih (e / 2) (by rw [pow_succ] at he; omega)
    rw [ppow, if_neg h0]
    split_ifs with h2
    · rw [toQ_pmul, ih', hs, h2, pow_zero, mul_one]
    · rw [toQ_pmul, toQ_pmul, ih', hs, show e % 2 = 1 by omega, pow_one]

/-- If the image of `toQ w` in `Q r D` is `1`, then `r ∣ (w.1 + N - 1) % N`. -/
theorem gcd_guard {N D r : ℕ} (hN : 1 ≤ N) (hr : r.Prime) (hrN : r ∣ N) (w : ℕ × ℕ)
    (hg : Nat.gcd ((w.1 + N - 1) % N) N = 1) : Q.map D hrN (toQ N D w) ≠ 1 := by
  intro h
  have hx := congrArg Q.x h
  simp only [map_x, toQ, one_x, map_natCast] at hx
  have h0 : (((w.1 + N - 1) % N : ℕ) : ZMod r) = 0 := by
    have e : (((w.1 + N - 1) % N : ℕ) : ZMod r) = ((w.1 + N - 1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hrN)
    rw [e, Nat.cast_sub (by omega), Nat.cast_add, hx, (ZMod.natCast_eq_zero_iff N r).mpr hrN]
    simp
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.dvd_gcd h0 hrN
  rw [hg] at this
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)
def qnorm {r D : ℕ} (w : Q r D) : ZMod r :=
  w.x ^ 2 - (D : ZMod r) * w.y ^ 2

lemma norm_mul {r D : ℕ} (u v : Q r D) :
    qnorm (u * v) = qnorm u * qnorm v := by
  simp only [qnorm,mul_x,mul_y]
  ring

lemma norm_pows {r D : ℕ} {w : Q r D} (hw : qnorm w = 1) (i : ℕ) :
    qnorm (w ^ i) = 1 := by
  induction i with
  | zero => simp [qnorm]
  | succ i ih => rw [pow_succ,norm_mul,ih,hw,one_mul]

/-- A y-coordinate determines x up to sign. Use one bit to distinguish
the two choices, even in characteristic two. -/
def code {r D : ℕ} (w : Q r D) : ZMod r × Bool :=
  (w.y, decide (w.x.val ≤ (-w.x).val))

lemma code_inj {r D : ℕ} [Fact r.Prime] {u v : Q r D}
    (hu : qnorm u = 1) (hv : qnorm v = 1) (h : code u = code v) : u = v := by
  have hy : u.y = v.y := congrArg Prod.fst h
  have hs : decide (u.x.val ≤ (-u.x).val) = decide (v.x.val ≤ (-v.x).val) :=
    congrArg Prod.snd h
  unfold qnorm at hu hv
  rw [hy] at hu
  have hx : u.x ^ 2 = v.x ^ 2 := sub_left_inj.mp (hu.trans hv.symm)
  apply Q.ext _ hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with he | he
  · exact he
  · rw [he, neg_neg] at hs
    apply ZMod.val_injective r
    rw [he]
    simp only [decide_eq_decide] at hs
    omega

lemma order_bound {r D : ℕ} [Fact r.Prime] {w : Q r D}
    (hw : qnorm w = 1) : orderOf w ≤ 2*r := by
  let f : Fin (orderOf w) → ZMod r × Bool := fun i => code (w ^ (i : ℕ))
  have hf : Function.Injective f := by
    intro i j h
    have he : w ^ (i : ℕ) = w ^ (j : ℕ) := code_inj (norm_pows hw _) (norm_pows hw _) h
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt he)
  simpa [Fintype.card_prod,ZMod.card,mul_comm] using Fintype.card_le_of_injective f hf

theorem decimal_prime {N D i F : ℕ} (u : ℕ × ℕ)
    (hN : 2 ≤ N) (hbig : 4*N < (10^i)^2) (hf : 10^i < 2^F)
    (hnorm : (u.1 ^ 2) % N = (1 + D*u.2^2) % N)
    (hfull : ppow N D u F (10^i) = (1 % N,0))
    (hg : ∀ q ∈ [2,5], Nat.gcd (((ppow N D u F (10^i / q)).1 + N - 1) % N) N = 1) :
    N.Prime := by
  by_contra hcomp
  set r := N.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hsq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  let w := Q.map D hrN (toQ N D u)
  have hw : qnorm w = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hnorm
    have he' := congrArg (ZMod.castHom hrN (ZMod r)) he
    simp only [map_natCast] at he'
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at he'
    simp only [w,qnorm,map_x,map_y,toQ,map_natCast]
    exact sub_eq_iff_eq_add.mpr he'
  have hw1 : w ^ (10^i) = 1 := by
    unfold w
    rw [← map_pow,← toQ_ppow N D u F _ hf,hfull,toQ_one,map_one]
  have ho : orderOf w = 10^i := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hw1
    intro q hq hd
    have hm : q ∈ [2,5] := by
      have h := hq.dvd_of_dvd_pow hd
      rw [show (10 : ℕ) = 2*5 by rfl] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
        simp [this]
    unfold w
    rw [← map_pow,← toQ_ppow N D u F _ (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact gcd_guard (by omega) hr hrN _ (hg q hm)
  have hle := order_bound hw
  rw [ho] at hle
  nlinarith [Nat.mul_self_le_mul_self hle]
end A241206Ten

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_19 : Nat.Prime 99995999999999999999 := by
  exact A241206Ten.decimal_prime (D:=99) (i:=15) (F:=50)
    (1502935233424073578,63845792019996924895)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_20 : Nat.Prime 989999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=35) (i:=19) (F:=64)
    (429889319423113742339,677016968464704416447)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_28 : Nat.Prime 99949999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=99) (i:=25) (F:=84)
    (44473986662371774473385519272,81890926805604867552113493861)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_41 : Nat.Prime 999919999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=24) (i:=37) (F:=123)
    (6492278686730057159034730347582889867246,273115128950678119238894952219792094501755)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_47 : Nat.Prime 919999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=3) (i:=46) (F:=153)
    (841790261051311370607096723572357290287974809269,526751796371544078833423566810504717197292029959)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_73 : Nat.Prime 99999999995999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=99) (i:=63) (F:=210)
    (53506183041715832883415598725975384264723894579526085803921110636565474279,43199117677129996212331489782206564714610909684476176451807826971141800978)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_92 : Nat.Prime 999959999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=99) (i:=88) (F:=293)
    (662171360983812520974112841276090884036229639570870447966640926114033357363820400967867501235,426527033413579824116437796662353015834917505931460123756520005804315809501468530599753980531)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_161 : Nat.Prime 999919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=24) (i:=157) (F:=522)
    (80536042170718994616865023326579532176972034777602289595649453613616244326192393462777776139512135676109186610027783622380442920320424717347461654457396183544636,32528515176534462660638813947587953167273106845807867669483689225913477740274861971527075972097325197197982810036785112141950784249765468512587307448069186144710)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_203 : Nat.Prime 999999999999999999994999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=3) (i:=183) (F:=608)
    (368765873691738790051236710689478345908019048829170724459053061953807013159767498103955460407411016675081996055234280348776066316068793849545120857100602360874175734328710184494577073772589113993687317558,764399243073642605297032578353302160304014121892795291554387006389218312935300243582115539991084279093832608795099800317028851953592725434656485924607295370016737877895770304905251748337874189892635173964)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_220 : Nat.Prime 99999999999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=3) (i:=196) (F:=652)
    (95585107164158663599304968839200210325235166628135601519706849221775159234289581863248104939210584327863279958733594537684884139800838147954172653749132268317410284682281869005688156973974743974689745804973634995520491110,74999838975310736936659887538593360272271312269309134762881997207488899725460713572260026386594870118061830358823664062441701143138114149618858598871759712490244081135430663041889165653397446246058982446984844155342847314)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_274 : Nat.Prime 99599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=99) (i:=272) (F:=904)
    (60431848251881094909200329184023142823987811952358956249869058708515599256108803011916904856953018651003918077370828539601611679543077746526605583243144533708241906178520637016214138058819470415033637564605814860232850667689517397026991516043352344540787007275615079654048554,59936025700622136985791070474582529688804288424595992645313447065141534037250614752184818498372146631947582324169653320919971310183647322830958863806676005227676464204658625249170655494448222403532347737117583934258460025875264753565773486266514879839370578205283697624915245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem witness_292 : Nat.Prime 99999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  exact A241206Ten.decimal_prime (D:=143) (i:=264) (F:=877)
    (68118247929424903215675651734661787656187898792781242590044608507161564589433582178530211161270443616377864678085158924194648486460430151625136179835148492016372304161347872200343841752321903000666412121700275718492301580539976140874449850480923158302618949163726851991346009126793245835582779,472187020272331124904312110009184472360009387655316318886242882747809582238087693434537039848687392124901119832057219027951347418339776455862140937510529089450257503144715953062589318907454059075948560690564586438714076919281359929956765038589745080445632159923340828323850211894834700330623)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness_2 : Nat.Prime 997 := by norm_num

theorem witness_4 : Nat.Prime 98999 := by norm_num

theorem witness_5 : Nat.Prime 989999 := by norm_num

end BLA241206

open BLA241206

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a241206_R2_H2_R1.H1 := by
  intro k d p hi lo h3 hd hp digits
  have eq := A24Decimal.source_eq digits
  subst p
  have allowed := A24F.classify hi lo h3 hd hp
  simp only [A24F.survivors,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact A24Decimal.beat (k:=2) (d:=1) 0 2 997
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_2 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=2) (d:=7) 0 2 997
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_2 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=4) (d:=7) 3 1 98999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_4 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=5) (d:=1) 4 1 989999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_5 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=19) (d:=7) 15 4 99995999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_19 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=20) (d:=1) 19 1 989999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_20 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=28) (d:=7) 25 5 99949999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_28 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=41) (d:=1) 37 8 999919999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_41 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=47) (d:=1) 46 8 919999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_47 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=73) (d:=7) 63 4 99999999995999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_73 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=92) (d:=1) 88 4 999959999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_92 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=161) (d:=1) 157 8 999919999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_161 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=203) (d:=7) 183 5 999999999999999999994999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_203 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=220) (d:=7) 196 2 99999999999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_220 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=274) (d:=7) 272 4 99599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_274 (by decide +kernel) hp
  · exact A24Decimal.beat (k:=292) (d:=7) 264 1 99999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
      (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_292 (by decide +kernel) hp
