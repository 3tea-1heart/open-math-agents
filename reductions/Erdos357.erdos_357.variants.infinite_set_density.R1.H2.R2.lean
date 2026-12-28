import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R1

-- Reduction Erdos357.erdos_357.variants.infinite_set_density.R1.H2.R2 of step Erdos357.erdos_357.variants.infinite_set_density.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1_H2_R2

open Finset
open scoped Classical

/- Theorem finite126 proves H1. Take a long finite list of comparable,
pairwise coprime block lengths. At each integer m consider its quotients
by the listed lengths. If two periodic windows have the same span and
the same initial residue modulo that span, shifting the starts produces
two blocks of different lengths with the same sum. Counting quotients
bounds the number of such windows uniformly in the cutoff.
H2 remains open for sets of positive upper density with uniformly few
long periodic windows.
Source: https://users.renyi.hu/~p_erdos/1977-27.pdf#page=28
The two local-period lemmas and the estimate for a single row adapt
our argument for a different avoidance condition in Erdős 839.
Source: https://github.com/lefttosolve2/open-math-agents/pull/389234
-/

private theorem period839 {a : ℕ → ℕ} {u P d H : ℕ}
    (loc : ∀ l ≤ H, a (u+l+P) = a (u+l)+d)
    (q r : ℕ) (within : q*P + r ≤ H) :
    a (u + (q*P+r)) = a (u+r) + q*d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at within
    have le : q*P+r ≤ H := by omega
    rw [Nat.succ_mul, show u + (q*P+P+r) = u+(q*P+r)+P by omega,
      loc _ le, ih le, Nat.succ_mul, add_assoc]

/-- Every full period in a forward sum makes the same contribution modulo d. -/
private theorem periods_sum839 {a : ℕ → ℕ} {u P d H : ℕ}
    (loc : ∀ l ≤ H, a (u+l+P) = a (u+l)+d)
    (q : ℕ) (within : q*P ≤ H) :
    ∃ z : ℕ, (∑ l ∈ range (q*P), a (u+(l+1))) =
      q * (∑ l ∈ range P, a (u+(l+1))) + z*d := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at within
    obtain ⟨z,hz⟩ := ih (by omega)
    have chunk : (∑ l ∈ range P, a (u+(q*P+l+1))) =
        ∑ l ∈ range P, (a (u+(l+1)) + q*d) := by
      refine sum_congr rfl fun l hl => ?_
      have := mem_range.mp hl
      rw [add_assoc (q*P),period839 loc q (l+1) (by omega)]
    refine ⟨z+P*q,?_⟩
    rw [Nat.succ_mul, sum_range_add, hz, chunk, sum_add_distrib, sum_const,
      card_range, smul_eq_mul, Nat.succ_mul]
    ring


/-- A block length b congruent to 1 modulo P*d returns the residue
of its first entry. Its sum lies close to the scaled integer m. -/
theorem row126 {a : ℕ → ℕ} (ha : StrictMono a)
    {P d b i H m : ℕ} (pp : 0 < P) (bp : 0 < b) (dv : P*d ∣ b-1)
    (wide : b ≤ H) (loc : ∀ l ≤ H, a (i+l+P) = a (i+l)+d) (hit : a i = m/b) :
    let S := ∑ l ∈ range b, a (i+l)
    m ≤ S ∧ S ≤ m+b*b*d ∧ S % d = a i % d := by
  intro S
  have lb : b*a i ≤ m := by rw [hit];exact Nat.mul_div_le _ _
  have ub : m < b*(a i+1) := by
    rw [hit,mul_comm]
    exact (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _)
  have split : S = (∑ l ∈ range (b-1), a (i+(l+1))) + a i := by
    unfold S
    conv_lhs => rw [show b = (b-1)+1 by omega]
    rw [sum_range_succ',Nat.add_zero]
  have lower : m ≤ S := by
    have c : (∑ _l ∈ range (b-1), (a i + 1)) ≤
        ∑ l ∈ range (b-1), a (i+(l+1)) :=
      sum_le_sum (fun l _ => ha (show i < i+(l+1) by omega))
    rw [sum_const,card_range,smul_eq_mul] at c
    rw [show b*(a i+1) = (b-1)*(a i+1) + (a i+1) by
      rw [← Nat.succ_mul, show (b-1).succ = b by omega]] at ub
    omega
  have upper : S ≤ m + b*b*d := by
    have each (l : ℕ) (hl : l ≤ b) : a (i+l) ≤ a i + l*d := by
      induction l with
      | zero => simp
      | succ l ih =>
        have le := ha.monotone (show i+(l+1) ≤ i+l+P by omega)
        rw [loc _ (by omega)] at le
        rw [Nat.succ_mul]
        have := ih (by omega)
        omega
    have c : S ≤ ∑ _l ∈ range b, (a i + b*d) := by
      refine sum_le_sum fun l hl => ?_
      have le := (mem_range.mp hl).le
      exact (each l le).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d le) _)
    rw [sum_const,card_range,smul_eq_mul,Nat.mul_add,← Nat.mul_assoc] at c
    omega
  have cong : S % d = a i % d := by
    obtain ⟨q,hq⟩ := dv
    have len : b-1 = q*d*P := by rw [hq]; ring
    obtain ⟨z,hz⟩ := periods_sum839 loc (q*d) (by omega)
    have t : S = ((q * (∑ l ∈ range P, a (i+(l+1)))) + z)*d + a i := by
      rw [split,len,hz]
      ring
    rw [t,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  exact ⟨lower,upper,cong⟩

theorem move126 {a : ℕ → ℕ} {P d b i H : ℕ}
    (loc : ∀ l ≤ H, a (i+l+P) = a (i+l)+d)
    (r : ℕ) (fits : r*P+b ≤ H) :
    (∑ t ∈ Ico (i+r*P) (i+r*P+b), a t) =
      (∑ l ∈ range b, a (i+l)) + r*b*d := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have eq : (∑ l ∈ range b, a (i+r*P+l)) =
      ∑ l ∈ range b, (a (i+l)+r*d) := by
    refine sum_congr rfl fun l hl => ?_
    have := mem_range.mp hl
    rw [add_assoc,period839 loc r l (by omega)]
  rw [eq,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  ring

/-- A finite family of comparable coprime lengths. Including L! in the
common step ensures that every index difference divides that step. -/
theorem lengths126 (P D L : ℕ) (pp : 0 < P) :
    ∃ B : ℕ, ∃ f : ℕ → ℕ, 0 < B ∧ StrictMono f ∧
      (∀ i < L, B ≤ f i ∧ f i ≤ 2*B ∧ P*D.factorial ∣ f i - 1) ∧
      (∀ i j : ℕ, i < j → j < L → Nat.Coprime (f i) (f j)) := by
  let M := P*D.factorial*L.factorial
  let f := fun i : ℕ => (L+i+1)*M+1
  have mp : 0 < M := Nat.mul_pos (Nat.mul_pos pp (Nat.factorial_pos D)) (Nat.factorial_pos L)
  have mono : StrictMono f := by
    intro i j ij
    have := Nat.mul_lt_mul_of_pos_right (show L+i+1 < L+j+1 by omega) mp
    unfold f
    omega
  refine ⟨f 0,f,by unfold f; omega,mono,?_,?_⟩
  · intro i il
    refine ⟨mono.monotone (Nat.zero_le _),?_,?_⟩
    · have h := Nat.mul_le_mul_right M (show L+i+1 ≤ 2*(L+0+1) by omega)
      rw [Nat.mul_assoc] at h
      unfold f
      omega
    · unfold f
      rw [Nat.add_sub_cancel]
      have h : P*D.factorial ∣ M := dvd_mul_right _ _
      exact h.mul_left _
  intro i j ij jl
  apply Nat.coprime_of_dvd
  intro p pr pi pj
  have diff : f i + (j-i)*M = f j := by
    unfold f
    rw [add_right_comm, ← Nat.add_mul, show L+i+1+(j-i) = L+j+1 by omega]
  have pd : p ∣ (j-i)*M := (Nat.dvd_add_iff_right pi).mpr (diff.symm ▸ pj)
  have pm : p ∣ M := by
    rcases pr.dvd_mul.mp pd with h|h
    · have fac : j-i ∣ L.factorial := Nat.dvd_factorial (by omega) (by omega)
      exact (h.trans fac).mul_left _
    exact h
  exact pr.not_dvd_one ((Nat.dvd_add_iff_right (pm.mul_left (L+i+1))).mpr pi)

private theorem alignForward126 {R b c d X Y : ℕ} (bp : 0 < b) (cp : 0 < c)
    (dp : 0 < d) (cop : Nat.Coprime b c) (res : X % d = Y % d)
    (xy : X ≤ Y) (near : Y ≤ X+R) :
    ∃ r s : ℕ, r ≤ c*(R+1) ∧ s ≤ b*(R+1) ∧ X+r*b*d = Y+s*c*d := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' xy).mp (show X ≡ Y [MOD d] from res)
  have ur : u ≤ R := (Nat.le_mul_of_pos_left u dp).trans (by omega)
  let w := Nat.chineseRemainder cop 0 u
  let z := w.val + R*b*c
  have large : u ≤ z := calc
    u ≤ R := ur
    _ ≤ R*b := Nat.le_mul_of_pos_right _ bp
    _ ≤ R*b*c := Nat.le_mul_of_pos_right _ cp
    _ ≤ z := Nat.le_add_left _ _
  have small : z ≤ b*c*(R+1) := by
    have le : w.val ≤ b*c := (Nat.chineseRemainder_lt_mul cop 0 u bp.ne' cp.ne').le
    exact (Nat.add_le_add_right le (R*b*c)).trans_eq (by ring)
  have db : b ∣ z :=
    dvd_add (Nat.modEq_zero_iff_dvd.mp w.prop.1)
      (dvd_mul_of_dvd_left (dvd_mul_left b R) c)
  have dc : c ∣ z-u :=
    (Nat.modEq_iff_dvd' large).mp (Nat.modEq_add_mul_modulus_iff.mpr w.prop.2.symm)
  obtain ⟨r,hr⟩ := db
  obtain ⟨s,hs⟩ := dc
  refine ⟨r,s,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ bp
    rw [← hr, ← Nat.mul_assoc]
    exact small
  · apply Nat.le_of_mul_le_mul_left _ cp
    rw [← hs, ← Nat.mul_assoc, Nat.mul_comm c b]
    exact (Nat.sub_le _ _).trans small
  · have eq : r*b = u + s*c := by
      rw [Nat.mul_comm r b, Nat.mul_comm s c, ← hr, ← hs, Nat.add_sub_of_le large]
    rw [eq, Nat.add_mul, Nat.mul_comm u d, ← hu, ← Nat.add_assoc, Nat.add_sub_of_le xy]

/-- Two nearby starting sums that agree modulo a common increment can
be made equal by adding bounded multiples of their respective steps. -/
theorem align126 {R b c d X Y : ℕ} (bp : 0 < b) (cp : 0 < c) (dp : 0 < d)
    (cop : Nat.Coprime b c) (res : X % d = Y % d)
    (near : X ≤ Y+R) (near' : Y ≤ X+R) :
    ∃ r s : ℕ, r ≤ c*(R+1) ∧ s ≤ b*(R+1) ∧ X+r*b*d = Y+s*c*d := by
  rcases le_total X Y with h|h
  · exact alignForward126 bp cp dp cop res h near'
  obtain ⟨s,r,hs,hr,eq⟩ := alignForward126 cp bp dp cop.symm res.symm h near
  exact ⟨r,s,hr,hs,eq.symm⟩

-- Each admitted quotient supplies at least B integers. All these blocks
-- fit inside the same interval of length N*(2*B).
theorem pack126 {L B C N : ℕ} (bp : 0 < B) (f : ℕ → ℕ)
    (bd : ∀ i < L, B ≤ f i ∧ f i ≤ 2*B)
    (G : Finset ℕ) (sub : G ⊆ range N)
    (few : ∀ m : ℕ, ((range L).filter fun i => m / f i ∈ G).card ≤ C) :
    L * G.card ≤ 2*C*N := by
  let R := range (N*(2*B))
  have row (i : ℕ) (hi : i ∈ range L) :
      G.card * B ≤ (R.filter fun m => m / f i ∈ G).card := by
    obtain ⟨low,high⟩ := bd i (mem_range.mp hi)
    have d := bp.trans_le low
    let g := fun v : ℕ × ℕ => v.2 + v.1 * f i
    have quot (v : ℕ × ℕ) (hv : v ∈ G ×ˢ range B) : g v / f i = v.1 := by
      have small := (mem_range.mp (mem_product.mp hv).2).trans_le low
      unfold g
      rw [Nat.add_mul_div_right _ _ d, Nat.div_eq_of_lt small, zero_add]
    refine le_trans (b := (G ×ˢ range B).card) (by rw [card_product, card_range]) ?_
    apply card_le_card_of_injOn g
    · intro v hv
      obtain ⟨hit,rem⟩ := mem_product.mp hv
      have full := Nat.mul_le_mul (Nat.succ_le_of_lt (mem_range.mp (sub hit))) high
      rw [Nat.succ_mul] at full
      refine mem_filter.mpr ⟨mem_range.mpr ?_, (quot v hv).symm ▸ hit⟩
      have lt := mem_range.mp rem
      unfold g
      omega
    · intro v hv w hw eq
      have same : v.1 = w.1 := by rw [← quot v hv, ← quot w hw, eq]
      refine Prod.ext same ?_
      unfold g at eq
      rw [same] at eq
      exact Nat.add_right_cancel eq
  apply Nat.le_of_mul_le_mul_right _ bp
  calc
    _ = ∑ _i ∈ range L, G.card * B := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
    _ ≤ ∑ i ∈ range L, (R.filter fun m => m / f i ∈ G).card := sum_le_sum row
    _ = ∑ m ∈ R, ((range L).filter fun i => m / f i ∈ G).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _m ∈ R, C := sum_le_sum fun m _ => few m
    _ = 2*C*N*B := by unfold R; rw [sum_const, card_range, smul_eq_mul]; ring

/-- Two local periods can have different index lengths p and q. With
a common span d and a common starting residue, the block sums align
after moving each start by a bounded number of its own periods. -/
theorem collision126 {a : ℕ → ℕ} (ha : StrictMono a)
    (uniq : ∀ i j u v : ℕ, i < j → u < v →
      (∑ t ∈ Ico i j, a t) = (∑ t ∈ Ico u v, a t) → i = u ∧ j = v)
    {B D R m i j b c p q d H : ℕ}
    (area : 2*B*(2*B)*D ≤ R) (wide : 2*B*(R+1)*D + 2*B ≤ H)
    (bp : 0 < b) (bb : b ≤ 2*B) (cp : 0 < c) (cc : c ≤ 2*B)
    (ne : b < c) (cop : Nat.Coprime b c)
    (pp : 0 < p) (pd : p ≤ D) (qp : 0 < q) (qd : q ≤ D)
    (dp : 0 < d) (dd : d ≤ D)
    (db : p*d ∣ b-1) (dc : q*d ∣ c-1)
    (lo : ∀ l ≤ H, a (i+l+p) = a (i+l)+d)
    (hi : ∀ l ≤ H, a (j+l+q) = a (j+l)+d)
    (xi : a i = m/b) (xj : a j = m/c) (res : a i % d = a j % d) : False := by
  obtain ⟨lx,ux,rx⟩ := row126 ha pp bp db (by omega) lo xi
  obtain ⟨ly,uy,ry⟩ := row126 ha qp cp dc (by omega) hi xj
  have capx := (Nat.mul_le_mul (Nat.mul_le_mul bb bb) dd).trans area
  have capy := (Nat.mul_le_mul (Nat.mul_le_mul cc cc) dd).trans area
  obtain ⟨r,s,rb,sb,eq⟩ := align126 (R := R) bp cp dp cop
    (rx.trans (res.trans ry.symm)) (by omega) (by omega)
  have ri : r*p+b ≤ H :=
    (Nat.add_le_add (Nat.mul_le_mul (rb.trans (Nat.mul_le_mul_right _ cc)) pd) bb).trans wide
  have sj : s*q+c ≤ H :=
    (Nat.add_le_add (Nat.mul_le_mul (sb.trans (Nat.mul_le_mul_right _ bb)) qd) cc).trans wide
  have clash := (move126 lo r ri).trans (eq.trans (move126 hi s sj).symm)
  obtain ⟨e,g⟩ := uniq _ _ _ _ (by omega) (by omega) clash
  omega

/-- Sampling one integer at all the chosen lengths never gives more
qualifying quotients than the number of possible span-residue pairs. -/
theorem quot126 {a : ℕ → ℕ} (ha : StrictMono a)
    (uniq : ∀ i j u v : ℕ, i < j → u < v →
      (∑ t ∈ Ico i j, a t) = (∑ t ∈ Ico u v, a t) → i = u ∧ j = v)
    {B D R L H : ℕ} (bp : 0 < B) (f : ℕ → ℕ) (mono : StrictMono f)
    (bounds : ∀ i < L, B ≤ f i ∧ f i ≤ 2*B ∧ D.factorial*D.factorial ∣ f i - 1)
    (pairs : ∀ i j : ℕ, i < j → j < L → Nat.Coprime (f i) (f j))
    (area : 2*B*(2*B)*D ≤ R) (wide : 2*B*(R+1)*D + 2*B ≤ H)
    (G : Finset ℕ) (tagged : ∀ x ∈ G, ∃ t p d : ℕ, a t = x ∧
      0 < p ∧ p ≤ D ∧ 0 < d ∧ d ≤ D ∧ ∀ l ≤ H, a (t+l+p) = a (t+l)+d)
    (m : ℕ) :
    ((range L).filter fun i => m / f i ∈ G).card ≤ (D+1)*(D+1) := by
  let A := (range L).filter fun i => m / f i ∈ G
  have tags : ∀ i ∈ A, ∃ t p d : ℕ, a t = m / f i ∧
      0 < p ∧ p ≤ D ∧ 0 < d ∧ d ≤ D ∧ ∀ l ≤ H, a (t+l+p) = a (t+l)+d :=
    fun i hi => tagged _ (mem_filter.mp hi).2
  choose! t p d hit pp pl dp dl run using tags
  let tag (i : ℕ) := (d i,a (t i) % d i)
  have dv (i : ℕ) (hi : i ∈ A) : p i * d i ∣ f i - 1 :=
    (Nat.mul_dvd_mul (Nat.dvd_factorial (pp i hi) (pl i hi))
      (Nat.dvd_factorial (dp i hi) (dl i hi))).trans
        (bounds i (mem_range.mp (mem_filter.mp hi).1)).2.2
  have diff (i j : ℕ) (ai : i ∈ A) (aj : j ∈ A) (ij : i < j)
      (eq : tag i = tag j) : False := by
    have same : d i = d j := congrArg Prod.fst eq
    have res : a (t i) % d i = a (t j) % d j := congrArg Prod.snd eq
    have JL := mem_range.mp (mem_filter.mp aj).1
    obtain ⟨il,iu,_⟩ := bounds i (ij.trans JL)
    obtain ⟨jl,ju,_⟩ := bounds j JL
    have di := dv i ai
    have ri := run i ai
    rw [same] at di ri res
    exact collision126 ha uniq area wide (bp.trans_le il) iu (bp.trans_le jl) ju
      (mono ij) (pairs i j ij JL) (pp i ai) (pl i ai) (pp j aj) (pl j aj)
      (dp j aj) (dl j aj) di (dv j aj) ri (run j aj) (hit i ai) (hit j aj) res
  have inj : Set.InjOn tag (A : Set ℕ) := by
    intro i ai j aj eq
    rcases lt_trichotomy i j with l|rfl|l
    · exact (diff i j ai aj l eq).elim
    · rfl
    · exact (diff j i aj ai l eq.symm).elim
  have sub : A.image tag ⊆ range (D+1) ×ˢ range (D+1) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have a1 := dl i hi
    have a2 := Nat.mod_lt (a (t i)) (dp i hi)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a1),
      mem_range.mpr (lt_trans a2 (Nat.lt_succ_of_le a1))⟩
  have bd := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at bd
  exact bd

/-- Uniform sparsity of periodic windows. For every span limit D and
factor M there is one length H working for every increasing sequence
with distinct block sums and every cutoff N. The local period and span
can change from start to start. -/
def H1 : Prop :=
  ∀ D M : ℕ, ∃ H : ℕ, ∀ a : ℕ → ℕ, StrictMono a →
    (∀ i j u v : ℕ, i < j → u < v →
      (∑ t ∈ Ico i j, a t) = (∑ t ∈ Ico u v, a t) → i = u ∧ j = v) →
    ∀ N : ℕ, M * ((range N).filter (fun x => ∃ t p d : ℕ, a t = x ∧
      0 < p ∧ p ≤ D ∧ 0 < d ∧ d ≤ D ∧ ∀ l ≤ H, a (t+l+p) = a (t+l)+d)).card ≤ N

/-- Remaining problem. Find a collision when the set has positive upper
density but starts of long periodic windows, even with a variable period
up to a fixed bound, have arbitrarily small density at all cutoffs. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ a : ℕ → ℕ, StrictMono a → (∀ i, 0 < a i) →
    (∀ n : ℕ, ∃ N ≥ n, N ≤ C * ((range N).filter (fun x => ∃ i, a i = x)).card) →
    (∀ D M : ℕ, ∃ H : ℕ, ∀ N : ℕ, M * ((range N).filter
      (fun x => ∃ t p d : ℕ, a t = x ∧ 0 < p ∧ p ≤ D ∧ 0 < d ∧ d ≤ D ∧
        ∀ l ≤ H, a (t+l+p) = a (t+l)+d)).card ≤ N) →
    ∃ i j u v : ℕ, i < j ∧ u < v ∧ (i ≠ u ∨ j ≠ v) ∧
      (∑ t ∈ Ico i j, a t) = ∑ t ∈ Ico u v, a t

theorem finite126 : H1 := by
  intro D M
  let C := (D+1)*(D+1)
  let L := 2*C*M
  obtain ⟨B,f,bp,mono,bounds,pairs⟩ := lengths126 D.factorial D L (Nat.factorial_pos _)
  let R := 2*B*(2*B)*D
  let H := 2*B*(R+1)*D + 2*B
  refine ⟨H,?_⟩
  intro a ha uniq N
  let G := (range N).filter (fun x => ∃ t p d : ℕ, a t = x ∧
      0 < p ∧ p ≤ D ∧ 0 < d ∧ d ≤ D ∧ ∀ l ≤ H, a (t+l+p) = a (t+l)+d)
  have bd (i : ℕ) (hi : i < L) : B ≤ f i ∧ f i ≤ 2*B :=
    ⟨(bounds i hi).1,(bounds i hi).2.1⟩
  have few := quot126 ha uniq bp f mono bounds pairs (le_refl R) (le_refl H) G
    (fun _ hx => (mem_filter.mp hx).2)
  have count : 2*C*M*G.card ≤ 2*C*N := pack126 bp f bd G (filter_subset _ _) few
  rw [mul_assoc (2*C)] at count
  exact Nat.le_of_mul_le_mul_left count (by unfold C;positivity)

theorem density126 (finite : H1) (residual : H2) (a : ℕ → ℕ) (ha : StrictMono a)
    (pos : ∀ i, 0 < a i)
    (uniq : ∀ i j u v : ℕ, i < j → u < v →
      (∑ t ∈ Ico i j, a t) = (∑ t ∈ Ico u v, a t) → i = u ∧ j = v)
    (M : ℕ) : ∃ K : ℕ, ∀ k ≥ K, M*k ≤ a k := by
  by_contra! bounded
  have mass (n : ℕ) : ∃ N ≥ n, N ≤ M * ((range N).filter (fun x => ∃ i, a i = x)).card := by
    obtain ⟨k,kn,small⟩ := bounded n
    have le : n ≤ a k := kn.trans (ha.id_le k)
    refine ⟨a k,le,?_⟩
    have sub : (range k).image a ⊆ (range (a k)).filter (fun x => ∃ i, a i = x) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (ha (mem_range.mp hi)),i,rfl⟩
    have bd := card_le_card sub
    rw [card_image_of_injective _ ha.injective,card_range] at bd
    exact small.le.trans (Nat.mul_le_mul_left M bd)
  have sparse := fun D m => (finite D m).imp fun _ h => h a ha uniq
  obtain ⟨i,j,u,v,ij,uv,ne,eq⟩ := residual M a ha pos mass sparse
  obtain ⟨rfl,rfl⟩ := uniq i j u v ij uv eq
  simp at ne

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1.H2 := by
  exact density126

end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1_H2_R2
