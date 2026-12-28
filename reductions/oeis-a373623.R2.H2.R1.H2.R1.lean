import OMAReductions.R_oeis_a373623_R2_H2_R1
import Mathlib

-- Reduction oeis-a373623.R2.H2.R1.H2.R1 of step oeis-a373623.R2.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a373623_R2_H2_R1_H2_R1

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2 OMA.R_oeis_a373623_R2_H2_R1 Finset
open scoped Classical

-- Two odd competitors for one doubled prime power. Split a failure
-- according to whether the competitors both appear between e-2 and e.
-- The earlier single-competitor argument is in R2.H2.R2.H3.R1.
-- This version allows the predecessor to exceed e. Missing e-2,
-- rather than a fixed smaller predecessor, excludes small primes.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eacc556f9b3495170331a640ffc0f793518cb43b/proofs/oeis-a373623.R2.H2.R2.H2.lean
-- Credit: @William7743 for the basic prefix lemmas.
lemma prefix_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  intro x hx
  rcases mem_terms.mp hx with rfl | rfl | ⟨n, hn, rfl⟩
  · exact mem_terms.mpr (.inl rfl)
  · exact mem_terms.mpr (.inr (.inl rfl))
  · exact past (hn.trans h)

lemma target_mem (i : ℕ) : target (terms i) ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tstep]
    split
    · exact prefix_mono (Nat.le_succ i) ih
    · exact past (Nat.le_succ i)

lemma choose_le {j p w : ℕ} (hp : 1 < p) (ht : p ∣ target (terms j))
    (hw : 0 < w) (hd : p ∣ w) (hn : w ∉ terms j) :
    (terms (j+1)).headD 0 ≤ w :=
  (selected j).2 ⟨hw, hn, hp.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd hd ht))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eacc556f9b3495170331a640ffc0f793518cb43b/reductions/oeis-a373623.R2.H2.R2.H3.R1.lean
-- Adapted from the period lemma for exponents divisible by the factorial.
theorem align122 {p r L j : ℕ} (hp : p.Prime) (hr : r.Prime) (ne : r ≠ p)
    (le : r ≤ L) (per : (L-1).factorial ∣ j) : r ∣ 2*p^j-2 := by
  have f := Nat.ModEq.pow_card_sub_one_eq_one hr ((Nat.coprime_primes hp hr).mpr ne.symm)
  have dr : r-1 ∣ (L-1).factorial :=
    Nat.dvd_factorial (by have := hr.two_le; omega) (by omega)
  obtain ⟨d,hd⟩ := dr.trans per
  rw [hd,pow_mul]
  simpa using ((f.pow d).symm.mul_left 2).dvd'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eacc556f9b3495170331a640ffc0f793518cb43b/reductions/oeis-a373623.R2.H2.R2.H3.R1.lean
-- Adapted from head_new, gap, and earlier. The two unused values here
-- exclude all small prime factors, including the base p.
private lemma older122 {i k : ℕ} (hi : i < k) :
    (terms k).headD 0 ∉ terms i := by
  cases k with
  | zero => omega
  | succ n => exact fun m => (selected n).1.2.1 (prefix_mono (by omega : i ≤ n) m)

private lemma far122 {T y L r : ℕ} (ht : Odd T) (hy : Odd y) (ne : T ≠ y)
    (hr : r.Prime) (tr : r ∣ T) (er : r ∣ y) (lt : L < r) :
    T+2*L < y ∨ y+2*L < T := by
  have far {a b : ℕ} (ha : Odd a) (hb : Odd b) (da : r ∣ a) (db : r ∣ b)
      (ab : a < b) : a+2*L < b := by
    have ep : Even (b-a) := by
      have := Nat.odd_iff.mp ha
      have := Nat.odd_iff.mp hb
      exact Nat.even_iff.mpr (by omega)
    have rn : r ≠ 2 := by intro h; subst r; exact ha.not_two_dvd_nat da
    have dv := ((Nat.coprime_primes Nat.prime_two hr).mpr rn.symm).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp ep) (Nat.dvd_sub db da)
    have := Nat.le_of_dvd (by omega : 0 < b-a) dv
    omega
  exact (lt_or_gt_of_ne ne).imp (far ht hy tr er) (far hy ht er tr)

/-- If the competitor precedes both e−2 and e, its selecting target
must be odd, far away, and share a large prime with it. -/
theorem remote122 {i e y L p a : ℕ}
    (atY : (terms (i+1)).headD 0 = y) (miss : e ∉ terms i) (free : e-2 ∉ terms i)
    (he : 4 ≤ e) (ee : Even e) (ey : e < y)
    (ay : y = e+a-2) (pa : a.Prime) (ao : Odd a)
    (ep : p ∣ e) (per : ∀ r : ℕ, r.Prime → r ≠ p → r ≤ L → r ∣ e-2)
    (al : a ≤ L) :
    let T := target (terms i)
    Odd T ∧ (T+2*L < y ∨ y+2*L < T) ∧
      ∃ r > L, Nat.Prime r ∧ r ∣ T ∧ r ∣ y := by
  let T := target (terms i)
  have no (m r : ℕ) (pm : 0 < m) (my : m < y) (mi : m ∉ terms i)
      (pr : r.Prime) (rm : r ∣ m) : ¬ r ∣ T :=
    fun d => my.not_ge (atY ▸ choose_le pr.one_lt d pm rm mi)
  have oddT := Nat.not_even_iff_odd.mp (fun h => no e 2 (by omega) ey miss Nat.prime_two
    (even_iff_two_dvd.mp ee) (even_iff_two_dvd.mp h))
  have g : 1 < y.gcd T := by rw [← atY]; exact (selected i).1.2.2
  obtain ⟨r,rr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
  have tr := d.trans (Nat.gcd_dvd_right _ _)
  have yr := d.trans (Nat.gcd_dvd_left _ _)
  have ne : r ≠ p := by
    intro eq
    exact no e r (by omega) ey miss rr (by rwa [eq]) tr
  have big : L < r := by
    by_contra! h
    have ra : r ∣ a := by
      have := Nat.dvd_sub yr (per r rr ne h)
      rwa [show y - (e-2) = a by omega] at this
    have eq := (Nat.prime_dvd_prime_iff_eq rr pa).mp ra
    exact no (e-2) r (by omega) (by omega) free rr (per r rr ne (eq ▸ al)) tr
  have oy : Odd y := by
    have := Nat.even_iff.mp ee
    have := Nat.odd_iff.mp ao
    exact Nat.odd_iff.mpr (by omega)
  have diff : T ≠ y := by
    intro eq
    exact (selected i).1.2.1 (by rw [atY,← eq];exact target_mem i)
  exact ⟨oddT,far122 oddT oy diff rr tr yr big,r,big,rr,tr,yr⟩

/-- The arithmetic test on the predecessor excludes every intermediate
even candidate. Failure forces both odd competitors into the prefix. -/
theorem pair122 {p j k q s : ℕ} (hp : p.Prime) (hj : 0 < j)
    (per : ∀ a : ℕ, a.Prime → a ≠ p → a ≤ s → a ∣ 2*p^j-2)
    (le : q < s)
    (qu : q ∣ (terms k).headD 0) (su : s ∣ (terms k).headD 0)
    (skip : ∀ z : ℕ, Even z → 2*p^j < z → z < 2*p^j+s-2 →
      z.Coprime ((terms k).headD 0))
    (atE : (terms (k+1)).headD 0 = 2*p^j)
    (ou : Odd ((terms k).headD 0)) (ez : Even ((terms (k+2)).headD 0)) :
    ∀ a : ℕ, a.Prime → Odd a → a ≠ p → (a = q ∨ a = s) →
      let y := 2*p^j+a-2
      ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ 2*p^j ∉ terms i ∧
        (2*p^j-2 ∈ terms i ∨ (2*p^j-2 ∉ terms i ∧
          let T := target (terms i)
          Odd T ∧ (T+2*s < y ∨ y+2*s < T) ∧
            ∃ r > s, Nat.Prime r ∧ r ∣ T ∧ r ∣ y)) := by
  let e := 2*p^j
  let z := (terms (k+2)).headD 0
  have ee : Even e := by unfold e;simp
  have he : 4 ≤ e := by unfold e; have := hp.one_lt.trans_le (Nat.le_self_pow hj.ne' p);omega
  have ep : p ∣ e := dvd_mul_of_dvd_right (dvd_pow_self p hj.ne') _
  have odd := Nat.odd_iff.mp ou
  have et : Even (target (terms k)) := by
    have := (invariant k).2.2
    exact Nat.even_iff.mpr (by omega)
  have changeT : target (terms (k+1)) = (terms k).headD 0 := by
    rw [tstep,atE,if_neg (by omega)]
  have choice := selected (k+1)
  rw [changeT] at choice
  have prior : z ∉ terms (k+1) := choice.1.2.1
  have zl : 2*p^j < z := by
    have sm : 2*p^j ≤ z := atE ▸ choose_le Nat.prime_two.one_lt
      (even_iff_two_dvd.mp et) choice.1.1 (even_iff_two_dvd.mp ez)
      (fun h => prior (prefix_mono (Nat.le_succ k) h))
    have ne : 2*p^j ≠ z := fun a => prior (by rw [← a];exact atE ▸ past (le_refl (k+1)))
    exact lt_of_le_of_ne sm ne
  have g : 1 < z.gcd ((terms k).headD 0) := choice.1.2.2
  have gap : 2*p^j+s-2 ≤ z := by
    by_contra! h
    exact g.ne' (skip z ez zl h)
  intro a pa ao ne alt y
  have asmall : a ≤ s := by rcases alt with rfl|rfl <;> omega
  have au : a ∣ (terms k).headD 0 := by rcases alt with rfl|rfl <;> assumption
  have ae := per a pa ne asmall
  have ay : a ∣ y := by
    unfold y
    rw [show 2*p^j+a-2 = (2*p^j-2)+a by omega]
    exact dvd_add ae (dvd_refl _)
  have qa : 2 < a := by have := pa.two_le; have := Nat.odd_iff.mp ao; omega
  have ey : 2*p^j < y := by unfold y;omega
  have yz : y < z := by
    have := Nat.odd_iff.mp ao
    have := Nat.even_iff.mp ez
    unfold y
    omega
  have old : y ∈ terms k := by
    by_contra no
    have fresh : y ∉ terms (k+1) := by
      change y ∉ (terms (k+1)).headD 0 :: terms k
      simp only [List.mem_cons,atE,not_or]
      exact ⟨ey.ne',no⟩
    exact yz.not_ge (choose_le pa.one_lt (by rwa [changeT]) (by omega : 0 < y) ay fresh)
  obtain ⟨i,ik,atY⟩ : ∃ i : ℕ, i < k ∧ (terms (i+1)).headD 0 = y := by
    rcases mem_terms.mp old with bad|bad|⟨b,hb,eq⟩
    · omega
    · omega
    cases b with
    | zero => change 3 = y at eq; omega
    | succ i => exact ⟨i,hb,eq⟩
  have miss : 2*p^j ∉ terms i := atE ▸ older122 (show i < k+1 by omega)
  refine ⟨i,atY,miss,or_iff_not_imp_left.mpr fun free => ⟨free,?_⟩⟩
  exact remote122 atY miss free he ee ey rfl pa ao ep per asmall

/-- Supply of aligned powers with two small prime factors in the preceding
term and no intermediate even candidate. Examples of the parameter pairs
are (3,5) for p outside {3,5}, (5,7) for p = 3 and (7,11) for p = 5.
The residue conditions alone hold on a full progression by align122. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ q s : ℕ,
    q.Prime ∧ Odd q ∧ q ≠ p ∧ s.Prime ∧ Odd s ∧ s ≠ p ∧
    q < s ∧ s < 2*q ∧ s ≤ 11 ∧ ∀ A : ℕ, ∃ N : ℕ,
      let M := (Icc 1 N).filter fun j =>
        let e := 2*p^j
        (∀ r : ℕ, r.Prime → r ≠ p → r ≤ s → r ∣ e-2) ∧
        ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
          let u := (terms k).headD 0
          q ∣ u ∧ s ∣ u ∧
            ∀ z : ℕ, Even z → e < z → z < e+s-2 → z.Coprime u
      A < M.card

/-- Count powers for which both odd competitors appear strictly between
the occurrences of e−2 and e. Only relative positions enter this test. -/
def H2 : Prop :=
  ∀ p q s : ℕ, p.Prime → Odd p → q.Prime → Odd q → q ≠ p →
    s.Prime → Odd s → s ≠ p → q < s → s < 2*q → s ≤ 11 →
    ∃ C : ℕ, ∀ N : ℕ,
      let M := (Icc 1 N).filter fun j =>
        let e := 2*p^j
        (∀ r : ℕ, r.Prime → r ≠ p → r ≤ s → r ∣ e-2) ∧
        ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
          let u := (terms k).headD 0
          q ∣ u ∧ s ∣ u ∧
            ∀ z : ℕ, Even z → e < z → z < e+s-2 → z.Coprime u
      let inside := fun a j : ℕ =>
        let e := 2*p^j
        ∃ i : ℕ, (terms (i+1)).headD 0 = e+a-2 ∧ e ∉ terms i ∧ e-2 ∈ terms i
      let W := M.filter fun j => inside q j ∧ inside s j
      3*W.card ≤ M.card+C

/-- Count pairs of earlier competitors with at least one selected before
e−2 through a large common prime of a distant odd target. -/
def H3 : Prop :=
  ∀ p q s : ℕ, p.Prime → Odd p → q.Prime → Odd q → q ≠ p →
    s.Prime → Odd s → s ≠ p → q < s → s < 2*q → s ≤ 11 →
    ∃ C : ℕ, ∀ N : ℕ,
      let M := (Icc 1 N).filter fun j =>
        let e := 2*p^j
        (∀ r : ℕ, r.Prime → r ≠ p → r ≤ s → r ∣ e-2) ∧
        ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
          let u := (terms k).headD 0
          q ∣ u ∧ s ∣ u ∧
            ∀ z : ℕ, Even z → e < z → z < e+s-2 → z.Coprime u
      let old := fun a j : ℕ =>
        let e := 2*p^j
        ∃ i : ℕ, (terms (i+1)).headD 0 = e+a-2 ∧ e ∉ terms i
      let early := fun a j : ℕ =>
        let e := 2*p^j
        let y := e+a-2
        ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ e ∉ terms i ∧ e-2 ∉ terms i ∧
          let T := target (terms i)
          Odd T ∧ (T+2*s < y ∨ y+2*s < T) ∧
            ∃ r > s, Nat.Prime r ∧ r ∣ T ∧ r ∣ y
      let D := M.filter fun j => (early q j ∧ old s j) ∨ (old q j ∧ early s j)
      2*D.card ≤ M.card+C

theorem escape122 (supply : H1) (window : H2) (distant : H3)
    (p : ℕ) (hp : p.Prime) (po : Odd p) (B : ℕ) :
    ∃ j : ℕ, 0 < j ∧ B < 2*p^j ∧
      ∀ k : ℕ, (terms (k+1)).headD 0 = 2*p^j →
        Even ((terms k).headD 0) ∨ Odd ((terms (k+2)).headD 0) := by
  obtain ⟨q,s,hq,qo,qn,hs,so,sn,lt,tw,cap,many⟩ := supply p hp po
  obtain ⟨c,w⟩ := window p q s hp po hq qo qn hs so sn lt tw cap
  obtain ⟨b,d⟩ := distant p q s hp po hq qo qn hs so sn lt tw cap
  obtain ⟨N,big⟩ := many (6*B + 2*c + 3*b)
  let M := (Icc 1 N).filter fun j =>
    let e := 2*p^j
    (∀ r : ℕ, r.Prime → r ≠ p → r ≤ s → r ∣ e-2) ∧
    ∃ k : ℕ, (terms (k+1)).headD 0 = e ∧
      let u := (terms k).headD 0
      q ∣ u ∧ s ∣ u ∧
        ∀ z : ℕ, Even z → e < z → z < e+s-2 → z.Coprime u
  let inside := fun a j : ℕ =>
    let e := 2*p^j
    ∃ i : ℕ, (terms (i+1)).headD 0 = e+a-2 ∧ e ∉ terms i ∧ e-2 ∈ terms i
  let W := M.filter fun j => inside q j ∧ inside s j
  let old := fun a j : ℕ =>
    let e := 2*p^j
    ∃ i : ℕ, (terms (i+1)).headD 0 = e+a-2 ∧ e ∉ terms i
  let early := fun a j : ℕ =>
    let e := 2*p^j
    let y := e+a-2
    ∃ i : ℕ, (terms (i+1)).headD 0 = y ∧ e ∉ terms i ∧ e-2 ∉ terms i ∧
      let T := target (terms i)
      Odd T ∧ (T+2*s < y ∨ y+2*s < T) ∧
        ∃ r > s, Nat.Prime r ∧ r ∣ T ∧ r ∣ y
  let D := M.filter fun j => (early q j ∧ old s j) ∨ (old q j ∧ early s j)
  change 6*B + 2*c + 3*b < M.card at big
  have wc : 3*W.card ≤ M.card+c := w N
  have dc : 2*D.card ≤ M.card+b := d N
  by_contra! no
  have sub : M ⊆ Icc 1 B ∪ (W ∪ D) := by
    intro j jm
    obtain ⟨h,per,k,atE,qu,su,skip⟩ := mem_filter.mp jm
    have hj : 0 < j := (mem_Icc.mp h).1
    by_cases small : j ≤ B
    · exact mem_union_left _ (mem_Icc.mpr ⟨hj,small⟩)
    have bj : B < 2*p^j := by have : j < p^j := Nat.lt_pow_self hp.one_lt; omega
    obtain ⟨i,hi,odd,ev⟩ := no j hj bj
    have ik : i+1 = k+1 := v_inj (hi.trans atE.symm)
    have eq : i = k := by omega
    subst i
    have result := pair122 hp hj per lt qu su skip atE
      (Nat.not_even_iff_odd.mp odd) (Nat.not_odd_iff_even.mp ev)
    obtain ⟨x,hx,mx,ax⟩ := result q hq qo qn (.inl rfl)
    obtain ⟨y,hy,my,ay⟩ := result s hs so sn (.inr rfl)
    apply mem_union_right
    rcases ax with a|a
    · rcases ay with v|v
      · exact mem_union_left _ (mem_filter.mpr ⟨jm,⟨x,hx,mx,a⟩,⟨y,hy,my,v⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨jm,.inr ⟨⟨x,hx,mx⟩,⟨y,hy,my,v⟩⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨jm,.inl ⟨⟨x,hx,mx,a⟩,⟨y,hy,my⟩⟩⟩)
  have bd := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at bd
  have := card_union_le W D
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373623_R2_H2_R1.H2 := by
  intro a b c p hp po B
  let step := fun l : List ℕ =>
    let s := (Icc 1 ((l.sum+1)*target l)).filter fun x => x ∉ l ∧ 1 < x.gcd (target l)
    (if h : s.Nonempty then s.min' h else 0) :: l
  have st (t : ℕ) : step (terms t) = terms (t+1) := finite_step t
  have eq (k : ℕ) : step^[k] [3,2,1] = terms k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, st]
  obtain ⟨j,hj,hB,pat⟩ := escape122 a b c p hp po B
  refine ⟨j,hj,hB,?_⟩
  intro k _
  change (step (step^[k] [3,2,1])).headD 0 = _ → Even ((step^[k] [3,2,1]).headD 0) ∨
    Odd ((step (step (step^[k] [3,2,1]))).headD 0)
  rw [eq,st,st]
  exact pat k

end OMA.R_oeis_a373623_R2_H2_R1_H2_R1
