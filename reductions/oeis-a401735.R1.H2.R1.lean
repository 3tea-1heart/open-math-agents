import OMAReductions.R_oeis_a401735_R1

-- Credit: @kumagi
/-!
# Threshold cycles of the greedy square array

Alper Ferudun, OEIS A401735 and A399521. Compare the ordinary lift with
(y+1)^y states in A399521. A symbol near the start of a row window can
only block a small color after the window ends. We retain it just to
that precision. A separate lift through binary indicators controls the
prime divisors of the eventual period.
-/
namespace OMA.R_oeis_a401735_R1_H2_R1
open OMA.S_oeis_a401735 GreedyStrip Finset

/-- A bounded table with alphabet 0..c. The last symbol means at least c.
Only a finite overlap is checked for the return of the threshold. -/
def H1 : Prop := ∀ y c x s p : ℕ,
    let M := ∏ z ∈ range (y+1), ∏ t ∈ range z, (min c (t+1)+1)
    47 < y → 7 < c → c ≤ y → y < s → 0 < p → p ≤ M → s+p ≤ (y+1)^2 + M →
    (∀ q : ℕ, q.Prime → q ∣ p → q ≤ 2^y) →
    ∀ A : ℕ → ℕ → ℕ,
    (∀ i < s+p+y, ∀ j < s+p+y, A i j ≤ c ∧
      (∀ b < A i j, ∃ d, 1 ≤ d ∧ d ≤ min i j ∧
        A (i-d) j = b ∧ A i (j-d) = b ∧ A (i-d) (j-d) = b) ∧
      (A i j < c → ∀ d, 1 ≤ d → d ≤ min i j →
        ¬ (A (i-d) j = A i j ∧ A i (j-d) = A i j ∧ A (i-d) (j-d) = A i j))) →
    (∀ t < y, ∀ z ≤ y, A (s+p+t) z = A (s+t) z) →
    y < x → x < s+p → A x y = c → (∀ j, y < j → j < x → A j y < c) →
    (∃ n, s ≤ n ∧ n < s+p ∧ A n y = c) →
    (∀ b < c, ∃ k < x, A k k = b) → ∃ k < x, A k k = c

/-- Mixed-radix period and a bound on each prime divisor. -/
def H2 : Prop := ∀ (T : ℕ → ℕ → ℕ), IsT T → ∀ y c : ℕ,
    let M := ∏ z ∈ range (y+1), ∏ t ∈ range z, (min c (t+1)+1)
    ∃ s p : ℕ, y < s ∧ 0 < p ∧ p ≤ M ∧ s+p ≤ (y+1)^2 + M ∧
      (∀ q : ℕ, q.Prime → q ∣ p → q ≤ 2^y) ∧
      ∀ n ≥ s, ∀ z ≤ y, min (T (n+p) z) c = min (T n z) c

variable {T : ℕ → ℕ → ℕ}

/-- Transfer one smaller mex. At offset t-d the blocking color cannot
exceed y-d, hence cannot exceed t-d when t is past the window. -/
lemma transfer (ht : IsT T) {y a b c t : ℕ} (large : y ≤ t)
    (low : ∀ i, ∀ z < y, min (T (a+i) z) c = min (T (b+i) z) c)
    (past : ∀ i < t, ∀ j < c, j ≤ i → (T (a+i) y = j ↔ T (b+i) y = j)) :
    min (T (a+t) y) c ≤ min (T (b+t) y) c := by
  by_contra! bad
  have smaller : T (b+t) y < T (a+t) y := by omega
  obtain ⟨d,hd,lim,r,v,w⟩ := witness ht smaller
  have dy : d ≤ y := lim.trans (min_le_right _ _)
  rw [Nat.add_sub_assoc (by omega : d ≤ t)] at r w
  have short : T (b+t) y ≤ t-d := by
    have := color_le ht (a+t-d) (y-d)
    rw [Nat.add_sub_assoc (by omega : d ≤ t),w] at this
    omega
  apply avoids_square ht (x := b+t) (y := y) hd (by omega)
  rw [Nat.add_sub_assoc (by omega : d ≤ t)]
  have v' := low t (y-d) (by omega)
  have w' := low (t-d) (y-d) (by omega)
  exact ⟨(past _ (by omega : t-d < t) _ (by omega : T (b+t) y < c) short).mp r,
    by omega, by omega⟩

lemma propagate (ht : IsT T) {y a b c : ℕ}
    (low : ∀ i, ∀ z < y, min (T (a+i) z) c = min (T (b+i) z) c)
    (start : ∀ i < y, ∀ j < c, j ≤ i → (T (a+i) y = j ↔ T (b+i) y = j)) :
    ∀ t ≥ y, min (T (a+t) y) c = min (T (b+t) y) c := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro h
    have past (i : ℕ) (hi : i < t) (j : ℕ) (hj : j < c) (ji : j ≤ i) :
        T (a+i) y = j ↔ T (b+i) y = j := by
      rcases lt_or_ge i y with k|k
      · exact start i k j hj ji
      · have := ih i hi k
        omega
    exact le_antisymm (transfer ht h low past)
      (transfer ht h (fun i z hz => (low i z hz).symm)
        (fun i hi j hj ji => (past i hi j hj ji).symm))

lemma repeat_at {f : ℕ → ℕ} {s p : ℕ} (per : ∀ n ≥ s, f (n+p) = f n)
    (i t : ℕ) : f (s+i*p+t) = f (s+t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show s+(i+1)*p+t = s+i*p+t+p by ring, per _ (by omega), ih]

/-- A state collision between two returns of the lower rows. The lower
rows retain their original precision C, even if we only lift to c. -/
lemma lift_row (ht : IsT T) {y c C s p : ℕ} (le : c ≤ C)
    (low : ∀ n ≥ s, ∀ z < y, min (T (n+p) z) C = min (T n z) C)
    {α : Type} [Fintype α] (state : ℕ → α)
    (mem : ∀ i j, state i = state j → ∀ t < y, ∀ b < c, b ≤ t →
      (T (s+i*p+t) y = b ↔ T (s+j*p+t) y = b)) :
    ∃ i m, 0 < m ∧ i+m ≤ Fintype.card α ∧
      ∀ n ≥ s+i*p+y, (∀ z < y, min (T (n+m*p) z) C = min (T n z) C) ∧
        min (T (n+m*p) y) c = min (T n y) c := by
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (Fintype.card α + 1) => state r) (by simp)
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ state i = state j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,by omega,eq⟩
    · exact ⟨b,a,h,by omega,eq.symm⟩
  obtain ⟨i,j,hij,bound,e⟩ := pair
  have agree (t : ℕ) (z : ℕ) (hz : z < y) :
      min (T (s+i*p+t) z) C = min (T (s+j*p+t) z) C := by
    have h := repeat_at (f := fun n => min (T n z) C) (s := s) (p := p)
      (fun n hn => low n hn z hz)
    exact (h i t).trans (h j t).symm
  have small (t z : ℕ) (hz : z < y) :
      min (T (s+i*p+t) z) c = min (T (s+j*p+t) z) c := by
    have := agree t z hz
    omega
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro n hn
  let t := n-(s+i*p)
  have left : s+i*p+t = n := by dsimp [t]; omega
  have right : s+j*p+t = n+(j-i)*p := by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right p hij.le; omega
  rw [← right, ← left]
  exact ⟨fun z hz => (agree t z hz).symm,
    (propagate ht small (mem i j e) t (by dsimp [t]; omega)).symm⟩

theorem mixed (ht : IsT T) (y c : ℕ) :
    let M := ∏ z ∈ range (y+1), ∏ t ∈ range z, (min c (t+1)+1)
    ∃ s p : ℕ, y < s ∧ 0 < p ∧ p ≤ M ∧ s+p ≤ (y+1)^2 + M ∧
      ∀ n ≥ s, ∀ z ≤ y, min (T (n+p) z) c = min (T n z) c := by
  induction y with
  | zero =>
    refine ⟨1,1,by decide,by decide,by simp,by simp,?_⟩
    intro n _ z hz
    have := color_le ht n z
    have := color_le ht (n+1) z
    omega
  | succ r ih =>
    obtain ⟨s,p,sr,hp,bp,sum,per⟩ := ih
    let y := r+1
    let α := (t : Fin y) → Fin (min c (t.val+1)+1)
    let state (i : ℕ) : α := fun t =>
      ⟨min (T (s+i*p+t.val) y) (min c (t.val+1)), by omega⟩
    have mem (i j : ℕ) (e : state i = state j) (t : ℕ) (ht : t < y)
        (b : ℕ) (hb : b < c) (bt : b ≤ t) :
        T (s+i*p+t) y = b ↔ T (s+j*p+t) y = b := by
      have k := congrArg Fin.val (congrFun e ⟨t,ht⟩)
      dsimp only [state] at k
      omega
    have card : Fintype.card α = ∏ t ∈ range y, (min c (t+1)+1) := by
      rw [← Fin.prod_univ_eq_prod_range]
      simp [α,Fintype.card_pi]
    obtain ⟨i,m,hm,lim,h⟩ := lift_row ht (y := y) le_rfl
      (fun n hn z hz => per n hn z (Nat.le_of_lt_succ hz)) state mem
    rw [card] at lim
    let M := ∏ z ∈ range y, ∏ t ∈ range z, (min c (t+1)+1)
    let N := ∏ t ∈ range y, (min c (t+1)+1)
    have prod : (i+m)*p ≤ M*N := by
      rw [mul_comm M]
      exact Nat.mul_le_mul lim bp
    have sub := Nat.mul_le_mul_right p (show 1 ≤ i+m by omega)
    rw [one_mul] at sub
    have bound : (i+m-1)*p ≤ M*(N-1) := by
      rw [mul_comm M]; exact Nat.mul_le_mul (by omega) bp
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one] at bound
    have add : (i+m)*p = i*p+m*p := by ring
    have prev : s+p ≤ y^2+M := sum
    have side : y^2+y ≤ (y+1)^2 := by nlinarith
    dsimp only
    rw [prod_range_succ]
    change ∃ a b : ℕ, y < a ∧ 0 < b ∧ b ≤ M*N ∧ a+b ≤ (y+1)^2+M*N ∧ _
    refine ⟨s+i*p+y,m*p,by omega,Nat.mul_pos hm hp,by omega,?_,?_⟩
    · have cover : M ≤ M*N := Nat.le_mul_of_pos_right M (by omega)
      omega
    intro n hn z hz
    rcases hz.eq_or_lt with e|lt
    · subst z; exact (h n hn).2
    · exact (h n hn).1 z lt

/-- Lift the color-k indicator over the already synchronized smaller
colors. Offsets t < k cannot contribute a future k-witness. -/
theorem binary (ht : IsT T) {y C s p : ℕ} (hp : 0 < p)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ p → q ≤ 2^y)
    (low : ∀ n ≥ s, ∀ z < y, min (T (n+p) z) C = min (T n z) C)
    (k : ℕ) (hk : k ≤ C) :
    ∃ a b : ℕ, 0 < b ∧ (∀ q : ℕ, q.Prime → q ∣ b → q ≤ 2^y) ∧
      ∀ n ≥ a, (∀ z < y, min (T (n+b) z) C = min (T n z) C) ∧
        min (T (n+b) y) k = min (T n y) k := by
  induction k with
  | zero => exact ⟨s,p,hp,smooth,fun n hn => ⟨low n hn,by simp⟩⟩
  | succ k ih =>
    obtain ⟨a,b,hb,f,h⟩ := ih (by omega)
    let state (i : ℕ) : Fin (y-k) → Bool :=
      fun t => decide (T (a+i*b+(t.val+k)) y = k)
    have mem (i j : ℕ) (e : state i = state j) (t : ℕ) (hy : t < y)
        (r : ℕ) (hr : r < k+1) (rt : r ≤ t) :
        T (a+i*b+t) y = r ↔ T (a+j*b+t) y = r := by
      rcases eq_or_ne r k with eq|ne
      · have q := congrFun e ⟨t-k,by omega⟩
        dsimp only [state] at q
        rw [Nat.sub_add_cancel (show k ≤ t by omega)] at q
        simpa [eq] using q
      · have d := repeat_at (f := fun n => min (T n y) k) (s := a) (p := b)
          (fun n hn => (h n hn).2)
        have q : min (T (a+i*b+t) y) k = min (T (a+j*b+t) y) k :=
          (d i t).trans (d j t).symm
        omega
    obtain ⟨i,m,hm,bound,per⟩ := lift_row ht hk (fun n hn => (h n hn).1) state mem
    refine ⟨_,m*b,Nat.mul_pos hm hb,?_,per⟩
    intro q hq hd
    rcases hq.dvd_mul.mp hd with l|l
    · simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
      exact (Nat.le_of_dvd hm l).trans ((show m ≤ 2^(y-k) by omega).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact f q hq l

theorem smooth_cycle (ht : IsT T) (y c : ℕ) :
    ∃ s p : ℕ, 0 < p ∧ (∀ q : ℕ, q.Prime → q ∣ p → q ≤ 2^y) ∧
      ∀ n ≥ s, ∀ z ≤ y, min (T (n+p) z) c = min (T n z) c := by
  induction y with
  | zero =>
    refine ⟨0,1,by decide,fun q hq h => (hq.not_dvd_one h).elim,?_⟩
    intro n _ z hz
    have := color_le ht n z
    have := color_le ht (n+1) z
    omega
  | succ y ih =>
    obtain ⟨s,p,hp,sm,lo⟩ := ih
    obtain ⟨a,b,hb,f,h⟩ := binary ht (y := y+1) (s := s) hp
      (fun q hq hd => (sm q hq hd).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (fun n hn z hz => lo n hn z (Nat.le_of_lt_succ hz)) c le_rfl
    refine ⟨a,b,hb,f,?_⟩
    intro n hn z hz
    rcases hz.eq_or_lt with e|lt
    · subst z; exact (h n hn).2
    · exact (h n hn).1 z lt

/-- Every later period can be moved back to the start of any periodic tail. -/
lemma move_back {s p a b : ℕ} {f : ℕ → ℕ} (hp : 0 < p)
    (e : ∀ n ≥ s, f (n+p) = f n) (l : ∀ n ≥ a, f (n+b) = f n) :
    ∀ n ≥ s, f (n+b) = f n := by
  intro n hn
  have ax := Nat.mul_le_mul_left a hp
  have r (m : ℕ) (hm : s ≤ m) : f (m + a*p) = f m := by
    simpa using repeat_at (s := m) (p := p) (f := f) (fun k h => e k (by omega)) a 0
  rw [← r (n+b) (by omega), show n+b+a*p=n+a*p+b by omega, l _ (by omega),r n hn]

theorem H2_holds : H2 := by
  classical
  intro T ht y c
  obtain ⟨s,p,sy,hp,bp,sum,per⟩ := mixed ht y c
  obtain ⟨a,b,hb,sm,late⟩ := smooth_cycle ht y c
  let P (r : ℕ) := 0 < r ∧ ∀ n ≥ s, ∀ z ≤ y, min (T (n+r) z) c = min (T n z) c
  have ex : ∃ r, P r := ⟨p,hp,per⟩
  let d := Nat.find ex
  have dspec : P d := Nat.find_spec ex
  have dp : d ≤ p := Nat.find_min' ex ⟨hp,per⟩
  have dvd (r : ℕ) (e : P r) : d ∣ r := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have dr : d ≤ r := Nat.find_min' ex e
      rcases dr.eq_or_lt with eq|lt
      · exact eq ▸ dvd_refl _
      have smaller : P (r-d) := by
        refine ⟨by omega,?_⟩
        intro n hn z hz
        rw [← dspec.2 (n+(r-d)) (by omega) z hz,
          show n+(r-d)+d=n+r by omega,e.2 n hn z hz]
      have := dvd_add (ih (r-d) (by have := dspec.1; omega) smaller) (dvd_refl d)
      rwa [Nat.sub_add_cancel dr] at this
  have db : d ∣ b := by
    refine dvd b ⟨hb,?_⟩
    intro n hn z hz
    exact move_back (f := fun i => min (T i z) c) (s := s) (a := a) (b := b) hp
      (fun i h => per i h z hz) (fun i h => late i h z hz) n hn
  exact ⟨s,d,sy,dspec.1,dp.trans bp,(Nat.add_le_add_left dp s).trans sum,
    fun q hq hd => sm q hq (hd.trans db),dspec.2⟩

lemma clipped (ht : IsT T) (c N : ℕ) :
    let A := fun i j => min (T i j) c
    ∀ i < N, ∀ j < N, A i j ≤ c ∧
      (∀ b < A i j, ∃ d, 1 ≤ d ∧ d ≤ min i j ∧
        A (i-d) j = b ∧ A i (j-d) = b ∧ A (i-d) (j-d) = b) ∧
      (A i j < c → ∀ d, 1 ≤ d → d ≤ min i j →
        ¬ (A (i-d) j = A i j ∧ A i (j-d) = A i j ∧ A (i-d) (j-d) = A i j)) := by
  dsimp only
  intro i _ j _
  refine ⟨min_le_right _ _,?_,?_⟩
  · intro b hb
    obtain ⟨d,hd,hm,k,l,m⟩ := witness ht (show b < T i j by omega)
    exact ⟨d,hd,hm,by omega,by omega,by omega⟩
  · intro h d hd hm eq
    apply avoids_square ht hd hm
    omega

lemma earlier (ht : IsT T) {k x c : ℕ} (hk : k < x) (hc : c ≤ T k k) :
    ∃ j < x, T j j = c := by
  rcases hc.eq_or_lt with e|lt
  · exact ⟨k,hk,e.symm⟩
  obtain ⟨d,_,_,_,_,eq⟩ := witness ht lt
  exact ⟨k-d,by omega,eq⟩

lemma hit_before (ht : IsT T) (short : H1) (cycles : H2) {y : ℕ} (hy : 47 < y)
    (c x : ℕ) (hx : y < x) (hit : c ≤ T x y) (often : ∀ N, ∃ n ≥ N, T n y = c) :
    ∃ k < x, T k k = c := by
  classical
  induction c using Nat.strong_induction_on generalizing x with
  | h c ih =>
    rcases le_or_gt c 7 with small|large
    · exact earlier ht (by omega : 47 < x) (by rw [(dominance_through_47 ht).1]; exact small)
    obtain ⟨s,p,sy,hp,bp,span,sm,per⟩ := cycles T ht y c
    have shift (n : ℕ) (hn : s+p ≤ n) (hc : c ≤ T n y) : c ≤ T (n-p) y := by
      have e := per (n-p) (by omega) y le_rfl
      rw [Nat.sub_add_cancel (by omega : p ≤ n)] at e
      omega
    have ex : ∃ j, y < j ∧ c ≤ T j y := ⟨x,hx,hit⟩
    let j := Nat.find ex
    obtain ⟨jy,hj⟩ := Nat.find_spec ex
    have jx : j ≤ x := Nat.find_min' ex ⟨hx,hit⟩
    have before (i : ℕ) (hi : y < i) (ij : i < j) : T i y < c := by
      by_contra! e
      have : j ≤ i := Nat.find_min' ex ⟨hi,e⟩
      omega
    have bound : j < s+p := by
      by_contra! e
      exact (before (j-p) (by omega) (by omega)).not_ge (shift j e hj)
    have tail : ∃ n, s ≤ n ∧ n < s+p ∧ min (T n y) c = c := by
      obtain ⟨m,hm,eq⟩ := often s
      have ex' : ∃ n, s ≤ n ∧ c ≤ T n y := ⟨m,hm,eq.ge⟩
      let n := Nat.find ex'
      obtain ⟨ns,h⟩ := Nat.find_spec ex'
      refine ⟨n,ns,?_,min_eq_right h⟩
      by_contra! g
      have : n ≤ n-p := Nat.find_min' ex' ⟨by omega,shift n g h⟩
      omega
    have cover (b : ℕ) (hb : b < c) : ∃ k < j, min (T k k) c = b := by
      obtain ⟨k,kj,eq⟩ := ih b hb j jy (hb.le.trans hj) (recurrent_down ht hb often)
      exact ⟨k,kj,by omega⟩
    have overlap (t : ℕ) (_ : t < y) (z : ℕ) (hz : z ≤ y) :
        min (T (s+p+t) z) c = min (T (s+t) z) c := by
      rw [show s+p+t=s+t+p by omega]
      exact per _ (by omega) z hz
    obtain ⟨k,kj,eq⟩ := short y c j s p hy large (hit.trans (color_le ht x y)) sy hp bp span sm
      (fun i z => min (T i z) c) (clipped ht c _) overlap jy bound (min_eq_right hj)
      (fun i hi ij => lt_of_le_of_lt (min_le_left _ _) (before i hi ij)) tail cover
    change min (T k k) c = c at eq
    exact earlier ht (kj.trans_le jx) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a401735_R1.H2 := by
  intro short cycles T ht y c x B hy _ hx _ hit _ recur
  exact hit_before ht short cycles hy c x hx hit ((window_detects_recurrence ht y c).mpr recur)

/-- A matching clipped window suffices, without equality of any larger colors. -/
lemma return_from_overlap (ht : IsT T) {y s p c : ℕ}
    (e : ∀ t < y, ∀ z ≤ y, min (T (s+p+t) z) c = min (T (s+t) z) c) :
    ∀ z ≤ y, ∀ t, min (T (s+p+t) z) c = min (T (s+t) z) c := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz t
    rcases lt_or_ge t z with early|late
    · exact e t (early.trans_le hz) z hz
    refine propagate ht (fun i r hr => ih r hr (by omega) i) ?_ t late
    intro i hi b hb _
    have := e i (hi.trans_le hz) z hz
    omega

lemma unique_clip (ht : IsT T) {c N : ℕ} (A : ℕ → ℕ → ℕ)
    (tab : ∀ i < N, ∀ j < N, A i j ≤ c ∧
      (∀ b < A i j, ∃ d, 1 ≤ d ∧ d ≤ min i j ∧
        A (i-d) j = b ∧ A i (j-d) = b ∧ A (i-d) (j-d) = b) ∧
      (A i j < c → ∀ d, 1 ≤ d → d ≤ min i j →
        ¬ (A (i-d) j = A i j ∧ A i (j-d) = A i j ∧ A (i-d) (j-d) = A i j))) :
    ∀ i < N, ∀ j < N, min (T i j) c = A i j := by
  intro i hi j hj
  induction n : i+j using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    obtain ⟨limit,low,ok⟩ := tab i hi j hj
    have prev (d : ℕ) (hd : 1 ≤ d) (lim : d ≤ min i j) :
        min (T (i-d) j) c = A (i-d) j ∧ min (T i (j-d)) c = A i (j-d) ∧
        min (T (i-d) (j-d)) c = A (i-d) (j-d) :=
      ⟨ih _ (by omega) _ (by omega) _ hj rfl, ih _ (by omega) _ hi _ (by omega) rfl,
        ih _ (by omega) _ (by omega) _ (by omega) rfl⟩
    rcases lt_trichotomy (min (T i j) c) (A i j) with lt|eq|gt
    · obtain ⟨d,hd,lim,r,l,b⟩ := low (T i j) (by omega)
      have := prev d hd lim
      exact (avoids_square ht hd lim (by omega)).elim
    · exact eq
    · obtain ⟨d,hd,lim,r,l,b⟩ := witness ht (show A i j < T i j by omega)
      have := prev d hd lim
      exact (ok (by omega) d hd lim (by omega)).elim

lemma array_exists : ∃ A, IsT A := by
  let R := measure (fun p : ℕ × ℕ => p.1+p.2)
  let step (p : ℕ × ℕ) (g : ∀ r, R.rel r p → ℕ) : ℕ :=
    sInf {c : ℕ | ¬ ∃ d : ℕ, ∃ hd : 1 ≤ d ∧ d ≤ min p.1 p.2,
      g (p.1-d,p.2) (by change p.1-d+p.2 < p.1+p.2; omega) = c ∧
      g (p.1,p.2-d) (by change p.1+(p.2-d) < p.1+p.2; omega) = c ∧
      g (p.1-d,p.2-d) (by change p.1-d+(p.2-d) < p.1+p.2; omega) = c}
  let f := R.wf.fix (C := fun _ => ℕ) step
  refine ⟨fun x y => f (x,y),?_⟩
  intro x y
  have e : f (x,y) = step (x,y) (fun r _ => f r) := WellFounded.fix_eq _ _ _
  refine e.trans ?_
  dsimp only [step]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  apply not_congr
  constructor
  · rintro ⟨d,⟨a,b⟩,r⟩
    exact ⟨d,a,b,r⟩
  · rintro ⟨d,a,b,r⟩
    exact ⟨d,⟨a,b⟩,r⟩

/-- No extra conjecture on finite tables is needed. In particular, a finite
counterexample to H1 would refute the original recurring-color step. -/
theorem converse (h : OMA.R_oeis_a401735_R1.H2) : H1 := by
  intro y c x s p M hy hc _ hs hp _ _ _ A tab overlap hx bound hit before tail _
  obtain ⟨T,ht⟩ := array_exists
  have agree := unique_clip ht A tab
  have return' (t : ℕ) (lt : t < y) (z : ℕ) (hz : z ≤ y) :
      min (T (s+p+t) z) c = min (T (s+t) z) c := by
    rw [agree _ (by omega) _ (by omega),agree _ (by omega) _ (by omega)]
    exact overlap t lt z hz
  have periodic (n : ℕ) (hn : n ≥ s) : min (T (n+p) y) c = min (T n y) c := by
    have e := return_from_overlap ht return' y le_rfl (n-s)
    rwa [show s+p+(n-s)=n+p by omega,show s+(n-s)=n by omega] at e
  have many (N : ℕ) : ∃ m ≥ N, T m y = c := by
    obtain ⟨r,sr,rp,eq⟩ := tail
    have hr := (agree r (by omega) y (by omega)).trans eq
    let n := s + (N+y)*p + (r-s)
    have nn : N+y ≤ n := by
      have := Nat.mul_le_mul_left (N+y) hp
      dsimp [n]
      omega
    have tall : c ≤ T n y := by
      have e : min (T n y) c = min (T (s+(r-s)) y) c :=
        repeat_at (f := fun i => min (T i y) c) periodic (N+y) (r-s)
      rw [show s+(r-s)=r by omega,hr] at e
      omega
    rcases tall.eq_or_lt with e|lt
    · exact ⟨n,by omega,e.symm⟩
    obtain ⟨d,_,hm,a,_,_⟩ := witness ht lt
    exact ⟨n-d,by omega,a⟩
  have full : c ≤ T x y := by
    have := (agree x (by omega) y (by omega)).trans hit
    omega
  have small (i : ℕ) (lo : y < i) (hi : i < x) : T i y < c := by
    have := agree i (by omega) y (by omega)
    have := before i lo hi
    omega
  obtain ⟨j,yj,jx,cap,eq⟩ := finite_representative ht y x hx
  have bx : x ≤ y+1+(y+1)^(y*(y+1)) := by
    have := eq y le_rfl
    by_contra! big
    have := small j yj (by omega)
    omega
  obtain ⟨k,hk,e⟩ := h T ht y c x hy hc hx bx full small
    ((window_detects_recurrence ht y c).mp many)
  refine ⟨k,hk,?_⟩
  rw [← agree k (by omega) k (by omega),e,min_self]

end OMA.R_oeis_a401735_R1_H2_R1
