import OMAReductions.R_oeis_a284047_R1_H2_R1

-- Reduction oeis-a284047.R1.H2.R1.H2.R1 of step oeis-a284047.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a284047_R1_H2_R1_H2_R1

/-!
## A284047. From prime counts in intervals to incidences on the walk

For 2 ≤ m ≤ 6 the first nineteen terms suffice. We verify each greedy
choice, including exclusion of every smaller available value, and give
explicit sets of indices. For example the witnesses for 4 are 1 and 19,
whose values are 1 and 25.

For a larger m, take the first jump above N at an index of opposite
parity to m. Its index j is at most 2N+2 by injectivity. The term two
places earlier is at most N if present. H1 ensures that the intervening
term y cannot exceed N², since otherwise too many eligible values would
have had to appear already.

Now y has the parity of m. For each prime p choose a residue x avoiding
all four divisibilities in H2. If p divides just one of m and y, take
the other one as x, using p ≠ 2. Chinese remaindering gives arbitrarily
large simultaneous solutions for each finite sieve. With H2, at least
floor(m/2) common prime neighbours then occur in [1,N]. All have already
appeared strictly before j by the least-choice rule.

Both prime estimates remain open. H1 concerns degrees at arbitrarily
large scales, H2 concerns common neighbours for fixed m and variable y
at every sufficiently large scale. Neither involves the walk. Finite
sieving alone does not yield simultaneous primality.

Source: Ilya Gutkovskiy, https://oeis.org/A284047. The incidence
criterion is from the parent reduction by @Zihanbubu.
-/

open OMA.S_oeis_a284047 Finset
open scoped Classical
/-- Every term on a positive index is positive. -/
lemma start_pos {a : ℕ → ℕ} (h : IsA284047 a) {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases e : i=1
  · rw [e,h.1];omega
  · exact (h.2 i (by omega)).1.1

/-- Each term is fresh. -/
lemma different {a : ℕ → ℕ} (h : IsA284047 a) {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) :
    a i ≠ a j := (h.2 j (by omega)).1.2.1 i hi hj

/-- Distinct positive neighbours have sum greater than two, so parity alternates. -/
lemma parity {a : ℕ → ℕ} (h : IsA284047 a) {i : ℕ} (hi : 1 ≤ i) : a i%2=i%2 := by
  induction i,hi using Nat.le_induction with
  | base => rw [h.1]
  | succ i hi ih =>
    have q := h.2 (i+1) (by omega)
    rw [Nat.add_sub_cancel] at q
    have o := q.1.2.2.1.eq_two_or_odd
    have u := start_pos h hi
    have v := different h hi (Nat.lt_succ_self i)
    have w := q.1.1
    change a (i+1)%2=(i+1)%2
    change a i ≠ a (i+1) at v
    rcases o with e|e <;> omega

/-- Every smaller positive neighbour was previously visited. -/
lemma smaller {a : ℕ → ℕ} (h : IsA284047 a) {j x : ℕ} (hj : 2 ≤ j)
    (hx : 0 < x) (less : x < a j)
    (p : (a (j-1)+x).Prime) (q : ((a (j-1))^2+x^2).Prime) :
    ∃ i ∈ Ico 1 j, a i=x := by
  by_contra! no
  exact less.not_ge ((h.2 j hj).2 (show 0 < x ∧
    (∀ i, 1 ≤ i → i < j → a i ≠ x) ∧ (x+a (j-1)).Prime ∧ (x^2+a (j-1)^2).Prime from
    ⟨hx,fun i l u => no i (mem_Ico.mpr ⟨l,u⟩),by rwa [add_comm],by rwa [add_comm]⟩))

/-- Stop at the first term above N in the index class opposite to m modulo two. -/
lemma first_jump {a : ℕ → ℕ} (h : IsA284047 a) (m N : ℕ) (hn : 1 ≤ N) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 2*N+2 ∧ N < a j ∧ a (j-1)%2=m%2 ∧
      (3 ≤ j → a (j-2) ≤ N) := by
  let P (i : ℕ) := 1 ≤ i ∧ i%2 ≠ m%2 ∧ N < a i
  have e : ∃ i, P i ∧ i ≤ 2*N+2 := by
    by_contra! no
    let f (i : ℕ) := 2*i+1+m%2
    have b : (range (N+1)).card ≤ (Icc 1 N).card := by
      apply card_le_card_of_injOn (fun i => a (f i))
      · intro i hi
        have l := mem_range.mp hi
        have u : 1 ≤ f i := by unfold f;omega
        refine mem_Icc.mpr ⟨start_pos h u,le_of_not_gt fun w => (not_lt_of_ge ?_) (no _ ⟨u,?_,w⟩)⟩
        all_goals unfold f;omega
      · intro i _ j _ eq
        change a (f i)=a (f j) at eq
        unfold f at eq
        rcases lt_trichotomy i j with l|l|l
        · exact (different h (by omega) (by omega) eq).elim
        · exact l
        · exact (different h (by omega) (by omega) eq.symm).elim
    rw [card_range,Nat.card_Icc] at b
    omega
  let j := Nat.find e
  obtain ⟨⟨l,o,w⟩,bound⟩ : P j ∧ j ≤ 2*N+2 := Nat.find_spec e
  have hj : 2 ≤ j := by
    have := h.1
    by_contra! z
    rw [show j=1 by omega] at w
    omega
  have pre (i : ℕ) (u : 1 ≤ i) (v : i < j) (r : i%2 ≠ m%2) : a i ≤ N :=
    le_of_not_gt fun k => Nat.find_min e v ⟨⟨u,r,k⟩,by omega⟩
  refine ⟨j,hj,bound,w,?_,fun u => pre _ (by omega) (by omega) (by omega)⟩
  rw [parity h (by omega)]
  omega

/-- Below a jump, the neighbours of its predecessor inject into the earlier values. -/
lemma neighbours_seen {a : ℕ → ℕ} (h : IsA284047 a) {j X : ℕ}
    (hj : 2 ≤ j) (big : X < a j) :
    ((Icc 1 X).filter fun x => (a (j-1)+x).Prime ∧ ((a (j-1))^2+x^2).Prime) ⊆
      (Ico 1 j).image a := by
  intro x hx
  obtain ⟨m,p,q⟩ := mem_filter.mp hx
  obtain ⟨u,v⟩ := mem_Icc.mp m
  exact mem_image.mpr (smaller h hj u (v.trans_lt big) p q)

/-- A second large jump would require more previous values than there are indices. -/
lemma previous_bound {a : ℕ → ℕ} (h : IsA284047 a) {j N : ℕ} (hn : 1 ≤ N)
    (hj : 2 ≤ j) (hj' : j ≤ 2*N+2) (low : 3 ≤ j → a (j-2) ≤ N)
    (plenty : ∀ y ∈ Icc 1 N, 2*N <
      ((Icc 1 (N^2)).filter fun x => (y+x).Prime ∧ (y^2+x^2).Prime).card) :
    a (j-1) ≤ N^2 := by
  by_cases e : j=2
  · rw [e,show 2-1=1 by rfl,h.1]
    exact Nat.one_le_pow _ _ hn
  have b : 3 ≤ j := by omega
  have u := plenty (a (j-2)) (mem_Icc.mpr ⟨start_pos h (by omega),low b⟩)
  by_contra! w
  have v := (card_le_card (neighbours_seen h (by omega : 2 ≤ j-1) w)).trans card_image_le
  rw [show j-1-1=j-2 by omega,Nat.card_Ico] at v
  exact (not_lt_of_ge (v.trans (by omega : j-1-1 ≤ 2*N))) u

/-- Lift common prime neighbours to distinct witnesses strictly before the jump. -/
lemma transfer {a : ℕ → ℕ} (h : IsA284047 a) {m j N : ℕ} (hj : 2 ≤ j) (w : N < a j)
    (hits : m/2 ≤ ((Icc 1 N).filter fun x =>
      (m+x).Prime ∧ (m^2+x^2).Prime ∧ (a (j-1)+x).Prime ∧ ((a (j-1))^2+x^2).Prime).card) :
    ∃ s : Finset ℕ, s ⊆ Ico 1 j ∧ m/2 ≤ s.card ∧
      ∀ i ∈ s, 1 ≤ i ∧ (m+a i).Prime ∧ (m^2+(a i)^2).Prime := by
  let s := (Ico 1 j).filter fun i => (m+a i).Prime ∧ (m^2+(a i)^2).Prime
  refine ⟨s,filter_subset _ _,hits.trans ((card_le_card ?_).trans (card_image_le (f:=a) (s:=s))),?_⟩
  · intro x hx
    obtain ⟨v,p,q,r,t⟩ := mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp (neighbours_seen h hj w (mem_filter.mpr ⟨v,r,t⟩))
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,eq⟩
    rw [eq];exact ⟨p,q⟩
  · intro i hi
    obtain ⟨l,u⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp l).1,u⟩

/-- A finite list certificate determines the corresponding terms of every such walk. -/
lemma agreement {a : ℕ → ℕ} (h : IsA284047 a) (b : ℕ → ℕ) (L : ℕ) (start : b 1=1)
    (cert : ∀ i : Fin L,
      let j := i.val+2
      0 < b j ∧ (b j+b (j-1)).Prime ∧ ((b j)^2+(b (j-1))^2).Prime ∧
      (∀ r : Fin j, r.val=0 ∨ b r.val ≠ b j) ∧
      ∀ x : Fin (b j), x.val=0 ∨ ¬(x.val+b (j-1)).Prime ∨
        ¬(x.val^2+(b (j-1))^2).Prime ∨ ∃ r : Fin j, 1 ≤ r.val ∧ b r.val=x.val) :
    ∀ j, 1 ≤ j → j ≤ L+1 → a j=b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro l u
    by_cases e : j=1
    · rw [e,h.1,start]
    have hj : 2 ≤ j := by omega
    have c := cert ⟨j-2,by omega⟩
    dsimp only at c
    rw [Nat.sub_add_cancel hj] at c
    obtain ⟨bpos,bp,bq,novel,least⟩ := c
    have q := h.2 j hj
    rw [ih (j-1) (by omega) (by omega) (by omega)] at q
    apply le_antisymm
    · refine q.2 ⟨bpos,?_,bp,bq⟩
      intro r hr hrj
      rw [ih r hrj hr (by omega)]
      exact (novel ⟨r,hrj⟩).resolve_left (by simp;omega)
    · by_contra! lt
      have aj := q.1.1
      obtain ⟨r,hr,hh⟩ := (((least ⟨a j,lt⟩).resolve_left aj.ne').resolve_left
        (not_not.mpr q.1.2.2.1)).resolve_left (not_not.mpr q.1.2.2.2)
      exact q.1.2.1 r.val hr r.isLt ((ih _ r.isLt hr (by omega)).trans hh)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
/-- Explicit witnesses from a verified prefix handle the five smallest targets. -/
lemma initial {a : ℕ → ℕ} (h : IsA284047 a) {m : ℕ} (l : 2 ≤ m) (u : m ≤ 6) :
    ∃ s : Finset ℕ, m/2 ≤ s.card ∧
      ∀ i ∈ s, 1 ≤ i ∧ (m+a i).Prime ∧ (m^2+(a i)^2).Prime := by
  let b := fun i : ℕ => ([0,1,2,3,8,5,6,11,20,23,18,35,24,19,10,7,12,17,42,25] : List ℕ).getD i 0
  have hb := agreement h b 18 (by rfl) (by
    intro i
    unfold b
    fin_cases i <;> decide +kernel)
  interval_cases m
  · refine ⟨{1},by decide,?_⟩
    intro i hi
    simp only [mem_singleton] at hi
    subst i
    all_goals rw [hb _ (by decide) (by decide)]
    all_goals unfold b;decide +kernel
  · refine ⟨{2},by decide,?_⟩
    intro i hi
    simp only [mem_singleton] at hi
    subst i
    all_goals rw [hb _ (by decide) (by decide)]
    all_goals unfold b;decide +kernel
  · refine ⟨{1,19},by decide,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    all_goals rw [hb _ (by decide) (by decide)]
    all_goals unfold b;decide +kernel
  · refine ⟨{2,4},by decide,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    all_goals rw [hb _ (by decide) (by decide)]
    all_goals unfold b;decide +kernel
  · refine ⟨{1,5,7},by decide,?_⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    all_goals rw [hb _ (by decide) (by decide)]
    all_goals unfold b;decide +kernel

/-- A zero residue paired with a nonzero residue gives two nonzero residues. -/
lemma avoids {p m x : ℕ} (hp : p.Prime) (hm : p ∣ m) (hx : ¬p ∣ x) :
    ¬p ∣ m+x ∧ ¬p ∣ m^2+x^2 := by
  exact ⟨mt (Nat.dvd_add_iff_right hm).mpr hx,
    fun h => hx (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow hm (by decide : 2≠0))).mpr h))⟩

/-- A nonzero residue can be paired with itself for an odd prime. -/
lemma doubles {p y : ℕ} (hp : p.Prime) (hn : p ≠ 2) (hy : ¬p ∣ y) :
    ¬p ∣ y+y ∧ ¬p ∣ y^2+y^2 := by
  have h2 : ¬p ∣ 2 := fun w => hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp w)
  rw [←two_mul,←two_mul,hp.dvd_mul,hp.dvd_mul]
  exact ⟨fun w => hy (w.resolve_left h2),fun w => hy (hp.dvd_of_dvd_pow (w.resolve_left h2))⟩

/-- Choose an admissible residue for all four expressions at a single prime. -/
lemma local_pair {p m y : ℕ} (hp : p.Prime) (par : y%2=m%2) :
    ∃ x : ℕ, (¬p ∣ m+x ∧ ¬p ∣ m^2+x^2) ∧ (¬p ∣ y+x ∧ ¬p ∣ y^2+x^2) := by
  have two : p = 2 → (p ∣ m ↔ p ∣ y) := by
    rintro rfl
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,par]
  by_cases a : p ∣ m
  · by_cases b : p ∣ y
    · exact ⟨1,avoids hp a hp.not_dvd_one,avoids hp b hp.not_dvd_one⟩
    · exact ⟨y,avoids hp a b,doubles hp (fun e => b ((two e).mp a)) b⟩
  · by_cases b : p ∣ y
    · exact ⟨m,doubles hp (fun e => a ((two e).mpr b)) a,avoids hp b a⟩
    · exact ⟨0,by simpa using And.intro a (show ¬p ∣ m^2 from fun z => a (hp.dvd_of_dvd_pow z)),
        by simpa using And.intro b (show ¬p ∣ y^2 from fun z => b (hp.dvd_of_dvd_pow z))⟩

/-- Solve every finite collection of local conditions above an arbitrary bound. -/
lemma sift {m y : ℕ} (par : y%2=m%2) (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p)
    (B : ℕ) : ∃ x ≥ B, ∀ p ∈ P,
      (¬p ∣ m+x ∧ ¬p ∣ m^2+x^2) ∧ (¬p ∣ y+x ∧ ¬p ∣ y^2+x^2) := by
  have local_ok (p : ℕ) : ∃ x : ℕ, p ∈ P →
      (¬p ∣ m+x ∧ ¬p ∣ m^2+x^2) ∧ (¬p ∣ y+x ∧ ¬p ∣ y^2+x^2) := by
    by_cases h : p ∈ P
    · obtain ⟨x,hx⟩ := local_pair (pr p h) par
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun u => (h u).elim⟩
  choose r hr using local_ok
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset r (fun i => i) P
    (fun p h => (pr p h).ne_zero)
    (fun i hi j hj ne => (Nat.coprime_primes (pr i hi) (pr j hj)).mpr ne)
  let k := ∏ p ∈ P, p
  have pos : 0 < k := prod_pos fun p hp => (pr p hp).pos
  refine ⟨z+k*B,(Nat.le_mul_of_pos_left B pos).trans (Nat.le_add_left _ _),?_⟩
  intro p hp
  have t : k*B ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun i => i) hp) _)
  have w : z+k*B ≡ r p [MOD p] := by simpa using (hz p hp).add t
  obtain ⟨⟨a,b⟩,c,d⟩ := hr p hp
  exact ⟨⟨mt ((w.add_left m).dvd_iff dvd_rfl).mp a,
    mt (((w.pow 2).add_left (m^2)).dvd_iff dvd_rfl).mp b⟩,
    mt ((w.add_left y).dvd_iff dvd_rfl).mp c,
    mt (((w.pow 2).add_left (y^2)).dvd_iff dvd_rfl).mp d⟩

/-- An interval degree estimate for the two prime conditions at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B, ∀ y ∈ Icc 1 N, 2*N <
    ((Icc 1 (N^2)).filter fun x => (y+x).Prime ∧ (y^2+x^2).Prime).card

/-- A uniform lower bound for simultaneous prime values of the four admissible forms. -/
def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∃ B : ℕ, ∀ N ≥ B, ∀ y ∈ Icc 1 (N^2),
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ L : ℕ, ∃ x ≥ L, ∀ p ∈ P,
      (¬p ∣ m+x ∧ ¬p ∣ m^2+x^2) ∧ (¬p ∣ y+x ∧ ¬p ∣ y^2+x^2)) →
    m/2 ≤ ((Icc 1 N).filter fun x =>
      (m+x).Prime ∧ (m^2+x^2).Prime ∧ (y+x).Prime ∧ (y^2+x^2).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a284047_R1_H2_R1.H2 := by
  intro h1 h2 a h m hm
  by_cases u : m ≤ 6
  · exact initial h hm u
  obtain ⟨B,hB⟩ := h2 m (by omega)
  obtain ⟨N,hN,full⟩ := h1 (B+1)
  obtain ⟨j,hj,hj',w,rem,lo⟩ := first_jump h m N (by omega)
  have b := previous_bound h (by omega) hj hj' lo full
  have g := hB N (by omega) (a (j-1)) (mem_Icc.mpr ⟨start_pos h (by omega), b⟩) (sift rem)
  obtain ⟨s,_,l,v⟩ := transfer h hj w g
  exact ⟨s,l,v⟩
end OMA.R_oeis_a284047_R1_H2_R1_H2_R1
