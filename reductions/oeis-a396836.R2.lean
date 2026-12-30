import OMAStatements.S_oeis_a396836
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.BinaryRec

/-!
Reduction oeis-a396836.R2 of Scott R. Shannon's A396836.
Credit: @bjquinn. Statement by @Alienchisel.
The greedy construction below adapts @sunidhiashtekar's R1.
Source: https://github.com/lefttosolve2/open-math-agents/blob/4e8dd2caccb7c13212931b79ee1427487892b3d1/reductions/oeis-a396836.R1.lean
The interior substitution argument builds on @wzwzwz9394's observation
about deleting zero positions (desk note 2397264).

A clear interval [s,e) means that making every cell there zero, with
the actual cells before s unchanged, would leave no knight conflict.
In particular its endpoints need not be word boundaries.
-/

namespace OMA.R_oeis_a396836_R2
open OMA.S_oeis_a396836

private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitOffset, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  have hp : ∀ i, (∃ j < n, ZeroAt (bitOffset a j) (a j) i) ↔
      (∃ j < n, ZeroAt (bitOffset b j) (b j) i) := by
    intro i
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [offset_congr (n := j) (fun k hk => h k (by omega)), h j hj]
  simp only [Eligible, Set.mem_ofPred_eq, hp, offset_congr h]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

private theorem no_mersenne_zero {e : ℕ} (he : 0 < e) (s i : ℕ) :
    ¬ ZeroAt s (2^e - 1) i := by
  rintro ⟨k, hk, _, hb⟩
  have hp : 1 < 2^e := Nat.one_lt_two_pow (by omega)
  have hl : (2^e-1).log2 < e := (Nat.log2_lt (by omega)).2 (by omega)
  unfold bitLength at *
  rw [Nat.testBit_two_pow_sub_one] at hb
  simp at hb
  omega

private theorem construction : ∃ a : ℕ → ℕ, a 0 = 1 ∧
    ∀ n, IsLeast {v | Eligible a n v} (a n) := by
  classical
  let pick := fun (a : ℕ → ℕ) (n : ℕ) =>
    if h : ∃ v, Eligible a n v then Nat.find h else 1
  let hist : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun n b => Function.update b n (pick b n))
  have step (n : ℕ) : hist (n+1) = Function.update (hist n) n (pick (hist n) n) := by
    rfl
  let a := fun n => hist (n+1) n
  have history_eq {j n : ℕ} (h : j < n) : hist n j = a j := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
      · rw [step, Function.update_of_ne (by omega : j ≠ n), ih hj]
      · rfl
  have least : ∀ n, IsLeast {v | Eligible a n v} (a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have safe : ∀ i, (∃ j < n, ZeroAt (bitOffset a j) (a j) i) →
          ∀ l, (∃ j < n, ZeroAt (bitOffset a j) (a j) l) →
          ¬ KnightMove (position i) (position l) := by
        cases n with
        | zero => rintro i ⟨j,hj,_⟩; omega
        | succ n =>
          have split (i : ℕ) (hi : ∃ j < n+1, ZeroAt (bitOffset a j) (a j) i) :
              (∃ j < n, ZeroAt (bitOffset a j) (a j) i) ∨ ZeroAt (bitOffset a n) (a n) i := by
            obtain ⟨j,hj,hz⟩ := hi
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
            · exact Or.inl ⟨j,h,hz⟩
            · exact Or.inr hz
          exact fun i hi l hl => (ih n (by omega)).1.2.2 i (split i hi) l (split l hl)
      let m := (Finset.range n).sup a
      have hbig : m < 2^(m+2)-1 := by
        have hpow := Nat.lt_two_pow_self (n := m+2)
        omega
      have he : Eligible a n (2^(m+2)-1) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro j hj
          have hm : a j ≤ m := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
          omega
        · intro i hi j hj
          exact safe i (hi.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))
            j (hj.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))
      have hc := fun v => eligible_congr (v := v) (a := hist n) (b := a)
        (n := n) (fun _ hj => history_eq hj)
      have hex := Exists.intro _ ((hc _).2 he)
      have heq : a n = Nat.find hex := by simp only [a,step,Function.update_self,pick,dif_pos hex]
      rw [heq]
      exact ⟨(hc _).1 (Nat.find_spec hex),fun w hw => Nat.find_min' hex ((hc _).2 hw)⟩
  refine ⟨a,?_,least⟩
  have h := least 0
  have he : Eligible a 0 1 := by
    refine ⟨by decide, by simp, ?_⟩
    intro i hi
    rcases hi with ⟨j,hj,_⟩ | hz
    · omega
    · exact False.elim (no_mersenne_zero (e := 1) (by decide) _ _ hz)
  exact le_antisymm (h.2 he) h.1.1

private theorem offsets (a : ℕ → ℕ) : StrictMono (bitOffset a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [bitOffset]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private theorem escape {a : ℕ → ℕ} (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    (v : ℕ) : ∃ N, ∀ n ≥ N, v < a n := by
  induction v with
  | zero => exact ⟨0,fun n _ => (ha n).1.1⟩
  | succ v ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ j, a j = v+1
    · obtain ⟨j,hj⟩ := h
      refine ⟨N+j+1,?_⟩
      intro n hn
      have hne := (ha n).1.2.1 j (by omega)
      have := hN n (by omega)
      omega
    · refine ⟨N,?_⟩
      intro n hn
      have hne : a n ≠ v+1 := fun he => h ⟨n,he⟩
      have := hN n hn
      omega

/-- The comparison word has p initial ones followed by r zeros. -/
private theorem pad {p : ℕ} (hp : 0 < p) (r b : ℕ) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(p+r) ∧ 2^r ∣ w ∧
      ∀ i, ZeroAt b w i → b+p ≤ i ∧ i < b+p+r := by
  let w := (2^p - 1) * 2^r
  have hp' : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have hw : 0 < w := Nat.mul_pos (by omega) (Nat.two_pow_pos r)
  have hu : w < 2^(p+r) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos r)
  have hl : bitLength w = p+r := by
    have ht : w.log2 < p+r := (Nat.log2_lt hw.ne').2 hu
    have lo : 2^(p-1) ≤ 2^p - 1 := by
      have hh : 2^p = 2^(p-1)*2 := by
        rw [← Nat.pow_succ, show (p-1).succ = p by omega]
      omega
    have hb : 2^(p-1+r) ≤ w := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ lo
    have hn : ¬w.log2 < p-1+r := fun h => (Nat.not_lt.mpr hb) ((Nat.log2_lt hw.ne').1 h)
    unfold bitLength
    omega
  refine ⟨w,hw,hu,⟨2^p - 1, Nat.mul_comm _ _⟩,?_⟩
  rintro i ⟨k,hk,rfl,hb⟩
  rw [hl] at hk hb
  refine ⟨?_,by omega⟩
  by_contra h
  have hge : p+r-1-k ≥ r := by omega
  have hlt : p+r-1-k-r < p := by omega
  unfold w at hb
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hb
  simp [hge,hlt] at hb

/-- A word whose zero cells lie in a clear interval is available,
unless it has already occurred. Its initial ones may precede s. -/
private theorem choose_clear {a : ℕ → ℕ} (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    {s e : ℕ}
    (hc : ∀ i < e, (s ≤ i ∨ ∃ t, ZeroAt (bitOffset a t) (a t) i) →
          ∀ j < e, (s ≤ j ∨ ∃ t, ZeroAt (bitOffset a t) (a t) j) →
          ¬ KnightMove (position i) (position j))
    {n w : ℕ} (he : bitOffset a n < e) (hw : 0 < w)
    (hz : ∀ i, ZeroAt (bitOffset a n) w i → s ≤ i ∧ i < e)
    (hlt : w < a n) : ∃ j < n, a j = w := by
  by_contra! h
  have ok : Eligible a n w := by
    refine ⟨hw,h,?_⟩
    have inc (i : ℕ) (hi : (∃ t < n, ZeroAt (bitOffset a t) (a t) i) ∨
        ZeroAt (bitOffset a n) w i) :
        i < e ∧ (s ≤ i ∨ ∃ t, ZeroAt (bitOffset a t) (a t) i) := by
      rcases hi with ⟨t,ht,hi⟩ | hi
      · refine ⟨?_,Or.inr ⟨t,hi⟩⟩
        obtain ⟨k,hk,rfl,_⟩ := hi
        have ho := (offsets a).monotone (Nat.succ_le_of_lt ht)
        rw [bitOffset] at ho
        omega
      · exact ⟨(hz i hi).2,Or.inl (hz i hi).1⟩
    intro i hi j hj
    exact hc i (inc i hi).1 (inc i hi).2 j (inc j hj).1 (inc j hj).2
  exact (Nat.not_le.mpr hlt) ((ha n).2 ok)

/-- If v never occurs, there is one fixed overhead d for every scale.
Every clear interval of length r+d forces a multiple of 2^r *strictly before* the interval ends. -/
theorem earlier_multiple_of_omission {a : ℕ → ℕ}
    (ha : ∀ n, IsLeast {v | Eligible a n v} (a n))
    {v : ℕ} (hv : 0 < v) (miss : ∀ n, a n ≠ v) :
    ∃ d : ℕ, ∀ r s : ℕ,
      (∀ i < s + (r+d), (s ≤ i ∨ ∃ t, ZeroAt (bitOffset a t) (a t) i) →
       ∀ j < s + (r+d), (s ≤ j ∨ ∃ t, ZeroAt (bitOffset a t) (a t) j) →
         ¬ KnightMove (position i) (position j)) →
      ∃ j, 2^r ∣ a j ∧ bitOffset a (j+1) < s + (r+d) := by
  classical
  obtain ⟨N,hN⟩ := escape ha v
  let d := bitOffset a N + 1 + bitLength v
  refine ⟨d,?_⟩
  intro r s hc
  let x := s + bitOffset a N + 1
  have hx : 0 < x := by unfold x; omega
  have hs : s ≤ x := by unfold x; omega
  have hd : s + (r+d) = x+r+bitLength v := by unfold d x; omega
  have hlen : 0 < bitLength v := Nat.succ_pos _
  -- Locate the word containing cell x-1.
  have hex : ∃ m, x ≤ bitOffset a (m+1) :=
    ⟨x,le_trans (Nat.le_succ x) ((offsets a).id_le (x+1))⟩
  obtain ⟨m,hm,hmin⟩ : ∃ m, x ≤ bitOffset a (m+1) ∧ ∀ j < m, ¬x ≤ bitOffset a (j+1) :=
    ⟨Nat.find hex,Nat.find_spec hex,fun _ hj => Nat.find_min hex hj⟩
  have hb : bitOffset a m < x := by
    cases m with
    | zero => rwa [bitOffset]
    | succ m => exact Nat.lt_of_not_ge (hmin m (by omega))
  -- The next start cannot leave room for v inside the stretch.
  have hlong : x+r < bitOffset a (m+1) := by
    by_contra! hshort
    have hn : N ≤ m+1 := (offsets a).le_iff_le.mp (by unfold x at hm; omega)
    have hz : ∀ i, ZeroAt (bitOffset a (m+1)) v i → s ≤ i ∧ i < s + (r+d) := by
      rintro i ⟨k,hk,rfl,_⟩
      omega
    obtain ⟨j,_,hj⟩ := choose_clear ha hc (by omega) hv hz (hN _ hn)
    exact miss j hj
  -- A shorter word can put exactly r zeros at x,...,x+r-1.
  let p := x - bitOffset a m
  have hp : 0 < p := by unfold p; omega
  have heq : bitOffset a m + p = x := by unfold p; omega
  obtain ⟨w,hw,hu,hdiv,hz⟩ := pad hp r (bitOffset a m)
  have hlt : w < a m := by
    rw [bitOffset] at hlong
    have hl : p+r ≤ (a m).log2 := by unfold bitLength at hlong; omega
    have hn := (ha m).1.1.ne'
    exact lt_of_lt_of_le hu (Nat.le_of_not_lt fun h => (Nat.not_lt.mpr hl) ((Nat.log2_lt hn).2 h))
  have hzero : ∀ i, ZeroAt (bitOffset a m) w i → s ≤ i ∧ i < s + (r+d) := by
    intro i hi
    have := hz i hi
    omega
  obtain ⟨j,hj,hjw⟩ := choose_clear ha hc (by omega) hw hzero hlt
  have hbefore : bitOffset a (j+1) ≤ bitOffset a m := (offsets a).monotone hj
  exact ⟨j,hjw.symm ▸ hdiv,by omega⟩

/-- Clear intervals have unbounded length. -/
def H1 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v | Eligible a n v} (a n)) →
    ∀ w : ℕ, ∃ s : ℕ,
      ∀ i < s + w, (s ≤ i ∨ ∃ t, ZeroAt (bitOffset a t) (a t) i) →
      ∀ j < s + w, (s ≤ j ∨ ∃ t, ZeroAt (bitOffset a t) (a t) j) →
        ¬ KnightMove (position i) (position j)

/-- Compare first hitting times. For every margin d there is a scale r
where a clear interval of length r+d is present by the end of the first
word divisible by 2^r, if such a word occurs. -/
def H2 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v | Eligible a n v} (a n)) →
    ∀ d : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ n, 2^r ∣ a n →
      ∃ s : ℕ, s + (r + d) ≤ bitOffset a (n+1) ∧
        ∀ i < s + (r + d), (s ≤ i ∨ ∃ t, ZeroAt (bitOffset a t) (a t) i) →
        ∀ j < s + (r + d), (s ≤ j ∨ ∃ t, ZeroAt (bitOffset a t) (a t) j) →
          ¬ KnightMove (position i) (position j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396836.main := by
  classical
  intro h₁ h₂
  obtain ⟨a,h0,ha⟩ := construction
  refine ⟨a,h0,fun n _ => ha n,?_⟩
  intro v hv
  by_contra! miss
  obtain ⟨d,force⟩ := earlier_multiple_of_omission ha hv miss
  obtain ⟨r,_,hr⟩ := h₂ a ha d
  obtain ⟨s,hs⟩ := h₁ a ha (r+d)
  obtain ⟨n,hn,_⟩ := force r s hs
  have hex : ∃ n, 2^r ∣ a n := ⟨n,hn⟩
  obtain ⟨u,hu,hc⟩ := hr (Nat.find hex) (Nat.find_spec hex)
  obtain ⟨j,hj,hend⟩ := force r u hc
  have hle := (offsets a).monotone (Nat.succ_le_succ (Nat.find_min' hex hj))
  exact (not_lt_of_ge (le_trans hu hle)) hend

end OMA.R_oeis_a396836_R2
