import OMAStatements.S_oeis_a342158
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Credit: @julianibarz
open OMA.S_oeis_a342158

lemma prefix_large {q r x} (h : Prefix q r x) : 10 ≤ x := by
  rcases h with ⟨hq,_,_,e,m,hm,rfl⟩
  have := Nat.le_mul_of_pos_right (10*q+r) (by omega : 0<10^e)
  omega

-- A one-digit term can impose a leading digit on the next term. Zero means no restriction.
structure State where
  seen : Finset ℕ
  last : ℕ
  required : ℕ
  required_lt : required < 10

def Candidate (s : State) (x : ℕ) : Prop :=
  x ∉ s.seen ∧ (s.required ≠ 0 → Leading s.required x) ∧ Admissible s.last x

lemma hasCandidate (s : State) : ∃ x, Candidate s x := by
  let d := if s.required = 0 then 1 else s.required
  have hd : 0 < d ∧ d < 10 := by
    dsimp [d]
    split <;> have := s.required_lt <;> omega
  let e := s.seen.sup id
  let x := (10 * d + s.last % d) * 10 ^ e
  have hr := Nat.mod_lt s.last hd.1
  have he : 0 < 10^e := by positivity
  refine ⟨x,?_,?_,Or.inr ⟨d,s.last%d,⟨hd.1,hd.2,by omega,e,0,he,rfl⟩,rfl⟩⟩
  · intro hx
    have hle : x ≤ e := Finset.le_sup (f:=id) hx
    have hpow : e < 10^e := Nat.lt_pow_self (by decide)
    exact hpow.not_ge ((Nat.le_mul_of_pos_left _ (by omega : 0<10*d+s.last%d)).trans hle)
  intro h
  have hd' : s.required=d := by simp [d,h]
  rw [hd']
  refine ⟨hd.1,hd.2,e+1,?_,?_⟩ <;> rw [pow_succ] <;> unfold x
  · nlinarith [Nat.zero_le (s.last%d*10^e)]
  · nlinarith [Nat.mul_lt_mul_of_pos_right (show s.last%d<10 by omega) he]

noncomputable def pick (s : State) := sInf {x | Candidate s x}

lemma pick_candidate (s : State) : Candidate s (pick s) :=
  Nat.sInf_mem (s:={x | Candidate s x}) (hasCandidate s)

lemma pick_min {s : State} {x} (h : Candidate s x) : pick s ≤ x :=
  Nat.sInf_le (s:={y | Candidate s y}) h

lemma candidate_pos {s : State} {x : ℕ} (h : Candidate s x) : 0 < x := by
  rcases h.2.2 with h | ⟨q, r, h, _⟩
  · exact h.1
  · have := prefix_large h
    omega

noncomputable def State.advance (s : State) : State where
  seen := insert (pick s) s.seen
  last := pick s
  required := if pick s < 10 then s.last % pick s else 0
  required_lt := by
    split
    · have := Nat.mod_lt s.last (candidate_pos (pick_candidate s))
      omega
    · omega

noncomputable def state : ℕ → State
  | 0 => ⟨{1}, 1, 0, by decide⟩
  | n + 1 => (state n).advance

noncomputable def seq (n : ℕ) : ℕ := (state n).last

lemma seq_zero : seq 0 = 1 := rfl

lemma seq_succ (n : ℕ) : seq (n + 1) = pick (state n) := rfl

lemma seq_candidate (n : ℕ) : Candidate (state n) (seq (n + 1)) :=
  pick_candidate (state n)

lemma required_succ (n : ℕ) :
    (state (n + 1)).required = if seq (n + 1) < 10 then seq n % seq (n + 1) else 0 :=
  rfl

lemma mem_seen {x n : ℕ} : x ∈ (state n).seen ↔ ∃ i ≤ n, seq i = x := by
  induction n with
  | zero => simp [state, seq_zero, eq_comm]
  | succ n ih =>
    change x ∈ insert (seq (n + 1)) (state n).seen ↔ _
    simp only [Finset.mem_insert,ih,Nat.le_succ_iff,or_and_right,exists_or]
    simp [or_comm,eq_comm]

lemma seq_injective : Function.Injective seq := by
  have h (i j : ℕ) (lt : i < j) : seq i ≠ seq j := by
    obtain _|k := j
    · omega
    exact fun e => (seq_candidate k).1 (mem_seen.mpr ⟨i,by omega,e⟩)
  intro i j e
  exact le_antisymm (le_of_not_gt fun u => h j i u e.symm) (le_of_not_gt fun u => h i j u e)

lemma seq_valid : Valid seq := by
  refine ⟨seq_injective, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simp [seq_zero]
    | succ n => exact candidate_pos (seq_candidate n)
  · intro n
    rcases (seq_candidate n).2.2 with ⟨_, hx, hr⟩ | h
    · have hneed : (state (n + 1)).required = seq n % seq (n + 1) := by
        rw [required_succ, if_pos hx]
      refine Or.inl ⟨hx, ?_⟩
      change 0 < seq n % seq (n + 1) at hr
      simpa only [hneed] using (seq_candidate (n + 1)).2.1 (hneed.symm ▸ Nat.ne_of_gt hr)
    · exact Or.inr h

lemma seq_earliest : Earliest seq := by
  refine ⟨seq_valid, ?_⟩
  intro a ha n h
  cases n with
  | zero =>
    rw [seq_zero]
    exact ha.2.1 0
  | succ n =>
    rw [seq_succ]
    apply pick_min
    refine ⟨?_, ?_, ?_⟩
    · intro hs
      obtain ⟨i, hi, he⟩ := mem_seen.mp hs
      have he' := (h i (by omega)).symm.trans he
      have := ha.1 he'
      omega
    · intro hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ k =>
        rw [required_succ] at hn ⊢
        split at hn
        · rename_i hd
          rw [if_pos hd,h k (by omega),h (k+1) (by omega)]
          rcases ha.2.2 k with ⟨_,hl⟩|⟨_,_,hp,_⟩
          · exact hl
          have := prefix_large hp
          rw [h _ (by omega)] at hd
          omega
        exact (hn rfl).elim
    · change Admissible (seq n) (a (n+1))
      rw [h _ (by omega)]
      rcases ha.2.2 n with ⟨hd,hl⟩|hp
      · exact Or.inl ⟨ha.2.1 _,hd,hl.1⟩
      exact Or.inr hp

lemma eventually_large (x : ℕ) : ∃ N : ℕ, ∀ n ≥ N, x < seq n := by
  have hf : (seq ⁻¹' Set.Iic x).Finite :=
    (Set.finite_Iic x).preimage seq_injective.injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have hle : n ≤ b := hb (show n ∈ seq ⁻¹' Set.Iic x from h)
  omega

lemma appears_if_often (x : ℕ)
    (h : ∀ N, ∃ n ≥ N, 10 ≤ seq n ∧ Admissible (seq n) x) :
    ∃ i, seq i = x := by
  by_contra! hx
  obtain ⟨N, hN⟩ := eventually_large x
  obtain ⟨n, hn, hlarge, ha⟩ := h (N + 1)
  have hneed : (state n).required = 0 := by
    cases n with
    | zero => rfl
    | succ n => rw [required_succ, if_neg (not_lt.mpr hlarge)]
  apply (hN (n+1) (by omega)).not_ge
  exact pick_min (s:=state n) ⟨fun h => by
    obtain ⟨i,_,e⟩ := mem_seen.mp h
    exact hx i e,by simp [hneed],ha⟩

-- After a multi-digit term, every unused number beginning with 10 is admissible.
lemma prefix_ten_appears {x : ℕ} (h : Prefix 1 0 x) : ∃ i, seq i = x := by
  obtain ⟨B, hB⟩ := eventually_large 9
  apply appears_if_often
  intro N
  exact ⟨max N B, le_max_left _ _, hB _ (le_max_right _ _),
    Or.inr ⟨1, 0, h, Nat.mod_one _⟩⟩

-- A sufficiently large block beginning with 10 contains every residue modulo q.
lemma often_residue {q r : ℕ} (hr : r < q) (N : ℕ) :
    ∃ n ≥ N, 10 ≤ seq n ∧ seq n % q = r := by
  let B := (Finset.range N).sup seq
  let e := B + 2 * q
  let p : ℕ := 10 ^ e
  let base := 10 * p
  let x := q * (base / q + 1) + r
  have hpow : e < p := Nat.lt_pow_self (by omega)
  have hbase : p≤base := by omega
  have hmod : base % q < q := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mod_add_div base q
  have hx : x = q*(base/q)+q+r := by simp [x,Nat.mul_add]
  unfold e at hpow
  have hp : Prefix 1 0 x := by
    refine ⟨by decide,by decide,by decide,e,x-base,by change _ < p; omega,?_⟩
    change x = base + (x-base)
    omega
  obtain ⟨n,hn⟩ := prefix_ten_appears hp
  refine ⟨n,?_,hn.symm ▸ prefix_large hp,by rw [hn,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]⟩
  by_contra! h
  have hle : seq n ≤ B := Finset.le_sup (Finset.mem_range.mpr h)
  omega

lemma seq_range (x : ℕ) : (∃ n, seq n = x) ↔ Allowed x := by
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl ⟨by rw [seq_zero]; omega, by rw [seq_zero]; omega⟩
    | succ n =>
      rcases (seq_candidate n).2.2 with ⟨hp, hl, _⟩ | ⟨q, r, hq, hr⟩
      · exact Or.inl ⟨hp, hl⟩
      · exact Or.inr ⟨q, r, hq, hr ▸ Nat.mod_lt _ hq.1⟩
  · intro ha
    rcases ha with ⟨hp, hl⟩ | ⟨q, r, hp, hr⟩
    · by_cases he : x = 1
      · exact ⟨0, seq_zero.trans he.symm⟩
      · apply appears_if_often
        intro N
        obtain ⟨n, hn, hlarge, hmod⟩ := often_residue (q := x) (r := 1) (by omega) N
        exact ⟨n, hn, hlarge, Or.inl ⟨hp, hl, by omega⟩⟩
    · apply appears_if_often
      intro N
      obtain ⟨n, hn, hlarge, hmod⟩ := often_residue hr N
      exact ⟨n, hn, hlarge, Or.inr ⟨q, r, hp, hmod⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a342158.main := by
  refine ⟨seq, ⟨seq_earliest, seq_range⟩, ?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (ha.1.2 seq seq_valid n ih)
      (seq_earliest.2 a ha.1.1 n (fun i hi => (ih i hi).symm))
