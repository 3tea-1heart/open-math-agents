import OMAStatements.S_oeis_a299636



namespace Complementary
open OMA.S_oeis_a299636

private lemma put_bit (m n j : ℕ) : (put m n).testBit j = true ↔ m.testBit j = true ∨ n=j := by
  simp [put,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private lemma occupied_bit (s : Round) (j : ℕ) :
    (occupied s).testBit j = true ↔ s.as.testBit j = true ∨ s.bs.testBit j = true ∨ s.cs.testBit j = true := by
  simp [occupied,or_assoc]

private lemma scan_spec (mask fuel lo : ℕ) (h : mask.testBit (lo+fuel)=false) :
    lo ≤ scan mask fuel lo ∧ mask.testBit (scan mask fuel lo)=false ∧
      ∀ j, lo ≤ j → j<scan mask fuel lo → mask.testBit j=true := by
  induction fuel generalizing lo with
  | zero => simp only [scan]; exact ⟨le_rfl,by simpa using h,fun _ _ _ ↦ by omega⟩
  | succ f ih =>
    cases h₀ : mask.testBit lo with
    | false => simp [scan,h₀]; omega
    | true =>
      have hh := ih (lo+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      simp only [scan,h₀,if_true]
      exact ⟨by omega,hh.2.1,fun j hj hk ↦ by
        by_cases h' : j=lo
        · simpa [h'] using h₀
        · exact hh.2.2 j (by omega) hk⟩

private lemma firstFree_spec (m lo : ℕ) :
    lo ≤ firstFree m lo ∧ m.testBit (firstFree m lo)=false ∧
      ∀ j, lo ≤ j → j<firstFree m lo → m.testBit j=true := by
  apply scan_spec
  apply Nat.testBit_lt_two_pow
  exact (Nat.lt_log2_self (n := m)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma firstFree_le {m lo j : ℕ} (hle : lo ≤ j) (hj : m.testBit j=false) :
    firstFree m lo ≤ j := by
  by_contra! hn
  have := (firstFree_spec m lo).2.2 j hle hn
  simp_all

private structure Good (s : Round) : Prop where
  bpos : 0 < s.b
  apos : 0 < s.a
  aBound : s.a < 2*s.b
  cEq : s.c = s.a+s.b
  aTop : ∀ j, s.as.testBit j=true → j ≤ s.a
  bTop : ∀ j, s.bs.testBit j=true → j ≤ s.b
  cTop : ∀ j, s.cs.testBit j=true → j ≤ s.c
  cSep : ∀ j, s.cs.testBit j=true → s.cs.testBit (j+1)=false
  cover : ∀ j, 0<j → j ≤ s.b → (occupied s).testBit j=true

private theorem initial : Good (prefixRound 0) := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · intro j hj
    change (2^1:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^2:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    simp [prefixRound,← hj]
  · intro j hj
    change (2^3:ℕ).testBit j = true at hj
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    subst j; decide
  · intro j hj hl
    change j ≤ 2 at hl; interval_cases j <;> decide

private lemma bounds {s : Round} (hs : Good s) :
    2*s.b ≤ (advance s).a ∧ (advance s).a ≤ 2*s.b+1 ∧ s.b < (advance s).b := by
  let x := 2*s.b
  have ha := (firstFree_spec (occupied s) x).1
  have hb := (firstFree_spec (put (occupied s) (firstFree (occupied s) x)) (s.b+1)).1
  change x ≤ firstFree (occupied s) x ∧ firstFree (occupied s) x ≤ x+1 ∧ _
  refine ⟨ha,?_,hb⟩
  by_cases h : (occupied s).testBit x=true
  · apply firstFree_le (by omega)
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h₀|h₀|h₀ := (occupied_bit _ _).1 h
    · have := hs.aTop _ h₀; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₀; dsimp [x] at this; have := hs.bpos; omega
    obtain h₁|h₁|h₁ := (occupied_bit _ _).1 hh
    · have := hs.aTop _ h₁; dsimp [x] at this; have := hs.aBound; omega
    · have := hs.bTop _ h₁; dsimp [x] at this; omega
    have := hs.cSep _ h₀; simp_all
  · exact (firstFree_le (le_refl x) (Bool.eq_false_iff.mpr h)).trans (by omega)

private lemma advanceGood {s : Round} (hs : Good s) : Good (advance s) := by
  obtain ⟨ha,ha',hb⟩ := bounds hs
  have hA : s.a < (advance s).a := hs.aBound.trans_le ha
  have hC : s.c+2 ≤ (advance s).c := by
    change s.c+2 ≤ (advance s).a+(advance s).b
    have := hs.cEq; omega
  refine ⟨by omega,by omega,by omega,rfl,?_,?_,?_,?_,?_⟩
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · exact (hs.aTop _ h).trans hA.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · exact (hs.bTop _ h).trans hb.le
    · exact le_of_eq h.symm
  · intro j hj
    obtain h|h := (put_bit _ _ _).mp hj
    · have := hs.cTop _ h; omega
    · exact le_of_eq h.symm
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain h|h := (put_bit _ _ _).mp hj <;> obtain h'|h' := (put_bit _ _ _).mp hh
    · have := hs.cSep _ h; simp_all
    · change (advance s).c = j+1 at h'
      have := hs.cTop _ h; omega
    · change (advance s).c = j at h
      have := hs.cTop _ h'; omega
    · change (advance s).c = j at h
      change (advance s).c = j+1 at h'
      omega
  · intro j hj hle
    rw [occupied_bit]
    change (put s.as (advance s).a).testBit j=true ∨ (put s.bs (advance s).b).testBit j=true ∨ (put s.cs (advance s).c).testBit j=true
    simp only [put_bit]
    by_cases h₁ : j ≤ s.b
    · have := (occupied_bit s j).1 (hs.cover _ hj h₁); tauto
    by_cases h₂ : j=(advance s).b
    · tauto
    have h := (firstFree_spec (put (occupied s) (advance s).a) (s.b+1)).2.2 j (by omega) (by exact lt_of_le_of_ne hle h₂)
    rw [put_bit,occupied_bit] at h
    tauto

private lemma good (n : ℕ) : Good (prefixRound n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact advanceGood ih

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private abbrev a (n : ℕ) := (prefixRound n).a
private abbrev b (n : ℕ) := (prefixRound n).b
private abbrev c (n : ℕ) := (prefixRound n).c

private theorem stepA (n : ℕ) : 2*b n ≤ a (n+1) ∧ a (n+1) ≤ 2*b n+1 :=
  ⟨(bounds (good n)).1,(bounds (good n)).2.1⟩
private theorem monoB : StrictMono b := strictMono_nat_of_lt_succ (fun n ↦ (bounds (good n)).2.2)
private theorem monoA : StrictMono a := strictMono_nat_of_lt_succ
  (fun n ↦ (good n).aBound.trans_le (stepA n).1)
private theorem monoC : StrictMono c := strictMono_nat_of_lt_succ (fun n ↦ by
  have h := monoA (Nat.lt_succ_self n)
  have g := monoB (Nat.lt_succ_self n)
  exact (good n).cEq.trans_lt (show a n+b n < a (n+1)+b (n+1) from add_lt_add h g))

private theorem boundsC (n : ℕ) : 3*b n < c (n+1) ∧ c (n+1) < 3*b (n+1) := by
  have h := stepA n
  have hb : b n < b (n+1) := monoB (Nat.lt_succ_self n)
  change 3*b n < a (n+1)+b (n+1) ∧ a (n+1)+b (n+1)<3*b (n+1)
  omega

private def Exclusive (s : Round) : Prop := ∀ j,
    ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
    ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
    ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true)

private theorem exclusive (n : ℕ) : Exclusive (prefixRound n) := by
  induction n with
  | zero =>
    intro j
    change ¬((2^1 : ℕ).testBit j=true ∧ (2^2 : ℕ).testBit j=true) ∧
      ¬((2^1 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true) ∧
      ¬((2^2 : ℕ).testBit j=true ∧ (2^3 : ℕ).testBit j=true)
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]; omega
  | succ n ih =>
    let s := prefixRound n
    let t := advance s
    have hga := firstFree_spec (occupied s) (2*s.b)
    have hgb := firstFree_spec (put (occupied s) t.a) (s.b+1)
    have hA : ¬(occupied s).testBit t.a = true := by simp [t,advance,hga.2.1]
    have hB : ¬(put (occupied s) t.a).testBit t.b = true := by exact Bool.eq_false_iff.mp hgb.2.1
    rw [put_bit,occupied_bit] at hB
    rw [occupied_bit] at hA
    have h : Good s := good n
    have hg := bounds h
    have hAB : t.a ≠ t.b := fun he ↦ hB (.inr he)
    have hTA : s.a<t.a := h.aBound.trans_le hg.1
    have hTB : s.b<t.b := hg.2.2
    have hcs : s.c < t.c := monoC (Nat.lt_succ_self n)
    have hCA : t.a < t.c := by change t.a<t.a+t.b; omega
    have hCB : t.b < t.c := by change t.b<t.a+t.b; omega
    have hOldC : ¬s.as.testBit t.c=true ∧ ¬s.bs.testBit t.c=true ∧ ¬s.cs.testBit t.c=true := by
      exact ⟨fun e ↦ (by have := h.aTop _ e; omega),fun e ↦ (by have := h.bTop _ e; omega),
        fun e ↦ (by have := h.cTop _ e; omega)⟩
    intro j
    change ¬((put s.as t.a).testBit j=true ∧ (put s.bs t.b).testBit j=true) ∧
      ¬((put s.as t.a).testBit j=true ∧ (put s.cs t.c).testBit j=true) ∧
      ¬((put s.bs t.b).testBit j=true ∧ (put s.cs t.c).testBit j=true)
    simp only [put_bit]
    have hi := ih j
    change ¬(s.as.testBit j=true ∧ s.bs.testBit j=true) ∧
      ¬(s.as.testBit j=true ∧ s.cs.testBit j=true) ∧
      ¬(s.bs.testBit j=true ∧ s.cs.testBit j=true) at hi
    by_cases e : t.a=j
    · subst j; simp_all +arith; omega
    by_cases e' : t.b=j
    · subst j; simp_all +arith; omega
    by_cases e'' : t.c=j
    · subst j; simp_all +arith
    tauto

private theorem prefixMask (f mask : Round → ℕ) (h₀ : ∀ j, (mask (prefixRound 0)).testBit j=true ↔ f (prefixRound 0)=j)
    (h₁ : ∀ s j, (mask (advance s)).testBit j=true ↔ (mask s).testBit j=true ∨ f (advance s)=j)
    (n j : ℕ) : (mask (prefixRound n)).testBit j=true ↔ ∃ i ≤ n, f (prefixRound i)=j := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    change (mask (advance (prefixRound n))).testBit j=true ↔ _
    rw [h₁,ih]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n+1,le_rfl,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases hl : i ≤ n
      · exact .inl ⟨i,hl,e⟩
      · have : i=n+1 := by omega
        subst i; exact .inr e

private lemma seenA (n j : ℕ) : (prefixRound n).as.testBit j=true ↔ ∃ i ≤ n, a i=j := by
  apply prefixMask Round.a Round.as
  · intro k
    change (2^1:ℕ).testBit k=true ↔ 1=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma seenB (n j : ℕ) : (prefixRound n).bs.testBit j=true ↔ ∃ i ≤ n, b i=j := by
  apply prefixMask Round.b Round.bs
  · intro k
    change (2^2:ℕ).testBit k=true ↔ 2=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma seenC (n j : ℕ) : (prefixRound n).cs.testBit j=true ↔ ∃ i ≤ n, c i=j := by
  apply prefixMask Round.c Round.cs
  · intro k
    change (2^3:ℕ).testBit k=true ↔ 3=k
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
  · exact fun s k ↦ put_bit _ _ _

private lemma index_le {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) : j ≤ f j := by
  induction j with
  | zero => omega
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self j)))

private lemma mask_all {f : ℕ → ℕ} (hf : StrictMono f) (j : ℕ) :
    (∃ i ≤ j, f i=j) ↔ ∃ i, f i=j := by
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,h ▸ index_le hf i,h⟩

private lemma partition (j : ℕ) (hj : 0<j) :
    let A := ∃ i, a i=j
    let B := ∃ i, b i=j
    let C := ∃ i, c i=j
    (A ∨ B ∨ C) ∧ ¬(A ∧ B) ∧ ¬(A ∧ C) ∧ ¬(B ∧ C) := by
  have h := (good j).cover j hj (index_le monoB j)
  have hh := exclusive j j
  change ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).bs.testBit j=true) ∧
    ¬((prefixRound j).as.testBit j=true ∧ (prefixRound j).cs.testBit j=true) ∧
    ¬((prefixRound j).bs.testBit j=true ∧ (prefixRound j).cs.testBit j=true) at hh
  rw [occupied_bit] at h
  simp only [seenA,seenB,seenC,mask_all monoA,mask_all monoB,mask_all monoC] at h hh
  exact ⟨h,hh⟩

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private noncomputable def count (f : ℕ → ℕ) (hf : StrictMono f) (x : ℕ) : ℕ :=
  Nat.find (show ∃ n, x<f n from ⟨x+1, (Nat.lt_succ_self _).trans_le (index_le hf _)⟩)

private lemma count_spec {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) : x < f (count f hf x) := by
  unfold count; apply Nat.find_spec (p := fun n ↦ x < f n)
private lemma lt_count {f : ℕ → ℕ} (hf : StrictMono f) (x i : ℕ) :
    i < count f hf x ↔ f i ≤ x := by
  constructor
  · exact fun h ↦ Nat.le_of_not_gt (Nat.find_min (p := fun n ↦ x < f n) _ h)
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) ((count_spec hf x).trans_le (hf.monotone h'))

open Classical in
private lemma count_succ {f : ℕ → ℕ} (hf : StrictMono f) (x : ℕ) :
    count f hf (x+1) = count f hf x + (if ∃ i, f i=x+1 then 1 else 0) := by
  classical
  have h := count_spec hf x
  have h₁ : count f hf x ≤ count f hf (x+1) := by
    by_contra! H
    have := (lt_count hf _ _).1 H
    have hh := count_spec hf (x+1)
    omega
  have h₂ : count f hf (x+1) ≤ count f hf x+1 := by
    by_contra! H
    have := (lt_count hf _ _).1 H
    have h' : f (count f hf x) < f (count f hf x+1) := hf (by omega)
    omega
  split_ifs with he
  · obtain ⟨i,hi⟩ := he
    have l : i < count f hf (x+1) := (lt_count hf _ _).2 hi.le
    have r : ¬ i < count f hf x := fun hn ↦ by have := (lt_count hf _ _).1 hn; omega
    omega
  · by_contra! h'
    have l : count f hf x < count f hf (x+1) := by omega
    have hh := (lt_count hf _ _).1 l
    exact he ⟨count f hf x,by omega⟩

private theorem positiveCount {f : ℕ → ℕ} (hf : StrictMono f) (h : 0<f 0) : count f hf 0=0 := by
  by_contra! he
  have hh := (lt_count hf 0 0).1 (by omega : 0 < count f hf 0)
  omega

private noncomputable abbrev A := count a monoA
private noncomputable abbrev B := count b monoB
private noncomputable abbrev C := count c monoC

private theorem sum_count (x : ℕ) : A x + B x + C x=x := by
  classical
  induction x with
  | zero => simp only [A,B,C,positiveCount monoA (by decide),positiveCount monoB (by decide),positiveCount monoC (by decide)]
  | succ x ih =>
    have hh := partition (x+1) (by omega)
    dsimp only at hh
    dsimp only [A,B,C] at ih ⊢
    rw [count_succ monoA,count_succ monoB,count_succ monoC]
    split_ifs <;> first | omega | tauto

private theorem countA (x : ℕ) : B (x/2) ≤ A x ∧ A x ≤ B (x/2)+1 := by
  have hba (i : ℕ) : a i ≤ 2*b i := (good i).aBound.le
  constructor
  · by_contra! hn
    have h := (lt_count monoB _ _).1 hn
    have h' := count_spec monoA x
    have hh := hba (A x)
    change x < a (A x) at h'
    omega
  · by_contra! hn
    have h := (lt_count monoA _ _).1 hn
    have h' := count_spec monoB (x/2)
    have hh := (stepA (B (x/2))).1
    change x/2 < b (B (x/2)) at h'
    omega

private theorem countC (x : ℕ) : B (x/3) ≤ C x ∧ C x ≤ B (x/3)+1 := by
  have hbc (i : ℕ) : c i ≤ 3*b i := by
    cases i with
    | zero => decide
    | succ i => exact (boundsC i).2.le
  constructor
  · by_contra! hn
    have h := (lt_count monoB _ _).1 hn
    have h' := count_spec monoC x
    have hh := hbc (C x)
    change x < c (C x) at h'
    omega
  · by_contra! hn
    have h := (lt_count monoC _ _).1 hn
    have h' := count_spec monoB (x/3)
    have hh := (boundsC (B (x/3))).1
    change x/3 < b (B (x/3)) at h'
    omega

private theorem integer_error (x : ℕ) :
    B x+B (x/2)+B (x/3) ≤ x ∧ x ≤ B x+B (x/2)+B (x/3)+2 := by
  have := sum_count x; have := countA x; have := countC x; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private noncomputable def Q (x : ℝ) := (B ⌊x⌋₊:ℝ) - 6*x/11

private lemma Q_measurable : Measurable Q :=
  ((measurable_from_nat (f := fun n ↦ (B n:ℝ))).comp Nat.measurable_floor).sub (by fun_prop)

private lemma Q_small (x : ℝ) (hx : x<1) : Q x = -6*x/11 := by
  have h := Nat.floor_eq_zero.mpr hx
  simp [Q,h,B,positiveCount monoB (by decide)]; ring

private lemma Q_scale (x : ℝ) (hx : 0 ≤ x) :
    -3 ≤ Q x+Q (x/2)+Q (x/3) ∧ Q x+Q (x/2)+Q (x/3) ≤ 0 := by
  simp only [Q, Nat.floor_div_ofNat]
  have h := integer_error ⌊x⌋₊
  have hl : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le hx
  have hu : x < (⌊x⌋₊:ℝ)+1 := Nat.lt_floor_add_one x
  have h₁ : (B ⌊x⌋₊:ℝ)+B (⌊x⌋₊/2)+B (⌊x⌋₊/3) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast h.1
  have h₂ : (⌊x⌋₊:ℝ) ≤ (B ⌊x⌋₊:ℝ)+B (⌊x⌋₊/2)+B (⌊x⌋₊/3)+2 := by exact_mod_cast h.2
  constructor <;> linarith

private theorem two_sided (hu : ¬∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M) :
    (∀ K : ℤ, ∃ n : ℕ, 6*(b n:ℤ)-11*n < -K) ∧
    (∀ K : ℤ, ∃ n : ℕ, K < 6*(b n:ℤ)-11*n) := by
  constructor
  · intro K; by_contra! hb
    have ub (x : ℝ) (hx : 0 ≤ x) : Q x ≤ |(K:ℝ)/11|+1 := by
      let j := B ⌊x⌋₊
      by_cases hj : j=0
      · unfold Q; change (j:ℝ)-6*x/11 ≤ _
        rw [hj]; norm_num; linarith [abs_nonneg ((K:ℝ)/11)]
      have hle : b (j-1) ≤ ⌊x⌋₊ := (lt_count monoB _ _).1 (by change j-1<j; omega)
      have h := hb (j-1)
      have hb' : -(K:ℝ) ≤ 6*(b (j-1):ℝ)-11*((j-1:ℕ):ℝ) := by exact_mod_cast h
      have hle' : (b (j-1):ℝ) ≤ x := (by exact_mod_cast hle : (b (j-1):ℝ) ≤ (⌊x⌋₊:ℝ)).trans (Nat.floor_le hx)
      rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at hb'
      change (j:ℝ)-6*x/11 ≤ _
      linarith [le_abs_self ((K:ℝ)/11)]
    apply hu
    refine ⟨3+2*(|(K:ℝ)/11|+1),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · have h := (Q_scale x hx).1
      have h₁ := ub (x/2) (by positivity)
      have h₂ := ub (x/3) (by positivity)
      linarith
    · linarith [ub x hx,abs_nonneg ((K:ℝ)/11)]
  · intro K; by_contra! hb
    have lb (x : ℝ) (hx : 0 ≤ x) : -(K:ℝ)/11-1 ≤ Q x := by
      let j := B ⌊x⌋₊
      have hle : ⌊x⌋₊ < b j := count_spec monoB _
      have hle' : x < (b j:ℝ) := (Nat.floor_lt hx).mp hle
      have hb' : 6*(b j:ℝ)-11*(j:ℝ) ≤ (K:ℝ) := by exact_mod_cast hb j
      change _ ≤ (j:ℝ)-6*x/11
      linarith
    apply hu
    refine ⟨3+2*(|-(K:ℝ)/11-1|),fun x hx ↦ abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [lb x hx,neg_abs_le (-(K:ℝ)/11-1),abs_nonneg (-(K:ℝ)/11-1)]
    · have h := (Q_scale x hx).2
      have h₁ := lb (x/2) (by positivity)
      have h₂ := lb (x/3) (by positivity)
      linarith [neg_abs_le (-(K:ℝ)/11-1)]

end Complementary


namespace Complementary
open MeasureTheory Set

private noncomputable def windowIntegrand (Q : ℝ → ℝ) (T d : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  (Q (T*v/d) : ℂ) * (v : ℂ)^(-s-1)

private theorem window_scale (Q : ℝ → ℝ) (T d : ℝ) (s : ℂ) (hd : 0 < d) :
    (∫ v in Ioi d, windowIntegrand Q T d s v) =
      (d : ℂ)^(-s) * ∫ v in Ioi (1 : ℝ), windowIntegrand Q T 1 s v := by
  have scale := integral_comp_mul_left_Ioi' (windowIntegrand Q T d s) 1 hd
  rw [mul_one] at scale
  rw [← scale]
  have point : ∀ v ∈ Ioi (1:ℝ), windowIntegrand Q T d s (d*v) =
      (d:ℂ)^(-s-1) * windowIntegrand Q T 1 s v := by
    intro v hv
    have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
    simp only [windowIntegrand, div_one, Complex.ofReal_mul]
    rw [show T*(d*v)/d=T*v by field_simp, Complex.mul_cpow_ofReal_nonneg hd.le hv']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi point, integral_const_mul,
      ← Complex.coe_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  calc
    (d:ℂ) * (d:ℂ)^(-s-1) = (d:ℂ)^((1:ℂ)+(-s-1)) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hd.ne'), Complex.cpow_one]
    _ = _ := by congr 1; ring


theorem discrepancy_window_bound (Q : ℝ → ℝ) (T : ℝ) (s : ℂ)
    (hT : 0 < T) (hs : 0 < s.re) (hm : Measurable Q)
    (hQ : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M)
    (hH : ∀ x : ℝ, 0 < x → |Q x + Q (x/2) + Q (x/3)| ≤ 3)
    (hz : 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) = 0) :
    ‖(∫ v in (1:ℝ)..2, (Q (T*v/2):ℂ)*(v:ℂ)^(-s-1)) +
      (∫ v in (1:ℝ)..3, (Q (T*v/3):ℂ)*(v:ℂ)^(-s-1))‖ ≤ 3/s.re := by
  obtain ⟨M,hM⟩ := hQ
  have he : (-s-1).re < -1 := by simp; linarith
  have hint (d : ℝ) (hd : 0 < d) : IntegrableOn (windowIntegrand Q T d s) (Ioi (1:ℝ)) := by
    apply (integrableOn_Ioi_cpow_of_lt he (by norm_num : (0:ℝ)<1)).bdd_mul (c:=M)
    · exact (Complex.measurable_ofReal.comp (hm.comp (measurable_const.mul measurable_id |>.div_const d))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 ≤ v := by have := mem_Ioi.mp hv; linarith
      simpa using hM (T*v/d) (div_nonneg (mul_nonneg hT.le hv') hd.le)
  let I (d a : ℝ) := ∫ v in Ioi a, windowIntegrand Q T d s v
  have h2 := window_scale Q T 2 s (by norm_num)
  have h3 := window_scale Q T 3 s (by norm_num)
  change I 2 2 = (2:ℂ)^(-s) * I 1 1 at h2
  change I 3 3 = (3:ℂ)^(-s) * I 1 1 at h3
  have zero : I 1 1 + I 2 2 + I 3 3 = 0 := by
    rw [h2,h3]
    linear_combination (I 1 1) * hz
  change ‖(∫ v in (1:ℝ)..2, windowIntegrand Q T 2 s v) +
    (∫ v in (1:ℝ)..3, windowIntegrand Q T 3 s v)‖ ≤ _
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (hint 2 (by norm_num)) (by norm_num : (1:ℝ)≤2),
      ← intervalIntegral.integral_Ioi_sub_Ioi (hint 3 (by norm_num)) (by norm_num : (1:ℝ)≤3)]
  change ‖(I 2 1-I 2 2)+(I 3 1-I 3 3)‖ ≤ _
  rw [show (I 2 1-I 2 2)+(I 3 1-I 3 3)=I 1 1+I 2 1+I 3 1 by linear_combination -zero]
  dsimp only [I]
  have pair : IntegrableOn (fun v => windowIntegrand Q T 1 s v + windowIntegrand Q T 2 s v) (Ioi (1:ℝ)) :=
    (hint 1 (by norm_num)).add (hint 2 (by norm_num))
  rw [← integral_add (hint 1 (by norm_num)) (hint 2 (by norm_num)), ← integral_add pair (hint 3 (by norm_num))]
  calc
    _ ≤ ∫ v in Ioi (1:ℝ), 3*v^(-s.re-1) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)).const_mul 3)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v hv
      have hv' : 0 < v := by have := mem_Ioi.mp hv; linarith
      simp only [windowIntegrand, div_one, ← add_mul, ← Complex.ofReal_add, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hv',
        Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hH _ (mul_pos hT hv')) (Real.rpow_nonneg hv'.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) (by norm_num : (0:ℝ)<1)]
      simp; ring

end Complementary


namespace Complementary
open Complex Finset

private abbrev QQ := ℚ × ℚ
private def cc (u : QQ) : ℂ := ⟨u.1,u.2⟩
private def qmul (u v : QQ) : QQ := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
private def qt (u : QQ) : ℕ → QQ × QQ
  | 0 => ((1,0),(0,0))
  | n+1 =>
    let (y,s) := qt u n
    let v := qmul y u
    ((v.1/(n+1),v.2/(n+1)),(s.1+y.1,s.2+y.2))

private lemma qt_spec (u : QQ) (n : ℕ) :
    cc (qt u n).1=(cc u)^n/n.factorial ∧
    cc (qt u n).2=∑ i ∈ range n, (cc u)^i/i.factorial := by
  induction n with
  | zero => constructor <;> apply Complex.ext <;> norm_num [qt,cc]
  | succ n ih =>
    obtain ⟨hp,hs⟩ := ih
    have hm : cc (qt u (n+1)).1 = cc ((qt u n).1) * cc u / (n+1) := by
      rw [show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by simp]
      apply Complex.ext
      · rw [Complex.div_natCast_re,Complex.mul_re]; dsimp [qt,cc,qmul]; push_cast; ring
      · rw [Complex.div_natCast_im,Complex.mul_im]; dsimp [qt,cc,qmul]; push_cast; ring
    have ha : cc (qt u (n+1)).2 = cc ((qt u n).2) + cc ((qt u n).1) := by
      apply Complex.ext <;> simp [qt,cc]
    rw [hm,ha,hp,hs,Finset.sum_range_succ,pow_succ,Nat.factorial_succ]
    push_cast
    constructor
    · field_simp
    · rfl

private noncomputable def z0 : ℂ := 0.73323483 + 13.97439287*I
private def zl (l m : ℚ) : QQ := (-(73323483/100000000)*l, -(1397439287/100000000)*l + m*(3141592654/1000000000))
private def u2 := zl (693147181/1000000000) 3
private def u3 := zl (1098612289/1000000000) 5
private noncomputable def lc2 : ℝ := 693147181/1000000000
private noncomputable def lc3 : ℝ := 1098612289/1000000000

private lemma z0_spec : z0.re=0.73323483 ∧ z0.im=13.97439287 := by norm_num [z0,Complex.mul_re,Complex.mul_im]
private lemma z0_norm : ‖z0‖ ≤ 15 := (norm_le_abs_re_add_abs_im _).trans (by rw [z0_spec.1,z0_spec.2]; norm_num)

private lemma q_norm (u : QQ) (h : |u.1| + |u.2| ≤ 2) : ‖cc u‖ ≤ 2 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  change |(u.1:ℝ)|+|(u.2:ℝ)| ≤ 2
  exact_mod_cast h

private lemma exp_q (u : QQ) (hu : |u.1|+|u.2| ≤ 2) :
    ‖exp (cc u)-cc (qt u 16).2‖ ≤ 1/100000000 := by
  rw [(qt_spec u 16).2]
  have h := q_norm u hu
  have hh := Complex.exp_bound' (x := cc u) (n := 16) (by norm_num; linarith)
  apply hh.trans
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 16
  norm_num [Nat.factorial] at *; linarith

private lemma residual_q :
    ‖1 - cc (qt u2 16).2 - cc (qt u3 16).2‖ ≤ 1/100000000 := by
  have h : |1-((qt u2 16).2).1-((qt u3 16).2).1| +
      |0-((qt u2 16).2).2-((qt u3 16).2).2| ≤ 1/100000000 := by decide +kernel
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,cc]
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hh
  linarith

private lemma zl_close (l l' : ℝ) (m : ℕ) (u : QQ)
    (hu : cc u = -l' * z0 + m * ((3141592654/1000000000 : ℂ)*I))
    (hl : |l-l'| ≤ 1/1000000000) (hm : m≤5) :
    ‖(- (l:ℂ) * z0 + m * ((Real.pi:ℂ)*I)) - cc u‖ ≤ 1/40000000 := by
  have hp : |Real.pi - 3141592654/1000000000| ≤ 1/1000000000 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  have H : (- (l:ℂ)*z0 + m*((Real.pi:ℂ)*I)) - cc u =
      -((l-l':ℝ):ℂ)*z0 + (m:ℂ)*((↑(Real.pi-3141592654/1000000000):ℂ)*I) := by
    rw [hu]; push_cast; ring
  rw [H]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Complex.norm_I,mul_one]
  have hm' : (m:ℝ) ≤ 5 := by exact_mod_cast hm
  nlinarith [mul_le_mul hl z0_norm (norm_nonneg z0) (by norm_num : (0:ℝ) ≤ 1/1000000000),
    mul_le_mul hm' hp (abs_nonneg (Real.pi-3141592654/1000000000)) (by norm_num : (0:ℝ) ≤ 5)]

private noncomputable def phase (l : ℝ) (z : ℂ) := exp (-(l:ℂ)*z)

private lemma phase_approx (l : ℝ) (m : ℕ) (u : QQ) (oddM : (-1:ℂ)^m = -1)
    (hu : |u.1| + |u.2| ≤ 2) (hre : u.1 ≤ 0)
    (h : ‖(-(l:ℂ)*z0 + m*((Real.pi:ℂ)*I)) - cc u‖ ≤ 1/40000000) :
    ‖phase l z0 + cc (qt u 16).2‖ ≤ 1/10000000 := by
  let d := (-(l:ℂ)*z0 + m*((Real.pi:ℂ)*I))-cc u
  have hd : ‖d‖ ≤ 1/40000000 := h
  have he : ‖exp (cc u)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]; change (u.1:ℝ) ≤ 0; exact_mod_cast hre
  have he' := Complex.norm_exp_sub_one_le (x := d) (by linarith)
  have hident : exp (cc u)*exp d = - phase l z0 := by
    rw [← Complex.exp_add,show cc u+d=-(l:ℂ)*z0+m*((Real.pi:ℂ)*I) by dsimp[d];ring,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,oddM,phase,mul_neg_one]
  have heq : phase l z0 + cc (qt u 16).2 =
      -(exp (cc u)*(exp d-1)) -(exp (cc u)-cc (qt u 16).2) := by
    rw [mul_sub,hident]; ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul]
  have hh := exp_q u hu
  nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (exp d-1))]

private noncomputable def pfun (z : ℂ) : ℂ := 1+phase (Real.log 2) z+phase (Real.log 3) z

private lemma residual : ‖pfun z0‖ ≤ 1/1000000 := by
  have h₂ := phase_approx (Real.log 2) 3 u2 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply zl_close (Real.log 2) lc2 3 u2
    · apply Complex.ext <;> norm_num [cc,u2,zl,lc2,z0,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [lc2]; constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
    · decide)
  have h₃ := phase_approx (Real.log 3) 5 u3 (by norm_num) (by decide +kernel) (by decide +kernel) (by
    apply zl_close (Real.log 3) lc3 5 u3
    · apply Complex.ext <;> norm_num [cc,u3,zl,lc3,z0,Complex.mul_re,Complex.mul_im]
    · rw [abs_le]; dsimp [lc3]; constructor <;> linarith [Real.log_three_lt_d9,Real.log_three_gt_d9]
    · decide)
  rw [show pfun z0 = (1-cc (qt u2 16).2-cc (qt u3 16).2) +
    (phase (Real.log 2) z0+cc (qt u2 16).2)+(phase (Real.log 3) z0+cc (qt u3 16).2) by unfold pfun; ring]
  apply (norm_add_le _ _).trans
  have hsum := norm_add_le (1-cc (qt u2 16).2-cc (qt u3 16).2) (phase (Real.log 2) z0+cc (qt u2 16).2)
  linarith [residual_q]

private lemma phase_norm {l : ℝ} (hl : 0 ≤ l) : ‖phase l z0‖ ≤ 1 := by
  rw [phase,Complex.norm_exp,Real.exp_le_one_iff]
  simp [Complex.neg_re,Complex.mul_re,z0_spec.1]
  positivity

private noncomputable def slope : ℂ :=
  -(Real.log 2:ℂ)*phase (Real.log 2) z0 - (Real.log 3:ℂ)*phase (Real.log 3) z0

private lemma slope_large : 1/2 ≤ ‖slope‖ := by
  have iden : (Real.log 3:ℂ) = slope + (Real.log 3:ℂ)*pfun z0 -
      ((Real.log 3:ℂ)-(Real.log 2:ℂ))*phase (Real.log 2) z0 := by
    dsimp [slope,pfun]; ring
  have h := norm_sub_le (slope + (Real.log 3:ℂ)*pfun z0) (((Real.log 3:ℂ)-(Real.log 2:ℂ))*phase (Real.log 2) z0)
  rw [← iden] at h
  have h' := norm_add_le slope ((Real.log 3:ℂ)*pfun z0)
  have A := Real.log_two_gt_d9; have B := Real.log_three_gt_d9
  have D := Real.log_three_lt_d9; have E := Real.log_two_lt_d9
  have hp := phase_norm (l := Real.log 2) (by linarith)
  simp only [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Real.log 3 by linarith),
    abs_of_nonneg (show 0 ≤ Real.log 3-Real.log 2 by linarith)] at h h'
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.log 3-Real.log 2 by linarith),
    mul_le_mul_of_nonneg_left residual (show 0 ≤ Real.log 3 by linarith)]

private lemma phase_remainder (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2) (h : ℂ)
    (hh : ‖h‖ = 1/100000) :
    ‖phase l (z0+h) - phase l z0 - (-(l:ℂ)*phase l z0)*h‖ ≤ (2/100000)^2 := by
  let q : ℂ := -(l:ℂ)*h
  have hq : ‖q‖ ≤ 2/100000 := by
    dsimp [q]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,hh]; linarith
  have e := Complex.norm_exp_sub_one_sub_id_le (x := q) (by linarith)
  have iden : phase l (z0+h) - phase l z0 - (-(l:ℂ)*phase l z0)*h =
      phase l z0 * (Complex.exp q-1-q) := by dsimp [phase,q]; rw [mul_add,Complex.exp_add]; ring
  rw [iden,norm_mul]
  apply (mul_le_mul_of_nonneg_right (phase_norm hl) (norm_nonneg _)).trans
  rw [one_mul]
  exact e.trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)

private lemma boundary_large {z : ℂ} (hz : ‖z-z0‖ = 1/100000) : 1/500000 ≤ ‖pfun z‖ := by
  let h := z-z0
  let e (l : ℝ) := phase l (z0+h)-phase l z0-(-(l:ℂ)*phase l z0)*h
  have h₂ : ‖e (Real.log 2)‖ ≤ (2/100000)^2 := phase_remainder _ (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]) h hz
  have h₃ : ‖e (Real.log 3)‖ ≤ (2/100000)^2 := phase_remainder _ (by linarith [Real.log_three_gt_d9]) (by linarith [Real.log_three_lt_d9]) h hz
  have iden : slope * h = pfun z - (pfun z0 + e (Real.log 2) + e (Real.log 3)) := by
    dsimp [slope,e,h,pfun]; rw [show z0+(z-z0)=z by ring]; ring
  have hn := norm_sub_le (pfun z) (pfun z0 + e (Real.log 2) + e (Real.log 3))
  rw [← iden,norm_mul,show ‖h‖=1/100000 from hz] at hn
  linarith [slope_large,residual,norm_add_le (pfun z0) (e (Real.log 2)),
    norm_add_le (pfun z0 + e (Real.log 2)) (e (Real.log 3))]

private theorem characteristic_root : ∃ s : ℂ,
    ‖s-(0.73323483+13.97439287*I)‖ ≤ 1/100000 ∧ 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)=0 := by
  suffices H : ∃ s : ℂ, ‖s-z0‖ ≤ 1/100000 ∧ pfun s=0 by
    obtain ⟨s,hs,hh⟩ := H
    refine ⟨s,hs,?_⟩
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),cpow_def_of_ne_zero (by norm_num : (3:ℂ) ≠ 0)]
    have h₂ : Complex.log (2:ℂ) = (Real.log 2:ℂ) := by
      simp
    have h₃ : Complex.log (3:ℂ) = (Real.log 3:ℂ) := by
      simp
    rw [h₂,h₃]
    simpa [pfun,phase,mul_neg,neg_mul] using hh
  by_contra! h
  let r : ℝ := 1/100000
  have hr : 0<r := by norm_num [r]
  have hc : ∀ z ∈ closure (Metric.ball z0 r), pfun z ≠ 0 := by
    rw [closure_ball z0 hr.ne']; intro z hz
    exact h z (by simpa [Metric.mem_closedBall,dist_eq_norm,r] using hz)
  have hd : Differentiable ℂ pfun := by unfold pfun phase; fun_prop
  have hi : DifferentiableOn ℂ (fun z ↦ (pfun z)⁻¹) (closure (Metric.ball z0 r)) :=
    hd.differentiableOn.inv hc
  have hmax : ‖(pfun z0)⁻¹‖ ≤ 500000 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hi.diffContOnCl
    · intro z hz
      rw [frontier_ball z0 hr.ne',Metric.mem_sphere,dist_eq_norm] at hz
      have H := boundary_large hz
      rw [norm_inv,inv_le_comm₀ (by linarith : 0<‖pfun z‖) (by norm_num)]
      linarith
    · exact subset_closure (Metric.mem_ball_self hr)
  have hp := h z0 (by simp)
  rw [norm_inv,inv_le_comm₀ (norm_pos_iff.mpr hp) (by norm_num)] at hmax
  linarith [residual]

end Complementary


namespace Complementary
open Complex

private abbrev S : ℤ := 4294967296
private abbrev DEN : ℤ := 100000000
private abbrev ZR : ℤ := 173323483
private abbrev ZI : ℤ := 1397439287
private abbrev Zpair := ℤ × ℤ

private noncomputable def scaled (v : Zpair) : ℂ := ⟨(v.1:ℝ)/S,(v.2:ℝ)/S⟩

private def numericalStep (i : ℕ) (u : Zpair) : Zpair :=
  (u.1-(ZR*u.1-ZI*u.2)/(DEN*i),u.2-(ZR*u.2+ZI*u.1)/(DEN*i))

private theorem floor_error (a b : ℤ) (hb : 0<b) : |((a/b:ℤ):ℝ) - (a:ℝ)/b| ≤ 1 := by
  have h := Int.mul_ediv_add_emod a b
  have hn := Int.emod_nonneg a (by omega : b ≠ 0)
  have hl := Int.emod_lt_of_pos a hb
  have h₁ : ((b:ℝ)*(a/b:ℤ)+(a%b:ℤ)) = a := by exact_mod_cast h
  have h₂ : (0:ℝ) ≤ (a%b:ℤ) := by exact_mod_cast hn
  have h₃ : ((a%b:ℤ):ℝ)<b := by exact_mod_cast hl
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hlo : (a:ℝ)/b ≤ (a/b:ℤ)+1 := (div_le_iff₀ hb').mpr (by nlinarith)
  have hhi : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := (le_div_iff₀ hb').mpr (by nlinarith)
  rw [abs_le]; constructor <;> linarith

private lemma numerical_step_error (i : ℕ) (hi : 0 < i) (u : Zpair) :
    ‖scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))‖ ≤ 2/(S:ℝ) := by
  let A := ZR*u.1-ZI*u.2
  let B := ZR*u.2+ZI*u.1
  let D := DEN*(i:ℤ)
  have hd : 0<D := by dsimp [D,DEN]; positivity
  have h₁ := floor_error A D hd
  have h₂ := floor_error B D hd
  have ii : (i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have hRe : (scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))).re =
      -(((A/D:ℤ):ℝ)-(A:ℝ)/D)/(S:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    dsimp [scaled,numericalStep,A,B,D]; push_cast; field_simp; ring
  have hIm : (scaled (numericalStep i u)-scaled u*(1-(z0+1)/(i:ℂ))).im =
      -(((B/D:ℤ):ℝ)-(B:ℝ)/D)/(S:ℝ) := by
    simp only [Complex.sub_re,Complex.mul_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    dsimp [scaled,numericalStep,A,B,D]; push_cast; field_simp; ring
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [hRe,hIm,abs_div,abs_div,abs_neg,abs_neg]
  norm_num [S] at *; linarith

private noncomputable def weight (s : ℂ) (x : ℝ) := (x:ℂ)^(-s-1)
private lemma weight_one (s : ℂ) : weight s 1=1 := by simp [weight]

private lemma weight_mul (s : ℂ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weight s (x*y)=weight s x*weight s y := by
  unfold weight
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hx hy]

private lemma weight_norm {s : ℂ} (hs : 0<s.re) {v : ℝ} (hv : 1 ≤ v) : ‖weight s v‖ ≤ 1 := by
  rw [weight,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hv (by simp; linarith)

private lemma small_weight (s : ℂ) (hs : ‖s+1‖ ≤ 16) (x : ℝ) (hx : 0≤x) (hx' : x ≤ 1/4096) :
    ‖weight s (1+x)-1‖ ≤ 32*x ∧ ‖weight s (1+x)-(1-(s+1)*(x:ℂ))‖ ≤ 272*x^2 := by
  let L := Real.log (1+x)
  have hp : 0<1+x := by linarith
  have hlog : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog' : L ≤ x := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hp]
  have hlog'' : x-L ≤ x^2 := by
    have h := Real.le_log_one_add_of_nonneg hx
    rw [div_le_iff₀ (by linarith : 0<x+2)] at h
    dsimp [L] at *
    nlinarith [mul_le_mul_of_nonneg_right hlog' hx,sq_nonneg x]
  let w : ℂ := -(s+1)*(L:ℂ)
  have hw : ‖w‖ ≤ 16*x := by
    dsimp [w]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog]
    exact mul_le_mul hs hlog' hlog (by norm_num)
  have he : weight s (1+x) = Complex.exp w := by
    rw [weight,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [← Complex.ofReal_log hp.le]
    congr 1; dsimp [w,L]; ring
  rw [he]
  refine ⟨(Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith),?_⟩
  have H := Complex.norm_exp_sub_one_sub_id_le (x := w) (by linarith)
  have iden : Complex.exp w - (1 - (s+1)*(x:ℂ)) =
      (Complex.exp w-1-w)+(s+1)*((x-L:ℝ):ℂ) := by dsimp [w]; push_cast; ring
  rw [iden]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ x-L)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2,mul_le_mul hs hlog'' (by linarith : 0≤x-L) (by norm_num : (0:ℝ)≤16)]

private lemma multiplier_norm (i : ℕ) (hi : 4096 ≤ i) : ‖1-(z0+1)/(i:ℂ)‖ ≤ 1 := by
  have I : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hn : ‖1-(z0+1)/(i:ℂ)‖^2 = (1-1.73323483/(i:ℝ))^2 + (-13.97439287/(i:ℝ))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,z0_spec.1,z0_spec.2]
    ring
  have h : (1-1.73323483/(i:ℝ))^2+(-13.97439287/(i:ℝ))^2≤1 := by
    have hz : (0:ℝ) < i := by linarith
    field_simp
    nlinarith
  nlinarith [norm_nonneg (1-(z0+1)/(i:ℂ))]

private abbrev approx (L : ℕ) : ℕ → Zpair
  | 0 => (S,0)
  | k+1 => numericalStep (L+k) (approx L k)

private lemma weights_error {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) (L k : ℕ) (hL : 4096≤L) (hk : k≤8192) :
    ‖scaled (approx L k) - weight s (((L+k:ℕ):ℝ)/L)‖ ≤ k*(1/60000:ℝ) := by
  have sre : 0<s.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at this; linarith
  have sN : ‖s+1‖ ≤ 16 := by
    have hh := norm_add_le (s-z0) (z0+1)
    rw [show s-z0+(z0+1)=s+1 by ring] at hh
    have H := Complex.norm_le_abs_re_add_abs_im (z0+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,z0_spec.1,z0_spec.2] at H
    norm_num at H; linarith
  induction k with
  | zero =>
    simp [scaled,show (L:ℝ) ≠ 0 by exact_mod_cast (by omega : L ≠ 0),weight_one]
    exact sub_self (1:ℂ)
  | succ k ih =>
    let i := L+k
    let u := scaled (approx L k)
    let v := weight s ((i:ℝ)/L)
    let t := 1/(i:ℝ)
    have hi : 4096 ≤ i := by dsimp [i]; omega
    have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
    have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
    have tpos : 0 ≤ t := by dsimp [t]; positivity
    have tmax : t ≤ 1/4096 := by dsimp [t]; gcongr
    have v1 : ‖v‖ ≤ 1 := weight_norm sre ((one_le_div (by linarith)).mpr (by dsimp [i]; push_cast; linarith))
    have wt := (small_weight s sN t tpos tmax).2
    have ho := numerical_step_error i (by omega) (approx L k)
    let m := 1-(z0+1)/(i:ℂ)
    have hm : ‖m‖ ≤ 1 := multiplier_norm i hi
    have hround : ‖m - (1-(s+1)*(t:ℂ))‖ ≤ 1/100000*t := by
      have iden : m - (1-(s+1)*(t:ℂ))=(s-z0)*(t:ℂ) := by dsimp [m,t]; push_cast; ring
      rw [iden,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg tpos]
      exact mul_le_mul_of_nonneg_right hs tpos
    have he : ‖m-weight s (1+t)‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_sub_rev] at wt
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hround wt)
    have Hv : weight s (((L+(k+1):ℕ):ℝ)/L)=v*weight s (1+t) := by
      rw [← weight_mul s (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t)]
      congr 1; dsimp [t,i]; push_cast; field_simp; ring
    rw [Hv]
    change ‖scaled (numericalStep i (approx L k))-v*weight s (1+t)‖ ≤ _
    have hi0 : ‖u-v‖ ≤ k*(1/60000:ℝ) := ih (by omega)
    have hw : ‖(u-v)*m‖ ≤ k*(1/60000:ℝ) := by
      rw [norm_mul]; simpa only [mul_one] using mul_le_mul hi0 hm (norm_nonneg _) (by positivity)
    have hz : ‖v*(m-weight s (1+t))‖ ≤ 1/100000*t+272*t^2 := by
      rw [norm_mul]; simpa only [one_mul] using mul_le_mul v1 he (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have eqn : scaled (numericalStep i (approx L k))-v*weight s (1+t) =
      (scaled (numericalStep i (approx L k))-u*m)+(u-v)*m+v*(m-weight s (1+t)) := by ring
    rw [eqn]
    have H := norm_add_le (scaled (numericalStep i (approx L k))-u*m) ((u-v)*m)
    have H' := norm_add_le ((scaled (numericalStep i (approx L k))-u*m)+(u-v)*m) (v*(m-weight s (1+t)))
    change ‖scaled (numericalStep i (approx L k))-u*m‖ ≤ _ at ho
    push_cast
    nlinarith [pow_le_pow_left₀ tpos tmax 2]

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Complex Set MeasureTheory Finset
open scoped Interval

private noncomputable def err (i : ℕ) : ℤ := 11*(B i:ℤ)-6*i-3

private lemma weight_cell {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) {L k : ℕ} (hL : 4096 ≤ L) (hk : k ≤ 8192)
    (v : ℝ) (hv : (L+k:ℝ)/L ≤ v) (hv' : v ≤ (L+k+1:ℝ)/L) :
    ‖weight s v-scaled (approx L k)‖ ≤ 3/20 := by
  let i : ℕ := L+k
  have hi : 4096 ≤ i := by dsimp [i]; omega
  have hir : (4096:ℝ) ≤ i := by exact_mod_cast hi
  have hLr : (4096:ℝ) ≤ L := by exact_mod_cast hL
  have ip : (0:ℝ) < i := by linarith
  have Lp : (0:ℝ)<L := by linarith
  have vmin : (i:ℝ)/L ≤ v := by simpa [i] using hv
  have vmax : v ≤ ((i:ℝ)+1)/L := by simpa [i] using hv'
  let t := v*(L:ℝ)/i-1
  have t0 : 0 ≤ t := by
    dsimp [t]; rw [sub_nonneg,le_div_iff₀ ip]; linarith [(div_le_iff₀ Lp).1 vmin]
  have tmax : t ≤ 1/4096 := by
    have hh : t ≤ 1/(i:ℝ) := by
      dsimp [t]; rw [sub_le_iff_le_add]; apply (div_le_iff₀ ip).2
      field_simp; linarith [(le_div_iff₀ Lp).1 vmax]
    exact hh.trans (by gcongr)
  have fac : v=((i:ℝ)/L)*(1+t) := by dsimp [t]; field_simp; ring
  have sr : 0<s.re := by
    have h := (abs_le.1 ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at h; linarith
  have sn : ‖s+1‖ ≤ 16 := by
    have h := norm_add_le (s-z0) (z0+1)
    rw [show s-z0+(z0+1)=s+1 by ring] at h
    have H := Complex.norm_le_abs_re_add_abs_im (z0+1)
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,z0_spec.1,z0_spec.2] at H
    norm_num at H; linarith
  have hw : ‖weight s v-weight s ((i:ℝ)/L)‖ ≤ 32*t := by
    rw [fac,weight_mul _ (by positivity : 0 ≤ (i:ℝ)/L) (by linarith : 0≤1+t),← mul_sub_one,norm_mul]
    have h1 := weight_norm sr (v := (i:ℝ)/L) ((one_le_div Lp).mpr (by dsimp [i]; push_cast; linarith))
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using (small_weight s sn t t0 tmax).1)
  have hr := weights_error hs L k hL hk
  have hR : ‖weight s ((i:ℝ)/L) - scaled (approx L k)‖ ≤ k*(1/60000:ℝ) := by simpa [i,norm_sub_rev] using hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (weight s ((i:ℝ)/L)) _).trans (by
    have K : (k:ℝ) ≤ 8192 := by exact_mod_cast hk
    linarith)

private lemma Q_linear {i : ℕ} {L v : ℝ} (hl : (i:ℝ) ≤ L*v) (hr : L*v < (i:ℝ)+1) :
    Q (L*v) = B i - 6*L*v/11 := by
  have H : ⌊L*v⌋₊=i := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 ≤ L*v)).mpr ⟨hl,hr⟩
  rw [Q,H]; ring

private noncomputable def grid (L k : ℕ) : ℝ := ((L:ℝ)+k)/L

private lemma grid_step {L : ℕ} (hL : 0 < L) (k : ℕ) : grid L k < grid L (k+1) := by
  dsimp [grid]; push_cast; apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hL : (0:ℝ)<L)).2; linarith

private lemma weight_cont (s : ℂ) {a b : ℝ} (ha : 0<a) (_hab : a≤b) :
    ContinuousOn (weight s) (Icc a b) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuousAt_ofReal_cpow_const
  exact Or.inr (by linarith [hx.1])

private lemma cell {s : ℂ} (hs : ‖s-z0‖ ≤ 1/100000) {L : ℕ} (hL : 4096 ≤ L) (k : ℕ) (hk : k ≤ 8192) :
    let i := L+k
    let p := scaled (approx L k)
    let lo := grid L k
    let hi := grid L (k+1)
    ‖(∫ v in lo..hi, (Q (L*v):ℂ)*weight s v) - (err i:ℂ)*p / (11*L)‖ ≤
      (3/20)*((|err i|:ℝ)+3)/(11*L) := by
  let i := L+k
  let p := scaled (approx L k)
  let lo := grid L k
  let hi := grid L (k+1)
  let g (v : ℝ) := (B i:ℝ)-6*L*v/11
  change ‖(∫ v in lo..hi, (Q (L*v):ℂ)*weight s v) - (err i:ℂ)*p / (11*L)‖ ≤ _
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hlh : lo<hi := grid_step (by omega) _
  have lr : lo=(i:ℝ)/L := by dsimp [lo,grid,i]; push_cast; ring
  have hr : hi=((i:ℝ)+1)/L := by dsimp [hi,grid,i]; push_cast; ring
  have hd : hi-lo=1/(L:ℝ) := by rw [lr,hr]; ring
  have G : ∀ v ∈ Ioo lo hi, Q (L*v)=g v := by
    intro v hv; apply Q_linear
    · rw [lr] at hv; linarith [(div_lt_iff₀ Lp).mp hv.1]
    · rw [hr] at hv; linarith [(lt_div_iff₀ Lp).mp hv.2]
  rw [intervalIntegral.integral_congr_Ioo_of_le hlh.le (g := fun v ↦ (g v:ℂ)*weight s v)
    (fun v hv ↦ by rw [G v hv])]
  have hW : ContinuousOn (weight s) (Icc lo hi) := weight_cont s (by rw [lr]; exact div_pos (by dsimp [i]; positivity) Lp) hlh.le
  have gcont : Continuous (fun v ↦ (g v:ℂ)) := by dsimp [g]; fun_prop
  have hplus : IntervalIntegrable (fun v ↦ (g v:ℂ)*weight s v) volume lo hi :=
    ((gcont.continuousOn.mul hW).intervalIntegrable_of_Icc hlh.le)
  have hminus : IntervalIntegrable (fun v ↦ (g v:ℂ)*p) volume lo hi :=
    (gcont.mul continuous_const).intervalIntegrable _ _
  have ig : (∫ v in lo..hi, g v) = (err i:ℝ)/(11*L) := by
    have iden : g = fun x ↦ (B i:ℝ)-(6*(L:ℝ)/11)*x := by funext x; dsimp [g]; ring
    rw [iden]
    have hc : IntervalIntegrable (fun v : ℝ ↦ (6*(L:ℝ)/11)*v) volume lo hi :=
      ((by fun_prop) : Continuous (fun v : ℝ ↦ (6*(L:ℝ)/11)*v)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (B i:ℝ)) (g := fun v : ℝ ↦ (6*(L:ℝ)/11)*v) intervalIntegrable_const hc,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,lr,hr]
    simp only [smul_eq_mul,err]; push_cast; field_simp; ring
  have ig' : (∫ v in lo..hi, (g v:ℂ)*p) = (err i:ℂ)*p / (11*L) := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,ig]
    push_cast; ring
  rw [← ig',← intervalIntegral.integral_sub hplus hminus]
  have hem : ∀ v ∈ Ι lo hi, ‖(g v:ℂ)*weight s v-(g v:ℂ)*p‖ ≤ ((|err i|:ℝ)+3)/11*(3/20) := by
    intro v hv
    rw [uIoc_of_le hlh.le] at hv
    have hw := weight_cell hs hL hk v hv.1.le (by simpa [hi,grid,Nat.cast_add,Nat.cast_one,add_assoc] using hv.2)
    have hh : ‖(g v:ℂ)‖ ≤ ((|err i|:ℝ)+3)/11 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      have E : (err i:ℝ) = 11*(B i:ℝ)-6*(i:ℝ)-3 := by unfold err; push_cast; ring
      have I₁ : (i:ℝ) ≤ v*L := (div_le_iff₀ Lp).mp (lr ▸ hv.1.le)
      have I₂ : v*L ≤ (i:ℝ)+1 := (le_div_iff₀ Lp).mp (hr ▸ hv.2)
      dsimp [g]; constructor <;> linarith [le_abs_self (err i:ℝ),neg_abs_le (err i:ℝ)]
    rw [← mul_sub,norm_mul]; exact mul_le_mul hh hw (norm_nonneg _) (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hem
  rw [abs_of_pos (sub_pos.mpr hlh),hd] at h
  convert h using 1; ring

end Complementary


namespace Complementary
open OMA.S_oeis_a299636

private lemma agree (m x y lo : ℕ) (a : m.testBit (scan m x lo)=false)
    (b : m.testBit (scan m y lo)=false) : scan m x lo = scan m y lo := by
  induction x generalizing y lo with
  | zero =>
    change m.testBit lo=false at a
    cases y <;> simp [scan,a]
  | succ x ih =>
    cases y with
    | zero =>
      change m.testBit lo=false at b
      simp [scan,b]
    | succ y =>
      cases h : m.testBit lo with
      | false => simp [scan,h]
      | true =>
        simp only [scan,h,if_true] at a b ⊢
        exact ih y (lo+1) a b

-- Use eight steps when they suffice. A longer search gives the same first free bit.
private def quick (m lo : ℕ) :=
  let x := scan m 8 lo
  if m.testBit x then firstFree m lo else x

private def fastRound (s : Round) : Round :=
  let a := quick (occupied s) (2*s.b)
  let b := quick (put (occupied s) a) (s.b+1)
  ⟨a,b,a+b,put s.as a,put s.bs b,put s.cs (a+b)⟩

private noncomputable def candidate (n : ℕ) : Round :=
  Nat.rec (prefixRound 0) (fun _ s => fastRound s) n

private abbrev lastRow := 6742
private noncomputable def inputB : ℕ := (candidate lastRow).bs

private lemma quick_eq (m lo : ℕ) : quick m lo = firstFree m lo := by
  cases h : m.testBit (scan m 8 lo) with
  | true => simp only [quick,h,if_true]
  | false =>
    simp only [quick,h,Bool.false_eq_true,if_false]
    exact agree m 8 (m.log2+1) lo h (firstFree_spec m lo).2.1

private lemma checked_candidate (n : ℕ) : prefixRound n = candidate n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance (prefixRound n) = fastRound (candidate n)
    rw [ih]
    simp only [advance,fastRound,quick_eq]

private lemma all_bits (j : ℕ) (hj : j ≤ 12288) :
    inputB.testBit j = true ↔ ∃ i, b i=j := by
  have last : b lastRow=12290 := by rw [b,checked_candidate _]; decide +kernel
  have full : (candidate lastRow).bs=inputB := rfl
  rw [← full,← checked_candidate _,seenB]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_,hi⟩
    by_contra! h; have := monoB h; omega

private lemma B_next (i : ℕ) (hi : i+1 ≤ 12288) :
    B (i+1) = B i + (if inputB.testBit (i+1) then 1 else 0) := by
  classical
  rw [B,count_succ]
  by_cases h : inputB.testBit (i+1)=true
  · simp [h,(all_bits _ hi).1 h]
  · simp [h,mt (all_bits _ hi).2 h]

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Finset

private structure Sample where
  p : Zpair
  count : ℕ
  w : ℤ
  mass : ℤ
deriving DecidableEq

private def seed (y : ℕ) : Sample := ⟨(S,0),y,0,0⟩

private noncomputable def advanceSample (i : ℕ) (q : Sample) : Sample :=
  let e : ℤ := 11*q.count-6*i-3
  ⟨numericalStep i q.p,q.count + if inputB.testBit (i+1) then 1 else 0,
    q.w + e*q.p.1,q.mass+|e|+3⟩

private noncomputable def roll (i : ℕ) (q : Sample) : ℕ → Sample
  | 0 => q
  | n+1 => advanceSample (i+n) (roll i q n)

private lemma roll_add (i m n : ℕ) (q : Sample) :
    roll i q (m+n)=roll (i+m) (roll i q m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advanceSample (i+(m+n)) (roll i q (m+n))=advanceSample ((i+m)+n) (roll (i+m) (roll i q m) n)
    rw [ih,add_assoc]

private lemma block_run {L k n : ℕ} {seed₀ u v : Sample} (h : roll L seed₀ k=u) (g : roll (L+k) u n=v) :
    roll L seed₀ (k+n)=v := by rw [roll_add,h,g]
private lemma block_from {L k : ℕ} {seed₀ u : Sample} (h : roll L seed₀ k=u) {N : ℕ} {v : Sample}
    (hk : k ≤ N := by omega) (g : roll (L+k) u (N-k)=v := by decide +kernel) :
    roll L seed₀ N=v := by simpa [Nat.add_sub_of_le hk] using block_run (n := N-k) h g


private lemma rolled_stats (L K N : ℕ) (hK : L+K ≤ 12288) (hN : B L=N) :
    let q := roll L (seed N) K
    q.p = approx L K ∧ q.count=B (L+K) ∧
    q.w = ∑ k ∈ range K, err (L+k)*(approx L k).1 ∧
    q.mass = ∑ k ∈ range K, (|err (L+k)|+3) := by
  induction K with
  | zero => simp [roll,seed,approx,hN]
  | succ k ih =>
    obtain ⟨hp,hc,hw,hm⟩ := ih (by omega)
    simp only [roll,advanceSample,approx,Finset.sum_range_succ]
    rw [hp,hc,hw,hm,show L+(k+1)=L+k+1 by omega,B_next _ (by omega)]
    simp only [err,true_and]; omega

end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Finset

private theorem initial_6144 : Complementary.B 6144=3331 := by
  have ha : b 3330 ≤ 6144 := by rw [b,checked_candidate _]; decide +kernel
  have hb : 6144 < b 3331 := by rw [b,checked_candidate _]; decide +kernel
  have hi := (lt_count monoB 6144 3330).2 ha
  have hj : ¬ 3331 < Complementary.B 6144 := fun h ↦ (not_le_of_gt hb) ((lt_count monoB _ _).1 h)
  change 3330<Complementary.B 6144 at hi
  omega
private theorem run_6144_1024 : roll 6144 (seed 3331) 1024 = ⟨((-1817128414),(-2748945476)),3917,(-377173609418038),139290⟩ := by
  decide +kernel
private theorem run_6144_2048 : roll 6144 (seed 3331) 2048 = ⟨((-1668841648),2018140395),4495,(-882359785523407),342660⟩ := by
  exact block_from run_6144_1024
private theorem run_6144_3072 : roll 6144 (seed 3331) 3072 = ⟨(1745769042,1234156503),5014,(-983399447492738),550418⟩ := by
  exact block_from run_6144_2048
private theorem run_6144_4096 : roll 6144 (seed 3331) 4096 = ⟨(1166884736,(-1348070273)),5578,(-1178116695746717),661039⟩ := by
  exact block_from run_6144_3072
private theorem run_6144_5120 : roll 6144 (seed 3331) 5120 = ⟨((-877350736),(-1232326843)),6150,(-1180089117942742),696648⟩ := by
  exact block_from run_6144_4096
private theorem run_6144_6144 : roll 6144 (seed 3331) 6144 = ⟨((-1256759277),339800198),6742,(-1534557950151267),974233⟩ := by
  exact block_from run_6144_5120
private theorem sums_6144 :
    (∑ k ∈ range 6144, err (6144+k)*(approx 6144 k).1) = -1534557950151267 ∧
    (∑ k ∈ range 6144, (|err (6144+k)|+3)) = 974233 := by
  obtain ⟨_,_,h₁,h₂⟩ := rolled_stats 6144 6144 3331 (by decide) initial_6144
  rw [run_6144_6144] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
private theorem initial_4096 : Complementary.B 4096=2214 := by
  have ha : b 2213 ≤ 4096 := by rw [b,checked_candidate _]; decide +kernel
  have hb : 4096 < b 2214 := by rw [b,checked_candidate _]; decide +kernel
  have hi := (lt_count monoB 4096 2213).2 ha
  have hj : ¬ 2214 < Complementary.B 4096 := fun h ↦ (not_le_of_gt hb) ((lt_count monoB _ _).1 h)
  change 2213<Complementary.B 4096 at hi
  omega
private theorem run_4096_1024 : roll 4096 (seed 2214) 1024 = ⟨((-2930294790),(-63838605)),2800,(-285424592000310),103510⟩ := by
  decide +kernel
private theorem run_4096_2048 : roll 4096 (seed 2214) 2048 = ⟨(1751330869,1235886579),3331,(-389160247880971),181643⟩ := by
  exact block_from run_4096_1024
private theorem run_4096_3072 : roll 4096 (seed 2214) 3072 = ⟨(50056933,(-1643802648)),3917,(-572578016029283),320933⟩ := by
  exact block_from run_4096_2048
private theorem run_4096_4096 : roll 4096 (seed 2214) 4096 = ⟨((-1261217100),342710674),4495,(-803292258298858),524303⟩ := by
  exact block_from run_4096_3072
private theorem run_4096_5120 : roll 4096 (seed 2214) 5120 = ⟨(356729618,1005592755),5014,(-959391745398203),732061⟩ := by
  exact block_from run_4096_4096
private theorem run_4096_6144 : roll 4096 (seed 2214) 6144 = ⟨(863723488,(-213920336)),5578,(-1035341655817349),842682⟩ := by
  exact block_from run_4096_5120
private theorem run_4096_7168 : roll 4096 (seed 2214) 7168 = ⟨((-3146509),(-754957882)),6150,(-1027761047704870),878291⟩ := by
  exact block_from run_4096_6144
private theorem run_4096_8192 : roll 4096 (seed 2214) 8192 = ⟨((-610238596),(-223077632)),6742,(-1154107743656237),1155876⟩ := by
  exact block_from run_4096_7168
private theorem sums_4096 :
    (∑ k ∈ range 8192, err (4096+k)*(approx 4096 k).1) = -1154107743656237 ∧
    (∑ k ∈ range 8192, (|err (4096+k)|+3)) = 1155876 := by
  obtain ⟨_,_,h₁,h₂⟩ := rolled_stats 4096 8192 2214 (by decide) initial_4096
  rw [run_4096_8192] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩
end Complementary


namespace Complementary
open OMA.S_oeis_a299636 Complex Finset Set MeasureTheory

private lemma sum_window (s : ℂ) (hs : ‖s-z0‖ ≤ 1/100000) (L K : ℕ)
    (hL : 4096 ≤ L) (hK : K ≤ 8192) (W M : ℤ)
    (hW : (∑ k ∈ range K, err (L+k)*(approx L k).1) = W)
    (hM : (∑ k ∈ range K, (|err (L+k)|+3)) = M) :
    (∫ v in grid L 0..grid L K, (Q (L*v):ℂ)*weight s v).re ≤
      (W:ℝ)/(11*S*L)+(3/20)*(M:ℝ)/(11*L) := by
  have Lp : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  let f (v : ℝ) := (Q (L*v):ℂ)*weight s v
  have hint (k : ℕ) : IntervalIntegrable f volume (grid L k) (grid L (k+1)) := by
    have hl := grid_step (L := L) (by omega) k
    let g (v : ℝ) := ((B (L+k):ℝ)-6*L*v/11:ℂ)*weight s v
    have hg : ContinuousOn g (Icc (grid L k) (grid L (k+1))) := by
      apply ContinuousOn.mul
      · dsimp; fun_prop
      · apply weight_cont s _ hl.le
        unfold grid; positivity
    apply (hg.intervalIntegrable_of_Icc hl.le).congr_uIoo
    rw [uIoo_of_le hl.le]
    intro v hv
    have h₁ := (div_lt_iff₀ Lp).mp hv.1
    have h₂ := (lt_div_iff₀ Lp).mp hv.2
    have H : Q (L*v) = (B (L+k):ℝ)-6*L*v/11 := by
      apply Q_linear <;> push_cast at * <;> linarith
    dsimp [f,g]; rw [H]; push_cast; ring
  have split := intervalIntegral.sum_integral_adjacent_intervals (a := grid L) (n := K) (fun k _ ↦ hint k)
  change (∫ v in grid L 0..grid L K, f v).re ≤ _
  rw [← split,Complex.re_sum]
  have hc (k : ℕ) (hk : k<K) :
      (∫ v in grid L k..grid L (k+1), f v).re ≤
        ((err (L+k)*(approx L k).1:ℤ):ℝ)/(11*S*L) +
        (3/20)*((|err (L+k)|+3:ℤ):ℝ)/(11*L) := by
    have he := cell hs hL k (by omega)
    dsimp only at he
    have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
    change (∫ v in grid L k..grid L (k+1), f v).re ≤ _
    rw [Complex.sub_re] at H
    have hn : ((err (L+k):ℂ) * scaled (approx L k) / (11*L)).re =
        ((err (L+k)*(approx L k).1:ℤ):ℝ)/(11*S*L) := by
      rw [show (11*(L:ℂ))=((11*L:ℕ):ℂ) by push_cast; ring,Complex.div_natCast_re,
        Complex.mul_re]; simp [scaled,S]; ring
    rw [hn] at H
    push_cast; push_cast at H; linarith
  apply (Finset.sum_le_sum fun k hk ↦ hc k (mem_range.mp hk)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum,
    ← Int.cast_sum,← Int.cast_sum,hW,hM]

private theorem unbounded : ¬ ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → |Q x| ≤ M := by
  intro hQ
  obtain ⟨s,hs,hz⟩ := characteristic_root
  change ‖s-z0‖ ≤ _ at hs
  have sr : 0.73 < s.re := by
    have hr := (abs_le.mp ((Complex.abs_re_le_norm (s-z0)).trans hs)).1
    rw [Complex.sub_re,z0_spec.1] at hr; linarith
  have hu := discrepancy_window_bound Q 12288 s (by norm_num) (by linarith) Q_measurable hQ
    (fun x hx ↦ by obtain ⟨l,u⟩ := Q_scale x hx.le; exact abs_le.mpr ⟨l,by linarith⟩) hz
  let z₂ := ∫ v in (1:ℝ)..2, (Q (6144*v):ℂ)*weight s v
  let z₃ := ∫ v in (1:ℝ)..3, (Q (4096*v):ℂ)*weight s v
  have Hb : ‖z₂+z₃‖ ≤ 3/s.re := by
    have eq₂ (v : ℝ) : 12288*v/2=6144*v := by ring
    have eq₃ (v : ℝ) : 12288*v/3=4096*v := by ring
    simpa only [eq₂,eq₃,z₂,z₃,weight] using hu
  have h₂ := sum_window s hs 6144 6144 (by decide) (by decide) _ _ sums_6144.1 sums_6144.2
  have h₃ := sum_window s hs 4096 8192 (by decide) (by decide) _ _ sums_4096.1 sums_4096.2
  norm_num [grid,S] at h₂ h₃
  have H₂ : z₂.re ≤ -5.28+0.15*14.42 := by dsimp [z₂]; linarith
  have H₃ : z₃.re ≤ -5.96+0.15*25.66 := by dsimp [z₃]; linarith
  have H := (abs_le.mp (Complex.abs_re_le_norm (z₂+z₃))).1
  rw [Complex.add_re] at H
  have h' : 3/s.re < 4.11 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem result : OMA.S_oeis_a299636.Statement := by
  intro i K
  obtain ⟨hlo,hhi⟩ := two_sided unbounded
  obtain ⟨m,hm⟩ := hlo (K+20)
  obtain ⟨n,hn⟩ := hhi (K+20)
  fin_cases i
  · refine ⟨m+1,n+1,?_,?_⟩
    · change 3*(a (m+1):ℤ)-11*(m+1:ℕ) < -K
      have h := (stepA m).2
      omega
    · change K < 3*(a (n+1):ℤ)-11*(n+1:ℕ)
      have h := (stepA n).1
      omega
  · exact ⟨m,n,by change 6*(b m:ℤ)-11*m < -K; omega,by change K<6*(b n:ℤ)-11*n; omega⟩
  · refine ⟨m,n+1,?_,?_⟩
    · change 2*(c m:ℤ)-11*m < -K
      have h : c m ≤ 3*b m := by cases m with
        | zero => decide
        | succ m => exact (boundsC m).2.le
      omega
    · change K < 2*(c (n+1):ℤ)-11*(n+1:ℕ)
      have h := (boundsC n).1
      omega

end Complementary

theorem OMA.solution : type_of% @OMA.S_oeis_a299636.main := Complementary.result