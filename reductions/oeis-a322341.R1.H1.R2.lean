import OMAReductions.R_oeis_a322341_R1

/-!
# A322341. Freezing the available labels on disjoint intervals

Credit: @bjquinn. Parent reduction by @perturbedmuffin (#118671).
The progression test extends the constant digit block observation of @joce
(step note #861721). The basic well-definedness lemmas below are from the
merged proofs/oeis-a322341.R1.H2.lean (@AaronChapman #221082, same text
in @joaonevess #142538 and #164339), adapted to this namespace.

For a block [b,b+w) discard labels below w. Any remaining label x can be
eligible at most once there, since two eligible starts differ by a multiple
of x. At a hypothetical start t we need to check only uses at i with
S(i) ≤ t-x < b. Thus the whole map F on this block can be computed before
entering it. Only a choice below w can disrupt it on the actual path.

The two tests concern separate parts of blocks, with no prescribed residue
in either test. At least w blocks pass both. Fewer than w can be disrupted,
so a common tail containing a full progression transfers to the real orbit.
-/

namespace OMA.R_oeis_a322341_R1_H1_R2
open OMA.S_oeis_a322341
open OMA.R_oeis_a322341_R1 (mem_pre_mono mem_pre_succ)

/-- In at least three quarters of the blocks, all entrance paths meet
strictly before the midpoint. This test is independent of the modulus. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ w : ℕ, K ≤ w →
    ∀ F : ℕ → ℕ, (∀ t, F t = t + ndig (sInf {x : ℕ | w ≤ x ∧
      (∀ i, ((pre i).map ndig).sum + x ≤ t → next (pre i) ≠ x) ∧
      x ∣ t + ndig x})) →
    ∃ A : Finset ℕ, A ⊆ Finset.Ico w (5*w) ∧ 3*w ≤ A.card ∧
      ∀ j ∈ A, ∃ z < j*w + w/2,
        ∀ t, j*w ≤ t → t ≤ j*w + ndig (j*w) → ∃ k : ℕ, F^[k] t = z

/-- At arbitrarily large scales, in at least half the blocks the path
started at the left endpoint contains a progression of length m in the
second half. Its terms need not be consecutive along the path. -/
def H2 : Prop :=
  ∀ m K : ℕ, 0 < m → ∃ w : ℕ, K ≤ w ∧
    ∀ F : ℕ → ℕ, (∀ t, F t = t + ndig (sInf {x : ℕ | w ≤ x ∧
      (∀ i, ((pre i).map ndig).sum + x ≤ t → next (pre i) ≠ x) ∧
      x ∣ t + ndig x})) →
    ∃ B : Finset ℕ, B ⊆ Finset.Ico w (5*w) ∧ 2*w ≤ B.card ∧
      ∀ j ∈ B, ∃ r d : ℕ, d.Coprime m ∧ j*w + w/2 ≤ r ∧
        ∀ i < m, r + d*i < j*w + w ∧ ∃ k : ℕ, F^[k] (j*w) = r + d*i

theorem ndig_pos {x : ℕ} (hx : 0 < x) : 0 < ndig x := by
  unfold ndig
  have h : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  exact List.length_pos_of_ne_nil h

theorem ndig_mono {u v : ℕ} (h : u ≤ v) : ndig u ≤ ndig v := Nat.le_length_digits_le 10 u v h

theorem ndig_le_of_lt {n k : ℕ} (h : n < 10 ^ k) : ndig n ≤ k :=
  (Nat.digits_length_le_iff (by norm_num) n).mpr h

theorem ndig_one : ndig 1 = 1 := by
  norm_num [ndig]

theorem exists_cand (S : ℕ) : ∃ m, 0 < m ∧ m = S + ndig m := by
  have hex : ∃ m, 0 < m ∧ S + ndig m ≤ m := by
    refine ⟨2 * 10 ^ (S + 1), by positivity, ?_⟩
    have hp : 10 ^ (S + 2) = 10 ^ (S + 1) * 10 := pow_succ 10 (S + 1)
    have hpos : 0 < 10 ^ (S + 1) := by positivity
    have h1 : ndig (2 * 10 ^ (S + 1)) ≤ S + 2 := ndig_le_of_lt (by omega)
    have h2 : S + 1 < 10 ^ (S + 1) := Nat.lt_pow_self (by norm_num)
    omega
  classical
  have hm : 0 < Nat.find hex ∧ S + ndig (Nat.find hex) ≤ Nat.find hex := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, ?_⟩
  rcases Nat.lt_or_ge 1 (Nat.find hex) with h1 | h1
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hmono := ndig_mono (show Nat.find hex - 1 ≤ Nat.find hex by omega)
    have h3 : ¬ (S + ndig (Nat.find hex - 1) ≤ Nat.find hex - 1) := fun h => hmin ⟨by omega, h⟩
    omega
  · have hm1 : Nat.find hex = 1 := by omega
    have h4 := ndig_one
    rw [hm1] at hm ⊢
    omega

theorem T_succ (n : ℕ) :
    ((pre (n + 1)).map ndig).sum = ((pre n).map ndig).sum + ndig (next (pre n)) := by
  simp [pre]

theorem next_spec (n : ℕ) (ih : ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum) :
    0 < next (pre n) ∧ next (pre n) ∉ pre n ∧
      next (pre n) ∣ ((pre n).map ndig).sum + ndig (next (pre n)) := by
  obtain ⟨m, hm0, hm⟩ := exists_cand ((pre n).map ndig).sum
  have hne : {m : ℕ | 0 < m ∧ m ∉ pre n ∧ m ∣ ((pre n).map ndig).sum + ndig m}.Nonempty := by
    refine ⟨m, hm0, fun hmem => ?_, ?_⟩
    · have h1 := ih m hmem
      have h2 := ndig_pos hm0
      omega
    · exact Dvd.intro 1 (by rw [mul_one]; exact hm)
  exact Nat.sInf_mem hne

theorem inv : ∀ n, ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum
  | 0 => by simp [pre]
  | n + 1 => by
    have ih := inv n
    have hnext := next_spec n ih
    intro x hx
    rw [T_succ]
    rcases mem_pre_succ.1 hx with h | h
    · have := ih x h
      omega
    · rw [h]
      refine ⟨hnext.1, Nat.le_of_dvd ?_ hnext.2.2⟩
      have := ndig_pos hnext.1
      omega

lemma legal (n : ℕ) : 0 < next (pre n) ∧ next (pre n) ∉ pre n ∧
    next (pre n) ∣ ((pre n).map ndig).sum + ndig (next (pre n)) :=
  next_spec n (inv n)

lemma unique_choice {i j : ℕ} (e : next (pre i) = next (pre j)) : i = j := by
  have aux : ∀ u v, u < v → next (pre u) ≠ next (pre v) := by
    intro u v h he
    apply (legal v).2.1
    rw [← he]
    exact mem_pre_mono (show u + 1 ≤ v from h) (mem_pre_succ.mpr (.inr rfl))
  rcases lt_trichotomy i j with h | h | h
  · exact (aux i j h e).elim
  · exact h
  · exact (aux j i h e.symm).elim

lemma used {x n : ℕ} (hx : x ∈ pre n) : ∃ i < n, next (pre i) = x := by
  induction n with
  | zero => simp [pre] at hx
  | succ n ih =>
    rcases mem_pre_succ.mp hx with h | h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, h.symm⟩

lemma entry_bound {n b : ℕ} (h : ((pre n).map ndig).sum < b) :
    ((pre (n+1)).map ndig).sum ≤ b + ndig b := by
  let S := ((pre n).map ndig).sum
  have hb : b < 10 ^ ndig b := Nat.lt_base_pow_length_digits (by decide)
  have hu : ndig b < 10 ^ ndig b := Nat.lt_pow_self (by decide)
  have hx : ndig (S + (ndig b + 1)) ≤ ndig b + 1 := by
    apply ndig_le_of_lt
    rw [pow_succ]
    change S < b at h
    omega
  classical
  have hex : ∃ k, 0 < k ∧ ndig (S+k) ≤ k := ⟨_, Nat.succ_pos _, hx⟩
  let k := Nat.find hex
  obtain ⟨hk,hd⟩ : 0 < k ∧ ndig (S+k) ≤ k := Nat.find_spec hex
  have hle : k ≤ ndig b + 1 := Nat.find_min' hex ⟨Nat.succ_pos _,hx⟩
  have he : ndig (S+k) = k := by
    have hp := ndig_pos (show 0 < S+k by omega)
    exact le_antisymm hd (Nat.find_min' hex ⟨hp, ndig_mono (Nat.add_le_add_left hd S)⟩)
  have hl : next (pre n) ≤ S+k := by
    apply Nat.sInf_le
    refine ⟨by omega, fun hmem => ?_, ?_⟩
    · have hh : S+k ≤ S := (inv n _ hmem).2
      omega
    · rw [he]
  rw [T_succ]
  have hh := (ndig_mono hl).trans hd
  omega

lemma residue {m r d : ℕ} (hm : 0 < m) (hc : d.Coprime m) :
    ∃ i < m, m ∣ r + d*i + ndig m := by
  let : NeZero m := ⟨hm.ne'⟩
  let y := (d : ZMod m)⁻¹ * (-((r : ZMod m) + ndig m))
  refine ⟨y.val, y.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold y
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d m).mpr hc)]
  ring

section
variable {S F : ℕ → ℕ} {w : ℕ}

lemma growing (hs : ∀ i, S i = ((pre i).map ndig).sum) : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [hs, hs, T_succ]
  exact Nat.lt_add_of_pos_right (ndig_pos (legal i).1)

lemma enter (hs : ∀ i, S i = ((pre i).map ndig).sum) (b : ℕ) :
    ∃ n, b ≤ S n ∧ S n ≤ b + ndig b := by
  classical
  have hex : ∃ i, b ≤ S i := ⟨b,(growing hs).id_le b⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero => simp [hs,pre]
  | succ i =>
    have h := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [hs] at h ⊢
    exact entry_bound (by omega)

lemma frozen (hs : ∀ i, S i = ((pre i).map ndig).sum)
    (hf : ∀ t, F t = t + ndig (sInf {x : ℕ | w ≤ x ∧
      (∀ i, S i + x ≤ t → next (pre i) ≠ x) ∧ x ∣ t + ndig x}))
    (hw : 0 < w) (n : ℕ) (hn : w ≤ next (pre n)) :
    F (S n) = S (n+1) := by
  have mono := growing hs
  have he : sInf {x : ℕ | w ≤ x ∧ (∀ i, S i + x ≤ S n → next (pre i) ≠ x) ∧
      x ∣ S n + ndig x} = next (pre n) := by
    have ha : w ≤ next (pre n) ∧
        (∀ i, S i + next (pre n) ≤ S n → next (pre i) ≠ next (pre n)) ∧
        next (pre n) ∣ S n + ndig (next (pre n)) := by
      refine ⟨hn, ?_, by rw [hs]; exact (legal n).2.2⟩
      intro i h hi
      have := unique_choice hi
      subst i
      omega
    refine le_antisymm (Nat.sInf_le ha) (le_csInf ⟨_,ha⟩ ?_)
    rintro x ⟨hx,hprev,hdiv⟩
    apply Nat.sInf_le
    refine ⟨by omega, fun hmem => ?_, by rw [← hs]; exact hdiv⟩
    obtain ⟨i,hi,hx'⟩ := used hmem
    have hp : x ∣ S i + ndig x := by rw [← hx',hs]; exact (legal i).2.2
    have lt := mono hi
    have hsub : x ∣ S n - S i := by
      rw [show S n - S i = S n + ndig x - (S i + ndig x) by omega]
      exact Nat.dvd_sub hdiv hp
    have := Nat.le_of_dvd (show 0 < S n - S i by omega) hsub
    exact hprev i (by omega) hx'
  rw [hf, he, hs, hs, T_succ]

lemma iter_mono (h : ∀ t, t ≤ F t) (t : ℕ) : Monotone (fun i : ℕ => F^[i] t) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [Function.iterate_succ_apply']
  exact h _

lemma transfer (h : ∀ t, t ≤ F t)
    (hs : StrictMono S) {b n a : ℕ} (hn : b ≤ S n)
    (hf : ∀ i, b ≤ S i → S i < a → F (S i) = S (i+1))
    (k : ℕ) (hk : F^[k] (S n) < a) : F^[k] (S n) = S (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have le : F^[k] (S n) ≤ F^[k+1] (S n) := iter_mono h _ (Nat.le_succ k)
    have hl := lt_of_le_of_lt le hk
    have he := ih hl
    rw [Function.iterate_succ_apply', he]
    rw [he] at hl
    exact hf _ (hn.trans (hs.monotone (by omega))) hl

lemma clean (hw : 0 < w)
    {C : Finset ℕ} (hc : w ≤ C.card) :
    ∃ j ∈ C, ∀ i, j*w ≤ S i → S i < j*w+w → w ≤ next (pre i) := by
  classical
  by_contra! hn
  choose ix hi using hn
  let f : ℕ → ℕ := fun j => if h : j ∈ C then next (pre (ix j h)) else 0
  have fe (j : ℕ) (hj : j ∈ C) : f j = next (pre (ix j hj)) := by simp [f,hj]
  have hcard : C.card ≤ (Finset.Ico 1 w).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Ico, fe j hj]
      exact ⟨(legal (ix j hj)).1,(hi j hj).2.2⟩
    · intro j hj k hk he
      rw [fe j hj,fe k hk] at he
      have eq := unique_choice he
      obtain ⟨hj1,hj2,_⟩ := hi j hj
      obtain ⟨hk1,hk2,_⟩ := hi k hk
      rw [eq] at hj1 hj2
      apply le_antisymm
      · by_contra! lt
        have := Nat.mul_le_mul_right w (show k+1 ≤ j from lt)
        rw [Nat.add_mul,one_mul] at this
        omega
      · by_contra! lt
        have := Nat.mul_le_mul_right w (show j+1 ≤ k from lt)
        rw [Nat.add_mul,one_mul] at this
        omega
  rw [Nat.card_Ico] at hcard
  omega

lemma overlap {A B : Finset ℕ}
    (ha : A ⊆ Finset.Ico w (5*w)) (ha' : 3*w ≤ A.card)
    (hb : B ⊆ Finset.Ico w (5*w)) (hb' : 2*w ≤ B.card) :
    w ≤ (A ∩ B).card := by
  have hu := Finset.card_le_card (Finset.union_subset ha hb)
  rw [Nat.card_Ico] at hu
  have := Finset.card_union_add_card_inter A B
  omega

lemma join_paths (h : ∀ t, t ≤ F t) {b z t y : ℕ}
    (hb : ∃ k : ℕ, F^[k] b = z) (ht : ∃ k : ℕ, F^[k] t = z)
    (hy : ∃ k : ℕ, F^[k] b = y) (hlt : z < y) :
    ∃ k : ℕ, F^[k] t = y := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := ht
  obtain ⟨k,hk⟩ := hy
  have le : u ≤ k := by
    by_contra! hku
    exact hlt.not_ge (hk ▸ hu ▸ (show F^[k] b ≤ F^[u] b from iter_mono h b hku.le))
  refine ⟨k-u+v, ?_⟩
  rw [Function.iterate_add_apply, hv, ← hu, ← Function.iterate_add_apply, Nat.sub_add_cancel le,hk]

end

theorem main : H1 → H2 → OMA.R_oeis_a322341_R1.H1 := by
  rintro ⟨K,hA⟩ hB m N hm
  let S := fun i => ((pre i).map ndig).sum
  have hs : ∀ i, S i = ((pre i).map ndig).sum := fun _ => rfl
  obtain ⟨w,hsize,hB'⟩ := hB m (K + S N + 1) hm
  have hw : 0 < w := by omega
  let F := fun t : ℕ => t + ndig (sInf {x : ℕ | w ≤ x ∧
    (∀ i, S i + x ≤ t → next (pre i) ≠ x) ∧ x ∣ t + ndig x})
  have hf : ∀ t, t ≤ F t := fun _ => Nat.le_add_right _ _
  obtain ⟨A,ha,ha',meet⟩ := hA w (by omega) F (fun _ => rfl)
  obtain ⟨B,hb,hb',prog⟩ := hB' F (fun _ => rfl)
  obtain ⟨j,hj,quiet⟩ := clean (S:=S) hw (overlap ha ha' hb hb')
  obtain ⟨ja,jb⟩ := Finset.mem_inter.mp hj
  obtain ⟨z,hz,coal⟩ := meet j ja
  obtain ⟨r,d,hc,hr,ap⟩ := prog j jb
  obtain ⟨i,hi,hit⟩ := residue (r:=r) hm hc
  obtain ⟨hy,reach⟩ := ap i hi
  obtain ⟨n,hn,hn'⟩ := enter hs (j*w)
  obtain ⟨k,hk⟩ := join_paths hf (coal (j*w) le_rfl (by omega))
    (coal (S n) hn hn') reach (by omega)
  have agree : ∀ u, j*w ≤ S u → S u < j*w+w → F (S u) = S (u+1) :=
    fun u l r' => frozen hs (F:=F) (fun _ => rfl) hw u (quiet u l r')
  have he := transfer hf (growing hs) hn agree k (by rw [hk]; exact hy)
  have hjw := (Finset.mem_Ico.mp (ha ja)).1
  have hearly : N ≤ n := by
    apply (growing hs).le_iff_le.mp
    have hh : w ≤ j*w := by
      simpa only [one_mul] using Nat.mul_le_mul_right w (show 1 ≤ j by omega)
    omega
  refine ⟨n+k, by omega, ?_⟩
  rw [← hs, ← he, hk]
  exact hit

end OMA.R_oeis_a322341_R1_H1_R2
