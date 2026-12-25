import OMAReductions.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
For an even start, the only possible odd terms have index 4k+1, with
value 2n+(2k+1)². Check short witnesses against seqVal itself. The largest
index needed is 293, independently of the much larger 2(n−1) cutoff.
-/
namespace ShortWalk

open OMA.S_oeis_a092950

-- Every possible small divisor divides the same factorial.
private def trial (b n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem trial_sound {b n : ℕ} (h : trial b n = true) : n.Prime := by
  rw [trial, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private def valid (i j : ℕ) : Bool :=
  decide (j ≤ 293) && trial 1456 (seqVal (1048578 + 2*i) j)

-- Each low 9-bit record is validated before advancing to the next input.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 511) && scan k (i+1) (a >>> 9)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x108343a11128440231028445a29048561a0100814021502824127d04864220d068a40219028040205029142209048741a014a8141a41008240a2524844020d028643259048843a1100a240a49088e4121d0c8042205069640209028c49235048043a05008740a093e80402050283422010481442010e8140235028043a05048440201028141a11008240a110a8a4120d148443241068542211009640a150886412290a804e205068740209028044a05048345209109641a25148342a35129b4221d1884452150eaa40295028855a1504c944219148941a410c8958a19128d422251a874aa29008940a45008740a491a8a41235008840a0106814123d088040205008c40a09049041225088341a11008b40a2518844022d028540259028e4ca01048141a31088241a29008c40a0d00b140a310e8f41211068b48251068743239088540241029148201048142a390e8241a4d108c43a011c8142269268043205108e452090ac9442390e8344211008e40a210c8440201028146229048245215109341a0d08864021d02804220504ae42a09148b41a1d008040a05188741209388440241028345201048145215088041a05008f40a090cb440215028348a11049b46a250a8441a190880462051a80422050c8a42a090e8340229028346a01048140249028241a1d0480452051287402010281442110480422050aa241a012c814a2ad0a82422010c814420d44824025902854520d048d40215028841a11048043a05228a41a0920854422916834221d009040a25

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : scan 500 0 data = true := by decide +kernel

private theorem bounded {n : ℕ} (lo : 1048576 < n) (hi : n ≤ 1049576) (he : Even n) :
    ∃ j ≤ 293, (seqVal n j).Prime := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨j, hj⟩ := extract checked (k-524289) (by omega) (by omega)
  have e : 1048578 + 2*(k-524289) = n := by omega
  rw [valid, Bool.and_eq_true, decide_eq_true_eq, e] at hj
  exact ⟨_, hj.1, trial_sound hj.2⟩

-- A start at which no smaller uniform index bound works. Each earlier
-- value comes with a proper divisor encoded in eleven bits.
namespace Obstructions
private def valid (i d : ℕ) : Bool :=
  let n := seqVal 1049206 i
  decide (1 < d ∧ d < n ∧ n % d = 0)

-- Each low 11-bit record is validated before advancing to the next input.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 2047) && scan k (i+1) (a >>> 11)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x200400801802004008018020040097380200400801802004008018020040083080200400801802004008018020040081e80200400801802004008018020040080980200400801802004008018020040082980200400801802004008018020040080b80200400801802004008018020040080580200400801802004008018020040080e8020040080180200400801802004008058020040080180200400801802004008388020040080180200400801802004008068020040080180200400801802004008068020040080180200400801802004008158020040080180200400801802004008238020040080180200400801802004008fe80200400801802004008018020040080880200400801802004008018020040086f802004008018020040080180200400805802004008018020040080180200400acf80200400801802004008018020040080580200400801802004008018020040081a802004008018020040080180200400a4e80200400801802004008018020040080980200400801802004008018020040080680200400801802

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : scan 293 0 data = true := by decide +kernel

set_option maxRecDepth 6000 in
private theorem first : (seqVal 1049206 293).Prime ∧
    ∀ j < 293, ¬(seqVal 1049206 j).Prime := by
  refine ⟨trial_sound (b := 1456) (by decide +kernel), ?_⟩
  intro j hj hp
  obtain ⟨d, hd⟩ := extract checked j (Nat.zero_le _) hj
  simp only [valid, decide_eq_true_eq] at hd
  have := Nat.prime_def_lt.mp hp |>.2 d hd.2.1 (Nat.dvd_of_mod_eq_zero hd.2.2)
  exact (Nat.ne_of_gt hd.1) this

end Obstructions
end ShortWalk


theorem OMA.solution : OMA.R_oeis_a092950_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi he
  obtain ⟨j, hj, hp⟩ := ShortWalk.bounded lo hi he
  exact ⟨j, by omega, hp⟩
