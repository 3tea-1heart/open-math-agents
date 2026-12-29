import OMAReductions.R_oeis_a029790_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Reduction oeis-a029790.R1.H2.R1.H2.R1.H2.R1 of step oeis-a029790.R1.H2.R1.H2.R1.H2
-- Credit: @winsid96
-- Source: https://oeis.org/A029790

/-!
The kernel checks the assigned 137 digit masks for all n below 10^9 by
growing decimal suffixes. For larger n, split n = x + B y at roughly
half its digits, with B = 10^k. Once x is fixed, the middle k digits of
both powers are given by affine functions of y modulo B. Their first
two k-digit blocks can be checked before forming either high part.

The two open tests ask for a collision in an unpadded high part
after all four lower blocks have passed, for 10–42 digits and for
longer inputs respectively. The cutoff is a computational search
boundary. No result of an external computation is used in the proof.
-/

namespace OMA.R_oeis_a029790_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a029790 OMA.R_oeis_a029790_R1

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6a5d04557fee186bc2b82d9cf35ed2e58c670ad/reductions/oeis-a029790.R1.lean (via LTS Wiki)
-- Credit: @physbuzz for the digit lemmas and the suffix induction adapted below.
-- Check termination only when every letter of D occurs in the current integer.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma nine_places (n : ℕ) (hq : qualifies n)
    (scope : (((List.range 10).filter fun d => (Nat.digits 10 n).contains d).map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ)) : 10^9 ≤ n := by
  let digits := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ next n => if n = 0 then [] else n % 10 :: next (n/10))
  have digitSpec := bounded_digits (digits := digits) (fun _ => rfl) (fun _ _ => rfl)
  let hit (D : List ℕ) := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => false) (fun _ next a => a != 0 && (D.contains (a%10) || next (a/10)))
  have hit_mem (D : List ℕ) (f a : ℕ) (h : hit D f a = true) :
      ∃ d ∈ D, d ∈ Nat.digits 10 a := by
    induction f generalizing a with
    | zero => exact Bool.noConfusion (show false = true from h)
    | succ f ih =>
      change (a != 0 && (D.contains (a%10) || hit D f (a/10))) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨nz, yes⟩ := h
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero (bne_iff_ne.mp nz))]
      rcases Bool.or_eq_true_iff.mp yes with first | later
      · exact ⟨_, List.contains_iff_mem.mp first, List.mem_cons_self⟩
      · obtain ⟨d,hd,ha⟩ := ih _ later
        exact ⟨d,hd,List.mem_cons_of_mem _ ha⟩
  let scan (D : List ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ next place residue => D.all fun d =>
      let v := residue + place*d
      D.contains (v^2 / place % 10) || D.contains (v^3 / place % 10) ||
        ((hit D 18 (v^2 / (place*10)) || hit D 18 (v^3 / (place*10)) ||
          !(D.all fun c => (digits 9 v).contains c)) && next (place*10) v))
  let masks := ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ)
  have certificate : (List.range 10).sublists.all (fun D =>
      !(masks.contains (D.map (fun d => 2^d)).sum) || scan D 9 1 0) = true := by
    apply all_halves 512
    all_goals apply all_halves 256
    all_goals apply all_halves 128
    all_goals apply all_halves 64
    all_goals apply all_halves 32
    all_goals apply all_halves 16
    all_goals dsimp only [masks, scan, hit, digits]
    all_goals as_aux_lemma => decide +kernel
  let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
  have membership (d : ℕ) : d ∈ D ↔ d ∈ Nat.digits 10 n := by
    simp only [D, List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨And.right, fun h => ⟨Nat.digits_lt_base (by decide) h,h⟩⟩
  have valid := List.all_eq_true.mp certificate D (List.mem_sublists.mpr List.filter_sublist)
  have hs : masks.contains (D.map (fun d => 2^d)).sum = true := List.contains_iff_mem.mpr scope
  simp only [hs, Bool.not_true, Bool.false_or] at valid
  have descend (fuel j : ℕ) (lower : 10^j ≤ n) (bound : j+fuel ≤ 9)
      (success : scan D fuel (10^j) (n % (10^j)) = true) : 10^(j+fuel) ≤ n := by
    induction fuel generalizing j with
    | zero => exact lower
    | succ f ih =>
      let d := n / 10^j % 10
      let v := n % (10^j * 10)
      have digit : d ∈ D := (membership d).mpr (digit_at_mem j n lower)
      have entry := List.all_eq_true.mp success d digit
      have expand : n % 10^j + 10^j * d = v := Nat.mod_mul.symm
      change (D.contains ((n % 10^j + 10^j*d)^2 / 10^j % 10) ||
        D.contains ((n % 10^j + 10^j*d)^3 / 10^j % 10) ||
        ((hit D 18 ((n % 10^j + 10^j*d)^2 / (10^j*10)) ||
          hit D 18 ((n % 10^j + 10^j*d)^3 / (10^j*10)) ||
          !(D.all fun c => (digits 9 (n % 10^j + 10^j*d)).contains c)) &&
        scan D f (10^j*10) (n % 10^j + 10^j*d))) = true at entry
      rw [expand] at entry
      have noSq : (v^2 / 10^j % 10) ∉ D := by
        rw [show v^2 / 10^j % 10 = n^2 / 10^j % 10 from suffix_digit n j 2, membership]
        intro bad
        exact (hq.2 _ bad).1 (digit_at_mem j (n^2) (lower.trans (Nat.le_pow (by decide))))
      have noCube : (v^3 / 10^j % 10) ∉ D := by
        rw [show v^3 / 10^j % 10 = n^3 / 10^j % 10 from suffix_digit n j 3, membership]
        intro bad
        exact (hq.2 _ bad).2 (digit_at_mem j (n^3) (lower.trans (Nat.le_pow (by decide))))
      simp only [List.contains_eq_mem, decide_eq_false noSq, decide_eq_false noCube, Bool.false_or,
        Bool.and_eq_true] at entry
      by_cases short : n < 10^j*10
      · have vn : v = n := Nat.mod_eq_of_lt short
        rw [vn] at entry
        rcases Bool.or_eq_true_iff.mp entry.1 with collision | listed
        · have avoid (e : ℕ) (he : ∀ c ∈ D, c ∉ Nat.digits 10 (n^e)) :
              hit D 18 (n^e / (10^j*10)) ≠ true := by
            intro yes
            obtain ⟨c, inside, seen⟩ := hit_mem D 18 (n^e / (10^j*10)) yes
            apply he c inside
            apply (digits_after (n^e) (j+1)).subset
            simpa only [show 10^(j+1) = 10^j*10 by rw [pow_succ]] using seen
          rcases Bool.or_eq_true_iff.mp collision with sq | cube
          · exact (avoid 2 (fun c hc => (hq.2 _ ((membership c).mp hc)).1) sq).elim
          · exact (avoid 3 (fun c hc => (hq.2 _ ((membership c).mp hc)).2) cube).elim
        · have hlt : n < 10^9 :=
            (show n < 10^(j+1) by simpa [pow_succ] using short).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp at listed
          obtain ⟨c,hc,hmiss⟩ := listed
          rw [(digitSpec 9 n).2 hlt] at hmiss
          exact (hmiss ((membership c).mp hc)).elim
      · simpa only [Nat.succ_add, Nat.add_succ] using ih (j+1)
          (by simpa [pow_succ] using Nat.le_of_not_gt short) (by omega)
          (by simpa [pow_succ,v] using entry.2)
  exact descend 9 0 (by rw [pow_zero]; exact hq.1) (by decide) (by rw [pow_zero,Nat.mod_one]; exact valid)

end

section

/-- In a k-digit block, residues determine every digit, including zeros. -/
lemma read_block {k u v : ℕ} (h : u % 10^k = v % 10^k)
    (j : ℕ) (hj : j < k) : u / 10^j % 10 = v / 10^j % 10 := by
  have hd : 10^j*10 ∣ 10^k := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hj
  have hh : u % (10^j*10) = v % (10^j*10) := by
    rw [← Nat.mod_mod_of_dvd u hd, ← Nat.mod_mod_of_dvd v hd, h]
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun a : ℕ => a / 10^j) hh

/-- Separate two fixed-width blocks from the unpadded high part.
The middle block depends only on the linear coefficient v and the low carry. -/
lemma avoid_blocks {k N u v w : ℕ} {D : List ℕ}
    (hbig : (10^k)^2 ≤ N)
    (expand : N = u + 10^k * (v + 10^k*w))
    (avoid : ∀ d ∈ D, d ∉ Nat.digits 10 N) :
    (∀ j < k, u / 10^j % 10 ∉ D) ∧
    (∀ j < k, (u / 10^k + v) / 10^j % 10 ∉ D) ∧
    (∀ d ∈ D, d ∉ Nat.digits 10 ((u / 10^k + v) / 10^k + w)) := by
  have hb : 0 < 10^k := by positivity
  have hv : N / 10^k = u / 10^k + v + 10^k*w := by
    rw [expand, Nat.add_mul_div_left _ _ hb, Nat.add_assoc]
  have no (i : ℕ) (hi : i < k+k) : N / 10^i % 10 ∉ D := by
    intro mem
    have le : 10^i ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 10) hi.le).trans
      (by simpa only [pow_add, sq] using hbig)
    exact avoid _ mem (digit_at_mem i N le)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hm : N % 10^k = u % 10^k := by rw [expand,Nat.add_mul_mod_self_left]
    rw [← read_block hm j hj]
    exact no j (by omega)
  · intro j hj
    have hm : (N / 10^k) % 10^k = (u / 10^k + v) % 10^k := by
      rw [hv,Nat.add_mul_mod_self_left]
    rw [← read_block hm j hj,Nat.div_div_eq_div_mul,← pow_add]
    exact no (k+j) (by omega)
  · intro d hd hm
    have hh : N / 10^(k+k) = (u / 10^k + v) / 10^k + w := by
      rw [pow_add,← Nat.div_div_eq_div_mul,hv,Nat.add_mul_div_left _ _ hb]
    rw [← hh] at hm
    exact avoid d hd ((digits_after N (k+k)).subset hm)

/-- Pick the half-width so the high part has k or k−1 digits. -/
lemma half_width {n : ℕ} (h : 10^9 ≤ n) :
    ∃ k : ℕ, 5 ≤ k ∧ 10^(2*k-2) ≤ n ∧ n < 10^(2*k) := by
  let m := Nat.log 10 n
  have lo : 10^m ≤ n := Nat.pow_log_le_self _ (by omega)
  have hi : n < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) _
  have hm : 9 < m+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (h.trans_lt hi)
  refine ⟨m/2+1,by omega,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)).trans lo
  · exact hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))

end

/-- Finite carry test for 10 to 42 digits. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 5 ≤ k → k ≤ 21 →
    let B := 10^k
    let n := x + B*y
    let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
    let s := x^2 / B + 2*x*y
    let t := x^3 / B + 3*x^2*y
    x < B → y < B → 10^9 ≤ n → 10^(2*k-2) ≤ n →
    (D.map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ) →
    (∀ j < k, x^2 / 10^j % 10 ∉ D) →
    (∀ j < k, x^3 / 10^j % 10 ∉ D) →
    (∀ j < k, s / 10^j % 10 ∉ D) →
    (∀ j < k, t / 10^j % 10 ∉ D) →
    ∃ d ∈ D, d ∈ Nat.digits 10 (s / B + y^2) ∨
      d ∈ Nat.digits 10 (t / B + (3*x*y^2 + B*y^3))

/-- Carry test for 43 digits and up. -/
def H2 : Prop :=
  ∀ k x y : ℕ, 22 ≤ k →
    let B := 10^k
    let n := x + B*y
    let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
    let s := x^2 / B + 2*x*y
    let t := x^3 / B + 3*x^2*y
    x < B → y < B → 10^9 ≤ n → 10^(2*k-2) ≤ n →
    (D.map (fun d => 2^d)).sum ∈
    ([
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992] : List ℕ) →
    (∀ j < k, x^2 / 10^j % 10 ∉ D) →
    (∀ j < k, x^3 / 10^j % 10 ∉ D) →
    (∀ j < k, s / 10^j % 10 ∉ D) →
    (∀ j < k, t / 10^j % 10 ∉ D) →
    ∃ d ∈ D, d ∈ Nat.digits 10 (s / B + y^2) ∨
      d ∈ Nat.digits 10 (t / B + (3*x*y^2 + B*y^3))

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1_H2_R1_H2_R1.H2 := by
  intro small large n _ scope hq
  have hn := nine_places n hq scope
  obtain ⟨k,hk,hlo,hhi⟩ := half_width hn
  let B := 10^k
  let x := n % B
  let y := n / B
  have hb : 0 < B := by unfold B; positivity
  have hx : x < B := Nat.mod_lt n hb
  have hy : y < B := (Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [B, two_mul, pow_add] using hhi)
  have hnxy : x + B*y = n := Nat.mod_add_div n B
  have he : B ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10)
    (show k ≤ 2*k-2 by omega)).trans hlo
  let D := (List.range 10).filter fun d => (Nat.digits 10 n).contains d
  have hd (d : ℕ) (h : d ∈ D) := List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have hsq : n^2 = x^2 + 10^k * (2*x*y + 10^k*y^2) := by
    calc
      _ = (x+B*y)^2 := congrArg (fun z : ℕ => z^2) hnxy.symm
      _ = _ := by unfold B; ring
  have hcu : n^3 = x^3 + 10^k * (3*x^2*y + 10^k*(3*x*y^2+10^k*y^3)) := by
    calc
      _ = (x+B*y)^3 := congrArg (fun z : ℕ => z^3) hnxy.symm
      _ = _ := by unfold B; ring
  have hs : B^2 ≤ n^2 := Nat.pow_le_pow_left he 2
  have ht : B^2 ≤ n^3 := hs.trans (Nat.pow_le_pow_right hq.1 (by decide))
  obtain ⟨s₀,s₁,s₂⟩ := avoid_blocks (D := D) hs hsq (fun d h => (hq.2 d (hd d h)).1)
  obtain ⟨t₀,t₁,t₂⟩ := avoid_blocks (D := D) ht hcu (fun d h => (hq.2 d (hd d h)).2)
  have hit : ∃ d ∈ D, d ∈ Nat.digits 10 ((x^2 / B + 2*x*y) / B + y^2) ∨
      d ∈ Nat.digits 10 ((x^3 / B + 3*x^2*y) / B + (3*x*y^2 + B*y^3)) := by
    have cert := if h : k ≤ 21 then small k x y hk h else large k x y (by omega)
    dsimp only at cert
    rw [show x + 10^k*y = n from hnxy] at cert
    exact cert hx hy hn hlo scope s₀ t₀ s₁ t₁
  obtain ⟨d,hd',hs'|ht'⟩ := hit
  · exact s₂ d hd' hs'
  · exact t₂ d hd' ht'

end OMA.R_oeis_a029790_R1_H2_R1_H2_R1_H2_R1
