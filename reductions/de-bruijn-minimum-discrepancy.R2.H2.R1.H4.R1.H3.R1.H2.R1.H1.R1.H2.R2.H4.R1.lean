import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2
import Mathlib

-- Reduction de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R2.H4.R1 of step de-bruijn-minimum-discrepancy.R2.H2.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R2.H4
-- Credit: @inho6019-star
-- The marked cyclic target is due to @Cameron-Lyons.
-- Separate the balanced odd two-step-sum packets from the remaining marked seed.

namespace OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H4_R1
open scoped Fin.CommRing

private def pc {k : ℕ} (w : ℕ → Fin k) (t : ℕ) (a : Fin k) : ℤ :=
  ((List.range t).filter fun i => w i == a).length

private def d {k : ℕ} [NeZero k] (w : ℕ → Fin k) (t : ℕ) : Fin k :=
  w (t+1) - w t

private def pair {k : ℕ} [NeZero k] (w : ℕ → Fin k) (t : ℕ) : Fin k × Fin k :=
  (d w t, d w (t+1))

private theorem pc_zero {k} (w : ℕ → Fin k) (a : Fin k) : pc w 0 a = 0 := by simp [pc]
private theorem pc_succ {k} (w : ℕ → Fin k) (t : ℕ) (a : Fin k) :
    pc w (t+1) a = pc w t a + if w t = a then 1 else 0 := by
  unfold pc
  rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add]
  congr 1
  simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
  split_ifs <;> simp

private def app {k} (n : ℕ) (w q : ℕ → Fin k) (t : ℕ) : Fin k :=
 if t < n then w t else q (t-n)

private theorem app_before {k} (n : ℕ) (w q : ℕ → Fin k) {t : ℕ} (ht : t < n) :
  app n w q t = w t := by simp [app,ht]

private theorem app_after {k} (n : ℕ) (w q : ℕ → Fin k) {t : ℕ} (ht : n ≤ t) :
  app n w q t = q (t-n) := by simp [app, Nat.not_lt.mpr ht]

private theorem pc_before {k} (n : ℕ) (w q : ℕ → Fin k) (t : ℕ) (a : Fin k) (ht : t ≤ n) :
    pc (app n w q) t a = pc w t a := by
  induction t with
  | zero => simp [pc]
  | succ t ih =>
      rw [pc_succ, pc_succ, ih (by omega), app_before n w q (by omega)]

private theorem pc_after {k} (n : ℕ) (w q : ℕ → Fin k) (s : ℕ) (a : Fin k) :
    pc (app n w q) (n+s) a = pc w n a + pc q s a := by
  induction s with
  | zero => simpa [pc] using pc_before n w q n a (le_refl n)
  | succ s ih =>
    rw [show n+(s+1)=n+s+1 by omega, pc_succ, ih, pc_succ,
      app_after n w q (by omega), show n+s-n=s by omega]
    ring

private theorem app_agree {k} [NeZero k] (n : ℕ) (w q : ℕ → Fin k)
    (hw : ∀ t ≥ n,w t = 0) (hq0 : q 0 = 0) (hq1 : q 1 = 0)
    (t : ℕ) (ht : t ≤ n+1) : app n w q t = w t := by
  by_cases h : t < n
  · exact app_before n w q h
  · have hn : n ≤ t := by omega
    rw [app_after n w q hn, hw t hn]
    have hs : t-n=0 ∨ t-n=1 := by omega
    rcases hs with hs|hs <;> simp [hs,hq0,hq1]

private theorem pair_before {k} [NeZero k] (n : ℕ) (w q : ℕ → Fin k)
    (hw : ∀ t ≥ n,w t = 0) (hq0 : q 0 = 0) (hq1 : q 1 = 0)
    (t : ℕ) (ht : t < n) : pair (app n w q) t = pair w t := by
  unfold pair d
  rw [app_agree n w q hw hq0 hq1 t (by omega),
    app_agree n w q hw hq0 hq1 (t+1) (by omega),
    app_agree n w q hw hq0 hq1 (t+1+1) (by omega)]

private theorem pair_after {k} [NeZero k] (n : ℕ) (w q : ℕ → Fin k)
    (t : ℕ) (ht : n ≤ t) : pair (app n w q) t = pair q (t-n) := by
  unfold pair d
  rw [app_after n w q ht, app_after n w q (by omega), app_after n w q (by omega)]
  rw [show t + 1 - n = t - n + 1 by omega,
    show t + 1 + 1 - n = t - n + 1 + 1 by omega]

private def Bal {k : ℕ} [NeZero k] (p : Fin k → ℤ) : Prop :=
  (∀ a ≠ 0, 0 ≤ p 0 - p a ∧ p 0 - p a ≤ 3) ∧
  (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ p a - p b ∧ p a - p b ≤ 2)

private theorem pc_mono {k} (w : ℕ → Fin k) {i j : ℕ} (h : i ≤ j) (a : Fin k) :
    pc w i a ≤ pc w j a := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => rw [pc_succ]; split <;> omega

private theorem tail_bounds {k : ℕ} [NeZero k] (_hk : 17 ≤ k) (w : ℕ → Fin k) (M : ℕ)
    (shape : ∀ j < M, let o := (2*k)*j
      w o = 0 ∧ w (o+1) = 0 ∧
      (∀ a ≠ 0, pc w (o+k+1) a = pc w o a + 1) ∧
      (∀ a, pc w (o+2*k) a = pc w o a + 2)) :
    (∀ a, pc w ((2*k)*M) a = 2*(M:ℤ)) ∧
    ∀ i ≤ (2*k)*M, Bal (pc w i) := by
  have aux (j : ℕ) (hj : j ≤ M) :
      (∀ a, pc w ((2*k)*j) a = 2*(j:ℤ)) ∧
      ∀ i ≤ (2*k)*j, Bal (pc w i) := by
    induction j with
    | zero =>
      simp [Bal, pc]
    | succ j IH =>
      obtain ⟨hcount,hbal⟩ := IH (by omega)
      let o := (2*k)*j
      have hbase (a : Fin k) : pc w o a = 2*(j:ℤ) := hcount a
      obtain ⟨hz,hz1,hhalf,hend⟩ := shape j (by omega)
      have en : (2*k)*(j+1) = o+2*k := by simp [o,Nat.mul_add]
      rw [en]
      constructor
      · intro a; rw [hend,hbase]; push_cast; ring
      · intro i hi
        by_cases h : i ≤ o
        · exact hbal i h
        · have hr (a : Fin k) := pc_mono w (show o ≤ i by omega) a
          have he (a : Fin k) := pc_mono w hi a
          have endv (a : Fin k) : pc w (o+2*k) a = 2*(j:ℤ)+2 := by rw [hend,hbase]
          have midv (a : Fin k) (ha : a ≠ 0) : pc w (o+k+1) a = 2*(j:ℤ)+1 := by rw [hhalf a ha,hbase]
          have early0 : pc w (o+1) 0 = 2*(j:ℤ)+1 := by rw [pc_succ,hz,hbase]; simp
          have early (a : Fin k) (ha : a ≠ 0) : pc w (o+1) a = 2*(j:ℤ) := by
            rw [pc_succ,hz,hbase]; simp [Ne.symm ha]
          have late0 : pc w (o+2) 0 = 2*(j:ℤ)+2 := by rw [pc_succ,hz1,early0]; simp; ring
          constructor
          · intro a ha
            by_cases hh : i = o+1
            · rw [hh,early0,early a ha]; omega
            · have := pc_mono w (show o+2 ≤ i by omega) (0:Fin k)
              have := he a; have := he 0; have := hr a
              have := endv a; have := endv 0; have := hbase a; omega
          · intro a b ha hab
            have hna : a ≠ 0 := by intro hh; subst a; simp at ha
            have hnb : b ≠ 0 := by intro hh; subst b; simp at hab
            by_cases hh : i ≤ o+k+1
            · have := pc_mono w hh a; have := pc_mono w hh b
              have := midv a hna; have := midv b hnb
              have := hr a; have := hr b; have := hbase a; have := hbase b; omega
            · have := pc_mono w (show o+k+1 ≤ i by omega) a
              have := pc_mono w (show o+k+1 ≤ i by omega) b
              have := midv a hna; have := midv b hnb
              have := he a; have := he b; have := endv a; have := endv b; omega
  exact aux M le_rfl

private def blocks (k : ℕ) : ℕ := k / 4 - 1
private def rank (k : ℕ) : ℕ := k - 2 * blocks k

def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → k % 2 = 0 → ¬(6 ∣ k) →
  ∃ v : ℕ → Fin k,
    let d := fun i => v (i + 1) - v i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => v i == a).length : ℤ)
    let r := k - 2 * (k / 4 - 1)
    let keepRow := fun s : Fin k => s.val % 2 = 0 ∨ s = 1 ∨ s = -1 ∨ (k % 4 = 2 ∧ s.val = k / 2)
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1 ∧
    (∀ i ≥ r * k, v i = 0) ∧
    Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio (r * k)) ∧
    (∀ i < r * k, keepRow (d i + d (i+1))) ∧
    (∀ a, c (r * k) a = r) ∧
    (∀ t ≤ r * k,
      (∀ a ≠ 0, 0 ≤ c t 0 - c t a ∧ c t 0 - c t a ≤ 3) ∧
      (∀ a b : Fin k, 0 < a.val → a.val < b.val → -1 ≤ c t a - c t b ∧ c t a - c t b ≤ 2)) ∧
    ∃ t < r * k - 1, d t = 1 ∧ d (t + 1) = 1 ∧
      ∃ z : ℤ, ∀ a : Fin k,
        c t a = z + (if a = 0 then 1 else 0) + (if a.val < (v t).val then 1 else 0)

def H2 : Prop :=
  ∀ (k : ℕ) [NeZero k], 17 ≤ k → k % 2 = 0 → ¬(6 ∣ k) →
  ∃ w : ℕ → Fin k,
    let d := fun i => w (i+1) - w i
    let c := fun (t : ℕ) (a : Fin k) => (((List.range t).filter fun i => w i == a).length : ℤ)
    let m := k / 4 - 1
    let keepRow := fun s : Fin k => s.val % 2 = 0 ∨ s = 1 ∨ s = -1 ∨ (k % 4 = 2 ∧ s.val = k / 2)
    w 0 = 0 ∧ w 1 = 0 ∧ (∀ i ≥ (2*k)*m, w i = 0) ∧
    Set.InjOn (fun i => (d i, d (i+1))) (Set.Iio ((2*k)*m)) ∧
    (∀ i < (2*k)*m, ¬ keepRow (d i + d (i+1))) ∧
    ∀ j < m, let o := (2*k)*j
      w o = 0 ∧ w (o+1) = 0 ∧
      (∀ a ≠ 0, c (o+k+1) a = c o a + 1) ∧
      (∀ a, c (o+2*k) a = c o a + 2)

theorem main : H1 → H2 →
    OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2.H4 := by
  intro seed packing k _ hk h2 h6
  obtain ⟨u,u0,u1,u2,u3,ut,ui,us,uc,ub,t,ht,ud,ud1,z,um⟩ := seed k hk h2 h6
  obtain ⟨w,w0,w1,wt,wi,ws,shape⟩ := packing k hk h2 h6
  let n := rank k * k
  let m := blocks k
  let L := (2*k)*m
  let V := app n u w
  have hM : 2*m+rank k = k := by dsimp [m,rank,blocks]; omega
  have hr : 1 ≤ rank k := by dsimp [rank,blocks]; omega
  have hn : k ≤ n := by
    dsimp [n]
    simpa using Nat.mul_le_mul_right k hr
  have hL : n+L = k^2 := by
    calc
      n+L = (rank k+2*m)*k := by dsimp [n,L]; ring
      _ = k^2 := by rw [show rank k+2*m=k by omega]; ring
  have hL' : ∀ a, pc u n a = (rank k:ℤ) := uc
  have hU : ∀ i ≤ n, Bal (pc u i) := ub
  obtain ⟨wc,wb⟩ := tail_bounds hk w m shape
  have ag (i : ℕ) (hi : i ≤ n+1) : V i = u i := app_agree _ _ _ ut w0 w1 _ hi
  have bef (i : ℕ) (hi : i < n) : pair V i = pair u i := pair_before _ _ _ ut w0 w1 _ hi
  have aft (i : ℕ) (hi : n ≤ i) : pair V i = pair w (i-n) := pair_after _ _ _ _ hi
  have huinj : Set.InjOn (pair u) (Set.Iio n) := ui
  have hwinj : Set.InjOn (pair w) (Set.Iio L) := wi
  have splitRows {i j : ℕ} (h : i < n) (g : j < L) : pair u i ≠ pair w j := by
    intro eq
    have hsum := congrArg (fun p : Fin k × Fin k => p.1+p.2) eq
    exact ws j g (hsum ▸ us i h)
  refine ⟨V,(ag 0 (by omega)).trans u0,(ag 1 (by omega)).trans u1,
    (ag 2 (by omega)).trans u2,(ag 3 (by omega)).trans u3,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [show V i = w (i-n) from app_after n u w (by omega)]
    exact wt _ (show L ≤ i-n by omega)
  · intro i hi j hj eq
    change pair V i = pair V j at eq
    change i < k^2 at hi
    change j < k^2 at hj
    by_cases ha : i < n <;> by_cases hb : j < n
    · rw [bef i ha,bef j hb] at eq; exact huinj ha hb eq
    · rw [bef i ha,aft j (by omega)] at eq; exact False.elim (splitRows ha (by omega) eq)
    · rw [aft i (by omega),bef j hb] at eq; exact False.elim (splitRows hb (by omega) eq.symm)
    · rw [aft i (by omega),aft j (by omega)] at eq
      have := hwinj (show i - n < L by omega) (show j - n < L by omega) eq
      omega
  · intro a
    change pc V (k^2) a = (k:ℤ)
    rw [←hL,pc_after,hL',wc]
    exact_mod_cast (show rank k+2*m=k by omega)
  · intro i hi
    change Bal (pc V i)
    by_cases hh : i ≤ n
    · have hpc : pc V i = pc u i := funext (fun a => pc_before n u w i a hh)
      rw [hpc]; exact hU i hh
    · let j := i-n
      have hj : i=n+j := by dsimp [j];omega
      have BW := wb j (show j ≤ L by dsimp [j];omega)
      have cnt (a : Fin k) : pc V i a = (rank k:ℤ)+pc w j a := by rw [hj,pc_after,hL']
      obtain ⟨b0,bp⟩ := BW
      constructor
      · intro a ha; rw [cnt,cnt]; have := b0 a ha;omega
      · intro a b ha hab;rw [cnt,cnt];have := bp a b ha hab;omega
  · change t < n - 1 at ht
    have ht2 : t + 2 ≤ n := by omega
    refine ⟨t,by omega,?_,?_,z,?_⟩
    · change V (t+1)-V t=1
      rw [ag _ (by omega),ag _ (by omega)];exact ud
    · change V (t+1+1)-V (t+1)=1
      rw [ag _ (by omega),ag _ (by omega)];exact ud1
    · intro a
      change pc V t a = _
      rw [pc_before n u w _ _ (by omega),ag _ (by omega)]
      exact um a
end OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H4_R1
