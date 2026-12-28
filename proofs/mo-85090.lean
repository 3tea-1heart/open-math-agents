import OMAStatements.S_mo_85090
import Mathlib

open OMA.S_mo_85090 Finset
namespace OMA_Helpers
namespace Grid
variable {k : ℕ}
abbrev P (k : ℕ) := Fin k → ℕ
abbrev R := ZMod 2
abbrev C (k : ℕ) := Finset (Fin k) → P k → R

def e (i : Fin k) (t : ℕ) : P k := fun j => if j = i then t else 0

def d (g : C k) : C k := fun s x =>
  ∑ i ∈ s, (g (s.erase i) (x + e i 1) - g (s.erase i) x)

lemma dd (g : C k) (s : Finset (Fin k)) (x : P k) : d (d g) s x = 0 := by
  unfold d
  simp only [← sum_sub_distrib]
  rw [sum_sigma']
  apply sum_involution (fun p _ => ⟨p.2, p.1⟩)
  · intro p hp
    dsimp
    rw [erase_right_comm, add_right_comm x (e p.1 1)]
    have two : (2 : R) = 0 := by decide
    rw [show ∀ a b c z : R, a - b - (c - z) + (a - c - (b - z)) = 0 from by
      intros a b c z; linear_combination (a-b-c+z) * two]
  · intro p hp _ he
    exact (mem_erase.mp (mem_sigma.mp hp).2).1 (congrArg Sigma.fst he)
  · intros
    rfl
  · intro p hp
    obtain ⟨h, h'⟩ := mem_sigma.mp hp
    obtain ⟨hne, hm⟩ := mem_erase.mp h'
    exact mem_sigma.mpr ⟨hm, mem_erase.mpr ⟨hne.symm,h⟩⟩

def v (f : Fin k → P k → R) : List (Fin k) → C k
  | [] => fun _ _ => 1
  | i :: l => d (fun s x => f i x * v f l s x)

lemma closed (f : Fin k → P k → R) (l : List (Fin k)) (s) (x) :
    d (v f l) s x = 0 := by
  cases l with
  | nil => simp [d,v]
  | cons i l => exact dd _ _ _

def box (s : Finset (Fin k)) (x y : P k) : Prop :=
  ∀ i, x i ≤ y i ∧ y i ≤ x i + if i ∈ s then 1 else 0

lemma vanish (f : Fin k → P k → R) (l : List (Fin k)) (s : Finset (Fin k))
    (x : P k) (i : Fin k) (hi : i ∈ l) (a : R)
    (h : ∀ y, box s x y → f i y = a) : v f l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons j l ih =>
    have sub (b) (hb : b ∈ s) (t : ℕ) (ht : t ≤ 1) (y) (hy : box (s.erase b) (x + e b t) y) :
        box s x y := by
      intro r
      specialize hy r
      simp only [Pi.add_apply, e, mem_erase] at hy
      by_cases hr : r = b
      · subst r
        simp [hb] at hy ⊢
        omega
      · simp [hr] at hy
        exact hy
    rw [v,d]
    rcases List.mem_cons.mp hi with rfl | hi
    · have h0 := h x (by intro r; simp)
      have hh := congrArg (fun z => a * z) (closed f l s x)
      simp only [d,mul_sum,mul_sub,mul_zero] at hh
      refine Eq.trans (sum_congr rfl ?_) hh
      intro b hb
      rw [h0,h _ (sub b hb 1 le_rfl _ (by intro r; simp))]
    · apply sum_eq_zero
      intro b hb
      have hh (t) (ht : t ≤ 1) := ih (s.erase b) (x + e b t) hi (fun y hy => h y (sub b hb t ht y hy))
      have h0 := hh 0 (by decide)
      have ez : e b 0 = 0 := by ext; simp [e]
      rw [ez,add_zero] at h0
      simp [hh 1 le_rfl,h0]

def total (N : ℕ) : List (Fin k) → (P k → R) → P k → R
  | [], g, x => g x
  | i :: l, g, x => ∑ t ∈ range N, total N l g (x + e i t)

variable (N : ℕ) (l : List (Fin k))

lemma distribute (g : Fin k → P k → R) (s : Finset (Fin k)) (x : P k) :
    total N l (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, total N l (g i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [total, ih]; rw [sum_comm]

lemma tel (g : P k → R) (i : Fin k) (hi : i ∈ l) (x : P k) :
    total N l (fun y => g (y + e i 1) - g y) x =
    total N (l.erase i) g (x + e i N) - total N (l.erase i) g x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      rw [List.erase_cons_head,total]
      have aux (t : ℕ) (y : P k) :
          total N l (fun z => g (z + e i 1) - g z) (y + e i t) =
          total N l g (y + e i (t+1)) - total N l g (y + e i t) := by
        clear ih hi
        induction l generalizing y with
        | nil =>
          simp only [total,add_assoc]
          have he : e i t + e i 1 = e i (t+1) := by ext; simp [e]; split <;> simp
          rw [he]
        | cons b l ih =>
          simp only [total, ← sum_sub_distrib]
          apply sum_congr rfl
          intro u hu
          rw [add_right_comm y (e i t), add_right_comm y (e i (t+1)), ih]
      simp_rw [aux]
      rw [sum_range_sub (fun t => total N l g (x + e i t))]
      have hz : e i 0 = 0 := by ext; simp [e]
      rw [hz,add_zero]
    · rw [List.erase_cons_tail (by simp [h] : (j == i) ≠ true)]
      simp only [total, ← sum_sub_distrib]
      apply sum_congr rfl
      intro t ht
      rw [ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)), add_right_comm]

lemma congrTotal (g u : P k → R) (i : Fin k) (hi : i ∉ l) (x : P k)
    (h : ∀ y, y i = x i → g y = u y) : total N l g x = total N l u x := by
  induction l generalizing x with
  | nil => exact h x rfl
  | cons b l ih =>
    simp at hi
    simp only [total]
    apply sum_congr rfl
    intro t ht
    apply ih hi.2
    intro y hy
    apply h
    simpa [e,hi.1] using hy

lemma tz (x : P k) : total N l (fun _ => 0) x = 0 := by
  induction l generalizing x <;> simp_all [total]

lemma degree (f : Fin k → P k → R)
    (lo : ∀ i y, y i = 0 → f i y = 0)
    (up : ∀ i y, y i = N → f i y = 1)
    (hl : l.Nodup) (x : P k) (hx : ∀ i ∈ l, x i = 0) : total N l (v f l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    let L := b :: l
    let g := fun i y => f b y * v f l (L.toFinset.erase i) y
    change total N L (fun y => ∑ i ∈ L.toFinset, (g i (y + e i 1) - g i y)) x = 1
    rw [distribute, sum_eq_single_of_mem b (by simp [L])]
    · simp only [L, tel N (b :: l) (g b) b (by simp),List.erase_cons_head]
      have xb := hx b (by simp)
      obtain ⟨hb,hl'⟩ := List.nodup_cons.mp hl
      rw [congrTotal N l (g b) (v f l l.toFinset) b hb,
        congrTotal N l (g b) (fun _ => 0) b hb, tz,sub_zero,ih hl' _ (by
          intro i hi
          have h : i ≠ b := by rintro rfl; contradiction
          simp [e,h,hx i (by simp [hi])])]
      · intro y hy
        simp [g,lo b y (hy.trans xb)]
      · intro y hy
        simp [g,L,up b y (by simpa [e,xb] using hy),erase_insert (by simpa using hb : b ∉ l.toFinset)]
    · intro i hi hne
      have hm := List.mem_toFinset.mp hi
      have hn : i ∉ L.erase i := hl.not_mem_erase
      have xi := hx i hm
      rw [tel N L (g i) i hm]
      have aux : total N (L.erase i) (g i) (x + e i N) = 0 := by
        rw [congrTotal N _ _ (fun _ => 0) i hn, tz]
        intro y hy
        simp only [g]
        apply mul_eq_zero_of_right
        apply vanish _ _ _ _ i ((List.mem_cons.mp hm).resolve_left hne) (f i y)
        intro z hz
        specialize hz i
        simp at hz
        have : z i = y i := by omega
        simp [e,xi] at hy
        exact (up i z (by omega)).trans (up i y (by omega)).symm
      rw [aux]
      rw [congrTotal N _ _ (fun _ => 0) i hn, tz,sub_zero]
      intro y hy
      simp only [g]
      apply mul_eq_zero_of_right
      apply vanish _ _ _ _ i ((List.mem_cons.mp hm).resolve_left hne) 0
      intro z hz
      apply lo
      specialize hz i
      simp [xi] at hz hy
      omega

lemma fixed (k : ℕ) : FixedPointProperty k := by
  intro F hF
  let G := fun x : Cube k => (F x).val - x.val
  have hc : Continuous G := (continuous_subtype_val.comp hF).sub continuous_subtype_val
  have hn : (Set.univ : Set (Cube k)).Nonempty :=
    ⟨⟨0, le_rfl, by intro i; exact zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn hn hc.norm.continuousOn
  by_contra! h
  have hp : 0 < ‖G z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h z (Subtype.ext he)))
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (‖G z‖ / 2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
  have np : (0 : ℝ) < N := lt_trans (by positivity) hN
  have step : 1 / (N : ℝ) < δ := by rw [div_lt_iff₀ np,mul_comm]; exact (div_lt_iff₀ hd).mp hN
  let p : P k → Cube k := fun x => ⟨fun i => (min (x i) N : ℕ) / (N : ℝ),
    by intro i; change (0 : ℝ) ≤ _ / _; positivity,
    by
      intro i
      change _ / (N : ℝ) ≤ 1
      rw [div_le_iff₀ np,one_mul]
      exact_mod_cast min_le_right _ _⟩
  let f : Fin k → P k → R := fun i y =>
    if (p y).val i = 0 ∨ 0 < G (p y) i then 0 else 1
  have lo : ∀ i y, y i = 0 → f i y = 0 := by
    intro i y hy
    simp [f,p,hy]
  have up : ∀ i y, y i = N → f i y = 1 := by
    intro i y hy
    have he : (p y).val i = 1 := by simp [p,hy,np.ne']
    have hh : G (p y) i ≤ 0 := sub_nonpos.mpr (he.symm ▸ (show (F (p y)).val i ≤ 1 from (F (p y)).property.2 i))
    simp [f,he,not_lt.mpr hh]
  let L := (univ : Finset (Fin k)).toList
  have deg := degree N L f lo up (nodup_toList _) 0 (by simp)
  have ex : ∃ x, v f L L.toFinset x ≠ 0 := by
    by_contra! he
    rw [funext he, tz] at deg
    exact zero_ne_one deg
  obtain ⟨x,hx⟩ := ex
  have bound : dist (G (p x)) 0 ≤ ‖G z‖ / 2 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Pi.zero_apply,Real.dist_eq,sub_zero,abs_le]
    have aux (y) (hy : box L.toFinset x y) :
        |G (p x) i - G (p y) i| < ‖G z‖ / 2 := by
      rw [← Real.dist_eq]
      apply lt_of_le_of_lt (dist_le_pi_dist _ _ i)
      apply hu
      apply lt_of_le_of_lt _ step
      change dist (p x).val (p y).val ≤ _
      apply (dist_pi_le_iff (by positivity)).mpr
      intro j
      specialize hy j
      rw [Real.dist_eq]
      change |((min (x j) N : ℕ) : ℝ) / N - ((min (y j) N : ℕ) : ℝ) / N| ≤ _
      rw [← sub_div,abs_div,abs_of_pos np]
      apply div_le_div_of_nonneg_right _ np.le
      rw [abs_le]
      have le : min (x j) N ≤ min (y j) N := by omega
      have le' : min (y j) N ≤ min (x j) N + 1 := by split at hy <;> omega
      have a : ((min (x j) N : ℕ) : ℝ) ≤ min (y j) N := by exact_mod_cast le
      have b : ((min (y j) N : ℕ) : ℝ) ≤ ((min (x j) N : ℕ) : ℝ) + 1 := by exact_mod_cast le'
      constructor <;> linarith
    have hm : i ∈ L := by simp [L]
    constructor
    · by_contra! hh
      apply hx
      apply vanish _ _ _ _ i hm 1
      intro y hy
      have neg : G (p y) i < 0 := by linarith [(abs_lt.mp (aux y hy)).1]
      have nz : (p y).val i ≠ 0 := by
        intro he
        exact (not_le.mpr neg) (sub_nonneg.mpr (he.symm ▸ (show 0 ≤ (F (p y)).val i from (F (p y)).property.1 i)))
      simp [f,nz,neg.not_gt]
    · by_contra! hh
      apply hx
      apply vanish _ _ _ _ i hm 0
      intro y hy
      have pos : 0 < G (p y) i := by linarith [(abs_lt.mp (aux y hy)).2]
      simp [f,pos]
  rw [dist_zero_right] at bound
  exact (not_le.mpr (half_lt_self hp)) ((show ‖G z‖ ≤ ‖G (p x)‖ from hz (Set.mem_univ _)).trans bound)
end Grid

namespace Paint
abbrev I := Fin 8
def H : I → I → ℤ := ![![1,1,1,1,1,1,1,1],
  ![-1,1,-1,1,-1,1,-1,1],
  ![-1,1,1,-1,-1,1,1,-1],
  ![-1,-1,1,1,-1,-1,1,1],
  ![-1,1,1,1,1,-1,-1,-1],
  ![-1,-1,-1,1,1,1,1,-1],
  ![-1,1,-1,-1,1,-1,1,1],
  ![-1,-1,1,-1,1,1,-1,1]]

def mix (u : I → ℤ) (i : I) := ∑ j, H i j * u j

set_option maxHeartbeats 2000000 in
lemma energy (u : I → ℤ) :
    (∑ i, mix u i ^ 2) = 8 * ∑ i, u i ^ 2 ∧
    (∑ i, u i * mix u i) = ∑ i, u i ^ 2 := by
  simp [mix, I, Fin.sum_univ_succ,H]
  constructor <;> ring

def off (x : ℤ) := (2*x + 1 + 50) % 100 - 50
def psi (x : ℤ) := max (-50 - off x) (min (50 - off x) (max (-5) (min 5 (off x))))
def p (x : I → ℤ) (i : I) := 2 * x i + 1 - psi (x i) + mix (fun j => psi (x j)) i

lemma psi_step (a b : ℤ) (h : (a - b).natAbs ≤ 3) :
    |psi a - psi b| ≤ 2 * ((a - b).natAbs : ℤ) := by
  rw [abs_le]
  unfold psi off
  constructor <;> omega

lemma mix_bd (u : I → ℤ) (d : I → ℤ) (h : ∀ i, |u i| ≤ d i) (i : I) :
    |mix u i - u i| ≤ (∑ j, d j) - d i := by
  have h' := fun i => abs_le.mp (h i)
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  have h4 := h' 4
  have h5 := h' 5
  have h6 := h' 6
  have h7 := h' 7
  rw [abs_le]
  simp only [mix, Fin.sum_univ_eight]
  fin_cases i <;> simp [H] <;> constructor <;> linarith

lemma mix_sub (u v : I → ℤ) (i : I) : mix u i - mix v i = mix (fun j => u j - v j) i := by
  simp only [mix, ← sum_sub_distrib, mul_sub]

lemma p_step (x y : I → ℤ) (h : l1Distance x y ≤ 3) (i : I) : |p x i - p y i| ≤ 6 := by
  unfold l1Distance at h
  have hs : ∀ j, (x j - y j).natAbs ≤ 3 := fun j =>
    (single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h
  have hb := mix_bd (fun j => psi (x j) - psi (y j)) (fun j => 2 * ((x j - y j).natAbs : ℤ))
    (fun j => psi_step _ _ (hs j)) i
  rw [← mix_sub, ← mul_sum] at hb
  have h' : (∑ j, ((x j - y j).natAbs : ℤ)) ≤ 3 := by exact_mod_cast h
  rw [abs_le] at hb ⊢
  unfold p
  constructor <;> omega

lemma psi_bd (a : ℤ) : |psi a| ≤ 5 := by
  rw [abs_le]; unfold psi off; constructor <;> omega

lemma scalar (a w : ℤ) (h1 : -3 ≤ w) (h2 : w ≤ 3) (h3 : -38 ≤ off a) (h4 : off a ≤ 38) :
    -2 ≤ psi a * (off a - w) ∧ (psi a = off a ∨ 15 ≤ psi a * (off a - w)) ∧ 1 ≤ psi a ^ 2 := by
  have hodd : off a % 2 = 1 := by unfold off; omega
  unfold psi
  generalize off a = o at *
  rcases le_or_gt o (-6) with h | h
  · have : max (-50 - o) (min (50 - o) (max (-5) (min 5 o))) = -5 := by omega
    rw [this]; refine ⟨by linarith, Or.inr (by omega), by norm_num⟩
  · rcases le_or_gt 6 o with h' | h'
    · have : max (-50 - o) (min (50 - o) (max (-5) (min 5 o))) = 5 := by omega
      rw [this]; refine ⟨by linarith, Or.inr (by omega), by norm_num⟩
    · have : max (-50 - o) (min (50 - o) (max (-5) (min 5 o))) = o := by omega
      rw [this]
      refine ⟨?_, Or.inl rfl, ?_⟩
      · interval_cases o <;> omega
      · interval_cases o <;> omega

def good (x : I → ℤ) (i : I) : Prop := 4 ≤ p x i % 100 ∧ p x i % 100 ≤ 96

lemma mix_parity (u : I → ℤ) (h : ∀ i, u i % 2 = 1) (i : I) : mix u i % 2 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [mix, Fin.sum_univ_eight]
  fin_cases i <;> simp [H] <;> omega

lemma ex_good (x : I → ℤ) : ∃ i, good x i := by
  by_contra! hn
  let u : I → ℤ := fun j => psi (x j)
  let w : I → ℤ := fun i => off (x i) - u i + mix u i
  have hw : ∀ i, (-3 ≤ w i ∧ w i ≤ 3) ∧ -38 ≤ off (x i) ∧ off (x i) ≤ 38 := by
    intro i
    have hb := abs_le.mp (mix_bd u (fun _ => 5) (fun j => psi_bd _) i)
    simp at hb
    have hg := hn i
    unfold good p at hg
    change ¬ (4 ≤ (2 * x i + 1 - u i + mix u i) % 100 ∧
      (2 * x i + 1 - u i + mix u i) % 100 ≤ 96) at hg
    have hq : off (x i) = (2 * x i + 1 + 50) % 100 - 50 := rfl
    change (-3 ≤ off (x i) - u i + mix u i ∧ off (x i) - u i + mix u i ≤ 3) ∧ _
    omega
  have hs := fun i => scalar (x i) (w i) (hw i).1.1 (hw i).1.2 (hw i).2.1 (hw i).2.2
  have hz : ∑ i, u i * (off (x i) - w i) = 0 := by
    have : ∀ i, u i * (off (x i) - w i) = u i ^ 2 - u i * mix u i := by
      intro i; simp only [w]; ring
    simp only [this, sum_sub_distrib, (energy u).2, sub_self]
  have hu : ∀ i, u i = off (x i) := by
    intro i
    rcases (hs i).2.1 with h | h
    · exact h
    · exfalso
      have := card_nsmul_le_sum (univ.erase i) (fun i => u i * (off (x i) - w i)) (-2)
        (fun j _ => (hs j).1)
      simp at this
      change 15 ≤ u i * (off (x i) - w i) at h
      linarith
  have hm : ∀ i, mix u i ^ 2 ≤ 4 := by
    intro i
    have h1 := mix_parity u (fun j => by rw [hu j]; unfold off; omega) i
    have h2 := (hw i).1
    simp only [w, ← hu i] at h2
    have h3 : -2 ≤ mix u i := by omega
    have h4 : mix u i ≤ 2 := by omega
    nlinarith
  have a1 := sum_le_card_nsmul univ (fun i => mix u i ^ 2) 4 (fun i _ => hm i)
  have a2 := card_nsmul_le_sum univ (fun i => u i ^ 2) 1 (fun i _ => (hs i).2.2)
  rw [(energy u).1] at a1
  simp at a1 a2
  linarith

def T (x : I → ℤ) (i j : I) : ℤ := p x j - 100 * (p x i / 100 + 1) - 50
def Adm (x : I → ℤ) (i : I) : Prop :=
  good x i ∧ ∀ j, 4 ≤ T x i j % 900 ∧ T x i j % 900 ≤ 896

lemma ex_adm (x : I → ℤ) : ∃ i, Adm x i := by
  by_contra! hn
  obtain ⟨i0, h0⟩ := ex_good x
  have chain : ∀ m : ℕ, ∃ i, good x i ∧ (p x i / 100 - p x i0 / 100 - m) % 9 = 0 := by
    intro m
    induction m with
    | zero => exact ⟨i0, h0, by simp⟩
    | succ m ih =>
      obtain ⟨i, hi, hm⟩ := ih
      have h := hn i
      unfold Adm at h
      push Not at h
      obtain ⟨j, hj⟩ := h hi
      refine ⟨j, ?_⟩
      unfold T at hj
      unfold good
      push_cast
      omega
  choose f hf using chain
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin 9 => f m) (by simp)
  have h1 := (hf a).2
  have h2 := (hf b).2
  rw [he] at h1
  apply hab
  ext
  omega

lemma step (x y : I → ℤ) (i : I) (hx : Adm x i) (hy : Adm y i) (h : l1Distance x y ≤ 3) :
    p x i / 100 = p y i / 100 ∧ ∀ j, T x i j / 900 = T y i j / 900 := by
  have hp := fun j => abs_le.mp (p_step x y h j)
  have h1 : p x i / 100 = p y i / 100 := by
    have := hp i
    have := hx.1
    have := hy.1
    unfold good at *
    omega
  refine ⟨h1, fun j => ?_⟩
  have := hp j
  have h2 := hx.2 j
  have h3 := hy.2 j
  unfold T at *
  rw [h1] at *
  omega

lemma notLong : ¬ LongMonochromaticPaths 8 := by
  intro h
  choose c hc using ex_adm
  obtain ⟨P, inj, hs, hm⟩ := h c (2001 ^ 8)
  have key : ∀ n, p (P n) (c (P 0)) / 100 = p (P 0) (c (P 0)) / 100 ∧
      ∀ j, T (P n) (c (P 0)) j / 900 = T (P 0) (c (P 0)) j / 900 := by
    intro n
    induction n using Fin.induction with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      have a1 := hc (P n.castSucc)
      have a2 := hc (P n.succ)
      rw [hm] at a1 a2
      have := step _ _ _ a1 a2 (hs n)
      exact ⟨this.1.symm.trans ih.1, fun j => (this.2 j).symm.trans (ih.2 j)⟩
  have box : ∀ n, P n ∈ Finset.Icc (fun j => P 0 j - 1000) (fun j => P 0 j + 1000) := by
    intro n
    have hj : ∀ j, P 0 j - 1000 ≤ P n j ∧ P n j ≤ P 0 j + 1000 := by
      intro j
      have k1 := (key n).1
      have k2 := (key n).2 j
      have b (x : I → ℤ) := abs_le.mp (mix_bd (fun j => psi (x j)) (fun _ => 5) (fun j => psi_bd _) j)
      have b1 := b (P n)
      have b2 := b (P 0)
      simp at b1 b2
      unfold T at k2
      rw [k1] at k2
      have e (x : I → ℤ) : p x j = 2 * x j + 1 - psi (x j) + mix (fun j => psi (x j)) j := rfl
      have e1 := e (P n)
      have e2 := e (P 0)
      omega
    exact Finset.mem_Icc.mpr ⟨fun j => (hj j).1, fun j => (hj j).2⟩
  have hcard := Finset.card_le_card_of_injOn (s := univ) P (fun n _ => box n) inj.injOn
  rw [Pi.card_Icc] at hcard
  have hv : ∀ j : Fin 8, (Finset.Icc (P 0 j - 1000) (P 0 j + 1000)).card = 2001 := by
    intro j; rw [Int.card_Icc]; omega
  simp only [hv, prod_const, card_univ, Fintype.card_fin] at hcard
  omega
end Paint
end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85090.main) := by
  intro h
  exact OMA_Helpers.Paint.notLong ((h 8 (by norm_num)).mpr (OMA_Helpers.Grid.fixed 8))
