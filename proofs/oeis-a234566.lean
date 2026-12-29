import OMAStatements.S_oeis_a234566

open OMA.S_oeis_a234566

namespace A234566
-- L encodes a line. E, F and N are its determinant, discriminant
-- and area denominator. M intersects two lines. T joins two grid
-- points. G orients the normal and R reverses it.
-- S and V express grid support. H records the stronger bound.
open Int renaming cast_mul → cM, cast_sub → cS, cast_natCast → cN


structure L where
  a : ℤ
  b : ℤ
  c : ℤ

def L.atP (l : L) (P : ℝ × ℝ) : ℝ :=
  l.a * P.1 + l.b * P.2 - l.c

def E (l r : L) : ℤ := l.a * r.b - l.b * r.a

def F (l r s : L) : ℤ :=
  E l r * s.c + E r s * l.c + E s l * r.c

def N (l r s : L) : ℤ := 2 * |E l r| * |E r s| * |E s l|

-- Grid-point differences give integer line equations. Axial and diagonal
-- differences spanning the full grid can be scaled down for the small cases.
lemma ci {x : ℤ} {y : ℝ} (h : x ≠ 0) (e : (x : ℝ)*y = 0) : y = 0 :=
  (mul_eq_zero.mp e).resolve_left (mod_cast h)

lemma cs {x y t : ℝ} (h : x ≠ y) (e : (y-x)*t = 0) : t = 0 :=
  (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h.symm)

lemma lc {n : ℕ} {A B : ℝ × ℝ} (h : IsGridLine n A B)
    (hab : A ≠ B) :
    ∃ l : L, l.atP A = 0 ∧ l.atP B = 0 ∧ (l.a ≠ 0 ∨ l.b ≠ 0) ∧
      |l.a| ≤ (n : ℤ) - 1 ∧ |l.b| ≤ (n : ℤ) - 1 ∧
      (2 < n → |l.a| + |l.b| < 2 * ((n : ℤ) - 1) ∧
        (l.a = 0 → |l.b| < (n : ℤ) - 1) ∧ (l.b = 0 → |l.a| < (n : ℤ) - 1)) := by
  obtain ⟨P,Q,⟨i,j,hi,hj,rfl⟩,⟨k,t,hk,ht,rfl⟩,hp,hpA,hqA⟩ := h
  have hab' : A.1 ≠ B.1 ∨ A.2 ≠ B.2 := by
    by_contra! h
    exact hab (Prod.ext h.1 h.2)
  have dif : (j : ℤ) - t ≠ 0 ∨ (k : ℤ) - i ≠ 0 := by
    simp only [ne_eq, Prod.mk.injEq, Nat.cast_inj] at hp
    omega
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at hpA hqA
  let l : L := ⟨(j : ℤ) - t, (k : ℤ) - i, (j : ℤ) * k - (i : ℤ) * t⟩
  have h₁ : l.atP A = 0 := by
    simp only [L.atP, l, cS, cM, cN]
    rcases hab' with h | h
    · apply cs h
      linear_combination ((i : ℝ) - A.1) * hqA - ((k : ℝ) - A.1) * hpA
    · apply cs h
      linear_combination ((j : ℝ) - A.2) * hqA - ((t : ℝ) - A.2) * hpA
  have h₂ : l.atP B = 0 := by
    simp only [L.atP, l, cS, cM, cN] at h₁ ⊢
    linear_combination h₁ + hpA - hqA
  have ba : |l.a| ≤ (n : ℤ) - 1 := by
    dsimp [l]
    rw [abs_le]
    omega
  have bb : |l.b| ≤ (n : ℤ) - 1 := by
    dsimp [l]
    rw [abs_le]
    omega
  by_cases hmax : (|l.a| = (n : ℤ) - 1 ∨ l.a = 0) ∧
      (|l.b| = (n : ℤ) - 1 ∨ l.b = 0)
  · by_cases hn : 2 < n
    · let m : ℤ := (n : ℤ) - 1
      have hm : m ≠ 0 := by dsimp [m]; omega
      have ex (z : ℤ) (hz : |z| = m ∨ z = 0) : ∃ u : ℤ, |u| ≤ 1 ∧ z = m * u := by
        rcases hz with hz | rfl
        · rw [abs_eq (by dsimp [m]; omega : 0 ≤ m)] at hz
          rcases hz with rfl | rfl
          · exact ⟨1, by decide, by ring⟩
          · exact ⟨-1, by decide, by ring⟩
        · exact ⟨0, by decide, by ring⟩
      obtain ⟨a,ha',ha⟩ := ex l.a hmax.1
      obtain ⟨b,hb',hb⟩ := ex l.b hmax.2
      let r : L := ⟨a,b,a * i + b * j⟩
      have hc₀ : l.c = l.a * i + l.b * j := by dsimp [l]; ring
      have hc : l.c = m * r.c := by rw [hc₀,ha,hb]; dsimp [r]; ring
      have ev (X : ℝ × ℝ) : l.atP X = (m : ℝ) * r.atP X := by
        simp only [L.atP, ha, hb, hc, cM]
        ring
      rw [ev] at h₁ h₂
      have hm' : (m : ℝ) ≠ 0 := mod_cast hm
      refine ⟨r,(mul_eq_zero.mp h₁).resolve_left hm',
        (mul_eq_zero.mp h₂).resolve_left hm', ?_, ?_, ?_, ?_⟩
      · change a ≠ 0 ∨ b ≠ 0
        by_contra! h
        change l.a ≠ 0 ∨ l.b ≠ 0 at dif
        simp [ha,hb,h.1,h.2] at dif
      all_goals dsimp only [r]; omega
    · exact ⟨l,h₁,h₂,dif,ba,bb,λ h ↦ (hn h).elim⟩
  · refine ⟨l,h₁,h₂,dif,ba,bb,λ hn ↦ ?_⟩
    have ha₀ : l.a = 0 → |l.a| = 0 := λ h ↦ by simp [h]
    have hb₀ : l.b = 0 → |l.b| = 0 := λ h ↦ by simp [h]
    omega

lemma oc (l : L) (hl : l.a ≠ 0 ∨ l.b ≠ 0)
    {A B C : ℝ × ℝ} (hA : l.atP A = 0) (hB : l.atP B = 0) (hC : l.atP C = 0) :
    cross (B - A) (C - A) = 0 := by
  simp only [L.atP] at hA hB hC
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  rcases hl with h | h
  · apply ci h
    linear_combination (C.2-A.2)*(hB-hA) - (B.2-A.2)*(hC-hA)
  · apply ci h
    linear_combination (B.1-A.1)*(hC-hA) - (C.1-A.1)*(hB-hA)

lemma np (l r : L) (hl : l.a ≠ 0 ∨ l.b ≠ 0)
    (hr : r.a ≠ 0 ∨ r.b ≠ 0)
    {A B C : ℝ × ℝ} (hA : l.atP A = 0) (hB : l.atP B = 0)
    (hB' : r.atP B = 0) (hC : r.atP C = 0) (ha : 0 < area A B C) :
    E l r ≠ 0 := by
  intro hz
  have hz' : (E l r : ℝ) = 0 := mod_cast hz
  simp only [E, cS, cM] at hz'
  have hc' : l.atP C = 0 := by
    simp only [L.atP] at hB hB' hC ⊢
    rcases hr with h | h
    · apply ci h
      linear_combination (r.a : ℝ)*hB + (l.a : ℝ)*(hC-hB') - (C.2-B.2)*hz'
    · apply ci h
      linear_combination (r.b : ℝ)*hB + (l.b : ℝ)*(hC-hB') + (C.1-B.1)*hz'
  simp [area,oc l hl hA hB hc'] at ha

lemma cyc (A B C : ℝ × ℝ) : area B C A = area A B C := by
  unfold area
  congr 2
  unfold cross
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

noncomputable def M (l r : L) : ℝ × ℝ :=
  (((l.c : ℝ)*r.b - (l.b : ℝ)*r.c)/(E l r : ℝ),
   ((l.a : ℝ)*r.c - (l.c : ℝ)*r.a)/(E l r : ℝ))

lemma me (l r : L) (h : E l r ≠ 0) {A : ℝ × ℝ}
    (hl : l.atP A = 0) (hr : r.atP A = 0) : M l r = A := by
  have hh : (E l r : ℝ) ≠ 0 := mod_cast h
  simp only [L.atP] at hl hr
  apply Prod.ext
  · change _ / (E l r : ℝ) = A.1
    rw [div_eq_iff hh]
    simp only [E,cS,cM]
    linear_combination (l.b : ℝ) * hr - (r.b : ℝ) * hl
  · change _ / (E l r : ℝ) = A.2
    rw [div_eq_iff hh]
    simp only [E,cS,cM]
    linear_combination (r.a : ℝ) * hl - (l.a : ℝ) * hr

lemma mo (l r : L) (h : E l r ≠ 0) :
    l.atP (M l r) = 0 ∧ r.atP (M l r) = 0 := by
  have hh : (E l r : ℝ) ≠ 0 := mod_cast h
  constructor <;> simp only [L.atP,M] <;> field_simp <;>
    simp only [E,cS,cM] <;> ring

-- The area of the triangle of pairwise intersections is D² / P, where
-- D is the determinant of the three line equations and P is twice the
-- product of the absolute determinants of the three pairs of normals.
lemma ma (l r s : L) (h₁ : E l r ≠ 0)
    (h₂ : E r s ≠ 0) (h₃ : E s l ≠ 0) :
    area (M s l) (M l r) (M r s) = (F l r s : ℝ)^2 / (N l r s : ℝ) := by
  have h₁' : (E l r : ℝ) ≠ 0 := mod_cast h₁
  have h₂' : (E r s : ℝ) ≠ 0 := mod_cast h₂
  have h₃' : (E s l : ℝ) ≠ 0 := mod_cast h₃
  have hc : cross (M l r - M s l) (M r s - M s l) =
      (F l r s : ℝ)^2 / ((E l r : ℝ) * E r s * E s l) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub, M]
    field_simp
    simp only [F,E,cS,cM,Int.cast_add]
    ring
  rw [area,hc,abs_div,abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul]
  push_cast [N]
  ring


set_option maxHeartbeats 2000000 in
lemma rect (x y z a b c m : ℤ)
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) :
    |x*b-a*y + (y*c-b*z) + (z*a-c*x)| ≤ 4*m^2 := by
  have hm : 0 ≤ m := (abs_nonneg x).trans hx
  have hs : |z-y| + |x-z| + |y-x| ≤ 4*m := by
    rw [abs_le] at hx hy hz
    simp only [abs_eq_max_neg]
    omega
  have he : x*b-a*y + (y*c-b*z) + (z*a-c*x) = a*(z-y) + b*(x-z) + c*(y-x) := by ring
  rw [he]
  calc
    _ ≤ |a*(z-y)| + |b*(x-z)| + |c*(y-x)| :=
      (abs_add_le (a*(z-y) + b*(x-z)) (c*(y-x))).trans
        (add_le_add_left (abs_add_le (a*(z-y)) (b*(x-z))) _)
    _ ≤ m * (|z-y| + |x-z| + |y-x|) := by
      simp only [abs_mul, mul_add]
      gcongr
    _ ≤ 4*m^2 := by
      calc
        _ ≤ m * (4*m) := mul_le_mul_of_nonneg_left hs hm
        _ = _ := by ring

lemma sB (l r s : L) (m : ℤ)
    (hla : |l.a| ≤ m) (hlb : |l.b| ≤ m) (hra : |r.a| ≤ m) (hrb : |r.b| ≤ m)
    (hsa : |s.a| ≤ m) (hsb : |s.b| ≤ m) :
    |E l r| + |E r s| + |E s l| ≤ 4*m^2 := by
  have h₀ := rect l.a r.a s.a l.b r.b s.b m hla hra hsa hlb hrb hsb
  have h₁ := rect (-l.a) r.a s.a (-l.b) r.b s.b m
    (by simpa using hla) hra hsa (by simpa using hlb) hrb hsb
  have h₂ := rect l.a (-r.a) s.a l.b (-r.b) s.b m
    hla (by simpa using hra) hsa hlb (by simpa using hrb) hsb
  have h₃ := rect l.a r.a (-s.a) l.b r.b (-s.b) m
    hla hra (by simpa using hsa) hlb hrb (by simpa using hsb)
  rw [abs_le] at h₀ h₁ h₂ h₃
  simp only [E, abs_eq_max_neg]
  simp only [neg_mul, mul_neg, sub_neg_eq_add] at h₁ h₂ h₃
  omega

-- The pair determinants sum in absolute value to at most 4m².
-- The three-variable arithmetic-geometric mean bound then controls P.
lemma pb (l r s : L) (m : ℤ)
    (hla : |l.a| ≤ m) (hlb : |l.b| ≤ m) (hra : |r.a| ≤ m) (hrb : |r.b| ≤ m)
    (hsa : |s.a| ≤ m) (hsb : |s.b| ≤ m) :
    27 * N l r s ≤ 128*m^6 := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hla
  let x := |E l r|
  let y := |E r s|
  let z := |E s l|
  let t := 4*m^2
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have hsum : x+y+z ≤ t := sB l r s m hla hlb hra hrb hsa hsb
  have hxy : 4*x*y ≤ (t-z)^2 := by
    calc
      _ ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
      _ ≤ _ := by
        gcongr
        omega
  have hh := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 27*z by omega)
  have hp : 0 ≤ (t-3*z)^2 * (4*t-3*z) := mul_nonneg (sq_nonneg _) (by omega)
  change 27*(2*x*y*z) ≤ _
  calc
    _ ≤ 2*t^3 := by nlinarith only [hh,hp]
    _ = _ := by dsimp [t]; ring

def T (i j k t : ℕ) : L :=
  ⟨(j : ℤ)-t, (k : ℤ)-i, (j : ℤ)*k-i*t⟩

def S (n : ℕ) (l : L) : Prop :=
  ∃ i j k t : ℕ, i < n ∧ j < n ∧ k < n ∧ t < n ∧ (i ≠ k ∨ j ≠ t) ∧
    l = T i j k t

lemma sg {l : L} {n : ℕ} {A B : ℝ × ℝ}
    (h : S n l) (ha : l.atP A = 0) (hb : l.atP B = 0) :
    IsGridLine n A B := by
  obtain ⟨i,j,k,t,hi,hj,hk,ht,hd,rfl⟩ := h
  have hn : (T i j k t).a ≠ 0 ∨ (T i j k t).b ≠ 0 := by
    dsimp [T]
    omega
  let P : ℝ × ℝ := (i,j)
  let Q : ℝ × ℝ := (k,t)
  have hp : (T i j k t).atP P = 0 := by
    simp [T, L.atP, P]
    ring
  have hq : (T i j k t).atP Q = 0 := by
    simp [T, L.atP, Q]
    ring
  refine ⟨P,Q,⟨i,j,hi,hj,rfl⟩,⟨k,t,hk,ht,rfl⟩,?_,
    oc _ hn ha hb hp,oc _ hn ha hb hq⟩
  intro h
  have h₁ : (i : ℝ) = k := congrArg Prod.fst h
  have h₂ : (j : ℝ) = t := congrArg Prod.snd h
  exact hd.elim (λ hn ↦ hn (mod_cast h₁)) (λ hn ↦ hn (mod_cast h₂))

lemma wi {n : ℕ} {l r s : L} (hl : S n l) (hr : S n r)
    (hs : S n s) (hd : F l r s = 1 ∨ F l r s = -1)
    (hp : 0 < N l r s) :
    ∃ A B C : ℝ × ℝ, IsGridTriangle n A B C ∧ area A B C = 1 / (N l r s : ℝ) := by
  have nz₁ : E l r ≠ 0 := by intro hz; simp [N,hz] at hp
  have nz₂ : E r s ≠ 0 := by intro hz; simp [N,hz] at hp
  have nz₃ : E s l ≠ 0 := by intro hz; simp [N,hz] at hp
  have ha := ma l r s nz₁ nz₂ nz₃
  rcases hd with hd | hd <;> norm_num [hd] at ha
  all_goals
    refine ⟨M s l,M l r,M r s,⟨?_,?_,?_,?_⟩,by simpa only [one_div] using ha⟩
    · rw [ha]
      exact inv_pos.mpr (mod_cast hp)
    · exact sg hl (mo _ _ nz₃).2 (mo _ _ nz₁).1
    · exact sg hr (mo _ _ nz₁).2 (mo _ _ nz₂).1
    · exact sg hs (mo _ _ nz₂).2 (mo _ _ nz₃).1

lemma ae {n : ℕ} {A B C : ℝ × ℝ} (h : IsGridTriangle n A B C) :
    ∃ l r s : L,
      (∀ t ∈ [l,r,s], |t.a| ≤ (n : ℤ)-1 ∧ |t.b| ≤ (n : ℤ)-1 ∧
        (2 < n → |t.a|+|t.b| < 2*((n : ℤ)-1) ∧
          (t.a = 0 → |t.b| < (n : ℤ)-1) ∧ (t.b = 0 → |t.a| < (n : ℤ)-1))) ∧
      0 < N l r s ∧ F l r s ≠ 0 ∧
      area A B C = (F l r s : ℝ)^2 / (N l r s : ℝ) := by
  obtain ⟨ha,hl,hr,hs⟩ := h
  have hne (X Y Z : ℝ × ℝ) (hh : 0 < area X Y Z) : X ≠ Y := by
    rintro rfl
    simp [area,cross] at hh
  have hb : 0 < area B C A := by rwa [cyc]
  have hc : 0 < area C A B := by rwa [cyc]
  obtain ⟨l,lA,lB,ln,la,lb,lt⟩ := lc hl (hne _ _ _ ha)
  obtain ⟨r,rB,rC,rn,ra,rb,rt⟩ := lc hr (hne _ _ _ hb)
  obtain ⟨s,sC,sA,sn,sa,sb,st⟩ := lc hs (hne _ _ _ hc)
  have nz₁ := np l r ln rn lA lB rB rC ha
  have nz₂ := np r s rn sn rB rC sC sA hb
  have nz₃ := np s l sn ln sC sA lA lB hc
  have hp : 0 < N l r s := by
    unfold N
    exact mul_pos (mul_pos (mul_pos (by decide) (abs_pos.mpr nz₁)) (abs_pos.mpr nz₂)) (abs_pos.mpr nz₃)
  have he := ma l r s nz₁ nz₂ nz₃
  rw [me s l nz₃ sA lA, me l r nz₁ lB rB, me r s nz₂ rC sC] at he
  refine ⟨l,r,s,?_,hp,?_,he⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨la,lb,lt⟩
    · exact ⟨ra,rb,rt⟩
    · exact ⟨sa,sb,st⟩
  · intro hz
    simp [he,hz] at ha


-- For m = 2 and m = 3, check the possible normalized normals directly.
def K (m u : ℕ) (a c e : Fin (m+1)) (b d f : Fin (2*m+1)) : Prop :=
  let x : ℤ := (a.val : ℤ)
  let y : ℤ := (b.val : ℤ)-m
  let z : ℤ := (c.val : ℤ)
  let w : ℤ := (d.val : ℤ)-m
  let v : ℤ := (e.val : ℤ)
  let t : ℤ := (f.val : ℤ)-m
  let good (x y : ℤ) := |x| + |y| < 2*(m : ℤ) ∧
    (x = 0 → |y| < m) ∧ (y = 0 → |x| < m)
  good x y → good z w → good v t →
  2 * |x*w-y*z| * |z*t-w*v| * |v*y-t*x| ≤ (u : ℤ)

private instance (m u) (a c e : Fin (m+1)) (b d f : Fin (2*m+1)) : Decidable (K m u a c e b d f) :=
  by unfold K; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
lemma cases23 : (∀ a c e b d f, K 2 120 a c e b d f) ∧
    (∀ a c e b d f, K 3 3080 a c e b d f) := by
  constructor <;> decide +kernel

def R (l : L) : L := ⟨-l.a,-l.b,-l.c⟩

def G (l : L) : L :=
  if l.a < 0 then R l else l

lemma gd (l r : L) : |E (G l) (G r)| = |E l r| := by
  have hl (u v : L) : E (R u) v = -E u v := by
    simp only [R,E]
    ring
  have hr (u v : L) : E u (R v) = -E u v := by
    simp only [R,E]
    ring
  unfold G
  split <;> split <;> simp only [hl,hr,abs_neg]

lemma kb (m u : ℕ) (test : ∀ a c e b d f, K m u a c e b d f)
    (l r s : L)
    (h : ∀ t ∈ [l,r,s], |t.a| ≤ m ∧ |t.b| ≤ m ∧ |t.a|+|t.b| < 2*(m : ℤ) ∧
      (t.a = 0 → |t.b| < m) ∧ (t.b = 0 → |t.a| < m)) :
    N l r s ≤ (u : ℤ) := by
  have good (t : L) (ht : t ∈ [l,r,s]) :
      0 ≤ (G t).a ∧ |(G t).a| ≤ m ∧ |(G t).b| ≤ m ∧
        |(G t).a|+|(G t).b| < 2*(m : ℤ) ∧
        ((G t).a = 0 → |(G t).b| < m) ∧
        ((G t).b = 0 → |(G t).a| < m) := by
    have hh := h t ht
    by_cases ht' : t.a < 0
    · simp only [G,if_pos ht',R,abs_neg,neg_eq_zero]
      exact ⟨by omega,hh⟩
    · simp only [G,if_neg ht']
      exact ⟨by omega,hh⟩
  have hl := good l (by simp)
  have hr := good r (by simp)
  have hs := good s (by simp)
  have enc₀ (x : ℤ) (h₀ : 0 ≤ x) (hx : |x| ≤ (m : ℤ)) :
      ∃ i : Fin (m+1), (i.val : ℤ) = x := by
    rw [abs_of_nonneg h₀] at hx
    exact ⟨⟨x.toNat,by omega⟩,by dsimp; omega⟩
  have enc (x : ℤ) (hx : |x| ≤ (m : ℤ)) : ∃ i : Fin (2*m+1), (i.val : ℤ)-m = x := by
    rw [abs_le] at hx
    refine ⟨⟨(x+m).toNat, by omega⟩, by dsimp; omega⟩
  obtain ⟨a,ha⟩ := enc₀ (G l).a hl.1 hl.2.1
  obtain ⟨b,hb⟩ := enc (G l).b hl.2.2.1
  obtain ⟨c,hc⟩ := enc₀ (G r).a hr.1 hr.2.1
  obtain ⟨d,hd⟩ := enc (G r).b hr.2.2.1
  obtain ⟨e,he⟩ := enc₀ (G s).a hs.1 hs.2.1
  obtain ⟨f,hf⟩ := enc (G s).b hs.2.2.1
  have ht := test a c e b d f
  unfold K at ht
  rw [ha,hb,hc,hd,he,hf] at ht
  have hh : N (G l) (G r) (G s) ≤ (u : ℤ) :=
    ht hl.2.2.2 hr.2.2.2 hs.2.2.2
  simpa only [N,gd] using hh

def H (m : ℕ) (k : ℤ) : Prop :=
  if m = 2 then 120 ≤ 4*k else if m = 3 then 3080 ≤ 4*k else 128*(m : ℤ)^6 ≤ 108*k

lemma V {n : ℕ} (i j k t : ℕ)
    (h : i<n ∧ j<n ∧ k<n ∧ t<n ∧ (i ≠ k ∨ j ≠ t) := by decide) :
    S n (T i j k t) := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨i,j,k,t,a,b,c,d,e,rfl⟩

set_option maxRecDepth 2048 in
lemma hwit (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℤ, 0 < k ∧ (∃ A B C : ℝ × ℝ, IsGridTriangle (m+1) A B C ∧
      area A B C = 1 / (k : ℝ)) ∧ H m k := by
  have pack {l r s : L} (hl : S (m+1) l) (hr : S (m+1) r)
      (hs : S (m+1) s) (hd : F l r s = 1 ∨ F l r s = -1 := by decide)
      (hp : 0 < N l r s := by decide)
      (ht : H m (N l r s) := by unfold H; decide) :
      ∃ k : ℤ, 0 < k ∧ (∃ A B C : ℝ × ℝ, IsGridTriangle (m+1) A B C ∧
        area A B C = 1 / (k : ℝ)) ∧ H m k :=
    ⟨_, hp, wi hl hr hs hd hp, ht⟩
  by_cases hsmall : m ≤ 9
  · interval_cases m
    · exact pack (V 0 1 1 0) (V 0 0 1 1) (V 1 0 1 1)
    · exact pack (V 0 1 2 0) (V 1 0 2 1) (V 1 0 2 2)
    · exact pack (V 0 2 1 0) (V 0 1 3 0) (V 0 0 2 3)
    · exact pack (V 0 3 3 1) (V 0 1 4 2) (V 1 0 4 4)
    · exact pack (V 1 4 4 0) (V 0 3 5 2) (V 0 0 4 5)
    · exact pack (V 0 5 5 1) (V 0 2 6 3) (V 1 0 6 6)
    · exact pack (V 0 5 6 0) (V 0 1 7 3) (V 3 0 5 7)
    · exact pack (V 0 7 7 1) (V 0 3 8 4) (V 1 0 8 8)
    · exact pack (V 0 8 8 1) (V 0 1 9 6) (V 2 0 9 9)
  · -- Use the largest even side-length q ≤ m. These three grid lines
    -- have D = 1 and give the required bound throughout q ≤ m ≤ q+1.
    let u := (m-10)/2
    let q := 2*u+10
    have hq : q ≤ m ∧ m ≤ q+1 := by dsimp [q,u]; omega
    dsimp [q] at hq
    let l := T 0 (2*u+9) (2*u+9) 1
    let r := T 0 (u+4) (2*u+10) (u+5)
    let s := T 1 0 (2*u+10) (2*u+10)
    have hl : S (m+1) l := by
      exact V _ _ _ _ (by omega)
    have hr : S (m+1) r := by
      exact V _ _ _ _ (by omega)
    have hs : S (m+1) s := by
      exact V _ _ _ _ (by omega)
    have hd : F l r s = 1 := by
      dsimp [F,E,l,r,s,T]
      ring
    let x : ℤ := u
    have hx : 0 ≤ x := Int.natCast_nonneg u
    have ha : E l r = 4*x^2+38*x+89 := by
      dsimp [E,l,r,T,x]
      ring
    have hb : E r s = 4*x^2+38*x+91 := by
      dsimp [E,r,s,T,x]
      ring
    have hc : E s l = -(2*(2*x+9)^2) := by
      dsimp [E,s,l,T,x]
      ring
    have hp : N l r s =
        4*(2*x+9)^2*(4*x^2+38*x+89)*(4*x^2+38*x+91) := by
      rw [N,ha,hb,hc,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*(2*x+9)^2),
        abs_of_nonneg (by positivity : 0 ≤ 4*x^2+38*x+89),
        abs_of_nonneg (by positivity : 0 ≤ 4*x^2+38*x+91)]
      ring
    have hpos : 0 < N l r s := by rw [hp]; positivity
    refine ⟨N l r s,hpos,wi hl hr hs (Or.inl hd) hpos,?_⟩
    simp only [H, if_neg (show m ≠ 2 by omega), if_neg (show m ≠ 3 by omega)]
    have hle : (m : ℤ) ≤ 2*x+11 := by dsimp [x]; omega
    calc
      _ ≤ 128*(2*x+11)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 6) (by decide)
      _ ≤ _ := by
        apply sub_nonneg.mp
        rw [hp]
        ring_nf
        positivity

lemma aa (m : ℕ) {A B C : ℝ × ℝ} (h : IsGridTriangle (m+1) A B C) :
    ∃ p d : ℤ, 0 < p ∧ d ≠ 0 ∧ area A B C = (d : ℝ)^2 / (p : ℝ) ∧
      27*p ≤ 128*(m : ℤ)^6 ∧ (m = 2 → p ≤ 120) ∧ (m = 3 → p ≤ 3080) := by
  obtain ⟨l,r,s,hh,hp,hd,ha⟩ := ae h
  push_cast at hh
  simp only [add_sub_cancel_right] at hh
  have hl := hh l (by simp)
  have hr := hh r (by simp)
  have hs := hh s (by simp)
  refine ⟨N l r s,F l r s,hp,hd,ha,
    pb l r s m hl.1 hl.2.1 hr.1 hr.2.1 hs.1 hs.2.1,?_,?_⟩
  · rintro rfl
    exact kb 2 120 cases23.1 l r s λ t ht ↦
      ⟨(hh t ht).1, (hh t ht).2.1, (hh t ht).2.2 (by decide)⟩
  · rintro rfl
    exact kb 3 3080 cases23.2 l r s λ t ht ↦
      ⟨(hh t ht).1, (hh t ht).2.1, (hh t ht).2.2 (by decide)⟩

lemma sq1 {d : ℤ} (hd : d ≠ 0) : (1 : ℝ) ≤ (d : ℝ)^2 := by
  have h : 1 ≤ |d| := by
    have hp := abs_pos.mpr hd
    omega
  have h' : (1 : ℝ) ≤ |(d : ℝ)| := mod_cast h
  rw [← sq_abs]
  nlinarith [sq_nonneg (|(d : ℝ)| - 1)]

end A234566

open A234566 in
theorem OMA.solution : type_of% @OMA.S_oeis_a234566.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨w,hw,htri,hwstrong⟩ := hwit m hm
  classical
  let P (k : ℕ) := 0 < k ∧ ∃ A B C : ℝ × ℝ, IsGridTriangle (m+1) A B C ∧
      area A B C = 1 / (k : ℝ)
  let cap := 128*m^6
  have bounded (k : ℕ) (hk : P k) : k ≤ cap := by
    obtain ⟨hk,A,B,C,ht,he⟩ := hk
    obtain ⟨p,d,hp,hd,ha,hbound,_,_⟩ := aa m ht
    have hp' : (0 : ℝ) < p := mod_cast hp
    have hk' : (0 : ℝ) < k := mod_cast hk
    have he' : (1 : ℝ) / k = (d : ℝ)^2 / p := he.symm.trans ha
    have he'' := (div_eq_div_iff hk'.ne' hp'.ne').mp he'
    have hkp : (k : ℝ) ≤ p := by
      have hm' := mul_le_mul_of_nonneg_right (sq1 hd) hk'.le
      linarith
    have hc : (k : ℤ) ≤ p := mod_cast hkp
    have hcap : (k : ℤ) ≤ 128*(m : ℤ)^6 := by omega
    exact_mod_cast hcap
  have hcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw.le
  have hcast' : (w.toNat : ℝ) = (w : ℝ) := mod_cast hcast
  have hPw : P w.toNat := by
    refine ⟨by omega,?_⟩
    rwa [hcast']
  -- Maximize the integer reciprocal among triangles attaining one.
  let k := Nat.findGreatest P cap
  have hk : P k := Nat.findGreatest_spec (bounded _ hPw) hPw
  refine ⟨k,hk.1,hk.2,?_⟩
  intro A B C ht
  obtain ⟨p,d,hp,hd,ha,hbound,hb₂,hb₃⟩ := aa m ht
  have hp' : (0 : ℝ) < p := mod_cast hp
  have hk' : (0 : ℝ) < k := mod_cast hk.1
  by_cases hunit : |d| = 1
  · have hunit' : |(d : ℝ)| = 1 := mod_cast hunit
    have hsq : (d : ℝ)^2 = 1 := by rw [← sq_abs,hunit']; norm_num
    have hpcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
    have hpcast' : (p.toNat : ℝ) = (p : ℝ) := mod_cast hpcast
    have hPp : P p.toNat :=
      ⟨by omega,A,B,C,ht,by rwa [hsq, ← hpcast'] at ha⟩
    have hpk : p.toNat ≤ k := Nat.le_findGreatest (bounded _ hPp) hPp
    rw [ha,hsq, ← hpcast']
    exact one_div_le_one_div_of_le (mod_cast hPp.1) (mod_cast hpk)
  · -- The explicit triangle bounds the area from below when D² ≥ 4.
    have hd₂ : 2 ≤ |d| := by have := abs_pos.mpr hd; omega
    have hd₂' : (2 : ℝ) ≤ |(d : ℝ)| := mod_cast hd₂
    have hsq : (4 : ℝ) ≤ (d : ℝ)^2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|(d : ℝ)| - 2)]
    have hwk : w.toNat ≤ k := Nat.le_findGreatest (bounded _ hPw) hPw
    have hpw : p ≤ 4*w := by
      by_cases h₂ : m = 2
      · simp [H,h₂] at hwstrong
        exact (hb₂ h₂).trans hwstrong
      by_cases h₃ : m = 3
      · simp [H,h₃] at hwstrong
        exact (hb₃ h₃).trans hwstrong
      · simp [H,h₂,h₃] at hwstrong
        omega
    have hpw' : (p : ℝ) ≤ 4*(w : ℝ) := mod_cast hpw
    have hwk' : (w : ℝ) ≤ (k : ℝ) := by
      rw [← hcast']
      exact_mod_cast hwk
    rw [ha,div_le_div_iff₀ hk' hp']
    have hh := mul_le_mul_of_nonneg_right hsq hk'.le
    linarith
