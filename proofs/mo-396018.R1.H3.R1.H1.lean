import OMAReductions.R_mo_396018_R1_H3_R1

-- Credit: @amp2600
-- Geometric normalization for @bigdegenenergy's reduction of MathOverflow 396018.
namespace ApexOrder

abbrev I := Fin 17

def det (x y : I → ℤ) (i j k : I) : ℤ :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

def sign (t : ℤ) := decide (0 < t)

lemma nonzero (x y : I → ℤ)
    (h : ∀ i j k, i < j → j < k → det x y i j k ≠ 0)
    (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    det x y a b c ≠ 0 := by
  have cycle (i j k : I) : det x y i j k = det x y j k i := by unfold det; ring
  have flip (i j k : I) : det x y i j k = -det x y i k j := by unfold det; ring
  rcases lt_or_gt_of_ne ab with hab | hab
  · rcases lt_or_gt_of_ne bc with hbc | hbc
    · exact h _ _ _ hab hbc
    rcases lt_or_gt_of_ne ac with hac | hac
    · rw [flip]; exact neg_ne_zero.mpr (h _ _ _ hac hbc)
    rw [cycle, cycle]; exact h _ _ _ hac hab
  rcases lt_or_gt_of_ne ac with hac | hac
  · rw [cycle, flip]; exact neg_ne_zero.mpr (h _ _ _ hab hac)
  rcases lt_or_gt_of_ne bc with hbc | hbc
  · rw [cycle]; exact h _ _ _ hbc hac
  rw [cycle, cycle, flip]; exact neg_ne_zero.mpr (h _ _ _ hbc hab)

/-- The remaining vertices are ordered by slope from vertex zero. -/
lemma radial (x y : I → ℤ) (hx : StrictMono x)
    (h : ∀ i j k, i < j → j < k → det x y i j k ≠ 0) :
    ∃ π : Equiv.Perm I, π 0 = 0 ∧
      ∀ i j : I, 0 < i → i < j → 0 < det x y 0 (π i) (π j) := by
  let slope (i : I) : ℚ := ((y i - y 0 : ℤ) : ℚ) / ((x i - x 0 : ℤ) : ℚ)
  let key (i : I) : WithBot ℚ := if i = 0 then ⊥ else ↑(slope i)
  let π := Tuple.sort key
  have mono : Monotone (key ∘ π) := Tuple.monotone_sort key
  have z : π 0 = 0 := by
    have u : key (π 0) ≤ key (π (π.symm 0)) := mono (Fin.zero_le _)
    by_contra ne
    simp [key, ne] at u
  refine ⟨π, z, ?_⟩
  intro i j hi hij
  have pos (a : I) (ha : 0 < a) : 0 < π a :=
    lt_of_le_of_ne (Fin.zero_le _) (by exact fun he => ha.ne (π.injective (z.trans he)))
  have ai := pos i hi
  have aj := pos j (hi.trans hij)
  have nz := nonzero x y h 0 (π i) (π j) ai.ne aj.ne (π.injective.ne hij.ne)
  have s : slope (π i) ≤ slope (π j) := by
    have u : key (π i) ≤ key (π j) := mono hij.le
    simpa [key, ai.ne', aj.ne'] using u
  have posx (a : I) (ha : 0 < a) : (0 : ℚ) < ((x a - x 0 : ℤ) : ℚ) := by
    exact_mod_cast sub_pos.mpr (hx ha)
  have u := (div_le_div_iff₀ (posx _ ai) (posx _ aj)).mp s
  refine lt_of_le_of_ne (sub_nonneg.mpr ?_) nz.symm
  rw [mul_comm (x (π i) - x 0)]
  exact_mod_cast u

lemma interiorSign {p q r u v w : ℤ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (e : p * v = q * u + r * w) (same : sign u = sign w) : sign u = sign v := by
  unfold sign at *
  by_cases hu : 0 < u
  · have hw : 0 < w := of_decide_eq_true (same.symm.trans (decide_eq_true hu))
    have hv := pos_of_mul_pos_right ((show 0 < p * v by
      rw [e]; exact add_pos (mul_pos hq hu) (mul_pos hr hw)) : 0 < p * v) hp.le
    simp [hu, hv]
  · have hw : ¬0 < w := of_decide_eq_false (same.symm.trans (decide_eq_false hu))
    have hv : ¬0 < v := by
      intro hv
      exact (mul_pos hp hv).not_ge ((show p * v ≤ 0 by
        rw [e]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hu))
          (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hw))))
    simp [hu, hv]


lemma pattern (u v w z : Bool) (a : u = w → u = v) (b : v = z → v = w)
    (c : u = z → u = v) :
    (u = v ∧ v = w) ∨ (u = v ∧ w = z) ∨ (v = w ∧ w = z) := by
  revert a b c
  cases u <;> cases v <;> cases w <;> cases z <;> decide

lemma packet (x y : I → ℤ) (a b c d : I) (ab : 0 < det x y 0 a b)
    (ac : 0 < det x y 0 a c) (ad : 0 < det x y 0 a d)
    (bc : 0 < det x y 0 b c) (bd : 0 < det x y 0 b d) (cd : 0 < det x y 0 c d) :
    let f (i j k : I) := sign (det x y i j k)
    (f a b c = f a b d ∧ f a b d = f a c d) ∨
    (f a b c = f a b d ∧ f a c d = f b c d) ∨
    (f a b d = f a c d ∧ f a c d = f b c d) := by
  apply pattern
  · apply interiorSign ac ad ab
    unfold det; ring
  · apply interiorSign bd cd ad
    unfold det; ring
  · apply interiorSign bc bd ab
    unfold det; ring

lemma mulSign (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    sign (u * v) = !(sign u ^^ sign v) := by
  unfold sign
  rcases lt_or_gt_of_ne hu with a|a <;> rcases lt_or_gt_of_ne hv with b|b
  · simp [a.not_gt, b.not_gt, mul_pos_of_neg_of_neg a b]
  · simp [a.not_gt, b, (mul_neg_of_neg_of_pos a b).not_gt]
  · simp [a, b.not_gt, (mul_neg_of_pos_of_neg a b).not_gt]
  · simp [a, b, mul_pos a b]

lemma parity (u v w z : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) :
    (((sign u).xor (sign v)).xor (sign w)).xor (sign z) = false ↔
      0 < (u * v) * (w * z) := by
  have b (a b c d : Bool) :
      ((a.xor b).xor c).xor d = false ↔ (!( (!(a ^^ b)) ^^ (!(c ^^ d)) )) = true := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [b, ← mulSign _ _ hu hv, ← mulSign _ _ hw hz,
    ← mulSign _ _ (mul_ne_zero hu hv) (mul_ne_zero hw hz)]
  simp [sign]


/-- Insertion of the last element, then the third, then the second. -/
lemma unsort (P : I → I → I → I → Prop)
    (s1 : ∀ a b c d, P b a c d → P a b c d)
    (s2 : ∀ a b c d, P a c b d → P a b c d)
    (s3 : ∀ a b c d, P a b d c → P a b c d)
    (sorted : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → P a b c d) :
    ∀ a b c d, P a b c d := by
  have h3 (a b c d : I) (ab : a ≤ b) (bc : b ≤ c) : P a b c d := by
    rcases le_total c d with cd | dc
    · exact sorted a b c d ab bc cd
    apply s3
    rcases le_total b d with bd | db
    · exact sorted a b d c ab bd dc
    apply s2
    rcases le_total a d with ad | da
    · exact sorted a d b c ad db bc
    exact s1 _ _ _ _ (sorted d a b c da ab bc)
  have h2 (a b c d : I) (ab : a ≤ b) : P a b c d := by
    rcases le_total b c with bc | cb
    · exact h3 a b c d ab bc
    apply s2
    rcases le_total a c with ac | ca
    · exact h3 a c b d ac cb
    exact s1 _ _ _ _ (h3 c a b d ca ab)
  intro a b c d
  rcases le_total a b with ab | ba
  · exact h2 a b c d ab
  exact s1 _ _ _ _ (h2 b a c d ba)

def prod4 (x y : I → ℤ) (a b c d : I) :=
  (det x y a b c * det x y a b d) * (det x y a c d * det x y b c d)

/-- Every adjacent transposition reverses two triangle signs. -/
lemma transport (x y : I → ℤ) (π : Equiv.Perm I) (S : Finset I)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      0 < prod4 x y (π a) (π b) (π c) (π d)) :
    ∀ a ∈ S.map π.toEmbedding, ∀ b ∈ S.map π.toEmbedding, ∀ c ∈ S.map π.toEmbedding,
      ∀ d ∈ S.map π.toEmbedding, a < b → b < c → c < d → 0 < prod4 x y a b c d := by
  let P (a b c d : I) := a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      0 < prod4 x y (π a) (π b) (π c) (π d)
  have swap12 (i j k : I) : det x y i j k = -det x y j i k := by unfold det; ring
  have swap23 (i j k : I) : det x y i j k = -det x y i k j := by unfold det; ring
  have all : ∀ a b c d, P a b c d := by
    apply unsort
    · intro a b c d H ha hb hc hd ab ac ad bc bd cd
      rw [show prod4 x y (π a) (π b) (π c) (π d) = prod4 x y (π b) (π a) (π c) (π d) by
        unfold prod4; rw [swap12 (π a) (π b) (π c), swap12 (π a) (π b) (π d)]; ring]
      exact H hb ha hc hd ab.symm bc bd ac ad cd
    · intro a b c d H ha hb hc hd ab ac ad bc bd cd
      rw [show prod4 x y (π a) (π b) (π c) (π d) = prod4 x y (π a) (π c) (π b) (π d) by
        unfold prod4; rw [swap23 (π a) (π b) (π c), swap12 (π b) (π c) (π d)]; ring]
      exact H ha hc hb hd ac ab ad bc.symm cd bd
    · intro a b c d H ha hb hc hd ab ac ad bc bd cd
      rw [show prod4 x y (π a) (π b) (π c) (π d) = prod4 x y (π a) (π b) (π d) (π c) by
        unfold prod4; rw [swap23 (π a) (π c) (π d), swap23 (π b) (π c) (π d)]; ring]
      exact H ha hb hd hc ab ad ac bd bc cd.symm
    · intro a b c d ab bc cd ha hb hc hd nab _ _ nbc _ ncd
      exact h a ha b hb c hc d hd (lt_of_le_of_ne ab nab)
        (lt_of_le_of_ne bc nbc) (lt_of_le_of_ne cd ncd)
  intro a ha b hb c hc d hd ab bc cd
  obtain ⟨a, mema, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, memb, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨c, memc, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨d, memd, rfl⟩ := Finset.mem_map.mp hd
  exact all a b c d mema memb memc memd (ne_of_apply_ne π.toEmbedding ab.ne)
    (ne_of_apply_ne π.toEmbedding (ab.trans bc).ne) (ne_of_apply_ne π.toEmbedding ((ab.trans bc).trans cd).ne)
    (ne_of_apply_ne π.toEmbedding bc.ne) (ne_of_apply_ne π.toEmbedding (bc.trans cd).ne) (ne_of_apply_ne π.toEmbedding cd.ne)

end ApexOrder

open ApexOrder

theorem OMA.solution : OMA.R_mo_396018_R1_H3_R1.H1 := by
  intro o ho
  obtain ⟨x, y, hx, h⟩ := ho
  have hdet (a b c : I) (ab : a < b) (bc : b < c) : det x y a b c ≠ 0 :=
    (h a b c ab bc).1
  have color (a b c : I) (ab : a < b) (bc : b < c) :
      o a b c = ApexOrder.sign (det x y a b c) := (h a b c ab bc).2
  obtain ⟨π, z, rays⟩ := radial x y hx hdet
  let g (a b c : I) := ApexOrder.sign (det x y (π a) (π b) (π c))
  have apex (b c : I) (hb : 0 < b) (bc : b < c) : g 0 b c = true := by
    unfold g ApexOrder.sign
    rw [z]
    exact decide_eq_true (rays b c hb bc)
  refine ⟨g, π, ?_, apex, ?_⟩
  · intro a b c d ab bc cd
    have ac := ab.trans bc
    have bd := bc.trans cd
    rcases eq_or_lt_of_le (Fin.zero_le a) with rfl | ha
    · exact Or.inl ⟨(apex b c ab bc).trans (apex b d ab bd).symm,
        (apex b d ab bd).trans (apex c d ac cd).symm⟩
    have hb := ha.trans ab
    exact packet x y (π a) (π b) (π c) (π d) (rays a b ha ab) (rays a c ha ac)
      (rays a d ha (ac.trans cd)) (rays b c hb bc) (rays b d hb bd)
      (rays c d (hb.trans bc) cd)
  · intro S hg
    have nz (a b c : I) (ab : a < b) (bc : b < c) : det x y (π a) (π b) (π c) ≠ 0 :=
      nonzero x y hdet _ _ _ (π.injective.ne ab.ne)
        (π.injective.ne (ab.trans bc).ne) (π.injective.ne bc.ne)
    have hp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        0 < prod4 x y (π a) (π b) (π c) (π d) := by
      intro a ha b hb c hc d hd ab bc cd
      exact (parity _ _ _ _ (nz a b c ab bc) (nz a b d ab (bc.trans cd))
        (nz a c d (ab.trans bc) cd) (nz b c d bc cd)).mp (hg a ha b hb c hc d hd ab bc cd)
    intro a ha b hb c hc d hd ab bc cd

    rw [color a b c ab bc, color a b d ab (bc.trans cd),
      color a c d (ab.trans bc) cd, color b c d bc cd]
    exact (parity _ _ _ _ (hdet a b c ab bc) (hdet a b d ab (bc.trans cd))
      (hdet a c d (ab.trans bc) cd) (hdet b c d bc cd)).mpr
      (transport x y π S hp a ha b hb c hc d hd ab bc cd)
