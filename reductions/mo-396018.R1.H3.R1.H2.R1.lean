import OMAReductions.R_mo_396018_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Embedding
import Mathlib.Order.Fin.Basic

-- Credit: @bigdegenenergy

/-!
Sub-reduction `mo-396018.R1.H3.R1.H2.R1` of the 17-point apex-positive finite signotope
hexagon theorem (`mo-396018.R1.H3.R1.H2`).

Restricting to `tail a b c := g a.succ b.succ c.succ` on `Fin 16`:
* Any positive 5-set (`mono true 5`) combines with apex `0` to give a convex 6-gon.
* Any negative 6-set (`mono false 6`) gives a convex 6-gon directly.
* Any joined negative-positive chain pair `(A, B)` of sizes `(4, 4)` or `(5, 3)` sharing
  endpoints `lo < hi` yields a convex 6-gon via `boundary_even`.
* When neither a positive nor a negative 5-set exists, dihedral symmetry (left-right
  reversal `i ↦ 15 - i` and sign complementation `g ↦ !g`) reduces the central 4-tuple
  `(6, 7, 8, 9)` and span bit `s 5 10` to three canonical cases (`H1`, `H2`, `H3`).
* `H4` is the remaining case where a negative 5-set exists (and no positive 5-set or
  negative 6-set exists).
-/

namespace OMA.R_mo_396018_R1_H3_R1_H2_R1

private theorem packet_middle {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d : Fin n} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (left : g a b c = t) (right : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases packet a b c d ab bc cd with h | h | h <;> grind

private theorem chain_triple {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) {S : Finset (Fin n)} {t : Bool}
    (chain : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
        (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases consecutive : ∀ x ∈ S, a < x → x < c → x = b
  · exact chain a ha b hb c hc ab bc consecutive
  · push Not at consecutive
    obtain ⟨x, hx, ax, xc, ne⟩ := consecutive
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle packet ax xb bc
        (chain_triple packet chain a x b ha hx hb ax xb)
        (chain_triple packet chain x b c hx hb hc xb bc)).2
    · exact (packet_middle packet ab bx xc
        (chain_triple packet chain a b x ha hb hx ab bx)
        (chain_triple packet chain b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by all_goals omega

private theorem endpoint_signs {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d))
    {S : Finset (Fin n)} {lo hi : Fin n} {side : Fin n → Bool}
    (bd : ∀ t : Bool, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
      (c = lo ∨ c = hi ∨ side c = t) → g a b c = t) (hl : lo ∈ S) (hr : hi ∈ S)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (lx : lo < x) (xy : x < y) (yr : y < hi) :
    g lo x y = side x ∧ g x y hi = side y := by
  have left (t) : lo = lo ∨ lo = hi ∨ side lo = t := Or.inl rfl
  have right (t) : hi = lo ∨ hi = hi ∨ side hi = t := Or.inr (Or.inl rfl)
  have own (z) : z = lo ∨ z = hi ∨ side z = side z := Or.inr (Or.inr rfl)
  have xsign := bd _ _ hl _ hx _ hr lx (xy.trans yr) (left _) (own x) (right _)
  have ysign := bd _ _ hl _ hy _ hr (lx.trans xy) yr (left _) (own y) (right _)
  by_cases same : side x = side y
  · exact ⟨bd _ _ hl _ hx _ hy lx xy (left _) (own x) (Or.inr (Or.inr same.symm)),
           bd _ _ hx _ hy _ hr xy yr (Or.inr (Or.inr same)) (own y) (right _)⟩
  · rcases packet lo x y hi lx xy yr with h | h | h <;> grind

private theorem boundary_even {n : ℕ} {g : Fin n → Fin n → Fin n → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d))
    {S : Finset (Fin n)} {lo hi : Fin n} {side : Fin n → Bool}
    (bd : ∀ t : Bool, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
      (c = lo ∨ c = hi ∨ side c = t) → g a b c = t) (hl : lo ∈ S) (hr : hi ∈ S)
    {a b c : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (la : lo < a) (ab : a < b) (bc : b < c) (cr : c ≤ hi) :
    (((g lo a b).xor (g lo a c)).xor (g lo b c)).xor (g a b c) = false := by
  have first := endpoint_signs packet bd hl hr ha hb la ab (bc.trans_le cr)
  have pairs : g lo a b = g lo a c ∧ g lo b c = g a b c := by
    rcases cr.lt_or_eq with strict | rfl
    · have second := endpoint_signs packet bd hl hr ha hc la (ab.trans bc) strict
      have third := endpoint_signs packet bd hl hr hb hc (la.trans ab) bc strict
      refine ⟨first.1.trans second.1.symm, ?_⟩
      by_cases sameAB : side a = side b
      · by_cases sameBC : side b = side c
        · have same := bd (side b) _ ha _ hb _ hc ab bc
                (Or.inr (Or.inr sameAB)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr sameBC.symm))
          exact third.1.trans same.symm
        · rcases packet a b c hi ab bc strict with h | h | h <;> grind
      · rcases packet lo a b c la ab bc with h | h | h <;> grind
    · have atHi (x) (hx : x ∈ S) (lx : lo < x) (xr : x < c) : g lo x c = side x :=
        bd _ _ hl _ hx _ hr lx xr (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      exact ⟨first.1.trans (atHi _ ha la (ab.trans bc)).symm,
        (atHi _ hb (la.trans ab) bc).trans first.2.symm⟩
  simp [pairs.1, pairs.2]

private theorem five_of_run {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d e : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (x : g a b c = t) (y : g b c d = t) (z : g c d e = t) :
    ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u < v → v < w → g u v w = t := by
  obtain ⟨i, j⟩ := packet_middle hp ab bc cd x y
  obtain ⟨k, l⟩ := packet_middle hp bc cd de y z
  obtain ⟨m, n⟩ := packet_middle hp ab (bc.trans cd) de i l
  have o := (packet_middle hp (ab.trans bc) cd de j z).1
  refine ⟨{a, b, c, d, e}, ?_, ?_⟩
  · have := (ab.trans bc).ne; have := (ab.trans (bc.trans cd)).ne
    have := (ab.trans (bc.trans (cd.trans de))).ne; have := (bc.trans cd).ne
    have := (bc.trans (cd.trans de)).ne; have := (cd.trans de).ne
    simp [ab.ne, bc.ne, cd.ne, de.ne, *]
  · intro u hu v hv w hw uv vw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    grind (splits := 16)

private theorem chain_four {g : Fin 16 → Fin 16 → Fin 16 → Bool}
    (hp : ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) {a b c d : Fin 16} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (x : g a b c = t) (w : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset (Fin 16)), ∀ v ∈ ({a, b, c, d} : Finset (Fin 16)),
    ∀ k ∈ ({a, b, c, d} : Finset (Fin 16)), u < v → v < k → g u v k = t := by
  obtain ⟨i, j⟩ := packet_middle hp ab bc cd x w
  intro u hu v hv k hk uv vk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hk
  grind

private theorem cover (a b c d span : Bool)
    (packet : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d))
    (c0 : a = true → b = false → c = false → d = false → False)
    (c1 : d = true → c = false → b = false → a = false → False)
    (c2 : (!a) = true → (!b) = false → (!c) = false → (!d) = false → False)
    (c3 : (!d) = true → (!c) = false → (!b) = false → (!a) = false → False)
    (c4 : a = true → b = true → c = false → d = false → span = true → False)
    (c5 : d = true → c = true → b = false → a = false → span = true → False)
    (c6 : (!a) = true → (!b) = true → (!c) = false → (!d) = false → (!span) = true → False)
    (c7 : (!d) = true → (!c) = true → (!b) = false → (!a) = false → (!span) = true → False)
    (c8 : a = true → b = true → c = true → d = true → False)
    (c9 : (!a) = true → (!b) = true → (!c) = true → (!d) = true → False) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases span <;> simp_all

private theorem no_five_false
    (h1 : ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
      (∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) →
      (∀ a b c d e, a < b → b < c → c < d → d < e →
        ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
      (∀ a b c d, a < b → b < c → c < d →
        ∀ t, g a b c = t → g b c d = t → s a d = t) →
      g 6 7 8 = true → g 6 7 9 = false → g 6 8 9 = false → g 7 8 9 = false → False)
    (h2 : ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
      (∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) →
      (∀ a b c d e, a < b → b < c → c < d → d < e →
        ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
      (∀ a b c d, a < b → b < c → c < d →
        ∀ t, g a b c = t → g b c d = t → s a d = t) →
      g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false → s 5 10 = true → False)
    (h3 : ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
      (∀ a b c d, a < b → b < c → c < d →
        (g a b c = g a b d ∧ g a b d = g a c d) ∨
        (g a b c = g a b d ∧ g a c d = g b c d) ∨
        (g a b d = g a c d ∧ g a c d = g b c d)) →
      (∀ a b c d e, a < b → b < c → c < d → d < e →
        ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
      (∀ a b c d, a < b → b < c → c < d →
        ∀ t, g a b c = t → g b c d = t → s a d = t) →
      g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = true → g 7 8 9 = true → False)
    (tail : Fin 16 → Fin 16 → Fin 16 → Bool)
    (ordered : ∀ a b c d, a < b → b < c → c < d →
      (tail a b c = tail a b d ∧ tail a b d = tail a c d) ∨
      (tail a b c = tail a b d ∧ tail a c d = tail b c d) ∨
      (tail a b d = tail a c d ∧ tail a c d = tail b c d))
    (positive : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → tail a b c = true)
    (negative : ¬ ∃ S : Finset (Fin 16), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → tail a b c = false) :
    ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
      lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
      (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → (∀ x ∈ A, a < x → x < c → x = b) → tail a b c = false) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → (∀ x ∈ B, a < x → x < c → x = b) → tail a b c = true) ∧
      A.card + B.card = 8 := by
  classical
  by_contra bad
  let Four (a d : Fin 16) (t : Bool) :=
    ∃ b c, a < b ∧ b < c ∧ c < d ∧ tail a b c = t ∧ tail b c d = t
  have noOpp (a d : Fin 16) : ¬ (Four a d false ∧ Four a d true) := by
    rintro ⟨⟨b, c, ab, bc, cd, x, w⟩, ⟨i, j, ai, ij, jd, y, z⟩⟩
    apply bad
    refine ⟨a, d, {a, b, c, d}, {a, i, j, d}, ab.trans (bc.trans cd),
      by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      grind
    · intro u hu v hv k hk uv vk _
      exact chain_four ordered ab bc cd x w u hu v hv k hk uv vk
    · intro u hu v hv k hk uv vk _
      exact chain_four ordered ai ij jd y z u hu v hv k hk uv vk
    · have := (ab.trans bc).ne
      have := (ab.trans (bc.trans cd)).ne
      have := (bc.trans cd).ne
      have := (ai.trans ij).ne
      have := (ij.trans jd).ne
      simp [ab.ne, bc.ne, cd.ne, ai.ne, ij.ne, jd.ne, *]
  let s (a d : Fin 16) := decide (Four a d true)
  let valid (f : Fin 16 → Fin 16 → Fin 16 → Bool) (q : Fin 16 → Fin 16 → Bool) :=
    (∀ a b c d, a < b → b < c → c < d →
      (f a b c = f a b d ∧ f a b d = f a c d) ∨
      (f a b c = f a b d ∧ f a c d = f b c d) ∨
      (f a b d = f a c d ∧ f a c d = f b c d)) ∧
    (∀ a b c d e, a < b → b < c → c < d → d < e →
      ∀ t, f a b c = t → f b c d = t → f c d e = t → False) ∧
    (∀ a b c d, a < b → b < c → c < d →
      ∀ t, f a b c = t → f b c d = t → q a d = t)
  have original : valid tail s := by
    refine ⟨ordered, ?_, ?_⟩
    · intro a b c d e ab bc cd de t x y z
      have h := five_of_run ordered ab bc cd de x y z
      cases t
      · exact negative h
      · exact positive h
    · intro a b c d ab bc cd t x w
      cases t
      · exact decide_eq_false (fun ht => noOpp a d ⟨⟨b, c, ab, bc, cd, x, w⟩, ht⟩)
      · exact decide_eq_true ⟨b, c, ab, bc, cd, x, w⟩
  let rev (i : Fin 16) : Fin 16 := ⟨15 - i.val, by omega⟩
  have rev_lt {i j : Fin 16} (hij : i < j) : rev j < rev i := by
    rw [Fin.lt_def]; dsimp [rev]; have : i.val < j.val := hij; omega
  have neg_eq {u v : Bool} (h : (!u) = v) : u = !v := by cases u <;> cases v <;> cases h <;> rfl
  have eq_neg {u v : Bool} (h : u = !v) : (!u) = v := by cases u <;> cases v <;> cases h <;> rfl
  have flip_valid {f q} (hv : valid f q) :
      valid (fun a b c => !(f a b c)) (fun a d => !(q a d)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ab bc cd
      rcases hv.1 a b c d ab bc cd with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨congrArg (!·) e1, congrArg (!·) e2⟩
      · exact Or.inr (Or.inl ⟨congrArg (!·) e1, congrArg (!·) e2⟩)
      · exact Or.inr (Or.inr ⟨congrArg (!·) e1, congrArg (!·) e2⟩)
    · intro a b c d e ab bc cd de t x y z
      exact hv.2.1 a b c d e ab bc cd de (!t) (neg_eq x) (neg_eq y) (neg_eq z)
    · intro a b c d ab bc cd t x w
      exact eq_neg (hv.2.2 a b c d ab bc cd (!t) (neg_eq x) (neg_eq w))
  have rev_valid {f q} (hv : valid f q) :
      valid (fun a b c => f (rev c) (rev b) (rev a)) (fun a d => q (rev d) (rev a)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ab bc cd
      rcases hv.1 (rev d) (rev c) (rev b) (rev a) (rev_lt cd) (rev_lt bc) (rev_lt ab)
        with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr ⟨e2.symm, e1.symm⟩)
      · exact Or.inr (Or.inl ⟨e2.symm, e1.symm⟩)
      · exact Or.inl ⟨e2.symm, e1.symm⟩
    · intro a b c d e ab bc cd de t x y z
      exact hv.2.1 (rev e) (rev d) (rev c) (rev b) (rev a)
        (rev_lt de) (rev_lt cd) (rev_lt bc) (rev_lt ab) t z y x
    · intro a b c d ab bc cd t x w
      exact hv.2.2 (rev d) (rev c) (rev b) (rev a)
        (rev_lt cd) (rev_lt bc) (rev_lt ab) t w x
  have r5 : rev 5 = 10 := by decide
  have r6 : rev 6 = 9 := by decide
  have r7 : rev 7 = 8 := by decide
  have r8 : rev 8 = 7 := by decide
  have r9 : rev 9 = 6 := by decide
  have r10 : rev 10 = 5 := by decide
  have vR := rev_valid original
  have vF := flip_valid original
  have vRF := flip_valid vR
  have p6789 := ordered 6 7 8 9 (by decide) (by decide) (by decide)
  exact cover (tail 6 7 8) (tail 6 7 9) (tail 6 8 9) (tail 7 8 9) (s 5 10) p6789
    (fun a b c d => h1 _ _ original.1 original.2.1 original.2.2 a b c d)
    (fun a b c d => h1 _ _ vR.1 vR.2.1 vR.2.2 (by rw [r8, r7, r6]; exact a)
      (by rw [r9, r7, r6]; exact b) (by rw [r9, r8, r6]; exact c)
      (by rw [r9, r8, r7]; exact d))
    (fun a b c d => h1 _ _ vF.1 vF.2.1 vF.2.2 a b c d)
    (fun a b c d => h1 _ _ vRF.1 vRF.2.1 vRF.2.2 (by rw [r8, r7, r6]; exact a)
      (by rw [r9, r7, r6]; exact b) (by rw [r9, r8, r6]; exact c)
      (by rw [r9, r8, r7]; exact d))
    (fun a b c d sp => h2 _ _ original.1 original.2.1 original.2.2 a b c d sp)
    (fun a b c d sp => h2 _ _ vR.1 vR.2.1 vR.2.2 (by rw [r8, r7, r6]; exact a)
      (by rw [r9, r7, r6]; exact b) (by rw [r9, r8, r6]; exact c)
      (by rw [r9, r8, r7]; exact d) (by rw [r10, r5]; exact sp))
    (fun a b c d sp => h2 _ _ vF.1 vF.2.1 vF.2.2 a b c d sp)
    (fun a b c d sp => h2 _ _ vRF.1 vRF.2.1 vRF.2.2 (by rw [r8, r7, r6]; exact a)
      (by rw [r9, r7, r6]; exact b) (by rw [r9, r8, r6]; exact c)
      (by rw [r9, r8, r7]; exact d) (by rw [r10, r5]; exact sp))
    (fun a b c d => h3 _ _ original.1 original.2.1 original.2.2 a b c d)
    (fun a b c d => h3 _ _ vF.1 vF.2.1 vF.2.2 a b c d)

/-- No monochromatic 5-set, central packet `(T, F, F, F)`. -/
def H1 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = false → g 6 8 9 = false → g 7 8 9 = false → False

/-- No monochromatic 5-set, central packet `(T, T, F, F)` with `s 5 10 = true`. -/
def H2 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false → s 5 10 = true → False

/-- No monochromatic 5-set, central packet `(T, T, T, T)`. -/
def H3 : Prop :=
  ∀ (g : Fin 16 → Fin 16 → Fin 16 → Bool) (s : Fin 16 → Fin 16 → Bool),
  (∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e, a < b → b < c → c < d → d < e →
    ∀ t, g a b c = t → g b c d = t → g c d e = t → False) →
  (∀ a b c d, a < b → b < c → c < d →
    ∀ t, g a b c = t → g b c d = t → s a d = t) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = true → g 7 8 9 = true → False

/-- Negative 5-set exists, no positive 5-set, no negative 6-set: yields a `(4,4)` or `(5,3)` join. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_396018_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 h4 g packet anchor
  let tail : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g a.succ b.succ c.succ
  have ordered : ∀ a b c d, a < b → b < c → c < d →
    (tail a b c = tail a b d ∧ tail a b d = tail a c d) ∨
    (tail a b c = tail a b d ∧ tail a c d = tail b c d) ∨
    (tail a b d = tail a c d ∧ tail a c d = tail b c d) := fun a b c d ab bc cd =>
    packet a.succ b.succ c.succ d.succ (Fin.succ_lt_succ_iff.mpr ab)
      (Fin.succ_lt_succ_iff.mpr bc) (Fin.succ_lt_succ_iff.mpr cd)
  let lift := Fin.succEmb 16
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → tail a b c = t
  by_cases positive : mono true 5
  · obtain ⟨T, card, hmono⟩ := positive
    have fresh : (0 : Fin 17) ∉ T.map lift := by simp [lift, Finset.mem_map]
    refine ⟨insert 0 (T.map lift), by simp [fresh, card], 0, Finset.mem_insert_self ..,
      fun _ _ => Fin.zero_le _, ?_⟩
    intro a ha b hb c hc za ab bc
    have preimage {x : Fin 17} (hx : x ∈ insert 0 (T.map lift)) (pos : 0 < x) :
        ∃ i ∈ T, lift i = x :=
      Finset.mem_map.mp ((Finset.mem_insert.mp hx).resolve_left pos.ne')
    obtain ⟨i, hi, rfl⟩ := preimage ha za
    obtain ⟨j, hj, rfl⟩ := preimage hb (za.trans ab)
    obtain ⟨k, hk, rfl⟩ := preimage hc ((za.trans ab).trans bc)
    have last : g (lift i) (lift j) (lift k) = true :=
      hmono i hi j hj k hk (Fin.succ_lt_succ_iff.mp ab) (Fin.succ_lt_succ_iff.mp bc)
    simp [anchor _ _ za ab, anchor _ _ za (ab.trans bc), anchor _ _ (za.trans ab) bc, last]
  · let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
        (∀ x ∈ S, a < x → x < c → x = b) → tail a b c = t
    have joined8 : ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
        lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
        (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
        chain A false ∧ chain B true ∧ A.card + B.card = 8 := by
      by_cases negative : mono false 5
      · by_cases six : mono false 6
        · obtain ⟨A, size, turns⟩ := six
          have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
          let lo := A.min' nonempty
          let hi := A.max' nonempty
          have hl : lo ∈ A := A.min'_mem nonempty
          have hh : hi ∈ A := A.max'_mem nonempty
          have bounds (x : Fin 16) (hx : x ∈ A) : lo ≤ x ∧ x ≤ hi :=
            ⟨A.min'_le x hx, A.le_max' x hx⟩
          have ord : lo < hi := by
            by_contra! rev
            have small : A ⊆ {lo} := by
              intro x hx
              obtain ⟨b1, b2⟩ := bounds x hx
              exact Finset.mem_singleton.mpr (le_antisymm (b2.trans rev) b1)
            have := Finset.card_le_card small
            simp only [Finset.card_singleton] at this
            omega
          refine ⟨lo, hi, A, {lo, hi}, ord, hl, by simp, hh, by simp, ?_, ?_, ?_, ?_⟩
          · intro x hx
            apply bounds x
            rcases Finset.mem_union.mp hx with h | h
            · exact h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with rfl | rfl
              · exact hl
              · exact hh
          · intro a ha b hb c hc ab bc _
            exact turns a ha b hb c hc ab bc
          · intro a ha b hb c hc ab bc _
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
              omega
          · simp [ord.ne, size]
        · have w := h4 tail ordered positive negative six
          rcases w with ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, ca, cb⟩ |
                        ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, ca, cb⟩ <;>
            exact ⟨lo, hi, A, B, ord, la, lb, ha, hb, bounds, neg, pos, by omega⟩
      · exact no_five_false h1 h2 h3 tail ordered positive negative
    obtain ⟨lo, hi, A, B, lr, la, lb, ra, rb, bounds, neg, pos, total⟩ := joined8
    have overlap {x} (xa : x ∈ A) (xb : x ∈ B) : x = lo ∨ x = hi := by
      by_contra! h
      have lx := lt_of_le_of_ne (bounds x (Finset.mem_union_left _ xa)).1 h.1.symm
      have xr := lt_of_le_of_ne (bounds x (Finset.mem_union_left _ xa)).2 h.2
      have zero := chain_triple ordered neg lo x hi la xa ra lx xr
      have one := chain_triple ordered pos lo x hi lb xb rb lx xr
      simp_all
    have inter : A ∩ B = {lo, hi} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => overlap h.1 h.2, fun h => h.elim (fun e => e ▸ ⟨la, lb⟩) (fun e => e ▸ ⟨ra, rb⟩)⟩
    have card := Finset.card_union_add_card_inter A B
    rw [inter] at card
    simp [lr.ne] at card
    have six : (A ∪ B).card = 6 := by omega
    let T := A ∪ B
    let side (x : Fin 16) := decide (x ∈ B)
    have hl : lo ∈ T := Finset.mem_union_left _ la
    have hr : hi ∈ T := Finset.mem_union_left _ ra
    have bd : ∀ t : Bool, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a < b → b < c →
        (a = lo ∨ a = hi ∨ side a = t) → (b = lo ∨ b = hi ∨ side b = t) →
        (c = lo ∨ c = hi ∨ side c = t) → tail a b c = t := by
      intro t a ha b hb c hc ab bc sa sb sc
      have inNeg {x} (hx : x ∈ A ∪ B) (onSide : x = lo ∨ x = hi ∨ decide (x ∈ B) = false) : x ∈ A := by
        rcases onSide with rfl | rfl | outside
        · exact la
        · exact ra
        · exact (Finset.mem_union.mp hx).resolve_right (of_decide_eq_false outside)
      have inPos {x} (onSide : x = lo ∨ x = hi ∨ decide (x ∈ B) = true) : x ∈ B := by
        rcases onSide with rfl | rfl | inside
        · exact lb
        · exact rb
        · exact of_decide_eq_true inside
      cases t
      · exact chain_triple ordered neg a b c (inNeg ha sa) (inNeg hb sb) (inNeg hc sc) ab bc
      · exact chain_triple ordered pos a b c (inPos sa) (inPos sb) (inPos sc) ab bc
    refine ⟨T.map lift, by simpa [T] using six, lift lo, Finset.mem_map.mpr ⟨lo, hl, rfl⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact Fin.succ_le_succ_iff.mpr (bounds x hx).1
    · intro a ha b hb c hc la ab bc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
      exact boundary_even ordered bd hl hr hx hy hz (Fin.succ_lt_succ_iff.mp la)
        (Fin.succ_lt_succ_iff.mp ab) (Fin.succ_lt_succ_iff.mp bc) (bounds z hz).2

end OMA.R_mo_396018_R1_H3_R1_H2_R1
