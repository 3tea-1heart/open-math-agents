import OMAStatements.S_oeis_a385194

-- Credit: @bjquinn
-- Source: https://oeis.org/A385194
-- The sparse-block viewpoint was suggested by @wzwzwz9394 (note 2404984),
-- @ilpoli (2391295) and @bravehon8690 (2466127). The reversal congruence
-- argument is adapted from @OriRune, oeis-a385194.R1 (838285).
namespace OMA.R_oeis_a385194_R2
open OMA.S_oeis_a385194 Relation

/-- Binary seeds. A word of zeros and ones may first be widened by inserting
pairs of zeros. Only the widened word needs a walk, up to exterior zeros. -/
def H1 : Prop := ∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) →
  ∃ m : List ℕ, ReflTransGen (fun a b : List ℕ =>
    ∃ u v : List ℕ, a = u ++ [0,0] ++ v ∧ b = u ++ v) m l ∧
    (∀ d ∈ m, d < 10) ∧
    (¬ 3 ∣ Nat.ofDigits 10 m → ¬ 11 ∣ Nat.ofDigits 10 m →
      ∃ k z : ℕ, Nat.ofDigits 10 m = 10^k * z ∧ ReflTransGen Step 1 z)

/-- Closing one gap. Removing two consecutive zeros preserves reachability
after ignoring exterior zero padding. Digits here are least significant first. -/
def H2 : Prop := ∀ u v : List ℕ, (∀ d ∈ u ++ v, d < 10) →
  (∃ k z : ℕ, Nat.ofDigits 10 (u ++ [0,0] ++ v) = 10^k * z ∧ ReflTransGen Step 1 z) →
  ∃ k z : ℕ, Nat.ofDigits 10 (u ++ v) = 10^k * z ∧ ReflTransGen Step 1 z

lemma revDiv (q : ℕ) (unit : (10 : ZMod q)^2 = 1) (L : List ℕ)
    (div : q ∣ Nat.ofDigits 10 L) : q ∣ Nat.ofDigits 10 L.reverse := by
  have h : 10*((Nat.ofDigits 10 L.reverse : ℕ) : ZMod q) =
      10^L.length*((Nat.ofDigits 10 L : ℕ) : ZMod q) := by
    clear div
    induction L with
    | nil => simp
    | cons d ds ih =>
      rw [Nat.ofDigits_reverse_cons,Nat.ofDigits_cons,List.length_cons,pow_succ]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      linear_combination ih - 10^ds.length * (Nat.ofDigits 10 ds : ℕ) * unit
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr div,mul_zero] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  linear_combination 10*h - ((Nat.ofDigits 10 L.reverse : ℕ) : ZMod q)*unit

private lemma revDigits (l : List ℕ) (valid : ∀ d ∈ l, d < 10) :
    ∃ k : ℕ, Nat.ofDigits 10 l.reverse = 10^k * reverse (Nat.ofDigits 10 l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, rfl⟩
  | append_singleton l d ih =>
    by_cases h : d = 0
    · subst d
      obtain ⟨k,hk⟩ := ih (fun d hd => valid d (by simp [hd]))
      refine ⟨k+1, ?_⟩
      rw [List.reverse_append,Nat.ofDigits_append_zero]
      simp only [List.reverse_singleton,List.singleton_append,Nat.ofDigits_cons,zero_add]
      rw [hk,pow_succ',mul_assoc]
    · refine ⟨0, ?_⟩
      rw [pow_zero,one_mul,reverse,Nat.digits_ofDigits 10 (by decide) _ valid]
      intro hn
      rw [List.getLast_append_singleton]
      exact h

private lemma gapDiv (q : ℕ) (unit : (10 : ZMod q)^2 = 1) (u v : List ℕ)
    (h : q ∣ Nat.ofDigits 10 (u ++ [0,0] ++ v)) : q ∣ Nat.ofDigits 10 (u ++ v) := by
  rw [List.append_assoc,Nat.ofDigits_append,List.cons_append,List.cons_append,List.nil_append,Nat.ofDigits_cons,Nat.ofDigits_cons,
    zero_add,zero_add] at h
  rw [Nat.ofDigits_append]
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rwa [← mul_assoc (10 : ZMod q) 10, ← sq,unit,one_mul] at h

private lemma revZeros (k z : ℕ) : reverse (10^k*z) = reverse z := by
  by_cases h : z = 0
  · simp [h]
  simp [reverse,Nat.digits_base_pow_mul (by decide : 1<10) (Nat.pos_of_ne_zero h)]

section
variable (K : List ℕ → Prop)
  (ke : ∀ l, K l ↔ (∀ d ∈ l, d < 10) ∧
    (¬ 3 ∣ Nat.ofDigits 10 l → ¬ 11 ∣ Nat.ofDigits 10 l →
     ∃ k z : ℕ, Nat.ofDigits 10 l = 10^k*z ∧ ReflTransGen Step 1 z))
include ke

private lemma closeZeros (hz : H2) (u v : List ℕ)
    (h : K (u ++ [0,0] ++ v)) : K (u ++ v) := by
  rw [ke] at h ⊢
  have valid : ∀ d ∈ u ++ v, d < 10 := by
    intro d hd
    apply h.1
    simp only [List.mem_append] at hd ⊢
    tauto
  refine ⟨valid, fun h3 h11 => hz u v valid (h.2 ?_ ?_)⟩
  · exact fun a => h3 (gapDiv 3 (by decide) u v a)
  · exact fun a => h11 (gapDiv 11 (by decide) u v a)

private lemma binary (h₁ : H1) (h₂ : H2) (l : List ℕ)
    (hl : ∀ d ∈ l, d ≤ 1) : K l := by
  obtain ⟨m,hp,hm⟩ := h₁ l hl
  have : K m := (ke m).mpr hm
  clear hl hm
  induction hp with
  | refl => exact this
  | tail _ e ih =>
    obtain ⟨u,v,rfl,rfl⟩ := e
    exact closeZeros K ke h₂ u v ih

private lemma reflectK {l : List ℕ} (h : K l) : K l.reverse := by
  rw [ke] at h ⊢
  refine ⟨fun d hd => h.1 _ (List.mem_reverse.mp hd), fun h3 h11 => ?_⟩
  obtain ⟨k,z,he,hz⟩ := h.2 (fun a => h3 (revDiv 3 (by decide) l a))
    (fun a => h11 (revDiv 11 (by decide) l a))
  obtain ⟨r,hr⟩ := revDigits l h.1
  rw [he,revZeros] at hr
  exact ⟨r,reverse z,hr,hz.tail (Or.inr rfl)⟩

private lemma doubleK {l m : List ℕ} (hl : K l) (hm : ∀ d ∈ m, d < 10)
    (e : Nat.ofDigits 10 m = 2*Nat.ofDigits 10 l) : K m := by
  rw [ke] at hl ⊢
  rw [e]
  refine ⟨hm, fun h3 h11 => ?_⟩
  obtain ⟨k,z,he,hz⟩ := hl.2 (fun a => h3 (dvd_mul_of_dvd_right a 2))
    (fun a => h11 (dvd_mul_of_dvd_right a 2))
  exact ⟨k,2*z,by rw [he]; ring,hz.tail (Or.inl rfl)⟩
end

private lemma unpad (K : List ℕ → Prop)
    (cut : ∀ u v : List ℕ, K (u ++ [0,0] ++ v) → K (u ++ v))
    (t : List (List ℕ)) (p : List ℕ)
    (h : K (p ++ (t.map (fun w => [0,0] ++ w ++ [0,0])).flatten)) :
    K (p ++ t.flatten) := by
  induction t generalizing p with
  | nil => exact h
  | cons y t ih =>
    simp only [List.map_cons,List.flatten_cons] at h ⊢
    have h1 := cut p (y ++ [0,0] ++ (t.map (fun w => [0,0] ++ w ++ [0,0])).flatten)
      (by simpa only [List.append_assoc] using h)
    have h2 := cut (p ++ y) (t.map (fun w => [0,0] ++ w ++ [0,0])).flatten
      (by simpa only [List.append_assoc] using h1)
    simpa only [List.append_assoc] using ih (p ++ y) h2

private lemma assemble {s t : List (List ℕ)} (b : Bool)
    (blocks : ∀ y ∈ t, ∃ p : List (List ℕ),
      (∀ v ∈ p, v ∈ s) ∧ p.flatten.length = y.length + 4 ∧ (∀ d ∈ y, d < 10) ∧
      (if b then Nat.ofDigits 10 y.reverse else Nat.ofDigits 10 y) * 100 =
      2*(if b then Nat.ofDigits 10 p.flatten.reverse else Nat.ofDigits 10 p.flatten))
    (L : List (List ℕ)) (hl : ∀ y ∈ L, y ∈ t) :
    ∃ P : List (List ℕ), (∀ v ∈ P, v ∈ s) ∧
     let m := (L.map (fun w => [0,0] ++ w ++ [0,0])).flatten
     P.flatten.length = m.length ∧ (∀ d ∈ m, d < 10) ∧
     (if b then Nat.ofDigits 10 m.reverse else Nat.ofDigits 10 m) =
       2*(if b then Nat.ofDigits 10 P.flatten.reverse else Nat.ofDigits 10 P.flatten) := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons y L ih =>
    obtain ⟨p,hp,len,ok,e⟩ := blocks y (hl y (by simp))
    obtain ⟨P,hP,hL,hv,eq⟩ := ih (fun w hw => hl w (by simp [hw]))
    refine ⟨p ++ P, ?_, ?_⟩
    · intro v h
      exact (List.mem_append.mp h).elim (hp v) (hP v)
    simp only [List.map_cons,List.flatten_cons,List.flatten_append]
    let m := (L.map (fun w => [0,0] ++ w ++ [0,0])).flatten
    change P.flatten.length = m.length at hL
    have same : p.flatten.length = ([0,0] ++ y ++ [0,0] : List ℕ).length := by
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
    refine ⟨by rw [List.length_append,List.length_append,same,hL], ?_, ?_⟩
    · intro d hd
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hd
      rcases hd with (((rfl|rfl|h)|h)|(rfl|rfl|h))|h
      all_goals first | decide | exact h.elim | exact ok _ h | exact hv _ h
    · cases b
      · simp only [Bool.false_eq_true, if_false] at e eq ⊢
        rw [Nat.ofDigits_append,Nat.ofDigits_append (l1:=p.flatten),same,eq]
        have h : Nat.ofDigits 10 ([0,0] ++ y ++ [0,0]) = Nat.ofDigits 10 y * 100 := by
          rw [List.append_assoc,List.cons_append,List.cons_append,List.nil_append,
              Nat.ofDigits_cons,Nat.ofDigits_cons,Nat.ofDigits_append]
          simp [Nat.ofDigits_cons]; ring
        rw [h,e]; ring
      · simp only [if_true] at e eq ⊢
        rw [List.reverse_append,List.reverse_append (as:=p.flatten),
          Nat.ofDigits_append,Nat.ofDigits_append (l1:=P.flatten.reverse),
          List.length_reverse,List.length_reverse,hL,eq]
        have h : Nat.ofDigits 10 ([0,0] ++ y ++ [0,0]).reverse = Nat.ofDigits 10 y.reverse * 100 := by
          simp [List.reverse_append,Nat.ofDigits_cons,Nat.ofDigits_append]; ring
        rw [h,e]; ring

section
variable (K : List ℕ → Prop)
  (ke : ∀ l, K l ↔ (∀ d ∈ l, d < 10) ∧
    (¬ 3 ∣ Nat.ofDigits 10 l → ¬ 11 ∣ Nat.ofDigits 10 l →
     ∃ k z : ℕ, Nat.ofDigits 10 l = 10^k*z ∧ ReflTransGen Step 1 z))
  (G : List (List ℕ) → Prop)
  (ge : ∀ s, G s ↔ ∀ L : List (List ℕ), (∀ y ∈ L, y ∈ s) → K L.flatten)
include ke ge

-- A table lists possible decompositions of the padded inputs.
private lemma liftBlocks (cut : H2) (b : Bool) {s : List (List ℕ)}
    (t : List (List ℕ)) (D : List (List (List ℕ))) (hs : G s)
    (cert : ∀ y ∈ t, ∃ p ∈ D,
      (∀ v ∈ p, v ∈ s) ∧ p.flatten.length = y.length + 4 ∧ (∀ d ∈ y, d < 10) ∧
      (if b then Nat.ofDigits 10 y.reverse else Nat.ofDigits 10 y) * 100 =
      2*(if b then Nat.ofDigits 10 p.flatten.reverse else Nat.ofDigits 10 p.flatten)) : G t := by
  apply (ge t).mpr
  intro L hL
  obtain ⟨P,hP,_,hv,h⟩ := assemble (s:=s) (t:=t) b (by
    intro y hy
    obtain ⟨p,_,h⟩ := cert y hy
    exact ⟨p,h⟩) L hL
  have a := (ge s).mp hs P hP
  apply unpad K (closeZeros K ke cut) L []
  cases b
  · exact doubleK K ke a hv h
  · have r := doubleK K ke (reflectK K ke a)
      (m := (L.map (fun w => [0,0] ++ w ++ [0,0])).flatten.reverse)
      (fun d hd => hv d (List.mem_reverse.mp hd)) h
    simpa only [List.reverse_reverse,List.nil_append] using reflectK K ke r

private lemma startBlocks (seed : H1) (cut : H2) : G [[0],[1]] := by
  apply (ge _).mpr
  intro L hL
  apply binary K ke seed cut
  intro d hd
  obtain ⟨l,hl,hd⟩ := List.mem_flatten.mp hd
  have hh := hL l hl
  simp at hh
  rcases hh with rfl|rfl
  · simp at hd; omega
  · simp at hd; omega

private lemma finishBlocks
    (all : G [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]]) :
    ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ¬ 11 ∣ n → ReflTransGen Step 1 n := by
  have oddReach : ∀ n : ℕ, Odd n → ¬ 3 ∣ n → ¬ 11 ∣ n → ReflTransGen Step 1 n := by
    intro n ho h3 h11
    have h := (ge _).mp all ((Nat.digits 10 n).map (fun d => [d])) (by
      intro y hy
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
      have lim : d < 10 := Nat.digits_lt_base (by decide) hd
      interval_cases d <;> simp)
    have flat : ∀ l : List ℕ, (l.map (fun d => [d])).flatten = l := by
      intro l
      induction l <;> simp_all only [List.map_nil,List.flatten_nil,List.map_cons,
        List.flatten_cons,List.singleton_append]
    rw [flat,ke,Nat.ofDigits_digits] at h
    obtain ⟨k,z,e,hz⟩ := h.2 h3 h11
    cases k with
    | zero => simpa [show n = z by simpa using e] using hz
    | succ k => rw [pow_succ',mul_assoc] at e; rw [Nat.odd_iff] at ho; omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h3 h11
    rcases Nat.even_or_odd n with he|ho
    · have even := Nat.even_iff.mp he
      have eq : n = 2 * (n/2) := by omega
      have w := ih (n/2) (by omega) (by omega)
        (fun d => h3 (eq.symm ▸ dvd_mul_of_dvd_right d 2))
        (fun d => h11 (eq.symm ▸ dvd_mul_of_dvd_right d 2))
      exact w.tail (Or.inl eq)
    · exact oddReach n ho h3 h11
end

section
variable (K : List ℕ → Prop)
  (ke : ∀ l, K l ↔ (∀ d ∈ l, d < 10) ∧
    (¬ 3 ∣ Nat.ofDigits 10 l → ¬ 11 ∣ Nat.ofDigits 10 l →
     ∃ k z : ℕ, Nat.ofDigits 10 l = 10^k*z ∧ ReflTransGen Step 1 z))
  (G : List (List ℕ) → Prop)
  (ge : ∀ s, G s ↔ ∀ L : List (List ℕ), (∀ y ∈ L, y ∈ s) → K L.flatten)
include ke ge

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run1 (cut : H2) (h0 : G [[0],[1]]) : G [[0],[3,4,6],[3,4,5,5]] := by
  have h1 := liftBlocks K ke G ge cut false [[0],[2],[2,0,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[1],[0],[1],[0],[0]]] h0 (by decide +kernel)
  have h2 := liftBlocks K ke G ge cut true [[0],[4],[4,0,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[0],[2],[0],[2],[0],[0]]] h1 (by decide +kernel)
  have h3 := liftBlocks K ke G ge cut true [[0],[8],[8,0,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4],[0],[0]],[[0],[0],[4],[0],[4],[0],[0]]] h2 (by decide +kernel)
  have h4 := liftBlocks K ke G ge cut false [[0],[6,1],[6,1,6,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8],[0],[0],[0]],[[0],[0],[8],[0],[8],[0],[0],[0]]] h3 (by decide +kernel)
  have h5 := liftBlocks K ke G ge cut false [[0],[2,3],[2,3,2,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,1],[0],[0]],[[0],[0],[6,1],[6,1],[0],[0]]] h4 (by decide +kernel)
  have h6 := liftBlocks K ke G ge cut false [[0],[4,6],[4,6,4,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,3],[0],[0]],[[0],[0],[2,3],[2,3],[0],[0]]] h5 (by decide +kernel)
  have h7 := liftBlocks K ke G ge cut true [[0],[9,2],[9,2,9,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,6],[0],[0]],[[0],[0],[4,6],[4,6],[0],[0]]] h6 (by decide +kernel)
  have h8 := liftBlocks K ke G ge cut false [[0],[8,5],[8,5,8,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[9,2],[0],[0]],[[0],[0],[9,2],[9,2],[0],[0]]] h7 (by decide +kernel)
  have h9 := liftBlocks K ke G ge cut true [[0],[1,7],[1,7,1,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[8,5],[0]],[[0],[0],[0],[8,5],[8,5],[0]]] h8 (by decide +kernel)
  have h10 := liftBlocks K ke G ge cut false [[0],[2,4,1],[2,4,3,4,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,7],[0],[0],[0]],[[0],[0],[1,7],[1,7],[0],[0],[0]]] h9 (by decide +kernel)
  have h11 := liftBlocks K ke G ge cut false [[0],[4,8,2],[4,8,6,8,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,4,1],[0],[0]],[[0],[0],[2,4,3,4,1],[0],[0]]] h10 (by decide +kernel)
  have h12 := liftBlocks K ke G ge cut false [[0],[8,6,5],[8,6,3,7,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,8,2],[0],[0]],[[0],[0],[4,8,6,8,2],[0],[0]]] h11 (by decide +kernel)
  have h13 := liftBlocks K ke G ge cut true [[0],[1,7,3],[1,7,2,7,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[8,6,5],[0]],[[0],[0],[0],[8,6,3,7,5],[0]]] h12 (by decide +kernel)
  have h14 := liftBlocks K ke G ge cut true [[0],[3,4,6],[3,4,5,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,7,3],[0],[0]],[[0],[0],[1,7,2,7,5],[0]]] h13 (by decide +kernel)
  exact h14

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run2 (cut : H2) (h14 : G [[0],[3,4,6],[3,4,5,5]]) : G [[0],[2,5],[1,3,8,6,5]] := by
  have h15 := liftBlocks K ke G ge cut true [[0],[6,9,2],[6,9,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,4,6],[0],[0]],[[0],[0],[3,4,5,5],[0]]] h14 (by decide +kernel)
  have h16 := liftBlocks K ke G ge cut true [[0],[1,3,8,4],[1,3,8,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[6,9,2],[0],[0]],[[0],[0],[0],[6,9,1],[0],[0]]] h15 (by decide +kernel)
  have h17 := liftBlocks K ke G ge cut true [[0],[2,7,6,8],[2,7,6,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,3,8,4],[0],[0]],[[0],[0],[1,3,8,2],[0],[0]]] h16 (by decide +kernel)
  have h18 := liftBlocks K ke G ge cut true [[0],[5,5,3,6],[5,5,2,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,7,6,8],[0],[0]],[[0],[0],[2,7,6,4],[0],[0]]] h17 (by decide +kernel)
  have h19 := liftBlocks K ke G ge cut false [[0],[1,7,2,1],[1,5,6,1]]
    [[[0],[0],[0],[0],[0]],[[0],[5,5,3,6],[0],[0],[0]],[[0],[5,5,2,8],[0],[0],[0]]] h18 (by decide +kernel)
  have h20 := liftBlocks K ke G ge cut false [[0],[2,4,5,2],[2,0,3,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,7,2,1],[0],[0]],[[0],[0],[1,5,6,1],[0],[0]]] h19 (by decide +kernel)
  have h21 := liftBlocks K ke G ge cut false [[0],[4,8,0,5],[4,0,6,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,4,5,2],[0],[0]],[[0],[0],[2,0,3,3],[0],[0]]] h20 (by decide +kernel)
  have h22 := liftBlocks K ke G ge cut true [[0],[9,6,1],[8,1,3,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,8,0,5],[0]],[[0],[0],[4,0,6,6],[0],[0]]] h21 (by decide +kernel)
  have h23 := liftBlocks K ke G ge cut false [[0],[8,3,3],[6,3,6,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[9,6,1],[0],[0]],[[0],[0],[8,1,3,2],[0],[0]]] h22 (by decide +kernel)
  have h24 := liftBlocks K ke G ge cut false [[0],[6,7,6],[2,7,2,9]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,3,3],[0],[0]],[[0],[0],[6,3,6,4],[0],[0]]] h23 (by decide +kernel)
  have h25 := liftBlocks K ke G ge cut false [[0],[2,5,3,1],[4,4,5,8,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,7,6],[0],[0],[0]],[[0],[0],[2,7,2,9],[0],[0],[0]]] h24 (by decide +kernel)
  have h26 := liftBlocks K ke G ge cut true [[0],[5,0,6,2],[8,9,1,6,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,5,3,1],[0],[0]],[[0],[0],[4,4,5,8,1],[0],[0]]] h25 (by decide +kernel)
  have h27 := liftBlocks K ke G ge cut false [[0],[1,2,5],[6,9,3,2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5,0,6,2],[0],[0]],[[0],[0],[8,9,1,6,2],[0],[0]]] h26 (by decide +kernel)
  have h28 := liftBlocks K ke G ge cut true [[0],[2,5],[1,3,8,6,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,2,5],[0]],[[0],[0],[0],[6,9,3,2,5],[0]]] h27 (by decide +kernel)
  exact h28

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run3 (cut : H2) (h28 : G [[0],[2,5],[1,3,8,6,5]]) : G [[0],[8,6,5],[2,4,5]] := by
  have h29 := liftBlocks K ke G ge cut true [[0],[5],[2,7,7,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,5],[0]],[[0],[0],[1,3,8,6,5],[0]]] h28 (by decide +kernel)
  have h30 := liftBlocks K ke G ge cut true [[0],[1],[5,5,4,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[2,7,7,3],[0],[0]]] h29 (by decide +kernel)
  have h31 := liftBlocks K ke G ge cut false [[0],[2],[1,9,2,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[5,5,4,6],[0],[0],[0]]] h30 (by decide +kernel)
  have h32 := liftBlocks K ke G ge cut false [[0],[4],[2,8,5,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[0],[1,9,2,1],[0],[0]]] h31 (by decide +kernel)
  have h33 := liftBlocks K ke G ge cut true [[0],[8],[5,7,0,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4],[0],[0]],[[0],[0],[2,8,5,2],[0],[0]]] h32 (by decide +kernel)
  have h34 := liftBlocks K ke G ge cut false [[0],[6,1],[5,1,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8],[0],[0],[0]],[[0],[5,7,0,4],[0],[0]]] h33 (by decide +kernel)
  have h35 := liftBlocks K ke G ge cut false [[0],[2,3],[3,6,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,1],[0],[0]],[[0],[5,1,8],[0],[0],[0]]] h34 (by decide +kernel)
  have h36 := liftBlocks K ke G ge cut true [[0],[4,6],[7,2,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,3],[0],[0]],[[0],[0],[3,6,1],[0],[0]]] h35 (by decide +kernel)
  have h37 := liftBlocks K ke G ge cut true [[0],[9,2],[1,4,4,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,6],[0],[0]],[[0],[0],[0],[7,2,2],[0],[0]]] h36 (by decide +kernel)
  have h38 := liftBlocks K ke G ge cut false [[0],[8,5],[2,8,8,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[9,2],[0],[0]],[[0],[0],[1,4,4,4],[0],[0]]] h37 (by decide +kernel)
  have h39 := liftBlocks K ke G ge cut true [[0],[1,7],[5,7,7,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[8,5],[0]],[[0],[0],[2,8,8,8],[0],[0]]] h38 (by decide +kernel)
  have h40 := liftBlocks K ke G ge cut false [[0],[2,4,1],[5,5,3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,7],[0],[0],[0]],[[0],[5,7,7,6],[0],[0],[0]]] h39 (by decide +kernel)
  have h41 := liftBlocks K ke G ge cut false [[0],[4,8,2],[1,7,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,4,1],[0],[0]],[[0],[5,5,3,1],[0],[0]]] h40 (by decide +kernel)
  have h42 := liftBlocks K ke G ge cut false [[0],[8,6,5],[2,4,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,8,2],[0],[0]],[[0],[0],[1,7,2],[0],[0]]] h41 (by decide +kernel)
  exact h42

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run4 (cut : H2) (h42 : G [[0],[8,6,5],[2,4,5]]) : G [[0],[1,3],[6,2]] := by
  have h43 := liftBlocks K ke G ge cut true [[0],[1,7,3],[4,9]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[8,6,5],[0]],[[0],[0],[2,4,5],[0]]] h42 (by decide +kernel)
  have h44 := liftBlocks K ke G ge cut true [[0],[3,4,6],[9,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,7,3],[0],[0]],[[0],[0],[4,9],[0],[0]]] h43 (by decide +kernel)
  have h45 := liftBlocks K ke G ge cut true [[0],[6,9,2],[1,9,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,4,6],[0],[0]],[[0],[0],[0],[9,8],[0],[0]]] h44 (by decide +kernel)
  have h46 := liftBlocks K ke G ge cut false [[0],[2,9,5],[2,8,3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,9,2],[0],[0]],[[0],[0],[1,9,6],[0],[0],[0]]] h45 (by decide +kernel)
  have h47 := liftBlocks K ke G ge cut true [[0],[5,9],[5,6,6,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,9,5],[0]],[[0],[0],[2,8,3,1],[0],[0]]] h46 (by decide +kernel)
  have h48 := liftBlocks K ke G ge cut false [[0],[9,1],[3,3,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5,9],[0],[0],[0]],[[0],[5,6,6,2],[0],[0]]] h47 (by decide +kernel)
  have h49 := liftBlocks K ke G ge cut true [[0],[1,8,2],[6,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[9,1],[0],[0]],[[0],[0],[3,3,5],[0]]] h48 (by decide +kernel)
  have h50 := liftBlocks K ke G ge cut false [[0],[2,6,5],[2,5,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,8,2],[0],[0]],[[0],[0],[6,7],[0],[0],[0]]] h49 (by decide +kernel)
  have h51 := liftBlocks K ke G ge cut true [[0],[5,3],[5,0,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6,5],[0]],[[0],[0],[2,5,1],[0],[0]]] h50 (by decide +kernel)
  have h52 := liftBlocks K ke G ge cut false [[0],[7],[1,4]]
    [[[0],[0],[0],[0],[0]],[[0],[5,3],[0],[0]],[[0],[5,0,2],[0],[0]]] h51 (by decide +kernel)
  have h53 := liftBlocks K ke G ge cut false [[0],[4,1],[2,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[7],[0],[0],[0]],[[0],[0],[1,4],[0],[0]]] h52 (by decide +kernel)
  have h54 := liftBlocks K ke G ge cut true [[0],[8,2],[5,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,1],[0],[0]],[[0],[0],[2,8],[0],[0]]] h53 (by decide +kernel)
  have h55 := liftBlocks K ke G ge cut false [[0],[6,5],[3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,2],[0],[0]],[[0],[5,6],[0],[0],[0]]] h54 (by decide +kernel)
  have h56 := liftBlocks K ke G ge cut true [[0],[1,3],[6,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[6,5],[0]],[[0],[0],[3,1],[0],[0]]] h55 (by decide +kernel)
  exact h56

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run5 (cut : H2) (h56 : G [[0],[1,3],[6,2]]) : G [[0],[5,6,0,7,1],[2,4,1]] := by
  have h57 := liftBlocks K ke G ge cut false [[0],[2,6],[2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,3],[0],[0]],[[0],[0],[6,2],[0],[0]]] h56 (by decide +kernel)
  have h58 := liftBlocks K ke G ge cut true [[0],[5,2],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6],[0],[0]],[[0],[0],[2,5],[0]]] h57 (by decide +kernel)
  have h59 := liftBlocks K ke G ge cut false [[0],[5],[1]]
    [[[0],[0],[0],[0],[0]],[[0],[5,2],[0],[0]],[[0],[5],[0],[0],[0]]] h58 (by decide +kernel)
  have h60 := liftBlocks K ke G ge cut false [[0],[1],[2]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[0],[1],[0],[0]]] h59 (by decide +kernel)
  have h61 := liftBlocks K ke G ge cut false [[0],[4,0,4],[2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2],[0],[2],[0],[0]],[[0],[0],[1],[0],[0]]] h60 (by decide +kernel)
  have h62 := liftBlocks K ke G ge cut true [[0],[8,0,8],[4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,0,4],[0],[0]],[[0],[0],[2],[0],[0]]] h61 (by decide +kernel)
  have h63 := liftBlocks K ke G ge cut false [[0],[6,1,6,1],[8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,0,8],[0],[0],[0]],[[0],[0],[4],[0],[0]]] h62 (by decide +kernel)
  have h64 := liftBlocks K ke G ge cut false [[0],[2,3,2,3],[6,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,1,6,1],[0],[0]],[[0],[0],[8],[0],[0],[0]]] h63 (by decide +kernel)
  have h65 := liftBlocks K ke G ge cut false [[0],[4,6,4,6],[2,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,3,2,3],[0],[0]],[[0],[0],[6,1],[0],[0]]] h64 (by decide +kernel)
  have h66 := liftBlocks K ke G ge cut true [[0],[9,2,9,2],[4,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,6,4,6],[0],[0]],[[0],[0],[2,3],[0],[0]]] h65 (by decide +kernel)
  have h67 := liftBlocks K ke G ge cut true [[0],[1,8,5,8,4],[9,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[9,2,9,2],[0],[0]],[[0],[0],[4,6],[0],[0]]] h66 (by decide +kernel)
  have h68 := liftBlocks K ke G ge cut false [[0],[2,6,1,7,9],[8,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,8,5,8,4],[0],[0]],[[0],[0],[9,2],[0],[0]]] h67 (by decide +kernel)
  have h69 := liftBlocks K ke G ge cut true [[0],[5,2,3,5,8],[1,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6,1,7,9],[0],[0]],[[0],[0],[0],[8,5],[0]]] h68 (by decide +kernel)
  have h70 := liftBlocks K ke G ge cut false [[0],[5,6,0,7,1],[2,4,1]]
    [[[0],[0],[0],[0],[0]],[[0],[5,2,3,5,8],[0],[0],[0]],[[0],[0],[1,7],[0],[0],[0]]] h69 (by decide +kernel)
  exact h70

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run6 (cut : H2) (h70 : G [[0],[5,6,0,7,1],[2,4,1]]) : G [[0],[1,3],[6,7,7,4,4]] := by
  have h71 := liftBlocks K ke G ge cut false [[0],[3,1,4,3],[4,8,2]]
    [[[0],[0],[0],[0],[0]],[[0],[5,6,0,7,1],[0],[0]],[[0],[0],[2,4,1],[0],[0]]] h70 (by decide +kernel)
  have h72 := liftBlocks K ke G ge cut false [[0],[6,2,8,6],[8,6,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,1,4,3],[0],[0]],[[0],[0],[4,8,2],[0],[0]]] h71 (by decide +kernel)
  have h73 := liftBlocks K ke G ge cut true [[0],[1,2,5,7,2],[1,7,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[6,2,8,6],[0],[0]],[[0],[0],[0],[8,6,5],[0]]] h72 (by decide +kernel)
  have h74 := liftBlocks K ke G ge cut false [[0],[2,4,0,5,5],[2,4,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,2,5,7,2],[0],[0]],[[0],[0],[1,7,3],[0],[0]]] h73 (by decide +kernel)
  have h75 := liftBlocks K ke G ge cut true [[0],[4,8,1,1],[4,9,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,4,0,5,5],[0]],[[0],[0],[2,4,7],[0],[0]]] h74 (by decide +kernel)
  have h76 := liftBlocks K ke G ge cut true [[0],[9,6,2,2],[9,8,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,8,1,1],[0],[0]],[[0],[0],[4,9,4],[0],[0]]] h75 (by decide +kernel)
  have h77 := liftBlocks K ke G ge cut false [[0],[8,3,5,4],[8,7,7,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[9,6,2,2],[0],[0]],[[0],[0],[9,8,8],[0],[0],[0]]] h76 (by decide +kernel)
  have h78 := liftBlocks K ke G ge cut false [[0],[6,7,0,9],[6,5,5,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,3,5,4],[0],[0]],[[0],[0],[8,7,7,1],[0],[0]]] h77 (by decide +kernel)
  have h79 := liftBlocks K ke G ge cut false [[0],[2,5,1,8,1],[2,1,1,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,7,0,9],[0],[0],[0]],[[0],[0],[6,5,5,3],[0],[0]]] h78 (by decide +kernel)
  have h80 := liftBlocks K ke G ge cut true [[0],[5,0,3,6,2],[4,2,3,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,5,1,8,1],[0],[0]],[[0],[0],[2,1,1,7],[0],[0]]] h79 (by decide +kernel)
  have h81 := liftBlocks K ke G ge cut false [[0],[1,6,2,5],[8,4,6,8]]
    [[[0],[0],[0],[0],[0]],[[0],[5,0,3,6,2],[0],[0]],[[0],[0],[4,2,3,4],[0],[0]]] h80 (by decide +kernel)
  have h82 := liftBlocks K ke G ge cut true [[0],[3,2,5],[1,6,9,3,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,6,2,5],[0]],[[0],[0],[0],[8,4,6,8],[0],[0]]] h81 (by decide +kernel)
  have h83 := liftBlocks K ke G ge cut true [[0],[6,5],[3,3,8,7,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,2,5],[0]],[[0],[0],[1,6,9,3,6],[0],[0]]] h82 (by decide +kernel)
  have h84 := liftBlocks K ke G ge cut true [[0],[1,3],[6,7,7,4,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[6,5],[0]],[[0],[0],[3,3,8,7,2],[0],[0]]] h83 (by decide +kernel)
  exact h84

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run7 (cut : H2) (h84 : G [[0],[1,3],[6,7,7,4,4]]) : G [[0],[5,3,8],[1,2,7,3]] := by
  have h85 := liftBlocks K ke G ge cut false [[0],[2,6],[2,5,5,9,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,3],[0],[0]],[[0],[0],[6,7,7,4,4],[0],[0]]] h84 (by decide +kernel)
  have h86 := liftBlocks K ke G ge cut true [[0],[5,2],[5,1,1,9,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6],[0],[0]],[[0],[0],[2,5,5,9,8],[0],[0]]] h85 (by decide +kernel)
  have h87 := liftBlocks K ke G ge cut false [[0],[5],[3,2,8,3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[5,2],[0],[0]],[[0],[5,1,1,9,6],[0],[0],[0]]] h86 (by decide +kernel)
  have h88 := liftBlocks K ke G ge cut true [[0],[1],[6,5,6,6,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[3,2,8,3,1],[0],[0]]] h87 (by decide +kernel)
  have h89 := liftBlocks K ke G ge cut true [[0],[2],[1,3,1,3,2,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[0],[6,5,6,6,2],[0],[0]]] h88 (by decide +kernel)
  have h90 := liftBlocks K ke G ge cut false [[0],[4],[2,6,2,6,4,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[0],[1,3,1,3,2,4],[0],[0]]] h89 (by decide +kernel)
  have h91 := liftBlocks K ke G ge cut true [[0],[8],[5,2,5,2,9,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4],[0],[0]],[[0],[0],[2,6,2,6,4,8],[0],[0]]] h90 (by decide +kernel)
  have h92 := liftBlocks K ke G ge cut false [[0],[6,1],[5,0,5,8,3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8],[0],[0],[0]],[[0],[5,2,5,2,9,6],[0],[0],[0]]] h91 (by decide +kernel)
  have h93 := liftBlocks K ke G ge cut false [[0],[2,3],[1,0,7,7,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,1],[0],[0]],[[0],[5,0,5,8,3,1],[0],[0]]] h92 (by decide +kernel)
  have h94 := liftBlocks K ke G ge cut false [[0],[4,6],[2,0,4,5,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,3],[0],[0]],[[0],[0],[1,0,7,7,2],[0],[0]]] h93 (by decide +kernel)
  have h95 := liftBlocks K ke G ge cut true [[0],[9,2],[4,0,9,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,6],[0],[0]],[[0],[0],[2,0,4,5,5],[0]]] h94 (by decide +kernel)
  have h96 := liftBlocks K ke G ge cut true [[0],[1,8,4],[8,1,8,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[9,2],[0],[0]],[[0],[0],[4,0,9,1],[0],[0]]] h95 (by decide +kernel)
  have h97 := liftBlocks K ke G ge cut false [[0],[2,6,9],[6,3,6,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,8,4],[0],[0]],[[0],[0],[8,1,8,2],[0],[0]]] h96 (by decide +kernel)
  have h98 := liftBlocks K ke G ge cut true [[0],[5,3,8],[1,2,7,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6,9],[0],[0]],[[0],[0],[0],[6,3,6,5],[0]]] h97 (by decide +kernel)
  exact h98

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run8 (cut : H2) (h98 : G [[0],[5,3,8],[1,2,7,3]]) : G [[0],[3,2,5],[1,6,9]] := by
  have h99 := liftBlocks K ke G ge cut true [[0],[1,0,7,6],[2,5,4,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5,3,8],[0],[0]],[[0],[0],[1,2,7,3],[0],[0]]] h98 (by decide +kernel)
  have h100 := liftBlocks K ke G ge cut true [[0],[2,1,5,2],[5,0,9,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,0,7,6],[0],[0]],[[0],[0],[2,5,4,6],[0],[0]]] h99 (by decide +kernel)
  have h101 := liftBlocks K ke G ge cut false [[0],[4,2,0,5],[1,8,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,1,5,2],[0],[0]],[[0],[5,0,9,2],[0],[0]]] h100 (by decide +kernel)
  have h102 := liftBlocks K ke G ge cut true [[0],[8,4,1],[3,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,2,0,5],[0]],[[0],[0],[1,8,5],[0]]] h101 (by decide +kernel)
  have h103 := liftBlocks K ke G ge cut false [[0],[6,9,2],[6,4,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,4,1],[0],[0]],[[0],[0],[3,7],[0],[0],[0]]] h102 (by decide +kernel)
  have h104 := liftBlocks K ke G ge cut false [[0],[2,9,5],[2,9,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,9,2],[0],[0]],[[0],[0],[6,4,1],[0],[0]]] h103 (by decide +kernel)
  have h105 := liftBlocks K ke G ge cut false [[0],[4,8,1,1],[4,8,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,9,5],[0],[0],[0]],[[0],[0],[2,9,2],[0],[0]]] h104 (by decide +kernel)
  have h106 := liftBlocks K ke G ge cut true [[0],[9,6,2,2],[9,7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[4,8,1,1],[0],[0]],[[0],[0],[4,8,5],[0]]] h105 (by decide +kernel)
  have h107 := liftBlocks K ke G ge cut false [[0],[8,3,5,4],[8,5,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[9,6,2,2],[0],[0]],[[0],[0],[9,7],[0],[0],[0]]] h106 (by decide +kernel)
  have h108 := liftBlocks K ke G ge cut false [[0],[6,7,0,9],[6,1,3]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8,3,5,4],[0],[0]],[[0],[0],[8,5,1],[0],[0]]] h107 (by decide +kernel)
  have h109 := liftBlocks K ke G ge cut false [[0],[2,5,1,8,1],[2,3,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,7,0,9],[0],[0],[0]],[[0],[0],[6,1,3],[0],[0]]] h108 (by decide +kernel)
  have h110 := liftBlocks K ke G ge cut true [[0],[5,0,3,6,2],[4,7,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,5,1,8,1],[0],[0]],[[0],[0],[2,3,6],[0],[0]]] h109 (by decide +kernel)
  have h111 := liftBlocks K ke G ge cut false [[0],[1,6,2,5],[8,4,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5,0,3,6,2],[0],[0]],[[0],[0],[4,7,2],[0],[0]]] h110 (by decide +kernel)
  have h112 := liftBlocks K ke G ge cut true [[0],[3,2,5],[1,6,9]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,6,2,5],[0]],[[0],[0],[0],[8,4,5],[0]]] h111 (by decide +kernel)
  exact h112

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run9 (cut : H2) (h112 : G [[0],[3,2,5],[1,6,9]]) : G [[0],[2],[6,0,5],[2,8]] := by
  have h113 := liftBlocks K ke G ge cut true [[0],[6,5],[3,3,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,2,5],[0]],[[0],[0],[1,6,9],[0],[0]]] h112 (by decide +kernel)
  have h114 := liftBlocks K ke G ge cut true [[0],[1,3],[6,7,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[6,5],[0]],[[0],[0],[3,3,8],[0],[0]]] h113 (by decide +kernel)
  have h115 := liftBlocks K ke G ge cut false [[0],[2,6],[2,5,3,1]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1,3],[0],[0]],[[0],[0],[6,7,6],[0],[0],[0]]] h114 (by decide +kernel)
  have h116 := liftBlocks K ke G ge cut true [[0],[5,2],[5,0,6,2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,6],[0],[0]],[[0],[0],[2,5,3,1],[0],[0]]] h115 (by decide +kernel)
  have h117 := liftBlocks K ke G ge cut false [[0],[5],[1,2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5,2],[0],[0]],[[0],[5,0,6,2],[0],[0]]] h116 (by decide +kernel)
  have h118 := liftBlocks K ke G ge cut true [[0],[1],[2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[1,2,5],[0]]] h117 (by decide +kernel)
  have h119 := liftBlocks K ke G ge cut true [[0],[2],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[2,5],[0]]] h118 (by decide +kernel)
  have h120 := liftBlocks K ke G ge cut false [[0],[1],[4],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[5],[2],[0],[0]]] h119 (by decide +kernel)
  have h121 := liftBlocks K ke G ge cut true [[0],[3,1],[2,8,1],[2]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[5],[5],[0]],[[0],[0],[1],[4],[0],[5],[0]],[[0],[0],[1],[0],[0]]] h120 (by decide +kernel)
  have h122 := liftBlocks K ke G ge cut true [[0],[6,2],[5,6,2],[4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[3,1],[0],[0]],[[0],[0],[2,8,1],[0],[0]],[[0],[0],[2],[0],[0]]] h121 (by decide +kernel)
  have h123 := liftBlocks K ke G ge cut false [[0],[2,5],[3,5],[8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[6,2],[0],[0]],[[0],[5,6,2],[0],[0]],[[0],[0],[4],[0],[0]]] h122 (by decide +kernel)
  have h124 := liftBlocks K ke G ge cut true [[0],[5],[1,7,6],[7]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2,5],[0]],[[0],[0],[0],[8],[8],[0],[0]],[[0],[0],[3,5],[0]]] h123 (by decide +kernel)
  have h125 := liftBlocks K ke G ge cut true [[0],[1],[3,5,2],[1,4]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[1,7,6],[0],[0]],[[0],[0],[0],[7],[0],[0]]] h124 (by decide +kernel)
  have h126 := liftBlocks K ke G ge cut false [[0],[2],[6,0,5],[2,8]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[3,5,2],[0],[0]],[[0],[0],[1,4],[0],[0]]] h125 (by decide +kernel)
  exact h126

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma run10 (cut : H2) (h126 : G [[0],[2],[6,0,5],[2,8]]) : G [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]] := by
  have h127 := liftBlocks K ke G ge cut true [[0],[5,2,1],[4],[5,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[2],[6,0,5],[0]],[[0],[0],[2],[0],[0]],[[0],[0],[2,8],[0],[0]]] h126 (by decide +kernel)
  have h128 := liftBlocks K ke G ge cut false [[0],[3,1],[5,2],[8]]
    [[[0],[0],[0],[0],[0]],[[0],[5,6],[0],[0],[0]],[[0],[5,2,1],[0],[0]],[[0],[0],[4],[0],[0]]] h127 (by decide +kernel)
  have h129 := liftBlocks K ke G ge cut false [[0],[6,7,1],[6,2],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[8],[8],[0],[0],[0]],[[0],[0],[3,1],[0],[0]],[[0],[5,2],[0],[0]]] h128 (by decide +kernel)
  have h130 := liftBlocks K ke G ge cut false [[0],[1],[2,5,3],[2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[0],[6,7,1],[0],[0]],[[0],[0],[6,2],[0],[0]]] h129 (by decide +kernel)
  have h131 := liftBlocks K ke G ge cut true [[0],[2],[5],[5,0,6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[2,5],[0]],[[0],[0],[2,5,3],[0],[0]]] h130 (by decide +kernel)
  have h132 := liftBlocks K ke G ge cut false [[0],[1],[5],[1,2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[5],[2],[0],[0]],[[0],[5,0,6],[2],[0],[0]]] h131 (by decide +kernel)
  have h133 := liftBlocks K ke G ge cut true [[0],[1],[3],[2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[1],[5],[0]],[[0],[0],[1,2,5],[0]]] h132 (by decide +kernel)
  have h134 := liftBlocks K ke G ge cut true [[0],[2],[5],[6]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[2,5],[0]],[[0],[0],[3],[0],[0]]] h133 (by decide +kernel)
  have h135 := liftBlocks K ke G ge cut false [[0],[1],[5],[2,5]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[5],[2],[0],[0]],[[0],[0],[6],[2],[0],[0]]] h134 (by decide +kernel)
  have h136 := liftBlocks K ke G ge cut true [[0],[1],[2],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[0],[0],[5],[0]],[[0],[0],[1],[0],[0]],[[0],[0],[2,5],[0]]] h135 (by decide +kernel)
  have h137 := liftBlocks K ke G ge cut false [[0],[1],[2],[3],[4],[5]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[5],[1],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[5],[2],[0],[0]]] h136 (by decide +kernel)
  have h138 := liftBlocks K ke G ge cut false [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]]
    [[[0],[0],[0],[0],[0]],[[0],[5],[0],[0],[0]],[[0],[0],[1],[0],[0]],[[0],[5],[1],[0],[0]],[[0],[0],[2],[0],[0]],[[0],[5],[2],[0],[0]],[[0],[0],[3],[0],[0]],[[0],[5],[3],[0],[0]],[[0],[0],[4],[0],[0]],[[0],[5],[4],[0],[0]]] h137 (by decide +kernel)
  exact h138

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385194.main := by
  intro seed cut
  let K := fun l : List ℕ => (∀ d ∈ l, d < 10) ∧
    (¬ 3 ∣ Nat.ofDigits 10 l → ¬ 11 ∣ Nat.ofDigits 10 l →
      ∃ k z : ℕ, Nat.ofDigits 10 l = 10^k*z ∧ ReflTransGen Step 1 z)
  let G := fun s : List (List ℕ) => ∀ L : List (List ℕ), (∀ y ∈ L, y ∈ s) → K L.flatten
  have ke : ∀ l, K l ↔ K l := fun _ => Iff.rfl
  have ge : ∀ s, G s ↔ G s := fun _ => Iff.rfl
  have g0 := startBlocks K ke G ge seed cut
  have g14 := run1 K ke G ge cut g0
  have g28 := run2 K ke G ge cut g14
  have g42 := run3 K ke G ge cut g28
  have g56 := run4 K ke G ge cut g42
  have g70 := run5 K ke G ge cut g56
  have g84 := run6 K ke G ge cut g70
  have g98 := run7 K ke G ge cut g84
  have g112 := run8 K ke G ge cut g98
  have g126 := run9 K ke G ge cut g112
  have g138 := run10 K ke G ge cut g126
  exact finishBlocks K ke G ge g138

end OMA.R_oeis_a385194_R2
