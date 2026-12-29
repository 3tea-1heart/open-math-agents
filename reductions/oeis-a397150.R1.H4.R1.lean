import OMAReductions.R_oeis_a397150_R1

-- Reduction oeis-a397150.R1.H4.R1 of step oeis-a397150.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a397150_R1_H4_R1

open OMA.S_oeis_a397150 Filter
open scoped Topology

/-!
A decimal in a sufficiently small neighborhood forces its denominator
to be a positive integral combination of adjacent continuants. Normalize
the coefficients by their gcd. The remaining value has the form 2^a 5^b.

At the first denominator reaching 10^((r+1)m²), test primitive sums
with both exponents at most 2 r m². The larger exponent must be at least t by size. Each question asks only for a
bound on the proportion of sampled indices m admitting a hit. Neither
requires eventual absence, a prescribed mean or equidistribution.
-/

/-- Values with at least as many factors of two as factors of five. -/
def H1 : Prop :=
  let W := fun n => (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  ∀ r : ℕ, 0 < r → ∀ᶠ M : ℕ in atTop, ∀ E : Finset ℕ,
    (∀ m ∈ E, m < M ∧
        let t := (r+1)*m^2
        let K := 2*r*m^2
        ∃ n ≤ 8*t, 10^t ≤ (W n).1 ∧ (∀ j < n, (W j).1 < 10^t) ∧
          ∃ a b u v : ℕ, t ≤ a ∧ a ≤ K ∧ b ≤ a ∧ r*m^2 < 2*b ∧ 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
            2^a*5^b = u*(W n).1 + v*(W n).2) →
    3*(r+1)*E.card ≤ M

/-- Values with strictly more factors of five than factors of two. -/
def H2 : Prop :=
  let W := fun n => (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  ∀ r : ℕ, 0 < r → ∀ᶠ M : ℕ in atTop, ∀ E : Finset ℕ,
    (∀ m ∈ E, m < M ∧
        let t := (r+1)*m^2
        let K := 2*r*m^2
        ∃ n ≤ 8*t, 10^t ≤ (W n).1 ∧ (∀ j < n, (W j).1 < 10^t) ∧
          ∃ a b u v : ℕ, t ≤ b ∧ b ≤ K ∧ a < b ∧ 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
            2^a*5^b = u*(W n).1 + v*(W n).2) →
    3*(r+1)*E.card ≤ M

lemma blockStep (m : ℕ) : ∃ l : List ℕ, block (m+1) = block m ++ l ∧ 0 < l.length := by
  unfold block
  rw [List.range'_concat,List.flatMap_append]
  simp only [one_mul,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine ⟨_,rfl,?_⟩
  rw [show 2+m-1 = m+1 by omega,List.range'_succ,List.flatMap_cons]
  simp [cfList,cfAux]

lemma blockLen (m : ℕ) : m ≤ (block m).length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨l,h,hl⟩ := blockStep m
    rw [h,List.length_append]
    omega

lemma cfDigit {p q a : ℕ} (h : q ≤ p) (f : ℕ) (ha : a ∈ cfAux f p q) :
    0 < a ∧ a ≤ p := by
  induction f generalizing p q with
  | zero => simp [cfAux] at ha
  | succ f ih =>
    by_cases hq : q = 0
    · simp [cfAux,hq] at ha
    simp only [cfAux, if_neg hq,List.mem_cons] at ha
    rcases ha with ha|ha
    · subst a; exact ⟨Nat.div_pos h (Nat.pos_of_ne_zero hq), Nat.div_le_self _ _⟩
    · obtain ⟨hp,hl⟩ := ih (Nat.mod_lt p (Nat.pos_of_ne_zero hq)).le ha
      exact ⟨hp,hl.trans h⟩

lemma step (n : ℕ) : ∃ a, 0 < a ∧ a ≤ n+4 ∧ s (n+1) = s n ++ [a] := by
  obtain ⟨l,h,_⟩ := blockStep (n+2)
  have hn : n < (block (n+3)).length := by have := blockLen (n+3); omega
  let a := (block (n+3))[n]
  have ha : a ∈ block (n+3) := List.getElem_mem hn
  have hb : 0 < a ∧ a ≤ n+4 := by
    unfold block at ha
    obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp hj
    obtain ⟨t,ht,hit⟩ := List.mem_range'.mp hi
    obtain ⟨v,hv,hjv⟩ := List.mem_range'.mp hj
    have hx := cfDigit (show j ≤ i by omega) (j+1) ha
    omega
  refine ⟨a,hb.1,hb.2,?_⟩
  unfold s
  rw [List.take_succ_eq_append_getElem hn]
  change (block (n+3)).take n ++ [a] = _
  congr 1
  rw [h,List.take_append_of_le_length ((show n ≤ n+2 by omega).trans (blockLen _))]

lemma extend {n m : ℕ} (h : n ≤ m) : ∃ t, s m = s n ++ t ∧ ∀ x ∈ t, 0 < x := by
  induction h with
  | refl => exact ⟨[],by simp⟩
  | @step m _ ih =>
    obtain ⟨t,ht,hp⟩ := ih
    obtain ⟨a,ha,_,hs⟩ := step m
    refine ⟨t ++ [a], by rw [hs,ht,List.append_assoc],?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hp x h
    · simpa [List.mem_singleton.mp h] using ha

lemma invStep (a : ℕ) (t : List ℕ) :
    (ev (0::a::t) : ℝ) = 1 / ((a:ℝ) + (ev (0::t) : ℝ)) := by
  cases t <;> simp [ev]

lemma unitTail (t : List ℕ) (ht : ∀ a ∈ t, 0 < a) :
    0 ≤ (ev (0::t) : ℝ) ∧ (ev (0::t) : ℝ) ≤ 1 := by
  induction t with
  | nil => simp [ev]
  | cons a t ih =>
    have ha : (1:ℝ) ≤ a := by exact_mod_cast ht a (by simp)
    have hx := ih (fun i hi => ht i (by simp [hi]))
    have hp : 0 < (a : ℝ) + ev (0::t) := by linarith
    rw [invStep]
    exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

/-- The two columns of the continuant matrix give both a linear fractional
map and its integral determinant certificate. -/
lemma frame (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    let w := l.foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
    0 < w.1 ∧ w.2 ≤ w.1 ∧
    ∃ p r c : ℤ, (c = 1 ∨ c = -1) ∧ c*(r*w.1 - p*w.2) = 1 ∧
      ∀ t : List ℕ, (∀ a ∈ t, 0 < a) →
        (ev (0::(l++t)) : ℝ) =
          (p + r * (ev (0::t) : ℝ)) / (w.1 + w.2 * (ev (0::t) : ℝ)) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by decide,by decide,0,1,1,Or.inl rfl,by decide,?_⟩
    intro t _
    simp
  | append_singleton l a ih =>
    have ha : 0 < a := hl a (by simp)
    let w := l.foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
    obtain ⟨hq,hs,p,r,c,hc,hd,he⟩ := ih (fun b hb => hl b (by simp [hb]))
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change 0 < a*w.1 + w.2 ∧ w.1 ≤ a*w.1 + w.2 ∧ _
    have hle : w.1 ≤ a*w.1 + w.2 := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _)
    refine ⟨lt_of_lt_of_le hq hle,hle,a*p+r,p,-c,?_,?_,?_⟩
    · rcases hc with hc|hc <;> simp [hc]
    · change -c*(p*((a*w.1+w.2 : ℕ):ℤ) - (a*p+r)*w.1)=1
      push_cast
      change c * (r*w.1-p*w.2)=1 at hd
      linear_combination hd
    · intro t ht
      rw [List.append_assoc,List.singleton_append,he _ (by simpa using And.intro ha ht),invStep]
      change ((p:ℝ) + r * (1 / ((a:ℝ) + ev (0::t)))) /
        ((w.1:ℝ) + w.2 * (1 / ((a:ℝ) + ev (0::t)))) =
        (↑((a:ℤ)*p+r) + p * (ev (0::t):ℝ)) /
          (((a*w.1+w.2:ℕ):ℝ) + w.1 * (ev (0::t):ℝ))
      push_cast
      have hx := (unitTail t ht).1
      have hj : (a:ℝ) + ev (0::t) ≠ 0 := by positivity
      rw [← mul_div_mul_right _ _ hj]
      congr 1 <;> field_simp <;> ring

lemma denomRows (W : ℕ → ℕ × ℕ)
    (hw : ∀ n, W n = (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)) :
    W 0 = (1,0) ∧ ∀ n, ∃ a : ℕ, 0 < a ∧ a ≤ n+4 ∧
      W (n+1) = (a*(W n).1 + (W n).2, (W n).1) := by
  refine ⟨by simp [hw,s],?_⟩
  intro n
  obtain ⟨a,hp,hb,he⟩ := step n
  exact ⟨a,hp,hb,by simp [hw,he,List.foldl_append]⟩

lemma threshold (W : ℕ → ℕ × ℕ)
    (hw : ∀ n, W n = (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)) (t : ℕ) :
    ∃ n ≤ 8*t, 10^t ≤ (W n).1 ∧ (W n).1 ≤ (8*t+5)*10^t ∧
      ∀ j < n, (W j).1 < 10^t := by
  obtain ⟨h0,hs⟩ := denomRows W hw
  have hinc (n : ℕ) : (W n).1 + (W n).2 ≤ (W (n+1)).1 ∧
      (W (n+1)).2 = (W n).1 := by
    obtain ⟨a,ha,_,he⟩ := hs n
    rw [he]
    exact ⟨Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha) _,rfl⟩
  have grow (n : ℕ) : 2^n ≤ (W (2*n)).1 := by
    induction n with
    | zero => simpa using (show 1 ≤ (W 0).1 by rw [h0])
    | succ n ih =>
      rw [pow_succ,show 2*(n+1) = 2*n+1+1 by omega]
      have hi := hinc (2*n)
      have hj := hinc (2*n+1)
      omega
  have h8 : 10^t ≤ (W (8*t)).1 := by
    rw [show 8*t=2*(4*t) by ring]
    apply le_trans _ (grow _)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have he : ∃ n, 10^t ≤ (W n).1 := ⟨_,h8⟩
  let n := Nat.find he
  have hn : n ≤ 8*t := Nat.find_min' he h8
  have hmin : ∀ j < n, (W j).1 < 10^t := fun j hj => Nat.lt_of_not_ge (Nat.find_min he hj)
  refine ⟨n,hn,Nat.find_spec he,?_,hmin⟩
  obtain _ | m := n
  · rw [h0]
    exact Nat.succ_le_of_lt (by positivity)
  · have hprev := hmin m (by omega)
    obtain ⟨a,ha,hb,heq⟩ := hs m
    have hle : (W m).2 ≤ (W m).1 := by
      cases m with
      | zero => rw [h0]; decide
      | succ m => have := hinc m; omega
    rw [heq]
    change a * (W m).1 + (W m).2 ≤ _
    calc _ ≤ (a+1) * (W m).1 := by rw [add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) hprev.le

lemma edge {p r c Q S B t x : ℝ} (hq : 0 < Q) (hs : 0 ≤ S) (hl : S ≤ Q)
    (hb : 1 ≤ B) (ht : 0 ≤ t) (ht' : t ≤ 1) (hb' : 1 ≤ B*t)
    (hd : c * (r*Q - p*S) = 1)
    (hx : x = (p+r*t)/(Q+S*t)) :
    1 ≤ c*(r-x*S)*(2*B*Q) ∧ 1 ≤ c*(x*Q-p)*(2*B*Q) := by
  have hq' : 0 < Q + S*t := by positivity
  have hsum : Q + S*t ≤ 2 * Q := by nlinarith
  have h₁ : c*(r-x*S) = 1/(Q+S*t) := by
    rw [hx]
    field_simp
    linear_combination hd
  have h₂ : c*(x*Q-p) = t/(Q+S*t) := by
    rw [hx]
    field_simp
    linear_combination t * hd
  rw [h₁,h₂,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hq']
    nlinarith
  · rw [le_div_iff₀ hq']
    nlinarith [mul_le_mul_of_nonneg_right hb' hq.le]

lemma nextTail (a B : ℕ) (ha : 0 < a) (hB : a+1 ≤ B)
    (t : List ℕ) (ht : ∀ b ∈ t, 0 < b) :
    1 ≤ (B:ℝ) * ev (0::a::t) := by
  have he := unitTail t ht
  have he' : (a:ℝ)+1 ≤ B := by exact_mod_cast hB
  have hp : 0 < (a:ℝ) + (ev (0::t) : ℝ) := by have hx := he.1; positivity
  rw [invStep,← mul_div_assoc,le_div_iff₀ hp]
  linarith

lemma atLimit {z : ℝ} (hz : Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z))
    (n : ℕ) :
    let w := (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
    0 < w.1 ∧ w.2 ≤ w.1 ∧
    ∃ p r c : ℤ, (c = 1 ∨ c = -1) ∧ c*(r*w.1 - p*w.2) = 1 ∧
      1 ≤ (c:ℝ)*(r-z*w.2)*(2*((n:ℝ)+5)*w.1) ∧
      1 ≤ (c:ℝ)*(z*w.1-p)*(2*((n:ℝ)+5)*w.1) := by
  let w := (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  have hpos : ∀ a ∈ s n, 0 < a := by
    obtain ⟨t,ht,hp⟩ := extend (Nat.zero_le n)
    simpa [ht,show s 0 = [] by simp [s]] using hp
  obtain ⟨hq,hs,p,r,c,hc,hd,he⟩ := frame (s n) hpos
  refine ⟨hq,hs,p,r,c,hc,hd,?_⟩
  let X := fun m => (ev (0::s m) : ℝ)
  have hx : ∀ᶠ m in atTop, 1 ≤ (c:ℝ)*(r-X m*w.2)*(2*((n:ℝ)+5)*w.1) ∧
      1 ≤ (c:ℝ)*(X m*w.1-p)*(2*((n:ℝ)+5)*w.1) := by
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    obtain ⟨a,ha,hb,hsa⟩ := step n
    obtain ⟨t,ht,htp⟩ := extend hm
    have hp : ∀ b ∈ a::t, 0 < b := by simpa using And.intro ha htp
    have hu := unitTail _ hp
    apply edge (t := (ev (0::a::t):ℝ)) (by exact_mod_cast hq) (by positivity)
      (by exact_mod_cast hs) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu.1 hu.2
    · exact_mod_cast nextTail a (n+5) ha (by omega) t htp
    · exact_mod_cast hd
    · unfold X
      rw [ht,hsa,List.append_assoc,List.singleton_append]
      exact he _ hp
  constructor
  · apply ge_of_tendsto _ (hx.mono fun _ hi => hi.1)
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (hz.mul tendsto_const_nhds))).mul tendsto_const_nhds
  · apply ge_of_tendsto _ (hx.mono fun _ hi => hi.2)
    exact (tendsto_const_nhds.mul ((hz.mul tendsto_const_nhds).sub
      tendsto_const_nhds)).mul tendsto_const_nhds

lemma stayPositive {z y c d t Q M : ℝ} (hc : |c| = 1)
    (ht : |t| ≤ Q) (hm : 0 < M)
    (hb : 1 ≤ c*(d+z*t)*M) (h : |z-y| *(Q*M) < 1) :
    0 < c*(d+y*t) := by
  have hδ : |c*((z-y)*t)*M| < 1 := by
    rw [abs_mul,abs_mul,abs_mul,hc,one_mul,abs_of_pos hm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hm.le) (by rwa [mul_assoc])
  apply pos_of_mul_pos_left _ hm.le
  have := (abs_lt.mp hδ).2
  linarith [show c*(d+y*t)*M = c*(d+z*t)*M - c*((z-y)*t)*M by ring]

lemma represent {z : ℝ} (hz : Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z))
    (n : ℕ) (N : ℕ) (hN : 0 < N) (j : ℤ) :
    let w := (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
    |z - (j:ℝ)/N| * (2 * ((n:ℝ)+5) * w.1^2) < 1 →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ N = u*w.1 + v*w.2 := by
  let w := (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  dsimp only
  intro h
  obtain ⟨hq,hs,p,r,c,hc,hd,hr,hp⟩ := atLimit hz n
  have h1 : 0 < (w.1:ℝ) := by exact_mod_cast hq
  have h2 : (w.2:ℝ) ≤ w.1 := by exact_mod_cast hs
  have hh : |(c:ℝ)| = 1 := by rcases hc with e|e <;> simp [e]
  let M := 2*((n:ℝ)+5)*w.1
  have hm : 0 < M := by unfold M; positivity
  have hy : |z - (j:ℝ)/N| * (w.1*M) < 1 := by
    change |z - (j:ℝ)/N| * (2 * ((n:ℝ)+5) * w.1^2) < 1 at h
    rwa [show (w.1:ℝ)*M = 2 * ((n:ℝ)+5) * w.1^2 by unfold M; ring]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hu : 0 < c*(r*N-j*w.2) := by
    have he : 1 ≤ (c:ℝ)*(r+z*(-(w.2:ℝ)))*M := by rw [mul_neg,← sub_eq_add_neg]; exact hr
    have hv := stayPositive (Q := (w.1:ℝ)) hh (by rw [abs_neg,abs_of_nonneg (by positivity)]; exact h2) hm he hy
    have he' : 0 < (c:ℝ)*(r*N-j*w.2) := by
      have h' := mul_pos hv hN'
      change 0 < (c:ℝ)*((r:ℝ) + ((j:ℝ)/N)*(-(w.2:ℝ))) * N at h'
      rw [show (c:ℝ)*(r*N-j*w.2) =
        (c:ℝ)*((r:ℝ) + ((j:ℝ)/N)*(-(w.2:ℝ))) * N by field_simp; ring]
      exact h'
    exact_mod_cast he'
  have hv : 0 < c*(j*w.1-p*N) := by
    have he : 1 ≤ (c:ℝ)*(-p+z*w.1)*M := by rw [add_comm,← sub_eq_add_neg]; exact hp
    have ht := stayPositive (Q := (w.1:ℝ)) hh (by simp) hm he hy
    have he' : 0 < (c:ℝ)*(j*w.1-p*N) := by
      have h' := mul_pos ht hN'
      change 0 < (c:ℝ)*(-(p:ℝ) + ((j:ℝ)/N)*w.1) * N at h'
      rw [show (c:ℝ)*(j*w.1-p*N) =
        (c:ℝ)*(-(p:ℝ) + ((j:ℝ)/N)*w.1) * N by field_simp; ring]
      exact h'
    exact_mod_cast he'
  refine ⟨(c*(r*N-j*w.2)).toNat,(c*(j*w.1-p*N)).toNat,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg hu.le,
    Int.toNat_of_nonneg hv.le]
  change c * (r*w.1 - p*w.2) = 1 at hd
  linear_combination -(N:ℤ) * hd

/-- With no positive representation, decimal separation follows explicitly. -/
lemma gap {z : ℝ} (hz : Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z))
    (W : ℕ → ℕ × ℕ)
    (hw : ∀ n, W n = (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0))
    {t n : ℕ} (hn : n ≤ 8*t) (hq : (W n).1 ≤ (8*t+5)*10^t)
    (k : ℕ) (j : ℤ)
    (h : ∀ u v : ℕ, 0 < u → 0 < v → 10^k ≠ u*(W n).1 + v*(W n).2) :
    1 ≤ |z-(j:ℝ)/10^k| * (2 * (8*(t:ℝ)+5)^3 * 10^(2*t)) := by
  have h0 : 1 ≤ |z-(j:ℝ)/10^k| * (2 * ((n:ℝ)+5) * (W n).1^2) := by
    by_contra! hn'
    have hh := represent hz n (10^k) (by positivity) j
    dsimp only at hh
    rw [← hw] at hh
    push_cast at hh
    obtain ⟨u,v,hu,hv,he⟩ := hh hn'
    exact h u v hu hv he
  apply h0.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hq' : ((W n).1:ℝ) ≤ (8*(t:ℝ)+5)*10^t := by exact_mod_cast hq
  have hn' : (n:ℝ) ≤ 8*(t:ℝ) := by exact_mod_cast hn
  calc 2 * ((n:ℝ)+5) * (W n).1^2 ≤ 2*(8*(t:ℝ)+5)*((8*(t:ℝ)+5)*10^t)^2 := by gcongr
    _ = _ := by rw [Nat.mul_comm 2 t,pow_mul]; ring

/-- In particular no decimal grid point can approximate this limit
better than the inverse square of its denominator times a polynomial loss. -/
lemma inverseSquare {z : ℝ} (hz : Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z))
    (k : ℕ) (j : ℤ) :
    1 ≤ |z-(j:ℝ)/10^k| * (2 * (8*((k+1:ℕ):ℝ)+5)^3 * 10^(2*(k+1))) := by
  let W := fun n => (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  obtain ⟨n,hn,hl,hu,_⟩ := threshold W (fun _ => rfl) (k+1)
  apply gap hz W (fun _ => rfl) hn hu
  intro u v h1 _ he
  have hx : (10:ℕ)^k < 10^(k+1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have := Nat.le_mul_of_pos_left (W n).1 h1
  omega

/-- Removing the common factor leaves exactly a 2,5-smooth value,
with each exponent bounded by the decimal grid index. -/
lemma primitive {u v q s' k : ℕ} (hu : 0 < u) (hv : 0 < v)
    (he : 10^k = u*q + v*s') :
    ∃ a b x y : ℕ, a ≤ k ∧ b ≤ k ∧ 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧
      2^a*5^b = x*q+y*s' := by
  let g := u.gcd v
  let x := u/g
  let y := v/g
  have hu' : g*x = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv' : g*y = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hx : 0 < x := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hu' ▸ hu.ne' : g*x ≠ 0))
  have hy : 0 < y := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hv' ▸ hv.ne' : g*y ≠ 0))
  have hd : x*q+y*s' ∣ (2:ℕ)^k * 5^k := by
    rw [← mul_pow, show (2:ℕ)*5=10 by decide,he]
    exact ⟨g, by rw [mul_comm _ g,mul_add,← mul_assoc g x,← mul_assoc g y,hu',hv']⟩
  obtain ⟨i,j,hi,hj,hs⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hi
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hj
  exact ⟨a,b,x,y,ha,hb,hx,hy,Nat.coprime_div_gcd_div_gcd hg,hs⟩

/-- Two exceptional sets, each of proportion at most 1/(3(r+1)), miss a
common integer between r i and (r+1)i. -/
lemma window {r i : ℕ} (hi : 0 < i) (A B : ℕ → Prop)
    (ha : ∀ E : Finset ℕ, (∀ m ∈ E, m < (r+1)*i ∧ A m) → 3*(r+1)*E.card ≤ (r+1)*i)
    (hb : ∀ E : Finset ℕ, (∀ m ∈ E, m < (r+1)*i ∧ B m) → 3*(r+1)*E.card ≤ (r+1)*i) :
    ∃ m, r*i ≤ m ∧ m < (r+1)*i ∧ ¬A m ∧ ¬B m := by
  classical
  let I := Finset.Ico (r*i) ((r+1)*i)
  let J := I.filter A
  let K := I.filter B
  have hJ := ha J fun m hm => by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hm
    exact ⟨(Finset.mem_Ico.mp h).2,h'⟩
  have hK := hb K fun m hm => by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hm
    exact ⟨(Finset.mem_Ico.mp h).2,h'⟩
  have h₁ : 3*J.card ≤ i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    exact (show (r+1)*(3*J.card) = 3*(r+1)*J.card by ring).le.trans hJ
  have h₂ : 3*K.card ≤ i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
    exact (show (r+1)*(3*K.card) = 3*(r+1)*K.card by ring).le.trans hK
  have hI : I.card = i := by simp [I,Nat.card_Ico,add_mul]
  have hsub : ¬ I ⊆ J ∪ K := fun he => by
    have hh := (Finset.card_le_card he).trans (Finset.card_union_le J K)
    omega
  obtain ⟨m,hm,hn⟩ := Finset.not_subset.mp hsub
  exact ⟨m,(Finset.mem_Ico.mp hm).1,(Finset.mem_Ico.mp hm).2,
    fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h⟩)),
    fun h => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h⟩))⟩

lemma logLoss (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (t : ℕ) (d : ℝ), 0 < d →
      1 ≤ d * (2 * (8*(t:ℝ)+5)^3 * 10^(2*t)) →
      -Real.log d / Real.log 10 ≤ C + (2+1/(r:ℝ))*t := by
  have h10 : 1 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 10)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hl : 0 < Real.log 10 := by linarith
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨(Real.log 2 + 3*Real.log (24*(r:ℝ))) / Real.log 10,?_⟩
  intro t d hd h
  have ht := Nat.cast_nonneg (α := ℝ) t
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 1) h
  rw [Real.log_one,Real.log_mul hd.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h1
  push_cast at h1
  have h2 := Real.log_le_sub_one_of_pos
    (by positivity : (0:ℝ) < (8*(t:ℝ)+5)/(24*r))
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h3 : 3 * (Real.log (8*(t:ℝ)+5) - Real.log (24*r)) ≤
      (1 / (r:ℝ)) * t * Real.log 10 := by
    calc _ ≤ 3 * ((8*(t:ℝ)+5)/(24*r)-1) := by linarith
      _ ≤ 1 / (r:ℝ) * t := by field_simp; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h10.le
  rw [div_le_iff₀ hl,add_mul,div_mul_cancel₀ _ hl.ne']
  linarith

lemma stretch (r : ℕ) (hr : 0 < r) :
    (2*r+1)*(r+1)^5 ≤ (r+64)*(2*r^5) := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s + 1 := ⟨r-1,by omega⟩
  linarith [Nat.zero_le s, Nat.zero_le (s^2), Nat.zero_le (s^3),
    Nat.zero_le (s^4),Nat.zero_le (s^5), Nat.zero_le (s^6)]

lemma scale (k r B : ℕ) (hr : 0 < r) (hB : r ≤ B) :
    ∃ i : ℕ, B ≤ i ∧ k ≤ 2*r^3*i^2 ∧
      ∀ m : ℕ, m < (r+1)*i →
        (2*r+1)*((r+1)*m^2) ≤ (2*r+1)*((r+1)^3*B^2) + (r+64)*k := by
  have he : ∃ i, B ≤ i ∧ k ≤ 2*r^3*i^2 := by
    refine ⟨B+k,by omega,?_⟩
    exact (show k ≤ B+k by omega).trans ((Nat.le_self_pow two_ne_zero _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  let i := Nat.find he
  obtain ⟨hi,hk⟩ := Nat.find_spec he
  change B ≤ i at hi
  refine ⟨i,hi,hk,?_⟩
  intro m hm
  have h0 : (r+1)*m^2 ≤ (r+1)^3*i^2 := by
    calc _ ≤ (r+1)*((r+1)*i)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm.le _)
      _ = _ := by ring
  apply (Nat.mul_le_mul_left (2*r+1) h0).trans
  rcases hi.eq_or_lt with h|h
  · rw [← h]; exact Nat.le_add_right _ _
  apply le_trans _ (Nat.le_add_left _ _)
  have hk' : 2*r^3*(i-1)^2 ≤ k := by
    have hn := Nat.find_min he (show i-1 < i by omega)
    exact Nat.le_of_not_ge (fun h' => hn ⟨by omega,h'⟩)
  have hii : r*i ≤ (r+1)*(i-1) := by
    have hx : i = i-1+1 := by omega
    calc r*i = r*(i-1) + r := by conv => lhs; rw [hx,mul_add,mul_one]
      _ ≤ (r+1)*(i-1) := by rw [add_mul,one_mul]; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
  calc r^2*((2*r+1)*((r+1)^3*i^2)) = (2*r+1)*(r+1)^3*(r*i)^2 := by ring
    _ ≤ (2*r+1)*(r+1)^3*((r+1)*(i-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hii _)
    _ = ((2*r+1)*(r+1)^5)*(i-1)^2 := by ring
    _ ≤ (r+64)*(2*r^5)*(i-1)^2 := Nat.mul_le_mul_right _ (stretch r hr)
    _ = r^2*((r+64)*(2*r^3*(i-1)^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk')

/-- A full power of two or five must already divide the primitive value.
Even in the first case a short five-part is impossible by size. -/
lemma weights {r m a b : ℕ} (hm : 0 < m) (ha : a ≤ 2*r*m^2)
    (he : 10^((r+1)*m^2) ≤ (2:ℕ)^a*5^b) :
    (r+1)*m^2 ≤ max a b ∧ r*m^2 < 2*b := by
  have hx (n : ℕ) (h : a ≤ n) (h' : b ≤ n) : (r+1)*m^2 ≤ n := by
    by_contra! hl
    have hle : (2:ℕ)^a*5^b ≤ 10^n := by
      rw [show (10:ℕ) = 2*5 by decide,mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_right (by decide) h')
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ)<10) hl).not_ge (he.trans hle)
  refine ⟨hx _ (le_max_left _ _) (le_max_right _ _),?_⟩
  by_contra! hb
  have h' := Nat.pow_le_pow_left he 2
  have hl : ((2:ℕ)^a*5^b)^2 ≤ (10^(r*m^2))^2 := by
    rw [mul_pow,← pow_mul,← pow_mul]
    calc 2^(a*2)*5^(b*2) ≤ 2^(4*(r*m^2))*5^(r*m^2) := by
          apply Nat.mul_le_mul
          · exact Nat.pow_le_pow_right (by decide) (by rw [mul_assoc] at ha; omega)
          · exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^4*5)^(r*m^2) := by rw [mul_pow,pow_mul]
      _ ≤ (10^2)^(r*m^2) := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← pow_mul,Nat.mul_comm 2,pow_mul]
  have hlt : r*m^2 < (r+1)*m^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 10) hlt).not_ge
    ((Nat.pow_le_pow_iff_left two_ne_zero).mp (h'.trans hl))

/-- All exponents strictly above two follow without either incidence estimate. -/
lemma largeEps {z ε : ℝ} (hz : Tendsto (fun n => (ev (0 :: s n) : ℝ)) atTop (𝓝 z))
    (hε : 1 < ε) (irr : Irrational z) :
    ∃ C : ℝ, ∀ (k : ℕ) (j : ℤ),
      -Real.log |z - (j : ℝ) / 10^k| / Real.log 10 ≤ C + (1+ε)*k := by
  have hp : 0 < ε-1 := by linarith
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(ε-1))
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have h : 1/(r:ℝ) < ε-1 := (div_lt_iff₀ hr').mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hr)
  obtain ⟨C,hC⟩ := logLoss r (by exact_mod_cast hr')
  refine ⟨C + (2+1/(r:ℝ)),?_⟩
  intro k j
  have hd : 0 < |z-(j:ℝ)/10^k| := by
    apply abs_pos.mpr
    intro he
    exact irr ⟨(j:ℚ)/10^k,by push_cast; exact (sub_eq_zero.mp he).symm⟩
  apply (hC (k+1) _ hd (inverseSquare hz k j)).trans
  push_cast
  linarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma toRealScale {r t k B : ℕ} {ε : ℝ} (hr : 0 < r) (he : 64/(r:ℝ) ≤ ε)
    (ht : (2*r+1)*t ≤ (2*r+1)*((r+1)^3*B^2) + (r+64)*k) :
    (2+1/(r:ℝ))*t ≤ (2+1/(r:ℝ))*((r+1:ℝ)^3*(B:ℝ)^2) + (1+ε)*k := by
  have h : ((2*(r:ℝ)+1)*t) ≤ (2*(r:ℝ)+1)*((r+1:ℝ)^3*(B:ℝ)^2) +
      ((r:ℝ)+64)*k := by exact_mod_cast ht
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  calc _ ≤ (2+1/(r:ℝ))*((r+1:ℝ)^3*(B:ℝ)^2) + (1+64/(r:ℝ))*k := by
        field_simp
        linarith
    _ ≤ _ := by gcongr

theorem main : H1 → H2 → OMA.R_oeis_a397150_R1.H4 := by
  intro first second z irr hz ε hε
  by_cases heps : 1 < ε
  · exact largeEps hz heps irr
  let W := fun n => (s n).foldl (fun (v : ℕ × ℕ) (a : ℕ) => (a*v.1 + v.2, v.1)) (1,0)
  obtain ⟨r,hr⟩ := exists_nat_gt (64/ε)
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hr0 : 0 < r := by exact_mod_cast hr'
  have hε' : 64/(r:ℝ) ≤ ε := (div_le_iff₀ hr').mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hr).le)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((first r hr0).and (second r hr0))
  let B := L+r
  obtain ⟨C,hC⟩ := logLoss r hr0
  refine ⟨C + (2+1/(r:ℝ))*((r+1:ℝ)^3*(B:ℝ)^2), ?_⟩
  intro k j
  obtain ⟨i,hi,hk,ht⟩ := scale k r B hr0 (by unfold B; omega)
  have hi0 : 0 < i := by unfold B at hi; omega
  have hM : L ≤ (r+1)*i :=
    ((show L ≤ B by unfold B; omega).trans hi).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨hA,hB⟩ := hL _ hM
  obtain ⟨m,hm,hm',h₁,h₂⟩ := window (r := r) hi0 _ _ hA hB
  let t := (r+1)*m^2
  have hk' : k ≤ 2*r*m^2 := calc
    k ≤ 2*r^3*i^2 := hk
    _ = 2*r*(r*i)^2 := by ring
    _ ≤ _ := by gcongr
  obtain ⟨n,hn,hq,hu,hmin⟩ := threshold W (fun _ => rfl) t
  have hnone : ∀ u v : ℕ, 0 < u → 0 < v → 10^k ≠ u*(W n).1 + v*(W n).2 := by
    intro u v hp hv h
    obtain ⟨a,b,x,y,ha,hb,hx,hy,hc,he⟩ := primitive hp hv h
    have hval : 10^t ≤ 2^a*5^b := by
      rw [he]
      exact hq.trans ((Nat.le_mul_of_pos_left _ hx).trans (Nat.le_add_right _ _))
    have hm0 : 0 < m := lt_of_lt_of_le (Nat.mul_pos hr0 hi0) hm
    obtain ⟨hg,hs⟩ := weights (r := r) (a := a) (b := b) hm0 (ha.trans hk') hval
    rcases le_or_gt b a with hab|hab
    · rw [max_eq_left hab] at hg
      exact h₁ ⟨n,hn,hq,hmin,a,b,x,y,hg,ha.trans hk',hab,hs,hx,hy,hc,he⟩
    · rw [max_eq_right hab.le] at hg
      exact h₂ ⟨n,hn,hq,hmin,a,b,x,y,hg,hb.trans hk',hab,hx,hy,hc,he⟩
  have hgap := gap hz W (fun _ => rfl) hn hu k j hnone
  have hd : 0 < |z-(j:ℝ)/10^k| := by
    apply abs_pos.mpr
    intro he
    apply irr
    exact ⟨(j:ℚ)/10^k,by push_cast; exact (sub_eq_zero.mp he).symm⟩
  exact (hC t _ hd hgap).trans (by
    rw [add_assoc]
    exact add_le_add_right (toRealScale hr0 hε' (ht m hm')) _)

end OMA.R_oeis_a397150_R1_H4_R1
