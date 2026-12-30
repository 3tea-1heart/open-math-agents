import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1

/-! A uniform symbolic residue sieve for a least escaping common-tail seed.
Direct descent or an odd side predecessor supplies the actual smaller merger;
only two distinct initial valuation-run families remain. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1
open CollatzConjecture

private theorem fe (x : ℕ) (h : x%2=0) : collatzStep x=x/2 := by
  have he : Even x := ⟨x/2,by omega⟩
  simp [collatzStep,he]
private theorem fo (x : ℕ) (h : x%2=1) : collatzStep x=3*x+1 := by
  have he : ¬Even x := by rintro ⟨k,hk⟩; omega
  simp [collatzStep,he]


private def eval (p : ℕ×ℕ) (t : ℕ) : ℕ := p.1*t+p.2
private def rawPair (p : ℕ×ℕ) : ℕ×ℕ :=
  if p.2%2=0 then (p.1/2,p.2/2) else (3*p.1,3*p.2+1)

private theorem raw_eval (f : ℕ→ℕ) (fe : ∀ x, x%2=0→f x=x/2)
    (fo : ∀ x, x%2=1→f x=3*x+1) (p : ℕ×ℕ) (h : p.1%2=0) (t : ℕ) :
    f (eval p t)=eval (rawPair p) t := by
  have ha : p.1=2*(p.1/2) := by omega
  have heq : eval p t=2*((p.1/2)*t)+p.2 := by
    unfold eval
    rw [show p.1*t=2*((p.1/2)*t) by exact (congrArg (fun z:ℕ=>z*t) ha).trans (Nat.mul_assoc ..)]
  have hmod : eval p t%2=p.2%2 := by rw [heq]; omega
  have hdiv : eval p t/2=(p.1/2)*t+p.2/2 := by rw [heq]; omega
  unfold rawPair
  by_cases hh : p.2%2=0
  · rw [if_pos hh,fe _ (by omega),hdiv]; rfl
  · rw [if_neg hh,fo _ (by omega)]
    unfold eval
    ring

private theorem raw_iter_eval (f : ℕ→ℕ) (fe : ∀ x, x%2=0→f x=x/2)
    (fo : ∀ x, x%2=1→f x=3*x+1) (p : ℕ×ℕ) (i t : ℕ)
    (h : ∀ r < i,(rawPair^[r] p).1%2=0) :
    f^[i] (eval p t)=eval (rawPair^[i] p) t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (fun r hr=>h r (by omega)),raw_eval f fe fo _ (h i (by omega))]

private theorem sideMeet (f : ℕ→ℕ) (fe : ∀ x, x%2=0→f x=x/2)
    (fo : ∀ x, x%2=1→f x=3*x+1) (m : ℕ) (hm : m%2=1) :
    f^[3] (4*m+1)=f m := by
  have h1 : f (4*m+1)=12*m+4 := by rw [fo _ (by omega)]; omega
  have h2 : f (12*m+4)=6*m+2 := by rw [fe _ (by omega)]; omega
  have h3 : f (6*m+2)=3*m+1 := by rw [fe _ (by omega)]; omega
  rw [show (3:ℕ)=2+1 by decide,Function.iterate_add_apply,Function.iterate_one,h1,
    show (2:ℕ)=1+1 by decide,Function.iterate_add_apply,Function.iterate_one,h2,h3,fo _ hm]

private theorem eval_lt (p q : ℕ×ℕ) (t : ℕ) (ha : p.1≤q.1) (hb : p.2<q.2) : eval p t<eval q t :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t ha) hb


private def RowValid (p q : ℕ×ℕ) : Prop :=
  (p.1≤q.1 ∧ 0<p.2 ∧ p.2<q.2) ∨
  (p.1%8=0 ∧ p.2%8=5 ∧ p.1/4≤q.1 ∧ 0<(p.2-1)/4 ∧ (p.2-1)/4<q.2)

private instance rowValidDec (p q : ℕ×ℕ) : Decidable (RowValid p q) := by unfold RowValid; infer_instance

/-- This lemma's arithmetic variables are independent, never expanded paths. -/
private theorem sidePair (p q : ℕ×ℕ) (t : ℕ)
    (h1 : p.1%8=0) (h2 : p.2%8=5) (h3 : p.1/4≤q.1)
    (h4 : 0<(p.2-1)/4) (h5 : (p.2-1)/4<q.2) :
    ∃ u : ℕ, 0<u ∧ u<eval q t ∧ u%2=1 ∧ eval p t=4*u+1 := by
  let b := (p.1/4,(p.2-1)/4)
  let u := eval b t
  have ha : p.1=4*b.1 := by dsimp [b]; omega
  have hb : p.2=4*b.2+1 := by dsimp [b]; omega
  have he : b.1%2=0 := by dsimp [b]; omega
  have ho : b.2%2=1 := by dsimp [b]; omega
  have hu : u%2=1 := by
    have heq : u=2*((b.1/2)*t)+b.2 := by
      change b.1*t+b.2=2*((b.1/2)*t)+b.2
      rw [show b.1*t=2*((b.1/2)*t) by exact (congrArg (fun z:ℕ=>z*t) (show b.1=2*(b.1/2) by omega)).trans (Nat.mul_assoc ..)]
    rw [heq]; omega
  have hx : eval p t=4*u+1 := by
    change p.1*t+p.2=4*(b.1*t+b.2)+1
    rw [ha,hb]
    ring
  exact ⟨u,by change 0 < b.1*t+b.2; have hbpos : 0 < b.2 := h4; omega,eval_lt b q t h3 h5,hu,hx⟩

/-- Soundness for arbitrary affine path endpoint, independent of the table. -/
private theorem row_sound (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (p q : ℕ×ℕ) (t i : ℕ)
    (hp : f^[i] (eval q t)=eval p t) (hc : RowValid p q) :
    ∃ u : ℕ, 0<u ∧ u<eval q t ∧ ∃ a b : ℕ, f^[a] u=f^[b] (eval q t) := by
  rcases hc with h|⟨h1,h2,h3,h4,h5⟩
  · have hpos : 0 < eval p t := by unfold eval; omega
    exact ⟨eval p t,hpos,eval_lt p q t h.1 h.2.2,0,i,by simpa using hp.symm⟩
  · obtain ⟨u,hu,hle,hodd,heq⟩ := sidePair p q t h1 h2 h3 h4 h5
    refine ⟨u,hu,hle,1,3+i,?_⟩
    rw [Function.iterate_one,Function.iterate_add_apply,hp,heq,sideMeet f fe fo u hodd]

private def valid (r : ℕ) (i : Fin 17) : Prop :=
  (∀ j : Fin 17, j.val < i.val → (rawPair^[j.val] (3072,r)).1%2=0) ∧
  RowValid (rawPair^[i.val] (3072,r)) (3072,r)

private instance rowTestDec (r : ℕ) (i : Fin 17) : Decidable (valid r i) := by unfold valid; infer_instance

private theorem valid_sound (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (r t : ℕ) (i : Fin 17) (hc : valid r i) :
    ∃ u : ℕ, 0<u ∧ u<eval (3072,r) t ∧ ∃ a b : ℕ, f^[a] u=f^[b] (eval (3072,r) t) := by
  apply row_sound f fe fo (rawPair^[i.val] (3072,r)) (3072,r) t i.val
  · apply raw_iter_eval f fe fo
    intro j hj
    exact hc.1 ⟨j,lt_trans hj i.isLt⟩ hj
  · exact hc.2


private def residuesA : List ℕ := [27, 603, 795, 1179, 1275, 1563, 2043, 2139, 2331, 2715, 2811, 2907]
private def residuesB : List ℕ := [63, 111, 159, 231, 255, 303, 327, 447, 495, 543, 615, 639, 831, 927, 1023, 1071, 1095, 1191, 1215, 1263, 1383, 1407, 1503, 1647, 1695, 1767, 1791, 1863, 1959, 1983, 2031, 2079, 2151, 2175, 2271, 2367, 2463, 2559, 2607, 2727, 2751, 2799, 2919, 2943, 3039]
private def base (c : Fin 4) : ℕ := [15,27,39,63][c.val]!
private def certRow (k : ℕ) (c : Fin 4) : Fin 17 :=
  ⟨[6, 0, 9, 0, 0, 10, 7, 0, 6, 9, 0, 0, 0, 7, 0, 13, 6, 11, 12, 0, 0, 12, 7, 0, 6, 0, 0, 0, 9, 7, 10, 12, 6, 0, 9, 0, 11, 13, 7, 0, 6, 9, 11, 0, 0, 7, 0, 13, 6, 0, 0, 0, 0, 0, 7, 11, 6, 12, 0, 0, 9, 7, 13, 0, 6, 0, 9, 16, 0, 10, 7, 0, 6, 9, 0, 0, 12, 7, 0, 13, 6, 11, 0, 0, 0, 0, 7, 0, 6, 0, 0, 0, 9, 7, 10, 0, 6, 0, 9, 0, 11, 13, 7, 0, 6, 9, 11, 0, 0, 7, 12, 13, 6, 0, 0, 0, 0, 0, 7, 11, 6, 0, 0, 0, 9, 7, 13, 0][4*k+c.val]! % 17,Nat.mod_lt _ (by decide)⟩

private def chunk (b : ℕ) : Prop := ∀ k : Fin 4, ∀ c : Fin 4,
    let r := 96*(4*b+k.val)+base c
    r∈residuesA ∨ r∈residuesB ∨ valid r (certRow (4*b+k.val) c)

private instance chunkDec (b : ℕ) : Decidable (chunk b) := by unfold chunk; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk0 : chunk 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk1 : chunk 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk2 : chunk 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk3 : chunk 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk4 : chunk 4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk5 : chunk 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk6 : chunk 6 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem chunk7 : chunk 7 := by decide +kernel

private theorem allChunks (b : ℕ) (hb : b < 8) : chunk b := by
  have hs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases hs with h|h|h|h|h|h|h|h
  · rw [h]; exact chunk0
  · rw [h]; exact chunk1
  · rw [h]; exact chunk2
  · rw [h]; exact chunk3
  · rw [h]; exact chunk4
  · rw [h]; exact chunk5
  · rw [h]; exact chunk6
  · rw [h]; exact chunk7

private theorem coverage (k : Fin 32) (c : Fin 4) :
    let r := 96*k.val+base c
    r∈residuesA ∨ r∈residuesB ∨ ∃ i : Fin 17, valid r i := by
  have h := allChunks (k.val/4) (by omega : k.val/4<8) ⟨k.val%4,by omega⟩ c
  have he : 4*(k.val/4)+k.val%4=k.val := by omega
  change (96*(4*(k.val/4)+k.val%4)+base c)∈residuesA ∨
    (96*(4*(k.val/4)+k.val%4)+base c)∈residuesB ∨
    valid (96*(4*(k.val/4)+k.val%4)+base c) (certRow (4*(k.val/4)+k.val%4) c) at h
  rw [he] at h
  rcases h with ha|hb|hc
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr ⟨certRow k.val c,hc⟩)


private theorem smallClass : ∀ s : Fin 96, s.val%3=0 →
    (s.val%32=7 ∨ s.val%32=15 ∨ s.val%32=27 ∨ s.val%32=31) →
    s.val=15 ∨ s.val=27 ∨ s.val=39 ∨ s.val=63 := by decide +kernel

private theorem mod96Class (r : ℕ) (h3 : r%3=0)
    (h32 : r%32=7 ∨ r%32=15 ∨ r%32=27 ∨ r%32=31) :
    r%96=15 ∨ r%96=27 ∨ r%96=39 ∨ r%96=63 := by
  have h3' : r%96%3=r%3 := Nat.mod_mod_of_dvd r (by decide : 3∣96)
  have h32' : r%96%32=r%32 := Nat.mod_mod_of_dvd r (by decide : 32∣96)
  exact smallClass ⟨r%96,Nat.mod_lt _ (by decide)⟩ (h3'.trans h3) (by simpa only [h32'] using h32)



private theorem residueAssemble (P : ℕ→Prop)
    (hcover : ∀ k : Fin 32, ∀ c : Fin 4, P (96*k.val+base c))
    (r : ℕ) (hr : r < 3072) (h3 : r%3=0)
    (h32 : r%32=7 ∨ r%32=15 ∨ r%32=27 ∨ r%32=31) : P r := by
  have hmod := mod96Class r h3 h32
  let k : Fin 32 := ⟨r/96,by omega⟩
  have he : 96*k.val+r%96=r := by
    change 96*(r/96)+r%96=r
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div r 96)
  rcases hmod with h|h|h|h
  · have hk : 96*k.val+base ⟨0,by decide⟩=r := by change 96*k.val+15=r; rw [← h]; exact he
    exact Eq.mp (congrArg P hk) (hcover k ⟨0,by decide⟩)
  · have hk : 96*k.val+base ⟨1,by decide⟩=r := by change 96*k.val+27=r; rw [← h]; exact he
    exact Eq.mp (congrArg P hk) (hcover k ⟨1,by decide⟩)
  · have hk : 96*k.val+base ⟨2,by decide⟩=r := by change 96*k.val+39=r; rw [← h]; exact he
    exact Eq.mp (congrArg P hk) (hcover k ⟨2,by decide⟩)
  · have hk : 96*k.val+base ⟨3,by decide⟩=r := by change 96*k.val+63=r; rw [← h]; exact he
    exact Eq.mp (congrArg P hk) (hcover k ⟨3,by decide⟩)

private theorem classify (r : ℕ) (hr : r < 3072) (h3 : r%3=0)
    (h32 : r%32=7 ∨ r%32=15 ∨ r%32=27 ∨ r%32=31) :
    r∈residuesA ∨ r∈residuesB ∨ ∃ i : Fin 17, valid r i :=
  residueAssemble (fun z => z∈residuesA ∨ z∈residuesB ∨ ∃ i : Fin 17, valid z i)
    (fun k c => coverage k c) r hr h3 h32

private theorem least_class (f : ℕ→ℕ) (fe : ∀ x,x%2=0→f x=x/2)
    (fo : ∀ x,x%2=1→f x=3*x+1) (n : ℕ)
    (h32 : n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31)
    (h3 : n%3=0) (hmin : ∀ u : ℕ, 0<u → ∀ i j : ℕ, f^[i] u=f^[j] n → n≤u) :
    n%3072∈residuesA ∨ n%3072∈residuesB := by
  let r := n%3072
  have hr : r<3072 := Nat.mod_lt _ (by decide)
  have hm3 : r%3=0 := (Nat.mod_mod_of_dvd n (by decide : 3∣3072)).trans h3
  have hEq : r%32=n%32 := Nat.mod_mod_of_dvd n (by decide : 32∣3072)
  have hm32 : r%32=7 ∨ r%32=15 ∨ r%32=27 ∨ r%32=31 := by rw [hEq]; exact h32
  have hn : eval (3072,r) (n/3072)=n := by
    change 3072*(n/3072)+n%3072=n
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div n 3072)
  rcases classify r hr hm3 hm32 with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,hpos,hlt,a,b,he⟩ := valid_sound f fe fo r (n/3072) i hi
    rw [hn] at hlt he
    exact False.elim ((not_lt_of_ge (hmin u hpos a b he)) hlt)


def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 →
    n%3072 ∈ [27, 603, 795, 1179, 1275, 1563, 2043, 2139, 2331, 2715, 2811, 2907] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 →
    n%3072 ∈ [63, 111, 159, 231, 255, 303, 327, 447, 495, 543, 615, 639, 831, 927, 1023, 1071, 1095, 1191, 1215, 1263, 1383, 1407, 1503, 1647, 1695, 1767, 1791, 1863, 1959, 1983, 2031, 2079, 2151, 2175, 2271, 2367, 2463, 2559, 2607, 2727, 2751, 2799, 2919, 2943, 3039] →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    (∀ u : ℕ, 0 < u → ∀ i j : ℕ, collatzStep^[i] u=collatzStep^[j] n → n ≤ u) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 n hn h32 h3 hhigh hinj he hmin
  rcases least_class collatzStep fe fo n h32 h3 hmin with ha|hb
  · exact h1 n hn h32 h3 ha hhigh hinj he hmin
  · exact h2 n hn h32 h3 hb hhigh hinj he hmin

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1
