import OMAStatements.S_arxiv_2007_00182

namespace Wheel
abbrev V := Fin 256
abbrev I := Fin 17
def v (i : I) (k : ℕ) : V := Fin.ofNat 256 (15*i.val+k+1)
def nb (u : V) : List V :=
  let i : I := Fin.ofNat 17 ((u.val-1)/15)
  let a := v i
  if u = 0 then (List.finRange 17).flatMap fun t => [v t 4,v t 7] else
  match (u.val-1)%15 with
  | 0 => [v (i-1) 0,v (i-1) 3,a 1,v (i+1) 0]
  | 1 => [a 0,a 2]
  | 2 => [a 1,a 3,a 12,a 13]
  | 3 => [a 2,v (i+1) 0]
  | 4 => [0,a 5]
  | 5 => [a 4,a 6,a 8,a 11]
  | 6 => [a 5,a 7]
  | 7 => [a 6,0]
  | 8 => [a 5,a 9]
  | 9 => [a 8,a 10,a 12,a 14]
  | 10 => [a 9,a 11]
  | 11 => [a 10,a 5]
  | 12 => [a 9,a 2]
  | 13 => [a 2,a 14]
  | _ => [a 13,a 9]
def G : SimpleGraph V where
  Adj x y := y ∈ nb x ∧ x ∈ nb y ∧ x ≠ y
  symm := ⟨by rintro x y ⟨a,b,c⟩; exact ⟨b,a,c.symm⟩⟩
  loopless := ⟨by simp⟩
instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def pent (i : I) (j : Fin 4) (k : Fin 5) : V :=
  match j.val with
  | 0 => ![v i 0,v i 1,v i 2,v i 3,v (i+1) 0] k
  | 1 => ![0,v i 4,v i 5,v i 6,v i 7] k
  | 2 => ![v i 5,v i 8,v i 9,v i 10,v i 11] k
  | _ => ![v i 9,v i 12,v i 2,v i 13,v i 14] k
set_option maxRecDepth 4096 in
theorem pentAdj : ∀ i j k, G.Adj (pent i j k) (pent i j (k+1)) := by decide
abbrev C := SimpleGraph.cycleGraph 5
def sep (a b : Fin 5) := a+2=b ∨ b+2=a
def side (h a : Fin 5) : Bool := (a-h+2).val % 2 == 0
set_option maxRecDepth 4096 in
theorem pentSep : ∀ a b c d e, C.Adj a b → C.Adj b c → C.Adj c d → C.Adj d e → C.Adj e a → sep a c := by unfold sep; decide
set_option maxRecDepth 4096 in
theorem pentSide : ∀ a b c d e h, C.Adj a b → C.Adj b c → C.Adj c d → C.Adj d e → C.Adj e a → c ≠ h → side h e = !(side h a) := by decide
def idx : ℕ → I | 0 => 0 | n+1 => idx n + 1
lemma nohom (f : G →g C) : False := by
  let h := f 0
  have adj (i : I) (j : Fin 4) (k : Fin 5) := f.map_rel (pentAdj i j k)
  have hs (i : I) (j : Fin 4) := pentSep _ _ _ _ _ (adj i j 0) (adj i j 1) (adj i j 2) (adj i j 3) (adj i j 4)
  have hthree : ∀ a b c d : Fin 5, sep a b → sep b c → sep c d → d ≠ a := by unfold sep; decide
  have hne (i : I) : f (v i 2) ≠ h := hthree _ _ _ _ (hs i 1) (hs i 2) (hs i 3)
  let b (n : ℕ) := side h (f (v (idx n) 0))
  have hb (n : ℕ) : b (n+1) = !(b n) := pentSide _ _ _ _ _ h (adj (idx n) 0 0) (adj (idx n) 0 1) (adj (idx n) 0 2) (adj (idx n) 0 3) (adj (idx n) 0 4) (hne _)
  have he (n : ℕ) : b (2*n) = b 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by omega, hb (2*n+1), hb (2*n), Bool.not_not, ih]
  have hf := hb 16
  rw [show 16 = 2*8 by decide, he] at hf
  change b 0 = !(b 0) at hf
  cases hx : b 0 <;> simp [hx] at hf

def five : G.Walk 0 0 := .cons (v:=5) (by decide) (.cons (v:=6) (by decide) (.cons (v:=7) (by decide) (.cons (v:=8) (by decide) (.cons (by decide) .nil))))
lemma fiveC : five.IsCycle := by rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]; decide

def test (z : V) : ℕ → V → List V → ℕ → Bool
  | 0, x, _, d => x != z || d < 3 || d == 5
  | n+1, x, seen, d => if x = z then d < 3 || d == 5 else
      (nb x).all fun y => y < z || y ∈ seen || test z n y (x::seen) (d+1)
def check (z : V) := (nb z).all fun y => y < z || test z 14 y [] 1
lemma test_ok {z x : V} (w : G.Walk x z) (hw : w.support.Nodup) (n d : ℕ) (seen : List V)
    (hdis : ∀ u ∈ w.support, u ∉ seen) (hm : ∀ u ∈ w.support, z ≤ u) (hlen : w.length ≤ n) (hc : test z n x seen d = true) :
    d+w.length < 3 ∨ d+w.length = 5 := by
  induction w generalizing n d seen with
  | nil => cases n <;> simpa [test] using hc
  | @cons a b c hab w ih =>
    have ha : a ∉ w.support := (List.nodup_cons.mp hw).1
    have hac : a ≠ c := fun h => ha (h ▸ w.end_mem_support)
    cases n with
    | zero => simp at hlen
    | succ n =>
      simp only [test, if_neg hac, List.all_eq_true] at hc
      have hbc := hc b hab.1
      have hmem := hdis b (List.mem_cons_of_mem _ w.start_mem_support)
      have hm' (u) (hu : u ∈ w.support) := hm u (List.mem_cons_of_mem _ hu)
      simp [hmem, not_lt.mpr (hm' _ w.start_mem_support)] at hbc
      have hr := ih (List.nodup_cons.mp hw).2 n (d+1) (a::seen) (by
        intro u hu h
        rcases List.mem_cons.mp h with rfl | h
        · exact ha hu
        · exact hdis _ (List.mem_cons_of_mem _ hu) h) hm' (by simpa using hlen) hbc
      simp only [SimpleGraph.Walk.length_cons]
      omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma checked : ∀ z, check z = true := by decide +kernel
lemma shortMin {z} (w : G.Walk z z) (hc : w.IsCycle) (hl : w.length ≤ 15) (hm : ∀ u ∈ w.support, z ≤ u) : w.length = 5 := by
  have ht := hc.three_le_length
  cases w with
  | nil => simp at ht
  | cons h w =>
    have hh := (List.all_eq_true.mp (checked _)) _ h.1
    have hm' (u) (hu : u ∈ w.support) := hm u (List.mem_cons_of_mem _ hu)
    simp [not_lt.mpr (hm' _ w.start_mem_support)] at hh
    have hr := test_ok w hc.support_nodup 14 1 [] (by simp) hm' (by change w.length+1 ≤ 15 at hl; omega) hh
    simp only [SimpleGraph.Walk.length_cons] at ht ⊢
    omega
lemma short {z} (w : G.Walk z z) (hc : w.IsCycle) (hl : w.length ≤ 15) : w.length = 5 := by
  let s := w.support.toFinset
  have hs : s.Nonempty := ⟨z,List.mem_toFinset.mpr w.start_mem_support⟩
  let a := s.min' hs
  have ha : a ∈ w.support := List.mem_toFinset.mp (Finset.min'_mem s hs)
  let w' := w.rotate a ha
  have ht : w'.length = w.length := by simp [w']
  rw [← ht]
  apply shortMin _ (by simpa [w'] using hc) (by omega)
  intro u hu
  apply Finset.min'_le
  apply List.mem_toFinset.mpr
  simpa [w'] using hu

abbrev P := ℤ × ℤ
abbrev R := ℝ × ℝ
def toR (a : P) : R := (a.1,a.2)
def mix (t a b : ℝ) := (1-t)*a+t*b
def seg (a b : P) : Path (toR a) (toR b) where
  toFun t := (mix t a.1 b.1,mix t a.2 b.2)
  continuous_toFun := by unfold mix; fun_prop
  source' := by simp [mix,toR]
  target' := by simp [mix,toR]
def dot (n a : P) := n.1*a.1+n.2*a.2
def normal (a b : P) : P := (a.2-b.2,b.1-a.1)
def below (a b c d : ℤ) : Bool := max a b ≤ min c d && min a b < min c d
def gap (a b c d : ℤ) : Bool := below a b c d || below (-a) (-b) (-c) (-d)
def ngap (n a b c d : P) := gap (dot n a) (dot n b) (dot n c) (dot n d)
def clearSeg (a b c d : P) := gap a.1 b.1 c.1 d.1 || gap a.2 b.2 c.2 d.2 || ngap (normal a b) a b c d || ngap (normal c d) a b c d
def apart (a b c d : P) := clearSeg a b c d = true ∨ ∃ n, ngap n a b c d = true
lemma below_ne {a b c d : ℤ} {t s : ℝ} (ht : 0 < t) (ht' : t < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : below a b c d = true) : mix t a b ≠ mix s c d := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq, max_le_iff, min_lt_iff] at h
  let m : ℝ := (min c d : ℤ)
  have ha : (a:ℝ) ≤ m := Int.cast_le.mpr h.1.1
  have hb : (b:ℝ) ≤ m := Int.cast_le.mpr h.1.2
  have hc : m ≤ (c:ℝ) := Int.cast_le.mpr (min_le_left c d)
  have hd : m ≤ (d:ℝ) := Int.cast_le.mpr (min_le_right c d)
  have hl : mix t a b < m := by
    unfold mix
    rcases h.2 with ha'|hb'
    · have ha'' : (a:ℝ) < m := Int.cast_lt.mpr ha'
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr ha''), mul_nonneg ht.le (sub_nonneg.mpr hb)]
    · have hb'' : (b:ℝ) < m := Int.cast_lt.mpr hb'
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ha), mul_pos ht (sub_pos.mpr hb'')]
  have hr : m ≤ mix s c d := by
    unfold mix
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hc),mul_nonneg hs (sub_nonneg.mpr hd)]
  exact (hl.trans_le hr).ne
lemma gap_ne {a b c d : ℤ} {t s : unitInterval} (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) < 1) (h : gap a b c d = true) : mix t a b ≠ mix s c d := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact below_ne ht ht' s.2.1 s.2.2 h
  · intro e
    apply below_ne ht ht' s.2.1 s.2.2 h
    push_cast
    unfold mix at *
    linarith
lemma clear_ne {a b c d : P} {t s : unitInterval} (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) < 1) (h : apart a b c d) : seg a b t ≠ seg c d s := by
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change mix t a.1 b.1 = mix s c.1 d.1 at hx
  change mix t a.2 b.2 = mix s c.2 d.2 at hy
  have no (n : P) (hh : ngap n a b c d = true) : False := by
    apply gap_ne (s:=s) ht ht' hh
    unfold dot mix at *
    push_cast
    linear_combination (n.1:ℝ)*hx+(n.2:ℝ)*hy
  rcases h with h|⟨n,h⟩
  · simp only [clearSeg,Bool.or_eq_true] at h
    rcases h with ((h|h)|h)|h
    · exact gap_ne ht ht' h hx
    · exact gap_ne ht ht' h hy
    · exact no _ h
    · exact no _ h
  · exact no n h
lemma seg_inj (a b : P) (h : a ≠ b) : Function.Injective (seg a b) := by
  intro t s he
  by_contra hn
  have hn' : (t:ℝ) - s ≠ 0 := sub_ne_zero.mpr (fun h' => hn (Subtype.ext h'))
  apply h
  apply Prod.ext
  · have hx := congrArg Prod.fst he
    change mix t a.1 b.1 = mix s a.1 b.1 at hx
    have hz : ((t:ℝ)-s)*((a.1:ℝ)-b.1) = 0 := by unfold mix at hx; linarith
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn')
  · have hy := congrArg Prod.snd he
    change mix t a.2 b.2 = mix s a.2 b.2 at hy
    have hz : ((t:ℝ)-s)*((a.2:ℝ)-b.2) = 0 := by unfold mix at hy; linarith
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn')
lemma planarOf {X : Type} (G : SimpleGraph X) (pos : X → P) (hinj : Function.Injective pos)
    (hn : ∀ w, ∃ z, G.Adj w z) (hs : ∀ u v x y, G.Adj u v → G.Adj x y → ¬((u=x ∧ v=y) ∨ (u=y ∧ v=x)) → apart (pos u) (pos v) (pos x) (pos y)) : OMA.S_arxiv_2007_00182.IsPlanar G := by
  let q (e : G.edgeSet) := e.val.out
  have hq (e : G.edgeSet) : s((q e).1, (q e).2) = e.val := e.val.out_eq
  have adj (e : G.edgeSet) : G.Adj (q e).1 (q e).2 := by
    change s((q e).1, (q e).2) ∈ G.edgeSet
    rw [hq]
    exact e.property
  have inj : Function.Injective (fun u => toR (pos u)) := by
    intro a b he
    apply hinj
    apply Prod.ext
    · exact_mod_cast (show ((pos a).1:ℝ) = (pos b).1 from congrArg Prod.fst he)
    · exact_mod_cast (show ((pos a).2:ℝ) = (pos b).2 from congrArg Prod.snd he)
  let A (e : G.edgeSet) := seg (pos (q e).1) (pos (q e).2)
  have Ai (e : G.edgeSet) : Function.Injective (A e) := seg_inj _ _ (fun he => (adj e).ne (hinj he))
  refine ⟨fun u => toR (pos u), fun e => (A e).toContinuousMap, inj, Ai, ?_, ?_, ?_⟩
  · intro e
    change Sym2.map (fun u => toR (pos u)) e.val = s(A e 0,A e 1)
    rw [Path.source, Path.target]
    exact congrArg (Sym2.map (fun u => toR (pos u))) (hq e).symm
  · intro e t ht w he
    change A e t = toR (pos w) at he
    by_cases h1 : w = (q e).1
    · subst w
      have hh := Ai e (he.trans (A e).source.symm)
      exact ht.1.ne' (congrArg Subtype.val hh)
    by_cases h2 : w = (q e).2
    · subst w
      have hh := Ai e (he.trans (A e).target.symm)
      exact ht.2.ne (congrArg Subtype.val hh)
    obtain ⟨z,hz⟩ := hn w
    exact clear_ne ht.1 ht.2 (hs _ _ _ _ (adj e) hz (by tauto)) (he.trans (seg (pos w) (pos z)).source.symm)
  · intro e f h s t hs' _ he
    apply clear_ne hs'.1 hs'.2 (hs _ _ _ _ (adj e) (adj f) ?_) he
    intro hd
    apply h
    apply Subtype.ext
    exact (hq e).symm.trans ((Sym2.eq_iff.mpr hd).trans (hq f))

def ray (i : I) : P := ![(4,0),(4,2),(4,4),(2,4),(0,4),(-2,4),(-4,4),(-4,2),(-4,0),(-4,-2),(-4,-4),(-2,-4),(0,-4),(2,-4),(4,-4),(4,-2),(4,-1)] i
def coeff (k : Fin 15) : P := ![(32,0),(21,5),(12,12),(5,21),(2,1),(4,4),(2,3),(1,2),(6,5),(8,8),(6,7),(5,6),(10,9),(10,11),(9,10)] k
def pos (x : V) : P :=
  let i := Fin.ofNat 17 ((x.val-1)/15)
  let c := coeff (Fin.ofNat 15 (x.val-1))
  let a := ray i
  let b := ray (i+1)
  if x=0 then (0,0) else (c.1*a.1+c.2*b.1,c.1*a.2+c.2*b.2)
def es (i : I) := (List.finRange 4).flatMap fun j => (List.finRange 5).flatMap fun k =>
  let a := pent i j k
  let b := pent i j (k+1)
  [(a,b),(b,a)]
def ce (e f : V × V) := (e == f || e == (f.2,f.1)) || clearSeg (pos e.1) (pos e.2) (pos f.1) (pos f.2)
set_option maxRecDepth 4096 in
lemma localCert : ∀ i, (es i).all (fun e => (es i).all (ce e)) = true := by decide +kernel
set_option maxRecDepth 4096 in
lemma cover : ∀ u, (nb u).all (fun v => (List.finRange 17).any fun i => (es i).contains (u,v)) = true := by decide +kernel
lemma sector {u v : V} (h : v ∈ nb u) : ∃ i,(u,v) ∈ es i := by
  have ht := List.all_eq_true.mp (cover u) _ h
  simpa using ht
def upper (n : P) (e : V×V) := (max (dot n (pos e.1)) (dot n (pos e.2)) ≤ 0) && (min (dot n (pos e.1)) (dot n (pos e.2)) < 0)
def lower (n : P) (e : V×V) := decide (0 ≤ min (dot n (pos e.1)) (dot n (pos e.2)))
def ns (i j : I) := [i,i+1,j,j+1].flatMap fun k => [normal (0,0) (ray k),normal (ray k) (0,0)]
set_option maxRecDepth 4096 in
lemma crossCert : ∀ i j, i=j ∨ (ns i j).any (fun n => (es i).all (upper n) && (es j).all (lower n)) = true := by decide +kernel
lemma cert {u v x y : V} (h : v ∈ nb u) (h' : y ∈ nb x) (hd : ¬((u=x ∧ v=y) ∨ (u=y ∧ v=x))) : apart (pos u) (pos v) (pos x) (pos y) := by
  obtain ⟨i,hi⟩ := sector h
  obtain ⟨j,hj⟩ := sector h'
  rcases crossCert i j with he|hc
  · subst j
    have chk := List.all_eq_true.mp (List.all_eq_true.mp (localCert i) _ hi) _ hj
    simp only [ce,Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at chk
    exact Or.inl (chk.resolve_left hd)
  · obtain ⟨n,_,hn⟩ := List.any_eq_true.mp hc
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hn
    have hl := List.all_eq_true.mp l _ hi
    have hr := List.all_eq_true.mp r _ hj
    simp only [upper,Bool.and_eq_true,decide_eq_true_eq] at hl
    simp only [lower,decide_eq_true_eq] at hr
    refine Or.inr ⟨n,Bool.or_eq_true_iff.mpr (Or.inl ?_)⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (hl.1.trans hr), decide_eq_true (hl.2.trans_le hr)⟩
set_option maxRecDepth 4096 in
lemma pinj : Function.Injective pos := by change ∀ a b : V, pos a = pos b → a=b; decide +kernel
lemma planar : OMA.S_arxiv_2007_00182.IsPlanar G := by
  apply planarOf G pos pinj
  · have hh : ∀ w, G.Adj w (nb w).head! := by decide +kernel
    exact fun w => ⟨_,hh w⟩
  · exact fun _ _ _ _ h h' hd => cert h.1 h'.1 hd

lemma eg : G.egirth = (5 : ℕ∞) := by
  have hle : G.egirth ≤ ((5 : ℕ) : ℕ∞) := fiveC.egirth_le_length
  obtain ⟨z,w,hw,he⟩ := SimpleGraph.exists_egirth_eq_length.mpr (show ¬ G.IsAcyclic from fun ha => ha _ fiveC)
  rw [he] at hle
  have hwle : w.length ≤ 5 := ENat.natCast_le_natCast.mp hle
  exact he.trans (congrArg (fun n : ℕ => (n : ℕ∞)) (short w hw (by omega)))
end Wheel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_00182.main) := by
  intro h
  obtain ⟨f⟩ := h 5 (by decide) (by decide) Wheel.V Wheel.G Wheel.planar Wheel.eg (by
    intro z w hw hlo
    change 15 < w.length
    by_contra! hhi
    exact (ne_of_gt hlo) (Wheel.short w hw hhi))
  exact Wheel.nohom f
