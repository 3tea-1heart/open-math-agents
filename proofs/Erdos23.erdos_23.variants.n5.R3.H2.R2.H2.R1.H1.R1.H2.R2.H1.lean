import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2

-- Step Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R1.H1.R1.H2.R2
-- 8-vertex flag-algebra / packed-integer Lean verification framework adapted from PR #271492 by @lastguru-net.
-- Dual certificate for `0 ≤ m ≤ 89` (`edges G ≤ 178`, `.upper 178` + single 4-root `32`) computed by our swarm.

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with at most 89 edges

This closes hypothesis `H1` (`78 ≤ m ≤ 89`, `156 ≤ A ≤ 178`) — and in fact every
triangle-free graph on `Fin 25` with at most `89` edges (`edges G ≤ 178`) — using
the packed-integer 8-vertex flag-algebra verification engine adapted from PR #271492
by `@lastguru-net`, extended with an `.upper` edge-bound rule (`n - pairScore`).

Assume every cut loses at least 26 edges (`52 ≤ loss G c`). Sum 192 six-vertex-rooted
inequalities (24 `.upper 178`, 67 `.cut`, 101 `.square`) across 36 six-vertex roots,
plus 23 rank-1 Gram factors on the single four-vertex root with one edge (`r = 32`,
using the exact orbit multiplicities 342, 38, and 2). Every one of the 410
triangle-free eight-vertex types receives a strictly negative packed-integer
coefficient (`max = -11,417,477,220 < 0` at `bits = 60`), contradicting the
existence of an eight-vertex induced subgraph.
-/

open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

noncomputable def sample {V : Type} (G : SimpleGraph V) {n : ℕ} (a : Fin n → V) : Mat n :=
  fun i j => decide (G.Adj (a i) (a j))

def on {n m : ℕ} (A : Mat n) (p : Fin m → Fin n) : Mat m := fun i j => A (p i) (p j)

noncomputable def loss {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

noncomputable def edges {V : Type} [Fintype V] (G : SimpleGraph V) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v then 1 else 0

lemma sum_append {V : Type} [Fintype V] {k r : ℕ} (f : (Fin (k+r) → V) → ℤ) :
    ∑ a, f a = ∑ p : Fin k → V, ∑ q : Fin r → V, f (Fin.append p q) := by
  rw [← (Fin.appendEquiv k r).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_two {V : Type} [Fintype V] (f : V → V → ℤ) :
    ∑ q : Fin 2 → V, f (q 0) (q 1) = ∑ u, ∑ v, f u v := by
  rw [← Fintype.sum_prod_type (f := fun z : V × V => f z.1 z.2)]
  exact (finTwoArrowEquiv V).sum_comp (fun z : V × V => f z.1 z.2)

def Good {n : ℕ} (a : Mat n) : Prop :=
  (∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧
  (∀ i j k, a i j = true → a i k = true → a j k = false)

def Reindex {n : ℕ} (a b : Mat n) := ∃ σ : Equiv.Perm (Fin n), on a σ = b

lemma reindex_trans {n : ℕ} {a b c : Mat n} (ab : Reindex a b) (bc : Reindex b c) : Reindex a c := by
  obtain ⟨p,hp⟩ := ab
  obtain ⟨q,hq⟩ := bc
  refine ⟨q.trans p, ?_⟩
  change on (on a p) q = c
  rwa [hp]

lemma good_on {n k : ℕ} {A : Mat n} (h : Good A) (p : Fin k → Fin n) : Good (on A p) :=
  ⟨fun i => h.1 (p i), fun i j => h.2.1 (p i) (p j),
    fun i j k => h.2.2 (p i) (p j) (p k)⟩

lemma good_sample {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {n : ℕ} (a : Fin n → V) : Good (sample G a) := by
  classical
  refine ⟨fun i => by simp [sample], fun i j => by rw [sample, sample, SimpleGraph.adj_comm], ?_⟩
  intro i j k hij hik
  simp only [sample, decide_eq_true_eq] at hij hik
  simp only [sample, decide_eq_false_iff_not]
  intro hjk
  exact hG {a i,a j,a k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)

def fastBit (e i : ℕ) : Bool := decide (e / 2^i % 2 = 1)

lemma fastBit_eq (e i : ℕ) : fastBit e i = e.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

def traceCode {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (List.finRange n).foldr (fun i z => z * 2 + (if a i then 1 else 0)) 0

def newVertex {n : ℕ} (A : Mat n) (nb : Fin n → Bool) : Mat (n+1) :=
  fun i j => Fin.lastCases (Fin.lastCases false nb j)
    (fun u => Fin.lastCases (nb u) (A u) j) i

@[simp] lemma newVertex_org_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x y : Fin n) :
    newVertex A nb x.castSucc y.castSucc = A x y := by simp [newVertex]

@[simp] lemma newVertex_last_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb (Fin.last n) x.castSucc = nb x := by simp [newVertex]

@[simp] lemma newVertex_org_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb x.castSucc (Fin.last n) = nb x := by simp [newVertex]

@[simp] lemma newVertex_last_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) :
    newVertex A nb (Fin.last n) (Fin.last n) = false := by simp [newVertex]

def freezeLast {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun u => (p u).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun u => (p.symm u).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

lemma extend_reindex {n : ℕ} {A : Mat (n+1)} (hA : Good A) {x : Mat n}
    (hi : Reindex (on A Fin.castSucc) x) :
    ∃ b : Fin n → Bool, Reindex A (newVertex x b) ∧ Good (newVertex x b) := by
  obtain ⟨p, hp⟩ := hi
  let b (u : Fin n) : Bool := A (p u).castSucc (Fin.last n)
  have he : on A (freezeLast p) = newVertex x b := by
    funext u v
    refine Fin.lastCases (motive := fun u => on A (freezeLast p) u v = newVertex x b u v) ?_ (fun u => ?_) u
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) (Fin.last n) v = newVertex x b (Fin.last n) v) ?_ (fun v => ?_) v
      · simpa [on,freezeLast] using hA.1 (Fin.last n)
      · simpa [on,freezeLast,b] using hA.2.1 (Fin.last n) (p v).castSucc
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) u.castSucc v = newVertex x b u.castSucc v) ?_ (fun v => ?_) v
      · simp [on,freezeLast,b]
      · have hv := congrFun (congrFun hp u) v
        simpa [on,freezeLast] using hv
  exact ⟨b, ⟨freezeLast p, he⟩, he ▸ good_on hA (freezeLast p)⟩

/-- Checked transition tables encode images of the vertices, not unverified
    claims that two graph numbers are isomorphic. -/
def jumpAt (n : ℕ) (js : Array ℕ) (i s : ℕ) : ℕ :=
  let r := js[i]?.getD 0
  if n < 7 then (r / 2 ^ (s * (4*n + 16))) % (2 ^ (4*n + 16))
  else
    -- A byte below 128 gives a forbidden edge. Otherwise it indexes
    -- a permutation and target stored after the row of mask bytes.
    let d := r / 2^(8*s) % 256
    if d < 128 then d else
      let w := if n = 7 then 35 else 41
      (r / 2^((if n = 7 then 512 else 1024) + (d-128)*w)) % 2^w

def targetAt (n : ℕ) (j : ℕ) : ℕ := j / 2 ^ (4*n)

def imageAt {n : ℕ} (j : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  Fin.ofNat n ((j / 2 ^ (4*i.val)) % 16)

def injTest {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => (f i != f j) || i == j))

lemma injTest_sound {n : ℕ} {f : Fin n → Fin n}
    (h : injTest f = true) : Function.Injective f := by
  simp only [injTest, List.all_eq_true, List.mem_finRange, forall_const] at h
  intro i j eq
  simpa [eq] using h i j

def independenceTest {n : ℕ} (a : Mat n) (s : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => !(s i && s j && a i j)))

lemma independence_of_good {n : ℕ} {a : Mat n} {s : Fin n → Bool}
    (h : Good (newVertex a s)) : independenceTest a s = true := by
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro i j
  have hno : s i = true → s j = true → a i j = false := by
    simpa using h.2.2 (Fin.last n) i.castSucc j.castSucc
  grind

lemma traceCode_cons {n : ℕ} (b : Bool) (a : Fin n → Bool) :
    traceCode (Fin.cons b a) = Nat.bit b (traceCode a) := by
  cases b <;> simp [traceCode, List.finRange_succ, List.foldr_map, Nat.bit, Nat.mul_comm]

lemma traceCode_lt {n : ℕ} (a : Fin n → Bool) : traceCode a < 2 ^ n := by
  induction n with
  | zero => simp [traceCode]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    exact Nat.bit_lt_two_pow_succ_iff.mpr (ih (Fin.tail a))

lemma traceCode_testBit {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (traceCode a).testBit i = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact (Nat.testBit_bit_succ j.val (a 0) (traceCode (Fin.tail a))).trans (ih _ _)

def scan (test : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => test (start+j))

lemma scan_cat {t : ℕ → Bool} {s m n : ℕ}
    (h₁ : scan t s m = true) (h₂ : scan t (s+m) n = true) : scan t s (m+n) = true := by
  simp only [scan,List.all_eq_true,List.mem_range] at *
  intro j hj
  by_cases h : j < m
  · exact h₁ j h
  · rw [show s+j = s+m+(j-m) by omega]
    exact h₂ (j-m) (by omega)

def tri (n : ℕ) : ℕ := n.choose 2

def pos (i j : ℕ) : ℕ := tri (max i j) + min i j

def colex (n e : ℕ) : Mat n := fun i j =>
  if i = j then false else fastBit e (pos i.val j.val)

lemma pos_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) : pos i j < tri n := by
  have hw : max i j + 1 ≤ n := by omega
  have ht := Nat.choose_le_choose 2 hw
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at ht
  have hm : min i j < max i j := by omega
  have hh : (max i j).choose 2 + max i j ≤ n.choose 2 := by
    simpa only [Nat.add_comm,Nat.reduceSucc] using ht
  exact lt_of_lt_of_le (Nat.add_lt_add_left hm ((max i j).choose 2)) hh

def appendCode (n e s : ℕ) : ℕ := e + 2^(tri n)*s

lemma read_append {n e : ℕ} (he : e < 2^(tri n)) (s : ℕ) :
    colex (n+1) (appendCode n e s) = newVertex (colex n e) (fun u => fastBit s u) := by
  have hP : appendCode n e s = (s <<< tri n) ||| e := by
    rw [←Nat.shiftLeft_add_eq_or_of_lt he, Nat.shiftLeft_eq]
    unfold appendCode
    ac_rfl
  funext u v
  refine Fin.lastCases (motive := fun u => colex (n+1) (appendCode n e s) u v =
      newVertex (colex n e) (fun u => fastBit s u) u v) ?_ (fun u => ?_) u
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) (Fin.last n) v =
      newVertex (colex n e) (fun u => fastBit s u) (Fin.last n) v) ?_ (fun v => ?_) v
    · simp [colex]
    · have hne : Fin.last n ≠ v.castSucc := (Fin.castSucc_ne_last _).symm
      simp only [colex, hne, if_false, newVertex_last_org, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP, Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos n v.val = tri n + v.val := by simp [pos]
      rw [hp, Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n + v.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) u.castSucc v =
      newVertex (colex n e) (fun u => fastBit s u) u.castSucc v) ?_ (fun v => ?_) v
    · have hne : u.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
      simp only [colex, hne, if_false, newVertex_org_last, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos u.val n = tri n + u.val := by simp [pos]
      rw [hp,Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n+u.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
    · by_cases h : u=v
      · subst v; simp [colex]
      · have hh := pos_lt u.isLt v.isLt (fun h' => h (Fin.ext h'))
        simp only [colex,Fin.castSucc_inj,h,if_false,newVertex_org_org,Fin.val_castSucc]
        rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
        simp [show ¬tri n ≤ pos u.val v.val by omega]

def checkUpper (n a b : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j =>
    if i < j then colex n a (f i) (f j) == colex n b i j else true))

lemma checkUpper_sound {n a b : ℕ} {f : Fin n → Fin n} (h : checkUpper n a b f = true) :
    on (colex n a) f = colex n b := by
  have hsym (x : ℕ) (i j : Fin n) : colex n x i j = colex n x j i := by
    simp [colex,pos,min_comm,max_comm,eq_comm]
  funext i j
  change colex n a (f i) (f j) = colex n b i j
  simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const] at h
  by_cases hh : i < j
  · simpa only [hh,if_true,beq_iff_eq] using h i j
  · by_cases hw : i = j
    · subst j; simp [colex]
    · have hq : j < i := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hw)
      rw [hsym a,hsym b]
      simpa only [hq,if_true,beq_iff_eq] using h j i

def fastChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  if h : i < ar.size then
   let a := ar[i]'h
   if independenceTest (colex n a) (fun u => fastBit s u) then
     let j := jumpAt (n+1) js i s
     let t := targetAt (n+1) j
     let f := imageAt (n := n+1) j
     (t < arr.size) && injTest f && checkUpper (n+1) (appendCode n a s) arr[t]! f
   else true
  else true

lemma colex_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (fastChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  intro A hA
  obtain ⟨i,hi⟩ := old (on A Fin.castSucc) (good_on hA Fin.castSucc)
  obtain ⟨s,hs,hg⟩ := extend_reindex hA hi
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hcheck := ch i.val i.isLt (traceCode s) (traceCode_lt s)
  have he (u : Fin n) : fastBit (traceCode s) u = s u :=
    (fastBit_eq _ _).trans (traceCode_testBit s u)
  have ha : independenceTest (colex n ar[i.val]) s = true := independence_of_good hg
  simp only [fastChecked,dif_pos i.isLt] at hcheck
  rw [show (fun u : Fin n => fastBit (traceCode s) u) = s from funext he, ha] at hcheck
  let j := jumpAt (n+1) js i.val (traceCode s)
  change ((decide (targetAt (n+1) j < arr.size) && injTest (imageAt (n := n+1) j)) &&
    checkUpper (n+1) (appendCode n ar[i.val] (traceCode s)) arr[targetAt (n+1) j]! (imageAt j)) = true at hcheck
  have hpair := Bool.and_eq_true_iff.mp hcheck
  have hinj := Bool.and_eq_true_iff.mp hpair.1
  have ht := of_decide_eq_true hinj.1
  have hp := hinj.2
  have heq := hpair.2
  let p := Equiv.ofBijective (imageAt (n := n+1) j)
    ⟨injTest_sound hp,Finite.surjective_of_injective (injTest_sound hp)⟩
  refine ⟨⟨targetAt (n+1) j,ht⟩, reindex_trans hs ⟨p,?_⟩⟩
  have hq := checkUpper_sound heq
  have hh : ar[i.val] < 2 ^ tri n := hr i
  rw [read_append hh (traceCode s)] at hq
  simp only [he] at hq
  exact hq.trans (congrArg (colex (n+1)) (getElem!_pos arr (targetAt (n+1) j) ht))

def cr0 : Array ℕ := #[
  0
]

def cr1 : Array ℕ := #[
  0
]

def cj1 : Array ℕ := #[
  0x0
]

def cr2 : Array ℕ := #[
  0, 1
]

def cj2 : Array ℕ := #[
  0x110000010
]

def cr3 : Array ℕ := #[
  0, 4, 6
]

def cj3 : Array ℕ := #[
  0x2210000121000012010000210,
  0x212000020210001102
]

def cr4 : Array ℕ := #[
  0, 32, 48, 56, 12, 44, 30
]

def cj4 : Array ℕ := #[
  0x3321000023210000232010001321000023102000131200001302100003210,
  0x532100002231000053120000213200004321000012130,
  0x3231000063210000521300005203100022103
]

def cr5 : Array ℕ := #[
  0, 512, 768, 896, 960, 224, 672, 736, 160, 504, 432, 496, 368, 236
]

def cj5 : Array ℕ := #[
  0x443210000343210000343201000243210000343102000243120000243021000143210000342103000242130000242031000142310000241032000141320000140321000043210,
  0x743210000643210000643201000234210000742310000642310000642301000224310000543210000843210000843201000132410,
  0x734021000334210000b43210000a43210000c43210000632410000c43120000631420000534021000232140,
  0x434210000943210000b34210000b34201000732410000b34102000731420000730421000332104,
  0xc32410000000000000c31420000000000000532140000000000000000000000c20431000523041000c10432000513042000502143000832104,
  0xb31420000000000000732140000000000000000000000b20431000723041000d43210000c31240000c20341000632104,
  0x932410000000000000000000000000000000b32104000000000000000000000000000000b23104000910432000b10324000b01324000a32104
]

def cr6 : Array ℕ := #[
  0, 16384, 24576, 28672, 30720, 31744, 6656, 24064, 7680, 20992, 23040, 4608, 13056, 11008, 15104, 14208,
  15232, 20224, 3840, 12032, 16128, 16256, 16320, 12000, 22176, 2272, 10464, 7904, 18080, 3296, 11488, 7840,
  6816, 7672, 5616, 6648, 3440, 1184
]

def cj6 : Array ℕ := #[
  0x55432100004543210000454320100035432100004543102000354312000035430210002543210000454210300035421300003542031000254231000035410320002541320000254032100015432100004532104000353214000035320410002532410000353104200025314200002530421000153421000035210430002521430000252043100015243100002510432000151432000015043210000543210,
  0x7543210000a543210000a5432010009543210000a5431020009543120000954302100024532100007534210000a534210000a5342010009534210000a534102000953412000095340210002354210000854321000065432100006543201000b5432100006543102000b543120000b5430210001435210,
  0x11543210000a451320000a45032100034532100014543210000e543210000e543201000c5432100013543210000d543210000d54320100094352100013542310000d542310000d54230100094253100012543210000645132000064503210002432510,
  0x7450321000445321000155432100010543210000f543210000e453210000f543120000e4531200013453021000a435210000f542130000e4521300013452031000a4253100013451032000a41532000084503210003432150,
  0x54532100016543210001545321000154532010014453210001545310200144531200014453021000743521000154521030014452130001445203100074253100014451032000741532000074053210004432105,
  0x13435210000000000000000000000000000000001342531000000000000000000000000000000000084325100000000000000000000000000000000000000000001e543210001a543210001a5432010012435210001e542310001a542310001a5423010012425310001d543210001954321000195432010006432105,
  0x18543210000e42531000000000000000000000001c543210000a43251000000000000000000000000000000000000000000018534120000e315420001c534120000a341520001f5432100020543210001a354120000d423510001a453210000d31452000192450310009432150,
  0x14425310000000000000000000000000000000000743251000000000000000000000000000000000000000000017543210001843512000184350210011435210001b543210001f452310001f4523010013423510001e453210001c341502001c340512000a432105,
  0x1c453201000d43521000000000000000000000001c452301000d42531000000000000000000000001915324000064325100000000000000000000000000000000000000000001c351402000d31542000192541300006341520001c251403000d21543000193541200006241530001945321000061325400025543210000b432150,
  0x16435210000000000000000000000000000000000000000000000000000000000000000000000000154321050000000000000000000000000000000000000000000000000000000000000000000000001534210500215432100023543210002354320100174325100023543102001743152000174305210010432105,
  0x174350210010435210000000000000000000000000000000000000000000000000000000000000001e435021000e432150000000000000000000000000000000000000000000000000000000000000001e345021000e34215000172150430010215430001e215043000e214350001e125043000e124350001d435021000c432150,
  0x1543521000000000000000000000000000000000000000000000000000000000000000000000000014432150000000000000000000000000000000000000000000000000000000000000001b435021000f432150002335421000172140530022543210001842315000225431200018413250001e430521000e432105,
  0xf43521000000000000000000000000000000000000000000000000000001f43152000000000000013432150000000000000000000000000000000000000000000000000000000000000001f34052100133420510022453210001e214053001e203154001c4231500024543210001a341520001a430521000d432105,
  0x1b432150000000000000000000000000000000001b423051000000000000000000000000000000001f43210500000000000000000000000000000000000000000000000000001b3140520000000000001f34120500000000000000000000001b204153001f240315001b103254001f130425001f0214350020432105
]

lemma ccover0 : ∀ A : Mat 0, Good A → ∃ i : Fin cr0.size, Reindex A (colex 0 cr0[i]) := by
  intro A _
  exact ⟨⟨0,by decide +kernel⟩, Equiv.refl _, funext fun i => i.elim0⟩

def CVerify1 (i : ℕ) : Bool := scan (fastChecked 0 cr0 cr1 cj1 i) 0 (2^0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked1 : scan CVerify1 0 cr0.size = true := by
  have cblock1_0 : scan CVerify1 0 1 = true := by decide +kernel
  change scan CVerify1 0 1 = true
  exact cblock1_0

lemma ccover1 : ∀ A : Mat 1, Good A → ∃ i : Fin cr1.size, Reindex A (colex 1 cr1[i]) := by
  exact colex_cover_step cr0 cr1 cj1 (by decide +kernel) ccover0 cchecked1

def CVerify2 (i : ℕ) : Bool := scan (fastChecked 1 cr1 cr2 cj2 i) 0 (2^1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked2 : scan CVerify2 0 cr1.size = true := by
  have cblock2_0 : scan CVerify2 0 1 = true := by decide +kernel
  change scan CVerify2 0 1 = true
  exact cblock2_0

lemma ccover2 : ∀ A : Mat 2, Good A → ∃ i : Fin cr2.size, Reindex A (colex 2 cr2[i]) := by
  exact colex_cover_step cr1 cr2 cj2 (by decide +kernel) ccover1 cchecked2

def CVerify3 (i : ℕ) : Bool := scan (fastChecked 2 cr2 cr3 cj3 i) 0 (2^2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked3 : scan CVerify3 0 cr2.size = true := by
  have cblock3_0 : scan CVerify3 0 1 = true := by decide +kernel
  have cblock3_1 : scan CVerify3 1 1 = true := by decide +kernel
  change scan CVerify3 0 2 = true
  exact scan_cat (m := 1) (n := 1) cblock3_0 (cblock3_1)

lemma ccover3 : ∀ A : Mat 3, Good A → ∃ i : Fin cr3.size, Reindex A (colex 3 cr3[i]) := by
  exact colex_cover_step cr2 cr3 cj3 (by decide +kernel) ccover2 cchecked3

def CVerify4 (i : ℕ) : Bool := scan (fastChecked 3 cr3 cr4 cj4 i) 0 (2^3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked4 : scan CVerify4 0 cr3.size = true := by
  have cblock4_0 : scan CVerify4 0 1 = true := by decide +kernel
  have cblock4_1 : scan CVerify4 1 1 = true := by decide +kernel
  have cblock4_2 : scan CVerify4 2 1 = true := by decide +kernel
  change scan CVerify4 0 3 = true
  exact scan_cat (m := 1) (n := 2) cblock4_0 (scan_cat (m := 1) (n := 1) cblock4_1 (cblock4_2))

lemma ccover4 : ∀ A : Mat 4, Good A → ∃ i : Fin cr4.size, Reindex A (colex 4 cr4[i]) := by
  exact colex_cover_step cr3 cr4 cj4 (by decide +kernel) ccover3 cchecked4

def CVerify5 (i : ℕ) : Bool := scan (fastChecked 4 cr4 cr5 cj5 i) 0 (2^4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked5 : scan CVerify5 0 cr4.size = true := by
  have cblock5_0 : scan CVerify5 0 1 = true := by decide +kernel
  have cblock5_1 : scan CVerify5 1 1 = true := by decide +kernel
  have cblock5_2 : scan CVerify5 2 1 = true := by decide +kernel
  have cblock5_3 : scan CVerify5 3 1 = true := by decide +kernel
  have cblock5_4 : scan CVerify5 4 1 = true := by decide +kernel
  have cblock5_5 : scan CVerify5 5 1 = true := by decide +kernel
  have cblock5_6 : scan CVerify5 6 1 = true := by decide +kernel
  change scan CVerify5 0 7 = true
  exact scan_cat (m := 1) (n := 6) cblock5_0 (scan_cat (m := 1) (n := 5) cblock5_1 (scan_cat (m := 1) (n := 4) cblock5_2 (scan_cat (m := 1) (n := 3) cblock5_3 (scan_cat (m := 1) (n := 2) cblock5_4 (scan_cat (m := 1) (n := 1) cblock5_5 (cblock5_6))))))

lemma ccover5 : ∀ A : Mat 5, Good A → ∃ i : Fin cr5.size, Reindex A (colex 5 cr5[i]) := by
  exact colex_cover_step cr4 cr5 cj5 (by decide +kernel) ccover4 cchecked5

def CVerify6 (i : ℕ) : Bool := scan (fastChecked 5 cr5 cr6 cj6 i) 0 (2^5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked6 : scan CVerify6 0 cr5.size = true := by
  have cblock6_0 : scan CVerify6 0 1 = true := by decide +kernel
  have cblock6_1 : scan CVerify6 1 1 = true := by decide +kernel
  have cblock6_2 : scan CVerify6 2 1 = true := by decide +kernel
  have cblock6_3 : scan CVerify6 3 1 = true := by decide +kernel
  have cblock6_4 : scan CVerify6 4 1 = true := by decide +kernel
  have cblock6_5 : scan CVerify6 5 1 = true := by decide +kernel
  have cblock6_6 : scan CVerify6 6 1 = true := by decide +kernel
  have cblock6_7 : scan CVerify6 7 1 = true := by decide +kernel
  have cblock6_8 : scan CVerify6 8 1 = true := by decide +kernel
  have cblock6_9 : scan CVerify6 9 1 = true := by decide +kernel
  have cblock6_10 : scan CVerify6 10 1 = true := by decide +kernel
  have cblock6_11 : scan CVerify6 11 1 = true := by decide +kernel
  have cblock6_12 : scan CVerify6 12 1 = true := by decide +kernel
  have cblock6_13 : scan CVerify6 13 1 = true := by decide +kernel
  change scan CVerify6 0 14 = true
  exact scan_cat (m := 1) (n := 13) cblock6_0 (scan_cat (m := 1) (n := 12) cblock6_1 (scan_cat (m := 1) (n := 11) cblock6_2 (scan_cat (m := 1) (n := 10) cblock6_3 (scan_cat (m := 1) (n := 9) cblock6_4 (scan_cat (m := 1) (n := 8) cblock6_5 (scan_cat (m := 1) (n := 7) cblock6_6 (scan_cat (m := 1) (n := 6) cblock6_7 (scan_cat (m := 1) (n := 5) cblock6_8 (scan_cat (m := 1) (n := 4) cblock6_9 (scan_cat (m := 1) (n := 3) cblock6_10 (scan_cat (m := 1) (n := 2) cblock6_11 (scan_cat (m := 1) (n := 1) cblock6_12 (cblock6_13)))))))))))))

lemma ccover6 : ∀ A : Mat 6, Good A → ∃ i : Fin cr6.size, Reindex A (colex 6 cr6[i]) := by
  exact colex_cover_step cr5 cr6 cj6 (by decide +kernel) ccover5 cchecked6

end E23Certificate

/- Splitting and symmetrising the sum over ordered tuples of distinct vertices. -/
open scoped Classical BigOperators
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma inj_append_pair {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (p : Fin k → V) (u v : V) :
    Function.Injective (Fin.append p ![u,v]) ↔
    Function.Injective p ∧ u ∈ (univ \ univ.image p) ∧ v ∈ (univ \ univ.image p).erase u := by
  have two : Function.Injective ![u,v] ↔ v ≠ u := by
    constructor
    · exact fun h => h.ne (show (1 : Fin 2) ≠ 0 by decide)
    · intro h i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h e.symm).elim
      · exact (h e).elim
      · rfl
  simp only [Fin.append_injective_iff,two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_erase, mem_sdiff, mem_univ, mem_image, true_and,
    not_exists, ← ne_eq, forall_and]
  tauto

lemma sum_append_distinct {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : (Fin (k+2) → V) → ℤ) :
    (∑ a : Fin (k+2) → V with Function.Injective a, f a) =
      ∑ p : Fin k → V with Function.Injective p, ∑ u ∈ (univ \ univ.image p),
        ∑ v ∈ (univ \ univ.image p).erase u, f (Fin.append p ![u,v]) := by
  have split (g : (Fin 2 → V) → ℤ) : ∑ q, g q = ∑ u, ∑ v, g ![u,v] := by
    rw [← sum_two (fun u v => g ![u,v])]
    refine sum_congr rfl fun q _ => congrArg g ?_
    funext i
    fin_cases i <;> rfl
  have full (s : Finset V) (g : V → ℤ) :
      ∑ x ∈ s, g x = ∑ x, if x ∈ s then g x else 0 := by
    rw [← sum_filter]
    simp
  rw [sum_filter, sum_append, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [split, full (univ \ univ.image p)]
  simp only [inj_append_pair, ite_and]
  by_cases hp : Function.Injective p
  · rw [if_pos hp]
    refine sum_congr rfl fun u _ => ?_
    rw [full ((univ \ univ.image p).erase u)]
    by_cases hu : u ∈ (univ \ univ.image p) <;> simp [hp,hu]
  · simp [hp]

end E23Certificate

/- Rooted cuts, density bounds and squares on ordered pairs of distinct outside vertices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

inductive Rule (gate : ℤ → Prop) where
  | cut (c : Fin 6 → Bool) (f : ℕ → Bool)
  | density (bound : ∀ t, gate t → t = 200)
  | lower (n : ℤ) (bound : ∀ t, gate t → n ≤ t)
  | upper (n : ℤ) (bound : ∀ t, gate t → t ≤ n)
  | square (z : ℕ → ℤ)

/-- Count ordered pairs in the root, and scale the other two pieces so that
the average over all 19 ⋅ 18 choices outside the root is the full total. -/
def pairScore (r : Fin 6 → Fin 6 → ℤ) (a : Fin 6 → ℤ) (b : ℤ) : ℤ :=
  (∑ i, ∑ j, r i j) + 38 * (∑ i, a i) + 342 * b

def score (R : Mat 6) (a b : Fin 6 → Bool) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      pairScore (fun i j => if R i j ∧ c i = c j then 1 else 0)
        (fun i => if a i ∧ c i = f (traceCode a) then 1 else 0)
        (if e ∧ f (traceCode a) = f (traceCode b) then 1 else 0) - 52
  | .density _ =>
      200 - pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0)
  | .lower n _ =>
      pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0) - n
  | .upper n _ =>
      n - pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0)
  | .square z => z (traceCode a)^2 + 18 * z (traceCode a) * z (traceCode b)

variable {V : Type} [DecidableEq V]

lemma outside_const (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    (∑ u ∈ s, ∑ _v ∈ s.erase u, z u) = 18 * ∑ u ∈ s, z u := by
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  simp [card_erase_of_mem hu, hs]

lemma outside_square (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    0 ≤ ∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v) := by
  have hw : (∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v)) =
      18 * (∑ u ∈ s, z u) * (∑ u ∈ s, z u) := by
    rw [show 18 * (∑ u ∈ s, z u) = ∑ u ∈ s, 18 * z u from mul_sum _ _ _, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_add_distrib, sum_const, card_erase_of_mem hu, hs, ← mul_sum,
      ← sum_erase_add s z hu]
    norm_num
    ring
  rw [hw, mul_assoc]
  exact mul_nonneg (by decide) (mul_self_nonneg _)

variable [Fintype V]

lemma pairScore_sum (p : Fin 6 → V) (hp : Function.Injective p)
    (hs : (univ \ univ.image p).card = 19) (w : V → V → ℤ)
    (ws : ∀ u v, w u v = w v u) (wd : ∀ u, w u u = 0) :
    (∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v)) =
    342 * ∑ u, ∑ v, w u v := by
  let s := univ \ univ.image p
  have split (g : V → ℤ) : (∑ u, g u) = (∑ i, g (p i)) + ∑ u ∈ s, g u := by
    rw [← sum_image (f := g) hp.injOn]
    rw [add_comm]
    exact (sum_sdiff (subset_univ (univ.image p))).symm
  have diag (u : V) (hu : u ∈ s) : (∑ v ∈ s.erase u, w u v) = ∑ v ∈ s, w u v :=
    by simpa [wd u] using sum_erase_add s (w u) hu
  have total : (∑ u, ∑ v, w u v) =
      (∑ i, ∑ j, w (p i) (p j)) + 2 * (∑ u ∈ s, ∑ i, w (p i) u) +
        ∑ u ∈ s, ∑ v ∈ s.erase u, w u v := by
    rw [split (fun u => ∑ v, w u v)]
    simp_rw [split (w _)]
    rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := s)]
    have cr : (∑ u ∈ s, ∑ i, w u (p i)) = ∑ u ∈ s, ∑ i, w (p i) u :=
      sum_congr rfl fun u _ => sum_congr rfl fun i _ => ws _ _
    rw [cr, sum_congr rfl diag]
    ring
  rw [total]
  simp only [pairScore, sum_add_distrib, ← mul_sum]
  rw [outside_const s hs (fun _ => ∑ i, ∑ j, w (p i) (p j)),
    outside_const s hs (fun u => ∑ i, w (p i) u)]
  rw [sum_const, show s.card = 19 from hs]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (p : Fin 6 → V) (hp : Function.Injective p) (r : Rule gate) :
    0 ≤ ∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      score (sample G p) (fun i => decide (G.Adj (p i) u))
        (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r := by
  let s := univ \ univ.image p
  have hs : s.card = 19 := by
    rw [show s = univ \ univ.image p from rfl, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hp, card_univ, card_univ, card, Fintype.card_fin]
  let a (u : V) (i : Fin 6) := decide (G.Adj (p i) u)
  have hc (z : ℤ) : (∑ u ∈ s, ∑ _v ∈ s.erase u, z) = 342 * z := by
    rw [outside_const s hs (fun _ => z), sum_const, hs, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  cases r with
  | square z => exact outside_square s hs (fun u => z (traceCode (a u)))
  | density bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc 200, pairScore_sum p hp hs w ws wd, show (∑ u, ∑ v, w u v) = 200 from bd _ hi]
    exact sub_nonneg.mpr le_rfl
  | lower n bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc n, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (bd _ hi) (by decide))
  | upper n bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc n, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (bd _ hi) (by decide))
  | cut b f =>
    let c (u : V) := if h : ∃ i, p i = u then b h.choose else f (traceCode (a u))
    have cr (i : Fin 6) : c (p i) = b i := by
      have h : ∃ j, p j = p i := ⟨i,rfl⟩
      simp only [c, dif_pos h, hp h.choose_spec]
    have co (u : V) (hu : u ∈ s) : c u = f (traceCode (a u)) := by
      have h : ¬∃ i, p i = u := by simpa [s] using hu
      exact dif_neg h
    let w (u v : V) : ℤ := if G.Adj u v ∧ c u = c v then 1 else 0
    have ws (u v : V) : w u v = w v u := by
      simp only [w, SimpleGraph.adj_comm, eq_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    have h : (∑ u ∈ s, ∑ v ∈ s.erase u,
        score (gate := gate) (sample G p) (a u) (a v) (decide (G.Adj u v)) (.cut b f)) =
        ∑ u ∈ s, ∑ v ∈ s.erase u,
          (pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v) - 52) := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      simp only [score, w, cr, co u hu, co v (mem_of_mem_erase hv),
        a, sample, decide_eq_true_eq]
    rw [h]
    simp only [sum_sub_distrib]
    rw [hc 52, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (no c) (by decide))

end E23Certificate

/- Evaluate the rules directly on the two encoded traces.
The root counts are independent of both traces, and the counts between
the root and the first outside vertex do not depend on the second. -/
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma traceCode_fastBit {n s : ℕ} (hs : s < 2^n) :
    traceCode (fun u : Fin n => fastBit s u) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [show (traceCode (fun u : Fin n => fastBit s u)).testBit i = fastBit s i from
      traceCode_testBit _ ⟨i,hi⟩,fastBit_eq]
  · have hn := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt ((traceCode_lt _).trans_le hn),
      Nat.testBit_eq_false_of_lt (hs.trans_le hn)]

def sumSix (f : Fin 6 → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

lemma sumSix_eq (f : Fin 6 → ℕ) : (sumSix f : ℤ) = ∑ i, (f i : ℤ) := by
  rw [← Nat.cast_sum]
  congr 1

def octRootCut (R : Mat 6) (c : Fin 6 → Bool) : ℕ :=
  sumSix fun i => sumSix fun j => (R i j && (c i == c j)).toNat

def octCrossCut (a : ℕ) (c : Fin 6 → Bool) (d : Bool) : ℕ :=
  sumSix fun i => (fastBit a i && (c i == d)).toNat

def octRootEdges (R : Mat 6) : ℕ := sumSix fun i => sumSix fun j => (R i j).toNat

def octDegree (a : ℕ) : ℕ := sumSix fun i => (fastBit a i).toNat

def quickScore (R : Mat 6) (a b : ℕ) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      ((octRootCut R c + 38 * octCrossCut a c (f a) +
        342 * (e && (f a == f b)).toNat : ℕ) : ℤ) - 52
  | .density _ =>
      200 - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
  | .lower n _ =>
      ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ) - n
  | .upper n _ =>
      n - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
  | .square z => z a * (z a + 18 * z b)

def tally (R : Mat 6) (a b : ℕ) (e : Bool) : List (ℕ × Rule gate) → ℤ
  | [] => 0
  | (w,r) :: rs => (w : ℤ) * quickScore R a b e r + tally R a b e rs

lemma quickScore_eq {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (R : Mat 6) (e : Bool) (r : Rule gate) :
    quickScore R a b e r = score R (fun i => fastBit a i) (fun i => fastBit b i) e r := by
  have ht (x : Bool) : (x.toNat : ℤ) = if x then 1 else 0 := by cases x <;> rfl
  have hc (x y z : Bool) : ((x && (y == z)).toNat : ℤ) =
      if x ∧ y = z then 1 else 0 := by cases x <;> cases y <;> cases z <;> rfl
  cases r with
  | cut c f =>
    simp only [quickScore, score, pairScore, octRootCut, octCrossCut,
      traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, hc]
  | density _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | lower _ _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | upper _ _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | square z =>
    simp only [quickScore, score, traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb]
    ring

lemma tally_eq {a b : ℕ} (ha : a < 64) (hb : b < 64) (R : Mat 6) (e : Bool)
    (rules : List (ℕ × Rule gate)) : tally R a b e rules =
    (rules.map (fun q => (q.1 : ℤ) * score R (fun i => fastBit a i)
      (fun i => fastBit b i) e q.2)).sum := by
  induction rules with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    simp only [tally, List.map_cons, List.sum_cons, quickScore_eq ha hb, ih]

end E23Certificate

/- A signed positional encoding of integer coefficients.
The sum of absolute weights bounds the absolute value of every digit. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

def packAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 + b.1, a.2 + b.2)

def pack (bits : ℕ) : List (ℕ × ℤ) → ℤ × ℕ
  | [] => (0,0)
  | (t,w) :: L =>
      let r := pack bits L
      (w * ((2 ^ (bits*t) : ℕ) : ℤ) + r.1, w.natAbs + r.2)

lemma pack_append (bits : ℕ) (L R : List (ℕ × ℤ)) :
    pack bits (L ++ R) = packAdd (pack bits L) (pack bits R) := by
  induction L with
  | nil => simp [pack, packAdd]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    simp [pack, packAdd, ih, add_assoc]

def negDigits (b : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, z => decide (b < 2 * (z % b)) && negDigits b n (z / b + 1)

def packCheck (bits m : ℕ) (z : ℤ × ℕ) : Bool :=
  let b := 2 ^ bits
  decide (2 * z.2 < b) && negDigits (b : ℤ) m z.1

def packZero : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (0,w) :: L => w + packZero L
  | (_+1,_) :: L => packZero L

def packTail : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (0,_) :: L => packTail L
  | (t+1,w) :: L => (t,w) :: packTail L

lemma pack_split (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits L).1 = packZero L + ((2 ^ bits : ℕ) : ℤ) * (pack bits (packTail L)).1 := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail, ih, Nat.mul_succ, Nat.mul_zero,
      pow_zero, pow_add, Nat.cast_mul, Nat.cast_one] <;> ring

lemma pack_bounds (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits (packTail L)).2 ≤ (pack bits L).2 ∧
    -((pack bits L).2 : ℤ) ≤ packZero L ∧ packZero L ≤ ((pack bits L).2 : ℤ) := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail] <;> omega

lemma pack_eval (L : List (ℕ × ℤ)) (F : ℕ → ℤ) :
    (L.map (fun p => p.2 * F p.1)).sum =
      packZero L * F 0 + ((packTail L).map (fun p => p.2 * F (p.1+1))).sum := by
  induction L with
  | nil => simp [packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [List.map_cons, List.sum_cons, packZero, packTail, ih] <;> ring

lemma negDigits_step {bits n : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits (n+1) (pack bits L) = true) :
    packZero L < 0 ∧ packCheck bits n (pack bits (packTail L)) = true := by
  simp only [packCheck, negDigits, Bool.and_eq_true_iff, decide_eq_true_eq] at check ⊢
  obtain ⟨small, sign, rest⟩ := check
  obtain ⟨tail, lo, hi⟩ := pack_bounds bits L
  rw [pack_split, Int.add_mul_emod_self_left] at sign
  have neg : packZero L < 0 := by
    by_contra! h
    rw [Int.emod_eq_of_lt h (by omega)] at sign
    omega
  rw [pack_split, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_neg_one_of_neg_of_le neg (by omega),
    show (-1 : ℤ) + (pack bits (packTail L)).1 + 1 = (pack bits (packTail L)).1 by omega] at rest
  exact ⟨neg, by omega, rest⟩

lemma pack_nonpos {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0) :
    (L.map (fun p => p.2 * F p.1)).sum ≤ 0 ∧
    ∀ i, 0 < F i → (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  induction m generalizing L F with
  | zero =>
    have zero (i) := stop i (Nat.zero_le _)
    simp [zero]
  | succ n ih =>
    obtain ⟨neg, rest⟩ := negDigits_step check
    obtain ⟨le, lt⟩ := ih rest (fun i => F (i+1))
      (fun i hi => nn _ (by omega)) (fun i hi => stop _ (by omega))
    rw [pack_eval]
    have first := mul_nonpos_of_nonpos_of_nonneg neg.le (nn 0 (by omega))
    refine ⟨add_nonpos first le, ?_⟩
    rintro (_|i) pos
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos neg pos) le
    · exact add_neg_of_nonpos_of_neg first (lt i pos)

lemma pack_negative {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0)
    (pos : ∃ i, 0 < F i) : (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  obtain ⟨i,hi⟩ := pos
  exact (pack_nonpos check F nn stop).2 i hi

end E23Certificate

/- Labeled induced copies on distinct vertices. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

noncomputable def copies {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} (R : Mat n) : ℤ :=
  ((univ.filter (fun a : Fin n → V => Function.Injective a ∧ sample G a = R)).card : ℤ)

lemma copies_reindex {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} {A B : Mat n}
    (h : Reindex A B) : copies G A = copies G B := by
  obtain ⟨σ,rfl⟩ := h
  unfold copies
  apply congrArg Nat.cast
  apply card_bij' (fun a _ => a ∘ σ) (fun a _ => a ∘ σ.symm)
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, hi.comp σ.injective, congrArg (fun M => on M σ) hs⟩
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, hi.comp σ.symm.injective, ?_⟩
    change on (sample G a) σ.symm = A
    rw [hs]
    funext i j
    simp [on]
  · exact fun a _ => funext fun i => congrArg a (σ.apply_symm_apply i)
  · exact fun a _ => funext fun i => congrArg a (σ.symm_apply_apply i)

lemma copies_bad {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    {n : ℕ} {A : Mat n} (h : ¬ Good A) : copies G A = 0 := by
  unfold copies
  simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro a _ ha
  exact h (ha.2 ▸ good_sample tri a)

def pattern (R : Mat 6) (a b : ℕ) (e : Bool) : Mat 8 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

end E23Certificate

/- Average a rooted inequality over all distinct labeled copies of each extension. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

lemma sum_copies_mul {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (T : Mat n) (w : ℤ) :
    w * copies G T = ∑ a : Fin n → V with Function.Injective a,
      if sample G a = T then w else 0 := by
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  unfold copies
  congr 3
  ext a
  simp

lemma sixBits {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (h : ∀ i : Fin 6, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pattern_injective {R S : Mat 6} {a b c d : ℕ} {e f : Bool}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64)
    (h : pattern R a b e = pattern S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, sixBits ha hc ?_, sixBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 6).castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 7)
  · simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 6).castSucc (Fin.last 7)

lemma sample_snoc {V : Type} (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) (u : V) :
    sample G (Fin.snoc p u : Fin (n+1) → V) =
      newVertex (sample G p) (fun i => decide (G.Adj (p i) u)) := by
  funext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [sample, SimpleGraph.adj_comm]

lemma sample_pattern {V : Type} (G : SimpleGraph V) (p : Fin 6 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pattern (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pattern
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma sum_pattern_score (R S : Mat 6) (c d : ℕ) (f : Bool) (hc : c < 64) (hd : d < 64)
    (r : Rule gate) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      if pattern S c d f = pattern R a b e then
        score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if S = R then score S (fun i => fastBit c i) (fun i => fastBit d i) f r else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (pattern_injective hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (pattern_injective hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (pattern_injective hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (pattern_injective hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma sum_extensions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (card : Fintype.card V = 25) (hi : gate (edges G)) (no : ∀ c, 52 ≤ loss G c)
    (R : Mat 6) (r : Rule gate) :
    0 ≤ ∑ a ∈ Finset.range 64, ∑ b ∈ Finset.range 64, ∑ e : Bool,
      score R (fun i => fastBit a i) (fun i => fastBit b i) e r * copies G (pattern R a b e) := by
  simp_rw [sum_copies_mul, sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6)]
  refine sum_nonneg fun p hp => ?_
  have reduce (u v : V) :
      (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
        if sample G (Fin.append p ![u,v]) = pattern R a b e then
          score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if sample G p = R then score (sample G p) (fun i => decide (G.Adj (p i) u))
          (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r else 0 := by
    rw [sample_pattern, sum_pattern_score _ _ _ _ _ (traceCode_lt _) (traceCode_lt _)]
    simp only [fastBit_eq, traceCode_testBit]
  simp_rw [reduce]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact score_sum G card hi no p (mem_filter.mp hp).2 r
  · simp [eq]

end E23Certificate

/- Nonvanishing of the copy counts and conversion to an undirected cut. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset SimpleGraph

lemma copies_of_sample {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n → V) (ha : Function.Injective a) : 0 < copies G (sample G a) := by
  rw [copies, Nat.cast_pos, card_pos]
  exact ⟨a, mem_filter.mpr ⟨mem_univ _,ha,rfl⟩⟩

/-- The first eight vertices give a positive count for some representative. -/
lemma copies_pos (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (ar : Array ℕ)
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin ar.size, Reindex A (colex 8 ar[i])) :
    ∃ i : Fin ar.size, 0 < copies G (colex 8 ar[i]) := by
  let a : Fin 8 → Fin 25 := Fin.castLE (by decide)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun x : Fin 25 => x.val) h)
  obtain ⟨i,hi⟩ := cover _ (good_sample tri a)
  refine ⟨i, ?_⟩
  rw [← copies_reindex G hi]
  exact copies_of_sample G a ha

/-- Each undirected edge contributes twice to the ordered count. -/
lemma ordered_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :
    edges G = 2 * (G.edgeFinset.card : ℤ) := by
  have count : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro i _
    simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]
  have h := congrArg (fun n : ℕ => (n : ℤ)) count
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  refine Eq.trans ?_ h
  unfold edges
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j <;> simp [e]

lemma loss_double (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) :
    ∃ k : ℕ, loss G c = 2 * k := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩ }
  refine ⟨M.edgeFinset.card, ?_⟩
  have cost : loss G c = edges M := by
    unfold loss edges
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : M.Adj i j
    · exact (if_pos (show G.Adj i j ∧ c i = c j from e)).trans (if_pos e).symm
    · exact (if_neg (show ¬(G.Adj i j ∧ c i = c j) from e)).trans (if_neg e).symm
  rw [cost, ordered_edges]

def Solves (gate : ℤ → Prop) : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → gate (edges G) → (∀ c, 52 ≤ loss G c) → False

lemma low_cut (a : Solves (fun m => m ≤ 178))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3) (hi : edges G ≤ 178) :
    ∃ c, loss G c ≤ 50 := by
  by_contra! no
  have h (c : Fin 25 → Bool) : 52 ≤ loss G c := by
    obtain ⟨k, hk⟩ := loss_double G c
    have := no c
    omega
  exact a G tf hi h

end E23Certificate

/- Verified single-vertex extensions through eight positions. -/
open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

/-- A valid witness packs the permutation and target class. Invalid traces
    instead store the two endpoints of an edge inside the trace. -/
def valid (j : ℕ) : Bool := decide (256 ≤ j)

def octPos (u v : ℕ) : ℕ := v * (v-1) / 2 + u

def octIndex (u v : ℕ) : ℕ :=
  if u < v then octPos u v else octPos v u

def octImage (n j u : ℕ) : ℕ := (j / 2^(4*u) % 16) % (n+1)

def octPairs (n a b j : ℕ) : Bool :=
  scan (fun v =>
    let y := octImage n j v
    scan (fun u =>
      let x := octImage n j u
      (x != y) && (fastBit a (octIndex x y) == fastBit b (octPos u v))) 0 v)
  0 (n+1)

def octIndependent (n a s : ℕ) : Bool :=
  scan (fun v => !fastBit s v ||
    scan (fun u => !(fastBit s u && fastBit a (octPos u v))) 0 v) 0 n

def octBad (n a s j : ℕ) : Bool :=
  let u := j%16
  let v := j/16
  (u < v) && (v < n) && fastBit s u && fastBit s v && fastBit a (octPos u v)

def octChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  let a := ar[i]!
  let j := jumpAt (n+1) js i s
  if valid j then
    let t := targetAt (n+1) j
    octIndependent n a s && (t < arr.size) && octPairs n (appendCode n a s) arr[t]! j
  else octBad n a s j

lemma oct_pos {u v : ℕ} (h : u < v) : pos u v = octPos u v := by
  simp [pos, min_eq_left h.le, max_eq_right h.le, tri, Nat.choose_two_right, octPos]

lemma oct_index (u v : ℕ) : octIndex u v = pos u v := by
  unfold octIndex
  split
  · exact (oct_pos ‹_›).symm
  · have h : v ≤ u := by omega
    simp [pos,min_eq_right h,max_eq_left h,tri,Nat.choose_two_right,octPos]

lemma oct_in {n a s : ℕ} (h : octIndependent n a s = true) :
    independenceTest (colex n a) (fun u => fastBit s u) = true := by
  simp only [octIndependent,scan,List.all_eq_true,List.mem_range,zero_add,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_iff] at h
  have aux (u v : Fin n) (hu : fastBit s u = true) (hv : fastBit s v = true)
      (hlt : u < v) : colex n a u v = false := by
    have hh := h v v.isLt
    simp only [hv, Bool.true_eq_false, false_or] at hh
    have he := hh u hlt
    simp [hu] at he
    simpa [colex,ne_of_lt hlt,oct_pos (show u.val < v.val from hlt)] using he
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro u v
  by_cases hu : fastBit s u = true
  · by_cases hv : fastBit s v = true
    · rcases lt_trichotomy u v with hlt | hlt | hlt
      · simp [aux u v hu hv hlt]
      · subst v; simp [colex]
      · have sym : colex n a u v = colex n a v u := by
          simp [colex,pos,min_comm,max_comm,eq_comm]
        simp [sym,aux v u hv hu hlt]
    · simp [hv]
  · simp [hu]

lemma oct_out {n a s j : ℕ} (h : octBad n a s j = true) :
    independenceTest (colex n a) (fun u => fastBit s u) ≠ true := by
  simp only [octBad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lt,lt'⟩,hu⟩,hv⟩,he⟩ := h
  intro hi
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const] at hi
  let u : Fin n := ⟨j%16, lt_trans lt lt'⟩
  let v : Fin n := ⟨j/16, lt'⟩
  have ne : u ≠ v := ne_of_lt (show u < v from lt)
  have hc : colex n a u v = true := by
    simp only [colex, ne, if_false, u, v, oct_pos lt, he]
  have hu' : fastBit s u = true := hu
  have hv' : fastBit s v = true := hv
  simpa [hu',hv',hc] using hi u v

lemma oct_pairs {n a b j : ℕ} (h : octPairs n a b j = true) :
    injTest (imageAt (n := n+1) j) = true ∧ checkUpper (n+1) a b (imageAt j) = true := by
  simp only [octPairs,scan,List.all_eq_true,List.mem_range,zero_add,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  let f := imageAt (n := n+1) j
  have aux (u v : Fin (n+1)) (h' : u < v) :
      f u ≠ f v ∧ colex (n+1) a (f u) (f v) = colex (n+1) b u v := by
    obtain ⟨hne,he⟩ := h v v.isLt u h'
    have hne' : f u ≠ f v := fun eq => hne (congrArg Fin.val eq)
    rw [oct_index] at he
    refine ⟨hne', ?_⟩
    simp only [colex,hne',ne_of_lt h',if_false,oct_pos (show u.val < v.val from h')]
    exact he
  constructor
  · simp only [injTest,List.all_eq_true,List.mem_finRange,forall_const,
      Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    intro u v
    rcases lt_trichotomy u v with h' | h' | h'
    · exact .inl (aux u v h').1
    · exact .inr h'
    · exact .inl (aux v u h').1.symm
  · simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const]
    intro u v
    split
    · exact beq_iff_eq.mpr (aux u v ‹_›).2
    · rfl

lemma jump_ok {n : ℕ} {ar arr js : Array ℕ}
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true)
    (i : Fin ar.size) {s : ℕ} (hs : s < 2^n) :
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧
      injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true)) := by
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hc := ch i i.isLt s hs
  simp only [octChecked,getElem!_pos ar i.val i.isLt] at hc
  dsimp only
  split at hc
  next hv =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨iff_of_true hv (oct_in hc.1.1), fun _ => ⟨hc.1.2,oct_pairs hc.2⟩⟩
  next hv => exact ⟨iff_of_false hv (oct_out hc),fun h => False.elim (hv h)⟩

lemma oct_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  apply colex_cover_step ar arr js hr old
  simp only [scan,List.all_eq_true,List.mem_range,zero_add]
  intro i hi s hs
  have ok := jump_ok ch ⟨i,hi⟩ hs
  simp only [fastChecked,dif_pos hi]
  split
  next ht =>
    have hh := ok.2 (ok.1.mpr ht)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hh.1, hh.2.1⟩, hh.2.2⟩
  next => rfl

def cr7 : Array ℕ := #[
  0, 1048576, 1572864, 1835008, 1966080, 2031616, 2064384, 1556480, 1327104, 278528, 507904, 409600, 475136, 1458176, 1523712,
  1040384, 946176, 1011712, 651264, 1269760, 1007616, 1302528, 942080, 679936, 778240, 1044480, 811008, 253952, 913408, 880640,
  745472, 221184, 482816, 777728, 515584, 417280, 679424, 1013760, 727552, 1088000, 203264, 39424, 694784, 170496, 662016,
  1047552, 1612288, 236032, 155136, 744960, 1046528, 137728, 253440, 980992, 563712, 760320, 506624, 472960, 441088, 743936,
  1223424, 436992, 112512, 469760, 479744, 70144, 1135104, 305920, 414208, 240384, 374656, 1397248, 728576, 473856, 1159936,
  111360, 113408, 174848, 481792, 637696, 1684224, 207616, 375552, 237056, 505728, 711168, 663040, 502528, 449024, 507840,
  208608, 247456, 241376, 506752, 310144, 174304, 1083616, 473984, 507648, 218784, 120480, 507776, 382624, 511744, 503552,
  495360, 1345760
]

def cj7 : Array ℕ := #[
  0xcca8642015950c8402b2a19008465432100aca8620411950c480232a18108365432100aca842061195084c0232a101883654231008ca820640d9504c801b2a01908265432100aca642081194c85002329902083653241008ca620840d94c50801b29821082653421008ca420860d94850c01b29021882652431006ca20864099450c80132821908165432100ac86420a1190c85402321902883643251008c8620a40d90c54801b21829082643521008c8420a60d90854c01b21029882642531006c820a64099054c801320299081645321008c6420a80d8c855001b1902a082632541006c620a84098c5508013182a1081635421006c420a860988550c013102a1881625431004c20a864058550c800b02a190806543210bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xeca8642039950c840732a19008d65432101cca8620435950c4806b2a18108865432101cca842063595084c06b2a10188865423101aca82064219504c80432a01908256432100ec8a642039914c840732299008d64532101cc8a620435914c4806b2298108864532101cc8a42063591484c06b2290188864523101ac8a2064219144c804322819082465321014ca8642031950c840632a19008b654321018ca862042d950c4805b2a181089654321018ca842062d95084c05b2a101889654231016ca82064259504c804b2a019081546321054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aca864204d950c8409b2a19008d562431026ca86204355850c806ab021908356432101eca8642051950c840a32a190096654321028ca8620459950c480b32a18109a654321030ca8642079950c840f32a19009765432103cca862045d950c480bb2a181088546321030ca684207994d0840f329a1009765342103cca682045d94d0480bb29a01088536421036ca864207d950c840fb2a19008b56243103eca862042d5850c805ab02190825436210535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aac20864395850c8072b0219084564321032ca8642045950c8408b2a190090654321038ca8642075950c840eb2a190096564321038ca84620759508c40eb2a118096564231024ca86420795904c80f2b201908d546321038ca648207594c9040eb29920096563241024ca684207958c5080f2b182108d536421024ca486207958850c0f2b102188d526431036ac20864315850c8062b0219083543261052525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3ab0219085564321064ca8642095950c841ab2a19081156432106aca8624045590c480e2b218109456432106aca842604559084c0e2b2101894564231038ac82064515904c80c2b201908e54632106aca642804558c8500e2b1902094563241038ac620845158c5080c2b182108e536421038ac420865158850c0c2b102188e526431030ac20864394590c8052b02190845432160515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x656432105aca86420c9590c84192b2190099564321064ac8620465590c480cab218108f564321064ac842066559084c0cab210188f564231032ac820643d5904c807ab2019087546321064ac642086558c8500cab190208f563241032ac620843d58c50807ab1821087536421032ac420863d58850c07ab102188752643101eac208641d4590c803a83219085543210650515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1732a19081e54632105cca68420794d908413b2a19080c54362106eca8642099950c841532a19082c654321054ca86240b1950c481b32a19081f54632106eca684209994d08415329a1082c653421054ca68240b194d0481b329a1081f53642105eca86420a1950c8415b2a190833654321056ca86240cd950c4814b2a19080b543216043434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7a9b210807543621042ca86420c5950c8418b2a1900a4654321062ca8620491950c481232a181095546321044ca8642081950c841032a1900a3654321040ca862048d950c4811b2a181098534621068ca86420dd590c841bab21900b065432106eac86204c1950c481832a18108e54321064343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61518c840c29b21080a543621068ac8642121950c842432a1900d6654321090ca8620559950c482b32a18109b546321068ac684212194d08424329a100d6653421090ca682055994d0482b329a0109b5364210a6ca86420bd590c8417ab21900a725431065eac862049c550c819382a190b0c54321064343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x488ca46211d950c8423b2a19009653642105cac8620509950c842132a19008d543621048ac864211d9148c423b2291809642653105c8ca4207099148c42132291808d452631046ac6842101950c842032a1900c46543210ac8ca4620b11948c4162329180975346210acac86420b1590c84162b219009742563106cac86204ccd58508199ab021088543261043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x486ac0842514d9084181ab02108e543621062ac86420ed950c842ab2a1908475462310aaca862411d5184c81722b010993546321040ac6842139950c842c32a1908405634210b0ca862410158d0482b1ab02109e534621090ac8642099590c84152b21900c2452613054ac862050914588c13a2b01098d5432160434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x606ca482109590c48212b21810975463210608ca46210958d048212b1a0109753642104eac86204cc990d44199321a808b543621060ac864210918944c2123128189742653104e8ca4206ccd94904199b292008b452631060ac6842108d89450211b128209732654104e6ca4208cd1948c419a3291808b35264104e4c8620acd590c8419ab219008b243651052ac8620505950c8420b2a1900895432610434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xa0ca86420ed5184c81daa3019090546321094ca86420995184c8132a3019096543261094c8a6420991584c81322b0190964532610a0c64a820ecc985501d99302a090326541094c64a82098c985501319302a096325461094c46a820988d85501311b02a096235461096ca86420a15184c8142a301909a54326104242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2aaa301909d546321078ca86421015098c4152a301909e543261078c8a6241011458c81522b01891e4531620aeca86420fd950c841eb2a19082632516407ac8a624098c5099421b2a19084253426108aca8642145950c8426b2a19082c45263109ac8a6240b15058c815aa301909754321604242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x628ac064245518c841baa301909454326109eca86421395184c82422b01909d543261070ca8642125950c841d32a19083b3251640a4ca86420fd590c841eab21900c75342610a4ca84620fd5908c41eab21180c7524361098ca86420995058c817aa301909654321604242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x355463210408ac26407150c858102a301909c4532061a8ca86420e5950c841cb229900ba54632108cca8642149518c482922b1810d554362108cca846214951884c2922b1018d554263107cca86421211458c8242a031909d54321064141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x10aa30190a55463210688ac06424550c8581a2a30190914532160baca8642185950c841cab2190849546321072ac8624125518c482f32a19083b543621072ac842612551884c2f32a11883b5426310bcca82640ed5058c829aa301909054321604141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xa0ac8642090d509841212a1b08155432610a08ca20649051418c920228b19154510632ceca864213d590c8427ab21900ca54632109e8ca2064f1518c481e2a31810ae45361029e8ca2046f151884c1e2a31018ae4526103948ac2064b95058c8172a031909354321064242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x12546321094ac8642158d509842b12a1b081b5432610948ca20655851418cab0228b191b4510632d2ca8642131590c84262b21900cb5643210988ca206535518c4826aa31810b64536102988ca20473551884c26aa31018b64526103968ca2064d95058c81b2a031909f54321064242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x71518c8411a2b11881854326109e8ac2065615184c82c2a30190925436210d0ca8642149590c84292b21900ca5326410bc8ca6204f5518c481eaa31810ae35421067c8ca2065155908c422ab21180d64526310988ac2064a95058c8152a031909e54321064242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xcaa319080f5432610ceac86420811458c81022831909c5432610c4ca86420e1590c841c2b21900d05326410d0ac864215d590c842bab21900a44536210d0ac846215d5908c42bab21180a44526310d2ac86420dd5058c81baa031909454321064242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x64a8c64206550c858112a30190b55432160caca8642175590c842a2b21908385463210a8ac86240e1518c48342a31810b14536210a8ac84260e151884c342a31018b14526310d0a8c2064c51458c81a22831909154321064141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xb5518c84192a19083324532106b2ca8642195518c8432aa31900e25463210caa8c620589518c48312a31810a15436210caa8c42078951884c312a31018a15426310c4a8c2064855058c810aa03190a554321064041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0x312a13188215432610d0a846c20c514c841b42291b08315432106ba620ca84e0c415189c180aa31503541062b8ca8642169950c842d32a1900de254310672260a8c4e8c415189d180aa313b54321063232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x70a62c840c4d505882ba98a31024354126070840ca62c491418c6ba102b18a42450361ccca86421494c518831b229180d55341260ccc8a46038d950c84292102b18d54250361c8ca86420f544d0981ea0129b0c754321063232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x7a86ac240f509584c17a2993086a65432109a86ac241a99508c426a12b098606543210568a642c0a90c558815210ab182714326057a260c84aa84d01896698823293643156207a240c86aa849018d669082329b642156305e2064c8a9d04c994158819232b35432106323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x52452631090a864c2191194c842622931886a564320154a86420d610d458822a291b08565432160a4620c8a5204d0194a29882329561340562c86c280a5a858d0096fb2a19084d425316098620c8a4a84d0149a6980a2b12c5432106323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x225432610cea86c42081148c41b3a293188205432106b8ac86421994d0580b329a03094f3541026b88ca462199094580f32128309cf2451036b4620a48d8cc54109b19828a134e543210632323232404140434041405240414090323232325051508f505150525051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1d298b210555341620c66ac2840f1508d841ea98a3102e4532601ae840ca62dd09418c5ba019328b02450361c6a6c2804f4d451809e2183290ae4350621b6ca86421a90d940862a103298aa4250361d48ac64030d4c51881520192b0c254321063232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5e3546102bc4a8c2074d50c984261aa08314c25410635ea86420d30d14418a61228831af4532106bc620ca8530c41518a6180aa314b3541062bc420ca8730841518e6100aa31cb2541063a62064ca8bc40c9519780992a3285432106323232324041409440414093404140923232323250515091505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1a15098c41a22993086954263106ea86420d3cd144189f12a0831c8543210672260ca8548c41518a9180aa314a3541062b4620c4a990945018f212820b1cc2541036bc620ac84f44c15099e818aa13265432106323232324041405340414092404140913232323250515053505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x81148d84101a8a310234523160cca8c46033d5098c42dab21908585432160cca6c28053d4c59082dab1a090585341260b48ca46218d14984c322293018bc5243160c86a2c084f144d098352920318c054321063232323241414343414150524141509232323232505150915051505250515090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x319b28a104e5432610c68ca4621394d0588352923018c05432160c6ac864213909458c3521ab010c04523160c6ac6824138c54990351a2b009403514260c68c4a26138850d943512a3009c02415360d42a6c049004c9518302923018c454321603232323241414343414152524141959432323232515193925151525251519190323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x16550d88432aa19083655342106baa86420d950d4841aea2990835d3542106b2420ca879484150db2900aa1b5d2105436ca204a86d7448150dae810aa1b615432106303130323031308e404140424041408d303130323031308c505150525051508b303130323031308a404140424041408930313032303130888786858483828180,
  0x544536210d08a642c11914c9843328a1183525432106d086a40c35d14c841b3182128b523452016a8420c8a7a0841158f4100a1b2d721045368c4208ca74848114da9010a1ab3f45321063131323231314090404140424041408f313132323131508e50525052508d508c313132323131408b404140424041408a31313232313189888786858483828180,
  0xca86ac421510d48582a1a290b05c5430621728a6420d890d48581c21a9083383452106ca420c86b888410d96a10821b2b82104356a824086cae04810d59c900a1ab494352106303130323031308f404140424041408e303130323031308d5151525251518c8b303130323031308a404140424041408930313032303130888786858483828180,
  0x232a1b1083e35460217c8a6c2416d508c5822aa190833e5436210b68a264c11514c481ad9a82130c535402168c420ca86f80858d51f0903229c521054367c420ca871448114da28109aa351543210631313232313140914042404240514090313132323131508f5051508e5051508d313132323131408c40424042408b408a31313232313189888786858483828180,
  0x10d50d88421aa131882b543261086a62c840ad4d058821a90b2182b524163056a264c80a514c98061a183290ab435062186840ca62ad09418c55a019328a9543261086620ca84acc54190959820b2929534162086420ca86ac854190d59020b29a95241630562064ca8a544c99014a019328c15432106323232324141509a414150994141509832323232509750965095509450935092323232324141919041418f8e41418d8c323232328b8a89888786858483828180
]

def CVerify7 (i : ℕ) : Bool := scan (octChecked 6 cr6 cr7 cj7 i) 0 (2^6)

def cr8 : Array ℕ := #[
  0, 2097152, 6291456, 14680064, 2167296, 4233728, 6330880, 2300416, 6461952, 14850560, 14916096, 14917120, 6402816, 6403968, 6466304,
  14792576, 14793472, 14921440, 6728448, 2570112, 6732544, 4667264, 6764416, 6798080, 6798208, 6799296, 14985984, 15054720, 15117056, 15149824,
  10992384, 15121152, 15153024, 15186688, 15187904, 31457280, 23108096, 19012096, 19044864, 19077632, 31627776, 31660544, 31693312, 17151872, 23505664,
  31763200, 31831936, 27735936, 27769600, 31930240, 31963008, 31963904, 31965120, 2252288, 14933504, 2375680, 6569984, 6701056, 6799360, 14958592,
  10895360, 15089664, 15155200, 15187968, 2514432, 2579968, 2612736, 6708736, 4677120, 6774272, 6807040, 15062688, 10903040, 15097344, 13065728,
  15162880, 15195648, 23316128, 19093152, 23322624, 23347200, 31735808, 25575424, 27672576, 29835264, 31965184, 19291648, 19357184, 19389952, 21454336,
  23551488, 25645568, 27742720, 29842944, 31940096, 2824704, 6986240, 7019008, 9083392, 15374848, 15407616, 15317760, 19438080, 19569152, 19601920,
  19602944, 21633536, 21666304, 23763456, 21699072, 23796224, 23797248, 25827840, 25860608, 27957760, 30087680, 2776576, 2874880, 6970880, 7069184,
  11165184, 15359488, 15425024, 15457792, 6942720, 6971392, 7036928, 11137024, 15331328, 11165696, 15360000, 7102464, 7233536, 7299072, 7331840,
  7237632, 7303168, 15491072, 13463552, 11427840, 13590528, 15687680, 15720448, 11431936, 11497472, 15626240, 13594624, 15691776, 19618304, 19652096,
  23812608, 30104064, 32235008, 23846912, 32108544, 25845760, 27942912, 32137216, 32235520, 19755008, 19816448, 19881984, 19914752, 21979136, 24076288,
  24109056, 28176384, 30240768, 32370688, 26107904, 28205056, 32399360, 32464896, 32497664, 26112000, 28209152, 26177536, 28274688, 28307456, 32403456,
  32438272, 30371840, 32468992, 32501760, 32471040, 32503808, 32504832, 38185728, 38218496, 36092672, 40286976, 40319744, 40352512, 65011712, 44195328,
  40255488, 40321024, 40353792, 44449792, 48644096, 46612480, 48709632, 48742400, 36134400, 38228480, 38231552, 40328704, 42360320, 44457472, 46620160,
  48717312, 56901632, 59129856, 61227008, 63389696, 36346368, 36379136, 38443520, 40540672, 40573440, 48929280, 48962048, 36331008, 36429312, 40525312,
  40590848, 40623616, 44719616, 46882304, 49012224, 36302848, 36331520, 40525824, 44691456, 49012736, 65662976, 53309440, 57536512, 53370880, 51372032,
  53436416, 53469184, 57630720, 57663488, 63922176, 66052096, 59666432, 61763584, 61829120, 65957888, 63926272, 66023424, 66056192, 63928320, 66025472,
  66059264, 3145728, 7340032, 15728640, 5282304, 7379456, 15768064, 7451392, 7514880, 15840000, 13806336, 15903488, 32505856, 22059520, 24156672,
  32617216, 28486400, 32680704, 7561216, 7593984, 13852672, 15949824, 3424256, 7618560, 3653632, 7847936, 16007168, 16236544, 16077312, 24203776,
  20176896, 22241280, 24338432, 24371200, 30629888, 32727040, 20201472, 24395776, 32784384, 33013760, 24465920, 7864320, 16252928, 16292352, 16515072,
  33030144, 20486656, 33141504, 24903680, 33292288, 33423360, 41069312, 66060288, 37208064, 41304064, 41402368, 45498368, 49692672, 49758208, 49790976,
  51634176, 64184320, 51658752, 53755904, 57950208, 60178432, 62275584, 64438272, 66568192, 37224448, 41418752, 49807360, 66584576, 54263808, 58458112,
  66846720, 62783488, 66977792, 67043328, 69933568, 86678016, 86710784, 74051584, 74440704, 74346496, 74412032, 82796544, 82829312, 103197440, 132120576,
  103422464, 103455232, 103488000, 70254592, 74448896, 82837504, 74560256, 99614720, 74670080, 80961536, 83058688, 70533120, 74727424, 70762496, 74858496,
  74956800, 83116032, 79052800, 83247104, 83312640, 83345408, 87310336, 91504640, 93732864, 95830016, 97992704, 100122624, 108114688, 133169152, 102236160,
  104333312, 108527616, 116916224, 108638976, 133693440, 119275520, 121372672, 125566976, 133955584, 127795200, 129892352, 134086656, 132055040, 134152192, 134184960,
  138549760, 142718848, 140918784, 136797696, 137042432, 141188608, 174473216, 170352128, 139500032, 147888640, 156277248, 142082048, 150470656, 150732800, 167247872,
  171004416, 175521792, 204151296, 208564224, 266338304
]

def cj8 : Array ℕ := #[
  0xccbb2a1908561c1950c86b0e2ca8640c171065432ac3932a188305c81950c582e42ca8602372106543ac39b2a108305cc19508582e62ca840237310654260b9932a0808dcc81950446e642ca800373210654ac3a329908305d0194c8582e82ca640237410653260ba13298808dd08194c446e842ca60037421065360ba1b290808dd0c1948446e862ca40037431065211ba19328800dd0c8194406e8642ca00274321065ac3ab21908305d4190c8582ea2c8640237510643260ba93218808dd48190c446ea42c860037521064360ba9b210808dd4c1908446ea62c840037531064211ba99320800dd4c8190406ea642c80027532106460baa3190808dd5018c8446ea82c640037541063211baa1318800dd50818c406ea842c60027542106311baa1b10800dd50c188406ea862c40027543106201baa19308009d50c818404ea8642c00175432106ac3b2a1908305d8150c8582ec2a8640237610543260bb12a18808dd88150c446ec42a860037621054360bb1aa10808dd8c1508446ec62a840037631054211bb192a0800dd8c8150406ec642a80027632105460bb22990808dd9014c8446ec82a640037641053211bb21298800dd90814c406ec842a60027642105311bb21a90800dd90c148406ec862a40027643105201bb219288009d90c814404ec8642a0017643210560bb2a190808dd9410c8446eca28640037651043211bb29218800dd94810c406eca42860027652104311bb29a10800dd94c108406eca62840027653104201bb299208009d94c810404eca64280017653210411bb2a190800dd9500c8406eca82640027654103201bb2a1188009d95080c404eca84260017654210301bb2a1908009d950c08404eca862400176543102013b2a1908005d950c80402eca864200076543210fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xbabab21908581d5810c86c0eac286415e75610432b03ab12188579d58810c6bceac428615d75621043b03ab1a108579d58c1086bceac628415d75631042af3ab19208575d58c8106baeac642815c75632104b03ab21908579d5900c86bceac826415d75641032af3ab21188575d59080c6baeac842615c75642103af3ab21908575d590c086baeac862415c75643102aebab21908571d590c806b8eac864200264321075babb2a1908581d9410c86c0eca286415e76510432b03b292188579d94810c6bceca428615d76521043b03b29a108579d94c1086bceca628415d76531042af3b299208575d94c8106baeca642815c76532104b03b2a1908579d9500c86bceca826415d76541032af3b2a1188575d95080c6baeca842615c76542103af3b2a1908575d950c086baeca862415c76543102aebb2a1908571d950c806b8eca86420025432107699bb2a190842dd9410c8616eca28641027651043285bb292188409d94810c604eca42861017652104385bb29a108409d94c108604eca628410176531042813b299208405d94c810602eca64281007653210485bb2a1908409d9500c8604eca826410176541032813b2a1188405d95080c602eca842610076542103813b2a1908405d950c08602eca86241007654310280bb2a1908401d950c80600eca8642001674321056565656565656565656565656565656565656565656565656565656565656565dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca3b2a1908649d9500c8724eca826419176541032c93b2a1188645d95080c722eca842615d63721054c93b2a1908645d950c08722eca862415d62731054c8bb2a190857585cc8152bac0e642a80363210754bdbb2a19085e5d9500c86f2eca826417876541032bcbb2a11885e1d95080c6f0eca842617776542103bcbb2a19085e1d950c086f0eca862417776543102bc3b2a19085ddd950c806eeeca864217676543210a3bb229908519d9140c868cec8a26414576451032a33b229188515d91480c68aec8a42614476452103a33b229908515d914c0868aec8a62414476453102a2bb229908511d914c80688ec8a64215c67532104a3bb2a1908519d9500c868ceca826414576541032a33b2a1188515d95080c68aeca842614476542103a33b2a1908515d950c0868aeca862414476543102a2bb2a1908511d950c80688eca864215c67432105963b2a19084a5d9500c8652eca82641287654103294bb2a11884a1d95080c650eca84261016732105494bb2a19084a1d950c08650eca862410167231054943b2a19084059c4c815202ce0642a80267321054646464646464646464646464646464646565656565656565656565656565656564646464646464646464646464646464cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc9bb2a19086499c84150f24ce402a875e62710543c9338812a1d7985c8150ebcc0e42a862362107543bfbb2a19085f9d950c086fceca862417d76543102bf3b2a19085f5d950c806faeca864217c76543210a53b1aa108525d8d5008692ec6a82414876354102a4bb1aa108521d8d5080690ec6a84217767542103a53b229908525d914c08692ec8a62414876453102a4bb229908521d914c80690ec8a64217767532104983b21a9084bdd90d40865eec86a241456725104397bb21a9085159c54810e8ace0a42875d67521043a53b2a1908525d950c08692eca862414876543102a4bb2a1908521d950c80690eca864217767432105983b29a1084bdd94d00865eeca68241456724105397bb29a1085159c50814e8ace0842a75d67421053983b2a19084bdd950c0865eeca86241456723105497bb2a19085159c4c81528ace0642a95d6732105495bb2a19084a59c84150e52ce402a87026721054394b38812a1c099c48150e04ce042a8603672105436363636363636363646464646464646463636363636363636565656565656565636363636363636364646464646464646363636363636363c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca33882a1958185c150cac0c0e2a864c161075432c13b2a1908605d950c80702eca864218076543210a63b12a18852dd8950c0696ec4a86217d67543102a63b1aa10852dd8d5080696ec6a84217d6754210398bb192a085259c5500ca92ce0a82657867541032a63b22990852dd914c80696ec8a64217d6753210498bb2129885259c54c10a92ce0a6285786753104298bb21a9085259c54810e92ce0a428778675210439833882a195199c5410ca8cce0a28655e67510432a63b2a190852dd950c80696eca864217d6743210598bb2921885259c50c14a92ce0862a5786743105298bb29a1085259c50814e92ce0842a7786742105398338822995199c5014ca8cce082a655e6741053298bb2a19085259c4c815292ce0642a978673210549833881aa15199c4c150a8cce062a855e6731054298338812a1d199c48150e8cce042a875e672105439633882a1942d9c4150ca16ce02a8642367105432626262626363636362626262646464646262626263636363626262626565656562626262636363636262626264646464626262626363636362626262c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2eac0ea86435860754321c23b2a190860dd950c8429aec2a86418167543201a6bb12a1886059d50c40a98ce0a86437e67543021a6bb1aa1086059d50840e98ce0a84637e67542031a63382a0995f99d5040ca94ce0a86437967540321a6bb2299086059d4c841298ce0a64837e67532041a6338298a15f99d4c410a94ce0a68437967530421a6338290a1df99d48410e94ce0a48637967520431a533828a195e59d4410ca8ece0a86436067504321a6bb2a19086059d0c841698ce0864a37e67432051a6338218a95f99d0c414a94ce086a437967430521a6338210a9df99d08414e94ce084a637967420531a533820a995e59d0414ca8ece08a6436067405321a6338190aa5f99cc8415294ce064a837967320541a533818aa15e59cc4150a8ece06a8436067305421a533810aa1de59c84150e8ece04a8636067205431a3b380aa195819c4150ca66ce0a8642c1670543216161626261616363616162626161646461616262616163636161626261616565616162626161636361616262616164646161626261616363616162626161c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x19967543210c2bb2a19086119d50c84308cea864038267543210c233aa18816099d50c48304cea860437f67543210c233aa1081e099d5084c304cea840637f67542310c133aa08195fd9d504c82fecea806437b67543210c233a990826099d4c850304cea640837f67532410c133a988215fd9d4c5082fecea608437b67534210c133a90821dfd9d4850c2fecea408637b67524310bfb3a882195ed9d450c82f6cea086437567543210c233a19082e099d0c854304ce8640a37f67432510c133a188295fd9d0c5482fece860a437b67435210c133a10829dfd9d0854c2fece840a637b67425310bfb3a082995ed9d054c82f6ce80a6437567453210c13399082a5fd9cc85502fece640a837b67325410bfb39882a15ed9cc55082f6ce60a8437567354210bfb39082a1ded9c8550c2f6ce40a8637567254310bdb3882a195d59c550c82eace0a86435867543210606160626061606360616062606160646061606260616063606160626061606560616062606160636061606260616064606160626061606360616062606160c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2f6c8ea64217564573210b9bb2a19085b5d9500c86daeca826416876541032b6bb2a11885a1d95080c6d0eca842616676542103b6bb2a19085a1d950c086d0eca862416676543102b43b2a1908599d950c806cceca864219465743210a1bb2a19084e9d9500c8674eca8264136765410329d3b2a11884d9d95080c66ceca8426134765421039d3b2a19084d9d950c0866ceca8624134765431029b3b2a19084d1d950c80668eca864214764753210933b2a1908469d9500c8634eca8264118765410328d3b2a1188461d95080c630eca8426117765421038d3b2a1908461d950c08630eca8624117765431028c3b2a190845dd950c8062eeca8642160645732105454545454545454545454545454545460616062606160636061606260616065606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32bb190825bdd58d0086deeac682416e75634102b7bab1a1085b9d58d0806dceac684217764752103b4bab1a108595d58d0086caeac682416475634102b2bab1a108591d58d0806c8eac684215d64521073b333aa1081dbdd950c086deeca862416e76543102b7bb2a19085b9d950c806dceca864217753762104b4bb2a1908595d950c086caeca862416476543102b2bb2a1908591d950c806c8eca864215d536210749a33a29081cfdd950c0867eeca862413e765431029fbb2a19084f9d950c8067ceca864213d7654321092bab1a108491d58d008648eac682412375634102923ab1a10848dd58d080646eac68421446475210392bb2a1908491d950c08648eca862412376543102923b2a190848dd950c80646eca8642144537621048cbb2a1908459d950c0862ceca8624115765431028b3b2a1908455d950c8062aeca864215c6457210354545454545454545454545454545454636363636363636365656565656565656363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x8ba3b19082b4dd0d94085a6e86ca241646572410369ba1b290859195c5080ec8cae0842744654721038babb1908234dd4d90085a6ea6c8241646472510369ba9b210859191c5480ec8c8e0a427446457210328b9aa3108141cd518084a0e6a8c24115576321042839aa31084555d8c48122aaec6042901654210738bb3aa1081b4dd914c085a6ec8a6241645372610469bb2299085914dc58812c8a6e0c429445367210428ba31a908141d18d4084a0e8c6a2411567542103283a31a9084559d50480e2acea8042701563210748bb3a29081b4dd950c085a6eca86241644372610569bb2a19085910dc58816c886e0c42b444367210528bab1a108141d58d0084a0eac682411567452103283ab1a1084559d14480e2ace8a0427014632107528bb2a1908141d950c084a0eca862411557362104283b2a19084555cd848122aae6c042901354210761dbb2a19080e1d950c08470eca8624037765431021c3b2a19080ddd950c8046eeca864210065472103545454545454545454545454545454546363636363636363c7c6c5c4c3c2c1c06363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x51d951cc8428ec8ae642133654732109333aa1908329d9140c8594ec8a2640c576451032653b229188315d91480c58aec8a42612567543210653b229908315d914c0858aec8a6241256754231062bb2299084959d504c824acea806432c657432109333a29908329d9500c8594eca82640c576541032653b2a1188315d95080c58aeca842612567453210653b2a1908315d950c0858aeca86241256745231062bb2a19084959d144c824ace8a06432c647532102abb2a19080fdd9500c847eeca826403a765410321fbb2a11880e9d95080c474eca8426051675432101fbb2a19080e9d950c08474eca8624051675423101d3b2a19081459d504c80a2cea806430b6547321054545454545454545454545454545454606160626061606360616062606160b2606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc63b22990859595c500cacacae082654565471032c63b2a190859591c540cacac8e0a2654564571032c43b2a19081418551c0c8a0c0a8e26502654107328c33aa0819355d914c805aaec8a6420d47645321063bb229188319d9148c058cec8a4621236754310263bb229908319d914c8058cec8a6421236754210361bb2299084599d5040ca2ccea8026528657410328c33a28819355d950c805aaeca86420d47654321063bb2a1188319d9508c058ceca84621236745310263bb2a1908319d950c8058ceca86421236745210361bb2a19084599d1440ca2cce8a026528647510321d33aa081914dd950c804a6eca8642052765432101ebb2a11880f1d9508c0478eca8462115563721041ebb2a19080f1d950c80478eca8642115562731041cbb2a19080e19d5040c870cea80265016547103254545454545454545454545454545454626262626363636362626262bbbab9b8626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d2cae086434665470321b4b2382990d19915c0c84a2c0a8e6430b654073218d33aa0190b59d914c84192ec8a2640c87645132064bb229188321d9148c4188ec8a4261246754302164bb229908321d914c84188ec8a62412467542031623b2299084919d5040ca32cea8064329657403218d33a28190b59d950c84192eca82640c87654132064bb2a1188321d9508c4188eca84261246745302164bb2a1908321d950c84188eca862412467452031623b2a19084919d1440ca32ce8a064329647503211fb3aa0190951d950c8407ceca8264053675432011f3b2a118814d9d50c4087acea8064250675430211f3b2a190814d9d50840c7acea8046250675420311eb3aa00991419d5040c876cea806430265470321545454545454545454545454545454546161626261616363616162626161b5b46161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcb3b2a19085bd91c540cadec8e0a2657864751032c633a2881934d905d40c9a6c80ea2655e64510732b433aa08195c5d950c806e2eca864217076543210b5bb2a11885a9d9508c06d4eca846216e67543102b5bb2a19085a9d950c806d4eca864216e67542103b3bb2a19085959d5040cacacea8026591657410329b33a28819505d950c80682eca8642140765432109c3b2a11884ddd9508c066eeca846213e674531029c3b2a19084ddd950c8066eeca864213e674521039abb2a190849191c540ca48c8e0a265456475103262b3a288193219d144c8190ce8a0642d4674532106233a288193199d144c098cce8a062564536271046233a28811b199d14480d8cce8a0427645263710461b3a2881914191c540c8a0c8e0a2655d645710325454545454545454545454545454545462626262636363636262626265656565626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32338190ade591d40c862e8ce0642b6064507321b6b3aa0190dc9d950c842d8eca826417167543201b63b2a11885c59d50c40ad6cea806436f67543021b63b2a19085c59d50840ed6cea804636f67542031b5b3aa00995bd9d5040cad2cea8064392657403219d33a28190d09d950c84272eca8264141674532019cbb2a11885059d14c40a70ce8a06433f674530219cbb2a19085059d14840e70ce8a04633f674520319c33a280994fd9d1440ca4ac8e0a64346647503216533a28190b599d14c84192ce8a0642d56745320164b3a281893559d14c4098ece8a0642d36745302164b3a28109b559d14840d8ece8a0462d36745203163b3a2809934d9d1440c8a2c8e0a6435e6457032154545454545454545454545454545454616162626161636361616262616165656161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2fecae864217b65437210ab3b2a1908549d950c086a4eca862413656271043a93b2a19084d9585c810e6cac0e42874a657432107abb2a19083cdd950c085e6eca86240f17654310279bb2a19083c5d950c805e2eca86420ef7654321056bb29a108295d94d00854aeca68240a27653410252bb29a108289d94d080544eca68421665647210356bb2a1908295d950c0854aeca86240a27654310252bb2a1908289d950c80544eca864216656372104473b2a1908219d950c0850ceca862411856271043433b2a1908461585c810e30ac0e4287796543721053535353535353535454545454545454535353535353535360616062606160a960616062606160636061606260616064606160626061606360616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcc3b2a19085c995c50c82e4cae086438065743210a9bab21908359945d0c81acca0e86437d65432107a9bb2a1908359585d0c81acac0e86437d564321077cbb2a19083ddd950c805eeeca86420f67654321059bb2921882bdd9490c055eeca48620ae7652431059bb29a1082bdd94d08055eeca68420ae7653421048bb29920823dd94c90051eeca64821706547321059bb2a19082bdd950c8055eeca86420ae7654321048bb2a118823dd9508c051eeca84621706537421048bb2a190823dd950c8051eeca86421706527431043bb2a190815195c50c80a8cae086437c6543271052525252535353535252525254545454525252525353535352525252abaaa9a862626262636363636262626264646464626262626363636362626262a7a6a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb6ab380a1960595d0c80634ace028657e65432071aa3b2a190850995c50c8194ac0e28654b657432017dbb2a19083e9d950c841f0eca86420f7675432015b3b2921882d5d9490c4162eca48620b0765243105b3b29a1082d5d94d084162eca68420b07653421049bb299208249d94c904120eca6482171654732015b3b2a19082d5d950c84162eca86420b07654321049bb2a1188249d9508c4120eca84621716537420149bb2a1908249d950c84120eca864217165274301443b2a190835995c50c807eace028657d65432701525252525353535352525252545454545252525253535353525252526161a7a6616162626161636361616262616164646161626261616363616162626161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x13165327410a8bab208194e194dc904270ca4e68213065324710a8bb2a19084e1585c10ca70ac0e2865305610473275bb2a190824d9d4c904126cea64802916753241049abb082193a5d9508c05d2eca84620e67564102349abb08211ba5d950c805d2eca86420e67564103248abb08219399d950c805cceca8642167654732104d3b2a1908201d59004c900eac820647c75641032403b2a11881fdd9508c04feeca84620c456731042403b2a19081fdd950c804feeca86420c4567210433e3b2a190831195c4c90188cae064832f6532471052525252535353535252525254545454525252525353535352525252606160a860616064606160646061606460616064606160a7606160a6606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1bab10a18589d58850c2c2eac426816f64537021b0bab10a185bd8d51c08718ca0e86439265430721b1bb2a1908589d950c842c2eca862416f52617043b0bb2a19085bd4589c10f18ac0e42879256210743a933aa1810cf1d950c84244eac248612175612430913ab10a18485d58850c228eac428611375621430913b29a108485d94d08423eeca682411e765341208fbb29a108479d94d084222eac426816564537021913b2a1908485d950c8423eeca862411e765431208fbb2a1908479d950c84222eac4286165635470218a3b2a190844dd950c84222eca86241655261704388bb2a19085954589c10f10cae0864391654370215353535353535353545454545454545453535353535353536161626261616565616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb42b3810a1df995d0c08630ace042877965430721aabb2a19084f19d50c84244cae0486341657243019132b80a1950595c50c098aac0e4287496574302179b3aa1810bd1d950c841e4eca86240b056724310793b2a19082c159c50c81e0eca864216243621750563b29a10824959c850c148eca68240a376534120523b29a10828dd94d084142eca684216f65473021563b2a190824959c84d0148eca86240a376543120523b2a190828dd950c84142eca864216f6537402146bb2a1908231d950c8410aeca86240d56572430142bb2a190835595c50c0874ace042877865437021535353535353535354545454545454545353535353535353616162626161abaa616162626161636361616262616164646161626261616363616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a31ba908599194c841ecc6ca8420f9465437210cc2bb10821d8d9d50c842c6cea864039665724310b1b3aa188165995c50c832ccae086439365743210ab33aa19085559d50c842aacea864035157621043aab3aa18815455d84810ea2aec042873b76543210aa2bb10821c81d94d008640eca682411d76534102903b29a108475d94d08063aeca684216964537210aa2bb1081a481d950c08640eca862411d76543102903b2a1908475d950c8063aeca864216963547210a9abb10821c49d950c08624eca862418c65724310893b2a190863195c50c8318cae086439265437210535353535353535354545454545454545353535353535353606160626061606560616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1b2b882195c595c50c0ae2cae086257d65743102892b388121b55945d0c09aaca0e86257865431072a8ab390821c8595c490c242cae0486340657243108a32b88219321585c90c190ac0e4863486574310278b3aa18812c15d890c4160aec48602ae576243107833aa18813b9d950c805dceca86421704362751055bb29a1082a9d94d080554eca68420a976534210732b3a0811a81d94d080540eca684216e6547310255bb2a19082a9d950c80554eca86420a976543210732b398812281d950c80540eca864216e653741023e2b390821a2dd950c80516eca86420d465724310423b2a190814d95c50c08a6cae08625776543710253535353535353535454545454545454535353535353535362626262afaeadac62626262636363636262626264646464626262626363636362626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb0b2b881a15a995c4d00ad4cae0682548653741028eabb12081c795d8904c23caec480633e6537410288ab388121b19945cd0098cca0e682545653410728eb3a9a0814799d4d04823ccea680433e5627410388b2b881a1319585c900d8cac0e482745562410735133a9a08128d9d4d048146cea68042a96753421050b3a9a0812819d4d040940cea68024d44326751050abb12081a815d89040d40aec48026d442357610743b2a190839dd950c805ceeca8642164654731024ebb2a1908271d950c80538eca864209b76543210413ab21188205d5908c0502eac846212365374102413b2a1908205d950c80502eca8642123562741033ebb2a19080f195c4d00878cae06825446534710253535353535353535454545454545454535353535353535362626262b3b2b1b06262626264646464626262626464646462626262afaeadac62626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x52994dd084268ace642094765347210aa2b390821c899d4d084244cea6840338657234109133a9a0814e195c4d08270cae06843306573421056b3a9a1082b19d4d084158cea68402ab675342105633a9a0812ad9d4d048156cea680433b36475210753b2a190824159c8500d20ace40826a156724103482b388211a8559c5080d42ace0842769654732104f3b2a1908265d950c08532eca862409d675342104cbb2a19082759d4d04813acea680432565374210442b390821a1559c8410d0aace40286c76572341042ab388121b1d95c4d0818ecae06843466534721053535353535353535454545454545454535353535353535360616062606160aa6061606260616064606160626061606460616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x304cae864217f65432710ab2b3882194e9585c10ca74ac0e28654c657432107e3b2a19083ed9d50c841f6cea86402f9675432105bbb2921882c9d9490c0564eca48620f1567431025bbb29a1082c9d94d080564eca68420f15674210375b3aa190829559c500c94aace0826568564710325bbb2a19082c9d950c80564eca86420f15673210475b3a9a10829559c4c1094aace06285685637104275b3a9218829559c4810d4aace042876856271043472b388219469585c10ca34ac0e28657e6543271052525252535353535252525254545454525252525353535352525252606160a560616062606160636061606260616064606160626061606360616062606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a39b290858995c850c2c4cae408637065724310b132b882195c195c50c82e0cae086437c657432109dabb2190844d59c850c226ace40862d46527431089ab388219351945d0c81a8ca0e864377654321079db3aa190844d95c850c226cae40862d45627431089b2b88219351585d0c81a8ac0e8643775643210777b3aa19085890dc85942c486e40ca37043726510b121b883295c10dc59482e086e0ca437c437652109d9ba3290844cd1c859422668e40ca2d443276510899a3883293510c5d9481a8860eca4377436521079da39b290844d0dc859422686e40ca2d43427651089a1b88329350d05d9481a8680eca43773465210744bb2a190820dd950c08506eca86240526572431041bb2a190814995c50c80a4cae086437665437210535353535353535354545454545454545353535353535353b7b6b5b4b3b2b1b0636363636363636364646464646464646363636363636363afaeadacabaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x130654372109dab3a1908495914dc8424ac6a8e4212c65437210a9ab390821c519d50c84228cea8640335657243108a33aa18814d595c50c826acae086432b657432104733aa19082359d50c8411acea864027c5762104346b3aa18811f15d84810cf8aec042868967543210442bb1082193dd94d00849eeca68240826754321027bb29a1082099d50c48104cea860431965473210442bb1081a13dd950c0849eeca86240826753421027bb2a19082099d4d048104cea68043196537421043abb10821a1159c8410d08ace40286c365724310422b388121b0d95c50c8186cae08643296543721053535353535353535454545454545454535353535353535360616062606160ac60616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x531949d0c426cace420874a65243710aaab3882194e595c490c272cae0486331657243105bb3a921882d99d490c416ccea48602b36752431076bb2a19082c559c50c0962ace08624f056743102543b29a108299d94d08054ceca68420ab6572431049ab38821929159c500c948ace082656b65472310543b2a1908299d950c8054ceca86420ab6572341049ab3881a129159c4c10948ace062856b653724104d33a9218826559c4810d32ace04286c55672104346ab38821932595c490c192cae04863496524371052525252535353535252525254545454525252525353535352525252606160a6606160636061606360616064606160646061606360616063606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d8cae048634b65274301902b3810a1d05949d0c0592ca0e486349652430719032b80921d05585d0c0992ac0e286549561430725933a92180ad59d490c4162cea48602af6752430158abb0a1812bd5d850c09d8eca86420ee657432015333a92180a9dd94d0841d2aec82604aa6572430174b3aa1180aa959c50c093eeca684216a654723015333a91a00a9dd950c841d2aec62804aa6572340174b3a99200aa959c4d0093eeca864216a653724014032b900a1a29d950c8409eace04286c85672143027b2b80921b2195c490c07ccae048634865243701525252525353535352525252545454545252525253535353525252526161a9a86161636361616363616164646161646461616363616163636161a7a66161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d6cae0684349653740218eab38190a4fd94dd00858eca0e684346653407219033a9a010c859d4d08423ecea6804337657234018fb3a9a0094dd95c4d00988ac0e42872f6573402152b3a9a010a495d8850c148cea68042aa675342015233a9a0092a99d4d0409ccaec842071334621750482bb10a01a3d5d88500d3eaec48206a0567241034fabb0a101a8159c5080dd0cea8604365654730214cb3a9a010a295d8850c0feaec428069c675342013fabb09201a719d4d040904cae60843246537402127b3a9a010a2d59c8500cfceca86240c6657234013f3b2a190831995c4d0087acae068434565347021535353535353535354545454545454545353535353535353616162626161adac61616262616164646161626261616464616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2cecae086432f65437021892bb10821c4d5d8850c222aec42087246453702188abb1081a4918d51c08586ca0e864329654307218933aa1810c4d9d50c84222cea86043245261704388b3aa18094914589c10d86ac0e428729562107434333aa1810a319d50c8410acea860428b6754320142b3aa180922d9d50c40908cea86042836754302142abb10821a2d5d88500cfccea8604281675432013f33aa18092059d50c408facea86043166547302142abb1081a22d5d884c10fccea6804281675342013f33a9a0092059d4d0408facea680431665374021422bb10821a0d5d88410cfaaec4208716562710433eabb09021c59585c810c72cae086432865437021535353535353535354545454545454545353535353535353616162626161b1b0616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x4e9950c1c871aeca864215556473210c4bb2a19084e5950c085ea4ca6e80433665437021693b2a1908345d950c8419ceca86240cd76543120673b2a1908335d950c84196eca8642120654730212f3b2a1908175d950c840b4eca8624059765431202d3b2a1908165d950c840aeeca86421225637421025bb2a1908129d950c8408aeca86240447654312022bb2a1908111d950c84082eca864214156342170434343434343434350515052505150545051505250515063505150525051509e43434343434343436161626261619d9c61616262616163636161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x1eaca6e8421736543721056ab1ba1085b5590dc8415aca6e84216d6543721072bb2a1908389d950c085c4eca86240df76543102713b2a190837dd950c805beeca8642198465210734c3b2a19083499d50c841a4cea8640295765431026933aa1881255d950c8052aeca86420ea653472103dbb2a19081ddd950c084eeeca8624075765431023bbb2a19081d5d950c804eaeca86421726543210743434343434343435051505250515054505150525051509d505150525051509c43434343434343436061606260616064606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14365437210ab2b2399084e958d1c842acca6e84213a654372104c33aa19081795d8d0840bcaec6840258756341022f2bb1a081161d58d0804b0eac6842154465210374c2bb1a1081799d50c840bccea8640258765431022f33aa1881161d950c804b0eca864215435621047263b2a1908119d950c0848ceca862404276543102233b2a1908109d950c80484eca864214265432107434343434343434350515052505150545051505250515063505150525051509c4343434343434343606160626061609b6061606260616063606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4d9950c41c8b06ea4c20859375261402c9ba93020d45194841ccae6ea4c20856735264012b39a932084e158d1c8426c6a4c20e934654371024ab3aa1881341d950c805a0eca86420cf7654321024b9a93208121cd49900490e6a4c8211d654731022c33aa18811659d50c480b2cea8604351235410762bb3aa1881159d950c804aceca86421385362741024bb2a1908121d950c80490eca864211d3527610421bb2a1908101d950c80480eca864213f5634271043434343434343435051505250515054505150525051506350515052505150a2434343434343434362626262a1a09f9e6262626263636363626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x78b29ba0815a1950c41cb1acea8620459365172402c9b283920aad58dd084316eca864204436517240221b283920dad590dc84144ca6e820566654371026fb3aa188138dd950c805c6eca864216342510763703b2a1908379d950c805bceca8642196546273102c32b9a0813359d50c4819acea86042cf6754321065b3aa18811218d45d00890c6a0e824a1356241073cbb2a19081e1d950c804f0eca8642161425107633b3b2a19081d1d950c804e8eca864216f564327104343434343434343505150525051505450515052505150a350515052505150a24343434343434343626262626464646462626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2e6cae086438365743210932b382190e05950c841e4ccae0864381564321077f3b2a19083f5d950c84170eca28640fa657432105c3b2921883e995d0c481dacae86042f4657432105c3b29a1083e995d084c1dacae84062f46574231076b2ba08193d195d04c81d4cae8064372654732105c3b2a19083e995cc8501dacae64082f46573241076b2b988213d195cc5081d4cae60843726537421076b2b90821bd195c850c1d4cae4086372652743107532b882195c9945d0c80aacae086438065432170515152525151535351515252515154545151525251515353515152525151a5a4616162626161636361616262616164646161626261616363616162626161a3a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a6ce08429236521740cbbb2a190835994d1c840eca6ce08428c56374210c53b2a190835594d0841eb6eca864212156437210a83b2a1908228d9485d029ceca86420c8653472106ebb2a19082bd0855d80db6eca86240aa421567036dbb2a19082a904959c0db0eca864211356473210252b39a1081cdd950c840dceca862406d76543120373b2a19081b5d950c840d0eca864208b36521407323b2a190823d085d580cc2eca86240a04215670330bb2a190828104959c0cbeeca86420d46534217043434343434343435151525251516464515152525151a5a4515152525151a3a243434343434343436161626261616464616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x32ecea864219076534120c83b29a108445194841cf2ecea684219076543120c83b2a1908444d94841d31eeca864218e76543120c73b2a1908621950c85c1428a0ce426c754063721509a83390a31d4c191c84740a8642ec5150436721209ab8310a5399d50c8421aeca682410c7653412086bb29a108431d94d084104a08e6c42c35406732120a2b83109d399d4d08421aeca862410c7654312086bb2a1908431d950c84104a06e8c42c35306742182bb2a190817d15d8084e08eca862410376543120823b2a190840dd950c8407aa086ec4250504367214343434343434343515152525151606551515252515160655151525251516065434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x52e4268ca08f4652170314b90a1b2823cd9485c131ecea8642054654372106c232b8109a2d19485c0db06cae04288b365217042fa32b810994d950c841db08ace04268b456217036c1ab3810a22cd5885c10be8ace0426535643210714bb29a10823d08595c0db0842e0ca68b421657036c20938329a2d04995c0c4eeca68420834652107314bb2a190823cc8595c11b0642e0ca88b321657046c1893832a22cc4995c104eeca864208336521074c7938a1b28150850dd940be842e0ca653214365072fa093832994c490d941c0eeca8642052654321704343434343434343515152525151a9a8515152525151a7a6515152525151a5a44343434343434343616162626161a3a2616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xe856473021742b1ba0108f5590c1c8714cea8642024735061241239a8310a1f5591cc08714cea684202474506123123a2831099f558dd0084be8eac04260621643075030932183a8e5950c85c1d0a80ec6423d54603721742983b2108f54d811c847aa086ce423b56430721c523a8310997d9d50c84048eca682400673560124123b29a108019cd580850faa80ec6423954607321c51ba8310a17d9d4d084048eca862400674560123123b2a1908019d158084cfaa60ec84239536074212fa3a8310981d9d50c8400ceca862400576543120033b2a1908015d950c84072a086ec423856430721434343434343434351515252515160ac51515252515160ab51515252515160aa434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x522b1a3810b2594d05c809062c4ae088556374021201ab3890231d94d049c2b4eca864211f56437021a7bb2a19081fcd9485c121acea68240c4653471206e3b2a190836d9d50c480c8840a2ec790264153706d3b2a1908365d950c841aeeca86421115647302122ab39a0109b99d4d0480e4eca864207176543210363b2a19081add950c840ceeca864207e5634702131bb2a190836108581d4cc2ace860426276543210303b2a1908431519c408c48cea68240c6653412704343434343434343515152525151606451515252515160a351515252515160a2434343434343434360626062606460646062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x27d1949c40d3e6ca4e2083e65431720388b212b981f9591cc084e22c64ae807e56374021822bb218108f5950c49c0e20a84ce627e6547312038829933a09f994dd048208cea862403d56430271143b29a1081859d50c480c2aec8604224214063753033aa1890099d58d08044ceca684207d46521073143b2a19081859d4d0480c2aec6804224213064753033a9a090099d590c8044ceca864207d3652107404bb2a190817d08581d4cbe840a2ec70316243750043b2a19080195d90c0840ccea862403c65431270434343434343434351515252515160a651515252515160a551515252515160a443434343434343436062606260a360a26062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xf084ea2c06aa56347201c833a9a09032194d05c809084e2ac066d274153606b9b2b810a22d58dd0804e24e82ac6070724516301231a8389231994d0481eb2eca8642137546237016c9ab38120a7158d1c80618cea6824124564320713c2b3a1900aa90855d80f204e82a6c0c8241537606cb3aa18902710855d80e184e82a6c12442516073242b39a1009b59d4d0480e2cea68420707654321035b3a9a0901a9d950c8404c6ca0e42881563472016b8923831aa2d085d580c484280e6cac6241536071332b9a0812050855d80c0cc6ae0249235643270143434343434343435151525251516464515152525151a9a8515152525151a7a64343434343434343626262626464646462626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61595d0c84308ca86420f84564321077fbb2a19082e9d9410c8574eca28640fc657432105d3b2921883f195d0c481f8cae86042f5657432105d3b29a1083f195d084c1f8cae84062f5657423107e32ba08193d595d04c81eacae8064373654732105d3b2a19083f195cc8501f8cae64082f5657324107e32b988213d595cc5081eacae6084373653742107e32b90821bd595c850c1eacae4086373652743107ab2b882195cd945d0c82e6ca0e8643836543210750515052505150535051505250515054505150525051505350515052505150a260616062606160636061606260616064606160626061606360616062606160a150515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a8ec064278326517043c18b29382448d94841d052c4268ea074326517043a18b2938263194d085c1e08a0ec4276b5460372167822b9b10c74d581085d428a0ec4276954603721c5ab3a1810d6d9d50c842b4cea864215967543210ad33aa18905659d50c481cc08ac426f67546073212ba2b83109d419d4d08429ecea68420d945760231a7b3a9a09036515d804ca5aeca864211136521047953b2a190836115d8084ce20a84ec6262054276313882a0bb191881505d8c9d0a80ce643655460372143434343434343435151525251516064515152525151606551515252515160654343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4823290b81a40d9485c107eac860e428546521073429b29083a0e9590dc08654cea864204f564370219533a9a10813d58d1c0860acea864203e65437210153b29a1081919d50c840c6cea86420d71246073531b3aa189035c85181cd4d08ca0e4268446521073153b2a19081919d4d0840c6cea68420d71236074531b3a9a09035c84d81d14d06ca0e4288436521074053b2a190863c9850dd4012cea864218e1624375004b3aa18906389850dd40be8ca0e4265365432170434343434343434351515252515160a351515252515160a251515252515160a1434343434343434360616062606160a0606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x51329a3881461950c41c8846aec42084437526140221ba93020c75950dc40b12cea8620456635174022b31a83a0927558dd0840826ea4c2084037526104201ba9300a31d58d1c842306a4c20e917654371023ab3aa1881309d950c80584eca864216142510673cba2b930819d19d50c408e8cea860258c546273102133aa18811119d50c48088cea860431d3526710420b3aa18811019d50c40880cea86024c753627410cb92ba18831d0dd498410e86ea4c0298c52347610c522b930818d5d950c8046aeca86420d3563427104343434343434343505150525051505450515052505150a750515052505150a6434343434343434362626262a5a4a3a262626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x79b29ba010db5950c1c84b06ca0e428ac56374210211ab3810a5b1590dc8414aca6e804368654370217133aa1810b91d950c841c2eca86240e36754320170bb2a190838d9d50c409c0cea8604363564732102f2b39a1083459d50c8419ccea86042d0675432016733aa18093419d50c40892c6a0e84290356214073d3b2a190837559d0c841b8ace86402c2675432016e2b3a18813099d50c40b2e8ac0e427715643217043434343434343435051505250515054505150525051509f505150525051509e434343434343434361616262616164646161626261619d9c6161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xc232ba1908609950c85c286cae086434d657432105d2bb02190bf99d50c84172eca28640fb657432105cbb2921883ed95d0c4816eace08642f3567430215cbb29a1083ed95d084c16eace08462f3567420315bab3820993cd59d040c95aace086436d564703215cbb2a19083ed95cc85016eace06482f3567320415bab3818a13cd59cc41095aace068436d563704215bab3810a1bcd59c8410d5aace048636d5627043156ab380a195b5585c10ca4cac0e8643816543217051515252515153535151525251515454515152525151535351515252515160a360616062606160636061606260616064606160626061606360616062606160a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3a193a8b022811589c40ce884ea2c06a035627104c733aa189014d590dc804806aec42087061452730861238a831a05591cc804808aec420670613527408611b8a83220558dd080608ace8602586765432100310ba18328f1590dc804c40a84ce62c65462370131029933a0b194d891c0606cea8624050564320713a1ab930822810855d80cc4cea86420c624153706862a3b1009a0504959c0c4aeca6842116452610733a22b93081a80c855d810c4cea68420c6231547068629bb100a204c4959c104aeca864211635261074c70b921b2814c850dd41a062e486ca05021435076032b3a18090f0850dd4180acea8624115452617034343434343434343515152525151afae515152525151adac515152525151abaa434343434343434362626262a9a8a7a662626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2b594d1c8424cca86e42154465210734f2b1ba10832958d1c8411cca6e84211a654372103db3aa19081e99d50c840f4cea8640279675432103d33aa18811e59d50c480f2cea8604353465210732633aa190812d9d50c84096cea86402496754321025b3aa18811259d50c48092cea8604288356210471b3b2a19080a959cd084054ace684039725643107152b39a08165c5590c81f2e0ac8642ed65634210743434343434343435051505250515054505150525051509e505150525051509d4343434343434343606160626061609c606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14d651743209d2b3882195319450c9c274cae028654c560432715cb3a8a1902e19d450c8170aec08642f8657432105a3b2921882d995c50c816cace08642f2657431205a3b29a1082d995c508c16cace08462f2657421305432b8a0192b195c50c8158ace086436c654713205a3b2a19082d995c4c9016cace06482f2657321405432b898212b195c4d08158ace068436c653714205432b89021ab195c490c158ace048636c652714304f32b8821932959c410c994cae028654b6514327051515252515153535151525251515454515152525151535351515252515160a46062606260636063606260626064606460626062606360636062606260a360a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x731b2b908231194d085c0eca8ec0642d7475602136ba3ab0091a1158dd0085b08eac04270c24615073860a312839b0d94d085c1cc08ae426cc44506217396b3a9a1082094d901c8504a08c6e4319564307213b2b3a1810b619d50c841aecea864210c264153706bb3aa189043059094dc108a80ec642c34506217321ab39a0109a19d4d0840cecea68420264750621333b3a9a0900991d41848ccceca864207d563470213423a8310989d9d4d08404ccea6842025675342101333a9a0900959d4d0480faa80ce64316564307214343434343434343515152525151606451515252515160a751515252515160a64343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14aac68e0431a56430721432b1ba010c61590dc08716aec8604320564370212b9ab0390a26558d1c084826ac0e428c9653472103babb21810b759d50c841b8cea8642078576432016e33aa18901e15d90c408ecaec860431256473021232bb218109295d90c8408aaec86042485764320122abb218091215d90c40886aec8604285365210471533a9a1080a59d4d084050cea6842074356271041433a9a0901d0d585c813148ca0e426d5653421704343434343434343515152525151606451515252515160a151515252515160a043434343434343436061606260616064606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7db2a399083cd590c81c564ac8e6402f1564327012f2a303990ad9951cc8408c8cae0264f265432710603b2a19083455185cc8096a8c0e642b14651320719bb2a19083884c9811d460eca86420df1326074510bb2a118838484d81d503ceca84620e35463720110bb2a1908384c4981d503ceca86420e3546273010bbb2a19083759505cc8054ca8e0642b0465132074242424243434343424242425151609b5151525251515353515152525151609a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2e15905cc816cac8264e0d26547032176b229903892d159c0c8562ac8264e0b6546132702eb22b89902cd5904c9c096ca8e0642b15461327018bb2a19081ec4c941d905eeca864207713250764103b2a11881e848d4191c2e0642c8aedd32150647103b2a19081e84c94191c2e0462c8aedd231506470b3b2a1908055d950c84026eca86420af564132704141424241414343414142424141509a5052505250535053505250525061509941414242414143434141424241419897616162626161636361616262616196954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f0ca8e6420f26543217068a2b389902c5591cc804948ace2640f05643270168a32b8190ac5951cc840948cae0642f0654327105f3b2a19082f5d590c8057aeca86420ec654327101833aa19081dc4c9811d4ee064a28ec75132607450fbb2a1188370c85815d1b8640a2ce8c2213605740fbb2a19083708c5815d1b8460a2ce8c2312605740a3b2a19081919505cc80c8ac80e642ee654321704242424243434343424242425151609d5151525251515353515152525151609c424242424343434342424242609b609a606260626063606360626062609960984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x6f9b2b810a3d194dd0840ea6cae042972654372103ca9b38210a48d94851c32e8cae042771654321073cb1ab8210a48d58851c32e8ace042771564321077232ba19083dd085d940dba842e0ca6b0142765306ea0938329ac0905d94c0528420eca762654732102eb2b9a10825dd950c8412ceca8624073421736504b3b2a19081cd049cd94128eca864208f365214070a9b3a90a02bd085d940cc8842e0ca6ee421657033220938329bb904995c0f1ec8ae0427706543217043434343434343435151525251515454515152525151a3a2515152525151a1a0434343434343434361616262616164646161626261619f9e6161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x668a3299384811944c1c89426c48ea044136247502409b12283c751944dc099a08ac46e32045602173250129a3b0910094d1d849004a68c2f1d45602713993b2a190853d519c480e9ec8ae06251f46513027883b2a190843dd5908c061eeca864215b63251740853ab211809b98c509d4212eac846035954637201853b2a1908425d950c840dca4086ec3596452731083bb2a19081c4d84915c0e24a068ce31e465130274242424243434343424242425151606551515353515153535151606251516065424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x58ab213980a915908c1c5a08ace260490564723012422b389812855908dc06aeeca86420e94653170287b3aa1908568c9581c50dcac80e462e64653710285323a89812edd950c840e4c8ae06249f564237010f2bb21180b70c8581d50546402aec99763251740163b2a19081d848d811d4506402ace874123604750e3b2a1908368c8581d50c6460a2ce99036215740093b2a190835c8c5815d0c2ac80e462a0564230714242424243434343424242425151609f5151535351515353515160625151609e424242424343434342424242609d609c606260626063606360626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x542a30b8192695904c9c1348ca064e2be65473210c3bb2a118861dd950c84100a8c2e0649e546107322bb22b899026515805cc8aeca8e064299546107321009812ba30599d50c8402cce8a6402146547321007bb2a1188071519c4c08388ace0624da5463710207bb2a1908071519c480c388ace0426da5462710306bb2a190854055018c9ea008a2c64e8a654321074141424241414343414142424141509b5052505250535053505250525061509a41414242414143434141424241416099606160986061609760616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1c2a8ce0462b5564273106e32a38190a49195c4c81b8c8ae062492564723101432a03990a8d5908dc403ae642ca80a76547321087b2ba1180af1d914c480c6ca8e0642aa5642310787b23a89812f1d950c840c6c8ae0624aa4651320770909b82b22d48c55d901b8642e0ca892132746506e18938322a488c5d5900506420eca8a3231567400ebb2a190829cc85d9500c6642e0ca8aa231564073198938322aa84c91941c12ca8e0642a9564231704242424243434343424242425151a1a051515353515153535151626251519f9e42424242434343434242424261619d9c61616262616163636161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x880ac684e3416543720122023129b8d059149cc04800ac6842f3f6543207166a33a90982f09d18c542b46ace04292153612740a7ab39a081331d9148c421aa6c0e249376543720166ab3a18902f0dd588502b448ce062b2142613750a7a3392881b31d950c8421a84c0e26b37645273016832b9a1009ccc8551d80b8eca864205b765432105d93a318a81b519c944c0e28ce4a6031e563741205d9bab10a01b559cd0480e2ace684031e4627513033ab39a0811c0c85519c208a6ce02493e65432701434343434343434352525252545454545252525261616363525252526161a5a44343434343434343616162626161a3a26161626261616363616162626161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6a64ec2a08e7654732011aa13b0a81b9d94dd0806064ce860a23c654327011aa9bb0a0139d909d4c06066cea40823c645237011aaa3b098139d8c9d5006068cea40623c6352470181ab3a18108f1890d5c040a2ae860c438654320711ab1ba9200b9d505d8c0a066aec20843c546137021ab23a9180b9d4c5d900a068aec20643c5361470281b2ba18090f1450d9c080a4ce860a238564310721ab2ba1900b9d085d940e06a8ec20463c4261570381b23a90098f105499c0c0a6cea408238465210731ab2b9a100b9cc85d941206a6ec20483c3261570481b1ba900a0f0c5499c100a8cea4062383652107481b13a180a8f0850d9c140aace86042382643107502b2ba18090e0550c81d808eca8642037654327014343434343434343525252526161b5b4525252526161b3b2525252526161b1b043434343434343436161afae6161adac6161abaa6161a9a86161a7a66161a5a4434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6129bb0a013b9909d4c072aeca864216a64523701220ab9a13016c990dd442b2c8ea46031e36524170c82b39a010a81189d440cc42ae86c0565645230716f323a9180a8cd459c900e826ae084cd5531674023a18ab831235544d1d8086a62ae0c48d353164072221ab8b12016c9185d4c320a8e2c046a064275301aca33a9081c78550dc980c46aec280565465210732b32392980b319d148c421aa6e2c04870426735108e3b2a19082714c5d900a186ca0e482c65316740286a8b9a0131c1891c54c048a6e2c048e764257301860a283931b1944d1d80a066cae04836464523701434343434343434352525252545454545252525261616565525252526161656543434343434343436161abaa6161a9a86161a7a66161a5a46161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3b1951cc840b8ca84e6209f465731022e3228b99027d591cc80612ace84620714657231038ab2389903a1950c85c0b8a8c0e6429f6547321084b2ba11809c5159c8c04e2ca8e0642e85643207184b23a89811c5519c4c08e2c8ae0624e84653107216bb2a19080a0c8419d50506402aec98a6325174014188123b2e298c509d4314a6084ec235213605740d3b2a19081808c5815d0c0460a2ce82431206745300982133a890c8419d50486402aec8e765432170424242424343434342424242515160a25151535351515353515160a1515160a0424242424343434342424242609f609e6063606360636063609d609c609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x67923b1a8816c9d0d9440b64e86ca034065437210679abb120816cdd499040b66ea4c803406452731096ab39a0811c0c9d51840e064ea8c033e6543210767a33a918816d1d894c40b68ec4a603405362741096b2ba18811c109d8d440e084ec6a033e5634210767ab3a190816d5d8d0840b6aec68403404263751096b23a90819c14dd89040e0a6ec48033e4625310767b2b9a10816d9d50c840b6cea86403403254761096a9bb10821c191d48c40e0c8ea46033e3526410796a13b18829c195d0c840e0cae864033e243651073332ba18816198d5c50830cc6ae08433d6543271043434343434343435252525254545454525252526363636352525252abaaa9a8434343434343434362626262a7a6a5a4626262626363636362626262a3a2a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2995909cc0532ac8460e299465130722b2a339900a75950c85c30e0ca86e4280546201738533aa190853c958d041cd8ca8e06427f465173028533a2989053c518d481cd8c8ae06247f564273010f990833aa0759d50c84038cea8642150632517400e33a298905418c509d4034cea864211c653427100a19083b2a36884d8151c24ac8e4062d94652713009232b88193655905c8c0c0ac80e4629c654321704242424243434343424242425151609e5151535351515353515160625151609d4242424243434343424242426061609c606160626061609b606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x168ca84e620a8654231705432291838969519c84c14cac8264e0a8546130722d322b89182999508c5c0b4ca8e0462a664523071173b2a19080819d508c4040ce8a46021f65472310102ba3098107d591c4c803e8cae06422b765432100dbb2a190803d1d940c841eaec826401d2310654707b3aa11880744c81591c3a06428caea765423107414142424141434341414242414150995052505250535053505250525061509841414242414143434141424241416097606160636061606360616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x71a9bb0a012c0990dd4418484ce0a2771645273013c21338289a8d189d44c0e808ca462f6f6452307171b23a9180ac054d1d8818462ae0c4971536174023c18ab831228cd45d8900e806ac284f6f536140722c9ab8b1202f054dd09824eeac68240aa64275301ad233a908196cd5c59083208ac0e2656a645273012ca33928982f0991cc542b46aec24085b4672531093bb2a19082a94c5d900b206ca0e4836a536174028dbb2a19081b49905cd41ae6aec2408a0264351076ba33a9081a8054d1881f1c6cae04836e64523701434343434343434352525252545454545252525261616363525252526161656543434343434343436161a7a66161a5a461616363616163636161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xac5634721065329a0390b2cd59c08511aac6e8420413567021464b29a010bc89590dc84132ca6e8042c5653470213d2b3a1908054dd5885003a8420aec727564723100ea0902bb1c9d591c4c82a08ac0e427145647321025ab39a1082f51d58840cdeeca86240bb4576213037bb2a19082ed15d848c0d2eca864204f65374021099bb2908219159d0c840c6ace86403906253401731ab3a1881641854d009e9c8ac0e426c8653402174343434343434343505150525051506450515052505150a0505150525051509f434343434343434361616262616164646161626261619e9d6161626261619c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x71232b80993e9951cc840ee8cae0264f4654327103d2a338190ad5591cc84054ca80e642b0465132703d322b8190ad5951cc84054ac80e642b0456132705fbb2a190825d1945cc80260c8a642eaf465132077109938232be8c85d9500ee264e08caf4321657403d109b832a2d48c5d9500546420eca8b0132465703d1893832a2d4c85d9500544620eca8b01234657009818932a3abc4c91941c14ca8e0642ae4651327042424242434343434242424251519f9e51515252515153535151525251519d9c42424242434343434242424261619b9a616162626161636361616262616199984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1515467103259b1923a882ad8c915c4156c468ae213b46532710ba3b2a19081e505581cc8f280ac2e655364573210afbb2a19081d905581cc8ec80ac2e65124561073206993b082a541915c4c82a0c8ae06431445610327873b2a19082598c9c51412cc64e08a29163274510843b2a11881b98c9c5140dcc64e08a2e623651074843b2a19081b988dc5140dcc46e08a2e632651074833b2a190836055180c9db00a8c264f13456103274242424243434343424242426061606552525252535353535252525260616065424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x245950c9c40f88ace20647c5467103248b192a3881f08d9c4150f864ce20a88965432710afaa3b0819251951c4c8128ca8e064287654732108333aa19081a1951c4c80d0ca8e064284654327108333a299081a1915c4c80d0c8ae06428464532710af993b082a2518c9c550128c64e0a8287632754108333992a081a18c9c5500d0c64e0a828463254710833391aa081a188dc5500d0c46e0a828462354710063b2a190809d951c4c804eca8e06428365432710424242424343434342424242606160a2525252525353535352525252606160a1424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x24d950c9c411aca864e2080546701324b31928a3846d94d09c4236ca486e207c4561703224a028b399221951cc840868cae02648565432710842a3b00994a905580c9cd2c8ae06424f546017320bb3aa190804c0c49d51828cea864209463251740083b2a118818cc498151c24cae86402d745637102083b2a190818c84d8151c24cae84602d7456271038322883b193619505cc80d00a82c64e8b654321704242424243434343424242425151609e5151525251515353515152525151609d4242424243434343424242426061609c6061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1d28cae26047f465713025d9b0a392813d1944c1c8dcc6284ae10d3261507435ab238918209914c49c1764a08e6c24f456021733729021b38c348d4185d0d6ca8e0642825462037183b3a2989019d519c480ccec8ae06247e645317201619083b2a18cc8581d50c6460a2ec94e632517400933a298901a18c509d40c0460a2ec90c25306741092ba31018980c8581d50d0a4086ec30c36215740073b2a1908099519c480c4cc8ae06248164531270424242424343434342424242515160a1515153535151535351516062515160a0424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x840ca8642f4265437210c5aa338190cf1951cc840820ac6842f4165432107c5b1ab8210cf158dd0840820ca8642f415634210768ab3a190825d9d50c842ae8cea4206bc35762140aba33a8901af0d5d8490254c8ae0427216547321068b2b9a10825d5d8d0842ae6aec4208bc46752130ab9abb09022f119d448c254a6ce042921563742105ea33a90819cd95d0c840e4cae864025b124365703932ba188116c850d95c20ac8ae04274065432170434343434343434351515252515154545151525251516363515152525151a1a043434343434343436161626261619f9e61616262616163636161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x155654327102e9930aba01648d855d00b264c2ae8151456170322c0228b193d51951cc840ae08a2c64f22546013278722883b1962d45181cc9960a8c264f20546017326033aa19082fd9d50c8417ccea86420966325174032bb2a118843d519c4c0a14a8ce06255a4563710232bb2a190843d519c480e14a8ce04275a45627103842a33809956d9505cc8254ac80e6432154601327424242424343434342424242515160645151525251515353515152525151609c424242424343434342424242606160646061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x7cb193aa083c4d895041de24c6a820eef36254710bd3b2a190837c55180c9dbe0a8c264f9865473210ba33aa190838105581cc9c080ac2e656354610327ba33a2990838145181cc9c0a08c2e656345610327973b2a1908174c985d500ba64c0ea82b3632754108733992a081288d85d5009446c0ea82f036254107873391aa08128c985d5009464c0ea82f026354107afaa3388190a58c9c550052c64e0a8362546103274242424243434343424242426061606452525252535353535252525260616065424242424343434342424242606160646061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x15832a3990a9d950dc841b4ca8e06428a465713206d322b8189229591c8c4212aec84620cc56437210302b238118a71950c841db4a8ce04268a6547321084b3aa19083319509cc40c0ca8e06429c5642310784b3a298903319145cc80c0c8ae06249c46513207158190bb2a29cc859d501b4642e0ca88a132746506d18938322a288c5d5900c0462e0ac89c321654076d109b82a3228c85d9500c0642e0ca89c231564073018938322a704c91941c10ca8e06429b654321704242424243434343424242425151a3a25151535351515353515162625151a1a042424242434343434242424261619f9e6161626261619d9c6161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xb6654273105632a11b88299591cc804b28ace4260ab6542317067232b809924d951c8c408a8cae0264a46542371032b3aa118855c5194c81cdec8ae0462e95643720110b3aa11881e884d81d503ecea8462079213605740b91883b2a370c498151c58cae86402782136057407aa3b009907595d08c4038cae8460327652437100833aa118836d9505c8c0c6ac80e642aa654231704242424243434343424242425151609c5151525251515353515152525151609b4242424243434343424242426061609a606160636061606360616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xea6547321075329ba108155950dc841108ca420e688365210741fab21b908221158841cd106ac420e83f654372101b32ba190804cd9d48410266cea40289446527103099b3a88122511945c80d288ca0e42687465210731b32b9a10804d19d4840c268cea4026943652710409a33a8811a50d945c811286ca0e428873652107405bb2a190802995d0c84014cae864038f625431070532ba188163d8550c81f1ec0a8642e5465432107434343434343434350515052505150a0505150525051509f505150525051509e4343434343434343606160626061609d606160626061609c606160626061609b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xb9564173205bab2099382dd1940c9c564ac8264e0b4654732102f322b89902d95904c81cbcca8e0642b646503217193b2a19080c59d50c84062ce8a640230564732101733aa1908085591c4c80428cae0642e1546371201733aa1188085591c48c0428cae0462e1546271301009812b239e95185cc80f48ac0e642b556413207414142424141434341414242414150985052505250535053505250525061509741414242414143434141424241416096606160626061606360616062606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1e4ca6e82416c65431720669ab3892029158dd0084886ace24816b65431270669b2b8120a9194dd0480886cae04836b5643027170b2ba189037508581d4dba840a2ec6c221460537159bb2a1081e0491814dcf0048a2c6f61654731202d32b9a09055d1d94840eae8eac40265c65734210c39bb292082ec58d509c1760a6c84e29f365241070ea1083b29b6d95d0c481b6ace8604395645271306d32ba1881641519c408f20c8ae02476a654312704343434343434343515152525151545451515252515160a151515252515160a04343434343434343606260626064606460626062609f609e60626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xab5634721062b29a083932d15d8840e36aec864211b576432013e1b29083a4a959d0c40a1ac2a6804f0d6053412762329a0813ce15188dc413aac68e42125564327103cab3a190849d5d188c424eae8c46031442510763a822b93081c715d188c4238ae8c4603355462731024ab39a1082ecd59c8501766ace40832d4257310634b3a9a0811ad15c984c0d68ae4c06282563472104a23a93081b5c491418ddae048a2c6f11425107633422b93081c31854d009e18c0a6824f24564327104343434343434343505150525051506450515052505150a450515052505150a34343434343434343626262626464646462626262a2a1a09f626262629e9d9c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x164ac84e602a55642307152a32898392895908dc04b4a8c0e462a6564237018833aa19083351589c4c08a8ac0e264a4564230178833a298903355185c8c08aa8c0e462a4465130271811883b2a38484d815d03cace84602e0213605740f233a898138048d811d45acea86420de546372010f99083b2a0ac0c859d50586420cea8785462730116189033a29e11585cc0850ca8e0642a3564230174242424243434343424242425151609d5151535351515353515160625151609c4242424243434343424242426061609b6061606260616063606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x139654317202c8a3129b848991449cc0ac82c4ae0738654312702c81a93238c894d809d04ac60a4ce293856340271672b3a1810a599d50c482ae8cae40275a24651307c39b3a8a1046d951c4c829e8ca0e4271f654731206732b9a09055cd59c84112caec680435a23560417c3a2bb0190d3cd585c81236ac6e08431f5637402137b2ba18901b995d0c480dcace6804359246513073632ba18814354d9c40921ac8ae0247376543127043434343434343435151525251515454515152525151606351515252515160a0434343434343434360626062609f609e606260626063606360626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3fd951cc841748cae6420ba564732107f32a19083ae9951cc841fcac86420efe465321071a3b2a1908089d9500c8444eca826401976541032113b2a1188065d95080c432eca84260e565437210113b2a1908065d950c08432eca86240e5654273100cbb2a19083959505cc81caca80e642fd65432107404140424041404340414042404140965051505250515053505150525051509540414042404140434041404240414094606160626061606360616062606160934041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0xd2564327106723299388339590c9c4180c602a8e50e361054725f3180aa39259950c805da4a482ce609565432701672128b398341194c85c19ca482ce60d05643217026018b13aa1180c589d50960264ca8e4a01326547601081aa3b43848c151d97c4206a8ec962541603725818b12a39280c58951d7ac602a8e47331062547323232324041404340414062404140983232323250515053505150625051509732323232404140434041406240414096323232326161959461616262616193923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1694d8509c0ae6ac28e0589546237102ba9b0a3901594d8509c17cca62e841871653742026bb1a28094c99508dc4214a2c6480f4f465230712d1020b2b995c09059cd4ae4082cea6562041657326bb2a1908428c594109e64c860ea434f463052715f2100bb29c28850158df0e2840eca74f642503718500a11b2bc25458c901e9ec8064ae2cc5634120732323232414143434141505441415054323232325061509a506150625061509932323232414143434141606241416098323232326061609760616062606160963232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x261950c9c40bca8c4620e5e456231079731aa08391755188c41c22e620c4a8d2564321076012a3081bb45194c841d8048ac206ed1564321074c188313aa17840c9951cbc0264ca8e5d1032654708bb2a1908300840d519d804026a8cebf2546103769098312a3b440c58951da2260c4a8e9765432107323232324041404340414062404140963232323250515053505150625051509532323232404140434041406240414094323232326061609360616062606160923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1fcca8e6420fb654321707db22990b83e5950c85c130ca8e0642b86547321026232b8190be1950c85c098ac8e0642f8645321700c8190aa3b394c8581d5062cae86420e21326075418b2ba18903888c581d5030eca84260e45463721018b2ba1098388c8581d5030eca86240e4546273100c3b2a19083915185cc806ca8c0e642f765432170414142424141434341414242414160995151525251515353515152525151609841414242414143434141424241416097606160626061606360616062606160964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xed5467302149b2a109b824d91484dc17eca8e426096654271304b32a0b91824595084dc12aca8e0426ea5463072124a32b8190a4195084dc092ac8e064290645213700c33aa10980d884d81d502e0642a8ec2a321065470b81892a3b0a8c481951ebea860ec4229321065470b32ba109804c08c551d8280642a8ec64231605470a01892a3b1904c98151d280a86c42e8f654213704141424241414343414142424141609c5151525251515353515152525151609b4141424241414343414142424141609a606360636063606360996098609760964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x6f654321703632a190839bd0d9449c0d2ac846e026f6134057234a1b28b901b184d0149cd6ac84602e6f4256037134b2a193881bd409059ccd284ac0e626c5024163735b2a190839b10d94481cd884ac062e6b3461502737980b123a9a584d01d48d8602c48ae6b436512073790829a3b1b08414d19cd2a0482ec66b4256031734980b13a29ad84d0149cd6a0482c6e6a654321073232323240414053404140624041409c3232323251515353515160625151609b323232324041409a404140624041409932323232609860976062606260966095323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x72463517203923128b98415158c9c04e4c2680e4a6746351720393092039a99d18945cc20ac8264ea1044563270139229b03909c914981cc60a8ca64e20725034172633a29b03909c940905cd8ce8a4c0e630554032761822329938819d90c55c80cec842ae61046143270539081b2b9219c04d59c90ce206cae4866643157203908132b9a19c04959cd0ce204cae686664215730828b0193a2c10144c9d1a082c064e8b8665432107323232324041406540414065404140653232323251516065515160655151606532323232404140a04041409f4041409e32323232609d609c609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1caca8e0642fd654732103da32b8190be9950c85c0f6ac8e0642fa645321701b2a338190bdd950c841cf6ca8e0642fa546321701b322b8190bdd590c841c6cca8e0642f74653210772990b832a3f4c85d9500f6264e0ca8fa321654703d918b832a3e8c49951c06c426e0ca8f7321654073d990b832a3e884d951c06c624e0ca8f7231654071b190b832a3dc4c99501c16ca8e0642f66543217041414242414143434141424241419d9c51515252515153535151525251519b9a41414242414143434141424241419998616162626161636361616262616197964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f8ca8e6420f5654327105bab2399083cd590c9c416eca8e6420f3654327100899083a32b499145cc81a4c8a0e642ed654327100ca3b288190cd95d0c84066cae864037a6532741018989032ba0c08c4195d0604602cae8df4653710218909832ba0c0c84195d0606402cae8df4652710317989032ba1dd1945c0c8ee8ca0e264f465432107424242424343434342424242505150995051505250515053505150525051509842424242434343434242424260616097606160626061606360616062606160964242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x689b2a0b90334d9505c82208c40ae638b62450371269a8b381255d194c9c061484c0ea275a246501736898a933a0340d950481d9a62a4ce80cf3654127023021309ba90810985cd48a0482c6ae440241635726a3b12818d5c854d1c189ceca864205c536142708812083ab1e2c50940dd88a084c26ae44042613578512083ab1d69085419cce4840c2ae65b3561420732323232414143434141505241415054323232325061509b505250525061509a32323232414143434141626241419998323232326161979661616262616195943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x338d95041c9966ca82e04ce264501736593228389e1c594c91c30e0c846ae31b654321072598a833a1124c54191c88a62a0ce844831506472259020b3a9924810595cc8a4082cea64820416573329a8833a11bd44d81d0a146a02c8e4bb03154267329200b3a9c28904195ccde804c2ea6bb12045367840829923b1b854c1891cdc0842c6ae6d1530624732323232414143434141505241415054323232325061509a505250525061509932323232414143434141609841416097323232326061609660616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5d23283990bf1950c85c172ac8e6420fb654321075cb2a399083ed590c841d308ca0e642b8465032171123b281908640c85d19464cae8642033654732101932ba18900cd951cc480626402ca8ee2465370211932ba10980cd951c84c0624602ca8ee24652703118898132a3b891945c0c8f68ca0e642fa65432107414142424141434341414242414150975051505250515053505150525051509641414242414143434141424241416095606160626061606360616062606160944141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x18d456327012f21302b9896091815c4cb484c0ae6259246051372f18a833a11604d419c90b462a0ce8459135062476032103a98b38991404de208c04a6e2cd264501376029883b2133854d8091e206a02c8e4cd1536024723bb2a190813519c940c4ca8c40ea635756243170329a883b2155d944d09c21e8c04a6e2bc04263157323232324141434341415052414150543232323250615063505250525061509832323232414143434141609741416096323232326061606360616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x559590c9c42ac8ca20e6552564327109732ba1908635158dc40b1a8ac4e207555643210797323a88196355185cc831aa8c0e64355465103270899082a3b30159d0c84180ace864030e6547321060233a8819441951cc48220ca8e60438b5463721060233a8811c41951c84c220ca8e40638b5462731087322b881962d1585c0cb168ac0e2653c65432107424242424343434342424242505150545051506250515063505150625051509a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2dd5909cc415aac846e20eb6543721052ab211b882a1951cc840b08cae4206ac5642310760232b88193395185c8c19ca8c0e46293465103271898903b2a08559d08c4042ace8460374653274100c233a8819079195c4c083c8cae0624e0546372101018903b2a07c8c4159d03e4602ace879546273100ba32b88193719505cc81b8ca80e64292465103274242424243434343424242425051509a5051505350515053505150625051509942424242434343434242424260616098606160626061606360616062606160974242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xeb65473210472b21938823919441cc90cac864e209a654732108732ba190832d158dc409968ac4e2068d5643210787323a881932d5185cc8196a8c0e6428d465103271798903b2a05d59d0c8402eace864035f326510740ba33a88190b0c481951c586042ca8e76546372100ba33a88118b084c1951c584062ca8e7654627310af8832193a9d91585c0c8ec8ac0e2648c564321074242424243434343424242425051509c5051506250515063505150625051509b4242424243434343424242426061609a606160626061606360616062606160994242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x8a48ca20e641246517032290b022b990c919441cc8242c08ea64024651073abb21ab8904291588dc06548ca64e20bd453076215d8982b3a11390d5c18860e8ca4e6207250341627388298a313d3d90c55c80d8c842ae610d61423705abb0983a12d3d84d01c957686a0ce252d463517208508311baa1b184901cd60e4c028ae66746251370950b0193a2c359048dd40e2a0682c4e7050341627323232324041406340414065404140653232323251516063515160655151606532323232404140634041409d4041409c3232323260636063609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180
]

def CVerify8 (i : ℕ) : Bool := scan (octChecked 7 cr7 cr8 cj8 i) 0 (2^7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked7 : scan CVerify7 0 cr6.size = true := by
  have cblock7_0 : scan CVerify7 0 1 = true := by decide +kernel
  have cblock7_1 : scan CVerify7 1 1 = true := by decide +kernel
  have cblock7_2 : scan CVerify7 2 1 = true := by decide +kernel
  have cblock7_3 : scan CVerify7 3 1 = true := by decide +kernel
  have cblock7_4 : scan CVerify7 4 1 = true := by decide +kernel
  have cblock7_5 : scan CVerify7 5 1 = true := by decide +kernel
  have cblock7_6 : scan CVerify7 6 1 = true := by decide +kernel
  have cblock7_7 : scan CVerify7 7 1 = true := by decide +kernel
  have cblock7_8 : scan CVerify7 8 1 = true := by decide +kernel
  have cblock7_9 : scan CVerify7 9 1 = true := by decide +kernel
  have cblock7_10 : scan CVerify7 10 1 = true := by decide +kernel
  have cblock7_11 : scan CVerify7 11 1 = true := by decide +kernel
  have cblock7_12 : scan CVerify7 12 1 = true := by decide +kernel
  have cblock7_13 : scan CVerify7 13 1 = true := by decide +kernel
  have cblock7_14 : scan CVerify7 14 1 = true := by decide +kernel
  have cblock7_15 : scan CVerify7 15 1 = true := by decide +kernel
  have cblock7_16 : scan CVerify7 16 1 = true := by decide +kernel
  have cblock7_17 : scan CVerify7 17 1 = true := by decide +kernel
  have cblock7_18 : scan CVerify7 18 1 = true := by decide +kernel
  have cblock7_19 : scan CVerify7 19 1 = true := by decide +kernel
  have cblock7_20 : scan CVerify7 20 1 = true := by decide +kernel
  have cblock7_21 : scan CVerify7 21 1 = true := by decide +kernel
  have cblock7_22 : scan CVerify7 22 1 = true := by decide +kernel
  have cblock7_23 : scan CVerify7 23 1 = true := by decide +kernel
  have cblock7_24 : scan CVerify7 24 1 = true := by decide +kernel
  have cblock7_25 : scan CVerify7 25 1 = true := by decide +kernel
  have cblock7_26 : scan CVerify7 26 1 = true := by decide +kernel
  have cblock7_27 : scan CVerify7 27 1 = true := by decide +kernel
  have cblock7_28 : scan CVerify7 28 1 = true := by decide +kernel
  have cblock7_29 : scan CVerify7 29 1 = true := by decide +kernel
  have cblock7_30 : scan CVerify7 30 1 = true := by decide +kernel
  have cblock7_31 : scan CVerify7 31 1 = true := by decide +kernel
  have cblock7_32 : scan CVerify7 32 1 = true := by decide +kernel
  have cblock7_33 : scan CVerify7 33 1 = true := by decide +kernel
  have cblock7_34 : scan CVerify7 34 1 = true := by decide +kernel
  have cblock7_35 : scan CVerify7 35 1 = true := by decide +kernel
  have cblock7_36 : scan CVerify7 36 1 = true := by decide +kernel
  have cblock7_37 : scan CVerify7 37 1 = true := by decide +kernel
  change scan CVerify7 0 38 = true
  exact scan_cat (m := 1) (n := 37) cblock7_0 (scan_cat (m := 1) (n := 36) cblock7_1 (scan_cat (m := 1) (n := 35) cblock7_2 (scan_cat (m := 1) (n := 34) cblock7_3 (scan_cat (m := 1) (n := 33) cblock7_4 (scan_cat (m := 1) (n := 32) cblock7_5 (scan_cat (m := 1) (n := 31) cblock7_6 (scan_cat (m := 1) (n := 30) cblock7_7 (scan_cat (m := 1) (n := 29) cblock7_8 (scan_cat (m := 1) (n := 28) cblock7_9 (scan_cat (m := 1) (n := 27) cblock7_10 (scan_cat (m := 1) (n := 26) cblock7_11 (scan_cat (m := 1) (n := 25) cblock7_12 (scan_cat (m := 1) (n := 24) cblock7_13 (scan_cat (m := 1) (n := 23) cblock7_14 (scan_cat (m := 1) (n := 22) cblock7_15 (scan_cat (m := 1) (n := 21) cblock7_16 (scan_cat (m := 1) (n := 20) cblock7_17 (scan_cat (m := 1) (n := 19) cblock7_18 (scan_cat (m := 1) (n := 18) cblock7_19 (scan_cat (m := 1) (n := 17) cblock7_20 (scan_cat (m := 1) (n := 16) cblock7_21 (scan_cat (m := 1) (n := 15) cblock7_22 (scan_cat (m := 1) (n := 14) cblock7_23 (scan_cat (m := 1) (n := 13) cblock7_24 (scan_cat (m := 1) (n := 12) cblock7_25 (scan_cat (m := 1) (n := 11) cblock7_26 (scan_cat (m := 1) (n := 10) cblock7_27 (scan_cat (m := 1) (n := 9) cblock7_28 (scan_cat (m := 1) (n := 8) cblock7_29 (scan_cat (m := 1) (n := 7) cblock7_30 (scan_cat (m := 1) (n := 6) cblock7_31 (scan_cat (m := 1) (n := 5) cblock7_32 (scan_cat (m := 1) (n := 4) cblock7_33 (scan_cat (m := 1) (n := 3) cblock7_34 (scan_cat (m := 1) (n := 2) cblock7_35 (scan_cat (m := 1) (n := 1) cblock7_36 (cblock7_37)))))))))))))))))))))))))))))))))))))

lemma ccover7 : ∀ A : Mat 7, Good A → ∃ i : Fin cr7.size, Reindex A (colex 7 cr7[i]) := by
  exact oct_cover_step cr6 cr7 cj7 (by decide +kernel) ccover6 cchecked7

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked8 : scan CVerify8 0 cr7.size = true := by
  have cblock8_0 : scan CVerify8 0 1 = true := by decide +kernel
  have cblock8_1 : scan CVerify8 1 1 = true := by decide +kernel
  have cblock8_2 : scan CVerify8 2 1 = true := by decide +kernel
  have cblock8_3 : scan CVerify8 3 1 = true := by decide +kernel
  have cblock8_4 : scan CVerify8 4 1 = true := by decide +kernel
  have cblock8_5 : scan CVerify8 5 1 = true := by decide +kernel
  have cblock8_6 : scan CVerify8 6 1 = true := by decide +kernel
  have cblock8_7 : scan CVerify8 7 1 = true := by decide +kernel
  have cblock8_8 : scan CVerify8 8 1 = true := by decide +kernel
  have cblock8_9 : scan CVerify8 9 1 = true := by decide +kernel
  have cblock8_10 : scan CVerify8 10 1 = true := by decide +kernel
  have cblock8_11 : scan CVerify8 11 1 = true := by decide +kernel
  have cblock8_12 : scan CVerify8 12 1 = true := by decide +kernel
  have cblock8_13 : scan CVerify8 13 1 = true := by decide +kernel
  have cblock8_14 : scan CVerify8 14 1 = true := by decide +kernel
  have cblock8_15 : scan CVerify8 15 1 = true := by decide +kernel
  have cblock8_16 : scan CVerify8 16 1 = true := by decide +kernel
  have cblock8_17 : scan CVerify8 17 1 = true := by decide +kernel
  have cblock8_18 : scan CVerify8 18 1 = true := by decide +kernel
  have cblock8_19 : scan CVerify8 19 1 = true := by decide +kernel
  have cblock8_20 : scan CVerify8 20 1 = true := by decide +kernel
  have cblock8_21 : scan CVerify8 21 1 = true := by decide +kernel
  have cblock8_22 : scan CVerify8 22 1 = true := by decide +kernel
  have cblock8_23 : scan CVerify8 23 1 = true := by decide +kernel
  have cblock8_24 : scan CVerify8 24 1 = true := by decide +kernel
  have cblock8_25 : scan CVerify8 25 1 = true := by decide +kernel
  have cblock8_26 : scan CVerify8 26 1 = true := by decide +kernel
  have cblock8_27 : scan CVerify8 27 1 = true := by decide +kernel
  have cblock8_28 : scan CVerify8 28 1 = true := by decide +kernel
  have cblock8_29 : scan CVerify8 29 1 = true := by decide +kernel
  have cblock8_30 : scan CVerify8 30 1 = true := by decide +kernel
  have cblock8_31 : scan CVerify8 31 1 = true := by decide +kernel
  have cblock8_32 : scan CVerify8 32 1 = true := by decide +kernel
  have cblock8_33 : scan CVerify8 33 1 = true := by decide +kernel
  have cblock8_34 : scan CVerify8 34 1 = true := by decide +kernel
  have cblock8_35 : scan CVerify8 35 1 = true := by decide +kernel
  have cblock8_36 : scan CVerify8 36 1 = true := by decide +kernel
  have cblock8_37 : scan CVerify8 37 1 = true := by decide +kernel
  have cblock8_38 : scan CVerify8 38 1 = true := by decide +kernel
  have cblock8_39 : scan CVerify8 39 1 = true := by decide +kernel
  have cblock8_40 : scan CVerify8 40 1 = true := by decide +kernel
  have cblock8_41 : scan CVerify8 41 1 = true := by decide +kernel
  have cblock8_42 : scan CVerify8 42 1 = true := by decide +kernel
  have cblock8_43 : scan CVerify8 43 1 = true := by decide +kernel
  have cblock8_44 : scan CVerify8 44 1 = true := by decide +kernel
  have cblock8_45 : scan CVerify8 45 1 = true := by decide +kernel
  have cblock8_46 : scan CVerify8 46 1 = true := by decide +kernel
  have cblock8_47 : scan CVerify8 47 1 = true := by decide +kernel
  have cblock8_48 : scan CVerify8 48 1 = true := by decide +kernel
  have cblock8_49 : scan CVerify8 49 1 = true := by decide +kernel
  have cblock8_50 : scan CVerify8 50 1 = true := by decide +kernel
  have cblock8_51 : scan CVerify8 51 1 = true := by decide +kernel
  have cblock8_52 : scan CVerify8 52 1 = true := by decide +kernel
  have cblock8_53 : scan CVerify8 53 1 = true := by decide +kernel
  have cblock8_54 : scan CVerify8 54 1 = true := by decide +kernel
  have cblock8_55 : scan CVerify8 55 1 = true := by decide +kernel
  have cblock8_56 : scan CVerify8 56 1 = true := by decide +kernel
  have cblock8_57 : scan CVerify8 57 1 = true := by decide +kernel
  have cblock8_58 : scan CVerify8 58 1 = true := by decide +kernel
  have cblock8_59 : scan CVerify8 59 1 = true := by decide +kernel
  have cblock8_60 : scan CVerify8 60 1 = true := by decide +kernel
  have cblock8_61 : scan CVerify8 61 1 = true := by decide +kernel
  have cblock8_62 : scan CVerify8 62 1 = true := by decide +kernel
  have cblock8_63 : scan CVerify8 63 1 = true := by decide +kernel
  have cblock8_64 : scan CVerify8 64 1 = true := by decide +kernel
  have cblock8_65 : scan CVerify8 65 1 = true := by decide +kernel
  have cblock8_66 : scan CVerify8 66 1 = true := by decide +kernel
  have cblock8_67 : scan CVerify8 67 1 = true := by decide +kernel
  have cblock8_68 : scan CVerify8 68 1 = true := by decide +kernel
  have cblock8_69 : scan CVerify8 69 1 = true := by decide +kernel
  have cblock8_70 : scan CVerify8 70 1 = true := by decide +kernel
  have cblock8_71 : scan CVerify8 71 1 = true := by decide +kernel
  have cblock8_72 : scan CVerify8 72 1 = true := by decide +kernel
  have cblock8_73 : scan CVerify8 73 1 = true := by decide +kernel
  have cblock8_74 : scan CVerify8 74 1 = true := by decide +kernel
  have cblock8_75 : scan CVerify8 75 1 = true := by decide +kernel
  have cblock8_76 : scan CVerify8 76 1 = true := by decide +kernel
  have cblock8_77 : scan CVerify8 77 1 = true := by decide +kernel
  have cblock8_78 : scan CVerify8 78 1 = true := by decide +kernel
  have cblock8_79 : scan CVerify8 79 1 = true := by decide +kernel
  have cblock8_80 : scan CVerify8 80 1 = true := by decide +kernel
  have cblock8_81 : scan CVerify8 81 1 = true := by decide +kernel
  have cblock8_82 : scan CVerify8 82 1 = true := by decide +kernel
  have cblock8_83 : scan CVerify8 83 1 = true := by decide +kernel
  have cblock8_84 : scan CVerify8 84 1 = true := by decide +kernel
  have cblock8_85 : scan CVerify8 85 1 = true := by decide +kernel
  have cblock8_86 : scan CVerify8 86 1 = true := by decide +kernel
  have cblock8_87 : scan CVerify8 87 1 = true := by decide +kernel
  have cblock8_88 : scan CVerify8 88 1 = true := by decide +kernel
  have cblock8_89 : scan CVerify8 89 1 = true := by decide +kernel
  have cblock8_90 : scan CVerify8 90 1 = true := by decide +kernel
  have cblock8_91 : scan CVerify8 91 1 = true := by decide +kernel
  have cblock8_92 : scan CVerify8 92 1 = true := by decide +kernel
  have cblock8_93 : scan CVerify8 93 1 = true := by decide +kernel
  have cblock8_94 : scan CVerify8 94 1 = true := by decide +kernel
  have cblock8_95 : scan CVerify8 95 1 = true := by decide +kernel
  have cblock8_96 : scan CVerify8 96 1 = true := by decide +kernel
  have cblock8_97 : scan CVerify8 97 1 = true := by decide +kernel
  have cblock8_98 : scan CVerify8 98 1 = true := by decide +kernel
  have cblock8_99 : scan CVerify8 99 1 = true := by decide +kernel
  have cblock8_100 : scan CVerify8 100 1 = true := by decide +kernel
  have cblock8_101 : scan CVerify8 101 1 = true := by decide +kernel
  have cblock8_102 : scan CVerify8 102 1 = true := by decide +kernel
  have cblock8_103 : scan CVerify8 103 1 = true := by decide +kernel
  have cblock8_104 : scan CVerify8 104 1 = true := by decide +kernel
  have cblock8_105 : scan CVerify8 105 1 = true := by decide +kernel
  have cblock8_106 : scan CVerify8 106 1 = true := by decide +kernel
  change scan CVerify8 0 107 = true
  exact scan_cat (m := 1) (n := 106) cblock8_0 (scan_cat (m := 1) (n := 105) cblock8_1 (scan_cat (m := 1) (n := 104) cblock8_2 (scan_cat (m := 1) (n := 103) cblock8_3 (scan_cat (m := 1) (n := 102) cblock8_4 (scan_cat (m := 1) (n := 101) cblock8_5 (scan_cat (m := 1) (n := 100) cblock8_6 (scan_cat (m := 1) (n := 99) cblock8_7 (scan_cat (m := 1) (n := 98) cblock8_8 (scan_cat (m := 1) (n := 97) cblock8_9 (scan_cat (m := 1) (n := 96) cblock8_10 (scan_cat (m := 1) (n := 95) cblock8_11 (scan_cat (m := 1) (n := 94) cblock8_12 (scan_cat (m := 1) (n := 93) cblock8_13 (scan_cat (m := 1) (n := 92) cblock8_14 (scan_cat (m := 1) (n := 91) cblock8_15 (scan_cat (m := 1) (n := 90) cblock8_16 (scan_cat (m := 1) (n := 89) cblock8_17 (scan_cat (m := 1) (n := 88) cblock8_18 (scan_cat (m := 1) (n := 87) cblock8_19 (scan_cat (m := 1) (n := 86) cblock8_20 (scan_cat (m := 1) (n := 85) cblock8_21 (scan_cat (m := 1) (n := 84) cblock8_22 (scan_cat (m := 1) (n := 83) cblock8_23 (scan_cat (m := 1) (n := 82) cblock8_24 (scan_cat (m := 1) (n := 81) cblock8_25 (scan_cat (m := 1) (n := 80) cblock8_26 (scan_cat (m := 1) (n := 79) cblock8_27 (scan_cat (m := 1) (n := 78) cblock8_28 (scan_cat (m := 1) (n := 77) cblock8_29 (scan_cat (m := 1) (n := 76) cblock8_30 (scan_cat (m := 1) (n := 75) cblock8_31 (scan_cat (m := 1) (n := 74) cblock8_32 (scan_cat (m := 1) (n := 73) cblock8_33 (scan_cat (m := 1) (n := 72) cblock8_34 (scan_cat (m := 1) (n := 71) cblock8_35 (scan_cat (m := 1) (n := 70) cblock8_36 (scan_cat (m := 1) (n := 69) cblock8_37 (scan_cat (m := 1) (n := 68) cblock8_38 (scan_cat (m := 1) (n := 67) cblock8_39 (scan_cat (m := 1) (n := 66) cblock8_40 (scan_cat (m := 1) (n := 65) cblock8_41 (scan_cat (m := 1) (n := 64) cblock8_42 (scan_cat (m := 1) (n := 63) cblock8_43 (scan_cat (m := 1) (n := 62) cblock8_44 (scan_cat (m := 1) (n := 61) cblock8_45 (scan_cat (m := 1) (n := 60) cblock8_46 (scan_cat (m := 1) (n := 59) cblock8_47 (scan_cat (m := 1) (n := 58) cblock8_48 (scan_cat (m := 1) (n := 57) cblock8_49 (scan_cat (m := 1) (n := 56) cblock8_50 (scan_cat (m := 1) (n := 55) cblock8_51 (scan_cat (m := 1) (n := 54) cblock8_52 (scan_cat (m := 1) (n := 53) cblock8_53 (scan_cat (m := 1) (n := 52) cblock8_54 (scan_cat (m := 1) (n := 51) cblock8_55 (scan_cat (m := 1) (n := 50) cblock8_56 (scan_cat (m := 1) (n := 49) cblock8_57 (scan_cat (m := 1) (n := 48) cblock8_58 (scan_cat (m := 1) (n := 47) cblock8_59 (scan_cat (m := 1) (n := 46) cblock8_60 (scan_cat (m := 1) (n := 45) cblock8_61 (scan_cat (m := 1) (n := 44) cblock8_62 (scan_cat (m := 1) (n := 43) cblock8_63 (scan_cat (m := 1) (n := 42) cblock8_64 (scan_cat (m := 1) (n := 41) cblock8_65 (scan_cat (m := 1) (n := 40) cblock8_66 (scan_cat (m := 1) (n := 39) cblock8_67 (scan_cat (m := 1) (n := 38) cblock8_68 (scan_cat (m := 1) (n := 37) cblock8_69 (scan_cat (m := 1) (n := 36) cblock8_70 (scan_cat (m := 1) (n := 35) cblock8_71 (scan_cat (m := 1) (n := 34) cblock8_72 (scan_cat (m := 1) (n := 33) cblock8_73 (scan_cat (m := 1) (n := 32) cblock8_74 (scan_cat (m := 1) (n := 31) cblock8_75 (scan_cat (m := 1) (n := 30) cblock8_76 (scan_cat (m := 1) (n := 29) cblock8_77 (scan_cat (m := 1) (n := 28) cblock8_78 (scan_cat (m := 1) (n := 27) cblock8_79 (scan_cat (m := 1) (n := 26) cblock8_80 (scan_cat (m := 1) (n := 25) cblock8_81 (scan_cat (m := 1) (n := 24) cblock8_82 (scan_cat (m := 1) (n := 23) cblock8_83 (scan_cat (m := 1) (n := 22) cblock8_84 (scan_cat (m := 1) (n := 21) cblock8_85 (scan_cat (m := 1) (n := 20) cblock8_86 (scan_cat (m := 1) (n := 19) cblock8_87 (scan_cat (m := 1) (n := 18) cblock8_88 (scan_cat (m := 1) (n := 17) cblock8_89 (scan_cat (m := 1) (n := 16) cblock8_90 (scan_cat (m := 1) (n := 15) cblock8_91 (scan_cat (m := 1) (n := 14) cblock8_92 (scan_cat (m := 1) (n := 13) cblock8_93 (scan_cat (m := 1) (n := 12) cblock8_94 (scan_cat (m := 1) (n := 11) cblock8_95 (scan_cat (m := 1) (n := 10) cblock8_96 (scan_cat (m := 1) (n := 9) cblock8_97 (scan_cat (m := 1) (n := 8) cblock8_98 (scan_cat (m := 1) (n := 7) cblock8_99 (scan_cat (m := 1) (n := 6) cblock8_100 (scan_cat (m := 1) (n := 5) cblock8_101 (scan_cat (m := 1) (n := 4) cblock8_102 (scan_cat (m := 1) (n := 3) cblock8_103 (scan_cat (m := 1) (n := 2) cblock8_104 (scan_cat (m := 1) (n := 1) cblock8_105 (cblock8_106))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma ccover8 : ∀ A : Mat 8, Good A → ∃ i : Fin cr8.size, Reindex A (colex 8 cr8[i]) := by
  exact oct_cover_step cr7 cr8 cj8 (by decide +kernel) ccover7 cchecked8

end E23Certificate

/- Splitting extensions over admissible masks. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def useMasks (js : Array ℕ) (i : ℕ) : List ℕ :=
  (List.range 64).filter fun a => valid (jumpAt 7 js i a)

def nextMask (j b : ℕ) (e : Bool) : ℕ :=
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  let w (k : ℕ) := v ((j / 2^(4*k)) % 16 % 7)
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5 + 64*w 6

lemma nextMask_eq (j b : ℕ) (e : Bool) :
    nextMask j b e = traceCode (fun u : Fin 7 =>
      Fin.lastCases e (fun i : Fin 6 => fastBit b i) (imageAt (n := 7) j u)) := by
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  have bit (a : ℕ) : (fastBit b a).toNat = b / 2^a % 2 := by
    unfold fastBit
    by_cases h : b / 2^a % 2 = 1 <;> simp [h]
    omega
  have hv (i : Fin 7) :
      (Fin.lastCases (motive := fun _ => Bool) e (fun i : Fin 6 => fastBit b i) i).toNat =
        v i.val := by
    refine Fin.lastCases ?_ (fun u => ?_) i
    · rfl
    · have h : u.val ≠ 6 := by omega
      simp [v,h,bit]
  have code (s : Fin 7 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat + 64*(s 6).toNat := by
    change (((((((0*2 + (if s 6 then 1 else 0))*2 + (if s 5 then 1 else 0))*2 +
      (if s 4 then 1 else 0))*2 + (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  rw [code]
  simp only [hv]
  rfl

def octType (js ks : Array ℕ) (i a b : ℕ) (e : Bool) : ℕ :=
  let j := jumpAt 7 js i a
  targetAt 8 (jumpAt 8 ks (targetAt 7 j) (nextMask j b e))

def options (a b : ℕ) : List Bool :=
  if a &&& b = 0 then [false,true] else [false]

lemma valid_overlap {a b : ℕ} (ha : a < 64) (_hb : b < 64) :
    (a &&& b = 0) ↔ ∀ i : Fin 6, ¬ (fastBit a i = true ∧ fastBit b i = true) := by
  constructor
  · intro h i
    have hh := congrArg (fun x : ℕ => x.testBit i.val) h
    change (a &&& b).testBit i = (0:ℕ).testBit i at hh
    simp [Nat.testBit_and] at hh
    simp [fastBit_eq]
    exact hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 6
    · have ht := h ⟨i,hi⟩
      simp [fastBit_eq] at ht
      simp
      grind
    · have ht : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6 ≤ i))
      simp [Nat.testBit_eq_false_of_lt ht]

end E23Certificate

/- Attach the contribution of each extension to its eight-vertex graph. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def foldPack {α : Type} (f : α → ℤ × ℕ) : List α → ℤ × ℕ
  | [] => (0,0)
  | a :: l => packAdd (f a) (foldPack f l)

lemma pack_flatMap {α : Type} (bits : ℕ) (f : α → List (ℕ × ℤ)) (l : List α) :
    pack bits (l.flatMap f) = foldPack (fun a => pack bits (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,pack_append,ih]; rfl

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(11*a) % 2048 : ℕ) : ℤ) - 1024

end E23Certificate

/- Two consecutive verified extensions identify a labeled pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def Jumps (n : ℕ) (ar arr js : Array ℕ) : Prop :=
  ∀ (i : Fin ar.size) (s : ℕ), s < 2 ^ n →
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧ injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true))

lemma independent_iff {n : ℕ} (R : Mat n) (s : Fin n → Bool) :
    independenceTest R s = true ↔ ∀ i j, s i = true → s j = true → R i j = false := by
  simp only [independenceTest, List.all_eq_true, List.mem_finRange, forall_const]
  grind

lemma pattern_legal (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : Good (pattern R a b e)) :
    independenceTest R (fun i => fastBit a i) = true ∧
    independenceTest R (fun i => fastBit b i) = true ∧ (e = true → a &&& b = 0) := by
  have h₇ := good_on h (Fin.castSucc : Fin 7 → Fin 8)
  have he : on (pattern R a b e) Fin.castSucc = newVertex R (fun i => fastBit a i) := by
    funext i j
    simp [pattern,on]
  rw [he] at h₇
  have ho := (independent_iff _ _).mp (independence_of_good h)
  refine ⟨independence_of_good h₇,(independent_iff _ _).mpr ?_, fun ee => (valid_overlap ha hb).mpr ?_⟩
  · intro i j hi hj
    simpa using ho i.castSucc j.castSucc (by simpa using hi) (by simpa using hj)
  · intro i hi
    have hu := ho i.castSucc (Fin.last 6) (by simpa using hi.2) (by rw [Fin.lastCases_last]; exact ee)
    rw [newVertex_org_last] at hu
    exact Bool.noConfusion (hi.1.symm.trans hu)

lemma next_independent (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : independenceTest R (fun i => fastBit b i) = true)
    (he : e = true → a &&& b = 0) :
    independenceTest (newVertex R (fun i => fastBit a i))
      (Fin.lastCases e (fun i => fastBit b i)) = true := by
  have hv := (independent_iff _ _).mp h
  have hm (i : Fin 6) (u : e = true) (v : fastBit b i = true) : fastBit a i = false := by
    have ht := (valid_overlap ha hb).mp (he u) i
    grind
  apply (independent_iff _ _).mpr
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j
  · simp only [newVertex_last_last, implies_true]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_last_org]
    exact hm _
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_org_last]
    exact fun a b => hm _ b a
  · simp only [Fin.lastCases_castSucc, newVertex_org_org]
    exact hv _ _

lemma on_freezeLast {n : ℕ} (R : Mat n) (s : Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    on (newVertex R s) (freezeLast p) = newVertex (on R p) (s ∘ p) := by
  funext i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j <;>
    simp [on,freezeLast]

lemma jump_apply {n : ℕ} {ar arr js : Array ℕ} (ch : Jumps n ar arr js)
    (i : Fin ar.size) (hr : ar[i] < 2^(tri n)) (s : Fin n → Bool)
    (hi : independenceTest (colex n ar[i]) s = true) :
    let j := jumpAt (n+1) js i.val (traceCode s)
    targetAt (n+1) j < arr.size ∧ Function.Injective (imageAt (n := n+1) j) ∧
      on (newVertex (colex n ar[i]) s) (imageAt j) = colex (n+1) arr[targetAt (n+1) j]! := by
  have h := ch i (traceCode s) (traceCode_lt s)
  have hp : (fun u : Fin n => fastBit (traceCode s) u) = s :=
    funext fun u => (fastBit_eq _ _).trans (traceCode_testBit s u)
  dsimp only at h
  rw [hp] at h
  obtain ⟨ht,hf,he⟩ := h.2 (h.1.mpr hi)
  have he' := checkUpper_sound he
  rw [read_append hr, hp] at he'
  exact ⟨ht, injTest_sound hf, he'⟩
lemma sixBound : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := by decide +kernel

lemma type_sound {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (i : Fin cr6.size) {a b : ℕ} (ha : a < 64) (hb : b < 64) (e : Bool)
    (ia : valid (jumpAt 7 js i a) = true) (ib : valid (jumpAt 7 js i b) = true)
    (he : e = true → a &&& b = 0) :
    let k := octType js ks i a b e
    k < arr.size ∧ Reindex (pattern (colex 6 cr6[i]) a b e) (colex 8 arr[k]!) := by
  let R := colex 6 cr6[i]
  let S := newVertex R (fun u => fastBit a u)
  let t : Fin 7 → Bool := Fin.lastCases e (fun i => fastBit b i)
  let j := jumpAt 7 js i a
  have hr : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := sixBound
  have hd := jump_apply h₇ i (hr i) _ ((h₇ i a ha).1.mp ia)
  dsimp only at hd
  rw [traceCode_fastBit (n := 6) ha] at hd
  let p := Equiv.ofBijective (imageAt (n := 7) j)
    ⟨hd.2.1,Finite.surjective_of_injective hd.2.1⟩
  let k : Fin ar.size := ⟨targetAt 7 j,hd.1⟩
  have hx : on S p = colex 7 ar[k] := hd.2.2.trans
    (congrArg (colex 7) (getElem!_pos ar _ hd.1))
  have hg : independenceTest S t = true := next_independent R ha hb ((h₇ i b hb).1.mp ib) he
  have hw : independenceTest (colex 7 ar[k]) (t ∘ p) = true := by
    rw [← hx,independent_iff]
    exact fun u v => (independent_iff _ _).mp hg (p u) (p v)
  have hd' := jump_apply h₈ k (bound k) (t ∘ p) hw
  have hs : Reindex (pattern R a b e) (newVertex (colex 7 ar[k]) (t ∘ p)) :=
    ⟨freezeLast p, (on_freezeLast S t p).trans (by rw [hx])⟩
  let l := jumpAt 8 ks k.val (traceCode (t ∘ p))
  let q := Equiv.ofBijective (imageAt (n := 8) l)
    ⟨hd'.2.1,Finite.surjective_of_injective hd'.2.1⟩
  have hty : octType js ks i a b e = targetAt 8 l := by
    unfold octType
    dsimp only
    rw [nextMask_eq]
    rfl
  dsimp only
  rw [hty]
  exact ⟨hd'.1,reindex_trans hs ⟨q,hd'.2.2⟩⟩

end E23Certificate

/- The sum of the weights against induced copy counts is nonnegative
under the assumption that all cuts fail. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Bundle (gate : ℤ → Prop) := Fin cr6.size × List (ℕ × Rule gate)

def evalCounts {α : Type} (f : α → ℤ) (L : List α) : ℤ := (L.map f).sum

lemma eval_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) (L : List α) :
    evalCounts f (L.flatMap g) = evalCounts (fun a => evalCounts f (g a)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [evalCounts] at ih ⊢; exact ih

lemma eval_masks (js : Array ℕ) (i : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → f a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, f a := by
  unfold evalCounts useMasks
  rw [← List.sum_toFinset f (List.nodup_range.filter _)]
  apply sum_subset
  · intro a ha
    simpa only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_range] using
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  · intro a ha hm
    exact h a (mem_range.mp ha) fun e =>
      hm (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp ha),e⟩))

lemma eval_masks_eq (js : Array ℕ) (i : ℕ) (f g : ℕ → ℤ)
    (eq : ∀ a, a < 64 → valid (jumpAt 7 js i a) = true → f a = g a)
    (z : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → g a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, g a := by
  rw [← eval_masks js i g z]
  apply congrArg List.sum
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨u,v⟩ := List.mem_filter.mp ha
  exact eq a (List.mem_range.mp u) v

lemma eval_options (a b : ℕ) (f g : Bool → ℤ)
    (eq : ∀ e, (e = true → a &&& b = 0) → f e = g e)
    (z : a &&& b ≠ 0 → g true = 0) :
    evalCounts f (options a b) = ∑ e, g e := by
  have hf := eq false (by simp)
  by_cases hab : a &&& b = 0
  · simp [evalCounts,options,hab,hf,eq true (fun _ => hab),add_comm]
  · simp [evalCounts,options,hab,hf,z hab]

noncomputable def freq (G : SimpleGraph (Fin 25)) (arr : Array ℕ) (k : ℕ) : ℤ :=
  if k < arr.size then copies G (colex 8 arr[k]!) else 0

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (R : Mat 6) (rs : List (ℕ × Rule gate)) :
    0 ≤ ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      tally R a b e rs * copies G (pattern R a b e) := by
  induction rs with
  | nil => simp [tally]
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    have st := mul_nonneg (Int.natCast_nonneg w)
      (sum_extensions G (by simp) high no R r)
    simp only [tally,add_mul,mul_assoc,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at st
    refine le_trans st (le_of_eq ?_)
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e _ => ?_
    rw [quickScore_eq (mem_range.mp ha) (mem_range.mp hb)]

end E23Certificate

/- Expand a square of an ordered pair sum according to how many of the
two indices are repeated in the second pair. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

lemma double_nonneg {V : Type} [DecidableEq V] (S : Finset V) (size : S.card = 21)
    (Z : V → V → ℤ) (sym : ∀ a b, Z a b = Z b a) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ x ∈ (S.erase a).erase b,
      ∑ y ∈ ((S.erase a).erase b).erase x,
        Z a b * (342 * Z x y + 38 * (Z a x + Z b x) + 2 * Z a b) := by
  let F (T : Finset V) := ∑ x ∈ T, ∑ y ∈ T.erase x, Z x y
  have remove (T : Finset V) (a : V) (ha : a ∈ T) :
      F T = F (T.erase a) + 2 * ∑ x ∈ T.erase a, Z a x := by
    have split (x : V) (hx : x ∈ T.erase a) :
        (∑ y ∈ T.erase x, Z x y) = (∑ y ∈ (T.erase a).erase x, Z x y) + Z a x := by
      rw [erase_right_comm, sym a x]
      exact (sum_erase_add _ _ (mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, ha⟩)).symm
    unfold F
    rw [← sum_erase_add T _ ha, sum_congr rfl split, sum_add_distrib]
    ring
  refine le_trans (show 0 ≤ F S * (342 * F S) by
    rw [← mul_assoc, mul_comm (F S) 342, mul_assoc]
    exact mul_nonneg (by decide) (mul_self_nonneg _)) (le_of_eq ?_)
  rw [show F S = ∑ a ∈ S, ∑ b ∈ S.erase a, Z a b from rfl, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  let U := (S.erase a).erase b
  have hu : U.card = 19 := by
    rw [show U = (S.erase a).erase b from rfl, card_erase_of_mem hb, card_erase_of_mem ha, size]
  simp only [← mul_sum]
  apply congrArg (Z a b * ·)
  change 342 * F S = _
  rw [remove S a ha, remove _ b hb, ← sum_erase_add _ (Z a) hb]
  simp only [sum_add_distrib, ← mul_sum]
  rw [outside_const U hu (Z a), outside_const U hu (Z b),
    outside_const U hu (fun _ => Z a b), sum_const, hu, nsmul_eq_mul, Nat.cast_ofNat]
  unfold F
  ring

end E23Certificate

/- A square of a rooted pair sum, including overlapping ordered pairs. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

def pat4 (R : Mat 4) (a b : ℕ) (e : Bool) : Mat 6 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

def doubleScore (Z : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
    Z b (x%16) (fastBit x 5)) + 2 * Z a b e)

lemma fourBits {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ i : Fin 4, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 16 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pat4_injective {R S : Mat 4} {a b c d : ℕ} {e f : Bool}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (h : pat4 R a b e = pat4 S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, fourBits ha hc ?_, fourBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 4).castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 5)
  · simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 4).castSucc (Fin.last 5)

lemma sample_pat4 {V : Type} (G : SimpleGraph V) (p : Fin 4 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pat4 (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pat4
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma pickPattern {m k n : ℕ} (T : Mat k → ℕ → ℕ → Bool → Mat n)
    (inj : ∀ {R S : Mat k} {a b c d : ℕ} {e f : Bool},
      a < m → b < m → c < m → d < m → T R a b e = T S c d f →
      R = S ∧ a = c ∧ b = d ∧ e = f)
    (R S : Mat k) (c d : ℕ) (f : Bool) (hc : c < m) (hd : d < m)
    (z : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ e : Bool,
      if T S c d f = T R a b e then z a b e else 0) =
      if S = R then z c d f else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (inj hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (inj hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (inj hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (inj hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma octOutside (p : Fin 4 → Fin 25) (u v : Fin 25) :
    univ \ univ.image (Fin.append p ![u,v]) = ((univ \ univ.image p).erase u).erase v := by
  ext i
  simp only [mem_sdiff,mem_erase,mem_image,mem_univ,true_and,not_exists]
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  simp only [Fin.forall_fin_two, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← ne_eq, ne_comm]
  tauto

noncomputable def octTrace (G : SimpleGraph (Fin 25)) {k : ℕ} (p : Fin k → Fin 25)
    (u : Fin 25) : ℕ := traceCode (fun i => decide (G.Adj (p i) u))

lemma octTrace_pair (G : SimpleGraph (Fin 25)) (p : Fin 4 → Fin 25) (u v w : Fin 25) :
    octTrace G (Fin.append p ![u,v]) w % 16 = octTrace G p w ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 4 = decide (G.Adj u w) ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 5 = decide (G.Adj v w) := by
  let a := fun i => decide (G.Adj (Fin.append p ![u,v] i) w)
  let b := fun i => decide (G.Adj (p i) w)
  have last (i : Fin 2) : fastBit (traceCode a) (Fin.natAdd 4 i).val =
      decide (G.Adj (![u,v] i) w) := by
    rw [fastBit_eq, traceCode_testBit]
    simp only [a, Fin.append_right]
  refine ⟨?_, last 0, last 1⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change (traceCode a % 2^4).testBit i = (traceCode b).testBit i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have eq := traceCode_testBit a (Fin.castAdd 2 ⟨i,hi⟩)
    simp only [a, Fin.append_left] at eq
    simp only [decide_eq_true hi, Bool.true_and]
    exact eq.trans (traceCode_testBit b ⟨i,hi⟩).symm
  · have small := (traceCode_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ i by omega))
    simp [hi,Nat.testBit_lt_two_pow small]

lemma double_sum (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h) := by
  simp only [sum_copies_mul,
    sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 16) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6), sum_append_distinct (k := 4)]
  refine sum_nonneg fun p hp => ?_
  let g (u v : Fin 25) := Z (octTrace G p u) (octTrace G p v) (decide (G.Adj u v))
  have gs (u v) : g u v = g v u := by
    unfold g
    rw [SimpleGraph.adj_comm, sym]
  have size : (univ \ univ.image p).card = 21 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (mem_filter.mp hp).2,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have cell (u v w z : Fin 25) :
      (∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
        ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
          if sample G (Fin.append (Fin.append p ![u,v]) ![w,z]) = pattern (pat4 R a b e) x y h
          then doubleScore Z a b e x y h else 0) =
      if sample G p = R then
        g u v * (342 * g w z + 38 * (g u w + g v w) + 2 * g u v) else 0 := by
    let q : Fin 6 → Fin 25 := Fin.append p ![u,v]
    rw [sample_pattern]
    have first (a b e) := pickPattern pattern pattern_injective (pat4 R a b e) (sample G q)
      (octTrace G q w) (octTrace G q z) (decide (G.Adj w z))
      (traceCode_lt _) (traceCode_lt _) (doubleScore Z a b e)
    simp only [octTrace, q] at first
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext e
      erw [first a b e]
    rw [sample_pat4]
    have second := pickPattern pat4 pat4_injective R (sample G p) (octTrace G p u)
      (octTrace G p v) (decide (G.Adj u v)) (traceCode_lt _) (traceCode_lt _)
      (fun a b e => doubleScore Z a b e (octTrace G q w) (octTrace G q z) (decide (G.Adj w z)))
    unfold octTrace q at second
    erw [second]
    obtain ⟨hw, hu, hv⟩ := octTrace_pair G p u v w
    have hz := (octTrace_pair G p u v z).1
    unfold octTrace at hw hu hv hz
    simp only [doubleScore, hw, hu, hv, hz, g, octTrace]
  simp_rw [octOutside, cell]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact double_nonneg _ size g gs
  · simp [eq]

end E23Certificate

/- Permute the six labeled roots while keeping both outside vertices fixed. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def reorder (p : Fin 6 → Fin 6) (a : ℕ) := traceCode (fun i => fastBit a (p i))

lemma reorder_bits (p : Fin 6 → Fin 6) (a : ℕ) (i : Fin 6) :
    fastBit (reorder p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma reorder_inv (p : Equiv.Perm (Fin 6)) {a : ℕ} (ha : a < 64) :
    reorder p.symm (reorder p a) = a := by
  rw [reorder]
  simp only [reorder_bits, Equiv.apply_symm_apply]
  exact traceCode_fastBit (n := 6) ha

lemma reorder_sum (p : Equiv.Perm (Fin 6)) (f : ℕ → ℤ) :
    ∑ a ∈ range 64, f a = ∑ a ∈ range 64, f (reorder p a) := by
  symm
  apply sum_bij' (fun a _ => reorder p a) (fun a _ => reorder p.symm a)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ h => reorder_inv p (mem_range.mp h)
  · exact fun _ h => reorder_inv p.symm (mem_range.mp h)
  · exact fun _ _ => rfl

lemma pattern_on (p : Equiv.Perm (Fin 6)) (R : Mat 6) (x y : ℕ) (h : Bool) :
    on (pattern R x y h) (freezeLast (freezeLast p)) =
      pattern (on R p) (reorder p x) (reorder p y) h := by
  unfold pattern
  rw [on_freezeLast, on_freezeLast]
  simp only [reorder_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma change_root (G : SimpleGraph (Fin 25)) (p : Equiv.Perm (Fin 6)) (R : Mat 6)
    (f : ℕ → ℕ → Bool → ℤ) :
    (∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f x y h * copies G (pattern (on R p) x y h)) =
    ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f (reorder p x) (reorder p y) h * copies G (pattern R x y h) := by
  rw [reorder_sum p]
  refine sum_congr rfl fun x _ => ?_
  rw [reorder_sum p]
  refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
  rw [copies_reindex G (show Reindex (pattern R x y h) _ from
    ⟨freezeLast (freezeLast p), pattern_on p R x y h⟩)]

def shuffle (j a : ℕ) : ℕ :=
  let w (k : ℕ) := (a / 2^((j / 2^(4*k)) % 16 % 6)) % 2
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5

lemma reorder_fast (j a : ℕ) : reorder (imageAt (n := 6) j) a = shuffle j a := by
  have bit (b : ℕ) : (fastBit a b).toNat = a / 2^b % 2 := by
    unfold fastBit
    by_cases h : a / 2^b % 2 = 1 <;> simp [h]
    omega
  have code (s : Fin 6 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat := by
    change ((((((0*2 + (if s 5 then 1 else 0))*2 + (if s 4 then 1 else 0))*2 +
      (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  simp only [reorder, code, bit]
  rfl

end E23Certificate

/- Exchange the two vertices added to a four-vertex root. This lets us
evaluate one contribution for each unordered pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def orient (a b : ℕ) : ℤ := if a < b then 2 else if a = b then 1 else 0

lemma orient_sum (S : Finset ℕ) (L : ℕ → ℕ → ℤ) (sym : ∀ a b, L a b = L b a) :
    (∑ a ∈ S, ∑ b ∈ S, orient a b * L a b) = ∑ a ∈ S, ∑ b ∈ S, L a b := by
  have pair (a b : ℕ) :
      orient a b * L a b + orient b a * L b a = 2 * L a b := by
    rw [sym b a, ← add_mul]
    have h : orient a b + orient b a = 2 := by unfold orient; split_ifs <;> omega
    rw [h]
  have h := sum_congr (s₁ := S) rfl (fun a _ => sum_congr (s₁ := S) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_comm (f := fun a b => orient b a * L b a)] at h
  omega

def swap45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5

lemma swap45_pat4 (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) swap45 = pat4 R b a e := by
  have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : swap45 (Fin.last 5) = (Fin.last 4).castSucc := rfl
  have y : swap45 (Fin.last 4).castSucc = Fin.last 5 := rfl
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pat4, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma swap45_low (x : ℕ) : reorder swap45 x % 16 = x % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (reorder swap45 x % 2^4).testBit i = (x % 2^4).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
      fin_cases k <;> rfl
    have eq := reorder_bits swap45 x (⟨i,hi⟩ : Fin 4).castSucc.castSucc
    rw [fix, fastBit_eq, fastBit_eq] at eq
    exact congrArg (fun z => decide (i < 4) && z) eq
  · simp [hi]

lemma double_swap (Z : ℕ → ℕ → Bool → ℤ) (sym : ∀ a b e, Z a b e = Z b a e)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z a b e (reorder swap45 x) (reorder swap45 y) h =
    doubleScore Z b a e x y h := by
  have s4 : fastBit (reorder swap45 x) 4 = fastBit x 5 := reorder_bits swap45 x 4
  have s5 : fastBit (reorder swap45 x) 5 = fastBit x 4 := reorder_bits swap45 x 5
  unfold doubleScore
  rw [swap45_low, swap45_low, s4, s5, sym a b e, add_comm (Z a (x % 16) _)]

lemma double_half (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        (orient a b * doubleScore Z a b e x y h) * copies G (pattern (pat4 R a b e) x y h) := by
  let L (a b : ℕ) := ∑ e : Bool, ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)
  have flip (a b : ℕ) : L a b = L b a := by
    refine sum_congr rfl fun e _ => ?_
    have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
    simp only [swap45_pat4, double_swap Z sym] at eq
    exact eq
  simp only [mul_assoc, ← mul_sum]
  rw [orient_sum (range 16) L flip]
  exact double_sum G R Z sym

end E23Certificate

/- Form the Gram matrix using one signed positional encoding per input vector.
Bounding the total weight ensures that its offset entries never carry. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev ScaleData := List (ℕ × ℕ)

def vecWidth : ℕ := 12
def gramWidth : ℕ := 64
def vecCap : ℕ := 2 ^ (vecWidth-1)
def gramOffset : ℕ := 2 ^ (gramWidth-1)
def gramBase : ℕ := 2 ^ gramWidth

def vecEntry (u i : ℕ) : ℤ :=
  ((u / 2^(vecWidth*i) % (2*vecCap) : ℕ) : ℤ) - vecCap

def index4 (codes a b : ℕ) (e : Bool) : ℕ :=
  if a < 16 ∧ b < 16 then codes / 2^(7*(min a b + 16*max a b + 256*e.toNat)) % 128 else 0

def vector4 (codes u a b : ℕ) (e : Bool) : ℤ :=
  vecEntry u (index4 codes a b e)

lemma vector4_symm (codes u a b : ℕ) (e : Bool) :
    vector4 codes u a b e = vector4 codes u b a e := by
  unfold vector4 index4
  simp only [min_comm, max_comm, and_comm]

def gram (g : Array ℕ) (i j : ℕ) : ℤ :=
  ((g[i]! / 2^(gramWidth*j) % gramBase : ℕ) : ℤ) - gramOffset

def gramDot (i j : ℕ) : ScaleData → ℤ
  | [] => 0
  | (r,u) :: t => (r : ℤ) * (vecEntry u i * vecEntry u j) + gramDot i j t

def gramMass : ScaleData → ℕ
  | [] => 0
  | (r,_) :: t => r + gramMass t

def gramDigits (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, k => f k + (gramBase : ℤ) * gramDigits f n (k+1)

def gramRow (n i : ℕ) : ScaleData → ℤ
  | [] => gramDigits (fun _ => (gramOffset : ℤ)) n 0
  | (r,u) :: t => (r : ℤ) * vecEntry u i * gramDigits (vecEntry u) n 0 + gramRow n i t

def makeGram (n : ℕ) (w : ScaleData) : Array ℕ :=
  Array.ofFn (fun i : Fin n => (gramRow n i.val w).toNat)

def gramOK (g : Array ℕ) (w : ScaleData) : Bool :=
  decide (gramMass w * (vecCap*vecCap) < gramOffset) && (g == makeGram g.size w)

lemma vecEntry_bound (u i : ℕ) : (vecEntry u i).natAbs ≤ vecCap := by
  have h := Nat.mod_lt (u / 2^(vecWidth*i)) (show 0 < 2*vecCap by decide)
  unfold vecEntry
  omega

lemma gramDot_bound (w : ScaleData) (i j : ℕ) :
    (gramDot i j w).natAbs ≤ gramMass w * (vecCap*vecCap) := by
  induction w with
  | nil => simp [gramDot, gramMass]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramDot, gramMass, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (vecEntry_bound u i) (vecEntry_bound u j))

lemma gramDigits_linear (a : ℤ) (f g : ℕ → ℤ) (n k : ℕ) :
    a * gramDigits f n k + gramDigits g n k =
      gramDigits (fun j => a * f j + g j) n k := by
  induction n generalizing k with
  | zero => simp [gramDigits]
  | succ n ih =>
    simp only [gramDigits, ← ih]
    ring

lemma gramRow_eq (n i : ℕ) (w : ScaleData) :
    gramRow n i w = gramDigits (fun j => gramDot i j w + gramOffset) n 0 := by
  induction w with
  | nil => simp [gramRow, gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramRow, ih, gramDigits_linear]
    simp only [gramDot, mul_assoc, add_assoc]

lemma gramDigits_pos (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (n k : ℕ) :
    0 ≤ gramDigits f n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gramDigits]
    exact add_nonneg (hf _) (mul_nonneg (by positivity) (ih _))

lemma gramDigit (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i < (gramBase : ℤ))
    (n k j : ℕ) (hj : j < n) :
    (((gramDigits f n k).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) = f (k+j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    have pos := gramDigits_pos f (fun i => (hf i).1) n (k+1)
    have small : (f k).toNat < gramBase := (Int.toNat_lt (hf k).1).mpr (hf k).2
    rw [gramDigits, Int.toNat_add (hf k).1 (mul_nonneg (by positivity) pos),
      Int.toNat_mul (by positivity) pos, Int.toNat_natCast]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Int.toNat_of_nonneg (hf k).1, Nat.add_zero]
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < gramBase), Nat.div_eq_of_lt small, zero_add,
        ih (k+1) j (by omega), show k+1+j = k+j.succ by omega]

lemma gram_checked {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    {i j : ℕ} (hi : i < g.size) (hj : j < g.size) :
    gram g i j = gramDot i j w := by
  simp only [gramOK, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at ok
  have eq : g[i]! = (makeGram g.size w)[i]! := congrArg (fun z : Array ℕ => z[i]!) ok.2
  have bound (v : ℕ) : 0 ≤ gramDot i v w + (gramOffset : ℤ) ∧
      gramDot i v w + (gramOffset : ℤ) < (gramBase : ℤ) := by
    have h := (gramDot_bound w i v).trans_lt ok.1
    have h' : gramBase = 2 * gramOffset := by decide
    omega
  unfold gram
  rw [eq, getElem!_pos _ _ (by simpa only [makeGram, Array.size_ofFn] using hi)]
  unfold makeGram
  rw [Array.getElem_ofFn, gramRow_eq, Nat.pow_mul]
  change (((gramDigits _ g.size 0).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) - gramOffset = _
  rw [gramDigit _ bound g.size 0 j hj, zero_add, add_sub_cancel_right]
def fastDouble (codes : ℕ) (g : Array ℕ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  let i := index4 codes a b e
  342 * gram g i (index4 codes (x%16) (y%16) h) +
    38 * (gram g i (index4 codes a (x%16) (fastBit x 4)) +
          gram g i (index4 codes b (x%16) (fastBit x 5))) + 2 * gram g i i

lemma fastDouble_eq {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    (codes : ℕ) (hi : ∀ a b e, index4 codes a b e < g.size)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    fastDouble codes g a b e x y h =
      (w.map (fun q => (q.1 : ℤ) * doubleScore (vector4 codes q.2) a b e x y h)).sum := by
  simp only [fastDouble, gram_checked ok (hi _ _ _) (hi _ _ _)]
  clear ok
  induction w with
  | nil => simp [gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [gramDot, doubleScore, vector4]
    ring

end E23Certificate

/- Classify extensions with arbitrary integer weights. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def reroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap fun a => (useMasks js i).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, f a b e)

lemma reroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (reroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [reroute,eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [eval_flatMap]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      rw [evalCounts,List.map_map]
      refine eval_options a b _ _ ?_ ?_
      · intro e he
        have h := type_sound h₇ h₈ bound i ha hb e ia ib he
        simp only [Function.comp_apply,freq,if_pos h.1]
        exact congrArg (fun n => f a b e * n) (copies_reindex G h.2).symm
      · intro h
        rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
    · intro b hb ib
      refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
  · intro a ha ia
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => ?_
    rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
      (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]

end E23Certificate

/- The two outside vertices can be exchanged without changing the number
of labeled copies. Compute the graph type once for each unordered mask pair
and combine the two weights before packing the coefficients. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def symweight (f : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) : ℤ :=
  if a = b then f a b e else f a b e + f b a e

def symrow (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) (a : ℕ) :
    List (ℕ × ℤ) :=
  ((useMasks js i).filter (fun b => decide (a ≤ b))).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, symweight f a b e)

def symroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap (symrow js ks i f)

def sympack (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : ℤ × ℕ :=
  foldPack (fun a => pack bits (symrow js ks i f a)) (useMasks js i)

lemma sympack_eq (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) :
    pack bits (symroute js ks i f) = sympack bits js ks i f :=
  pack_flatMap _ _ _

lemma symcopies (G : SimpleGraph (Fin 25)) (R : Mat 6) (a b : ℕ) (e : Bool) :
    copies G (pattern R a b e) = copies G (pattern R b a e) := by
  let p := Equiv.swap (6 : Fin 8) 7
  have fix (k : Fin 6) : p k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : p (Fin.last 7) = (Fin.last 6).castSucc := rfl
  have y : p (Fin.last 6).castSucc = Fin.last 7 := rfl
  refine copies_reindex G ⟨p, ?_⟩
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pattern, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma symweight_sum (G : SimpleGraph (Fin 25)) (R : Mat 6) (f : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, if a ≤ b then
      ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool, f a b e * copies G (pattern R a b e) := by
  let F (a b : ℕ) := ∑ e : Bool, f a b e * copies G (pattern R a b e)
  let H (a b : ℕ) := if a ≤ b then
    ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0
  have pair (a b : ℕ) : H a b + H b a = F a b + F b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), add_zero, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R b a]
    · subst b
      simp only [H, F, le_refl, if_true, symweight]
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), zero_add, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R a b]
      exact add_comm _ _
  have both := sum_congr (s₁ := range 64) rfl (fun a _ =>
    sum_congr (s₁ := range 64) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun a b => H b a), sum_comm (f := fun a b => F b a)] at both
  change (∑ a ∈ range 64, ∑ b ∈ range 64, H a b) = ∑ a ∈ range 64, ∑ b ∈ range 64, F a b
  omega

lemma symfilter (g : ℕ → ℤ) (a : ℕ) (L : List ℕ) :
    evalCounts g (L.filter (fun b => decide (a ≤ b))) =
      evalCounts (fun b => if a ≤ b then g b else 0) L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold evalCounts at *
    by_cases h : a ≤ b <;> simp [h, ih]

lemma symroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (symroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [← symweight_sum, symroute, eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [symrow, eval_flatMap, symfilter]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      by_cases hle : a ≤ b
      · rw [if_pos hle, if_pos hle, evalCounts, List.map_map]
        refine eval_options a b _ _ ?_ ?_
        · intro e he
          have h := type_sound h₇ h₈ bound i ha hb e ia ib he
          simp only [Function.comp_apply, freq, if_pos h.1]
          exact congrArg (fun n => symweight f a b e * n) (copies_reindex G h.2).symm
        · intro h
          rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
      · simp [hle]
    · intro b hb ib
      split
      · refine sum_eq_zero fun e _ => ?_
        rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
      · rfl
  · intro a ha ia
    refine sum_eq_zero fun b hb => ?_
    split
    · refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
        (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]
    · rfl

end E23Certificate

/- Symmetries of a four-vertex root. The same change of sign occurs in
both factors of the square and thus leaves the contribution unchanged. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

noncomputable def bareBill (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (a b : ℕ) (e : Bool) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)

def roll (p : Fin 4 → Fin 4) (x : ℕ) := traceCode (fun i => fastBit x (p i))

lemma roll_bits (p : Fin 4 → Fin 4) (a : ℕ) (i : Fin 4) :
    fastBit (roll p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma roll_pat4 (p : Equiv.Perm (Fin 4)) (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) (freezeLast (freezeLast p)) =
      pat4 (on R p) (roll p a) (roll p b) e := by
  unfold pat4
  rw [on_freezeLast, on_freezeLast]
  simp only [roll_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma roll_low (p : Equiv.Perm (Fin 4)) (x : ℕ) :
    reorder (freezeLast (freezeLast p)) x % 16 = roll p (x % 16) := by
  have bit (a : ℕ) (i : Fin 4) : fastBit (a % 16) i = fastBit a i := by
    rw [fastBit_eq, fastBit_eq]
    change (a % 2^4).testBit i = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  apply fourBits (Nat.mod_lt _ (by decide)) (traceCode_lt _)
  intro i
  rw [bit, roll_bits, bit]
  have eq := reorder_bits (freezeLast (freezeLast p)) x i.castSucc.castSucc
  simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at eq
  exact eq

lemma double_roll (Z : ℕ → ℕ → Bool → ℤ) (p : Equiv.Perm (Fin 4))
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z (roll p a) (roll p b) e (reorder (freezeLast (freezeLast p)) x)
      (reorder (freezeLast (freezeLast p)) y) h = doubleScore Z a b e x y h := by
  obtain ⟨s, sq, hz⟩ := hs
  have bit (i : Fin 6) (hi : freezeLast (freezeLast p) i = i) :
      fastBit (reorder (freezeLast (freezeLast p)) x) i = fastBit x i := by
    rw [reorder_bits, hi]
  have h4 := bit (Fin.last 4).castSucc (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last])
  have h5 := bit (Fin.last 5) (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last])
  have hx : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hy : y % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold doubleScore
  rw [roll_low, roll_low, show fastBit _ 4 = fastBit x 4 from h4, show fastBit _ 5 = fastBit x 5 from h5,
    hz a ha b hb, hz _ hx _ hy, hz a ha _ hx, hz b hb _ hx]
  calc
    _ = (s*s) * (Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
        Z b (x%16) (fastBit x 5)) + 2 * Z a b e)) := by ring
    _ = _ := by rw [sq, one_mul]

lemma bareBill_roll (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (p : Equiv.Perm (Fin 4)) (hr : on R p = R)
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z (roll p a) (roll p b) e := by
  have eq := change_root G (freezeLast (freezeLast p)) (pat4 R a b e)
    (doubleScore Z (roll p a) (roll p b) e)
  simp only [roll_pat4, hr, double_roll Z p hs ha hb] at eq
  exact eq.symm

lemma bareBill_swap (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) (a b : ℕ) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z b a e := by
  have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
  simp only [swap45_pat4, double_swap Z sym] at eq
  exact eq

end E23Certificate

/- Initial six-vertex labelings for the pair inequalities. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Key := ℕ × ℕ × Bool

def keyList (c : ℕ) : List Key :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b =>
    ([true,false].filter fun e => decide (a ≤ b ∧ index4 c a b e ≠ 0)).map fun e => (a,b,e)

def flagPerm (c : ℕ) (ps : Array ℕ) (k : Key) : ℕ :=
  ps[index4 c k.1 k.2.1 k.2.2]!

def fits (r c : ℕ) (ps : Array ℕ) (k : Key) : Bool :=
  let j := flagPerm c ps k
  let t := targetAt 6 j
  let R := pat4 (colex 4 r) k.1 k.2.1 k.2.2
  let P := on (colex 6 cr6[t]!) (imageAt (n := 6) j)
  (t < cr6.size) && injTest (imageAt (n := 6) j) &&
    (List.finRange 6).all (fun u => (List.finRange 6).all fun v => P u v == R u v)

def pairCost (c : ℕ) (g : Array ℕ) (k : Key) (x y : ℕ) (h : Bool) : ℤ :=
  orient k.1 k.2.1 * fastDouble c g k.1 k.2.1 k.2.2 x y h

end E23Certificate

/- Sum the verified pair terms against the induced graph counts. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def keyOK (c : ℕ) (g : Array ℕ) (w : ScaleData) : Bool :=
  (0 < g.size) && w.all (fun p => vecEntry p.2 0 == 0) &&
  scan (fun a => scan (fun b =>
    (index4 c a b true < g.size) && (index4 c a b false < g.size)) 0 16) 0 16

lemma indexBound {c : ℕ} {g : Array ℕ} {w : ScaleData} (ok : keyOK c g w = true)
    (a b : ℕ) (e : Bool) : index4 c a b e < g.size := by
  simp only [keyOK,Bool.and_eq_true_iff,decide_eq_true_eq,scan,List.all_eq_true,List.mem_range,
    zero_add] at ok
  by_cases h : a < 16 ∧ b < 16
  · cases e
    · exact (ok.2 a h.1 b h.2).2
    · exact (ok.2 a h.1 b h.2).1
  · rw [index4,if_neg h]
    exact ok.1.1

noncomputable def bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (k : Key) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 r) k.1 k.2.1 k.2.2) x y h)

lemma bill_total (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool, bill G r c g (a,b,e) := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hk hg
  induction w with
  | nil => simp
  | cons q w ih =>
    have h := mul_nonneg (Int.natCast_nonneg q.1)
      (double_half G (colex 4 r) (vector4 c q.2) (vector4_symm c q.2))
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    ring

lemma bill_keys (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ evalCounts (bill G r c g) (keyList c) := by
  refine (bill_total G r c g w hk hg).trans (le_of_eq (Eq.symm ?_))
  have hz : ∀ q ∈ w, vecEntry q.2 0 = 0 := by
    simp only [keyOK,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at hk
    exact hk.1.2
  have zero (a b : ℕ) (e : Bool) (bad : ¬ (a ≤ b ∧ index4 c a b e ≠ 0)) :
      bill G r c g (a,b,e) = 0 := by
    unfold bill
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun h _ => ?_
    by_cases hab : a ≤ b
    · have h0 : index4 c a b e = 0 := by grind
      have z (q : ℕ × ℕ) (hq : q ∈ w) :
          (q.1 : ℤ) * doubleScore (vector4 c q.2) a b e x y h = 0 := by
        simp [doubleScore,vector4,h0,hz q hq]
      have em := List.map_congr_left (l := w) z
      simp only [pairCost,fastDouble_eq hg c (indexBound hk),em,List.map_const',
        List.sum_replicate_int,mul_zero,zero_mul]
    · have ha : ¬a < b := fun h => hab h.le
      simp [pairCost,orient,ha,ne_of_gt (lt_of_not_ge hab)]
  have sum16 (f : ℕ → ℤ) : evalCounts f (List.range 16) = ∑ a ∈ range 16, f a := by
    rw [evalCounts,← List.sum_toFinset f List.nodup_range,List.toFinset_range]
  rw [keyList,eval_flatMap,sum16]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_flatMap,sum16]
  refine sum_congr rfl fun b _ => ?_
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  by_cases h : a ≤ b ∧ index4 c a b true ≠ 0 <;>
    by_cases k : a ≤ b ∧ index4 c a b false ≠ 0
  · simp only [if_pos h,if_pos k]; simp [evalCounts]
  · simp only [if_pos h,if_neg k]; simp [evalCounts,zero a b false k]
  · simp only [if_neg h,if_pos k]; simp [evalCounts,zero a b true h]
  · simp only [if_neg h,if_neg k]; simp [evalCounts,zero a b true h,zero a b false k]

end E23Certificate

/- Certify relabelings by checking how they act on the packed vector indices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev RootAct := ℕ × ℕ

def rperm (d : RootAct) := imageAt (n := 4) d.1

def actSlot (d : RootAct) (i : ℕ) := d.2 / 2^(7*i) % 128

def checkAct (r c n : ℕ) (w : ScaleData) (d : RootAct) : Bool :=
  let p := rperm d
  let R := colex 4 r
  let test (x y : ℕ) (e : Bool) :=
    index4 c (roll p x) (roll p y) e == actSlot d (index4 c x y e)
  injTest p &&
    (List.finRange 4).all (fun u => (List.finRange 4).all fun v => R (p u) (p v) == R u v) &&
    scan (fun x => scan (fun y => test x y false && test x y true) 0 16) 0 16 &&
    w.all (fun q => [1,-1].any fun s : ℤ =>
      scan (fun i => vecEntry q.2 (actSlot d i) == s * vecEntry q.2 i) 0 n)

def moveKey (k : Key) (d : RootAct) : Key :=
  let a := roll (rperm d) k.1
  let b := roll (rperm d) k.2.1
  (min a b, max a b, k.2.2)

def orbitKeys (D : List RootAct) (k : Key) : List Key :=
  (k :: D.map (moveKey k)).eraseDups

def orbitOK (D : List RootAct) (k : Key) : Bool :=
  decide (k.1 < 16 ∧ k.2.1 < 16) &&
    (orbitKeys D k).all (fun j => orient j.1 j.2.1 == orient k.1 k.2.1)

lemma act_sound (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (d : RootAct) (hd : checkAct r c g.size w d = true)
    (q : ℕ × ℕ) (hq : q ∈ w) (a b : ℕ) (ha : a < 16) (hb : b < 16) (e : Bool) :
    let k := moveKey (a,b,e) d
    let B := bareBill G (colex 4 r) (vector4 c q.2)
    B a b e = B k.1 k.2.1 k.2.2 := by
  simp only [checkAct,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,scan,List.mem_range,zero_add,List.any_eq_true] at hd
  let p := Equiv.ofBijective (rperm d)
    ⟨injTest_sound hd.1.1.1,Finite.surjective_of_injective (injTest_sound hd.1.1.1)⟩
  have hr : on (colex 4 r) p = colex 4 r := funext fun u => funext (hd.1.1.2 u)
  have he : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h,
      vector4 c q.2 (roll p x) (roll p y) h = s * vector4 c q.2 x y h := by
    obtain ⟨s,hs,eq⟩ := hd.2 q hq
    refine ⟨s, ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> decide
    intro x hx y hy h
    have hh : index4 c (roll p x) (roll p y) h = actSlot d (index4 c x y h) := by
      cases h
      · exact (hd.1.2 x hx y hy).1
      · exact (hd.1.2 x hx y hy).2
    rw [vector4, hh]
    exact eq _ (indexBound hk x y h)
  refine (bareBill_roll G _ _ p hr he ha hb e).trans ?_
  dsimp only [moveKey]
  rcases le_total (roll (rperm d) a) (roll (rperm d) b) with h|h
  · rw [min_eq_left h,max_eq_right h]; rfl
  · rw [min_eq_right h,max_eq_left h]
    exact bareBill_swap G _ _ (vector4_symm _ _) _ _ _

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagRows (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) : List (ℕ × ℤ) :=
  let j := flagPerm c ps k
  symroute js ks (targetAt 6 j) (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)

lemma flag_sum {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (r c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) (ok : fits r c ps k = true) :
    evalCounts (fun p => p.2 * freq G arr p.1) (flagRows js ks c ps g D k) =
    (orbitKeys D k).length * bill G r c g k := by
  simp only [bill,mul_sum,← mul_assoc]
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let j := flagPerm c ps k
  let i : Fin cr6.size := ⟨targetAt 6 j,ok.1.1⟩
  let p := Equiv.ofBijective (imageAt (n := 6) j)
    ⟨injTest_sound ok.1.2,Finite.surjective_of_injective (injTest_sound ok.1.2)⟩
  have he : on (colex 6 cr6[i]) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 := by
    have e : on (colex 6 cr6[targetAt 6 j]!) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 :=
      funext fun u => funext (ok.2 u)
    rw [getElem!_pos cr6 _ ok.1.1] at e
    exact e
  rw [← he,change_root]
  have h := symroute_eq h₇ h₈ bound G tf i (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)
  have hs : reorder p = shuffle j := funext (reorder_fast j)
  simp only [hs]
  exact h

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagPack (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) : ℤ × ℕ :=
  foldPack (fun k =>
    let j := flagPerm c ps k
    sympack bits js ks (targetAt 6 j) (fun x y h =>
      (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)) L

lemma flagPack_eq (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) :
    pack bits (L.flatMap (flagRows js ks c ps g D)) = flagPack bits js ks c ps g D L := by
  rw [pack_flatMap]
  unfold flagPack
  apply congrArg (fun f => foldPack f L)
  funext k
  exact sympack_eq _ _ _ _ _

lemma combine_flags {bits : ℕ} {js ks ps g : Array ℕ} {c : ℕ} {D : List RootAct}
    {a b : List Key} {u v : ℤ × ℕ}
    (hu : flagPack bits js ks c ps g D a = u) (hv : flagPack bits js ks c ps g D b = v) :
    flagPack bits js ks c ps g D (a ++ b) = packAdd u v := by
  rw [← flagPack_eq, ← hu, ← hv, ← flagPack_eq, ← flagPack_eq, List.flatMap_append, pack_append]

end E23Certificate

/- Each representative contributes with multiplicity equal to its orbit size. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

lemma split_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) (k : Key) :
    bill G r c g k = orient k.1 k.2.1 *
      (w.map fun q => (q.1 : ℤ) * bareBill G (colex 4 r) (vector4 c q.2) k.1 k.2.1 k.2.2).sum := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hg hk
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib,ih]
    simp only [bareBill,mul_sum,mul_assoc]

lemma orbit_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (D : List RootAct) (hd : D.all (checkAct r c g.size w) = true)
    (k : Key) (ho : orbitOK D k = true) :
    evalCounts (bill G r c g) (orbitKeys D k) = (orbitKeys D k).length * bill G r c g k := by
  have eq (j : Key) (hj : j ∈ orbitKeys D k) : bill G r c g j = bill G r c g k := by
    simp only [orbitOK,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ho
    rw [split_bill G r c g w hk hg j, split_bill G r c g w hk hg k,ho.2 j hj]
    congr 2
    apply List.map_congr_left
    intro q hq
    simp only [orbitKeys,List.mem_eraseDups,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl|⟨d,hmem,rfl⟩
    · rfl
    · exact congrArg (fun n => (q.1 : ℤ) * n)
        (act_sound G r c g w hk d (List.all_eq_true.mp hd d hmem) q hq
          k.1 k.2.1 ho.1.1 ho.1.2 k.2.2).symm
  rw [evalCounts, List.map_congr_left eq, List.map_const', List.sum_replicate_int]

end E23Certificate

/- Add independent inequalities by concatenating their coefficient lists. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def entries (js ks : Array ℕ) (B : List (Bundle gate)) : List (ℕ × ℤ) :=
  B.flatMap fun p => symroute js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)

def partialPack (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) : ℤ × ℕ :=
  foldPack (fun p => sympack bits js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)) B

lemma pack_entries (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) :
    pack bits (entries js ks B) = partialPack bits js ks B := by
  simp only [entries,partialPack,pack_flatMap,sympack_eq]

def Certified (gate : ℤ → Prop) (bits : ℕ) (arr : Array ℕ) (v : ℤ × ℕ) : Prop :=
  ∃ L, pack bits L = v ∧ ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    gate (edges G) → (∀ c, 52 ≤ loss G c) →
    0 ≤ evalCounts (fun p => p.2 * freq G arr p.1) L

lemma Certified.add {bits : ℕ} {arr : Array ℕ} {v u : ℤ × ℕ}
    (hv : Certified gate bits arr v) (hu : Certified gate bits arr u) :
    Certified gate bits arr (packAdd v u) := by
  obtain ⟨L, rfl, h⟩ := hv
  obtain ⟨K, rfl, j⟩ := hu
  refine ⟨L ++ K,pack_append _ _ _,fun G tf high no => ?_⟩
  rw [evalCounts,List.map_append,List.sum_append]
  exact add_nonneg (h G tf high no) (j G tf high no)

lemma simple_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    {bits : ℕ} {B : List (Bundle gate)} {v : ℤ × ℕ} (h : partialPack bits js ks B = v) :
    Certified gate bits arr v := by
  refine ⟨entries js ks B,(pack_entries _ _ _ _).trans h,fun G tf high no => ?_⟩
  clear h
  rw [entries,eval_flatMap]
  induction B with
  | nil => exact le_rfl
  | cons q qs ih =>
    apply add_nonneg _ ih
    dsimp only
    rw [symroute_eq h₇ h₈ bound G tf q.1]
    exact weighted_nonneg G high no _ _

lemma pair_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (r : ℕ) {c : ℕ} {ps g : Array ℕ} {w : ScaleData} {D : List RootAct} {K : List Key}
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (hd : D.all (checkAct r c g.size w) = true)
    (he : (K.flatMap (orbitKeys D)).Perm (keyList c))
    (ho : K.all (orbitOK D) = true) (hf : K.all (fits r c ps) = true)
    {bits : ℕ} {v : ℤ × ℕ} (h : flagPack bits js ks c ps g D K = v) :
    Certified gate bits arr v := by
  refine ⟨K.flatMap (flagRows js ks c ps g D),(flagPack_eq _ _ _ _ _ _ _ _).trans h,
    fun G tf _ _ => ?_⟩
  have b : 0 ≤ evalCounts (bill G r c g) (K.flatMap (orbitKeys D)) :=
    (bill_keys G r c g w hk hg).trans (le_of_eq (he.map _).sum_eq.symm)
  rw [eval_flatMap] at b ⊢
  apply b.trans
  apply le_of_eq
  apply congrArg List.sum
  refine List.map_congr_left fun k hmem => ?_
  rw [orbit_bill G r c g w hk hg D hd k (List.all_eq_true.mp ho k hmem)]
  exact (flag_sum h₇ h₈ bound G tf r c ps g D k (List.all_eq_true.mp hf k hmem)).symm

lemma conclude {arr : Array ℕ} {bits : ℕ} {v : ℤ × ℕ}
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (cert : Certified gate bits arr v) (ok : packCheck bits arr.size v = true) :
    Solves gate := by
  intro G tf high no
  obtain ⟨L,rfl,good⟩ := cert
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  exact (not_lt_of_ge (good G tf high no) neg)

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}

/-- Concatenating lists of roots adds their signed coefficient vectors. -/
lemma add_verified {bits : ℕ} {a b : List (Bundle gate)} {u v : ℤ × ℕ}
    (hu : partialPack bits cj7 cj8 a = u) (hv : partialPack bits cj7 cj8 b = v) :
    partialPack bits cj7 cj8 (a ++ b) = packAdd u v := by
  rw [← pack_entries, ← hu, ← hv, ← pack_entries, ← pack_entries]
  simp only [entries,List.flatMap_append,pack_append]

/-
The two cut masks encode the colors on the six roots and on the 64
possible neighbor sets, low bit first. For a square, each consecutive
eleven-bit field encodes the value plus 1024. Each list item has a natural
multiplier. The checks are split to bound the space used by the kernel.
-/
/- Exact integer certificate for 0 <= m <= 89 (edges G <= 178), bits = 60 -/
/- Verified across all 410 triangle-free 8-vertex types: max_t cert[t] = -11417477220 < 0, min_t = -77145804302315 -/
/- Active terms: 192 6-root rules across 36 roots + 23 4-root-32 rank-1 factors -/

namespace BelowNinety

def belowNinety (m : ℤ) := m ≤ 178

def group0 : List (Bundle belowNinety) := [
  (⟨0, by decide +kernel⟩, [
  (2915738343,.cut (fun u => fastBit 0 u) (fastBit 0xfffffffefffefee8)),
  (25256,.square (sqDigit 0x54cd5dabc8c6af232465066af2324650691941a834516af2324650691941a8345191941a83451a0d14628b576af2324650691941a8345191941a83451a0d14628b5791941a83451a0d14628b57a0d14628b578a2d5daba70))]),
  (⟨1, by decide +kernel⟩, [
  (18085353458,.cut (fun u => fastBit 0 u) (fastBit 0xfffefffefee8)),
  (7067434066,.cut (fun u => fastBit 17 u) (fastBit 0xfffdd440fdd4)),
  (337904,.square (sqDigit 0x8010020040080100200400801002004008010020040070110a2141388504e09b2288504e09b22826c899134c70110a2141388504e09b2288504e09b22826c899134c59f50ea1c56a8715a2b437a8715a2b4378ad0de1bd90))]),
  (⟨2, by decide +kernel⟩, [
  (10978548672,.cut (fun u => fastBit 8 u) (fastBit 0xfffeff80e8)),
  (11696765263,.cut (fun u => fastBit 24 u) (fastBit 0xff80e8e8fe)),
  (23531279603,.cut (fun u => fastBit 0 u) (fastBit 0xfefffefee8)),
  (3205979,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040084af9df3ba57cee95d2b3a87501e03bf480efd1fa3a99a31a2343e38d0f8df1bc09a31a2343e38d0f8df1bc0b2122a4544091510220458))]),
  (⟨4, by decide +kernel⟩, [
  (2265899848,.upper 178 (fun _ h => h)),
  (5496081127,.cut (fun u => fastBit 30 u) (fastBit 0x3022a2aaa)),
  (2613405366,.cut (fun u => fastBit 30 u) (fastBit 0x3022a2aab)),
  (1366166,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002c84e381d171ed3547b4d51e739e7b4d51e739e79ce79e43d47b4d51e739e79ce79e43d479ce79e43d4790f5230b77)),
  (177442,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010028c48d8010e63fcc18ff3061743e8ff3061743e85d0f9cfb648ff3061743e85d0f9cfb6485d0f9cfb6473ed91382c4))]),
  (⟨5, by decide +kernel⟩, [
  (840130482,.upper 178 (fun _ h => h)),
  (357915336,.cut (fun u => fastBit 29 u) (fastBit 0x1044c4ccc)),
  (1987,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020027099122a454f79153de7bc269153de7bc269ef09a133e49153de7bc269ef09a133e49ef09a133e484cf91f240f)),
  (574,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002003a54e0e49c94377250de1bbdc7250de1bbdc86ef71ee4287250de1bbdc86ef71ee42886ef71ee4287b90a2144c8))]),
  (⟨6, by decide +kernel⟩, [
  (26315764524,.cut (fun u => fastBit 23 u) (fastBit 0x1030300001701)),
  (54145227994,.cut (fun u => fastBit 0 u) (fastBit 0x3030200fefee8)),
  (281271,.square (sqDigit 0x801002004008010020040080100200400801001893c780100200400801001893c780100200400801002c85658010020040080100200400809245d83e0760f8208c9e809245d83e0760f8208c9e5113aa084b08212c18fb52)),
  (1948,.square (sqDigit 0x801002004008010020040080100200400801001c1b1280100200400801001c1b128010020040080100285b458010020040080100200400adf0ea47bce91ef3a7443dadf0ea47bce91ef3a7443da20ecdfd46a7f51aac8323)),
  (20787,.square (sqDigit 0x8010020040080100200400801002004008010026e430801002004008010026e43080100200400801002c84918010020040080100200400744c2a14357850d5e37bd2744c2a14357850d5e37bd25eccfe2339a88ce6a63418))]),
  (⟨7, by decide +kernel⟩, [
  (1235303373,.upper 178 (fun _ h => h)),
  (1105571173,.cut (fun u => fastBit 15 u) (fastBit 0x101007f0000)),
  (447742,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020037a80100200400801002002b28010020040080100200400b2122a4546591519632bdaa4b24648c6392318e31bec9470c21840186100600b46))]),
  (⟨8, by decide +kernel⟩, [
  (2582741856,.upper 178 (fun _ h => h)),
  (38620741198,.cut (fun u => fastBit 23 u) (fastBit 0x1010100007f00)),
  (45111006,.cut (fun u => fastBit 6 u) (fastBit 0x1010100aaaa2a)),
  (1866645,.square (sqDigit 0x80100200400801002004008010020040080100200334801002004008010020033480100200400801002002708010020040080100200400af33aa753ff9d4ffdffbf2af33aa753ff9d4ffdffbf2763502a03f7a80fddfbb60)),
  (1382650,.square (sqDigit 0x801002004008010020040080100200400801002002708010020040080100200590801002004008010020040080100200400801002004008eadf5beb066fac198338271720e41cfa9073ea7d47e8010020040080100200400)),
  (613256,.square (sqDigit 0x801002004008010020040080100200400801002003ea80100200400801002003ea801002004008010020044a80100200400801002004007c701a033b180cec5d8bd67c701a033b180cec5d8bd64e102e05c558171562ac34)),
  (393717,.square (sqDigit 0x801002004008010020040080100200400801002004ce801002004008010020033280100200400801002004008010020040080100200400b211762eb978bae5dcbc354e0e8dd1c697471a634bcb8010020040080100200400)),
  (7770,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080135e5255f50ada19cc0080135e5255f50ada19cc0080138e56d834e0d6192c00))])]
def value0 : ℤ × ℕ := (-0x10f845c05a000020f2ba83fd6fffd5642d2fe8bbfffc802621533abfffffffffffffffffff08e71c73b12ffff3e8f6696d7efffc737609e44fafffe8e1989acdcdfff9e5d83bc0997ffff16c7d2f261c0002512420fbd1a000015170d0906bfff8524797d5c640000cf977a11e5bffff232e50495c5fffffe43b8da717fffe82be2e60bcfffffffffffffffffffd0e9d3432c50000008cce1b0d2e0000522b9f47eff0000178834361770000532988b5a8c00013eb82338ddb00002f00d826443ffffd95fc31f78c0001a0c6e11f558ffffeca1dea285000004763b1e9d91ffffff8206845760000000000000000001b3c546795730001d4f5baf54c9ffffe5927ad727fffffbffa150c38100000d2eb5df351000000000000000000039451caeab20000a2ae4fa2c65fffc06d7e0f9df7ffff10a92317a7afff6b5960cadbebfffb9308d6e0cba00022edbfd4f7a20001900791c3251fffb7c1f0b05523fff7d2027098e4ffffdafb1bb26155ffff0072e936cb5fffcec1cf904d1efffcf28b0e8da75fff4bdba8a7ca4000056114de39237fffd585275af740fffec6960e34ea4fffb44819251fa6000147bc1eed94f00000000000000000031fb8ba4e45300044d525716e64ffff66a9e682d500000bfa25e7cb7200015d5159a1460000166034820b0400000166d115bef00000000000000000008455cab0c07000115a8e663234000194c803499c40000814bcaa4f1f0000f3d1ccaeea10000be0a8a631390000aa7420c77d000015d5159a146000015a2413e549a0000be90e39da8effff9b38ebd6cc000005c8b02cee37ffff5692f451f3a00002af2a9a821f00011bb173714be000025650f4947b00024fac2ae70160000bd3d5e1d66afffb2410162a3d20000499a0aa85b5ffff960ae5e8cd6000144f514898f4000155db7fc83b500034662000da1c000281dc3bb17adffff22356180e6bffffdc401156009ffffa055bd592650000f407f900c2400022ae93063fe000049da0cab48a20007ac5e6bce56c000309836ef0d9100027add4fa924d0001b5c13c01bd2000000a1cb8bd7d000000000000000000073303cdfdcc00014e4fd50a60200020417c1c861800000000000000000018ee9ea1aa7400009960b5ee70c0000f6caa793f3bfffda270efb8ed800048d22326b737ffffca6aad539d7ffffd0bc6ed331c0001d7b9fb0381e000313913b722c80009aa17ac58ce000023df849d4ee000040299b8c5e40000361e824494680001fb004a8d8bc00043a623bc9b57fffb799824677cbfffdc911a69c647ffff7b31057312000024f121e9e1c0000063c05ee945a0001ebc1646a49c000356a3d3332510000a63a3484e0bfffdc5b87f54ea80000a3cc0dcf3480001ad0f7471c980001465fdde5701fffe6e41bc47c96ffffd0e8906c329ffffffffffffffffffffffffffffffffffffffffffffffffb8b114e142a400052e612e3b3bc00008aac6835359ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcd97cfe56058fffbad9224ba61e0001a07111d16660001cba9a6018a5ffff2e1381ee8c1ffffeb7bd7246f000000048ba5e66c00000638fd165a40000022fbb8bf0dfffffc737c98fb600000f35837bd8c00004d18faa4e2ffffff9499483cc9fffff68cf64d7d7ffffdd26c0ce1f800000000000000000001b2be910ff4000080a268d1ea90000601fd90382f00005a79f50e18a0000405c2bb42ba000091384d954fcffff7c38675a4e700007ba724d01ec00001615cae4c7bfffffffffffffffffffebdcbd8b65e000057a351c9df800000000000000000022e2dee307ec00011451213252bfffd3f7dcec5971ffffec192ae29ebfffff4c2a7de007ffffda248733e9bffffd134f20b69bffffe9854fbc00ffffb70e6b74843fffffdb942e76a89ffffefa89aa85a40000b6cab3a93cc00016f776fc6b3400018dc174d03040000c17426252100002ebb7bed0507fffedaa8f8b08a1fffdf899a138e580002196a8a85f240005fbaf8ba0adc00043d3cbf33cfb000181de97b0805ffffd2ddac78a7dffffec786aea081ffffde3700f081000003b785934945ffffd8f0d5d4103ffffe0680da7270000000000000000000179c21d485a60002213009ad3c4000185693bb25f20005e24681bad4600027b1fa4c5910000c6863152983800027ebdec3a4780002e400888db88000375541e8df6effffed884caa45c00007a3714593a0fffffffffffffffffffffffffffffffffffffffffffffffffa05def229ea0000000000000000001d9b81ee3d3c00000333a3277c600000c96adfc67800001f9f45dcef7ffffdd7132ca7b5ffff9fdebd0b4b7ffff9774426a5e7fffffca9976b29fffffdda3966ab6fffffd7b97b16cbbffff9eb2cfc653800008202b79928200005dcb181889e00003dd392680f60000fe788783ca1ffff61ee6a7ebb5ffff12d6eba0b43fffa9ac4376dd10000107447ad8f65ffffbc37da22d2ffffffffffffffffffff768e59aadbffffce58cd0994affffa1fbc9b25ca80001b95fb6ccc200000d734457a41200043441e5211200006a8394d26a8ffff9be840ad533c000081445101bc200034746d00f93e0004951202e8ea000008a289099295ffffdda3966ab700002ed627840033ffffd93826e6c27ffffffffffffffffffffffffffffffffffddfbd01e5240000adaa7b912f1ffff9eb2cfc6537fffd06fa162f715fffffffffffffffffff69bf25de5ebfffda911454eb1bfffeed96100b6900001e9bf2125f3300000b41e4b17c90005c6b1f44b8e4000108e68ff55100000c383abf8f1efffea9fca641bedffffe9604cf851fffffd3bf6b630a60002c45b4c66f6600031fa1cebbf93ffffcdf7fae4f1d0002d39518a6f37fffcabf7bd0f3e800000000000000000020a09209cb8c000369dc5f4348bffff85a21acb43e00029922b90bfa3ffff52a421260dbfffe5df26d3300200013e52710e1e9fffa6b880d879f800004dffaabb38dfffc40496452cb9fffff7b5c08632a00002588b62e3d800005dcb181889e0000c174262520ffffa3aa0e067a67ffffe515d6e261fffff43617db8a0400018dc174d0303fffe14311b7ac540000c174262521000033b6dfe2f3140000c28b7d03ebc0000ef4f9a5316e000277094498b0200018763863ef2800006184a512f7400000000000000000008829023b2a7ffff64aa62b52bc00025bacb6641c0000347c83a746c40001a4abe0d187000027340898119affffbff2950bba1fffff7b15934725ffffffffffffffffffffffffffffffffffef62b268e4c0000118ea4f0447ffffe32ea78ceca0000a2bcc342783ffffec8ed173f34000039ef4dd61170000ba958d5d70500010d8bde62c2600016bc4c6c958a00012fdc3e5d2ad0003819ffb5d278fffe9088dbbba67ffffffffffffffffffffffffffffffffffada8bce0c13fffe37a000444fc0000ba2f4bec8adffffc94f096fdbbfff866758f1b0a8000000000000000000054e56e6cc1e00017640a04d4f800002c0e0247e200000badb2647fb6000016b8c35ec53fffd798377c179ffffd084dae9e3a000029df556bd32ffffe357ce84b1cdfffea0416f4fed10000ef05f4f70fbffffe68910ae0ef0004aef95e71161ffff77ffd1fd9bc0000530b7ca2a6d000062ae603424000007bfaa2ed665fffff6cdeda24a3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeda75a2a8ed5fffc65a64434af600019d9187a7d940000d0ec8e618b60004d0b16174fa800012a794b946280001e1fb302c5200000a4ac68a5d5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe98cfcd35833fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4b1516e1102000000000000000000121897058e1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc6ac49dd500010c730df50d900003f0f609d43000007037ea5961000005a1ebf3d6edfffca40d417b57c0000742e774ec6200000000000000000011593aee478a00000efe4c9d6ac000001281a276a200000116cd21eec,20141612766822206)

def group1 : List (Bundle belowNinety) := [
  (⟨9, by decide +kernel⟩, [
  (6680769043,.cut (fun u => fastBit 12 u) (fastBit 0xe0f00ef088e)),
  (29440094806,.cut (fun u => fastBit 12 u) (fastBit 0xf0f00ff0000)),
  (2472150,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004005ccd89b12e48010020040062ee61cc2708010020040080100200400a3527a4f51c9d31a234590801002004008670560abad79afadf5c5380100200400))]),
  (⟨10, by decide +kernel⟩, [
  (16129455703,.cut (fun u => fastBit 14 u) (fastBit 0x30300bf0002)),
  (7074284527,.cut (fun u => fastBit 18 u) (fastBit 0x30300b0f2f0)),
  (20658899412,.cut (fun u => fastBit 31 u) (fastBit 0x10300000055)),
  (8733,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100227bca8010020040080100228ae880100200400801002004009d36426dca89b72a24bc6b92111e443c0910f01e436c7030a6053b8814ee1a4af5)),
  (3040,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801001f03b080100200400801001d33e080100200400801002004008a71cdec3a17b0e859fb1499d3763bc5a8ef16a053cab2132246c4691b119e1c00))]),
  (⟨11, by decide +kernel⟩, [
  (23958758758,.cut (fun u => fastBit 0 u) (fastBit 0xf0f0e00fefee8)),
  (28249203729,.cut (fun u => fastBit 12 u) (fastBit 0xf0e0f00ef088e)),
  (372983,.square (sqDigit 0x8010020040080100200400801002004008f714e29b04801002004008f714e29b0480100200400b20ee1dc34a80100200400801002004008f714e29b04b20ee1dc34a8f714e29b04b20ee1dc34ab20ee1dc34a9aebe57cd52))]),
  (⟨12, by decide +kernel⟩, [
  (10054502062,.upper 178 (fun _ h => h)),
  (2485233,.square (sqDigit 0x8010020040080100200400801002004004e0cc19841b801002004008010020040080100200400618fbdf7c92801002004008010020040080100200400618fbdf7c924e0cc19841b618fbdf7c92618fbdf7c9272919e33d55)),
  (211314,.square (sqDigit 0x80100200400801002004008010020040053ac3987590801002004008010020040080100200400a0ce05c0ac3801002004008010020040080100200400a0ce05c0ac3ac73ca792705f51fe3fd3d5f51fe3fd3d80100200400)),
  (1058,.square (sqDigit 0x8010020040080100200400801002004004e14428830180100200400801002004008010020040066701602ac280100200400801002004008010020040066701602ac2b20bc1784ff99afedfdd3e99afedfdd3e80100200400)),
  (2617,.square (sqDigit 0x801002004008010020040080100200400800b169dc00801002004008010020040080100200400800d5a55400801002004008010020040080100200400800d5a55400800b169dc00800d5a55400800d5a554008009c2c8400))]),
  (⟨13, by decide +kernel⟩, [
  (21968564560,.upper 178 (fun _ h => h)),
  (7900875182,.cut (fun u => fastBit 8 u) (fastBit 0x30030000ff0f0)),
  (33446308601,.cut (fun u => fastBit 27 u) (fastBit 0x33000000ff)),
  (3440,.square (sqDigit 0x80100200400801002004008010020040080100201308801002004008010020040080100260b988010020433f801002004008010020040080100200400982e620433fb212d688bf8a22fe25eb8da8330a72bae9caeba10363)),
  (6182,.square (sqDigit 0x801002004008010020040080100200400801001382d98010020040080100200400801001a247080100152bc38010020040080100200400801002004006891c152bc38a750dedcf17b73c5c2c898a9375d4cee7533b9b2c3d))]),
  (⟨14, by decide +kernel⟩, [
  (1861545757,.upper 178 (fun _ h => h)),
  (24168248199,.cut (fun u => fastBit 22 u) (fastBit 0x300030000bf02)),
  (112848396,.cut (fun u => fastBit 14 u) (fastBit 0x30003000b022b)),
  (300682,.square (sqDigit 0x801002004008010020040080100200400801001d14a7801002004008010020040080100200400801001aebeb80100200400801002004008010020040085929e1049c61cc05ced0b7691d1ca3e07691d1ca3e0740f4d38461)),
  (18242,.square (sqDigit 0x80100200400801002004008010020040080100167bca801002004008010020040080100200400801001f2c918010020040080100200400801002004005e0ead383b375b60dc43ee73b18de2ca673b18de2ca65f3435cec59)),
  (12733,.square (sqDigit 0x801002004008010020040080100200400801002484a680100200400801002004008010020040080100256c668010020040080100200400801002004006dabce5f52e518f9df6bd0562af658c46562af658c464e0cde55cab)),
  (25913,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400b2135e795274e0ca5872d980100200400))]),
  (⟨15, by decide +kernel⟩, [
  (14959202,.upper 178 (fun _ h => h)),
  (63344371,.cut (fun u => fastBit 15 u) (fastBit 0x1000500030001)),
  (9883538571,.cut (fun u => fastBit 29 u) (fastBit 0x500000ccf)),
  (2629900,.square (sqDigit 0x801002004008010020040080100200400801002004ca801002004008010020040080100200400800fb200503801002004008010020040080100200400801001f650352c9d13a2cc5d8d01a03d35d8d01a03d387735a6b590)),
  (1605386,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400800f560042d80100200400801002004008010020040080100215bd380164138400800cd665c00800cd665c00801081f0400)),
  (28730,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400b2132a655194e0cd99b2e780100200400)),
  (22929,.square (sqDigit 0x801002004008010020040080100200400801002003818010020040080100200400801002004008011e2003f38010020040080100200400801002004008010023c3f34e10760ebb583516e2db8883516e2db88936e95d2bf6))]),
  (⟨16, by decide +kernel⟩, [
  (474424587,.upper 178 (fun _ h => h)),
  (4666632833,.cut (fun u => fastBit 15 u) (fastBit 0x3000300030001)),
  (7601804,.square (sqDigit 0x801002004008010020040080100200400801002463d080100200400801002004008010020040080100215cf080100200400801002004008010020040080100215cf0684e6dee3ab7b8eae1c34c7b8eae1c34c870d32c83c1)),
  (3108855,.square (sqDigit 0x80100200400801002004008010020040080100138440801002004008010020040080100200400801001ae513801002004008010020040080100200400801001ae513574f1dad4056b50159cc296b50159cc296730a5a8503)),
  (840607,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801001382d7801002004008010020040080100200400801002c852980100200400801002004008010020040080100200400)),
  (829529,.square (sqDigit 0x8010020040080100200400801002004008010021e4d8801002004008010020040080100200400801001f3c78801002004008010020040080100200400801001f3c788db641f83c97e0f25f0bc87e0f25f0bc87c2f21c8b58)),
  (586440,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001dc2f58b754e2ac187daee13838ea7716a00400)),
  (36159,.square (sqDigit 0x8010020040080100200400801002004008010023b3e980100200400801002004008010020040080100235430801002004008010020040080100200400801002354305f6e662843f8a10fe1738e8a10fe1738e85ce39383a3))])]
def value1 : ℤ × ℕ := (-0xa9b1d77396bffffa4ffdefc9ceffff37588a9bba3fffeca685d2190e00000000000000000000000000000000005fc78b0a77800013835dda54760003425e1d112f80003be04034e79400000f42713cb4400009a81f9874410000daf9fada5680000b617d1e129c000070c3588647a000089c316b605300014d55806b404000069af00d469e000136b1da90107ffffffffffffffffffffffffffffffffffefd73295f18ffffffffffffffffffffda20096d11ffffb9eb793a528ffffffffffffffffffe7bff67471bbfffed03b15a0a02ffff4b25c34c91bfffffffffffffffffff1007ca0543c000038aadfe4007fffeaf787946bedfffe7db34aa7374ffff9739f4cd9e8ffffffffffffffffffddf410aabce0000037ea1c047a500003992c20ccd0fffde1c5dac0416fffed05d958f185000050ceaba13530000d4e66f6f407ffff7662f29ce34fffeb3fca564af000005c39833a91a0001a193c7d89de0000a14e21beb5cfffed22b5987c05000140c8db825f800006707ccc66550006f4a33127b850001fce5a34a35dfffecc2bb8a670700027b2b71e67990001d21dd59bd8600001fb95f32553fffdeff36fdb479ffff994e1efcf9700007d5b1891ead00001a480901c820001abc909ea77a0001154b8ea621200039a762876593fffffffffffffffffffacf6812ee90000000000000000000060991fd680d000043444499550ffffd0abb01d679ffff70c1690614f00010d1db375731fffd98314af533dfffe806d48a1b69ffffc1f62941964ffffe3b1c807c82ffff7837e57e36bfffe377a626bc22ffffaa7e7a38b7dfffef7c030bf3abffff3bc731760e100000000000000000001e91fd61dea00018d46e07bac90001a077b37964fffffffffffffffffffe862da259e6000015e72e7d3a8200013071454e81bfffe18873b77b780000e3ad141c044000034901203903ffffd0d73303cd90002a3119c8cca4000005ba803d232000021da7965e5bffff0806c1112840001403391f69e9ffffc82f23bddacffffe00bc0c4dfcfffea515ef8214c0000000000000000000053787ec5adffffade670442cdffffffffffffffffffffece50dd0f5ffff2c1c24b10cbffffa7a81ffa3ef0000000000000000000000000000000000c35aa2424340000000000000000000ab92dfc59dfffffb29baa574b000003519b3f3f3bfffe0d31db93175fffaaaa3a282ee9fffa24e66647f85fffeab9f6a7aa2800022d85c396deb00015f2a343f4440000b1823781ebe000663da0c2ec1e0002a514bc84ae8ffffd253e58b5a5ffffb95cf9f6e6bffffd6fbaafd5d0fffeeef8aaac9b3ffffb9112ad732affffea6ac52292300016cd3d04b837fffd858ad675debffff09b72a78068000239d05ab5302000038c53f7721d000203e93165459000007ad05d13320000490231ed687fffd8eb6de21171000325efe5d3c280003f91516e3acffffffffffffffffffffe59331f73a400009f89e8ca17dfffe969162e7a1affffc482f0c96fbffff13336cd2c440000950aa7cbbd0000258677f998f40002ef89689b3cc000055c96fe2cf0000128c671b12f000001a546c721ffffffffffffffffffffff465eb1859cffff99c4b38d137000000000000000000191026f9a98600005c5df6c16060000f5de816811c0001868a25674190000cf7542466b90000729512c08b3ffff4ce7160ee4dfffef45ad86a04efffe50383926476fffd9d4459dbba7000134ebcc26da000002a253a6ebd60001df8bf307e69fffce07ef83062e00017e30c81d842000036272664c0dfffffffffffffffffff6469f3b39f20001457edd27a29fffd7e5b8c676bb000241fa4d7e347ffff6c0198e886affff8111596c3f7fffe19b0913b715fff96f9cc85f3cfffffdf632dcd218fffe7d19b43a4b9fffe5f0e180f0f6fffe418644f5713fffaad58af04bc800000293f63714ffffe89dae44f6ac0002ed7016ec045ffffdd616a55a83fffdfd48da357620002818d70687ccffff97a82ef75e5fffe24ed539eed1fffd21d66b3920cffff0556375f75a00005468954add4fffe63cd632855e00002261ef0bb4f00005b2b3c3c51a0000d4cb6da8cae0000af1e519cfac0000128af43d8fa00014321f3f1595ffffd28219b417300000f437ecc9acfffe415ef686fc7fffc2f756796cd8ffff8702612a075ffffcf2f82c74f7fffe913589b1c03fffe541b318edde00025065c49ecd6fffb76297714a5dffffffffffffffffffff899a3fb2c500000eba83a8085000021bff9e2050000104d0c44d69d00007b9e46827400000f561dd4f4dbffffffffffffffffffffe38c2a78470000396d71410dc0000a196ef492e200044758402dbda000022d38a79f180000ec4d0fec3950003094dfe76ab000000ea470b8b4c0003efb6026621bfffd1e6be5e65aa0001ff947eac39affff752ce93b6f8fffee359722b769ffffaa909482b6a0004bd6383403bb00053456a7fcb45fffe77abe5313a2000137e403840f00000b6ff2289b64000146609e694e9ffff6207acf70b5fffee3d8e87a8e7fffa69be2bb6a89fffe8ae498695bdfffb0ea69c3b149fff6b050bfaff76000100601101f63fffffdb953c8c63fffe3c633d5325afffab92a9478f45ffff09496533361ffff7f221941bfffffd8d0b2bec38bffff84e2f4c82c3fffecc0a351b898fffdf0c097ce478fffdf745fa97086000018bcea71c190001f62914a992dffff7d33ea84ba80001ada70e4ca6bffffcd692b9d037000019c8e72f2f8ffff7fc3b483439ffff53e8ab4aa02ffffaa9a506b303ffff0890660d9abfffd879f988f445000068c5911be2efffc7a1438ed7d9fffefa651f3d9b200000c281c6ab50ffff7e3fe06a928fffff2983a6922affffda64aa09bccfffdbfbaaba33a9ffffe79f0caf9d1fffe85f861b64d4fffcdf48c3a7311ffff58651183c5a00004152846312c00006c9e7121844fffe5b1aa9d4cd3ffffc35fed530bdfffcd87749572b100017d6747220cbffff2723ed38f42ffff50edd4daa6600010334898aed9fff335c6b8e5797fffdddfc5580a6c00007098d073a2200022403213a47e000391ede2b15ce00006a644199793fffeab66c7b0d060000c82668333bc0000029db27ce17fffe9d93ba1b03dffff784e64a9965ffff7ee6e9d22defffe9dc03f06517ffffc8ad40c051600001400ee1477bffffeeef8be89f000009c0a8e0cec5000029da86d51d9fffab3227e98ef600000c269e44f29fffe3dee5fe7911ffffa7fbd12816c000000e7f78aa82fffdc992b61fc7600006b920ac06ec0005cddd553bdea000007a434ce8afffffb43f39088de00000169d8d64150000691d18216b50001b98ffa004bc00005a456544c81ffffa23dab816830000a48738b009afffd851604f5ac90000ddb051928e500001fdaedb1ff4fffde204de60350ffffffffffffffffffffffffffffffffff851fe0efe01fffff6a779d1e48ffff7f0fcfbd95afffe61aad01b0fd0001a980e366835ffffffffffffffffffffe015eea1a500007eced14ef300006592e8e9a409fffff94bf84f94b0000bf02954555f00018f95a6644400001d21101e8e75fffd932cbbb4b4cffff4e91570a1baffffcc1a8b5ee5efff9c920d1ae6a400003d26ed5fe9cffff1f633b776a4000118c169952e4000060e5bb44d5cffffb532e834e5800014a61a6b62ebfffd584d92ca73dffffffffffffffffffff059fc96255ffffa12ebd14f5dfffd00f43a808d5ffff5a634b82d7dffff5b1dbdd39cbfffed7d4d624ab3fffffc8e4294001ffffadf0d8692da00006174c23e6b000009d9c9cdaaf30002a157e8f0d090000bf2dba66e8a00000202977bb91fffd7a5c38b9fd00000902dd5c9d70000277e41c7fedbfffffffffffffffffffffffffffffffffe62d7790c98dfffc8bf36df86d6fffdbe07d2243c9ffffed249223625ffffe69ad7938b400002424beb18a7ffff8b813fa3a27ffffe24fd888f4dffff58cdb90659dffff3699c768183fffc11cee2ca8e3ffffc58b4c261180000566055a22dfffff4666b4f02f700026fd23983146ffff53197ed04f5fffffffffffffffffffe9431736769fffef1e2497262fffffbf425ab85b5ffff2a47fa4d88effffea3b5f9056c0000925623bd3310001655fa0473d000000a6c1c241dfffffca31229347fffffec586996c990002f2d3906b6f600005b1481fa8d2000023758c32256000000000000000000000000000000000000000000000000000000000000,19658042870371471)

def group2 : List (Bundle belowNinety) := [
  (⟨17, by decide +kernel⟩, [
  (5973244549,.upper 178 (fun _ h => h)),
  (37881517674,.cut (fun u => fastBit 16 u) (fastBit 0x11110008eeee)),
  (2721769185,.cut (fun u => fastBit 15 u) (fastBit 0x11100070001)),
  (24243,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200531801002004b7801002004b78010020042480100200400801002004008010020040059ed25a4bdc8012564ad906d7002004916d7002004914e0dbdb7c00))]),
  (⟨18, by decide +kernel⟩, [
  (13737014595,.upper 178 (fun _ h => h)),
  (27714445471,.cut (fun u => fastBit 0 u) (fastBit 0x11110000efee8)),
  (7894823,.square (sqDigit 0x801002004008010020040080100200400801002002708010020043c801002003ee801002003ee80100200390801002004008010020040080100200400878fb9f7390a6f29e53c6494f0560ac6c94f0560ac6c8c91b2363c7)),
  (969228,.square (sqDigit 0x80100200400801002004008010020040080100200529801002003328010020044880100200448801002003f5801002004008010020040080100200400665122243f5b20e29c5493714d61ac4a0714d61ac4a0927282502e7)),
  (412748,.square (sqDigit 0x80100200400801002004008010020040080100200400801002003a1801002003e6801002003e6801002005768010020040080100200400801002004008bf06a0d28a800cd59aa709970020037499700200374b2123246400)),
  (139909,.square (sqDigit 0x8010020040080100200400801002004008010020029f80100200319801002004b3801002004b38010020044d8010020040080100200400801002004006332ce59c4d758f0de1d22786eb1d639a786eb1d639aa44e69cd590)),
  (6618,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200590801002004ec801002004ec801002004d68010020040080100200400801002004004e0c518a32a8010be17c1c7a3002004007a3002004007c900200400)),
  (10490,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200388801002003f8801002003f8801002004f28010020040080100200400801002004008f10220430e800e25c4d908ef002003de8ef002003de4e108a11400)),
  (2348,.square (sqDigit 0x801002004008010020040080100200400801002003338010020038e80100200343801002003438010020047480100200400801002004008010020040071cd0da1c744e0d49a94656a51ea3d5736a51ea3d5738cb5ceb9c7f)),
  (15539,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020035b801002004a580100200400801002004008010020040080100200400800d265bc0080142d7ac009e29c20a48a61efb2c8376801265b3c00))]),
  (⟨19, by decide +kernel⟩, [
  (27300876546,.upper 178 (fun _ h => h)),
  (9054474509,.cut (fun u => fastBit 15 u) (fastBit 0x1001100070001)),
  (185645491,.cut (fun u => fastBit 27 u) (fastBit 0x1001100001071)),
  (109918,.square (sqDigit 0x801002004008010020040080100200400801002004ad801002004008010020040080100200270801002005908010020040080100200400801002004009f4f71ee566706d81b03a668b38670b935f8dcdb9b3f8ab16a2d3eb)),
  (1850,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008015cd46c0080163d38c008015b549c008015ed42c0080164138400))]),
  (⟨20, by decide +kernel⟩, [
  (18922522,.upper 178 (fun _ h => h)),
  (24243530014,.cut (fun u => fastBit 15 u) (fastBit 0x1000100070101)),
  (747297,.square (sqDigit 0x8010020040080100200400801002004008010020053f801002004008010020040080100200400801002005908010020040080100200400801002004007e4f11e23027e2efddfbcc8f4f21e438b8f4f21e438b944dedbdb47))]),
  (⟨21, by decide +kernel⟩, [
  (22269840956,.cut (fun u => fastBit 14 u) (fastBit 0x1000100022aaa)),
  (2388060,.square (sqDigit 0x80100200400801002004008010020040080100200333801002004008010020040080100200400801002004018010020040080100200400801002004008010022e2709a916e763e69d8f9a88bb19d8f9a88bb1a22ec65cb92)),
  (177,.square (sqDigit 0x801002004008010020040080100200400801002005578010020040080100200400801002004008010020059080100200400801002004008010020040080100207b1f614dd9cb32472cc922b3a672cc922b3a68ace9a01ba9))]),
  (⟨22, by decide +kernel⟩, [
  (1220910672,.upper 178 (fun _ h => h)),
  (86092323,.cut (fun u => fastBit 15 u) (fastBit 0x1000100010011)),
  (13437457258,.cut (fun u => fastBit 7 u) (fastBit 0x1000000017f00)),
  (5065584935,.cut (fun u => fastBit 15 u) (fastBit 0x1000100010105)),
  (3623346,.square (sqDigit 0x801002004008010020040080100200400801002003a7801002004008010020040080100200400801002002ff801002004008010020040080100200400801002002ffb2148690c9ea4327a4f41da4327a4f41d93d0760eb20)),
  (1641637,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080124a5fd0d4e0cd5acbc987f29e65d5b5e6d6dc1400)),
  (586317,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002005908010020040080100200400801002004008010020027080100200400801002004008010020040080100200400)),
  (256553,.square (sqDigit 0x80100200400801002004008010020040080100200270801002004008010020040080100200400801002003a3801002004008010020040080100200400801002003a36dcfd9fb41b7ed06e0dc747ed06e0dc748371d23a4e7)),
  (21602,.square (sqDigit 0x80100200400801002004008010020040080100200458801002004008010020040080100200400801002003e4801002004008010020040080100200400801002003e44e119e33c1f8cf07e0fbd78cf07e0fbd783ef5debbd4))]),
  (⟨23, by decide +kernel⟩, [
  (75092366389,.upper 178 (fun _ h => h)),
  (104911623407,.cut (fun u => fastBit 23 u) (fastBit 0x1001100000701)),
  (107306238333,.cut (fun u => fastBit 11 u) (fastBit 0x11001100110070)),
  (48276977791,.cut (fun u => fastBit 7 u) (fastBit 0x11000100010700)),
  (2918763,.square (sqDigit 0x801002004008010020040080100200270801002003bc80100200400801002004008010020045e8010020033180100200400801002004008010020045e80100200331801002004007d51662cbd0a0d16a2d4198af19a3346d)),
  (48438,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002005908010020057a8010020040080100200400801002002708010020028680100200400801002004008010020040080100200400)),
  (17559,.square (sqDigit 0x801002004008010020040080100200351801002003308010020040080100200400801002002708010020043a8010020040080100200400801002002708010020043a801002004009af28e51c6a670db9b7365a112d25a4a8)),
  (16986,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080156154400801641384008015e144400))]),
  (⟨24, by decide +kernel⟩, [
  (7035591500,.upper 178 (fun _ h => h)),
  (45217278058,.cut (fun u => fastBit 21 u) (fastBit 0x50500000d4c)),
  (59135376222,.cut (fun u => fastBit 15 u) (fastBit 0x10500130001)),
  (8282159,.cut (fun u => fastBit 25 u) (fastBit 0x5000000ff)),
  (20358,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080121e003808010020040080128600395801002004008010020040080100243b8080100250b9580100200400a550da15b11a550ae1b311b2115a2b344)),
  (3552,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008009c20031580100200400800b5e003ad8010020040080100200400801002c84eb80100294c53801002004007309fe30b748d0e7ec0c8c800c3e78c00))])]
def value2 : ℤ × ℕ := (0x9928c1d47c8fffc7ca1f2422acfffec85967f0fd1ffff83c380b5673ffffddbc8fb9a8fffffddb4225bd0fffffc20b9e6e2bbfffff229a2b1b75ffffe24376bd9ce00039e7d8a0ff0b0001aa080840ae2000250c48978f120000c7ee5f8760bfffc879c2db1e57ffffe2b0a821845fffff7a8ba8456000009e82041cffa0003c2ea01c9e74000000000000000000007931915f4e000051e0aa5e3a5000007146e0d93b00008e3b539e2560000be63aa5dc3600002ba83efdef2fffffff99d80170ffffa5a0fc15d82fffff7c94101c6b00000000000000000000ebfbc675e80000be3453fb7a1ffffc088726273cfffff4c5a9d2446fffffffffffffffffffffffffffffffffffffffffffffffff92e1507604dffff9932b7491cfffff6cc3200b6b9fffe5ed39a57e1f000003c9a6c8fe6fffe8b90a4db93fffffc5aabf1366ffffe585ec561b14ffff6f445dcbae4fffe1b9d6708681ffff0f1b3b1cabbfffff826fd329e5ffff08e536de0f0000004fb0af3cbdfffec08ff23da3e00001694cf9b1cfffffffffffffffffffc7da7bd03067ffff6fc80830cf000010ccab76c68dffffffffffffffffffeddf9018fd13fffffffffffffffffffffffffffffffffffffffffffffffff72385735777fffe340ada3781dffffc623b99183400000000000000000030239f41563e00012d0f2de6389000108f1271deaf00006106c2d901e00016d84eb8f643000128882e30237fffe058d07e24680000436fd5c8360000237422228f44000028cb72a1d2c0000a1eed2d4cc8000032bfb6417a3000028ef8757596000004a93cc7afc0000481f460312300000000000000000003185b87c16a000068306f8fc8e00003bc5155d1600000000000000000000394e4777ab7ffffd3a5af1c9cdffffdb161ccf42a00000000000000000005f111b8f92fffffffffffffffffffffffffffffffffffc146fb86fa900000a8c9bd2a75ffff5985f3bedfa00005ed3db4846000026b6fbdffea60000bcc0c7564740000cd79169504a00019c9f0a00b92000046874b0147600000000000000000025f9b6f5c1f80001c3f22de141100025c3280859120000b8b523e94f2000141592dc310000007b1612c66de000087ab752ea9a00004a380bce099ffff060414782b80000952684d0a68000032b07ba7067000304f75bbca9c00014781320e1ca0000df2bb5770760000b29fd2200efffffffffffffffffffff6e743d190bffffb8b9631966000014fad05a9fe1fffe78ffe914cbbffff76e07475dbffffd83e582eb1000000b9fbe00eeaffffdc5a7b8ef921ffff59019beacb1ffffd520d4bf4d20000429fc48077efffffffffffffffffffe2962781969fffffffffffffffffffaa8d1fe5b540000694a89bed300003bbdc38a721a00008de04cbdb13fffe16cac1fed77fffe30c032d8529fff8e32aa85bdc800010ef334e75a40002222dae327e400000000000000000009d98640ac7dffff5c73d35dfcfffffd62db6881d20000eaa89333f34000182b2c2b91b5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafe004cd421fffde1c8805e930ffff4cebc0d8f50ffff7f55f46fc90fffa9b1cd912e24fffdd74c1b6c55effff4435f5722fdffffb60686d78e7ffff9d4085135dcffffffffffffffffffef4e6397abc4fffd906295cb657fffabe0a40fc2b8fffeacb9781f854fffe00a8fa5a930fffd9b15e49042effff6dfa6792e7dffffb9c0c810609fffdab6eb950f18ffffb0fef185347fffff6d57c1f335000039d71a96998ffff907949c1e25ffff3eb9a8beff7ffffffffffffffffffbae68c67bf69fffcf821f953bdc00038b06583b303ffff9e002546aa4000217f2e1b33e4000769c06437cf40003d86783eb147ffff4b3879b5d8e0000174f41e46400006c329931a9e7fff663bdd3db2ea0000fdb054a212c0003fa5b9acd5a200007252d77cdbc000281315822bf00000cc5e38953c1ffffc7be95dd181ffffcb2cfcd9c940000000000000000000000000000000000cba4c0fd8880003f07164549120000ac53c8e27f5fffd3816f3e57e60007082669ac1980006593f5c3e1e3fffffffffffffffffffb904f24bb0200009cae058037800006992d894dea00000000000000000006bc0bb2bc4e0000d0a69b991ac00013b58fc5ac5effff7a0d443e4e40002c7e79ac98bc00021cb36601f57ffffffffffffffffff6a0b0ac13f97ffff57a3884c4bc000523dd07c9d80000666d826e6dd7ffff2f6d08055ec000910ba96db71dfffee73777be2f2ffff6016736df2cfffe0a0c3d2951fffff85575408922fffd6feb23f59aaffff8e4eb223ce6fffec1d0229128efffe8c892294b2afffe025acc963e9fffe5e86830f18afffeb6cdfa223b2ffffb0d6237e561fffffffffffffffffffa362ae7a7d0fffdc39f7fe3367fffe87312ce701bffff9b455a949c7ffffffffffffffffffd0685ee63a2affffffffffffffffffd6c75a1147a3fffb1c60bc142ddfff9eba2ec00dedfffec67aefe4857ffff0474e4f8949ffff790e2774df7ffffc00c3f998fdfffd98d5af8b629fffebbf228e8ce7ffffe7e7cc1c95a0000b3422100d87ffffffffffffffffffd6e69d956f83fffe2a36804e4cffffbcc1af8d54c7ffffe1af98cada6fffc9906f2a9bd60000a196e770b9d0002914333ae99afff8c193e923b7affff0f53dd0af02ffff743a89a5665fffec2398509719000019942e78de2fffea227f8349b5fffbaa201d30f42ffff5caf685873b0000348788c584800004abfb654447ffffa14aa8b7a09fffc4d03288f827ffff744e0325235fffe8b01b030133fffc67795ccb1020002cee63850d37ffffe35abb59f96000252a472d8f280000909d8d6dce7fff99abab61b1ebfffd33e2dbeb473fffd1edc7164fd40002fad60097253fffc301130f8223fffc3c58bd15524fffc03dd15b7ab30007c04796ceecf000ac5d7903856bfff6414e2295941ffff8e0d6a93b4dffffad90bb3f2f400039c378a1c029ffffd82e1a959a1fffe5fb576f79bdfffe71397a841bbfffffffffffffffffff8c1a985d0e7ffff5ddedf36a55ffff9b6b6205325ffffa8a3150d5a7ffff12bb2a9a973fffffffffffffffffff43dbaff772400009b6d3e9d3ebfffc20053721a40000202001ada549fffdf7aec2d9e5c0005bb05aa420b20000a4d37da3e3200007b3d66397ec000019d6eefe38a0000e1fad71b00bffffffffffffffffff9f08c34fce6400028bd97319535ffff306804c008fffff382b2a2b00400023fe5ad7f968000227d908147080000c17809956920001bf343070baa0001591ae9743f000008218381c48affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb03947f5f117ffffad62e08dcfc000107521b73223ffff4418048bd5bfffdc77b364c7c90001069247066ba0005699e59f03910000bcd5b2e93f9ffffa69740dfb6c00007189a15c794fffff2cd08f01a3ffff423d6bcccdc000036bf34078a80001f306a730888ffffd8434fa87c200009adc32bef5c0000669e20fa092fffffffffffffffffffe1e2ca1f53400000000000000000000000000000000006d5501d479f000078406b35d4effffffffffffffffffffffffffffffffffa7510c8850a00000000000000000009d149fe75e0000380d8255afce000461e628040f60005a25f61eab38000022125ab384c000008e2115dd4c00010f33ff86917ffff7638d9337bbfffd425d05cee99fffe6c6eb43c2b7fffe7997d99cb67000464a1fb1bf78fffef820cd8285e00011fb4a71018e0004a2b63af24600001b63d2c6c18c000059aa5eb4f240000000000000000003a3c366f7082000054628836dac000221371bde66e0002705e63ab2cc000288836c587f6000366ca39a5dec000415632b5a84a00000000000000000003c6898be8e000053ec41fb2e2f0002207bf3c6e4afffa8d07707e8ae0002b4d44e5901f0002d200c1dd5160006de7b55483680000a30ac1b93430003319ee359539ffff1ba7bd0140a000181dd6d421500001c11b0ddaa200000262eeb49bac0000277db12897600001e575bafe34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,19380744744682284)

def group3 : List (Bundle belowNinety) := [
  (⟨25, by decide +kernel⟩, [
  (23593831760,.cut (fun u => fastBit 22 u) (fastBit 0x100033300000b23)),
  (24547234332,.cut (fun u => fastBit 2 u) (fastBit 0x111033201100bb2)),
  (619851,.square (sqDigit 0x8010020040080100200472801002004728010020051180100200400801002494e6801002494e6801001b12c780100200400801002004698010020046980100200270801002004008e51a6733728e51a673372a229c163bb1)),
  (270645,.square (sqDigit 0x801002004008010020038280100200382801002003c8801002004008010020038180100200381801002002708010020040080100200460801002004608010020035c801002004008fce823fc008fce823fc00871292c8400)),
  (3089,.square (sqDigit 0x80100200400801002003a38010020045d801002004008010020040080100200270801002005908010020040080100200400801002002ac8010020055480100200400801002004008bb552c8400746ab13840080100200400)),
  (4544,.square (sqDigit 0x80100200400801002005828010020027e80100200400801002004008010029158e8010016f272801002004008010020040080100200590801002002708010020040080100200400b05642c74974fc9c13936980100200400)),
  (6102,.square (sqDigit 0x8010020040080100200412801002004128010020051580100200400801002003cb801002003cb8010020038c80100200400801002004878010020048780100200590801002004007dcde61ac007dcde61ac005d69c23a400))]),
  (⟨26, by decide +kernel⟩, [
  (54197174643,.upper 178 (fun _ h => h)),
  (12870562350,.cut (fun u => fastBit 24 u) (fastBit 0x100033000008fe)),
  (12620279606,.cut (fun u => fastBit 24 u) (fastBit 0x10003300000cfc)),
  (10113,.square (sqDigit 0x80100200400801002004008010020027f80100200544801002004008010020040080100240c708010024b4ba801002004008010020040080100200270801002003c880100200400b02af2c84386fedaa00388720d1a3c400)),
  (2629,.square (sqDigit 0x801002004008010020040080100200483801002003ba801002004008010020040080100240270801002be43e80100200400801002004008010020040380100200436801002004006fb119febca700a12002cbb20f0a9ac00)),
  (4578,.square (sqDigit 0x8010020040080100200400801002003da801002003e78010020040080100200400801001cfb8e801001d841a80100200400801002002ea80100200509801002003fa801002004007b4f9e84bfa73eec178d9071d06ac8434))]),
  (⟨27, by decide +kernel⟩, [
  (30426138396,.upper 178 (fun _ h => h)),
  (88057331666,.cut (fun u => fastBit 23 u) (fastBit 0x10100000711))]),
  (⟨28, by decide +kernel⟩, [
  (5546469075,.upper 178 (fun _ h => h)),
  (23596912429,.cut (fun u => fastBit 23 u) (fastBit 0x51100000313)),
  (13822777414,.cut (fun u => fastBit 23 u) (fastBit 0x11100000333))]),
  (⟨29, by decide +kernel⟩, [
  (12220162571,.cut (fun u => fastBit 7 u) (fastBit 0x111010001110f00)),
  (1554089,.square (sqDigit 0x801002004008010020046b801002003958010020040080100200400801002004c58010020033b8010020040080100200400801002004c58010020033b80100200400801002004008d731662d9072aced9da7080100200400)),
  (811754,.square (sqDigit 0x80100200400801002005388010020053880100200415801002004008010020041680100200416801002003a8801002004008010020041680100200416801002003a880100200400a7105a0b270a7105a0b27082aea1d42aa)),
  (623270,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020033e801002004c28010020040080100200400801002004c28010020033e8010020040080100200400801641384008009c2c840080100200400)),
  (13214,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020043a8010020043a8010020046d80100200400801002003c6801002003c68010020039380100200400800ca66bc00800ca66bc008009c2c8400)),
  (76197,.square (sqDigit 0x8010020040080100200461801002004618010020059080100200400801002004318010020043180100200454801002004008010020043180100200431801002004548010020040073ef3de7c0073ef3de7c004e0eb1d6400)),
  (14032,.square (sqDigit 0x801002004008010020040a8010020040a80100200590801002004008010020042180100200421801002003b3801002004008010020042180100200421801002003b38010020040081508610c7581508610c75b20ecdd9ba3))]),
  (⟨30, by decide +kernel⟩, [
  (49446186447,.upper 178 (fun _ h => h)),
  (16792262573,.cut (fun u => fastBit 11 u) (fastBit 0x11001100110071)),
  (46878903148,.cut (fun u => fastBit 24 u) (fastBit 0x100011000008fe)),
  (106572217837,.cut (fun u => fastBit 7 u) (fastBit 0x11001101000f00)),
  (17136497839,.cut (fun u => fastBit 24 u) (fastBit 0x110011000008ee)),
  (5040412,.square (sqDigit 0x80100200400801002004008010020049480100200590801002004008010020040080100200461801002004a1801002004008010020034d8010020043b801002004b68010020040077ccdd9bb2c6acf6dedb1a8a114a2942b)),
  (3792287,.square (sqDigit 0x801002004008010020040080100200270801002004098010020040080100200400801002002d38010020045280100200400801002003bf8010020037f8010020045b80100200400a9308a1151255cea9d531e75321a4353e)),
  (10335,.square (sqDigit 0x80100200400801002004008010020044c801002004578010020040080100200400801002005118010020041680100200400801002003728010020036d8010020027080100200400af52825046183b18630a81a96fadf5b27)),
  (4187,.square (sqDigit 0x8010020040080100200400801002004238010020039980100200400801002004008010020044c8010020041d801002004008010020027080100200480801002003ad8010020040098ed95b2c4487b34668cd16cf08610c83)),
  (3506,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008016113e40080162d3ac0080164138400))]),
  (⟨31, by decide +kernel⟩, [
  (51978935166,.upper 178 (fun _ h => h)),
  (4280432707,.cut (fun u => fastBit 6 u) (fastBit 0x1010100220aaa)),
  (49173272527,.cut (fun u => fastBit 15 u) (fastBit 0x100010003000f)),
  (39840,.square (sqDigit 0x80100200400801002004008010020040080100200334801002004008010020033480100200400801002003338010020040080100200400801002b33c48010025832880100200400accf1258328b21222b23caac8f2a4cb1e))]),
  (⟨33, by decide +kernel⟩, [
  (32533796707,.upper 178 (fun _ h => h)),
  (23584272939,.cut (fun u => fastBit 7 u) (fastBit 0x101010101010101)),
  (33731952213,.cut (fun u => fastBit 21 u) (fastBit 0x10001010000014d)),
  (861164,.square (sqDigit 0x8010020040080100200590801002004008010020045f801002004008010020045f8010020040080100200354801002004008010020045f801002004008010020035480100200400801002003544e0e85d0cac7432b256400)),
  (1169,.square (sqDigit 0x80100200400801002004008010020040080100200562801002004008010020030a8010020040080100200469801002004008010020039480100200400801002004ef80100200400801002002a8800ab6c843c7869f2a4c00))])]
def value3 : ℤ × ℕ := (0x41943028bc3300000000000000000011bc85c7b0e000000000000000000000000000000000000000000000000000000000000000034ffca82bc540002362aa271d2000019813eb74b0dfffd5dba11ccaafffffbd1081a0ac00001d2a196128bbffffa15fde1c92f0000858f469bee7fffffbb498e5dc7fffaf322c5661f5ffffbfb580f876f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efdcff86f35fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec32f673f5dffffb6ee2db841bffffde8840d055fffffde8840d055ffffffffffffffffffffde8840d055ffffffffffffffffffffc332d589163fffff2554a5c601ffffffffffffffffffffffffffffffffffdb7716dc20e000000000000000000033bf8add2ac0000000000000000000000000000000000000000000000003799ace112f6fff98d635083cce00047f46abc9eb7ffffffffffffffffffb7dbad958489ffffda1e7f9cfd8000064f3be6a2c6ffffa495c36e439fffeea87a2e4d8c00001e31b4578a60000d7673a56cd400057d13541d8adfffba64ea38fa500005946baccef6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2612ff36c00002540f9089fc00011031e243fb200000b1ae609690000091dd40268d80000575b1256435fffffffffffffffffffe91ef8e21a000006285e7ebc9300007f94ad86afe0000fb404cac23200027cc004177300001d080ca57cb80000c04f3cfd96a0000a7f102d6a8400003a835b69be1ffffffffffffffffffd04878f08811ffffffffffffffffffffffffffffffffffffffffffffffffe58ede6b3b8c000097c4e4f729c00000000000000000000000000000000035dc58c885dcffffffffffffffffffffffffffffffffff99d0765455a0000bc4a5365cb50000a7fb92e292400018bdc5efac54000071f4126c950000229f1d68e1bb0000c2c402de47500010bb893708d20002519ee4e7792000123e6170910e000153e442701400000fa658e47e85fffea0192a509ba00004443b7c5803ffffc257d4726c7ffffb73eafdda42ffffef4420682afffff7e83768c75dffffdec1bb884110000eb66d370c67000067b88ef5846ffff3d725fc355a00004ceba0c3197ffffa9f1c7e5ce9fffd57fbb1a65cc00013ab282c955bfffd1419850ad4c0005eae80c8fa6fffffffffffffffffffc2e278fe3f2dfffee5690ce5181fffe523a0f86614fffce6fa1817af7fffd0dd231f40870000a2fc5aab9840001521c493a7b90001ecc35e4316600000000000000000000000000000000000000000000000004e2a2b0a21fffffc7d5e96f2f700004e97723df3000005999e6905a60001228a0153f460001271136f59920000984b1b090ed000135a463ce38c000149f169cbbc70000244ded2b687ffffffffffffffffffffffffffffffffffffffffffffffffff1aab2b30dffffffffffffffffffffe977b94e863ffffffffffffffffffff7cd069b78400000daf625b288fffff4bbdca7432000116de8a28498ffffad489b5bac100002225ea6113fffffac54a208d6fffffe1996ac48b1fffea6a810c24e600013dbb8db1f1f0000d83b5e18ac50000000000000000002bcc2c59c86affff9e1fcfc7fa5fffd0ecf1bf952afffffffffffffffffffa44223b0649fffe8176715e6f7000890091e0b60a000617c9db7bf61fffbba7944ca23e000248f0a95645c0007f70fc0912e9fffab5f84f7d3a40000121cc273450ffffd0bf402c1cb00005d3df176d69ffffe1996ac48b1fffea21a6af1703fffb8e47e0f8491fffa8c1cbbd4a900000258d351d85bfff23fb4d190a93fffa60cb2ede9300000dd4ad3217cffffdfdc9b4891ef00014669ca9d88900010f5163978830001c3ecda9eb4fffff949246f724400009143667db540001776255f07b60000690aa7d9df7ffff5968a7b9d40000044755600277ffffffffffffffffff873030b64173fffeeacfc0d10f9fffc5bc65b019dafffb43bdd19fb860000ff19784ded5fff968f9ad4d45c0000c60c67b86c20000b2c3d4d643000014093c75c3030000c316fa5a9d70001728d2f8c6aa0000000000000000000000000000000000f2e01d57c9effffe921cc7fc0c00009d191744fcc0000000000000000000fc34695b0140000000000000000000855a15063a800018fd6ca8eeb50001ea31cbd681400014fcd97a51ea00000000000000000009e0b06fea3b00000000000000000015e03e06e2a1ffff870f922d611ffffc4ea7b9eda9ffffdb7716dc20dffffd865ece7ebbfffef2e0af088fbffff6e3d796478ffffeeb3089633d600003e26efd851500011b36d88612000015a0e38b8cae00000000000000000009e4b91b6b7800018e267c567270002edd77230e84fffff82a25d7e7bfff9ae36cde4654fffe03b5dc31334fffb3fd7b54517d0000b519704766affff11729323212fffed86ff25748ffffe2866bf1f4c1fffea2918047ded0000a59a61d1daf000205f479f3257ffff3d3074f4d6a000009bcef5fac7ffffc4ebb1745bc0000beee850b967fffee3242405c14ffffc00483e61c7ffffa27a2de47ecffff63a91633da6ffff2bca114936000005cfd8d0749fffffa67dfb259040000856c1b661c20000e17df2d13e40001c111c22d359ffff4cee11240e1ffff492b4d3b88c0003173a054017a00030a0dfc62e330001fb220c80884fffccb2e22e9931fffae8c40349c3c00056ce93de0e9b0000b45e29d03a90000471cb619375ffff09cf6a58b65ffff0c673a4cbe40001a975f3a8a21fffb7021eaf8aa0000135278c963300003c6bf0e26b30000644f96c29ce400013292c923209ffff9777b67019dffffb87ba9a6dee0000a7ee9f55f1e0001ae58573040600054cc16d27fbfffff9b39dd22bd1ffff8623006458ffffa5c1f60e721c0001bf060ea9fda00089d929ab35620003cd65a9a205400066fb4cfb97f80002e25325ee1e80004acf1a7e4bde00021fd7a7b3ca5fffe6549c91d0eafffe0bbb2301f9600005e959b9eeb4000640cd54170e1fffcd5be7fe2c2bfffb84fb88483fbffff462da80de960001723ce27d309fffff5afe1dab63ffffd78ddfded53ffff8817b1b173600001109afc766c0000045aeb22447ffff9c15945ac9e0000bc006a06c3fffff916bd59aad60000c1505e4c85600019f680d535f0fffd316a256071d00008541de6c9b4fff7ce7fc47b3d0fffb3f528e77f05fffdcd6461c5e8a0006b361e61fcf700064c4cd3823e3fffefdc385152dc000215f6e1ddeb50001917507d3cbe00033b6610dd52d00024fcb21ad22fffffbcbe023e2f3ffff6757021e065fffffe3011c8a8fffff9786284811bfffffffffffffffffff578eb81cd97fffffffffffffffffffffffffffffffffffffffffffffffff67314c2ce10ffff88ecb86924dfffe79f9b2ac59c0000c3143440475fffa9fa7ac8d041fffcf1627651b76000040fa6230cd2000419318fa2b52000000000000000000115a60892a3c000318571d8d507ffffd554c2f3b6a0003e45f01e3817fffe881a7dfd43c0005a5be1aa829e00014798cc2c703ffff208cce2edb000002b96e97a1e5fffc15aa2984c45ffffffffffffffffffd5e2eeaece3a000310bd346dac3fffd32843a8e632fffbc618705146800044a262bba05e0000318d3d8f1280005a57eb03cbd2000000000000000000126021294367fffc3d2c94218d8fffc1a435e73319000303ed037444700025beab0f8ab8ffff5841d06a8f3ffffabf5ddaa907ffffe3e57e52519000522f361b84ec0000a59b09a1eaffffe0fce97ffe5600018616732a901fffec4685a570ae00001f979f1c31affffba68415b1680000888dd2c86aa0000fe0568c04cc00021b52b9be0120000bfe776379ea00004ddac6a711e000219b097064dc0000ce57d2bfe59000000000000000000000000000000000000000000000000000000000000000000000000000,21298909896992699)

def group4 : List (Bundle belowNinety) := [
  (⟨34, by decide +kernel⟩, [
  (45179031148,.cut (fun u => fastBit 20 u) (fastBit 0x1000104010003cc)),
  (3598773,.square (sqDigit 0x80100200400801002004a68010020040080100200379801002004008010020059080100200400801002004c88010020040080100200379801002004008010020031680100200400801002004c86b521e43cea4e0ce19c400)),
  (9234,.square (sqDigit 0x801002004008010020055a801002004008010020059080100200400801002004b38010020040080100200457801002004008010020059080100200400801002004ef801002004008010020045754c9c13831169aea5d4c00)),
  (5471,.square (sqDigit 0x80100200400801002002e980100200400801002003d380100200400801002003fa80100200400800d5a0046780100200400801002003d3801002004008010020044c80100200400801001ab4675d2f4de9c4c7f519e33d90)),
  (5387,.square (sqDigit 0x801002004008010020027080100200400801002004b7801002004008010020050f80100200400801002003ad80100200400801002004b7801002004008010020035280100200400801002003adb20d25a4cae5e314e29c00)),
  (18547,.square (sqDigit 0x80100200400801002004008010020040080100200492801002004008010020040080100200400801642004b4801002004008010020036e8010020040080100200400801002004008010013834c801249b74008012d1a6400)),
  (17858,.square (sqDigit 0x801002004008010020040080100200400801002002c0801002004008010020040080100200400801002002708010020040080100200540801002004008010020040080100200400801002005908015016040080164138400))]),
  (⟨35, by decide +kernel⟩, [
  (58636206258,.upper 178 (fun _ h => h)),
  (82672082163,.cut (fun u => fastBit 7 u) (fastBit 0x101010101010101)),
  (68069568404,.cut (fun u => fastBit 26 u) (fastBit 0x10103000000b3)),
  (12147197356,.cut (fun u => fastBit 18 u) (fastBit 0x1000103000001b2)),
  (334094705,.cut (fun u => fastBit 14 u) (fastBit 0x1010003000100aa)),
  (2468035,.square (sqDigit 0x801002004008010020038b801002004008010020043d801002004008010020043d801002004008010020027080100200400801002004ac801002004008010020050c801002004008010020050c8ead51e1af4786bd2c8400)),
  (2074636,.square (sqDigit 0x801002004008010020038680100200400801002003788010020040080100200378801002004008010015fc6280100200400801002003fb8010020040080100200477801002004008010020047770cfedbc4776f11de31590)),
  (1700405,.square (sqDigit 0x80100200400801002003988010020040080100200352801002004008010020035280100200400801002003508010020040080100200270801002004008010020040f801002004008010020040f8d1642573f195cfc658400)),
  (7688,.square (sqDigit 0x801002004008010020027080100200400801002004e580100200400801002004e58010020040080100200494801002004008010020036280100200400801002004168010020040080100200416b212798dbea636fa9b6400))]),
  (⟨36, by decide +kernel⟩, [
  (13711107588,.upper 178 (fun _ h => h)),
  (10565318279,.cut (fun u => fastBit 9 u) (fastBit 0x1010011000500d4)),
  (3031058,.square (sqDigit 0x801002004008010020059080100200400801002004ec80100200400801002004ec801002004008010020048180100200400801002004ec801002004008010020048180100200400801002004814e0c518a37f628dfdbfc00)),
  (31059,.square (sqDigit 0x8010020040080100200400801002004008010020032f801002004008010020042d801002002c78010020034580100200400801002004a480100200400800ea6003cc80100200400801002c84ee800cbe16b45948f3277400))]),
  (⟨37, by decide +kernel⟩, [
  (5239755506,.cut (fun u => fastBit 10 u) (fastBit 0x1110051023300b2)),
  (52286,.square (sqDigit 0x801002004008010020027080100200270801002004a2801002004008009c2004a28009c2004a280128a004bd80100200400801001384a2801001384a2801002514bd801002004004e128a514bd4e128a514bd9452f65ed69)),
  (13598,.square (sqDigit 0x8010020040080100200270801002003288010020028680100200400800f76002f5801256003d780111a0039b80100200400801001b5aaf80100211b91801001dd36e801002004009b11be14bb6b2154685c4aaf524a32c00))])]
def value4 : ℤ × ℕ := (-0x3ac197c95a7fffffffffffffffffffffffffffffffffea9b96011b6fffffddfce7eb22600000000000000000009b94a87839a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd06a746356000000000000000000000000000000000000000000000000000000000000000000000000000000058f0892171c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba33348e7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000933d08a8813fffea2dabe563fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc274e500dcffffffffffffffffffffffffffffffffffffffffffffffffffc1ec244ef100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7a6e4f656fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc4afc222220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6647c20dc80000793e18df368000000000000000000000000000000000000000000000000000000000000000363e3e59816c0000b461b6c32a600000000000000000000000000000000000000000000000000000000000000002f595c6b42ffffec83f1e623b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae09683e820001796d74bad9c00006ed0cdc8bb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6345bc4f0d5ffffe6a6f1e2ca1ffff773432eac6fffff444fe2fa3dbffff444fe2fa3dc000000000000000000000000000000000000000000000000054f0cdd83d9fffff8e16a366afffffccdb541bbdbfffffffffffffffffffab0a8ffc6a00000ae0190ee3a000004965e481650000000000000000000000000000000000000000000000000171260985957ffff4b60ca9be5000019c2c37e107c00016e3487771cc0001291fc3d387000009e4df060953fffdc4d1a2c95cbfffc875263197880000d2ec7d748700000dbc4992554dffffbd308d3f94bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7efab134bb80000aaf4d19fc840000000000000000000000000000000001ac580ecaf380000e6647c20dc7ffff92ecd6ecd79ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc9a8717920400000ca2c9fa83e00029204ab711180000000000000000000793e18df36800000000000000000000e75157419000000ba1d4eaff7ffffc279f8ee32fffffab341bb035000000fde80a14d40000ebb03fc4f23fffdd9247a270fdffff120a244f91400010e3642a918c00022c5770a47cbfffee28c2d57a5bffff7bf2946982fffff8e1e01cd52dffffc8324737d1c000114c2234d4f3ffffa3cb701a3a00000b6dc13239e000001e001265a67fffcb2ff1d1eaca000014e84718f29fffd414a18acd9fffff8ec66cc10cc00020c24236e69800007303705cfdbffffcf1e9b1514400000000000000000000000000000000007ead0cd7b8ffffe8fdd7bfd5b3ffff3dbfee0e2f1fffef41c21adf15ffffe6424d512b7fffd23463435fcffffc0b0be320713ffffd951f34c16c00006a87eceec1600000000000000000000000000000000000000000000000012061802fbf400008a1e52f5f93ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffea678f4fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe098ffd07281fffe801a7117aec000059c26b23fa000007ea281e47500000000000000000000f4c75861a2ffffc1904fc71183ffff881ecb92213ffff4b6bc8756980000322da29eb7000000000000000000000000000000000000000000000000000000000000000000000000000000010d723aa841ffffffffffffffffffffab0a8ffc6a00000000000000000000000000000000000e09f04b89a3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd36d1f4dd5efffffffffffffffffffd337ad3728bfffffffffffffffffffec267b7b9c600001e365e31f65dffff48f00f49cbffffc5915d80b3bc00003f3d874fc63ffffedeb6a548f00000000000000000001f45486194fe0000b49a7e62f100000876c7800743fffeb0cc3ad6cf7ffff49b3d0d684200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013094ba082d3ffffffffffffffffffad4b4874889fffffffffffffffffffffffffffffffffffffffffffffffffe7c2ceb5e517fffabcf90c92f27fffe88c2e3bd57800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001534875c5b800007b687963a500000355303579e00000137f7d4c4a800000000000000000004f0bcdf6380000021c3659619c000001edaf44f09fffffffffffffffffffe11710cd9200000000000000000006088486f7743ffff60aa190c3bc00054e2ebc536cc000289c5667b1f000047ade6dd1b0a00023b427c8faf9fffe707712bbf23fffbc80a88c4577ffffbf55d16f6a5fffdf203e17b9dfffffffffffffffffffcadc9b714cec000000000000000000063a3068911ffffffffffffffffffff285be1f62c0000000000000000000211d11e589c4000574175ac5e6800022c25f0713a6000005e4e1dc75800028ced3bb3c680004742500d7a240005cfd02e71df40000764b704b63e00003662ea043a6000251c9d1fd701fffcd28e66144bbfffbc283fe762840003b6106949c480000e7238b57d14000380801542321fffb8947b15b73c00021db520e0804000160ea8082121fffd4f8b3dc37500004864d8102ba60000000000000000000a27ee0810b3fffffffffffffffffffffffffffffffffd859d59c45e1ffff23252dae6000000100f065f22dffffdfdeffd4e7fffff97fbdd4003fffffcd7afb91183ffffe7d9fa57fbe000000000000000000000000000000000000000000000000000000000000,6243830669461552)

def pc32 : ℕ := 0x480000015000000000000000002846000119300000000000000015804400c001100000000000000b5526c272b900f000000000000000000000000000d0000000000000000000000000e8b00000000000000000000000a800900000000000000000000068a0d07000000000000000000000000000000000000000000000000000000040000000000000000000000000002000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d19f2e2bd628c97acd2960000000019b261bb5c04778c9214000000000031e0b8027c576c51120000000000005fb75674374bd09000000000000000b34e64170b4f8e00000000000000014a5c06eb0f0c00000000000000000253f6cace0a00000000000000000003e6aa4d88000000000000000000000009cc860000000000000000000000098c050000000000000000000000000b830000000000000000000000000000
def pz32 : ScaleData := [(59672,0x5a866e75566e7577557457dd7dd86592e8b78b78667b35a88b78b580686285c66e7558b78068b586285c66e7577558667b386285c86285c7fc8817457dd7dd86583477a77a78283a83477a77a78283a8477bf79287c7a17ed8477bf79287c7a17ed7e07ca84779287c7bf7a17ed84779287c7bf7a17ed7e08327ca88f86381f84d81f84d8087ec88f86381f84d81f84d8087ec81283078c83078c6bd800), (35421,0x80073d68e8c38009728007fa8068008008a375d8008008008a38bc80088686073d68e75d80074477a7a08c380097280080088686077a7a08008008007fa8068008006d79298008008006d79298008007c37558728818a08cd7c37558728818a08cd5a85f283d78e77f8ab76073383d78e77f8ab760733a58800a0e8008008418b47bf74c8008008008008418b47bf74c80080080083b84c7c57b4800800), (24457,0x5a866c7ae66c7337ae7c08af8af8978006c66c67a97c0a5893a8008007ff74d99485293a8008007ff74d9948cd8528578408018b38018b38008008407517517697f774174171f82f8098bf8bf8e17d18137a27058547388257ed85e8fb7ac8c87db8008008137058547a27388257ed8fb7ac85e8c87db80080080082684478c93978c9396d280b7da7bc8746c78746c792e7f5800800800800800800800), (22360,0x9507687ee76863a7ee70b83c83c91d8006e36e37e68346b091d8008007ed7c589881291d8008007ed7c58989c681281a7cc81383b81383b8008008f57c47c46e3a588d78d78ab8955a872972975576b8c691982378385c74973a6e77dd87d7a48b78008008c682378391985c74973a7dd87d6e77a48b78008008007ed72c8f287a8f287a8977888138d470e78670e786769878800800800800800800800), (17020,0x5a887e84b87e78584b74c8258259018008b88b87676d4a587488008007d48437827b57488008007d484378287b7b589992c82c7bd82c7bd8008008b47db7db6ff8027bf7bf7887947fe84184187886c8388078026bd8497807c87f97fe9437b78808008008388026bd8078497807c87fe9437f97b78808008008008248c88a77aa8a77aa9537797dc7387598567598566ad887800800800800800800800), (14446,0x70e8757718758e27719718058056f460677d77d7f277a70e77d82e7e177f8d587577177d7e182e77f8d58758e27717f277a77f8d577f8d571390f9718058056f49ba8848848c98b89ba8848848c98b87b378176080683e8727b378176080683e8725a86d17b376080678183e8727b376080678183e8725a88046d19387bd7528e57528e57647c59387bd7528e57528e57647c57868fd8cf8fd8cf762800), (12237,0x5a88579078576a49078ad75175162e8007a67a676c88ea5885a80080091e87a7a96f985a80080091e87a7a995c6f98947726e27866e27868008007538af8af9d26558d08d08169229ab7307307ea6de8a89f98848919138d475860777c76f6ed72c8008008a88848919f99138d475877c76f6076ed72c80080080083a72a7f888b7f888b7ae7fd7c68d6808775808775852803800800800800800800800), (10510,0x97185f69a85f76a69a8017b67b68298316f76f77136f59716f78748d689a7e485f69a6f78d687489a7e485f76a69a7136f589a7e489a7e47ec8258017b67b68297f88158157797c77f88158157797c797f7228608af7d27ac97f7228608af7d27ac8ab63b97f8608af7227d27ac97f8608af7227d27ac8aba5863b8466f286f85d86f85d7e189f8466f286f85d86f85d7e189f84b7a07de7a07de76c800), (9096,0x9bf88491e88489c91e7ed6ff6ff69e9ef8998998bd76f9bf89965ea3180d98388491e899a3165e80d98388489c91e8bd76f80d98380d9837539977ed6ff6ff69e5a86816816cfa1a5a86816816cfa1a6875f47d09b37329956875f47d09b373299586c8a36877d09b35f47329956877d09b35f473299586c8888a36ac8e56e49426e4942738a106ac8e56e49426e4942738a108c389f7bb89f7bb76f800), (8305,0x8007ca8c683680073a8008a87588008006e79198008008006e76e98007b56a07ca8c691980091784b96083680073a8008007b56a084b9608008008008a87588008006209e08008008006209e08008007a08f07107cd7ae82f7a08f07107cd7ae82f5a89468608f08337108527d18608f08337108527d1a588006ba80080087d8257837db80080080080087d8257837db8008008008547cb7ac835800800), (7676,0x8009029b56fe80064b80086379d80080096a6968008008006968005a88118e96fe64b96aa588007ef7179028009b58008007ef7178118e980080080079d8638008007018ff8008008008ff70180080079f7e992a8d49588368618176d672c6a87ca8008008616d672c8176a87ca79f92a8d47e99588368008008008008006c07d594082b80080080080094082b6c07d5800800800800800800800800800), (4858,0x83c7c57bf7c56f07bf7e385585591773575075073b74f83c7507a48ec6c476d7c57bf7508ec7a46c476d7c56f07bf73b74f6c476d6c476d8ab5a87e38558559177a578a78a86f75d7a578a78a86f75d78f7ea8d187a89e81478f7ea8d187a89e81472e8c778f8d187a7ea89e81478f8d187a7ea89e81472e67c8c791f9097e891b7e891b7b080c91f9097e891b7e891b7b080c92681368d81368d6b6800), (4170,0x8008676577998009a98008b474c80080067298e80080080067261080079391e86765798e8009f086d6e27998009a980080079391e86d6e28008008008b474c8008008cd7338008008008cd7338008006ba84f6fa66f9e18d46ba84f6fa66f9e18d487d81d9469069917b161f72c9469069917b161f72c7838007e38008008be7e274281e8008008008008be7e274281e800800800728a588d85a8800800), (4036,0x8f37088c87087ba8c86d57767768b180084b84b5a86f470d7b58008008878088f87387b58008008878088f8846738a5890c7797f87797f880080092b88a88a74f65a8e98e98455f49a67177177bba0c90f7ad7ff89b6bc83a6f18538017659447c680080090f7ff89b7ad6bc83a6f18017658539447c680080080085c7728877c28877c288fa117a488e77983e77983e7715ef800800800800800800800), (3908,0x80075f74f8a18008b18008eb7158008007b684a80080080084a80079a7417638a18b17b68668008bf89d75f80074f8008008bf89d7417638008008007158eb8008005a8a58800800800a585a880080075269676c8467c07ec8ae96a8947ba8408148008008ae8947ba96a84081475276c8466967c07ec8008008008008007de87c8227848008008008008227847de87c800800800800800800800800800), (3746,0x70583e80383e8fe8039328b98b97dc5cc7777779987d070577773677485d7d483e80377777473685d7d483e8fe8039987d085d7d485d7d47e27179328b98b97dc66d6c26c280c7ec66d6c26c280c7ec7bf7f08058de7bd78d7bf7f08058de7bd78d8e67787bf8058de7f07bd78d7bf8058de7f07bd78d8e68f07788eb7ca80e78180e78186d6738eb7ca80e78180e78186d673a587b58d37b58d3774800), (3602,0x8696c86566c867e65680274774771b8007d77d78257f47978298008006ad8ed9389aa8298008006ad8ed9389829aa7db80c9537139537138008007fe8b98b98e58035f35f37d06f67fda0da0d83090a7c38859f2857859a5883d77b60e7a97a75a88008007c39f2857885859a5883d60e7a977b7a75a88008008007df9989e382e9e382e8de8bc82166861d7d261d7d2722744800800800800800800800), (3408,0x9648817b188170a7b18437e57e58bf8007d47d47a581169c82c80080081d73477f84f82c80080081d73477f8f684f85b7ef7e38cc7e38cc8008007bd81b81b7416126c96c95a868f9ee937937a5897175391a7b08868e568b8ad6e685077a71b9758008007537b088691a8e568b8ad85077a6e671b9758008008007fe74c80884680884684b7c48028b47f87ba7f87ba7b583c800800800800800800800), (2571,0x75187571d87573f71d74c8388387c27647857857e89eb75178585e82674380987571d78582685e74380987573f71d7e89eb74380974380983580774c8388387c28387d07d05a8a0c8387d07d05a8a0c74784284581d8ad7a374784284581d8ad7a381c8c674784581d8428ad7a374784581d8428ad7a381c93a8c68807a58357f38357f37958758807a58357f38357f37958757d373f8a973f8a9907800), (2513,0x8006f465490c8009ac80062f9d18008009016ff800800800901a588007346346f46546ff8005a88cc9cc90c8009ac8008007346348cc9cc80080080062f9d180080096769980080080096769980080074f94265681e6c987174f94265681e6c987176f9278b19aa7e26be93778f8b19aa7e26be93778f8918006d980080081a8127e67ee80080080080081a8127e67ee8008008007199c18e763f800800), (584,0x8008b776b7498008958006429be8008008697978008008007978005b98ff5f0749895869a47800701a108b780076b800800701a108ff5f08008008009be64280080082a7d68008008007d682a80080088c6b3a586035c59dc77494d5a89fda3b6248008007745a89fd94da3b62488ca586036b35c59dc8008008008008006afa139515ed8008008008009515ed6afa13800800800800800800800800800), (385,0x88588e7a388e87f7a36209009005b980073b73b7268e677b8c58008008196c677285d8c58008008196c677278185d8da71a7e793a7e793a8008009e0700700a4769d70d70d755a589638f38f38ab5a89ad67d80d7618b88006539837f389f7488008008009ad80d76167d8b88006537f389f98374880080080080075d7378b47aa8b47aa9478d98a38c974c85674c8566b9727800800800800800800800), (20,0x6bd7868647868b88647cb7a57a583070286f86f84499c6bd86f6f39ba8597ef78686486f9ba6f38597ef7868b886484499c8597ef8597ef7f67117cb7a57a58307cc90c90c8828377cc90c90c8828377d4726a068008ac77b7d4726a068008ac77b8175a87d4a068007268ac77b7d4a068007268ac77b8179605a875098b7a47b47a47b47f276f75098b7a47b47a47b47f276f67d87a77d87a77d8b1800)]
def pg32 : Array ℕ := makeGram 105 pz32
def pp32 : Array ℕ := #[
  0x0,
  0xb435210,
  0x6524301,
  0xb514302,
  0x0,
  0x0,
  0x6504321,
  0x9523410,
  0x2423510,
  0xa523401,
  0x9513402,
  0x0,
  0x0,
  0x7523410,
  0xa503421,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x6214305,
  0x25453210,
  0x19453201,
  0xd352401,
  0x6241503,
  0xd321504,
  0x1c452310,
  0x19435102,
  0x1c420513,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x13352410,
  0x12352410,
  0x1a542301,
  0x0,
  0x1e542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3432510,
  0xa421503,
  0x0,
  0x11532410,
  0xc354210,
  0x9235410,
  0xe532401,
  0xd523401,
  0x0,
  0x0,
  0x14532410,
  0x13523410,
  0xe321504,
  0x1c351420,
  0x18531402,
  0x0,
  0x0,
  0x20453201,
  0x18453210,
  0x1f542301,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x17542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1b453210,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]
def pd32 : List RootAct := [(0x2310,0x59a74a64b950603f7d7ac51932345daf423c6cf9ae569f16265c98eddaab5274d870b161c17dc376cd5a3d78edd395ab15aa52a19b262c17ae4e98f9e3a70d9a4a911a24280c982e3868c16284880e58a9426488901e182840608080), (0x3201,0x68cb8f3e4cd8b061bf7ae5db76acd19f4274d992ac56af56a53974a4c88b123c6870a0bf80f9ebb78e9cb86cddab44a892234280f9c3c74d9a325d9b160c97ae5aad52c52a13984c58a9222509901e3868a12305880e181820a10080), (0x2301,0x59992a9cba505fc07d7a8d8932345c9f5a2c4cb8eed0af1e367c99adda9d36ad4870b160c37dc366ed5a3d76f1d393e70f1d36692a2488d0a0325d6ab54b14a866c58325eb93984c3868a12305880e58a9222509901e181820a10080)]
def pool32_0 : List Key := [(0,0,true), (0,1,true), (0,1,false), (0,3,false), (0,4,true)]
def amount32_0 : ℤ × ℕ := (0x14de2fa61f1fffff9251ef7ba380000f858a9cd74ffffffffffffffffffffffffffffffffffffffffffffffffffb8517da88700003eaa19f80fa000001614a7d347c0000b744378ebb000007f1abd0abe7ffff02fb1f681480000b864c722c07ffff5fae9eb48bfffffb3d6a3e729fffff53af92fd5c00000000000000000000ab47512f277ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd074111bc47ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff99c54db49d7ffffad66e002dc8000000000000000000000000000000000000000000000000000000000000000000000000000000026b9f261f10000133d0f4c50e7ffff64d289554a80000ed54ed38da00000000000000000000000000000000000084401089d7ffffa54aa51fa6fffffc93a4a47ec7ffffff3ea593187ffff9d085168f300000285d57beac7fffcfa3d6d570d0000092fe599268fffffcf4d21ff84ffffffffffffffffffff4af70e44d1fffffffffffffffffffffffffffffffffffcecfa8ceb2fffffb140e3eba4ffffffc77b3218efffffda95f958b9800014f59c32d1f0000227b517fa36ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb55809d22b7ffff31c4abb42e7fffef5686ebabf0000009c793fdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc353b9c990fffff57551db950000000000000000000000e89c2daf67fffe404056e7647ffff754bf7c7b40000000000000000000000000000000000133628c35cc000007efa87a7f8000001835064aae00000a04c1870eaffffff39fd0ff4f7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb26bd5f9d00000120ee979971ffffff88ca83f76fffff4d177fe9ca0000010d5ad35857ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff877217571effffffffffffffffffff9d5af2cb66000000000000000000000000000000000009e496619737ffffd372c42c817ffffc6469beec3800000745fb085800000000000000000000033d83bc9fffffe775c4ff5ba7ffffebb0b0977a000000000000000000000616ffaa0580000bdd64326b500000fa16c0d36effffed1b7ebb6b4000009f54a753c1fffff48ec368275fffffd8c282ce99fffffa88d71d0217ffffad7c6b8a2d00000ab197c9b028000050361bf2467ffff14d90e6d5f0000043f3a1c2a2bffff8a12b26dab8000026b12715ff800001690d65d497ffffb1ed5f311e8000000000000000000000000000000000000000000000000011e4e27999fffff6dc8b6f138000000ae7233c053fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc9e25518fbfffff0e4c14fd50fffff813c343db97ffffb52c6477330000037e7b66342c000004ed195b0bdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc561c58bf000009c34f75f3e80000000000000000001962231a657000000000000000000000000000000000000000000000000000000000000000000000000000000001d8c4dc4ab0000098d3009e0b000014964fb3e5e00000000000000000000000000000000001b724bfffc1000000000000000000000000000000000002eca1b1d77000009af9afadcd7ffff6badced3f700000d014cf4b4e80001afcdd00a9d0000161f59af184000010f09b505ba00000a8880ce8b6ffffdb47c1951fd80001b6764a2f6e00000165413863f0000118fe394b2380001d957975c1a7ffff6da9a2750c800000000000000000000000000000000009d8b2677d5000001e0baf33ee000000000000000000009c3fbfaec8ffffeb68841849e0000068c1dc7ce97fffffffffffffffffff63336cafe47fffefce93100b5fffff4cc9575e657fffe44c52e9e60fffffda1ed1910bfffffa7130694b27fffeb09387f15d00003258fb61e2bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff59b77d7ece0000043e5ad3cfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016bbc242a22fffffb8767b2bc50000058907117a5800000000000000000000000000000000006c53377b817ffffe4fbe05a2100000c96af2ffd30000000000000000000000000000000000000000000000000018cc959bc4000000fd70a1ac700000dd20f5a28300000453e4dd20200000f6721a3d7600002052c87373cfffffdcb498d0110000000000000000000081618cc8247fffe6f949f2438000004c09edc8d70000000000000000000010e612a241000000000000000000000000000000000000000000000000003e0578606f8000033f59bc5fb000000000000000000001668e1979b800000000000000000002508c4c8d58000052454cab30800000000000000000000000000000000001733855b9880002581c0eb8f27fffff1d5fb112c800000000000000000000000000000000000000000000000001997395fc10000048f07095d17ffffd8a1cf5a9400000a3eb5df1197ffff20ac984ed57ffff00367b3c27ffffffffffffffffffffe03ac52416fffffd1e2ebc4aafffff44eafea1e2fffff8aa80f91a37ffffffffffffffffffffffffffffffffffa0bf3c45d780001f07e2d9dcb000005f9c79d28f7ffffa5bf4e318c000007d038c8db1800010009729477000001c77c1ab7c7fffef7f72e12cbfffff97300b52d6ffffe9ca672d275ffffffffffffffffffff5c3cf88c8dffffea7e9c9aaaefffff7f482b6818fffff1d11cf89c0fffff3d0935041bfffffe9a71f722b0000023d2a0d4b9ffffeee476d1a99fffff8d28cdcbc780000000000000000000f6ff2cb1c3ffffffe2bdb8cc1fffff6e47cf30e300000b74145c9ca0000096a2ccebea000006c8ccb06cefffffffffffffffffffffffffffffffffffe08f710d62ffffe3deda60fd300000000000000000001010fb7c1af00000fb25adcb9d80000122d0fe7b2fffff650a2105fa00000000000000000000ad4bb9e94fc0002980f5a35bd0000099fdd4c3f640000843c78b5b17fffe07d07597b4800003f318f84997ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f1ebe68578000065b2103309fffff49994e2ae7ffffffffffffffffffff57fae98e42ffffe1315ffee7b00002b7b75bbb2efffff8edc1ea85c000004beadf9a4d7ffff1364073d0c7fffde286cbe1fd00000066ce533c28000017476f6f18fffff9fc3ece4b700000dffaac695a8000058e79bcfad80000bfa8bf00913ffffec5909adc7c0000c17203a717800001935adbda7ffffffffffffffffffff217c136688fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd51e0f175c7fffeedb91a9623000004495a30c8cfffffa4a8faf22180000c308758e57fffff6b647bf022000002e7fb66e73fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb85c1f7bd4000035e01969ad000000eacd28bff800005672e755b4e00004dd0512a06000009b6ae9b9c6c00001907cf69444000000000000000000000000000000000000000000000000000000000000,7875061431823596)

def pool32_1 : List Key := [(0,4,false), (0,5,true), (0,5,false), (0,7,true), (0,7,false), (1,1,false)]
def amount32_1 : ℤ × ℕ := (-0x12f9997630ffffefd598f427680001e58199005c80002382f65f32afffffe4f7d14fa50000044353a8341000029be5bb3d017ffffe1d29a7b6300002a68ee33466000001d2878712f80001575ee65de9fffff1e5e3bd5648000376ebe2ad5e7fffdddbf95f3b900000612993e457fffff2c578c304d7ffffec3e6f177c7ffff86bfac67a000000fe1c646ebc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e86978562fffffd3b3a000bb00000624f2120f6000003b22a5bde800000116d34f1a8fffffffffffffffffffededf6da7ad7ffffb8dfe5d6698000116881cddb200000a74caa54d97fffff35826ad17ffffffffffffffffffff1cbb755430ffffda3c754e058ffffe943fd56f8b800013facb40f20800068392a56f0380002d0aa107adcffffe0536442c8b7fffbff594918d680000140d7b4cf3800016d7748050500001682426940f80000fd96d68f5c7ffff6c88b2a7e8800003ac89c0bbc7ffffbb3eef6c41ffffa67badeba7000000a8081e15ccfffff5c3bd091a980001fd7c6b0537fffffd1231d363f7ffffffffffffffffffea07e5f63357fffb1f6c19b074800007e2a7b86377fffe7a4b8e7d3bffffc92d518200bfffff113ee5fd40fffffffffffffffffffd2ff2497cc2000007f2ed09c6b00000294d3335307ffffc729958819800000f4dfcea260000060778ae37000000276e7ffa14fffff37c6010b8ffffff795a3c5b0ffffff64ce111527000000000000000000000000000000000000000000000000006d597eba3380000002b390b95fffff5f54487121000000916bfec2effffdb125f5cefa7fffcdde3b92db700002c341bcb8da0000011a61f3c83fffffb508661ac27fffcfbf5a10f06ffffeba5dc1eadeffffee4abb001207fffe50ee24351880000a521c35c0e800003f30b4b49a80000108e8dce8b7fffed85bef6828ffffdfab9203ef8fffff4a9805d4037fffe950bd134eeffffe45bd9c5155000000b6f828e52000002ab5f02e7a8000000000000000000000000000000000000000000000000008409e23c57ffffd1b43ef44200000000000000000000a378509475fffffee0917e24b7ffffa96db6eef4ffffe2a5ba972bcffffee9e2132e497ffffa58bf57c5b000005b733cfa3fffffff85c79f20d8000096163a737f800015e94d4990300003eb9420ca7effffeae969af0607fffe2d154f3202fffff689e92c8f17fffe43f5e07c09ffffc8cea8a195200000d677fe0234000001e10bc4bddffffeca9172297800000889f7ec90d8000085a8d4d8727ffff029369c5e1fffff70d9b0f8db800004b283d854d000015e139e40347ffff7cd1ce5138fffff4ae4b42417000018bbd94c61dfffffe0ab0602fd00000000000000000000000000000000000000000000000000d0b96865b3ffffd43c2f116c1fffff4686fbde157fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc62768140c8000161fe0c43d9ffffe190f5d461bffffe26f93a463afffffeac18aaa7140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001454076260f0000000000000000000013bc1749e8fffff09b65993cd8000229326631cd0000099cc98320d0000116d5c796570000059fca979b1fffff92b7c7841100002a7a5e0572c000000000000000000000000000000000000000000000000002940277ca60000000000000000000055236c40bfffffee29e9cf388000002ca11a3f740000083e5e0d21a00004106fad759680005b93577445200003b21f8ebcc08000510175f31ff00000dbd360133000000ac7bb5130d8000201b94959de00006e613dc436200003d93dba8d8600000c5addfadca00001139eb6a73a00000988c3e85adfffffd12987dd320000233d346927600000205869a7cd000002a961f8988800009f6abbbd027ffff1b853cdf2e7ffff7e8e4989baffffefa19344fb07ffff7ac4a9a6e300000371206df307fffd07e7f4fd36fffffa0c9e1576afffffd506e247b2ffffdf715b12a0b7ffffec29efd6020000134d3ec28447ffff0d8999ef8effffd83f85662057fffaa306efe75800000640809dcf08000144ffbd14b4ffffe347b28148700006758b894c71000000000000000000000000000000000000000000000000000000000000000000fd8068b06ffffffa4a9c3a4c0000174d24cec820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000383b184b3190000060a0a1ca4700000afed0aad4000000282cc7a62a8000166753fadf6000020468e47617000014893304208000011e4cb0bb6c000000000000000000000000000000000000000000000000020de866c58800002b7ee5c475e000023444393f4700000cda457945e00003da968a368900003bb0d31632c000005418a3342cffffff0aaa706798000163e30ff6df00001def767283b00000c2d35cf0aa000000000000000000007aff4952f4fffff7d217ca15d00000b3a3f712f800000b817ac365d00000418b48e788000000812755ce97fffffffffffffffffff4f8aef889c000000000000000000003e2640b9c500001670c050b4780000432fdbdfa200000315ce2f0b87fffff059fdad6600001162191f67c0000037a4b46d95000003482caec84000004483a515237fffffbd9ab0ea37ffffe44f70aa1afffff182f855af2fffff81b558ce6a80000ec8a2017e600004845abc43f600002f084895fee00000000000000000001017d73cf7fffffd31bb984ec3fffffab256bf16c000009150e72fd6800006c82c499a180001729f64887d800008089b2c95280007e8c906324400001b988b4b6327ffffb6a9701659000001df5480500800083c2e68d5c800000b28d997c6e800001f55ac4fb0fffff24969a088bfffff9b4eb3c1e3fffffec50ac751a00000e88717086600000dc41c8c32d00000282eea3e0afffffbc4dcc0536fffff4db381bbfdfffff186379a067ffffebd17dcfcc8fffffcbce01575b00000744b057dbb80000000000000000003e5cd22fd2500001924b5a9b52000036835ec68a800002ee4a669a70000008009838eec0000057e422d870fffff23e7cc9db580000aabd829e51ffffe4b91d5a7f3ffff91f6680fbdb0000221aef90e4c000006c6e513b4cffffeaa11d7eceb0000050c3efd2217ffff1595fd9206000000000000000000000c947721cf400002e237ef373000014e6129251d7fffe9a38c65401ffffb9827aed126fffff2d083c6af6000000000000000000000000000000000000926042e5c7ffff58b3b5e9c4fffff2bb20746fd800000edf654c4f7ffffe8b5bbc58dfffffffffffffffffffffe675a6e8e7ffffd81a523e8cffffb2f9385c978fffff813025ae1cffffe6be4e8768dfffff458fdc663e7fffdb950e8a75efffffdcabff367dfffffdc40335ede00000d90f3568758000346c566902c8000022e834f1e2000009cb6aa71193ffffc4b30510ee800000c2ea026384000000000000000000005045344f57ffffc0df1214ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001538bc65ae600000b60fd97bd480000aaf32bbe1f800019254d545e9fffffda3976a9e1fffff9bd0a06d88000001df77cd76dffffe344542a373fffffb2bc307838ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbd99c8f62300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d240c4cd0080000000000000000000095aa607e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000412ca17cf9800010bb88b537000000895f48597d0000000997ccb7780000ce00d4080d0000035cc243071fffffffffffffffffffef1cb188e4a7fffff22f6cd3a80000000000000000000000000000000,18858211767703672)

def pool32_2 : List Key := [(1,2,false), (1,3,false), (1,4,true), (1,4,false), (1,5,false), (1,6,true), (1,6,false), (1,7,false), (3,4,true)]
def amount32_2 : ℤ × ℕ := (-0x4b392089affffffffffffffffffffff773527a03700000000000000000000000000000000000000000000000000000000000000007726287627f0000201d5c4e1d980000d5052dc4a70000000000000000000201053981d400000863070010a00000524b295f0ffffffb4a2a1a17c000002250de8fa97ffff264449bc0100000bad01c9efb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001585990b510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007912d946300000421df2b3797ffff8e020a4135000000e223c8a8b800000000000000000017c4c2606a3800000000000000000013829a9d3597ffffef175072ca0000000000000000000000000000000000107227f02770000000000000000000074ebaa486500000000000000000000000000000000000000000000000001bce27b07d7ffffb796c7c735f000030a1ac0cd00000000000000000000031adfd0ad19ffffffffffffffffffffdfbcb2301b8000017c6de551280000105127da217fffffffffffffffffff919cb95cd900001b32da164fcfffff25f4aada8a000028b11b3e9490000000000000000000044fbb82afefffffe078e54ad60000067ff924677ffffe8bee792503fffff5fdc4b092900000051c4b71f77ffffc60a905ecafffff03a2e6d1657fffff92faca692000000000000000000000000000000000007e74b127db000000000000000000004b89f6835f7ffffe115a163c8000000000000000000000000000000000000978aedfeb800000000000000000004444838534000017b96e1582a7fffd0fff67175d000004841098208000001bc5538b79800000c551705198000000000000000000015f5be20d1000009db3e47a6000000d47432ba3affffe0747afccf8fffffffffffffffffffe606309562e00000000000000000000000000000000004895b4e666bffffd138dde042cfffffe0426424030000095ac8038150000000000000000000014ecda91437fffb56422a35aa7ffffef3a6481a6ffffee248bab7617ffff10ef2976028000151375c93e57fffee68a39d07e0000142843dc5aeffffdfb7a612ab880000ef137e8376fffff3cf456af12000000ae616cac1ffffef56d646a80fffff151f434c0affffffb6e6b936bffffeef4f3c55af000007d3f3fdc55000002c167b659b00000c24c17d29d80001a4862d76f2fffff2c888a916affffebc5b6a212cfffff71a36bf0490000050641993e4ffffee279aafa3c000038a816c06fe000002363483fd7ffffd04983f77c4ffffecc1fdb9ecffffffd1431f5d0cfffff2890ce108b0000088a81e6cc70000264e0fc0d4bfffff7c56652e9afffffda1f3c5f60fffff3f32613d67ffffff706c925bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052694904a60000000000000000000000000000000000000000000000000000000000000000000000000000000045f4b0e4c7fffffffffffffffffffe86525c3b247fffffffffffffffffff5c365a7b3bffffea7c746cfab7fffe8eb8b5b9f2fffffd599b135797fffff2a16a7f5d7fffdc0ae6ca2e5ffffe8e4b9516a87ffff20e14249f7fffff5c480616ae7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8365a8b4fb00001603615e801000000000000000000005f597f1d17ffffe4c180e7808fffff352254662c00003034a22c00b0000052f3b90b0600003b4d5e7d05e00005863fa6a99fffffd6b48639da8fffff4b1ff60ec6ffffe54f6723e72fffffd91e088343ffffff1560f5fa400000000000000000002e438ae5b64ffffee288ab3f52ffffcef033d2a76fffff968b7cd0ef0000219d5e16e23ffffec0d6f0fc26000005bd845453cffffffffffffffffffffcd18668a63fffff64740e57e4ffffdfadda8e406ffff8fcb4935867000003dab3d0ee27fffe87310794897fffd828d4861b4fffff904cf57da2ffffffffffffffffffffad1fdc387ffffffd685d4b5280000127f1c56ec27ffffa15bdb5603fffffcb4542b27fffffde1505f7f68ffffffffffffffffffffffffffffffffffffffffffffffffffc1dd3d11177ffff119db8f1ba000003d4cd458b0ffffffffffffffffffff640bfee55a800012b63fa2cfbffffd089320b70dffffffffffffffffffff859ee726a9ffffffffffffffffffff99828fed447ffffe6928b21227ffff86cc99163980000ea2f5d1cec0000020b18ebceffffff5c0aa84fcb80000d692080621fffffc0ab9d5ff600001bef1b0fe6d7ffff7b1ee93c4f00000487c19426c00000ab39bc73d5ffffd1b966f2e8880000b7aea89fb5ffffecbc93accc4fffff976bd5b9c60000095d0c475747ffffb4cf0c9fb200000254ac6b45ffffff6db06240af00002136ca9a102ffffffffffffffffffffffffffffffffffee8d55fdd27fffffdd1c52929f0000081a1692b84ffffc6b262217bcfffffb54a8f5a2a7ffff968c588cadffffdeb30c565c5fffff46b4fae115800000000000000000001ec3e582f17fffeba67ceccc2ffffbe4ddbde6c980000f55ba6b98d00000000000000000000065ddea3bf80000000000000000000cb8e927175fffff15bc75a9537fffde57ca844b6fffffdc0438a657ffffbe0a90040997ffff01aa909221ffffd9ab63f0889800010772b51e12ffffc93c5a4215d00001a3b1e8331afffffb5bcf86268000000000000000000000e9d8c37d5000009fbded920e00002a569ab0af6ffffcbb938f5cbe00001d7ec87e499fffffe3e4b397c500004d68fba982b000014c491f6bedffffc24fb55f394ffffce1836d6b55ffffc9f48e6d19e0000005e9a2afe0000033bb43533cd00000c3a544f7fa0000028c992dadcfffff6253166a0700000aef659d34effffff9708a432b000038086a44775ffffaaf848dc097fffffd956a14f00ffffef8aa04636900001a34f933ef400005f8adb528860000217f41d66b80000292609cf437000043097f75d71000030fa74da0a68000000000000000000031929e2c97fffff9eb71048c1fffffc29e9d4522000009d5f79922efffffbaf750a2db000006ba282e9920000075b85a09c8000010e26fea6980000000000000000000039424a44f800000abd59c369e0000090ed2db6dafffff5874952eacffffe55d24bab5d7fffd8bbad12af37fffe6e1ee2bac5ffffedde123defa000000000000000000000000000000000000c8ee1e65e000004e54ef435d00003aae402afdf00000000000000000000d6391f25ccfffffa4c2b0b8c6ffffd2dce613d38000011951e69252fffffd0ad362b5600001bf0548bb3e0000360c7d7f127ffffffcc87f15be00000d4cca75759ffffeb7074d4e4b800017ef2653e9efffffef50770c73ffffcefc3edc24f7ffffea5e2a30b7fffffe076c8c9b50000000d1338a91fffffed851f0d6600001664b7d2c4ffffffffffffffffffffffffffffffffffffffffffffffffffff722efc56dfffff8a58368a940000000000000000000000000000000000197ca75a71600003d9bb7dfb41ffffdf385b5fd5d00001ad58c69d6f00001034974313b00002ef302b4283000012cfb548d730000349d488c803ffffffe9c7b5245ffffdf6cd9f692e000000000000000000000000000000000000fe411b288fffffec2f25575d7fffefd3eac2305000031c1974b7d4fffff3efb79534b0000281380ac6e400000000000000000001360a08044800000000000000000000741443795400001873985da07000006709bed7c50000000000000000000151e0baac5a7ffffeec6b23f2e000058f2eb66f790000000000000000000126e1b68515000000bb69d4b8c000005d84fe84ce00000136eded7d28000000000000000000000000000000000084ef375a640000123bf7e31ff0000079a2a703b600000a19948b9c600002f7e1004614000008cc0691149000000e82d0de348000000000000000000000000000000000000000000000000000000000000,28293855851722032)

def pool32_3 : List Key := [(3,4,false), (3,5,false), (3,7,false), (4,4,false), (4,5,false), (4,7,false), (4,8,true), (4,8,false)]
def amount32_3 : ℤ × ℕ := (-0x15c608a2a9fffffc2c0e7cf040000198f96d8e4780000b853218efd00000f10abf7dad800005c0d78f5a98000053342baaaa8000002a3e463f47ffff406139e7e7000003e65290a54fffff870508d7620000106b0ad66d1800005c05912550800014395f40ee07ffffc9690842e90000071d308c6050000010afb1a90b800000d532fb0f0000002d22f5d33200000000000000000000000000000000000000000000000000188988cd440000068dc547f960000043f5bd3505fffffff493201fd000001f24eaab0e000007eba32708a000003330254077800000000000000000006c92be80f4ffffed551a4fc587ffff643e90ed07800002288daa5f180000024187857540000000000000000000ecb210427000000000000000000000d13f13a57b00002ab8ae3f6440000128ebacf6a980000541dd85ffa00000498f3831d88000102cc67771d0000258ac800c7f0000217dc28ca4e80001b67f0cd5fdfffffce385c3dc780000295d22184700000404e34563580000cb13818ac7000007e37b2c53f7ffff2c8cec1bfe00000899a27f8cfffffe9d3385cf41fffffbebb0afc2fffffec7b059c0fffffffea15442b207fffe75994e3481fffffc76e70846affffffe3f133a4ec00002b7b198c9d000017cea7c71e600000160082a895fffffffffffffffffffee7a4880f60000001748e9dc547ffff8af60b66367ffffb1b2b7c2130000094596301c000000a5bb0a71a6ffffcf915b5cbf20000366f2e3831c00001062ee22e19000012b4306586a0000000000000000000073954927040000187118cf731ffffffd94408c9e8000268593b9f12800004a7ede515680000000000000000000828d77bbe30000056fabc58eeffffffbf716a5a00000000000000000000035c7bac79f000021385bdc01dfffff62eac60057c0000296f91db9e7ffffe0c625b4bcfffffff78f03102800010bc6b522c7ffffe29bdcc3c5fffffffba69aed51000007f857951b80000075d4d4116e7fffff6a80be2a100000ad2f47edee7ffff0f57b0b733800000194b38ef100000000000000000000fc29dce7cc00000b51dbf55fc800001a359f37b580000557ec502b40000087aa67828b80000e44a28fae40000001b5864aa57ffffaa48ca41170000122bbb282a1fffffdf50532286ffffffdaefe5b1a800016480be50310000003761d1ce8fffffc051e72d8c7ffff33ef59c0b78000036ee42199680001f27fefa177ffffde33d571450ffffce92e4c2618ffffe5d091ecd7c000003d13a15c32ffffe338d15a806800007968fd37e7ffffcf6c44f31cffffffa68da8f5fffffff32236e415d0000049a0d1a028fffffe0e4a5860600000093dc3a1cb000001ee829cd95ffffff6bccf4087ffffe9ae8724fbc800005d6e3295317ffff8a6e8de8f8fffff101c4c7c2a00001223a497026ffffe51fe31f71cffffe78eb2e189effffc3258f9df4d000001751954773ffffe871cc9b6c6ffffffc75d134bdfffff14affcab3f00000da2e5859fbfffff70a85be7e6fffff7993762beffffffe7e5748608fffff7f4cbbd58c000002dd673a8c600000000000000000000000000000000000000000000000000000000000000000000000000000000343dfc116d4000041de3843e900000177c0216ad7ffff95004be34c800001c0db507f5fffff6c321cbf8efffffb2035563867ffffffffffffffffffffdc812a9ae0000056541c462500000cc48b5a9c7ffffd758cf9dbd28000059377490267fffeb945e6923940001721e7099d9ffffd27e329e175000004d3445f94c00001f1ddce6e307ffffd43beb8c1e00000257c8ffae00000087be2c49077ffff417f8e10cc00000dae95382868000000000000000000024b5a85fa0000007f836ddd1b0000004ba77c97afffff5ff4b35b70000012b828a6d4680000a05af41d30000015e57cd1da9ffffec855bdfa0200000822533a479ffffe935251d9b2ffffec77ea7bae8ffffed15ba00a15fffffe4afc49c667ffffa397516b1a000005e81d976e5ffffeef71b3d76afffffb553cba93a7fffe8228a610330000169948dd6edfffff37f251e889fffff3396f427bf00000054eabbe17000015260ad55aefffff0eb48c6767fffff605d410171fffff18c59238777ffffe3322af933ffffe45edf76da5fffffc1b839405700000f0eba157e9fffff93637a43e800000eec216c8107fffdb05eaa55727ffff555e63b4e9800014185120a25fffff86b5bd0c45ffffcd51a82b79ffffff4aa912139effffe808ab0ad598000036f4b5f64cffffede1f407d25000005454d04d99fffffffffffffffffffffffffffffffffffba42b0489700001b18da22fef0000021302f288a000000142ff7e59fffffffffffffffffffecfe5b9c5d580000620689c71ffffff1e2598b226fffff53070d673affffe4b06e38b6e7ffffc3e16fa7f3000005ec349efc1fffff3a365f9ea4ffffb533559c66c7fffc65db4f4828fffffeb9f35818e000022f4877c902fffff759df274a3000002709da81e000000e26ab9a674fffff6e6735e13bfffff73fd007667fffff4acdde795200000826565831d7fffef8bd08507d0000004693d83ef00000646465c1767ffff098f94ba567fffee93e971496ffffff27058a2c100002b37d96cbec0000138a6912836ffffffffffffffffffffdfb26a71a8ffffafc0971c12000000af1dd57a99400006beded3072fffff268690362a000008e7b3cca5bffffdd3129aec1ac00003fbcba2ae5000003383588daf00000d76fbfe07d7fffcbe9ddfd247800006306096058000010df1c3636a0000019364f23d97fffeffb62af63f7fffffd99cdafc10000054fec6bf4b00000487271000cffffe0f6c12d59d000018456a111678000073d2b176abfffff0544ea57c680000c2f4637ad4000010e9f6536e07ffff5c37dffe5bfffff5149d717f00000011bba0a576ffffb85be3c0283800003acad45fc080000df9d1a3d32000045823a5a82c7ffff608c6f63a60000041106a60368000247ca8adc71fffffdc4a308c5c000011f469e6ee5fffff8199b522f18000018cb3e710a000016d20fe8b8efffff63bda84c5000001c3e3ecef3f00000bd88c0b174fffff2ec5ddfb8affffed7414ad6d1ffffd91505f3463fffff77a47e377e000004be7a3d30700001a50faef0787ffff9522f2f39d000004a634e13be7ffffbb2dc147db000014288795267000005e8db7a04a000005e5a7dccdbfffff23febc3f84fffffb55f1df2e0fffffbc45990597fffff89f36c4c9bffffff2469ea795800004814900b7880000aad12d1367fffff893748942dffffe27b614bb5b00000460fed99a200001d3e642da228000065bcb6cf3d00000000000000000000515a4e6af2fffffc4e4d1d3adfffffdb2a009ef700000893539b1260000014a9b9f4fc00000e2fff9e6f9000009852ffbe83000000000000000000001ed1303c57fffff7cdb9f99bafffffc73e875f5cfffffc3b9dbb00b7fffdaebfe28095000000000000000000002516c63ccdffffef274aa489300000fe6070a013ffffff207a2827d80000181de7fc34000002a0964fe6ffffff395c9f4c53fffffb6a0ed2ce8fffff92227927ac00000443e4696e3000005450582d9a000000fc7c2e47a00000551f1b4412fffffd604ab07127ffffffffffffffffffffffffffffffffffd7b208a9070000039b7dcbc1dffffffffffffffffffffffffffffffffffffffffffffffffffe834c3f6508000000000000000000014fb6255ba7fffffffffffffffffffffffffffffffffe4b7e309c4dfffff567fc3c879fffffceafba89acfffff5b1e3bc46c7ffffb4acb32fc9000003227541d2cc0000e6a55b74f0fffff77c6fa849b7fffd959be2f82cfffffa9726dbf48ffffffffffffffffffffaee1c4a723000003b5e987d0680000564ea6ed23fffff89c34ccc8d00000194ab18a7600000b0a596bcfe0000000000000000000049926ec1d1000000000000000000005d8a946a5b000010f62d3e40300000b65584c2c580000adea78e82a80001fa31533e6280000514026f77900000f8c987e7c2fffff9a0bb3a9d4800009bf372500b000002aa0c14535ffffff6bee394a20000023473c16f17fffff01190f992bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddacd59ad57ffffbc2d87ad61000000be22b76547ffffffffffffffffffff913d16ab98000000000000000000000000000000000000000000000,14150330627352148)

def pool32_4 : List Key := [(4,9,true), (4,9,false), (4,11,true), (4,11,false), (5,5,false), (5,6,false), (5,7,false), (5,9,false), (5,10,true), (5,11,false), (7,7,false), (7,11,false)]
def amount32_4 : ℤ × ℕ := (0x58340ecb97ffffe8ae52a3b1e80000d94da62f89fffff9743db79cbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff645c7d9a97fffff472d484cbac00001a2a048d7400000e188389fd2fffff78ee732899000021a3ea828c7fffffd2f34f02c6fffff877123b85500000000000000000001094aeeb61cfffffbc7b16b3f67fffffffffffffffffffffffffffffffffffffffffffffffffdb0b2e94a200000e596cedcfeffffffffffffffffffffe6eb1add81800006801bb7315fffffd55affb9430000000000000000000001e3c1b4b67ffff8b22ce279a7ffffdfce501f248000011dd08d502fffffee602f61f57fffffffffffffffffffffffffffffffffeb75cad5f9dffffff45df7eee67ffffe43875a7d8ffffca2943bbf797ffff11bbeab08afffffed670e0e7affffeceda6f3cea000024ce1454aba7ffff40c48009a6000006a84bc6968ffffd925b4c43cfffffff54e1a4e92ffffff11c92fe287ffffd251b1f8b2fffff75105679b2000004fc810db15000005bc416f0f78000108d7176f207ffffc71b7d3acf7ffffa677aaee79ffffffffffffffffffff3ceadb04af000000000000000000000000000000000000000000000000000765346cdc00002e687a5ebb800000c2b709eb40000000000000000000011969fb49120000013512311da7ffff9b1f10db86000015b94b13bc30000008243495420000023c0c9d47bfffffeab68504fcffffe3522bd84fe800014ff23ace73ffffe6ff3cef0aeffffffffffffffffffff98f539a989fffffd24f39a2c3fffffcf096333cb8000008db8b7a318000006152d7cc20000001c5ac5bf27fffff0ebf161cc0000006b5f1089f8000006dbb44cf4000000780495b2affffe0d0471bcb880000125e7b8fc00000017496b08aafffffad5d21fdf7000007dd41fb9e800000066077e41d800014ad9e7b9da8000019d020866affffff45fd3461cfffffb0e2ae22bd0000044bda400fb80000d75596d9e90000086408b278ffffffff82c321e40000001474c1cbc80000000000000000001755fe0edf0fffffafa94b8f12fffffe8bdecca59fffffee378862f3fffffdb23536016000006e047ac4057ffffffffffffffffffffffffffffffffff39eb3f628d800000000000000000000000000000000000a0a8e509b0000000000000000000001486f7dd67ffff8758e84a978000016a1e66e770000010701095ce000002bceb119a7ffffde39c1c72c3ffffeae795a9ddf000007d2b82d7c3ffffdfc2e78d484fffffad6942f50a00000c52aee4b31000012abb17855e00000000000000000000cbca0d799b7ffff9d3c7bafa68000000000000000000000000000000000036116ea512800012fabad1612fffff2488f773ecfffffdc600f3a9480000f9270e4db800005cd2109aced0000212f4b059bc7fffea7efff712cffffeacf53903df000000000000000000020941a4411c00001da676475d2fffff4d30dc77cd00001ef91279a28fffff7df37f35f2ffffea5fdeddbc4ffffe934242763dfffff5c73fc4b560000000000000000000000000000000000000000000000000000000000000000250b5a7023f0000000000000000000092574b1609400079d95d4c6a300001629c7b9d9d00000a6ac3119eb00000fec3e50e9a80000769511ffbfffffffffffffffffffffe9e0c7d28a80000cd50ea0e1f80005e8bbf60a578000049666529c10000178ad9d8e7f80001d3bb74d4660000038b716cac23ffff85d6926005fffffff7aee23a9fffff62b3b7df4c00000722f7d4e88fffffc1d30674827ffff232dec153100000bcddf5f9838000069386bc7b800001709089ade7fffffe057ebc309ffffddf9dc8caf1fffff9e1fb34738ffffddd3477e6c5ffffbee0becb189ffffd8b925f85e180000ac94558733fffffd3230d75fcffffc63b0850d097ffff6d3fae74defffff32a35e175800000e474c66ac7000005f913f23bbffffe6b5b9081d0fffff8fcbef68a300000169857cf7bfffffd7386544f9000013991971b17000001594c20bf8ffffe2fbf71188c800025111489c4f80001f3f6480d3c00000becc39d15180006dd232b81f1000004c0626b7e5fffff382cfb850d0000090642102f18000019812f4fefffffe323ce424dbfffff845c3a9f7bfffff247868aa87fffffc3bf77e61000000134cb329e57ffff2a4800ad207ffffffffffffffffffd1ca4d882d70000000000000000000a307f4d79f600000f9cde15aac80000dc5c6562487fffee103fe62a9000000ff8fdeb1cfffffbb9b383b51000000000000000000000000000000000008adee12b9300001502c1af7d3000043f767841d300001545a41b0ec00000000000000000000ac08bd2223000049639ac42b980002e24fec73f9fffff350fc6365ffffffa38cbf4c1a7ffff59990fd26dfffffa16c7cc66b0000152e563ea5a7ffff747ddd4c587fffe4e3d07d3dbffffffdd3dd9f26000018d52fc0abf8000117d4d4b049fffff1b319e6cbd00005c926bc735e80002f083e3e9c3fffff0255a0962400000d2803c6fee0000158c11e70aafffff9037f0b329ffffe00ea3bfbbc0000000f4a1c7b5000003febb62cb97fffe406bdaaba60000007e6af5176000008ef1e94aba800007f81b8e5f0ffffffa5290f489fffffefbf94b451000024632dcaaa4fffffbf66d4cdd6fffff545a28d3a700004cff4e8f82cffffe6a16e39a0600000c882dd06f9c000085bde534a37ffff9565135f06000003bf84a894380000999ad0610980000123cefa5d6800004177aeab95ffffed42897d1a8000000000000000000003c1aec63530000000000000000000290e6726184000026ba10735a0000002a17a53c9b7ffffffffffffffffffee375701f317ffff2c52a8389600000bac30bfd9b7fffff9169bbe25ffffff4e1458fb1000001c6d6b82efffffff93ac3de227fffff9c96ecea77fffe9bd749838b7fffeeac553bae77fffd7ddaef3d4c000024ec6f8d8f87ffff7f2a7134380000067166017cdffffde6f3f5e4ce00000b9c05e71aeffffe8dc1efda1d000016681ae267bfffff4315dc390cffffdbaac9deea300000105f6089a0000003347b1e2a9000020d45ff286e00000a06aafac98fffffc6b5f352d8ffffeeb7afb4d077fffeeb358d6d2980000b6a679834effffff70d1156c280003856dfc8655fffff774eb8057cffffb6aaba8a793fffff363560d635fffff782c4c307e00001cc0ad2b5b5fffff6e39a75322ffffeb72cafaf167fffdddaf4086d6800016de6f4b5af000018235f28f5fffffbb0d1332a79ffffecaa67699fe0000283c578f3b4800013f249a5b97fffff48951e97ad000000000000000000000000000000000002efe7c21bbfffffffffffffffffffffffffffffffffffffffffffffffffe0be1898327fffffc75bfcc5efffffe4593f20175ffffe76f225b53bffffcdf4b3f9a29ffffe2d7b79785400000ad5e334684000000c36a95c0e0000106fa3d2bc9ffff58c6a0c1b8e7fffa9ab725bd01ffffee8f836226dfffff64c68efbd0ffffb59bbc937d3ffffe0da64dfb9affffe6054bb2df3fffff9728cded5fffffe5ca35783e4fffff3c058f28dd7ffff8d0125b0af000000000000000000012b19fd3f9f7fffffffffffffffffffffffffffffffffffffffffffffffff3c8e120ff5fffffe66325ebdf00000000000000000001b430b1451bffffffffffffffffffff93e6e654d2000010b2d431638fffffc89a56383c7fffffffffffffffffff77c83c3129ffffd3c25eb771e000007c5068433fffffd68d6bcd838ffffe32d994b2657fffe5581409f3500000000000000000001f0bba82bd800000000000000000000a4c087c77a00000000000000000000000000000000000304ce034e9fffff836307fb5cffffed221ac43b3ffffe4cf7354a4bffffe6eb59591dafffff696b82a9ec00000000000000000000359732395c000002e5bbe9dd7ffffe9b4ccf886b7fffcd9a5b3ae59fffff87f0a65df37ffffde32e78124fffff805146bcbdffffed1d46951427ffffa3e8a769e0000013966b1f9c6fffff646d88316e000006708b9d3f200001241e408ee7fffffba3d46a631fffffffffffffffffffffffffffffffffff37cb9c2b4dfffff4a8fd1e83c000007a22487fec000000000000000000003dd7d567bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,23333429080106000)

def pool32 : List Key := (List.append pool32_0 (List.append pool32_1 (List.append pool32_2 (List.append pool32_3 pool32_4))))

def total : ℤ × ℕ := packAdd (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 (value4))))) (packAdd amount32_0 (packAdd amount32_1 (packAdd amount32_2 (packAdd amount32_3 (amount32_4)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 60 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma small_case : Solves belowNinety := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk32 : keyOK pc32 pg32 pz32 = true := by decide +kernel
  have hg32 : gramOK pg32 pz32 = true := by decide +kernel
  have hd32 : pd32.all (checkAct 32 pc32 pg32.size pz32) = true := by decide +kernel
  have he32 : (pool32.flatMap (orbitKeys pd32)).Perm (keyList pc32) := by decide +kernel
  have ho32 : pool32.all (orbitOK pd32) = true := by decide +kernel
  have hf32 : pool32.all (fits 32 pc32 pp32) = true := by decide +kernel
  have proof32_0 : flagPack 60 cj7 cj8 pc32 pp32 pg32 pd32 pool32_0 = amount32_0 := by decide +kernel
  have proof32_1 : flagPack 60 cj7 cj8 pc32 pp32 pg32 pd32 pool32_1 = amount32_1 := by decide +kernel
  have proof32_2 : flagPack 60 cj7 cj8 pc32 pp32 pg32 pd32 pool32_2 = amount32_2 := by decide +kernel
  have proof32_3 : flagPack 60 cj7 cj8 pc32 pp32 pg32 pd32 pool32_3 = amount32_3 := by decide +kernel
  have proof32_4 : flagPack 60 cj7 cj8 pc32 pp32 pg32 pd32 pool32_4 = amount32_4 := by decide +kernel
  have verified0 : partialPack 60 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 60 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 60 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 60 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 60 cj7 cj8 group4 = value4 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 verified4))))
  have a := simple_cert h₇ h₈ hi h
  have b := pair_cert (gate := belowNinety) h₇ h₈ hi 32 hk32 hg32 hd32 he32 ho32 hf32 (combine_flags proof32_0 (combine_flags proof32_1 (combine_flags proof32_2 (combine_flags proof32_3 proof32_4))))
  exact conclude ccover8 (a.add b) total_checked

end BelowNinety


lemma narrow : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → edges G ≤ 178 → ∃ c, loss G c ≤ 50 :=
  low_cut BelowNinety.small_case

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro G tf _ _ _ _ _ _ _ hi
  have bound : E23Certificate.edges G ≤ 178 := by
    unfold E23Certificate.edges
    exact_mod_cast hi
  obtain ⟨c, hc⟩ := E23Certificate.narrow G tf bound
  unfold E23Certificate.loss at hc
  refine ⟨c, ?_⟩
  exact_mod_cast hc
