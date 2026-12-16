import OMAStatements.S_oeis_a253202

namespace OMA.SC

def Good (a b : ℕ) := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a+b=p*q
def Trail (l : List ℕ) (a b : ℕ) := l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain Good
def Path (n a b : ℕ) := ∃ l : List ℕ, l.Perm (List.range' 1 (2*n)) ∧ Trail l a b

def grow (e : ℕ → ℕ → Bool) (b : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_,_ => []
  | _+1,_,[],_ => []
  | k+1,s,x::xs,l =>
    let s := (s*48271+7)%2147483647
    let o := l.filter (e x)
    if l.isEmpty && e x b then (b::x::xs).reverse else if !o.isEmpty then
      let y := o[s%o.length]!
      grow e b k s (y::x::xs) (l.erase y)
    else
      let o := (xs.drop 1).filter (e x)
      if o.isEmpty then [] else
      let h := xs.takeWhile (· != o[s%o.length]!)
      grow e b k s ((x::h).reverse ++ xs.drop h.length) l

def search (e : ℕ → ℕ → Bool) (l : List ℕ) (a b : ℕ) := (((List.range 8).findSome? fun s => let w := grow e b 5000 (s+478) [a] ((l.erase a).erase b); if w.isEmpty then none else some w)).getD []
def pack (l : List ℕ) := l.foldr (fun a b => a + 256*b) 0
def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,v => v%256 :: unpack k (v/256)
def sp (n : ℕ) := decide ((n/n.minFac).Prime)
def small (n q : ℕ) := search (fun a b => sp (a+b)) (List.range' 1 (2*n)) (2*q) q
def table : Array (Array ℕ) := eval% (List.range 72 |>.map (fun n => ((List.range (n+1)).map fun q => if 3<n ∧ n/2<q ∧ q.Prime then pack (small n q) else 0).toArray) |>.toArray)
def mask : ℕ := eval% ((List.range 290).foldr (fun a m => (sp a).toNat + 2*m) 0)
def smallcond (n q : ℕ) :=
  let l := unpack (2*n) (table[n]!)[q]!
  l.Perm (List.range' 1 (2*n)) ∧ l.head? = some (2*q) ∧ l.getLast? = some q ∧ l.IsChain (fun a b => mask.testBit (a+b) = true)
instance (n q : ℕ) : Decidable (smallcond n q) := by unfold smallcond; infer_instance
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma smalltest : ∀ n : Fin 72, ∀ q : Fin 72, 3<n.val → n.val/2<q.val → q.val≤n.val → q.val.Prime → smallcond n.val q.val := by decide +kernel

def fac : Array ℕ := eval% ((List.range 290).map Nat.minFac).toArray
lemma maskgood (k : ℕ) (h : mask.testBit k = true) : ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ k=p*q := by
  by_cases hlow : k < 290
  · have ht : ∀ i : Fin 290, mask.testBit i.val = true → let p := fac[i.val]!; p.Prime ∧ (i.val/p).Prime ∧ i.val=p*(i.val/p) := by decide +kernel
    exact ⟨_,_,ht ⟨k,hlow⟩ h⟩
  · have hlt : mask < 2^k := lt_of_lt_of_le (by decide : mask < 2^290) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt] at h
lemma base {n q : ℕ} (h : n<72) (hn : 3<n) (hq : q.Prime) (hlo : n/2 < q) (hhi : q ≤ n) : Path n (2*q) q := by
  obtain ⟨hp,hh,he,hc⟩ := smalltest ⟨n,h⟩ ⟨q,by omega⟩ hn hlo hhi hq
  exact ⟨_,hp,hh,he,hc.imp fun a b e => maskgood (a+b) e⟩

def coeff (c x : ℕ) := (if x%2=0 then 4 else c-4)+2*(x/2)
def cell (t c i j : ℕ) (add : Bool) : ℕ := Id.run do
  let endv := 2*t
  let sz := if add then endv+3 else endv
  let v (x : ℕ) := if x < endv then coeff c x else if x=endv then 2 else 1
  let e (x y : ℕ) := if x=endv+2 then decide (endv ≤ y) else if y=endv+2 then decide (endv ≤ x) else decide (x%2≠y%2 ∧ (v x+v y).Prime)
  let l := search e (List.range sz) (2*i) (2*j+1)
  return 2*pack (l.filter (· ≤ endv)) + (decide (l.idxOf endv < l.idxOf (endv+1))).toNat

def col (u : ℕ) := ([5,7,9,11,7,9] : List ℕ)[u]!
def rows (t u i : ℕ) : ℕ := ((List.range t).map fun j => if i ≤ 2*j+3 ∧ 2*j ≤ i+2 then cell t (col u) i j (decide (4≤u)) else 0).foldr (fun a b => a+b*(1 <<< 400)) 0
set_option maxRecDepth 12000 in
def TBL : Array (Array (Array ℕ)) := eval% (((List.range' 11 12).map fun t => ((List.range 6).map fun u => ((List.range t).map (rows t u)).toArray).toArray).toArray)
def primeBits : ℕ := eval% ((List.range 128).foldr (fun a b => (decide a.Prime).toNat + 2*b) 0)
def coeff' (t c x : ℕ) (b : Bool) := if x=2*t then (if b then 2 else 1) else coeff c x
def rowOK (t c i j : ℕ) (s d : Bool) (l : List ℕ) := l.Perm (List.range (2*t+s.toNat)) ∧ l.head? = some (2*i) ∧ l.getLast? = some (2*j+1) ∧ l.IsChain (fun x y => primeBits.testBit (coeff' t c x (!d) + coeff' t c y d) = true ∧ (x<2*t ∧ y<2*t → x%2≠y%2))
instance (t c i j : ℕ) (s d : Bool) (l : List ℕ) : Decidable (rowOK t c i j s d l) := by unfold rowOK; infer_instance
def OK (v u i j : ℕ) :=
  let t := v+11
  let s := decide (4≤u)
  let cellv := (((TBL[v]!)[u]!)[i]! >>> (400*j)) % (1 <<< 400)
  i ≤ 2*j+3 → 2*j ≤ i+2 → rowOK t (col u) i j s (decide (cellv%2=1)) (unpack (2*t+s.toNat) (cellv/2))
instance (v u i j : ℕ) : Decidable (OK v u i j) := by unfold OK; infer_instance
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
lemma R (v : Fin 12) : ∀ u : Fin 6, ∀ i j : Fin (v.val+11), OK v u i j := by fin_cases v <;> decide +kernel

def RowStmt := ∀ t c i j : ℕ, ∀ s : Bool, 11 ≤ t → t ≤ 22 → i<t → j<t → i ≤ 2*j+3 → 2*j ≤ i+2 → (if s then c=7 ∨ c=9 else c=5 ∨ c=7 ∨ c=9 ∨ c=11) → ∃ d : Bool, ∃ l : List ℕ, l.Perm (List.range (2*t+s.toNat)) ∧ l.head? = some (2*i) ∧ l.getLast? = some (2*j+1) ∧ l.IsChain (fun x y => (coeff' t c x (!d) + coeff' t c y d).Prime ∧ (x<2*t ∧ y<2*t → x%2≠y%2))
lemma pcheck (x : ℕ) (hx : primeBits.testBit x = true) : x.Prime := by
  by_cases h : x<128
  · exact (by decide : ∀ n : Fin 128, primeBits.testBit n.val = true → n.val.Prime) ⟨x,h⟩ hx
  · have hlt : primeBits < 2^x := lt_of_lt_of_le (by decide : primeBits < 2^128) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt] at hx
lemma rowStmt : RowStmt := by
  intro t c i j s ht ht' hi hj hi' hj' hc
  obtain ⟨v,rfl⟩ : ∃ v : Fin 12, t=v.val+11 := ⟨⟨t-11,by omega⟩,by dsimp; omega⟩
  obtain ⟨u,rfl,rfl⟩ : ∃ u : Fin 6, s=decide (4≤u.val) ∧ c=col u.val := by
    cases s <;> simp at hc
    · rcases hc with rfl|rfl|rfl|rfl <;> first | exact ⟨0,rfl,rfl⟩ | exact ⟨1,rfl,rfl⟩ | exact ⟨2,rfl,rfl⟩ | exact ⟨3,rfl,rfl⟩
    · rcases hc with rfl|rfl <;> first | exact ⟨4,rfl,rfl⟩ | exact ⟨5,rfl,rfl⟩
  obtain ⟨hp,hh,he,hr⟩ := R v u ⟨i,hi⟩ ⟨j,hj⟩ hi' hj'
  exact ⟨_,_,hp,hh,he,hr.imp fun x y xy => ⟨pcheck _ xy.1,xy.2⟩⟩

lemma expand {α : Type} (l : List α) (f : α → List ℕ) (a b : α → ℕ) (x y : α) (hx : l.head?=some x) (hy : l.getLast?=some y) (hf : ∀ i ∈ l, Trail (f i) (a i) (b i)) (hc : l.IsChain fun i j => Good (b i) (a j)) : Trail (l.flatMap f) (a x) (b y) := by
  have ne (i) (hi : i ∈ l) : f i ≠ [] := fun h => by simpa [h] using (hf i hi).1
  refine ⟨?_, ?_, ?_⟩
  · cases l with
    | nil => simp at hx
    | cons z zs => simp at hx; subst x; simp [List.head?_append,(hf z (by simp)).1]
  · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hy
    simp [List.getLast?_append,(hf y (by simp)).2.1]
  · rw [List.flatMap_def]
    apply (List.isChain_flatten (by simpa using ne)).mpr
    refine ⟨?_, (List.isChain_map f).mpr ?_⟩
    · simpa using fun i h => (hf i h).2.2
    · apply List.IsChain.imp_of_mem_tail_imp _ hc
      intro i j hi hj hij u hu v hv
      rw [(hf i hi).2.1] at hu
      rw [(hf j (List.mem_of_mem_tail hj)).1] at hv
      cases hu; cases hv; exact hij

def lab (p E O x : ℕ) := (if x%2=0 then E else O)+2*p*(x/2)
def endv (p E O t x : ℕ) (d : Bool) := if x=2*t then (if d then 2*p else p) else lab p E O x
lemma realRow {p r t E O i j : ℕ} (hp : p.Prime) (hr : p≤r) (hr' : r<2*p) (ht : 11 ≤ t) (ht' : t≤22) (he : 2*r<E ∧ E≤2*r+2*p) (ho : 2*r<O ∧ O≤2*r+2*p) (hodd : (E+O)%2=1) (hd : p ∣ E+O) (hi : i<t) (hj : j<t) (hl : i ≤ 2*j+3 ∧ 2*j ≤ i+2) (base : Path r (2*p) p) : ∃ w : List ℕ, w.Perm (((List.range (2*t)).map (lab p E O)) ++ (if E=4*p then List.range' 1 (2*r) else [])) ∧ Trail w (E+2*p*i) (O+2*p*j) := by
  obtain ⟨c,hc⟩ := hd
  have cp : 4 < c ∧ c < 12 := by constructor <;> apply (Nat.mul_lt_mul_left hp.pos).mp <;> omega
  have od : c%2=1 := by
    rw [hc,Nat.mul_mod] at hodd
    by_contra h; have h0 : c%2=0 := by omega
    rw [h0,Nat.mul_zero] at hodd; contradiction
  let s := decide (E=4*p)
  have spec : (if s then c=7 ∨ c=9 else c=5 ∨ c=7 ∨ c=9 ∨ c=11) := by
    by_cases h : E=4*p
    · have cp' : 6<c ∧ c<10 := by constructor <;> apply (Nat.mul_lt_mul_left hp.pos).mp <;> omega
      simp [s,h]; omega
    · simp [s,h]; omega
  obtain ⟨d,l,perm,hh,he',chain⟩ := rowStmt t c i j s ht ht' hi hj hl.1 hl.2 spec
  obtain ⟨w,wp,wh,wl,wc⟩ := base
  let W := if d then w else w.reverse
  have Wp : W.Perm (List.range' 1 (2*r)) := by cases d <;> simp_all [W]
  have Wt : Trail W (if d then 2*p else p) (if !d then 2*p else p) := by
    cases d <;> simp [W,Trail,wh,wl,wc,List.isChain_reverse,List.head?_reverse,List.getLast?_reverse]
    exact wc.imp fun a b h => by simpa [Good,add_comm] using h
  let f (x : ℕ) := if x=2*t then W else [lab p E O x]
  have fr : (List.range (2*t)).flatMap f = (List.range (2*t)).map (lab p E O) := by
    rw [List.map_eq_flatMap]; apply List.flatMap_congr
    intro x hx; have := List.mem_range.mp hx; simp [f,show x≠2*t by omega]
  refine ⟨l.flatMap f, ?_, ?_⟩
  · apply (perm.flatMap_right f).trans
    by_cases hs : E=4*p
    · have hs' : s=true := by simp [s,hs]
      simp only [hs',Bool.toNat_true,List.range_succ,List.flatMap_append,List.flatMap_singleton,fr,if_pos hs]; simpa [f] using Wp.append_left ((List.range (2*t)).map (lab p E O))
    · simp [s,hs,fr]
  · have hfm x (hx : x ∈ l) : Trail (f x) (endv p E O t x d) (endv p E O t x (!d)) := by
      by_cases h : x=2*t
      · simpa [f,endv,h] using Wt
      · simp [f,endv,h,Trail]
    have hchain : l.IsChain fun x y => Good (endv p E O t x (!d)) (endv p E O t y d) := by
      apply chain.imp_of_mem_imp
      intro x y hx hy hxy
      refine ⟨p,_,hp,hxy.1,?_⟩
      have hc4 : c-4+4=c := by omega
      by_cases hs : E=4*p
      · have hn : O = p*(c-4) := by nlinarith
        have eq (z : ℕ) (b : Bool) : endv p E O t z b = p * coeff' t c z b := by
          dsimp [endv,coeff',lab,coeff]; split_ifs <;> simp_all <;> ring
        rw [eq,eq,Nat.mul_add]
      · have hx' := List.mem_range.mp (perm.mem_iff.mp hx)
        have hy' := List.mem_range.mp (perm.mem_iff.mp hy)
        simp [s,hs] at hx' hy'
        have H := hxy.2 ⟨hx',hy'⟩
        simp only [endv,coeff',ne_of_lt hx',ne_of_lt hy',if_false,coeff,lab]
        split_ifs <;> first | omega | nlinarith
    have H := expand l f (fun x => endv p E O t x d) (fun x => endv p E O t x (!d)) _ _ hh he' hfm hchain
    simpa [endv,lab,show 2*i≠2*t by omega,show 2*j+1≠2*t by omega,show (2*j+1)/2=j by omega] using H

structure Grid (n q p r t : ℕ) where
  e : Fin p ≃ Fin p
  o : Fin p ≃ Fin p
  i : Fin p → ℕ
  j : Fin p → ℕ
  ilt : ∀ k, i k < t
  jlt : ∀ k, j k < t
  close : ∀ k, i k ≤ 2*j k+3 ∧ 2*j k ≤ i k+2
  divs : ∀ k, p ∣ 2*(r+1+(e k).val) + (2*(r+1+(o k).val)-1)
  beginAt : ∀ k : Fin p, k.val=0 → 2*(r+1+(e k).val)+2*p*i k = 2*q
  endAt : ∀ k : Fin p, k.val+1=p → 2*(r+1+(o k).val)-1+2*p*j k = q
  joinAt : ∀ k h : Fin p, h.val=k.val+1 → (2*(r+1+(o k).val)-1+2*p*j k) + (2*(r+1+(e h).val)+2*p*i h) = 3*q

lemma orbit {p q : ℕ} (hp : p.Prime) (h3 : 3<p) (hq : q.Prime) (hpq : p<q) : ∃ g : ℕ → ℕ, (∀ k, g k<p) ∧ g 0=0 ∧ g p=0 ∧ (∀ k, (q - g k + (q+1)/2 + g (k+1))*2 ≡ 1 [MOD p]) ∧ Function.Injective (fun k : Fin p => g k) ∧ Function.Injective (fun k : Fin p => g (k+1 : ℕ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have qne : (q : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => (hq.eq_one_or_self_of_dvd p h).elim (by omega) (by omega)
  have nz (m : ℕ) (hm : 0 < m) (hm' : m<p) : (m : ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; intro h; have := Nat.le_of_dvd hm h; omega
  have three : (3 : ZMod p) ≠ 0 := nz 3 (by decide) h3
  have two : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
  let D := -(3*(q : ZMod p))/2
  have hd : D ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero three qne)) two
  let G (k : ℕ) := (k : ZMod p)*D
  let g (k : ℕ) := (G k).val
  have gb (k : ℕ) : g k < p := ZMod.val_lt _
  have gc (k : ℕ) : (g k : ZMod p) = G k := ZMod.natCast_zmod_val _
  have inj (k h : Fin p) (he : (k.val : ZMod p) = (h.val : ZMod p)) : k=h := by
    apply Fin.ext; simpa [ZMod.val_natCast,Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt h.isLt] using congrArg ZMod.val he
  refine ⟨g,gb,by simp [g,G],by simp [g,G],?_,?_,?_⟩
  · intro k
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast [Nat.cast_sub (by have := gb k; omega : g k ≤ q)]
    simp only [gc,G,Nat.cast_add,Nat.cast_one]
    have ho := hq.eq_two_or_odd.resolve_left (by omega)
    have ho' : 2*((q+1)/2)=q+1 := by omega
    have z := congrArg (fun x : ℕ => (x : ZMod p)) ho'
    push_cast at z
    have hD : 2*D = -3*(q : ZMod p) := by dsimp [D]; field_simp
    linear_combination z + hD
  · intro k h he; apply inj k h; apply mul_right_cancel₀ hd; exact (ZMod.val_injective p) he
  · intro k h he; apply inj k h; have eq := mul_right_cancel₀ hd ((ZMod.val_injective p) he : (k.val+1 : ℕ)*D=(h.val+1 : ℕ)*D); push_cast at eq; linear_combination eq

lemma closeness {r p a b i j u v q f g : ℕ} (hr : p≤r) (hr' : r<2*p) (hp : 0<p) (ha : a<p) (hb : b<p) (hf : f<p) (hg : g<p) (hu : u+f=q) (hv : v=(q+1)/2+g) (hodd : 2*((q+1)/2)=q+1) (ri : r+1+a+p*i=u) (rj : r+1+b+p*j=v) : i ≤ 2*j+3 ∧ 2*j ≤ i+2 := by
  constructor <;> apply Nat.le_of_lt_succ <;> apply (Nat.mul_lt_mul_left hp).mp <;> nlinarith

lemma grid {n q p r t : ℕ} (hn : n=r+p*t) (hpt : 11≤t) (hr : p≤r) (hr' : r<2*p) (hp : Nat.Prime p) (hp3 : 3<p) (hq : Nat.Prime q) (hq1 : n/2<q) (hq2 : q≤n) : Nonempty (Grid n q p r t) := by
  have ht := Nat.mul_le_mul_left p hpt
  have hqp : p < q := by omega
  obtain ⟨g,gb,g0,gp,gm,gi,gs⟩ := orbit hp hp3 hq hqp
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hhalf : 2*((q+1)/2)=q+1 := by omega
  let u (k : ℕ) := q-g k
  let v (k : ℕ) := (q+1)/2+g (k+1)
  have hu k : u k + g k=q := by dsimp [u]; have := gb k; omega
  have ub (k : ℕ) : r < u k ∧ u k ≤ n := by dsimp [u]; have := gb k; omega
  have vb (k : ℕ) : r < v k ∧ v k ≤ n := by dsimp [v]; have := gb (k+1); omega
  let off (x : ℕ) : Fin p := ⟨(x-(r+1))%p, Nat.mod_lt _ hp.pos⟩
  let idx (x : ℕ) := (x-(r+1))/p
  have rep (x : ℕ) (hx : r<x) : r+1+(off x).val+p*idx x = x := by dsimp [off,idx]; have := Nat.mod_add_div (x-(r+1)) p; omega
  have lt (x : ℕ) (hx : r<x) (hx' : x≤n) : idx x<t := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [Nat.mul_comm]; omega)
  have uniq (x y) (hx : r<x) (hy : r<y) (h1 : x<y+p) (h2 : y<x+p) (eq : off x=off y) : x=y := by
    have a := rep x hx; rw [eq] at a; have b := rep y hy
    rcases lt_trichotomy (idx x) (idx y) with h|h|h
    · have hh := Nat.mul_le_mul_left p (show idx x+1 ≤ idx y by omega); rw [Nat.mul_succ] at hh; omega
    · rw [h] at a; omega
    · have hh := Nat.mul_le_mul_left p (show idx y+1 ≤ idx x by omega); rw [Nat.mul_succ] at hh; omega
  have ei : Function.Injective (fun k : Fin p => off (u k)) := by
    intro k h eq
    have := hu k.val; have := hu h.val; have := gb k.val; have := gb h.val
    have H := uniq _ _ (ub k).1 (ub h).1 (by omega) (by omega) eq
    apply gi; change g k=g h; omega
  have oi : Function.Injective (fun k : Fin p => off (v k)) := by
    intro k h eq
    have := gb (k.val+1); have := gb (h.val+1)
    have H := uniq _ _ (vb k).1 (vb h).1 (by dsimp [v]; omega) (by dsimp [v]; omega) eq
    apply gs; dsimp [v] at H ⊢; omega
  have ri k := rep (u k) (ub k).1
  have rj k := rep (v k) (vb k).1
  refine ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ei),Equiv.ofBijective _ (Finite.injective_iff_bijective.mp oi),fun k => idx (u k),fun k => idx (v k),fun k => lt _ (ub _).1 (ub _).2,fun k => lt _ (vb _).1 (vb _).2,?_,?_,?_,?_,?_⟩⟩
  · intro k; exact closeness hr hr' hp.pos (off (u k)).isLt (off (v k)).isLt (gb _) (gb _) (hu k.val) rfl hhalf (ri k.val) (rj k.val)
  · intro k
    have hm : (u k+v k)*2 ≡ 1 [MOD p] := by simpa [u,v,Nat.add_assoc] using gm k.val
    have hz := (ZMod.natCast_eq_natCast_iff ..).mpr hm
    have ze := congrArg (fun x : ℕ => (x : ZMod p)) (ri k.val)
    have zo := congrArg (fun x : ℕ => (x : ZMod p)) (rj k.val)
    change p ∣ 2*(r+1+(off (u k)).val)+(2*(r+1+(off (v k)).val)-1)
    rw [← ZMod.natCast_eq_zero_iff]; push_cast [Nat.cast_sub (by omega : 1≤2*(r+1+(off (v k)).val))] at *
    simp only [ZMod.natCast_self, zero_mul, add_zero] at ze zo
    linear_combination hz + 2*ze + 2*zo
  · intro k hk
    change 2*(r+1+(off (u k)).val)+2*p*idx (u k)=2*q
    have hv : u k=q := by simp [u,hk,g0]
    nlinarith [ri k.val]
  · intro k hk
    change 2*(r+1+(off (v k)).val)-1+2*p*idx (v k)=q
    have hv : v k = (q+1)/2 := by simp [v,hk,gp]
    nlinarith [rj k.val, Nat.sub_add_cancel (by omega : 1≤2*(r+1+(off (v k)).val))]
  · intro k h eq
    have a := ri h.val; have b := rj k.val
    change 2*(r+1+(off (v k)).val)-1+2*p*idx (v k)+(2*(r+1+(off (u h)).val)+2*p*idx (u h))=3*q
    have hv : v k = (q+1)/2+g h := by simp [v,eq]
    nlinarith [hu h.val,Nat.sub_add_cancel (by omega : 1≤2*(r+1+(off (v k)).val))]

lemma assemblePerm {p r n t : ℕ} (hp : 0<p) (hr : p≤r) (hr' : r<2*p) (hn : n=r+p*t) (e o : Fin p ≃ Fin p) (w : Fin p → List ℕ)
    (hw : ∀ k, let E := 2*(r+1+(e k).val); let O := 2*(r+1+(o k).val)-1; (w k).Perm (((List.range (2*t)).map (lab p E O)) ++ (if E=4*p then List.range' 1 (2*r) else []))) : ((List.finRange p).flatMap w).Perm (List.range' 1 (2*n)) := by
  let q0 : Fin p := ⟨2*p-r-1,by omega⟩
  let k0 := e.symm q0
  have root (k : Fin p) : 2*(r+1+(e k).val) = 4*p ↔ k=k0 := by
    change _ ↔ k=e.symm q0
    rw [Equiv.eq_symm_apply, Fin.ext_iff]; dsimp [q0]; omega
  have leng (k : Fin p) : (w k).length = 2*t + (if k=k0 then 2*r else 0) := by
    have h := (hw k).length_eq
    by_cases h' : k=k0 <;> simpa [root,h'] using h
  apply List.Perm.symm
  refine ((List.nodup_range' ..).subperm ?_).perm_of_length_le ?_
  · intro x hx
    have hx' : 0<x ∧ x≤2*n := by obtain ⟨z,hz,e⟩ := List.mem_range'.mp hx; omega
    by_cases hsm : x≤2*r
    · apply List.mem_flatMap_of_mem (List.mem_finRange k0)
      apply (hw k0).mem_iff.mpr
      apply List.mem_append_right
      simp only [(root k0).mpr rfl,if_true]; exact List.mem_range'.mpr ⟨x-1,by omega,by omega⟩
    · let a := (x+1)/2
      let v : Fin p := ⟨(a-(r+1))%p,Nat.mod_lt _ hp⟩
      let j := (a-(r+1))/p
      have ha : r<a ∧ a≤n := by dsimp [a]; omega
      have hj : j<t := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
      have hrep : r+1+v.val+p*j=a := by dsimp [v,j]; have := Nat.mod_add_div (a-(r+1)) p; omega
      by_cases parity : x%2=0
      · apply List.mem_flatMap_of_mem (List.mem_finRange (e.symm v)); apply (hw _).mem_iff.mpr
        apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨2*j,List.mem_range.mpr (by omega),?_⟩
        simp [lab]; have : 2*a=x := by dsimp [a]; omega
        nlinarith
      · apply List.mem_flatMap_of_mem (List.mem_finRange (o.symm v)); apply (hw _).mem_iff.mpr
        apply List.mem_append_left; apply List.mem_map.mpr; refine ⟨2*j+1,List.mem_range.mpr (by omega),?_⟩
        simp [lab,show (2*j+1)/2=j by omega]; have : 2*a=x+1 := by dsimp [a]; omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2*(r+1+v.val))]
  · simp only [List.length_flatMap,List.length_range']
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    simp [leng,Finset.sum_add_distrib]; nlinarith

lemma chainRange {p q : ℕ} (hp : 0<p) (hq : q.Prime) (w : Fin p → List ℕ) (A B : Fin p → ℕ) (wt : ∀ k, Trail (w k) (A k) (B k)) (beg : ∀ k : Fin p, k.val=0 → A k=2*q) (fin : ∀ k : Fin p, k.val+1=p → B k=q) (join : ∀ k h : Fin p, h.val=k.val+1 → B k+A h=3*q) : Trail ((List.finRange p).flatMap w) (2*q) q := by
  let x : Fin p := ⟨0,hp⟩
  let y : Fin p := ⟨p-1,by omega⟩
  rw [← beg x rfl,← fin y (by dsimp [y]; omega)]
  apply expand _ _ A B x y
  · simp [List.head?_eq_getElem?,x,hp]
  · simp [List.getLast?_eq_getElem?,y,show p-1<p by omega]
  · exact fun k _ => wt k
  · apply List.isChain_iff_getElem.mpr
    intro i h
    refine ⟨3,q,by decide,hq,join _ _ ?_⟩
    simp

lemma parameters (n : ℕ) (hn : 72 ≤ n) : ∃ p r t : ℕ, p.Prime ∧ 3 < p ∧ p ≤ r ∧ r < 2*p ∧ 11 ≤ t ∧ t ≤ 22 ∧ n = r+p*t := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/24) (by omega)
  have hb : 12*p ≤ n := by omega
  have hc : n < 24*p := by omega
  have he := Nat.mod_add_div n p
  refine ⟨p, p+n%p, n/p-1,hp, by omega, by omega, by have := Nat.mod_lt n (show 0 < p by omega); omega, ?_, ?_, ?_⟩
  · have := (Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr hb
    omega
  · have := (Nat.div_lt_iff_lt_mul (show 0 < p by omega)).mpr hc
    omega
  · rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.mod_lt n (show 0 < p by omega)
    omega

lemma allPaths (n : ℕ) : ∀ q : ℕ, 3<n → q.Prime → n/2<q → q≤n → Path n (2*q) q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hn hq hlo hhi
    by_cases h : n<72
    · exact base h hn hq hlo hhi
    obtain ⟨p,r,t,hp,h3,hr,hr',ht,ht',hs⟩ := parameters n (by omega)
    have hrec := ih r (by have := Nat.mul_pos hp.pos (show 0<t by omega); omega) p (by omega) hp (by omega) hr
    obtain ⟨g⟩ := grid hs ht hr hr' hp h3 hq hlo hhi
    let E (k : Fin p) := 2*(r+1+(g.e k).val)
    let O (k : Fin p) := 2*(r+1+(g.o k).val)-1
    have hall (k : Fin p) := realRow hp hr hr' ht ht' (E:=E k) (O:=O k) (by dsimp [E]; have := (g.e k).isLt; omega) (by dsimp [O]; have := (g.o k).isLt; omega) (by dsimp [E,O]; omega) (g.divs k) (g.ilt k) (g.jlt k) (g.close k) hrec
    choose w hw wt using hall
    exact ⟨_,assemblePerm hp.pos hr hr' hs g.e g.o w hw,chainRange hp.pos hq w _ _ wt g.beginAt g.endAt g.joinAt⟩

lemma path_to_circle {n a b : ℕ} (hn : n > 0) (h : Path n a b) (hg : Good b a) : ∃ σ : Equiv.Perm (Fin (2*n)), ∀ i, Good ((σ i).val+1) ((σ (finRotate (2*n) i)).val+1) := by
  obtain ⟨l,hperm,hhead,hlast,hchain⟩ := h
  have len : l.length = 2*n := by simpa using hperm.length_eq
  have hb (i : Fin (2*n)) : i.val < l.length := len.symm ▸ i.isLt
  have atval (k : ℕ) (h : k<l.length) : l[k]! = l[k] := getElem!_pos l k h
  have hmem (i : Fin (2*n)) : 1 ≤ l[i.val]! ∧ l[i.val]! < 1+2*n := by
    rw [atval _ (hb i)]
    obtain ⟨k,hk,he⟩ := List.mem_range'.mp (hperm.mem_iff.mp (List.getElem_mem (hb i)))
    omega
  let f (i : Fin (2*n)) : Fin (2*n) := ⟨l[i.val]! - 1, by have := hmem i; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hh := congrArg Fin.val hij
    change l[i.val]! - 1 = l[j.val]! - 1 at hh
    have hv : l[i.val]! = l[j.val]! := by have := hmem i; have := hmem j; omega
    have hd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_range' ..)
    rw [atval _ (hb i),atval _ (hb j)] at hv
    exact Fin.ext (hd.getElem_inj_iff.mp hv)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro i
  have hfval (j : Fin (2*n)) : (f j).val + 1 = l[j.val]! := by dsimp [f]; have := hmem j; omega
  change Good ((f i).val+1) ((f _).val+1)
  simp only [hfval]
  have rot {m : ℕ} (j : Fin m) : (finRotate m j).val = if j.val+1 < m then j.val+1 else 0 := by
    cases m with
    | zero => exact j.elim0
    | succ k => simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]; have := j.isLt; split <;> split <;> omega
  rw [rot]; split
  next hlt => rw [atval _ (hb i),atval _ (by omega)]; exact List.isChain_iff_getElem.mp hchain i.val (by omega)
  next hlt =>
    have hi : i.val = l.length-1 := by have := i.isLt; omega
    have hh : l[0]! = a := by simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0<l.length),atval _ (by omega : 0<l.length)] using hhead
    have hl : l[l.length-1]! = b := by simpa [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : l.length-1<l.length),atval _ (by omega : l.length-1<l.length)] using hlast
    rwa [hi,hl,hh]

lemma factors {a b : ℕ} (h : Good a b) : ArithmeticFunction.cardFactors (a+b) = 2 := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  rw [e,ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]

end OMA.SC

open OMA.SC in
theorem OMA.solution : type_of% @OMA.S_oeis_a253202.main := by
  intro n hn
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  obtain ⟨σ,hσ⟩ := path_to_circle (by omega) (allPaths n q hn hq hl (by omega)) ⟨3,q,by decide,hq,by omega⟩
  exact ⟨σ,fun i => factors (hσ i)⟩
