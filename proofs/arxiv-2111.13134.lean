import OMAStatements.S_arxiv_2111_13134
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_2111_13134
open SymbolicDynamics.FullShift Set

namespace KM

variable {m k : ℕ} {φ : Fin m → List (Fin m)} {x : ℤ → Fin m}

def Cell (x : ℤ → Fin m) (N : ℕ) (r : ℤ) : Set (ℤ → Fin m) :=
  closure {y | ∃ i : ℤ, i ≡ r [ZMOD (N : ℤ)] ∧ shift i x = y}

def Same (N : ℕ) (x y : ℤ → Fin m) : Prop :=
  ∀ t : ℤ, -(N : ℤ) ≤ t → t < 2 * (N : ℤ) → x t = y t

def Bounded (k : ℕ) (x : ℤ → Fin m) : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (r : ℤ) (u : Fin (B+1) → ℤ → Fin m),
    (∀ i, u i ∈ Cell x (k^n) r) → ∃ i j, i < j ∧ Same (k^n) (u i) (u j)

def Returns (x : ℤ → Fin m) : Prop :=
  ∀ y ∈ orbitClosure x, x ∈ orbitClosure y

def Separated (k : ℕ) (x : ℤ → Fin m) : Prop :=
  ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ ∀ (y : ℤ → Fin m) (a b : ℤ),
    y ∈ Cell x (k^j) a → y ∈ Cell x (k^j) b → a ≡ b [ZMOD (k^n : ℕ)]

variable {N M : ℕ} {a b : ℤ} {y : ℤ → Fin m}

lemma orig (x : ℤ → Fin m) (i : ℤ) : shift i x ∈ orbitClosure x :=
  subset_closure (mem_range_self i)

lemma inCell (x : ℤ → Fin m) (N : ℕ) (i : ℤ) : shift i x ∈ Cell x N i :=
  subset_closure ⟨i, Int.ModEq.refl _, rfl⟩

lemma cellSub (h : y ∈ Cell x N a) : y ∈ orbitClosure x := by
  apply closure_mono _ h
  rintro _ ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

lemma cellChange (hd : (M : ℤ) ∣ N) (he : a ≡ b [ZMOD (M : ℤ)]) :
    Cell x N a ⊆ Cell x M b := by
  apply closure_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, (hi.of_dvd hd).trans he, rfl⟩

lemma cellShift (h : y ∈ Cell x N a) (j : ℤ) : shift j y ∈ Cell x N (a+j) := by
  refine MapsTo.closure (f := shift j) ?_ (continuous_shift j) h
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i+j, hi.add (Int.ModEq.refl _), shift_add _ _ _⟩

def remFin (hN : 0 < N) (a : ℤ) : Fin N :=
  ⟨(a % (N : ℤ)).toNat, by have := Int.emod_lt_of_pos a (show 0 < (N : ℤ) by omega); omega⟩

lemma remFin_eq (hN : 0 < N) (a : ℤ) :
    ((remFin hN a).val : ℤ) = a % (N : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma remFin_mod (hN : 0 < N) (a : ℤ) : a ≡ (remFin hN a).val [ZMOD (N : ℤ)] := by
  rw [remFin_eq]
  exact (Int.emod_emod _ _).symm

lemma cover (hN : 0 < N) (h : y ∈ orbitClosure x) :
    ∃ i : Fin N, y ∈ Cell x N i.val := by
  rw [← mem_iUnion]
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => isClosed_closure) h
  rintro _ ⟨i, rfl⟩
  exact mem_iUnion.mpr ⟨remFin hN i, cellChange dvd_rfl (remFin_mod hN i) (inCell x N i)⟩

lemma cellAdd {z : ℤ → Fin m} (h : y ∈ Cell x N a) (e : z ∈ Cell y N b) :
    z ∈ Cell x N (a+b) := by
  refine closure_minimal ?_ isClosed_closure e
  rintro _ ⟨i, hi, rfl⟩
  exact cellChange dvd_rfl ((Int.ModEq.refl a).add hi) (cellShift h i)

lemma cellMul (h : x ∈ Cell x N a) (t : ℕ) : x ∈ Cell x N (t*a) := by
  induction t with
  | zero => simpa using inCell x N 0
  | succ t ih => simpa [Nat.cast_succ, add_mul] using cellAdd ih h

lemma cellGcd (hN : 0 < N) (h : x ∈ Cell x N a) :
    x ∈ Cell x N (a.gcd N) := by
  let b := a.gcdA N
  refine cellChange dvd_rfl ?_ (cellMul h (remFin hN b).val)
  apply ((remFin_mod hN b).symm.mul_right a).trans
  rw [Int.gcd_eq_gcd_ab]
  exact Int.modEq_iff_dvd.mpr ⟨a.gcdB N, by dsimp [b]; ring⟩

lemma periodic_finite {d : ℤ} (hd : 0 < d) (h : Function.Periodic x d) :
    (orbitClosure x).Finite := by
  let S := (fun i : ℤ => shift i x) '' Ico 0 d
  have hs : S.Finite := (finite_Ico 0 d).image _
  refine hs.subset (closure_minimal ?_ hs.isClosed)
  rintro _ ⟨i, rfl⟩
  refine ⟨i % d, ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos i hd⟩, ?_⟩
  funext j
  change x (i % d + j) = x (i + j)
  have hi := Int.emod_add_mul_ediv i d
  have hm := h.zsmul (i / d) (i % d + j)
  rw [zsmul_eq_mul, Int.cast_id, mul_comm (i/d)] at hm
  convert hm.symm using 2
  omega

lemma walk {p T : ℤ} (hp : 0 < p) (hT : 0 ≤ T) (hd : p ∣ T)
    (h : ∀ s : ℤ, 0 ≤ s → s < T → x (a+s) = x (a+s+p)) :
    x a = x (a+T) := by
  obtain ⟨l, rfl⟩ := hd
  have hl : 0 ≤ l := nonneg_of_mul_nonneg_right hT hp
  lift l to ℕ using hl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    have hle : 0 ≤ p * (l : ℤ) := by positivity
    have hlt : p * (l : ℤ) < p * (↑(l+1 : ℕ) : ℤ) := by
      rw [Nat.cast_succ, mul_add, mul_one]; omega
    exact (ih hle (fun s h0 hs => h s h0 (hs.trans hlt))).trans
      (h _ hle hlt)

lemma smallStep {B n d : ℕ} (hd : 0 < d) (hi : (orbitClosure x).Infinite)
    (hc : x ∈ Cell x N d)
    (hb : ∀ (r : ℤ) (u : Fin (B+1) → ℤ → Fin m), (∀ i, u i ∈ Cell x N r) →
      ∃ i j, i < j ∧ Same N (u i) (u j)) (hn : N = d * n) :
    n ≤ B + B.factorial := by
  by_contra! h
  have hd' : 0 < (d : ℤ) := by omega
  have hN : (B : ℤ) * d + (B.factorial : ℤ) * d < N := by
    rw [hn, Nat.cast_mul, ← add_mul, mul_comm (d : ℤ)]
    exact mul_lt_mul_of_pos_right (by omega) hd'
  have hB : 0 < B.factorial := Nat.factorial_pos _
  apply hi
  apply periodic_finite (d := (B.factorial : ℤ) * d) (by positivity)
  intro a
  let u := fun i : Fin (B+1) => shift (a - (i.val : ℤ) * d) x
  obtain ⟨i, j, hij, he⟩ := hb a u (fun i => by
    have hs := cellShift (cellMul hc i.val) (a - (i.val : ℤ) * d)
    rw [show (i.val : ℤ) * d + (a - (i.val : ℤ) * d) = a by ring] at hs
    exact hs)
  have hij' : i.val < j.val := hij
  have hdiv : ((j.val : ℤ) - i.val) ∣ (B.factorial : ℤ) := by
    have : (j.val - i.val) ∣ B.factorial := Nat.dvd_factorial (by omega) (by omega)
    rw [← Nat.cast_sub hij'.le]
    exact Int.natCast_dvd_natCast.mpr this
  have hle : (j.val : ℤ) * d ≤ (B : ℤ) * d :=
    mul_le_mul_of_nonneg_right (by omega) hd'.le
  have hge : 0 ≤ (j.val : ℤ) * d := by positivity
  symm
  apply walk (p := ((j.val : ℤ) - i.val) * d) (mul_pos (by omega) hd') (by positivity)
    (mul_dvd_mul_right hdiv _)
  intro s hs ht
  have eq := he (s + (j.val : ℤ)*d) (by omega) (by omega)
  simp only [u, shift_apply] at eq
  convert eq.symm using 2 <;> ring

lemma separate (hk : 2 ≤ k) (hr : Returns x) (hi : (orbitClosure x).Infinite)
    (hb : Bounded k x) : Separated k x := by
  obtain ⟨B, hb⟩ := hb
  intro n
  let L := B + B.factorial
  let j := n + L
  refine ⟨j, Nat.le_add_right _ _, ?_⟩
  have hk0 : 0 < k := by omega
  have hN : 0 < k^j := by positivity
  have aux : ∀ r : ℤ, x ∈ Cell x (k^j) r → (↑(k^n : ℕ) : ℤ) ∣ r := by
    intro r hx
    let d := r.gcd (k^j : ℕ)
    have hd : d ∣ k^j := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hd0 := Nat.pos_of_dvd_of_pos hd hN
    obtain ⟨q, eq⟩ := hd
    have hq : 0 < q := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq d eq.symm) hN
    have hle : q ≤ L := smallStep hd0 hi (cellGcd hN hx) (hb j) eq
    have hqk : q ∣ k^L :=
      dvd_trans ((Nat.dvd_pow_self_iff hq.ne' hk0.ne').mpr
        ((Nat.exists_dvd_pow_iff hq.ne' hk0.ne').mp ⟨j, dvd_of_mul_left_eq d eq.symm⟩))
        (pow_dvd_pow k hle)
    have hd' : k^n ∣ d := by
      apply Nat.dvd_of_mul_dvd_mul_right hq
      rw [← eq, show j = n+L from rfl, pow_add]
      exact Nat.mul_dvd_mul_left _ hqk
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hd') (Int.gcd_dvd_left _ _)
  intro y a b ha hbb
  obtain ⟨c, hc⟩ := cover hN (hr y (cellSub ha))
  rw [Int.modEq_iff_dvd]
  have e1 := aux _ (cellAdd ha hc)
  have e2 := aux _ (cellAdd hbb hc)
  simpa using dvd_sub e2 e1

lemma splitInt (z : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ q t : ℤ, z = d*q+t ∧ 0 ≤ t ∧ t < d :=
  ⟨z/d, z%d, by rw [add_comm, Int.emod_add_mul_ediv], Int.emod_nonneg _ hd.ne',
    Int.emod_lt_of_pos _ hd⟩

lemma uniform_digit {A : Type} {ψ : A → List A} {w : ℤ → A}
    (hu : ∀ a, (ψ a).length = k) (hf : isFixedWord ψ w)
    (i : ℤ) (t : ℤ) (ht : 0 ≤ t) (htk : t < k) :
    w (k*i+t) = (ψ (w i)).get ⟨t.toNat, by rw [hu]; omega⟩ := by
  obtain ⟨c, h0, _, hc, hw⟩ := hf
  simp only [hu] at hc
  have e (z : ℤ) : c z = k*z := by
    induction z using Int.induction_on with
    | zero => simpa
    | succ j ih => rw [hc, ih]; ring
    | pred j ih =>
      have h := hc (-(j : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      rw [mul_sub, mul_one]
      omega
  have h := hw i ⟨t.toNat, by rw [hu]; omega⟩
  simpa only [e, Int.toNat_of_nonneg ht] using h

lemma uniform_block {A : Type} {ψ : A → List A} {w : ℤ → A} (hk : 0 < k)
    (hu : ∀ a, (ψ a).length = k) (hf : isFixedWord ψ w)
    {i j : ℤ} (hij : w i = w j) (n : ℕ) (t : ℤ)
    (ht : 0 ≤ t) (htk : t < (k : ℤ)^n) :
    w ((k : ℤ)^n*i+t) = w ((k : ℤ)^n*j+t) := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at htk
    simp [show t = 0 by omega, hij]
  | succ n ih =>
    have hk' : 0 < (k : ℤ) := by omega
    obtain ⟨q, r, rfl, hr, hr'⟩ := splitInt t hk'
    have h0 : 0 ≤ q := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hk'.le
      rw [mul_neg_one] at hm
      omega
    have h1 : q < (k : ℤ)^n := by
      apply lt_of_mul_lt_mul_left _ hk'.le
      rw [pow_succ'] at htk
      omega
    have he := ih q h0 h1
    rw [pow_succ', mul_assoc, mul_assoc, ← add_assoc, ← add_assoc, ← mul_add, ← mul_add]
    rw [uniform_digit hu hf _ r hr hr', uniform_digit hu hf _ r hr hr']
    exact congrArg (fun a => (ψ a).get ⟨r.toNat, by rw [hu]; omega⟩) he

lemma near (h : y ∈ Cell x N a) :
    ∃ i : ℤ, i ≡ a [ZMOD (N : ℤ)] ∧ Same N (shift i x) y := by
  let U := Finset.Ico (-(N : ℤ)) (2*(N : ℤ))
  obtain ⟨z, hz, i, hi, rfl⟩ := mem_closure_iff.mp h (cylinder U y)
    (isOpen_cylinder U y) (fun _ _ => rfl)
  exact ⟨i, hi, fun t h1 h2 => hz t (Finset.mem_Ico.mpr ⟨h1,h2⟩)⟩

lemma blocks (hk : 2 ≤ k) (h : isAutomatic k x) : Bounded k x := by
  obtain ⟨p, ψ, w, f, hu, hf, hx⟩ := h
  let B := Fintype.card (Fin 4 → Fin p)
  refine ⟨B, ?_⟩
  intro n a u hh
  have hk0 : 0 < k := by omega
  let D : ℤ := (k : ℤ)^n
  have hD : 0 < D := by unfold D; positivity
  choose z hz hu' using fun i => near (hh i)
  let b := a % D
  have hb : 0 ≤ b := Int.emod_nonneg a hD.ne'
  have hb' : b < D := Int.emod_lt_of_pos a hD
  have rep (i : Fin (B+1)) : z i = D * (z i / D) + b := by
    have hh' := hz i
    rw [Nat.cast_pow] at hh'
    change z i % D = b at hh'
    rw [← hh', add_comm, Int.emod_add_mul_ediv]
  let v := fun (i : Fin (B+1)) (l : Fin 4) => w (z i / D + ((l.val : ℤ)-1))
  obtain ⟨i, j, hij, hv⟩ : ∃ i j, i < j ∧ v i = v j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt v
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self B)
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact ⟨i,j,hlt,he⟩
    · exact ⟨j,i,hlt,he.symm⟩
  refine ⟨i,j,hij,?_⟩
  intro t h0 h1
  rw [← hu' i t h0 h1, ← hu' j t h0 h1, shift_apply, shift_apply, hx, hx]
  change -(↑(k^n : ℕ) : ℤ) ≤ t at h0
  rw [Nat.cast_pow] at h0 h1
  obtain ⟨q,r,he,hr,hr'⟩ := splitInt (b+t) hD
  change -D ≤ t at h0
  change t < 2*D at h1
  have hq : -1 ≤ q ∧ q < 3 := by
    constructor
    · by_contra! e
      have hm := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hD.le
      rw [mul_neg, mul_two] at hm
      omega
    · by_contra! e
      have hm := mul_le_mul_of_nonneg_left e hD.le
      rw [mul_comm D 3] at hm
      omega
  let l : Fin 4 := ⟨(q+1).toNat, by omega⟩
  have hl : (l.val : ℤ) - 1 = q := by dsimp [l]; omega
  have eq := congrFun hv l
  dsimp only [v] at eq
  rw [hl] at eq
  have e (s : Fin (B+1)) : z s + t = D * (z s / D + q) + r := by
    rw [mul_add, add_assoc, ← he, ← add_assoc, ← rep]
  rw [e i,e j, uniform_block hk0 hu hf eq n r hr hr']

def Address (k : ℕ) (x y : ℤ → Fin m) (z : Odometer k) : Prop :=
  ∀ n : ℕ, y ∈ Cell x (k^n) (z.val n).val

lemma lower {i j : ℕ} (hij : i ≤ j) (h : y ∈ Cell x (k^j) a) :
    y ∈ Cell x (k^i) a :=
  cellChange (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ hij)) (Int.ModEq.refl _) h

lemma addr_surj (x : ℤ → Fin m) (z : Odometer k) :
    ∃ y : orbitClosure x, Address k x y.val z := by
  let T := fun n : ℕ => Cell x (k^n) (z.val n).val
  have h (i : ℕ) : T (i+1) ⊆ T i := by
    apply cellChange (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (Nat.le_succ i)))
    apply Int.natCast_modEq_iff.mpr
    exact (z.property i).trans (Nat.mod_eq_of_lt (z.val i).isLt).symm
  have hcl : ∀ i, IsClosed (T i) := fun _ => isClosed_closure
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T h (fun i => ⟨_, inCell x (k^i) (z.val i).val⟩) (hcl 0).isCompact hcl
  exact ⟨⟨y,cellSub (mem_iInter.mp hy 0)⟩,mem_iInter.mp hy⟩

lemma addr_exists (hk : 2 ≤ k) (hs : Separated k x) (hy : y ∈ orbitClosure x) :
    ∃ z : Odometer k, Address k x y z := by
  choose j hj hs' using hs
  have hpos (n : ℕ) : 0 < k^n := pow_pos (by omega) n
  choose i hi using fun n => cover (hpos n) hy
  let f : (n : ℕ) → Fin (k^n) := fun n => ⟨(i (j n)).val % k^n, Nat.mod_lt _ (hpos _)⟩
  have co (n l : ℕ) (hle : j n ≤ l) : (i l).val % k^n = (f n).val :=
    Int.natCast_modEq_iff.mp (hs' n y _ _ (lower hle (hi l)) (hi (j n)))
  have hf (n : ℕ) : (f (n+1)).val % k^n = (f n).val := by
    let l := max (j n) (j (n+1))
    rw [← co (n+1) l (le_max_right _ _), ← co n l (le_max_left _ _),
      Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ _))]
  refine ⟨⟨f,hf⟩,fun n => ?_⟩
  refine cellChange dvd_rfl (Int.natCast_modEq_iff.mpr ?_) (lower (hj n) (hi (j n)))
  exact (Nat.mod_mod _ _).symm

lemma odo_mod (v : Odometer k) {a b : ℕ} (hab : a ≤ b) :
    (v.val b).val % k^a = (v.val a).val := by
  induction b, hab using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (v.val a).isLt
  | succ b hb ih =>
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow k hb), v.property, ih]

lemma addr_narrow {z : Odometer k} (hz : Address k x y z) {n j : ℕ} (hj : n ≤ j)
    (he : ∀ (u : ℤ → Fin m) (a b : ℤ), u ∈ Cell x (k^j) a → u ∈ Cell x (k^j) b →
          a ≡ b [ZMOD (k^n : ℕ)]) {r : ℕ} (hr : y ∈ Cell x (k^j) r) :
    (z.val n).val = r % k^n := by
  rw [← odo_mod z hj]
  exact Int.natCast_modEq_iff.mp (he y _ _ (hz j) hr)

lemma addr_unique (hs : Separated k x) {z w : Odometer k}
    (hz : Address k x y z) (hw : Address k x y w) : z = w := by
  apply Subtype.ext
  funext n
  obtain ⟨j,hj,he⟩ := hs n
  exact Fin.ext ((addr_narrow hz hj he (hw j)).trans (odo_mod w hj))

lemma addr_cont (hk : 2 ≤ k) (hs : Separated k x)
    (f : orbitClosure x → Odometer k) (hf : ∀ u, Address k x u.val (f u)) :
    Continuous f := by
  suffices h : Continuous (fun u => (f u).val) from h.subtype_mk (fun u => (f u).property)
  apply continuous_pi
  intro n
  obtain ⟨j,hj,he⟩ := hs n
  have hpos : 0 < k := by omega
  let reduce : Fin (k^j) → Fin (k^n) := fun r => ⟨r.val % k^n, Nat.mod_lt _ (pow_pos hpos _)⟩
  rw [continuous_iff_isClosed]
  intro s _
  let T := fun r : Fin (k^j) => {u : orbitClosure x | u.val ∈ Cell x (k^j) r.val}
  have ht : ∀ r, IsClosed (T r) := fun r => isClosed_closure.preimage continuous_subtype_val
  have eq : (fun u => (f u).val n) ⁻¹' s = ⋃ r ∈ reduce ⁻¹' s, T r := by
    ext u
    simp only [mem_preimage,mem_iUnion,exists_prop]
    constructor
    · intro hu
      obtain ⟨r,hr⟩ := cover (pow_pos hpos j) u.property
      have hh : (f u).val n = reduce r := Fin.ext (addr_narrow (hf u) hj he hr)
      exact ⟨r, hh ▸ hu, hr⟩
    · rintro ⟨r,hr,h⟩
      have hh : (f u).val n = reduce r := Fin.ext (addr_narrow (hf u) hj he h)
      rw [hh]
      exact hr
  rw [eq]
  exact (toFinite _).isClosed_biUnion fun r _ => ht r

lemma bounded_inj (hk : 2 ≤ k) (hb : Bounded k x) (z : Odometer k)
    (g : ℕ → ℤ → Fin m) (hg : ∀ i, Address k x (g i) z) : ¬Function.Injective g := by
  obtain ⟨B,hB⟩ := hb
  intro hi
  have diff (i j : Fin (B+1)) : ∃ t : ℤ, i < j → g i.val t ≠ g j.val t := by
    by_cases h : i < j
    · have hne : g i.val ≠ g j.val := hi.ne (Fin.val_ne_of_ne h.ne)
      obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using diff
  let L := Finset.univ.sup fun i => Finset.univ.sup fun j => (t i j).natAbs
  have hL (i j : Fin (B+1)) : (t i j).natAbs ≤ L :=
    Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun j => (t i j).natAbs)
      (Finset.mem_univ j))
  have hpow : L < k^L := Nat.lt_pow_self hk
  obtain ⟨i,j,hij,h⟩ := hB L (z.val L).val (fun i => g i.val) (fun i => hg _ _)
  have := hL i j
  exact ht i j hij (h (t i j) (by omega) (by omega))

lemma factor (hk : 2 ≤ k) (hs : Separated k x) (hb : Bounded k x) :
    finiteOdometerFactor k x := by
  choose f hf using fun u : orbitClosure x => addr_exists hk hs u.property
  refine ⟨f, addr_cont hk hs f hf, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨u,hu⟩ := addr_surj x z
    exact ⟨u,addr_unique hs (hf u) hu⟩
  · intro u v hv n
    obtain ⟨j,hj,he⟩ := hs n
    have h : v.val ∈ Cell x (k^j) (↑((f u).val j).val + 1) := hv ▸ cellShift (hf u j) 1
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add] at h
    rw [addr_narrow (hf v) hj he h, ← odo_mod (f u) hj]
    exact (Nat.mod_add_mod _ _ _).symm
  · intro z
    by_contra hi
    let S := {u : orbitClosure x | f u = z}
    let e := Set.Infinite.natEmbedding S hi
    let g := fun i => (e i).val.val
    have hg (i : ℕ) : Address k x (g i) z := by
      have hi' : f (e i).val = z := (e i).property
      rw [← hi']
      exact hf _
    exact bounded_inj hk hb z g hg (fun _ _ h => e.injective (Subtype.ext (Subtype.ext h)))

def Tile (x : ℤ → Fin m) (i j : ℤ) (w : List (Fin m)) : Prop :=
  j = i + (w.length : ℤ) ∧ ∀ (t : ℕ) (ht : t < w.length), x (i+t) = w[t]

def expand (φ : Fin m → List (Fin m)) (n : ℕ) (w : List (Fin m)) :=
  (fun v : List (Fin m) => v.flatMap φ)^[n] w

lemma expand_append (φ : Fin m → List (Fin m)) (n : ℕ) (u v : List (Fin m)) :
    expand φ n (u ++ v) = expand φ n u ++ expand φ n v := by
  unfold expand
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, List.flatMap_append]

lemma expand_add (φ : Fin m → List (Fin m)) (n l : ℕ) (u : List (Fin m)) :
    expand φ (n+l) u = expand φ n (expand φ l u) := Function.iterate_add_apply _ _ _ _

variable {i j l : ℤ} {u v w : List (Fin m)} {c : ℤ → ℤ}

lemma Tile.append (hu : Tile x i j u) (hv : Tile x j l v) : Tile x i l (u++v) := by
  obtain ⟨hj,hu⟩ := hu
  obtain ⟨hl,hv⟩ := hv
  constructor
  · rw [List.length_append]; omega
  intro t ht
  by_cases h : t < u.length
  · rw [List.getElem_append_left h, hu]
  · rw [List.getElem_append_right (le_of_not_gt h)]
    rw [List.length_append] at ht
    rw [← hv (t-u.length) (by omega)]
    congr 1
    omega

lemma Tile.single (x : ℤ → Fin m) (i : ℤ) : Tile x i (i+1) [x i] := by
  refine ⟨by simp, ?_⟩
  intro t ht
  simp only [List.length_singleton] at ht
  obtain rfl : t = 0 := by omega
  simp

lemma Tile.subword (h : Tile x i j (u++v++w)) :
    Tile x (i+u.length) (i+u.length+v.length) v := by
  refine ⟨rfl, ?_⟩
  intro t ht
  rw [add_assoc, ← Nat.cast_add]
  rw [h.2 (u.length+t) (by simp only [List.length_append]; omega)]
  rw [List.getElem_append_left (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

lemma Tile.agree {a b : ℤ} (h : Tile x i j u) (g : Tile y a b u) (t : ℤ)
    (ht : i ≤ t) (ht' : t < j) : y (a-i+t) = x t := by
  have e := h.1
  have hlt : (t-i).toNat < u.length := by omega
  have h1 := h.2 _ hlt
  have h2 := g.2 _ hlt
  rw [show a-i+t = a+(↑(t-i).toNat : ℤ) by omega, h2, ← h1]
  congr 1
  omega

def Cuts (φ : Fin m → List (Fin m)) (x : ℤ → Fin m) (c : ℤ → ℤ) :=
  c 0 = 0 ∧ StrictMono c ∧ ∀ i, Tile x (c i) (c (i+1)) (φ (x i))

lemma cuts_of_fixed (hf : isFixedWord φ x) : ∃ c, Cuts φ x c := by
  obtain ⟨c,h0,hm,hc,hg⟩ := hf
  exact ⟨c,h0,hm,fun i => ⟨hc i,fun t ht => hg i ⟨t,ht⟩⟩⟩

lemma Tile.map (h : Tile x i j u) (hc : Cuts φ x c) :
    Tile x (c i) (c j) (u.flatMap φ) := by
  induction u generalizing i with
  | nil =>
    obtain ⟨e,_⟩ := h
    simp at e
    simp [e,Tile]
  | cons a v ih =>
    have he := h.2 0 (by simp)
    simp at he
    have hv : Tile x (i+1) j v := by
      constructor
      · have h1 := h.1
        simp at h1
        omega
      intro t ht
      have h2 := h.2 (t+1) (by simpa)
      rw [List.getElem_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    rw [List.flatMap_cons, ← he]
    exact (hc.2.2 i).append (ih hv)

lemma Tile.expandTile (h : Tile x i j u) (hc : Cuts φ x c) (n : ℕ) :
    Tile x (c^[n] i) (c^[n] j) (expand φ n u) := by
  unfold expand
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.map hc

lemma Cuts.tile (hc : Cuts φ x c) (n : ℕ) (i : ℤ) :
    Tile x (c^[n] i) (c^[n] (i+1)) (expand φ n [x i]) :=
  (Tile.single x i).expandTile hc n

lemma central (hp : isPrimitive φ) (ha : isAdmissible φ x) :
    ∃ n : ℕ, ∀ a, ∃ u v, expand φ n [a] = u ++ [x (-1), x 0] ++ v := by
  obtain ⟨s,_,hp⟩ := hp
  obtain ⟨t,a,u,v,_,ha⟩ := ha
  refine ⟨t+s,fun b => ?_⟩
  obtain ⟨w,z,hb⟩ := List.append_of_mem (hp b a)
  change expand φ s [b] = _ at hb
  change expand φ t [a] = _ at ha
  refine ⟨expand φ t w ++ u, v ++ expand φ t z, ?_⟩
  rw [expand_add, hb, List.append_cons, expand_append, expand_append, ha]
  simp only [List.append_assoc]

lemma gap (hc : StrictMono c) {a b : ℤ} (hle : a ≤ b) : c a + (b-a) ≤ c b := by
  induction b, hle using Int.leInduction with
  | base => simp
  | succ b h ih =>
    have := hc (show b < b+1 by omega)
    omega

lemma locate (hc : StrictMono c) (h0 : c 0 = 0) (t : ℤ) :
    ∃ i : ℤ, c i ≤ t ∧ t < c (i+1) := by
  have hb : ∃ b, ∀ z, c z ≤ t → z ≤ b := by
    refine ⟨max t 0, ?_⟩
    intro z h
    by_cases hz : 0 ≤ z
    · have := gap hc hz
      omega
    · omega
  have he : ∃ z, c z ≤ t := by
    refine ⟨min t 0, ?_⟩
    have := gap hc (min_le_right t 0)
    omega
  obtain ⟨i,hi,hi'⟩ := Int.exists_greatest_of_bdd hb he
  exact ⟨i,hi,lt_of_not_ge fun h => (by have := hi' (i+1) h; omega)⟩

lemma grows (hc : Cuts φ x c) (p : ℕ)
    (hp : ∀ a, ∃ u v, expand φ p [a] = u ++ [x (-1), x 0] ++ v)
    (R : ℕ) : ∃ n : ℕ, c^[n] (-1) ≤ -(R : ℤ)-1 ∧ (R : ℤ)+1 ≤ c^[n] 1 := by
  have hh (i : ℤ) : c^[p] i + 2 ≤ c^[p] (i+1) := by
    obtain ⟨u,v,he⟩ := hp (x i)
    have h := (hc.tile p i).1
    rw [he] at h
    simp only [List.length_append, List.length_cons,List.length_nil] at h
    omega
  have h0 := Function.iterate_fixed hc.1 p
  have hl : c^[p] (-1) ≤ -2 := by have := hh (-1); norm_num at this; omega
  have hr : 2 ≤ c^[p] 1 := by have := hh 0; norm_num at this; omega
  induction R with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ R ih =>
    obtain ⟨n,hn,hn'⟩ := ih
    refine ⟨p+n, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    have h1 := gap (hc.2.1.iterate p) (show c^[n] (-1) ≤ -1 by omega)
    have h2 := gap (hc.2.1.iterate p) (show 1 ≤ c^[n] 1 by omega)
    omega

lemma frequent (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (R : ℕ) : ∃ L : ℕ, ∀ z : ℤ, ∃ d : ℤ, -(L : ℤ) ≤ d ∧ d ≤ L ∧
      ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R → x (z+d+t) = x t := by
  obtain ⟨p,hp⟩ := central hp ha
  obtain ⟨n,hl,hr⟩ := grows hc p hp R
  let C := c^[n+p]
  let L := Finset.univ.sup fun a => (expand φ (n+p) [a]).length
  refine ⟨L,fun z => ?_⟩
  obtain ⟨i,hi,hi'⟩ := locate (hc.2.1.iterate (n+p)) (Function.iterate_fixed hc.1 _) z
  have hbig := hc.tile (n+p) i
  have hL : (expand φ (n+p) [x i]).length ≤ L :=
    Finset.le_sup (f := fun a => (expand φ (n+p) [a]).length) (Finset.mem_univ _)
  obtain ⟨u,v,he⟩ := hp (x i)
  have hh : expand φ (n+p) [x i] =
      expand φ n u ++ expand φ n [x (-1), x 0] ++ expand φ n v := by
    rw [expand_add, he, expand_append, expand_append]
  rw [hh] at hbig hL
  have hinner := hbig.subword
  have hmid : Tile x (-1) 1 [x (-1), x 0] := by
    have h := Tile.single x (-1)
    norm_num at h
    exact h.append (Tile.single x 0)
  have hmid' := hmid.expandTile hc n
  let a := c^[n+p] i + ((expand φ n u).length : ℤ)
  refine ⟨a - c^[n] (-1) - z, ?_, ?_, ?_⟩
  · dsimp only [a]
    have := hbig.1
    omega
  · dsimp only [a]
    have := hmid'.1
    simp only [List.length_append] at hL
    omega
  · intro t ht ht'
    rw [show z + (a - c^[n] (-1) - z) + t = a - c^[n] (-1) + t by ring]
    exact hmid'.agree hinner t (by omega) (by omega)

lemma recurrent (hp : isPrimitive φ) (hf : isFixedWord φ x) (ha : isAdmissible φ x) :
    Returns x := by
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  intro y hy
  apply mem_closure_iff.mpr
  intro o ho hx
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp ho x hx
  let R := I.sup Int.natAbs
  obtain ⟨L,hL⟩ := frequent hc hp ha R
  let U := Finset.Icc (-(L : ℤ)-R) ((L : ℤ)+R)
  obtain ⟨_,hz,z,rfl⟩ := mem_closure_iff.mp hy (cylinder U y)
    (isOpen_cylinder U y) (fun _ _ => rfl)
  obtain ⟨d,hd,hd',he⟩ := hL z
  refine ⟨shift d y,hsub ?_,mem_range_self _⟩
  intro t ht
  have ht' : t.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) ht
  have eq := hz (d+t) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  change x (z + (d+t)) = y (d+t) at eq
  rw [shift_apply, ← eq, ← add_assoc, he t (by omega) (by omega)]
  exact (hV t ht).2

theorem forward (hk : 2 ≤ k) (hp : isPrimitive φ) (hf : isFixedWord φ x)
    (ha : isAdmissible φ x) (hi : (orbitClosure x).Infinite) (h : isAutomatic k x) :
    finiteOdometerFactor k x := by
  have hb : Bounded k x := blocks hk h
  have hs : Separated k x := separate hk (recurrent hp hf ha) hi hb
  exact factor hk hs hb

def profile (k : ℕ) (x : ℤ → Fin m) (i : ℤ) (n : ℕ) (t : Fin (k^n)) : Fin m :=
  x ((k : ℤ)^n*i + t.val)

lemma profile_letter (h : profile k x i = profile k x j) : x i = x j := by
  simpa [profile] using congrFun (congrFun h 0) ⟨0,by simp⟩

lemma profile_digit (h : profile k x i = profile k x j) (d : Fin k) :
    profile k x (k*i+d.val) = profile k x (k*j+d.val) := by
  funext n t
  have ht : k^n*d.val+t.val < k^(n+1) := by
    rw [pow_succ]
    calc
      _ < k^n*d.val+k^n := Nat.add_lt_add_left t.isLt _
      _ = k^n*(d.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ d.isLt
  have hh := congrFun (congrFun h (n+1)) ⟨_,ht⟩
  simp only [profile, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hh ⊢
  convert hh using 2 <;> ring

lemma auto_of_finite (hk : 2 ≤ k) (h : (range (profile k x)).Finite) :
    isAutomatic k x := by
  let S := range (profile k x)
  let : Fintype S := h.fintype
  let e := Fintype.equivFin S
  let y := fun i : ℤ => e (rangeFactorization (profile k x) i)
  have hy : Function.Surjective y := e.surjective.comp rangeFactorization_surjective
  obtain ⟨f,hf⟩ := hy.hasRightInverse
  have eq (i : ℤ) : profile k x (f (y i)) = profile k x i :=
    congrArg Subtype.val (e.injective (hf (y i)))
  let ψ := fun a => List.ofFn (fun d : Fin k => y (k*f a+d.val))
  have hψ (a) : (ψ a).length = k := List.length_ofFn
  refine ⟨_,ψ,y,fun a => x (f a),hψ,?_,fun i => (profile_letter (eq i)).symm⟩
  refine ⟨fun i => k*i,mul_zero _,fun _ _ h => mul_lt_mul_of_pos_left h (by omega),?_,?_⟩
  · intro i
    simp only [hψ,mul_add,mul_one]
  · intro i j
    let d : Fin k := ⟨j.val,lt_of_lt_of_eq j.isLt (hψ (y i))⟩
    have h := (profile_digit (eq i) d).symm
    rw [List.get_ofFn]
    exact congrArg e (Subtype.ext h)

lemma finite_of_signature {α β γ : Type} {f : α → β} (g : α → γ) (hg : (range g).Finite)
    (he : ∀ i j, g i = g j → f i = f j) : (range f).Finite := by
  obtain ⟨r,hr⟩ := (rangeFactorization_surjective (f := g)).hasRightInverse
  let := hg.fintype
  refine (finite_range fun z : range g => f (r z)).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨rangeFactorization g i,he _ _ (congrArg Subtype.val (hr _))⟩

lemma finite_power (hk : 2 ≤ k) {p : ℕ} (hp : 0 < p)
    (h : (range (profile (k^p) x)).Finite) : (range (profile k x)).Finite := by
  let := h.fintype
  let g := fun i : ℤ => fun r : Fin p => fun a : Fin (k^r.val) =>
    rangeFactorization (profile (k^p) x) ((k : ℤ)^r.val*i+a.val)
  apply finite_of_signature g (toFinite _)
  intro i j hij
  funext n t
  have hk0 : 0 < k := by omega
  let r : Fin p := ⟨n%p,Nat.mod_lt _ hp⟩
  let l := n/p
  have hn : n = r.val + p*l := (Nat.mod_add_div _ _).symm
  have he : k^n = k^r.val*(k^p)^l := by
    conv => lhs; rw [hn,pow_add,pow_mul]
  have ht := lt_of_lt_of_eq t.isLt he
  let a : Fin (k^r.val) := ⟨t.val / (k^p)^l, (Nat.div_lt_iff_lt_mul (by positivity)).mpr ht⟩
  let b : Fin ((k^p)^l) := ⟨t.val % (k^p)^l, Nat.mod_lt _ (by positivity)⟩
  have eq : profile (k^p) x ((k : ℤ)^r.val*i+a.val) =
      profile (k^p) x ((k : ℤ)^r.val*j+a.val) :=
    congrArg Subtype.val (congrFun (congrFun hij r) a)
  have hh := congrFun (congrFun eq l) b
  have h1 : (k : ℤ)^n = (k : ℤ)^r.val*((k : ℤ)^p)^l := by exact_mod_cast he
  have h2 : (t.val : ℤ) = ((k : ℤ)^p)^l*a.val+b.val := by
    exact_mod_cast (Nat.div_add_mod t.val ((k^p)^l)).symm
  simp only [profile,Nat.cast_pow] at hh ⊢
  rw [h1,h2]
  convert hh using 2 <;> ring

def Anchor (x : ℤ → Fin m) (i : ℤ) : Prop := x (i-1) = x (-1) ∧ x i = x 0

def Scaling (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∃ r p : ℕ, 0 < p ∧ ∀ i : ℤ, Anchor x i → c^[r+p] i = (k : ℤ)^p * c^[r] i

def Delay (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∃ r : ℕ, ∀ (n : ℕ) (i : ℤ), Anchor x i → (k : ℤ)^n ∣ c^[n+r] i

lemma anchor_zero (x : ℤ → Fin m) : Anchor x 0 := by simp [Anchor]

lemma Cuts.anchor_match (hc : Cuts φ x c) (ha : Anchor x i) (n : ℕ)
    (t : ℤ) (hl : c^[n] (-1) ≤ t) (hr : t < c^[n] 1) :
    x (c^[n] i + t) = x t := by
  have h0 := Function.iterate_fixed hc.1 n
  by_cases ht : 0 ≤ t
  · have h := hc.tile n i
    rw [ha.2] at h
    have e := (hc.tile n 0).agree h t (by omega) (by simpa using hr)
    simpa [h0] using e
  · have h := hc.tile n (i-1)
    rw [ha.1,sub_add_cancel] at h
    have h' := hc.tile n (-1)
    norm_num at h'
    have e := h'.agree h t hl (by omega)
    have h1 := h'.1
    have h2 := h.1
    rw [← e]
    congr 1
    omega

lemma Cuts.anchor (hc : Cuts φ x c) (ha : Anchor x i) (n : ℕ) : Anchor x (c^[n] i) := by
  have h0 := Function.iterate_fixed hc.1 n
  have h1 := hc.2.1.iterate n (show (-1 : ℤ) < 0 by decide)
  have h2 := hc.2.1.iterate n (show (0 : ℤ) < 1 by decide)
  exact ⟨by simpa [sub_eq_add_neg] using hc.anchor_match ha n (-1) (by omega) (by omega),
    by simpa using hc.anchor_match ha n 0 (by omega) (by omega)⟩

lemma iter_scale (hc : Cuts φ x c) (r p : ℕ)
    (h : ∀ i : ℤ, Anchor x i → c^[r+p] i = (k : ℤ)^p * c^[r] i)
    (ha : Anchor x i) (n : ℕ) :
    c^[p*n] (c^[r] i) = ((k^p : ℕ) : ℤ)^n * c^[r] i := by
  rw [Nat.cast_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h _ (hc.anchor ha (p*n))
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show r+p+p*n = p*(n+1)+r by ring, show r+p*n = p*n+r by ring,
      Function.iterate_add_apply, Function.iterate_add_apply, ih] at e
    rw [e,pow_succ',mul_assoc]

lemma interval_tile (x : ℤ → Fin m) (i j : ℤ) (h : i ≤ j) : ∃ w, Tile x i j w := by
  let f := fun a : Fin (j-i).toNat => x (i+a.val)
  exact ⟨List.ofFn f,by rw [List.length_ofFn]; omega,
    fun t ht => by rw [List.getElem_ofFn]⟩

lemma anchor_bounds (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (r : ℕ) : ∃ B : ℕ, ∀ z : ℤ, ∃ i j : ℤ, Anchor x i ∧ Anchor x j ∧
      c^[r] i ≤ z ∧ z < c^[r] j ∧ j-i ≤ B := by
  obtain ⟨L,hL⟩ := frequent hc hp ha 1
  refine ⟨4*L+1,fun z => ?_⟩
  obtain ⟨s,hs,hs'⟩ := locate (hc.2.1.iterate r) (Function.iterate_fixed hc.1 _) z
  have h (t : ℤ) : ∃ d : ℤ, -(L : ℤ) ≤ d ∧ d ≤ L ∧ Anchor x (t+d) := by
    obtain ⟨d,hd,hd',he⟩ := hL t
    exact ⟨d,hd,hd',by simpa [sub_eq_add_neg] using he (-1) (by simp) (by simp),
      by simpa using he 0 (by simp) (by simp)⟩
  obtain ⟨a,h1,h2,h3⟩ := h (s-L)
  obtain ⟨b,h4,h5,h6⟩ := h (s+1+L)
  exact ⟨_,_,h3,h6,le_trans ((hc.2.1.iterate r).monotone (by omega)) hs,
    lt_of_lt_of_le hs' ((hc.2.1.iterate r).monotone (by omega)),by omega⟩

lemma short_words (m B : ℕ) : {w : List (Fin m) | w.length ≤ B}.Finite := by
  let S := fun n => range (List.ofFn (α := Fin m) (n := n))
  refine ((finite_Iic B).biUnion (t := S) (fun _ _ => finite_range _)).subset ?_
  intro w hw
  exact mem_iUnion₂.mpr ⟨w.length,hw,w.get,List.ofFn_get w⟩

lemma uniformize (hk : 2 ≤ k) (hp : isPrimitive φ) (hc : Cuts φ x c)
    (ha : isAdmissible φ x) (he : Scaling k x c) : isAutomatic k x := by
  obtain ⟨r,p,hp',he⟩ := he
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha r
  choose a b ha hb hleft hright hab using hB
  have hlt (z : ℤ) : a z < b z :=
    (hc.2.1.iterate r).lt_iff_lt.mp (lt_of_le_of_lt (hleft z) (hright z))
  choose w hw using fun z => interval_tile x (a z) (b z) (hlt z).le
  have hlen (z) : (w z).length ≤ B := by have hh := (hw z).1; have := hab z; omega
  let offset := fun z => z-c^[r] (a z)
  let g := fun z => (w z,offset z)
  have hg : (range g).Finite := by
    let T := fun v : List (Fin m) =>
      (fun i : ℤ => (v,i)) '' Ico (0 : ℤ) ((expand φ r v).length : ℤ)
    have ht : ∀ v, (T v).Finite := fun v => (finite_Ico _ _).image _
    refine ((short_words m B).biUnion (t := T) (fun v _ => ht v)).subset ?_
    rintro _ ⟨z,rfl⟩
    refine mem_iUnion₂.mpr ⟨w z,hlen z,offset z,?_,rfl⟩
    have hh := ((hw z).expandTile hc r).1
    have h1 := hleft z
    have h2 := hright z
    dsimp [offset]
    exact ⟨by omega,by omega⟩
  apply auto_of_finite hk
  apply finite_power hk hp'
  apply finite_of_signature g hg
  intro i j hij
  have h1 : w i = w j := congrArg Prod.fst hij
  have h2 : i-c^[r] (a i) = j-c^[r] (a j) := congrArg Prod.snd hij
  funext n t
  let K : ℤ := (k^p : ℕ)
  have hk0 : 0 < k := by omega
  have hK : 0 < K^n := by unfold K; positivity
  have full (z : ℤ) : Tile x (K^n * c^[r] (a z)) (K^n * c^[r] (b z))
      (expand φ (p*n) (expand φ r (w z))) := by
    have hh := ((hw z).expandTile hc r).expandTile hc (p*n)
    rw [iter_scale hc r p he (ha z), iter_scale hc r p he (hb z)] at hh
    exact hh
  have hj := full j
  rw [← h1] at hj
  have ht : (t.val : ℤ) < K^n := by unfold K; exact_mod_cast t.isLt
  have hle := mul_le_mul_of_nonneg_left (hleft i) hK.le
  have hl := mul_le_mul_of_nonneg_left (show i+1 ≤ c^[r] (b i) by have := hright i; omega) hK.le
  rw [mul_add,mul_one] at hl
  have hh := (full i).agree hj (K^n*i+t.val) (by omega) (by omega)
  have hq := congrArg (K^n * ·) h2
  rw [mul_sub,mul_sub] at hq
  change x (K^n*i+t.val) = x (K^n*j+t.val)
  rw [← hh]
  congr 1
  omega

lemma lenCount (φ : Fin m → List (Fin m)) (n : ℕ) (w : List (Fin m)) :
    ((expand φ n w).length : ℝ) =
      ∑ a, ((w.count a : ℕ) : ℝ) * (expand φ n [a]).length := by
  induction w with
  | nil =>
    have he : expand φ n [] = [] := Function.iterate_fixed (by simp) n
    simp [he]
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl,expand_append,List.length_append,Nat.cast_add,ih]
    simp only [List.count_append,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [List.count_cons, ite_mul]

lemma perronSum {v : Fin m → ℝ}
    (hv : ∀ i, ∑ j, (((φ j).count i : ℕ) : ℝ) * v j = (k : ℝ) * v i) (n : ℕ) :
    ∑ a, ((expand φ n [a]).length : ℝ) * v a = (k : ℝ)^n * ∑ a, v a := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    have he (j : Fin m) : expand φ (n+1) [j] = expand φ n (φ j) := by
      simp [expand,Function.iterate_succ_apply]
    simp_rw [he, lenCount φ n (φ _), Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a, (k : ℝ) * (((expand φ n [a]).length : ℝ) * v a) := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = ((expand φ n [a]).length : ℝ) *
              (∑ j, (((φ j).count a : ℕ) : ℝ) * v j) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by rw [hv]; ring
      _ = _ := by rw [← Finset.mul_sum, ih,pow_succ',mul_assoc]

lemma perronBound (hv : isPerronValue φ k) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ w : List (Fin m), (expand φ n w).length ≤ w.length * C * k^n := by
  obtain ⟨v,hv,he⟩ := hv
  choose b hb using fun i => exists_nat_gt ((∑ a, v a) / v i)
  let C : ℕ := Finset.univ.sup b
  have hl (i : Fin m) : (∑ a, v a) ≤ C * v i := by
    apply (div_le_iff₀ (hv i)).mp
    exact le_trans (hb i).le (by exact_mod_cast (Finset.le_sup (f := b) (Finset.mem_univ i)))
  have hu (i : Fin m) (n : ℕ) : (expand φ n [i]).length ≤ C * k^n := by
    have h : ((expand φ n [i]).length : ℝ) * v i ≤ ((C : ℝ) * (k : ℝ)^n) * v i := by
      calc
        _ ≤ ∑ a, ((expand φ n [a]).length : ℝ) * v a :=
          Finset.single_le_sum (f := fun a => ((expand φ n [a]).length : ℝ) * v a)
            (fun a _ => mul_nonneg (by positivity) (hv a).le) (Finset.mem_univ i)
        _ = (k : ℝ)^n * ∑ a, v a := perronSum he n
        _ ≤ (k : ℝ)^n * (C * v i) := mul_le_mul_of_nonneg_left (hl i) (by positivity)
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_right h (hv i)
  refine ⟨C,fun n w => ?_⟩
  induction w with
  | nil =>
    have hh : expand φ n [] = [] := Function.iterate_fixed (by simp) n
    simp [hh]
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl,expand_append,List.length_append,List.length_append,
      List.length_singleton,add_mul,one_mul,add_mul]
    exact Nat.add_le_add (hu _ _) ih

lemma anchor_chain (B : ℕ)
    (hB : ∀ z : ℤ, ∃ i j : ℤ, Anchor x i ∧ Anchor x j ∧ i ≤ z ∧ z < j ∧ j-i ≤ B)
    (f : ℤ → ℤ) (he : ∀ i j : ℤ, Anchor x i → Anchor x j → i ≤ j → j-i ≤ B → f i = f j)
    {a b : ℤ} (ha : Anchor x a) (hb : Anchor x b) (hab : a ≤ b) : f a = f b := by
  suffices aux : ∀ n : ℕ, ∀ i : ℤ, Anchor x i → i ≤ b → b-i ≤ n → f i = f b from
    aux (b-a).toNat a ha hab (by omega)
  intro n
  induction n with
  | zero =>
    intro i _ hi hn
    rw [show i = b by omega]
  | succ n ih =>
    intro i hi hil hn
    by_cases h : b-i ≤ B
    · exact he i b hi hb hil h
    obtain ⟨s,t,_,ht,hs,hst,hl⟩ := hB i
    exact (he i t hi ht hst.le (by omega)).trans (ih t ht (by omega) (by omega))

lemma ratios_repeat (hk : 2 ≤ k) (hv : isPerronValue φ k) (B r : ℕ)
    {T : Set ℕ} (hT : T.Infinite) :
    ∃ n p : ℕ, n ∈ T ∧ n+p ∈ T ∧ 0 < p ∧ ∀ w : List (Fin m), w.length ≤ B →
      (expand φ (n+p+r) w).length / k^(n+p) = (expand φ (n+r) w).length / k^n := by
  have hk0 : 0 < k := by omega
  obtain ⟨C,hC⟩ := perronBound hv
  let S := {w : List (Fin m) | w.length ≤ B}
  let : Fintype S := (short_words m B).fintype
  let L := B*C*k^r
  have bound (n : ℕ) (w : S) : (expand φ (n+r) w.val).length / k^n ≤ L := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ w.val.length*C*k^(n+r) := hC _ _
      _ ≤ B*C*k^(n+r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w.property)
      _ = _ := by unfold L; rw [pow_add]; ring
  let F := fun n : ℕ => fun w : S =>
    (⟨(expand φ (n+r) w.val).length / k^n, Nat.lt_succ_of_le (bound n w)⟩ : Fin (L+1))
  let : Infinite T := hT.to_subtype
  obtain ⟨i,j,hi,hj,hij,he⟩ : ∃ i j, i ∈ T ∧ j ∈ T ∧ i < j ∧ F i = F j := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : T => F i.val)
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Subtype.ext e)) with h|h
    · exact ⟨_,_,i.property,j.property,h,he⟩
    · exact ⟨_,_,j.property,i.property,h,he.symm⟩
  refine ⟨i,j-i,hi,by rwa [Nat.add_sub_of_le hij.le],by omega,fun w hw => ?_⟩
  rw [Nat.add_sub_of_le hij.le]
  exact congrArg Fin.val (congrFun he.symm ⟨w,hw⟩)

lemma scaling_of_levels (hk : 2 ≤ k) (hp : isPrimitive φ) (hc : Cuts φ x c)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) {T : Set ℕ} (hT : T.Infinite)
    (r : ℕ) (hd : ∀ n ∈ T, ∀ i : ℤ, Anchor x i → (k : ℤ)^n ∣ c^[n+r] i) :
    Scaling k x c := by
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha 0
  obtain ⟨n,p,hn,hnp,hp',hr⟩ := ratios_repeat hk hv B r hT
  let f := fun i => c^[n+p+r] i - (k : ℤ)^p * c^[n+r] i
  have h0 : f 0 = 0 := by simp [f,Function.iterate_fixed hc.1]
  have he (i j : ℤ) (hi : Anchor x i) (hj : Anchor x j) (hij : i ≤ j)
      (hb : j-i ≤ B) : f i = f j := by
    obtain ⟨w,hw⟩ := interval_tile x i j hij
    have hlen : w.length ≤ B := by have := hw.1; omega
    have hdiv (l : ℕ) (hl : l ∈ T) : k^l ∣ (expand φ (l+r) w).length := by
      have h := dvd_sub (hd l hl j hj) (hd l hl i hi)
      rw [((hw.expandTile hc (l+r)).1),add_sub_cancel_left,← Nat.cast_pow] at h
      exact Int.natCast_dvd_natCast.mp h
    have hh : (expand φ (n+p+r) w).length = k^p * (expand φ (n+r) w).length := by
      calc
        _ = ((expand φ (n+p+r) w).length / k^(n+p)) * k^(n+p) :=
          (Nat.div_mul_cancel (hdiv _ hnp)).symm
        _ = (expand φ (n+r) w).length / k^n * (k^n*k^p) := by rw [hr w hlen,pow_add]
        _ = _ := by rw [← mul_assoc,Nat.div_mul_cancel (hdiv _ hn),mul_comm]
    unfold f
    rw [(hw.expandTile hc (n+p+r)).1,(hw.expandTile hc (n+r)).1,hh,Nat.cast_mul,Nat.cast_pow]
    ring
  refine ⟨n+r,p,hp',fun i hi => ?_⟩
  have hz : f i = f 0 := by
    rcases le_total i 0 with h|h
    · exact anchor_chain B hB f he hi (anchor_zero x) h
    · exact (anchor_chain B hB f he (anchor_zero x) hi h).symm
  rw [show n+r+p = n+p+r by omega]
  exact sub_eq_zero.mp (hz.trans h0)

lemma scaling_of_delay (hk : 2 ≤ k) (hp : isPrimitive φ) (hc : Cuts φ x c)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hd : Delay k x c) :
    Scaling k x c := by
  obtain ⟨r,hd⟩ := hd
  exact scaling_of_levels hk hp hc ha hv Set.infinite_univ r (fun n _ => hd n)

def Commutes (π : orbitClosure x → Odometer k) : Prop :=
  ∀ u v : orbitClosure x, v.val = shift (1 : ℤ) u.val →
    ∀ n, ((π v).val n).val = (((π u).val n).val + 1) % (k ^ n)

def point (x : ℤ → Fin m) (t : ℤ) : orbitClosure x := ⟨shift t x,orig x t⟩

variable {π : orbitClosure x → Odometer k}

lemma phase_step (he : Commutes π) (n : ℕ) (t : ℤ) :
    (↑((π (point x (t+1))).val n).val : ℤ) ≡
      ((π (point x t)).val n).val + 1 [ZMOD (k^n : ℕ)] := by
  have hh := he (point x t) (point x (t+1)) (shift_add _ _ _) n
  rw [hh,Int.natCast_emod,Nat.cast_add,Nat.cast_one]
  exact Int.emod_emod _ _

lemma phase (he : Commutes π) (n : ℕ) (t : ℤ) :
    (↑((π (point x t)).val n).val : ℤ) ≡
      ((π (point x 0)).val n).val + t [ZMOD (k^n : ℕ)] := by
  induction t using Int.induction_on with
  | zero => simp [Int.ModEq]
  | succ t ih =>
    apply (phase_step he n _).trans
    rw [← add_assoc]
    exact ih.add (Int.ModEq.refl _)
  | pred t ih =>
    have h := phase_step he n (-(t : ℤ)-1)
    rw [sub_add_cancel] at h
    have hh := (h.symm.trans ih).sub (Int.ModEq.refl 1)
    rw [add_sub_cancel_right,add_sub_assoc] at hh
    exact hh

lemma anchor_mod (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (hπ : Continuous π) (he : Commutes π) (n : ℕ) :
    ∃ j : ℕ, ∀ q ≥ j, ∀ i : ℤ, Anchor x i → (k : ℤ)^n ∣ c^[q] i := by
  let f := fun y : orbitClosure x => (π y).val n
  have hf : Continuous f := (continuous_apply n).comp (continuous_subtype_val.comp hπ)
  have ho : IsOpen (f ⁻¹' {f (point x 0)}) := (isOpen_discrete _).preimage hf
  obtain ⟨U,hU,hu⟩ := isOpen_induced_iff.mp ho
  have hx : x ∈ U := by
    have : point x 0 ∈ f ⁻¹' {f (point x 0)} := rfl
    rw [← hu] at this
    simpa [point] using this
  obtain ⟨I,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨p,hp⟩ := central hp ha
  obtain ⟨j,hl,hr⟩ := grows hc p hp (I.sup Int.natAbs)
  refine ⟨j,fun q hq i hi => ?_⟩
  have heq : f (point x (c^[q] i)) = f (point x 0) := by
    change point x (c^[q] i) ∈ f ⁻¹' {f (point x 0)}
    rw [← hu]
    apply hsub
    intro t ht
    have ht' : t.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ht
    change x (c^[q] i + t) ∈ V t
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [Function.iterate_add_apply,hc.anchor_match (hc.anchor hi s) j t (by omega) (by omega)]
    exact (hV t ht).2
  have h := phase he n (c^[q] i)
  unfold f at heq
  rw [heq,Int.modEq_iff_dvd,add_sub_cancel_left,Nat.cast_pow] at h
  exact h

lemma cell_phase (hπ : Continuous π) (he : Commutes π) (n : ℕ)
    {u : orbitClosure x} (h : u.val ∈ Cell x (k^n) a) :
    (↑((π u).val n).val : ℤ) ≡ ((π (point x 0)).val n).val + a [ZMOD (k^n : ℕ)] := by
  let S := {z : Fin (k^n) | (z.val : ℤ) ≡ ((π (point x 0)).val n).val + a [ZMOD (k^n : ℕ)]}
  let T := {v : orbitClosure x | (π v).val n ∈ S}
  have hc : IsClosed (orbitClosure x) := isClosed_closure
  have ht : IsClosed T := (isClosed_discrete S).preimage
    ((continuous_apply n).comp (continuous_subtype_val.comp hπ))
  have hs : u.val ∈ Subtype.val '' T := by
    refine closure_minimal ?_ (hc.isClosedMap_subtype_val _ ht) h
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨point x i,(phase he n i).trans (hi.add_left _),rfl⟩
  obtain ⟨v,hv,hvu⟩ := hs
  obtain rfl := Subtype.ext hvu
  exact hv

lemma cell_zero (hπ : Continuous π) (he : Commutes π) {u : orbitClosure x}
    (h : ∀ n : ℕ, u.val ∈ Cell x (k^n) 0) : π u = π (point x 0) := by
  apply Subtype.ext
  funext n
  have h1 := cell_phase hπ he n (h n)
  rw [add_zero] at h1
  exact Fin.ext ((Int.natCast_modEq_iff.mp h1).eq_of_lt_of_lt
    ((π u).val n).isLt ((π (point x 0)).val n).isLt)

lemma zero_templates (h : finiteOdometerFactor k x) :
    ∃ S : Set (ℤ → Fin m), S.Finite ∧ ∀ R : ℕ, ∃ n : ℕ,
      ∀ i : ℤ, (k : ℤ)^n ∣ i → ∃ w ∈ S, Same R (shift i x) w := by
  obtain ⟨π,hπ,_,he,hf⟩ := h
  let S := Subtype.val '' {u : orbitClosure x | π u = π (point x 0)}
  refine ⟨S, (hf _).image _, ?_⟩
  intro R
  let U := ⋃ w ∈ S, cylinder (Finset.Ico (-(R : ℤ)) (2*(R : ℤ))) w
  have hU : IsOpen U := isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_cylinder _ _
  let T := fun n : ℕ => Cell x (k^n) 0 ∩ Uᶜ
  have ht : ∀ n, IsClosed (T n) := fun _ => isClosed_closure.inter hU.isClosed_compl
  have hex : ∃ n : ℕ, Cell x (k^n) 0 ⊆ U := by
    by_contra! hh
    have hne (n : ℕ) : (T n).Nonempty := by
      obtain ⟨w,hw,hu⟩ := not_subset.mp (hh n)
      exact ⟨w,hw,hu⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n _ h => ⟨lower (Nat.le_succ n) h.1,h.2⟩) hne (ht 0).isCompact ht
    have hc : ∀ n : ℕ, y ∈ Cell x (k^n) 0 := fun n => (mem_iInter.mp hy n).1
    have hmem : y ∈ S :=
      ⟨⟨y,cellSub (hc 0)⟩,cell_zero hπ he (u := ⟨y,cellSub (hc 0)⟩) hc,rfl⟩
    exact (mem_iInter.mp hy 0).2 (mem_iUnion₂.mpr ⟨y,hmem,fun _ _ => rfl⟩)
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,fun i hi => ?_⟩
  have hm : shift i x ∈ Cell x (k^n) 0 :=
    cellChange dvd_rfl (Int.modEq_zero_iff_dvd.mpr (by rwa [Nat.cast_pow])) (inCell x _ _)
  obtain ⟨w,hw,hc⟩ := mem_iUnion₂.mp (hn hm)
  exact ⟨w,hw,fun t h1 h2 => hc t (Finset.mem_Ico.mpr ⟨h1,h2⟩)⟩

def FewResidues (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∃ B D : ℕ, ∀ n : ℕ, ∃ f : Fin B → ℤ, ∀ i : ℤ, Anchor x i →
    ∃ s, c^[n+D] i ≡ f s [ZMOD (k : ℤ)^n]

lemma mod_anchor_chain (B : ℕ)
    (hB : ∀ z : ℤ, ∃ i j : ℤ, Anchor x i ∧ Anchor x j ∧ i ≤ z ∧ z < j ∧ j-i ≤ B)
    (hc : Cuts φ x c) {s t : ℕ} {Q : ℤ}
    (he : ∀ i j : ℤ, Anchor x i → Anchor x j → i ≤ j → j-i ≤ B →
      c^[s] j - c^[s] i ≡ c^[t] j - c^[t] i [ZMOD Q]) :
    ∀ i, Anchor x i → c^[s] i ≡ c^[t] i [ZMOD Q] := by
  let f := fun i => (c^[s] i - c^[t] i) % Q
  have hh (i j : ℤ) (hi : Anchor x i) (hj : Anchor x j) (hij : i ≤ j)
      (hb : j-i ≤ B) : f i = f j := by
    change c^[s] i - c^[t] i ≡ c^[s] j - c^[t] j [ZMOD Q]
    rw [Int.modEq_iff_dvd]
    convert (he _ _ hi hj hij hb).symm.dvd using 1
    ring
  intro i hi
  have hz : f i = f 0 := by
    rcases le_total i 0 with h|h
    · exact anchor_chain B hB f hh hi (anchor_zero x) h
    · exact (anchor_chain B hB f hh (anchor_zero x) hi h).symm
  have heq : c^[s] i - c^[t] i ≡ 0 [ZMOD Q] := by
    change f i = 0 % Q
    rw [hz]
    simp [f,Function.iterate_fixed hc.1]
  exact Int.modEq_iff_dvd.mpr (by simpa using heq.dvd)

lemma bounded_wait (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (hπ : Continuous π) (he : Commutes π) (B : ℕ) :
    ∃ P : ℕ, ∀ n d : ℕ, (∃ f : Fin B → ℤ, ∀ i : ℤ, Anchor x i →
      ∃ s, c^[d] i ≡ f s [ZMOD (k : ℤ)^n]) →
      ∀ i : ℤ, Anchor x i → (k : ℤ)^n ∣ c^[d+P] i := by
  obtain ⟨L,hL⟩ := anchor_bounds hc hp ha 0
  let W := {w : List (Fin m) | w.length ≤ L ∧
    ∃ i j, Anchor x i ∧ Anchor x j ∧ Tile x i j w}
  have hw : W.Finite := (short_words m L).subset fun _ h => h.1
  let : Fintype W := hw.fintype
  let P := Fintype.card (W → Fin B × Fin B)
  refine ⟨P,fun n d h i hi => ?_⟩
  obtain ⟨f,hf⟩ := h
  let Q := (k : ℤ)^n
  have labels (s : Fin (P+1)) (w : W) :
      ∃ t : Fin B × Fin B, ((expand φ (d+s.val) w.val).length : ℤ) ≡
        f t.1 - f t.2 [ZMOD Q] := by
    obtain ⟨a,b,h1,h2,h3⟩ := w.property.2
    obtain ⟨p,hp⟩ := hf _ (hc.anchor h1 s.val)
    obtain ⟨q,hq⟩ := hf _ (hc.anchor h2 s.val)
    have hz := hq.sub hp
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      (h3.expandTile hc _).1,add_sub_cancel_left] at hz
    exact ⟨(q,p),hz⟩
  choose F hF using labels
  obtain ⟨s,t,hst,heq⟩ : ∃ s t, s < t ∧ F s = F t := by
    obtain ⟨s,t,hst,hst'⟩ := Fintype.exists_ne_map_eq_of_card_lt F
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self P)
    rcases lt_or_gt_of_ne hst with h|h
    · exact ⟨_,_,h,hst'⟩
    · exact ⟨_,_,h,hst'.symm⟩
  have hbase : ∀ a, Anchor x a →
      c^[d+s.val] a ≡ c^[d+t.val] a [ZMOD Q] := by
    apply mod_anchor_chain L hL hc
    intro a b h1 h2 hab hlen
    obtain ⟨w,hw⟩ := interval_tile x a b hab
    have hwl : w ∈ W := ⟨by have := hw.1; omega,a,b,h1,h2,hw⟩
    have eq := hF s ⟨w,hwl⟩
    rw [heq] at eq
    rw [(hw.expandTile hc (d+s.val)).1, (hw.expandTile hc (d+t.val)).1,
      add_sub_cancel_left, add_sub_cancel_left]
    exact eq.trans (hF t ⟨w,hwl⟩).symm
  have hst' : s.val < t.val := hst
  have repeatMod (a : ℕ) (hge : d+s.val ≤ a) :
      c^[a] i ≡ c^[a+(t.val-s.val)] i [ZMOD Q] := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [show d+s.val+b+(t.val-s.val) = d+t.val+b by omega,
      Function.iterate_add_apply c (d+s.val) b, Function.iterate_add_apply c (d+t.val) b]
    exact hbase _ (hc.anchor hi b)
  obtain ⟨J,hJ⟩ := anchor_mod hc hp ha hπ he n
  have step (l : ℕ) : c^[d+P] i ≡ c^[d+P+(t.val-s.val)*l] i [ZMOD Q] := by
    induction l with
    | zero => simp [Int.ModEq]
    | succ l ih =>
      rw [Nat.mul_succ,← Nat.add_assoc (d+P)]
      exact ih.trans (repeatMod _ (by omega))
  have hle : J ≤ d+P+(t.val-s.val)*J := by
    have := Nat.le_mul_of_pos_left J (show 0 < t.val-s.val by omega)
    omega
  exact Int.modEq_zero_iff_dvd.mp ((step J).trans (Int.modEq_zero_iff_dvd.mpr (hJ _ hle i hi)))

lemma delay_of_few (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (hπ : Continuous π) (he : Commutes π) (h : FewResidues k x c) : Delay k x c := by
  obtain ⟨B,D,h⟩ := h
  obtain ⟨P,hP⟩ := bounded_wait hc hp ha hπ he B
  refine ⟨D+P,fun n => ?_⟩
  rw [← Nat.add_assoc]
  exact hP n _ (h n)

lemma linear_delay (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hπ : Continuous π) (he : Commutes π) :
    ∃ P : ℕ, ∀ (n : ℕ) (i : ℤ), Anchor x i → (k : ℤ)^n ∣ c^[P*n] i := by
  obtain ⟨P,hP⟩ := bounded_wait hc hp ha hπ he k
  have hk0 : 0 < k := by omega
  refine ⟨P,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    apply hP
    refine ⟨fun a => (k : ℤ)^n * a.val,fun i hi => ?_⟩
    obtain ⟨q,hq⟩ := ih _ hi
    refine ⟨remFin hk0 q, ?_⟩
    rw [hq, pow_succ, Int.modEq_iff_dvd, ← mul_sub]
    exact mul_dvd_mul_left _ (remFin_mod hk0 q).dvd

lemma lower_growth (hp : isPrimitive φ) (hv : isPerronValue φ k) :
    ∃ s : ℕ, ∀ n : ℕ, ∀ a : Fin m, k^n ≤ (expand φ (n+s) [a]).length := by
  obtain ⟨s,_,hs⟩ := hp
  obtain ⟨v,hv,he⟩ := hv
  refine ⟨s,fun n a => ?_⟩
  have h : ∃ b : Fin m, k^n ≤ (expand φ n [b]).length := by
    by_contra! hh
    have ht : ∑ b : Fin m, ((expand φ n [b]).length : ℝ) * v b <
        ∑ b : Fin m, (k : ℝ)^n * v b :=
      Finset.sum_lt_sum_of_nonempty ⟨a,Finset.mem_univ _⟩ (fun b _ =>
        mul_lt_mul_of_pos_right (by exact_mod_cast hh b) (hv b))
    rw [perronSum he,← Finset.mul_sum] at ht
    exact lt_irrefl _ ht
  obtain ⟨b,hb⟩ := h
  obtain ⟨u,w,hw⟩ := List.append_of_mem (hs a b)
  change expand φ s [a] = _ at hw
  rw [expand_add,hw,List.append_cons,expand_append,expand_append,
    List.length_append,List.length_append]
  omega

lemma Cuts.biggap (hc : Cuts φ x c) (hp : isPrimitive φ) (hv : isPerronValue φ k) :
    ∃ s : ℕ, ∀ (n : ℕ) (i : ℤ), c^[n+s] i + (k : ℤ)^n ≤ c^[n+s] (i+1) := by
  obtain ⟨s,hs⟩ := lower_growth hp hv
  refine ⟨s,fun n i => ?_⟩
  rw [(hc.tile (n+s) i).1]
  exact add_le_add_right (by exact_mod_cast hs n (x i)) _

lemma Cuts.upper (hc : Cuts φ x c) (hv : isPerronValue φ k) (s : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (i : ℤ), -(↑(C * i.natAbs) : ℤ) * (k : ℤ)^n ≤ c^[n+s] i ∧
      c^[n+s] i ≤ (↑(C * i.natAbs) : ℤ) * (k : ℤ)^n := by
  obtain ⟨C,hC⟩ := perronBound hv
  refine ⟨C*k^s,fun n i => ?_⟩
  have hh (a b : ℤ) (hab : a ≤ b) (hd : b-a = (i.natAbs : ℤ)) :
      c^[n+s] b - c^[n+s] a ≤ (↑(C*k^s*i.natAbs) : ℤ)*(k : ℤ)^n := by
    obtain ⟨w,hw⟩ := interval_tile x a b hab
    have hl : w.length = i.natAbs := by have := hw.1; omega
    have hu := hC (n+s) w
    rw [hl,pow_add] at hu
    rw [(hw.expandTile hc _).1,add_sub_cancel_left]
    have he : (expand φ (n+s) w).length ≤ C*k^s*i.natAbs*k^n := by
      refine hu.trans_eq ?_
      ring
    exact_mod_cast he
  have hz := Function.iterate_fixed hc.1 (n+s)
  have h0 : 0 ≤ (↑(C*k^s*i.natAbs) : ℤ)*(k : ℤ)^n := by positivity
  rw [neg_mul]
  rcases le_total i 0 with h|h
  · have h1 := hh i 0 h (by omega)
    have h2 := (hc.2.1.iterate (n+s)).monotone h
    omega
  · have h1 := hh 0 i h (by omega)
    have h2 := (hc.2.1.iterate (n+s)).monotone h
    omega

lemma Tile.pair (x : ℤ → Fin m) (i : ℤ) : Tile x i (i+1+1) [x i,x (i+1)] :=
  (Tile.single x i).append (Tile.single x (i+1))

lemma pair_reps (x : ℤ → Fin m) :
    ∃ B : ℕ, ∀ i : ℤ, ∃ j : ℤ,
      j.natAbs ≤ B ∧ (j+1+1).natAbs ≤ B ∧ x i = x j ∧ x (i+1) = x (j+1) := by
  let f := fun i => (x i, x (i+1))
  let := (toFinite (range f)).fintype
  obtain ⟨r,hr⟩ := (rangeFactorization_surjective (f := f)).hasRightInverse
  let g := fun a => max (r a).natAbs (r a+1+1).natAbs
  refine ⟨Finset.univ.sup g,fun i => ?_⟩
  let z := rangeFactorization f i
  have hl : g z ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ _)
  have he : f i = f (r z) := congrArg Subtype.val (hr z).symm
  exact ⟨r z, (le_max_left _ _).trans hl,(le_max_right _ _).trans hl,
    congrArg Prod.fst he, congrArg Prod.snd he⟩

lemma period_test (hc : Cuts φ x c) (hp : isPrimitive φ) (hv : isPerronValue φ k)
    (hi : (orbitClosure x).Infinite) :
    ∃ A : ℕ, ∀ (n : ℕ) (d : ℤ), 0 < d → d ≤ (k : ℤ)^n →
      (∀ t : ℤ, -(A : ℤ)*k^n ≤ t → t < (A : ℤ)*k^n → x (t+d) = x t) → False := by
  obtain ⟨s,hs⟩ := hc.biggap hp hv
  obtain ⟨C,hC⟩ := hc.upper hv s
  obtain ⟨B,hB⟩ := pair_reps x
  let A := C*B
  refine ⟨A,fun n d hd hdk hper => ?_⟩
  apply hi
  apply periodic_finite hd
  intro z
  obtain ⟨i,hil,hir⟩ := locate (hc.2.1.iterate (n+s)) (Function.iterate_fixed hc.1 _) z
  obtain ⟨j,hj,hj',he,he'⟩ := hB i
  have u := (Tile.pair x i).expandTile hc (n+s)
  rw [he,he'] at u
  have v := (Tile.pair x j).expandTile hc (n+s)
  have hright := hs n (i+1)
  let t := c^[n+s] j - c^[n+s] i + z
  have hlo : c^[n+s] j ≤ t := by unfold t; omega
  have heq := v.1
  have heq' := u.1
  have hh : t < c^[n+s] (j+1+1) := by unfold t; omega
  have hbo (b : ℤ) (hb : b.natAbs ≤ B) :
      (↑(C*b.natAbs) : ℤ) * (k : ℤ)^n ≤ (A : ℤ) * k^n :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hb)) (by positivity)
  have ht := hper t (by
    have e := (hC n j).1
    rw [neg_mul] at e ⊢
    have := hbo j hj
    omega) (hh.trans_le ((hC n _).2.trans (hbo _ hj')))
  rw [← u.agree v (z+d) (by omega) (by omega),← u.agree v z hil (by omega),← add_assoc]
  exact ht

def PatternsAt (k : ℕ) (x : ℤ → Fin m) (C B n l : ℕ) : Prop :=
  ∃ g : ℤ → Fin B, ∀ a b : ℤ, (k : ℤ)^l ∣ a → (k : ℤ)^l ∣ b → g a = g b →
    ∀ t : ℤ, -(C : ℤ) * k^n ≤ t → t < (C : ℤ) * k^n → x (a+t) = x (b+t)

lemma automatic_patterns (hk : 2 ≤ k) (h : isAutomatic k x) (C : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, PatternsAt k x C B n n := by
  obtain ⟨p,ψ,w,f,hu,hf,hx⟩ := h
  let I := Ico (-(C : ℤ)) (C : ℤ)
  let e := Fintype.equivFin (I → Fin p)
  refine ⟨Fintype.card (I → Fin p),fun n => ?_⟩
  let d := (k : ℤ)^n
  have hk0 : 0 < k := by omega
  have hd : 0 < d := by unfold d; positivity
  let g := fun a : ℤ => e (fun i => w (a/d+i.val))
  refine ⟨g,fun a b ha hb he t hl hr => ?_⟩
  have hi : t / d ∈ I := ⟨(Int.le_ediv_iff_mul_le hd).mpr hl,(Int.ediv_lt_iff_lt_mul hd).mpr hr⟩
  have hw := congrFun (e.injective he) ⟨_,hi⟩
  have hh := uniform_block hk0 hu hf hw n (t%d) (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos t hd)
  have eq (z : ℤ) (hz : d ∣ z) : d * (z/d + t/d) + t%d = z+t := by
    rw [mul_add,Int.mul_ediv_cancel' hz,add_assoc,add_comm (d*(t/d)),Int.emod_add_mul_ediv]
  rw [hx,hx,← eq a ha,← eq b hb,hh]

lemma factor_patterns (h : finiteOdometerFactor k x) (C : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ l : ℕ, PatternsAt k x C B n l := by
  classical
  obtain ⟨S,hS,h⟩ := zero_templates h
  let := hS.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S,fun n => ?_⟩
  obtain ⟨l,hl⟩ := h (C * k^n)
  have ex (a : ℤ) : ∃ w : S, (k : ℤ)^l ∣ a → Same (C*k^n) (shift a x) w.val := by
    by_cases ha : (k : ℤ)^l ∣ a
    · obtain ⟨w,hw,he⟩ := hl a ha
      exact ⟨⟨w,hw⟩,fun _ => he⟩
    · obtain ⟨w,hw,_⟩ := hl 0 (dvd_zero _)
      exact ⟨⟨w,hw⟩,fun h => (ha h).elim⟩
  choose g hg using ex
  refine ⟨l,fun a => e (g a),fun a b ha hb he t ht ht' => ?_⟩
  have h1 : -(↑(C*k^n : ℕ) : ℤ) ≤ t := by simpa [neg_mul] using ht
  have h2 : t < 2*(↑(C*k^n : ℕ) : ℤ) := by
    have : t < (↑(C*k^n : ℕ) : ℤ) := by simpa using ht'
    omega
  have heq := e.injective he
  have ha' := hg a ha t h1 h2
  rw [heq] at ha'
  exact ha'.trans (hg b hb t h1 h2).symm

def Sparse (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) (B D n l : ℕ) : Prop :=
  ∃ f : Fin B → ℤ, ∀ i : ℤ, Anchor x i → ∀ r : ℤ, 0 ≤ r → r < (k : ℤ)^n →
    c^[n+D] i ≡ r [ZMOD (k : ℤ)^l] → ∃ a, r = f a

lemma wide (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ) (hv : isPerronValue φ k)
    (A : ℕ) : ∃ D : ℕ, ∀ n : ℕ, c^[n+D] (-1) ≤ -(↑(A+1 : ℕ) : ℤ)*k^n ∧
      (↑(A+1 : ℕ) : ℤ)*k^n ≤ c^[n+D] 1 := by
  obtain ⟨s,hs⟩ := hc.biggap hp hv
  refine ⟨A+s,fun n => ?_⟩
  have h1 := hs (n+A) (-1)
  have h2 := hs (n+A) 0
  norm_num [Function.iterate_fixed hc.1] at h1 h2
  have h3 : ((↑(A+1 : ℕ) : ℤ))*k^n ≤ (k : ℤ)^(n+A) := by
    rw [add_comm n A,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_pow_self hk : A < k^A)) (by positivity)
  rw [← Nat.add_assoc,neg_mul]
  omega

lemma sparse_from_patterns (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) :
    ∃ C D : ℕ, ∀ B n l : ℕ, PatternsAt k x C B n l → Sparse k x c B D n l := by
  classical
  obtain ⟨A,hA⟩ := period_test hc hp hv hi
  obtain ⟨D,hD⟩ := wide hk hc hp hv A
  refine ⟨A+1,D,fun B n l hh => ?_⟩
  obtain ⟨g,hg⟩ := hh
  let P := fun (b : Fin B) (r : ℤ) => ∃ i, Anchor x i ∧ 0 ≤ r ∧ r < (k : ℤ)^n ∧
    c^[n+D] i ≡ r [ZMOD (k : ℤ)^l] ∧ g (c^[n+D] i-r) = b
  have hsep (b : Fin B) (r s : ℤ) (h : P b r) (h' : P b s) : ¬ s < r := by
    rintro hlt
    obtain ⟨i,h1,hr,hr',hrm,hi'⟩ := h
    obtain ⟨j,h2,hs,hs',hsm,hj'⟩ := h'
    apply hA n (r-s) (by omega) (by omega)
    intro t ht ht'
    have hLo := (hD n).1
    have hHi := (hD n).2
    rw [Nat.cast_add,Nat.cast_one,neg_mul,add_mul,one_mul] at hLo
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hHi
    rw [neg_mul] at ht
    have hq := hg _ _ hrm.symm.dvd hsm.symm.dvd (hi'.trans hj'.symm) (r+t)
      (by rw [Nat.cast_add,Nat.cast_one,neg_mul,add_mul,one_mul]; omega)
      (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; omega)
    rw [show c^[n+D] i-r+(r+t) = c^[n+D] i+t by ring,
        show c^[n+D] j-s+(r+t) = c^[n+D] j+(t+(r-s)) by ring,
        hc.anchor_match h1 _ _ (by omega) (by omega),
        hc.anchor_match h2 _ _ (by omega) (by omega)] at hq
    exact hq.symm
  have hex (b : Fin B) : ∃ r : ℤ, ∀ s : ℤ, P b s → s = r := by
    by_cases h : ∃ r, P b r
    · obtain ⟨r,hr⟩ := h
      exact ⟨r,fun s hs => le_antisymm (le_of_not_gt (hsep b _ _ hs hr))
        (le_of_not_gt (hsep b _ _ hr hs))⟩
    · exact ⟨0,fun s hs => (h ⟨s,hs⟩).elim⟩
  choose f hf using hex
  exact ⟨f,fun i h1 r hr hr' hrm => ⟨_,hf _ r ⟨i,h1,hr,hr',hrm,rfl⟩⟩⟩

lemma automatic_few (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) (h : isAutomatic k x) :
    FewResidues k x c := by
  obtain ⟨C,D,he⟩ := sparse_from_patterns hk hc hp hv hi
  obtain ⟨B,hB⟩ := automatic_patterns hk h C
  refine ⟨B,D,fun n => ?_⟩
  obtain ⟨f,hf⟩ := he _ _ _ (hB n)
  refine ⟨f,fun i hi => ?_⟩
  have hk0 : 0 < k := by omega
  have hK : 0 < (k : ℤ)^n := by positivity
  let t := c^[n+D] i
  have hmod : t ≡ t % (k : ℤ)^n [ZMOD (k : ℤ)^n] := (Int.emod_emod _ _).symm
  obtain ⟨a,ha⟩ := hf i hi _ (Int.emod_nonneg _ hK.ne') (Int.emod_lt_of_pos t hK) hmod
  exact ⟨a,by rw [← ha]; exact hmod⟩

lemma factor_sparse (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) (h : finiteOdometerFactor k x) :
    ∃ B D : ℕ, ∀ n : ℕ, ∃ l : ℕ, Sparse k x c B D n l := by
  obtain ⟨C,D,he⟩ := sparse_from_patterns hk hc hp hv hi
  obtain ⟨B,hB⟩ := factor_patterns h C
  refine ⟨B,D,fun n => ?_⟩
  obtain ⟨l,hl⟩ := hB n
  exact ⟨l,he B n l hl⟩

lemma scaling_of_automatic (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hf : isFixedWord φ x) (ha : isAdmissible φ x) (hv : isPerronValue φ k)
    (hi : (orbitClosure x).Infinite) (h : isAutomatic k x) : Scaling k x c := by
  obtain ⟨_,hπ,_,he,_⟩ := forward hk hp hf ha hi h
  apply scaling_of_delay hk hp hc ha hv
  exact delay_of_few hc hp ha hπ he (automatic_few hk hc hp hv hi h)

lemma delay_of_scaling (hc : Cuts φ x c) (hs : Scaling k x c) : Delay k x c := by
  obtain ⟨r,p,hp,h⟩ := hs
  refine ⟨r+p,fun n i hi => ?_⟩
  let q := n/p+1
  have ht : n ≤ p*q ∧ p*q ≤ n+p := by
    have hh := Nat.div_add_mod n p
    have hr := Nat.mod_lt n hp
    unfold q
    rw [Nat.mul_succ]
    omega
  have ex : ∃ t, n+(r+p) = p*q+r+t := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨t,he⟩ := ex
  rw [he,Function.iterate_add_apply c (p*q+r) t,Function.iterate_add_apply c (p*q) r,
    iter_scale hc r p h (hc.anchor hi t),Nat.cast_pow,← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht.1) _

theorem automatic_iff_delay (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hf : isFixedWord φ x) (ha : isAdmissible φ x) (hv : isPerronValue φ k)
    (hi : (orbitClosure x).Infinite) : isAutomatic k x ↔ Delay k x c :=
  ⟨fun h => delay_of_scaling hc (scaling_of_automatic hk hc hp hf ha hv hi h),
    fun h => uniformize hk hp hc ha (scaling_of_delay hk hp hc ha hv h)⟩

theorem automatic_of_few (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (h : finiteOdometerFactor k x)
    (hb : FewResidues k x c) : isAutomatic k x := by
  obtain ⟨_,hπ,_,he,_⟩ := h
  exact uniformize hk hp hc ha (scaling_of_delay hk hp hc ha hv (delay_of_few hc hp ha hπ he hb))

def Err (φ : Fin m → List (Fin m)) (k : ℕ) (w : List (Fin m)) : ℤ :=
  ((w.flatMap φ).length : ℤ) - (k : ℤ) * w.length

lemma Err.append (φ : Fin m → List (Fin m)) (k : ℕ) (u v : List (Fin m)) :
    Err φ k (u ++ v) = Err φ k u + Err φ k v := by
  simp only [Err,List.flatMap_append,List.length_append,Nat.cast_add]
  ring

def OneError (φ : Fin m → List (Fin m)) (k : ℕ) (t : ℤ) : Prop :=
  ∀ a, Err φ k (φ a) = t * Err φ k [a]

lemma error_flat {t : ℤ} (h : OneError φ k t) (w : List (Fin m)) :
    Err φ k (w.flatMap φ) = t * Err φ k w := by
  induction w with
  | nil => simp [Err]
  | cons a w ih =>
    rw [List.flatMap_cons,Err.append,h,ih,show a :: w = [a] ++ w from rfl,Err.append,mul_add]

lemma error_iteration (hc : Cuts φ x c) {t : ℤ} (h : OneError φ k t) (i : ℤ) (n : ℕ) :
    c^[n+1] i - (k : ℤ) * c^[n] i = t^n * (c i - (k : ℤ)*i) := by
  have step (z : ℤ) : c (c z) - (k : ℤ)*c z = t*(c z - (k : ℤ)*z) := by
    let f := fun a => c (c a) - (k : ℤ)*c a - t*(c a - (k : ℤ)*a)
    have aux (a b : ℤ) (hab : a ≤ b) : f a = f b := by
      obtain ⟨w,hw⟩ := interval_tile x a b hab
      have h1 := hw.1
      have h2 := (hw.map hc).1
      have h3 := ((hw.map hc).map hc).1
      have hh := error_flat h w
      unfold Err at hh
      unfold f
      rw [h3,h2,h1]
      linear_combination -hh
    have h0 : f 0 = 0 := by simp [f,hc.1]
    apply sub_eq_zero.mp
    rcases le_total z 0 with hz|hz
    · exact (aux _ _ hz).trans h0
    · exact (aux _ _ hz).symm.trans h0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← ih]
    simp only [Function.iterate_succ_apply']
    exact step _

lemma error_unit (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hπ : Continuous π) (he : Commutes π)
    {t : ℤ} (h : OneError φ k t) (hg : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬p ∣ t.natAbs) :
    Scaling k x c := by
  obtain ⟨p,hp',hpk,hpt⟩ := hg
  refine ⟨0,1,by decide,fun i hi => ?_⟩
  let z := c i - (k : ℤ)*i
  let n := z.natAbs
  obtain ⟨j,hj⟩ := anchor_mod hc hp ha hπ he n
  have hd := dvd_sub (hj (j+1) (by omega) i hi)
    (dvd_mul_of_dvd_right (hj j le_rfl i hi) (k : ℤ))
  rw [error_iteration hc h,← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at hd
  have hpn : p^n ∣ n := ((hp'.coprime_iff_not_dvd.mpr hpt).pow n j).dvd_of_dvd_mul_left
    ((pow_dvd_pow_of_dvd hpk n).trans hd)
  have hn : n = 0 := by
    by_contra hne
    exact (Nat.lt_pow_self hp'.one_lt : n < p^n).not_ge (Nat.le_of_dvd (by omega) hpn)
  have hz : c i = (k : ℤ) * i := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn)
  simpa using hz

lemma prime_missing (hk : 2 ≤ k) (hs : Squarefree k) {t : ℤ} (ht : t.natAbs < k)
    (hne : t ≠ 0) : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ ¬p ∣ t.natAbs := by
  by_contra! h
  have ht0 : t.natAbs ≠ 0 := Int.natAbs_pos.mpr hne |>.ne'
  have hsub : k.primeFactors ⊆ t.natAbs.primeFactors := by
    intro a ha
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ha
    exact Nat.mem_primeFactors.mpr ⟨hp,h a hp hd,ht0⟩
  have hk0 : k ≠ 0 := by omega
  have h1 := (Nat.dvd_pow_self_iff hk0 ht0).mpr hsub
  exact ht.not_ge (Nat.le_of_dvd (by omega) ((hs.dvd_pow_iff_dvd hk0).mp h1))

lemma squarefree_step (hk : 2 ≤ k) (hs : Squarefree k) (hc : Cuts φ x c)
    (hp : isPrimitive φ) (ha : isAdmissible φ x) (hπ : Continuous π) (he : Commutes π)
    {t : ℤ} (h : OneError φ k t) (ht : t.natAbs < k) :
    Scaling k x c := by
  by_cases h0 : t = 0
  · refine ⟨1,1,by decide,fun i _ => ?_⟩
    have hh := error_iteration hc h i 1
    rw [h0,pow_one,zero_mul] at hh
    simpa using sub_eq_zero.mp hh
  exact error_unit hc hp ha hπ he h (prime_missing hk hs ht h0)

section Binary

variable {ψ : Fin 2 → List (Fin 2)} {w : ℤ → Fin 2}

lemma two_counts (v : List (Fin 2)) :
    (v.length : ℤ) = (v.count 0 : ℤ) + v.count 1 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    fin_cases a <;> simp <;> omega

lemma two_error (v : List (Fin 2)) :
    Err ψ k v = (v.count 0 : ℤ)*Err ψ k [0] + (v.count 1 : ℤ)*Err ψ k [1] := by
  induction v with
  | nil => simp [Err]
  | cons a v ih =>
    rw [show a :: v = [a] ++ v from rfl, Err.append, ih]
    fin_cases a <;> simp <;> ring

lemma offdiag (hp : isPrimitive ψ) {a b : Fin 2} (hab : a ≠ b) : b ∈ ψ a := by
  by_contra hn
  have h (n : ℕ) : ∀ s ∈ iterateLetter ψ n a, s = a := by
    induction n with
    | zero => simp [iterateLetter]
    | succ n ih =>
      intro s hs
      rw [iterateLetter,Function.iterate_succ_apply'] at hs
      obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp hs
      rw [ih t ht] at hs
      by_contra he
      have : s = b := by omega
      exact hn (this ▸ hs)
  obtain ⟨n,_,h'⟩ := hp
  exact hab (h n b (h' a b)).symm

lemma diag (hc : Cuts ψ w c) : w 0 ∈ ψ (w 0) := by
  have h := hc.2.2 0
  have hlen : 0 < (ψ (w 0)).length := by
    have h1 := h.1
    have h2 := hc.2.1 (show (0 : ℤ) < 0+1 by decide)
    omega
  have hh := h.2 0 hlen
  rw [hc.1,Nat.cast_zero,add_zero] at hh
  exact (congrArg (fun a => a ∈ ψ (w 0)) hh).mpr (List.getElem_mem hlen)

lemma two_scalar (hc : Cuts ψ w c) (hp : isPrimitive ψ) (hv : isPerronValue ψ k) :
    ∃ t : ℤ, OneError ψ k t ∧ t.natAbs < k := by
  obtain ⟨v,hv,he⟩ := hv
  let a := (ψ 0).count 0
  let b := (ψ 1).count 0
  let d := (ψ 0).count 1
  let e := (ψ 1).count 1
  have hb : 0 < b := List.count_pos_iff.mpr (offdiag hp (by decide))
  have hd : 0 < d := List.count_pos_iff.mpr (offdiag hp (by decide))
  have h1 := he 0
  have h2 := he 1
  rw [Fin.sum_univ_two] at h1 h2
  change (a : ℝ)*v 0 + b*v 1 = k*v 0 at h1
  change (d : ℝ)*v 0 + e*v 1 = k*v 1 at h2
  have ha : a < k := by
    have h3 : (a : ℝ)*v 0 < k*v 0 := by
      rw [← h1]; exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hb) (hv 1))
    exact_mod_cast lt_of_mul_lt_mul_right h3 (hv 0).le
  have he' : e < k := by
    have h3 : (e : ℝ)*v 1 < k*v 1 := by
      rw [← h2]; exact lt_add_of_pos_left _ (mul_pos (by exact_mod_cast hd) (hv 0))
    exact_mod_cast lt_of_mul_lt_mul_right h3 (hv 1).le
  have hdiag : 0 < a + e := by
    have h := List.count_pos_iff.mpr (diag hc)
    rcases (show w 0 = 0 ∨ w 0 = 1 by omega) with h0|h0
    · rw [h0] at h
      exact Nat.add_pos_left h _
    · rw [h0] at h
      exact Nat.add_pos_right _ h
  have hdet : ((k : ℤ)-a)*(k-e) = (b : ℤ)*d := by
    have heq : ((k : ℝ)-a)*(k-e) = (b : ℝ)*d := by
      apply mul_right_cancel₀ (hv 0).ne'
      linear_combination (e-(k : ℝ))*h1 - (b : ℝ)*h2
    exact_mod_cast heq
  refine ⟨(a : ℤ)+e-k,?_,by omega⟩
  have h0 : Err ψ k [0] = (a : ℤ)+d-k := by
    simp [Err,two_counts,a,d]
  have h1' : Err ψ k [1] = (b : ℤ)+e-k := by
    simp [Err,two_counts,b,e]
  intro t
  rw [two_error (ψ t)]
  fin_cases t
  · change (a : ℤ)*Err ψ k [0] + (d : ℤ)*Err ψ k [1] = _ * Err ψ k [0]
    rw [h0,h1']
    linear_combination -hdet
  · change (b : ℤ)*Err ψ k [0] + (e : ℤ)*Err ψ k [1] = _ * Err ψ k [1]
    rw [h0,h1']
    linear_combination -hdet

theorem binary_squarefree (hk : 2 ≤ k) (hs : Squarefree k)
    (hp : isPrimitive ψ) (hf : isFixedWord ψ w) (ha : isAdmissible ψ w)
    (hv : isPerronValue ψ k) (hi : (orbitClosure w).Infinite) :
    isAutomatic k w ↔ finiteOdometerFactor k w := by
  refine ⟨forward hk hp hf ha hi, ?_⟩
  rintro ⟨π,hπ,_,he,_⟩
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  obtain ⟨t,ht,hle⟩ := two_scalar hc hp hv
  exact uniformize hk hp hc ha (squarefree_step hk hs hc hp ha hπ he ht hle)

end Binary

lemma Tile.drop_end (h : Tile x i j (u++v)) : Tile x i (i+u.length) u := by
  refine ⟨rfl,fun t ht => ?_⟩
  rw [h.2 t (by rw [List.length_append]; omega),List.getElem_append_left ht]

lemma prefix_cut (hc : Cuts φ x c) {p : ℕ} (h : expand φ p [x i] = u ++ v) (n : ℕ) :
    c^[n] (c^[p] i + u.length) = c^[n+p] i + (expand φ n u).length := by
  have hh := hc.tile p i
  rw [h] at hh
  rw [Function.iterate_add_apply]
  exact (hh.drop_end.expandTile hc n).1

lemma at_letter (hc : Cuts φ x c) {p : ℕ} {a : Fin m}
    (h : expand φ p [x i] = u ++ a :: v) : x (c^[p] i + u.length) = a := by
  have hh := hc.tile p i
  rw [h] at hh
  have he := hh.2 u.length (by simp)
  simpa [List.getElem_append_right] using he

lemma at_anchor (hc : Cuts φ x c) {p : ℕ}
    (h : expand φ p [x i] = (u ++ [x (-1)]) ++ [x 0] ++ v) :
    Anchor x (c^[p] i + (u ++ [x (-1)]).length) := by
  constructor
  · have hh : expand φ p [x i] = u ++ x (-1) :: x 0 :: v := by
      rw [h]; simp
    have he := at_letter hc hh
    simpa [← add_assoc] using he
  · apply at_letter (v := v) hc
    rw [h]; simp

def Fills (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) (a : Fin m) (n d : ℕ) : Prop :=
  ∀ l : ℕ, ∀ t : ℤ, (d : ℤ) ∣ t → ∃ i : ℤ, x i = a ∧ c^[n] i ≡ t [ZMOD (k : ℤ)^l]

lemma sparse_bound (hc : Cuts φ x c) {a : Fin m} {B D n d p : ℕ}
    (hd : 0 < d) (hp : expand φ p [a] = u ++ [x (-1),x 0] ++ v)
    (h : ∃ l : ℕ, Sparse k x c B D n l) (hfill : Fills k x c a (n+D+p) d) :
    k^n ≤ (B+1)*d := by
  obtain ⟨l,f,hf⟩ := h
  let w := u ++ [x (-1)]
  let s := ((expand φ (n+D) w).length : ℤ)
  let r := fun j : Fin (B+1) => s % (d : ℤ) + j.val * (d : ℤ)
  have hd' : 0 < (d : ℤ) := by omega
  by_contra! hlt
  have hlt' : ((B : ℤ)+1)*d < (k : ℤ)^n := by exact_mod_cast hlt
  have ex (j : Fin (B+1)) : ∃ b, r j = f b := by
    have hdiv : (d : ℤ) ∣ r j - s := by
      have he := Int.emod_add_mul_ediv s d
      refine ⟨(j.val : ℤ) - s/d, ?_⟩
      dsimp only [r]
      rw [mul_sub, mul_comm (d : ℤ) (j.val : ℤ)]
      omega
    obtain ⟨i,hi,he⟩ := hfill l (r j - s) hdiv
    have hh : expand φ p [x i] = (u ++ [x (-1)]) ++ [x 0] ++ v := by
      rw [hi,hp]; simp
    apply hf _ (at_anchor hc hh)
    · unfold r
      exact add_nonneg (Int.emod_nonneg _ hd'.ne') (by positivity)
    · have hm := mul_le_mul_of_nonneg_right (show (j.val : ℤ) ≤ B by omega) hd'.le
      have := Int.emod_lt_of_pos s hd'
      rw [add_mul,one_mul] at hlt'
      unfold r
      omega
    · have hp' : expand φ p [x i] = w ++ ([x 0] ++ v) := by rw [hh,List.append_assoc]
      rw [prefix_cut hc hp' (n+D)]
      simpa only [sub_add_cancel] using he.add_right s
  choose g hg using ex
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hri : r i = r j := by rw [hg i,hg j,he]
  have hv := mul_right_cancel₀ hd'.ne' (add_left_cancel hri)
  exact hij (Fin.ext (by exact_mod_cast hv))

lemma fill_bound (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite)
    (h : finiteOdometerFactor k x) :
    ∃ B D : ℕ, ∀ (n d : ℕ) (a : Fin m), 0 < d → Fills k x c a (n+D) d → k^n ≤ B*d := by
  obtain ⟨B,D,he⟩ := factor_sparse hk hc hp hv hi h
  obtain ⟨p,hp⟩ := central hp ha
  refine ⟨B+1,D+p,fun n d a hd hfill => ?_⟩
  obtain ⟨u,v,hu⟩ := hp a
  rw [← Nat.add_assoc] at hfill
  exact sparse_bound hc hd hu (he n) hfill

lemma all_letters (hc : Cuts φ x c) (hp : isPrimitive φ) (a : Fin m) :
    ∃ i, x i = a := by
  obtain ⟨p,_,hp⟩ := hp
  obtain ⟨u,v,he⟩ := List.append_of_mem (hp (x 0) a)
  exact ⟨_,at_letter (i := 0) (p := p) hc he⟩

lemma all_div (hc : Cuts φ x c) {n d : ℕ}
    (h : ∀ a, d ∣ (expand φ n [a]).length) (i : ℤ) : (d : ℤ) ∣ c^[n] i := by
  have step (i : ℤ) : (d : ℤ) ∣ c^[n] (i+1) - c^[n] i := by
    rw [(hc.tile n i).1,add_sub_cancel_left]
    exact Int.ofNat_dvd.mpr (h _)
  induction i using Int.induction_on with
  | zero => simp [Function.iterate_fixed hc.1]
  | succ i ih => simpa using dvd_add (step i) ih
  | pred i ih =>
    have hh := step (-(i : ℤ)-1)
    rw [sub_add_cancel] at hh
    simpa using dvd_sub ih hh

def CanLift (φ : Fin m → List (Fin m)) (G : ℕ → ℕ) (S : Set (Fin m)) (n : ℕ) : Prop :=
  ∀ a ∈ S, ∀ t : ℤ, (G n : ℤ) ∣ t → ∃ b ∈ S, ∃ u v,
    φ b = u ++ a :: v ∧ t ≡ (expand φ n u).length [ZMOD (G (n+1) : ℤ)]

lemma fills_of_lift (hc : Cuts φ x c) (hp : isPrimitive φ)
    {G : ℕ → ℕ} {S : Set (Fin m)} {n : ℕ}
    (hL : ∀ j ≥ n, CanLift φ G S j)
    (hG : ∀ l : ℕ, ∃ j ≥ n, k^l ∣ G j ∧ ∀ a, G j ∣ (expand φ j [a]).length)
    {a : Fin m} (ha : a ∈ S) : Fills k x c a n (G n) := by
  intro l
  obtain ⟨j,hj,hk,hd⟩ := hG l
  suffices aux : ∀ r s : ℕ, n ≤ s → s+r = j → ∀ b ∈ S, ∀ t : ℤ, (G s : ℤ) ∣ t →
      ∃ i, x i = b ∧ c^[s] i ≡ t [ZMOD (k : ℤ)^l] from
    aux (j-n) n le_rfl (by omega) a ha
  intro r
  induction r with
  | zero =>
    intro s hs he b hb t ht
    simp at he
    subst s
    obtain ⟨i,hi⟩ := all_letters hc hp b
    refine ⟨i,hi,Int.modEq_iff_dvd.mpr ?_⟩
    rw [← Nat.cast_pow]
    exact dvd_trans (Int.ofNat_dvd.mpr hk) (dvd_sub ht (all_div hc hd i))
  | succ r ih =>
    intro s hs he b hb t ht
    obtain ⟨a',ha',u,v,he',hm⟩ := hL _ hs b hb t ht
    obtain ⟨i,hi,hq⟩ := ih (s+1) (by omega) (by omega) a' ha' _ hm.symm.dvd
    have hw : expand φ 1 [x i] = u ++ b :: v := by simp [expand,hi,he']
    refine ⟨_,at_letter hc hw,?_⟩
    rw [prefix_cut hc hw]
    simpa only [sub_add_cancel] using hq.add_right ((expand φ s u).length : ℤ)

lemma slower {d : ℕ} (hd : 0 < d) (hdk : d < k) (B D L : ℕ) :
    ∃ n ≥ L, B*d^(n+D) < k^n := by
  have h0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 < (k : ℝ) / d := (one_lt_div h0).mpr (by exact_mod_cast hdk)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((B : ℝ)*(d : ℝ)^D) h1
  have ht := lt_of_lt_of_le hn (pow_le_pow_right₀ h1.le (Nat.le_add_right n L))
  rw [div_pow] at ht
  have he := (lt_div_iff₀ (by positivity : 0 < (d : ℝ)^(n+L))).mp ht
  refine ⟨n+L,by omega,?_⟩
  rw [add_comm (n+L) D,pow_add,← mul_assoc]
  exact_mod_cast he

lemma no_slow_lift (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite)
    {d : ℕ} (hd : 0 < d) (hdk : d < k) {G : ℕ → ℕ} {S : Set (Fin m)}
    (hs : S.Nonempty) (L C : ℕ)
    (hG : ∀ j ≥ L, 0 < G j ∧ G j ≤ C*d^j ∧ ∀ a, G j ∣ (expand φ j [a]).length)
    (hco : ∀ (l r : ℕ), ∃ j ≥ r, k^l ∣ G j)
    (hL : ∀ j ≥ L, CanLift φ G S j) : ¬finiteOdometerFactor k x := by
  intro h
  obtain ⟨B,D,hB⟩ := fill_bound hk hc hp ha hv hi h
  obtain ⟨n,hn,hn'⟩ := slower hd hdk (B*C) D L
  obtain ⟨a,ha'⟩ := hs
  have hf : Fills k x c a (n+D) (G (n+D)) := by
    refine fills_of_lift hc hp (fun j hj => hL j (by omega)) ?_ ha'
    intro l
    obtain ⟨j,hj,hq⟩ := hco l (n+D)
    exact ⟨j,hj,hq,(hG j (by omega)).2.2⟩
  obtain ⟨hg,hg',_⟩ := hG (n+D) (by omega)
  rw [mul_assoc] at hn'
  exact hn'.not_ge ((hB n _ a hg hf).trans (Nat.mul_le_mul_left _ hg'))

lemma remove_coefficient (hk : 0 < k) {A z : ℤ} (ha : A ≠ 0) (l : ℕ)
    (h : (k : ℤ)^(l+A.natAbs) ∣ A*z) : (k : ℤ)^l ∣ z := by
  let Q := (k : ℤ)^(l+A.natAbs)
  let g := A.gcd Q
  have hga : g ∣ A.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_left _ _)
  have hgq : g ∣ k^(l+A.natAbs) := by
    rw [← Int.ofNat_dvd,Nat.cast_pow]
    exact Int.gcd_dvd_right _ _
  have ha' := Int.natAbs_pos.mpr ha
  have hg := Nat.pos_of_dvd_of_pos hga ha'
  have hgh : g ∣ k^A.natAbs :=
    dvd_trans ((Nat.dvd_pow_self_iff hg.ne' hk.ne').mpr
      ((Nat.exists_dvd_pow_iff hg.ne' hk.ne').mp ⟨_,hgq⟩))
      (pow_dvd_pow _ (Nat.le_of_dvd ha' hga))
  have h1 : Q ∣ (g : ℤ)*z := by
    unfold g
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm A]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h2 : Q ∣ (k : ℤ)^A.natAbs*z := dvd_trans h1 (mul_dvd_mul_right
    (by exact_mod_cast hgh : (g : ℤ) ∣ (k : ℤ)^A.natAbs) _)
  unfold Q at h2
  rw [add_comm,pow_add] at h2
  exact (mul_dvd_mul_iff_left (by positivity : (k : ℤ)^A.natAbs ≠ 0)).mp h2

lemma err_expand {t : ℤ} (h : OneError φ k t) (n : ℕ) (u : List (Fin m)) :
    Err φ k (expand φ n u) = t^n * Err φ k u := by
  unfold expand
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',error_flat h,ih,pow_succ',mul_assoc]

lemma len_expand_error {t : ℤ} (h : OneError φ k t) (n : ℕ) (u : List (Fin m)) :
    ((k : ℤ)-t)*(expand φ n u).length =
      (k : ℤ)^n*(((k : ℤ)-t)*u.length + Err φ k u) - t^n*Err φ k u := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    have he : ((expand φ (n+1) u).length : ℤ) - (k : ℤ)*(expand φ n u).length =
        t^n*Err φ k u := by
      unfold expand
      rw [Function.iterate_succ_apply']
      exact err_expand h n u
    rw [pow_succ,pow_succ]
    linear_combination (↑k - t) * he + (k : ℤ) * ih

def UnitLetter (φ : Fin m → List (Fin m)) (k : ℕ) (a : Fin m) (e : ℤ) : Prop :=
  e ≠ 0 ∧ Err φ k [a] = e ∧ ∀ b, b ≠ a → ∃ z : ℤ, z ≤ 0 ∧ Err φ k [b] = e*z

lemma unit_div {e : ℤ} {a : Fin m} (h : UnitLetter φ k a e) (u : List (Fin m)) :
    e ∣ Err φ k u := by
  induction u with
  | nil => simp [Err]
  | cons b w ih =>
    rw [show b :: w = [b] ++ w from rfl,Err.append]
    apply dvd_add _ ih
    by_cases he : b = a
    · rw [he,h.2.1]
    obtain ⟨z,_,hz⟩ := h.2.2 b he
    exact ⟨z,hz⟩

lemma unit_cross {e : ℤ} {a : Fin m} (h : UnitLetter φ k a e)
    (w : List (Fin m)) (q r : ℤ) (he : Err φ k w = e*q) (hr : 0 ≤ r) (hlt : r < q) :
    ∃ u v, w = u ++ a :: v ∧ Err φ k u = e*r := by
  induction w generalizing q r with
  | nil =>
    have he' : e * 0 = e * q := by simpa [Err] using he
    have := mul_left_cancel₀ h.1 he'
    omega
  | cons b w ih =>
    by_cases hb : b = a ∧ r = 0
    · exact ⟨[],w,by simp [hb.1],by simp [Err,hb.2]⟩
    have hex : ∃ z, z ≤ r ∧ Err φ k [b] = e*z := by
      by_cases h1 : b = a
      · exact ⟨1,by have hh : r ≠ 0 := fun he => hb ⟨h1,he⟩; omega,by rw [h1,h.2.1,mul_one]⟩
      obtain ⟨z,hz,hz'⟩ := h.2.2 b h1
      exact ⟨z,hz.trans hr,hz'⟩
    obtain ⟨z,hz,hb'⟩ := hex
    rw [show b :: w = [b] ++ w from rfl,Err.append,hb'] at he
    have he' : Err φ k w = e*(q-z) := by rw [mul_sub]; omega
    obtain ⟨u,v,h1,h2⟩ := ih (q-z) (r-z) he' (by omega) (by omega)
    exact ⟨[b]++u,v,by simp [h1],by rw [Err.append,hb',h2]; ring⟩

lemma basis_length {t e A : ℤ} (h : OneError φ k t) (he : e ≠ 0)
    (hA : (k : ℤ)-t = e*A) {w : List (Fin m)} {z : ℤ} (hw : Err φ k w = e*z)
    (n : ℕ) (hd : t^(n+2) ∣ (k : ℤ)^n) :
    A*(expand φ n w).length ≡ -(t^n*z) [ZMOD t^(n+2)] := by
  have hlen : A*(expand φ n w).length = (k : ℤ)^n*(A*w.length+z) - t^n*z := by
    apply mul_left_cancel₀ he
    have h1 := len_expand_error h n w
    rw [hA,hw] at h1
    linear_combination h1
  rw [hlen,Int.modEq_iff_dvd,show -(t^n*z) - ((k : ℤ)^n*(A*w.length+z) - t^n*z) =
      -((k : ℤ)^n*(A*w.length+z)) by ring]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hd _)

lemma basis_cut {t e A : ℤ} {a : Fin m} (hc : Cuts φ x c) (h : OneError φ k t)
    (hu : UnitLetter φ k a e) (hA : (k : ℤ)-t = e*A) (n : ℕ) (hd : t^(n+2) ∣ (k : ℤ)^n) :
    ∀ i, t^n ∣ A*c^[n] i := by
  have hstep (i : ℤ) : t^n ∣ A*c^[n] (i+1) - A*c^[n] i := by
    rw [(hc.tile n i).1,mul_add,add_sub_cancel_left]
    obtain ⟨z,hz⟩ := unit_div hu [x i]
    have hm := basis_length h hu.1 hA hz n hd
    have h1 := hm.of_dvd (pow_dvd_pow t (show n ≤ n+2 by omega))
    exact h1.dvd_iff.mpr (dvd_neg.mpr (dvd_mul_right _ _))
  intro i
  induction i using Int.induction_on with
  | zero => simp [Function.iterate_fixed hc.1]
  | succ i ih => simpa using dvd_add (hstep i) ih
  | pred i ih =>
    have hh := hstep (-(i : ℤ)-1)
    rw [sub_add_cancel] at hh
    simpa using dvd_sub ih hh

lemma basis_fills {t e A : ℤ} {a : Fin m} (hk : 2 ≤ k) (hc : Cuts φ x c)
    (hp : isPrimitive φ) (h : OneError φ k t) (hu : UnitLetter φ k a e)
    (hA : (k : ℤ)-t = e*A) (hne : A ≠ 0) (ht : t ≠ 0)
    (hco : ∀ l : ℕ, ∃ j : ℕ, (k : ℤ)^l ∣ t^j) (n : ℕ)
    (hd : ∀ j ≥ n, t^(j+2) ∣ (k : ℤ)^j) : Fills k x c a n (t.natAbs^n) := by
  intro l r hr
  have hk0 : 0 < k := by omega
  obtain ⟨J,hJ⟩ := hco (l+A.natAbs)
  let Q := (k : ℤ)^(l+A.natAbs)
  have aux (s : ℕ) : ∀ j ≥ n, J ≤ j+2*s → ∀ b : ℤ, t^j ∣ b →
      ∃ i : ℤ, x i = a ∧ A*c^[j] i ≡ b [ZMOD Q] := by
    induction s with
    | zero =>
      intro j hj hJ' b hb
      obtain ⟨i,hi⟩ := all_letters hc hp a
      have hQ : Q ∣ t^j := dvd_trans hJ (pow_dvd_pow t (by omega))
      exact ⟨i,hi,Int.modEq_iff_dvd.mpr (hQ.trans (dvd_sub hb (basis_cut hc h hu hA j (hd j hj) i)))⟩
    | succ s ih =>
      intro j hj hJ' b hb
      obtain ⟨q,hq⟩ := hb
      let d := (-q) % (t^2)
      have h2 : 0 < t^2 := sq_pos_of_ne_zero ht
      have hw : Err φ k (expand φ 2 [a]) = e*t^2 := by rw [err_expand h,hu.2.1,mul_comm]
      obtain ⟨u,v,hw',hu'⟩ := unit_cross hu _ _ d hw
        (Int.emod_nonneg _ h2.ne') (Int.emod_lt_of_pos _ h2)
      have hmod : d ≡ -q [ZMOD t^2] := Int.emod_emod _ _
      have hres : t^(j+2) ∣ b-A*(expand φ j u).length := by
        apply Int.modEq_iff_dvd.mp
        apply (basis_length h hu.1 hA hu' j (hd j hj)).trans
        rw [hq,pow_add]
        have hh : t^j*d ≡ t^j*(-q) [ZMOD t^j*t^2] := hmod.mul_left'
        simpa using hh.neg
      obtain ⟨i,hi,he⟩ := ih (j+2) (by omega) (by omega) _ hres
      have hi' : expand φ 2 [x i] = u ++ a :: v := by rw [hi,hw']
      refine ⟨_,at_letter hc hi',?_⟩
      rw [prefix_cut hc hi',mul_add]
      simpa only [sub_add_cancel] using he.add_right (A*(expand φ j u).length)
  have hdv : t^n ∣ A*r := by
    apply dvd_mul_of_dvd_right
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
    exact Int.natCast_dvd.mp hr
  obtain ⟨i,hi,hm⟩ := aux J n le_rfl (by omega) _ hdv
  refine ⟨i,hi,Int.modEq_iff_dvd.mpr (remove_coefficient hk0 hne l ?_)⟩
  rw [mul_sub]
  exact hm.dvd

lemma exclude_unit_error {t e A : ℤ} {a : Fin m} (hk : 2 ≤ k) (hc : Cuts φ x c)
    (hp : isPrimitive φ) (ha : isAdmissible φ x) (hv : isPerronValue φ k)
    (hi : (orbitClosure x).Infinite) (h : OneError φ k t) (hu : UnitLetter φ k a e)
    (hA : (k : ℤ)-t = e*A) (ht : t ≠ 0) (htk : t.natAbs < k)
    (hco : ∀ l : ℕ, ∃ j : ℕ, (k : ℤ)^l ∣ t^j)
    (hd : ∃ L : ℕ, ∀ j ≥ L, t^(j+2) ∣ (k : ℤ)^j) : ¬finiteOdometerFactor k x := by
  intro hfac
  obtain ⟨B,D,hB⟩ := fill_bound hk hc hp ha hv hi hfac
  obtain ⟨L,hL⟩ := hd
  have ht0 := Int.natAbs_pos.mpr ht
  obtain ⟨n,hn,hn'⟩ := slower ht0 htk B D L
  have hne : A ≠ 0 := by intro hz; rw [hz,mul_zero] at hA; omega
  have hf := basis_fills hk hc hp h hu hA hne ht hco (n+D) (fun j hj => hL j (by omega))
  exact hn'.not_ge (hB _ _ _ (by positivity) hf)

section BinaryFour

variable {ψ : Fin 2 → List (Fin 2)} {w : ℤ → Fin 2}

lemma sign_pair (hv : isPerronValue ψ k) :
    (∀ a, (ψ a).length = k) ∨
    ∃ a b : Fin 2, a ≠ b ∧ Err ψ k [a] < 0 ∧ 0 < Err ψ k [b] := by
  obtain ⟨v,hv,he⟩ := hv
  have h := perronSum he 1
  simp [Fin.sum_univ_two,expand] at h
  have hh : (Err ψ k [0] : ℝ)*v 0 + (Err ψ k [1] : ℝ)*v 1 = 0 := by
    simp [Err]
    linear_combination h
  have hu (a b : ℤ) (u z : ℝ) (hu : 0 < u) (hz : 0 < z)
      (hs : (a : ℝ)*u + (b : ℝ)*z = 0) (ha : a < 0) : 0 < b := by
    have hm := mul_neg_of_neg_of_pos (show (a : ℝ) < 0 by exact_mod_cast ha) hu
    have hm' : 0 < (b : ℝ)*z := by linarith
    exact_mod_cast pos_of_mul_pos_left hm' hz.le
  by_cases h0 : Err ψ k [0] < 0
  · exact Or.inr ⟨0,1,by decide,h0,hu _ _ _ _ (hv 0) (hv 1) hh h0⟩
  by_cases h1 : Err ψ k [1] < 0
  · rw [add_comm] at hh
    exact Or.inr ⟨1,0,by decide,h1,hu _ _ _ _ (hv 1) (hv 0) hh h1⟩
  have ha := mul_nonneg (show (0 : ℝ) ≤ Err ψ k [0] by exact_mod_cast le_of_not_gt h0) (hv 0).le
  have hb := mul_nonneg (show (0 : ℝ) ≤ Err ψ k [1] by exact_mod_cast le_of_not_gt h1) (hv 1).le
  obtain ⟨h0',h1'⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp hh
  have h00 := (mul_eq_zero.mp h0').resolve_right (hv 0).ne'
  have h11 := (mul_eq_zero.mp h1').resolve_right (hv 1).ne'
  have he0 : Err ψ k [0] = 0 := by exact_mod_cast h00
  have he1 : Err ψ k [1] = 0 := by exact_mod_cast h11
  simp [Err] at he0 he1
  left
  intro a
  fin_cases a
  · change (ψ 0).length = k
    omega
  · change (ψ 1).length = k
    omega

lemma small_errors {A C : ℕ} {u v t : ℤ} (hc : 0 < C)
    (hu : u = (A : ℤ)+C-4) (hneg : u < 0) (hpos : 0 < v)
    (ht : t = 2 ∨ t = -2) (he : (A : ℤ)*u + C*v = t*u) :
    t = -2 ∧ (∃ z : ℤ, z ≤ 0 ∧ v = u*z) ∧ (∃ d : ℤ, 6 = u*d) := by
  have hA : A ≤ 2 := by omega
  have hC : C ≤ 3 := by omega
  have hcases : t = -2 ∧ ((u = -3 ∧ v = 6) ∨ (u = -2 ∧ v = 2) ∨
      (u = -2 ∧ v = 6) ∨ (u = -1 ∧ v = 4)) := by
    interval_cases A <;> interval_cases C <;> rcases ht with rfl|rfl <;> norm_num at * <;> omega
  refine ⟨hcases.1,?_⟩
  rcases hcases.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨-2,by decide,by decide⟩,⟨-2,by decide⟩⟩
  · exact ⟨⟨-1,by decide,by decide⟩,⟨-3,by decide⟩⟩
  · exact ⟨⟨-3,by decide,by decide⟩,⟨-3,by decide⟩⟩
  · exact ⟨⟨-4,by decide,by decide⟩,⟨-6,by decide⟩⟩

lemma two_four {a b : Fin 2} (hp : isPrimitive ψ) {t : ℤ} (h : OneError ψ 4 t)
    (ht : t = 2 ∨ t = -2) (hab : a ≠ b) (ha : Err ψ 4 [a] < 0) (hb : 0 < Err ψ 4 [b]) :
    t = -2 ∧ UnitLetter ψ 4 a (Err ψ 4 [a]) ∧ ∃ d : ℤ, 6 = Err ψ 4 [a]*d := by
  have hu : Err ψ 4 [a] = ((ψ a).count a : ℤ)+(ψ a).count b-4 ∧
      ((ψ a).count a : ℤ)*Err ψ 4 [a] + ((ψ a).count b : ℤ)*Err ψ 4 [b] = t*Err ψ 4 [a] := by
    rw [← h a,two_error (ψ a)]
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | simp [Err,two_counts,add_comm]
  obtain ⟨ht',hz,hd⟩ := small_errors (List.count_pos_iff.mpr (offdiag hp hab)) hu.1 ha hb ht hu.2
  refine ⟨ht',⟨ha.ne,rfl,fun i hi => ?_⟩,hd⟩
  have hie : i = b := by omega
  exact hie.symm ▸ hz

theorem binary_four (hp : isPrimitive ψ) (hf : isFixedWord ψ w) (ha : isAdmissible ψ w)
    (hv : isPerronValue ψ 4) (hi : (orbitClosure w).Infinite) :
    isAutomatic 4 w ↔ finiteOdometerFactor 4 w := by
  refine ⟨forward (by decide) hp hf ha hi, ?_⟩
  intro hfac
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  obtain ⟨t,ht,hle⟩ := two_scalar hc hp hv
  by_cases h0 : t = 0
  · apply uniformize (by decide) hp hc ha
    refine ⟨1,1,by decide,fun i _ => ?_⟩
    have hh := error_iteration hc ht i 1
    rw [h0,pow_one,zero_mul] at hh
    simpa using sub_eq_zero.mp hh
  by_cases hodd : ¬2 ∣ t.natAbs
  · obtain ⟨π,hπ,_,he,_⟩ := hfac
    exact uniformize (by decide) hp hc ha
      (error_unit hc hp ha hπ he ht ⟨2,Nat.prime_two,by decide,hodd⟩)
  rcases sign_pair hv with hu|⟨a,b,hab,ha',hb'⟩
  · exact ⟨2,ψ,w,id,hu,hf,fun _ => rfl⟩
  obtain ⟨rfl,hu,d,hd⟩ := two_four hp ht (by omega) hab ha' hb'
  refine (exclude_unit_error (by decide) hc hp ha hv hi ht hu (A := d)
    (by norm_num; exact hd) (by decide) hle ?_ ?_ hfac).elim
  · intro l
    exact ⟨2*l,by rw [pow_mul]; norm_num⟩
  · refine ⟨2,fun j hj => ?_⟩
    rw [show (↑(4:ℕ):ℤ)=(-2:ℤ)^2 by norm_num,← pow_mul]
    exact pow_dvd_pow _ (by omega)

end BinaryFour

def OftenFew (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∃ B D : ℕ, {n : ℕ | ∃ f : Fin B → ℤ, ∀ i : ℤ, Anchor x i →
    ∃ s, c^[n+D] i ≡ f s [ZMOD (k : ℤ)^n]}.Infinite

lemma often_of_few (h : FewResidues k x c) : OftenFew k x c := by
  obtain ⟨B,D,h⟩ := h
  exact ⟨B,D,Set.infinite_univ.mono (fun n _ => h n)⟩

lemma automatic_of_often (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k)
    (hπ : Continuous π) (he : Commutes π) (hb : OftenFew k x c) : isAutomatic k x := by
  obtain ⟨B,D,h⟩ := hb
  obtain ⟨P,hP⟩ := bounded_wait hc hp ha hπ he B
  apply uniformize hk hp hc ha
  apply scaling_of_levels hk hp hc ha hv h (D+P)
  intro n hn
  rw [← Nat.add_assoc]
  exact hP n _ hn

theorem automatic_iff_often (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite)
    (hπ : Continuous π) (he : Commutes π) : isAutomatic k x ↔ OftenFew k x c :=
  ⟨fun h => often_of_few (automatic_few hk hc hp hv hi h),
    automatic_of_often hk hc hp ha hv hπ he⟩

def ResidueClaim : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m) (c : ℤ → ℤ),
    isPrimitive φ → Cuts φ x c → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → finiteOdometerFactor k x → OftenFew k x c

theorem reduce (h : ResidueClaim) : type_of% @OMA.S_arxiv_2111_13134.main := by
  intro m k hk φ x hp hf ha hv hi
  refine ⟨forward hk hp hf ha hi,fun hfac => ?_⟩
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  have hb := h hk φ x c hp hc ha hv hi hfac
  obtain ⟨π,hπ,_,he,_⟩ := hfac
  exact automatic_of_often hk hc hp ha hv hπ he hb


def AlignedOften (k : ℕ) (x : ℤ → Fin m) : Prop :=
  ∀ C : ℕ, ∃ B : ℕ, {n : ℕ | PatternsAt k x C B n n}.Infinite

lemma often_of_aligned (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) (h : AlignedOften k x) :
    OftenFew k x c := by
  obtain ⟨C,D,he⟩ := sparse_from_patterns hk hc hp hv hi
  obtain ⟨B,hB⟩ := h C
  refine ⟨B,D,hB.mono ?_⟩
  intro n hn
  obtain ⟨f,hf⟩ := he B n n hn
  refine ⟨f,fun i hi => ?_⟩
  have hk0 : 0 < k := by omega
  have hK : 0 < (k : ℤ)^n := by positivity
  let t := c^[n+D] i
  have hmod : t ≡ t % (k : ℤ)^n [ZMOD (k : ℤ)^n] := (Int.emod_emod _ _).symm
  obtain ⟨a,ha⟩ := hf i hi _ (Int.emod_nonneg _ hK.ne') (Int.emod_lt_of_pos t hK) hmod
  exact ⟨a,by rw [← ha]; exact hmod⟩

lemma aligned_of_automatic (hk : 2 ≤ k) (h : isAutomatic k x) : AlignedOften k x := by
  intro C
  obtain ⟨B,hB⟩ := automatic_patterns hk h C
  exact ⟨B,Set.infinite_univ.mono (fun n _ => hB n)⟩

theorem automatic_iff_aligned (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite)
    (hπ : Continuous π) (he : Commutes π) : isAutomatic k x ↔ AlignedOften k x := by
  refine ⟨aligned_of_automatic hk,fun h => ?_⟩
  exact automatic_of_often hk hc hp ha hv hπ he (often_of_aligned hk hc hp hv hi h)

def PhaseWindows (k : ℕ) (x : ℤ → Fin m) : Prop :=
  ∀ z : Odometer k, ∃ B : ℕ, ∀ R : ℕ, ∃ l : ℕ, ∃ g : ℤ → Fin B,
    ∀ i j : ℤ, i ≡ (z.val l).val [ZMOD (k : ℤ)^l] →
      j ≡ (z.val l).val [ZMOD (k : ℤ)^l] → g i = g j → Same R (shift i x) (shift j x)

lemma phase_nest (z : Odometer k) {i j : ℕ} (hij : i ≤ j) :
    Cell x (k^j) (z.val j).val ⊆ Cell x (k^i) (z.val i).val := by
  apply cellChange (Int.natCast_dvd_natCast.mpr (pow_dvd_pow k hij))
  apply Int.natCast_modEq_iff.mpr
  exact (odo_mod z hij).trans (Nat.mod_eq_of_lt (z.val i).isLt).symm

lemma phase_windows (h : finiteOdometerFactor k x) : PhaseWindows k x := by
  classical
  obtain ⟨π,hπ,_,he,hf⟩ := h
  intro z
  obtain ⟨u,hu⟩ := addr_surj x z
  let S := Subtype.val '' {v : orbitClosure x | π v = π u}
  have hS : S.Finite := (hf _).image _
  let := hS.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S,fun R => ?_⟩
  let U := ⋃ w ∈ S, cylinder (Finset.Ico (-(R : ℤ)) (2*(R : ℤ))) w
  have hU : IsOpen U := isOpen_iUnion fun w => isOpen_iUnion fun _ => isOpen_cylinder _ _
  let T := fun n : ℕ => Cell x (k^n) (z.val n).val ∩ Uᶜ
  have ht : ∀ n, IsClosed (T n) := fun _ => isClosed_closure.inter hU.isClosed_compl
  have hex : ∃ n : ℕ, Cell x (k^n) (z.val n).val ⊆ U := by
    by_contra! hh
    have hne (n : ℕ) : (T n).Nonempty := by
      obtain ⟨w,hw,hu'⟩ := not_subset.mp (hh n)
      exact ⟨w,hw,hu'⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n _ h => ⟨phase_nest z (Nat.le_succ n) h.1,h.2⟩) hne (ht 0).isCompact ht
    have hc : Address k x y z := fun n => (mem_iInter.mp hy n).1
    let v : orbitClosure x := ⟨y,cellSub (hc 0)⟩
    have hh : π v = π u := by
      apply Subtype.ext
      funext n
      have h1 := cell_phase hπ he (u := v) n (hc n)
      have h2 := cell_phase hπ he (u := u) n (hu n)
      exact Fin.ext ((Int.natCast_modEq_iff.mp (h1.trans h2.symm)).eq_of_lt_of_lt
        ((π v).val n).isLt ((π u).val n).isLt)
    have hmem : y ∈ S := ⟨v,hh,rfl⟩
    exact (mem_iInter.mp hy 0).2 (mem_iUnion₂.mpr ⟨y,hmem,fun _ _ => rfl⟩)
  obtain ⟨l,hl⟩ := hex
  have ex (i : ℤ) : ∃ w : S, i ≡ (z.val l).val [ZMOD (k : ℤ)^l] → Same R (shift i x) w.val := by
    by_cases hi : i ≡ (z.val l).val [ZMOD (k : ℤ)^l]
    · rw [← Nat.cast_pow] at hi
      obtain ⟨w,hw,hc⟩ := mem_iUnion₂.mp (hl (cellChange dvd_rfl hi (inCell x _ _)))
      exact ⟨⟨w,hw⟩,fun _ t h1 h2 => hc t (Finset.mem_Ico.mpr ⟨h1,h2⟩)⟩
    · exact ⟨⟨u.val,u,rfl,rfl⟩,fun ht => (hi ht).elim⟩
  choose g hg using ex
  refine ⟨l,fun i => e (g i),fun i j hi hj h t h1 h2 => ?_⟩
  have ho := hg i hi t h1 h2
  rw [e.injective h] at ho
  exact ho.trans (hg j hj t h1 h2).symm

lemma factor_separates (h : finiteOdometerFactor k x) : Separated k x := by
  obtain ⟨π,hπ,_,he,_⟩ := h
  intro n
  refine ⟨n,le_rfl,fun y a b ha hb => ?_⟩
  let u : orbitClosure x := ⟨y,cellSub ha⟩
  have h1 := cell_phase hπ he (u := u) n ha
  have h2 := cell_phase hπ he (u := u) n hb
  rw [Int.modEq_iff_dvd]
  simpa using (h1.symm.trans h2).dvd

lemma phase_no_injection (h : PhaseWindows k x) (z : Odometer k) (g : ℕ → ℤ → Fin m)
    (hg : ∀ i, Address k x (g i) z) : ¬Function.Injective g := by
  obtain ⟨B,hB⟩ := h z
  intro hi
  have diff (i j : Fin (B+1)) : ∃ t : ℤ, i ≠ j → g i.val t ≠ g j.val t := by
    by_cases h : i ≠ j
    · obtain ⟨t,ht⟩ := Function.ne_iff.mp (hi.ne (Fin.val_ne_of_ne h))
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using diff
  let L := Finset.univ.sup fun i => Finset.univ.sup fun j => (t i j).natAbs
  have hL (i j : Fin (B+1)) : (t i j).natAbs ≤ L :=
    Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun j => (t i j).natAbs)
      (Finset.mem_univ j))
  obtain ⟨l,f,hf⟩ := hB (L+1)
  have ex (i : Fin (B+1)) : ∃ a : ℤ, a ≡ (z.val l).val [ZMOD (k : ℤ)^l] ∧
      Same (L+1) (shift a x) (g i.val) := by
    let U := Finset.Ico (-(↑(L+1 : ℕ) : ℤ)) (2*(↑(L+1 : ℕ) : ℤ))
    obtain ⟨y,hy,a,ha,rfl⟩ := mem_closure_iff.mp (hg i.val l) (cylinder U (g i.val))
      (isOpen_cylinder U _) (fun _ _ => rfl)
    rw [Nat.cast_pow] at ha
    exact ⟨a,ha,fun t h1 h2 => hy t (Finset.mem_Ico.mpr ⟨h1,h2⟩)⟩
  choose a ha hb using ex
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => f (a i)) (by simp)
  have := hL i j
  have hl : -(↑(L+1 : ℕ) : ℤ) ≤ t i j := by omega
  have hr : t i j < 2*(↑(L+1 : ℕ) : ℤ) := by omega
  exact ht i j hij ((hb i _ hl hr).symm.trans ((hf _ _ (ha i) (ha j) he _ hl hr).trans
    (hb j _ hl hr)))

theorem factor_iff_windows (hk : 2 ≤ k) :
    finiteOdometerFactor k x ↔ Separated k x ∧ PhaseWindows k x := by
  refine ⟨fun h => ⟨factor_separates h,phase_windows h⟩,?_⟩
  rintro ⟨hs,hb⟩
  choose f hf using fun u : orbitClosure x => addr_exists hk hs u.property
  refine ⟨f, addr_cont hk hs f hf, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨u,hu⟩ := addr_surj x z
    exact ⟨u,addr_unique hs (hf u) hu⟩
  · intro u v hv n
    obtain ⟨j,hj,he⟩ := hs n
    have h : v.val ∈ Cell x (k^j) (↑((f u).val j).val + 1) := hv ▸ cellShift (hf u j) 1
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add] at h
    rw [addr_narrow (hf v) hj he h, ← odo_mod (f u) hj]
    exact (Nat.mod_add_mod _ _ _).symm
  · intro z
    by_contra hi
    let S := {u : orbitClosure x | f u = z}
    let e := Set.Infinite.natEmbedding S hi
    let g := fun i => (e i).val.val
    have hg (i : ℕ) : Address k x (g i) z := by
      have hi' : f (e i).val = z := (e i).property
      rw [← hi']
      exact hf _
    exact phase_no_injection hb z g hg (fun _ _ h => e.injective (Subtype.ext (Subtype.ext h)))

def WindowClaim : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    isPrimitive φ → isFixedWord φ x → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → Separated k x → PhaseWindows k x → AlignedOften k x

theorem window_reduction : (type_of% @OMA.S_arxiv_2111_13134.main) ↔ WindowClaim := by
  constructor
  · intro h m k hk φ x hp hf ha hv hi hs hw
    exact aligned_of_automatic hk ((h hk φ x hp hf ha hv hi).mpr
      ((factor_iff_windows hk).mpr ⟨hs,hw⟩))
  · intro h m k hk φ x hp hf ha hv hi
    refine ⟨forward hk hp hf ha hi,fun hfac => ?_⟩
    obtain ⟨c,hc⟩ := cuts_of_fixed hf
    obtain ⟨hs,hw⟩ := (factor_iff_windows hk).mp hfac
    obtain ⟨π,hπ,_,he,_⟩ := hfac
    exact (automatic_iff_aligned hk hc hp ha hv hi hπ he).mpr
      (h hk φ x hp hf ha hv hi hs hw)


def RecOp (φ : Fin m → List (Fin m)) (a : ℤ) {d : ℕ} (f : Fin d → ℤ)
    (F : List (Fin m) → ℤ) (w : List (Fin m)) : ℤ :=
  a * F w + ∑ i, f i * F (expand φ (i.val+1) w)

inductive Eliminable (φ : Fin m → List (Fin m)) (k : ℕ) :
    (List (Fin m) → ℤ) → Prop where
  | base {F : List (Fin m) → ℤ} (h : ∀ a, F [a] = 0) : Eliminable φ k F
  | step {F : List (Fin m) → ℤ} {p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
      (a : ℤ) (ha : ¬p ∣ a.natAbs) {d : ℕ} (f : Fin d → ℤ)
      (h : Eliminable φ k (RecOp φ a f F)) : Eliminable φ k F

lemma backward_zero {p : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    (a : ℤ) (ha : ¬p ∣ a.natAbs) {d : ℕ} (f : Fin d → ℤ) (u : ℕ → ℤ)
    (h : ∀ n, a*u n + ∑ i, f i * u (i.val+1+n) = 0)
    (hd : ∀ l : ℕ, ∃ j : ℕ, ∀ n ≥ j, (k : ℤ)^l ∣ u n) :
    ∀ n, u n = 0 := by
  intro n
  let l := (u n).natAbs
  obtain ⟨J,hJ⟩ := hd l
  have aux (s : ℕ) : ∀ j, J ≤ j+s → (p : ℤ)^l ∣ u j := by
    induction s with
    | zero =>
      exact fun j hj => dvd_trans (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hpk) l)
        (hJ j (by omega))
    | succ s ih =>
      intro j hj
      have h1 : (p : ℤ)^l ∣ ∑ i, f i * u (i.val+1+j) := by
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (ih _ (by omega)) _
      have h2 : (p : ℤ)^l ∣ a * u j := by
        rw [eq_neg_of_add_eq_zero_left (h j)]
        exact dvd_neg.mpr h1
      rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at h2
      rw [← Nat.cast_pow,Int.natCast_dvd]
      exact ((hp.coprime_iff_not_dvd.mpr ha).pow_left l).dvd_of_dvd_mul_left h2
  have h3 := aux J n (by omega)
  rw [← Nat.cast_pow,Int.natCast_dvd] at h3
  apply Int.natAbs_eq_zero.mp
  by_contra hn
  exact (Nat.lt_pow_self hp.one_lt : l < p^l).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3)

lemma Eliminable.vanish {F : List (Fin m) → ℤ} (h : Eliminable φ k F)
    (hadd : ∀ a b, F (a++b) = F a + F b) (w : List (Fin m))
    (hd : ∀ l : ℕ, ∃ j : ℕ, ∀ n ≥ j, (k : ℤ)^l ∣ F (expand φ n w)) :
    ∀ n, F (expand φ n w) = 0 := by
  induction h with
  | @base F hz =>
    have aux (v : List (Fin m)) : F v = 0 := by
      induction v with
      | nil =>
        have := hadd [] []
        rw [List.append_nil] at this
        omega
      | cons a v ih => rw [show a :: v = [a] ++ v from rfl,hadd,hz,ih,add_zero]
    exact fun _ => aux _
  | @step F p hp hpk a ha d f h ih =>
    have hsum : ∀ y z, RecOp φ a f F (y++z) = RecOp φ a f F y + RecOp φ a f F z := by
      intro y z
      simp only [RecOp,expand_append,hadd,mul_add,Finset.sum_add_distrib]
      ring
    have hd' : ∀ l : ℕ, ∃ j : ℕ, ∀ n ≥ j, (k : ℤ)^l ∣ RecOp φ a f F (expand φ n w) := by
      intro l
      obtain ⟨j,hj⟩ := hd l
      refine ⟨j,fun n hn => dvd_add (dvd_mul_of_dvd_right (hj n hn) a) ?_⟩
      apply Finset.dvd_sum
      intro i _
      rw [← expand_add]
      exact dvd_mul_of_dvd_right (hj _ (by omega)) _
    apply backward_zero hp hpk a ha f (fun n => F (expand φ n w)) _ hd
    intro n
    simpa only [RecOp,expand_add] using ih hsum hd' n

lemma err_step_cut (hc : Cuts φ x c) (h : Tile x i j w) (n : ℕ) :
    Err φ k (expand φ n w) = (c^[n+1] j - (k : ℤ)*c^[n] j) -
      (c^[n+1] i - (k : ℤ)*c^[n] i) := by
  have h1 := (h.expandTile hc n).1
  have h2 := (h.expandTile hc (n+1)).1
  have h3 : expand φ (n+1) w = (expand φ n w).flatMap φ := Function.iterate_succ_apply' _ _ _
  rw [h3] at h2
  rw [h1,h2]
  unfold Err
  ring

theorem automatic_of_recurrence (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hπ : Continuous π) (he : Commutes π) (r : ℕ)
    (h : Eliminable φ k (fun w => Err φ k (expand φ r w))) :
    isAutomatic k x := by
  apply uniformize hk hp hc ha
  let f := fun i => c^[r+1] i - (k : ℤ)*c^[r] i
  have hzero : f 0 = 0 := by simp [f,hc.1,Function.iterate_fixed hc.1]
  have aux (i j : ℤ) (hi : Anchor x i) (hj : Anchor x j) (hij : i ≤ j) : f j = f i := by
    obtain ⟨w,hw⟩ := interval_tile x i j hij
    have hadd : ∀ u v, Err φ k (expand φ r (u ++ v)) =
        Err φ k (expand φ r u) + Err φ k (expand φ r v) := by
      intros
      rw [expand_append,Err.append]
    have hdiv : ∀ l : ℕ, ∃ J : ℕ, ∀ n ≥ J, (k : ℤ)^l ∣
        Err φ k (expand φ r (expand φ n w)) := by
      intro l
      obtain ⟨J,hJ⟩ := anchor_mod hc hp ha hπ he l
      refine ⟨J,fun n hn => ?_⟩
      rw [← expand_add,err_step_cut hc hw]
      exact dvd_sub
        (dvd_sub (hJ _ (by omega) j hj) (dvd_mul_of_dvd_right (hJ _ (by omega) j hj) _))
        (dvd_sub (hJ _ (by omega) i hi) (dvd_mul_of_dvd_right (hJ _ (by omega) i hi) _))
    have hz : Err φ k (expand φ r w) = 0 := h.vanish hadd w hdiv 0
    rw [err_step_cut hc hw] at hz
    exact sub_eq_zero.mp hz
  refine ⟨r,1,by decide,fun i hi => ?_⟩
  have hz : f i = 0 := by
    rcases le_total 0 i with h|h
    · exact (aux _ _ (anchor_zero x) hi h).trans hzero
    · exact (aux _ _ hi (anchor_zero x) h).symm.trans hzero
  simpa using sub_eq_zero.mp hz


def BlockBound (k : ℕ) (x : ℤ → Fin m) (B n : ℕ) : Prop :=
  ∃ g : ℤ → Fin B, ∀ i j, g i = g j → profile k x i n = profile k x j n

def FewBlocks (k : ℕ) (x : ℤ → Fin m) : Prop :=
  ∃ B : ℕ, {n : ℕ | BlockBound k x B n}.Infinite

lemma automatic_blocks (hk : 2 ≤ k) (h : isAutomatic k x) : FewBlocks k x := by
  obtain ⟨p,ψ,w,f,hu,hf,hx⟩ := h
  refine ⟨p,Set.infinite_univ.mono (fun n _ => ⟨w,fun i j he => ?_⟩)⟩
  funext t
  unfold profile
  rw [hx,hx,uniform_block (by omega : 0 < k) hu hf he n t.val (by omega) (by exact_mod_cast t.isLt)]

lemma aligned_of_blocks (hk : 2 ≤ k) (h : FewBlocks k x) : AlignedOften k x := by
  obtain ⟨B,hB⟩ := h
  intro C
  let I := Ico (-(C : ℤ)) (C : ℤ)
  let e := Fintype.equivFin (I → Fin B)
  refine ⟨Fintype.card (I → Fin B),hB.mono ?_⟩
  intro n hn
  obtain ⟨g,hg⟩ := hn
  let d := (k : ℤ)^n
  have hk0 : 0 < k := by omega
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun a => e (fun i => g (a/d+i.val)),fun a b ha hb he t hl hr => ?_⟩
  have ht : t / d ∈ I := ⟨(Int.le_ediv_iff_mul_le hd).mpr hl,(Int.ediv_lt_iff_lt_mul hd).mpr hr⟩
  have hw := congrFun (e.injective he) ⟨_,ht⟩
  have h0 := Int.emod_nonneg t hd.ne'
  have h1 := Int.emod_lt_of_pos t hd
  let s : Fin (k^n) := ⟨(t%d).toNat,by
    change t%d < (k : ℤ)^n at h1
    rw [← Nat.cast_pow] at h1
    omega⟩
  have heq : x (d*(a/d+t/d)+(s.val : ℤ)) = x (d*(b/d+t/d)+(s.val : ℤ)) :=
    congrFun (hg _ _ hw) s
  have eq (z : ℤ) (hz : d ∣ z) : d*(z/d+t/d)+(s.val : ℤ) = z+t := by
    change d*(z/d+t/d)+↑(t%d).toNat = z+t
    rw [Int.toNat_of_nonneg h0,mul_add,Int.mul_ediv_cancel' hz,add_assoc,add_comm (d*(t/d)),
      Int.emod_add_mul_ediv]
  rwa [eq a ha,eq b hb] at heq

lemma aligned_bound (hk : 2 ≤ k) {B n : ℕ} (h : PatternsAt k x 3 B n n) :
    ∀ (r : ℤ) (u : Fin (B+1) → ℤ → Fin m), (∀ i, u i ∈ Cell x (k^n) r) →
      ∃ i j, i < j ∧ Same (k^n) (u i) (u j) := by
  obtain ⟨g,hg⟩ := h
  intro r u hu
  choose a ha he using fun i => near (hu i)
  let d := (k : ℤ)^n
  have hk0 : 0 < k := by omega
  have hd : 0 < d := by unfold d; positivity
  let s := r % d
  have hs : 0 ≤ s := Int.emod_nonneg _ hd.ne'
  have ht : s < d := Int.emod_lt_of_pos _ hd
  have hm (i : Fin (B+1)) : d ∣ a i - s := by
    have hh := ha i
    rw [Nat.cast_pow] at hh
    have hr : s ≡ r [ZMOD d] := Int.emod_emod r d
    exact Int.modEq_iff_dvd.mp (hr.trans hh.symm)
  obtain ⟨i,j,hij,hg'⟩ : ∃ i j, i < j ∧ g (a i - s) = g (a j - s) := by
    obtain ⟨i,j,hij,hg'⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => g (a i - s)) (by simp)
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact ⟨i,j,h',hg'⟩
    · exact ⟨j,i,h',hg'.symm⟩
  refine ⟨i,j,hij,fun t hl hr => ?_⟩
  rw [← he i t hl hr,← he j t hl hr,shift_apply,shift_apply]
  rw [Nat.cast_pow] at hl hr
  change -d ≤ t at hl
  change t < 2*d at hr
  have hq := hg _ _ (hm i) (hm j) hg' (s+t)
    (by change -(↑(3:ℕ) : ℤ)*d ≤ s+t; norm_num; omega)
    (by change s+t < (↑(3:ℕ) : ℤ)*d; norm_num; omega)
  rwa [← add_assoc,sub_add_cancel,← add_assoc,sub_add_cancel] at hq

lemma separate_aligned (hk : 2 ≤ k) (hr : Returns x) (hi : (orbitClosure x).Infinite)
    (hb : AlignedOften k x) : Separated k x := by
  obtain ⟨B,hB⟩ := hb 3
  intro n
  let L := B+B.factorial
  obtain ⟨j,hj,hle⟩ := hB.exists_notMem_finite (finite_Iic (n+L))
  have hj' : n+L < j := lt_of_not_ge hle
  refine ⟨j,by omega,?_⟩
  have hk0 : 0 < k := by omega
  have hN : 0 < k^j := by positivity
  have aux : ∀ r : ℤ, x ∈ Cell x (k^j) r → (↑(k^n : ℕ) : ℤ) ∣ r := by
    intro r hx
    let d := r.gcd (k^j : ℕ)
    have hd : d ∣ k^j := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hd0 := Nat.pos_of_dvd_of_pos hd hN
    obtain ⟨q, eq⟩ := hd
    have hq : 0 < q := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq d eq.symm) hN
    have hle : q ≤ L := smallStep hd0 hi (cellGcd hN hx) (aligned_bound hk hj) eq
    have hqk : q ∣ k^L :=
      dvd_trans ((Nat.dvd_pow_self_iff hq.ne' hk0.ne').mpr
        ((Nat.exists_dvd_pow_iff hq.ne' hk0.ne').mp ⟨j, dvd_of_mul_left_eq d eq.symm⟩))
        (pow_dvd_pow k hle)
    have hd' : k^n ∣ d := by
      apply Nat.dvd_of_mul_dvd_mul_right hq
      rw [← eq]
      refine dvd_trans ?_ (pow_dvd_pow k hj'.le)
      rw [pow_add]
      exact Nat.mul_dvd_mul_left _ hqk
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hd') (Int.gcd_dvd_left _ _)
  intro y a b ha hbb
  obtain ⟨c, hc⟩ := cover hN (hr y (cellSub ha))
  rw [Int.modEq_iff_dvd]
  have e1 := aux _ (cellAdd ha hc)
  have e2 := aux _ (cellAdd hbb hc)
  simpa using dvd_sub e2 e1

lemma map_of_separated (hk : 2 ≤ k) (hs : Separated k x) :
    ∃ π : orbitClosure x → Odometer k, Continuous π ∧ Commutes π := by
  choose f hf using fun u : orbitClosure x => addr_exists hk hs u.property
  refine ⟨f,addr_cont hk hs f hf,fun u v hv n => ?_⟩
  obtain ⟨j,hj,he⟩ := hs n
  have h : v.val ∈ Cell x (k^j) (↑((f u).val j).val + 1) := hv ▸ cellShift (hf u j) 1
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add] at h
  rw [addr_narrow (hf v) hj he h, ← odo_mod (f u) hj]
  exact (Nat.mod_add_mod _ _ _).symm

theorem automatic_iff_blocks (hk : 2 ≤ k) (hp : isPrimitive φ) (hf : isFixedWord φ x)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) :
    isAutomatic k x ↔ FewBlocks k x := by
  refine ⟨automatic_blocks hk,fun h => ?_⟩
  have hb := aligned_of_blocks hk h
  obtain ⟨π,hπ,he⟩ := map_of_separated hk (separate_aligned hk (recurrent hp hf ha) hi hb)
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  exact (automatic_iff_aligned hk hc hp ha hv hi hπ he).mpr hb

def BlockClaim : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m),
    isPrimitive φ → isFixedWord φ x → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → Separated k x → PhaseWindows k x → FewBlocks k x

theorem block_reduction : (type_of% @OMA.S_arxiv_2111_13134.main) ↔ BlockClaim := by
  constructor
  · intro h m k hk φ x hp hf ha hv hi hs hw
    exact automatic_blocks hk ((h hk φ x hp hf ha hv hi).mpr
      ((factor_iff_windows hk).mpr ⟨hs,hw⟩))
  · intro h m k hk φ x hp hf ha hv hi
    refine ⟨forward hk hp hf ha hi,fun hfac => ?_⟩
    obtain ⟨hs,hw⟩ := (factor_iff_windows hk).mp hfac
    exact (automatic_iff_blocks hk hp hf ha hv hi).mpr (h hk φ x hp hf ha hv hi hs hw)


def slopeDiff (c : ℤ → ℤ) (r : ℕ) (q : ℚ) (i : ℤ) : ℚ :=
  (c^[r+1] i : ℚ) - q*(c^[r] i : ℚ)

lemma slope_tile (hc : Cuts φ x c) (r : ℕ) (q : ℚ) (h : Tile x i j w) :
    slopeDiff c r q j - slopeDiff c r q i =
      ((expand φ (r+1) w).length : ℚ) - q * (expand φ r w).length := by
  unfold slopeDiff
  rw [(h.expandTile hc (r+1)).1,(h.expandTile hc r).1]
  push_cast
  ring

lemma anchor_anti (B : ℕ)
    (hB : ∀ z : ℤ, ∃ i j : ℤ, Anchor x i ∧ Anchor x j ∧ i ≤ z ∧ z < j ∧ j-i ≤ B)
    (f : ℤ → ℚ) (he : ∀ i j : ℤ, Anchor x i → Anchor x j → i < j → j-i ≤ B → f j ≤ f i)
    {a b : ℤ} (ha : Anchor x a) (hb : Anchor x b) (hab : a ≤ b) : f b ≤ f a := by
  suffices aux : ∀ n : ℕ, ∀ i : ℤ, Anchor x i → i ≤ b → b-i ≤ n → f b ≤ f i from
    aux (b-a).toNat a ha hab (by omega)
  intro n
  induction n with
  | zero =>
    intro i _ hi hn
    rw [show i = b by omega]
  | succ n ih =>
    intro i hi hil hn
    rcases hil.eq_or_lt with rfl|hil
    · exact le_rfl
    by_cases h : b-i ≤ B
    · exact he i b hi hb hil h
    obtain ⟨s,t,_,ht,hs,hst,hl⟩ := hB i
    exact (ih t ht (by omega) (by omega)).trans (he i t hi ht hst (by omega))

lemma maximal_slope (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (r : ℕ) : ∃ q : ℚ, 0 ≤ q ∧
    (∀ i j : ℤ, Anchor x i → Anchor x j → i ≤ j → slopeDiff c r q j ≤ slopeDiff c r q i) ∧
    ∃ a b : ℤ, Anchor x a ∧ Anchor x b ∧ a < b ∧ slopeDiff c r q b = slopeDiff c r q a := by
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha 0
  let W := {w : List (Fin m) | w.length ≤ B ∧
    ∃ i j, Anchor x i ∧ Anchor x j ∧ i < j ∧ Tile x i j w}
  have hW : W.Finite := (short_words m B).subset fun _ h => h.1
  have hn : W.Nonempty := by
    obtain ⟨i,j,hi,hj,h1,h2,h3⟩ := hB 0
    change i ≤ 0 at h1
    change 0 < j at h2
    obtain ⟨w,hw⟩ := interval_tile x i j (by omega)
    exact ⟨w,by have := hw.1; omega,i,j,hi,hj,by omega,hw⟩
  let Q := fun w => ((expand φ (r+1) w).length : ℚ) / (expand φ r w).length
  have hpos {a b : ℤ} (hab : a < b) {v} (hv : Tile x a b v) :
      0 < ((expand φ r v).length : ℚ) := by
    have hh := (hv.expandTile hc r).1
    have hh' := (hc.2.1.iterate r) hab
    exact_mod_cast (show 0 < (expand φ r v).length by omega)
  obtain ⟨w,⟨_,a,b,h1,h2,h3,h4⟩,hmax⟩ := Set.exists_max_image W Q hW hn
  refine ⟨Q w,by unfold Q; positivity,?_,a,b,h1,h2,h3,?_⟩
  · intro i j hi hj hij
    refine anchor_anti B hB _ ?_ hi hj hij
    intro s t hs ht hst hB'
    obtain ⟨v,hv⟩ := interval_tile x s t hst.le
    have hle := hmax v ⟨by have := hv.1; omega,s,t,hs,ht,hst,hv⟩
    apply sub_nonpos.mp
    rw [slope_tile hc r _ hv]
    exact sub_nonpos.mpr ((div_le_iff₀ (hpos hst hv)).mp hle)
  · apply sub_eq_zero.mp
    rw [slope_tile hc r _ h4]
    unfold Q
    rw [div_mul_cancel₀ _ (hpos h3 h4).ne',sub_self]

lemma slope_copy (hc : Cuts φ x c) (r : ℕ) (q : ℚ) {R : ℕ} {z : ℤ}
    (h : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R → x (z+t) = x t)
    (i : ℤ) (hi : i.natAbs ≤ R) :
    slopeDiff c r q (z+i) - slopeDiff c r q z = slopeDiff c r q i - slopeDiff c r q 0 := by
  have aux (a b : ℤ) (hab : a ≤ b) (hl : -(R : ℤ) ≤ a) (hr : b ≤ R) :
      slopeDiff c r q (z+b) - slopeDiff c r q (z+a) =
      slopeDiff c r q b - slopeDiff c r q a := by
    obtain ⟨w,hw⟩ := interval_tile x a b hab
    have hh : Tile x (z+a) (z+b) w := by
      refine ⟨by have := hw.1; omega,fun t ht => ?_⟩
      rw [add_assoc,h _ (by omega) (by have := hw.1; omega),hw.2 t ht]
    rw [slope_tile hc r q hh,slope_tile hc r q hw]
  rcases le_total 0 i with h0|h0
  · simpa only [add_zero] using aux 0 i h0 (by omega) (by omega)
  · have hh := aux i 0 h0 (by omega) (by omega)
    rw [add_zero] at hh
    linarith

lemma slope_zero (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (hv : isPerronValue φ k) (r p : ℕ) (hp' : 0 < p)
    (he : ∀ i : ℤ, Anchor x i → c^[r+p] i = (k : ℤ)^p*c^[r] i)
    (q : ℚ) (hm : ∀ i j : ℤ, Anchor x i → Anchor x j → i ≤ j →
      slopeDiff c r q j ≤ slopeDiff c r q i)
    (h : ∃ a b : ℤ, Anchor x a ∧ Anchor x b ∧ a < b ∧ slopeDiff c r q b = slopeDiff c r q a)
    (i : ℤ) (hi : Anchor x i) : slopeDiff c r q i = 0 := by
  obtain ⟨a,b,ha',hb,hab,hab'⟩ := h
  obtain ⟨s,hs⟩ := hc.biggap hp hv
  let R := i.natAbs+1
  obtain ⟨L,hL⟩ := frequent hc hp ha R
  let N := 2*L+2*R
  let j := N+s
  let t := p*j
  have hge : N+s ≤ t := Nat.le_mul_of_pos_left j hp'
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hge
  have hg : c^[t] a + (k : ℤ)^N ≤ c^[t] b := by
    rw [hu,Function.iterate_add_apply c (N+s) u a,Function.iterate_add_apply c (N+s) u b]
    have h1 : c^[u] a + 1 ≤ c^[u] b := by have := hc.2.1.iterate u hab; omega
    exact (hs N _).trans ((hc.2.1.iterate _).monotone h1)
  have hpow : (N : ℤ) < (k : ℤ)^N := by exact_mod_cast Nat.lt_pow_self hk
  have he' (w : ℤ) (hw : Anchor x w) : slopeDiff c r q (c^[t] w) =
      ((k^p : ℕ) : ℚ)^j * slopeDiff c r q w := by
    have h1 := iter_scale hc r p he hw j
    have h2 := iter_scale hc r p he (hc.anchor hw 1) j
    rw [← Function.iterate_add_apply c r 1] at h2
    have h3 : c^[r+t] w = ((k^p : ℕ) : ℤ)^j * c^[r] w := by
      rw [add_comm,Function.iterate_add_apply]; exact h1
    have h4 : c^[r+1+t] w = ((k^p : ℕ) : ℤ)^j * c^[r+1] w := by
      rw [add_comm,Function.iterate_add_apply]; exact h2
    unfold slopeDiff
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,h4,h3]
    push_cast
    ring
  have hflat : slopeDiff c r q (c^[t] b) = slopeDiff c r q (c^[t] a) := by
    rw [he' b hb,he' a ha',hab']
  have hconst (w : ℤ) (h : Anchor x w) (hl : c^[t] a ≤ w) (hr : w ≤ c^[t] b) :
      slopeDiff c r q w = slopeDiff c r q (c^[t] a) := by
    exact le_antisymm (hm _ _ (hc.anchor ha' t) h hl)
      (hflat ▸ hm _ _ h (hc.anchor hb t) hr)
  obtain ⟨d,hd,hd',hx⟩ := hL (c^[t] a + L + R)
  let z := c^[t] a + L + R + d
  change ∀ s : ℤ, -(R : ℤ) ≤ s → s ≤ R → x (z+s) = x s at hx
  have hhit (w : ℤ) (hw : Anchor x w) (hle : w.natAbs ≤ i.natAbs) :
      slopeDiff c r q (z+w) = slopeDiff c r q (c^[t] a) := by
    have hA : Anchor x (z+w) := by
      constructor
      · rw [add_sub_assoc,hx _ (by unfold R; omega) (by unfold R; omega),hw.1]
      · rw [hx _ (by unfold R; omega) (by unfold R; omega),hw.2]
    unfold z at *
    unfold N at hpow hg
    apply hconst _ hA <;> unfold R at * <;> omega
  have hh := slope_copy hc r q hx i (by unfold R; omega)
  have hz := hhit 0 (anchor_zero x) (by simp)
  rw [add_zero] at hz
  rw [hhit i hi le_rfl,hz,sub_self] at hh
  have hz' : slopeDiff c r q 0 = 0 := by simp [slopeDiff,Function.iterate_fixed hc.1]
  exact (sub_eq_zero.mp hh.symm).trans hz'

def ExactStep (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∃ r : ℕ, ∀ i : ℤ, Anchor x i → c^[r+1] i = (k : ℤ)*c^[r] i

lemma exact_of_scaling (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hs : Scaling k x c) :
    ExactStep k x c := by
  obtain ⟨r,p,hp',he⟩ := hs
  obtain ⟨q,hq,hm,h⟩ := maximal_slope hc hp ha r
  have step (i : ℤ) (hi : Anchor x i) : (c^[r+1] i : ℚ) = q * c^[r] i :=
    sub_eq_zero.mp (slope_zero hk hc hp ha hv r p hp' he q hm h i hi)
  have loop (i : ℤ) (hi : Anchor x i) (n : ℕ) : (c^[r+n] i : ℚ) = q^n * c^[r] i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := step _ (hc.anchor hi n)
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply,ih,
        show r+1+n = r+(n+1) by omega] at hh
      rw [hh,pow_succ',mul_assoc]
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha 0
  obtain ⟨_,b,_,hb,_,hpos,_⟩ := hB 0
  change 0 < b at hpos
  have hr : 0 < c^[r] b := by
    have hh := hc.2.1.iterate r hpos
    rwa [Function.iterate_fixed hc.1] at hh
  have hpow : (k : ℚ)^p = q^p := by
    apply mul_right_cancel₀ (show (c^[r] b : ℚ) ≠ 0 by positivity)
    have hh := loop b hb p
    rw [he b hb] at hh
    push_cast at hh
    exact hh
  have hq' : (k : ℚ) = q := (pow_left_inj₀ (by positivity) hq hp'.ne').mp hpow
  refine ⟨r,fun i hi => ?_⟩
  have hh := step i hi
  rw [← hq'] at hh
  exact_mod_cast hh

theorem automatic_iff_exact (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (hf : isFixedWord φ x) (ha : isAdmissible φ x) (hv : isPerronValue φ k)
    (hi : (orbitClosure x).Infinite) : isAutomatic k x ↔ ExactStep k x c := by
  refine ⟨fun h => exact_of_scaling hk hc hp ha hv (scaling_of_automatic hk hc hp hf ha hv hi h),?_⟩
  rintro ⟨r,h⟩
  exact uniformize hk hp hc ha ⟨r,1,by decide,by simpa using h⟩


def ShortReturns (x : ℤ → Fin m) (B : ℕ) : Set (List (Fin m)) :=
  {w | w.length ≤ B ∧ ∃ i j, Anchor x i ∧ Anchor x j ∧ Tile x i j w}

theorem return_criterion (hk : 2 ≤ k) (hp : isPrimitive φ) (hf : isFixedWord φ x)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) :
    ∃ B : ℕ, (ShortReturns x B).Finite ∧ (isAutomatic k x ↔
      ∃ r : ℕ, ∀ w ∈ ShortReturns x B, Err φ k (expand φ r w) = 0) := by
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha 0
  refine ⟨B,(short_words m B).subset (fun _ h => h.1),?_⟩
  rw [automatic_iff_exact hk hc hp hf ha hv hi]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r,?_⟩
    rintro w ⟨_,i,j,hi,hj,h⟩
    rw [err_step_cut hc h,hr i hi,hr j hj,sub_self,sub_self,sub_self]
  · rintro ⟨r,hr⟩
    let f := fun i => c^[r+1] i - (k : ℤ)*c^[r] i
    have hz : f 0 = 0 := by simp [f,hc.1,Function.iterate_fixed hc.1]
    have he (i j : ℤ) (hi : Anchor x i) (hj : Anchor x j) (hij : i ≤ j)
        (hb : j-i ≤ B) : f i = f j := by
      obtain ⟨w,hw⟩ := interval_tile x i j hij
      have hh := hr w ⟨by have := hw.1; omega,i,j,hi,hj,hw⟩
      rw [err_step_cut hc hw] at hh
      exact (sub_eq_zero.mp hh).symm
    refine ⟨r,fun i hi => ?_⟩
    have h0 : f i = f 0 := by
      rcases le_total i 0 with h|h
      · exact anchor_chain B hB f he hi (anchor_zero x) h
      · exact (anchor_chain B hB f he (anchor_zero x) hi h).symm
    exact sub_eq_zero.mp (h0.trans hz)


lemma eventual_error (φ : Fin m → List (Fin m)) (k : ℕ) (w : List (Fin m)) (r : ℕ)
    (h : ∀ n : ℕ, Err φ k (expand φ (n+r) w) = 0) :
    Err φ k (expand φ m w) = 0 := by
  classical
  let F := fun (u : List (Fin m)) (n : ℕ) => (Err φ k (expand φ n u) : ℚ)
  let g := fun a : Fin m => F [a]
  let S := Submodule.span ℚ (range g)
  let : FiniteDimensional ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range g)
  have hdim : Module.finrank ℚ S ≤ m := by
    refine (finrank_span_le_card (R := ℚ) (range g)).trans ?_
    rw [Set.toFinset_card]
    simpa using Fintype.card_range_le g
  have hmem (u : List (Fin m)) : F u ∈ S := by
    induction u with
    | nil =>
      have he : F [] = 0 := by
        funext n
        have hn : expand φ n [] = [] := Function.iterate_fixed (by simp) n
        simp [F,hn,Err]
      rw [he]
      exact S.zero_mem
    | cons a u ih =>
      have he : F (a::u) = g a + F u := by
        funext n
        simp only [F,g,Pi.add_apply]
        rw [show a::u = [a] ++ u from rfl,expand_append,Err.append,Int.cast_add]
      rw [he]
      exact S.add_mem (Submodule.subset_span (Set.mem_range_self a)) ih
  let T : Module.End ℚ (ℕ → ℚ) :=
    { toFun := fun f n => f (n+1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hT : ∀ y ∈ S, T y ∈ S := by
    have hh : S ≤ S.comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change T (g a) ∈ S
      have he : T (g a) = F (φ a) := by
        funext n
        change (Err φ k (expand φ (n+1) [a]) : ℚ) = _
        rw [expand_add]
        simp [F,expand]
      rw [he]
      exact hmem _
    exact fun y hy => hh hy
  let P : Module.End ℚ S := T.restrict hT
  let v : S := ⟨F w,hmem w⟩
  have hp (s n : ℕ) : ((P^s) v).val n = F w (n+s) := by
    induction s generalizing n with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ']
      change ((P^s) v).val (n+1) = _
      rw [ih,show n+1+s = n+(s+1) by omega]
  have hk : v ∈ LinearMap.ker (P^r) := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext n
    rw [hp]
    simp [F,h n]
  have hm : v ∈ LinearMap.ker (P^m) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hdim]
    exact Module.End.ker_pow_le_ker_pow_finrank P r hk
  have he := hp m 0
  rw [LinearMap.mem_ker.mp hm,zero_add] at he
  have hz : (Err φ k (expand φ m w) : ℚ) = 0 := he.symm
  exact_mod_cast hz

theorem fixed_depth_criterion (hk : 2 ≤ k) (hp : isPrimitive φ) (hf : isFixedWord φ x)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) :
    ∃ B : ℕ, (ShortReturns x B).Finite ∧ (isAutomatic k x ↔
      ∀ w ∈ ShortReturns x B, Err φ k (expand φ m w) = 0) := by
  obtain ⟨B,hB,hr⟩ := return_criterion hk hp hf ha hv hi
  refine ⟨B,hB,?_,fun h => hr.mpr ⟨m,h⟩⟩
  intro h w hw
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  obtain ⟨r,hs⟩ := (automatic_iff_exact hk hc hp hf ha hv hi).mp h
  obtain ⟨_,i,j,hi,hj,ht⟩ := hw
  apply eventual_error φ k w r
  intro n
  have hh (a : ℤ) (ha : Anchor x a) :
      c^[n+r+1] a = (k : ℤ)*c^[n+r] a := by
    rw [show n+r+1 = r+1+n by omega,add_comm n r,
      Function.iterate_add_apply c (r+1) n,Function.iterate_add_apply c r n]
    exact hs _ (hc.anchor ha n)
  rw [err_step_cut hc ht,hh i hi,hh j hj,sub_self,sub_self,sub_self]


def DepthIdentity (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) : Prop :=
  ∀ i : ℤ, Anchor x i → c^[m+1] i = (k : ℤ)*c^[m] i

lemma depth_of_exact (hc : Cuts φ x c) (h : ExactStep k x c) : DepthIdentity k x c := by
  obtain ⟨r,hs⟩ := h
  have hh (n : ℕ) (a : ℤ) (ha : Anchor x a) :
      c^[n+r+1] a = (k : ℤ)*c^[n+r] a := by
    rw [show n+r+1 = r+1+n by omega,add_comm n r,
      Function.iterate_add_apply c (r+1) n,Function.iterate_add_apply c r n]
    exact hs _ (hc.anchor ha n)
  let f := fun i => c^[m+1] i - (k : ℤ)*c^[m] i
  have hz : f 0 = 0 := by simp [f,hc.1,Function.iterate_fixed hc.1]
  have aux (i j : ℤ) (hi : Anchor x i) (hj : Anchor x j) (hij : i ≤ j) : f j = f i := by
    obtain ⟨w,hw⟩ := interval_tile x i j hij
    have h0 : Err φ k (expand φ m w) = 0 := by
      apply eventual_error φ k w r
      intro n
      rw [err_step_cut hc hw,hh n i hi,hh n j hj,sub_self,sub_self,sub_self]
    rw [err_step_cut hc hw] at h0
    exact sub_eq_zero.mp h0
  intro i hi
  apply sub_eq_zero.mp
  rcases le_total 0 i with h|h
  · exact (aux _ _ (anchor_zero x) hi h).trans hz
  · exact (aux _ _ hi (anchor_zero x) h).symm.trans hz

def DepthClaim : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m) (c : ℤ → ℤ),
    isPrimitive φ → isFixedWord φ x → Cuts φ x c → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → Separated k x → PhaseWindows k x → DepthIdentity k x c

theorem depth_reduction : (type_of% @OMA.S_arxiv_2111_13134.main) ↔ DepthClaim := by
  constructor
  · intro h m k hk φ x c hp hf hc ha hv hi hs hw
    have he := (h hk φ x hp hf ha hv hi).mpr ((factor_iff_windows hk).mpr ⟨hs,hw⟩)
    exact depth_of_exact hc ((automatic_iff_exact hk hc hp hf ha hv hi).mp he)
  · intro h m k hk φ x hp hf ha hv hi
    refine ⟨forward hk hp hf ha hi,fun hfac => ?_⟩
    obtain ⟨c,hc⟩ := cuts_of_fixed hf
    obtain ⟨hs,hw⟩ := (factor_iff_windows hk).mp hfac
    exact (automatic_iff_exact hk hc hp hf ha hv hi).mpr
      ⟨m,h hk φ x c hp hf hc ha hv hi hs hw⟩

/-! New part: the packing criterion. -/

def Windows (k : ℕ) (x : ℤ → Fin m) (R l : ℕ) (r : ℤ) :
    Set (Finset.Ico (-(R : ℤ)) (R+1) → Fin m) :=
  {w | ∃ i : ℤ, i ≡ r [ZMOD (k : ℤ)^l] ∧ w = fun t => x (i + t.val)}

noncomputable def windowCount (k : ℕ) (x : ℤ → Fin m) (R l : ℕ) (r : ℤ) : ℕ :=
  (Windows k x R l r).ncard

lemma count_anti {R l l' : ℕ} {r r' : ℤ} (h : l ≤ l') (he : r' ≡ r [ZMOD (k : ℤ)^l]) :
    windowCount k x R l' r' ≤ windowCount k x R l r := by
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro w ⟨i,hi,rfl⟩
  exact ⟨i,(hi.of_dvd (pow_dvd_pow _ h)).trans he,rfl⟩

lemma count_shift {R l : ℕ} {r e : ℤ} (h1 : -1 ≤ e) (h2 : e ≤ 1) :
    windowCount k x R l (r+e) ≤ windowCount k x (R+1) l r := by
  let f : (Finset.Ico (-((R+1 : ℕ) : ℤ)) ((R+1 : ℕ)+1) → Fin m) →
      (Finset.Ico (-(R : ℤ)) (R+1) → Fin m) := fun w t => w ⟨t.val+e, by
    have := Finset.mem_Ico.mp t.property
    rw [Finset.mem_Ico]
    push_cast
    omega⟩
  refine (Set.ncard_le_ncard (t := f '' Windows k x (R+1) l r) ?_ (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))
  rintro w ⟨i,hi,rfl⟩
  refine ⟨fun t => x (i-e+t.val),⟨i-e,?_,rfl⟩,?_⟩
  · simpa using hi.sub (Int.ModEq.refl e)
  · funext t
    change x (i-e+(t.val+e)) = x (i+t.val)
    congr 1
    ring

lemma count_phase (h : PhaseWindows k x) (z : Odometer k) :
    ∃ B : ℕ, ∀ R : ℕ, ∃ l : ℕ, windowCount k x R l (z.val l).val ≤ B := by
  obtain ⟨B,hB⟩ := h z
  refine ⟨B,fun R => ?_⟩
  obtain ⟨l,g,hg⟩ := hB (R+1)
  refine ⟨l,?_⟩
  have ex (w : Finset.Ico (-(R : ℤ)) (R+1) → Fin m) : ∃ i : ℤ,
      w ∈ Windows k x R l (z.val l).val →
        i ≡ (z.val l).val [ZMOD (k : ℤ)^l] ∧ w = fun t => x (i + t.val) := by
    by_cases hw : w ∈ Windows k x R l (z.val l).val
    · obtain ⟨i,hi⟩ := hw
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose i hi using ex
  have hh := Set.ncard_le_ncard_of_injOn (s := Windows k x R l (z.val l).val)
    (t := (Set.univ : Set (Fin B))) (fun w => g (i w)) (fun _ _ => Set.mem_univ _) (by
      intro v hv w hw he
      rw [(hi v hv).2,(hi w hw).2]
      funext t
      have ht := Finset.mem_Ico.mp t.property
      exact hg _ _ (hi v hv).1 (hi w hw).1 he t.val (by push_cast; omega) (by push_cast; omega))
    (Set.toFinite _)
  rwa [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at hh

open MeasureTheory Filter Topology

lemma fiber_measure {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddLeftInvariant]
    {N : ℕ} [NeZero N] (p : G →+ ZMod N) (hp : Continuous p) {a : G} (ha : p a = 1)
    (s : Finset (ZMod N)) : μ (p ⁻¹' s) = s.card * μ (p ⁻¹' {0}) := by
  rw [← sum_measure_preimage_singleton s
    (fun y _ => ((isOpen_discrete _).preimage hp).measurableSet)]
  rw [Finset.sum_congr rfl (g := fun _ => μ (p ⁻¹' {0})) (fun r _ => ?_),
    Finset.sum_const, nsmul_eq_mul]
  rw [← measure_preimage_add μ (r.val • a) (p ⁻¹' {r})]
  congr 1
  ext h
  simp [ha]

/-- The abstract zero-one law: residue counts on a compact monothetic group. -/
lemma zero_one {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [NeZero k] {a : G}
    (ha : DenseRange fun n : ℤ => n • a) (p : (l : ℕ) → G →+ ZMod (k^l))
    (hp : ∀ l, Continuous (p l)) (h1 : ∀ l, p l a = 1)
    (F : (R l : ℕ) → ZMod (k^l) → ℕ)
    (hl : ∀ R l z, F R (l+1) (p (l+1) z) ≤ F R l (p l z))
    (hs : ∀ R l r, F R l (r+1) ≤ F (R+1) l r) (hs' : ∀ R l r, F R l (r-1) ≤ F (R+1) l r)
    (hz : ∀ z, ∃ B, ∀ R, ∃ l, F R l (p l z) ≤ B) :
    ∃ B, ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∃ l₀, ∀ l ≥ l₀,
      ((Finset.univ.filter fun r : ZMod (k^l) => B < F R l r).card : ℝ) ≤ ε * (k : ℝ)^l := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.addHaarMeasure_self⟩
  have herg : Ergodic (a + ·) μ := ergodic_add_left_of_denseRange_zsmul ha μ
  let V := fun (R B l : ℕ) => {z : G | F R l (p l z) ≤ B}
  let U := fun (R B : ℕ) => ⋃ l, V R B l
  let S := fun B : ℕ => ⋂ R, U R B
  have hVo (R B l : ℕ) : IsOpen (V R B l) :=
    (isOpen_discrete {r | F R l r ≤ B}).preimage (hp l)
  have hUo (R B : ℕ) : IsOpen (U R B) := isOpen_iUnion fun l => hVo R B l
  have hSm (B : ℕ) : MeasurableSet (S B) :=
    MeasurableSet.iInter fun R => (hUo R B).measurableSet
  have hinv (B : ℕ) : (a + ·) ⁻¹' S B = S B := by
    ext z
    simp only [S,U,V,mem_preimage,mem_iInter,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro h R
      obtain ⟨l,hl⟩ := h (R+1)
      refine ⟨l,?_⟩
      have := (hs' R l _).trans hl
      rwa [map_add,h1,add_sub_cancel_left] at this
    · intro h R
      obtain ⟨l,hl⟩ := h (R+1)
      refine ⟨l,?_⟩
      rw [map_add,h1,add_comm]
      exact (hs R l _).trans hl
  have hcov : ⋃ B, S B = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨B,hB⟩ := hz z
    refine mem_iUnion.mpr ⟨B,mem_iInter.mpr fun R => ?_⟩
    obtain ⟨l,hl⟩ := hB R
    exact mem_iUnion.mpr ⟨l,hl⟩
  have hex : ∃ B, μ (S B)ᶜ = 0 := by
    by_contra! h
    have hh : ∀ B, μ (S B) = 0 := fun B =>
      (herg.toPreErgodic.measure_self_or_compl_eq_zero (hSm B) (hinv B)).resolve_right (h B)
    have := measure_iUnion_null hh
    rw [hcov,measure_univ] at this
    exact one_ne_zero this
  obtain ⟨B,hB⟩ := hex
  refine ⟨B,fun R ε hε => ?_⟩
  have hU : μ (U R B) = 1 := by
    rw [← prob_compl_eq_zero_iff (hUo R B).measurableSet]
    exact measure_mono_null (compl_subset_compl.mpr (iInter_subset _ R)) hB
  have hmono : Monotone (V R B) := monotone_nat_of_le_succ fun l z hh => (hl R l z).trans hh
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ (U R B))).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  rw [hU,ENNReal.toReal_one] at ht
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))
  refine ⟨l₀,fun l hl' => ?_⟩
  have hgood := h₀ l hl'
  simp only [Function.comp_apply] at hgood
  let c := (μ (p l ⁻¹' {0})).toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hm (s : Finset (ZMod (k^l))) : (μ (p l ⁻¹' s)).toReal = s.card * c := by
    rw [fiber_measure μ (p l) (hp l) (h1 l),ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have hall : ((k : ℝ)^l) * c = 1 := by
    have := hm Finset.univ
    rw [Finset.coe_univ,preimage_univ,measure_univ,ENNReal.toReal_one,Finset.card_univ,
      ZMod.card,Nat.cast_pow] at this
    exact this.symm
  have hV : (V R B l) = p l ⁻¹' (Finset.univ.filter fun r : ZMod (k^l) => F R l r ≤ B) := by
    ext z
    simp [V]
  rw [hV,hm] at hgood
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (k^l))))
    (fun r => F R l r ≤ B)
  simp only [not_le,Finset.card_univ,ZMod.card] at hsum
  have hsum' : ((Finset.univ.filter fun r : ZMod (k^l) => F R l r ≤ B).card : ℝ) +
      (Finset.univ.filter fun r : ZMod (k^l) => B < F R l r).card = (k : ℝ)^l := by
    exact_mod_cast hsum
  set g := ((Finset.univ.filter fun r : ZMod (k^l) => F R l r ≤ B).card : ℝ)
  set b := ((Finset.univ.filter fun r : ZMod (k^l) => B < F R l r).card : ℝ)
  have hbc : b * c ≤ ε := by
    have : g * c + b * c = 1 := by rw [← add_mul,hsum',hall]
    linarith
  calc
    b = (b * c) * (k : ℝ)^l := by rw [mul_assoc,mul_comm c,hall,mul_one]
    _ ≤ ε * (k : ℝ)^l := mul_le_mul_of_nonneg_right hbc (by positivity)

abbrev Big (k : ℕ) : Type := (n : ℕ) → ZMod (k^n)

/-- The odometer as a compact group: the closure of the integers in the product. -/
abbrev Line (k : ℕ) : AddSubgroup (Big k) :=
  (AddSubgroup.zmultiples (1 : Big k)).topologicalClosure

lemma line_compat (z : Line k) (l : ℕ) :
    ZMod.castHom (pow_dvd_pow k l.le_succ) (ZMod (k^l)) (z.val (l+1)) = z.val l := by
  have hc : IsClosed {w : Big k |
      ZMod.castHom (pow_dvd_pow k l.le_succ) (ZMod (k^l)) (w (l+1)) = w l} :=
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply (l+1))) (continuous_apply l)
  refine closure_minimal ?_ hc z.property
  rintro _ ⟨n,rfl⟩
  change ZMod.castHom (pow_dvd_pow k l.le_succ) (ZMod (k^l)) (n • (1 : ZMod (k^(l+1)))) =
    n • (1 : ZMod (k^l))
  rw [map_zsmul,map_one]

lemma line_val [NeZero k] (z : Line k) (l : ℕ) :
    (z.val (l+1)).val % k^l = (z.val l).val := by
  rw [← ZMod.val_natCast,ZMod.natCast_val,← line_compat z l,ZMod.castHom_apply]

def lineOne (k : ℕ) : Line k := ⟨1,subset_closure (AddSubgroup.mem_zmultiples _)⟩

lemma line_dense (k : ℕ) : DenseRange fun n : ℤ => n • lineOne k := by
  intro z
  rw [closure_subtype]
  refine closure_mono ?_ z.property
  rintro _ ⟨n,rfl⟩
  exact ⟨n • lineOne k,⟨n,rfl⟩,rfl⟩

lemma mod_cast_iff {l : ℕ} {i j : ℤ} :
    i ≡ j [ZMOD (k : ℤ)^l] ↔ (i : ZMod (k^l)) = (j : ZMod (k^l)) := by
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow]

/-- Packing criterion, for windows of every radius R. -/
theorem packing_radius (hk : 2 ≤ k) (h : PhaseWindows k x) :
    ∃ B : ℕ, ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      (((Finset.range (k^l)).filter fun r : ℕ => B < windowCount k x R l r).card : ℝ) ≤
        ε * (k : ℝ)^l := by
  have : NeZero k := ⟨by omega⟩
  have : CompactSpace (Line k) := isCompact_iff_compactSpace.mp
    (AddSubgroup.isClosed_topologicalClosure _).isCompact
  have : SecondCountableTopology (Line k) :=
    TopologicalSpace.Subtype.secondCountableTopology (Line k : Set (Big k))
  let p := fun l : ℕ =>
    (Pi.evalAddMonoidHom (fun n => ZMod (k^n)) l).comp (Line k).subtype
  obtain ⟨B,hB⟩ := zero_one (k := k) (line_dense k) p
    (fun l => (continuous_apply l).comp continuous_subtype_val) (fun _ => rfl)
    (fun R l r => windowCount k x R l (r.val : ℤ))
    (fun R l z => count_anti l.le_succ (by
      rw [← Nat.cast_pow,Int.natCast_modEq_iff]
      exact (line_val z l).trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm))
    (fun R l r => (count_anti le_rfl (by rw [mod_cast_iff]; simp)).trans
      (count_shift (e := 1) (by omega) (by omega)))
    (fun R l r => (count_anti le_rfl (by rw [mod_cast_iff]; simp [sub_eq_add_neg])).trans
      (count_shift (e := -1) (by omega) (by omega)))
    (fun z => count_phase h
      ⟨fun n => ⟨(z.val n).val,ZMod.val_lt _⟩,fun n => line_val z n⟩)
  refine ⟨B,fun R ε hε => ?_⟩
  obtain ⟨l₀,h₀⟩ := hB R ε hε
  refine ⟨l₀,fun l hl => le_trans ?_ (h₀ l hl)⟩
  rw [Nat.cast_le]
  refine Finset.card_le_card_of_injOn (fun r : ℕ => (r : ZMod (k^l))) ?_ ?_
  · intro r hr
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h1)]
  · intro r hr s hs he
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] at this

/-- Packing criterion (fact F1): one bound B serves almost every residue at every level n. -/
theorem packing (hk : 2 ≤ k) (h : finiteOdometerFactor k x) :
    ∃ B : ℕ, ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      (((Finset.range (k^l)).filter fun r : ℕ => B < windowCount k x (k^n) l r).card : ℝ) ≤
        ε * (k : ℝ)^l := by
  obtain ⟨B,hB⟩ := packing_radius hk (phase_windows h)
  exact ⟨B,fun n => hB (k^n)⟩


/-! Ball lemma (translated fills): a coset of d inside the level-(n+D) cut set of one letter forces k^n ≤ B*d. -/

def FillsAt (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) (a : Fin m) (n d : ℕ) (w : ℤ) : Prop :=
  ∀ l : ℕ, ∀ t : ℤ, (d : ℤ) ∣ t → ∃ i : ℤ, x i = a ∧ c^[n] i ≡ w + t [ZMOD (k : ℤ)^l]

lemma sparse_bound_at (hc : Cuts φ x c) {a : Fin m} {B D n d p : ℕ} {w0 : ℤ}
    (hd : 0 < d) (hp : expand φ p [a] = u ++ [x (-1),x 0] ++ v)
    (h : ∃ l : ℕ, Sparse k x c B D n l) (hfill : FillsAt k x c a (n+D+p) d w0) :
    k^n ≤ (B+1)*d := by
  obtain ⟨l,f,hf⟩ := h
  let w := u ++ [x (-1)]
  let s := ((expand φ (n+D) w).length : ℤ)
  let r := fun j : Fin (B+1) => (s+w0) % (d : ℤ) + j.val * (d : ℤ)
  have hd' : 0 < (d : ℤ) := by omega
  by_contra! hlt
  have hlt' : ((B : ℤ)+1)*d < (k : ℤ)^n := by exact_mod_cast hlt
  have ex (j : Fin (B+1)) : ∃ b, r j = f b := by
    have hdiv : (d : ℤ) ∣ r j - s - w0 := by
      have he := Int.emod_add_mul_ediv (s+w0) d
      refine ⟨(j.val : ℤ) - (s+w0)/d, ?_⟩
      dsimp only [r]
      rw [mul_sub, mul_comm (d : ℤ) (j.val : ℤ)]
      omega
    obtain ⟨i,hi,he⟩ := hfill l (r j - s - w0) hdiv
    have he' : c^[n+D+p] i ≡ r j - s [ZMOD (k : ℤ)^l] := by
      rwa [show w0 + (r j - s - w0) = r j - s by ring] at he
    have hh : expand φ p [x i] = (u ++ [x (-1)]) ++ [x 0] ++ v := by
      rw [hi,hp]; simp
    apply hf _ (at_anchor hc hh)
    · unfold r
      exact add_nonneg (Int.emod_nonneg _ hd'.ne') (by positivity)
    · have hm := mul_le_mul_of_nonneg_right (show (j.val : ℤ) ≤ B by omega) hd'.le
      have := Int.emod_lt_of_pos (s+w0) hd'
      rw [add_mul,one_mul] at hlt'
      unfold r
      omega
    · have hp' : expand φ p [x i] = w ++ ([x 0] ++ v) := by rw [hh,List.append_assoc]
      rw [prefix_cut hc hp' (n+D)]
      simpa only [sub_add_cancel] using he'.add_right s
  choose g hg using ex
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hri : r i = r j := by rw [hg i,hg j,he]
  have hv := mul_right_cancel₀ hd'.ne' (add_left_cancel hri)
  exact hij (Fin.ext (by exact_mod_cast hv))

/-- Ball lemma: under a finite odometer factor, a translated coset w + dℤ of residues met by the
level-(n+D) cuts at one letter, modulo every power of k, has k^n ≤ B*d. -/
lemma fill_bound_at (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite)
    (h : finiteOdometerFactor k x) :
    ∃ B D : ℕ, ∀ (n d : ℕ) (a : Fin m) (w : ℤ), 0 < d → FillsAt k x c a (n+D) d w →
      k^n ≤ B*d := by
  obtain ⟨B,D,he⟩ := factor_sparse hk hc hp hv hi h
  obtain ⟨p,hp⟩ := central hp ha
  refine ⟨B+1,D+p,fun n d a w hd hfill => ?_⟩
  obtain ⟨u,v,hu⟩ := hp a
  rw [← Nat.add_assoc] at hfill
  exact sparse_bound_at hc hd hu (he n) hfill


/-- Weakest target contradicting the ball lemma: for a non-automatic point, the level-(n+D)
cuts at some letter fill a translated coset of modulus d with B*d < k^n. -/
def BallClaim : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k → ∀ (φ : Fin m → List (Fin m)) (x : ℤ → Fin m) (c : ℤ → ℤ),
    isPrimitive φ → isFixedWord φ x → Cuts φ x c → isAdmissible φ x → isPerronValue φ k →
    (orbitClosure x).Infinite → ¬ isAutomatic k x →
    ∀ B D : ℕ, ∃ (n d : ℕ) (a : Fin m) (w : ℤ), 0 < d ∧ B*d < k^n ∧ FillsAt k x c a (n+D) d w

theorem ball_reduction (h : BallClaim) : type_of% @OMA.S_arxiv_2111_13134.main := by
  intro m k hk φ x hp hf ha hv hi
  refine ⟨forward hk hp hf ha hi,fun hfac => ?_⟩
  by_contra hna
  obtain ⟨c,hc⟩ := cuts_of_fixed hf
  obtain ⟨B,D,hB⟩ := fill_bound_at hk hc hp ha hv hi hfac
  obtain ⟨n,d,a,w,hd,hlt,hfill⟩ := h hk φ x c hp hf hc ha hv hi hna B D
  exact absurd (hB n d a w hd hfill) (not_le.mpr hlt)


/-- offset, in Perron coordinates, between the streams of x read from i and from j, at time t -/
def E (H : ℤ → ℤ) (i j t : ℤ) : ℤ := H (j+t) - H (i+t)

def Near (k : ℕ) (δ : ℝ) (s : ℕ) (w e : ℤ) : Prop :=
  ∃ n : ℤ, |((e - w - n * (k : ℤ)^s : ℤ) : ℝ)| ≤ δ * (k : ℝ)^s

structure Drift (k : ℕ) (x : ℤ → Fin m) (c : ℤ → ℤ) (H : ℤ → ℤ) (a : ℕ → ℝ) (p q V : ℕ) : Prop where
  hp : 0 < p
  hq : 0 < q
  zero : c 0 = 0
  mono : StrictMono c
  step : ∃ v : Fin m → ℤ, (∀ b, 1 ≤ v b ∧ v b ≤ V) ∧ ∀ i, H (i+1) = H i + v (x i)
  scale : ∀ i, H (c i) = k * H i
  loc : ∀ i j : ℤ, x i = x j → c (i+1) - c i = c (j+1) - c j ∧
    ∀ t : ℤ, 0 ≤ t → t < c (i+1) - c i → x (c i + t) = x (c j + t)
  recur : ∀ N : ℕ, ∃ R : ℕ, ∀ i j : ℤ, ∃ t : ℤ, 0 ≤ t ∧ t ≤ R ∧
    ∀ n : ℤ, 0 ≤ n → n < N → x (j+t+n) = x (i+n)
  upper : ∀ R : ℕ, ∃ C : ℝ, ∃ s0 : ℕ, 0 < C ∧ ∀ s, s0 ≤ s → ∀ i j : ℤ, |j-i| ≤ R * (k : ℤ)^s →
    |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ C * a s
  attain : ∀ s, ∃ i : ℤ, a s = |(((q * c^[s] (i+1) - p * H (c^[s] (i+1))) -
    (q * c^[s] i - p * H (c^[s] i)) : ℤ) : ℝ)|
  one : ∀ s, 1 ≤ a s
  lg : ∀ A : ℝ, ∃ g s0 : ℕ, ∀ s, s0 ≤ s → A * a s ≤ a (s+g)
  ug : ∃ C θ : ℝ, 0 < C ∧ 1 < θ ∧ θ < k ∧ ∀ s g, a (s+g) ≤ C * θ^g * a s


lemma gH_incr {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) (i t : ℤ)
    (ht : 0 ≤ t) : t ≤ H (i+t) - H i ∧ H (i+t) - H i ≤ V * t := by
  lift t to ℕ using ht
  obtain ⟨v, hv, hs⟩ := D.step
  induction t with
  | zero => simp
  | succ n ih =>
    have h1 := hs (i+n)
    have h2 := hv (x (i+n))
    push_cast
    rw [← add_assoc, h1]
    constructor
    · linarith [ih.1, h2.1]
    · linarith [ih.2, h2.2]

lemma gH_scale {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) (s : ℕ) (i : ℤ) :
    H (c^[s] i) = (k:ℤ)^s * H i := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', D.scale, ih]; ring

def Ag (x : ℤ → Fin m) (p p' L : ℤ) : Prop := ∀ t : ℤ, 0 ≤ t → t < L → x (p+t) = x (p'+t)

lemma Ag_H {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) {y y' L : ℤ}
    (h : Ag x y y' L) (t : ℤ) (ht : 0 ≤ t) : t ≤ L → H (y+t) - H y = H (y'+t) - H y' := by
  lift t to ℕ using ht
  obtain ⟨v, hv, hs⟩ := D.step
  induction t with
  | zero => simp
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    have h1 := ih (by omega)
    have h2 := h n (by omega) (by omega)
    rw [← add_assoc, ← add_assoc, hs, hs, h2]
    linarith

lemma Ag_c {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) {y y' : ℤ} (N : ℕ)
    (h : Ag x y y' N) : c (y+N) - c y = c (y'+N) - c y' ∧ Ag x (c y) (c y') (c (y+N) - c y) := by
  induction N with
  | zero =>
    refine ⟨by simp, fun t h1 h2 => ?_⟩
    simp at h2
    omega
  | succ n ih =>
    have h1 := ih (fun t a b => h t a (by push_cast; omega))
    have h2 := D.loc (y+n) (y'+n) (h n (by omega) (by push_cast; omega))
    push_cast
    rw [← add_assoc, ← add_assoc]
    refine ⟨by linarith [h1.1, h2.1], ?_⟩
    intro t ht htL
    by_cases hc : t < c (y+n) - c y
    · exact h1.2 t ht hc
    · have h3 := h2.2 (t - (c (y+n) - c y)) (by omega) (by omega)
      have e1 : c (y+n) + (t - (c (y+n) - c y)) = c y + t := by ring
      have e2 : c (y'+n) + (t - (c (y+n) - c y)) = c y' + t := by linarith [h1.1]
      rwa [e1, e2] at h3

lemma Ag_iter {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) (s : ℕ) {y y' : ℤ}
    (N : ℕ) (h : Ag x y y' N) : c^[s] (y+N) - c^[s] y = c^[s] (y'+N) - c^[s] y' ∧
      Ag x (c^[s] y) (c^[s] y') (c^[s] (y+N) - c^[s] y) := by
  induction s with
  | zero =>
    refine ⟨by simp, ?_⟩
    simpa using h
  | succ s ih =>
    simp only [Function.iterate_succ_apply']
    have hm : c^[s] y ≤ c^[s] (y+N) := (D.mono.iterate s).monotone (by omega)
    obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hm)
    have h1 := Ag_c D L (by rw [← hL]; exact ih.2)
    have e1 : c^[s] y + (L:ℤ) = c^[s] (y+N) := by omega
    have e2 : c^[s] y' + (L:ℤ) = c^[s] (y'+N) := by have := ih.1; omega
    rw [e1, e2] at h1
    exact h1

lemma g_tile {f : ℤ → ℤ} (hf : StrictMono f) (y : ℤ) : ∃ p, f p ≤ y ∧ y < f (p+1) := by
  have key : ∀ (b : ℤ) (n : ℕ), (n:ℤ) ≤ f (b+n) - f b := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hf (show b + n < b + (n+1:ℕ) by push_cast; omega)
      push_cast at this ⊢
      omega
  have hb : ∃ b : ℤ, ∀ z, f z ≤ y → z ≤ b := by
    refine ⟨|y| + |f 0|, fun z hz => ?_⟩
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ z := by linarith [abs_nonneg y, abs_nonneg (f 0)]
    lift z to ℕ using h0
    have := key 0 z
    rw [zero_add] at this
    linarith [le_abs_self y, neg_abs_le (f 0)]
  have hi : ∃ z, f z ≤ y := by
    refine ⟨-((y.natAbs + (f 0).natAbs : ℕ) : ℤ), ?_⟩
    have := key (-((y.natAbs + (f 0).natAbs : ℕ) : ℤ)) (y.natAbs + (f 0).natAbs)
    rw [neg_add_cancel] at this
    omega
  obtain ⟨z, hz, hz'⟩ := Int.exists_greatest_of_bdd hb hi
  refine ⟨z, hz, ?_⟩
  by_contra hc
  have := hz' (z+1) (by omega)
  omega

lemma g_len {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) (s : ℕ) (y n : ℤ)
    (hn : 0 ≤ n) : c^[s] (y+n) - c^[s] y ≤ V * n * (k:ℤ)^s ∧
      (k:ℤ)^s * n ≤ V * (c^[s] (y+n) - c^[s] y) := by
  have hm : c^[s] y ≤ c^[s] (y+n) := (D.mono.iterate s).monotone (by omega)
  have h1 := gH_incr D (c^[s] y) (c^[s] (y+n) - c^[s] y) (by omega)
  have h2 := gH_incr D y n hn
  rw [add_sub_cancel, gH_scale D, gH_scale D] at h1
  have hk : (0:ℤ) ≤ (k:ℤ)^s := by positivity
  constructor
  · nlinarith [h1.1, mul_le_mul_of_nonneg_left h2.2 hk]
  · nlinarith [h1.2, mul_le_mul_of_nonneg_left h2.1 hk]

lemma ap_iter {f : ℤ → ℝ} {b T : ℤ} {e : ℝ} (hb : 0 < b)
    (h : ∀ τ, 0 ≤ τ → τ ≤ T → |f (τ+b) - f τ - (f b - f 0)| ≤ e) (ρ : ℤ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ρ + n*b ≤ T + b → |f (ρ+n*b) - f ρ - n*(f b - f 0)| ≤ n*e := by
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    have h1 := ih (by linarith)
    have h2 := h (ρ+n*b) (by positivity) (by linarith)
    have e1 : ρ + ((n:ℤ)+1)*b = ρ+n*b+b := by ring
    rw [e1]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma ap_final {f : ℤ → ℝ} {b T X T2 : ℤ} {e B1 B2 : ℝ} (hb : 0 < b) (hX : 2*b ≤ X) (hXT : X ≤ T)
    (h20 : 0 ≤ T2) (h2T : T2 ≤ T)
    (h : ∀ τ, 0 ≤ τ → τ ≤ T → |f (τ+b) - f τ - (f b - f 0)| ≤ e)
    (hl : ∀ t, 0 ≤ t → t ≤ X → |f t - f 0| ≤ B1)
    (hs : ∀ t, 0 ≤ t → t ≤ b → |f t - f 0| ≤ B2) :
    |f T2 - f 0| ≤ 2*T2*B1/X + 2*e*T2/b + B2 := by
  have he : 0 ≤ e := (abs_nonneg _).trans (h 0 le_rfl (by omega))
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans (hl 0 le_rfl (by omega))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (by omega : 0 ≤ X) hb.le)
  obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg h20 hb.le)
  have h1 : (n:ℤ)*b ≤ X := by rw [← hn]; exact Int.ediv_mul_le _ hb.ne'
  have h2 : X < ((n:ℤ)+1)*b := by rw [← hn]; exact Int.lt_ediv_add_one_mul_self X hb
  have h3 : T2 % b + (n':ℤ)*b = T2 := by rw [← hn']; exact Int.emod_add_ediv_mul T2 b
  have h4 : 0 ≤ T2 % b := Int.emod_nonneg _ hb.ne'
  have h5 : T2 % b < b := Int.emod_lt_of_pos _ hb
  have a1 := ap_iter hb h 0 le_rfl n (by linarith)
  have a2 := hl (n*b) (by positivity) h1
  have a4 := ap_iter hb h (T2 % b) h4 n' (by linarith)
  have a5 := hs (T2 % b) h4 h5.le
  rw [h3] at a4
  rw [zero_add] at a1
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hXR : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h6 : (X:ℝ) ≤ 2*n*b := by
    have : X ≤ 2*n*b := by linarith
    exact_mod_cast this
  have h7 : (n':ℝ)*b ≤ T2 := by
    have : (n':ℤ)*b ≤ T2 := by linarith
    exact_mod_cast this
  generalize f b - f 0 = d at *
  have a3 : n * |d| ≤ B1 + n*e := by
    rw [← Nat.abs_cast n, ← abs_mul]
    rw [Nat.abs_cast]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hd : |d| ≤ 2*b*B1/X + e := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hXR]
    rcases le_total (|d| - e) 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 hXR.le).trans (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left h6 h0]
  have a6 : |f T2 - f 0| ≤ n'*(|d| + e) + B2 := by
    have e1 : f T2 - f 0 = (f T2 - f (T2 % b) - n'*d) + n'*d + (f (T2 % b) - f 0) := by ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    linarith
  have a7 : (n':ℝ)*(|d| + e) ≤ (T2/b)*(2*b*B1/X + 2*e) := by
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    rwa [le_div_iff₀ hbR]
  have a8 : ((T2:ℝ)/b)*(2*b*B1/X + 2*e) = 2*T2*B1/X + 2*e*T2/b := by
    field_simp
  linarith

lemma g_core {H : ℤ → ℤ} {p q : ℕ} {P Q T X T2 : ℤ} {ε B1 B2 : ℝ} {g : ℤ → ℤ} (hPQ : P < Q)
    (hX : 2*(Q-P) ≤ X) (hXT : X ≤ T) (h20 : 0 ≤ T2) (h2T : T2 ≤ T)
    (h1 : ∀ τ, 0 ≤ τ → τ ≤ T → |((H (P+τ) - H P - g τ : ℤ):ℝ)| ≤ ε)
    (h2 : ∀ τ, 0 ≤ τ → τ ≤ T → |((H (Q+τ) - H Q - g τ : ℤ):ℝ)| ≤ ε)
    (hl : ∀ t, 0 ≤ t → t ≤ X →
      |(((q * (P+t) - p * H (P+t)) - (q * P - p * H P) : ℤ) : ℝ)| ≤ B1)
    (hs : ∀ t, 0 ≤ t → t ≤ Q-P →
      |(((q * (P+t) - p * H (P+t)) - (q * P - p * H P) : ℤ) : ℝ)| ≤ B2) :
    |((q*T2 - p * g T2 : ℤ):ℝ)| ≤ 2*T2*B1/X + 2*(2*p*ε)*T2/((Q-P:ℤ):ℝ) + B2 + p*ε := by
  have hp : (0:ℝ) ≤ p := by positivity
  have main := ap_final (f := fun t => ((q * (P+t) - p * H (P+t) : ℤ):ℝ)) (b := Q-P) (T := T)
    (X := X) (T2 := T2) (e := 2*p*ε) (B1 := B1) (B2 := B2) (by omega) hX hXT h20 h2T ?_ ?_ ?_
  · have h3 := mul_le_mul_of_nonneg_left (h1 T2 h20 h2T) hp
    rw [← Nat.abs_cast p, ← abs_mul, Nat.abs_cast] at h3
    have e1 : ((q*T2 - p * g T2 : ℤ):ℝ) =
        (((q * (P+T2) - p * H (P+T2) : ℤ):ℝ) - ((q * (P+0) - p * H (P+0) : ℤ):ℝ)) +
          p * ((H (P+T2) - H P - g T2 : ℤ):ℝ) := by
      rw [add_zero]; push_cast; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro τ h0 hT
    have h3 := mul_le_mul_of_nonneg_left (h1 τ h0 hT) hp
    have h4 := mul_le_mul_of_nonneg_left (h2 τ h0 hT) hp
    rw [← Nat.abs_cast p, ← abs_mul, Nat.abs_cast] at h3 h4
    have e1 : P + (τ + (Q-P)) = Q + τ := by ring
    have e2 : P + (Q-P) = Q := by ring
    simp only [e1, e2, add_zero]
    have e3 : ((q * (P + (τ + (Q-P))) - p * H (Q+τ) : ℤ):ℝ) - ((q * (P+τ) - p * H (P+τ) : ℤ):ℝ)
        - (((q * (P + (Q-P)) - p * H Q : ℤ):ℝ) - ((q * P - p * H P : ℤ):ℝ)) =
        p * ((H (P+τ) - H P - g τ : ℤ):ℝ) - p * ((H (Q+τ) - H Q - g τ : ℤ):ℝ) := by
      push_cast; ring
    push_cast at e3 h3 h4 ⊢
    rw [show (q:ℝ) * (P + (τ + (Q-P))) = q * (Q + τ) by ring,
      show (q:ℝ) * (P + (Q-P)) = q * Q by ring] at e3
    rw [e3]
    refine (abs_sub _ _).trans ?_
    linarith
  · intro t h0 h1'
    have := hl t h0 h1'
    simp only [add_zero]
    rw [← Int.cast_sub]
    exact this
  · intro t h0 h1'
    have := hs t h0 h1'
    simp only [add_zero]
    rw [← Int.cast_sub]
    exact this

lemma g_anchor {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) {s : ℕ} {i0 : ℤ}
    {N0 R C : ℕ} {δ ε : ℝ} {w i j : ℤ} (hδ : δ ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ (k:ℤ)^s)
    (hk : 0 < k)
    (hR : ∀ j : ℤ, ∃ t : ℤ, 0 ≤ t ∧ t ≤ R ∧ ∀ n : ℤ, 0 ≤ n → n < N0 → x (j+t+n) = x (i0+n))
    (hC : V*(R+1+N0) ≤ C)
    (hn : ∀ t : ℤ, 0 ≤ t → t ≤ C * (k : ℤ)^s → Near k δ s w (E H i j t))
    (ho : ∀ t1 t2 : ℤ, 0 ≤ t1 → t1 ≤ C * (k : ℤ)^s → 0 ≤ t2 → t2 ≤ C * (k : ℤ)^s →
      ((E H i j t1 - E H i j t2 : ℤ) : ℝ) < ε) :
    ∃ P p' l : ℤ, c^[s] p' ≤ P ∧ P ≤ c^[s] p' + V * (k:ℤ)^s ∧ -2 ≤ l ∧ l ≤ V+1 ∧
      |((H P - (k:ℤ)^s * H p' - w - l * (k:ℤ)^s : ℤ):ℝ)| ≤ δ * (k:ℝ)^s ∧
      ∀ τ, 0 ≤ τ → τ ≤ c^[s] (i0+N0) - c^[s] i0 →
        |((H (P+τ) - H P - (H (c^[s] i0 + τ) - H (c^[s] i0)) : ℤ) : ℝ)| ≤ ε := by
  have hK : (0:ℤ) < (k:ℤ)^s := by positivity
  obtain ⟨u, hu1, hu2⟩ := g_tile (D.mono.iterate s) i
  obtain ⟨t, ht0, htR, ht⟩ := hR (u+1)
  have hag : Ag x i0 (u+1+t) N0 := fun n h1 h2 => (ht n h1 h2).symm
  obtain ⟨it1, it2⟩ := Ag_iter D s N0 hag
  have hp1 : c^[s] (u+1) ≤ c^[s] (u+1+t) := (D.mono.iterate s).monotone (by omega)
  have hp2 : c^[s] (u+1+t) ≤ c^[s] (u+1+t+N0) := (D.mono.iterate s).monotone (by omega)
  have hlen := (g_len D s u (1+t+N0) (by omega)).1
  have e0 : u + (1+t+N0) = u+1+t+N0 := by ring
  rw [e0] at hlen
  have hC' : (V:ℤ) * (1+t+N0) * (k:ℤ)^s ≤ C * (k:ℤ)^s := by
    apply mul_le_mul_of_nonneg_right _ hK.le
    have h1 : (V:ℤ)*(1+t+N0) ≤ V*(R+1+N0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h1.trans (by exact_mod_cast hC)
  generalize hpe : u+1+t = y at *
  obtain ⟨t0, ht0e⟩ : ∃ t0, t0 = c^[s] y - i := ⟨_, rfl⟩
  have hi : i + t0 = c^[s] y := by omega
  obtain ⟨p', hp'1, hp'2⟩ := g_tile (D.mono.iterate s) (j+t0)
  obtain ⟨n, hn1⟩ := hn t0 (by omega) (by omega)
  unfold E at hn1 ho
  rw [hi, gH_scale D] at hn1
  have hHy := gH_scale D s y
  have hb1 := (gH_incr D (c^[s] p') (j+t0 - c^[s] p') (by omega)).1
  have hb2 := (gH_incr D (j+t0) (c^[s] (p'+1) - (j+t0)) (by omega)).1
  rw [add_sub_cancel, gH_scale D] at hb1 hb2
  have hb3 := (gH_incr D p' 1 (by omega)).2
  have hb4 := mul_le_mul_of_nonneg_left hb3 hK.le
  have hle := (g_len D s p' 1 (by omega)).1
  have hKR : (0:ℝ) < (k:ℝ)^s := by positivity
  have herr : |((H (j + t0) - (k:ℤ)^s * H p' - w - (n + H y - H p') * (k:ℤ)^s : ℤ):ℝ)|
      ≤ δ * (k:ℝ)^s := by
    convert hn1 using 3
    ring
  have herr2 : |H (j + t0) - (k:ℤ)^s * H p' - w - (n + H y - H p') * (k:ℤ)^s| ≤ (k:ℤ)^s := by
    have h1 := herr.trans (mul_le_mul_of_nonneg_right hδ hKR.le)
    rw [one_mul] at h1
    exact_mod_cast h1
  rw [abs_le] at herr2
  refine ⟨j+t0, p', n + H y - H p', hp'1, by linarith, ?_, ?_, herr, ?_⟩
  · have : -2 * (k:ℤ)^s ≤ (n + H y - H p') * (k:ℤ)^s := by linarith [herr2.2]
    exact le_of_mul_le_mul_right this hK
  · have : (n + H y - H p') * (k:ℤ)^s ≤ (V+1) * (k:ℤ)^s := by linarith [herr2.1]
    exact le_of_mul_le_mul_right this hK
  · intro τ h0 h1
    have hH := Ag_H D it2 τ h0 h1
    have o1 := ho (t0+τ) t0 (by omega) (by omega) (by omega) (by omega)
    have o2 := ho t0 (t0+τ) (by omega) (by omega) (by omega) (by omega)
    have e1 : i + (t0+τ) = c^[s] y + τ := by omega
    have e2 : j + (t0+τ) = j + t0 + τ := by ring
    rw [e1, e2, hi] at o1 o2
    rw [hH, abs_le]
    push_cast at o1 o2 ⊢
    constructor <;> linarith

lemma g_transfer {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) {s N1 : ℕ}
    {P1 P2 p1 p2 l w1 w2 T : ℤ} {δ : ℝ} (hA : Ag x p1 p2 N1) (hT0 : 0 ≤ T)
    (hT : (k:ℤ)^s * V + T ≤ c^[s] (p1+N1) - c^[s] p1)
    (h21 : c^[s] p2 ≤ P2) (h22 : P2 ≤ c^[s] p2 + V * (k:ℤ)^s)
    (h1 : |((H P1 - (k:ℤ)^s * H p1 - w1 - l * (k:ℤ)^s : ℤ):ℝ)| ≤ δ * (k:ℝ)^s)
    (h2 : |((H P2 - (k:ℤ)^s * H p2 - w2 - l * (k:ℤ)^s : ℤ):ℝ)| ≤ δ * (k:ℝ)^s) :
    ∃ Q : ℤ, |((H Q - H P1 - (w2 - w1) : ℤ):ℝ)| ≤ 2 * δ * (k:ℝ)^s ∧
      ∀ τ, 0 ≤ τ → τ ≤ T → H (Q+τ) - H Q = H (P2+τ) - H P2 := by
  obtain ⟨_, it⟩ := Ag_iter D s N1 hA
  refine ⟨c^[s] p1 + (P2 - c^[s] p2), ?_, ?_⟩
  · have h3 := Ag_H D it (P2 - c^[s] p2) (by omega) (by linarith)
    rw [add_sub_cancel, gH_scale D, gH_scale D] at h3
    have e1 : H (c^[s] p1 + (P2 - c^[s] p2)) - H P1 - (w2 - w1) =
      (H P2 - (k:ℤ)^s * H p2 - w2 - l * (k:ℤ)^s) - (H P1 - (k:ℤ)^s * H p1 - w1 - l * (k:ℤ)^s) := by
      linarith
    rw [e1, Int.cast_sub]
    refine (abs_sub _ _).trans ?_
    linarith
  · intro τ h0 hτ
    have h3 := Ag_H D it (P2 - c^[s] p2) (by omega) (by linarith)
    have h4 := Ag_H D it (P2 - c^[s] p2 + τ) (by omega) (by linarith)
    have e1 : c^[s] p2 + (P2 - c^[s] p2) = P2 := by ring
    have e2 : c^[s] p2 + (P2 - c^[s] p2 + τ) = P2 + τ := by ring
    rw [e1] at h3
    rw [e2, ← add_assoc] at h4
    linarith

lemma g_clash {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V)
    {s g1 g2 N0 N1 : ℕ} {i0 P1 P2 p1 p2 l w1 w2 u Y : ℤ} {δ η B1 B2 : ℝ} (hV : 0 < V) (hk : 0 < k)
    (hu : 0 < u) (hus : (k:ℤ)^s = u * (k:ℤ)^g1) (hδ : 4 * (δ * (k:ℝ)^s) = u)
    (hw1 : u ≤ w2 - w1) (hw2 : w2 - w1 + u ≤ Y) (hY : Y ≤ (k:ℤ)^s) (hg2 : 2 ≤ (k:ℤ)^g2)
    (hN0 : N0 = V * (k^g2 + V)) (hN1 : N1 = V * (V + V * N0))
    (hB1 : 16 * V * B1 ≤ a s * (k:ℝ)^g2) (hB2 : 8 * B2 ≤ a s) (hη0 : 0 < η)
    (hη : 64 * p * V^2 * (k:ℝ)^g1 * η ≤ 1)
    (hl : ∀ i j : ℤ, |j-i| ≤ (k:ℤ)^s * (k:ℤ)^g2 →
      |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ B1)
    (hs : ∀ i j : ℤ, |j-i| ≤ Y → |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ B2)
    (ha : a s = |(((q * c^[s] (i0+1) - p * H (c^[s] (i0+1))) -
      (q * c^[s] i0 - p * H (c^[s] i0)) : ℤ) : ℝ)|)
    (hA : Ag x p1 p2 N1)
    (h21 : c^[s] p2 ≤ P2) (h22 : P2 ≤ c^[s] p2 + V * (k:ℤ)^s)
    (h1 : |((H P1 - (k:ℤ)^s * H p1 - w1 - l * (k:ℤ)^s : ℤ):ℝ)| ≤ δ * (k:ℝ)^s)
    (h2 : |((H P2 - (k:ℤ)^s * H p2 - w2 - l * (k:ℤ)^s : ℤ):ℝ)| ≤ δ * (k:ℝ)^s)
    (k1 : ∀ τ, 0 ≤ τ → τ ≤ c^[s] (i0+N0) - c^[s] i0 →
        |((H (P1+τ) - H P1 - (H (c^[s] i0 + τ) - H (c^[s] i0)) : ℤ) : ℝ)| ≤ η * a s)
    (k2 : ∀ τ, 0 ≤ τ → τ ≤ c^[s] (i0+N0) - c^[s] i0 →
        |((H (P2+τ) - H P2 - (H (c^[s] i0 + τ) - H (c^[s] i0)) : ℤ) : ℝ)| ≤ η * a s) : False := by
  have hK : (0:ℤ) < (k:ℤ)^s := by positivity
  have hVZ : (0:ℤ) < V := by exact_mod_cast hV
  have hA1 := D.one s
  obtain ⟨l1, l2⟩ := g_len D s i0 N0 (by positivity)
  obtain ⟨l3, l4⟩ := g_len D s p1 N1 (by positivity)
  obtain ⟨l5, l6⟩ := g_len D s i0 1 (by omega)
  have hT0 : (k:ℤ)^s * ((k:ℤ)^g2 + V) ≤ c^[s] (i0+N0) - c^[s] i0 := by
    apply le_of_mul_le_mul_left _ hVZ
    refine le_trans (le_of_eq ?_) l2
    rw [hN0]; push_cast; ring
  have hL : (k:ℤ)^s * (V + V * N0) ≤ c^[s] (p1+N1) - c^[s] p1 := by
    apply le_of_mul_le_mul_left _ hVZ
    refine le_trans (le_of_eq ?_) l4
    rw [hN1]; push_cast; ring
  have hX0 : (0:ℤ) < (k:ℤ)^s * (k:ℤ)^g2 := by positivity
  have hKV : (0:ℤ) < (k:ℤ)^s * V := by positivity
  obtain ⟨Q, hQ, hQ2⟩ := g_transfer D (T := c^[s] (i0+N0) - c^[s] i0) hA (by linarith)
    (by linarith) h21 h22 h1 h2
  have hQ3 : 2 * |H Q - H P1 - (w2 - w1)| ≤ u := by
    have : (2:ℝ) * |((H Q - H P1 - (w2 - w1) : ℤ):ℝ)| ≤ u := by linarith
    exact_mod_cast this
  have hQ4 := abs_le.1 (le_refl |H Q - H P1 - (w2 - w1)|)
  have hPQ : P1 < Q := by
    by_contra hc
    have := (gH_incr D Q (P1 - Q) (by omega)).1
    rw [add_sub_cancel] at this
    omega
  have hinc := gH_incr D P1 (Q - P1) (by omega)
  rw [add_sub_cancel] at hinc
  have hQY : Q - P1 ≤ Y := by omega
  have hsp : 0 < c^[s] (i0+1) - c^[s] i0 := by
    have := (D.mono.iterate s) (show i0 < i0 + 1 by omega)
    omega
  have hYX : 2 * (Q - P1) ≤ (k:ℤ)^s * (k:ℤ)^g2 := by
    have := mul_le_mul_of_nonneg_left hg2 hK.le
    linarith
  have main := g_core (H := H) (p := p) (q := q) (P := P1) (Q := Q)
    (T := c^[s] (i0+N0) - c^[s] i0) (X := (k:ℤ)^s * (k:ℤ)^g2) (T2 := c^[s] (i0+1) - c^[s] i0)
    (ε := η * a s) (B1 := B1) (B2 := B2)
    (g := fun τ => H (c^[s] i0 + τ) - H (c^[s] i0)) hPQ hYX (by linarith) hsp.le (by linarith) k1
    (fun τ h0 hτ => by rw [hQ2 τ h0 hτ]; exact k2 τ h0 hτ)
    (fun t h0 ht => hl P1 (P1+t) (by rw [add_sub_cancel_left, abs_of_nonneg h0]; exact ht))
    (fun t h0 ht => hs P1 (P1+t) (by rw [add_sub_cancel_left, abs_of_nonneg h0]; linarith))
  have e1 : ((q*(c^[s] (i0+1) - c^[s] i0) - p * (H (c^[s] i0 + (c^[s] (i0+1) - c^[s] i0))
      - H (c^[s] i0)) : ℤ):ℝ) = (((q * c^[s] (i0+1) - p * H (c^[s] (i0+1))) -
      (q * c^[s] i0 - p * H (c^[s] i0)) : ℤ) : ℝ) := by
    rw [add_sub_cancel]; push_cast; ring
  rw [e1, ← ha] at main
  have hB10 : 0 ≤ B1 := (abs_nonneg _).trans (hl 0 0 (by simp; exact hX0.le))
  have f1 : 2 * ((c^[s] (i0+1) - c^[s] i0 : ℤ):ℝ) * B1 / (((k:ℤ)^s * (k:ℤ)^g2 : ℤ):ℝ) ≤ a s / 8 := by
    rw [div_le_iff₀ (by exact_mod_cast hX0)]
    have t1 : ((c^[s] (i0+1) - c^[s] i0 : ℤ):ℝ) ≤ V * 1 * (k:ℝ)^s := by exact_mod_cast l5
    have t2 := mul_le_mul_of_nonneg_right t1 hB10
    have t3 := mul_le_mul_of_nonneg_right hB1 (show (0:ℝ) ≤ (k:ℝ)^s by positivity)
    push_cast at t2 ⊢
    linarith
  have hQR : (0:ℝ) < ((Q - P1 : ℤ):ℝ) := by exact_mod_cast (by omega : 0 < Q - P1)
  have hAη : 0 < η * a s := by positivity
  have f2 : 2 * (2 * p * (η * a s)) * ((c^[s] (i0+1) - c^[s] i0 : ℤ):ℝ) / ((Q - P1 : ℤ):ℝ)
      ≤ a s / 8 := by
    rw [div_le_iff₀ hQR]
    have t0 : c^[s] (i0+1) - c^[s] i0 ≤ 2 * V^2 * (k:ℤ)^g1 * (Q - P1) := by
      have r1 : u ≤ 2 * (V * (Q - P1)) := by omega
      have r2 := mul_le_mul_of_nonneg_left r1 (show (0:ℤ) ≤ V * (k:ℤ)^g1 by positivity)
      rw [hus] at l5
      linarith
    have t1 : ((c^[s] (i0+1) - c^[s] i0 : ℤ):ℝ) ≤ 2 * V^2 * (k:ℝ)^g1 * ((Q - P1 : ℤ):ℝ) := by
      exact_mod_cast t0
    have t2 := mul_le_mul_of_nonneg_left t1 (show (0:ℝ) ≤ 2 * (2 * p * (η * a s)) by positivity)
    have t3 := mul_le_mul_of_nonneg_right hη
      (show (0:ℝ) ≤ a s * ((Q - P1 : ℤ):ℝ) by positivity)
    linarith
  have f3 : (p:ℝ) * (η * a s) ≤ a s / 8 := by
    have r1 : (1:ℝ) ≤ V^2 * (k:ℝ)^g1 := by
      have : 1 ≤ V^2 * k^g1 := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have r2 := mul_le_mul_of_nonneg_left r1 (show (0:ℝ) ≤ 64 * p * η * a s by positivity)
    have r3 := mul_le_mul_of_nonneg_right hη (show (0:ℝ) ≤ a s by positivity)
    linarith
  linarith

lemma lemmaG {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (hk : 2 ≤ k) (D : Drift k x c H a p q V) :
    ∃ (δ η : ℝ) (C s0 : ℕ) (w : ℕ → ℤ), 0 < δ ∧ 0 < η ∧ ∀ s, s0 ≤ s → ∀ i j : ℤ,
      (∀ t : ℤ, 0 ≤ t → t ≤ C * (k : ℤ)^s → Near k δ s (w s) (E H i j t)) →
      ∃ t1 t2 : ℤ, 0 ≤ t1 ∧ t1 ≤ C * (k : ℤ)^s ∧ 0 ≤ t2 ∧ t2 ≤ C * (k : ℤ)^s ∧
        η * a s ≤ ((E H i j t1 - E H i j t2 : ℤ) : ℝ) := by
  have hk0 : 0 < k := by omega
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  have hkZ : (0:ℤ) < k := by exact_mod_cast hk0
  have hp : (0:ℝ) < p := by exact_mod_cast D.hp
  have hV : 0 < V := by
    obtain ⟨v, hv, _⟩ := D.step
    have := hv (x 0)
    omega
  have hVR : (0:ℝ) < V := by exact_mod_cast hV
  obtain ⟨C1, s1, hC1, hup⟩ := D.upper 1
  obtain ⟨Cu, θ, hCu, hθ1, hθk, hug⟩ := D.ug
  obtain ⟨g2, hg2, hg2'⟩ : ∃ g2 : ℕ, 2 ≤ k^g2 ∧ 16 * V * C1 * Cu * θ^g2 ≤ (k:ℝ)^g2 := by
    have hr : θ/k < 1 := (div_lt_one hkR).2 hθk
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show (0:ℝ) < 1/(16 * V * C1 * Cu) by positivity) hr
    refine ⟨n+1, ?_, ?_⟩
    · calc 2 ≤ k := hk
        _ = k^1 := (pow_one k).symm
        _ ≤ k^(n+1) := Nat.pow_le_pow_right hk0 (by omega)
    · rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hn
      rw [pow_succ, pow_succ]
      have h1 : 16 * V * C1 * Cu * θ^n ≤ (k:ℝ)^n := by linarith
      have h2 := mul_le_mul h1 hθk.le (by linarith) (by positivity)
      linarith
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = V * (k^g2 + V) := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = V * (V + V * N0) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := D.recur N0
  obtain ⟨K, hK⟩ : ∃ K, K = Fintype.card ((Fin N1 → Fin m) × Fin (V+4)) + 1 := ⟨_, rfl⟩
  obtain ⟨g, s2, hlg⟩ := D.lg (8*C1)
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = g + K := ⟨_, rfl⟩
  have key : ∀ s, ∃ w : ℤ, s1 + s2 + g1 ≤ s → ∀ i j : ℤ,
      (∀ t : ℤ, 0 ≤ t → t ≤ (V*(R+1+N0) : ℕ) * (k : ℤ)^s →
        Near k (1/(4*(k:ℝ)^g1)) s w (E H i j t)) →
      ∃ t1 t2 : ℤ, 0 ≤ t1 ∧ t1 ≤ (V*(R+1+N0) : ℕ) * (k : ℤ)^s ∧ 0 ≤ t2 ∧
        t2 ≤ (V*(R+1+N0) : ℕ) * (k : ℤ)^s ∧
        1/(64 * p * V^2 * (k:ℝ)^g1) * a s ≤ ((E H i j t1 - E H i j t2 : ℤ) : ℝ) := by
    intro s
    by_cases hs : s1 + s2 + g1 ≤ s
    swap
    · exact ⟨0, fun h => absurd h hs⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (k:ℤ)^(s-g1) := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; positivity
    have hus : (k:ℤ)^s = u * (k:ℤ)^g1 := by rw [hu, ← pow_add]; congr 1; omega
    have husR : (k:ℝ)^s = u * (k:ℝ)^g1 := by exact_mod_cast hus
    have hKk : (K:ℤ) ≤ (k:ℤ)^K := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < k)).le
    have hY : u * K ≤ (k:ℤ)^(s-g) := by
      have : (k:ℤ)^(s-g) = u * (k:ℤ)^K := by rw [hu, ← pow_add]; congr 1; omega
      rw [this]
      exact mul_le_mul_of_nonneg_left hKk hu0.le
    have hYs : (k:ℤ)^(s-g) ≤ (k:ℤ)^s := pow_le_pow_right₀ (by omega) (by omega)
    obtain ⟨i0, hi0⟩ := D.attain s
    have anc : ∀ z : Fin K, ∃ P p' l : ℤ, c^[s] p' ≤ P ∧ P ≤ c^[s] p' + V * (k:ℤ)^s ∧ -2 ≤ l ∧
        l ≤ V+1 ∧ |((H P - (k:ℤ)^s * H p' - u * (z.val+1) - l * (k:ℤ)^s : ℤ):ℝ)|
          ≤ 1/(4*(k:ℝ)^g1) * (k:ℝ)^s ∧
        ∀ τ, 0 ≤ τ → τ ≤ c^[s] (i0+N0) - c^[s] i0 →
          |((H (P+τ) - H P - (H (c^[s] i0 + τ) - H (c^[s] i0)) : ℤ) : ℝ)|
            ≤ 1/(64 * p * V^2 * (k:ℝ)^g1) * a s := by
      intro z
      obtain ⟨_, i, j, hn, ho⟩ := hcon (u * (z.val+1))
      have hz : ((z.val:ℤ)+1) ≤ K := by exact_mod_cast z.isLt
      refine g_anchor D ?_ (by positivity) ?_ hk0 (fun j => hR i0 j) le_rfl hn
        (fun t1 t2 a1 a2 a3 a4 => ho t1 t2 a1 a2 a3 a4)
      · have : (1:ℝ) ≤ (k:ℝ)^g1 := one_le_pow₀ (by exact_mod_cast hk0)
        rw [div_le_one (by positivity)]
        linarith
      · exact ((mul_le_mul_of_nonneg_left hz hu0.le).trans hY).trans hYs
    choose P p' l b1 b2 b3 b4 b5 b6 using anc
    obtain ⟨z1, z2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun z : Fin K => ((fun n : Fin N1 => x (p' z + (n.val:ℤ))),
        (⟨(l z + 2).toNat, by have := b3 z; have := b4 z; omega⟩ : Fin (V+4))))
      (by rw [Fintype.card_fin, hK]; exact Nat.lt_succ_self _)
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    obtain ⟨hq1, hq2⟩ := heq
    have hl12 : l z1 = l z2 := by
      have := b3 z1; have := b3 z2; omega
    have hAg : Ag x (p' z1) (p' z2) N1 := by
      intro t h0 ht
      lift t to ℕ using h0
      exact congrFun hq1 ⟨t, by exact_mod_cast ht⟩
    have hδ : 4 * (1/(4*(k:ℝ)^g1) * (k:ℝ)^s) = u := by
      rw [husR]; field_simp
    have hB1 : 16 * V * (C1 * a (s+g2)) ≤ a s * (k:ℝ)^g2 := by
      have h1 := mul_le_mul_of_nonneg_left (hug s g2) (show (0:ℝ) ≤ 16 * V * C1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hg2' (show (0:ℝ) ≤ a s by linarith [D.one s])
      linarith
    have hB2 : 8 * (C1 * a (s-g)) ≤ a s := by
      have h1 := hlg (s-g) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h1
      linarith
    have hη : 64 * p * V^2 * (k:ℝ)^g1 * (1/(64 * p * V^2 * (k:ℝ)^g1)) ≤ 1 := by
      rw [mul_one_div_cancel (by positivity)]
    have hl : ∀ i j : ℤ, |j-i| ≤ (k:ℤ)^s * (k:ℤ)^g2 →
        |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ C1 * a (s+g2) := by
      intro i j hij
      exact hup (s+g2) (by omega) i j (by rw [pow_add]; push_cast; linarith)
    have hsh : ∀ i j : ℤ, |j-i| ≤ (k:ℤ)^(s-g) →
        |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ C1 * a (s-g) := by
      intro i j hij
      exact hup (s-g) (by omega) i j (by push_cast; linarith)
    have fin : ∀ z1 z2 : Fin K, z1 < z2 → l z1 = l z2 → Ag x (p' z1) (p' z2) N1 → False := by
      intro z1 z2 hlt hl12 hAg
      have hz1 : ((z1.val:ℤ)+1) ≤ z2.val := by exact_mod_cast hlt
      have hz2 : ((z2.val:ℤ)+1) ≤ K := by exact_mod_cast z2.isLt
      have hz0 : (0:ℤ) ≤ z1.val := by positivity
      have b51 := b5 z1
      rw [hl12] at b51
      refine g_clash D (Y := (k:ℤ)^(s-g)) hV hk0 hu0 hus hδ ?_ ?_ hYs (by exact_mod_cast hg2)
        hN0 hN1 hB1 hB2 (by positivity) hη hl hsh hi0 hAg (b1 z2) (b2 z2) b51 (b5 z2) (b6 z1) (b6 z2)
      · nlinarith
      · nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact fin z1 z2 h hl12 hAg
    · exact fin z2 z1 h hl12.symm (fun t h0 ht => (hAg t h0 ht).symm)
  choose w hw using key
  exact ⟨1/(4*(k:ℝ)^g1), 1/(64 * p * V^2 * (k:ℝ)^g1), V*(R+1+N0), s1+s2+g1, w, by positivity,
    by positivity, hw⟩

lemma chains {σ : ℕ → ℕ} {c r0 : ℕ} (h1 : ∀ r g r', r0 ≤ r → c ≤ g → r + g ≤ r' → σ r + g + 1 ≤ σ r')
    (h2 : ∀ r, r0 ≤ r → r + 2 * c ≤ σ r) (hc : 1 ≤ c) : ∃ S : ℕ → ℕ → ℕ, (∀ q n, r0 ≤ S q n) ∧
      (∀ q n, S q (n+1) = σ (S q n)) ∧
      ∀ q n q' n', (q = q' ∧ n = n') ∨ S q n + c ≤ S q' n' ∨ S q' n' + c ≤ S q n := by
  let A : ℕ → ℕ := fun n => σ^[n] r0
  have hAs : ∀ n, A (n+1) = σ (A n) := fun n => Function.iterate_succ_apply' σ n r0
  have hA0 : ∀ n, r0 ≤ A n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hAs]; have := h2 _ ih; omega
  have hA2 : ∀ n, A n + 2 * c ≤ A (n+1) := fun n => by rw [hAs]; exact h2 _ (hA0 n)
  have hAm : Monotone A := monotone_nat_of_le_succ fun n => by have := hA2 n; omega
  let S : ℕ → ℕ → ℕ := fun q n => σ^[n] (A (c*q) + c)
  have hSs : ∀ q n, S q (n+1) = σ (S q n) := fun q n => Function.iterate_succ_apply' σ n _
  have hS0 : ∀ q, S q 0 = A (c*q) + c := fun q => rfl
  have F1 : ∀ q n, A (c*q+n) + (c + n) ≤ S q n := by
    intro q n
    induction n with
    | zero => rw [hS0]; simp
    | succ n ih =>
      have := h1 _ (c+n) _ (hA0 _) (by omega) ih
      rw [hSs, show c*q+(n+1) = c*q+n+1 from rfl, hAs]; omega
  have F2 : ∀ q n, S q n + c ≤ A (c*q+n+1) := by
    intro q n
    induction n with
    | zero => rw [hS0]; have := hA2 (c*q); simp only [add_zero]; omega
    | succ n ih =>
      have := h1 _ c _ ((hA0 _).trans ((Nat.le_add_right _ _).trans (F1 q n))) le_rfl ih
      rw [hSs, ← add_assoc, hAs]; omega
  have F3 : ∀ q q' d, c * q' = c * q + d → c ≤ d → ∀ n, S q' n + c ≤ S q (d + n) := by
    intro q q' d hd hcd n
    induction n with
    | zero => rw [hS0, hd]; have := F1 q d; simp only [add_zero]; omega
    | succ n ih =>
      have := h1 _ c _ ((hA0 _).trans ((Nat.le_add_right _ _).trans (F1 q' n))) le_rfl ih
      rw [hSs, ← add_assoc, hSs]; omega
  have F4 : ∀ q n q' n', c*q+n < c*q'+n' → S q n + c ≤ S q' n' := by
    intro q n q' n' h
    have e1 := F2 q n
    have e2 := F1 q' n'
    have e3 := hAm (show c*q+n+1 ≤ c*q'+n' by omega)
    omega
  have F5 : ∀ q n q' n', q < q' → c*q+n = c*q'+n' → S q' n' + c ≤ S q n := by
    intro q n q' n' h he
    obtain ⟨d, rfl⟩ : ∃ d, q' = q + 1 + d := ⟨q' - q - 1, by omega⟩
    have e1 := F3 q (q+1+d) (c + c*d) (by ring) (Nat.le_add_right _ _) n'
    have e2 : n = c + c*d + n' := by
      have : c*(q+1+d) = c*q + (c + c*d) := by ring
      omega
    rwa [e2]
  refine ⟨S, fun q n => (hA0 _).trans ((Nat.le_add_right _ _).trans (F1 q n)), hSs, ?_⟩
  intro q n q' n'
  rcases lt_trichotomy (c*q+n) (c*q'+n') with h | h | h
  · exact Or.inr (Or.inl (F4 _ _ _ _ h))
  · rcases lt_trichotomy q q' with h' | h' | h'
    · exact Or.inr (Or.inr (F5 _ _ _ _ h' h))
    · subst h'; exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl (F5 _ _ _ _ h' h.symm))
  · exact Or.inr (Or.inr (F4 _ _ _ _ h))

lemma lg_all {a : ℕ → ℝ} (one : ∀ s, 1 ≤ a s)
    (lg : ∀ A : ℝ, ∃ g s0 : ℕ, ∀ s, s0 ≤ s → A * a s ≤ a (s+g)) {C θ : ℝ} (hC : 0 < C) (hθ : 1 < θ)
    (ug : ∀ s g, a (s+g) ≤ C * θ^g * a s) (A : ℝ) :
    ∃ G s1 : ℕ, ∀ s, s1 ≤ s → ∀ g, G ≤ g → A * a s ≤ a (s+g) := by
  obtain ⟨g0, s1, h⟩ := lg 2
  have hg0 : 0 < g0 := by
    rcases Nat.eq_zero_or_pos g0 with h0 | h0
    · subst h0
      have h3 := h s1 le_rfl
      have := one s1
      simp only [add_zero] at h3
      linarith
    · exact h0
  have hpow : ∀ n s, s1 ≤ s → 2^n * a s ≤ a (s + g0 * n) := by
    intro n s hs
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := h (s + g0*n) (by omega)
      rw [show s + g0 * (n+1) = s + g0*n + g0 by ring, pow_succ]
      linarith
  have hK : 0 < C * θ^g0 := by positivity
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (A * (C * θ^g0)) (one_lt_two : (1:ℝ) < 2)
  refine ⟨g0 * n0, s1, fun s hs g hg => ?_⟩
  have hdm := Nat.div_add_mod g g0
  have hml := Nat.mod_lt g hg0
  have hn : n0 ≤ g / g0 := (Nat.le_div_iff_mul_le hg0).2 (by linarith [mul_comm g0 n0])
  have h3 := hpow (g / g0 + 1) s hs
  have h4 := ug (s+g) (g0 - g % g0)
  rw [show s + g + (g0 - g % g0) = s + g0 * (g/g0+1) by rw [mul_add]; omega] at h4
  have h5 : θ^(g0 - g % g0) ≤ θ^g0 := pow_le_pow_right₀ hθ.le (Nat.sub_le _ _)
  have ha := one s
  have ha' := one (s+g)
  have h6 : C * θ^(g0 - g % g0) * a (s+g) ≤ C * θ^g0 * a (s+g) := by gcongr
  have h7 : (2:ℝ)^n0 ≤ 2^(g/g0+1) := pow_le_pow_right₀ one_le_two (by omega)
  have h8 : A * (C * θ^g0) * a s ≤ 2^(g/g0+1) * a s :=
    mul_le_mul_of_nonneg_right (hn0.le.trans h7) (by linarith)
  have h9 : (C * θ^g0) * (A * a s) ≤ (C * θ^g0) * a (s+g) := by linarith
  exact le_of_mul_le_mul_left h9 hK

lemma beats {θ κ : ℝ} (hθ : 1 < θ) (h : θ < κ) (X : ℝ) : ∃ N : ℕ, ∀ n, N ≤ n → X * θ^n < κ^n := by
  have h0 : (0:ℝ) < θ := by linarith
  have h1 := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div h0).2 h)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually_gt_atTop X)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rwa [div_pow, lt_div_iff₀ (by positivity)] at this

lemma schedule {a : ℕ → ℝ} (hk : 2 ≤ k) (one : ∀ s, 1 ≤ a s)
    (lg : ∀ A : ℝ, ∃ g s0 : ℕ, ∀ s, s0 ≤ s → A * a s ≤ a (s+g))
    (ug : ∃ C θ : ℝ, 0 < C ∧ 1 < θ ∧ θ < k ∧ ∀ s g, a (s+g) ≤ C * θ^g * a s)
    (A B D0 : ℝ) (s0 : ℕ) : ∃ S : ℕ → ℕ → ℕ,
      (∀ q, StrictMono (S q)) ∧ (∀ q n, s0 ≤ S q n) ∧
      (∀ q n, A * (k : ℝ)^(S q n) ≤ a (S q (n+1))) ∧
      (∀ q n q' n', S q' n' < S q (n+1) → B * a (S q' n') ≤ (k : ℝ)^(S q n)) ∧
      (∀ q n q' n', S q' n' < S q n → D0 * (k : ℝ)^(S q' n') ≤ (k : ℝ)^(S q n)) ∧
      (∀ q n q' n', S q n = S q' n' → q = q' ∧ n = n') := by
  classical
  obtain ⟨C, θ, hC, hθ, hθk, hug⟩ := ug
  have hk1 : (1:ℝ) < k := hθ.trans hθk
  have hkp : ∀ n : ℕ, (0:ℝ) < (k:ℝ)^n := fun n => by positivity
  obtain ⟨A', hA', hA1⟩ : ∃ A' : ℝ, A ≤ A' ∧ 0 < A' :=
    ⟨max A 1, le_max_left _ _, lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hex : ∀ r : ℕ, ∃ s, A' * (k:ℝ)^r ≤ a s := by
    intro r
    obtain ⟨g, s1, h⟩ := lg (A' * (k:ℝ)^r)
    exact ⟨s1 + g, (le_mul_of_one_le_right (mul_pos hA1 (hkp r)).le (one s1)).trans (h s1 le_rfl)⟩
  let σ : ℕ → ℕ := fun r => Nat.find (hex r)
  have hσ : ∀ r, A' * (k:ℝ)^r ≤ a (σ r) := fun r => Nat.find_spec (hex r)
  have hσ' : ∀ r s, s < σ r → a s < A' * (k:ℝ)^r := fun r s hs => not_le.1 (Nat.find_min (hex r) hs)
  obtain ⟨G, s1, hG⟩ := lg_all one lg hC hθ hug (B * A')
  obtain ⟨N, hN⟩ := beats hθ hθk (C * θ)
  obtain ⟨N', hN'⟩ := pow_unbounded_of_one_lt D0 hk1
  obtain ⟨c, hcG, hcN, hcN'⟩ : ∃ c, G + 1 ≤ c ∧ N ≤ c ∧ N' ≤ c :=
    ⟨max (G+1) (max N N'), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨N2, hN2⟩ := beats hθ hθk (C * θ^(2*c) * a 0 / A')
  obtain ⟨r0, hr0, hr1, hr2⟩ : ∃ r0, s0 ≤ r0 ∧ s1 ≤ r0 ∧ N2 ≤ r0 :=
    ⟨max s0 (max s1 N2), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h2 : ∀ r, r0 ≤ r → r + 2 * c ≤ σ r := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have e1 := hug 0 (σ r)
    rw [zero_add] at e1
    have e2 : θ^(σ r) ≤ θ^(r + 2*c) := pow_le_pow_right₀ hθ.le hlt.le
    have e3 := hN2 r (hr2.trans hr)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hA1] at e3
    have e4 := one 0
    have e5 : C * θ^(σ r) * a 0 ≤ C * θ^(r + 2*c) * a 0 := by gcongr
    have e6 : C * θ^(r + 2*c) * a 0 = C * θ^(2*c) * a 0 * θ^r := by rw [pow_add]; ring
    have e7 := hσ r
    linarith
  have h1 : ∀ r g r', r0 ≤ r → c ≤ g → r + g ≤ r' → σ r + g + 1 ≤ σ r' := by
    intro r g r' hr hg hr'
    by_contra hlt
    have hpos : 1 ≤ σ r := by have := h2 r hr; omega
    have e1 : (k:ℝ)^(r+g) ≤ (k:ℝ)^r' := pow_le_pow_right₀ hk1.le hr'
    have e2 := mul_le_mul_of_nonneg_left e1 hA1.le
    have e3 := hσ r'
    have e4 := hσ' r (σ r - 1) (by omega)
    by_cases hc : σ r' < σ r
    · have e5 := hσ' r _ hc
      have e6 : (k:ℝ)^r ≤ (k:ℝ)^(r+g) := pow_le_pow_right₀ hk1.le (Nat.le_add_right _ _)
      have e7 := mul_le_mul_of_nonneg_left e6 hA1.le
      linarith
    · have e5 := hug (σ r - 1) (σ r' - (σ r - 1))
      rw [show σ r - 1 + (σ r' - (σ r - 1)) = σ r' by omega] at e5
      have e6 : θ^(σ r' - (σ r - 1)) ≤ θ^(g+1) := pow_le_pow_right₀ hθ.le (by omega)
      have e7 := one (σ r - 1)
      have e8 : C * θ^(σ r' - (σ r - 1)) * a (σ r - 1) ≤ C * θ^(g+1) * a (σ r - 1) := by gcongr
      have e9 := hN g (hcN.trans hg)
      have e10 : C * θ^(g+1) = C * θ * θ^g := by rw [pow_succ]; ring
      rw [e10] at e8
      have e11 : C * θ * θ^g * a (σ r - 1) ≤ (k:ℝ)^g * a (σ r - 1) :=
        mul_le_mul_of_nonneg_right e9.le (by linarith)
      have e12 := mul_lt_mul_of_pos_left e4 (hkp g)
      have e13 : (k:ℝ)^g * (A' * (k:ℝ)^r) = A' * (k:ℝ)^(r+g) := by rw [pow_add]; ring
      linarith
  obtain ⟨S, hS0, hSs, hsep⟩ := chains h1 h2 (by omega)
  have hsep' : ∀ q n q' n', S q' n' < S q n → S q' n' + c ≤ S q n := by
    intro q n q' n' h
    rcases hsep q n q' n' with ⟨rfl, rfl⟩ | h' | h' <;> omega
  refine ⟨S, fun q => strictMono_nat_of_lt_succ fun n => ?_, fun q n => hr0.trans (hS0 q n),
    fun q n => ?_, fun q n q' n' h => ?_, fun q n q' n' h => ?_, fun q n q' n' h => ?_⟩
  · rw [hSs]; have := h2 _ (hS0 q n); omega
  · rw [hSs]
    exact (mul_le_mul_of_nonneg_right hA' (hkp _).le).trans (hσ _)
  · have e1 := hsep' _ _ _ _ h
    rw [hSs] at e1
    have e2 := hG (S q' n') (hr1.trans (hS0 q' n')) (σ (S q n) - 1 - S q' n') (by omega)
    rw [show S q' n' + (σ (S q n) - 1 - S q' n') = σ (S q n) - 1 by omega] at e2
    have e3 := hσ' (S q n) (σ (S q n) - 1) (by omega)
    have e4 : A' * (B * a (S q' n')) ≤ A' * (k:ℝ)^(S q n) := by linarith
    exact le_of_mul_le_mul_left e4 hA1
  · have e1 := hsep' _ _ _ _ h
    have e2 : (k:ℝ)^(N' + S q' n') ≤ (k:ℝ)^(S q n) := pow_le_pow_right₀ hk1.le (by omega)
    rw [pow_add] at e2
    exact (mul_le_mul_of_nonneg_right hN'.le (hkp _).le).trans e2
  · rcases hsep q n q' n' with h' | h' | h'
    · exact h'
    · omega
    · omega

lemma ivt_aux {e : ℤ → ℤ} {V : ℤ} (hs : ∀ t, |e (t+1) - e t| ≤ V) (y : ℤ) :
    ∀ (n : ℕ) (u : ℤ), (e u ≤ y ∧ y ≤ e (u+n)) ∨ (y ≤ e u ∧ e (u+n) ≤ y) →
      ∃ t, u ≤ t ∧ t ≤ u + n ∧ |e t - y| ≤ V := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hs 0)
  intro n
  induction n with
  | zero =>
    intro u h
    refine ⟨u, le_refl _, by simp, ?_⟩
    simp only [Nat.cast_zero, add_zero] at h
    have : e u - y = 0 := by omega
    rw [this]; simpa using hV
  | succ n ih =>
    intro u h
    by_cases hu : |e u - y| ≤ V
    · exact ⟨u, le_refl _, by push_cast; omega, hu⟩
    have h1 := abs_le.1 (hs u)
    have hc : u + ((n+1 : ℕ) : ℤ) = u + 1 + n := by push_cast; ring
    rw [hc] at h
    rw [abs_le] at hu
    obtain ⟨t, h2, h3, h4⟩ := ih (u+1) (by omega)
    exact ⟨t, by omega, by push_cast; omega, h4⟩

lemma ivt {e : ℤ → ℤ} {V N : ℤ} (hN : 0 < N) (hs : ∀ t, |e (t+1) - e t| ≤ V) {t1 t2 lo hi : ℤ}
    (h1 : lo ≤ t1) (h1' : t1 ≤ hi) (h2 : lo ≤ t2) (h2' : t2 ≤ hi) (hd : N ≤ e t1 - e t2) (w : ℤ) :
    ∃ t n : ℤ, lo ≤ t ∧ t ≤ hi ∧ |e t - w - n * N| ≤ V := by
  -- target value between e t2 and e t1
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, e t2 ≤ w + n * N ∧ w + n * N < e t2 + N := by
    refine ⟨-((w - e t2) / N), ?_, ?_⟩
    · have := Int.emod_nonneg (w - e t2) hN.ne'
      have h := Int.emod_add_mul_ediv (w - e t2) N
      nlinarith
    · have := Int.emod_lt_of_pos (w - e t2) hN
      have h := Int.emod_add_mul_ediv (w - e t2) N
      nlinarith
  rcases le_total t1 t2 with h | h
  · obtain ⟨t, a, b, c⟩ := ivt_aux hs (w + n * N) (t2 - t1).toNat t1 (by
      rw [Int.toNat_of_nonneg (by omega)]
      right
      rw [show t1 + (t2 - t1) = t2 by ring]
      omega)
    rw [Int.toNat_of_nonneg (by omega)] at b
    exact ⟨t, n, by omega, by omega, by rwa [sub_sub]⟩
  · obtain ⟨t, a, b, c⟩ := ivt_aux hs (w + n * N) (t1 - t2).toNat t2 (by
      rw [Int.toNat_of_nonneg (by omega)]
      left
      rw [show t2 + (t1 - t2) = t1 by ring]
      omega)
    rw [Int.toNat_of_nonneg (by omega)] at b
    exact ⟨t, n, by omega, by omega, by rwa [sub_sub]⟩

lemma near_shift {δ1 δ : ℝ} {s : ℕ} {w e e' : ℤ} {X : ℝ} (h : Near k δ1 s w e)
    (hd : |((e' - e : ℤ) : ℝ)| ≤ X) (hX : δ1 * (k:ℝ)^s + X ≤ δ * (k:ℝ)^s) : Near k δ s w e' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have : ((e' - w - n * (k:ℤ)^s : ℤ) : ℝ) = ((e - w - n * (k:ℤ)^s : ℤ) : ℝ) + ((e' - e : ℤ) : ℝ) := by
    push_cast; ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

def Good (k : ℕ) (δ : ℝ) (C : ℤ) (w : ℕ → ℤ) (S : ℕ → ℕ → ℕ) (Q : ℕ → Prop) (e : ℕ → ℤ → ℤ)
    (l : ℕ) (t0 : ℤ) : Prop :=
  ∀ q, Q q → ∀ n, S q n < l → l ≤ S q (n+1) → ∀ τ : ℤ,
    (∃ q' n', S q' n' < l ∧ |τ| ≤ 2 * C * (k:ℤ)^(S q' n')) →
      Near k δ (S q n) (w (S q n)) (e q (t0+τ))

lemma descend (hk : 2 ≤ k) {δ η D1 : ℝ} {C V : ℤ} (hC : 0 ≤ C) {a : ℕ → ℝ} {w : ℕ → ℤ}
    {S : ℕ → ℕ → ℕ} {Q : ℕ → Prop} {e : ℕ → ℤ → ℤ}
    (hS : ∀ q, StrictMono (S q)) (hinj : ∀ q n q' n', S q n = S q' n' → q = q' ∧ n = n')
    (hpos : ∀ s, 0 < η * a s)
    (hstep : ∀ q t, |e q (t+1) - e q t| ≤ V)
    (hosc : ∀ q q' n' t τ, |τ| ≤ 2 * C * (k:ℤ)^(S q' n') →
      |((e q (t+τ) - e q t : ℤ) : ℝ)| ≤ D1 * a (S q' n'))
    (hG : ∀ q n t0, (∀ t, 0 ≤ t → t ≤ C * (k:ℤ)^(S q n) →
        Near k δ (S q n) (w (S q n)) (e q (t0+t))) →
      ∃ t1 t2 : ℤ, 0 ≤ t1 ∧ t1 ≤ C * (k : ℤ)^(S q n) ∧ 0 ≤ t2 ∧ t2 ≤ C * (k : ℤ)^(S q n) ∧
        η * a (S q n) ≤ ((e q (t0+t1) - e q (t0+t2) : ℤ) : ℝ))
    (hA : ∀ q n, (k:ℝ)^(S q n) ≤ η * a (S q (n+1)))
    (hB : ∀ q n q' n', S q' n' < S q (n+1) → V + D1 * a (S q' n') ≤ δ * (k:ℝ)^(S q n)) :
    ∀ l t0, Good k δ C w S Q e l t0 → ∃ tf, |tf - t0| ≤ C * (k:ℤ)^l ∧
      ∀ q, Q q → S q 0 < l → ∃ τ, |τ| ≤ 2 * C * (k:ℤ)^(S q 0) ∧ e q (tf+τ) ≠ e q tf := by
  have hk' : (2:ℤ) ≤ k := by exact_mod_cast hk
  have hpk : ∀ n : ℕ, (0:ℤ) < (k:ℤ)^n := fun n => by positivity
  intro l
  induction l with
  | zero =>
    intro t0 _
    exact ⟨t0, by simpa using hC, fun q _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ l ih =>
    intro t0 hg
    have hgrow : 2 * (C * (k:ℤ)^l) ≤ C * (k:ℤ)^(l+1) := by
      have := mul_nonneg hC (hpk l).le
      rw [pow_succ]; nlinarith
    have hnn : 0 ≤ C * (k:ℤ)^l := mul_nonneg hC (hpk l).le
    by_cases hel : ∃ q0, Q q0 ∧ ∃ n0, S q0 n0 = l
    · obtain ⟨q0, hq0, n0, h0⟩ := hel
      have hnear : ∀ t, 0 ≤ t → t ≤ C * (k:ℤ)^(S q0 n0) →
          Near k δ (S q0 n0) (w (S q0 n0)) (e q0 (t0+t)) := by
        intro t h1 h2
        refine hg q0 hq0 n0 (by omega) ?_ t ⟨q0, n0, by omega, ?_⟩
        · have := hS q0 (Nat.lt_succ_self n0); rw [Nat.succ_eq_add_one] at this; omega
        · rw [abs_of_nonneg h1]; rw [h0] at h2 ⊢; linarith
      obtain ⟨t1, t2, h1, h1', h2, h2', hd⟩ := hG q0 n0 t0 hnear
      rcases n0 with _ | n1
      · -- the chain of q0 ends here
        obtain ⟨tf, hf, hq⟩ := ih t0 (by
          intro q hq n h3 h4 τ hτ
          obtain ⟨q', n', h5, h6⟩ := hτ
          have hne : S q (n+1) ≠ l := fun h => by
            have := (hinj q (n+1) q0 0 (h.trans h0.symm)).2; omega
          exact hg q hq n (by omega) (by omega) τ ⟨q', n', by omega, h6⟩)
        refine ⟨tf, by linarith, fun q hQ h3 => ?_⟩
        by_cases hql : S q 0 = l
        · have hqq : q = q0 := (hinj q 0 q0 0 (hql.trans h0.symm)).1
          subst hqq
          have hne : e q (t0+t1) ≠ e q (t0+t2) := by
            intro h
            have := hpos (S q 0)
            rw [h] at hd
            simp only [sub_self, Int.cast_zero] at hd
            linarith
          rw [hql] at h1' h2' ⊢
          have hf' := abs_le.1 hf
          by_cases h4 : e q (t0+t1) = e q tf
          · refine ⟨t0 + t2 - tf, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
            rw [show tf + (t0 + t2 - tf) = t0 + t2 by ring, ← h4]
            exact hne.symm
          · refine ⟨t0 + t1 - tf, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
            rw [show tf + (t0 + t1 - tf) = t0 + t1 by ring]
            exact h4
        · exact hq q hQ (by omega)
      · -- steer to the target of the next level
        have hsm : S q0 n1 < S q0 (n1+1) := hS q0 (Nat.lt_succ_self n1)
        have hd' : (k:ℤ)^(S q0 n1) ≤ e q0 (t0+t1) - e q0 (t0+t2) := by
          have := (hA q0 n1).trans hd
          exact_mod_cast this
        rw [h0] at h1' h2'
        obtain ⟨t', n, h3, h4, h5⟩ := ivt (hpk (S q0 n1)) (hstep q0) (lo := t0) (hi := t0 + C * (k:ℤ)^l)
          (by linarith) (by linarith) (by linarith) (by linarith) hd' (w (S q0 n1))
        obtain ⟨tf, hf, hq⟩ := ih t' (by
          intro q hQ n2 h6 h7 τ hτ
          obtain ⟨q', n', h8, h9⟩ := hτ
          by_cases hqq : q = q0
          · subst hqq
            have hn : n2 = n1 := by
              have e1 : n2 < n1 + 1 := (hS q).lt_iff_lt.1 (by omega)
              have e2 : n1 + 1 ≤ n2 + 1 := (hS q).le_iff_le.1 (by omega)
              omega
            subst hn
            have ho := hosc q q' n' t' τ h9
            have hb := hB q n2 q' n' (by omega)
            refine ⟨n, ?_⟩
            have h5' : |((e q t' - w (S q n2) - n * (k:ℤ)^(S q n2) : ℤ) : ℝ)| ≤ (V:ℝ) := by
              exact_mod_cast h5
            have : ((e q (t'+τ) - w (S q n2) - n * (k:ℤ)^(S q n2) : ℤ) : ℝ) =
                ((e q t' - w (S q n2) - n * (k:ℤ)^(S q n2) : ℤ) : ℝ) +
                ((e q (t'+τ) - e q t' : ℤ) : ℝ) := by push_cast; ring
            rw [this]
            exact (abs_add_le _ _).trans (by linarith)
          · have hne : S q (n2+1) ≠ l := fun h => hqq (hinj q (n2+1) q0 (n1+1) (h.trans h0.symm)).1
            have := hg q hQ n2 (by omega) (by omega) (t' - t0 + τ) ⟨q0, n1+1, by omega, ?_⟩
            · rwa [show t0 + (t' - t0 + τ) = t' + τ by ring] at this
            · rw [h0]
              have hle : (k:ℤ)^(S q' n' + 1) ≤ (k:ℤ)^l := pow_le_pow_right₀ (by linarith) (by omega)
              have h10 : 2 * (C * (k:ℤ)^(S q' n')) ≤ C * (k:ℤ)^l := by
                have e1 := mul_le_mul_of_nonneg_left hle hC
                have e2 := mul_nonneg hC (hpk (S q' n')).le
                rw [pow_succ] at e1
                nlinarith
              have h11 := abs_le.1 h9
              exact abs_le.2 ⟨by linarith, by linarith⟩)
        refine ⟨tf, ?_, fun q hQ h6 => hq q hQ ?_⟩
        · have := abs_le.1 hf
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hne : S q 0 ≠ l := fun h => by
            have := (hinj q 0 q0 (n1+1) (h.trans h0.symm)).2; omega
          omega
    · obtain ⟨tf, hf, hq⟩ := ih t0 (by
        intro q hq n h3 h4 τ hτ
        obtain ⟨q', n', h5, h6⟩ := hτ
        have hne : S q (n+1) ≠ l := fun h => hel ⟨q, hq, n+1, h⟩
        exact hg q hq n (by omega) (by omega) τ ⟨q', n', by omega, h6⟩)
      refine ⟨tf, by linarith, fun q hQ h3 => hq q hQ ?_⟩
      have hne : S q 0 ≠ l := fun h => hel ⟨q, hQ, 0, h⟩
      omega

lemma cluster (hk : 2 ≤ k) (r : ℕ → ℤ) : ∃ z : Odometer k, ∀ l N : ℕ, ∃ L, N ≤ L ∧
    r L ≡ (z.val l).val [ZMOD (k : ℤ)^l] := by
  have hp : ∀ n : ℕ, (0:ℤ) < (k:ℤ)^n := fun n => by positivity
  let u : ℕ → Odometer k := fun L => ⟨fun n => ⟨(r L % (k:ℤ)^n).toNat, by
      have := Int.emod_lt_of_pos (r L) (hp n)
      have h0 := Int.emod_nonneg (r L) (hp n).ne'
      zify
      rw [Int.toNat_of_nonneg h0]
      exact this⟩, fun n => by
      have h0 := Int.emod_nonneg (r L) (hp n).ne'
      have h1 := Int.emod_nonneg (r L) (hp (n+1)).ne'
      zify
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
      exact Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ n))⟩
  have hcl : IsClosed {z : (n : ℕ) → Fin (k ^ n) | ∀ n, (z (n + 1)).val % (k ^ n) = (z n).val} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun n => ?_
    exact isClosed_eq ((continuous_of_discreteTopology (f := fun y : Fin (k^(n+1)) => y.val % k^n)).comp
      (continuous_apply (n+1))) ((continuous_of_discreteTopology (f := fun y : Fin (k^n) => y.val)).comp
      (continuous_apply n))
  have : CompactSpace (Odometer k) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (Filter.map u Filter.atTop)
  refine ⟨z, fun l N => ?_⟩
  have hopen : IsOpen {y : Odometer k | y.val l = z.val l} :=
    IsOpen.preimage (f := fun y : Odometer k => y.val l)
      ((continuous_apply l).comp continuous_subtype_val) (isOpen_discrete ({z.val l} : Set (Fin (k^l))))
  have hf : ∃ᶠ L in Filter.atTop, u L ∈ {y : Odometer k | y.val l = z.val l} :=
    (show MapClusterPt z Filter.atTop u from hz).frequently (hopen.mem_nhds rfl)
  obtain ⟨L, hL, h⟩ := Filter.frequently_atTop.1 hf N
  refine ⟨L, hL, ?_⟩
  have h2 : ((u L).val l).val = (z.val l).val := congrArg Fin.val h
  rw [← h2]
  have h0 := Int.emod_nonneg (r L) (hp l).ne'
  show r L ≡ ((r L % (k:ℤ)^l).toNat : ℤ) [ZMOD _]
  rw [Int.toNat_of_nonneg h0]
  exact (Int.mod_modEq _ _).symm

lemma lin_steps {H : ℤ → ℤ} {V : ℤ} (h1 : ∀ i, 1 ≤ H (i+1) - H i) (h2 : ∀ i, H (i+1) - H i ≤ V)
    (i : ℤ) (n : ℕ) : n ≤ H (i+n) - H i ∧ H (i+n) - H i ≤ V * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h1 (i+n)
    have b := h2 (i+n)
    push_cast
    rw [← add_assoc]
    constructor <;> linarith [ih.1, ih.2]

lemma lin_steps' {H : ℤ → ℤ} {V : ℤ} (h1 : ∀ i, 1 ≤ H (i+1) - H i) (h2 : ∀ i, H (i+1) - H i ≤ V)
    {i j : ℤ} (h : i ≤ j) : j - i ≤ H j - H i ∧ H j - H i ≤ V * (j - i) := by
  have := lin_steps h1 h2 i (j-i).toNat
  rw [Int.toNat_of_nonneg (by omega)] at this
  rwa [show i + (j - i) = j by ring] at this

lemma multiples {H : ℤ → ℤ} {V K : ℤ} (hK : 0 < K) (h1 : ∀ i, 1 ≤ H (i+1) - H i)
    (h2 : ∀ i, H (i+1) - H i ≤ V) (h0 : ℤ) : ∃ i, K ∣ i ∧ h0 ≤ H i ∧ H i - h0 ≤ V * K := by
  obtain ⟨z, hz, hmin⟩ := Int.exists_least_of_bdd (P := fun z => h0 ≤ H (z*K))
    ⟨-(|h0| + |H 0|), fun z hz => by
      by_contra hlt
      push Not at hlt
      have a0 := abs_nonneg h0
      have a1 := abs_nonneg (H 0)
      have a2 := le_abs_self (H 0)
      have a3 := neg_abs_le h0
      have hz0 : z * K ≤ z := by nlinarith
      have := (lin_steps' h1 h2 (show z * K ≤ 0 by nlinarith)).1
      linarith⟩
    ⟨|h0| + |H 0|, by
      have a0 := abs_nonneg h0
      have a1 := abs_nonneg (H 0)
      have a2 := le_abs_self h0
      have a3 := neg_abs_le (H 0)
      have hz0 : |h0| + |H 0| ≤ (|h0| + |H 0|) * K := by nlinarith
      have := (lin_steps' h1 h2 (show 0 ≤ (|h0| + |H 0|) * K by nlinarith)).1
      linarith⟩
  refine ⟨z*K, dvd_mul_left _ _, hz, ?_⟩
  have h3 : H ((z-1)*K) < h0 := by
    by_contra h
    push Not at h
    have := hmin _ h
    linarith
  have h4 := (lin_steps' h1 h2 (show (z-1)*K ≤ z*K by nlinarith)).2
  have h5 : z*K - (z-1)*K = K := by ring
  rw [h5] at h4
  linarith

lemma nested (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) {H : ℤ → ℤ} {V : ℤ} (h1 : ∀ i, 1 ≤ H (i+1) - H i)
    (h2 : ∀ i, H (i+1) - H i ≤ V) (L : ℕ) (lev : ℕ → ℕ) (G : ℕ → ℤ) (A : Finset ℕ) :
    (∀ a ∈ A, (V:ℝ) * (k:ℝ)^L ≤ δ * (k:ℝ)^(lev a)) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → lev a ≤ lev b → (1+δ)/δ * (k:ℝ)^(lev a) ≤ (k:ℝ)^(lev b)) →
    ∀ h0 : ℤ, ∃ i, (k:ℤ)^L ∣ i ∧ h0 ≤ H i ∧ (∀ X : ℝ, (V:ℝ) * (k:ℝ)^L ≤ δ * X →
      (∀ a ∈ A, (1+δ)/δ * (k:ℝ)^(lev a) ≤ X) → ((H i - h0 : ℤ) : ℝ) ≤ δ * X) ∧
      ∀ a ∈ A, Near k δ (lev a) (G a) (H i) := by
  have hpk : ∀ n : ℕ, (0:ℤ) < (k:ℤ)^n := fun n => by positivity
  induction A using Finset.induction_on_max_value lev with
  | empty =>
    intro _ _ h0
    obtain ⟨i, a, b, c⟩ := multiples (hpk L) h1 h2 h0
    refine ⟨i, a, b, fun X hX _ => le_trans ?_ hX, by simp⟩
    exact_mod_cast c
  | insert a A ha hmax ih =>
    intro hL hsp h0
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, h0 ≤ G a + n * (k:ℤ)^(lev a) ∧
        G a + n * (k:ℤ)^(lev a) < h0 + (k:ℤ)^(lev a) := by
      have hN := hpk (lev a)
      have h := Int.emod_add_mul_ediv (G a - h0) ((k:ℤ)^(lev a))
      refine ⟨-((G a - h0) / (k:ℤ)^(lev a)), ?_, ?_⟩
      · have := Int.emod_nonneg (G a - h0) hN.ne'
        nlinarith
      · have := Int.emod_lt_of_pos (G a - h0) hN
        nlinarith
    obtain ⟨i, hi, hi0, hX, hnear⟩ := ih (fun b hb => hL b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc => hsp b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
      (G a + n * (k:ℤ)^(lev a))
    have h3 := hX ((k:ℝ)^(lev a)) (hL a (Finset.mem_insert_self _ _)) (fun b hb =>
      hsp b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)
        (fun h => ha (h ▸ hb)) (hmax b hb))
    refine ⟨i, hi, hn1.trans hi0, fun X _ hX2 => ?_, fun b hb => ?_⟩
    · have h4 := hX2 a (Finset.mem_insert_self _ _)
      have h5 : δ * ((1+δ)/δ * (k:ℝ)^(lev a)) = (1+δ) * (k:ℝ)^(lev a) := by
        field_simp
      have h6 := mul_le_mul_of_nonneg_left h4 hδ.le
      rw [h5] at h6
      have h7 : ((G a + n * (k:ℤ)^(lev a) : ℤ) : ℝ) ≤ ((h0 + (k:ℤ)^(lev a) : ℤ) : ℝ) := by
        exact_mod_cast hn2.le
      push_cast at h3 h7 ⊢
      linarith
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · refine ⟨n, ?_⟩
        rw [sub_sub, abs_of_nonneg]
        · exact h3
        · exact_mod_cast sub_nonneg.2 hi0
      · exact hnear b hb

lemma positions (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) {H : ℤ → ℤ} {V : ℤ} (h1 : ∀ i, 1 ≤ H (i+1) - H i)
    (h2 : ∀ i, H (i+1) - H i ≤ V) (L : ℕ) (lev : ℕ → ℕ → ℕ) (W : ℕ → ℕ → ℤ) (M : ℕ)
    (hL : ∀ a b, a < b → b ≤ M → (V:ℝ) * (k:ℝ)^L ≤ δ * (k:ℝ)^(lev a b))
    (hsp : ∀ a a' b, a < b → a' < b → b ≤ M → a ≠ a' → lev a b ≤ lev a' b →
      (1+δ)/δ * (k:ℝ)^(lev a b) ≤ (k:ℝ)^(lev a' b)) :
    ∃ i : ℕ → ℤ, (∀ a, (k:ℤ)^L ∣ i a) ∧ ∀ a b, a < b → b ≤ M →
      Near k δ (lev a b) (W a b) (H (i b) - H (i a)) := by
  induction M with
  | zero => exact ⟨fun _ => 0, fun _ => dvd_zero _, fun a b h h' => by omega⟩
  | succ M ih =>
    obtain ⟨i, hi, hn⟩ := ih (fun a b h h' => hL a b h (by omega))
      (fun a a' b h h' h3 => hsp a a' b h h' (by omega))
    obtain ⟨j, hj, -, -, hnear⟩ := nested hk hδ h1 h2 L (fun a => lev a (M+1))
      (fun a => W a (M+1) + H (i a)) (Finset.range (M+1))
      (fun a ha => hL a (M+1) (Finset.mem_range.1 ha) le_rfl)
      (fun a ha b hb => hsp a b (M+1) (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) le_rfl) 0
    refine ⟨Function.update i (M+1) j, fun a => ?_, fun a b hab hb => ?_⟩
    · by_cases h : a = M+1
      · subst h; simpa using hj
      · simpa [h] using hi a
    · rw [Function.update_of_ne (show a ≠ M+1 by omega)]
      by_cases h : b = M+1
      · subst h
        rw [Function.update_self]
        obtain ⟨n, h3⟩ := hnear a (Finset.mem_range.2 hab)
        refine ⟨n, ?_⟩
        rwa [show H j - H (i a) - W a (M+1) - n * (k:ℤ)^(lev a (M+1)) =
          H j - (W a (M+1) + H (i a)) - n * (k:ℤ)^(lev a (M+1)) by ring]
      · rw [Function.update_of_ne h]
        exact hn a b hab (by omega)

lemma last_level {S : ℕ → ℕ} (hS : StrictMono S) {l L : ℕ} (h : S L < l) :
    ∃ n, L ≤ n ∧ S n < l ∧ l ≤ S (n+1) := by
  classical
  have hex : ∃ n, l ≤ S n := ⟨l, hS.id_le l⟩
  have h1 := Nat.find_spec hex
  have h2 : L < Nat.find hex := by
    by_contra hc
    have := hS.monotone (not_lt.1 hc)
    omega
  refine ⟨Nat.find hex - 1, by omega, not_le.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

lemma E_step {H : ℤ → ℤ} {V : ℤ} (h1 : ∀ i, 1 ≤ H (i+1) - H i)
    (h2 : ∀ i, H (i+1) - H i ≤ V) (i j t : ℤ) : |E H i j (t+1) - E H i j t| ≤ V := by
  have a1 := h1 (i+t)
  have a2 := h2 (i+t)
  have b1 := h1 (j+t)
  have b2 := h2 (j+t)
  unfold E
  rw [← add_assoc, ← add_assoc]
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma E_osc {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (D : Drift k x c H a p q V) {R s : ℕ} {C1 : ℝ}
    (hU : ∀ i j : ℤ, |j-i| ≤ R * (k : ℤ)^s →
    |(((q * j - p * H j) - (q * i - p * H i) : ℤ) : ℝ)| ≤ C1 * a s) (i j t τ : ℤ)
    (hτ : |τ| ≤ R * (k:ℤ)^s) : |((E H i j (t+τ) - E H i j t : ℤ) : ℝ)| ≤ 2 * C1 * a s := by
  have h1 := hU (i+t) (i+(t+τ)) (by rwa [show i+(t+τ)-(i+t) = τ by ring])
  have h2 := hU (j+t) (j+(t+τ)) (by rwa [show j+(t+τ)-(j+t) = τ by ring])
  have hp : (1:ℝ) ≤ p := by exact_mod_cast D.hp
  have h3 : (p:ℝ) * ((E H i j (t+τ) - E H i j t : ℤ) : ℝ) =
      (((q * (i+(t+τ)) - p * H (i+(t+τ))) - (q * (i+t) - p * H (i+t)) : ℤ) : ℝ) -
      (((q * (j+(t+τ)) - p * H (j+(t+τ))) - (q * (j+t) - p * H (j+t)) : ℤ) : ℝ) := by
    unfold E; push_cast; ring
  have h4 : |(p:ℝ) * ((E H i j (t+τ) - E H i j t : ℤ) : ℝ)| ≤ 2 * C1 * a s := by
    rw [h3]
    refine (abs_sub _ _).trans ?_
    linarith
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ p)] at h4
  exact (le_mul_of_one_le_left (abs_nonneg _) hp).trans h4

lemma key {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (hk : 2 ≤ k) (D : Drift k x c H a p q V) :
    ∃ Rad : ℕ → ℕ → ℕ, ∀ M L : ℕ, ∃ (i : ℕ → ℤ) (tf : ℤ), (∀ b, (k:ℤ)^L ∣ i b) ∧
      ∀ b b', b < b' → b' ≤ M → ∃ τ : ℤ, |τ| ≤ Rad b b' ∧
        E H (i b) (i b') (tf+τ) ≠ E H (i b) (i b') tf := by
  obtain ⟨δ, η, C, sG, w, hδ, hη, hG⟩ := lemmaG hk D
  obtain ⟨C1, sU, hC1, hU⟩ := D.upper (2*C)
  obtain ⟨v, hv, hstep⟩ := D.step
  have h1 : ∀ i, 1 ≤ H (i+1) - H i := fun i => by rw [hstep]; linarith [(hv (x i)).1]
  have h2 : ∀ i, H (i+1) - H i ≤ V := fun i => by rw [hstep]; linarith [(hv (x i)).2]
  have hk1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hδ2 : 0 < δ/2 := by linarith
  obtain ⟨S, hS, hs0, hA, hB, hsp, hinj⟩ := schedule hk D.one D.lg D.ug (1/η)
    ((V + 2*C1)/(δ/2)) ((1+δ/2)/(δ/2)) (max sG sU)
  have hB' : ∀ q n q' n', S q' n' < S q (n+1) →
      (V:ℝ) + 2*C1 * a (S q' n') ≤ δ/2 * (k:ℝ)^(S q n) := by
    intro q n q' n' h
    have h3 := hB q n q' n' h
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ2] at h3
    have h4 := D.one (S q' n')
    have h5 : (V:ℝ) ≤ V * a (S q' n') := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
    linarith
  have hosc : ∀ (i j : ℤ) (q' n' : ℕ) (t τ : ℤ), |τ| ≤ 2 * (C:ℤ) * (k:ℤ)^(S q' n') →
      |((E H i j (t+τ) - E H i j t : ℤ) : ℝ)| ≤ 2 * C1 * a (S q' n') := by
    intro i j q' n' t τ hτ
    refine E_osc D (hU _ ((le_max_right _ _).trans (hs0 q' n'))) i j t τ ?_
    push_cast
    exact hτ
  refine ⟨fun b b' => 2 * C * k^(S (Nat.pair b b') 0), fun M L => ?_⟩
  obtain ⟨L', hL'⟩ := pow_unbounded_of_one_lt ((V:ℝ) * (k:ℝ)^L / (δ/2)) hk1
  rw [div_lt_iff₀ hδ2] at hL'
  obtain ⟨l, hl⟩ : ∃ l, ∀ b b', b < b' → b' ≤ M → S (Nat.pair b b') L' < l := by
    refine ⟨(Finset.range (M+1) ×ˢ Finset.range (M+1)).sup (fun r => S (Nat.pair r.1 r.2) L') + 1,
      fun b b' h h' => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := fun r : ℕ × ℕ => S (Nat.pair r.1 r.2) L') (b := (b, b'))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by simp; omega), Finset.mem_range.2 (by simp; omega)⟩)
  have hn : ∀ b b', ∃ n, b < b' → b' ≤ M → L' ≤ n ∧ S (Nat.pair b b') n < l ∧
      l ≤ S (Nat.pair b b') (n+1) := by
    intro b b'
    by_cases h : b < b' ∧ b' ≤ M
    · obtain ⟨n, h3⟩ := last_level (hS (Nat.pair b b')) (hl b b' h.1 h.2)
      exact ⟨n, fun _ _ => h3⟩
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ h⟩
  choose n hn using hn
  obtain ⟨i, hi, hnear⟩ := positions hk hδ2 h1 h2 L (fun b b' => S (Nat.pair b b') (n b b'))
    (fun b b' => w (S (Nat.pair b b') (n b b'))) M
    (fun b b' h h' => by
      have h3 : L' ≤ S (Nat.pair b b') (n b b') := (hn b b' h h').1.trans ((hS _).id_le _)
      have h4 : (k:ℝ)^L' ≤ (k:ℝ)^(S (Nat.pair b b') (n b b')) := pow_le_pow_right₀ hk1.le h3
      have h5 := mul_le_mul_of_nonneg_left h4 hδ2.le
      push_cast
      linarith)
    (fun b b1 b' h h' h3 hne hle => by
      refine hsp _ _ _ _ (lt_of_le_of_ne hle fun h4 => hne ?_)
      have h5 := (hinj _ _ _ _ h4).1
      exact (Nat.pair_eq_pair.1 h5).1)
  set e : ℕ → ℤ → ℤ := fun r t => E H (i (Nat.unpair r).1) (i (Nat.unpair r).2) t with he
  obtain ⟨tf, -, hf⟩ := descend hk (δ := δ) (η := η) (D1 := 2*C1) (C := C) (V := V) (a := a) (w := w)
    (S := S) (Q := fun r => ∃ b b', b < b' ∧ b' ≤ M ∧ r = Nat.pair b b') (e := e)
    (Int.natCast_nonneg _) hS hinj
    (fun s => mul_pos hη (lt_of_lt_of_le one_pos (D.one s)))
    (fun r t => E_step h1 h2 _ _ t)
    (fun r q' n' t τ => hosc _ _ q' n' t τ)
    (fun r n t0 hN => by
      have hcv : ∀ t, E H (i (Nat.unpair r).1 + t0) (i (Nat.unpair r).2 + t0) t = e r (t0+t) := by
        intro t; simp only [he, E, add_assoc]
      obtain ⟨t1, t2, h3, h4, h5, h6, h7⟩ := hG (S r n) ((le_max_left _ _).trans (hs0 r n))
        (i (Nat.unpair r).1 + t0) (i (Nat.unpair r).2 + t0) (fun t ht ht' => by
          rw [hcv]; exact hN t ht ht')
      rw [hcv, hcv] at h7
      exact ⟨t1, t2, h3, h4, h5, h6, h7⟩)
    (fun r n => by
      have := hA r n
      rwa [one_div, inv_mul_le_iff₀ hη] at this)
    (fun r n q' n' h => by
      have h3 := hB' r n q' n' h
      have h4 : (0:ℝ) < δ/2 * (k:ℝ)^(S r n) := by positivity
      push_cast
      linarith)
    l 0 (by
      rintro r ⟨b, b', hb, hb', rfl⟩ n' h3 h4 τ ⟨q', n'', h5, h6⟩
      obtain ⟨-, h7, h8⟩ := hn b b' hb hb'
      have hnn : n' = n b b' := by
        have e1 : n' < n b b' + 1 := (hS _).lt_iff_lt.1 (lt_of_lt_of_le h3 h8)
        have e2 : n b b' < n' + 1 := (hS _).lt_iff_lt.1 (lt_of_lt_of_le h7 h4)
        omega
      subst hnn
      have h9 := hnear b b' hb hb'
      have h10 : e (Nat.pair b b') 0 = H (i b') - H (i b) := by
        simp only [he, E, Nat.unpair_pair, add_zero]
      rw [← h10] at h9
      refine near_shift h9 (hosc _ _ q' n'' 0 τ h6) ?_
      have h11 := hB' (Nat.pair b b') (n b b') q' n'' (lt_of_lt_of_le h5 h4)
      have h12 : (0:ℝ) ≤ V := Nat.cast_nonneg _
      linarith)
  refine ⟨i, tf, hi, fun b b' hb hb' => ?_⟩
  obtain ⟨τ, h3, h4⟩ := hf (Nat.pair b b') ⟨b, b', hb, hb', rfl⟩
    (lt_of_le_of_lt ((hS _).monotone (Nat.zero_le L')) (hl b b' hb hb'))
  refine ⟨τ, by push_cast; exact h3, ?_⟩
  simpa only [he, Nat.unpair_pair] using h4

lemma E_const {H : ℤ → ℤ} {v : Fin m → ℤ} (hH : ∀ i, H (i+1) = H i + v (x i)) {i j lo hi : ℤ}
    (h : ∀ t, lo ≤ t → t < hi → x (i+t) = x (j+t)) (t : ℤ) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    E H i j t = E H i j lo := by
  induction t, h1 using Int.leInduction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih (by omega)]
    unfold E
    rw [← add_assoc, ← add_assoc, hH, hH, h t ht (by omega)]
    ring

theorem no_phase {c H : ℤ → ℤ} {a : ℕ → ℝ} {p q V : ℕ} (hk : 2 ≤ k) (D : Drift k x c H a p q V) :
    ¬ PhaseWindows k x := by
  intro hP
  obtain ⟨Rad, hkey⟩ := key hk D
  obtain ⟨v, -, hH⟩ := D.step
  choose i tf hdiv hne using hkey
  obtain ⟨z, hz⟩ := cluster hk (fun L => tf L L)
  obtain ⟨B, hB⟩ := hP z
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℕ, 1 ≤ R ∧ ∀ b b', b < b' → b' ≤ B → Rad b b' ≤ R := by
    refine ⟨(Finset.range (B+1) ×ˢ Finset.range (B+1)).sup (fun r => Rad r.1 r.2) + 1, by omega,
      fun b b' h h' => Nat.le_succ_of_le ?_⟩
    exact Finset.le_sup (f := fun r : ℕ × ℕ => Rad r.1 r.2) (b := (b, b'))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by simp; omega), Finset.mem_range.2 (by simp; omega)⟩)
  obtain ⟨l, g, hg⟩ := hB R
  obtain ⟨L, hL, hmod⟩ := hz l (max l B)
  have hres : ∀ b, i L L b + tf L L ≡ (z.val l).val [ZMOD (k:ℤ)^l] := by
    intro b
    have h1 : (k:ℤ)^l ∣ i L L b := (pow_dvd_pow _ ((le_max_left _ _).trans hL)).trans (hdiv L L b)
    have h2 := (Int.modEq_zero_iff_dvd.2 h1).add_right (tf L L)
    rw [zero_add] at h2
    exact h2.trans hmod
  obtain ⟨b, b', hb, hb', hgg⟩ : ∃ b b' : ℕ, b < b' ∧ b' ≤ B ∧
      g (i L L b + tf L L) = g (i L L b' + tf L L) := by
    obtain ⟨u, u', hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Fin (B+1) => g (i L L u.val + tf L L)) (by simp)
    have h3 := u.isLt
    have h4 := u'.isLt
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with h' | h'
    · exact ⟨u.val, u'.val, h', by omega, h⟩
    · exact ⟨u'.val, u.val, h', by omega, h.symm⟩
  obtain ⟨τ, hτ, hτ2⟩ := hne L L b b' hb (hb'.trans ((le_max_right _ _).trans hL))
  have hs := hg _ _ (hres b) (hres b') hgg
  have hx : ∀ t, tf L L - R ≤ t → t < tf L L + 2 * R → x (i L L b + t) = x (i L L b' + t) := by
    intro t h1 h2
    have := hs (t - tf L L) (by linarith) (by linarith)
    rw [shift_apply, shift_apply] at this
    convert this using 2 <;> ring
  have hτ3 : |τ| ≤ R := hτ.trans (by exact_mod_cast hR b b' hb hb')
  have h5 := abs_le.1 hτ3
  have hR' : (0:ℤ) ≤ R := Int.natCast_nonneg _
  exact hτ2 ((E_const hH hx _ (by linarith) (by linarith)).trans
    (E_const hH hx _ (by linarith) (by linarith)).symm)


section Dichotomy

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

def Slow (y : ℕ → W) : Prop := ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ s, ‖y s‖ ≤ C * r^s

def Fast (y : ℕ → W) : Prop := ∃ C r : ℝ, ∃ s0 : ℕ, 0 < C ∧ 1 < r ∧ 0 < ‖y s0‖ ∧
  ∀ s, s0 ≤ s → ∀ g, r^g * ‖y s‖ ≤ C * ‖y (s+g)‖

lemma fast_sum {C r : ℝ} (hC : 0 < C) (hr : 1 < r) (f : ℕ → ℝ)
    (h : ∀ s g, r^g * f s ≤ C * f (s+g)) (hf : ∀ s, 0 ≤ f s) (n : ℕ) :
    ∑ j ∈ Finset.range n, f j ≤ C / (r-1) * f n := by
  have hr1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have key : ∑ j ∈ Finset.range n, f j ≤ ∑ j ∈ Finset.range n, C * f n * (1/r)^(j+1) := by
    rw [← Finset.sum_range_reflect (fun j => C * f n * (1/r)^(j+1)) n]
    apply Finset.sum_le_sum
    intro j hj
    have hj := Finset.mem_range.mp hj
    have e := h j (n-j)
    rw [Nat.add_sub_of_le hj.le] at e
    rw [show n - 1 - j + 1 = n - j by omega, one_div, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    linarith
  refine key.trans ?_
  rw [← Finset.mul_sum]
  have hg : ∑ j ∈ Finset.range n, (1/r)^(j+1) ≤ 1/(r-1) := by
    have hq : 1/r < 1 := by rw [div_lt_one hr0]; exact hr
    have hq0 : 0 < 1/r := by positivity
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq hq.ne]
    have hp : 0 < (1/r)^n := by positivity
    have e : ((1/r)^n - 1)/(1/r-1) * (1/r) = (1-(1/r)^n)/(r-1) := by
      have : 1/r - 1 ≠ 0 := by linarith
      have : r - 1 ≠ 0 := hr1.ne'
      have h3 : 1/r - 1 = -(r-1)/r := by field_simp; ring
      rw [h3]
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hr1.le
    linarith
  calc _ ≤ C * f n * (1/(r-1)) := mul_le_mul_of_nonneg_left hg (mul_nonneg hC.le (hf n))
    _ = _ := by ring

variable {y z : ℕ → W} {μ : ℂ} {K : ℝ}

lemma slow_low (hm : ‖μ‖ ≤ 1) (h : ∀ s, z s = y (s+1) - μ • y s) (hz : Slow z) : Slow y := by
  intro r hr
  obtain ⟨C,hC,hz⟩ := hz r hr
  have hr1 : 0 < r - 1 := by linarith
  refine ⟨‖y 0‖ + C/(r-1), by positivity, fun s => ?_⟩
  induction s with
  | zero => simp; positivity
  | succ s ih =>
    have e : y (s+1) = z s + μ • y s := by rw [h]; abel
    have h1 : ‖μ • y s‖ ≤ ‖y s‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hm
    have h2 := norm_add_le (z s) (μ • y s)
    rw [← e] at h2
    have hp : 0 < r^s := by positivity
    have h3 : (‖y 0‖ + C/(r-1)) * r^(s+1) = (‖y 0‖ + C/(r-1)) * r^s + ‖y 0‖*(r-1)*r^s + C * r^s := by
      field_simp
      ring
    have h4 : 0 ≤ ‖y 0‖*(r-1)*r^s := by positivity
    have := hz s
    linarith

lemma fast_low (hK : 0 < K) (hm : ‖μ‖ ≤ 1) (h : ∀ s, z s = y (s+1) - μ • y s)
    (hb : ∀ s, ‖z s‖ ≤ K * ‖y s‖) (hz : Fast z) : Fast y := by
  obtain ⟨C,r,s0,hC,hr,hp,hz⟩ := hz
  have hr1 : 0 < r - 1 := by linarith
  have h1 : ∀ n, ‖y (s0+n)‖ ≤ ‖y s0‖ + ∑ j ∈ Finset.range n, ‖z (s0+j)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have e : y (s0+n+1) = z (s0+n) + μ • y (s0+n) := by rw [h]; abel
      have h1 : ‖μ • y (s0+n)‖ ≤ ‖y (s0+n)‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hm
      have h2 := norm_add_le (z (s0+n)) (μ • y (s0+n))
      rw [← e] at h2
      rw [← add_assoc]
      linarith
  let D := ‖y s0‖ / ‖z s0‖ * C + C/(r-1)
  have h2 : ∀ n, ‖y (s0+n)‖ ≤ D * ‖z (s0+n)‖ := by
    intro n
    have a := fast_sum hC hr (fun j => ‖z (s0+j)‖)
      (fun s g => by have := hz (s0+s) (by omega) g; rwa [add_assoc] at this)
      (fun _ => norm_nonneg _) n
    have b := hz s0 le_rfl n
    have b' : ‖z s0‖ ≤ C * ‖z (s0+n)‖ :=
      (le_mul_of_one_le_left hp.le (one_le_pow₀ hr.le)).trans b
    have c' : ‖y s0‖ ≤ ‖y s0‖ / ‖z s0‖ * C * ‖z (s0+n)‖ := by
      calc ‖y s0‖ = ‖y s0‖ / ‖z s0‖ * ‖z s0‖ := by field_simp
        _ ≤ ‖y s0‖ / ‖z s0‖ * (C * ‖z (s0+n)‖) := mul_le_mul_of_nonneg_left b' (by positivity)
        _ = _ := by ring
    have := h1 n
    calc _ ≤ _ := this
      _ ≤ ‖y s0‖ / ‖z s0‖ * C * ‖z (s0+n)‖ + C/(r-1) * ‖z (s0+n)‖ := by linarith
      _ = _ := by unfold D; ring
  have hD : 0 < D := by
    unfold D
    have : 0 < C/(r-1) := by positivity
    positivity
  refine ⟨D*C*K,r,s0,by positivity,hr,?_,fun s hs g => ?_⟩
  · have := hb s0
    by_contra! hh
    have : K * ‖y s0‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hh
    linarith
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
    have hr0 : 0 < r^g := by positivity
    calc _ ≤ r^g * (D * ‖z (s0+n)‖) := mul_le_mul_of_nonneg_left (h2 n) hr0.le
      _ = D * (r^g * ‖z (s0+n)‖) := by ring
      _ ≤ D * (C * ‖z (s0+n+g)‖) := mul_le_mul_of_nonneg_left (hz _ hs g) hD.le
      _ ≤ D * (C * (K * ‖y (s0+n+g)‖)) := by gcongr; exact hb _
      _ = _ := by ring

lemma fast_high (hK : 0 < K) (hm : 1 < ‖μ‖) (h : ∀ s, z s = y (s+1) - μ • y s)
    (hb : ∀ s, ‖z s‖ ≤ K * ‖y s‖) (hz : Fast z) : Fast y := by
  obtain ⟨C,r,s0,hC,hr,hp,hz⟩ := hz
  let ρ := min r ((1+‖μ‖)/2)
  have h1 : 1 < ρ := lt_min hr (by linarith)
  have h2 : ρ ≤ r := min_le_left _ _
  have h3 : ρ < ‖μ‖ := (min_le_right _ _).trans_lt (by linarith)
  let κ := ρ / ‖μ‖
  have hm0 : 0 < ‖μ‖ := by linarith
  have hr0 : 0 < ρ := by linarith
  have hκ : κ < 1 := (div_lt_one hm0).mpr h3
  have hκ0 : 0 < κ := by unfold κ; positivity
  have hκ1 : 0 < 1 - κ := by linarith
  let D := 1 + κ*(C*K)/(1-κ)
  have hD : 0 < D := by unfold D; positivity
  have hDe : κ * (D + C*K) ≤ D := by
    have : κ * (D + C*K) = κ + κ*(C*K)/(1-κ) := by unfold D; field_simp; ring
    rw [this]; unfold D; linarith
  have key : ∀ g s, s0 ≤ s → ρ^g * ‖y s‖ ≤ D * ‖y (s+g)‖ := by
    intro g
    induction g with
    | zero =>
      intro s _
      simp only [pow_zero, one_mul, add_zero]
      apply le_mul_of_one_le_left (norm_nonneg _)
      unfold D
      have : 0 < κ*(C*K)/(1-κ) := by positivity
      linarith
    | succ g ih =>
      intro s hs
      have i1 := ih (s+1) (by omega)
      rw [show s+1+g = s+(g+1) by omega] at i1
      have i2 := hz s hs (g+1)
      have i3 : ρ^g * ‖z s‖ ≤ C * K * ‖y (s+(g+1))‖ := by
        calc _ ≤ r^(g+1) * ‖z s‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact (pow_le_pow_left₀ hr0.le h2 g).trans (pow_le_pow_right₀ hr.le (by omega))
          _ ≤ C * ‖z (s+(g+1))‖ := i2
          _ ≤ C * (K * ‖y (s+(g+1))‖) := by gcongr; exact hb _
          _ = _ := by ring
      have i4 : ‖μ‖ * ‖y s‖ ≤ ‖y (s+1)‖ + ‖z s‖ := by
        rw [← norm_smul]
        have e : μ • y s = y (s+1) - z s := by rw [h]; abel
        rw [e]
        exact norm_sub_le _ _
      calc ρ^(g+1) * ‖y s‖ = κ * (ρ^g * (‖μ‖ * ‖y s‖)) := by unfold κ; field_simp; ring
        _ ≤ κ * (ρ^g * (‖y (s+1)‖ + ‖z s‖)) := by gcongr
        _ ≤ κ * (D * ‖y (s+(g+1))‖ + C * K * ‖y (s+(g+1))‖) := by
            rw [mul_add]; gcongr
        _ = κ * (D + C*K) * ‖y (s+(g+1))‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hDe (norm_nonneg _)
  refine ⟨D,ρ,s0,hD,h1,?_,fun s hs g => key g s hs⟩
  have := hb s0
  by_contra! hh
  have : K * ‖y s0‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hh
  linarith

lemma slow_high [CompleteSpace W] (hm : 1 < ‖μ‖) (h : ∀ s, z s = y (s+1) - μ • y s)
    (hz : Slow z) : Slow y ∨ Fast y := by
  have hm0 : 0 < ‖μ‖ := by linarith
  have hμ : μ ≠ 0 := norm_pos_iff.mp hm0
  let w : ℕ → W := fun s => (μ⁻¹)^s • y s
  have hw : ∀ s, ‖y s‖ = ‖μ‖^s * ‖w s‖ := by
    intro s
    have hp : ‖μ‖^s ≠ 0 := by positivity
    simp only [w, norm_smul, norm_pow, norm_inv]
    rw [inv_pow, mul_inv_cancel_left₀ hp]
  have hstep : ∀ s, w s - w (s+1) = -((μ⁻¹)^(s+1) • z s) := by
    intro s
    simp only [w, h, smul_sub, smul_smul]
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hμ, mul_one]
    abel
  have dist_r : ∀ r : ℝ, 1 < r → r < ‖μ‖ → ∃ C : ℝ, 0 < C ∧
      ∀ s, dist (w s) (w (s+1)) ≤ C * (r/‖μ‖)^s := by
    intro r hr hr'
    obtain ⟨C,hC,hz⟩ := hz r hr
    refine ⟨C,hC,fun s => ?_⟩
    rw [dist_eq_norm, hstep, norm_neg, norm_smul, norm_pow, norm_inv, div_pow]
    have i1 : (‖μ‖⁻¹)^(s+1) ≤ (‖μ‖⁻¹)^s :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm.le) (by omega)
    calc _ ≤ (‖μ‖⁻¹)^s * (C * r^s) := by gcongr; exact hz s
      _ = _ := by rw [inv_pow]; ring
  obtain ⟨L,hL⟩ : ∃ L, Filter.Tendsto w Filter.atTop (nhds L) := by
    obtain ⟨C,_,hd⟩ := dist_r ((1+‖μ‖)/2) (by linarith) (by linarith)
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ C ((div_lt_one hm0).mpr (by linarith)) hd)
  by_cases hL0 : L = 0
  · left
    intro r hr
    let r1 := min r ((1+‖μ‖)/2)
    have h1 : 1 < r1 := lt_min hr (by linarith)
    have h3 : r1 < ‖μ‖ := (min_le_right _ _).trans_lt (by linarith)
    obtain ⟨C,hC,hd⟩ := dist_r r1 h1 h3
    have hq : r1/‖μ‖ < 1 := (div_lt_one hm0).mpr h3
    have hq1 : 0 < 1 - r1/‖μ‖ := by linarith
    have hr1 : 0 < r1 := by linarith
    refine ⟨C/(1-r1/‖μ‖),by positivity,fun s => ?_⟩
    have := dist_le_of_le_geometric_of_tendsto _ C hq hd hL s
    rw [hL0, dist_zero_right] at this
    rw [hw]
    calc _ ≤ ‖μ‖^s * (C * (r1/‖μ‖)^s / (1-r1/‖μ‖)) := by gcongr
      _ = C/(1-r1/‖μ‖) * r1^s := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr; exact min_le_left _ _
  · right
    have hLp : 0 < ‖L‖ := norm_pos_iff.mpr hL0
    have hn := hL.norm
    have e1 := hn.eventually (Ioo_mem_nhds (show ‖L‖/2 < ‖L‖ by linarith)
      (show ‖L‖ < 3/2*‖L‖ by linarith))
    obtain ⟨s0,hs0⟩ := Filter.eventually_atTop.mp e1
    refine ⟨3,‖μ‖,s0,by norm_num,hm,?_,fun s hs g => ?_⟩
    · rw [hw]
      have := (hs0 s0 le_rfl).1
      have : 0 < ‖w s0‖ := by linarith
      positivity
    · rw [hw,hw,pow_add]
      have a := (hs0 s hs).2
      have b := (hs0 (s+g) (by omega)).1
      have hp : 0 < ‖μ‖^s * ‖μ‖^g := by positivity
      calc _ = ‖μ‖^s * ‖μ‖^g * ‖w s‖ := by ring
        _ ≤ ‖μ‖^s * ‖μ‖^g * (3 * ‖w (s+g)‖) := by gcongr; linarith
        _ = _ := by ring

open Polynomial in
lemma dich [FiniteDimensional ℂ W] (T : Module.End ℂ W) (S : Multiset ℂ) : ∀ v : W,
    aeval T (S.map (fun a => X - C a)).prod v = 0 →
      Slow (fun s => (T^s) v) ∨ Fast (fun s => (T^s) v) := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  induction S using Multiset.induction_on with
  | empty =>
    intro v hv
    left
    simp at hv
    intro r hr
    refine ⟨1,one_pos,fun s => ?_⟩
    simp only [hv, map_zero, norm_zero]
    positivity
  | cons μ S ih =>
    intro v hv
    let U : Module.End ℂ W := T - algebraMap ℂ _ μ
    have hU : aeval T (X - C μ) = U := by simp [U]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, hU, Module.End.mul_apply] at hv
    have hc : ∀ s, (T^s) (U v) = (T^(s+1)) v - μ • (T^s) v := by
      intro s
      simp [U, pow_succ, Module.algebraMap_end_apply]
    have hc' : ∀ s, (T^s) (U v) = U ((T^s) v) := by
      intro s
      rw [hc]
      simp [U, pow_succ', Module.algebraMap_end_apply]
    let U' := LinearMap.toContinuousLinearMap U
    have hb : ∀ s, ‖(T^s) (U v)‖ ≤ (‖U'‖+1) * ‖(T^s) v‖ := by
      intro s
      rw [hc']
      have := U'.le_opNorm ((T^s) v)
      change ‖U ((T^s) v)‖ ≤ _ at this
      have := norm_nonneg ((T^s) v)
      linarith
    have hK : 0 < ‖U'‖+1 := by positivity
    rcases le_or_gt ‖μ‖ 1 with hm|hm
    · rcases ih _ hv with hz|hz
      · exact Or.inl (slow_low hm hc hz)
      · exact Or.inr (fast_low hK hm hc hb hz)
    · rcases ih _ hv with hz|hz
      · exact slow_high hm hc hz
      · exact Or.inr (fast_high hK hm hc hb hz)

lemma dichotomy [FiniteDimensional ℂ W] (T : Module.End ℂ W) (v : W) :
    Slow (fun s => (T^s) v) ∨ Fast (fun s => (T^s) v) := by
  apply dich T T.charpoly.roots
  rw [← (IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic (LinearMap.charpoly_monic T),
    LinearMap.aeval_self_charpoly]
  rfl

end Dichotomy


section Perron

lemma primitive_sum (g : ℤ → ℤ) : ∃ H : ℤ → ℤ, H 0 = 0 ∧ ∀ i, H (i+1) = H i + g i := by
  refine ⟨fun i => ∑ t ∈ Finset.range i.toNat, g t -
    ∑ t ∈ Finset.range (-i).toNat, g (-(t : ℤ)-1), by simp, fun i => ?_⟩
  rcases lt_or_ge i 0 with h|h
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n : ℤ)-1 := ⟨(-i-1).toNat, by omega⟩
    have e1 : (-(n : ℤ)-1+1).toNat = 0 := by omega
    have e2 : (-(n : ℤ)-1).toNat = 0 := by omega
    have e3 : (-(-(n : ℤ)-1+1)).toNat = n := by omega
    have e4 : (-(-(n : ℤ)-1)).toNat = n+1 := by omega
    simp only [e1,e2,e3,e4,Finset.sum_range_succ]
    ring
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : ((n : ℤ)+1).toNat = n+1 := by omega
    have e2 : (-((n : ℤ)+1)).toNat = 0 := by omega
    have e3 : (-(n : ℤ)).toNat = 0 := by omega
    simp only [e1,e2,e3,Int.toNat_natCast,Finset.sum_range_succ]
    simp

lemma tile_sum {F : ℤ → ℤ} {g : Fin m → ℤ} (hF : ∀ i, F (i+1) = F i + g (x i))
    (h : Tile x i j w) : F j = F i + (w.map g).sum := by
  induction w generalizing i with
  | nil =>
    have := h.1
    simp at this
    simp [this]
  | cons a w ih =>
    have he := h.2 0 (by simp)
    simp at he
    have hw : Tile x (i+1) j w := by
      constructor
      · have h1 := h.1
        simp at h1
        omega
      intro t ht
      have h2 := h.2 (t+1) (by simpa)
      rw [List.getElem_cons_succ] at h2
      rw [← h2]
      congr 1
      omega
    rw [ih hw, hF, he, List.map_cons, List.sum_cons]
    ring

lemma expand_sum (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s : ℕ) (w : List (Fin m)) :
    ((expand φ s w).map g).sum =
      ∑ b, ((w.count b : ℕ) : ℤ) * ((expand φ s [b]).map g).sum := by
  induction w with
  | nil =>
    have he : expand φ s [] = [] := Function.iterate_fixed (by simp) s
    simp [he]
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl,expand_append,List.map_append,List.sum_append,ih]
    simp only [List.count_append,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    simp [List.count_cons, ite_mul]

lemma expand_count (φ : Fin m → List (Fin m)) (i : Fin m) (s : ℕ) (w : List (Fin m)) :
    (expand φ s w).count i = ∑ b, w.count b * (expand φ s [b]).count i := by
  induction w with
  | nil =>
    have he : expand φ s [] = [] := Function.iterate_fixed (by simp) s
    simp [he]
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl,expand_append,List.count_append,ih]
    simp only [List.count_append,add_mul,Finset.sum_add_distrib]
    simp [List.count_cons, ite_mul]

def Gam (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s : ℕ) (a : Fin m) : ℤ :=
  ((expand φ s [a]).map g).sum

lemma gam_add (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s t : ℕ) (a : Fin m) :
    Gam φ g (s+t) a = ∑ b, (((expand φ t [a]).count b : ℕ) : ℤ) * Gam φ g s b := by
  unfold Gam
  rw [expand_add, expand_sum]

lemma expand_one (φ : Fin m → List (Fin m)) (a : Fin m) : expand φ 1 [a] = φ a := by
  simp [expand]

lemma gam_succ (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s : ℕ) (a : Fin m) :
    Gam φ g (s+1) a = ∑ b, (((φ a).count b : ℕ) : ℤ) * Gam φ g s b := by
  rw [gam_add, expand_one]

lemma gam_zero (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (a : Fin m) : Gam φ g 0 a = g a := by
  simp [Gam, expand]

lemma gam_left {v : Fin m → ℤ} (hv : ∀ a, ((φ a).map v).sum = k * v a) (s : ℕ) (a : Fin m) :
    Gam φ v s a = (k : ℤ)^s * v a := by
  induction s generalizing a with
  | zero => simp [gam_zero]
  | succ s ih =>
    have h := expand_sum φ v 0 (φ a)
    simp only [expand, Function.iterate_zero, id, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    rw [gam_succ]
    simp_rw [ih]
    rw [pow_succ, mul_assoc, ← hv, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

lemma gam_right {r : Fin m → ℤ} (hr : ∀ b, ∑ a, (((φ a).count b : ℕ) : ℤ) * r a = k * r b)
    (g : Fin m → ℤ) (s : ℕ) : ∑ a, r a * Gam φ g s a = (k : ℤ)^s * ∑ a, r a * g a := by
  induction s with
  | zero => simp [gam_zero]
  | succ s ih =>
    simp_rw [gam_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ b, (k : ℤ) * (r b * Gam φ g s b) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [← mul_assoc, ← hr, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [← Finset.mul_sum, ih, pow_succ, ← Finset.mul_sum]; ring

lemma pos_int [Nonempty (Fin m)] (M : Matrix (Fin m) (Fin m) ℕ) (k : ℕ) (u : Fin m → ℝ)
    (hu : ∀ i, 0 < u i) (he : ∀ i, ∑ j, (M i j : ℝ) * u j = k * u i)
    {N : ℕ} (hN : ∀ i j, 0 < (M^N) i j) :
    ∃ y : Fin m → ℤ, (∀ i, 0 < y i) ∧ ∀ j, ∑ i, y i * (M i j : ℤ) = k * y j := by
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => (M i j : ℤ) - if i = j then (k : ℤ) else 0
  have hdet : A.det = 0 := by
    have h1 : ((Int.castRingHom ℝ).mapMatrix A).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨u,?_,?_⟩
      · intro h
        have i0 := Classical.arbitrary (Fin m)
        have := hu i0
        rw [h] at this
        simp at this
      · funext i
        simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, A,
          Matrix.of_apply, map_sub, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
        have := he i
        simp [ite_mul, this, apply_ite]
    rw [← RingHom.map_det] at h1
    simpa using h1
  obtain ⟨y,hy,hy0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hy1 : ∀ j, ∑ i, y i * (M i j : ℤ) = k * y j := by
    intro j
    have := congrFun hy0 j
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, Pi.zero_apply, mul_sub,
      Finset.sum_sub_distrib] at this
    simp at this
    linarith
  have hge : ∀ j, (k : ℤ) * |y j| ≤ ∑ i, |y i| * (M i j : ℤ) := by
    intro j
    calc (k : ℤ) * |y j| = |∑ i, y i * (M i j : ℤ)| := by rw [hy1, abs_mul, Nat.abs_cast]
      _ ≤ ∑ i, |y i * (M i j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [abs_mul, Nat.abs_cast]
  have hsum : ∑ j, (((∑ i, |y i| * (M i j : ℤ) - k * |y j| : ℤ) : ℝ) * u j) = 0 := by
    push_cast
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have : ∑ j, |(y i : ℝ)| * (M i j : ℝ) * u j = |(y i : ℝ)| * (k * u i) := by
      rw [← he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  have hz : ∀ j, ∑ i, |y i| * (M i j : ℤ) = k * |y j| := by
    intro j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
      (by exact_mod_cast sub_nonneg.mpr (hge j)) (hu j).le)).mp hsum j (Finset.mem_univ j)
    have h2 := (mul_eq_zero.mp h1).resolve_right (hu j).ne'
    have h3 : ∑ i, |y i| * (M i j : ℤ) - k * |y j| = 0 := by exact_mod_cast h2
    linarith
  have hpow : ∀ n j, ∑ i, |y i| * ((M^n) i j : ℤ) = (k : ℤ)^n * |y j| := by
    intro n
    induction n with
    | zero => intro j; simp [Matrix.one_apply]
    | succ n ih =>
      intro j
      rw [pow_succ, pow_succ, mul_assoc, ← hz, Finset.mul_sum]
      simp_rw [Matrix.mul_apply, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [← mul_assoc, ← ih, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  refine ⟨fun i => |y i|, fun j => ?_, hz⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have hi' : 0 < |y i| := abs_pos.mpr hi
  have h1 : 0 < (k : ℤ)^N * |y j| := by
    rw [← hpow]
    apply Finset.sum_pos' (fun i _ => by positivity)
    exact ⟨i,Finset.mem_univ i,mul_pos hi' (by exact_mod_cast hN i j)⟩
  exact pos_of_mul_pos_right h1 (by positivity)

lemma eigen (hp : isPrimitive φ) (hv : isPerronValue φ k) (a0 : Fin m) :
    ∃ v r : Fin m → ℤ, (∀ b, 0 < v b) ∧ (∀ b, 0 < r b) ∧
      (∀ a, ((φ a).map v).sum = k * v a) ∧
      ∀ b, ∑ a, (((φ a).count b : ℕ) : ℤ) * r a = k * r b := by
  have : Nonempty (Fin m) := ⟨a0⟩
  obtain ⟨N,_,hN⟩ := hp
  obtain ⟨u,hu,he⟩ := hv
  let M : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun i j => (φ j).count i
  have hM : ∀ n i j, (M^n) i j = (expand φ n [j]).count i := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      change _ = List.count i [j]
      by_cases h : i = j
      · subst h; simp
      · rw [List.count_eq_zero.mpr (by simpa using h), if_neg h]
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, expand_add, expand_one, expand_count]
      exact Finset.sum_congr rfl fun l _ => by rw [ih, mul_comm]; rfl
  have hM' : ∀ i j, 0 < (M^N) i j := fun i j => by
    rw [hM]
    exact List.count_pos_iff.mpr (hN j i)
  obtain ⟨v,hv,hv'⟩ := pos_int M k u hu he hM'
  obtain ⟨r,hr,hr'⟩ := pos_int M.transpose k (fun i => (v i : ℝ))
    (fun i => by exact_mod_cast hv i) (fun j => by
      have := hv' j
      rw [← Int.cast_natCast, ← Int.cast_mul, ← this]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]; ring)
    (N := N) (fun i j => by rw [← Matrix.transpose_pow]; exact hM' j i)
  refine ⟨v,r,hv,hr,fun a => ?_,fun b => ?_⟩
  · have h := expand_sum φ v 0 (φ a)
    simp only [expand, Function.iterate_zero, id, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    rw [h, ← hv']
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  · rw [← hr']
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl

lemma ug_core (hk : 2 ≤ k) (hp : isPrimitive φ) {v r g : Fin m → ℤ}
    (hv0 : ∀ b, 0 < v b) (hr0 : ∀ b, 0 < r b) (hv : ∀ a, ((φ a).map v).sum = k * v a)
    (hr : ∀ b, ∑ a, (((φ a).count b : ℕ) : ℤ) * r a = k * r b) (h0 : ∑ a, r a * g a = 0) :
    ∃ C θ : ℝ, 0 < C ∧ 1 < θ ∧ θ < k ∧ ∀ (s t : ℕ) (B : ℝ), 0 ≤ B →
      (∀ a, |(Gam φ g s a : ℝ)| ≤ B) → ∀ a, |(Gam φ g (s+t) a : ℝ)| ≤ C * θ^t * B := by
  obtain ⟨N,hN0,hN⟩ := hp
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let ε : ℝ := 1 / (1 + ∑ b, (r b : ℝ))
  have hR : ∀ b, (r b : ℝ) ≤ ∑ b, (r b : ℝ) := fun b =>
    Finset.single_le_sum (f := fun b => (r b : ℝ))
      (fun b _ => by exact_mod_cast (hr0 b).le) (Finset.mem_univ b)
  have hR0 : 0 ≤ ∑ b, (r b : ℝ) := Finset.sum_nonneg fun b _ => by exact_mod_cast (hr0 b).le
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith
  have hεr : ∀ b, ε * r b ≤ 1 := by
    intro b
    unfold ε
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith [hR b]
  have hvs : ∀ t a, ∑ b, (((expand φ t [a]).count b : ℕ) : ℝ) * v b = (k : ℝ)^t * v a := by
    intro t a
    have h1 := gam_add φ v 0 t a
    rw [zero_add, gam_left hv] at h1
    simp_rw [gam_zero] at h1
    exact_mod_cast h1.symm
  have hG : ∀ s t a, (Gam φ g (s+t) a : ℝ) =
      ∑ b, (((expand φ t [a]).count b : ℕ) : ℝ) * Gam φ g s b := by
    intro s t a
    exact_mod_cast gam_add φ g s t a
  have hr1 : ∀ s, ∑ b, (r b : ℝ) * Gam φ g s b = 0 := by
    intro s
    have := gam_right hr g s
    rw [h0, mul_zero] at this
    exact_mod_cast this
  have step1 : ∀ s t (B : ℝ), (∀ a, |(Gam φ g s a : ℝ)| ≤ B * v a) →
      ∀ a, |(Gam φ g (s+t) a : ℝ)| ≤ (k : ℝ)^t * B * v a := by
    intro s t B h a
    rw [hG]
    calc _ ≤ ∑ b, |(((expand φ t [a]).count b : ℕ) : ℝ) * Gam φ g s b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, B * ((((expand φ t [a]).count b : ℕ) : ℝ) * v b) := by
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul, Nat.abs_cast]
          calc _ ≤ (((expand φ t [a]).count b : ℕ) : ℝ) * (B * v b) := by gcongr; exact h b
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, hvs]; ring
  let lam : ℝ := (k : ℝ)^N - ε
  have step2 : ∀ s (B : ℝ), 0 ≤ B → (∀ a, |(Gam φ g s a : ℝ)| ≤ B * v a) →
      ∀ a, |(Gam φ g (s+N) a : ℝ)| ≤ lam * B * v a := by
    intro s B hB h a
    have e : (Gam φ g (s+N) a : ℝ) =
        ∑ b, ((((expand φ N [a]).count b : ℕ) : ℝ) - ε * r b) * Gam φ g s b := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [← Finset.mul_sum, hr1, mul_zero, sub_zero, hG]
    have hpos : ∀ b, 0 ≤ (((expand φ N [a]).count b : ℕ) : ℝ) - ε * r b := by
      intro b
      have : 1 ≤ (expand φ N [a]).count b := List.count_pos_iff.mpr (hN a b)
      have : (1 : ℝ) ≤ (((expand φ N [a]).count b : ℕ) : ℝ) := by exact_mod_cast this
      linarith [hεr b]
    rw [e]
    calc _ ≤ ∑ b, |((((expand φ N [a]).count b : ℕ) : ℝ) - ε * r b) * Gam φ g s b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (B * ((((expand φ N [a]).count b : ℕ) : ℝ) * v b) - B * ε * (r b * v b)) := by
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul, abs_of_nonneg (hpos b)]
          calc _ ≤ ((((expand φ N [a]).count b : ℕ) : ℝ) - ε * r b) * (B * v b) :=
                mul_le_mul_of_nonneg_left (h b) (hpos b)
            _ = _ := by ring
      _ = B * ((k : ℝ)^N * v a) - B * ε * ∑ b, (r b : ℝ) * v b := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hvs]
      _ ≤ B * ((k : ℝ)^N * v a) - B * ε * v a := by
          have h1 : (v a : ℝ) ≤ ∑ b, (r b : ℝ) * v b := by
            calc (v a : ℝ) ≤ r a * v a := by
                  have h1 : (1 : ℝ) ≤ r a := by exact_mod_cast hr0 a
                  have h2 : (0 : ℝ) < v a := by exact_mod_cast hv0 a
                  exact le_mul_of_one_le_left h2.le h1
              _ ≤ _ := Finset.single_le_sum (f := fun b => (r b : ℝ) * v b)
                  (fun b _ => mul_nonneg (by exact_mod_cast (hr0 b).le)
                    (by exact_mod_cast (hv0 b).le)) (Finset.mem_univ a)
          have : B * ε * v a ≤ B * ε * ∑ b, (r b : ℝ) * v b := by gcongr
          linarith
      _ = _ := by unfold lam; ring
  have hlam : 1 ≤ lam := by
    have : (2 : ℝ) ≤ (k : ℝ)^N := hkR.trans (le_self_pow₀ (by linarith) (by omega))
    unfold lam
    linarith
  have step3 : ∀ t s (B : ℝ), 0 ≤ B → (∀ a, |(Gam φ g s a : ℝ)| ≤ B * v a) →
      ∀ a, |(Gam φ g (s+N*t) a : ℝ)| ≤ lam^t * B * v a := by
    intro t
    induction t with
    | zero => intro s B _ h a; simpa using h a
    | succ t ih =>
      intro s B hB h a
      have := step2 (s+N*t) (lam^t*B) (by positivity) (ih s B hB h) a
      rw [show s+N*(t+1) = s+N*t+N by ring, pow_succ]
      calc _ ≤ _ := this
        _ = _ := by ring
  let θ0 : ℝ := lam^((N : ℝ)⁻¹)
  have hθ0 : θ0^N = lam := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hθ00 : 0 ≤ θ0 := Real.rpow_nonneg (by linarith) _
  have hθk : θ0 < k := by
    apply lt_of_pow_lt_pow_left₀ N (by positivity)
    rw [hθ0]
    unfold lam
    linarith
  let θ := max θ0 (3/2)
  have hθ1 : 1 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθl : lam ≤ θ^N := by rw [← hθ0]; exact pow_le_pow_left₀ hθ00 (le_max_left _ _) N
  let V : ℝ := 1 + ∑ b, (v b : ℝ)
  have hV : ∀ b, (v b : ℝ) ≤ V := fun b => by
    have := Finset.single_le_sum (f := fun b => (v b : ℝ))
      (fun b _ => by exact_mod_cast (hv0 b).le) (Finset.mem_univ b)
    unfold V
    linarith
  have hV0 : 0 < V := by
    have : 0 ≤ ∑ b, (v b : ℝ) := Finset.sum_nonneg fun b _ => by exact_mod_cast (hv0 b).le
    unfold V
    linarith
  refine ⟨(k : ℝ)^N * V,θ,by positivity,hθ1,max_lt hθk (by linarith),fun s t B hB h a => ?_⟩
  have h1 : ∀ a, |(Gam φ g s a : ℝ)| ≤ B * v a := fun a =>
    (h a).trans (le_mul_of_one_le_right hB (by exact_mod_cast hv0 a))
  have h2 := step1 (s+N*(t/N)) (t%N) _ (step3 (t/N) s B hB h1) a
  rw [add_assoc, Nat.div_add_mod] at h2
  have h3 : lam^(t/N) ≤ θ^t := by
    calc _ ≤ (θ^N)^(t/N) := pow_le_pow_left₀ (by linarith) hθl _
      _ = θ^(N*(t/N)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hθ1.le (Nat.mul_div_le t N)
  have h4 : (k : ℝ)^(t%N) ≤ (k : ℝ)^N :=
    pow_le_pow_right₀ (by linarith) (Nat.mod_lt t (by omega)).le
  have hva : (0 : ℝ) ≤ v a := by exact_mod_cast (hv0 a).le
  calc _ ≤ _ := h2
    _ ≤ (k : ℝ)^N * (θ^t * B) * V := by gcongr; exact hV a
    _ = _ := by ring

end Perron

section Assembly

/-- the signed increments of the drift over the level s tiles, as a complex vector -/
def Vec (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s : ℕ) : Fin m → ℂ :=
  fun a => (Gam φ g s a : ℂ)

lemma growth (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) :
    Slow (Vec φ g) ∨ Fast (Vec φ g) := by
  let T : Module.End ℂ (Fin m → ℂ) :=
    Matrix.toLin' (Matrix.of fun a b => (((φ a).count b : ℕ) : ℂ))
  have e : ∀ s, (T^s) (Vec φ g 0) = Vec φ g s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      funext a
      simp only [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Vec, Matrix.of_apply]
      rw [gam_succ]
      push_cast
      rfl
  have := dichotomy T (Vec φ g 0)
  simp_rw [e] at this
  exact this

lemma vec_le (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (s : ℕ) (a : Fin m) :
    |(Gam φ g s a : ℝ)| ≤ ‖Vec φ g s‖ := by
  have := norm_le_pi_norm (Vec φ g s) a
  rwa [Vec, Complex.norm_intCast] at this

lemma vec_attain (φ : Fin m → List (Fin m)) (g : Fin m → ℤ) (a0 : Fin m) (s : ℕ) :
    ∃ a, ‖Vec φ g s‖ = |(Gam φ g s a : ℝ)| := by
  have : Nonempty (Fin m) := ⟨a0⟩
  obtain ⟨a,ha⟩ := Finite.exists_max (fun a => ‖Vec φ g s a‖)
  refine ⟨a,le_antisymm ?_ (vec_le φ g s a)⟩
  rw [← Complex.norm_intCast]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ha

lemma inc_bound {G : ℤ → ℤ} {B : ℝ} (h : ∀ i, |((G (i+1) - G i : ℤ) : ℝ)| ≤ B) {i j : ℤ}
    (hij : i ≤ j) : |((G j - G i : ℤ) : ℝ)| ≤ ((j - i : ℤ) : ℝ) * B := by
  induction j, hij using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have e : ((G (j+1) - G i : ℤ) : ℝ) = ((G (j+1) - G j : ℤ) : ℝ) + ((G j - G i : ℤ) : ℝ) := by
      push_cast; ring
    rw [e]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ B + ((j-i : ℤ) : ℝ) * B := add_le_add (h j) ih
      _ = _ := by push_cast; ring

lemma scale_iter {H : ℤ → ℤ} (hs : ∀ i, H (c i) = k * H i) (n : ℕ) (i : ℤ) :
    H (c^[n] i) = (k : ℤ)^n * H i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hs, ih, pow_succ']; ring

lemma auto_of_zero (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (h : finiteOdometerFactor k x)
    {H : ℤ → ℤ} (hs : ∀ i, H (c i) = k * H i) {p q D : ℕ} (hq : 0 < q)
    (hz : ∀ i, Anchor x i → (q : ℤ) * c^[D] i - p * H (c^[D] i) = 0) : isAutomatic k x := by
  classical
  apply automatic_of_few hk hc hp ha hv h
  refine ⟨q,D,fun n => ?_⟩
  refine ⟨fun t => if e : ∃ y : ℤ, (q : ℤ) * y = (k : ℤ)^n * t.val then e.choose else 0,
    fun i hi => ?_⟩
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  let e : ℤ := p * H (c^[D] i)
  have h1 : (q : ℤ) * c^[n+D] i = (k : ℤ)^n * e := by
    have := hz _ (hc.anchor hi n)
    rw [← Function.iterate_add_apply, add_comm D n] at this
    have h2 : H (c^[n+D] i) = (k : ℤ)^n * H (c^[D] i) := by
      rw [Function.iterate_add_apply, scale_iter hs]
    rw [h2] at this
    unfold e
    linarith
  have hr0 := Int.emod_nonneg e hqz.ne'
  have hr1 := Int.emod_lt_of_pos e hqz
  have hr2 := Int.emod_add_mul_ediv e q
  let t : Fin q := ⟨(e % q).toNat, by omega⟩
  have ht : (t.val : ℤ) = e % q := Int.toNat_of_nonneg hr0
  have hy : (q : ℤ) * (c^[n+D] i - (k : ℤ)^n * (e / q)) = (k : ℤ)^n * t.val := by
    rw [ht, mul_sub, h1]
    linear_combination (-(k : ℤ)^n) * hr2
  have hex : ∃ y : ℤ, (q : ℤ) * y = (k : ℤ)^n * t.val := ⟨_,hy⟩
  refine ⟨t,?_⟩
  simp only [hex, dite_true]
  have h3 := hex.choose_spec
  have h4 : hex.choose = c^[n+D] i - (k : ℤ)^n * (e / q) :=
    mul_left_cancel₀ hqz.ne' (h3.trans hy.symm)
  rw [h4]
  exact Int.modEq_iff_dvd.mpr ⟨-(e/q), by ring⟩

lemma auto_of_slow (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ)
    (ha : isAdmissible φ x) (hv : isPerronValue φ k) (h : finiteOdometerFactor k x)
    {H : ℤ → ℤ} (h0 : H 0 = 0) (hs : ∀ i, H (c i) = k * H i) {p q : ℕ} (hq : 0 < q)
    {a : ℕ → ℝ} (hF : ∀ s i, |(((q * c^[s] (i+1) - p * H (c^[s] (i+1))) -
      (q * c^[s] i - p * H (c^[s] i)) : ℤ) : ℝ)| ≤ a s)
    (hslow : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ s, a s ≤ C * r^s) : isAutomatic k x := by
  obtain ⟨π,hπ,_,he,_⟩ := id h
  obtain ⟨P,hP⟩ := linear_delay hk hc hp ha hπ he
  obtain ⟨B,hB⟩ := anchor_bounds hc hp ha 0
  simp only [Function.iterate_zero, id] at hB
  let r : ℝ := (3/2 : ℝ)^(((P+1 : ℕ) : ℝ)⁻¹)
  have hr : r^(P+1) = 3/2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨C,hC,hslow⟩ := hslow r hr1
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1/(B*C+1) by positivity)
    (show (3/4 : ℝ) < 1 by norm_num)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : (B : ℝ) * a ((P+1)*n) < (k : ℝ)^n := by
    have h1 := hslow ((P+1)*n)
    rw [pow_mul, hr] at h1
    rw [lt_div_iff₀ (by positivity)] at hn
    calc (B : ℝ) * a ((P+1)*n) ≤ B * (C * (3/2)^n) := by gcongr
      _ = B * C * ((3/4)^n * 2^n) := by rw [← mul_pow]; norm_num; ring
      _ ≤ ((3/4)^n * (B*C+1)) * 2^n := by
          have : (0 : ℝ) < (3/4)^n * 2^n := by positivity
          linarith
      _ < 1 * 2^n := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  let f : ℤ → ℤ := fun i => q * c^[(P+1)*n] i - p * H (c^[(P+1)*n] i)
  have hd : ∀ i, Anchor x i → (k : ℤ)^n ∣ f i := by
    intro i hi
    apply dvd_sub
    · apply Dvd.dvd.mul_left
      rw [show (P+1)*n = P*n+n by ring, Function.iterate_add_apply]
      exact hP n _ (hc.anchor hi n)
    · apply Dvd.dvd.mul_left
      rw [scale_iter hs]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.le_mul_of_pos_left n (by omega))) _
  have hf : ∀ i j : ℤ, Anchor x i → Anchor x j → i ≤ j → j-i ≤ B → f i = f j := by
    intro i j hi hj hij hb
    have h1 := inc_bound (G := f) (hF ((P+1)*n)) hij
    have h2 : |((f j - f i : ℤ) : ℝ)| < (k : ℝ)^n := by
      refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ hsmall)
      have : 0 ≤ a ((P+1)*n) := (abs_nonneg _).trans (hF _ 0)
      gcongr
      exact_mod_cast hb
    have h3 := Int.eq_zero_of_abs_lt_dvd (dvd_sub (hd j hj) (hd i hi)) (by exact_mod_cast h2)
    linarith
  have hf0 : f 0 = 0 := by simp [f, Function.iterate_fixed hc.1, h0]
  apply auto_of_zero hk hc hp ha hv h hs hq (D := (P+1)*n)
  intro i hi
  change f i = 0
  rw [← hf0]
  rcases le_total i 0 with hi0|hi0
  · exact anchor_chain B hB f hf hi (anchor_zero x) hi0
  · exact (anchor_chain B hB f hf (anchor_zero x) hi hi0).symm

lemma cut_loc (hc : Cuts φ x c) {i j : ℤ} (h : x i = x j) : c (i+1) - c i = c (j+1) - c j ∧
    ∀ t : ℤ, 0 ≤ t → t < c (i+1) - c i → x (c i + t) = x (c j + t) := by
  have h1 := hc.2.2 i
  have h2 := hc.2.2 j
  rw [← h] at h2
  refine ⟨by have := h1.1; have := h2.1; omega,fun t ht ht' => ?_⟩
  have := h1.agree h2 (c i + t) (by omega) (by omega)
  rw [← this]
  congr 1
  ring

lemma words_recur (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x) (N : ℕ) :
    ∃ R : ℕ, ∀ i j : ℤ, ∃ t : ℤ, 0 ≤ t ∧ t ≤ R ∧
      ∀ n : ℤ, 0 ≤ n → n < N → x (j+t+n) = x (i+n) := by
  classical
  let o : (Fin N → Fin m) → ℤ := fun f =>
    if e : ∃ i : ℤ, ∀ n : Fin N, x (i+n.val) = f n then e.choose else 0
  have ho : ∀ i : ℤ, ∀ n : Fin N, x (o (fun n => x (i+n.val)) + n.val) = x (i+n.val) := by
    intro i
    have e : ∃ i' : ℤ, ∀ n : Fin N, x (i'+n.val) = x (i+n.val) := ⟨i,fun _ => rfl⟩
    simp only [o, e, dite_true]
    exact e.choose_spec
  let R' := (Finset.univ.sup fun f => (o f).natAbs) + N
  have hR : ∀ f, (o f).natAbs + N ≤ R' := fun f =>
    Nat.add_le_add_right (Finset.le_sup (f := fun f => (o f).natAbs) (Finset.mem_univ f)) N
  obtain ⟨L,hL⟩ := frequent hc hp ha R'
  refine ⟨2*L+2*R',fun i j => ?_⟩
  obtain ⟨d,hd,hd',he⟩ := hL (j+L+R')
  let f : Fin N → Fin m := fun n => x (i+n.val)
  have hf := hR f
  refine ⟨L+R'+d+o f,by omega,by push_cast; omega,fun n hn hn' => ?_⟩
  have h1 := ho i ⟨n.toNat,by omega⟩
  have h2 : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  simp only [h2] at h1
  rw [← h1, ← he (o f + n) (by omega) (by omega)]
  congr 1
  ring

lemma prefix_bound (hc : Cuts φ x c) {F : ℤ → ℤ} {a : ℕ → ℝ} {K : ℕ}
    (hK : ∀ b, (φ b).length ≤ K)
    (hF : ∀ s i, |((F (c^[s] (i+1)) - F (c^[s] i) : ℤ) : ℝ)| ≤ a s) (s : ℕ) :
    ∀ u t : ℤ, c^[s] u ≤ t → t < c^[s] (u+1) →
      |((F t - F (c^[s] u) : ℤ) : ℝ)| ≤ K * ∑ j ∈ Finset.range s, a j := by
  induction s with
  | zero =>
    intro u t h1 h2
    simp only [Function.iterate_zero, id] at h1 h2 ⊢
    obtain rfl : t = u := by omega
    simp
  | succ s ih =>
    intro u t h1 h2
    rw [Function.iterate_succ_apply] at h1 h2 ⊢
    obtain ⟨u',h3,h4⟩ := locate (hc.2.1.iterate s) (Function.iterate_fixed hc.1 _) t
    have h5 : c u < u'+1 := (hc.2.1.iterate s).lt_iff_lt.mp (lt_of_le_of_lt h1 h4)
    have h6 : u' < c (u+1) := (hc.2.1.iterate s).lt_iff_lt.mp (lt_of_le_of_lt h3 h2)
    have h7 := (hc.2.2 u).1
    have h8 := hK (x u)
    have h9 := inc_bound (G := fun i => F (c^[s] i)) (hF s) (show c u ≤ u' by omega)
    have h10 : ((u' - c u : ℤ) : ℝ) ≤ K := by exact_mod_cast (show u' - c u ≤ K by omega)
    have ha0 : 0 ≤ a s := (abs_nonneg _).trans (hF s 0)
    have e : ((F t - F (c^[s] (c u)) : ℤ) : ℝ) =
        ((F t - F (c^[s] u') : ℤ) : ℝ) + ((F (c^[s] u') - F (c^[s] (c u)) : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, Finset.sum_range_succ, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (ih u' t h3 h4)
      (h9.trans (mul_le_mul_of_nonneg_right h10 ha0)))

lemma few_tiles (hk : 0 < k) {c : ℤ → ℤ} {H : ℤ → ℤ} {v : Fin m → ℤ} {V : ℕ}
    (hv0 : ∀ b, 0 < v b) (hV : ∀ b, v b ≤ V) (hH : ∀ i, H (i+1) = H i + v (x i))
    (hs : ∀ i, H (c i) = k * H i) {R s : ℕ} {i j u w : ℤ} (hij : i ≤ j)
    (hR : j-i ≤ R * (k : ℤ)^s) (hu' : i < c^[s] (u+1)) (hw : c^[s] w ≤ j) :
    w - u ≤ V*R+1 := by
  have hHm : StrictMono H := strictMono_int_of_lt_succ fun i => by
    rw [hH]; have := hv0 (x i); omega
  have hHV : ∀ i j : ℤ, i ≤ j → H j - H i ≤ V * (j-i) := by
    intro i j hij
    induction j, hij using Int.leInduction with
    | base => simp
    | succ j hj ih => rw [hH, show (V : ℤ)*(j+1-i) = V*(j-i)+V by ring]; have := hV (x j); omega
  have hkp : (0 : ℤ) < (k : ℤ)^s := by positivity
  by_contra! hh
  have a1 : u+1 ≤ w := by
    have : (0 : ℤ) ≤ V*R := by positivity
    omega
  have a2 := gap hHm a1
  have a3 : (k : ℤ)^s * H w - (k : ℤ)^s * H (u+1) ≤ V * (j-i) := by
    rw [← scale_iter hs, ← scale_iter hs]
    have b1 := hHm.monotone hw
    have b2 := hHm.monotone hu'.le
    have b3 := hHV i j hij
    linarith
  have a4 : (V : ℤ)*(j-i) ≤ V*(R*(k : ℤ)^s) := mul_le_mul_of_nonneg_left hR (by positivity)
  have a5 : (k : ℤ)^s * (V*R+1) ≤ (k : ℤ)^s * (H w - H (u+1)) :=
    mul_le_mul_of_nonneg_left (by omega) hkp.le
  nlinarith

lemma sum_levels {a : ℕ → ℝ} {C ρ : ℝ} {s0 : ℕ} (hone : ∀ s, 1 ≤ a s) (hC : 0 < C) (hρ : 1 < ρ)
    (hgrow : ∀ s, s0 ≤ s → ∀ g, ρ^g * a s ≤ C * a (s+g)) :
    ∃ D : ℝ, 0 < D ∧ ∀ s, s0 ≤ s → ∑ j ∈ Finset.range s, a j ≤ D * a s := by
  have h0 : ∀ s, 0 ≤ a s := fun s => zero_le_one.trans (hone s)
  have hρ1 : 0 < ρ - 1 := by linarith
  let S0 : ℝ := ∑ j ∈ Finset.range s0, a j
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => h0 _
  refine ⟨S0 + C/(ρ-1),by positivity,fun s hs => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Finset.sum_range_add]
  have h1 := fast_sum hC hρ (fun j => a (s0+j))
    (fun s g => by have := hgrow (s0+s) (by omega) g; rwa [add_assoc] at this)
    (fun _ => h0 _) n
  have h2 : S0 ≤ S0 * a (s0+n) := le_mul_of_one_le_right hS0 (hone _)
  rw [add_mul]
  exact add_le_add h2 h1

lemma upper_core (hk : 0 < k) (hc : Cuts φ x c) {F H : ℤ → ℤ} {v : Fin m → ℤ} {V : ℕ}
    {a : ℕ → ℝ} {C ρ : ℝ} {s0 : ℕ}
    (hv0 : ∀ b, 0 < v b) (hV : ∀ b, v b ≤ V) (hH : ∀ i, H (i+1) = H i + v (x i))
    (hs : ∀ i, H (c i) = k * H i)
    (hF : ∀ s i, |((F (c^[s] (i+1)) - F (c^[s] i) : ℤ) : ℝ)| ≤ a s)
    (hone : ∀ s, 1 ≤ a s) (hC : 0 < C) (hρ : 1 < ρ)
    (hgrow : ∀ s, s0 ≤ s → ∀ g, ρ^g * a s ≤ C * a (s+g)) (R : ℕ) :
    ∃ C' : ℝ, ∃ s1 : ℕ, 0 < C' ∧ ∀ s, s1 ≤ s → ∀ i j : ℤ, |j-i| ≤ R * (k : ℤ)^s →
      |((F j - F i : ℤ) : ℝ)| ≤ C' * a s := by
  obtain ⟨K,hK⟩ : ∃ K : ℕ, ∀ b, (φ b).length ≤ K :=
    ⟨Finset.univ.sup fun b => (φ b).length,
      fun b => Finset.le_sup (f := fun b => (φ b).length) (Finset.mem_univ b)⟩
  obtain ⟨D,hD,hsum⟩ := sum_levels hone hC hρ hgrow
  have hmain : ∀ s : ℕ, s0 ≤ s → ∀ i j : ℤ, i ≤ j → j-i ≤ R * (k : ℤ)^s →
      |((F j - F i : ℤ) : ℝ)| ≤ (V*R+1+2*(K*D)) * a s := by
    intro s hs' i j hij hR
    obtain ⟨u,hu,hu'⟩ := locate (hc.2.1.iterate s) (Function.iterate_fixed hc.1 _) i
    obtain ⟨w,hw,hw'⟩ := locate (hc.2.1.iterate s) (Function.iterate_fixed hc.1 _) j
    have h1 := prefix_bound hc hK hF s u i hu hu'
    have h2 := prefix_bound hc hK hF s w j hw hw'
    have h3 : (K : ℝ) * ∑ j ∈ Finset.range s, a j ≤ K * D * a s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsum s hs') (by positivity)
    have huw : u ≤ w := by
      have := (hc.2.1.iterate s).lt_iff_lt.mp (lt_of_le_of_lt (hu.trans hij) hw')
      omega
    have h4 := few_tiles hk hv0 hV hH hs hij hR hu' hw
    have h5 := inc_bound (G := fun i => F (c^[s] i)) (hF s) huw
    have h6 : ((w - u : ℤ) : ℝ) ≤ V*R+1 := by exact_mod_cast h4
    have h7 : ((w-u : ℤ) : ℝ) * a s ≤ (V*R+1) * a s :=
      mul_le_mul_of_nonneg_right h6 (zero_le_one.trans (hone s))
    have e : ((F j - F i : ℤ) : ℝ) = (((F j - F (c^[s] w) : ℤ) : ℝ) +
        ((F (c^[s] w) - F (c^[s] u) : ℤ) : ℝ)) + (-((F i - F (c^[s] u) : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e]
    have t1 := abs_add_le (((F j - F (c^[s] w) : ℤ) : ℝ) +
        ((F (c^[s] w) - F (c^[s] u) : ℤ) : ℝ)) (-((F i - F (c^[s] u) : ℤ) : ℝ))
    have t2 := abs_add_le ((F j - F (c^[s] w) : ℤ) : ℝ) ((F (c^[s] w) - F (c^[s] u) : ℤ) : ℝ)
    rw [abs_neg] at t1
    have h8 := h5.trans h7
    calc _ ≤ _ := t1
      _ ≤ (K * D * a s + (V*R+1) * a s) + K * D * a s :=
        add_le_add (t2.trans (add_le_add (h2.trans h3) h8)) (h1.trans h3)
      _ = _ := by ring
  refine ⟨V*R+1+2*(K*D),s0,by positivity,fun s hs' i j hij => ?_⟩
  rcases le_total i j with h1|h1
  · exact hmain s hs' i j h1 ((le_abs_self _).trans hij)
  · have h2 := hmain s hs' j i h1 (by rw [abs_sub_comm] at hij; exact (le_abs_self _).trans hij)
    rw [← abs_neg, ← Int.cast_neg, neg_sub] at h2
    exact h2

theorem exists_drift {c : ℤ → ℤ} (hk : 2 ≤ k) (hc : Cuts φ x c) (hp : isPrimitive φ) (ha : isAdmissible φ x)
    (hv : isPerronValue φ k) (hi : (orbitClosure x).Infinite) (h : finiteOdometerFactor k x)
    (hna : ¬ isAutomatic k x) : ∃ (H : ℤ → ℤ) (a : ℕ → ℝ) (p q V : ℕ), Drift k x c H a p q V := by
  obtain ⟨v,r,hv0,hr0,hvl,hrr⟩ := eigen hp hv (x 0)
  obtain ⟨H,hH0,hH⟩ := primitive_sum (fun i => v (x i))
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨x 0,Finset.mem_univ _⟩
  have hp1 : 0 < ∑ b, r b := Finset.sum_pos (fun b _ => hr0 b) hne
  have hq1 : 0 < ∑ b, r b * v b := Finset.sum_pos (fun b _ => mul_pos (hr0 b) (hv0 b)) hne
  obtain ⟨p,hpe⟩ := Int.eq_ofNat_of_zero_le hp1.le
  obtain ⟨q,hqe⟩ := Int.eq_ofNat_of_zero_le hq1.le
  obtain ⟨V,hVe⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun b _ => (hv0 b).le :
    0 ≤ ∑ b, v b)
  have hV : ∀ b, v b ≤ V := fun b => by
    rw [← hVe]
    exact Finset.single_le_sum (fun b _ => (hv0 b).le) (Finset.mem_univ b)
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  let g : Fin m → ℤ := fun b => q - p * v b
  have hg0 : ∑ b, r b * g b = 0 := by
    have : ∑ b, r b * g b = q * ∑ b, r b - p * ∑ b, r b * v b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by unfold g; ring
    rw [this, hpe, hqe]
    ring
  have hs : ∀ i, H (c i) = k * H i := by
    have hstep : ∀ i, H (c (i+1)) - k * H (i+1) = H (c i) - k * H i := by
      intro i
      rw [tile_sum hH (hc.2.2 i), hvl, hH]
      ring
    intro i
    have : H (c i) - k * H i = 0 := by
      induction i using Int.induction_on with
      | zero => simp [hc.1, hH0]
      | succ n ih => rw [hstep, ih]
      | pred n ih => rw [← ih, ← hstep, sub_add_cancel]
    linarith
  let F : ℤ → ℤ := fun i => q * i - p * H i
  have hF1 : ∀ i, F (i+1) = F i + g (x i) := fun i => by
    unfold F g
    rw [hH]
    ring
  have hFs : ∀ s i, F (c^[s] (i+1)) - F (c^[s] i) = Gam φ g s (x i) := fun s i => by
    rw [tile_sum hF1 (hc.tile s i)]
    unfold Gam
    ring
  let a : ℕ → ℝ := fun s => ‖Vec φ g s‖
  have hFa : ∀ s i, |((F (c^[s] (i+1)) - F (c^[s] i) : ℤ) : ℝ)| ≤ a s := fun s i => by
    rw [hFs]
    exact vec_le φ g s _
  have hfast : Fast (Vec φ g) := (growth φ g).resolve_left fun hsl =>
    hna (auto_of_slow hk hc hp ha hv h hH0 hs hq0 hFa hsl)
  have hone : ∀ s, 1 ≤ a s := by
    intro s
    by_contra! hlt
    apply hna
    apply auto_of_zero hk hc hp ha hv h hs hq0 (D := s) (p := p)
    intro i han
    clear han
    have hstep : ∀ i, F (c^[s] (i+1)) = F (c^[s] i) := by
      intro i
      have h1 := lt_of_le_of_lt (hFa s i) hlt
      have h2 : |F (c^[s] (i+1)) - F (c^[s] i)| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.mp h2
      linarith
    change F (c^[s] i) = 0
    induction i using Int.induction_on with
    | zero => simp [Function.iterate_fixed hc.1, F, hH0]
    | succ n ih => rw [hstep, ih]
    | pred n ih => rw [← ih, ← hstep, sub_add_cancel]
  obtain ⟨C,ρ,s0,hC,hρ,_,hgrow⟩ := hfast
  have hug := ug_core hk hp hv0 hr0 hvl hrr hg0
  refine ⟨H,a,p,q,V,⟨hp0,hq0,hc.1,hc.2.1,⟨v,fun b => ⟨hv0 b,hV b⟩,hH⟩,hs,
    fun i j => cut_loc hc,words_recur hc hp ha,?_,?_,hone,?_,?_⟩⟩
  · exact upper_core (by omega) hc hv0 hV hH hs hFa hone hC hρ hgrow
  · -- attain
    intro s
    obtain ⟨b,hb⟩ := vec_attain φ g (x 0) s
    obtain ⟨i,rfl⟩ := all_letters hc hp b
    refine ⟨i,?_⟩
    rw [← hFs] at hb
    exact hb
  · -- lg
    intro A
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|A| * C) hρ
    refine ⟨n,s0,fun s hs' => ?_⟩
    have h1 := hgrow s hs' n
    have h2 : 0 ≤ a s := norm_nonneg _
    have h3 : |A| * C * a s ≤ C * a (s+n) := (mul_le_mul_of_nonneg_right hn.le h2).trans h1
    have h4 : |A| * a s ≤ a (s+n) := by
      apply le_of_mul_le_mul_left _ hC
      linarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) h2).trans h4
  · -- ug
    obtain ⟨C1,θ,h1,h2,h3,h4⟩ := hug
    refine ⟨C1,θ,h1,h2,h3,fun s t => ?_⟩
    obtain ⟨b,hb⟩ := vec_attain φ g (x 0) (s+t)
    change ‖Vec φ g (s+t)‖ ≤ _
    rw [hb]
    exact h4 s t _ (norm_nonneg _) (vec_le φ g s) b

end Assembly

end KM

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13134.main := by
  intro m k hk φ x hp hf ha hv hi
  obtain ⟨c,hc⟩ := KM.cuts_of_fixed hf
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact KM.forward hk hp hf ha hi h
  · by_contra hna
    obtain ⟨H,a,p,q,V,D⟩ := KM.exists_drift hk hc hp ha hv hi h hna
    exact KM.no_phase hk D (KM.phase_windows h)
