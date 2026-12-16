import OMAStatements.S_oeis_a309370

namespace Pack
open OMA.S_oeis_a309370
structure W (F : Type) where
  a : F
  b : F
variable {F : Type} [Field F]
instance : Zero (W F) := ⟨⟨0,0⟩⟩
instance : Add (W F) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b+x.a*y.a⟩⟩
@[simp] lemma az : (0 : W F).a = 0 := rfl
@[simp] lemma bz : (0 : W F).b = 0 := rfl
@[simp] lemma aa (x y : W F) : (x+y).a = x.a+y.a := rfl
@[simp] lemma ba (x y : W F) : (x+y).b = x.b+y.b+x.a*y.a := rfl
lemma ext {x y : W F} (h : x.a = y.a) (h' : x.b = y.b) : x = y := by cases x; cases y; congr
instance : AddCommMonoid (W F) where
  add_assoc x y z := by apply ext <;> simp <;> ring
  zero_add x := by apply ext <;> simp
  add_zero x := by apply ext <;> simp
  add_comm x y := by apply ext <;> simp <;> ring
  nsmul := nsmulRec

def limb (e : F) (x : Fin 4) : W F :=
  ⟨(if x.val % 2 = 1 then e else 0), (if x.val ≥ 2 then e^2 else 0)⟩
variable [CharP F 2]
lemma dup (r : F) : r+r=0 := by rw [←two_mul,show (2:F)=0 by simpa using CharP.cast_eq_zero F 2,zero_mul]
lemma limb_add (e : F) (x y : Fin 4) : limb e (x+y) = limb e x + limb e y := by
  fin_cases x <;> fin_cases y <;> apply ext <;> norm_num [limb, Fin.add_def, dup, ←sq]

def Strong {G D : Type} [Add G] (f : D → G) : Prop :=
  ∀ a b c d, f a + f b = f c + f d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

lemma seeds {I : Type} [Fintype I] [Nonempty I] : ∃ (D : Type) (_ : Fintype D) (f : D → (I → Fin 4)), Fintype.card D = 2 ^ Fintype.card I ∧ Strong f := by
  classical
  let F := GaloisField 2 (Fintype.card I)
  letI := Fintype.ofFinite F
  have hn := Fintype.card_ne_zero (α := I)
  let B : Module.Basis I (ZMod 2) F := (Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 hn)).reindex (Fintype.equivFin I).symm
  let H (v : I → Fin 4) := ∑ i, limb (B i) (v i)
  have hadd (x y : I → Fin 4) : H (x+y) = H x + H y := by simp [H, limb_add, Finset.sum_add_distrib]
  let fst : W F →+ F := ⟨⟨W.a,rfl⟩,fun _ _ => rfl⟩
  have hs (x : F) : ∃ v, (H v).a = x := by
    use fun i => if B.repr x i = 0 then (0 : Fin 4) else 1
    change fst (∑ _, _) = _
    rw [map_sum]
    refine Eq.trans ?_ (B.sum_repr x)
    apply Finset.sum_congr rfl
    intro i _
    rcases (show ∀ r : ZMod 2, r=0 ∨ r=1 by decide) (B.repr x i) with hr | hr <;> simp [hr, fst, limb]
  have sur (x : F) : ∃ v, H v = ⟨x,0⟩ := by
    obtain ⟨u,hu⟩ := hs x
    have hi : Function.Injective (fun z:F => z*z) := by
      intro a b h
      have hh : (a-b)*(a+b)=0 := by linear_combination h
      rcases mul_eq_zero.mp hh with h' | h'
      · exact sub_eq_zero.mp h'
      · have := dup b; linear_combination h'-this
    obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hi) (H u).b
    obtain ⟨v,hv⟩ := hs y
    refine ⟨u+(v+v), ?_⟩
    apply ext <;> simp [hadd, hv, dup, hy, hu]
  choose f hf using sur
  refine ⟨F, inferInstance, f, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card, F] using GaloisField.card 2 _ hn
  intro a b c d h
  have hw := congrArg H h
  rw [hadd,hadd,hf,hf,hf,hf] at hw
  have hs' : a+b=c+d := congrArg W.a hw
  have hp : a*b=c*d := by simpa using congrArg W.b hw
  have hz : (a-c)*(a-d)=0 := by linear_combination a * hs' - hp
  rcases mul_eq_zero.mp hz with h' | h'
  · exact Or.inl ⟨sub_eq_zero.mp h', by linear_combination hs' - h'⟩
  · exact Or.inr ⟨sub_eq_zero.mp h', by linear_combination hs' - h'⟩

abbrev T := Fin 12
lemma prune {G D : Type} [AddCommGroup G] [Fintype G] [Fintype D] (f : D → G) (hf : Strong f)
    (R : T → T → Finset (G × G)) {K L : ℕ} (hK : ∀ i j, (R i j).card ≤ K) (hL : 144*K ≤ Fintype.card G * L) :
    ∃ t : G, ∃ s : Finset D, Fintype.card D ≤ s.card + L ∧ ∀ d ∈ s, ∀ e ∈ s, ∀ i j, (f d+t, f e+t) ∈ R i j → d=e := by
  classical
  let Bad (p : D × G) := ∃ e, p.1 ≠ e ∧ ∃ i j, (f p.1+p.2, f e+p.2) ∈ R i j
  let A := Finset.univ.filter Bad
  have spec (p : A) : Bad p := (Finset.mem_filter.mp p.2).2
  choose e hn i j hR using spec
  let F (p : A) : Σ ij : T × T, R ij.1 ij.2 := ⟨(i p, j p), (f p.val.1+p.val.2, f (e p)+p.val.2), hR p⟩
  have inj : Function.Injective F := by
    intro p q h
    have heq := congrArg (fun w : Σ ij : T × T, R ij.1 ij.2 => w.2.val) h
    have hx : f p.val.1 + p.val.2 = f q.val.1 + q.val.2 := congrArg Prod.fst heq
    have hy : f (e p) + p.val.2 = f (e q) + q.val.2 := congrArg Prod.snd heq
    have he : f p.val.1 + f (e q) = f q.val.1 + f (e p) := by linear_combination (norm := abel) hx-hy
    rcases hf _ _ _ _ he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply Subtype.ext
      apply Prod.ext h1
      rw [h1] at hx
      exact add_left_cancel hx
    · exact (hn p h1).elim
  have hA : A.card ≤ 144*K := calc
    A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ ≤ _ := Fintype.card_le_of_injective F inj
    _ = ∑ ij : T × T, (R ij.1 ij.2).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ _ : T × T, K := Finset.sum_le_sum fun ij _ => hK ij.1 ij.2
    _ = _ := by simp
  obtain ⟨t,_,ht⟩ := Finset.exists_card_fiber_le_of_card_le_mul (s := A) (t := Finset.univ) (f := Prod.snd) Finset.univ_nonempty (by simpa using hA.trans hL)
  let s := Finset.univ.filter (fun d : D => Bad (d,t))
  have hs : s.card ≤ L := le_trans (Finset.card_le_card_of_injOn (fun d => (d,t)) (by
    intro d hd; simp [A, (Finset.mem_filter.mp hd).2]) (by intro d _ e _ he; exact congrArg Prod.fst he)) ht
  refine ⟨t,Finset.univ \ s, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]; omega
  · intro d hd e he i j h
    by_contra hne
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hne,i,j,h⟩)

def Word {D C : Type} (w : D → C → Fin 2) := ∀ a b c d, (∀ i, (w a i).val + (w b i).val = (w c i).val + (w d i).val) → (a=c ∧ b=d) ∨ (a=d ∧ b=c)
def num : T → ℕ := ![0,1,6,10,13,15,19,20,23,25,26,28]
def bit (n i : ℕ) : Fin 2 := ⟨n / 2^i % 2, Nat.mod_lt _ (by decide)⟩
def tag (a : T) (i : Fin 5) := bit (num a) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma tag_sidon : Word tag := by unfold Word; decide

def par (x : ℕ) := (x % 2 + x/2 % 2 + x/4 % 2 + x/8 % 2) % 2
def xt (x : ℕ) := (2*x % 16) ^^^ (if 8 ≤ x then 3 else 0)
def shift (a : T) (c : Fin 15) : Fin 4 := Fin.ofNat 4 (par ((c.val+1) &&& a.val) + 2*(par ((c.val+1) &&& xt a.val)))
def compat (s t x y : Fin 4) : Prop := ∀ i : Fin 2, (bit (x+s).val i).val + (bit (y+t).val i).val = (bit (y+s).val i).val + (bit (x+t).val i).val
instance (s t x y : Fin 4) : Decidable (compat s t x y) := inferInstanceAs (Decidable (∀ _, _))
def coll (s t : Fin 4) := Fintype.card {p : Fin 4 × Fin 4 // compat s t p.1 p.2}
def cap := 16^3 * 8^4 * 6^8
lemma coll_eval : ∀ s t, coll s t = (if s=t then 16 else if s.val%2=t.val%2 then 8 else 6) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma bound : ∀ a b : T, a ≠ b → ∏ i, coll (shift a i) (shift b i) ≤ cap := by
  simp only [coll_eval]
  decide
abbrev I (k : ℕ) := Fin k × Fin 15
abbrev G (k : ℕ) := I k → Fin 4
abbrev J (k : ℕ) := Fin 5 ⊕ (I k × Fin 2)
def R (k : ℕ) (a b : T) : Finset (G k × G k) := Finset.univ.filter fun p => a ≠ b ∧ ∀ i, compat (shift a i.2) (shift b i.2) (p.1 i) (p.2 i)
lemma cardR (k : ℕ) (a b : T) : (R k a b).card ≤ cap^k := by
  classical
  by_cases h : a = b
  · simp [R,h]
  let F (p : R k a b) (i : I k) : {q : Fin 4 × Fin 4 // compat (shift a i.2) (shift b i.2) q.1 q.2} := ⟨(p.val.1 i,p.val.2 i), (Finset.mem_filter.mp p.2).2.2 i⟩
  have hin : Function.Injective F := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · exact congrArg (fun r => Prod.fst (Subtype.val r)) (congrFun h i)
    · exact congrArg (fun r => Prod.snd (Subtype.val r)) (congrFun h i)
  have hh := Fintype.card_le_of_injective F hin
  rw [Fintype.card_coe,Fintype.card_pi] at hh
  change _ ≤ ∏ i : I k, coll (shift a i.2) (shift b i.2) at hh
  rw [Fintype.prod_prod_type] at hh
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh.trans (Nat.pow_le_pow_left (bound a b h) _)
lemma enough (k : ℕ) (hk : 100 ≤ k) : 144*cap^k ≤ Fintype.card (G k) * 2^(15*k-5) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : 32*(144*cap^(100+l)) ≤ (8^15)^(100+l) := by
    rw [pow_add, pow_add, ←mul_assoc, ←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : cap ≤ 8^15) _)
  have he : 32*(Fintype.card (G (100+l)) * 2^(15*(100+l)-5)) = (8^15)^(100+l) := by
    rw [Fintype.card_fun]; simp only [Fintype.card_prod,Fintype.card_fin]
    change 2^5*((2^2)^(_*15)*2^_) = ((2^3)^15)^_
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; omega
  omega
lemma decode : ∀ x y z w : Fin 4, (∀ i : Fin 2, (bit x.val i).val + (bit y.val i).val = (bit z.val i).val + (bit w.val i).val) → x+y=z+w := by decide
def enc {D : Type} {k} (f : D → G k) (p : T × D) : J k → Fin 2 := Sum.elim (tag p.1) fun ij => bit ((f p.2 ij.1) + shift p.1 ij.1.2).val ij.2
lemma combine {D : Type} {k} (f : D → G k) (hf : Strong f)
    (clean : ∀ d e i j, i ≠ j → (∀ z : I k, compat (shift i z.2) (shift j z.2) (f d z) (f e z)) → d=e) : Word (enc f) := by
  let E := enc f
  have ord (a b : T) (d e u v : D) (h : ∀ i : J k, (E (a,d) i).val + (E (b,e) i).val = (E (a,u) i).val + (E (b,v) i).val) :
      ((a,d)=(a,u) ∧ (b,e)=(b,v)) ∨ ((a,d)=(b,v) ∧ (b,e)=(a,u)) := by
    have eq : f d + f e = f u + f v := by
      funext i
      have hi := decode (f d i + shift a i.2) (f e i + shift b i.2) (f u i + shift a i.2) (f v i + shift b i.2) (fun j => h (Sum.inr (i,j)))
      change f d i + f e i = f u i + f v i
      linear_combination (norm := abel) hi
    rcases hf _ _ _ _ eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
    · by_cases hab : a=b
      · simp [hab]
      · have he := clean d e a b hab (fun z j => h (Sum.inr (z,j)))
        simp [he]
  rintro ⟨a,d⟩ ⟨b,e⟩ ⟨c,u⟩ ⟨g,v⟩ h
  rcases tag_sidon _ _ _ _ (fun i => h (Sum.inl i)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ord _ _ _ _ _ _ h
  · exact (ord _ _ _ _ _ _ (fun i => (h i).trans (Nat.add_comm _ _))).symm
lemma lower_word {D C : Type} [Fintype D] [Fintype C] (w : D → C → Fin 2) (hw : Word w) : Fintype.card D ≤ maxSidonSize (Fintype.card C) := by
  classical
  let g (d : D) (i : Fin (Fintype.card C)) := w d ((Fintype.equivFin C).symm i)
  have hg : Word g := by
    intro a b c d h
    exact hw _ _ _ _ (fun i => by simpa [g] using h ((Fintype.equivFin C) i))
  have inj : Function.Injective g := by
    intro a b h
    rcases hg a a b b (by simp [h]) with h | h <;> exact h.1
  let s := Finset.univ.image g
  have hs : IsSidon s := by
    intro x hx y hy z hz w hw h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hw
    rcases hg a b c d h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have hm : s ∈ (Finset.univ : Finset (Fin (Fintype.card C) → Fin 2)).powerset.filter IsSidon := by simp [hs]
  unfold maxSidonSize
  exact le_trans (by simp [s,Finset.card_image_of_injective _ inj] : Fintype.card D ≤ s.card) (Finset.le_sup (f := Finset.card) hm)

lemma lower (k : ℕ) (hk : 100 ≤ k) : 93 * 2^(15*k) ≤ 8 * maxSidonSize (5+30*k) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨D,inst,f,hD,hf⟩ := seeds (I := I k)
  letI := inst
  obtain ⟨t,s,hsize,hclean⟩ := prune f hf (R k) (cardR k) (enough k hk)
  let g (d : s) := f d.val + t
  have hstrong : Strong g := by
    intro x y z w eq
    have hh : f x + f y = f z + f w := by change f x+t+(f y+t) = f z+t+(f w+t) at eq; linear_combination (norm := abel) eq
    rcases hf _ _ _ _ hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hword := combine g hstrong (fun d e i j hne hh => Subtype.ext (hclean _ d.prop _ e.prop i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,hh⟩)))
  have ha := lower_word _ hword
  have hj : Fintype.card (J k) = 5+30*k := by simp [J,I]; omega
  rw [hj] at ha
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at ha
  have hI : Fintype.card (I k) = 15*k := by simp [I,Nat.mul_comm]
  rw [hD,hI] at hsize
  have he : 32 * 2^(15*k-5) = 2^(15*k) := by change 2^5*2^_= _; rw [←pow_add]; congr 1; omega
  omega
end Pack

open OMA.S_oeis_a309370

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309370.main) := by
  intro h
  have hz : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ ((n : ℝ) / 2 + 1) ≠ 0 :=
    Filter.Eventually.of_forall fun n => by positivity
  have htend : Filter.Tendsto (fun n : ℕ => (maxSidonSize n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2 + 1)) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hz).mp h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const (show (1:ℝ) < 101/100 by norm_num))
  let k := max N 100
  have hk : 100 ≤ k := le_max_right _ _
  have hk' : N ≤ k := le_max_left _ _
  have hn := hN (5+30*k) (by omega)
  have hu := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (((5+30*k : ℕ) : ℝ) / 2 + 1))).mp hn
  have hl : 93 * (2:ℝ)^(15*k) ≤ 8 * (maxSidonSize (5+30*k) : ℝ) := by exact_mod_cast Pack.lower k hk
  have hp : (2:ℝ)^((7:ℝ)/2) < 23/2 := by
    have hh : ((2:ℝ)^((7:ℝ)/2))^2 = 128 := by
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    nlinarith
  have he : (((5+30*k : ℕ) : ℝ) / 2 + 1) = ((15*k : ℕ) : ℝ) + 7/2 := by push_cast; ring
  rw [he,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_natCast] at hu
  have ht := mul_lt_mul_of_pos_left hp (by positivity : 0 < (2:ℝ)^(15*k))
  linarith
