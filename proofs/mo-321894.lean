import OMAStatements.S_mo_321894
open OMA.S_mo_321894 Function
namespace OMA.A

@[simp] lemma shgen (i : ℕ) : sh (σ i) = σ (i+1) := PresentedGroup.toGroup.of _
lemma adj (i : ℕ) : σ i * σ (i+1) * σ i = σ (i+1) * σ i * σ (i+1) := by
  have h : _ ∈ braidRels := Or.inl ⟨i,rfl⟩
  simpa only [map_mul, σ, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem h
lemma dist (i j : ℕ) (h : i+2 ≤ j) : Commute (σ i) (σ j) := by
  have hr : _ ∈ braidRels := Or.inr ⟨i,j,h,rfl⟩
  simpa only [Commute,SemiconjBy,map_mul, σ, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hr
lemma dist2 (b : BInf) : Commute (σ 0) (sh (sh b)) := by
  have h : b ∈ (Subgroup.centralizer ({σ 0} : Set BInf)).comap (sh.comp sh) := by
    apply PresentedGroup.generated_by
    intro i
    change sh (sh (σ i)) ∈ Subgroup.centralizer {σ 0}
    rw [shgen, shgen, Subgroup.mem_centralizer_singleton_iff]
    exact (dist 0 _ (by omega)).symm
  exact (Subgroup.mem_centralizer_singleton_iff.mp h).symm

lemma LDcore (s : BInf →* BInf) (g : BInf) (c : ∀ x, Commute g (s (s x))) (br : g * s g * g = s g * g * s g) (a b d : BInf) :
  let f (x y : BInf) := x * s y * g * (s x)⁻¹
  f a (f b d) = f (f a b) (f a d) := by
  dsimp only
  simp only [map_mul,map_inv,mul_inv_rev,inv_inv]
  calc
    _ = a * s b * s (s d) * s g * ((s (s b))⁻¹ * g) * (s a)⁻¹ := by group
    _ = a * s b * s (s d) * (s g * g * s g) * (s g)⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by rw [(c b).inv_right.symm.eq]; group
    _ = a * s b * (s (s d) * g) * s g * g * (s g)⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by rw [← br]; group
    _ = a * s b * g * s (s d) * s g * (g * (s (s a))⁻¹) * s (s a) * (s g)⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by rw [(c d).symm.eq]; group
    _ = _ := by rw [(c a).inv_right.eq]; group
lemma ldop (a b d : BInf) : shiftedConj a (shiftedConj b d) = shiftedConj (shiftedConj a b) (shiftedConj a d) := LDcore sh (σ 0) dist2 (by rw [shgen]; exact adj 0) a b d

def asc : ℕ → BInf
  | 0 => 1
  | n+1 => asc n * σ n
lemma asc_split (n : ℕ) : asc (n+1) = σ 0 * sh (asc n) := by
  induction n with
  | zero => simp [asc]
  | succ n ih => change asc (n+1)*_ = σ 0 * sh (asc n * σ n); rw [ih,map_mul,shgen,mul_assoc]
lemma farAsc (n j : ℕ) (h : n+1 ≤ j) : Commute (asc n) (σ j) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact (ih (by omega)).mul_left (dist n j (by omega))
lemma rot (n i : ℕ) (h : i<n) : asc (n+1) * σ i = σ (i+1) * asc (n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hi : i<n
    · change asc (n+1) * σ (n+1) * σ i = σ (i+1) * (asc (n+1) * σ (n+1))
      rw [mul_assoc, (dist i _ (by omega)).symm.eq, ← mul_assoc, ih hi, mul_assoc]
    · have : i = n := by omega
      subst i
      change asc n * σ n * σ (n+1) * σ n = σ (n+1) * (asc n * σ n * σ (n+1))
      calc
        _ = asc n * (σ n * σ (n+1) * σ n) := by group
        _ = asc n * σ (n+1) * (σ n * σ (n+1)) := by rw [adj]; group
        _ = _ := by rw [(farAsc n _ (by omega)).eq]; group
lemma rotAsc (m n : ℕ) (h : m≤n) : asc (n+1) * asc m = sh (asc m) * asc (n+1) := by
  induction m with
  | zero => simp [asc]
  | succ m ih => change asc (n+1) * (asc m*σ m) = sh (asc m*σ m)*_; rw [map_mul, shgen, ← mul_assoc, ih (by omega), mul_assoc, rot n m (by omega), ← mul_assoc]
lemma wrap (n : ℕ) : asc (n+1)^2 * σ n = σ 0 * asc (n+1)^2 := by
  let D := asc (n+1)
  have h : D * asc n = sh (asc n) * D := rotAsc n n le_rfl
  have h' : D * (asc n)⁻¹ = (sh (asc n))⁻¹ * D := by calc
    _ = (sh (asc n))⁻¹ * (sh (asc n)*D) * (asc n)⁻¹ := by group
    _ = _ := by rw [← h]; group
  have a : σ n = (asc n)⁻¹ * D := by simp [D,asc]
  have b : D * (sh (asc n))⁻¹ = σ 0 := by rw [show D = _ from asc_split n]; group
  change D^2*_ = _*D^2
  rw [a,pow_two, mul_assoc D D, ← mul_assoc D (asc n)⁻¹, h', ← mul_assoc, ← mul_assoc, b, mul_assoc]

def low (n : ℕ) := Subgroup.closure (σ '' Set.Iic n)
lemma lowMono {m n : ℕ} (hm : m ≤ n) : low m ≤ low n := Subgroup.closure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hm))
lemma bounded (b : BInf) : ∃ n, b ∈ low n := by
  have hb : b ∈ Subgroup.closure (Set.range σ) := by rw [show Subgroup.closure (Set.range σ) = ⊤ from PresentedGroup.closure_range_of braidRels]; trivial
  induction hb using Subgroup.closure_induction_left with
  | one => exact ⟨0,Subgroup.one_mem _⟩
  | mul_left g hg b _ ih =>
    obtain ⟨i,rfl⟩ := hg
    obtain ⟨n,hn⟩ := ih
    exact ⟨max i n, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i,le_max_left i n,rfl⟩) (lowMono (le_max_right i n) hn)⟩
  | inv_mul_cancel g hg b _ ih =>
    obtain ⟨i,rfl⟩ := hg
    obtain ⟨n,hn⟩ := ih
    exact ⟨max i n, Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i,le_max_left i n,rfl⟩)) (lowMono (le_max_right i n) hn)⟩
lemma localShift (x : BInf) : ∃ g : BInf, sh x = g*x*g⁻¹ := by
  obtain ⟨n,hn⟩ := bounded x
  let D := asc (n+2)
  refine ⟨D, ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    have h := rot (n+1) i (by change i≤n at hi; omega)
    rw [shgen]; change D * σ i = σ (i+1) * D at h
    rw [h]; group
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]; group
  | inv x _ hx => rw [map_inv,hx]; group

lemma shEq {G : Type} [Group G] (q : BInf →* G) (a b : BInf) : q (sh a) = q (sh b) ↔ q a = q b := by
  obtain ⟨g,h⟩ := localShift (a⁻¹*b)
  have he := congrArg q h
  simp only [map_mul,map_inv] at he
  constructor
  · intro hh
    rw [hh, inv_mul_cancel] at he
    have h' : (q a)⁻¹ * q b = 1 := by calc
      _ = (q g)⁻¹ * (q g * ((q a)⁻¹ * q b) * (q g)⁻¹) * q g := by group
      _ = _ := by rw [← he]; group
    exact inv_mul_eq_one.mp h'
  · intro hh
    exact inv_mul_eq_one.mp (by simpa [hh] using he)

def Pos := Submonoid.closure (Set.range σ)
lemma pgen (i : ℕ) : σ i ∈ Pos := Submonoid.subset_closure ⟨i,rfl⟩
lemma ascPos (n : ℕ) : asc n ∈ Pos ∧ sh (asc n) ∈ Pos := by
  induction n with
  | zero => simp only [asc,map_one]; exact ⟨Pos.one_mem,Pos.one_mem⟩
  | succ n ih => rw [asc,map_mul,shgen]; exact ⟨Pos.mul_mem ih.1 (pgen _),Pos.mul_mem ih.2 (pgen _)⟩
lemma rotpow (n i : ℕ) (hi : i≤n) : asc (n+1)^i * σ 0 = σ i * asc (n+1)^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ih (by omega), ← mul_assoc, rot n i (by omega), mul_assoc]
lemma clearDen (b : BInf) : ∃ p ∈ Pos, p*b ∈ Pos := by
  obtain ⟨n,hb⟩ := bounded b
  let D := asc (n+1)
  let Z := D^(n+2)
  have dh : D ∈ Pos := (ascPos _).1
  have rh (i : ℕ) (hi : i≤n) : D^i * σ 0 = σ i * D^i := rotpow _ _ hi
  have hw : D^2 * σ n = σ 0 * D^2 := wrap n
  have hz : Z * σ 0 = σ 0 * Z := by calc
    _ = D^2*(D^n*σ 0) := by dsimp [Z]; rw [Nat.add_comm n 2,pow_add,mul_assoc]
    _ = σ 0*(D^2*D^n) := by rw [rh n le_rfl, ← mul_assoc, hw, mul_assoc]
    _ = _ := by rw [← pow_add,Nat.add_comm 2 n]
  have comm (i : ℕ) (hi : i≤n) : Commute Z (σ i) := by
    have cc : Commute Z (D^i) := (Commute.refl D).pow_pow _ _
    apply mul_right_cancel (b := D^i)
    calc
      _ = Z * (D^i * σ 0) := by rw [rh i hi,← mul_assoc]
      _ = (D^i * σ 0)*Z := by rw [← mul_assoc, cc.eq,mul_assoc,hz,← mul_assoc]
      _ = _ := by rw [rh i hi,mul_assoc,cc.symm.eq,mul_assoc]
  have denom (i : ℕ) (hi : i≤n) : (σ i)⁻¹ * Z ∈ Pos := by
    have h : Z = σ i * (D^i * sh (asc n) * D^(n+1-i)) := by
      change D^(n+2) = _
      rw [show n+2=i+1+(n+1-i) by omega,pow_add,pow_succ]
      calc
        _ = D^i * (σ 0 * sh (asc n)) * D^(n+1-i) := by rw [← asc_split]
        _ = _ := by rw [← mul_assoc, rh i hi]; group
    rw [h, inv_mul_cancel_left]
    exact Pos.mul_mem (Pos.mul_mem (Pos.pow_mem dh _) (ascPos n).2) (Pos.pow_mem dh _)
  suffices hh : ∃ k : ℕ, Z^k * b ∈ Pos from by obtain ⟨k,hk⟩ := hh; exact ⟨_, Pos.pow_mem (Pos.pow_mem dh _) k,hk⟩
  induction hb using Subgroup.closure_induction_left with
  | one => exact ⟨0,by simpa using Pos.one_mem⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨k,hk⟩ := ih
    exact ⟨k, by rw [← mul_assoc, ((comm i hi).pow_left k).eq, mul_assoc]; exact Pos.mul_mem (pgen _) hk⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,?_⟩
    rw [← mul_assoc, ((comm i hi).inv_right.pow_left (k+1)).eq,pow_succ', ← mul_assoc, mul_assoc ((σ i)⁻¹ * Z)]
    exact Pos.mul_mem (denom i hi) hk

abbrev ev := OMA.S_mo_321894.eval 1
def dep : Term → ℕ
  | .var => 0
  | .op _ b => dep b + 1
def hd : Term → Term
  | .var => .var
  | .op a _ => a
def tl : Term → Term
  | .var => .var
  | .op _ b => b

def step (p : BInf × BInf) := (shiftedConj p.1 p.2, p.1)
def pair (t : Term) := (ev (hd t), ev (hd (tl t)))
def wt (t : Term) := dep (hd t) + dep (hd (tl t))
def aligned (s t : Term) := ∃ m n : ℕ, wt s + m = wt t + n ∧ step^[m] (pair s) = step^[n] (pair t)
lemma align_refl (s t : Term) (h : pair s = pair t) (h' : wt s = wt t) : aligned s t := ⟨0,0,by omega,h⟩
lemma align_trans {s t u : Term} (hs : aligned s t) (ht : aligned t u) : aligned s u := by
  obtain ⟨m,n,hw,he⟩ := hs
  obtain ⟨p,q,hw',he'⟩ := ht
  refine ⟨p+m,n+q,by omega,?_⟩
  rw [iterate_add_apply,he, ← iterate_add_apply,Nat.add_comm p n,iterate_add_apply,he',iterate_add_apply]

def props (s t : Term) := dep s = dep t ∧ ev s = ev t ∧ (dep s = 1 → dep (hd s) = dep (hd t) ∧ ev (hd s) = ev (hd t)) ∧ (dep s = 2 → aligned s t)
lemma reflect_aux {s t} (h : LDEq s t) : props s t := by
  induction h with
  | refl => exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩, fun _ => align_refl _ _ rfl rfl⟩
  | symm _ ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨h₁.symm,h₂.symm,fun h => ⟨(h₃ (h₁.trans h)).1.symm,(h₃ (h₁.trans h)).2.symm⟩,fun h => ?_⟩
    obtain ⟨m,n, hw,he⟩ := h₄ (h₁.trans h)
    exact ⟨n,m,hw.symm,he.symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨d,e,h₃,h₄⟩ := ih
    obtain ⟨d',e',h₃',h₄'⟩ := ih'
    refine ⟨d.trans d',e.trans e',fun h => ⟨(h₃ h).1.trans (h₃' (d.symm.trans h)).1,(h₃ h).2.trans (h₃' (d.symm.trans h)).2⟩,fun h => align_trans (h₄ h) (h₄' (d.symm.trans h))⟩
  | congr _ _ ih ih' =>
    obtain ⟨d,e,_,_⟩ := ih
    obtain ⟨d',e',h₃,_⟩ := ih'
    refine ⟨congrArg Nat.succ d',congrArg₂ shiftedConj e e',fun _ => ⟨d,e⟩,fun h => ?_⟩
    simp only [dep] at h
    obtain ⟨hh,he⟩ := h₃ (by omega)
    exact align_refl _ _ (congrArg₂ Prod.mk e he) (congrArg₂ Nat.add d hh)
  | ld a b c =>
    refine ⟨rfl, ldop _ _ _, fun h => ?_, fun _ => ?_⟩
    · simp only [dep] at h; omega
    · refine ⟨1,0,?_,rfl⟩
      simp only [wt,hd,tl,dep]; omega

lemma detect (a b : Term) (h : LDEq (.op a (.op b .var)) (.op (.op a a) (.op b .var))) : ev a = ev b := by
  have hinj : Injective sh := fun {x y} => (shEq (MonoidHom.id BInf) x y).mp
  have hs : Injective step := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have hxx := congrArg Prod.snd he
    change x = x' at hxx
    subst x'
    have hyy := congrArg Prod.fst he
    change x * sh y * σ 0 * (sh x)⁻¹ = x * sh y' * σ 0 * (sh x)⁻¹ at hyy
    exact Prod.ext rfl (hinj (mul_left_cancel (mul_right_cancel (mul_right_cancel hyy))))
  obtain ⟨m,n,hw,he⟩ := (reflect_aux h).2.2.2 rfl
  simp only [wt,hd,tl,dep] at hw
  have hm : m = n+1 := by omega
  rw [hm, iterate_succ_apply] at he
  exact congrArg Prod.snd (hs.iterate n he)

def pack : List Term → BInf
  | [] => 1
  | t::l => ev t * sh (pack l)
lemma unroll (l : List Term) : pack l = ev (l.headD .var) * sh (pack l.tail) := by cases l <;> simp [pack,ev,OMA.S_mo_321894.eval]
lemma cross (i : ℕ) (l : List Term) : ∃ m : List Term, pack l * σ i = pack m := by
  induction i generalizing l with
  | zero =>
    let a := l.headD .var
    let b := l.tail.headD .var
    let r := l.tail.tail
    refine ⟨(.op a b)::a::r,?_⟩
    conv_lhs => rw [unroll l, unroll l.tail]
    change ev a * sh (ev b * sh (pack r)) * σ 0 = shiftedConj (ev a) (ev b) * sh (ev a * sh (pack r))
    simp only [shiftedConj,map_mul]
    calc
      _ = ev a * sh (ev b) * (sh (sh (pack r)) * σ 0) := by group
      _ = _ := by rw [(dist2 _).symm.eq]; group
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih l.tail
    refine ⟨l.headD .var :: r,?_⟩
    conv_lhs => rw [unroll l]
    change ev _ * sh _ * σ (i+1) = ev _ * sh (pack r)
    rw [← hr,map_mul,shgen,mul_assoc]
lemma posPack (b : BInf) (hb : b ∈ Pos) : ∃ r, pack r = b := by
  have aux : ∀ l, ∃ r, pack r = pack l * b := by
    induction hb using Submonoid.closure_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; intro l; obtain ⟨r,hr⟩ := cross i l; exact ⟨r,hr.symm⟩
    | one => intro l; exact ⟨l,by simp⟩
    | mul x y _ _ hx hy =>
      intro l
      obtain ⟨r,hr⟩ := hx l
      obtain ⟨s,hs⟩ := hy r
      exact ⟨s,by rw [hs,hr,mul_assoc]⟩
  simpa [pack] using aux []

lemma headRecover (N : Subgroup BInf) [N.Normal] (hf : IsFreeQuot N 1) (a b : Term) (u v : BInf)
    (h : QuotientGroup.mk' N (ev a * sh u) = QuotientGroup.mk' N (ev b * sh v)) : ev a = ev b := by
  let q := QuotientGroup.mk' N
  let d := u*v⁻¹
  have hb : q (ev a * sh d) = q (ev b) := by
    change q _ = q _ at h
    simp only [map_mul] at h
    simp only [d,map_mul,map_inv]
    rw [← mul_assoc,h]; group
  have congQ (a₁ a₂ b₁ b₂ : BInf) (ha : q a₁=q a₂) (hb : q b₁=q b₂) : q (shiftedConj a₁ b₁)=q (shiftedConj a₂ b₂) := by
    have h₁ : q (sh a₁) = q (sh a₂) := (shEq q _ _).mpr ha
    have h₂ : q (sh b₁) = q (sh b₂) := (shEq q _ _).mpr hb
    simp only [shiftedConj,map_mul,map_inv,ha,h₁,h₂]
  let w := d*(sh d)⁻¹
  have e : shiftedConj (ev a * sh d) 1 = shiftedConj (ev a) w := by
    simp only [shiftedConj,w,map_one,mul_one,map_mul,map_inv,mul_inv_rev]
    calc
      _ = ev a * sh d * (σ 0 * (sh (sh d))⁻¹) * (sh (ev a))⁻¹ := by group
      _ = _ := by rw [(dist2 d).inv_right.eq]; group
  have h' : q (shiftedConj (ev b) 1) = q (shiftedConj (ev a) w) := by rw [← e]; exact congQ _ _ _ _ hb.symm rfl
  apply detect a b
  apply hf
  apply QuotientGroup.eq.mp
  change q (shiftedConj (ev a) (shiftedConj (ev b) 1)) = q (shiftedConj (shiftedConj (ev a) (ev a)) (shiftedConj (ev b) 1))
  calc
    _ = q (shiftedConj (ev a) (shiftedConj (ev a) w)) := congQ _ _ _ _ rfl h'
    _ = _ := by rw [ldop]; exact congQ _ _ _ _ rfl h'.symm

lemma packFaith (N : Subgroup BInf) [N.Normal] (hf : IsFreeQuot N 1) (l r : List Term) (h : QuotientGroup.mk' N (pack l) = QuotientGroup.mk' N (pack r)) : pack l = pack r := by
  let q := QuotientGroup.mk' N
  suffices alln : ∀ n l r, l.length + r.length ≤ n → q (pack l) = q (pack r) → pack l = pack r from alln _ _ _ le_rfl h
  intro n
  induction n with
  | zero => intro l r hh; have h₁ : l=[] := List.length_eq_zero_iff.mp (by omega); have h₂ : r=[] := List.length_eq_zero_iff.mp (by omega); simp [h₁,h₂]
  | succ n ih =>
    intro l r hh he
    by_cases hn : l=[] ∧ r=[]
    · rw [hn.1,hn.2]
    have hlen : l.tail.length + r.tail.length ≤ n := by cases l <;> cases r <;> simp_all <;> omega
    rw [unroll l,unroll r] at he ⊢
    have ha := headRecover N hf _ _ _ _ he
    rw [ha] at he ⊢
    simp only [map_mul,mul_right_inj] at he
    rw [ih _ _ hlen ((shEq q _ _).mp he)]

end OMA.A
open OMA.A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321894.main) := by
  rintro ⟨N, hn, hne, _, hf⟩
  apply hne
  apply le_antisymm _ bot_le
  intro b hb
  obtain ⟨p,hp,hpb⟩ := clearDen b
  obtain ⟨l,hl⟩ := posPack p hp
  obtain ⟨r,hr⟩ := posPack (p*b) hpb
  have hq : QuotientGroup.mk' N 1 = QuotientGroup.mk' N b := QuotientGroup.eq.mpr (by simpa using hb)
  have he := packFaith N (hf 1) l r (by rw [hl,hr,map_mul,← hq,map_one,mul_one])
  rw [hl,hr] at he
  exact Subgroup.mem_bot.mpr (mul_left_cancel (show p*b=p*1 by simpa using he.symm))