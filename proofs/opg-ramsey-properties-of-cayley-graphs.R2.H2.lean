import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R2
import Mathlib

-- Credit: @Cameron-Lyons

-- Credit: @longvvy
open scoped Pointwise
open Nat renaming mul_le_mul → mle, mul_le_mul_left → mL, mul_le_mul_right → mR, pow_le_pow_left → pL, log → nlg, lt_pow_succ_log_self → ltpl
open Fintype renaming card → sizeF
open Real renaming log → rlg
open Function
open Pi renaming single → sgl, single_apply → sgl_apply
open Or renaming inl → oL, inr → oR
open Finset
namespace CayRam
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
abbrev Boxes (ι : Type) (q : ℕ) := Finset (ι → ZMod q)
def line (A : Boxes I p) (i : I) (x : (I → ZMod p)) : Finset (ZMod p) :=
  univ.filter fun a => update x i a ∈ A

def down (A : Boxes I p) (i : I) : Boxes I p :=
  univ.filter fun x => (x i).val < #(line A i x)

lemma linem {A : Boxes I p} {i : I} {x : (I → ZMod p)} {a : ZMod p} :
    a ∈ line A i x ↔ update x i a ∈ A := by simp [line]

lemma dl {A : Boxes I p} {i : I} {x : (I → ZMod p)} :
    x ∈ down A i ↔ (x i).val < #(line A i x) := by simp [down]

lemma line_eq {i : I} {x y : (I → ZMod p)} (A : Boxes I p) (h : ∀ j, j ≠ i → x j = y j) :
    line A i x = line A i y := by
  ext a
  rw [linem, linem]
  apply iff_of_eq
  apply congrArg (· ∈ A)
  funext j
  by_cases hj : j = i
  · simp [hj]
  simp [hj, h j hj]

lemma linecard (A : Boxes I p) (i : I) (x : (I → ZMod p)) :
    #(line (down A i) i x) = #(line A i x) := by
  let n := #(line A i x)
  have hn : n ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
  have H : ∀ a, a ∈ line (down A i) i x ↔ (a : ZMod p).val < n := by
    intro a
    rw [linem, dl, update_self,
      line_eq (i := i) (y := x) A (fun j hj => update_of_ne hj _ _)]
  change _ = n
  conv_rhs => rw [← card_range n]
  refine card_bij (fun a _ => a.val) (fun a ha => mem_range.mpr ((H a).mp ha))
    (fun _ _ _ _ e => ZMod.val_injective p e) ?_
  intro b hb
  have hb' := mem_range.mp hb
  have eq := ZMod.val_natCast_of_lt (hb'.trans_le hn)
  exact ⟨b, (H _).mpr (eq.trans_lt hb'), eq⟩

lemma dcard (A : Boxes I p) (i : I) : #(down A i) = #A := by
  let f (x : (I → ZMod p)) := update x i 0
  let T := univ.image f
  have eq (B : Boxes I p) : #B = ∑ x ∈ T, #(line B i x) := by
    rw [card_eq_sum_card_fiberwise (s := B) (t := T) (f := f)
      (fun x _ => mem_image_of_mem _ (mem_univ x))]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    have aux (z : (I → ZMod p)) (h : f z = f y) : update (f y) i (z i) = z := by
      rw [← h]
      simp [f]
    refine card_bij (fun z _ => z i) (fun z hz => linem.mpr ?_) ?_ ?_
    · rw [aux z (mem_filter.mp hz).2]
      exact (mem_filter.mp hz).1
    · intro z hz w hw e
      exact (aux z (mem_filter.mp hz).2).symm.trans
        ((congrArg (update (f y) i) e).trans (aux w (mem_filter.mp hw).2))
    · intro a ha
      exact ⟨_, mem_filter.mpr ⟨linem.mp ha, by simp [f]⟩, by simp⟩
  rw [eq (down A i), eq A]
  exact sum_congr rfl fun x _ => linecard A i x

def closedAt (A : Boxes I p) (J : Finset I) : Prop :=
  ∀ x ∈ A, ∀ j ∈ J, ∀ a : ZMod p, a.val ≤ (x j).val → update x j a ∈ A

lemma dclosed {A : Boxes I p} {J : Finset I} (h : closedAt A J) (i : I) :
    closedAt (down A i) (insert i J) := by
  intro x hx j hj a ha
  rw [dl] at hx ⊢
  by_cases e : j = i
  · subst j
    rw [update_self, line_eq (i := i) (y := x) A
      (fun k hk => update_of_ne hk _ _)]
    exact ha.trans_lt hx
  rw [update_of_ne (Ne.symm e)]
  refine hx.trans_le (card_le_card ?_)
  intro b hb
  rw [linem, update_comm e]
  exact h _ (linem.mp hb) j ((mem_insert.mp hj).resolve_left e) a
    (by rwa [update_of_ne e])

def mix (J : Finset I) (x y : (I → ZMod p)) : (I → ZMod p) :=
  fun i => if i ∈ J then x i + y i else x i - y i

def covers (A D : Boxes I p) (J : Finset I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ j ∈ J, x j = 0 ∨ y j = 0) → mix J x y ∈ D

lemma dcov {A D : Boxes I p} {J : Finset I} (h : covers A D J)
    {i : I} (hi : i ∉ J) : covers (down A i) (down D i) (insert i J) := by
  intro x hx y hy dis
  rw [dl] at hx hy ⊢
  let z := mix (insert i J) x y
  have aux (a) (ha : a ∈ line A i x) (b) (hb : b ∈ line A i y) :
      a - b ∈ line D i z := by
    have H := h _ (linem.mp ha) _ (linem.mp hb) (by
      intro k hk
      have e : k ≠ i := by rintro rfl; contradiction
      simpa [e] using dis k (mem_insert_of_mem hk))
    rw [linem]
    convert H using 1
    funext k
    by_cases e : k = i
    · simp [mix, e, hi]
    simp [mix, z, e]
  change (z i).val < #(line D i z)
  have zi : z i = x i + y i := by simp [z, mix]
  rcases dis i (mem_insert_self ..) with he | he
  · obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hx)
    rw [zi, he, zero_add]
    exact hy.trans_le (card_le_card_of_injOn (a - ·) (fun b hb => aux a ha b hb)
      (fun _ _ _ _ eq => by exact sub_right_inj.mp eq))
  obtain ⟨b, hb⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hy)
  rw [zi, he, add_zero]
  exact hx.trans_le (card_le_card_of_injOn (· - b) (fun a ha => aux a ha b hb)
    (fun _ _ _ _ eq => by exact sub_left_inj.mp eq))

def axes (A : Boxes I p) : Prop :=
  (0 : (I → ZMod p)) ∈ A ∧ ∀ j : I, sgl j (1 : ZMod p) ∈ A

lemma daxes {A : Boxes I p} (h : axes A) (i : I) : axes (down A i) := by
  have keep (x : (I → ZMod p)) (hx : x ∈ A) (e : x i = 0) : x ∈ down A i := by
    rw [dl, e, ZMod.val_zero]
    exact card_pos.mpr ⟨x i, linem.mpr (by simpa using hx)⟩
  refine ⟨keep 0 h.1 rfl, fun j => ?_⟩
  by_cases e : i = j
  · subst j
    rw [dl, Pi.single_eq_same, ZMod.val_one]
    apply lt_of_not_ge
    intro hh
    have aux : (1 : ZMod p) = 0 := card_le_one.mp hh 1 (linem.mpr (by simpa [sgl] using h.2 i))
      0 (linem.mpr (by simpa [sgl] using h.1))
    exact one_ne_zero aux
  exact keep _ (h.2 j) (Pi.single_eq_of_ne e _)

lemma compress (A : Boxes I p) (hA : axes A) (J : Finset I) :
    ∃ B D : Boxes I p, #B = #A ∧ #D = #(A - A) ∧ axes B ∧
      closedAt B J ∧ closedAt D J ∧ covers B D J := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨A, A - A, rfl, rfl, hA, by simp [closedAt], by simp [closedAt], ?_⟩
    intro x hx y hy _
    have e : mix ∅ x y = x - y := by ext; simp [mix]
    exact e.symm ▸ sub_mem_sub hx hy
  | @insert i J hi ih =>
    obtain ⟨B,D,b,d,a,c,f,g⟩ := ih
    exact ⟨down B i, down D i, (dcard B i).trans b, (dcard D i).trans d, daxes a i,
      dclosed c i, dclosed f i, dcov g hi⟩

def supp (x : (I → ZMod p)) := univ.filter fun i => x i ≠ 0

omit [DecidableEq I] in
lemma ms {x : (I → ZMod p)} {i : I} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

def vec (p : ℕ) [Fact p.Prime] (U : Finset I) : I → ZMod p :=
  fun i => if i ∈ U then 1 else 0

lemma vs (U : Finset I) : supp (vec p U) = U := by
  ext
  simp [supp, vec]

lemma shrink {A : Boxes I p} (h : closedAt A univ) {x : (I → ZMod p)} (hx : x ∈ A)
    {U : Finset I} (hu : U ⊆ supp x) : vec p U ∈ A := by
  suffices ∀ J : Finset I, (fun i => if i ∈ J then vec p U i else x i) ∈ A by
    simpa using this univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa
  | @insert i J hi ih =>
    have hle : (vec p U i).val ≤ (x i).val := by
      by_cases e : i ∈ U
      · have hn := ms.mp (hu e)
        simp only [vec, if_pos e, ZMod.val_one]
        exact Nat.one_le_iff_ne_zero.mpr (fun he => hn (ZMod.val_injective p
          (he.trans ZMod.val_zero.symm)))
      simp [vec, e]
    have hh := h _ ih i (mem_univ _) (vec p U i) (by simpa [hi])
    convert hh using 1
    funext k
    by_cases e : k = i <;> simp [e]

lemma sparse {A : Boxes I p} (h : closedAt A univ) {x : (I → ZMod p)} (hx : x ∈ A) :
    #(supp x) ≤ nlg 2 #A := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← card_powerset]
  exact card_le_card_of_injOn (vec p) (fun U hu => shrink h hx (mem_powerset.mp hu))
    (fun U _ W _ e => by simpa [vs] using congrArg supp e)

lemma transport {X Y J : Type} [DecidableEq Y]
    (A : Finset X) (D : Finset Y) (L : X → Finset J) (R : Y → Finset J)
    (f : X → J → Y) (a b : ℕ)
    (hL : ∀ x ∈ A, a ≤ #(L x)) (hR : ∀ y ∈ D, #(R y) ≤ b)
    (hf : ∀ x ∈ A, ∀ j ∈ L x, f x j ∈ D ∧ j ∈ R (f x j))
    (hinj : ∀ j, Injective (fun x => f x j)) : #A * a ≤ #D * b := by
  calc
    _ ≤ #(A.sigma L) := by
      rw [card_sigma]
      simpa using sum_le_sum hL
    _ ≤ #(D.sigma R) := by
      refine card_le_card_of_injOn (fun x => ⟨f x.1 x.2, x.2⟩) ?_ ?_
      · rintro ⟨x,j⟩ h
        exact mem_sigma.mpr (hf _ (mem_sigma.mp h).1 _ (mem_sigma.mp h).2)
      rintro ⟨x,j⟩ _ ⟨y,k⟩ _ e
      have ej : j = k := congrArg (fun t : Σ _ : Y, J => t.2) e
      subst k
      have ex : x = y := hinj j (congrArg Sigma.fst e)
      rw [ex]
    _ ≤ _ := by
      rw [card_sigma]
      simpa using sum_le_sum hR

def nbr (A : Boxes I p) (i : I) : Finset I :=
  univ.filter fun j => ∃ x ∈ A, i ∈ supp x ∧ j ∈ supp x

lemma mixu (x y : (I → ZMod p)) : mix univ x y = x + y := by funext i; simp [mix]

lemma mn {A : Boxes I p} {i j : I} :
    j ∈ nbr A i ↔ ∃ x ∈ A, i ∈ supp x ∧ j ∈ supp x := by simp [nbr]

lemma addvec {A D : Boxes I p} (c : covers A D univ)
    {x : (I → ZMod p)} (hx : x ∈ A) {U : Finset I} (hu : vec p U ∈ A) (hd : ∀ i ∈ U, i ∉ supp x) :
    x + vec p U ∈ D ∧ supp (x + vec p U) = supp x ∪ U := by
  have h := c _ hx _ hu (by
    intro i _
    by_cases e : i ∈ U
    · exact oL (not_not.mp (mt ms.mpr (hd _ e)))
    exact oR (by simp [vec,e]))
  constructor
  · simpa only [mixu] using h
  ext i
  by_cases e : i ∈ U
  · have H : x i = 0 := not_not.mp (mt ms.mpr (hd _ e))
    simp [ms, vec, e, H]
  simp [ms, vec, e]

lemma high {A D : Boxes I p} (c : covers A D univ)
    (ca : closedAt A univ) (cd : closedAt D univ)
    (H : Finset I) (l k : ℕ) (ha : nlg 2 #A ≤ l) (hd : nlg 2 #D ≤ l)
    (hh : l + k ≤ #H) (hdeg : ∀ i ∈ H, l + k ≤ #(nbr A i)) :
    #A * (k*k) ≤ #D * (l*l) := by
  let L (x : (I → ZMod p)) := (H \ supp x).sigma (fun i => nbr A i \ supp x)
  let R (z : (I → ZMod p)) := (supp z).sigma (fun _ => supp z)
  apply transport A D L R (fun x ij => x + vec p {ij.1, ij.2}) _ _
  · intro x hx
    have s := (sparse ca hx).trans ha
    dsimp [L]
    rw [card_sigma]
    calc
      _ ≤ #(H \ supp x) * k := mR _ (by
        have := le_card_sdiff (supp x) H
        omega)
      _ ≤ _ := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun i hi => ?_
        have := hdeg i (mem_sdiff.mp hi).1
        have := le_card_sdiff (supp x) (nbr A i)
        omega
  · intro z hz
    have s := (sparse cd hz).trans hd
    simpa [R, card_sigma] using mle s s
  · rintro x hx ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨y,hy,ei,ej⟩ := mn.mp (mem_sdiff.mp hj).1
    have hu : ({i,j} : Finset I) ⊆ supp y := by
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact ei
      exact (mem_singleton.mp h).symm ▸ ej
    obtain ⟨a,b⟩ := addvec c hx (shrink ca hy hu) (by
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact (mem_sdiff.mp hi).2
      exact (mem_singleton.mp h).symm ▸ (mem_sdiff.mp hj).2)
    exact ⟨a, by simp [R,b]⟩
  · exact fun _ _ _ e => add_right_cancel e

lemma low {A D : Boxes I p} (c : covers A D univ) (a : axes A)
    (U : Finset I) (k : ℕ) (hh : k ≤ #U) (hdeg : ∀ i ∈ U, #(nbr A i) + k ≤ #U) :
    #A * k ≤ #D * 2 := by
  let L (x : (I → ZMod p)) := U.filter fun j => j ∉ supp x ∧
    ((∀ i ∈ U, i ∉ supp x) ∨ ∃ i ∈ supp x, j ∉ nbr A i)
  let R (z : (I → ZMod p)) := U.filter fun j => ∃ x ∈ A, j ∈ L x ∧ supp z = supp x ∪ {j}
  apply transport A D L R (fun x j => x + vec p {j}) _ _
  · intro x hx
    by_cases h : ∀ i ∈ U, i ∉ supp x
    · exact hh.trans (card_le_card (fun j hj => mem_filter.mpr ⟨hj,h _ hj,oL h⟩))
    push Not at h
    obtain ⟨i,hi,ei⟩ := h
    have hsub : U \ nbr A i ⊆ L x := by
      intro j hj
      obtain ⟨u,v⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨u,fun w => v (mn.mpr ⟨x,hx,ei,w⟩),oR ⟨_,ei,v⟩⟩
    have := hdeg _ hi
    have := le_card_sdiff (nbr A i) U
    exact le_trans (by omega) (card_le_card hsub)
  · intro z _
    by_cases h : (R z).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨_,x,_,hjx,eq⟩ := mem_filter.mp hj
      have ej : j ∈ supp z := by simp [eq]
      rcases (mem_filter.mp hjx).2.2 with h | ⟨i,hi,bad⟩
      · apply le_trans _ (show 1 ≤ 2 by decide)
        apply le_trans _ (card_singleton j).le
        apply card_le_card
        intro t ht
        obtain ⟨htU,y,_,_,ey⟩ := mem_filter.mp ht
        have et : t ∈ supp z := by simp [ey]
        rw [eq, mem_union] at et
        exact et.resolve_left (h _ htU)
      · refine (card_le_card (t := {i,j}) ?_).trans card_le_two
        intro t ht
        obtain ⟨_,y,hy,_,ey⟩ := mem_filter.mp ht
        by_contra hn
        have ei : i ∈ supp z := by simp [eq, hi]
        rw [ey] at ei ej
        simp only [mem_insert, mem_singleton] at hn
        exact bad (mn.mpr ⟨_,hy,(mem_union.mp ei).resolve_right
          (fun e => hn (oL (mem_singleton.mp e).symm)),
          (mem_union.mp ej).resolve_right (fun e => hn (oR (mem_singleton.mp e).symm))⟩)
    simp [not_nonempty_iff_eq_empty.mp h]
  · intro x hx j hj
    have he : vec p {j} = sgl j 1 := by ext i; simp [vec, sgl_apply]
    obtain ⟨m,e⟩ := addvec c hx (show vec p {j} ∈ A from he.symm ▸ a.2 j)
      (by simpa using (mem_filter.mp hj).2.1)
    exact ⟨m,mem_filter.mpr ⟨(mem_filter.mp hj).1,_,hx,hj,e⟩⟩
  exact fun _ _ _ e => add_right_cancel e

lemma dim_bound {A : Boxes I p} (h : axes A)
    (large : #A * (nlg 2 #(A - A) + 1)^2 ≤ #(A - A)) :
    #A * sizeF I ≤ 32 * #(A - A) := by
  obtain ⟨B,D,hb,hd,ax,ca,cd,c⟩ := compress A h univ
  rw [← hb, ← hd] at large ⊢
  let d := sizeF I
  let l := nlg 2 #D
  let k := d / 8
  change #B * d ≤ 32 * #D
  by_cases small : d ≤ 16 * (l + 1)^2
  · calc
      _ ≤ #B * (16 * (l+1)^2) := mL _ small
      _ = 16 * (#B * (l+1)^2) := by ring
      _ ≤ _ := by change #B * (l+1)^2 ≤ #D at large; omega
  have hk : (l + 1)^2 ≤ k := by omega
  have hl : l ≤ k := by nlinarith
  have hk' : 0 < k := by nlinarith
  have hkl : l*l ≤ k := by nlinarith
  have hdk : d ≤ 16*k := by omega
  have sub : B ⊆ D := by
    intro x hx
    simpa [mixu] using c x hx 0 ax.1 (fun j _ => oR rfl)
  let H := univ.filter fun i => 2*k ≤ #(nbr B i)
  suffices #B * k ≤ #D * 2 by
    calc
      _ ≤ #B * (16*k) := mL _ hdk
      _ = 16 * (#B*k) := by ring
      _ ≤ _ := by omega
  by_cases big : 2*k ≤ #H
  · have e := high c ca cd H l k (Nat.log_mono_right (card_le_card sub)) le_rfl
      (by omega) (fun i hi => by have := (mem_filter.mp hi).2; omega)
    apply Nat.le_of_mul_le_mul_right _ hk'
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact e.trans (mL _ (by omega))
  let U := univ \ H
  have hu : 3*k ≤ #U := by
    have e := le_card_sdiff H univ
    rw [card_univ] at e
    change d - #H ≤ #U at e
    omega
  apply low c ax U k (by omega)
  intro i hi
  have e : ¬2*k ≤ #(nbr B i) := fun he =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
  omega

end
end CayRam
namespace CayRam
open scoped Classical
noncomputable section
open Module
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Fintype G]
  {T : Type} [Fintype T] [DecidableEq T]

abbrev Quad (T : Type) := (T × T) × T × T

def rel (f : T → G) (q : Quad T) :=
  f q.1.1 - f q.1.2 = f q.2.1 - f q.2.2

def coeff (p : ℕ) [Fact p.Prime] (q : Quad T) : T → ZMod p :=
  (sgl q.1.1 1 - sgl q.1.2 1) - (sgl q.2.1 1 - sgl q.2.2 1)

def evalF (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (f : T → G) :
    (T → ZMod p) →ₗ[ZMod p] G where
  toFun v := ∑ i, v i • f i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

variable [Module (ZMod p) G]
omit [Fintype G] in
lemma evalRel (f : T → G) (q : Quad T) :
    coeff p q ∈ LinearMap.ker (evalF p f) ↔ rel f q := by
  have e (i : T) : evalF p f (sgl i 1) = f i := by
    simp [evalF, sgl_apply, ite_smul]
  rw [LinearMap.mem_ker, coeff, map_sub, map_sub, map_sub, e, e, e, e, sub_eq_zero]
  rfl

omit [Fintype G] in
include p in
lemma labels (o : T) :
    ∃ L : (T → G) → T → Quad T, ∀ f g, L f = L g → ∀ q, rel f q → rel g q := by
  have aux (f : T → G) : ∃ b : T → Quad T, (∀ i, rel f (b i)) ∧
      ∀ g : T → G, (∀ i, rel g (b i)) → ∀ q, rel f q → rel g q := by
    let v : {q // rel f q} → (T → ZMod p) := fun q => coeff p q.val
    obtain ⟨K,a,ha,hs,li⟩ := exists_linearIndependent' (ZMod p) v
    let _ := Fintype.ofInjective a ha
    have hc := li.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
    let b := extend e a (fun _ => (⟨((o,o),(o,o)),rfl⟩ : {q // rel f q}))
    refine ⟨fun i => (b i).val,fun i => (b i).property,?_⟩
    intro g hg q hq
    apply (evalRel (p := p) g q).mp
    have sub : Submodule.span (ZMod p) (Set.range (v ∘ a)) ≤ LinearMap.ker (evalF p g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (evalRel g (a i).val).mpr
      have hb : b (e i) = a i := e.injective.extend_apply _ _ _
      exact hb ▸ hg (e i)
    rw [hs] at sub
    exact sub (Submodule.subset_span (Set.mem_range.mpr ⟨⟨q,hq⟩,rfl⟩))
  choose L hL h using aux
  exact ⟨L,fun f g e => h f g (e.symm ▸ hL g)⟩

variable [DecidableEq G]
def pts (f : T → G) := univ.image f
def dif (f : T → G) := pts f - pts f

omit [Fintype G] [DecidableEq T] in
lemma md {f : T → G} {x : G} :
    x ∈ dif f ↔ ∃ i j, f i - f j = x := by
  simp [dif,pts,mem_sub]

omit [DecidableEq T] in
include p in
lemma family (o : T) (S : Finset (T → G)) (f : S)
    (fi : Injective f.val)
    (hs : ∀ g ∈ S, ∀ q, rel f.val q → rel g q)
    (lg : sizeF T * (nlg 2 #(dif f.val) + 1)^2 ≤ #(dif f.val)) :
    ∃ r : ℕ, sizeF T * r ≤ 32 * #(dif f.val) ∧
      #S ≤ sizeF G ^ (r+1) := by
  let v : T → (S → G) := fun i g => g.val i - g.val o
  obtain ⟨K,a,ha,hs',li⟩ := exists_linearIndependent' (ZMod p) v
  let _ := Fintype.ofInjective a ha
  let W := Submodule.span (ZMod p) (Set.range (v ∘ a))
  have hw (i : T) : v i ∈ W := by
    unfold W
    rw [hs']
    exact Submodule.subset_span (Set.mem_range_self _)
  let w : T → W := fun i => ⟨v i, hw i⟩
  let b := Module.Basis.span li
  let u : T → K → ZMod p := fun i => b.equivFun (w i)
  have hu : Injective u := by
    intro i j h
    have eq : v i = v j := congrArg Subtype.val (b.equivFun.injective h)
    exact fi (sub_left_inj.mp (congrFun eq f))
  have ax : axes (pts u) := by
    constructor
    · have hh : w o = 0 := by ext; simp [w,v]
      exact mem_image.mpr ⟨o,mem_univ _,by simp [u,hh]⟩
    intro j
    have hj : w (a j) = b j := (Module.Basis.span_apply li j).symm
    apply mem_image.mpr
    refine ⟨a j,mem_univ _,?_⟩
    funext k
    unfold u
    rw [hj, Module.Basis.equivFun_self, sgl_apply, show (j = k) = (k = j) from propext eq_comm]
  have hc : #(pts u) = sizeF T := (card_image_of_injective _ hu).trans card_univ
  have hdiff (i j k l : T) : u i - u j = u k - u l ↔ f.val i - f.val j = f.val k - f.val l := by
    simp only [u, ← map_sub, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro e
      have h : v i - v j = v k - v l := congrArg Subtype.val e
      simpa [v] using congrFun h f
    intro e
    apply Subtype.ext
    change v i - v j = v k - v l
    funext g
    simpa [v] using (show g.val i - g.val j = g.val k - g.val l from
      hs _ g.property ((i,j),(k,l)) e)
  have eq : #(dif u) = #(dif f.val) := by
    let pr (g : T → G) (z : T × T) := g z.1 - g z.2
    have w1 (x) (hx : x ∈ dif u) : ∃ z : T × T, u z.1 - u z.2 = x := by
      obtain ⟨i,j,e⟩ := md.mp hx
      exact ⟨(i,j),e⟩
    choose z hz using w1
    refine card_bij (fun x hx => pr f.val (z x hx))
      (fun x hx => md.mpr ⟨_,_,rfl⟩) ?_ ?_
    · intro x hx y hy h
      exact (hz x hx).symm.trans (((hdiff _ _ _ _).mpr h).trans (hz y hy))
    intro y hy
    obtain ⟨i,j,rfl⟩ := md.mp hy
    have e : u i - u j ∈ dif u := md.mpr ⟨_,_,rfl⟩
    exact ⟨_,e,(hdiff _ _ i j).mp (hz _ e)⟩
  change #(pts u - pts u) = _ at eq
  refine ⟨sizeF K,?_,?_⟩
  · rw [← hc,← eq] at lg ⊢
    exact dim_bound ax lg
  let F : S → (K → G) × G := fun g => (fun i => v (a i) g,g.val o)
  have inj : Injective F := by
    intro g h e
    have eh : g.val o = h.val o := congrArg Prod.snd e
    have H (x : S → G) (hx : x ∈ W) : x g = x h := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact congrFun (congrArg Prod.fst e) i
      | zero => rfl
      | add x y _ _ ix iy => simp [ix,iy]
      | smul a x _ ix => simp [ix]
    apply Subtype.ext
    funext i
    simpa [v, eh] using H _ (hw i)
  simpa [Fintype.card_fun, pow_succ] using Fintype.card_le_of_injective F inj

end
end CayRam
namespace CayRam
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def good (M : Finset G) := ∀ x ∈ M, -x ∈ M ∧ x+x ∉ M

def key (x : G) := ({x,-x} : Finset G)
def tag (M : Finset G) (x : G) := key (if x ∈ M then x+x else x)
abbrev Coin (G : Type) := Finset G → Bool
def color (M : Finset G) (f : Coin G) (x : G) : Bool :=
  if x ∈ M then !(f (tag M x)) else f (tag M x)

omit [Fintype G] in
lemma symm {M : Finset G} (h : good M) (f : Coin G) (x : G) :
    color M f (-x) = color M f x := by
  have neg : -x ∈ M ↔ x ∈ M :=
    ⟨fun e => neg_neg x ▸ (h _ e).1,fun e => (h _ e).1⟩
  have kk (z : G) : key (-z) = key z := by
    ext t
    simp [key, or_comm]
  by_cases hx : x ∈ M
  · simp only [color,tag,neg,hx,if_true, ← neg_add,kk]
  simp only [color,tag,neg,hx,if_false,kk]

abbrev doubleInj (H : Type) [Add H] := Injective (fun x : H => x+x)
lemma match_exists (two : doubleInj G)
    (three : ∀ x : G, x+x = -x → x = 0) :
    ∃ M : Finset G, good M ∧ ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M := by
  obtain ⟨M,hM,hm⟩ := exists_max_image (univ.filter (fun M : Finset G => good M)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  have h := (mem_filter.mp hM).2
  refine ⟨M,h,?_⟩
  intro y hy
  by_contra! bad
  obtain ⟨h1,h2,h3⟩ := bad
  let x := y+y
  have hx : x ≠ 0 := fun e => hy (two (e.trans (zero_add 0).symm))
  have hx2 : x+x ≠ x := fun e => hx (by simpa using e)
  have hx3 : x+x ≠ -x := fun e => hx (three _ e)
  have aux : good (insert x (insert (-x) M)) := by
    intro z hz
    rcases mem_insert.mp hz with e | hz
    · subst z
      exact ⟨by simp,by simp [hx2,hx3,show x+x ∉ M from h3]⟩
    rcases mem_insert.mp hz with e | hz
    · subst z
      have hn : -(x+x) ∉ M := fun he => h3 (neg_neg (x+x) ▸ (h _ he).1)
      have hne : -(x+x) ≠ x := fun e => hx3 (neg_eq_iff_eq_neg.mp e)
      exact ⟨by simp,by rw [← neg_add]; simp only [mem_insert, neg_inj, hne,hx2,hn, or_self,not_false_eq_true]⟩
    refine ⟨by simp [(h z hz).1],?_⟩
    have he : z+z ≠ x := fun e => h1 (two e ▸ hz)
    have hf : z+z ≠ -x := fun e => h1 (two (show -z + -z = y+y by
      rw [← neg_add, e, neg_neg]) ▸ (h _ hz).1)
    simp [he,hf,(h z hz).2]
  have e := hm _ (mem_filter.mpr ⟨mem_univ _,aux⟩)
  exact (card_lt_card (show M ⊂ insert x (insert (-x) M) from
    ⟨fun z hz => by simp [hz],fun s => h2 (s (mem_insert_self ..))⟩)).not_ge e

def mono (M D : Finset G) (b : Bool) (f : Coin G) :=
  ∀ x ∈ D, x ≠ 0 → color M f x = b

omit [Fintype G] in
lemma clash {M D : Finset G} {b : Bool} {f : Coin G}
    (h : good M) (a : mono M D b f) (two : doubleInj G)
    (x : G) (hx : x ≠ 0) (hx1 : x ∈ D) (hx2 : x+x ∈ D) : x ∉ M := by
  intro hm
  have h1 := a x hx1 hx
  have h2 := a (x+x) hx2 (fun e => hx (two (e.trans (zero_add 0).symm)))
  have e := h1.trans h2.symm
  simp [color, tag, hm, (h _ hm).2] at e

def events (M D : Finset G) (b : Bool) : Finset (Coin G) :=
  univ.filter (mono M D b)

lemma cost (M D : Finset G) (b : Bool) (two : doubleInj G) :
    ∃ q : ℕ, #D ≤ 4*q+1 ∧ #(events M D b) * 2^q ≤ sizeF (Coin G) := by
  let W := D.erase 0
  let L := W.image (tag M)
  refine ⟨#L, ?_, ?_⟩
  · have e : #W ≤ 4 * #L := by
      apply card_le_mul_card_image
      intro s hs
      obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      let y := if x ∈ M then x+x else x
      let B := W.filter fun z => tag M z = tag M x
      let a (z : G) := if z ∈ M then z+z else z
      have hj (z) (hz : z ∈ B) : a z ∈ key y := by
        have hh : key (a z) = key y := (mem_filter.mp hz).2
        rw [← hh]
        exact mem_insert_self ..
      have e1 : #(B.filter fun z => z ∈ M) ≤ 2 := by
        refine le_trans (card_le_card_of_injOn a ?_ ?_) (show #(key y) ≤ 2 from card_le_two)
        · exact fun z hz => hj z (mem_filter.mp hz).1
        intro z hz t ht he
        apply two
        simpa [a,(mem_filter.mp hz).2,(mem_filter.mp ht).2] using he
      have e2 : #(B.filter fun z => z ∉ M) ≤ 2 := by
        refine le_trans (card_le_card_of_injOn a ?_ ?_) (show #(key y) ≤ 2 from card_le_two)
        · exact fun z hz => hj z (mem_filter.mp hz).1
        intro z hz t ht he
        simpa [a,(mem_filter.mp hz).2,(mem_filter.mp ht).2] using he
      change #B ≤ 4
      have := card_filter_add_card_filter_not (s := B) (fun z => z ∈ M)
      omega
    have hw : #W = #D - 1 ∨ #W = #D := by
      by_cases h : (0 : G) ∈ D
      · exact oL (card_erase_of_mem h)
      exact oR (congrArg card (erase_eq_of_notMem h))
    omega
  let R (f : ↥(events M D b)) (x : {x // x ∉ L}) := f.val x.val
  have hinj : Injective R := by
    intro f g e
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ L
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hn,hd⟩ := mem_erase.mp hz
      have eq := ((mem_filter.mp f.property).2 z hd hn).trans
        ((mem_filter.mp g.property).2 z hd hn).symm
      by_cases h : z ∈ M <;> simpa [color,h] using eq
    exact congrFun e ⟨x,hx⟩
  have e := Fintype.card_le_of_injective R hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_subtype, filter_mem_eq_inter, univ_inter] at e
  apply le_trans (mR _ e)
  rw [← pow_add, Nat.sub_add_cancel (card_le_univ L)]
  simp [Coin]

omit [Fintype G] in
lemma expand {M A : Finset G} {b : Bool} {f : Coin G}
    (h : good M) (a : mono M (A-A) b f) (two : doubleInj G)
    (hit : ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M)
    (ha : A.Nonempty) : #A ^ 10 ≤ #(A - A) ^ 9 := by
  let B := (1 : ℕ) • A - (2 : ℕ) • A
  have inside (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) : y - (x+x) ∈ B := by
    simpa [B,two_nsmul] using (sub_mem_sub hy (add_mem_add hx hx))
  let F (w : G × G × G × G) :=
    (w.2.1 - (w.1+w.1), w.2.2.1 - (w.2.1+w.2.1), w.2.2.2 - (w.2.2.1+w.2.2.1))
  have bound : #(A ×ˢ A ×ˢ A ×ˢ A) ≤ #(B ×ˢ B ×ˢ B) := by
    apply card_le_card_of_injOn F
    · rintro ⟨x,y,z,w⟩ hx
      simp only [mem_coe,mem_product] at hx
      exact mk_mem_product (inside _ hx.1 _ hx.2.1) (mk_mem_product
        (inside _ hx.2.1 _ hx.2.2.1) (inside _ hx.2.2.1 _ hx.2.2.2))
    rintro ⟨x,y,z,w⟩ hx ⟨u,v,r,s⟩ hu e
    simp only [mem_coe,mem_product] at hx hu
    simp only [F,Prod.mk.injEq] at e
    have step (y x v u : G) (he : y-(x+x) = v-(u+u)) :
        (x-u)+(x-u) = y-v := by
      calc
        _ = (y-v)-((y-(x+x))-(v-(u+u))) := by abel
        _ = _ := by rw [he,sub_self,sub_zero]
    have ey := step _ _ _ _ e.1
    have ez := step _ _ _ _ e.2.1
    have ew := step _ _ _ _ e.2.2
    have ne (y x : G) (e : x+x = y) (hn : x ≠ 0) : y ≠ 0 :=
      fun he => hn (two (e.trans (he.trans (zero_add 0).symm)))
    have eq : x-u = 0 := by
      by_contra hn
      have hy := ne _ _ ey hn
      have hz := ne _ _ ez hy
      have m1 := sub_mem_sub hx.1 hu.1
      have m2 := sub_mem_sub hx.2.1 hu.2.1
      have m3 := sub_mem_sub hx.2.2.1 hu.2.2.1
      have m4 := sub_mem_sub hx.2.2.2 hu.2.2.2
      have H := hit _ hn
      rw [ey,ez] at H
      exact H.elim (clash h a two _ hn m1 (ey.symm ▸ m2)) (fun he =>
        he.elim (clash h a two _ hy m2 (ez.symm ▸ m3)) (clash h a two _ hz m3 (ew.symm ▸ m4)))
    rw [eq,zero_add] at ey
    rw [← ey,zero_add] at ez
    rw [← ez,zero_add] at ew
    simp only [Prod.mk.injEq]
    exact ⟨sub_eq_zero.mp eq,sub_eq_zero.mp ey.symm,sub_eq_zero.mp ez.symm,sub_eq_zero.mp ew.symm⟩
  simp only [card_product] at bound
  have h1 : (#A : ℚ≥0)^4 ≤ (#B : ℚ≥0)^3 := by
    exact_mod_cast (show #A^4 ≤ #B^3 by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using bound)
  have h2 : (#B : ℚ≥0) ≤ (#(A-A) / #A : ℚ≥0)^3 * #A :=
    pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A 1 2
  have h3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
  have hp : (0 : ℚ≥0) < #A := by exact_mod_cast card_pos.mpr ha
  rw [mul_pow, ← pow_mul, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  have hh : (#A : ℚ≥0)^10 ≤ (#(A-A) : ℚ≥0)^9 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℚ≥0) < (#A : ℚ≥0)^3 by positivity)
    convert h3 using 1; ring
  exact_mod_cast hh

lemma threshold : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    (1024 * (nlg 2 t + 1)^2)^9 ≤ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 18 (show (1 : ℝ) < 2 by norm_num)
  have e := (h.const_mul ((1024:ℝ)^9 * 2^18))
  rw [mul_zero] at e
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (e.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨2^(n+1),fun t ht => ?_⟩
  let a := nlg 2 t
  have ha : n+1 ≤ a := Nat.le_log_of_pow_le (by decide) ht
  have b := hn a (by omega)
  change (1024:ℝ)^9 * 2^18 * ((a:ℝ)^18 / 2^a) < 1 at b
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at b
  have d : (1024 * (2*a)^2)^9 ≤ 2^a := by
    have h' : ((1024:ℝ)*(2*a)^2)^9 ≤ 2^a := by
      calc
        _ = (1024:ℝ)^9 * 2^18 * (a:ℝ)^18 := by ring
        _ ≤ _ := b.le
    exact_mod_cast h'
  have ht0 : 0 < t := (by positivity : 0 < 2^(n+1)).trans_le ht
  exact le_trans (pL (mL _
    (pL (show a+1 ≤ 2*a by omega) _)) _) (d.trans (Nat.pow_log_le_self 2 ht0.ne'))

lemma heavy {t m : ℕ} (ht : 0 < t)
    (ht' : (1024 * (nlg 2 t + 1)^2)^9 ≤ t)
    (he : t^10 ≤ m^9) (hm : m ≤ t*t) :
    1024 * (nlg 2 t + 1)^2 * t ≤ m ∧ t * (nlg 2 m + 1)^2 ≤ m := by
  let h := nlg 2 t + 1
  have b : 1024 * h^2 * t ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    rw [mul_pow]
    exact (mR _ ht').trans (by rw [← pow_succ']; exact he)
  refine ⟨b,?_⟩
  have l : nlg 2 m + 1 ≤ 2*h := by
    have u : t < 2^h := ltpl (by decide) _
    have w : m < 2^(2*h) := hm.trans_lt (by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt u u)
    exact Nat.log_lt_of_lt_pow (by rintro rfl; simp [ht.ne'] at he) w
  rw [Nat.mul_comm t]
  exact (mR t ((pL l 2).trans
    (by nlinarith : (2*h)^2 ≤ 1024*h^2))).trans b

lemma budget {t m N q r : ℕ} (_ht : 0 < t)
    (htN : 1024 * (nlg 2 N + 1) ≤ t)
    (hm : 1024 * (nlg 2 t + 1)^2 * t ≤ m)
    (hr : t*r ≤ 32*m) (hq : m ≤ 4*q+1) :
    2 * ((t*t)*(t*t))^t * N^(r+1) < 2^q := by
  let h := nlg 2 t + 1
  let l := nlg 2 N + 1
  have ht' : 1024*l ≤ t := htN
  have ht0 : 1 ≤ h := Nat.succ_pos _
  have b : 1024*h*t ≤ m :=
    (mR t (mL 1024 (by nlinarith : h ≤ h^2))).trans hm
  have c : 1024*l*r ≤ 32*m := (mR r ht').trans hr
  have d : 1024*t ≤ m := (mR t (by omega : 1024 ≤ 1024*h)).trans b
  have z : 1 + (h+h+(h+h))*t + l*(r+1) < q := by
    rw [Nat.mul_succ]
    simp only [Nat.add_mul]
    rw [Nat.mul_assoc] at b c
    omega
  have h1 : t ≤ 2^h := (ltpl (by decide) t).le
  have h2 : N ≤ 2^l := (ltpl (by decide) N).le
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) z)
  have h3 := mle h1 h1
  have hh := mle (mL 2
    (pL (mle h3 h3) t)) (pL h2 (r+1))
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul] at hh
  rw [pow_add 2 (1+_),pow_add 2 1,pow_one]
  exact hh

lemma max_cover {X Y : Type} [DecidableEq Y] (U : Finset X)
    (E : X → Finset Y) (h : 0 < #(U.biUnion E)) :
    ∃ x ∈ U, #(U.biUnion E) ≤ #U * #(E x) := by
  obtain ⟨y,hy⟩ := card_pos.mp h
  obtain ⟨a,ha,_⟩ := mem_biUnion.mp hy
  obtain ⟨x,hx,hm⟩ := exists_max_image U (fun x => #(E x)) ⟨a,ha⟩
  exact ⟨x,hx,card_biUnion_le_card_mul U E _ hm⟩

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

include p in
lemma avoid (M : Finset G) (h : good M)
    (two : doubleInj G)
    (hit : ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M)
    (t : ℕ) (ht : 0 < t)
    (htN : 1024 * (nlg 2 (sizeF G) + 1) ≤ t)
    (ht' : (1024 * (nlg 2 t + 1)^2)^9 ≤ t) :
    ∃ f : Coin G, ∀ b : Bool, ∀ g : Fin t → G, Injective g → ¬ mono M (dif g) b f := by
  let o : Fin t := ⟨0,ht⟩
  obtain ⟨L,hL⟩ := labels (p := p) (G := G) o
  let P := Bool × (Fin t → Quad (Fin t))
  let U (x : P) : Finset (Fin t → G) := univ.filter fun g => Injective g ∧ L g = x.2
  let E (x : P) (g : Fin t → G) := events M (dif g) x.1
  let B (x : P) := (U x).biUnion (E x)
  by_contra! bad
  have hc : sizeF (Coin G) ≤ #(univ.biUnion B) := by
    rw [← card_univ]
    apply card_le_card
    intro f _
    obtain ⟨b,g,hg,hm⟩ := bad f
    exact mem_biUnion.mpr ⟨(b,L g),mem_univ _,mem_biUnion.mpr
      ⟨g,mem_filter.mpr ⟨mem_univ _,hg,rfl⟩,mem_filter.mpr ⟨mem_univ _,hm⟩⟩⟩
  have pos := Fintype.card_pos (α := Coin G)
  obtain ⟨x,_,hx⟩ := max_cover univ B (pos.trans_le hc)
  have pb : 0 < #(B x) := by
    by_contra! e
    have z := pos.trans_le (hc.trans hx)
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at z
    exact lt_irrefl _ z
  obtain ⟨g,hg,hb⟩ := max_cover (U x) (E x) pb
  have pe : 0 < #(E x g) := by
    by_contra! e
    have z := pb.trans_le hb
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at z
    exact lt_irrefl _ z
  obtain ⟨f,hf⟩ := card_pos.mp pe
  obtain ⟨inj,lg⟩ := (mem_filter.mp hg).2
  have cg : #(pts g) = t := by
    rw [pts,card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have he : t^10 ≤ #(dif g)^9 := by
    have a := expand (A := pts g) (f := f) (b := x.1) h (mem_filter.mp hf).2 two hit
      (card_pos.mp (cg.symm ▸ ht))
    rwa [cg] at a
  have hm : #(dif g) ≤ t*t := by
    exact (card_sub_le (s := pts g) (t := pts g)).trans_eq (by rw [cg])
  obtain ⟨m1,m2⟩ := heavy ht ht' he hm
  have hs : ∀ u ∈ U x, ∀ q, rel g q → rel u q :=
    fun u hu => hL _ _ (lg.trans (mem_filter.mp hu).2.2.symm)
  obtain ⟨r,hr,hu⟩ := family (p := p) o (U x) ⟨g,hg⟩ inj hs (by
    rw [Fintype.card_fin]
    exact m2)
  rw [Fintype.card_fin] at hr
  obtain ⟨q,hq,hcost⟩ := cost M (dif g) x.1 two
  have cardP : #(univ : Finset P) = 2 * ((t*t)*(t*t))^t := by
    simp [P,Quad]
  have strict : #(univ : Finset P) * #(U x) < 2^q := by
    rw [cardP]
    exact (mL _ hu).trans_lt (budget ht htN m1 hr hq)
  have bnd := (hc.trans hx).trans (mL _ hb)
  rw [← Nat.mul_assoc] at bnd
  apply (lt_irrefl (sizeF (Coin G)))
  exact (bnd.trans_lt (Nat.mul_lt_mul_of_pos_right strict pe)).trans_le
    (by rw [Nat.mul_comm]; exact hcost)

lemma bound_log (N a : ℕ) (hn : 2 ≤ N) :
    ((a + 1024 * (nlg 2 N + 1) : ℕ) : ℝ) ≤
      (2 * (a : ℝ) + 4096) * rlg N := by
  have hr : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have h2 : 1/2 < rlg 2 := by linarith [Real.log_two_gt_d9]
  have hN := Real.log_le_log (by norm_num) hr
  have hL : (nlg 2 N : ℝ) * rlg 2 ≤ rlg N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
  have hh : (nlg 2 N : ℝ) ≤ 2 * rlg N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (nlg 2 N)]
  have hA : (a : ℝ) ≤ 2 * a * rlg N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  push_cast
  linarith

omit [Fintype G] in
lemma exact_size {t : ℕ} {M : Finset G} {f : Coin G}
    (h : ∀ b : Bool, ∀ g : Fin t → G, Injective g → ¬ mono M (dif g) b f)
    (s : Finset G) (b : Bool)
    (hm : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → color M f (x-y) = b) : #s ≤ t := by
  by_contra! ht
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show sizeF (Fin t) ≤ sizeF s by simpa using ht.le)
  let g : Fin t → G := fun i => (e i).val
  apply h b g (fun _ _ h' => e.injective (Subtype.ext h'))
  intro x hx hn
  obtain ⟨i,j,rfl⟩ := md.mp hx
  exact hm _ (e i).property _ (e j).property (sub_ne_zero.mp hn)

omit [Fintype G] [DecidableEq G] in
include p in
lemma injSmall (hp : 5 ≤ p) (m : ℕ) (h : 0 < m) (hm : m < 5) :
    Injective (fun x : G => m • x) := by
  have hu : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h (by omega)
  have e : Injective (fun x : G => (m : ZMod p) • x) :=
    (isUnit_iff_ne_zero.mpr hu).smul_bijective.1
  simpa only [Nat.cast_smul_eq_nsmul] using e

end
end CayRam

open CayRam OMA.S_opg_ramsey_properties_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R2.H2 := by
  classical
  obtain ⟨a,ha⟩ := threshold
  refine ⟨2 * (a : ℝ) + 4096,?_⟩
  intro p hp hp5 G _ _ hn hex
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hex
  have two : doubleInj G := by
    simpa only [two_nsmul] using injSmall (G := G) hp5 2 (by decide) (by decide)
  have three (x : G) (hx : x+x = -x) : x = 0 := by
    apply injSmall (G := G) hp5 3 (by decide) (by decide)
    change (3 : ℕ) • x = (3 : ℕ) • (0 : G)
    rw [show (3 : ℕ) = 2+1 from rfl, add_smul, one_smul, two_nsmul,hx,neg_add_cancel,
      smul_zero]
  obtain ⟨M,hM,hit⟩ := match_exists two three
  let t := a + 1024 * (nlg 2 (sizeF G) + 1)
  obtain ⟨f,hf⟩ := avoid (p := p) M hM two hit t (by unfold t; omega)
    (by unfold t; omega) (ha _ (by unfold t; omega))
  let S : Set G := {x | color M f x = true}
  have hs (x : G) : -x ∈ S ↔ x ∈ S := by simp [S,CayRam.symm hM]
  have bnd : (t : ℝ) ≤ (2 * (a : ℝ) + 4096) * rlg (sizeF G) :=
    bound_log _ a hn
  refine ⟨S,fun x hx => (hs x).mpr hx,?_,?_⟩
  · intro s h
    apply le_trans _ bnd
    apply Nat.cast_le.mpr
    apply exact_size hf s true
    intro x hx y hy hxy
    have e := (SimpleGraph.isClique_iff _).mp h hx hy hxy
    rw [cayley,SimpleGraph.fromRel_adj] at e
    rcases e.2 with he | he
    · exact he
    exact (hs _).mp (by rw [neg_sub]; exact he)
  intro s h
  apply le_trans _ bnd
  apply Nat.cast_le.mpr
  apply exact_size hf s false
  intro x hx y hy hxy
  apply Bool.eq_false_iff.mpr
  intro he
  apply (SimpleGraph.isIndepSet_iff _).mp h hx hy hxy
  rw [cayley, SimpleGraph.fromRel_adj]
  exact ⟨hxy,oL he⟩
