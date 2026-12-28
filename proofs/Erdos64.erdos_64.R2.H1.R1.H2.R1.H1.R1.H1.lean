import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H1_R1

/-!
Erdős 64 (https://www.erdosproblems.com/64), mixed small-order step from
@jaredwilder (#157926). We give a structural argument in place of enumeration.
Remove the closed neighborhood of a vertex of degree ≥ 4. There are at most
11 remaining vertices. Label each by its neighbor in the first sphere, if any.
At most three vertices have no label. On a four-edge path, labelled endpoints
must have equal labels, since distinct labels would close an eight-cycle.
-/
open SimpleGraph Finset Function
namespace SmallCollar

private lemma notCons {V : Type} {x y : V} {s : List V} (h : x ≠ y ∧ x ∉ s) : x ∉ y :: s :=
  fun hx => (List.mem_cons.mp hx).elim h.1 h.2

private structure Frame (V Y : Type) where
  e : V → V → Prop
  sym : ∀ {x y}, e x y → e y x
  ne : ∀ {x y}, e x y → x ≠ y
  start : ∃ x y, e x y
  step : ∀ {x y}, e x y → ∃ z, e y z ∧ z ≠ x
  bad : V → Prop
  label : V → Y
  split : ∀ {x y z}, e x y → e y z → x ≠ z → bad y → ∃ w, e y w ∧ w ≠ x ∧ w ≠ z
  startBad : ∀ x, bad x → ∃ y, e x y
  few : ∀ {a b c d}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    bad a → bad b → bad c → bad d → False
  small : ∀ l : List V, l.Nodup → l.length ≤ 11
  near : ∀ {a b}, e a b → ¬ bad a → ¬ bad b → label a ≠ label b
  two : ∀ {a b c}, e a b → e b c → a ≠ c → ¬ bad a → ¬ bad c → label a ≠ label c
  far : ∀ {a b c d f}, e a b → e b c → e c d → e d f → a ≠ c → b ≠ d → c ≠ f →
    ¬ bad a → ¬ bad f → label a = label f
  no3 : ∀ {a b c}, e a b → e b c → e c a → False
  no4 : ∀ {a b c d}, e a b → e b c → e c d → e d a → a ≠ c → b ≠ d → False
  no8 : ∀ {a b c d f g h i}, e a b → e b c → e c d → e d f → e f g → e g h → e h i →
    e i a → [a,b,c,d,f,g,h,i].Nodup → False

namespace Frame
variable {V Y : Type} (C : Frame V Y)

private lemma block5 {a b c d f : V} (ab : C.e a b) (bc : C.e b c) (cd : C.e c d)
    (df : C.e d f) (fa : C.e f a) (ac : a ≠ c) (bd : b ≠ d) (cf : c ≠ f)
    (ha : ¬ C.bad a) (hf : ¬ C.bad f) : False :=
  C.near (C.sym fa) ha hf (C.far ab bc cd df ac bd cf ha hf)


private lemma no6 {a b c d e f : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eef : C.e e f) (efa : C.e f a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f)
    (ncd : c ≠ d) (nce : c ≠ e) (ncf : c ≠ f)
    (nde : d ≠ e) (ndf : d ≠ f)
    (nef : e ≠ f)
    : False := by
  have p0 := C.far eab ebc ecd ede nac nbd nce
  have q0 := C.two eef efa (Ne.symm nae)
  have p1 := C.far ebc ecd ede eef nbd nce ndf
  have q1 := C.two efa eab (Ne.symm nbf)
  have p2 := C.far ecd ede eef efa nce ndf (Ne.symm nae)
  have q2 := C.two eab ebc nac
  have p3 := C.far ede eef efa eab ndf (Ne.symm nae) (Ne.symm nbf)
  have q3 := C.two ebc ecd nbd
  have p4 := C.far eef efa eab ebc (Ne.symm nae) (Ne.symm nbf) nac
  have q4 := C.two ecd ede nce
  have p5 := C.far efa eab ebc ecd (Ne.symm nbf) nac nbd
  have q5 := C.two ede eef ndf
  have f0 := C.few nab nac nad nbc nbd ncd
  have f1 := C.few nab nac nae nbc nbe nce
  have f2 := C.few nab nac naf nbc nbf ncf
  have f3 := C.few nab nad nae nbd nbe nde
  have f4 := C.few nab nad naf nbd nbf ndf
  have f5 := C.few nab nae naf nbe nbf nef
  have f6 := C.few nac nad nae ncd nce nde
  have f7 := C.few nac nad naf ncd ncf ndf
  have f8 := C.few nac nae naf nce ncf nef
  have f9 := C.few nad nae naf nde ndf nef
  have f10 := C.few nbc nbd nbe ncd nce nde
  have f11 := C.few nbc nbd nbf ncd ncf ndf
  have f12 := C.few nbc nbe nbf nce ncf nef
  have f13 := C.few nbd nbe nbf nde ndf nef
  have f14 := C.few ncd nce ncf nde ndf nef
  by_cases ha : C.bad a
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          exact f0 ha hb hc hd
        ·
          by_cases he : C.bad e
          ·
            exact f1 ha hb hc he
          ·
            by_cases hf : C.bad f
            ·
              exact f2 ha hb hc hf
            ·
              exact q5 hd hf (p5 hf hd).symm
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact f3 ha hb hd he
          ·
            exact q4 hc he (p4 he hc).symm
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f5 ha hb he hf
            ·
              exact q5 hd hf (p5 hf hd).symm
          ·
            exact q4 hc he (p4 he hc).symm
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact f6 ha hc hd he
          ·
            by_cases hf : C.bad f
            ·
              exact f7 ha hc hd hf
            ·
              exact q1 hf hb (p1 hb hf).symm
        ·
          exact q3 hb hd (p3 hd hb).symm
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f9 ha hd he hf
            ·
              exact q1 hf hb (p1 hb hf).symm
          ·
            exact q4 hc he (p4 he hc).symm
        ·
          exact q3 hb hd (p3 hd hb).symm
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact f10 hb hc hd he
          ·
            exact q0 he ha (p0 ha he).symm
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f12 hb hc he hf
            ·
              exact q5 hd hf (p5 hf hd).symm
          ·
            exact q0 he ha (p0 ha he).symm
      ·
        exact q2 ha hc (p2 hc ha).symm
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f14 hc hd he hf
            ·
              exact q1 hf hb (p1 hb hf).symm
          ·
            exact q0 he ha (p0 ha he).symm
        ·
          exact q3 hb hd (p3 hd hb).symm
      ·
        exact q2 ha hc (p2 hc ha).symm

-- Three unlabelled vertices on a pentagon give disjoint external arms of lengths 3, 2, 2.
private lemma fiveLine {a b c d e : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eea : C.e e a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e)
    (ncd : c ≠ d) (nce : c ≠ e)
    (nde : d ≠ e)
    (ha : C.bad a) (hb : C.bad b) (hc : C.bad c)
    : False := by
  obtain ⟨i, eai, ti, ui⟩ := C.split eea eab (Ne.symm nbe) ha
  have nai : a ≠ i := C.ne eai
  have nbi : b ≠ i := ui.symm
  have nci : c ≠ i := by
    intro eq
    have eac : C.e a c := eq.symm ▸ eai
    exact C.no3 (C.sym ebc) (C.sym eab) eac
  have ndi : d ≠ i := by
    intro eq
    have ead : C.e a d := eq.symm ▸ eai
    exact C.no3 ede eea ead
  have nei : e ≠ i := ti.symm
  have gi : ¬ C.bad i := C.few nab nac nai nbc nbi nci ha hb hc
  obtain ⟨j, ebj, tj, uj⟩ := C.split eab ebc nac hb
  have naj : a ≠ j := tj.symm
  have nbj : b ≠ j := C.ne ebj
  have ncj : c ≠ j := uj.symm
  have ndj : d ≠ j := by
    intro eq
    have ebd : C.e b d := eq.symm ▸ ebj
    exact C.no3 (C.sym ecd) (C.sym ebc) ebd
  have nej : e ≠ j := by
    intro eq
    have ebe : C.e b e := eq.symm ▸ ebj
    exact C.no3 eea eab ebe
  have nij : i ≠ j := by
    intro eq
    have ebi : C.e b i := eq.symm ▸ ebj
    exact C.no3 (C.sym eai) eab ebi
  have gj : ¬ C.bad j := C.few nab nac naj nbc nbj ncj ha hb hc
  obtain ⟨k, eck, tk, uk⟩ := C.split ebc ecd nbd hc
  have nak : a ≠ k := by
    intro eq
    have eca : C.e c a := eq.symm ▸ eck
    exact C.no3 eab ebc eca
  have nbk : b ≠ k := tk.symm
  have nck : c ≠ k := C.ne eck
  have ndk : d ≠ k := uk.symm
  have nek : e ≠ k := by
    intro eq
    have ece : C.e c e := eq.symm ▸ eck
    exact C.no3 (C.sym ede) (C.sym ecd) ece
  have nik : i ≠ k := by
    intro eq
    have eci : C.e c i := eq.symm ▸ eck
    exact C.no4 (C.sym eai) eab ebc eci (Ne.symm nbi) nac
  have njk : j ≠ k := by
    intro eq
    have ecj : C.e c j := eq.symm ▸ eck
    exact C.no3 (C.sym ebj) ebc ecj
  have gk : ¬ C.bad k := C.few nab nac nak nbc nbk nck ha hb hc
  obtain ⟨l, eil, tl⟩ := C.step eai
  have nal : a ≠ l := tl.symm
  have nbl : b ≠ l := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eil
    exact C.no3 (C.sym eab) eai eib
  have ncl : c ≠ l := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eil
    exact C.no4 (C.sym ebc) (C.sym eab) eai eic (Ne.symm nac) nbi
  have ndl : d ≠ l := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eil
    exact C.no4 ede eea eai eid (Ne.symm nad) nei
  have nel : e ≠ l := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eil
    exact C.no3 eea eai eie
  have nil : i ≠ l := C.ne eil
  have njl : j ≠ l := by
    intro eq
    have eij : C.e i j := eq.symm ▸ eil
    exact C.no4 (C.sym ebj) (C.sym eab) eai eij (Ne.symm naj) nbi
  have nkl : k ≠ l := by
    intro eq
    have eik : C.e i k := eq.symm ▸ eil
    exact C.block5 (C.sym eck) (C.sym ebc) (C.sym eab) eai eik (Ne.symm nbk) (Ne.symm nac) nbi gk gi
  have gl : ¬ C.bad l := C.few nab nac nal nbc nbl ncl ha hb hc
  obtain ⟨m, ejm, tm⟩ := C.step ebj
  have nam : a ≠ m := by
    intro eq
    have eja : C.e j a := eq.symm ▸ ejm
    exact C.no3 eab ebj eja
  have nbm : b ≠ m := tm.symm
  have ncm : c ≠ m := by
    intro eq
    have ejc : C.e j c := eq.symm ▸ ejm
    exact C.no3 (C.sym ebc) ebj ejc
  have ndm : d ≠ m := by
    intro eq
    have ejd : C.e j d := eq.symm ▸ ejm
    exact C.no4 (C.sym ecd) (C.sym ebc) ebj ejd (Ne.symm nbd) ncj
  have nem : e ≠ m := by
    intro eq
    have eje : C.e j e := eq.symm ▸ ejm
    exact C.no4 eea eab ebj eje (Ne.symm nbe) naj
  have nim : i ≠ m := by
    intro eq
    have eji : C.e j i := eq.symm ▸ ejm
    exact C.no4 (C.sym eai) eab ebj eji (Ne.symm nbi) naj
  have njm : j ≠ m := C.ne ejm
  have nkm : k ≠ m := by
    intro eq
    have ejk : C.e j k := eq.symm ▸ ejm
    exact C.no4 (C.sym eck) (C.sym ebc) ebj ejk (Ne.symm nbk) ncj
  have nlm : l ≠ m := by
    intro eq
    have ejl : C.e j l := eq.symm ▸ ejm
    exact C.block5 (C.sym eil) (C.sym eai) eab ebj ejl (Ne.symm nal) (Ne.symm nbi) naj gl gj
  have gm : ¬ C.bad m := C.few nab nac nam nbc nbm ncm ha hb hc
  obtain ⟨n, ekn, tn⟩ := C.step eck
  have nan : a ≠ n := by
    intro eq
    have eka : C.e k a := eq.symm ▸ ekn
    exact C.no4 eab ebc eck eka nac nbk
  have nbn : b ≠ n := by
    intro eq
    have ekb : C.e k b := eq.symm ▸ ekn
    exact C.no3 ebc eck ekb
  have ncn : c ≠ n := tn.symm
  have ndn : d ≠ n := by
    intro eq
    have ekd : C.e k d := eq.symm ▸ ekn
    exact C.no3 (C.sym ecd) eck ekd
  have nen : e ≠ n := by
    intro eq
    have eke : C.e k e := eq.symm ▸ ekn
    exact C.no4 (C.sym ede) (C.sym ecd) eck eke (Ne.symm nce) ndk
  have nin : i ≠ n := by
    intro eq
    have eki : C.e k i := eq.symm ▸ ekn
    exact C.block5 (C.sym eai) eab ebc eck eki (Ne.symm nbi) nac nbk gi gk
  have njn : j ≠ n := by
    intro eq
    have ekj : C.e k j := eq.symm ▸ ekn
    exact C.no4 (C.sym ebj) ebc eck ekj (Ne.symm ncj) nbk
  have nkn : k ≠ n := C.ne ekn
  have nln : l ≠ n := by
    intro eq
    have ekl : C.e k l := eq.symm ▸ ekn
    exact C.no6 (C.sym eil) (C.sym eai) eab ebc eck ekl (Ne.symm nil) (Ne.symm nal) (Ne.symm nbl) (Ne.symm ncl) (Ne.symm nkl) (Ne.symm nai) (Ne.symm nbi) (Ne.symm nci) nik nab nac nak nbc nbk nck
  have nmn : m ≠ n := by
    intro eq
    have ekm : C.e k m := eq.symm ▸ ekn
    exact C.block5 (C.sym ejm) (C.sym ebj) ebc eck ekm (Ne.symm nbm) (Ne.symm ncj) nbk gm gk
  have gn : ¬ C.bad n := C.few nab nac nan nbc nbn ncn ha hb hc
  obtain ⟨p, elp, tp⟩ := C.step eil
  have nap : a ≠ p := by
    intro eq
    have ela : C.e l a := eq.symm ▸ elp
    exact C.no3 eai eil ela
  have nbp : b ≠ p := by
    intro eq
    have elb : C.e l b := eq.symm ▸ elp
    exact C.no4 (C.sym eab) eai eil elb nbi nal
  have ncp : c ≠ p := by
    intro eq
    have elc : C.e l c := eq.symm ▸ elp
    exact C.block5 elc (C.sym ebc) (C.sym eab) eai eil (Ne.symm nbl) (Ne.symm nac) nbi gl gi
  have ndp : d ≠ p := by
    intro eq
    have eld : C.e l d := eq.symm ▸ elp
    exact C.block5 eld ede eea eai eil (Ne.symm nel) (Ne.symm nad) nei gl gi
  have nep : e ≠ p := by
    intro eq
    have ele : C.e l e := eq.symm ▸ elp
    exact C.no4 eea eai eil ele nei nal
  have nip : i ≠ p := tp.symm
  have njp : j ≠ p := by
    intro eq
    have elj : C.e l j := eq.symm ▸ elp
    exact C.block5 (C.sym ebj) (C.sym eab) eai eil elj (Ne.symm naj) nbi nal gj gl
  have nkp : k ≠ p := by
    intro eq
    have elk : C.e l k := eq.symm ▸ elp
    exact C.no6 (C.sym eck) (C.sym ebc) (C.sym eab) eai eil elk (Ne.symm nck) (Ne.symm nbk) (Ne.symm nak) (Ne.symm nik) nkl (Ne.symm nbc) (Ne.symm nac) nci ncl (Ne.symm nab) nbi nbl nai nal nil
  have nlp : l ≠ p := C.ne elp
  have nmp : m ≠ p := by
    intro eq
    have elm : C.e l m := eq.symm ▸ elp
    exact C.no6 (C.sym ejm) (C.sym ebj) (C.sym eab) eai eil elm (Ne.symm njm) (Ne.symm nbm) (Ne.symm nam) (Ne.symm nim) (Ne.symm nlm) (Ne.symm nbj) (Ne.symm naj) (Ne.symm nij) njl (Ne.symm nab) nbi nbl nai nal nil
  have nnp : n ≠ p := by
    intro eq
    have eln : C.e l n := eq.symm ▸ elp
    exact C.no8 (C.sym ekn) (C.sym eck) ecd ede eea eai eil eln (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nkn), (notCons ⟨(Ne.symm ncn), (notCons ⟨(Ne.symm ndn), (notCons ⟨(Ne.symm nen), (notCons ⟨(Ne.symm nan), (notCons ⟨(Ne.symm nin), (notCons ⟨(Ne.symm nln), List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nck), (notCons ⟨(Ne.symm ndk), (notCons ⟨(Ne.symm nek), (notCons ⟨(Ne.symm nak), (notCons ⟨(Ne.symm nik), (notCons ⟨nkl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨(Ne.symm nac), (notCons ⟨nci, (notCons ⟨ncl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨(Ne.symm nad), (notCons ⟨ndi, (notCons ⟨ndl, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nae), (notCons ⟨nei, (notCons ⟨nel, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nai, (notCons ⟨nal, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nil, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have gp : ¬ C.bad p := C.few nab nac nap nbc nbp ncp ha hb hc
  have bound := C.small [a,b,c,d,e,i,j,k,l,m,n,p] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, (notCons ⟨nam, (notCons ⟨nan, (notCons ⟨nap, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, (notCons ⟨nbm, (notCons ⟨nbn, (notCons ⟨nbp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, (notCons ⟨ncm, (notCons ⟨ncn, (notCons ⟨ncp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, (notCons ⟨ndm, (notCons ⟨ndn, (notCons ⟨ndp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, (notCons ⟨nem, (notCons ⟨nen, (notCons ⟨nep, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, (notCons ⟨nim, (notCons ⟨nin, (notCons ⟨nip, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, (notCons ⟨njm, (notCons ⟨njn, (notCons ⟨njp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, (notCons ⟨nkm, (notCons ⟨nkn, (notCons ⟨nkp, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nlm, (notCons ⟨nln, (notCons ⟨nlp, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nmn, (notCons ⟨nmp, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nnp, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

private lemma fiveGap {a b c d e : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eea : C.e e a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e)
    (ncd : c ≠ d) (nce : c ≠ e)
    (nde : d ≠ e)
    (ha : C.bad a) (hb : C.bad b) (hd : C.bad d)
    : False := by
  obtain ⟨i, eai, ti, ui⟩ := C.split eea eab (Ne.symm nbe) ha
  have nai : a ≠ i := C.ne eai
  have nbi : b ≠ i := ui.symm
  have nci : c ≠ i := by
    intro eq
    have eac : C.e a c := eq.symm ▸ eai
    exact C.no3 (C.sym ebc) (C.sym eab) eac
  have ndi : d ≠ i := by
    intro eq
    have ead : C.e a d := eq.symm ▸ eai
    exact C.no3 ede eea ead
  have nei : e ≠ i := ti.symm
  have gi : ¬ C.bad i := C.few nab nad nai nbd nbi ndi ha hb hd
  obtain ⟨j, ebj, tj, uj⟩ := C.split eab ebc nac hb
  have naj : a ≠ j := tj.symm
  have nbj : b ≠ j := C.ne ebj
  have ncj : c ≠ j := uj.symm
  have ndj : d ≠ j := by
    intro eq
    have ebd : C.e b d := eq.symm ▸ ebj
    exact C.no3 (C.sym ecd) (C.sym ebc) ebd
  have nej : e ≠ j := by
    intro eq
    have ebe : C.e b e := eq.symm ▸ ebj
    exact C.no3 eea eab ebe
  have nij : i ≠ j := by
    intro eq
    have ebi : C.e b i := eq.symm ▸ ebj
    exact C.no3 (C.sym eai) eab ebi
  have gj : ¬ C.bad j := C.few nab nad naj nbd nbj ndj ha hb hd
  obtain ⟨k, edk, tk, uk⟩ := C.split ecd ede nce hd
  have nak : a ≠ k := by
    intro eq
    have eda : C.e d a := eq.symm ▸ edk
    exact C.no3 (C.sym eea) (C.sym ede) eda
  have nbk : b ≠ k := by
    intro eq
    have edb : C.e d b := eq.symm ▸ edk
    exact C.no3 ebc ecd edb
  have nck : c ≠ k := tk.symm
  have ndk : d ≠ k := C.ne edk
  have nek : e ≠ k := uk.symm
  have nik : i ≠ k := by
    intro eq
    have edi : C.e d i := eq.symm ▸ edk
    exact C.no4 (C.sym eai) (C.sym eea) (C.sym ede) edi (Ne.symm nei) nad
  have njk : j ≠ k := by
    intro eq
    have edj : C.e d j := eq.symm ▸ edk
    exact C.no4 (C.sym ebj) ebc ecd edj (Ne.symm ncj) nbd
  have gk : ¬ C.bad k := C.few nab nad nak nbd nbk ndk ha hb hd
  obtain ⟨l, eil, tl⟩ := C.step eai
  have nal : a ≠ l := tl.symm
  have nbl : b ≠ l := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eil
    exact C.no3 (C.sym eab) eai eib
  have ncl : c ≠ l := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eil
    exact C.no4 (C.sym ebc) (C.sym eab) eai eic (Ne.symm nac) nbi
  have ndl : d ≠ l := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eil
    exact C.no4 ede eea eai eid (Ne.symm nad) nei
  have nel : e ≠ l := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eil
    exact C.no3 eea eai eie
  have nil : i ≠ l := C.ne eil
  have njl : j ≠ l := by
    intro eq
    have eij : C.e i j := eq.symm ▸ eil
    exact C.no4 (C.sym ebj) (C.sym eab) eai eij (Ne.symm naj) nbi
  have nkl : k ≠ l := by
    intro eq
    have eik : C.e i k := eq.symm ▸ eil
    exact C.block5 (C.sym edk) ede eea eai eik (Ne.symm nek) (Ne.symm nad) nei gk gi
  have gl : ¬ C.bad l := C.few nab nad nal nbd nbl ndl ha hb hd
  obtain ⟨m, ejm, tm⟩ := C.step ebj
  have nam : a ≠ m := by
    intro eq
    have eja : C.e j a := eq.symm ▸ ejm
    exact C.no3 eab ebj eja
  have nbm : b ≠ m := tm.symm
  have ncm : c ≠ m := by
    intro eq
    have ejc : C.e j c := eq.symm ▸ ejm
    exact C.no3 (C.sym ebc) ebj ejc
  have ndm : d ≠ m := by
    intro eq
    have ejd : C.e j d := eq.symm ▸ ejm
    exact C.no4 (C.sym ecd) (C.sym ebc) ebj ejd (Ne.symm nbd) ncj
  have nem : e ≠ m := by
    intro eq
    have eje : C.e j e := eq.symm ▸ ejm
    exact C.no4 eea eab ebj eje (Ne.symm nbe) naj
  have nim : i ≠ m := by
    intro eq
    have eji : C.e j i := eq.symm ▸ ejm
    exact C.no4 (C.sym eai) eab ebj eji (Ne.symm nbi) naj
  have njm : j ≠ m := C.ne ejm
  have nkm : k ≠ m := by
    intro eq
    have ejk : C.e j k := eq.symm ▸ ejm
    exact C.block5 (C.sym edk) (C.sym ecd) (C.sym ebc) ebj ejk (Ne.symm nck) (Ne.symm nbd) ncj gk gj
  have nlm : l ≠ m := by
    intro eq
    have ejl : C.e j l := eq.symm ▸ ejm
    exact C.block5 (C.sym eil) (C.sym eai) eab ebj ejl (Ne.symm nal) (Ne.symm nbi) naj gl gj
  have gm : ¬ C.bad m := C.few nab nad nam nbd nbm ndm ha hb hd
  obtain ⟨n, ekn, tn⟩ := C.step edk
  have nan : a ≠ n := by
    intro eq
    have eka : C.e k a := eq.symm ▸ ekn
    exact C.no4 (C.sym eea) (C.sym ede) edk eka nad nek
  have nbn : b ≠ n := by
    intro eq
    have ekb : C.e k b := eq.symm ▸ ekn
    exact C.no4 ebc ecd edk ekb nbd nck
  have ncn : c ≠ n := by
    intro eq
    have ekc : C.e k c := eq.symm ▸ ekn
    exact C.no3 ecd edk ekc
  have ndn : d ≠ n := tn.symm
  have nen : e ≠ n := by
    intro eq
    have eke : C.e k e := eq.symm ▸ ekn
    exact C.no3 (C.sym ede) edk eke
  have nin : i ≠ n := by
    intro eq
    have eki : C.e k i := eq.symm ▸ ekn
    exact C.block5 (C.sym eai) (C.sym eea) (C.sym ede) edk eki (Ne.symm nei) nad nek gi gk
  have njn : j ≠ n := by
    intro eq
    have ekj : C.e k j := eq.symm ▸ ekn
    exact C.block5 (C.sym ebj) ebc ecd edk ekj (Ne.symm ncj) nbd nck gj gk
  have nkn : k ≠ n := C.ne ekn
  have nln : l ≠ n := by
    intro eq
    have ekl : C.e k l := eq.symm ▸ ekn
    exact C.no6 (C.sym eil) (C.sym eai) (C.sym eea) (C.sym ede) edk ekl (Ne.symm nil) (Ne.symm nal) (Ne.symm nel) (Ne.symm ndl) (Ne.symm nkl) (Ne.symm nai) (Ne.symm nei) (Ne.symm ndi) nik nae nad nak (Ne.symm nde) nek ndk
  have nmn : m ≠ n := by
    intro eq
    have ekm : C.e k m := eq.symm ▸ ekn
    exact C.no6 (C.sym ejm) (C.sym ebj) ebc ecd edk ekm (Ne.symm njm) (Ne.symm nbm) (Ne.symm ncm) (Ne.symm ndm) (Ne.symm nkm) (Ne.symm nbj) (Ne.symm ncj) (Ne.symm ndj) njk nbc nbd nbk ncd nck ndk
  have gn : ¬ C.bad n := C.few nab nad nan nbd nbn ndn ha hb hd
  obtain ⟨p, elp, tp⟩ := C.step eil
  have nap : a ≠ p := by
    intro eq
    have ela : C.e l a := eq.symm ▸ elp
    exact C.no3 eai eil ela
  have nbp : b ≠ p := by
    intro eq
    have elb : C.e l b := eq.symm ▸ elp
    exact C.no4 (C.sym eab) eai eil elb nbi nal
  have ncp : c ≠ p := by
    intro eq
    have elc : C.e l c := eq.symm ▸ elp
    exact C.block5 elc (C.sym ebc) (C.sym eab) eai eil (Ne.symm nbl) (Ne.symm nac) nbi gl gi
  have ndp : d ≠ p := by
    intro eq
    have eld : C.e l d := eq.symm ▸ elp
    exact C.block5 eld ede eea eai eil (Ne.symm nel) (Ne.symm nad) nei gl gi
  have nep : e ≠ p := by
    intro eq
    have ele : C.e l e := eq.symm ▸ elp
    exact C.no4 eea eai eil ele nei nal
  have nip : i ≠ p := tp.symm
  have njp : j ≠ p := by
    intro eq
    have elj : C.e l j := eq.symm ▸ elp
    exact C.block5 (C.sym ebj) (C.sym eab) eai eil elj (Ne.symm naj) nbi nal gj gl
  have nkp : k ≠ p := by
    intro eq
    have elk : C.e l k := eq.symm ▸ elp
    exact C.no6 (C.sym edk) ede eea eai eil elk (Ne.symm ndk) (Ne.symm nek) (Ne.symm nak) (Ne.symm nik) nkl nde (Ne.symm nad) ndi ndl (Ne.symm nae) nei nel nai nal nil
  have nlp : l ≠ p := C.ne elp
  have nmp : m ≠ p := by
    intro eq
    have elm : C.e l m := eq.symm ▸ elp
    exact C.no6 (C.sym ejm) (C.sym ebj) (C.sym eab) eai eil elm (Ne.symm njm) (Ne.symm nbm) (Ne.symm nam) (Ne.symm nim) (Ne.symm nlm) (Ne.symm nbj) (Ne.symm naj) (Ne.symm nij) njl (Ne.symm nab) nbi nbl nai nal nil
  have nnp : n ≠ p := by
    intro eq
    have eln : C.e l n := eq.symm ▸ elp
    exact C.no8 (C.sym ekn) (C.sym edk) (C.sym ecd) (C.sym ebc) (C.sym eab) eai eil eln (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nkn), (notCons ⟨(Ne.symm ndn), (notCons ⟨(Ne.symm ncn), (notCons ⟨(Ne.symm nbn), (notCons ⟨(Ne.symm nan), (notCons ⟨(Ne.symm nin), (notCons ⟨(Ne.symm nln), List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm ndk), (notCons ⟨(Ne.symm nck), (notCons ⟨(Ne.symm nbk), (notCons ⟨(Ne.symm nak), (notCons ⟨(Ne.symm nik), (notCons ⟨nkl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm ncd), (notCons ⟨(Ne.symm nbd), (notCons ⟨(Ne.symm nad), (notCons ⟨ndi, (notCons ⟨ndl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nbc), (notCons ⟨(Ne.symm nac), (notCons ⟨nci, (notCons ⟨ncl, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nab), (notCons ⟨nbi, (notCons ⟨nbl, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nai, (notCons ⟨nal, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nil, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have gp : ¬ C.bad p := C.few nab nad nap nbd nbp ndp ha hb hd
  have bound := C.small [a,b,c,d,e,i,j,k,l,m,n,p] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, (notCons ⟨nam, (notCons ⟨nan, (notCons ⟨nap, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, (notCons ⟨nbm, (notCons ⟨nbn, (notCons ⟨nbp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, (notCons ⟨ncm, (notCons ⟨ncn, (notCons ⟨ncp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, (notCons ⟨ndm, (notCons ⟨ndn, (notCons ⟨ndp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, (notCons ⟨nem, (notCons ⟨nen, (notCons ⟨nep, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, (notCons ⟨nim, (notCons ⟨nin, (notCons ⟨nip, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, (notCons ⟨njm, (notCons ⟨njn, (notCons ⟨njp, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, (notCons ⟨nkm, (notCons ⟨nkn, (notCons ⟨nkp, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nlm, (notCons ⟨nln, (notCons ⟨nlp, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nmn, (notCons ⟨nmp, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nnp, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

private lemma no5 {a b c d e : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eea : C.e e a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e)
    (ncd : c ≠ d) (nce : c ≠ e)
    (nde : d ≠ e)
    : False := by
  have p0 := C.block5 eab ebc ecd ede eea nac nbd nce
  have p1 := C.block5 ebc ecd ede eea eab nbd nce (Ne.symm nad)
  have p2 := C.block5 ecd ede eea eab ebc nce (Ne.symm nad) (Ne.symm nbe)
  have p3 := C.block5 ede eea eab ebc ecd (Ne.symm nad) (Ne.symm nbe) nac
  have p4 := C.block5 eea eab ebc ecd ede (Ne.symm nbe) nac nbd
  have fiveLine0 := C.fiveLine eab ebc ecd ede eea nab nac nad nae nbc nbd nbe ncd nce nde
  have fiveLine1 := C.fiveLine ebc ecd ede eea eab nbc nbd nbe (Ne.symm nab) ncd nce (Ne.symm nac) nde (Ne.symm nad) (Ne.symm nae)
  have fiveLine2 := C.fiveLine ecd ede eea eab ebc ncd nce (Ne.symm nac) (Ne.symm nbc) nde (Ne.symm nad) (Ne.symm nbd) (Ne.symm nae) (Ne.symm nbe) nab
  have fiveLine3 := C.fiveLine ede eea eab ebc ecd nde (Ne.symm nad) (Ne.symm nbd) (Ne.symm ncd) (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) nab nac nbc
  have fiveLine4 := C.fiveLine eea eab ebc ecd ede (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) (Ne.symm nde) nab nac nad nbc nbd ncd
  have fiveGap0 := C.fiveGap eab ebc ecd ede eea nab nac nad nae nbc nbd nbe ncd nce nde
  have fiveGap1 := C.fiveGap ebc ecd ede eea eab nbc nbd nbe (Ne.symm nab) ncd nce (Ne.symm nac) nde (Ne.symm nad) (Ne.symm nae)
  have fiveGap2 := C.fiveGap ecd ede eea eab ebc ncd nce (Ne.symm nac) (Ne.symm nbc) nde (Ne.symm nad) (Ne.symm nbd) (Ne.symm nae) (Ne.symm nbe) nab
  have fiveGap3 := C.fiveGap ede eea eab ebc ecd nde (Ne.symm nad) (Ne.symm nbd) (Ne.symm ncd) (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) nab nac nbc
  have fiveGap4 := C.fiveGap eea eab ebc ecd ede (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) (Ne.symm nde) nab nac nad nbc nbd ncd
  by_cases ha : C.bad a
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        exact fiveLine0 ha hb hc
      ·
        by_cases hd : C.bad d
        ·
          exact fiveGap0 ha hb hd
        ·
          exact p3 hd hc
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          exact fiveGap2 hc hd ha
        ·
          by_cases he : C.bad e
          ·
            exact fiveGap4 he ha hc
          ·
            exact p4 he hd
      ·
        exact p2 hc hb
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          exact fiveLine1 hb hc hd
        ·
          by_cases he : C.bad e
          ·
            exact fiveGap1 hb hc he
          ·
            exact p0 ha he
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact fiveGap3 hd he hb
          ·
            exact p0 ha he
        ·
          exact p3 hd hc
    ·
      exact p1 hb ha

-- On a heptagon, two of the three outside arms can be prolonged twice.
private lemma sevenLine {a b c d e f g : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eef : C.e e f) (efg : C.e f g) (ega : C.e g a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f) (nag : a ≠ g)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f) (nbg : b ≠ g)
    (ncd : c ≠ d) (nce : c ≠ e) (ncf : c ≠ f) (ncg : c ≠ g)
    (nde : d ≠ e) (ndf : d ≠ f) (ndg : d ≠ g)
    (nef : e ≠ f) (neg : e ≠ g)
    (nfg : f ≠ g)
    (ha : C.bad a) (hb : C.bad b) (hc : C.bad c)
    : False := by
  obtain ⟨i, eai, ti, ui⟩ := C.split ega eab (Ne.symm nbg) ha
  have nai : a ≠ i := C.ne eai
  have nbi : b ≠ i := ui.symm
  have nci : c ≠ i := by
    intro eq
    have eac : C.e a c := eq.symm ▸ eai
    exact C.no3 (C.sym ebc) (C.sym eab) eac
  have ndi : d ≠ i := by
    intro eq
    have ead : C.e a d := eq.symm ▸ eai
    exact C.no4 (C.sym ecd) (C.sym ebc) (C.sym eab) ead (Ne.symm nbd) (Ne.symm nac)
  have nei : e ≠ i := by
    intro eq
    have eae : C.e a e := eq.symm ▸ eai
    exact C.no4 eef efg ega eae neg (Ne.symm naf)
  have nfi : f ≠ i := by
    intro eq
    have eaf : C.e a f := eq.symm ▸ eai
    exact C.no3 efg ega eaf
  have ngi : g ≠ i := ti.symm
  obtain ⟨j, ebj, tj, uj⟩ := C.split eab ebc nac hb
  have naj : a ≠ j := tj.symm
  have nbj : b ≠ j := C.ne ebj
  have ncj : c ≠ j := uj.symm
  have ndj : d ≠ j := by
    intro eq
    have ebd : C.e b d := eq.symm ▸ ebj
    exact C.no3 (C.sym ecd) (C.sym ebc) ebd
  have nej : e ≠ j := by
    intro eq
    have ebe : C.e b e := eq.symm ▸ ebj
    exact C.no4 (C.sym ede) (C.sym ecd) (C.sym ebc) ebe (Ne.symm nce) (Ne.symm nbd)
  have nfj : f ≠ j := by
    intro eq
    have ebf : C.e b f := eq.symm ▸ ebj
    exact C.no4 efg ega eab ebf (Ne.symm naf) (Ne.symm nbg)
  have ngj : g ≠ j := by
    intro eq
    have ebg : C.e b g := eq.symm ▸ ebj
    exact C.no3 ega eab ebg
  have nij : i ≠ j := by
    intro eq
    have ebi : C.e b i := eq.symm ▸ ebj
    exact C.no3 (C.sym eai) eab ebi
  obtain ⟨k, eck, tk, uk⟩ := C.split ebc ecd nbd hc
  have nak : a ≠ k := by
    intro eq
    have eca : C.e c a := eq.symm ▸ eck
    exact C.no3 eab ebc eca
  have nbk : b ≠ k := tk.symm
  have nck : c ≠ k := C.ne eck
  have ndk : d ≠ k := uk.symm
  have nek : e ≠ k := by
    intro eq
    have ece : C.e c e := eq.symm ▸ eck
    exact C.no3 (C.sym ede) (C.sym ecd) ece
  have nfk : f ≠ k := by
    intro eq
    have ecf : C.e c f := eq.symm ▸ eck
    exact C.no4 (C.sym eef) (C.sym ede) (C.sym ecd) ecf (Ne.symm ndf) (Ne.symm nce)
  have ngk : g ≠ k := by
    intro eq
    have ecg : C.e c g := eq.symm ▸ eck
    exact C.no4 ega eab ebc ecg (Ne.symm nbg) nac
  have nik : i ≠ k := by
    intro eq
    have eci : C.e c i := eq.symm ▸ eck
    exact C.no4 (C.sym eai) eab ebc eci (Ne.symm nbi) nac
  have njk : j ≠ k := by
    intro eq
    have ecj : C.e c j := eq.symm ▸ eck
    exact C.no3 (C.sym ebj) ebc ecj
  obtain ⟨l, eil, tl⟩ := C.step eai
  have nal : a ≠ l := tl.symm
  have nbl : b ≠ l := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eil
    exact C.no3 (C.sym eab) eai eib
  have ncl : c ≠ l := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eil
    exact C.no4 (C.sym ebc) (C.sym eab) eai eic (Ne.symm nac) nbi
  have ndl : d ≠ l := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eil
    exact C.no5 (C.sym ecd) (C.sym ebc) (C.sym eab) eai eid (Ne.symm ncd) (Ne.symm nbd) (Ne.symm nad) ndi (Ne.symm nbc) (Ne.symm nac) nci (Ne.symm nab) nbi nai
  have nel : e ≠ l := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eil
    exact C.no5 eef efg ega eai eie nef neg (Ne.symm nae) nei nfg (Ne.symm naf) nfi (Ne.symm nag) ngi nai
  have nfl : f ≠ l := by
    intro eq
    have eif : C.e i f := eq.symm ▸ eil
    exact C.no4 efg ega eai eif (Ne.symm naf) ngi
  have ngl : g ≠ l := by
    intro eq
    have eig : C.e i g := eq.symm ▸ eil
    exact C.no3 ega eai eig
  have nil : i ≠ l := C.ne eil
  have njl : j ≠ l := by
    intro eq
    have eij : C.e i j := eq.symm ▸ eil
    exact C.no4 (C.sym ebj) (C.sym eab) eai eij (Ne.symm naj) nbi
  have nkl : k ≠ l := by
    intro eq
    have eik : C.e i k := eq.symm ▸ eil
    exact C.no5 (C.sym eck) (C.sym ebc) (C.sym eab) eai eik (Ne.symm nck) (Ne.symm nbk) (Ne.symm nak) (Ne.symm nik) (Ne.symm nbc) (Ne.symm nac) nci (Ne.symm nab) nbi nai
  obtain ⟨m, ejm, tm⟩ := C.step ebj
  have nam : a ≠ m := by
    intro eq
    have eja : C.e j a := eq.symm ▸ ejm
    exact C.no3 eab ebj eja
  have nbm : b ≠ m := tm.symm
  have ncm : c ≠ m := by
    intro eq
    have ejc : C.e j c := eq.symm ▸ ejm
    exact C.no3 (C.sym ebc) ebj ejc
  have ndm : d ≠ m := by
    intro eq
    have ejd : C.e j d := eq.symm ▸ ejm
    exact C.no4 (C.sym ecd) (C.sym ebc) ebj ejd (Ne.symm nbd) ncj
  have nem : e ≠ m := by
    intro eq
    have eje : C.e j e := eq.symm ▸ ejm
    exact C.no5 (C.sym ede) (C.sym ecd) (C.sym ebc) ebj eje (Ne.symm nde) (Ne.symm nce) (Ne.symm nbe) nej (Ne.symm ncd) (Ne.symm nbd) ndj (Ne.symm nbc) ncj nbj
  have nfm : f ≠ m := by
    intro eq
    have ejf : C.e j f := eq.symm ▸ ejm
    exact C.no5 efg ega eab ebj ejf nfg (Ne.symm naf) (Ne.symm nbf) nfj (Ne.symm nag) (Ne.symm nbg) ngj nab naj nbj
  have ngm : g ≠ m := by
    intro eq
    have ejg : C.e j g := eq.symm ▸ ejm
    exact C.no4 ega eab ebj ejg (Ne.symm nbg) naj
  have nim : i ≠ m := by
    intro eq
    have eji : C.e j i := eq.symm ▸ ejm
    exact C.no4 (C.sym eai) eab ebj eji (Ne.symm nbi) naj
  have njm : j ≠ m := C.ne ejm
  have nkm : k ≠ m := by
    intro eq
    have ejk : C.e j k := eq.symm ▸ ejm
    exact C.no4 (C.sym eck) (C.sym ebc) ebj ejk (Ne.symm nbk) ncj
  have nlm : l ≠ m := by
    intro eq
    have ejl : C.e j l := eq.symm ▸ ejm
    exact C.no5 (C.sym eil) (C.sym eai) eab ebj ejl (Ne.symm nil) (Ne.symm nal) (Ne.symm nbl) (Ne.symm njl) (Ne.symm nai) (Ne.symm nbi) nij nab naj nbj
  have bound := C.small [a,b,c,d,e,f,g,i,j,k,l,m] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨naf, (notCons ⟨nag, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, (notCons ⟨nam, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, (notCons ⟨nbm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, (notCons ⟨ncm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, (notCons ⟨ndm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, (notCons ⟨nem, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfi, (notCons ⟨nfj, (notCons ⟨nfk, (notCons ⟨nfl, (notCons ⟨nfm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngi, (notCons ⟨ngj, (notCons ⟨ngk, (notCons ⟨ngl, (notCons ⟨ngm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, (notCons ⟨nim, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, (notCons ⟨njm, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, (notCons ⟨nkm, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nlm, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

private lemma sevenGap {a b c d e f g : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eef : C.e e f) (efg : C.e f g) (ega : C.e g a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f) (nag : a ≠ g)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f) (nbg : b ≠ g)
    (ncd : c ≠ d) (nce : c ≠ e) (ncf : c ≠ f) (ncg : c ≠ g)
    (nde : d ≠ e) (ndf : d ≠ f) (ndg : d ≠ g)
    (nef : e ≠ f) (neg : e ≠ g)
    (nfg : f ≠ g)
    (ha : C.bad a) (hc : C.bad c) (he : C.bad e)
    : False := by
  obtain ⟨i, eai, ti, ui⟩ := C.split ega eab (Ne.symm nbg) ha
  have nai : a ≠ i := C.ne eai
  have nbi : b ≠ i := ui.symm
  have nci : c ≠ i := by
    intro eq
    have eac : C.e a c := eq.symm ▸ eai
    exact C.no3 (C.sym ebc) (C.sym eab) eac
  have ndi : d ≠ i := by
    intro eq
    have ead : C.e a d := eq.symm ▸ eai
    exact C.no4 (C.sym ecd) (C.sym ebc) (C.sym eab) ead (Ne.symm nbd) (Ne.symm nac)
  have nei : e ≠ i := by
    intro eq
    have eae : C.e a e := eq.symm ▸ eai
    exact C.no4 eef efg ega eae neg (Ne.symm naf)
  have nfi : f ≠ i := by
    intro eq
    have eaf : C.e a f := eq.symm ▸ eai
    exact C.no3 efg ega eaf
  have ngi : g ≠ i := ti.symm
  obtain ⟨j, ecj, tj, uj⟩ := C.split ebc ecd nbd hc
  have naj : a ≠ j := by
    intro eq
    have eca : C.e c a := eq.symm ▸ ecj
    exact C.no3 eab ebc eca
  have nbj : b ≠ j := tj.symm
  have ncj : c ≠ j := C.ne ecj
  have ndj : d ≠ j := uj.symm
  have nej : e ≠ j := by
    intro eq
    have ece : C.e c e := eq.symm ▸ ecj
    exact C.no3 (C.sym ede) (C.sym ecd) ece
  have nfj : f ≠ j := by
    intro eq
    have ecf : C.e c f := eq.symm ▸ ecj
    exact C.no4 (C.sym eef) (C.sym ede) (C.sym ecd) ecf (Ne.symm ndf) (Ne.symm nce)
  have ngj : g ≠ j := by
    intro eq
    have ecg : C.e c g := eq.symm ▸ ecj
    exact C.no4 ega eab ebc ecg (Ne.symm nbg) nac
  have nij : i ≠ j := by
    intro eq
    have eci : C.e c i := eq.symm ▸ ecj
    exact C.no4 (C.sym eai) eab ebc eci (Ne.symm nbi) nac
  obtain ⟨k, eek, tk, uk⟩ := C.split ede eef ndf he
  have nak : a ≠ k := by
    intro eq
    have eea : C.e e a := eq.symm ▸ eek
    exact C.no4 (C.sym ega) (C.sym efg) (C.sym eef) eea naf (Ne.symm neg)
  have nbk : b ≠ k := by
    intro eq
    have eeb : C.e e b := eq.symm ▸ eek
    exact C.no4 ebc ecd ede eeb nbd nce
  have nck : c ≠ k := by
    intro eq
    have eec : C.e e c := eq.symm ▸ eek
    exact C.no3 ecd ede eec
  have ndk : d ≠ k := tk.symm
  have nek : e ≠ k := C.ne eek
  have nfk : f ≠ k := uk.symm
  have ngk : g ≠ k := by
    intro eq
    have eeg : C.e e g := eq.symm ▸ eek
    exact C.no3 (C.sym efg) (C.sym eef) eeg
  have nik : i ≠ k := by
    intro eq
    have eei : C.e e i := eq.symm ▸ eek
    exact C.no5 (C.sym eai) (C.sym ega) (C.sym efg) (C.sym eef) eei (Ne.symm nai) (Ne.symm ngi) (Ne.symm nfi) (Ne.symm nei) nag naf nae (Ne.symm nfg) (Ne.symm neg) (Ne.symm nef)
  have njk : j ≠ k := by
    intro eq
    have eej : C.e e j := eq.symm ▸ eek
    exact C.no4 (C.sym ecj) ecd ede eej (Ne.symm ndj) nce
  obtain ⟨l, eil, tl⟩ := C.step eai
  have nal : a ≠ l := tl.symm
  have nbl : b ≠ l := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eil
    exact C.no3 (C.sym eab) eai eib
  have ncl : c ≠ l := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eil
    exact C.no4 (C.sym ebc) (C.sym eab) eai eic (Ne.symm nac) nbi
  have ndl : d ≠ l := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eil
    exact C.no5 (C.sym ecd) (C.sym ebc) (C.sym eab) eai eid (Ne.symm ncd) (Ne.symm nbd) (Ne.symm nad) ndi (Ne.symm nbc) (Ne.symm nac) nci (Ne.symm nab) nbi nai
  have nel : e ≠ l := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eil
    exact C.no5 eef efg ega eai eie nef neg (Ne.symm nae) nei nfg (Ne.symm naf) nfi (Ne.symm nag) ngi nai
  have nfl : f ≠ l := by
    intro eq
    have eif : C.e i f := eq.symm ▸ eil
    exact C.no4 efg ega eai eif (Ne.symm naf) ngi
  have ngl : g ≠ l := by
    intro eq
    have eig : C.e i g := eq.symm ▸ eil
    exact C.no3 ega eai eig
  have nil : i ≠ l := C.ne eil
  have njl : j ≠ l := by
    intro eq
    have eij : C.e i j := eq.symm ▸ eil
    exact C.no5 (C.sym ecj) (C.sym ebc) (C.sym eab) eai eij (Ne.symm ncj) (Ne.symm nbj) (Ne.symm naj) (Ne.symm nij) (Ne.symm nbc) (Ne.symm nac) nci (Ne.symm nab) nbi nai
  have nkl : k ≠ l := by
    intro eq
    have eik : C.e i k := eq.symm ▸ eil
    exact C.no6 (C.sym eek) eef efg ega eai eik (Ne.symm nek) (Ne.symm nfk) (Ne.symm ngk) (Ne.symm nak) (Ne.symm nik) nef neg (Ne.symm nae) nei nfg (Ne.symm naf) nfi (Ne.symm nag) ngi nai
  obtain ⟨m, ejm, tm⟩ := C.step ecj
  have nam : a ≠ m := by
    intro eq
    have eja : C.e j a := eq.symm ▸ ejm
    exact C.no4 eab ebc ecj eja nac nbj
  have nbm : b ≠ m := by
    intro eq
    have ejb : C.e j b := eq.symm ▸ ejm
    exact C.no3 ebc ecj ejb
  have ncm : c ≠ m := tm.symm
  have ndm : d ≠ m := by
    intro eq
    have ejd : C.e j d := eq.symm ▸ ejm
    exact C.no3 (C.sym ecd) ecj ejd
  have nem : e ≠ m := by
    intro eq
    have eje : C.e j e := eq.symm ▸ ejm
    exact C.no4 (C.sym ede) (C.sym ecd) ecj eje (Ne.symm nce) ndj
  have nfm : f ≠ m := by
    intro eq
    have ejf : C.e j f := eq.symm ▸ ejm
    exact C.no5 (C.sym eef) (C.sym ede) (C.sym ecd) ecj ejf (Ne.symm nef) (Ne.symm ndf) (Ne.symm ncf) nfj (Ne.symm nde) (Ne.symm nce) nej (Ne.symm ncd) ndj ncj
  have ngm : g ≠ m := by
    intro eq
    have ejg : C.e j g := eq.symm ▸ ejm
    exact C.no5 ega eab ebc ecj ejg (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) ngj nab nac naj nbc nbj ncj
  have nim : i ≠ m := by
    intro eq
    have eji : C.e j i := eq.symm ▸ ejm
    exact C.no5 (C.sym eai) eab ebc ecj eji (Ne.symm nai) (Ne.symm nbi) (Ne.symm nci) nij nab nac naj nbc nbj ncj
  have njm : j ≠ m := C.ne ejm
  have nkm : k ≠ m := by
    intro eq
    have ejk : C.e j k := eq.symm ▸ ejm
    exact C.no5 (C.sym eek) (C.sym ede) (C.sym ecd) ecj ejk (Ne.symm nek) (Ne.symm ndk) (Ne.symm nck) (Ne.symm njk) (Ne.symm nde) (Ne.symm nce) nej (Ne.symm ncd) ndj ncj
  have nlm : l ≠ m := by
    intro eq
    have ejl : C.e j l := eq.symm ▸ ejm
    exact C.no6 (C.sym eil) (C.sym eai) eab ebc ecj ejl (Ne.symm nil) (Ne.symm nal) (Ne.symm nbl) (Ne.symm ncl) (Ne.symm njl) (Ne.symm nai) (Ne.symm nbi) (Ne.symm nci) nij nab nac naj nbc nbj ncj
  have bound := C.small [a,b,c,d,e,f,g,i,j,k,l,m] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨naf, (notCons ⟨nag, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, (notCons ⟨nam, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, (notCons ⟨nbm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, (notCons ⟨ncm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, (notCons ⟨ndm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, (notCons ⟨nem, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfi, (notCons ⟨nfj, (notCons ⟨nfk, (notCons ⟨nfl, (notCons ⟨nfm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngi, (notCons ⟨ngj, (notCons ⟨ngk, (notCons ⟨ngl, (notCons ⟨ngm, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, (notCons ⟨nim, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, (notCons ⟨njm, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, (notCons ⟨nkm, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nlm, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

private lemma no7 {a b c d e f g : V}
    (eab : C.e a b) (ebc : C.e b c) (ecd : C.e c d) (ede : C.e d e) (eef : C.e e f) (efg : C.e f g) (ega : C.e g a)
    (nab : a ≠ b) (nac : a ≠ c) (nad : a ≠ d) (nae : a ≠ e) (naf : a ≠ f) (nag : a ≠ g)
    (nbc : b ≠ c) (nbd : b ≠ d) (nbe : b ≠ e) (nbf : b ≠ f) (nbg : b ≠ g)
    (ncd : c ≠ d) (nce : c ≠ e) (ncf : c ≠ f) (ncg : c ≠ g)
    (nde : d ≠ e) (ndf : d ≠ f) (ndg : d ≠ g)
    (nef : e ≠ f) (neg : e ≠ g)
    (nfg : f ≠ g)
    : False := by
  have p0 := C.far eab ebc ecd ede nac nbd nce
  have q0 := C.near eab
  have p1 := C.far ebc ecd ede eef nbd nce ndf
  have q1 := C.near ebc
  have p2 := C.far ecd ede eef efg nce ndf neg
  have q2 := C.near ecd
  have p3 := C.far ede eef efg ega ndf neg (Ne.symm naf)
  have q3 := C.near ede
  have p4 := C.far eef efg ega eab neg (Ne.symm naf) (Ne.symm nbg)
  have q4 := C.near eef
  have p5 := C.far efg ega eab ebc (Ne.symm naf) (Ne.symm nbg) nac
  have q5 := C.near efg
  have p6 := C.far ega eab ebc ecd (Ne.symm nbg) nac nbd
  have q6 := C.near ega
  have sevenLine0 := C.sevenLine eab ebc ecd ede eef efg ega nab nac nad nae naf nag nbc nbd nbe nbf nbg ncd nce ncf ncg nde ndf ndg nef neg nfg
  have sevenLine1 := C.sevenLine ebc ecd ede eef efg ega eab nbc nbd nbe nbf nbg (Ne.symm nab) ncd nce ncf ncg (Ne.symm nac) nde ndf ndg (Ne.symm nad) nef neg (Ne.symm nae) nfg (Ne.symm naf) (Ne.symm nag)
  have sevenLine2 := C.sevenLine ecd ede eef efg ega eab ebc ncd nce ncf ncg (Ne.symm nac) (Ne.symm nbc) nde ndf ndg (Ne.symm nad) (Ne.symm nbd) nef neg (Ne.symm nae) (Ne.symm nbe) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm nag) (Ne.symm nbg) nab
  have sevenLine3 := C.sevenLine ede eef efg ega eab ebc ecd nde ndf ndg (Ne.symm nad) (Ne.symm nbd) (Ne.symm ncd) nef neg (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) nab nac nbc
  have sevenLine4 := C.sevenLine eef efg ega eab ebc ecd ede nef neg (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) (Ne.symm nde) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm ndf) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) nab nac nad nbc nbd ncd
  have sevenLine5 := C.sevenLine efg ega eab ebc ecd ede eef nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm ndf) (Ne.symm nef) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) (Ne.symm neg) nab nac nad nae nbc nbd nbe ncd nce nde
  have sevenLine6 := C.sevenLine ega eab ebc ecd ede eef efg (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) (Ne.symm neg) (Ne.symm nfg) nab nac nad nae naf nbc nbd nbe nbf ncd nce ncf nde ndf nef
  have sevenGap0 := C.sevenGap eab ebc ecd ede eef efg ega nab nac nad nae naf nag nbc nbd nbe nbf nbg ncd nce ncf ncg nde ndf ndg nef neg nfg
  have sevenGap1 := C.sevenGap ebc ecd ede eef efg ega eab nbc nbd nbe nbf nbg (Ne.symm nab) ncd nce ncf ncg (Ne.symm nac) nde ndf ndg (Ne.symm nad) nef neg (Ne.symm nae) nfg (Ne.symm naf) (Ne.symm nag)
  have sevenGap2 := C.sevenGap ecd ede eef efg ega eab ebc ncd nce ncf ncg (Ne.symm nac) (Ne.symm nbc) nde ndf ndg (Ne.symm nad) (Ne.symm nbd) nef neg (Ne.symm nae) (Ne.symm nbe) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm nag) (Ne.symm nbg) nab
  have sevenGap3 := C.sevenGap ede eef efg ega eab ebc ecd nde ndf ndg (Ne.symm nad) (Ne.symm nbd) (Ne.symm ncd) nef neg (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) nab nac nbc
  have sevenGap4 := C.sevenGap eef efg ega eab ebc ecd ede nef neg (Ne.symm nae) (Ne.symm nbe) (Ne.symm nce) (Ne.symm nde) nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm ndf) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) nab nac nad nbc nbd ncd
  have sevenGap5 := C.sevenGap efg ega eab ebc ecd ede eef nfg (Ne.symm naf) (Ne.symm nbf) (Ne.symm ncf) (Ne.symm ndf) (Ne.symm nef) (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) (Ne.symm neg) nab nac nad nae nbc nbd nbe ncd nce nde
  have sevenGap6 := C.sevenGap ega eab ebc ecd ede eef efg (Ne.symm nag) (Ne.symm nbg) (Ne.symm ncg) (Ne.symm ndg) (Ne.symm neg) (Ne.symm nfg) nab nac nad nae naf nbc nbd nbe nbf ncd nce ncf nde ndf nef
  have f4 := C.few nab nad nae nbd nbe nde
  have f7 := C.few nab nae naf nbe nbf nef
  have f12 := C.few nac nad nag ncd ncg ndg
  have f17 := C.few nad nae nag nde ndg neg
  have f23 := C.few nbc nbe nbf nce ncf nef
  have f25 := C.few nbc nbf nbg ncf ncg nfg
  have f32 := C.few ncd ncf ncg ndf ndg nfg
  by_cases ha : C.bad a
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        exact sevenLine0 ha hb hc
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact f4 ha hb hd he
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap1 hb hd hf
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine6 hg ha hb
              ·
                exact q5 hf hg ((p5 hf hc).trans (p2 hc hg))
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f7 ha hb he hf
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap4 he hg hb
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine5 hf hg ha
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine6 hg ha hb
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact sevenGap0 ha hc he
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap3 hd hf ha
            ·
              exact q4 he hf ((p4 he hb).trans (p1 hb hf))
        ·
          by_cases he : C.bad e
          ·
            exact sevenGap0 ha hc he
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap5 hf ha hc
            ·
              exact q4 he hf ((p4 he hb).trans (p1 hb hf))
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact sevenLine3 hd he hf
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap3 hd hf ha
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine4 he hf hg
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine5 hf hg ha
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
  ·
    by_cases hb : C.bad b
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          exact sevenLine1 hb hc hd
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact f23 hb hc he hf
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap2 hc he hg
              ·
                exact q6 hg ha ((p6 hg hd).trans (p3 hd ha))
          ·
            exact q3 hd he ((p3 hd ha).trans (p0 ha he))
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap1 hb hd hf
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap4 he hg hb
              ·
                exact q5 hf hg ((p5 hf hc).trans (p2 hc hg))
          ·
            by_cases hf : C.bad f
            ·
              exact sevenGap1 hb hd hf
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap6 hg hb hd
              ·
                exact q5 hf hg ((p5 hf hc).trans (p2 hc hg))
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine4 he hf hg
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap4 he hg hb
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
          ·
            exact q3 hd he ((p3 hd ha).trans (p0 ha he))
    ·
      by_cases hc : C.bad c
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            exact sevenLine2 hc hd he
          ·
            exact q0 ha hb ((p0 ha he).trans (p4 he hb))
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap2 hc he hg
              ·
                exact q6 hg ha ((p6 hg hd).trans (p3 hd ha))
            ·
              by_cases hg : C.bad g
              ·
                exact sevenGap2 hc he hg
              ·
                exact q6 hg ha ((p6 hg hd).trans (p3 hd ha))
          ·
            exact q0 ha hb ((p0 ha he).trans (p4 he hb))
      ·
        by_cases hd : C.bad d
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              exact sevenLine3 hd he hf
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
          ·
            exact q0 ha hb ((p0 ha he).trans (p4 he hb))
        ·
          by_cases he : C.bad e
          ·
            by_cases hf : C.bad f
            ·
              by_cases hg : C.bad g
              ·
                exact sevenLine4 he hf hg
              ·
                exact q2 hc hd ((p2 hc hg).trans (p6 hg hd))
            ·
              exact q1 hb hc ((p1 hb hf).trans (p5 hf hc))
          ·
            exact q0 ha hb ((p0 ha he).trans (p4 he hb))

-- A vertex without a label starts three arms of length four.
private lemma allGood (a : V) : ¬ C.bad a := by
  intro ha
  obtain ⟨b,eab⟩ := C.startBad a ha
  have nab := C.ne eab
  obtain ⟨c, eac, tc⟩ := C.step (C.sym eab)
  have nac : a ≠ c := C.ne eac
  have nbc : b ≠ c := tc.symm
  obtain ⟨d, ead, td, ud⟩ := C.split (C.sym eab) eac nbc ha
  have nad : a ≠ d := C.ne ead
  have nbd : b ≠ d := td.symm
  have ncd : c ≠ d := ud.symm
  obtain ⟨e, ebe, te⟩ := C.step eab
  have nae : a ≠ e := te.symm
  have nbe : b ≠ e := C.ne ebe
  have nce : c ≠ e := by
    intro eq
    have ebc : C.e b c := eq.symm ▸ ebe
    exact C.no3 (C.sym eac) eab ebc
  have nde : d ≠ e := by
    intro eq
    have ebd : C.e b d := eq.symm ▸ ebe
    exact C.no3 (C.sym ead) eab ebd
  obtain ⟨f, eef, tf⟩ := C.step ebe
  have naf : a ≠ f := by
    intro eq
    have eea : C.e e a := eq.symm ▸ eef
    exact C.no3 eab ebe eea
  have nbf : b ≠ f := tf.symm
  have ncf : c ≠ f := by
    intro eq
    have eec : C.e e c := eq.symm ▸ eef
    exact C.no4 (C.sym eac) eab ebe eec (Ne.symm nbc) nae
  have ndf : d ≠ f := by
    intro eq
    have eed : C.e e d := eq.symm ▸ eef
    exact C.no4 (C.sym ead) eab ebe eed (Ne.symm nbd) nae
  have nef : e ≠ f := C.ne eef
  obtain ⟨g, efg, tg⟩ := C.step eef
  have nag : a ≠ g := by
    intro eq
    have efa : C.e f a := eq.symm ▸ efg
    exact C.no4 eab ebe eef efa nae nbf
  have nbg : b ≠ g := by
    intro eq
    have efb : C.e f b := eq.symm ▸ efg
    exact C.no3 ebe eef efb
  have ncg : c ≠ g := by
    intro eq
    have efc : C.e f c := eq.symm ▸ efg
    exact C.no5 (C.sym eac) eab ebe eef efc (Ne.symm nac) (Ne.symm nbc) nce ncf nab nae naf nbe nbf nef
  have ndg : d ≠ g := by
    intro eq
    have efd : C.e f d := eq.symm ▸ efg
    exact C.no5 (C.sym ead) eab ebe eef efd (Ne.symm nad) (Ne.symm nbd) nde ndf nab nae naf nbe nbf nef
  have neg : e ≠ g := tg.symm
  have nfg : f ≠ g := C.ne efg
  obtain ⟨h, ech, th⟩ := C.step eac
  have nah : a ≠ h := th.symm
  have nbh : b ≠ h := by
    intro eq
    have ecb : C.e c b := eq.symm ▸ ech
    exact C.no3 (C.sym eab) eac ecb
  have nch : c ≠ h := C.ne ech
  have ndh : d ≠ h := by
    intro eq
    have ecd : C.e c d := eq.symm ▸ ech
    exact C.no3 (C.sym ead) eac ecd
  have neh : e ≠ h := by
    intro eq
    have ece : C.e c e := eq.symm ▸ ech
    exact C.no4 (C.sym ebe) (C.sym eab) eac ece (Ne.symm nae) nbc
  have nfh : f ≠ h := by
    intro eq
    have ecf : C.e c f := eq.symm ▸ ech
    exact C.no5 (C.sym eef) (C.sym ebe) (C.sym eab) eac ecf (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ncf) (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) (Ne.symm nab) nbc nac
  have ngh : g ≠ h := by
    intro eq
    have ecg : C.e c g := eq.symm ▸ ech
    exact C.no6 (C.sym efg) (C.sym eef) (C.sym ebe) (C.sym eab) eac ecg (Ne.symm nfg) (Ne.symm neg) (Ne.symm nbg) (Ne.symm nag) (Ne.symm ncg) (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ncf) (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) (Ne.symm nab) nbc nac
  obtain ⟨i, ehi, ti⟩ := C.step ech
  have nai : a ≠ i := by
    intro eq
    have eha : C.e h a := eq.symm ▸ ehi
    exact C.no3 eac ech eha
  have nbi : b ≠ i := by
    intro eq
    have ehb : C.e h b := eq.symm ▸ ehi
    exact C.no4 (C.sym eab) eac ech ehb nbc nah
  have nci : c ≠ i := ti.symm
  have ndi : d ≠ i := by
    intro eq
    have ehd : C.e h d := eq.symm ▸ ehi
    exact C.no4 (C.sym ead) eac ech ehd (Ne.symm ncd) nah
  have nei : e ≠ i := by
    intro eq
    have ehe : C.e h e := eq.symm ▸ ehi
    exact C.no5 (C.sym ebe) (C.sym eab) eac ech ehe (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) neh (Ne.symm nab) nbc nbh nac nah nch
  have nfi : f ≠ i := by
    intro eq
    have ehf : C.e h f := eq.symm ▸ ehi
    exact C.no6 (C.sym eef) (C.sym ebe) (C.sym eab) eac ech ehf (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ncf) nfh (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) neh (Ne.symm nab) nbc nbh nac nah nch
  have ngi : g ≠ i := by
    intro eq
    have ehg : C.e h g := eq.symm ▸ ehi
    exact C.no7 (C.sym efg) (C.sym eef) (C.sym ebe) (C.sym eab) eac ech ehg (Ne.symm nfg) (Ne.symm neg) (Ne.symm nbg) (Ne.symm nag) (Ne.symm ncg) ngh (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ncf) nfh (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) neh (Ne.symm nab) nbc nbh nac nah nch
  have nhi : h ≠ i := C.ne ehi
  obtain ⟨j, eij, tj⟩ := C.step ehi
  have naj : a ≠ j := by
    intro eq
    have eia : C.e i a := eq.symm ▸ eij
    exact C.no4 eac ech ehi eia nah nci
  have nbj : b ≠ j := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eij
    exact C.no5 (C.sym eab) eac ech ehi eib (Ne.symm nab) nbc nbh nbi nac nah nai nch nci nhi
  have ncj : c ≠ j := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eij
    exact C.no3 ech ehi eic
  have ndj : d ≠ j := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eij
    exact C.no5 (C.sym ead) eac ech ehi eid (Ne.symm nad) (Ne.symm ncd) ndh ndi nac nah nai nch nci nhi
  have nej : e ≠ j := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eij
    exact C.no6 (C.sym ebe) (C.sym eab) eac ech ehi eie (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) neh nei (Ne.symm nab) nbc nbh nbi nac nah nai nch nci nhi
  have nfj : f ≠ j := by
    intro eq
    have eif : C.e i f := eq.symm ▸ eij
    exact C.no7 (C.sym eef) (C.sym ebe) (C.sym eab) eac ech ehi eif (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ncf) nfh nfi (Ne.symm nbe) (Ne.symm nae) (Ne.symm nce) neh nei (Ne.symm nab) nbc nbh nbi nac nah nai nch nci nhi
  have ngj : g ≠ j := by
    intro eq
    have eig : C.e i g := eq.symm ▸ eij
    exact C.no8 (C.sym efg) (C.sym eef) (C.sym ebe) (C.sym eab) eac ech ehi eig (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nfg), (notCons ⟨(Ne.symm neg), (notCons ⟨(Ne.symm nbg), (notCons ⟨(Ne.symm nag), (notCons ⟨(Ne.symm ncg), (notCons ⟨ngh, (notCons ⟨ngi, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nef), (notCons ⟨(Ne.symm nbf), (notCons ⟨(Ne.symm naf), (notCons ⟨(Ne.symm ncf), (notCons ⟨nfh, (notCons ⟨nfi, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nbe), (notCons ⟨(Ne.symm nae), (notCons ⟨(Ne.symm nce), (notCons ⟨neh, (notCons ⟨nei, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨(Ne.symm nab), (notCons ⟨nbc, (notCons ⟨nbh, (notCons ⟨nbi, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nac, (notCons ⟨nah, (notCons ⟨nai, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nch, (notCons ⟨nci, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have nhj : h ≠ j := tj.symm
  have nij : i ≠ j := C.ne eij
  obtain ⟨k, edk, tk⟩ := C.step ead
  have nak : a ≠ k := tk.symm
  have nbk : b ≠ k := by
    intro eq
    have edb : C.e d b := eq.symm ▸ edk
    exact C.no3 (C.sym eab) ead edb
  have nck : c ≠ k := by
    intro eq
    have edc : C.e d c := eq.symm ▸ edk
    exact C.no3 (C.sym eac) ead edc
  have ndk : d ≠ k := C.ne edk
  have nek : e ≠ k := by
    intro eq
    have ede : C.e d e := eq.symm ▸ edk
    exact C.no4 (C.sym ebe) (C.sym eab) ead ede (Ne.symm nae) nbd
  have nfk : f ≠ k := by
    intro eq
    have edf : C.e d f := eq.symm ▸ edk
    exact C.no5 (C.sym eef) (C.sym ebe) (C.sym eab) ead edf (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ndf) (Ne.symm nbe) (Ne.symm nae) (Ne.symm nde) (Ne.symm nab) nbd nad
  have ngk : g ≠ k := by
    intro eq
    have edg : C.e d g := eq.symm ▸ edk
    exact C.no6 (C.sym efg) (C.sym eef) (C.sym ebe) (C.sym eab) ead edg (Ne.symm nfg) (Ne.symm neg) (Ne.symm nbg) (Ne.symm nag) (Ne.symm ndg) (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ndf) (Ne.symm nbe) (Ne.symm nae) (Ne.symm nde) (Ne.symm nab) nbd nad
  have nhk : h ≠ k := by
    intro eq
    have edh : C.e d h := eq.symm ▸ edk
    exact C.no4 (C.sym ech) (C.sym eac) ead edh (Ne.symm nah) ncd
  have nik : i ≠ k := by
    intro eq
    have edi : C.e d i := eq.symm ▸ edk
    exact C.no5 (C.sym ehi) (C.sym ech) (C.sym eac) ead edi (Ne.symm nhi) (Ne.symm nci) (Ne.symm nai) (Ne.symm ndi) (Ne.symm nch) (Ne.symm nah) (Ne.symm ndh) (Ne.symm nac) ncd nad
  have njk : j ≠ k := by
    intro eq
    have edj : C.e d j := eq.symm ▸ edk
    exact C.no6 (C.sym eij) (C.sym ehi) (C.sym ech) (C.sym eac) ead edj (Ne.symm nij) (Ne.symm nhj) (Ne.symm ncj) (Ne.symm naj) (Ne.symm ndj) (Ne.symm nhi) (Ne.symm nci) (Ne.symm nai) (Ne.symm ndi) (Ne.symm nch) (Ne.symm nah) (Ne.symm ndh) (Ne.symm nac) ncd nad
  obtain ⟨l, ekl, tl⟩ := C.step edk
  have nal : a ≠ l := by
    intro eq
    have eka : C.e k a := eq.symm ▸ ekl
    exact C.no3 ead edk eka
  have nbl : b ≠ l := by
    intro eq
    have ekb : C.e k b := eq.symm ▸ ekl
    exact C.no4 (C.sym eab) ead edk ekb nbd nak
  have ncl : c ≠ l := by
    intro eq
    have ekc : C.e k c := eq.symm ▸ ekl
    exact C.no4 (C.sym eac) ead edk ekc ncd nak
  have ndl : d ≠ l := tl.symm
  have nel : e ≠ l := by
    intro eq
    have eke : C.e k e := eq.symm ▸ ekl
    exact C.no5 (C.sym ebe) (C.sym eab) ead edk eke (Ne.symm nbe) (Ne.symm nae) (Ne.symm nde) nek (Ne.symm nab) nbd nbk nad nak ndk
  have nfl : f ≠ l := by
    intro eq
    have ekf : C.e k f := eq.symm ▸ ekl
    exact C.no6 (C.sym eef) (C.sym ebe) (C.sym eab) ead edk ekf (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ndf) nfk (Ne.symm nbe) (Ne.symm nae) (Ne.symm nde) nek (Ne.symm nab) nbd nbk nad nak ndk
  have ngl : g ≠ l := by
    intro eq
    have ekg : C.e k g := eq.symm ▸ ekl
    exact C.no7 (C.sym efg) (C.sym eef) (C.sym ebe) (C.sym eab) ead edk ekg (Ne.symm nfg) (Ne.symm neg) (Ne.symm nbg) (Ne.symm nag) (Ne.symm ndg) ngk (Ne.symm nef) (Ne.symm nbf) (Ne.symm naf) (Ne.symm ndf) nfk (Ne.symm nbe) (Ne.symm nae) (Ne.symm nde) nek (Ne.symm nab) nbd nbk nad nak ndk
  have nhl : h ≠ l := by
    intro eq
    have ekh : C.e k h := eq.symm ▸ ekl
    exact C.no5 (C.sym ech) (C.sym eac) ead edk ekh (Ne.symm nch) (Ne.symm nah) (Ne.symm ndh) nhk (Ne.symm nac) ncd nck nad nak ndk
  have nil : i ≠ l := by
    intro eq
    have eki : C.e k i := eq.symm ▸ ekl
    exact C.no6 (C.sym ehi) (C.sym ech) (C.sym eac) ead edk eki (Ne.symm nhi) (Ne.symm nci) (Ne.symm nai) (Ne.symm ndi) nik (Ne.symm nch) (Ne.symm nah) (Ne.symm ndh) nhk (Ne.symm nac) ncd nck nad nak ndk
  have njl : j ≠ l := by
    intro eq
    have ekj : C.e k j := eq.symm ▸ ekl
    exact C.no7 (C.sym eij) (C.sym ehi) (C.sym ech) (C.sym eac) ead edk ekj (Ne.symm nij) (Ne.symm nhj) (Ne.symm ncj) (Ne.symm naj) (Ne.symm ndj) njk (Ne.symm nhi) (Ne.symm nci) (Ne.symm nai) (Ne.symm ndi) nik (Ne.symm nch) (Ne.symm nah) (Ne.symm ndh) nhk (Ne.symm nac) ncd nck nad nak ndk
  have nkl : k ≠ l := C.ne ekl
  have bound := C.small [a,b,c,d,e,f,g,h,i,j,k,l] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨naf, (notCons ⟨nag, (notCons ⟨nah, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbh, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nch, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, (notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, (notCons ⟨nfi, (notCons ⟨nfj, (notCons ⟨nfk, (notCons ⟨nfl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, (notCons ⟨ngi, (notCons ⟨ngj, (notCons ⟨ngk, (notCons ⟨ngl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, (notCons ⟨nhj, (notCons ⟨nhk, (notCons ⟨nhl, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

-- In a labelled non-backtracking walk the labels repeat every four
-- steps. Returns at distances nine, ten and eleven violate local separation.
include C in
private lemma impossible : False := by
  obtain ⟨a,b,eab⟩ := C.start
  have nab := C.ne eab
  obtain ⟨c, ebc, tc⟩ := C.step eab
  have nac : a ≠ c := tc.symm
  have nbc : b ≠ c := C.ne ebc
  obtain ⟨d, ecd, td⟩ := C.step ebc
  have nad : a ≠ d := by
    intro eq
    have eca : C.e c a := eq.symm ▸ ecd
    exact C.no3 eab ebc eca
  have nbd : b ≠ d := td.symm
  have ncd : c ≠ d := C.ne ecd
  obtain ⟨e, ede, te⟩ := C.step ecd
  have nae : a ≠ e := by
    intro eq
    have eda : C.e d a := eq.symm ▸ ede
    exact C.no4 eab ebc ecd eda nac nbd
  have nbe : b ≠ e := by
    intro eq
    have edb : C.e d b := eq.symm ▸ ede
    exact C.no3 ebc ecd edb
  have nce : c ≠ e := te.symm
  have nde : d ≠ e := C.ne ede
  obtain ⟨f, eef, tf⟩ := C.step ede
  have naf : a ≠ f := by
    intro eq
    have eea : C.e e a := eq.symm ▸ eef
    exact C.no5 eab ebc ecd ede eea nab nac nad nae nbc nbd nbe ncd nce nde
  have nbf : b ≠ f := by
    intro eq
    have eeb : C.e e b := eq.symm ▸ eef
    exact C.no4 ebc ecd ede eeb nbd nce
  have ncf : c ≠ f := by
    intro eq
    have eec : C.e e c := eq.symm ▸ eef
    exact C.no3 ecd ede eec
  have ndf : d ≠ f := tf.symm
  have nef : e ≠ f := C.ne eef
  obtain ⟨g, efg, tg⟩ := C.step eef
  have nag : a ≠ g := by
    intro eq
    have efa : C.e f a := eq.symm ▸ efg
    exact C.no6 eab ebc ecd ede eef efa nab nac nad nae naf nbc nbd nbe nbf ncd nce ncf nde ndf nef
  have nbg : b ≠ g := by
    intro eq
    have efb : C.e f b := eq.symm ▸ efg
    exact C.no5 ebc ecd ede eef efb nbc nbd nbe nbf ncd nce ncf nde ndf nef
  have ncg : c ≠ g := by
    intro eq
    have efc : C.e f c := eq.symm ▸ efg
    exact C.no4 ecd ede eef efc nce ndf
  have ndg : d ≠ g := by
    intro eq
    have efd : C.e f d := eq.symm ▸ efg
    exact C.no3 ede eef efd
  have neg : e ≠ g := tg.symm
  have nfg : f ≠ g := C.ne efg
  obtain ⟨h, egh, th⟩ := C.step efg
  have nah : a ≠ h := by
    intro eq
    have ega : C.e g a := eq.symm ▸ egh
    exact C.no7 eab ebc ecd ede eef efg ega nab nac nad nae naf nag nbc nbd nbe nbf nbg ncd nce ncf ncg nde ndf ndg nef neg nfg
  have nbh : b ≠ h := by
    intro eq
    have egb : C.e g b := eq.symm ▸ egh
    exact C.no6 ebc ecd ede eef efg egb nbc nbd nbe nbf nbg ncd nce ncf ncg nde ndf ndg nef neg nfg
  have nch : c ≠ h := by
    intro eq
    have egc : C.e g c := eq.symm ▸ egh
    exact C.no5 ecd ede eef efg egc ncd nce ncf ncg nde ndf ndg nef neg nfg
  have ndh : d ≠ h := by
    intro eq
    have egd : C.e g d := eq.symm ▸ egh
    exact C.no4 ede eef efg egd ndf neg
  have neh : e ≠ h := by
    intro eq
    have ege : C.e g e := eq.symm ▸ egh
    exact C.no3 eef efg ege
  have nfh : f ≠ h := th.symm
  have ngh : g ≠ h := C.ne egh
  obtain ⟨i, ehi, ti⟩ := C.step egh
  have nai : a ≠ i := by
    intro eq
    have eha : C.e h a := eq.symm ▸ ehi
    exact C.no8 eab ebc ecd ede eef efg egh eha (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨naf, (notCons ⟨nag, (notCons ⟨nah, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbh, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nch, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have nbi : b ≠ i := by
    intro eq
    have ehb : C.e h b := eq.symm ▸ ehi
    exact C.no7 ebc ecd ede eef efg egh ehb nbc nbd nbe nbf nbg nbh ncd nce ncf ncg nch nde ndf ndg ndh nef neg neh nfg nfh ngh
  have nci : c ≠ i := by
    intro eq
    have ehc : C.e h c := eq.symm ▸ ehi
    exact C.no6 ecd ede eef efg egh ehc ncd nce ncf ncg nch nde ndf ndg ndh nef neg neh nfg nfh ngh
  have ndi : d ≠ i := by
    intro eq
    have ehd : C.e h d := eq.symm ▸ ehi
    exact C.no5 ede eef efg egh ehd nde ndf ndg ndh nef neg neh nfg nfh ngh
  have nei : e ≠ i := by
    intro eq
    have ehe : C.e h e := eq.symm ▸ ehi
    exact C.no4 eef efg egh ehe neg nfh
  have nfi : f ≠ i := by
    intro eq
    have ehf : C.e h f := eq.symm ▸ ehi
    exact C.no3 efg egh ehf
  have ngi : g ≠ i := ti.symm
  have nhi : h ≠ i := C.ne ehi
  obtain ⟨j, eij, tj⟩ := C.step ehi
  have naj : a ≠ j := by
    intro eq
    have eia : C.e i a := eq.symm ▸ eij
    exact C.near eia (C.allGood _) (C.allGood _) ((C.far eab ebc ecd ede nac nbd nce (C.allGood _) (C.allGood _)).trans (C.far eef efg egh ehi neg nfh ngi (C.allGood _) (C.allGood _))).symm
  have nbj : b ≠ j := by
    intro eq
    have eib : C.e i b := eq.symm ▸ eij
    exact C.no8 ebc ecd ede eef efg egh ehi eib (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbh, (notCons ⟨nbi, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nch, (notCons ⟨nci, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, (notCons ⟨ndi, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, (notCons ⟨nei, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, (notCons ⟨nfi, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, (notCons ⟨ngi, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have ncj : c ≠ j := by
    intro eq
    have eic : C.e i c := eq.symm ▸ eij
    exact C.no7 ecd ede eef efg egh ehi eic ncd nce ncf ncg nch nci nde ndf ndg ndh ndi nef neg neh nei nfg nfh nfi ngh ngi nhi
  have ndj : d ≠ j := by
    intro eq
    have eid : C.e i d := eq.symm ▸ eij
    exact C.no6 ede eef efg egh ehi eid nde ndf ndg ndh ndi nef neg neh nei nfg nfh nfi ngh ngi nhi
  have nej : e ≠ j := by
    intro eq
    have eie : C.e i e := eq.symm ▸ eij
    exact C.no5 eef efg egh ehi eie nef neg neh nei nfg nfh nfi ngh ngi nhi
  have nfj : f ≠ j := by
    intro eq
    have eif : C.e i f := eq.symm ▸ eij
    exact C.no4 efg egh ehi eif nfh ngi
  have ngj : g ≠ j := by
    intro eq
    have eig : C.e i g := eq.symm ▸ eij
    exact C.no3 egh ehi eig
  have nhj : h ≠ j := tj.symm
  have nij : i ≠ j := C.ne eij
  obtain ⟨k, ejk, tk⟩ := C.step eij
  have nak : a ≠ k := by
    intro eq
    have eja : C.e j a := eq.symm ▸ ejk
    exact C.two eij eja (Ne.symm nai) (C.allGood _) (C.allGood _) ((C.far eab ebc ecd ede nac nbd nce (C.allGood _) (C.allGood _)).trans (C.far eef efg egh ehi neg nfh ngi (C.allGood _) (C.allGood _))).symm
  have nbk : b ≠ k := by
    intro eq
    have ejb : C.e j b := eq.symm ▸ ejk
    exact C.near ejb (C.allGood _) (C.allGood _) ((C.far ebc ecd ede eef nbd nce ndf (C.allGood _) (C.allGood _)).trans (C.far efg egh ehi eij nfh ngi nhj (C.allGood _) (C.allGood _))).symm
  have nck : c ≠ k := by
    intro eq
    have ejc : C.e j c := eq.symm ▸ ejk
    exact C.no8 ecd ede eef efg egh ehi eij ejc (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nch, (notCons ⟨nci, (notCons ⟨ncj, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, (notCons ⟨ndi, (notCons ⟨ndj, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, (notCons ⟨nei, (notCons ⟨nej, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, (notCons ⟨nfi, (notCons ⟨nfj, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, (notCons ⟨ngi, (notCons ⟨ngj, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, (notCons ⟨nhj, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have ndk : d ≠ k := by
    intro eq
    have ejd : C.e j d := eq.symm ▸ ejk
    exact C.no7 ede eef efg egh ehi eij ejd nde ndf ndg ndh ndi ndj nef neg neh nei nej nfg nfh nfi nfj ngh ngi ngj nhi nhj nij
  have nek : e ≠ k := by
    intro eq
    have eje : C.e j e := eq.symm ▸ ejk
    exact C.no6 eef efg egh ehi eij eje nef neg neh nei nej nfg nfh nfi nfj ngh ngi ngj nhi nhj nij
  have nfk : f ≠ k := by
    intro eq
    have ejf : C.e j f := eq.symm ▸ ejk
    exact C.no5 efg egh ehi eij ejf nfg nfh nfi nfj ngh ngi ngj nhi nhj nij
  have ngk : g ≠ k := by
    intro eq
    have ejg : C.e j g := eq.symm ▸ ejk
    exact C.no4 egh ehi eij ejg ngi nhj
  have nhk : h ≠ k := by
    intro eq
    have ejh : C.e j h := eq.symm ▸ ejk
    exact C.no3 ehi eij ejh
  have nik : i ≠ k := tk.symm
  have njk : j ≠ k := C.ne ejk
  obtain ⟨l, ekl, tl⟩ := C.step ejk
  have nal : a ≠ l := by
    intro eq
    have eka : C.e k a := eq.symm ▸ ekl
    exact C.near ede (C.allGood _) (C.allGood _) ((C.far ede eef efg egh ndf neg nfh (C.allGood _) (C.allGood _)).trans ((C.far ehi eij ejk eka nhj nik (Ne.symm naj) (C.allGood _) (C.allGood _)).trans (C.far eab ebc ecd ede nac nbd nce (C.allGood _) (C.allGood _))))
  have nbl : b ≠ l := by
    intro eq
    have ekb : C.e k b := eq.symm ▸ ekl
    exact C.two ejk ekb (Ne.symm nbj) (C.allGood _) (C.allGood _) ((C.far ebc ecd ede eef nbd nce ndf (C.allGood _) (C.allGood _)).trans (C.far efg egh ehi eij nfh ngi nhj (C.allGood _) (C.allGood _))).symm
  have ncl : c ≠ l := by
    intro eq
    have ekc : C.e k c := eq.symm ▸ ekl
    exact C.near ekc (C.allGood _) (C.allGood _) ((C.far ecd ede eef efg nce ndf neg (C.allGood _) (C.allGood _)).trans (C.far egh ehi eij ejk ngi nhj nik (C.allGood _) (C.allGood _))).symm
  have ndl : d ≠ l := by
    intro eq
    have ekd : C.e k d := eq.symm ▸ ekl
    exact C.no8 ede eef efg egh ehi eij ejk ekd (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, (notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, (notCons ⟨nfi, (notCons ⟨nfj, (notCons ⟨nfk, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, (notCons ⟨ngi, (notCons ⟨ngj, (notCons ⟨ngk, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, (notCons ⟨nhj, (notCons ⟨nhk, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  have nel : e ≠ l := by
    intro eq
    have eke : C.e k e := eq.symm ▸ ekl
    exact C.no7 eef efg egh ehi eij ejk eke nef neg neh nei nej nek nfg nfh nfi nfj nfk ngh ngi ngj ngk nhi nhj nhk nij nik njk
  have nfl : f ≠ l := by
    intro eq
    have ekf : C.e k f := eq.symm ▸ ekl
    exact C.no6 efg egh ehi eij ejk ekf nfg nfh nfi nfj nfk ngh ngi ngj ngk nhi nhj nhk nij nik njk
  have ngl : g ≠ l := by
    intro eq
    have ekg : C.e k g := eq.symm ▸ ekl
    exact C.no5 egh ehi eij ejk ekg ngh ngi ngj ngk nhi nhj nhk nij nik njk
  have nhl : h ≠ l := by
    intro eq
    have ekh : C.e k h := eq.symm ▸ ekl
    exact C.no4 ehi eij ejk ekh nhj nik
  have nil : i ≠ l := by
    intro eq
    have eki : C.e k i := eq.symm ▸ ekl
    exact C.no3 eij ejk eki
  have njl : j ≠ l := tl.symm
  have nkl : k ≠ l := C.ne ekl
  have bound := C.small [a,b,c,d,e,f,g,h,i,j,k,l] (List.nodup_cons.mpr ⟨(notCons ⟨nab, (notCons ⟨nac, (notCons ⟨nad, (notCons ⟨nae, (notCons ⟨naf, (notCons ⟨nag, (notCons ⟨nah, (notCons ⟨nai, (notCons ⟨naj, (notCons ⟨nak, (notCons ⟨nal, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nbc, (notCons ⟨nbd, (notCons ⟨nbe, (notCons ⟨nbf, (notCons ⟨nbg, (notCons ⟨nbh, (notCons ⟨nbi, (notCons ⟨nbj, (notCons ⟨nbk, (notCons ⟨nbl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ncd, (notCons ⟨nce, (notCons ⟨ncf, (notCons ⟨ncg, (notCons ⟨nch, (notCons ⟨nci, (notCons ⟨ncj, (notCons ⟨nck, (notCons ⟨ncl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nde, (notCons ⟨ndf, (notCons ⟨ndg, (notCons ⟨ndh, (notCons ⟨ndi, (notCons ⟨ndj, (notCons ⟨ndk, (notCons ⟨ndl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nef, (notCons ⟨neg, (notCons ⟨neh, (notCons ⟨nei, (notCons ⟨nej, (notCons ⟨nek, (notCons ⟨nel, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nfg, (notCons ⟨nfh, (notCons ⟨nfi, (notCons ⟨nfj, (notCons ⟨nfk, (notCons ⟨nfl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨ngh, (notCons ⟨ngi, (notCons ⟨ngj, (notCons ⟨ngk, (notCons ⟨ngl, List.not_mem_nil⟩)⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nhi, (notCons ⟨nhj, (notCons ⟨nhk, (notCons ⟨nhl, List.not_mem_nil⟩)⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nij, (notCons ⟨nik, (notCons ⟨nil, List.not_mem_nil⟩)⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨njk, (notCons ⟨njl, List.not_mem_nil⟩)⟩), (List.nodup_cons.mpr ⟨(notCons ⟨nkl, List.not_mem_nil⟩), (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  exact (by decide : ¬ (12 : ℕ) ≤ 11) bound

end Frame

section
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

-- List-to-copy conversion following @Lexovian's copy_eight in the parent reduction.
omit [DecidableRel G.Adj] in private lemma octagon {a b c d e f g h : Fin n}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha : G.Adj h a)
    (hn : [a,b,c,d,e,f,g,h].Nodup) : cycleGraph 8 ⊑ G := by
  let v : Fin 8 → Fin n := ![a,b,c,d,e,f,g,h]
  have step (i : Fin 8) : G.Adj (v i) (v (i + 1)) := by
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have inj : Injective v := by
    have eqn (i : Fin 8) : [a,b,c,d,e,f,g,h][i.val]'(by simp) = v i := by
      fin_cases i <;> rfl
    intro i j eq
    rw [← eqn, ← eqn] at eq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).mp eq)
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  have inc : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
  intro i j hij
  rcases inc i j hij with rfl | rfl
  · exact step i
  · exact (step j).symm

private lemma notSquare
    (co : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b c d : Fin n} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  apply bd
  exact card_le_one.mp (co a c ac) b (mem_inter.mpr ⟨by simpa using ab, by simpa using bc.symm⟩)
    d (mem_inter.mpr ⟨by simpa using da.symm, by simpa using cd⟩)

private lemma outside (r : Fin n) (hr : 4 ≤ G.degree r)
    (deg : ∀ x, 3 ≤ G.degree x)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (co : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (hn : n ≤ 16) (no : ¬ cycleGraph 8 ⊑ G) : False := by
  classical
  let A := G.neighborFinset r
  let W := univ \ insert r A
  have mem (x : Fin n) : x ∈ W ↔ x ≠ r ∧ ¬ G.Adj r x := by simp [W, A]
  have count : W.card ≤ 11 := by
    have eq : W.card = n - (G.degree r + 1) := by
      unfold W A
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (G.notMem_neighborFinset_self r), card_neighborFinset_eq_degree]
    omega
  let B := fun x => (G.neighborFinset x).erase r
  let U := A.biUnion B
  have dis : Set.PairwiseDisjoint (A : Set (Fin n)) B := by
    intro x hx y hy hxy
    have ax := (G.mem_neighborFinset r x).mp hx
    have ay := (G.mem_neighborFinset r y).mp hy
    apply Finset.disjoint_left.mpr
    intro t tx ty
    obtain ⟨tr, xt⟩ := mem_erase.mp tx
    exact notSquare co ax ((G.mem_neighborFinset x t).mp xt)
      ((G.mem_neighborFinset y t).mp (mem_erase.mp ty).2).symm ay.symm tr.symm hxy
  have usize : 8 ≤ U.card := by
    unfold U
    rw [card_biUnion dis]
    calc
      8 ≤ A.card * 2 := by change 8 ≤ G.degree r * 2; omega
      _ = ∑ _ ∈ A, 2 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        have ax := (G.mem_neighborFinset r x).mp hx
        unfold B
        rw [card_erase_of_mem ((G.mem_neighborFinset x r).mpr ax.symm), card_neighborFinset_eq_degree]
        have := deg x
        omega
  have inside : U ⊆ W := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
    obtain ⟨tr,xt⟩ := mem_erase.mp hxt
    exact (mem t).mpr ⟨tr, fun rt => tri r x t ((G.mem_neighborFinset r x).mp hx)
      ((G.mem_neighborFinset x t).mp xt) rt.symm⟩
  let Bad (x : W) := x.val ∉ U
  have rare : ∀ {a b c d : W}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      Bad a → Bad b → Bad c → Bad d → False := by
    intro a b c d ab ac ad bc bd cd ha hb hc hd
    have sub : ({a.val,b.val,c.val,d.val} : Finset (Fin n)) ⊆ W \ U := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_sdiff.mpr ⟨a.property, ha⟩
      · exact mem_sdiff.mpr ⟨b.property, hb⟩
      · exact mem_sdiff.mpr ⟨c.property, hc⟩
      · exact mem_sdiff.mpr ⟨d.property, hd⟩
    have valne {x y : W} (h : x ≠ y) : x.val ≠ y.val := fun e => h (Subtype.ext e)
    have four : ({a.val,b.val,c.val,d.val} : Finset (Fin n)).card = 4 := by
      simp [valne ab, valne ac, valne ad, valne bc, valne bd, valne cd]
    have := card_le_card sub
    rw [four, card_sdiff_of_subset inside] at this
    omega


  have labelExists (w : W) : ∃ t, ¬ Bad w → G.Adj r t ∧ G.Adj t w.val := by
    by_cases h : Bad w
    · exact ⟨r, fun h' => (h' h).elim⟩
    have hw : w.val ∈ U := not_not.mp h
    obtain ⟨t, ht, hw'⟩ := mem_biUnion.mp hw
    exact ⟨t, fun _ => ⟨(G.mem_neighborFinset r t).mp ht,
      (G.mem_neighborFinset t w.val).mp (mem_erase.mp hw').2⟩⟩
  choose L lab using labelExists
  have other (w : W) (s : Finset (Fin n)) (size : s.card ≤ 1 ∨ s.card ≤ 2 ∧ Bad w) :
      ∃ t : W, G.Adj w.val t.val ∧ t.val ∉ s := by
    by_contra! fail
    let R := G.neighborFinset w.val ∩ A
    have sub : G.neighborFinset w.val ⊆ s ∪ R := by
      intro x hx
      have edge := (G.mem_neighborFinset w.val x).mp hx
      by_cases ha : G.Adj r x
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, (G.mem_neighborFinset r x).mpr ha⟩)
      have wx : x ∈ W := (mem x).mpr ⟨by
        rintro rfl
        exact ((mem w.val).mp w.property).2 edge.symm, ha⟩
      exact mem_union_left _ (fail ⟨x,wx⟩ edge)
    have nsum := (deg w.val).trans ((card_le_card sub).trans (card_union_le _ _))
    rcases size with hs | ⟨hs, hb⟩
    · have hr' : R.card ≤ 1 := co w.val r ((mem w.val).mp w.property).1
      omega
    · have empty : R = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
        exact hb (mem_biUnion.mpr ⟨x,hx2,mem_erase.mpr ⟨((mem w.val).mp w.property).1,
          (G.mem_neighborFinset x w.val).mpr ((G.mem_neighborFinset w.val x).mp hx1).symm⟩⟩)
      rw [empty, card_empty] at nsum
      omega
  have edge0 (w : W) : ∃ t : W, G.Adj w.val t.val := by
    obtain ⟨t, ht, _⟩ := other w ∅ (.inl (by simp))
    exact ⟨t,ht⟩
  have step4 {a b c d f : W} (ab : G.Adj a.val b.val) (bc : G.Adj b.val c.val)
      (cd : G.Adj c.val d.val) (df : G.Adj d.val f.val)
      (ac : a ≠ c) (bd : b ≠ d) (cf : c ≠ f) (ha : ¬ Bad a) (hf : ¬ Bad f) : L a = L f := by
    by_contra neq
    obtain ⟨ra,la⟩ := lab a ha
    obtain ⟨rf,lf⟩ := lab f hf
    apply no
    refine octagon ab bc cd df lf.symm rf.symm ra la ?_
    have vne {x y : W} (h : x ≠ y) : x.val ≠ y.val := fun e => h (Subtype.ext e)
    have diff (x : W) : x.val ≠ L a ∧ x.val ≠ L f ∧ x.val ≠ r := by
      obtain ⟨xr,hrx⟩ := (mem x.val).mp x.property
      exact ⟨fun e => hrx (e.symm ▸ ra), fun e => hrx (e.symm ▸ rf), xr⟩
    have ad : a.val ≠ d.val := fun e => tri _ _ _ ab bc (e.symm ▸ cd)
    have bf : b.val ≠ f.val := fun e => tri _ _ _ bc cd (e.symm ▸ df)
    have af : a.val ≠ f.val := fun e => notSquare co ab bc cd (e.symm ▸ df) (vne ac) (vne bd)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true,
      not_or, and_true]
    exact ⟨⟨ab.ne,vne ac,ad,af,(diff a).2.1,(diff a).2.2,(diff a).1⟩,
      ⟨bc.ne,vne bd,bf,(diff b).2.1,(diff b).2.2,(diff b).1⟩,
      ⟨cd.ne,vne cf,(diff c).2.1,(diff c).2.2,(diff c).1⟩,
      ⟨df.ne,(diff d).2.1,(diff d).2.2,(diff d).1⟩,
      ⟨(diff f).2.1,(diff f).2.2,(diff f).1⟩, ⟨rf.ne.symm,Ne.symm neq⟩,ra.ne⟩
  have wpos : W.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8)
    (usize.trans (card_le_card inside)))
  obtain ⟨x,hx⟩ := wpos
  let C : Frame W (Fin n) := {
    e := fun x y => G.Adj x.val y.val
    sym := fun h => h.symm
    ne := fun h e => h.ne (congrArg Subtype.val e)
    start := ⟨⟨x,hx⟩, edge0 _⟩
    step := by
      intro x y _
      obtain ⟨z,hz,h⟩ := other y {x.val} (.inl (by simp))
      exact ⟨z,hz,fun e => h (mem_singleton.mpr (congrArg Subtype.val e))⟩
    bad := Bad
    label := L
    split := by
      intro x y z _ _ _ hy
      obtain ⟨t,ht,h⟩ := other y {x.val,z.val} (.inr ⟨by
        exact (card_insert_le _ _).trans (by simp), hy⟩)
      simp only [mem_insert,mem_singleton,not_or] at h
      exact ⟨t,ht,fun e => h.1 (congrArg Subtype.val e),fun e => h.2 (congrArg Subtype.val e)⟩
    startBad := fun x _ => edge0 x
    few := rare
    small := by
      intro l hl
      have h := card_le_univ l.toFinset
      rw [List.toFinset_card_of_nodup hl, Fintype.card_coe] at h
      exact h.trans count
    near := by
      intro a b ab ha hb eq
      exact tri _ _ _ (lab a ha).2 ab (eq.symm ▸ (lab b hb).2.symm)
    two := by
      intro a b c ab bc ac ha hc eq
      have bn : b.val ≠ L a := fun e => ((mem b.val).mp b.property).2 (e.symm ▸ (lab a ha).1)
      exact notSquare co ab bc (eq.symm ▸ (lab c hc).2.symm) (lab a ha).2
        (fun e => ac (Subtype.ext e)) bn
    far := step4
    no3 := fun h1 h2 h3 => tri _ _ _ h1 h2 h3
    no4 := fun h1 h2 h3 h4 h5 h6 => notSquare co h1 h2 h3 h4
      (fun e => h5 (Subtype.ext e)) (fun e => h6 (Subtype.ext e))
    no8 := by
      intro a b c d f g h i ab bc cd df fg gh hi ia nd
      exact no (octagon ab bc cd df fg gh hi ia (nd.map (Subtype.val_injective)))
  }
  exact C.impossible

end
end SmallCollar

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro n G _ _ deg high tri co hn
  obtain ⟨r,hr⟩ := high
  by_contra no
  exact SmallCollar.outside r hr (fun x => deg.trans (G.minDegree_le_degree x)) tri co hn no
