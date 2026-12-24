import UltimateL_WoodinGHLarsonDecodeAtoms
import UltimateL_WoodinGHLarsonRelationalSound

/-! Use the same disjoint system of native natural labels at every
degree. Code actual local order, dense-row function, and name without
ever selecting an external list of witnesses. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem GhLarsonDecodedAtoms.atomic_view
    {w X G F T pc bc oc hc P I Q B τ W : M.Domain}
    (code : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (FF : Fn0_d T w F) :
    GhLarsonAtomicView w X P Q B τ pc bc oc hc F (GhSliceGlobalRel G) := by
  refine ⟨fun p pp => ((code.conditions p).mp pp).1,?_,?_,?_,?_,?_,?_⟩
  · intro p n m h
    obtain ⟨_,nw,mw,_⟩ := (code.digit p n m).mp h
    exact ⟨nw,mw⟩
  · intro p pp
    exact (code.conditions p).trans (and_iff_right pp)
  · exact fun _ ix => code.dense_index ix
  · intro p q px qx
    exact (code.order p q).trans ((and_iff_right px).trans (and_iff_right qx))
  · intro i p C _ px iC
    exact (((code.row i C).mp iC).2 p).trans (and_iff_right px)
  · intro p n m t k px nw mw tn tk
    exact code.read_digit Z FF px nw mw tn tk

structure GhLarsonAtomLabels (w W F pc bc oc hc : M.Domain) : Prop where
  product : ∀ t, M.mem t W ↔ ∃ n, M.mem n w ∧ ∃ m, M.mem m w ∧ KPair_d M t n m
  fn : Fn0_d W w F
  injective : M.IsSetInjective J F
  pcMem : M.mem pc w
  bcMem : M.mem bc w
  ocMem : M.mem oc w
  hcMem : M.mem hc w
  pb : pc ≠ bc
  po : pc ≠ oc
  ph : pc ≠ hc
  bo : bc ≠ oc
  bh : bc ≠ hc
  oh : oc ≠ hc
  disjoint : ∀ n m k, GhLarsonDigitLabel F n m k → k ≠ pc ∧ k ≠ bc ∧ k ≠ oc ∧ k ≠ hc

theorem GhLarsonAtomLabels.ordinal_symbols
    {w W F pc bc oc hc : M.Domain} (C : GhLarsonAtomLabels Z w W F pc bc oc hc) :
    GhLarsonOrdinalSymbols w pc bc oc hc F := by
  refine ⟨C.pcMem,C.bcMem,C.ocMem,C.hcMem,?_⟩
  intro n m nw mw
  obtain ⟨t,tnm⟩ := J.total n m
  obtain ⟨k,kw,tk⟩ := C.fn.2.1 t ((C.product t).mpr ⟨n,nw,m,mw,tnm⟩)
  exact ⟨t,k,tnm,kw,tk⟩

theorem GhLarsonAtomLabels.unique_digit
    {w W F pc bc oc hc n m n' m' k : M.Domain} (C : GhLarsonAtomLabels Z w W F pc bc oc hc)
    (x : GhLarsonDigitLabel F n m k) (y : GhLarsonDigitLabel F n' m' k) : n=n' ∧ m=m' := by
  obtain ⟨t,tn,tk⟩ := x
  obtain ⟨u,un,uk⟩ := y
  have e := C.injective t u k tk uk
  exact J.injective tn (e.symm ▸ un)

set_predicate GhLarsonRawAtom / ghLarsonRawAtom_m (w F pc bc oc hc P Q B τ k a b) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(k,pc) ∧ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ a ∈ P) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,bc) ∧ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
      ∃ C, rd_entry0_sat_l(a,C,B)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,oc) ∧ rd_entry0_sat_l(a,b,Q)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(k,hc) ∧ ∃ C, rd_entry0_sat_l(a,C,B) ∧ b ∈ C) ∨
    (∃ n ∈ w, ∃ m ∈ w, GhLarsonDigitLabel(F,n,m,k) ∧ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧
      GhLarsonNamePair(τ,a,n,m))⟫

theorem GhLarsonAtomLabels.raw_condition {w T F pc bc oc hc P Q B τ a b : M.Domain}
    (C : GhLarsonAtomLabels Z w T F pc bc oc hc) :
    GhLarsonRawAtom w F pc bc oc hc P Q B τ pc a b ↔ a=b ∧ M.mem a P := by
  constructor
  · rintro (⟨_,h⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨n,_,m,_,d,_⟩)
    · exact h
    · exact (C.pb e).elim
    · exact (C.po e).elim
    · exact (C.ph e).elim
    · exact ((C.disjoint n m pc d).1 rfl).elim
  · exact fun h => .inl ⟨rfl,h⟩

theorem GhLarsonAtomLabels.raw_index {w T F pc bc oc hc P Q B τ a b : M.Domain}
    (C : GhLarsonAtomLabels Z w T F pc bc oc hc) :
    GhLarsonRawAtom w F pc bc oc hc P Q B τ bc a b ↔ a=b ∧ ∃ D, Rd_entry_d a D B := by
  constructor
  · rintro (⟨e,_⟩|⟨_,h⟩|⟨e,_⟩|⟨e,_⟩|⟨n,_,m,_,d,_⟩)
    · exact (C.pb e.symm).elim
    · exact h
    · exact (C.bo e).elim
    · exact (C.bh e).elim
    · exact ((C.disjoint n m bc d).2.1 rfl).elim
  · exact fun h => .inr (.inl ⟨rfl,h⟩)

theorem GhLarsonAtomLabels.raw_order {w T F pc bc oc hc P Q B τ a b : M.Domain}
    (C : GhLarsonAtomLabels Z w T F pc bc oc hc) :
    GhLarsonRawAtom w F pc bc oc hc P Q B τ oc a b ↔ Rd_entry_d a b Q := by
  constructor
  · rintro (⟨e,_⟩|⟨e,_⟩|⟨_,h⟩|⟨e,_⟩|⟨n,_,m,_,d,_⟩)
    · exact (C.po e.symm).elim
    · exact (C.bo e.symm).elim
    · exact h
    · exact (C.oh e).elim
    · exact ((C.disjoint n m oc d).2.2.1 rfl).elim
  · exact fun h => .inr (.inr (.inl ⟨rfl,h⟩))

theorem GhLarsonAtomLabels.raw_hit {w T F pc bc oc hc P Q B τ a b : M.Domain}
    (C : GhLarsonAtomLabels Z w T F pc bc oc hc) :
    GhLarsonRawAtom w F pc bc oc hc P Q B τ hc a b ↔ ∃ D, Rd_entry_d a D B ∧ M.mem b D := by
  constructor
  · rintro (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,h⟩|⟨n,_,m,_,d,_⟩)
    · exact (C.ph e.symm).elim
    · exact (C.bh e.symm).elim
    · exact (C.oh e.symm).elim
    · exact h
    · exact ((C.disjoint n m hc d).2.2.2 rfl).elim
  · exact fun h => .inr (.inr (.inr (.inl ⟨rfl,h⟩)))

theorem GhLarsonAtomLabels.raw_digit {w T F pc bc oc hc P Q B τ a b n m k : M.Domain}
    (C : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (nw : M.mem n w) (mw : M.mem m w) (d : GhLarsonDigitLabel F n m k) :
    GhLarsonRawAtom w F pc bc oc hc P Q B τ k a b ↔ a=b ∧ GhLarsonNamePair τ a n m := by
  obtain ⟨ep,eb,eo,eh⟩ := C.disjoint n m k d
  constructor
  · rintro (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨i,_,j,_,d',h⟩)
    · exact (ep e).elim
    · exact (eb e).elim
    · exact (eo e).elim
    · exact (eh e).elim
    · obtain ⟨rfl,rfl⟩ := GhLarsonAtomLabels.unique_digit Z C d' d
      exact h
  · exact fun h => .inr (.inr (.inr (.inr ⟨n,nw,m,mw,d,h⟩)))

private set_predicate GhLarsonRawRow / ghLarsonRawRow_m (w F pc bc oc hc A P Q B τ k R) in M :=
  ⟪(∀ t ∈ R, ∃ a b, kpair0_sat_l(t,a,b)) ∧
    ∀ a b, rd_entry0_sat_l(a,b,R) ↔ a ∈ A ∧ b ∈ A ∧ GhLarsonRawAtom(w,F,pc,bc,oc,hc,P,Q,B,τ,k,a,b)⟫

private set_predicate GhLarsonIndexedRow / ghLarsonIndexedRow_m
    (D w F pc bc oc hc V PL QL BL TL j R) in M :=
  ⟪∃ d ∈ D, ∃ k ∈ w, ∃ A P Q B τ, kpair0_sat_l(j,d,k) ∧
    rd_entry0_sat_l(d,A,V) ∧ rd_entry0_sat_l(d,P,PL) ∧ rd_entry0_sat_l(d,Q,QL) ∧
    rd_entry0_sat_l(d,B,BL) ∧ rd_entry0_sat_l(d,τ,TL) ∧
    GhLarsonRawRow(w,F,pc,bc,oc,hc,A,P,Q,B,τ,k,R)⟫

def GhLarsonIndexedReads (w F pc bc oc hc V PL QL BL TL L : M.Domain) : Prop :=
  ∀ d k A P Q B τ, M.mem k w → Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
    Rd_entry_d d B BL → Rd_entry_d d τ TL → ∀ a b,
    GhSliceLocalRel L d k a b ↔ M.mem a A ∧ M.mem b A ∧ GhLarsonRawAtom w F pc bc oc hc P Q B τ k a b

include Z in
theorem gh_larson_encode_indexed_atoms
    {D κ VSpace PSpace QSpace BSpace TSpace V PL QL BL TL : M.Domain}
    (w F pc bc oc hc : M.Domain)
    (vf : Fn0_d D VSpace V) (pf : Fn0_d D PSpace PL) (qf : Fn0_d D QSpace QL)
    (bf : Fn0_d D BSpace BL) (tf : Fn0_d D TSpace TL)
    (bound : ∀ d A, Rd_entry_d d A V → M.MemberSubset A κ) :
    ∃ I W L, Fn0_d I W L ∧
      (∀ j, M.mem j I ↔ ∃ d, M.mem d D ∧ ∃ k, M.mem k w ∧ KPair_d M j d k) ∧
      GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L := by
  obtainₛ I,idx := ⟪D × w⟫ using J
  obtainₛ X,prod := ⟪κ × κ⟫ using J
  obtainₛ W,pow := ⟪𝒫(X)⟫
  have ve := (fn0_function_l K vf).1.2
  have pe := (fn0_function_l K pf).1.2
  have qe := (fn0_function_l K qf).1.2
  have be := (fn0_function_l K bf).1.2
  have te := (fn0_function_l K tf).1.2
  obtainₛ (point) L,lf,ll := ⟪j ∈ I ↦ R ∈ W | GhLarsonIndexedRow(D,w,F,pc,bc,oc,hc,V,PL,QL,BL,TL,j,R)⟫ using J
  case value =>
    intro j jj
    obtain ⟨d,dd,k,kw,jk⟩ := (idx j).mp jj
    obtain ⟨A,_,dA⟩ := vf.2.1 d dd
    obtain ⟨P,_,dP⟩ := pf.2.1 d dd
    obtain ⟨Q,_,dQ⟩ := qf.2.1 d dd
    obtain ⟨B,_,dB⟩ := bf.2.1 d dd
    obtain ⟨τ,_,dt⟩ := tf.2.1 d dd
    obtainₛ R,rel,read := ⟪a,b ∈ A | GhLarsonRawAtom(w,F,pc,bc,oc,hc,P,Q,B,τ,k,a,b)⟫ using J
    have rw : M.mem R W := (pow R).mpr (by
      intro p pr
      obtain ⟨a,b,hab⟩ := rel.1 p pr
      obtain ⟨aa,ba,_⟩ := (read a b).mp ⟨p,hab,pr⟩
      exact (prod p).mpr ⟨a,bound d A dA a aa,b,bound d A dA b ba,hab⟩)
    refine ⟨R,rw,⟨d,dd,k,kw,A,P,Q,B,τ,jk,dA,dP,dQ,dB,dt,rel.1,read⟩,?_⟩
    rintro R' ⟨d',_,k',_,A',P',Q',B',τ',jk',da',dp',dq',db',dt',rel',read'⟩
    obtain ⟨rfl,rfl⟩ := J.injective jk jk'
    obtain rfl := ve d A A' dA da'
    obtain rfl := pe d P P' dP dp'
    obtain rfl := qe d Q Q' dQ dq'
    obtain rfl := be d B B' dB db'
    obtain rfl := te d τ τ' dt dt'
    exact rel.1.eq_of_pairMember_iff Z.1 rel' (fun a b => (read a b).trans (read' a b).symm)
  refine ⟨I,W,L,fn0_of_function_l K lf,idx,?_⟩
  intro d k A P Q B τ kw dA dP dQ dB dt a b
  have fromRow j R (jk : J.Codes j d k) (r : Rd_entry_d j R L) :
      GhLarsonRawRow w F pc bc oc hc A P Q B τ k R := by
    obtain ⟨d',_,k',_,A',P',Q',B',τ',jk',da',dp',dq',db',dt',rr⟩ := ((ll j R).mp r).2
    obtain ⟨rfl,rfl⟩ := J.injective jk jk'
    obtain rfl := ve d A A' dA da'
    obtain rfl := pe d P P' dP dp'
    obtain rfl := qe d Q Q' dQ dq'
    obtain rfl := be d B B' dB db'
    obtain rfl := te d τ τ' dt dt'
    exact rr
  constructor
  · rintro ⟨j,R,jk,jr,ab⟩
    exact ((fromRow j R jk jr).2 a b).mp ab
  · intro ab
    obtain ⟨j,jk⟩ := J.total d k
    have ji := (idx j).mpr ⟨d,(vf.bound_l dA).1,k,kw,jk⟩
    obtain ⟨R,_,jr⟩ := lf.2.2 j ji
    exact ⟨j,R,jk,jr,((fromRow j R jk jr).2 a b).mpr ab⟩

include Z in
theorem gh_larson_local_atomic_view
    {w W F pc bc oc hc V PL QL BL TL L d A P Q B τ : M.Domain}
    (S : GhLarsonAtomLabels Z w W F pc bc oc hc)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (dA : Rd_entry_d d A V) (dP : Rd_entry_d d P PL) (dQ : Rd_entry_d d Q QL)
    (dB : Rd_entry_d d B BL) (dt : Rd_entry_d d τ TL)
    (pS : M.MemberSubset P A) (bf : M.IsSetFunction J B)
    (digits : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w) :
    GhLarsonAtomicView w A P Q B τ pc bc oc hc F (GhSliceLocalRel L d) := by
  have read k a b (kw : M.mem k w) (aa : M.mem a A) (ba : M.mem b A) :
      GhSliceLocalRel L d k a b ↔ GhLarsonRawAtom w F pc bc oc hc P Q B τ k a b :=
    (raw d k A P Q B τ kw dA dP dQ dB dt a b).trans
      ((and_iff_right aa).trans (and_iff_right ba))
  refine ⟨pS,digits,?_,?_,?_,?_,?_⟩
  · intro p pa
    exact ((read pc p p S.pcMem pa pa).trans
      ((GhLarsonAtomLabels.raw_condition Z S).trans (and_iff_right rfl))).symm
  · intro i ia
    exact ((read bc i i S.bcMem ia ia).trans
      ((GhLarsonAtomLabels.raw_index Z S).trans (and_iff_right rfl))).symm
  · intro p q pa qa
    exact ((read oc p q S.ocMem pa qa).trans (GhLarsonAtomLabels.raw_order Z S)).symm
  · intro i p C ia pa iC
    refine ((read hc i p S.hcMem ia pa).trans
      ((GhLarsonAtomLabels.raw_hit Z S).trans ⟨?_,?_⟩)).symm
    · rintro ⟨T,iT,pT⟩
      have eq := bf.2 i T C iT iC
      exact eq ▸ pT
    · exact fun pC => ⟨C,iC,pC⟩
  · intro p n m t k pa nw mw tn tk
    exact ((read k p p (S.fn.bound_l tk).2 pa pa).trans
      ((GhLarsonAtomLabels.raw_digit Z S nw mw ⟨t,tn,tk⟩).trans (and_iff_right rfl))).symm

#print axioms GhLarsonDecodedAtoms.atomic_view
#print axioms GhLarsonAtomLabels.raw_digit
#print axioms gh_larson_encode_indexed_atoms
#print axioms gh_larson_local_atomic_view
end UltimateL.Intro.RankMarker
