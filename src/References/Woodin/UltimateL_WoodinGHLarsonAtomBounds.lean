import UltimateL_WoodinGHLarsonAtomLegality

/-! Type bounds on the local bits are preserved by the atomic μ-chart.
Once read, an order entry or a forcing-name entry really does refer
to condition labels, and a dense hit really refers to an actual row. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonAtomBounds (F pc bc oc hc : M.Domain)
    (R : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  order : ∀ a b, R oc a b → R pc a a ∧ R pc b b
  hit : ∀ i p, R hc i p → R bc i i ∧ R pc p p
  digit : ∀ n m k p, GhLarsonDigitLabel F n m k → R k p p → R pc p p

theorem gh_larson_local_atom_bounds
    {w T F pc bc oc hc V PL QL BL TL L d A P Q B τ : M.Domain}
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (dA : Rd_entry_d d A V) (dP : Rd_entry_d d P PL) (dQ : Rd_entry_d d Q QL)
    (dB : Rd_entry_d d B BL) (dt : Rd_entry_d d τ TL)
    (order : ∀ a b, Rd_entry_d a b Q → M.mem a P ∧ M.mem b P)
    (hit : ∀ i p C, Rd_entry_d i C B → M.mem p C → M.mem p P)
    (digit : ∀ p n m, GhLarsonNamePair τ p n m → M.mem p P) :
    GhLarsonAtomBounds F pc bc oc hc (GhSliceLocalRel L d) := by
  have read k (kw : M.mem k w) a b := raw d k A P Q B τ kw dA dP dQ dB dt a b
  have cond p (pa : M.mem p A) (pp : M.mem p P) : GhSliceLocalRel L d pc p p :=
    (read pc S.pcMem p p).mpr ⟨pa,pa,(GhLarsonAtomLabels.raw_condition Z S).mpr ⟨rfl,pp⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro a b h
    obtain ⟨aa,ba,ab⟩ := (read oc S.ocMem a b).mp h
    obtain ⟨ap,bp⟩ := order a b ((GhLarsonAtomLabels.raw_order Z S).mp ab)
    exact ⟨cond a aa ap,cond b ba bp⟩
  · intro i p h
    obtain ⟨ia,pa,b⟩ := (read hc S.hcMem i p).mp h
    obtain ⟨C,ic,pc'⟩ := (GhLarsonAtomLabels.raw_hit Z S).mp b
    have idx := (read bc S.bcMem i i).mpr
      ⟨ia,ia,(GhLarsonAtomLabels.raw_index Z S).mpr ⟨rfl,C,ic⟩⟩
    exact ⟨idx,cond p pa (hit i p C ic pc')⟩
  · intro n m k p lab h
    obtain ⟨t,tn,tk⟩ := lab
    have kw := (S.fn.bound_l tk).2
    obtain ⟨i,iw,j,jw,tij⟩ := (S.product t).mp (S.fn.bound_l tk).1
    obtain ⟨rfl,rfl⟩ := J.injective tn tij
    obtain ⟨pa,_,b⟩ := (read k kw p p).mp h
    exact cond p pa (digit p n m ((GhLarsonAtomLabels.raw_digit Z S iw jw ⟨t,tn,tk⟩).mp b).2)

theorem gh_larson_quotient_atom_bounds
    {w D U κ H X q G L Good T F pc bc oc hc : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (qdata : GhVarOrdinalAddress Z D U κ H X q)
    (fns : ∀ f, M.mem f H → Fn0_d D κ f)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
      (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g))
    (bound : ∀ k a b, GhSliceGlobalRel (M:=M) G k a b → M.mem a X ∧ M.mem b X)
    (S : GhLarsonAtomLabels Z w T F pc bc oc hc)
    (bu : M.mem Good U)
    (loc : ∀ d, M.mem d Good → GhLarsonAtomBounds F pc bc oc hc (GhSliceLocalRel L d)) :
    GhLarsonAtomBounds F pc bc oc hc (GhSliceGlobalRel G) := by
  have two {k u v a b : M.Domain} (kw : M.mem k w) (uw : M.mem u w) (vw : M.mem v w)
      (h : GhSliceGlobalRel G k a b)
      (imp : ∀ d, M.mem d Good → ∀ p r, GhSliceLocalRel L d k p r →
        GhSliceLocalRel L d u p p ∧ GhSliceLocalRel L d v r r) :
      GhSliceGlobalRel G u a a ∧ GhSliceGlobalRel G v b b := by
    obtain ⟨ax,bx⟩ := bound k a b h
    obtain ⟨f,_,fa⟩ := qdata.onto a ax
    obtain ⟨g,_,gb⟩ := qdata.onto b bx
    obtain ⟨A,au,Aread⟩ := (atom k kw f g a b fa gb).mp h
    obtain ⟨C,cu,ca,cg⟩ := base.meet A Good au bu
    constructor
    · refine (atom u uw f f a a fa fa).mpr ⟨C,cu,fun d dc => ?_⟩
      obtain ⟨p,r,dp,_,pr⟩ := Aread d (ca d dc)
      exact ⟨p,p,dp,dp,(imp d (cg d dc) p r pr).1⟩
    · refine (atom v vw g g b b gb gb).mpr ⟨C,cu,fun d dc => ?_⟩
      obtain ⟨p,r,_,dr,pr⟩ := Aread d (ca d dc)
      exact ⟨r,r,dr,dr,(imp d (cg d dc) p r pr).2⟩
  refine ⟨?_,?_,?_⟩
  · intro a b h
    exact two S.ocMem S.pcMem S.pcMem h (fun d dg => (loc d dg).order)
  · intro i p h
    exact two S.hcMem S.bcMem S.pcMem h (fun d dg => (loc d dg).hit)
  · intro n m k p lab h
    obtain ⟨t,tn,tk⟩ := lab
    obtain ⟨px,_⟩ := bound k p p h
    obtain ⟨f,fh,fa⟩ := qdata.onto p px
    obtain ⟨A,au,read⟩ := (atom k (S.fn.bound_l tk).2 f f p p fa fa).mp h
    obtain ⟨C,cu,ca,cg⟩ := base.meet A Good au bu
    refine (atom pc S.pcMem f f p p fa fa).mpr ⟨C,cu,fun d dc => ?_⟩
    obtain ⟨a,b,da,db,ab⟩ := read d (ca d dc)
    obtain rfl := (fn0_function_l K (fns f fh)).1.2 d a b da db
    exact ⟨a,a,da,da,(loc d (cg d dc)).digit n m k a ⟨t,tn,tk⟩ ab⟩

theorem GhLarsonDecodedAtoms.order_on_conditions
    {w X G F pc bc oc hc P I Q B τ W : M.Domain}
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (laws : GhLarsonAtomBounds F pc bc oc hc (GhSliceGlobalRel G)) :
    ∀ p q, Rd_entry_d p q Q → M.mem p P ∧ M.mem q P := by
  intro p q pq
  obtain ⟨px,qx,h⟩ := (C.order p q).mp pq
  obtain ⟨hp,hq⟩ := laws.order p q h
  exact ⟨(C.conditions p).mpr ⟨px,hp⟩,(C.conditions q).mpr ⟨qx,hq⟩⟩

theorem GhLarsonDecodedAtoms.dense_subsets
    {w X G F pc bc oc hc P I Q B τ W : M.Domain}
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (laws : GhLarsonAtomBounds F pc bc oc hc (GhSliceGlobalRel G)) :
    ∀ i R, Rd_entry_d i R B → M.MemberSubset R P := by
  intro i R iR p pR
  obtain ⟨px,h⟩ := (((C.row i R).mp iR).2 p).mp pR
  exact (C.conditions p).mpr ⟨px,(laws.hit i p h).2⟩

theorem GhLarsonDecodedAtoms.name_on_conditions
    {w X G F pc bc oc hc P I Q B τ W : M.Domain}
    (C : GhLarsonDecodedAtoms w X G F pc bc oc hc P I Q B τ W)
    (laws : GhLarsonAtomBounds F pc bc oc hc (GhSliceGlobalRel G)) :
    ∀ p n m, GhLarsonNamePair τ p n m → M.mem p P ∧ M.mem n w ∧ M.mem m w := by
  intro p n m h
  obtain ⟨px,nw,mw,k,_,lab,b⟩ := (C.digit p n m).mp h
  exact ⟨(C.conditions p).mpr ⟨px,laws.digit n m k p lab b⟩,nw,mw⟩

#print axioms gh_larson_local_atom_bounds
#print axioms gh_larson_quotient_atom_bounds
#print axioms GhLarsonDecodedAtoms.name_on_conditions
end UltimateL.Intro.RankMarker
