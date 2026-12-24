import UltimateL_WoodinGHLarsonDigitSeparation
import UltimateL_WoodinGHLarsonExactPayoff

/-! A genuine same-code slice isomorphism transfers every guarded
§9.1 obligation, including the actual deciding-row equivalence.
Thus the native exact payoff need not be weakened to soundness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_restricted_valid_of_slice
    {w X Y A f P Q B τ P' Q' B' τ' pc bc oc hc F : M.Domain}
    {Global Local : M.Domain → M.Domain → M.Domain → Prop}
    (sym : GhLarsonOrdinalSymbols w pc bc oc hc F)
    (globView : GhLarsonAtomicView w X P Q B τ pc bc oc hc F Global)
    (locView : GhLarsonAtomicView w A P' Q' B' τ' pc bc oc hc F Local)
    (fFn : Fn0_d A Y f) (onto : M.IsSetSurjectiveOnto J f A Y) (sub : M.MemberSubset Y X)
    (atom : ∀ k, M.mem k w → ∀ u v p q, Rd_entry_d u p f → Rd_entry_d v q f →
      (Global k p q ↔ Local k u v))
    (locCode : GhLarsonGenericStructure Z w A P' Q' B' τ')
    (locSeparation : GhLarsonDigitSeparation w P' Q' τ')
    (locNonempty : ∃ p, M.mem p P') :
    GhLarsonRestrictedValid w P Q B τ Y := by
  have condition {p a} (pa : Rd_entry_d p a f) : M.mem p P' ↔ M.mem a P :=
    (locView.condition p (fFn.bound_l pa).1).trans ((atom pc sym.p p p a a pa pa).symm.trans
      (globView.condition a (sub a (fFn.bound_l pa).2)).symm)
  have ordered {p q a b} (pa : Rd_entry_d p a f) (qb : Rd_entry_d q b f) :
      Rd_entry_d p q Q' ↔ Rd_entry_d a b Q :=
    (locView.order p q (fFn.bound_l pa).1 (fFn.bound_l qb).1).trans
      ((atom oc sym.o p q a b pa qb).symm.trans
        (globView.order a b (sub a (fFn.bound_l pa).2) (sub b (fFn.bound_l qb).2)).symm)
  have idx {j i} (ji : Rd_entry_d j i f) :
      (∃ C, Rd_entry_d j C B') ↔ (∃ C, Rd_entry_d i C B) :=
    (locView.denseIndex j (fFn.bound_l ji).1).trans ((atom bc sym.b j j i i ji ji).symm.trans
      (globView.denseIndex i (sub i (fFn.bound_l ji).2)).symm)
  have row {j i p a D' D} (ji : Rd_entry_d j i f) (pa : Rd_entry_d p a f)
      (jd : Rd_entry_d j D' B') (id' : Rd_entry_d i D B) : M.mem p D' ↔ M.mem a D :=
    (locView.row j p D' (fFn.bound_l ji).1 (fFn.bound_l pa).1 jd).trans
      ((atom hc sym.r j p i a ji pa).symm.trans
        (globView.row i a D (sub i (fFn.bound_l ji).2) (sub a (fFn.bound_l pa).2) id').symm)
  have digit {p a n m} (pa : Rd_entry_d p a f) :
      GhLarsonNamePair τ' p n m ↔ GhLarsonNamePair τ a n m := by
    have iff' (nw : M.mem n w) (mw : M.mem m w) :
        GhLarsonNamePair τ' p n m ↔ GhLarsonNamePair τ a n m := by
      obtain ⟨t,k,tn,kw,tk⟩ := sym.digit n m nw mw
      exact (locView.value p n m t k (fFn.bound_l pa).1 nw mw tn tk).trans
        ((atom k kw p p a a pa pa).symm.trans
          (globView.value a n m t k (sub a (fFn.bound_l pa).2) nw mw tn tk).symm)
    exact ⟨fun h => (iff' (locView.boundName p n m h).1 (locView.boundName p n m h).2).mp h,
      fun h => (iff' (globView.boundName a n m h).1 (globView.boundName a n m h).2).mpr h⟩
  have pre {a} (aY : M.mem a Y) : ∃ p, Rd_entry_d p a f := by
    obtain ⟨p,_,pa⟩ := onto a aY
    exact ⟨p,pa⟩
  have extend {p} (pP : M.mem p P') : ∃ a, GhLarsonInSlice P Y a ∧ Rd_entry_d p a f := by
    obtain ⟨a,aY,pa⟩ := fFn.2.1 p (locView.condSubset p pP)
    exact ⟨a,⟨(condition pa).mp pP,aY⟩,pa⟩
  have forces {p a n m} (pa : Rd_entry_d p a f) :
      GhLarsonForcesDigit P' Q' τ' p n m ↔ GhLarsonSliceForces P Q τ Y a n m := by
    constructor
    · intro f' b hb ba
      obtain ⟨q,qb⟩ := pre hb.2
      obtain ⟨r,rP,rq,d⟩ := f' q ((condition qb).mpr hb.1) ((ordered qb pa).mpr ba)
      obtain ⟨c,hc,rc⟩ := extend rP
      exact ⟨c,hc,(ordered rc qb).mp rq,(digit rc).mp d⟩
    · intro f' q qP qp
      obtain ⟨b,hb,qb⟩ := extend qP
      obtain ⟨c,hc,cb,d⟩ := f' b hb ((ordered qb pa).mp qp)
      obtain ⟨r,rc⟩ := pre hc.2
      exact ⟨r,(condition rc).mpr hc.1,(ordered rc qb).mpr cb,(digit rc).mpr d⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,pp⟩ := locNonempty
    obtain ⟨a,aa,_⟩ := extend pp
    exact ⟨a,aa⟩
  · intro a aa
    obtain ⟨p,pa⟩ := pre aa.2
    exact (ordered pa pa).mp (locCode.shape.reflexive p ((condition pa).mpr aa.1))
  · intro a b aa bb ab ba
    obtain ⟨p,pa⟩ := pre aa.2
    obtain ⟨q,qb⟩ := pre bb.2
    obtain rfl := locCode.shape.antisymm p q ((ordered pa qb).mpr ab) ((ordered qb pa).mpr ba)
    exact (fn0_function_l K fFn).1.2 p a b pa qb
  · intro a b c aa bb cc ab bc'
    obtain ⟨p,pa⟩ := pre aa.2
    obtain ⟨q,qb⟩ := pre bb.2
    obtain ⟨r,rc⟩ := pre cc.2
    exact (ordered pa rc).mp (locCode.shape.transitive p q r ((ordered pa qb).mpr ab)
      ((ordered qb rc).mpr bc'))
  · intro i iy C iC
    obtain ⟨j,ji⟩ := pre iy
    obtain ⟨D,jD⟩ := (idx ji).mpr ⟨C,iC⟩
    refine ⟨?_,?_,?_⟩
    · intro a aC aY
      obtain ⟨p,pa⟩ := pre aY
      exact (condition pa).mp (locCode.shape.rowSubset j D jD p ((row ji pa jD iC).mpr aC))
    · intro a ha
      obtain ⟨p,pa⟩ := pre ha.2
      obtain ⟨q,qD,qp⟩ := locCode.shape.dense j D jD p ((condition pa).mpr ha.1)
      obtain ⟨b,hb,qb⟩ := extend (locCode.shape.rowSubset j D jD q qD)
      exact ⟨b,hb,(row ji qb jD iC).mp qD,(ordered qb pa).mp qp⟩
    · intro a aC aP b bP ba
      obtain ⟨p,pa⟩ := pre aP.2
      obtain ⟨q,qb⟩ := pre bP.2
      exact (row ji qb jD iC).mp (locCode.shape.openRow j D jD p q
        ((row ji pa jD iC).mpr aC) ((ordered qb pa).mpr ba))
  · intro a _ n m h
    exact globView.boundName a n m h
  · intro a ha n m m' h h'
    obtain ⟨p,pa⟩ := pre ha.2
    exact locCode.shape.nameSingle p n m m' ((digit pa).mpr h) ((digit pa).mpr h')
  · intro a b ha hb ba n m h
    obtain ⟨p,pa⟩ := pre ha.2
    obtain ⟨q,qb⟩ := pre hb.2
    exact (digit qb).mp (locCode.shape.nameOpen p q n m ((digit pa).mpr h) ((ordered qb pa).mpr ba))
  · intro n nw m mw a ha
    obtain ⟨p,pa⟩ := pre ha.2
    exact (digit pa).symm.trans ((gh_larson_forces_digit_iff locCode.shape locSeparation
      ((condition pa).mpr ha.1) nw mw).symm.trans (forces pa))
  · intro n nw
    obtain ⟨j,D,jD,read⟩ := locCode.digitRows n nw
    obtain ⟨i,iy,ji⟩ := fFn.2.1 j (locCode.shape.index j D jD)
    obtain ⟨C,iC⟩ := (idx ji).mp ⟨D,jD⟩
    refine ⟨i,iy,C,iC,fun a ha => ?_⟩
    obtain ⟨p,pa⟩ := pre ha.2
    refine (row ji pa jD iC).symm.trans ((read p).trans ⟨?_,?_⟩)
    · rintro ⟨m,mw,h⟩
      exact ⟨m,mw,(digit pa).mp h⟩
    · rintro ⟨m,mw,h⟩
      exact ⟨m,mw,(digit pa).mpr h⟩

#print axioms gh_larson_restricted_valid_of_slice
end UltimateL.Intro.RankMarker
