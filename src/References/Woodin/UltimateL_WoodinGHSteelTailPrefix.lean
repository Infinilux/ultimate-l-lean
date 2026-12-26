import UltimateL_WoodinGHSteelTailFactor
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse

/-! The literal first-block factorization commutes with the actual
minor prefix names. This is the nonempty-prefix seam used to
compare the two symmetric real sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

set_option maxHeartbeats 9500000 in
theorem gh_steel_tail_prefix_map
    {w o η η' P U D V C S J R F n m W W' A T b A' T' b' E L : M.Domain}
    (_hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (_oldHeight : M.IsSetFunctionFromTo I η w W) (_tailHeight : M.IsSetFunctionFromTo I η' w W')
    (prod : Fp_product_d Z w η P U) (tail : Fp_product_d Z w η' D V)
    (joint : Prod_d Z C S D V J R) (short : Prod_d Z C S A' T' E L)
    (pfx : Fp_stage_d Z w η m A T b) (sfx : Fp_stage_d Z w η' n A' T' b')
    (DM : Dmap_d J R J P U P F)
    (surj : ∀ t, M.mem t P → t ≠ o → ∃ a, Entry_d M a t F)
    (compat : ∀ a t p q n m, Entry_d M a t F → KPair_d M a p q →
      M.mem n w → M.SuccessorOf m n →
      (Fp_at_d I w η' n q ↔ Fp_at_d I w η m t)) :
    ∃ H, Dmap_d E L E A T A H ∧ (∀ a t, Entry_d M a t H ↔ M.mem a E ∧ Entry_d M a t F) := by
  let K := ZF.modelsKP Z
  have oldRead := pfx.stage.product_read_l Z prod mw
  have tailRead := sfx.stage.product_read_l Z tail nw
  have pairParts a (ha : M.mem a E) : M.mem a J := by
    obtain ⟨p,cp,q,dq,pq⟩ := (short.pair a).mp ha
    exact (joint.pair a).mpr ⟨p,cp,q,((tailRead.1 q).mp dq).1,pq⟩
  have same {a t} (atF : Entry_d M a t F) : M.mem a E ↔ M.mem t A := by
    obtain ⟨p,pc,q,qd,pq⟩ := (joint.pair a).mp (DM.domain a t atF).1.1
    have l : M.mem a E ↔ M.mem q A' := by
      constructor
      · intro ha
        obtain ⟨p',pc',q',qd',pq'⟩ := (short.pair a).mp ha
        exact (kpair_injective_l M pq' pq).2 ▸ qd'
      · intro ha
        exact (short.pair a).mpr ⟨p,pc,q,ha,pq⟩
    exact l.trans ((sfx.stage.conditions q).trans ((compat a t p q n m atF pq nw suc).trans
      (pfx.stage.conditions t).symm))
  have notEmpty t (tA : M.mem t A) : t ≠ o := by
    intro e
    obtain ⟨a,pair,_,mem⟩ := (((pfx.stage.conditions t).mp tA).domain n).mp suc.predecessor_mem
    exact empty pair (e ▸ mem)
  have nz {a B : M.Domain} (h : M.mem a B) : a ≠ B := fun e => KP.mem_irrefl_d K B (e ▸ h)
  obtainₛ X,hX := ⟪E ∪ A⟫
  let JI := I
  obtainₛ H,relationH,rr := ⟪a, t ∈ X | a ∈ E ∧ t ∈ A ∧ entry_sat_l(a,t,F)⟫ using JI
  have graph a t : Entry_d M a t H ↔ M.mem a E ∧ Entry_d M a t F :=
    (rr a t).trans ⟨fun e => ⟨e.2.2.1,e.2.2.2.2⟩,
      fun e => have tA := (same e.2).mp e.1
        ⟨(hX a).mpr (.inl e.1),(hX t).mpr (.inr tA),e.1,tA,e.2⟩⟩
  have pre {a t : M.Domain} (atH : Entry_d M a t H) : M.mem a E ∧ M.mem t A := by
    have e := (graph a t).mp atH
    exact ⟨e.1,(same e.2).mp e.1⟩
  have shortOrder p q (pE : M.mem p E) (qE : M.mem q E) :
      Entry_d M p q L ↔ Entry_d M p q R := by
    obtain ⟨a,aC,b,bA,pab⟩ := (short.pair p).mp pE
    obtain ⟨c,cC,d,dA,qcd⟩ := (short.pair q).mp qE
    have bp := ((tailRead.1 b).mp bA).1
    have dp := ((tailRead.1 d).mp dA).1
    exact (short.pair_order_l Z pE qE pab qcd).trans
      ((and_congr_right (fun _ => (tailRead.2 b d).trans ⟨fun x => x.2.2,fun h => ⟨bA,dA,h⟩⟩)).trans
        (joint.pair_order_l Z (pairParts p pE) (pairParts q qE) pab qcd).symm)
  have comp p q (pA : M.mem p A) (qA : M.mem q A) :
      Entry_d M p q T ↔ Entry_d M p q U := (oldRead.2 p q).trans ⟨fun x => x.2.2,fun h => ⟨pA,qA,h⟩⟩
  have surjH t (tA : M.mem t A) : ∃ a, Entry_d M a t H := by
    obtain ⟨a,atF⟩ := surj t ((oldRead.1 t).mp tA).1 (notEmpty t tA)
    exact ⟨a,(graph a t).mpr ⟨(same atF).mpr tA,atF⟩⟩
  refine ⟨H,⟨?_,?_,?_,?_,?_,?_⟩,graph⟩
  · intro a aE _
    obtain ⟨t,atF⟩ := DM.total a (pairParts a aE) (nz (pairParts a aE))
    exact ⟨t,(graph a t).mpr ⟨aE,atF⟩⟩
  · intro a t atH
    have e := pre atH
    exact ⟨⟨e.1,nz e.1⟩,e.2,nz e.2⟩
  · intro a p q ap aq
    exact DM.functional a p q ((graph a p).mp ap).2 ((graph a q).mp aq).2
  · intro a b p q ap bq ab
    obtain ⟨ae,pt⟩ := pre ap
    obtain ⟨be,qt⟩ := pre bq
    exact (comp p q pt qt).mpr (DM.mono a b p q ((graph a p).mp ap).2 ((graph b q).mp bq).2
      ((shortOrder a b ae be).mp ab))
  · intro a b p q ap bq cmp
    obtain ⟨ae,pt⟩ := pre ap
    obtain ⟨be,qt⟩ := pre bq
    obtain ⟨t,ta,tq⟩ := cmp
    have tp := ((oldRead.1 t).mp ta.1).1
    have cmp' : Cmp_d M P U P p q :=
      ⟨t,⟨tp,nz tp,(comp t p ta.1 pt).mp ta.2.2⟩,(comp t q ta.1 qt).mp tq⟩
    -- The chosen compatible prefix condition itself has a literal inverse.
    obtain ⟨c,ct⟩ := surjH t ta.1
    have ce := (pre ct).1
    -- Monotonicity is reflected by the cons graph's coordinate order.
    -- Use the global compatibility, then take the fixed shorter prefix.
    have compatible := DM.compat a b p q ((graph a p).mp ap).2 ((graph b q).mp bq).2 cmp'
    obtain ⟨d,da,db⟩ := compatible
    obtain ⟨x,xC,y,yD,dxy⟩ := (joint.pair d).mp da.1
    obtain ⟨aa,aaC,ab,abC,apa⟩ := (short.pair a).mp ae
    obtain ⟨ba,baC,bb,bbC,bpa⟩ := (short.pair b).mp be
    have aj := pairParts a ae
    have bj := pairParts b be
    obtain ⟨xa,yab⟩ := (joint.pair_order_l Z da.1 aj dxy apa).mp da.2.2
    obtain ⟨xb,ybb⟩ := (joint.pair_order_l Z da.1 bj dxy bpa).mp db
    obtain ⟨l,lw,yl⟩ := (tail.conditions y).mp yD
    have sub := (((tail.order y ab).mp yab).2.2).domain_l I yl ((sfx.stage.conditions ab).mp abC)
    obtain_dep ⟨v,cut,vn⟩ := yl.restrict_l Z sub
    have vA := (sfx.stage.conditions v).mpr vn
    obtain ⟨r,rp⟩ := I.total x v
    have re := (short.pair r).mpr ⟨x,xC,v,vA,rp⟩
    have trans {q : M.Domain} (qA : M.mem q A') (yq : Entry_d M y q V) : Entry_d M v q T' := by
      refine (sfx.stage.order v q).mpr ⟨vA,qA,?_⟩
      intro i z iz
      obtain ⟨u,iu,su⟩ := ((tail.order y q).mp yq).2.2 i z iz
      have iw := (((sfx.stage.conditions q).mp qA).domain i).mpr ⟨z,iz⟩
      exact ⟨u,(cut.2 i u).mpr ⟨iw,iu⟩,su⟩
    exact ⟨r,⟨re,nz re,(short.pair_order_l Z re ae rp apa).mpr ⟨xa,trans abC yab⟩⟩,
      (short.pair_order_l Z re be rp bpa).mpr ⟨xb,trans bbC ybb⟩⟩
  · intro t tA _
    obtain ⟨a,atH⟩ := surjH t tA
    exact ⟨a,t,atH,(pfx.stage.order_l Z).refl t tA⟩

#print axioms gh_steel_tail_prefix_map
end UltimateL.Intro.RankMarker
