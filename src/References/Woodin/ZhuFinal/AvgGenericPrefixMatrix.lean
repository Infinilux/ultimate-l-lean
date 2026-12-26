import AvgTreeDisagreement
import UBDerivedJointMaster
import UBRelativeDegreePack

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- The literal finite-prefix graph of a genuine branch in an actual
    ZF universe. No external enumeration of prefixes. -/
theorem avg_prefix_table {w D F b:M.Domain}
    (hw:M.IsOmega w)(space:Fseq_space_d J w D F)
    (bf:M.IsSetFunctionFromTo J b w D):
    ∃A,M.IsSetFunctionFromTo J A w F∧
      ∀n t,Rd_entry_d n t A↔M.mem n w∧Fn0_d n D t∧M.MemberSubset t b:=by
  obtainₛ (point) A,af,ar:=⟪n∈w ↦ t∈F | Fn0_d(n,D,t)∧t⊆b⟫ using J
  case value=>
    intro n nw
    obtain ⟨t,tf,res,_⟩:=ds_prefix_l J Z hw bf nw
    refine ⟨t,(space t).mpr ⟨n,nw,tf⟩,⟨fn0_of_function_l K tf,(ds_restrict_iff_l J tf bf.1).mp res⟩,?_⟩
    rintro s ⟨sf,sb⟩
    exact res.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K sf) bf.1).mpr sb)
  exact ⟨A,af,ar⟩

/-- Index an actual all-pairs matrix of real witnesses by the natural
    pair code and the actual prefix graph. -/
theorem avg_disagreement_matrix {w R F C A V f g:M.Domain}
    (hw:M.IsOmega w)(idx:Kc_index_d J w f g)
    (prod:M.IsCartesianProduct J C F F)
    (af:M.IsSetFunctionFromTo J A w F)(vf:M.IsSetFunctionFromTo J V C R):
    ∃B,M.IsSetFunctionFromTo J B w R∧
      ∀i m s t p x,Rd_entry_d i s A→Rd_entry_d m t A→KPair_d M p s t→
        Rd_entry_d p x V→∃n,M.mem n w∧Rd_entry_d n x B:=by
  obtainₛ (point) B,bf,br:=⟪n∈w ↦ x∈R | ∃i m s t p,
    rd_entry0_sat_l(n,i,f)∧rd_entry0_sat_l(n,m,g)∧rd_entry0_sat_l(i,s,A)∧
    rd_entry0_sat_l(m,t,A)∧kpair0_sat_l(p,s,t)∧rd_entry0_sat_l(p,x,V)⟫ using J
  case value=>
    intro n nw
    obtain ⟨i,iw,ni⟩:=idx.fst.2.1 n nw
    obtain ⟨m,mw,nm⟩:=idx.snd.2.1 n nw
    obtain ⟨s,sf,is⟩:=af.2.2 i iw
    obtain ⟨t,tf,mt⟩:=af.2.2 m mw
    obtain ⟨p,st⟩:=J.total s t
    obtain ⟨x,xr,px⟩:=vf.2.2 p ((prod p).mpr ⟨s,sf,t,tf,st⟩)
    refine ⟨x,xr,⟨i,m,s,t,p,ni,nm,is,mt,st,px⟩,?_⟩
    rintro y ⟨i',m',s',t',p',ni',nm',is',mt',st',py⟩
    obtain rfl:=(fn0_function_l K idx.fst).1.2 n i' i ni' ni
    obtain rfl:=(fn0_function_l K idx.snd).1.2 n m' m nm' nm
    obtain rfl:=af.1.2 _ s' s is' is
    obtain rfl:=af.1.2 _ t' t mt' mt
    obtain rfl:=kpair_unique_l M Z.1 st st'
    exact vf.1.2 _ _ _ px py
  refine ⟨B,bf,?_⟩
  intro i m s t p x is mt st px
  have iw:=af.input_mem_of_pairMember is
  have mw:=af.input_mem_of_pairMember mt
  obtain ⟨n,np⟩:=oc_pair_exists_l J Z ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem mw)
  obtain ⟨ni,nm⟩:=(idx.read n i m).mpr ⟨iw,mw,np⟩
  have nw:=oc_pair_natural_l J Z hw iw mw np
  exact ⟨n,nw,(br n x).mpr ⟨nw,i,m,s,t,p,ni,nm,is,mt,st,px⟩⟩

#print axioms avg_prefix_table
#print axioms avg_disagreement_matrix
end UltimateL.RouteCol.AvgTree
