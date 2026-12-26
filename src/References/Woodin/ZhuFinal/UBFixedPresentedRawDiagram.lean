import UBFixedPresentedTwoRawPointclass
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000

/-- Any relation name satisfying the raw pin gives the very same
native graph as the raw HC name, not another graph with matching
partial queries. -/
theorem vp_raw_named_diagram {w R z f g c η F P X L p x d e D E:M.Domain}
    (real:Baire_d I w R) (idx:Kc_index_d I w f g) (pr:M.mem p R)
    (sub:M.MemberSubset w η) (prod:M.IsCartesianProduct I P η η) (pow:M.IsPowerSetOf X P)
    (fn:M.IsSetFunctionFromTo I F R η) (fo:M.IsSetSurjectiveOnto I F R η)
    (lf:M.IsSetFunctionFromTo I L R X) (dp:Rd_entry_d d D L) (ep:Rd_entry_d e E L)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (nm:Kh_name_d w z f g p x)
    (diag:VpRawGraphPin w R f g c F L p d false) (edge:VpRawGraphPin w R f g c F L p e true):
    ∃B C h,VpDiagram η D E B E C h∧Rd_entry_d z x h := by
  obtain ⟨D',E',B,C,h,dx,ex,iso,root,bs,dr,er,br,rel⟩:=vp_presented_raw_graph Z real idx pr sub prod pow nm
  have dRead:∀i,M.mem i η→∀j,M.mem j η→(Rd_entry_d i j D↔Rd_entry_d i j D'):=by
    intro i iη j jη
    exact ((vp_raw_graph_pin_read Z fn fo lf dp prod pow deck false).mp diag i iη j jη).trans (dr i j).symm
  have eRead:∀i,M.mem i η→∀j,M.mem j η→(Rd_entry_d i j E↔Rd_entry_d i j E'):=by
    intro i iη j jη
    exact ((vp_raw_graph_pin_read Z fn fo lf ep prod pow deck true).mp edge i iη j jη).trans (er i j).symm
  have same {A A'} (ax:M.mem A X) (ax':M.mem A' X)
      (r:∀i,M.mem i η→∀j,M.mem j η→(Rd_entry_d i j A↔Rd_entry_d i j A')):A=A':=by
    apply Z.1.eq_of_same_members
    intro t
    constructor
    · intro ta
      obtain ⟨i,ih,j,jh,ij⟩:=(prod t).mp ((pow A).mp ax t ta)
      obtain ⟨t',ij',ta'⟩:=(r i ih j jh).mp ⟨t,ij,ta⟩
      exact (I.unique ij ij').symm ▸ ta'
    · intro ta
      obtain ⟨i,ih,j,jh,ij⟩:=(prod t).mp ((pow A').mp ax' t ta)
      obtain ⟨t',ij',ta'⟩:=(r i ih j jh).mpr ⟨t,ij,ta⟩
      exact (I.unique ij ij').symm ▸ ta'
  obtain rfl:=same (lf.output_mem_of_pairMember dp) dx dRead
  obtain rfl:=same (lf.output_mem_of_pairMember ep) ex eRead
  exact ⟨B,C,h,⟨br,rel,iso⟩,root⟩

/-- Conversely a valid raw name has actual real names for its exact
native graph and these names pass the full universal pin. -/
theorem vp_raw_named_diagram_exists {w R z f g c η F P X L p x:M.Domain}
    (real:Baire_d I w R) (idx:Kc_index_d I w f g) (pr:M.mem p R)
    (sub:M.MemberSubset w η) (prod:M.IsCartesianProduct I P η η) (pow:M.IsPowerSetOf X P)
    (fn:M.IsSetFunctionFromTo I F R η) (fo:M.IsSetSurjectiveOnto I F R η)
    (lf:M.IsSetFunctionFromTo I L R X) (lo:M.IsSetSurjectiveOnto I L R X)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (nm:Kh_name_d w z f g p x) :
    ∃d e D E B C h,M.mem d R∧M.mem e R∧Rd_entry_d d D L∧Rd_entry_d e E L∧
      VpRawGraphPin w R f g c F L p d false∧VpRawGraphPin w R f g c F L p e true∧
      VpDiagram η D E B E C h∧Rd_entry_d z x h := by
  obtain ⟨D,E,B,C,h,dx,ex,iso,root,bs,dr,er,br,rel⟩:=vp_presented_raw_graph Z real idx pr sub prod pow nm
  obtain ⟨d,dd,dp⟩:=lo D dx
  obtain ⟨e,ee,ep⟩:=lo E ex
  refine ⟨d,e,D,E,B,C,h,dd,ee,dp,ep,?_,?_,⟨br,rel,iso⟩,root⟩
  · exact (vp_raw_graph_pin_read Z fn fo lf dp prod pow deck false).mpr (fun i _ j _=>dr i j)
  · exact (vp_raw_graph_pin_read Z fn fo lf ep prod pow deck true).mpr (fun i _ j _=>er i j)

#print axioms vp_raw_named_diagram
#print axioms vp_raw_named_diagram_exists
end UltimateL.RouteCol
