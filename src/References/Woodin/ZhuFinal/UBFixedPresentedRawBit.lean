import UBFixedPresentedRawRows
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

def VpRawRelBit (w R f g c F p a b:M.Domain) (edge:Bool) : Prop :=
  ∃r,M.mem r R∧∃s,M.mem s R∧
    (if edge then VpRawEdgeRows (M:=M) w f g c p r s else VpRawDiagRows (M:=M) w f g c p r s)∧VpRankEq F r a∧VpRankEq F s b

/-- Literal natural labels, not just an arbitrary embedding of the
raw diagram, are read by the presented relation tests. -/
theorem vp_raw_rel_bit_read {w R f g c F η p a b i j:M.Domain}
    (fn:M.IsSetFunctionFromTo I F R η)
    (deck:∀n,M.mem n w→(∃p,M.mem p R∧GhPackedRow w f g c n p)∧
      ∀p,GhPackedRow w f g c n p→Rd_entry_d p n F)
    (ai:Rd_entry_d a i F) (bj:Rd_entry_d b j F) (edge:Bool) :
    VpRawRelBit w R f g c F p a b edge↔
      if edge then M.mem i w∧M.mem j w∧Kc_edge_d f g p i j else i=j∧M.mem i w∧Kc_bit_d f g p i i := by
  have read n r (nw:M.mem n w) (row:GhPackedRow w f g c n r) (eq:VpRankEq F r a):n=i:=by
    obtain ⟨v,rv,av⟩:=eq
    exact (fn.1.2 r n v ((deck n nw).2 r row) rv).trans (fn.1.2 a v i av ai)
  have read' n s (nw:M.mem n w) (row:GhPackedRow w f g c n s) (eq:VpRankEq F s b):n=j:=by
    obtain ⟨v,sv,bv⟩:=eq
    exact (fn.1.2 s n v ((deck n nw).2 s row) sv).trans (fn.1.2 b v j bv bj)
  cases edge
  · change (∃r,M.mem r R∧∃s,M.mem s R∧VpRawDiagRows w f g c p r s∧VpRankEq F r a∧VpRankEq F s b)↔_
    constructor
    · rintro ⟨r,_,s,_,⟨n,nw,nr,ns,bit⟩,ra,sb⟩
      obtain rfl:=read n r nw nr ra
      obtain rfl:=read' n s nw ns sb
      exact ⟨rfl,nw,bit⟩
    · rintro ⟨rfl,iw,bit⟩
      obtain ⟨r,rr,row⟩:=(deck i iw).1
      have ri:Rd_entry_d r i F:=(deck i iw).2 r row
      exact ⟨r,rr,r,rr,⟨i,iw,row,row,bit⟩,⟨i,ri,ai⟩,⟨i,ri,bj⟩⟩
  · change (∃r,M.mem r R∧∃s,M.mem s R∧VpRawEdgeRows w f g c p r s∧VpRankEq F r a∧VpRankEq F s b)↔_
    constructor
    · rintro ⟨r,_,s,_,⟨n,nw,m,mw,nr,ms,bit⟩,ra,sb⟩
      obtain rfl:=read n r nw nr ra
      obtain rfl:=read' m s mw ms sb
      exact ⟨nw,mw,bit⟩
    · rintro ⟨iw,jw,bit⟩
      obtain ⟨r,rr,row⟩:=(deck i iw).1
      obtain ⟨s,sr,row'⟩:=(deck j jw).1
      exact ⟨r,rr,s,sr,⟨i,iw,j,jw,row,row',bit⟩,⟨i,(deck i iw).2 r row,ai⟩,⟨j,(deck j jw).2 s row',bj⟩⟩

#print axioms vp_raw_rel_bit_read
end UltimateL.RouteCol
