import UBDerivedAugmentedFixedGoal
import UltimateL_WoodinGHMartinChildShift
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree
variable {W:Structure.{0}}(CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include CW in
/-- Actual shifted cofinal Woodin sequence with first block above
the chosen bounded probe. All shift indices are native ordinal
sums of naturals; no external ω sequence is used. -/
theorem vp_cofinal_woodin_tail {w lam A V α:W.Domain}
    (hw:W.IsOmega w)(_ol:W.IsOrdinal lam)(αl:W.mem α lam)
    (af:W.IsSetFunctionFromTo J A w V)
    (inc:∀i j κ δ,W.mem i j→Rd_entry_d i κ A→Rd_entry_d j δ A→W.mem κ δ)
    (sup:∀ξ,W.mem ξ lam↔∃i κ,W.mem i w∧Rd_entry_d i κ A∧W.mem ξ κ)
    (wood:∀i δ,Rd_entry_d i δ A→Woodin_d J δ):
    ∃A' P L z κ, W.mem z w∧(∀a,¬W.mem a z)∧Rd_entry_d z κ A'∧W.mem α κ∧
      W.IsSetFunctionFromTo J A' w V∧
      (∀i j κ δ,W.mem i j→Rd_entry_d i κ A'→Rd_entry_d j δ A'→W.mem κ δ)∧
      (∀ξ,W.mem ξ lam↔∃i κ,W.mem i w∧Rd_entry_d i κ A'∧W.mem ξ κ)∧
      (∀i δ,Rd_entry_d i δ A'→Woodin_d J δ)∧Fp_product_d Z w A' P L:=by
  obtain ⟨k,κ,kw,kκ,aκ⟩:=(sup α).mp αl
  obtain ⟨z,ze,zw⟩:=hw.1.1
  let ow:=hw.isOrdinal K
  obtainₛ (point) B,bf,br:=⟪i∈w ↦ x∈V | ∃j∈w,ordAdd(j,k,i)∧rd_entry0_sat_l(j,x,A)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,ij,uniq⟩:=ZF.ordinalAddition_existsUnique Z J k (ow.mem iw)
    have jw:=ZF.ordinalAddition_mem_omega Z J hw kw iw ij
    obtain ⟨x,xv,jx⟩:=af.2.2 j jw
    refine ⟨x,xv,⟨j,jw,ij,jx⟩,?_⟩
    intro y ⟨l,lw,il,ly⟩
    exact af.1.2 j x y jx ((uniq l il).symm ▸ ly)
  have zero:Rd_entry_d z κ B:=(br z κ).mpr ⟨zw,k,kw,(ZF.ordinalAddition_zero_iff Z J ze).mpr rfl,kκ⟩
  have inB i j x y (ij:W.mem i j) (ix:Rd_entry_d i x B) (jy:Rd_entry_d j y B):W.mem x y:=by
    obtain ⟨iw,p,pw,ip,px⟩:=(br i x).mp ix
    obtain ⟨jw,q,qw,jq,qy⟩:=(br j y).mp jy
    exact inc p q x y ((ZF.ordinalAddition_values_mem_iff Z J (ow.mem kw) (ow.mem iw) (ow.mem jw) ip jq).mpr ij) px qy
  have supB ξ:W.mem ξ lam↔∃i κ,W.mem i w∧Rd_entry_d i κ B∧W.mem ξ κ:=by
    constructor
    · intro ξl
      obtain ⟨i,x,iw,ix,ξx⟩:=(sup ξ).mp ξl
      obtain ⟨y,yv,yi'⟩:=bf.2.2 i iw
      obtain ⟨_,j,jw,ij,jy⟩:=(br i y).mp yi'
      have sub:=ZF.ordinalAddition_right_eq_or_mem Z J (ow.mem kw) (ow.mem iw) ij
      have ξy:W.mem ξ y:=by
        rcases sub with eq|lt
        · exact (af.1.2 j x y (eq ▸ ix) jy) ▸ ξx
        · have xy:=inc i j x y lt ix jy
          obtain ⟨v,Vv,hh,vv,reg,str,rr,_⟩:=wood j y jy
          exact reg.isCardinal.1.transitive x xy ξ ξx
      exact ⟨i,y,iw,yi',ξy⟩
    · rintro ⟨i,y,iw,iy,ξy⟩
      obtain ⟨_,j,jw,ij,jy⟩:=(br i y).mp iy
      exact (sup ξ).mpr ⟨j,y,jw,jy,ξy⟩
  have wo i δ (id:Rd_entry_d i δ B):Woodin_d J δ:=by
    obtain ⟨_,j,jw,ij,jd⟩:=(br i δ).mp id
    exact wood j δ jd
  obtain ⟨P,L,prod⟩:=fp_product_l Z hw bf
  exact ⟨B,P,L,z,κ,zw,ze,zero,aκ,bf,inB,supB,wo,prod⟩

#print axioms vp_cofinal_woodin_tail
end UltimateL.HODSeat.RelativeDegree.Vopenka
