import ColumnPrunedRegularForest
import ColumnCollapseCanonicalOD
import UBOrdinalPacketEncode

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- A typed ordinal Boolean diagram, even with very large ordinal
addresses, belongs to one genuine HOD with the diagram as parameter.
Finite natural labels belong to every such HOD by full finite-word
absoluteness; no individual real is chosen. -/
theorem pruned_diagram_hod {w κ U G C L:M.Domain}
    (hw:M.IsOmega w) (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ)
    (cs:M.MemberSubset C U)
    (et:PairTyped (M:=M) κ G) (lt:LabelTyped (M:=M) w κ L):
    ∃p, Hb_d p U∧Hb_d p G∧Hb_d p C∧Hb_d p L := by
  obtain ⟨a,aa⟩:=J.total U G
  obtain ⟨b,bb⟩:=J.total C L
  obtain ⟨p,pp⟩:=J.total a b
  have pa:Ob_d p a:=(ordered_pair_ob Z pp).1
  have pb:Ob_d p b:=(ordered_pair_ob Z pp).2
  have uo:=ob_trans_l Z pa (ordered_pair_ob Z aa).1
  have go:=ob_trans_l Z pa (ordered_pair_ob Z aa).2
  have co:=ob_trans_l Z pb (ordered_pair_ob Z bb).1
  have lo:=ob_trans_l Z pb (ordered_pair_ob Z bb).2
  let H:=hb_model_l Z p
  let W:=hb_model_zf_l Z p
  let k:=ZF.modelsKP W
  let I:=kp_pair_l k
  let e:FullMap H M:=⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨w',hw'⟩:=ZF.exists_omega W
  have ew:e.map w'=w:=(image_omega_kp_l e.map e.inj e.full W K hw').eq_l Z.1 hw
  obtain ⟨Q,qs⟩:=ZF.fseq_space_exists_l I W hw' w'
  have qi:=image_fseq_l W Z e.map e.inj e.full hw' (ew.symm ▸ hw) qs
  have word s n (nw:M.mem n w) (sf:Fn0_d n w s):Hb_d p s:=by
    obtain ⟨t,tq,eq⟩:=(e.full Q s).mp ((qi s).mpr ⟨n,ew.symm ▸ nw,ew.symm ▸ fn0_function_l K sf⟩)
    exact eq ▸ t.property
  have ord a (oa:M.IsOrdinal a):Hb_d p a:=ha_ordinal_l Z false p oa
  refine ⟨p,ha_of_members_l Z (oa_bracket_l.mpr uo) (fun a au=>ord a (oκ.mem (uκ a au))),
    ha_of_members_l Z (oa_bracket_l.mpr go) ?_,
    ha_of_members_l Z (oa_bracket_l.mpr co) (fun a ac=>ord a (oκ.mem (uκ a (cs a ac)))),
    ha_of_members_l Z (oa_bracket_l.mpr lo) ?_⟩
  · intro t tt
    obtain ⟨u,uk,v,vk,uv⟩:=et t tt
    exact vp_hb_kpair Z (ord u (oκ.mem uk)) (ord v (oκ.mem vk)) uv
  · intro t tt
    obtain ⟨u,uk,s,us,n,nw,sf⟩:=lt t tt
    exact vp_hb_kpair Z (ord u (oκ.mem uk)) (word s n nw sf) us

#print axioms pruned_diagram_hod
end UltimateL.RouteCol
